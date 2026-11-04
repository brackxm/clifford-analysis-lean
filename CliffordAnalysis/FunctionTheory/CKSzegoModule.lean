/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.CKBallSphereMonotone

/-!
# The Hilbert module `ML²(∂B_R; A)` and its reproducing kernel

[DB78, Theorem 4.3, p. 575]: for `n ≥ 1`, `ML²(∂B_R; A)`, the left monogenic functions in
`B_R = B(0, R) ⊆ ℝ^{n+1}` with bounded sphere integrals `∫_{∂B_r} |f|₀² dS`, is complete for
`‖f‖_{2,R}` (`exists_tendsto_ckSzegoNormSq`) and a right Hilbert `A`-module with reproducing kernel
(`exists_ckSzegoKernel`): `K(·, t) ∈ ML²(∂B_R; A)` and `f(t) = lim_{r → R} (K(·, t), f)_{2,r}`.

## The argument

Completeness: a Cauchy sequence is uniformly Cauchy on the compact subsets of `B_R` by the point
bounds of [DB78, Theorem 4.2, Corollary 1], so it converges there to a left monogenic `f`
([DB78, Theorem 3.1], `exists_limit_of_uniformCauchySeqOn_ck`); on each sphere `∂B_ρ`, `ρ < R`,
Fatou's lemma bounds `∫_{∂B_ρ} |f − F_s|₀²` by `lim sup_r ‖F_r − F_s‖_{2,R}²`.  The functions vanishing
off `B_R` form the type `CKSzegoSpace`, a real Hilbert space for `τ (f, g)_{2,R}`, the sphere products
passing to the limit (`ckBallSphereInner_add_left`, `ckBallSphereInner_mul_conj_left`,
`ckBallSphereInner_comm`); `(f, g)_{2,R}` is then a Clifford inner product
(`CKSzegoSpace.isCliffordInner`) and the Riesz theorem of `Polynomial/CliffordHilbertModule.lean`
represents the bounded evaluation `f ↦ \overline{f(t)}` ([DB78, Theorem 4.1]).

The paper's own statements: `Literature/DelangheBrackx1978HilbertModules.lean`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric MeasureTheory

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv
local notation "𝔢" => euclideanSpaceEquiv (n + 1)

theorem IsCKSzego.sub {R : ℝ} {f g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : IsCKSzego R f) (hg : IsCKSzego R g) : IsCKSzego R (fun x => f x - g x) := by
  have h := hf.add_mul_const hg (-1)
  have e : (fun x => f x + g x * -1) = fun x => f x - g x := funext fun x => by
    rw [mul_neg_one, sub_eq_add_neg]
  rwa [e] at h

theorem ckBallSphereNormSq_le_ckSzegoNormSq {R ρ : ℝ}
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} (hf : IsCKSzego R f)
    (hρ : ρ ∈ Ioo 0 R) : ckBallSphereNormSq f ρ ≤ ckSzegoNormSq R f :=
  le_csSup hf.2 ⟨ρ, hρ, rfl⟩

theorem ckSzegoNormSq_nonneg {R : ℝ} (hR : 0 < R)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} (hf : IsCKSzego R f) :
    0 ≤ ckSzegoNormSq R f :=
  (ckBallSphereNormSq_nonneg (half_pos hR).le).trans
    (ckBallSphereNormSq_le_ckSzegoNormSq hf ⟨half_pos hR, half_lt_self hR⟩)

/-- **[DB78, Theorem 4.3]**, completeness: a Cauchy sequence of `ML²(∂B_R; A)` converges in
`‖·‖_{2,R}` to an element of `ML²(∂B_R; A)`, `n ≥ 1`. -/
theorem exists_tendsto_ckSzegoNormSq (hn : 1 ≤ n) {R : ℝ} (hR : 0 < R)
    {F : ℕ → EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} (hF : ∀ i, IsCKSzego R (F i))
    (hC : ∀ ε > 0, ∃ N, ∀ r ≥ N, ∀ s ≥ N, ckSzegoNormSq R (fun x => F r x - F s x) < ε) :
    ∃ f, IsCKSzego R f ∧
      Tendsto (fun i => ckSzegoNormSq R (fun x => f x - F i x)) atTop (𝓝 0) := by
  set B := euclideanBall (0 : EuclideanPoint (n + 1)) R
  have hB : IsOpen B := isOpen_euclideanBall 0 R
  -- uniformly Cauchy on compacts, in coordinates
  have hU : ∀ K ⊆ B, IsCompact K → UniformCauchySeqOn (fun i y => 𝔈 n (F i y)) atTop K := by
    intro K hKB hK
    obtain ⟨C, hC0, hCK⟩ := exists_norm_le_ckSzegoNorm hn hK hKB
    obtain ⟨L, hL0, hL⟩ : ∃ L : ℝ, 0 ≤ L ∧
        ∀ a : CliffordSelf n, ‖(cliffordSelfCoordEquiv n).symm a‖ ≤ L * ‖a‖ :=
      ⟨_, norm_nonneg _, fun a => ((cliffordSelfCoordEquiv n).symm :
        CliffordSelf n →L[ℝ] EuclideanCliffordCoordinates n).le_opNorm a⟩
    refine Metric.uniformCauchySeqOn_iff.2 fun ε hε => ?_
    set δ := ε / (C * (L + 1))
    have hδ : 0 < δ := div_pos hε (mul_pos hC0 (by linarith))
    obtain ⟨N, hN⟩ := hC (δ ^ 2) (by positivity)
    refine ⟨N, fun m hm p hp x hx => ?_⟩
    have h1 := hCK _ ((hF m).sub (hF p)) x hx
    have h2 := hN m hm p hp
    have h3 : 𝔈 n (F m x) - 𝔈 n (F p x) =
        (cliffordSelfCoordEquiv n).symm (CliffordSelf.ofCl (F m x - F p x)) := by
      rw [← map_sub]
      apply (cliffordSelfCoordEquiv n).injective
      rw [ContinuousLinearEquiv.apply_symm_apply, cliffordSelfCoordEquiv_apply,
        LinearEquiv.symm_apply_apply]
    have hs : √(ckSzegoNormSq R (fun x => F m x - F p x)) < δ := by
      rw [Real.sqrt_lt' hδ]; exact h2
    rw [dist_eq_norm, h3]
    calc _ ≤ L * ‖CliffordSelf.ofCl (F m x - F p x)‖ := hL _
      _ ≤ (L + 1) * (C * √(ckSzegoNormSq R (fun x => F m x - F p x))) :=
          mul_le_mul (by linarith) h1 (norm_nonneg _) (by linarith)
      _ < (L + 1) * (C * δ) := by
          gcongr
      _ = ε := by simp only [δ]; field_simp
  obtain ⟨f, hf, hlim⟩ := exists_limit_of_uniformCauchySeqOn_ck (k := 1) hn hB
    (fun i => ⟨(hF i).1.1, (hF i).1.2⟩) hU
  have hlim0 := hlim 0
  simp only [Function.iterate_zero, id_eq] at hlim0
  have hfB : IsCKMonogenicBall R f := ⟨hf.1, hf.2⟩
  have hfc : ContinuousOn (fun y => 𝔈 n (f y)) B := hf.1.continuousOn
  -- Fatou on each sphere `∂B_ρ`
  have hsphere : ∀ s, ∀ c : ℝ, (∀ᶠ r in atTop, ckSzegoNormSq R (fun x => F r x - F s x) ≤ c) →
      ∀ ρ ∈ Ioo 0 R, ckBallSphereNormSq (fun x => f x - F s x) ρ ≤ c := by
    intro s c hc ρ hρ
    have hcs : Continuous fun ω : unitSphere (n + 1) => 𝔈 n (F s (ρ • 𝔢 ω)) :=
      continuous_sphere_of_continuousOn (hF s).1.1.continuousOn ⟨hρ.1.le, hρ.2⟩
    have hcf : Continuous fun ω : unitSphere (n + 1) => 𝔈 n (f (ρ • 𝔢 ω)) :=
      continuous_sphere_of_continuousOn hfc ⟨hρ.1.le, hρ.2⟩
    have hmem : ∀ ω : unitSphere (n + 1), ρ • 𝔢 ω ∈ B := fun ω => by
      change euclideanNorm (ρ • 𝔢 ω - 0) < R
      rw [sub_zero, euclideanNorm_smul_euclideanSpaceEquiv hρ.1.le]
      exact hρ.2
    refine (integrable_and_integral_le_of_tendsto (μ := sphereMeasure (n + 1))
      (G := fun r (ω : unitSphere (n + 1)) => ρ ^ n * ‖CliffordSelf.ofCl (F r (ρ • 𝔢 ω) - F s (ρ • 𝔢 ω))‖ ^ 2)
      (fun r ω => mul_nonneg (pow_nonneg hρ.1.le _) (sq_nonneg _)) (fun r => ?_) ?_ ?_
      (hc.mono fun r hr => (ckBallSphereNormSq_le_ckSzegoNormSq ((hF r).sub (hF s)) hρ).trans hr)).2
    · exact integrable_sphere_sq_norm (f := fun x => F r x - F s x)
        (((continuous_sphere_of_continuousOn (hF r).1.1.continuousOn ⟨hρ.1.le, hρ.2⟩).sub
          hcs).congr fun ω => (map_sub _ _ _).symm)
    · exact (integrable_sphere_sq_norm (f := fun x => f x - F s x)
        ((hcf.sub hcs).congr fun ω => (map_sub _ _ _).symm)).aestronglyMeasurable
    · refine Eventually.of_forall fun ω => ?_
      have h := (hlim0.tendsto_at (hmem ω))
      have key : ∀ a, CliffordSelf.ofCl a = cliffordSelfCoordEquiv n (𝔈 n a) := fun a => by
        rw [cliffordSelfCoordEquiv_apply, LinearEquiv.symm_apply_apply]
      have h' : Tendsto (fun r => CliffordSelf.ofCl (F r (ρ • 𝔢 ω) - F s (ρ • 𝔢 ω))) atTop
          (𝓝 (CliffordSelf.ofCl (f (ρ • 𝔢 ω) - F s (ρ • 𝔢 ω)))) := by
        simp only [key, map_sub]
        exact (((cliffordSelfCoordEquiv n).continuous.tendsto _).comp h).sub tendsto_const_nhds
      exact (h'.norm.pow 2).const_mul _
  have hcont : ∀ g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n,
      ContinuousOn (fun y => 𝔈 n (g y)) B → ∀ ρ ∈ Ioo 0 R,
      Integrable (fun ω : unitSphere (n + 1) => ρ ^ n * ‖CliffordSelf.ofCl (g (ρ • 𝔢 ω))‖ ^ 2)
        (sphereMeasure (n + 1)) := fun g hg ρ hρ =>
    integrable_sphere_sq_norm (continuous_sphere_of_continuousOn hg ⟨hρ.1.le, hρ.2⟩)
  have hFNc : ∀ i, ContinuousOn (fun y => 𝔈 n (F i y)) B := fun i => (hF i).1.1.continuousOn
  have hsubc : ∀ i, ContinuousOn (fun y => 𝔈 n (f y - F i y)) B := fun i => by
    simp only [map_sub]; exact hfc.sub (hFNc i)
  obtain ⟨N₁, hN₁⟩ := hC 1 one_pos
  have hb1 : ∀ ρ ∈ Ioo 0 R, ckBallSphereNormSq (fun x => f x - F N₁ x) ρ ≤ 1 :=
    hsphere N₁ 1 (eventually_atTop.2 ⟨N₁, fun r hr => (hN₁ r hr N₁ le_rfl).le⟩)
  have hbd : ∀ ρ ∈ Ioo 0 R, ckBallSphereNormSq f ρ ≤ 2 * 1 + 2 * ckSzegoNormSq R (F N₁) := by
    intro ρ hρ
    have hle : ckBallSphereNormSq f ρ ≤ 2 * ckBallSphereNormSq (fun x => f x - F N₁ x) ρ +
        2 * ckBallSphereNormSq (F N₁) ρ := by
      unfold ckBallSphereNormSq
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_add ((hcont _ (hsubc N₁) ρ hρ).const_mul 2) ((hcont _ (hFNc N₁) ρ hρ).const_mul 2)]
      refine integral_mono (hcont f hfc ρ hρ)
        (((hcont _ (hsubc N₁) ρ hρ).const_mul 2).add ((hcont _ (hFNc N₁) ρ hρ).const_mul 2))
        fun ω => ?_
      have htri : ‖CliffordSelf.ofCl (f (ρ • 𝔢 ω))‖ ≤
          ‖CliffordSelf.ofCl (f (ρ • 𝔢 ω) - F N₁ (ρ • 𝔢 ω))‖ + ‖CliffordSelf.ofCl (F N₁ (ρ • 𝔢 ω))‖ := by
        have h := norm_add_le (CliffordSelf.ofCl (f (ρ • 𝔢 ω) - F N₁ (ρ • 𝔢 ω)))
          (CliffordSelf.ofCl (F N₁ (ρ • 𝔢 ω)))
        have e : CliffordSelf.ofCl (f (ρ • 𝔢 ω) - F N₁ (ρ • 𝔢 ω)) + CliffordSelf.ofCl (F N₁ (ρ • 𝔢 ω)) =
            CliffordSelf.ofCl (f (ρ • 𝔢 ω)) := sub_add_cancel _ _
        rwa [e] at h
      have hsq := sq_add_le_of_le htri le_rfl (norm_nonneg _)
      have hρn : 0 ≤ ρ ^ n := pow_nonneg hρ.1.le _
      simp only
      nlinarith [mul_le_mul_of_nonneg_left hsq hρn]
    linarith [hb1 ρ hρ, ckBallSphereNormSq_le_ckSzegoNormSq (hF N₁) hρ]
  have hfS : IsCKSzego R f := ⟨hfB, ⟨2 * 1 + 2 * ckSzegoNormSq R (F N₁), by
    rintro _ ⟨ρ, hρ, rfl⟩; exact hbd ρ hρ⟩⟩
  refine ⟨f, hfS, Metric.tendsto_atTop.2 fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := hC (ε / 2) (by positivity)
  refine ⟨N, fun s hs => ?_⟩
  have h1 := hsphere s (ε / 2) (eventually_atTop.2 ⟨N, fun r hr => (hN r hr s hs).le⟩)
  have h2 : ckSzegoNormSq R (fun x => f x - F s x) ≤ ε / 2 :=
    csSup_le ((nonempty_Ioo.2 hR).image _) (by rintro _ ⟨ρ, hρ, rfl⟩; exact h1 ρ hρ)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (ckSzegoNormSq_nonneg hR (hfS.sub (hF s)))]
  linarith

/-! ## The sphere products `(f, g)_{2,ρ}` -/

section SpherePairing

variable {R ρ : ℝ} {f f' g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}

theorem continuous_sphere_conj_mul (hρ : ρ ∈ Ico 0 R)
    (hf : ContinuousOn (fun x => 𝔈 n (f x)) (euclideanBall 0 R))
    (hg : ContinuousOn (fun x => 𝔈 n (g x)) (euclideanBall 0 R)) :
    Continuous fun ω : unitSphere (n + 1) =>
      ρ ^ n • 𝔈 n (cliffordConj (f (ρ • 𝔢 ω)) * g (ρ • 𝔢 ω)) := by
  have h1 := continuous_sphere_of_continuousOn hf hρ
  have h2 := continuous_sphere_of_continuousOn hg hρ
  refine (continuous_const (y := ρ ^ n)).smul ?_
  have e : ∀ ω : unitSphere (n + 1), 𝔈 n (cliffordConj (f (ρ • 𝔢 ω)) * g (ρ • 𝔢 ω)) =
      cliffordMulCoord n (cliffordConjCoord n (𝔈 n (f (ρ • 𝔢 ω)))) (𝔈 n (g (ρ • 𝔢 ω))) :=
    fun ω => by rw [cliffordConjCoord_apply, cliffordMulCoord_apply]
  have h3 : Continuous fun ω : unitSphere (n + 1) =>
      cliffordMulCoord n (cliffordConjCoord n (𝔈 n (f (ρ • 𝔢 ω)))) :=
    (cliffordMulCoord n).continuous.comp ((cliffordConjCoord n).continuous.comp h1)
  exact (h3.clm_apply h2).congr fun ω => (e ω).symm

theorem integrable_sphere_conj_mul (hρ : ρ ∈ Ico 0 R)
    (hf : ContinuousOn (fun x => 𝔈 n (f x)) (euclideanBall 0 R))
    (hg : ContinuousOn (fun x => 𝔈 n (g x)) (euclideanBall 0 R)) :
    Integrable (fun ω : unitSphere (n + 1) =>
      ρ ^ n • 𝔈 n (cliffordConj (f (ρ • 𝔢 ω)) * g (ρ • 𝔢 ω))) (sphereMeasure (n + 1)) :=
  integrable_sphereMeasure_of_continuous (continuous_sphere_conj_mul hρ hf hg)

theorem ckBallSphereInner_add_left (hρ : ρ ∈ Ico 0 R)
    (hf : ContinuousOn (fun x => 𝔈 n (f x)) (euclideanBall 0 R))
    (hf' : ContinuousOn (fun x => 𝔈 n (f' x)) (euclideanBall 0 R))
    (hg : ContinuousOn (fun x => 𝔈 n (g x)) (euclideanBall 0 R)) :
    ckBallSphereInner (fun x => f x + f' x) g ρ = ckBallSphereInner f g ρ + ckBallSphereInner f' g ρ := by
  unfold ckBallSphereInner
  rw [← integral_add (integrable_sphere_conj_mul hρ hf hg) (integrable_sphere_conj_mul hρ hf' hg)]
  congr 1
  funext ω
  rw [map_add, add_mul, map_add, smul_add]

theorem ckBallSphereInner_smul_left (r : ℝ) :
    ckBallSphereInner (fun x => r • f x) g ρ = r • ckBallSphereInner f g ρ := by
  unfold ckBallSphereInner
  rw [← integral_smul]
  congr 1
  funext ω
  rw [map_smul, smul_mul_assoc, map_smul, smul_comm]

theorem ckBallSphereInner_mul_conj_left (a : EuclideanCliffordAlgebra n) (hρ : ρ ∈ Ico 0 R)
    (hf : ContinuousOn (fun x => 𝔈 n (f x)) (euclideanBall 0 R))
    (hg : ContinuousOn (fun x => 𝔈 n (g x)) (euclideanBall 0 R)) :
    ckBallSphereInner (fun x => f x * cliffordConj a) g ρ =
      cliffordMulCoord n (𝔈 n a) (ckBallSphereInner f g ρ) := by
  unfold ckBallSphereInner
  rw [← ContinuousLinearMap.integral_comp_comm _ (integrable_sphere_conj_mul hρ hf hg)]
  congr 1
  funext ω
  rw [map_smul, cliffordMulCoord_apply, cliffordConj_mul, cliffordConj_cliffordConj, mul_assoc]

theorem ckBallSphereInner_comm (hρ : ρ ∈ Ico 0 R)
    (hf : ContinuousOn (fun x => 𝔈 n (f x)) (euclideanBall 0 R))
    (hg : ContinuousOn (fun x => 𝔈 n (g x)) (euclideanBall 0 R)) :
    ckBallSphereInner g f ρ = cliffordConjCoord n (ckBallSphereInner f g ρ) := by
  unfold ckBallSphereInner
  rw [← ContinuousLinearMap.integral_comp_comm _ (integrable_sphere_conj_mul hρ hf hg)]
  congr 1
  funext ω
  rw [map_smul, cliffordConjCoord_apply, cliffordConj_mul, cliffordConj_cliffordConj]

theorem ckBallSphereInner_congr_left (hρ : ρ ∈ Ico 0 R) (hff' : EqOn f f' (euclideanBall 0 R)) :
    ckBallSphereInner f g ρ = ckBallSphereInner f' g ρ := by
  unfold ckBallSphereInner
  congr 1
  funext ω
  have hm : ρ • 𝔢 ω ∈ euclideanBall (0 : EuclideanPoint (n + 1)) R := by
    change euclideanNorm (ρ • 𝔢 ω - 0) < R
    rw [sub_zero, euclideanNorm_smul_euclideanSpaceEquiv hρ.1]
    exact hρ.2
  rw [hff' hm]

theorem ckBallSphereInner_congr_right (hρ : ρ ∈ Ico 0 R) (hff' : EqOn f f' (euclideanBall 0 R)) :
    ckBallSphereInner g f ρ = ckBallSphereInner g f' ρ := by
  unfold ckBallSphereInner
  congr 1
  funext ω
  have hm : ρ • 𝔢 ω ∈ euclideanBall (0 : EuclideanPoint (n + 1)) R := by
    change euclideanNorm (ρ • 𝔢 ω - 0) < R
    rw [sub_zero, euclideanNorm_smul_euclideanSpaceEquiv hρ.1]
    exact hρ.2
  rw [hff' hm]

theorem ckBallSphereNormSq_congr (hρ : ρ ∈ Ico 0 R) (hff' : EqOn f f' (euclideanBall 0 R)) :
    ckBallSphereNormSq f ρ = ckBallSphereNormSq f' ρ := by
  unfold ckBallSphereNormSq
  congr 1
  funext ω
  have hm : ρ • 𝔢 ω ∈ euclideanBall (0 : EuclideanPoint (n + 1)) R := by
    change euclideanNorm (ρ • 𝔢 ω - 0) < R
    rw [sub_zero, euclideanNorm_smul_euclideanSpaceEquiv hρ.1]
    exact hρ.2
  rw [hff' hm]

end SpherePairing

/-! ## `ML²(∂B_R; A)` as a Hilbert `A`-module -/

theorem IsCKSzego.congr {R : ℝ} {f g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : IsCKSzego R f) (h : EqOn f g (euclideanBall 0 R)) : IsCKSzego R g := by
  have hB := isOpen_euclideanBall (0 : EuclideanPoint (n + 1)) R
  refine ⟨⟨hf.1.1.congr fun x hx => by rw [h hx], fun x hx => ?_⟩, ?_⟩
  · rw [← ckPointDirac_eq_of_eventuallyEq (Filter.eventually_of_mem (hB.mem_nhds hx)
      fun y hy => h hy)]
    exact hf.1.2 hx
  · obtain ⟨M, hM⟩ := hf.2
    refine ⟨M, ?_⟩
    rintro _ ⟨ρ, hρ, rfl⟩
    rw [← ckBallSphereNormSq_congr ⟨hρ.1.le, hρ.2⟩ h]
    exact hM ⟨ρ, hρ, rfl⟩

theorem isCKSzego_zero {R : ℝ} : IsCKSzego R (fun _ => (0 : EuclideanCliffordAlgebra n)) := by
  refine ⟨⟨?_, fun x _ => ?_⟩, ⟨0, ?_⟩⟩
  · simp only [map_zero]; exact contDiffOn_const
  · simp [ckPointDirac, ckPartial]
  · rintro _ ⟨ρ, -, rfl⟩
    simp [ckBallSphereNormSq, show CliffordSelf.ofCl (0 : EuclideanCliffordAlgebra n) = 0 from rfl]

/-- `ML²(∂B_R; A)`, its elements vanishing off `B_R`. -/
def ckSzegoSubmodule (R : ℝ) : Submodule ℝ (EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n) where
  carrier := {f | IsCKSzego R f ∧ ∀ x ∉ euclideanBall 0 R, f x = 0}
  add_mem' {f g} hf hg := by
    refine ⟨?_, fun x hx => by simp [hf.2 x hx, hg.2 x hx]⟩
    have h := hf.1.add_mul_const hg.1 1
    simp only [mul_one] at h
    exact h
  zero_mem' := ⟨isCKSzego_zero, fun _ _ => rfl⟩
  smul_mem' r f hf := by
    refine ⟨?_, fun x hx => by simp [hf.2 x hx]⟩
    have h := (isCKSzego_zero (R := R)).add_mul_const hf.1 (algebraMap ℝ _ r)
    have e : (fun x => (0 : EuclideanCliffordAlgebra n) + f x * algebraMap ℝ _ r) = r • f :=
      funext fun x => by rw [zero_add, Pi.smul_apply, Algebra.smul_def, Algebra.commutes]
    rwa [e] at h

variable (n) in
/-- **`ML²(∂B_R; A)`** [DB78, Definition 4.1], as a type. -/
def CKSzegoSpace (R : ℝ) : Type := ckSzegoSubmodule (n := n) R

namespace CKSzegoSpace

variable {R : ℝ}

instance : AddCommGroup (CKSzegoSpace n R) := inferInstanceAs (AddCommGroup (ckSzegoSubmodule R))

instance : Module ℝ (CKSzegoSpace n R) := inferInstanceAs (Module ℝ (ckSzegoSubmodule R))

/-- The function of an element. -/
def val (f : CKSzegoSpace n R) : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n :=
  Subtype.val (show ckSzegoSubmodule R from f)

theorem val_mem (f : CKSzegoSpace n R) : IsCKSzego R f.val :=
  (show ckSzegoSubmodule R from f).2.1

theorem val_eq_zero (f : CKSzegoSpace n R) {x : EuclideanPoint (n + 1)}
    (hx : x ∉ euclideanBall 0 R) : f.val x = 0 :=
  (show ckSzegoSubmodule R from f).2.2 x hx

theorem val_injective : Function.Injective (val : CKSzegoSpace n R → _) :=
  fun f g h => Subtype.val_injective (a₁ := (show ckSzegoSubmodule R from f))
    (a₂ := (show ckSzegoSubmodule R from g)) h

theorem val_add (f g : CKSzegoSpace n R) : (f + g).val = fun x => f.val x + g.val x := rfl

theorem val_sub (f g : CKSzegoSpace n R) : (f - g).val = fun x => f.val x - g.val x := rfl

theorem val_smul (r : ℝ) (f : CKSzegoSpace n R) : (r • f).val = fun x => r • f.val x := rfl

theorem val_zero : (0 : CKSzegoSpace n R).val = fun _ => 0 := rfl

/-- The element of a function of `ML²(∂B_R; A)` vanishing off `B_R`. -/
def mk (f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n) (hf : IsCKSzego R f)
    (h0 : ∀ x ∉ euclideanBall 0 R, f x = 0) : CKSzegoSpace n R :=
  show ckSzegoSubmodule R from ⟨f, hf, h0⟩

theorem val_mk (f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n) (hf : IsCKSzego R f)
    (h0 : ∀ x ∉ euclideanBall 0 R, f x = 0) : (mk f hf h0).val = f := rfl

/-- The element agreeing with a function of `ML²(∂B_R; A)` in `B_R`. -/
def ofFun (f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n) (hf : IsCKSzego R f) :
    CKSzegoSpace n R :=
  mk ((euclideanBall 0 R).indicator f)
    (hf.congr fun _ hx => (indicator_of_mem hx f).symm) fun _ hx => indicator_of_notMem hx f

theorem ofFun_eqOn (f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n) (hf : IsCKSzego R f) :
    EqOn (ofFun f hf).val f (euclideanBall 0 R) := fun _ hx => indicator_of_mem hx f

/-- **The left `A`-action `a · f = f ā`**. -/
instance : SMul (EuclideanCliffordAlgebra n) (CKSzegoSpace n R) :=
  ⟨fun a f => mk (fun x => f.val x * cliffordConj a)
    (by simpa only [zero_add] using (isCKSzego_zero (R := R)).add_mul_const f.val_mem (cliffordConj a))
    fun x hx => by simp [f.val_eq_zero hx]⟩

theorem val_cliffordSmul (a : EuclideanCliffordAlgebra n) (f : CKSzegoSpace n R) :
    (a • f).val = fun x => f.val x * cliffordConj a := rfl

instance : Module (EuclideanCliffordAlgebra n) (CKSzegoSpace n R) where
  one_smul f := val_injective (by rw [val_cliffordSmul, cliffordConj_one]; simp)
  mul_smul a b f := val_injective (by
    simp only [val_cliffordSmul, cliffordConj_mul, mul_assoc])
  smul_zero a := val_injective (by
    rw [val_cliffordSmul]; funext x; exact zero_mul _)
  smul_add a f g := val_injective (by
    simp only [val_cliffordSmul, val_add, add_mul])
  add_smul a b f := val_injective (by
    simp only [val_cliffordSmul, val_add, map_add, mul_add])
  zero_smul f := val_injective (by
    simp only [val_cliffordSmul, map_zero, mul_zero]; rfl)

instance : IsScalarTower ℝ (EuclideanCliffordAlgebra n) (CKSzegoSpace n R) where
  smul_assoc r a f := val_injective (by
    simp only [val_cliffordSmul, val_smul, map_smul]
    funext x
    rw [mul_smul_comm])

end CKSzegoSpace

theorem cliffordTrace_cliffordConj (a : EuclideanCliffordAlgebra n) :
    cliffordTrace n (cliffordConj a) = cliffordTrace n a := by
  have h1 := cliffordTrace_mul_eq_cliffordInnerZero (cliffordConj a) 1
  have h2 := cliffordTrace_mul_eq_cliffordInnerZero 1 a
  rw [mul_one, cliffordConj_cliffordConj] at h1
  rw [one_mul, cliffordConj_one] at h2
  rw [h1, h2, cliffordInnerZero_comm]

theorem ckSzegoNormSq_congr {R : ℝ} {f g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (h : EqOn f g (euclideanBall 0 R)) : ckSzegoNormSq R f = ckSzegoNormSq R g := by
  unfold ckSzegoNormSq
  congr 1
  refine image_congr fun ρ hρ => ckBallSphereNormSq_congr ⟨hρ.1.le, hρ.2⟩ h

namespace CKSzegoSpace

variable {R : ℝ} [hn : Fact (1 ≤ n)] [hR : Fact (0 < R)]

/-- **`(f, g)_{2,R} = lim_{r → R} (f, g)_{2,r}`**, in coordinates [DB78, Theorem 4.2 (ii)]. -/
def szegoInner (f g : CKSzegoSpace n R) : EuclideanCliffordCoordinates n :=
  limUnder (𝓝[<] R) (ckBallSphereInner f.val g.val)

theorem tendsto_szegoInner (f g : CKSzegoSpace n R) :
    Tendsto (ckBallSphereInner f.val g.val) (𝓝[<] R) (𝓝 (szegoInner f g)) :=
  tendsto_nhds_limUnder (exists_tendsto_ckBallSphereInner hn.out hR.out f.val_mem g.val_mem)

theorem eventually_Ioo : ∀ᶠ ρ in 𝓝[<] R, ρ ∈ Ioo 0 R := Ioo_mem_nhdsLT hR.out

theorem szegoInner_add_left (f f' g : CKSzegoSpace n R) :
    szegoInner (f + f') g = szegoInner f g + szegoInner f' g :=
  tendsto_nhds_unique (tendsto_szegoInner _ _) <|
    ((tendsto_szegoInner f g).add (tendsto_szegoInner f' g)).congr' <| eventually_Ioo.mono
      fun _ hρ => (ckBallSphereInner_add_left ⟨hρ.1.le, hρ.2⟩ f.val_mem.1.1.continuousOn
        f'.val_mem.1.1.continuousOn g.val_mem.1.1.continuousOn).symm

theorem szegoInner_smul_left (r : ℝ) (f g : CKSzegoSpace n R) :
    szegoInner (r • f) g = r • szegoInner f g :=
  tendsto_nhds_unique (tendsto_szegoInner _ _) <|
    ((tendsto_szegoInner f g).const_smul r).congr' <| Eventually.of_forall
      fun _ => (ckBallSphereInner_smul_left r).symm

theorem szegoInner_cliffordSmul_left (a : EuclideanCliffordAlgebra n) (f g : CKSzegoSpace n R) :
    szegoInner (a • f) g = cliffordMulCoord n (𝔈 n a) (szegoInner f g) :=
  tendsto_nhds_unique (tendsto_szegoInner _ _) <|
    (((cliffordMulCoord n (𝔈 n a)).continuous.tendsto _).comp (tendsto_szegoInner f g)).congr' <|
      eventually_Ioo.mono fun _ hρ => (ckBallSphereInner_mul_conj_left a ⟨hρ.1.le, hρ.2⟩
        f.val_mem.1.1.continuousOn g.val_mem.1.1.continuousOn).symm

theorem szegoInner_comm (f g : CKSzegoSpace n R) :
    szegoInner g f = cliffordConjCoord n (szegoInner f g) :=
  tendsto_nhds_unique (tendsto_szegoInner _ _) <|
    (((cliffordConjCoord n).continuous.tendsto _).comp (tendsto_szegoInner f g)).congr' <|
      eventually_Ioo.mono fun _ hρ => (ckBallSphereInner_comm ⟨hρ.1.le, hρ.2⟩
        f.val_mem.1.1.continuousOn g.val_mem.1.1.continuousOn).symm

theorem cliffordTrace_szegoInner_self (f : CKSzegoSpace n R) :
    cliffordTrace n ((𝔈 n).symm (szegoInner f f)) = ckSzegoNormSq R f.val := by
  have hc : Continuous fun v : EuclideanCliffordCoordinates n => cliffordTrace n ((𝔈 n).symm v) :=
    (LinearMap.continuous_of_finiteDimensional ((cliffordTrace n).comp (𝔈 n).symm.toLinearMap))
  exact tendsto_nhds_unique ((hc.tendsto _).comp (tendsto_szegoInner f f))
    (tendsto_cliffordTrace_ckBallSphereInner_self hn.out hR.out f.val_mem)

/-- `τ (f, g)_{2,R}`, a real inner product. -/
instance instCore : InnerProductSpace.Core ℝ (CKSzegoSpace n R) where
  inner f g := cliffordTrace n ((𝔈 n).symm (szegoInner f g))
  conj_inner_symm f g := by
    simp only [starRingEnd_apply, star_trivial]
    rw [szegoInner_comm f g]
    have e : (𝔈 n).symm (cliffordConjCoord n (szegoInner f g)) =
        cliffordConj ((𝔈 n).symm (szegoInner f g)) := by
      conv_lhs => rw [← LinearEquiv.apply_symm_apply (𝔈 n) (szegoInner f g)]
      rw [cliffordConjCoord_apply, LinearEquiv.symm_apply_apply]
    rw [e, cliffordTrace_cliffordConj]
  re_inner_nonneg f := by
    simp only [RCLike.re_to_real]
    rw [cliffordTrace_szegoInner_self]
    exact ckSzegoNormSq_nonneg hR.out f.val_mem
  add_left f f' g := by
    rw [szegoInner_add_left, map_add, map_add]
  smul_left f g r := by
    simp only [starRingEnd_apply, star_trivial]
    rw [szegoInner_smul_left, map_smul, map_smul, smul_eq_mul]
  definite f h := by
    have h1 : ckSzegoNormSq R f.val = 0 := by
      have h2 : cliffordTrace n ((𝔈 n).symm (szegoInner f f)) = 0 := h
      rwa [cliffordTrace_szegoInner_self] at h2
    have h3 := (ckSzegoNormSq_eq_zero_iff hn.out hR.out f.val_mem).1 h1
    refine val_injective (funext fun x => ?_)
    by_cases hx : x ∈ euclideanBall 0 R
    · exact h3 hx
    · exact f.val_eq_zero hx

instance : NormedAddCommGroup (CKSzegoSpace n R) :=
  InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)

instance : InnerProductSpace ℝ (CKSzegoSpace n R) := InnerProductSpace.ofCore _

theorem inner_eq (f g : CKSzegoSpace n R) :
    inner ℝ f g = cliffordTrace n ((𝔈 n).symm (szegoInner f g)) := rfl

theorem norm_eq (f : CKSzegoSpace n R) : ‖f‖ = √(ckSzegoNormSq R f.val) := by
  rw [norm_eq_sqrt_real_inner, inner_eq, cliffordTrace_szegoInner_self]

/-- **[DB78, Theorem 4.3]**: `ML²(∂B_R; A)` is complete. -/
instance : CompleteSpace (CKSzegoSpace n R) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  obtain ⟨f, hf, hlim⟩ := exists_tendsto_ckSzegoNormSq hn.out hR.out
    (F := fun i => (u i).val) (fun i => (u i).val_mem) fun ε hε => by
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hu (√ε) (Real.sqrt_pos.2 hε)
      refine ⟨N, fun r hr s hs => ?_⟩
      have := hN r hr s hs
      rw [dist_eq_norm, norm_eq, val_sub] at this
      have h0 := ckSzegoNormSq_nonneg hR.out ((u r).val_mem.sub (u s).val_mem)
      rwa [Real.sqrt_lt_sqrt_iff h0] at this
  refine ⟨ofFun f hf, tendsto_iff_norm_sub_tendsto_zero.2 ?_⟩
  have h := (Real.continuous_sqrt.tendsto 0).comp hlim
  rw [Real.sqrt_zero] at h
  refine h.congr fun i => ?_
  simp only [Function.comp_apply]
  rw [norm_sub_rev, norm_eq, val_sub]
  exact congrArg Real.sqrt (ckSzegoNormSq_congr fun x hx => by rw [ofFun_eqOn f hf hx])

/-- **`(f, g)_{2,R}`**, `A`-valued, left-linear for `a · f = f ā`. -/
def cliffordInner (f g : CKSzegoSpace n R) : EuclideanCliffordAlgebra n :=
  (𝔈 n).symm (szegoInner f g)

/-- **`ML²(∂B_R; A)` is a Hilbert `A`-module** [DB78, Theorem 4.3]. -/
theorem isCliffordInner : IsCliffordInner (cliffordInner (n := n) (R := R)) where
  add_left f f' g := by simp only [cliffordInner, szegoInner_add_left, map_add]
  smul_left a f g := by
    simp only [cliffordInner, szegoInner_cliffordSmul_left]
    conv_lhs => rw [← LinearEquiv.apply_symm_apply (𝔈 n) (szegoInner f g)]
    rw [cliffordMulCoord_apply, LinearEquiv.symm_apply_apply]
  trace_eq_inner f g := rfl

theorem cliffordInner_comm (f g : CKSzegoSpace n R) :
    cliffordInner g f = cliffordConj (cliffordInner f g) := by
  simp only [cliffordInner, szegoInner_comm f g]
  conv_lhs => rw [← LinearEquiv.apply_symm_apply (𝔈 n) (szegoInner f g)]
  rw [cliffordConjCoord_apply, LinearEquiv.symm_apply_apply]

/-- Evaluation at `t ∈ B_R`, bounded by [DB78, Theorem 4.1]. -/
def evalCLM (t : EuclideanPoint (n + 1)) (ht : t ∈ euclideanBall 0 R) :
    CKSzegoSpace n R →L[ℝ] CliffordSelf n :=
  LinearMap.mkContinuousOfExistsBound
    { toFun := fun f => CliffordSelf.ofCl (f.val t)
      map_add' := fun f g => by rw [val_add]; rfl
      map_smul' := fun r f => by rw [val_smul, RingHom.id_apply]; rfl }
    (by
      obtain ⟨C, -, hC⟩ := exists_norm_apply_le_ckSzegoNorm hn.out ht
      exact ⟨C, fun f => by rw [norm_eq]; exact hC f.val f.val_mem⟩)

/-- `f ↦ \overline{f(t)}`, left `A`-linear for `a · f = f ā`. -/
def evalConj (t : EuclideanPoint (n + 1)) :
    CKSzegoSpace n R →ₗ[EuclideanCliffordAlgebra n] EuclideanCliffordAlgebra n where
  toFun f := cliffordConj (f.val t)
  map_add' f g := by rw [val_add]; exact map_add _ _ _
  map_smul' a f := by
    rw [val_cliffordSmul, RingHom.id_apply, smul_eq_mul]
    show cliffordConj (f.val t * cliffordConj a) = a * cliffordConj (f.val t)
    rw [cliffordConj_mul, cliffordConj_cliffordConj]

theorem continuous_traceFunctional_evalConj (t : EuclideanPoint (n + 1))
    (ht : t ∈ euclideanBall 0 R) :
    Continuous (traceFunctional ∅ (evalConj (n := n) (R := R) t)) := by
  have h : (traceFunctional ∅ (evalConj (n := n) (R := R) t) : CKSzegoSpace n R → ℝ) =
      fun f => cliffordSelfTrace (cliffordSelfConj n (evalCLM (n := n) (R := R) t ht f)) :=
    funext fun f => by
      rw [traceFunctional_apply, euclideanCliffordMonomial_empty, one_mul]
      rfl
  rw [h]
  exact cliffordSelfTrace.continuous.comp ((cliffordSelfConj n).continuous.comp
    (evalCLM (n := n) (R := R) t ht).continuous)

/-- **The reproducing element** [DB78, Theorem 4.3]: some `g_t` with `f(t) = (g_t, f)_{2,R}`. -/
theorem exists_reproducing (t : EuclideanPoint (n + 1)) (ht : t ∈ euclideanBall 0 R) :
    ∃ g : CKSzegoSpace n R, ∀ f : CKSzegoSpace n R, f.val t = cliffordInner g f := by
  obtain ⟨g, hg⟩ := exists_eq_cliffordInner (isCliffordInner (n := n) (R := R))
    (evalConj t) (continuous_traceFunctional_evalConj t ht)
  refine ⟨g, fun f => ?_⟩
  have h := hg f
  rw [cliffordInner_comm f g, ← h]
  exact (cliffordConj_cliffordConj _).symm

end CKSzegoSpace

/-- **[DB78, Theorem 4.3], p. 575**: `ML²(∂B_R; A)` is a right Hilbert `A`-module with reproducing
kernel: complete, with `K(·, t) ∈ ML²(∂B_R; A)` and `f(t) = (K(·, t), f)_{2,R}`, `n ≥ 1`. -/
theorem exists_ckSzegoKernel (hn : 1 ≤ n) {R : ℝ} (hR : 0 < R) :
    ∃ K : EuclideanPoint (n + 1) → EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n,
      (∀ t ∈ euclideanBall 0 R, IsCKSzego R (fun x => K x t)) ∧
      ∀ (f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n), IsCKSzego R f →
        ∀ t ∈ euclideanBall 0 R,
        Tendsto (ckBallSphereInner (fun x => K x t) f) (𝓝[<] R) (𝓝 (𝔈 n (f t))) := by
  have : Fact (1 ≤ n) := ⟨hn⟩
  have : Fact (0 < R) := ⟨hR⟩
  classical
  choose! g hg using fun t (ht : t ∈ euclideanBall (0 : EuclideanPoint (n + 1)) R) =>
    CKSzegoSpace.exists_reproducing (n := n) (R := R) t ht
  refine ⟨fun x t => (g t).val x, fun t _ => (g t).val_mem, fun f hf t ht => ?_⟩
  set F := CKSzegoSpace.ofFun f hf
  have h := CKSzegoSpace.tendsto_szegoInner (g t) F
  have hFt : F.val t = f t := CKSzegoSpace.ofFun_eqOn f hf ht
  have hval : 𝔈 n (f t) = CKSzegoSpace.szegoInner (g t) F := by
    rw [← hFt, hg t ht F, CKSzegoSpace.cliffordInner, LinearEquiv.apply_symm_apply]
  rw [hval]
  refine h.congr' (CKSzegoSpace.eventually_Ioo.mono fun ρ hρ => ?_)
  exact ckBallSphereInner_congr_right ⟨hρ.1.le, hρ.2⟩ (CKSzegoSpace.ofFun_eqOn f hf)

end CliffordAnalysis
