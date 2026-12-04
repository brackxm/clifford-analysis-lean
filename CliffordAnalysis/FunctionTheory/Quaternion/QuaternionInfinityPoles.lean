/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.Quaternion.QuaternionInfinityLaurent

/-!
# The point `∞` as a non-`(k)`-monogenic point; the residue at `∞`

[Bra78, §§2–4]: Definition 2.1 read through dilated annuli (`isQuaternionMonogenicAtInfinity_iff`),
the isolated non-left-`(k)`-monogenic point `∞` (Definition 3.1,
`IsQuaternionIsolatedInfinity`), its poles of the first and the second kind and its essential
case (Definitions 3.2–3.4), the residue `Res(∞) = −Res(0)` on a large sphere (Definition 4.1,
`quaternionResidueInfinity`) and the residue theorem `∑ Res(a_s) + Res(∞) = 0` (Theorem 4.1,
`sum_quaternionResidue_add_quaternionResidueInfinity`), from the residue theorem on a ball
[Bra76b, Theorem 7.3].

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric
open scoped ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis

local notation "ℍ" => Quaternion ℝ

/-! ## Definition 2.1 through dilated annuli -/

theorem euclideanNorm_smul_of_pos {r : ℝ} (hr : 0 < r) (y : EuclideanPoint 4) :
    euclideanNorm (r • y) = r * euclideanNorm y := by
  rw [euclideanNorm_smul, abs_of_pos hr]

/-- `r • y ∈ B(0, b) ∖ B̄(0, a)`: `y = x/r` with `x` in the annulus. -/
theorem smul_mem_euclideanAnnulus_iff {r a b : ℝ} {y : EuclideanPoint 4} (hr : 0 < r) :
    r • y ∈ euclideanAnnulus (0 : EuclideanPoint 4) a b ↔
      a < r * euclideanNorm y ∧ r * euclideanNorm y < b := by
  show a < euclideanNorm (r • y - 0) ∧ euclideanNorm (r • y - 0) < b ↔ _
  rw [sub_zero, euclideanNorm_smul_of_pos hr]

/-- **A limit at infinity through dilated annuli**: `F(y) → L` as `|y| → ∞` iff
`F(x/r) → L` as `r → 0+`, uniformly for `x` in an annulus `a < |x| < b`. -/
theorem tendsto_comap_iff_tendstoUniformlyOn {F : EuclideanPoint 4 → ℍ} {L : ℍ} {a b : ℝ}
    (ha : 0 < a) (hab : a < b) :
    Tendsto F (comap euclideanNorm atTop) (𝓝 L) ↔
      TendstoUniformlyOn (fun r x => F (r⁻¹ • x)) (fun _ => L) (𝓝[>] (0 : ℝ))
        (euclideanAnnulus (0 : EuclideanPoint 4) a b) := by
  rw [Metric.tendstoUniformlyOn_iff, Metric.tendsto_nhds]
  constructor
  · intro h ε hε
    obtain ⟨T, hT⟩ := eventually_atTop.1 (Filter.eventually_comap.1 (h ε hε))
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < a / (|T| + 1) by positivity)] with r hr x hx
    have hr0 := hr.1
    have hx1 : a < euclideanNorm x := by have := hx.1; rwa [sub_zero] at this
    rw [dist_comm]
    refine hT (euclideanNorm (r⁻¹ • x)) ?_ _ rfl
    rw [euclideanNorm_smul_of_pos (inv_pos.2 hr0)]
    have h1 : r * (|T| + 1) < a := by rw [← lt_div_iff₀ (by positivity)]; exact hr.2
    rw [inv_mul_eq_div, le_div_iff₀ hr0]
    nlinarith [le_abs_self T]
  · intro h ε hε
    obtain ⟨δ, hδ, hδh⟩ := Metric.eventually_nhds_iff.1
      (eventually_nhdsWithin_iff.1 (h ε hε))
    set c := (a + b) / 2
    have hac : a < c := by simp only [c]; linarith
    have hcb : c < b := by simp only [c]; linarith
    have hc0 : 0 < c := lt_trans ha hac
    refine Filter.eventually_comap.2 (eventually_atTop.2 ⟨c / δ + 1, fun t ht y hy => ?_⟩)
    have ht0 : 0 < t := lt_of_lt_of_le (add_pos (div_pos hc0 hδ) one_pos) ht
    set r := c / t
    have hr0 : 0 < r := div_pos hc0 ht0
    have hrδ : r < δ := by
      simp only [r]; rw [div_lt_iff₀ ht0]
      have := (div_lt_iff₀ hδ).1 (show c / δ < t by linarith)
      linarith
    have hx : r • y ∈ euclideanAnnulus (0 : EuclideanPoint 4) a b := by
      rw [smul_mem_euclideanAnnulus_iff hr0, hy]
      simp only [r]; rw [div_mul_cancel₀ _ ht0.ne']; exact ⟨hac, hcb⟩
    have := hδh (show dist r 0 < δ by rw [Real.dist_eq, sub_zero, abs_of_pos hr0]; exact hrδ)
      (show r ∈ Ioi (0 : ℝ) from hr0) (r • y) hx
    rwa [inv_smul_smul₀ hr0.ne', dist_comm] at this

/-- **[Bra78, Definition 2.1]**, as the paper states it: `∞` is a left-`(k)`-monogenic point of `f`
with value `c` iff there are `ε > 0` and `0 < a < b` such that `f` is left-`(k)`-monogenic at the
points `x/r`, `x ∈ B(0, b) ∖ B̄(0, a)`, `0 < r < ε`, and `f(x/r) → c`, `((x/r)₀)ʲ Dʲf(x/r) → 0`,
`1 ≤ j < k`, as `r → 0+`, uniformly in `x` in the annulus. -/
theorem isQuaternionMonogenicAtInfinity_iff {k : ℕ} {f : EuclideanPoint 4 → ℍ} {c : ℍ} :
    IsQuaternionMonogenicAtInfinity k f c ↔ ∃ ε : ℝ, 0 < ε ∧ ∃ a b : ℝ, 0 < a ∧ a < b ∧
      (∀ r ∈ Ioo 0 ε, ContDiffOn ℝ k f {y | r • y ∈ euclideanAnnulus 0 a b} ∧
        EqOn (quaternionDirac^[k] f) 0 {y | r • y ∈ euclideanAnnulus 0 a b}) ∧
      TendstoUniformlyOn (fun r x => f (r⁻¹ • x)) (fun _ => c) (𝓝[>] (0 : ℝ))
        (euclideanAnnulus (0 : EuclideanPoint 4) a b) ∧
      ∀ j, 1 ≤ j → j < k → TendstoUniformlyOn
        (fun r x => ((r⁻¹ • x) 0) ^ j • (quaternionDirac^[j] f) (r⁻¹ • x)) (fun _ => 0) (𝓝[>] (0 : ℝ))
        (euclideanAnnulus (0 : EuclideanPoint 4) a b) := by
  constructor
  · rintro ⟨⟨R, hf, hD⟩, hlim, hlimj⟩
    set R₁ := max R 0
    have hR₁ : 0 < R₁ + 1 := by linarith [le_max_right R 0]
    refine ⟨(R₁ + 1)⁻¹, inv_pos.2 hR₁, 1, 2, one_pos, one_lt_two, fun r hr => ?_,
      (tendsto_comap_iff_tendstoUniformlyOn one_pos one_lt_two).1 hlim, fun j hj1 hjk =>
      (tendsto_comap_iff_tendstoUniformlyOn one_pos one_lt_two
        (F := fun y => (y 0) ^ j • (quaternionDirac^[j] f) y)).1 (hlimj j hj1 hjk)⟩
    have hsub : {y : EuclideanPoint 4 | r • y ∈ euclideanAnnulus 0 1 2} ⊆
        {x | R < euclideanNorm x} := fun y hy => by
      change r • y ∈ euclideanAnnulus 0 1 2 at hy
      rw [smul_mem_euclideanAnnulus_iff hr.1] at hy
      have h1 : r * (R₁ + 1) < 1 := by rw [← lt_div_iff₀ hR₁, one_div]; exact hr.2
      show R < euclideanNorm y
      nlinarith [le_max_left R 0, le_max_right R 0, hr.1]
    exact ⟨hf.mono hsub, hD.mono hsub⟩
  · rintro ⟨ε, hε, a, b, ha, hab, hmon, hlim, hlimj⟩
    -- every point beyond `a/ε` is some `x/r`
    have hpt : ∀ y : EuclideanPoint 4, a / ε < euclideanNorm y →
        ∃ r ∈ Ioo 0 ε, r • y ∈ euclideanAnnulus (0 : EuclideanPoint 4) a b := fun y hy => by
      have ht : 0 < euclideanNorm y := lt_trans (by positivity) hy
      have h1 : a / euclideanNorm y < ε := by
        rw [div_lt_iff₀ ht]; rw [div_lt_iff₀ hε] at hy; linarith
      have h2 : a / euclideanNorm y < b / euclideanNorm y := div_lt_div_of_pos_right hab ht
      set r := (a / euclideanNorm y + min ε (b / euclideanNorm y)) / 2
      have hlo : a / euclideanNorm y < r := by
        have := lt_min h1 h2; simp only [r]; linarith
      have hhi : r < min ε (b / euclideanNorm y) := by
        have := lt_min h1 h2; simp only [r]; linarith
      have hr0 : 0 < r := lt_trans (by positivity) hlo
      refine ⟨r, ⟨hr0, lt_of_lt_of_le hhi (min_le_left _ _)⟩, ?_⟩
      rw [smul_mem_euclideanAnnulus_iff hr0]
      exact ⟨(div_lt_iff₀ ht).1 hlo, (lt_div_iff₀ ht).1 (lt_of_lt_of_le hhi (min_le_right _ _))⟩
    have hopen : ∀ r : ℝ, 0 < r →
        IsOpen {y : EuclideanPoint 4 | r • y ∈ euclideanAnnulus 0 a b} := fun r hr => by
      have : {y : EuclideanPoint 4 | r • y ∈ euclideanAnnulus 0 a b} =
          {y | a < r * euclideanNorm y} ∩ {y | r * euclideanNorm y < b} := by
        ext y; exact smul_mem_euclideanAnnulus_iff hr
      rw [this]
      exact (isOpen_lt continuous_const (continuous_const.mul continuous_euclideanNorm)).inter
        (isOpen_lt (continuous_const.mul continuous_euclideanNorm) continuous_const)
    refine ⟨⟨a / ε, ?_, fun y hy => ?_⟩, (tendsto_comap_iff_tendstoUniformlyOn ha hab).2 hlim,
      fun j hj1 hjk => (tendsto_comap_iff_tendstoUniformlyOn ha hab
        (F := fun y => (y 0) ^ j • (quaternionDirac^[j] f) y)).2 (hlimj j hj1 hjk)⟩
    · refine contDiffOn_of_locally_contDiffOn fun y hy => ?_
      obtain ⟨r, hr, hry⟩ := hpt y hy
      exact ⟨_, hopen r hr.1, hry, (hmon r hr).1.mono inter_subset_right⟩
    · obtain ⟨r, hr, hry⟩ := hpt y hy
      exact (hmon r hr).2 hry

/-! ## `∞` as a non-`(k)`-monogenic point -/

/-- `f` is left-`(k)`-monogenic in the annuli `1/R < |x| < 1/r`, `0 < r < R`. -/
def IsQuaternionMonogenicNearInfinity (k : ℕ) (f : EuclideanPoint 4 → ℍ) (R : ℝ) : Prop :=
  0 < R ∧ ∀ r, 0 < r → r < R → ContDiffOn ℝ k f (euclideanAnnulus 0 R⁻¹ r⁻¹) ∧
    EqOn (quaternionDirac^[k] f) 0 (euclideanAnnulus 0 R⁻¹ r⁻¹)

/-- **[Bra78, Definition 3.1]**: `∞` is an isolated non-left-`(k)`-monogenic point of `f` iff it is
not a left-`(k)`-monogenic point of `f` and there is `R` with `f` left-`(k)`-monogenic in
`B(0, 1/r) ∖ B̄(0, 1/R)` however small `r > 0`. -/
def IsQuaternionIsolatedInfinity (k : ℕ) (f : EuclideanPoint 4 → ℍ) : Prop :=
  (¬ ∃ c, IsQuaternionMonogenicAtInfinity k f c) ∧ ∃ R, IsQuaternionMonogenicNearInfinity k f R

/-- The term of total degree `n` of the first series of `f` in `|x| < R₁`: the Taylor terms
`∑_{m} ∑_s ((x₀ᵐ/m!)/(n−m)!) z_s(x) ∂_s Dᵐ f₁(0)` of the Cauchy-type integral `f₁` of `f` over
`|u| = R₁`, as in [Bra76b, Theorem 3.1]. -/
def quaternionFirstSeriesTerm (k : ℕ) (f : EuclideanPoint 4 → ℍ) (R₁ : ℝ) (n : ℕ)
    (x : EuclideanPoint 4) : ℍ :=
  ∑ m ∈ Finset.range (min k (n + 1)), ∑ s : Fin (n - m) → Fin 3,
    (x 0 ^ m / m.factorial * ((n - m).factorial : ℝ)⁻¹) •
      (fueterProduct s x * quaternionPartialWord (Fin.succ ∘ s)
        (quaternionDirac^[m] (quaternionCauchyTypeIntegral k 0 R₁ fun j => quaternionDirac^[j] f)) 0)

/-- **[Bra78, Definition 3.2]**: the isolated non-left-`(k)`-monogenic point `∞` is a left-`(k)`-pole
of the first kind of order `p > 0` of `f` iff (i) the first series breaks off from `n > p`, and
(ii) in the second series the index `m` of `x₀ᵐ` stays below `n + 3`, `n` the degree in the
outer functions; on all spheres of the annulus. -/
def IsQuaternionPoleFirstKindInfinity (k : ℕ) (f : EuclideanPoint 4 → ℍ) (p : ℕ) : Prop :=
  0 < p ∧ IsQuaternionIsolatedInfinity k f ∧ ∃ R, IsQuaternionMonogenicNearInfinity k f R ∧
    ∀ ρ R₁, R⁻¹ < ρ → ρ < R₁ →
      (∀ n, p < n → ∀ x, quaternionFirstSeriesTerm k f R₁ n x = 0) ∧
      ∀ m < k, ∀ d, d + 3 ≤ m → ∀ x, x ≠ 0 → quaternionSecondSeriesTerm k f 0 ρ m d x = 0

/-- **[Bra78, Definition 3.3]**: the isolated non-left-`(k)`-monogenic point `∞` is essential iff
(i) the first series does not break off, and (ii) in the second series `m < n + 3`. -/
def IsQuaternionEssentialInfinity (k : ℕ) (f : EuclideanPoint 4 → ℍ) : Prop :=
  IsQuaternionIsolatedInfinity k f ∧ ∃ R, IsQuaternionMonogenicNearInfinity k f R ∧
    ∀ ρ R₁, R⁻¹ < ρ → ρ < R₁ →
      (∀ p, ∃ n, p < n ∧ ∃ x, quaternionFirstSeriesTerm k f R₁ n x ≠ 0) ∧
      ∀ m < k, ∀ d, d + 3 ≤ m → ∀ x, x ≠ 0 → quaternionSecondSeriesTerm k f 0 ρ m d x = 0

/-- **[Bra78, Definition 3.4]**: the isolated non-left-`(k)`-monogenic point `∞` is a left-`(k)`-pole
of the second kind iff the second series has terms with `m ≥ n + 3`. -/
def IsQuaternionPoleSecondKindInfinity (k : ℕ) (f : EuclideanPoint 4 → ℍ) : Prop :=
  IsQuaternionIsolatedInfinity k f ∧ ∃ R, IsQuaternionMonogenicNearInfinity k f R ∧
    ∀ ρ, R⁻¹ < ρ → ∃ m < k, ∃ d, d + 3 ≤ m ∧ ∃ x, x ≠ 0 ∧
      quaternionSecondSeriesTerm k f 0 ρ m d x ≠ 0

/-! ## The residue at `∞` -/

/-- **[Bra78, Definition 4.1]**: the residue at `∞` on the sphere `|x| = ρ`,
`Res(∞) = (1/ω₄) ∫_{∂B⁻} dσ_x ∑_{j<k} ((−x₀)ʲ/j!) Dʲf(x) = −Res(0)`, `∂B⁻` the sphere with the
opposite orientation. -/
def quaternionResidueInfinity (k : ℕ) (f : EuclideanPoint 4 → ℍ) (ρ : ℝ) : ℍ :=
  -quaternionResidue k f 0 ρ

/-- **`Res(∞) = −b₀^{(0)}`**: the first term of the second series about `0` is
`(x̄/ρ⁴) b₀^{(0)} = −(x̄/ρ⁴) Res(∞)`. -/
theorem neg_quaternionSecondSeriesTerm_zero_zero_infinity (k : ℕ) (f : EuclideanPoint 4 → ℍ) (ρ : ℝ)
    (x : EuclideanPoint 4) :
    -quaternionSecondSeriesTerm k f 0 ρ 0 0 x =
      (euclideanNormSq x ^ 2)⁻¹ • (star (quaternionPoint x) * -quaternionResidueInfinity k f ρ) := by
  rw [quaternionResidueInfinity, neg_neg]
  exact neg_quaternionSecondSeriesTerm_zero_zero k f ρ x

/-- **[Bra78, Theorem 4.1]** (the residue theorem with `∞`): if `f` is left-`(k)`-monogenic in
`ℝ⁴` minus finitely many points `a_s`, then `∑_s Res(a_s) + Res(∞) = 0`, the residues at the `a_s`
on all small spheres and `Res(∞)` on every sphere `|x| = R` with the `a_s` inside. -/
theorem sum_quaternionResidue_add_quaternionResidueInfinity {k : ℕ} {ι : Type*} (s : Finset ι)
    {a : ι → EuclideanPoint 4} (ha : InjOn a s) {f : EuclideanPoint 4 → ℍ}
    (hf : ContDiffOn ℝ k f (univ \ a '' s)) (hD : EqOn (quaternionDirac^[k] f) 0 (univ \ a '' s))
    {R : ℝ} (hR0 : 0 < R) (hR : ∀ j ∈ s, euclideanNorm (a j) < R) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ),
      ∑ j ∈ s, quaternionResidue k f (a j) ρ + quaternionResidueInfinity k f R = 0 := by
  have hin : ∀ j ∈ s, a j ∈ euclideanBall (0 : EuclideanPoint 4) R := fun j hj => by
    show euclideanNorm (a j - 0) < R
    rw [sub_zero]
    exact hR j hj
  have hU : IsOpen (univ \ a '' s) := by
    rw [← compl_eq_univ_sdiff]; exact (s.finite_toSet.image a).isClosed.isOpen_compl
  filter_upwards [quaternionBallFlux_eq_sum_quaternionResidue s hR0 ha hin hU
    (fun x hx => ⟨mem_univ x, hx.2⟩) hf hD] with ρ hρ
  rw [quaternionResidueInfinity, quaternionResidue, hρ, smul_smul,
    inv_mul_cancel₀ (by positivity), one_smul, add_neg_cancel]

end CliffordAnalysis
