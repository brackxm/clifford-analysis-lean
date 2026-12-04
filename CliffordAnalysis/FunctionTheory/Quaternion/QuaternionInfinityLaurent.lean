/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.Quaternion.QuaternionInfinity
public import CliffordAnalysis.FunctionTheory.Quaternion.QuaternionPrincipalPart

/-!
# The Laurent expansion at infinity

[Bra78, §2]: `∞` is a left-`(k)`-monogenic point of `f` (`IsQuaternionMonogenicAtInfinity`) when
`f` is left-`(k)`-monogenic outside a ball, `f → f(∞)` and `x₀ʲ Dʲf → 0`, `1 ≤ j < k`, as
`|x| → ∞`. Then, for `|x| > ρ` beyond that ball,
`f(x) = f(∞) − ∑ₙ ∑_{m < min(k, n+3)} ∑_s (x₀ᵐ/m!)(1/n!) Q_s(x) ∫_{|u|=ρ} z_s(u) dσ_u F_m(u)`
(Theorem 2.1, `hasSum_quaternion_infinity`), and a function left-`(k)`-monogenic in `ℝ⁴` and at
`∞` is constant (Theorem 2.2, Liouville, `eq_const_of_isQuaternionMonogenicAtInfinity`).

## The argument

On `ρ < |x| < 2ρ` Cauchy's formula gives `f = J − O`, `J` the Cauchy-type integral over
`|u| = 2ρ` and `O = ∑_m (x₀ᵐ/m!) O_m`, `O_m(x) = ∫_{|u|=ρ} g₁(u − x) dσ_u F_m(u)`; so
`I = J` inside `|x| < 2ρ` and `I = f + O` outside `|x| > ρ` is left-`(k)`-entire. Each `O_m` is the
series of [Bra76b, Theorem 2.2 (ii)] in the outer functions `Q_s`, homogeneous of degree `−3 − n`,
and `quaternionDirac_iterate_entire_eq_const_of_tendsto` gives `I = f(∞)` and the vanishing of the
terms with `m ≥ n + 3`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric
open scoped ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis

local notation "ℍ" => Quaternion ℝ
local notation "𝔢" => euclideanSpaceEquiv 4

/-- **`∞` is a left-`(k)`-monogenic point of `f`, with value `c`** [Bra78, Definition 2.1]: `f` is
left-`(k)`-monogenic in some `|x| > R`, and `f(x) → c`, `x₀ʲ Dʲf(x) → 0` for `1 ≤ j < k`, as
`|x| → ∞`. -/
def IsQuaternionMonogenicAtInfinity (k : ℕ) (f : EuclideanPoint 4 → ℍ) (c : ℍ) : Prop :=
  (∃ R, ContDiffOn ℝ k f {x | R < euclideanNorm x} ∧
      EqOn (quaternionDirac^[k] f) 0 {x | R < euclideanNorm x}) ∧
    Tendsto f (comap euclideanNorm atTop) (𝓝 c) ∧
    ∀ j, 1 ≤ j → j < k →
      Tendsto (fun x => (x 0) ^ j • (quaternionDirac^[j] f) x) (comap euclideanNorm atTop) (𝓝 0)

theorem euclideanNorm_sub_ge {x u : EuclideanPoint 4} :
    euclideanNorm x - euclideanNorm u ≤ euclideanNorm (u - x) := by
  have := euclideanNorm_add_le (u - x) (x - u)
  have h2 := euclideanNorm_add_le (x - u) u
  rw [sub_add_cancel] at h2
  rw [euclideanNorm_sub_comm] at h2
  linarith


/-- **The outer layers** `O_m(y) = ∫_{|u|=ρ} g₁(u − y) dσ_u F_m(u)` of `f` left-`(k)`-monogenic in
`|x| > R₀`, `R₀ < ρ`: smooth and left monogenic in `|y| > ρ`, bounded in `|y| ≥ 2ρ`, and the series
`∑ₙ (1/n!) ∑_s Q_s(y) ∫ z_s dσ F_m` there. -/
theorem quaternionOuterLayer_spec {k : ℕ} {R₀ ρ : ℝ} (hR₀ : 0 ≤ R₀) (hρ : R₀ < ρ)
    {f : EuclideanPoint 4 → ℍ} (hf : ContDiffOn ℝ k f {x | R₀ < euclideanNorm x})
    (hD : EqOn (quaternionDirac^[k] f) 0 {x | R₀ < euclideanNorm x}) (m : ℕ) :
    ContDiffOn ℝ ∞ (fun y => quaternionBallFlux 0 ρ (fun u => quaternionKernel 1 (u - y))
        (quaternionOuterData k (fun j => quaternionDirac^[j] f) m)) {y | ρ < euclideanNorm y} ∧
      EqOn (quaternionDirac fun y => quaternionBallFlux 0 ρ (fun u => quaternionKernel 1 (u - y))
        (quaternionOuterData k (fun j => quaternionDirac^[j] f) m)) 0 {y | ρ < euclideanNorm y} ∧
      (∃ C, ∀ y, 2 * ρ ≤ euclideanNorm y → ‖quaternionBallFlux 0 ρ
        (fun u => quaternionKernel 1 (u - y))
        (quaternionOuterData k (fun j => quaternionDirac^[j] f) m)‖ ≤ C) ∧
      ∀ y, ρ < euclideanNorm y → HasSum (fun n => (n.factorial : ℝ)⁻¹ • ∑ s : Fin n → Fin 3,
        quaternionOuterFunction s y * quaternionBallFlux 0 ρ (fueterProduct s)
          (quaternionOuterData k (fun j => quaternionDirac^[j] f) m))
        (quaternionBallFlux 0 ρ (fun u => quaternionKernel 1 (u - y))
          (quaternionOuterData k (fun j => quaternionDirac^[j] f) m)) := by
  have : CompactSpace (unitSphere 4) := isCompact_iff_compactSpace.1 (isCompact_sphere 0 1)
  set V₀ : Set (EuclideanPoint 4) := {x | R₀ < euclideanNorm x}
  have hV₀ : IsOpen V₀ := isOpen_euclideanNorm_gt R₀
  have hρ0 : 0 < ρ := lt_of_le_of_lt hR₀ hρ
  have hfs : ContDiffOn ℝ ∞ f V₀ := contDiffOn_of_quaternionDirac_iterate_eqOn_zero hV₀ hf hD
  set Fm := quaternionOuterData k (fun j => quaternionDirac^[j] f) m
  have hFc : Continuous fun u : unitSphere 4 => Fm ((0 : EuclideanPoint 4) + ρ • 𝔢 u) :=
    (contDiffOn_quaternionOuterData (m := m) hV₀ hfs).continuousOn.comp_continuous
      (continuous_sphere_point ρ) fun u => show R₀ < euclideanNorm _ by
        rw [euclideanNorm_zero_add_smul_sphere hρ0.le]; exact hρ
  have hO1 : (fun y => quaternionBallFlux 0 ρ (fun u => quaternionKernel 1 (u - y)) Fm) =
      quaternionCauchyTypeIntegral 1 0 ρ (fun _ => Fm) := by
    funext y; simp [quaternionCauchyTypeIntegral]
  have hWne : {y : EuclideanPoint 4 | ρ < euclideanNorm y} ⊆ {x | euclideanNorm (x - 0) ≠ ρ} :=
    fun y hy => by
      show euclideanNorm (y - 0) ≠ ρ; rw [sub_zero]; exact (ne_of_lt hy).symm
  have hspec := quaternionCauchyTypeIntegral_spec (k := 1) hρ0 (G := fun _ => Fm) fun _ _ => hFc
  refine ⟨?_, ?_, ?_, fun y hy => hasSum_quaternionBallFlux_quaternionKernel_one hρ0 hy hFc⟩
  · rw [hO1]; exact hspec.1.mono hWne
  · intro y hy; rw [hO1]; exact hspec.2 (hWne hy)
  · obtain ⟨Mψ, hMψ⟩ := isCompact_univ.exists_bound_of_continuousOn hFc.continuousOn
    refine ⟨ρ ^ 3 * ((2 * Real.pi ^ 2)⁻¹ * (ρ ^ 3)⁻¹) * Mψ * (sphereMeasure 4).real univ,
      fun y hy => norm_quaternionBallFlux_le hρ0.le (fun u => ?_) fun u => hMψ u (mem_univ _)⟩
    rw [norm_quaternionKernel_one]
    have hd : ρ ≤ euclideanNorm ((0 : EuclideanPoint 4) + ρ • 𝔢 u - y) := by
      have := euclideanNorm_sub_ge (x := y) (u := (0 : EuclideanPoint 4) + ρ • 𝔢 u)
      rw [euclideanNorm_zero_add_smul_sphere hρ0.le] at this
      linarith
    gcongr

/-- **The decomposition outside a ball**: for `f` left-`(k)`-monogenic in `|x| > R₀` and
`R₀ < ρ`, the function `I` equal to the Cauchy-type integral over `|u| = 2ρ` inside and to
`f + ∑_m (x₀ᵐ/m!) O_m` outside, `O_m(x) = ∫_{|u|=ρ} g₁(u − x) dσ_u F_m(u)`, is smooth and
left-`(k)`-entire, and the `O_m` have the properties
`quaternionDirac_iterate_entire_eq_const_of_tendsto` asks for. -/
theorem exists_quaternion_exterior_decomposition {k : ℕ} (hk : 0 < k) {R₀ ρ : ℝ} (hR₀ : 0 ≤ R₀)
    (hρ : R₀ < ρ) {f : EuclideanPoint 4 → ℍ}
    (hf : ContDiffOn ℝ k f {x | R₀ < euclideanNorm x})
    (hD : EqOn (quaternionDirac^[k] f) 0 {x | R₀ < euclideanNorm x}) :
    ∃ I : EuclideanPoint 4 → ℍ, ContDiff ℝ ∞ I ∧ (∀ y, (quaternionDirac^[k] I) y = 0) ∧
      ∀ y, ρ < euclideanNorm y → I y = f y + ∑ m ∈ Finset.range k, axisPower m (y 0) •
        quaternionBallFlux 0 ρ (fun u => quaternionKernel 1 (u - y))
          (quaternionOuterData k (fun j => quaternionDirac^[j] f) m) := by
  set V₀ : Set (EuclideanPoint 4) := {x | R₀ < euclideanNorm x}
  have hV₀ : IsOpen V₀ := isOpen_euclideanNorm_gt R₀
  have hρ0 : 0 < ρ := lt_of_le_of_lt hR₀ hρ
  have hfs : ContDiffOn ℝ ∞ f V₀ := contDiffOn_of_quaternionDirac_iterate_eqOn_zero hV₀ hf hD
  set G : ℕ → EuclideanPoint 4 → ℍ := fun j => quaternionDirac^[j] f
  have hG : ∀ r, R₀ < r → ∀ i < k, Continuous fun u : unitSphere 4 =>
      G i ((0 : EuclideanPoint 4) + r • 𝔢 u) := fun r hr =>
    continuous_quaternionDirac_iterate_sphere (k := k) (hR₀.trans_lt hr) hV₀
      (fun u hu => show R₀ < euclideanNorm u by rw [hu]; exact hr)
      (hf.of_le (by exact_mod_cast Nat.sub_le k 1))
  set Fm : ℕ → EuclideanPoint 4 → ℍ := fun m => quaternionOuterData k G m
  have hFc : ∀ m, Continuous fun u : unitSphere 4 => Fm m ((0 : EuclideanPoint 4) + ρ • 𝔢 u) :=
    fun m => (contDiffOn_quaternionOuterData (m := m) hV₀ hfs).continuousOn.comp_continuous
      (continuous_sphere_point ρ) fun u => show R₀ < euclideanNorm _ by
        rw [euclideanNorm_zero_add_smul_sphere hρ0.le]; exact hρ
  set O : ℕ → EuclideanPoint 4 → ℍ := fun m y =>
    quaternionBallFlux 0 ρ (fun u => quaternionKernel 1 (u - y)) (Fm m)
  have hO1 : ∀ m, O m = quaternionCauchyTypeIntegral 1 0 ρ (fun _ => Fm m) := fun m => by
    funext y; simp [O, quaternionCauchyTypeIntegral]
  set W : Set (EuclideanPoint 4) := {y | ρ < euclideanNorm y}
  have hW : IsOpen W := isOpen_euclideanNorm_gt ρ
  have hWne : W ⊆ {x | euclideanNorm (x - 0) ≠ ρ} := fun y hy => by
    show euclideanNorm (y - 0) ≠ ρ; rw [sub_zero]; exact (ne_of_lt hy).symm
  have hOs : ∀ m, ContDiffOn ℝ ∞ (O m) W := fun m => by
    rw [hO1]; exact (quaternionCauchyTypeIntegral_spec hρ0 fun i _ => hFc m).1.mono hWne
  have hOD : ∀ m, EqOn (quaternionDirac (O m)) 0 W := fun m y hy => by
    rw [hO1]; exact (quaternionCauchyTypeIntegral_spec (k := 1) hρ0 fun i _ => hFc m).2 (hWne hy)
  set S : EuclideanPoint 4 → ℍ := fun y => ∑ m ∈ Finset.range k, axisPower m (y 0) • O m y
  have hSs : ContDiffOn ℝ ∞ S W := ContDiffOn.sum fun m _ => contDiffOn_axisPower_smul m (hOs m)
  have hWV : W ⊆ V₀ := fun y hy => lt_trans hρ hy
  set J := quaternionCauchyTypeIntegral k 0 (2 * ρ) G
  have hJspec := quaternionCauchyTypeIntegral_spec (k := k) (c := 0) (by linarith : 0 < 2 * ρ)
    (hG (2 * ρ) (by linarith))
  have hann : ∀ y, ρ < euclideanNorm y → euclideanNorm y < 2 * ρ → J y = f y + S y := by
    intro y h1 h2
    have hx : y ∈ euclideanAnnulus (0 : EuclideanPoint 4) ρ (2 * ρ) :=
      ⟨by rw [sub_zero]; exact h1, by rw [sub_zero]; exact h2⟩
    have hsub : euclideanClosedAnnulus (0 : EuclideanPoint 4) ρ (2 * ρ) ⊆ V₀ := fun u hu => by
      have := hu.1; rw [sub_zero] at this; exact lt_of_lt_of_le hρ this
    have hC := eq_sum_quaternionBallFlux_sub_annulus hk hρ0 hx hV₀ hsub hf hD
    simp only [smul_sub, Finset.sum_sub_distrib] at hC
    have hK := quaternionCauchyTypeIntegral_eq_sum (k := k) hρ0 (hG ρ hρ) (x := y) (ne_of_lt h1).symm
    change f y = J y - quaternionCauchyTypeIntegral k 0 ρ G y at hC
    rw [hK] at hC
    rw [hC]
    simp only [S, O, Fm, axisPower]
    abel
  set I : EuclideanPoint 4 → ℍ := fun y => if euclideanNorm y < 2 * ρ then J y else f y + S y
  set B : Set (EuclideanPoint 4) := {y | euclideanNorm y < 2 * ρ}
  have hB : IsOpen B := isOpen_lt continuous_euclideanNorm continuous_const
  have hBne : B ⊆ {x | euclideanNorm (x - 0) ≠ 2 * ρ} := fun y hy => by
    show euclideanNorm (y - 0) ≠ 2 * ρ; rw [sub_zero]; exact ne_of_lt hy
  have hIB : EqOn I J B := fun y hy => by simp only [I, show euclideanNorm y < 2 * ρ from hy, ↓reduceIte]
  have hIW : EqOn I (fun y => f y + S y) W := fun y hy => by
    by_cases h : euclideanNorm y < 2 * ρ
    · simp only [I, h, ↓reduceIte]; exact hann y hy h
    · simp only [I, h, ↓reduceIte]
  have hfSs : ContDiffOn ℝ ∞ (fun y => f y + S y) W := (hfs.mono hWV).add hSs
  refine ⟨I, ?_, fun y => ?_, fun y hy => hIW hy⟩
  · refine contDiff_iff_contDiffAt.2 fun y => ?_
    by_cases h : euclideanNorm y < 2 * ρ
    · exact ((hJspec.1.mono hBne).contDiffAt (hB.mem_nhds h)).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (hB.mem_nhds h) hIB)
    · have hy : y ∈ W := show ρ < euclideanNorm y by push Not at h; linarith
      exact (hfSs.contDiffAt (hW.mem_nhds hy)).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (hW.mem_nhds hy) hIW)
  · by_cases h : euclideanNorm y < 2 * ρ
    · rw [quaternionDirac_iterate_eqOn_of_eqOn hB hIB k h]
      exact hJspec.2 (hBne h)
    · have hy : y ∈ W := show ρ < euclideanNorm y by push Not at h; linarith
      rw [quaternionDirac_iterate_eqOn_of_eqOn hW hIW k hy,
        quaternionDirac_iterate_add_eqOn hW (hfs.mono hWV) hSs k hy]
      dsimp only
      rw [hD (hWV hy), Pi.zero_apply,
        zero_add, quaternionDirac_iterate_finset_sum hW
          (fun m _ => contDiffOn_axisPower_smul m (hOs m)) k hy]
      exact Finset.sum_eq_zero fun m hm => quaternionDirac_iterate_axisPower_smul_eqOn_zero hW
        (hOs m) (hOD m) (Finset.mem_range.1 hm) hy

/-- **[Bra78, Theorem 2.1]**: if `∞` is a left-`(k)`-monogenic point of `f` with value `c`, there
is `R > 0` with `f` left-`(k)`-monogenic in `|x| > R`, and for `R < ρ < |x|`
`c − f(x) = ∑ₙ ∑_{m < min(k, n+3)} ∑_s ((x₀ᵐ/m!)/n!) Q_s(x) ∫_{|u|=ρ} z_s(u) dσ_u F_m(u)`,
`F_m = ∑_{j=m}^{k−1} ((−u₀)^{j−m}/(j−m)!) Dʲf`. -/
theorem hasSum_quaternion_infinity {k : ℕ} (hk : 0 < k) {f : EuclideanPoint 4 → ℍ} {c : ℍ}
    (h : IsQuaternionMonogenicAtInfinity k f c) :
    ∃ R, 0 < R ∧ (ContDiffOn ℝ k f {x | R < euclideanNorm x} ∧
      EqOn (quaternionDirac^[k] f) 0 {x | R < euclideanNorm x}) ∧
      ∀ ρ, R < ρ → ∀ x, ρ < euclideanNorm x →
        HasSum (fun n => ∑ m ∈ Finset.range (min k (n + 3)), ∑ s : Fin n → Fin 3,
          (x 0 ^ m / m.factorial * (n.factorial : ℝ)⁻¹) •
            (quaternionOuterFunction s x * quaternionBallFlux 0 ρ (fueterProduct s)
              (quaternionOuterData k (fun j => quaternionDirac^[j] f) m)))
          (c - f x) := by
  obtain ⟨⟨R₀, hf, hD⟩, hlim0, hlimj⟩ := h
  set R₁ := max R₀ 0
  have hsub : {x : EuclideanPoint 4 | R₁ < euclideanNorm x} ⊆ {x | R₀ < euclideanNorm x} :=
    fun x hx => lt_of_le_of_lt (le_max_left R₀ 0) hx
  have hf₁ := hf.mono hsub
  have hD₁ := hD.mono hsub
  refine ⟨R₁ + 1, by positivity, ⟨hf.mono fun x hx => hsub (show R₁ < euclideanNorm x by
      linarith [show R₁ + 1 < euclideanNorm x from hx]),
    hD.mono fun x hx => hsub (show R₁ < euclideanNorm x by
      linarith [show R₁ + 1 < euclideanNorm x from hx])⟩, fun ρ hρ x hx => ?_⟩
  have hR₁ : 0 ≤ R₁ := le_max_right R₀ 0
  have hρ₁ : R₁ < ρ := by linarith
  have hρ0 : 0 < ρ := by linarith
  obtain ⟨I, hIs, hID, hIeq⟩ := exists_quaternion_exterior_decomposition hk hR₁ hρ₁ hf₁ hD₁
  set Fm : ℕ → EuclideanPoint 4 → ℍ := fun m => quaternionOuterData k (fun j => quaternionDirac^[j] f) m
  set O : ℕ → EuclideanPoint 4 → ℍ := fun m y =>
    quaternionBallFlux 0 ρ (fun u => quaternionKernel 1 (u - y)) (Fm m)
  set T : ℕ → ℕ → EuclideanPoint 4 → ℍ := fun m n y => (n.factorial : ℝ)⁻¹ • ∑ s : Fin n → Fin 3,
    quaternionOuterFunction s y * quaternionBallFlux 0 ρ (fueterProduct s) (Fm m)
  have hspec := fun m => quaternionOuterLayer_spec hR₁ hρ₁ hf₁ hD₁ m
  set W : Set (EuclideanPoint 4) := {y | ρ < euclideanNorm y}
  have hW : IsOpen W := isOpen_euclideanNorm_gt ρ
  have hIW : EqOn (fun y => I y - ∑ m ∈ Finset.range k, axisPower m (y 0) • O m y) f W :=
    fun y hy => by simp only [hIeq y hy, O, Fm]; abel
  have hevW : ∀ᶠ y in comap euclideanNorm atTop, y ∈ W :=
    Filter.eventually_comap.2 (eventually_atTop.2 ⟨ρ + 1, fun b hb a ha =>
      show ρ < euclideanNorm a by rw [ha]; linarith⟩)
  have hlim : ∀ j < k, Tendsto (fun y => (y 0) ^ j • (quaternionDirac^[j] fun x =>
      I x - ∑ m ∈ Finset.range k, axisPower m (x 0) • O m x) y)
      (comap euclideanNorm atTop) (𝓝 (if j = 0 then c else 0)) := fun j hj => by
    have hj' : Tendsto (fun y => (y 0) ^ j • (quaternionDirac^[j] f) y)
        (comap euclideanNorm atTop) (𝓝 (if j = 0 then c else 0)) := by
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · simpa using hlim0
      · simpa [hj0.ne'] using hlimj j hj0 hj
    refine hj'.congr' (hevW.mono fun y hy => ?_)
    dsimp only
    rw [quaternionDirac_iterate_eqOn_of_eqOn hW hIW j hy]
  have hThom : ∀ m d (y : EuclideanPoint 4) {t : ℝ}, 0 < t →
      T m d (t • y) = (t ^ (d + 3))⁻¹ • T m d y := fun m d y t ht => by
    simp only [T, quaternionOuterFunction_smul _ ht, smul_mul_assoc, Finset.smul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [smul_comm]
  obtain ⟨hIc, hTz⟩ := quaternionDirac_iterate_entire_eq_const_of_tendsto hk hρ0 hIs hID (O := O)
      (fun m _ => (hspec m).1)
    (fun m _ => (hspec m).2.1) (fun m _ => (hspec m).2.2.1) (T := T)
    (fun m _ y hy => (hspec m).2.2.2 y hy) hThom hlim
  have hS : HasSum (fun n => ∑ m ∈ Finset.range k, axisPower m (x 0) • T m n x) (c - f x) := by
    have : c - f x = ∑ m ∈ Finset.range k, axisPower m (x 0) • O m x := by
      rw [← hIc x, hIeq x hx]; simp only [O, Fm]; abel
    rw [this]
    exact hasSum_sum fun m _ => ((hspec m).2.2.2 x hx).const_smul _
  refine hS.congr_fun fun n => ?_
  rw [← Finset.sum_subset (Finset.range_subset_range.2 (min_le_left k (n + 3)))]
  · refine Finset.sum_congr rfl fun m _ => ?_
    simp only [T, Finset.smul_sum, smul_smul, axisPower]
    rfl
  · intro m hm hm'
    rw [Finset.mem_range, lt_min_iff, not_and_or] at hm'
    have hmn : n + 3 ≤ m := by
      rcases hm' with h | h
      · exact absurd (Finset.mem_range.1 hm) h
      · omega
    have h0 := hTz m (Finset.mem_range.1 hm) n hmn x hx
    rw [axisPower, div_eq_inv_mul, mul_smul, h0, smul_zero]

/-- **[Bra78, Theorem 2.2]** (Liouville): a function left-`(k)`-monogenic in `ℝ⁴` and at `∞` is
constant. -/
theorem eq_const_of_isQuaternionMonogenicAtInfinity {k : ℕ} (hk : 0 < k)
    {f : EuclideanPoint 4 → ℍ} (hf : ContDiffOn ℝ k f univ)
    (hD : EqOn (quaternionDirac^[k] f) 0 univ) {c : ℍ} (h : IsQuaternionMonogenicAtInfinity k f c)
    (x : EuclideanPoint 4) : f x = c := by
  have hfs : ContDiff ℝ ∞ f :=
    contDiffOn_univ.1 (contDiffOn_of_quaternionDirac_iterate_eqOn_zero isOpen_univ hf hD)
  refine (quaternionDirac_iterate_entire_eq_const_of_tendsto hk one_pos hfs
      (fun y => hD (mem_univ y)) (O := fun _ _ => 0)
    (fun _ _ => contDiffOn_const) (fun _ _ y _ => ?_) (fun _ _ => ⟨0, fun _ _ => by simp⟩)
    (T := fun _ _ _ => 0) (fun _ _ _ _ => hasSum_zero) (fun _ _ _ _ _ => by simp)
    (c := c) (fun j hj => ?_)).1 x
  · simp [quaternionDirac, quaternionPartial]
  · simp only [smul_zero, Finset.sum_const_zero, sub_zero]
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · simpa using h.2.1
    · simpa [hj0.ne'] using h.2.2 j hj0 hj

/-! ## The converse -/

theorem quaternionDirac_iterate_const (c : ℍ) {j : ℕ} (hj : 0 < j) :
    (quaternionDirac^[j] fun _ : EuclideanPoint 4 => c) = 0 := by
  have h0 : ∀ c : ℍ, (quaternionDirac fun _ : EuclideanPoint 4 => c) = 0 := fun c => by
    funext y; simp [quaternionDirac, quaternionPartial]
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  induction i with
  | zero => exact h0 c
  | succ i ih => rw [Function.iterate_succ_apply', ih (by omega)]; exact h0 0

theorem ne_zero_of_lt_euclideanNorm {R : ℝ} (hR : 0 ≤ R) {x : EuclideanPoint 4}
    (hx : R < euclideanNorm x) : x ≠ 0 := by
  rintro rfl
  simp [euclideanNorm, euclideanNormSq] at hx
  linarith

/-- **`Dʲ` of an outer term**: `Dʲ((x₀ᵐ/m!) Q_s(x) b) = (x₀^{m−j}/(m−j)!) Q_s(x) b` for `j ≤ m`, and
`0` for `j > m`, at `x ≠ 0`. -/
theorem quaternionDirac_iterate_outerTerm (m j : ℕ) {n : ℕ} (s : Fin n → Fin 3) (b : ℍ)
    {y : EuclideanPoint 4} (hy : y ≠ 0) :
    (quaternionDirac^[j] fun x => axisPower m (x 0) • (quaternionOuterFunction s x * b)) y =
      if j ≤ m then axisPower (m - j) (y 0) • (quaternionOuterFunction s y * b) else 0 := by
  have hV : IsOpen {x : EuclideanPoint 4 | x ≠ 0} := isOpen_ne
  have hP : ContDiffOn ℝ ∞ (fun x => quaternionOuterFunction s x * b) {x | x ≠ 0} :=
    (contDiffOn_quaternionOuterFunction s).mul contDiffOn_const
  have hPD : EqOn (quaternionDirac fun x => quaternionOuterFunction s x * b) 0 {x | x ≠ 0} :=
    fun x hx => quaternionDirac_quaternionOuterFunction_mul s b hx
  split_ifs with h
  · exact quaternionDirac_iterate_axisPower_smul_eqOn hV hP hPD h hy
  · exact quaternionDirac_iterate_axisPower_smul_eqOn_zero hV hP hPD (by omega) hy

/-- **The decay of the terms with `m < n + 3`** along rays: `|(t x)₀ʲ Dʲ(term)(t x)| ≤ t⁻¹ |x₀ʲ Dʲ(term)(x)|`,
`t ≥ 1`. -/
theorem norm_smul_quaternionDirac_iterate_outerTerm_le {m j n : ℕ} (hmn : m < n + 3)
    (s : Fin n → Fin 3) (b : ℍ) {x : EuclideanPoint 4} (hx : x ≠ 0) {t : ℝ} (ht : 1 ≤ t) :
    ‖((t • x) 0) ^ j • (quaternionDirac^[j] fun y => axisPower m (y 0) •
        (quaternionOuterFunction s y * b)) (t • x)‖ ≤
      t⁻¹ * ‖(x 0) ^ j • (quaternionDirac^[j] fun y => axisPower m (y 0) •
        (quaternionOuterFunction s y * b)) x‖ := by
  have ht0 : 0 < t := by linarith
  have htx : t • x ≠ 0 := smul_ne_zero ht0.ne' hx
  rw [quaternionDirac_iterate_outerTerm m j s b htx, quaternionDirac_iterate_outerTerm m j s b hx]
  split_ifs with h
  · have hpt : ((t • x) 0) ^ j • (axisPower (m - j) ((t • x) 0) •
        (quaternionOuterFunction s (t • x) * b)) = (t ^ m * (t ^ (n + 3))⁻¹) •
          ((x 0) ^ j • (axisPower (m - j) (x 0) • (quaternionOuterFunction s x * b))) := by
      rw [quaternionOuterFunction_smul s ht0, smul_mul_assoc]
      simp only [Pi.smul_apply, smul_eq_mul, axisPower_mul, smul_smul]
      congr 1
      rw [show m = j + (m - j) by omega, pow_add, show j + (m - j) - j = m - j by omega]
      ring
    rw [hpt, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [mul_inv_le_iff₀ (by positivity), show n + 3 = (n + 2) + 1 by omega, pow_succ', ← mul_assoc,
      inv_mul_cancel₀ ht0.ne', one_mul]
    exact pow_le_pow_right₀ ht (by omega)
  · simp

/-- **[Bra78, Theorem 2.3]** (converse of Theorem 2.1): if the series
`c − ∑ₙ ∑_{m < min(k, n+3)} ∑_s (x₀ᵐ/m!) Q_s(x) b_{n,m,s}` and its `D`-derived series up to order
`k − 1` converge normally on the compact subsets of `|x| > R`, its sum `f` is left-`(k)`-monogenic in
`|x| > R` and at `∞`, with `f(∞) = c`. -/
theorem isQuaternionMonogenicAtInfinity_of_series {k : ℕ} (hk : 0 < k) {R : ℝ} (hR : 0 ≤ R)
    (c : ℍ) (b : (n : ℕ) → ℕ → (Fin n → Fin 3) → ℍ)
    (hconv : ∀ j < k, ∀ K ⊆ {x : EuclideanPoint 4 | R < euclideanNorm x}, IsCompact K →
      ∃ u : ℕ → ℝ, Summable u ∧ ∀ n, ∀ x ∈ K,
        ∑ m ∈ Finset.range (min k (n + 3)), ∑ s : Fin n → Fin 3,
          ‖(quaternionDirac^[j] fun y => axisPower m (y 0) • (quaternionOuterFunction s y * b n m s))
            x‖ ≤ u n) :
    (ContDiffOn ℝ k (fun x => c - ∑' n, ∑ m ∈ Finset.range (min k (n + 3)), ∑ s : Fin n → Fin 3,
        axisPower m (x 0) • (quaternionOuterFunction s x * b n m s)) {x | R < euclideanNorm x} ∧
      EqOn (quaternionDirac^[k] fun x => c - ∑' n, ∑ m ∈ Finset.range (min k (n + 3)),
        ∑ s : Fin n → Fin 3, axisPower m (x 0) • (quaternionOuterFunction s x * b n m s)) 0
        {x | R < euclideanNorm x}) ∧
      IsQuaternionMonogenicAtInfinity k (fun x => c - ∑' n, ∑ m ∈ Finset.range (min k (n + 3)),
        ∑ s : Fin n → Fin 3, axisPower m (x 0) • (quaternionOuterFunction s x * b n m s)) c := by
  set V : Set (EuclideanPoint 4) := {x | R < euclideanNorm x}
  have hV : IsOpen V := isOpen_euclideanNorm_gt R
  set term : ℕ → EuclideanPoint 4 → ℍ := fun n x => ∑ m ∈ Finset.range (min k (n + 3)),
    ∑ s : Fin n → Fin 3, axisPower m (x 0) • (quaternionOuterFunction s x * b n m s)
  have hτ : ∀ n, ∀ m ∈ Finset.range (min k (n + 3)), ∀ s : Fin n → Fin 3,
      IsQuaternionOuterType k R fun x => axisPower m (x 0) • (quaternionOuterFunction s x * b n m s) :=
    fun n m hm s => isQuaternionOuterType_outerTerm
      (lt_of_lt_of_le (Finset.mem_range.1 hm) (min_le_left _ _)) hR s _
  have hinner : ∀ n m, m ∈ Finset.range (min k (n + 3)) → ContDiffOn ℝ ∞ (fun x =>
      ∑ s : Fin n → Fin 3, axisPower m (x 0) • (quaternionOuterFunction s x * b n m s)) V :=
    fun n m hm => ContDiffOn.sum fun s _ => (hτ n m hm s).1
  have hterm : ∀ n, ContDiffOn ℝ ∞ (term n) V := fun n => ContDiffOn.sum fun m hm => hinner n m hm
  have hDterm : ∀ j n, EqOn (quaternionDirac^[j] (term n)) (fun y =>
      ∑ m ∈ Finset.range (min k (n + 3)), ∑ s : Fin n → Fin 3, (quaternionDirac^[j] fun x =>
        axisPower m (x 0) • (quaternionOuterFunction s x * b n m s)) y) V := fun j n y hy => by
    rw [quaternionDirac_iterate_finset_sum hV (fun m hm => hinner n m hm) j hy]
    exact Finset.sum_congr rfl fun m hm =>
      quaternionDirac_iterate_finset_sum hV (fun s _ => (hτ n m hm s).1) j hy
  have htermD : ∀ n, EqOn (quaternionDirac^[k] (term n)) 0 V := fun n y hy => by
    rw [hDterm k n hy]
    exact Finset.sum_eq_zero fun m hm => Finset.sum_eq_zero fun s _ => (hτ n m hm s).2.1 hy
  set SN : ℕ → EuclideanPoint 4 → ℍ := fun N y => ∑ n ∈ Finset.range N, term n y
  have hSN : ∀ N, ContDiffOn ℝ k (SN N) V ∧ EqOn (quaternionDirac^[k] (SN N)) 0 V := fun N =>
    ⟨(ContDiffOn.sum fun n _ => hterm n).of_le (by exact_mod_cast le_top), fun y hy => by
      rw [quaternionDirac_iterate_finset_sum hV (fun n _ => hterm n) k hy]
      exact Finset.sum_eq_zero fun n _ => htermD n hy⟩
  have hbound : ∀ j n y, y ∈ V → ‖(quaternionDirac^[j] (term n)) y‖ ≤
      ∑ m ∈ Finset.range (min k (n + 3)), ∑ s : Fin n → Fin 3, ‖(quaternionDirac^[j] fun x =>
        axisPower m (x 0) • (quaternionOuterFunction s x * b n m s)) y‖ := fun j n y hy => by
    rw [hDterm j n hy]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => norm_sum_le _ _)
  set g : EuclideanPoint 4 → ℍ := fun y => ∑' n, term n y
  have hloc : TendstoLocallyUniformlyOn SN g atTop V := by
    refine (tendstoLocallyUniformlyOn_iff_forall_isCompact hV).2 fun K hK hKc => ?_
    obtain ⟨u, hu, hb⟩ := hconv 0 hk K hK hKc
    exact tendstoUniformlyOn_tsum_nat hu fun n x hx => (hbound 0 n x (hK hx)).trans (hb n x hx)
  obtain ⟨hgs, hgD⟩ := quaternionDirac_iterate_eqOn_zero_of_tendstoLocallyUniformlyOn hV
    (Eventually.of_forall hSN) hloc
  have hDg : ∀ j < k, ∀ y ∈ V, HasSum (fun n => (quaternionDirac^[j] (term n)) y)
      ((quaternionDirac^[j] g) y) := fun j hj y hy => by
    obtain ⟨u, hu, hb⟩ := hconv j hj {y} (singleton_subset_iff.2 hy) isCompact_singleton
    have hsum : Summable fun n => (quaternionDirac^[j] (term n)) y :=
      Summable.of_norm_bounded hu fun n => (hbound j n y hy).trans (hb n y rfl)
    have h1 := ((tendstoLocallyUniformlyOn_quaternionDirac_iterate hV (Eventually.of_forall hSN)
      hloc j).2.tendsto_at hy)
    have h2 : (fun N => (quaternionDirac^[j] (SN N)) y) =
        fun N => ∑ n ∈ Finset.range N, (quaternionDirac^[j] (term n)) y := funext fun N =>
      quaternionDirac_iterate_finset_sum hV (fun n _ => hterm n) j hy
    rw [h2] at h1
    rw [tendsto_nhds_unique h1 hsum.hasSum.tendsto_sum_nat]
    exact hsum.hasSum
  -- the decay
  set R' := R + 1
  have hR' : 0 < R' := by positivity
  have hdecay : ∀ j < k, ∃ C, ∀ y, R' ≤ euclideanNorm y →
      ‖(y 0) ^ j • (quaternionDirac^[j] g) y‖ ≤ C / euclideanNorm y := fun j hj => by
    set K : Set (EuclideanPoint 4) := {x | euclideanNorm x = R'}
    have hKV : K ⊆ V := fun x hx => show R < euclideanNorm x by
      rw [show euclideanNorm x = R' from hx]; linarith
    have hKc : IsCompact K := (isCompact_euclideanClosedBall (0 : EuclideanPoint 4) R').of_isClosed_subset
      (isClosed_eq continuous_euclideanNorm continuous_const) fun x hx => show
        euclideanNorm (x - 0) ≤ R' by rw [sub_zero]; exact le_of_eq hx
    obtain ⟨u, hu, hb⟩ := hconv j hj K hKV hKc
    refine ⟨R' * (R' ^ j * ∑' n, u n), fun y hy => ?_⟩
    have hy0 : 0 < euclideanNorm y := lt_of_lt_of_le hR' hy
    set t := euclideanNorm y / R'
    have ht : 1 ≤ t := (one_le_div hR').2 hy
    set x := (R' / euclideanNorm y) • y
    have hxK : x ∈ K := show euclideanNorm x = R' by
      rw [euclideanNorm_smul, abs_of_pos (by positivity), div_mul_cancel₀ _ hy0.ne']
    have hx0 : x ≠ 0 := ne_zero_of_lt_euclideanNorm hR (hKV hxK)
    have hyx : y = t • x := by
      rw [smul_smul, div_mul_div_comm, mul_comm, div_self (by positivity), one_smul]
    have hyV : y ∈ V := show R < euclideanNorm y by linarith
    have hS := (hDg j hj y hyV).const_smul ((y 0) ^ j)
    have hterm_le : ∀ n, ‖(y 0) ^ j • (quaternionDirac^[j] (term n)) y‖ ≤ t⁻¹ * R' ^ j * u n := by
      intro n
      rw [hDterm j n hyV]
      simp only [Finset.smul_sum]
      refine (norm_sum_le _ _).trans ?_
      have hle : ∀ m ∈ Finset.range (min k (n + 3)), ‖∑ s : Fin n → Fin 3, (y 0) ^ j •
          (quaternionDirac^[j] fun z => axisPower m (z 0) • (quaternionOuterFunction s z * b n m s)) y‖ ≤
          t⁻¹ * R' ^ j * ∑ s : Fin n → Fin 3, ‖(quaternionDirac^[j] fun z =>
            axisPower m (z 0) • (quaternionOuterFunction s z * b n m s)) x‖ := fun m hm => by
        rw [Finset.mul_sum]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ => ?_)
        have hmn : m < n + 3 := lt_of_lt_of_le (Finset.mem_range.1 hm) (min_le_right _ _)
        have h1 := norm_smul_quaternionDirac_iterate_outerTerm_le (j := j) hmn s (b n m s) hx0 ht
        rw [← hyx] at h1
        refine h1.trans ?_
        rw [norm_smul, mul_assoc]
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
          (by positivity)
        rw [norm_pow, Real.norm_eq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) ((abs_apply_le_euclideanNorm x 0).trans
          (le_of_eq hxK)) j
      refine (Finset.sum_le_sum hle).trans ?_
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hb n x hxK) (by positivity)
    have h1 := hS.norm_le_of_bounded (hu.hasSum.mul_left (t⁻¹ * R' ^ j)) hterm_le
    refine h1.trans (le_of_eq ?_)
    simp only [t]
    field_simp
  have hev : ∀ᶠ y in comap euclideanNorm atTop, R' ≤ euclideanNorm y ∧ y ∈ V :=
    Filter.eventually_comap.2 (eventually_atTop.2 ⟨R', fun b hb a ha =>
      ⟨by rw [ha]; exact hb, show R < euclideanNorm a by rw [ha]; linarith⟩⟩)
  have hlim : ∀ j < k, Tendsto (fun y => (y 0) ^ j • (quaternionDirac^[j] g) y)
      (comap euclideanNorm atTop) (𝓝 0) := fun j hj => by
    obtain ⟨C, hC⟩ := hdecay j hj
    refine squeeze_zero_norm' (hev.mono fun y hy => hC y hy.1) ?_
    exact tendsto_const_nhds.div_atTop tendsto_comap
  have hfD : ∀ j, 0 < j → EqOn (quaternionDirac^[j] fun x => c - g x)
      (fun y => -(quaternionDirac^[j] g) y) V := fun j hj y hy => by
    rw [quaternionDirac_iterate_sub_eqOn hV contDiffOn_const hgs j hy]
    simp [quaternionDirac_iterate_const c hj]
  refine ⟨⟨(contDiffOn_const.sub hgs).of_le (by exact_mod_cast le_top), fun y hy => ?_⟩,
    ⟨R, (contDiffOn_const.sub hgs).of_le (by exact_mod_cast le_top), fun y hy => ?_⟩, ?_, ?_⟩
  · rw [hfD k hk hy]; dsimp only; rw [hgD hy]; simp
  · rw [hfD k hk hy]; dsimp only; rw [hgD hy]; simp
  · have := (hlim 0 hk).const_sub c
    simpa using this
  · intro j hj1 hjk
    have := (hlim j hjk).neg
    rw [neg_zero] at this
    refine this.congr' (hev.mono fun y hy => ?_)
    change -((y 0) ^ j • (quaternionDirac^[j] g) y) = (y 0) ^ j • (quaternionDirac^[j] fun x => c - g x) y
    rw [hfD j hj1 hy.2, smul_neg]

end CliffordAnalysis
