/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.Quaternion.QuaternionBoxFlux
public import Mathlib.MeasureTheory.Covering.DensityTheorem

/-!
# Morera's theorems for `Dᵏ`

[BraMor, §3]: integral characterizations of left-`(k)`-monogenic functions `f : ℝ⁴ → ℍ` by fluxes
through boxes: `f` is left-`(k)`-monogenic iff `f ∈ C_{k−1}` and `∫_{∂I} dσ D^{k−1}f = 0`
(`quaternionDirac_iterate_eqOn_zero_iff_boxFlux`), iff `∫_{∂I} dσ ∑_{j<k} ((−x₀)ʲ/j!) Dʲf = 0`
(`quaternionDirac_iterate_eqOn_zero_iff_boxFlux_layer`), iff `f` is continuous with
`∫_{∂I} dσ f = ∫_I g` for a left-`(k−1)`-monogenic `g` (`quaternion_morera_iterate`).

## The argument

Morera's theorem for `k = 1` (`quaternion_morera`) gives `D^{k−1}f` smooth and monogenic; with
`u = (x₀^{k−1}/(k−1)!) D^{k−1}f`, `D^{k−1}(f − u) = 0` and `f − u ∈ C_{k−1}`, so `f` is smooth. In the
second form, `D ∑_{j<k} ((−x₀)ʲ/j!) Dʲf = ((−x₀)^{k−1}/(k−1)!) Dᵏf` (`quaternionDirac_layer_eq`), which
vanishes off `x₀ = 0`, hence everywhere. In the third, `g = ∑_m (x₀ᵐ/m!) G_m` in its layers, and
`h* = ∑_m (x₀^{m+1}/(m+1)!) G_m` is left-`(k)`-monogenic with `D h* = g`, so `f − h*` has vanishing
fluxes.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis

local notation "ℍ" => Quaternion ℝ

/-! ## Stokes and Cauchy on boxes -/

theorem quaternionRightDirac_const (c : ℍ) (x : EuclideanPoint 4) :
    quaternionRightDirac (fun _ => c) x = 0 := by
  simp [quaternionRightDirac, quaternionPartial]

/-- **Stokes' theorem on a box** [BraMor, Proposition 1.1]: `∫_{∂I} dσ f = ∫_I Df dx⁴`. -/
theorem quaternionBoxFlux_eq_integral {a b : EuclideanPoint 4} (hab : a ≤ b)
    {f : EuclideanPoint 4 → ℍ} {U : Set (EuclideanPoint 4)} (hU : IsOpen U) (hsub : Icc a b ⊆ U)
    (hf : ContDiffOn ℝ 1 f U) :
    quaternionBoxFlux a b f = ∫ x in Icc a b, quaternionDirac f x := by
  rw [quaternionBoxFlux, quaternionBoxFluxMul_eq_integral hab hU hsub contDiffOn_const hf]
  simp [quaternionRightDirac_const]

/-- **Cauchy's theorem on a box**: `∫_{∂I} dσ f = 0` for `f` left monogenic of class `C¹`. -/
theorem quaternionBoxFlux_eq_zero {a b : EuclideanPoint 4} (hab : a ≤ b)
    {f : EuclideanPoint 4 → ℍ} {U : Set (EuclideanPoint 4)} (hU : IsOpen U) (hsub : Icc a b ⊆ U)
    (hf : ContDiffOn ℝ 1 f U) (hD : EqOn (quaternionDirac f) 0 U) :
    quaternionBoxFlux a b f = 0 := by
  rw [quaternionBoxFlux_eq_integral hab hU hsub hf,
    setIntegral_congr_fun measurableSet_Icc fun x hx => hD (hsub hx)]
  simp

/-- The flux is additive for functions continuous on the box. -/
theorem quaternionBoxFlux_sub {a b : EuclideanPoint 4} (hab : a ≤ b) {f g : EuclideanPoint 4 → ℍ}
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b)) :
    quaternionBoxFlux a b (fun x => f x - g x) = quaternionBoxFlux a b f - quaternionBoxFlux a b g := by
  simp only [quaternionBoxFlux, quaternionBoxFluxMul, one_mul, mul_sub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hint : ∀ c ∈ Icc (a i) (b i), ∀ φ : EuclideanPoint 4 → ℍ, ContinuousOn φ (Icc a b) →
      IntegrableOn (fun x => quaternionUnit i * φ (i.insertNth c x))
        (Icc (a ∘ i.succAbove) (b ∘ i.succAbove)) := fun c hc φ hφ =>
    (integrableOn_quaternion_face hφ i hc).const_mul _
  rw [integral_sub (hint _ ⟨hab i, le_rfl⟩ f hf) (hint _ ⟨hab i, le_rfl⟩ g hg),
    integral_sub (hint _ ⟨le_rfl, hab i⟩ f hf) (hint _ ⟨le_rfl, hab i⟩ g hg)]
  abel

/-! ## Linearity of `Dʲ` on `Cʲ` functions -/

theorem quaternionDirac_iterate_sub_eqOn_of_contDiffOn {W : Set (EuclideanPoint 4)} (hW : IsOpen W)
    {F G : EuclideanPoint 4 → ℍ} : ∀ {j : ℕ}, ContDiffOn ℝ j F W → ContDiffOn ℝ j G W →
      EqOn (quaternionDirac^[j] fun y => F y - G y)
        (fun y => (quaternionDirac^[j] F) y - (quaternionDirac^[j] G) y) W
  | 0, _, _ => fun _ _ => rfl
  | j + 1, hF, hG => fun y hy => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
      quaternionDirac_congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (hW.mem_nhds hy)
        (quaternionDirac_iterate_sub_eqOn_of_contDiffOn hW (j := j)
          (hF.of_le (by exact_mod_cast Nat.le_succ j)) (hG.of_le (by exact_mod_cast Nat.le_succ j))))]
    have hd : ∀ H : EuclideanPoint 4 → ℍ, ContDiffOn ℝ (j + 1 : ℕ) H W →
        DifferentiableAt ℝ (quaternionDirac^[j] H) y := fun H hH =>
      ((contDiffOn_quaternionDirac_iterate (m := 1) j hW
        (hH.of_le (by exact_mod_cast (show 1 + j ≤ j + 1 by omega)))).contDiffAt
        (hW.mem_nhds hy)).differentiableAt one_ne_zero
    exact quaternionDirac_sub_apply (hd F hF) (hd G hG)

/-! ## Morera's theorem for `Dᵏ` -/

/-- **[BraMor, Proposition 3.2]**: `f` is left-`(k)`-monogenic in `U` iff `f ∈ C_{k−1}(U)` and
`∫_{∂I} dσ D^{k−1}f = 0` for every box `I ⊆ U`. -/
theorem quaternionDirac_iterate_eqOn_zero_iff_boxFlux {k : ℕ} (hk : 0 < k) {U : Set (EuclideanPoint 4)}
    (hU : IsOpen U) {f : EuclideanPoint 4 → ℍ} :
    (ContDiffOn ℝ k f U ∧ EqOn (quaternionDirac^[k] f) 0 U) ↔
      ContDiffOn ℝ (k - 1 : ℕ) f U ∧
        ∀ a b, a ≤ b → Icc a b ⊆ U → quaternionBoxFlux a b (quaternionDirac^[k - 1] f) = 0 := by
  obtain ⟨l, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  constructor
  · rintro ⟨hf, hD⟩
    have hs := contDiffOn_of_quaternionDirac_iterate_eqOn_zero hU hf hD
    refine ⟨hf.of_le (by exact_mod_cast Nat.le_succ l), fun a b hab hsub => ?_⟩
    refine quaternionBoxFlux_eq_zero hab hU hsub
      (contDiffOn_quaternionDirac_iterate (m := 1) l hU (hs.of_le (by exact_mod_cast le_top)))
      fun y hy => ?_
    rw [← Function.iterate_succ_apply' quaternionDirac]; exact hD hy
  · rintro ⟨hf, hflux⟩
    have hh : ContinuousOn (quaternionDirac^[l] f) U :=
      (contDiffOn_quaternionDirac_iterate (m := 0) l hU (by simpa using hf)).continuousOn
    obtain ⟨hhs, hhD⟩ := quaternion_morera hU hh hflux
    set u : EuclideanPoint 4 → ℍ := fun y => axisPower l (y 0) • (quaternionDirac^[l] f) y
    have hus : ContDiffOn ℝ ∞ u U := contDiffOn_axisPower_smul l hhs
    have huD : EqOn (quaternionDirac^[l] u) (quaternionDirac^[l] f) U := fun y hy => by
      rw [quaternionDirac_iterate_axisPower_smul_eqOn hU hhs hhD le_rfl hy]
      simp [axisPower_zero]
    have hv : EqOn (quaternionDirac^[l] fun y => f y - u y) 0 U := fun y hy => by
      rw [quaternionDirac_iterate_sub_eqOn_of_contDiffOn hU hf (hus.of_le (by exact_mod_cast le_top)) hy]
      show (quaternionDirac^[l] f) y - (quaternionDirac^[l] u) y = 0
      rw [huD hy, sub_self]
    have hvs := contDiffOn_of_quaternionDirac_iterate_eqOn_zero hU
      (hf.sub (hus.of_le (by exact_mod_cast le_top))) hv
    have hfs : ContDiffOn ℝ ∞ f U := (hvs.add hus).congr fun y _ => by simp
    refine ⟨hfs.of_le (by exact_mod_cast le_top), fun y hy => ?_⟩
    rw [Function.iterate_succ_apply']
    exact hhD hy

/-- **`D ∑_{j<k} ((−x₀)ʲ/j!) Dʲf = ((−x₀)^{k−1}/(k−1)!) Dᵏf`** for `f ∈ C_k` on an open set, `k ≥ 1`. -/
theorem quaternionDirac_layer_eq {k : ℕ} {f : EuclideanPoint 4 → ℍ} {V : Set (EuclideanPoint 4)}
    (hV : IsOpen V) (hf : ContDiffOn ℝ (k + 1 : ℕ) f V) {y : EuclideanPoint 4} (hy : y ∈ V) :
    quaternionDirac (fun u => ∑ j ∈ Finset.range (k + 1),
      ((-u 0) ^ j / (j.factorial : ℝ)) • (quaternionDirac^[j] f) u) y =
      ((-y 0) ^ k / (k.factorial : ℝ)) • (quaternionDirac^[k + 1] f) y := by
  set F : ℕ → EuclideanPoint 4 → ℍ := fun j => quaternionDirac^[j] f
  have hFd : ∀ j ≤ k, DifferentiableAt ℝ (F j) y := fun j hj =>
    ((contDiffOn_quaternionDirac_iterate (m := 1) j hV
      (hf.of_le (by exact_mod_cast (show 1 + j ≤ k + 1 by omega)))).differentiableOn one_ne_zero y
      hy).differentiableAt (hV.mem_nhds hy)
  set ψ : ℕ → ℝ → ℝ := fun i t => (0 - t) ^ i / (i.factorial : ℝ)
  have hfun : (fun u => ∑ j ∈ Finset.range (k + 1), ((-u 0) ^ j / (j.factorial : ℝ)) •
      (quaternionDirac^[j] f) u) = fun u => ∑ i ∈ Finset.range (k + 1), ψ i (u 0) • F i u := by
    funext u; simp [ψ, F]
  have hdiff : ∀ i ∈ Finset.range (k + 1),
      DifferentiableAt ℝ (fun u : EuclideanPoint 4 => ψ i (u 0) • F i u) y := fun i hi => by
    have hψ : DifferentiableAt ℝ (fun u : EuclideanPoint 4 => ψ i (u 0)) y := by
      simp only [ψ]; fun_prop
    exact hψ.smul (hFd i (by have := Finset.mem_range.1 hi; omega))
  rw [hfun, quaternionDirac_finset_sum_apply (s := Finset.range (k + 1))
    (F := fun i u => ψ i (u 0) • F i u) hdiff]
  have hterm : ∀ i ≤ k, quaternionDirac (fun u => ψ i (u 0) • F i u) y =
      (if i = 0 then 0 else -(ψ (i - 1) (y 0) • F (i - 1 + 1) y)) + ψ i (y 0) • F (i + 1) y :=
    fun i hi => by
      rcases i with _ | l
      · have hc : (fun u => ψ 0 (u 0) • F 0 u) = F 0 := by funext u; simp [ψ]
        rw [hc]
        simp only [↓reduceIte, zero_add, ψ, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
          one_smul, F]
        rw [← Function.iterate_succ_apply' quaternionDirac]
      · rw [quaternionDirac_smul_axis (hasDerivAt_sub_pow_div 0 l (y 0)) (hFd (l + 1) hi)]
        simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, neg_smul, F, ψ,
          Function.iterate_succ_apply']
  rw [Finset.sum_congr rfl fun i hi => hterm i (by have := Finset.mem_range.1 hi; omega)]
  have htel : ∀ N, ∑ i ∈ Finset.range (N + 1), ((if i = 0 then 0 else
      -(ψ (i - 1) (y 0) • F (i - 1 + 1) y)) + ψ i (y 0) • F (i + 1) y) =
      ψ N (y 0) • F (N + 1) y := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      abel
  rw [htel]
  simp [ψ, F]

/-- A function continuous on an open `U` and zero off the hyperplane `x₀ = 0` is zero on `U`. -/
theorem eqOn_zero_of_eqOn_zero_off_hyperplane {U : Set (EuclideanPoint 4)} (hU : IsOpen U)
    {g : EuclideanPoint 4 → ℍ} (hg : ContinuousOn g U) (h : ∀ y ∈ U, y 0 ≠ 0 → g y = 0) :
    EqOn g 0 U := by
  intro y hy
  by_cases hy0 : y 0 ≠ 0
  · exact h y hy hy0
  push Not at hy0
  have hpath : Tendsto (fun t : ℝ => y + t • (Pi.single 0 1 : EuclideanPoint 4)) (𝓝[>] 0) (𝓝 y) := by
    have : Continuous fun t : ℝ => y + t • (Pi.single 0 1 : EuclideanPoint 4) := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), y + t • (Pi.single 0 1 : EuclideanPoint 4) ∈ U :=
    hpath (hU.mem_nhds hy)
  have hlim := ((hg y hy).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hpath, hev⟩))
  refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr' ?_)
  filter_upwards [hev, self_mem_nhdsWithin] with t ht ht0
  refine (h _ ht ?_).symm
  simp [hy0, (show (0 : ℝ) < t from ht0).ne']

/-- **[BraMor, Theorem 3.1]**: `f ∈ C_k(U)` is left-`(k)`-monogenic iff
`∫_{∂I} dσ_x ∑_{j<k} ((−1)ʲ/j!) x₀ʲ Dʲf(x) = 0` for every box `I ⊆ U`. -/
theorem quaternionDirac_iterate_eqOn_zero_iff_boxFlux_layer {k : ℕ} (hk : 0 < k)
    {U : Set (EuclideanPoint 4)} (hU : IsOpen U) {f : EuclideanPoint 4 → ℍ} (hf : ContDiffOn ℝ k f U) :
    EqOn (quaternionDirac^[k] f) 0 U ↔
      ∀ a b, a ≤ b → Icc a b ⊆ U → quaternionBoxFlux a b (fun x => ∑ j ∈ Finset.range k,
        ((-1 : ℝ) ^ j / (j.factorial : ℝ)) • ((x 0) ^ j • (quaternionDirac^[j] f) x)) = 0 := by
  obtain ⟨l, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
  have hform : (fun x => ∑ j ∈ Finset.range (l + 1), ((-1 : ℝ) ^ j / (j.factorial : ℝ)) •
      ((x 0) ^ j • (quaternionDirac^[j] f) x)) = fun u => ∑ j ∈ Finset.range (l + 1),
        ((-u 0) ^ j / (j.factorial : ℝ)) • (quaternionDirac^[j] f) u := by
    funext x
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_smul, neg_pow]
    congr 1
    ring
  have hhs : ContDiffOn ℝ 1 (fun u => ∑ j ∈ Finset.range (l + 1),
      ((-u 0) ^ j / (j.factorial : ℝ)) • (quaternionDirac^[j] f) u) U :=
    ContDiffOn.sum fun j hj => ContDiffOn.smul
      (f := fun u : EuclideanPoint 4 => (-u 0) ^ j / (j.factorial : ℝ))
      (g := quaternionDirac^[j] f) (by fun_prop)
      (contDiffOn_quaternionDirac_iterate (m := 1) j hU
        (hf.of_le (by exact_mod_cast (show 1 + j ≤ l + 1 by have := Finset.mem_range.1 hj; omega))))
  rw [hform]
  constructor
  · intro hD a b hab hsub
    refine quaternionBoxFlux_eq_zero hab hU hsub hhs fun y hy => ?_
    rw [quaternionDirac_layer_eq hU hf hy, hD hy, Pi.zero_apply, smul_zero]
  · intro hflux
    obtain ⟨-, hhD⟩ := quaternion_morera hU hhs.continuousOn hflux
    have hDk : ContinuousOn (quaternionDirac^[l + 1] f) U :=
      (contDiffOn_quaternionDirac_iterate (m := 0) (l + 1) hU (by simpa using hf)).continuousOn
    refine eqOn_zero_of_eqOn_zero_off_hyperplane hU hDk fun y hy hy0 => ?_
    have h := hhD hy
    rw [quaternionDirac_layer_eq hU hf hy, Pi.zero_apply] at h
    refine (smul_eq_zero.1 h).resolve_left ?_
    exact div_ne_zero (pow_ne_zero _ (neg_ne_zero.2 hy0)) (by positivity)

/-- **[BraMor, Theorem 3.2]** (Morera's theorem): `f` is left-`(k)`-monogenic in `U` iff `f` is
continuous in `U` and there is a left-`(k−1)`-monogenic `g` with `∫_{∂I} dσ f = ∫_I g dx⁴` for every
box `I ⊆ U`: the areolar `D`-derivative of `f` is left-`(k−1)`-monogenic. -/
theorem quaternion_morera_iterate {k : ℕ} (hk : 0 < k) {U : Set (EuclideanPoint 4)} (hU : IsOpen U)
    {f : EuclideanPoint 4 → ℍ} :
    (ContDiffOn ℝ k f U ∧ EqOn (quaternionDirac^[k] f) 0 U) ↔
      ContinuousOn f U ∧ ∃ g : EuclideanPoint 4 → ℍ,
        (ContDiffOn ℝ (k - 1 : ℕ) g U ∧ EqOn (quaternionDirac^[k - 1] g) 0 U) ∧
        ∀ a b, a ≤ b → Icc a b ⊆ U → quaternionBoxFlux a b f = ∫ x in Icc a b, g x := by
  obtain ⟨l, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  constructor
  · rintro ⟨hf, hD⟩
    have hs := contDiffOn_of_quaternionDirac_iterate_eqOn_zero hU hf hD
    refine ⟨hs.continuousOn, quaternionDirac f,
      ⟨contDiffOn_quaternionDirac_iterate (m := l) 1 hU (hs.of_le (by exact_mod_cast le_top)),
        fun y hy => ?_⟩, fun a b hab hsub =>
          quaternionBoxFlux_eq_integral hab hU hsub (hs.of_le (by exact_mod_cast le_top))⟩
    rw [← Function.iterate_succ_apply quaternionDirac]; exact hD hy
  · rintro ⟨hf, g, ⟨hg, hgD⟩, hflux⟩
    have hgs : ContDiffOn ℝ ∞ g U := contDiffOn_of_quaternionDirac_iterate_eqOn_zero hU hg hgD
    set G : ℕ → EuclideanPoint 4 → ℍ := fun m => quaternionOuterData l (fun j => quaternionDirac^[j] g) m
    have hGs : ∀ m, ContDiffOn ℝ ∞ (G m) U := fun m => contDiffOn_quaternionOuterData hU hgs
    have hGD : ∀ m, EqOn (quaternionDirac (G m)) 0 U := fun m y hy => by
      have := quaternionDirac_outerData_eqOn_zero hU hgs hgD 0 m hy
      simp only [zero_sub] at this
      exact this
    set H : EuclideanPoint 4 → ℍ := fun y => ∑ m ∈ Finset.range l, axisPower (m + 1) (y 0) • G m y
    have hterm : ∀ m, ContDiffOn ℝ ∞ (fun y => axisPower (m + 1) (y 0) • G m y) U := fun m =>
      contDiffOn_axisPower_smul (m + 1) (hGs m)
    have hHs : ContDiffOn ℝ ∞ H U := ContDiffOn.sum fun m _ => hterm m
    have hHD : EqOn (quaternionDirac H) g U := fun y hy => by
      have h1 := quaternionDirac_iterate_finset_sum (s := Finset.range l)
        (F := fun m y => axisPower (m + 1) (y 0) • G m y) hU (fun m _ => hterm m) 1 hy
      simp only [Function.iterate_one] at h1
      rw [h1]
      have h2 : ∀ m ∈ Finset.range l, quaternionDirac (fun y => axisPower (m + 1) (y 0) • G m y) y =
          axisPower m (y 0) • G m y := fun m _ => by
        have := quaternionDirac_iterate_axisPower_smul_eqOn hU (hGs m) (hGD m) (m := m + 1) (j := 1) (by omega) hy
        simpa using this
      rw [Finset.sum_congr rfl h2]
      rcases Nat.eq_zero_or_pos l with rfl | hl
      · have := hgD hy; simpa using this.symm
      · exact sum_axisPower_smul_quaternionOuterData hl _ y
    have hHk : EqOn (quaternionDirac^[l + 1] H) 0 U := fun y hy => by
      rw [quaternionDirac_iterate_finset_sum (s := Finset.range l)
        (F := fun m y => axisPower (m + 1) (y 0) • G m y) hU (fun m _ => hterm m) (l + 1) hy]
      exact Finset.sum_eq_zero fun m hm => quaternionDirac_iterate_axisPower_smul_eqOn_zero hU
        (hGs m) (hGD m) (by have := Finset.mem_range.1 hm; omega) hy
    have hw : ∀ a b, a ≤ b → Icc a b ⊆ U → quaternionBoxFlux a b (fun y => f y - H y) = 0 :=
      fun a b hab hsub => by
        rw [quaternionBoxFlux_sub hab (hf.mono hsub) (hHs.continuousOn.mono hsub), hflux a b hab hsub,
          quaternionBoxFlux_eq_integral hab hU hsub (hHs.of_le (by exact_mod_cast le_top)),
          setIntegral_congr_fun measurableSet_Icc fun x hx => hHD (hsub hx), sub_self]
    obtain ⟨hws, hwD⟩ := quaternion_morera hU (hf.sub hHs.continuousOn) hw
    have hfs : ContDiffOn ℝ ∞ f U := (hws.add hHs).congr fun y _ => by simp
    refine ⟨hfs.of_le (by exact_mod_cast le_top), fun y hy => ?_⟩
    have hsplit := quaternionDirac_iterate_add_eqOn hU hws hHs (l + 1) hy
    simp only [Pi.sub_apply, sub_add_cancel] at hsplit
    rw [hsplit, hHk hy, Pi.zero_apply, add_zero, Function.iterate_succ_apply]
    exact quaternionDirac_iterate_eqOn_zero_of_eqOn_zero hU hwD l hy

/-! ## The areolar `D`-derivative -/

theorem closedBall_eq_Icc_four (x : EuclideanPoint 4) {r : ℝ} (hr : 0 ≤ r) :
    Metric.closedBall x r = Icc (x - fun _ => r) (x + fun _ => r) := by
  ext y
  simp only [closedBall_pi x hr, Set.mem_pi, Set.mem_univ, true_implies, Real.closedBall_eq_Icc,
    Set.mem_Icc, Pi.le_def, Pi.sub_apply, Pi.add_apply]
  exact ⟨fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩, fun h i => ⟨h.1 i, h.2 i⟩⟩

/-- **A locally integrable function with vanishing integrals over all boxes in an open set
vanishes almost everywhere there**, by Lebesgue's differentiation theorem on cubes. -/
theorem ae_eq_zero_of_setIntegral_Icc_eq_zero {U : Set (EuclideanPoint 4)} (hU : IsOpen U)
    {u : EuclideanPoint 4 → ℍ} (hu : LocallyIntegrableOn u U)
    (h : ∀ a b, a ≤ b → Icc a b ⊆ U → ∫ x in Icc a b, u x = 0) :
    ∀ᵐ x ∂(volume.restrict U), u x = 0 := by
  have hr : ∀ x ∈ U, ∃ r > 0, Metric.closedBall x (2 * r) ⊆ U := fun x hx => by
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU x hx
    exact ⟨ε / 4, by positivity, (Metric.closedBall_subset_ball (by linarith)).trans hball⟩
  choose! r hr0 hrU using hr
  obtain ⟨T, hTU, hTc, hTeq⟩ := TopologicalSpace.isOpen_biUnion_countable U (fun x => Metric.ball x (r x))
    fun x _ => Metric.isOpen_ball
  have hcover : U = ⋃ x ∈ T, Metric.ball x (r x) := by
    rw [hTeq]
    exact Subset.antisymm (fun y hy => mem_iUnion₂.2 ⟨y, hy, Metric.mem_ball_self (hr0 y hy)⟩)
      (iUnion₂_subset fun x hx => (Metric.ball_subset_closedBall.trans
        (Metric.closedBall_subset_closedBall (by linarith [hr0 x hx]))).trans (hrU x hx))
  rw [hcover, ae_restrict_biUnion_iff _ hTc]
  intro x hx
  have hxU := hTU hx
  set K := Metric.closedBall x (2 * r x)
  have hKU : K ⊆ U := hrU x hxU
  have hvi : Integrable (K.indicator u) :=
    (hu.integrableOn_compact_subset hKU (isCompact_closedBall x _)).integrable_indicator
      Metric.isClosed_closedBall.measurableSet
  have hae := IsUnifLocDoublingMeasure.ae_tendsto_average (μ := (volume : Measure (EuclideanPoint 4)))
    hvi.locallyIntegrable 1
  rw [ae_restrict_iff' Metric.isOpen_ball.measurableSet]
  filter_upwards [hae] with y hy hyB
  have hlim := hy (fun _ => y) id tendsto_id (eventually_nhdsWithin_of_forall fun δ (hδ : 0 < δ) => by
    simp [hδ.le])
  have hyK : y ∈ K := (Metric.ball_subset_closedBall.trans
    (Metric.closedBall_subset_closedBall (by linarith [hr0 x hxU]))) hyB
  have hzero : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ⨍ z in Metric.closedBall y (id δ), K.indicator u z = 0 := by
    have hpos : 0 < r x - dist y x := by rw [Metric.mem_ball] at hyB; linarith
    filter_upwards [Ioo_mem_nhdsGT hpos] with δ hδ
    have hsub : Metric.closedBall y δ ⊆ K := fun z hz => by
      rw [Metric.mem_closedBall] at hz ⊢
      have := dist_triangle z y x
      have := hδ.2
      linarith [hr0 x hxU]
    rw [setAverage_eq, setIntegral_indicator Metric.isClosed_closedBall.measurableSet, id,
      inter_eq_left.2 hsub, closedBall_eq_Icc_four y hδ.1.le,
      h _ _ (fun i => by simp; linarith [hδ.1]) (by rw [← closedBall_eq_Icc_four y hδ.1.le]; exact hsub.trans hKU),
      smul_zero]
  have := tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hzero.mono fun δ hδ => hδ.symm))
  rwa [indicator_of_mem hyK] at this

/-- **The left areolar `D`-derivative** [BraMor, Definition 2.1]: `f` integrable on the boundary of
every box `I ⊆ U` has the areolar `D`-derivative `g ∈ L¹_loc(U)` when `∫_{∂I} dσ f = ∫_I g dx⁴` for every
box `I ⊆ U`. -/
def IsQuaternionAreolarDerivative (f g : EuclideanPoint 4 → ℍ) (U : Set (EuclideanPoint 4)) : Prop :=
  (∀ a b, a ≤ b → Icc a b ⊆ U → ∀ i : Fin 4,
    IntegrableOn (fun x => f (i.insertNth (b i) x)) (Icc (a ∘ i.succAbove) (b ∘ i.succAbove)) ∧
    IntegrableOn (fun x => f (i.insertNth (a i) x)) (Icc (a ∘ i.succAbove) (b ∘ i.succAbove))) ∧
  LocallyIntegrableOn g U ∧
  ∀ a b, a ≤ b → Icc a b ⊆ U → quaternionBoxFlux a b f = ∫ x in Icc a b, g x

/-- **[BraMor, Proposition 2.1]**: for `f ∈ C₁(U)` the classical `D`-derivative is an areolar
`D`-derivative, and every areolar `D`-derivative of `f` is `Df` almost everywhere in `U`. -/
theorem isQuaternionAreolarDerivative_quaternionDirac {U : Set (EuclideanPoint 4)} (hU : IsOpen U)
    {f : EuclideanPoint 4 → ℍ} (hf : ContDiffOn ℝ 1 f U) :
    IsQuaternionAreolarDerivative f (quaternionDirac f) U ∧
      ∀ g, IsQuaternionAreolarDerivative f g U → ∀ᵐ x ∂(volume.restrict U), g x = quaternionDirac f x := by
  have hDc : ContinuousOn (quaternionDirac f) U := by
    have := quaternionDirac_eq_sum (f := f)
    have hdfc : ContinuousOn (fun x => fderiv ℝ f x) U := hf.continuousOn_fderiv_of_isOpen hU le_rfl
    refine (continuousOn_finsetSum _ fun i _ => continuousOn_const.mul
      (hdfc.clm_apply continuousOn_const)).congr fun x _ => this x
  have hface : ∀ a b, a ≤ b → Icc a b ⊆ U → ∀ i : Fin 4,
      IntegrableOn (fun x => f (i.insertNth (b i) x)) (Icc (a ∘ i.succAbove) (b ∘ i.succAbove)) ∧
      IntegrableOn (fun x => f (i.insertNth (a i) x)) (Icc (a ∘ i.succAbove) (b ∘ i.succAbove)) :=
    fun a b hab hsub i => ⟨integrableOn_quaternion_face (hf.continuousOn.mono hsub) i ⟨hab i, le_rfl⟩,
      integrableOn_quaternion_face (hf.continuousOn.mono hsub) i ⟨le_rfl, hab i⟩⟩
  refine ⟨⟨hface, hDc.locallyIntegrableOn hU.measurableSet,
    fun a b hab hsub => quaternionBoxFlux_eq_integral hab hU hsub hf⟩, fun g hg => ?_⟩
  have hz := ae_eq_zero_of_setIntegral_Icc_eq_zero hU (u := fun x => g x - quaternionDirac f x)
    (hg.2.1.sub (hDc.locallyIntegrableOn hU.measurableSet)) fun a b hab hsub => by
      rw [integral_sub ((hg.2.1.integrableOn_compact_subset hsub isCompact_Icc))
        ((hDc.mono hsub).integrableOn_compact isCompact_Icc), ← hg.2.2 a b hab hsub,
        quaternionBoxFlux_eq_integral hab hU hsub hf, sub_self]
  filter_upwards [hz] with x hx
  exact sub_eq_zero.1 hx

/-- **[BraMor, Proposition 3.1]**: `f` is left-`(1)`-monogenic in `U` iff `f` is continuous and
areolar `D`-differentiable in `U` with vanishing areolar `D`-derivative. -/
theorem quaternion_morera_areolar {U : Set (EuclideanPoint 4)} (hU : IsOpen U)
    {f : EuclideanPoint 4 → ℍ} :
    (ContDiffOn ℝ 1 f U ∧ EqOn (quaternionDirac f) 0 U) ↔
      ContinuousOn f U ∧ IsQuaternionAreolarDerivative f 0 U := by
  constructor
  · rintro ⟨hf, hD⟩
    obtain ⟨⟨hface, -, -⟩, -⟩ := isQuaternionAreolarDerivative_quaternionDirac hU hf
    exact ⟨hf.continuousOn, hface, locallyIntegrableOn_zero, fun a b hab hsub => by
      rw [quaternionBoxFlux_eq_zero hab hU hsub hf hD]; simp⟩
  · rintro ⟨hf, -, -, hflux⟩
    obtain ⟨hs, hD⟩ := quaternion_morera hU hf fun a b hab hsub => by simpa using hflux a b hab hsub
    exact ⟨hs.of_le (by exact_mod_cast le_top), hD⟩

end CliffordAnalysis
