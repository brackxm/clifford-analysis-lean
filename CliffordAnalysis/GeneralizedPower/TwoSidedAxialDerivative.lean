/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedPower.TwoSidedAxialConverse
public import ClassicalAnalysis.Calculus.TwoSidedVekuaPrimitive

/-!
# Axial two-sided monogenic functions as derivatives of axial monogenic functions

[PSS17b, §4, pp. 14–15]. For an axial left monogenic function `f = (M + (x/r)N) Pₖ,ₗ`
(`radialAxialMul m M N P`), `Pₖ,ₗ` a homogeneous two-sided monogenic `l`-vector, the right action
`f(∂ₓ₀ − ∂ₓ) = ∂ₓ₀f − ∑ⱼ (∂ₓⱼf) eⱼ` (`smoothCKRightConjugateDirac`) is axial two-sided monogenic,
and every axial two-sided monogenic function is locally of this form up to a multiple of
`Pₖ,ₗ`:

* `smoothCKRightConjugateDirac_radialAxialMul` — **the display (19)**: `f(∂ₓ₀ − ∂ₓ)` is
  `A Pₖ,ₗ + B x Pₖ,ₗ + C Pₖ,ₗ x + D x Pₖ,ₗ x` with `A = ∂ₓ₀M − μₗN/r`, `B = ∂ₓ₀N/r`,
  `C = −∂ᵣM/r`, `D = −∂ᵣ(N/r)/r`, `μₗ = (−1)ˡ(2l − m)`, for `C¹` coefficients `M`, `N`; `B = C`
  by the second Vekua equation (`vekua_coeff_eq`);
* `isTwoSidedMonogenic_smoothCKRightConjugateDirac_radialAxialMul` — **[PSS17b, p. 14]: for `M`,
  `N` of class `C²` solving the Vekua system (4), `f(∂ₓ₀ − ∂ₓ)` is two-sided monogenic**: its
  coefficients solve (7) (`twoSidedVekuaOn_of_vekua`);
* `exists_radialAxialMul_sub_smoothCKRightConjugateDirac_eq_smul` — **[PSS17b, Theorem 6]**: an
  axial two-sided monogenic `F` on `Ξ* `, `Ξ` an open set of the half plane containing
  `[a₁, b₁] × [a₂, b₂]`, is `f(∂ₓ₀ − ∂ₓ) + c Pₖ,ₗ` on `U*` for an open box `U ⊇ [a₁, b₁] × [a₂, b₂]`
  in `Ξ`, an axial left monogenic `f` on `U*` and a real constant `c`; the primitives `M`, `N` are
  those of the proof (`exists_vekua_primitive_of_twoSidedVekuaOn`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis

variable {m : ℕ}

/-- **The right action of `∂ₓ₀ − ∂ₓ`** [PSS17b, p. 14]:
`F(∂ₓ₀ − ∂ₓ) = ∂ₓ₀F − ∑ⱼ (∂ₓⱼF) eⱼ`, the spatial part acting on each slice `x₀ = const`. -/
def smoothCKRightConjugateDirac (F : ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m) :
    ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m :=
  fun p => smoothCKTimeDerivative F p - smoothRightDirac (fun x => F (p.1, x)) p.2

/-- `(M + (x/r)N) Pₖ,ₗ = M Pₖ,ₗ + (N/r) x Pₖ,ₗ`. -/
theorem radialAxialMul_eq_twoSidedAxialMul (M N : (Fin 2 → ℝ) → ℝ)
    (P : EuclideanPoint m → EuclideanCliffordAlgebra m) :
    radialAxialMul m M N P = twoSidedAxialMul m M (fun t => N t / t 1) 0 0 P := by
  funext p
  simp only [radialAxialMul, twoSidedAxialMul, radialPlanePoint, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Pi.zero_apply, zero_smul, add_zero, add_mul, smul_mul_assoc,
    one_mul, smul_smul, div_eq_mul_inv]

variable {Ξ : Set (Fin 2 → ℝ)} {k l : ℕ} {P : EuclideanPoint m → EuclideanCliffordAlgebra m}

private theorem contDiffOn_div_coord_one (hpos : ∀ t ∈ Ξ, 0 < t 1) {n : WithTop ℕ∞}
    {N : (Fin 2 → ℝ) → ℝ} (hN : ContDiffOn ℝ n N Ξ) :
    ContDiffOn ℝ n (fun t => N t / t 1) Ξ :=
  hN.div ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).contDiff).contDiffOn
    fun t ht => (hpos t ht).ne'

/-- **[PSS17b, (19)], p. 14: `[(M + (x/r)N) Pₖ,ₗ](∂ₓ₀ − ∂ₓ)`**: on `Ξ*`, for `M`, `N` of class
`C¹` on `Ξ`, it is `A Pₖ,ₗ + B x Pₖ,ₗ + C Pₖ,ₗ x + D x Pₖ,ₗ x` with `A = ∂ₓ₀M − μₗN/r`,
`B = ∂ₓ₀N/r`, `C = −∂ᵣM/r`, `D = −∂ᵣ(N/r)/r`. -/
theorem smoothCKRightConjugateDirac_radialAxialMul (hΞ : IsOpen Ξ) (hpos : ∀ t ∈ Ξ, 0 < t 1)
    (hP : IsHomogeneousTwoSided k l P) {M N : (Fin 2 → ℝ) → ℝ} (hM : ContDiffOn ℝ 1 M Ξ)
    (hN : ContDiffOn ℝ 1 N Ξ) :
    EqOn (smoothCKRightConjugateDirac (radialAxialMul m M N P))
      (twoSidedAxialMul m (fun t => coordDeriv 0 M t - twoSidedMu m l * (N t / t 1))
        (fun t => coordDeriv 0 N t / t 1) (fun t => -(coordDeriv 1 M t / t 1))
        (fun t => -(coordDeriv 1 (fun s => N s / s 1) t / t 1)) P)
      (radialAxialDomain m Ξ) := by
  intro p hp
  have hn := contDiffOn_div_coord_one hpos hN
  have c0 : ContDiffOn ℝ 1 (0 : (Fin 2 → ℝ) → ℝ) Ξ := contDiffOn_const
  rw [radialAxialMul_eq_twoSidedAxialMul]
  simp only [smoothCKRightConjugateDirac]
  rw [smoothCKTimeDerivative_twoSidedAxialMul hΞ hpos hP.smooth hM hn c0 c0 hp,
    smoothRightDirac_twoSidedAxialMul hΞ hpos hP hM hn c0 c0 hp]
  obtain ⟨t, ht_def⟩ : ∃ t, t = radialPlanePoint p.1 (Real.sqrt (euclideanNormSq p.2)) :=
    ⟨_, rfl⟩
  have ht : t ∈ Ξ := by rw [ht_def]; exact hp
  have h1 : t 1 ≠ 0 := (hpos t ht).ne'
  have hd0 := coordDeriv_zero_div_coord_one
    ((hN.contDiffAt (hΞ.mem_nhds ht)).differentiableAt one_ne_zero) h1
  simp only [twoSidedAxialMul, ← ht_def, coordDeriv_zero, Pi.zero_apply, hd0, twoSidedMu]
  match_scalars <;> field_simp <;> ring

/-- A two-sided monogenic function on an open `Ω` stays so after a change off `Ω`. -/
private theorem isTwoSidedMonogenic_congr {Ω : Set (ℝ × EuclideanPoint m)} (hΩ : IsOpen Ω)
    {F G : ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m} (hFG : EqOn F G Ω)
    (hF : SmoothCKMonogenicOnNhd F Ω ∧ ∀ p ∈ Ω, smoothCKRightDirac F p = 0) :
    SmoothCKMonogenicOnNhd G Ω ∧ ∀ p ∈ Ω, smoothCKRightDirac G p = 0 := by
  have hev : ∀ p ∈ Ω, F =ᶠ[𝓝 p] G := fun p hp =>
    Filter.eventually_of_mem (hΩ.mem_nhds hp) fun q hq => hFG hq
  refine ⟨fun p hp => ⟨(hF.1 p hp).1.congr_of_eventuallyEq ?_, ?_⟩, fun p hp => ?_⟩
  · exact ((hev p hp).fun_comp (euclideanCliffordCoordinateEquiv m)).symm
  · rw [← smoothCKDirac_congr_of_eventuallyEq (hev p hp)]; exact (hF.1 p hp).2
  · have hs : (fun x => F (p.1, x)) =ᶠ[𝓝 p.2] fun x => G (p.1, x) := by
      have hx : Filter.Tendsto (fun y : EuclideanPoint m => (p.1, y)) (𝓝 p.2) (𝓝 p) :=
        (continuous_const.prodMk continuous_id).tendsto p.2
      exact hx.eventually (hev p hp)
    have hr : smoothRightDirac (fun x => F (p.1, x)) p.2 =
        smoothRightDirac (fun x => G (p.1, x)) p.2 :=
      Finset.sum_congr rfl fun i _ => by rw [smoothPartial_congr_of_eventuallyEq i hs]
    rw [← hF.2 p hp]
    simp only [smoothCKRightDirac]
    rw [smoothCKTimeDerivative_congr_of_eventuallyEq (hev p hp), hr]

/-- **[PSS17b, p. 14]: if `(M + (x/r)N) Pₖ,ₗ` is axial left monogenic, then
`[(M + (x/r)N) Pₖ,ₗ](∂ₓ₀ − ∂ₓ)` is axial two-sided monogenic** in `Ξ*`, for `M`, `N` of class `C²`
on the open `Ξ ⊂ ℝ²₊` solving the Vekua system (4): its coefficients (19) solve (7) with `C = B`. -/
theorem isTwoSidedMonogenic_smoothCKRightConjugateDirac_radialAxialMul (hΞ : IsOpen Ξ)
    (hpos : ∀ t ∈ Ξ, 0 < t 1) (hP : IsHomogeneousTwoSided k l P) {M N : (Fin 2 → ℝ) → ℝ}
    (hM : ContDiffOn ℝ 2 M Ξ) (hN : ContDiffOn ℝ 2 N Ξ)
    (h₁ : ∀ t ∈ Ξ, coordDeriv 0 M t - coordDeriv 1 N t = (2 * k + m - 1) / t 1 * N t)
    (h₂ : ∀ t ∈ Ξ, coordDeriv 0 N t + coordDeriv 1 M t = 0) :
    SmoothCKMonogenicOnNhd (smoothCKRightConjugateDirac (radialAxialMul m M N P))
        (radialAxialDomain m Ξ) ∧
      ∀ p ∈ radialAxialDomain m Ξ,
        smoothCKRightDirac (smoothCKRightConjugateDirac (radialAxialMul m M N P)) p = 0 := by
  have hn := contDiffOn_div_coord_one hpos hN
  have hA : ContDiffOn ℝ 1 (fun t => coordDeriv 0 M t - twoSidedMu m l * (N t / t 1)) Ξ :=
    (contDiffOn_coordDeriv_of_contDiffOn_two hΞ hM 0).sub
      (contDiffOn_const.mul (hn.of_le (by norm_num)))
  have hB : ContDiffOn ℝ 1 (fun t => coordDeriv 0 N t / t 1) Ξ :=
    contDiffOn_div_coord_one hpos (contDiffOn_coordDeriv_of_contDiffOn_two hΞ hN 0)
  have hD : ContDiffOn ℝ 1 (fun t => -(coordDeriv 1 (fun s => N s / s 1) t / t 1)) Ξ :=
    (contDiffOn_div_coord_one hpos (contDiffOn_coordDeriv_of_contDiffOn_two hΞ hn 1)).neg
  have hV := twoSidedVekuaOn_of_vekua (l := l) hΞ hpos hM hN h₁ h₂
  have h0 := isTwoSidedMonogenic_twoSidedAxialMul (P := P) hΞ hpos hP hA hB hD hV
  refine isTwoSidedMonogenic_congr (isOpen_radialAxialDomain hΞ hpos) (fun p hp => ?_) h0
  rw [smoothCKRightConjugateDirac_radialAxialMul hΞ hpos hP (hM.of_le (by norm_num))
    (hN.of_le (by norm_num)) hp]
  simp only [twoSidedAxialMul, vekua_coeff_eq h₂ _ hp]

/-- **[PSS17b, Theorem 6], p. 14.** Let `Pₖ,ₗ` be a homogeneous two-sided monogenic `l`-vector,
`1 ≤ l ≤ m − 1`, and `F = A Pₖ,ₗ + B x Pₖ,ₗ + C Pₖ,ₗ x + D x Pₖ,ₗ x`, `A, B, C, D` of class `C¹`,
two-sided monogenic in `Ξ*` for an open `Ξ ⊂ ℝ²₊` containing `[a₁, b₁] × [a₂, b₂]`. Then on `U*`,
`U ⊆ Ξ` an open box containing `[a₁, b₁] × [a₂, b₂]`, there are an axial left monogenic function
`(M + (x/r)N) Pₖ,ₗ`, `M`, `N` of class `C¹` on `U`, and a real constant `c` with
`F − [(M + (x/r)N) Pₖ,ₗ](∂ₓ₀ − ∂ₓ) = c Pₖ,ₗ`. -/
theorem exists_radialAxialMul_sub_smoothCKRightConjugateDirac_eq_smul (hΞ : IsOpen Ξ)
    (hpos : ∀ t ∈ Ξ, 0 < t 1) (hP : IsHomogeneousTwoSided k l P) (hl : 1 ≤ l) (hlm : l < m)
    {A B C D : (Fin 2 → ℝ) → ℝ} (hA : ContDiffOn ℝ 1 A Ξ) (hB : ContDiffOn ℝ 1 B Ξ)
    (hC : ContDiffOn ℝ 1 C Ξ) (hD : ContDiffOn ℝ 1 D Ξ)
    (hF : SmoothCKMonogenicOnNhd (twoSidedAxialMul m A B C D P) (radialAxialDomain m Ξ) ∧
      ∀ p ∈ radialAxialDomain m Ξ, smoothCKRightDirac (twoSidedAxialMul m A B C D P) p = 0)
    {a₁ b₁ a₂ b₂ : ℝ} (hrect : {t : Fin 2 → ℝ | t 0 ∈ Icc a₁ b₁ ∧ t 1 ∈ Icc a₂ b₂} ⊆ Ξ) :
    ∃ U : Set (Fin 2 → ℝ), IsOpen U ∧ U ⊆ Ξ ∧
      {t : Fin 2 → ℝ | t 0 ∈ Icc a₁ b₁ ∧ t 1 ∈ Icc a₂ b₂} ⊆ U ∧
      ∃ M N : (Fin 2 → ℝ) → ℝ, ContDiffOn ℝ 1 M U ∧ ContDiffOn ℝ 1 N U ∧
        SmoothCKMonogenicOnNhd (radialAxialMul m M N P) (radialAxialDomain m U) ∧
        ∃ c : ℝ, ∀ p ∈ radialAxialDomain m U, twoSidedAxialMul m A B C D P p -
          smoothCKRightConjugateDirac (radialAxialMul m M N P) p = c • P p.2 := by
  have hm : 1 ≤ m := by omega
  -- an open box `U ⊆ Ξ` around the rectangle
  obtain ⟨U, hUo, hUΞ, hrU, hbox⟩ : ∃ U : Set (Fin 2 → ℝ), IsOpen U ∧ U ⊆ Ξ ∧
      {t : Fin 2 → ℝ | t 0 ∈ Icc a₁ b₁ ∧ t 1 ∈ Icc a₂ b₂} ⊆ U ∧
      (U = ∅ ∨ ∃ p q u v : ℝ, 0 < u ∧ a₁ ∈ Ioo p q ∧ a₂ ∈ Ioo u v ∧ U = openPlaneBox p q u v) := by
    by_cases hne : a₁ ≤ b₁ ∧ a₂ ≤ b₂
    · obtain ⟨ε, hε, hεΞ⟩ := exists_openPlaneBox_subset hΞ hne.1 hne.2 hrect
      have ha₂ : 0 < a₂ := hpos _ (hrect (show ![a₁, a₂] ∈ _ from
        ⟨by simpa using hne.1, by simpa using hne.2⟩))
      set ε' := min ε (a₂ / 2)
      have hε' : 0 < ε' := lt_min hε (half_pos ha₂)
      have hsub : openPlaneBox (a₁ - ε') (b₁ + ε') (a₂ - ε') (b₂ + ε') ⊆
          openPlaneBox (a₁ - ε) (b₁ + ε) (a₂ - ε) (b₂ + ε) := by
        have : ε' ≤ ε := min_le_left _ _
        rintro t ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
        exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      refine ⟨_, isOpen_openPlaneBox _ _ _ _, hsub.trans hεΞ, fun t ht => ?_,
        Or.inr ⟨_, _, _, _, ?_, ⟨by linarith, by linarith [hne.1]⟩,
          ⟨by linarith, by linarith [hne.2]⟩, rfl⟩⟩
      · exact ⟨⟨by linarith [ht.1.1], by linarith [ht.1.2]⟩,
          ⟨by linarith [ht.2.1], by linarith [ht.2.2]⟩⟩
      · have : ε' ≤ a₂ / 2 := min_le_right _ _
        linarith
    · refine ⟨∅, isOpen_empty, empty_subset _, fun t ht => ?_, Or.inl rfl⟩
      exact hne ⟨ht.1.1.trans ht.1.2, ht.2.1.trans ht.2.2⟩
  have hposU : ∀ t ∈ U, 0 < t 1 := fun t ht => hpos t (hUΞ ht)
  -- the primitives `M`, `N`
  obtain ⟨M, N, hM, hN, hvek, c, hc⟩ : ∃ M N : (Fin 2 → ℝ) → ℝ, ContDiffOn ℝ 1 M U ∧
      ContDiffOn ℝ 1 N U ∧
      (∀ t ∈ U, coordDeriv 0 M t - coordDeriv 1 N t = (2 * k + m - 1) / t 1 * N t ∧
        coordDeriv 0 N t + coordDeriv 1 M t = 0) ∧
      ∃ c : ℝ, ∀ p ∈ radialAxialDomain m U, twoSidedAxialMul m A B C D P p -
        smoothCKRightConjugateDirac (radialAxialMul m M N P) p = c • P p.2 := by
    rcases hbox with rfl | ⟨p, q, u, v, hu, hx₁, hc, rfl⟩
    · refine ⟨0, 0, contDiffOn_const, contDiffOn_const, fun t ht => ht.elim, 0,
        fun p hp => (show False from hp).elim⟩
    by_cases hP0 : P = 0
    · refine ⟨0, 0, contDiffOn_const, contDiffOn_const, fun t _ => by simp [coordDeriv_zero], 0,
        fun x hx => ?_⟩
      rw [smoothCKRightConjugateDirac_radialAxialMul (M := 0) (N := 0) (isOpen_openPlaneBox p q u v)
        hposU hP contDiffOn_const contDiffOn_const hx]
      simp [twoSidedAxialMul, hP0]
    obtain ⟨hCB, hV⟩ := eq_and_twoSidedVekuaOn_of_isTwoSidedMonogenic hΞ hpos hP hP0 hl hlm
      hA hB hC hD hF
    obtain ⟨M, N, hM, hN, hvek, c, hc⟩ := exists_vekua_primitive_of_twoSidedVekuaOn (l := l) hu
      hc hx₁ (hA.mono hUΞ) (hB.mono hUΞ) (hD.mono hUΞ)
      ⟨fun t ht => hV.eq₁ t (hUΞ ht), fun t ht => hV.eq₂ t (hUΞ ht),
        fun t ht => hV.eq₃ t (hUΞ ht), fun t ht => hV.eq₄ t (hUΞ ht)⟩
    refine ⟨M, N, hM, hN, hvek, c, fun x hx => ?_⟩
    rw [smoothCKRightConjugateDirac_radialAxialMul (isOpen_openPlaneBox p q u v) hposU hP hM hN hx]
    obtain ⟨t, ht_def⟩ : ∃ t, t = radialPlanePoint x.1 (Real.sqrt (euclideanNormSq x.2)) :=
      ⟨_, rfl⟩
    have ht : t ∈ openPlaneBox p q u v := by rw [ht_def]; exact hx
    obtain ⟨e₀, e₁, e₂, e₃⟩ := hc t ht
    have e₄ := hCB t (hUΞ ht)
    simp only [twoSidedAxialMul, ← ht_def, e₁, e₂, e₃, e₄, twoSidedMu]
    rw [show coordDeriv 0 M t - (-1) ^ l * (2 * l - m : ℝ) * (N t / t 1) = A t - c by
      linarith [e₀]]
    module
  refine ⟨U, hUo, hUΞ, hrU, M, N, hM, hN, ?_, c, hc⟩
  refine smoothCKMonogenicOnNhd_of_contDiffOn_one hm (isOpen_radialAxialDomain hUo hposU)
    (contDiffOn_ckCoordinates_radialAxialMul (k := 1) hposU hM hN hP.smooth) fun x hx => ?_
  rw [smoothCKDirac_radialAxialMul hUo hposU (lam := k) hM hN ⟨hP.smooth, hP.dirac⟩
    hP.smoothEuler_eq hx]
  obtain ⟨t, ht_def⟩ : ∃ t, t = radialPlanePoint x.1 (Real.sqrt (euclideanNormSq x.2)) :=
    ⟨_, rfl⟩
  have ht : t ∈ U := by rw [ht_def]; exact hx
  obtain ⟨e₁, e₂⟩ := hvek t ht
  have e₁' : coordDeriv 0 M t - coordDeriv 1 N t - (m + 2 * k - 1 : ℝ) / t 1 * N t = 0 := by
    rw [e₁]; ring
  have e₂' : coordDeriv 0 N t + coordDeriv 1 M t = 0 := e₂
  simp only [radialAxialMul, ← ht_def, e₁', e₂', zero_smul, add_zero, zero_mul]

end CliffordAnalysis
