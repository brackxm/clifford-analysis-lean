/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Calculus.InverseVekua
public import CliffordAnalysis.GeneralizedPower.FueterHigherOrder
public import CliffordAnalysis.GeneralizedPower.PolyanalyticFueterSce

/-!
# The inverse Fueter–Sce theorem on vertically convex slice domains

For odd `n = 2m + 1` and an axially symmetric slice domain `Ω_D`, `D ⊆ ℂ` open, preconnected,
symmetric under conjugation, meeting `ℝ` and **vertically convex towards the real axis** (with
`z = x₀ + iy` it contains the segment from `x₀` to `z`; balls, symmetric rectangles, convex
symmetric sets):

* `exists_isSliceMonogenicOn_smoothCKLaplacian_iterate_eq` — **the Fueter–Sce map
  `Δᵐ : SM(Ω_D) → AM(Ω_D)` is onto**: every monogenic
  `g = ∑_S (a_S(x₀, |x|²) + x b_S(x₀, |x|²)) e_S` on `Ω_D` is `Δᵐ f` for some slice monogenic `f`.
  The method is [CPSS14, Theorem 3, pp. 7–9] (`ClassicalAnalysis/Calculus/InverseVekua.lean`),
  integrating from the axis `r = 0` instead of from a line `r = c > 0`;
* `exists_polyFueterSceTau_eq_of_vertical`, `exists_polyFueterSceC_eq_of_vertical` —
  **[DDG23b, Remark 7.17], p. 31**: the polyanalytic Fueter–Sce maps `τ_{M+1}` and `C_{M+1}` are
  onto there.

The assembly from the plane part is stated for every `D` on which the plane part is solvable
(`InverseVekuaSolvable`, `exists_isSliceMonogenicOn_smoothCKLaplacian_iterate_eq_of_solvable`,
`exists_polyFueterSceTau_eq_of_solvable`, `exists_polyFueterSceC_eq_of_solvable`): vertically
convex `D` here (`inverseVekuaSolvable_of_vertical`), every `D` for `m = 0`
(`inverseVekuaSolvable_zero`), and `D` with simply connected upper half in
`GeneralizedPower/FueterSceInverseGlobal.lean`.

## The proof

Write `g = ∑_S (A_S(x₀, r) + ω B_S(x₀, r)) e_S` off the axis, `r = |x|`, `ω = x/r`, with
`A_S(t) = a_S(t₀, t₁²)` and `B_S(t) = t₁ b_S(t₀, t₁²)` read off `g` on the slice through `e₁`
(`axialCoeffA`, `axialCoeffB`: the coefficients of the even and odd parts `sliceEven`,
`sliceOdd`), so that they are smooth on `{t : t₀ + it₁ ∈ D}`, even and odd in `t₁`, whatever
`a_S`, `b_S` are. Monogenicity of `g` gives the Vekua-type system `∂₀A_S − ∂₁B_S = (2m/t₁) B_S`,
`∂₀B_S + ∂₁A_S = 0` for `t₁ > 0` (`smoothCKDirac_radialAxialMul`; the components separate
because `α + ωβ = 0` at `±ω` forces `α = β = 0`), and by parity its multiplied form
`t₁ (∂₀A_S − ∂₁B_S) = 2m B_S` across the axis. [CPSS14, (8)–(12)] with base line `c = 0` then
give an intrinsic `F_S = u_S + iv_S` holomorphic on `D` (the right-hand sides of (10), (11)
vanish; (12) is `β_{m−1}' = −K_m A_S(x₀, 0)`, solvable on the interval `D ∩ ℝ`), with
`(r⁻¹∂ᵣ)ᵐ u_S = A_S/(2m)!!` and `(∂ᵣ r⁻¹)ᵐ v_S = B_S/(2m)!!` for `r > 0`; for `m = 0`,
`F_S = A_S + iB_S`. With `f = ∑_S S_C[F_S] e_S`, the closed form of [PS10, Theorem 2]
(`planeRadialLaplacian_iterate_eqOn_of_cauchyRiemann`) gives `Δᵐ f = g` off the axis, and both
sides are smooth on `Ω_D`, so they agree on the axis too.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Complex ComplexConjugate Filter Topology Set intervalIntegral
open scoped Nat ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis

/-! ## The plane part -/

section Plane

/-- `(t₀, t₁) ↦ (t₀, −t₁)`. -/
private def planeRefl : (Fin 2 → ℝ) ≃L[ℝ] (Fin 2 → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun t => ![t 0, -t 1]
      invFun := fun t => ![t 0, -t 1]
      map_add' := fun s t => by ext i; fin_cases i <;> simp; ring
      map_smul' := fun c t => by ext i; fin_cases i <;> simp
      left_inv := fun t => by ext i; fin_cases i <;> simp
      right_inv := fun t => by ext i; fin_cases i <;> simp }

private theorem planeRefl_apply (t : Fin 2 → ℝ) : planeRefl t = ![t 0, -t 1] := rfl

@[simp] private theorem planeRefl_zero (t : Fin 2 → ℝ) : planeRefl t 0 = t 0 := rfl

@[simp] private theorem planeRefl_one (t : Fin 2 → ℝ) : planeRefl t 1 = -t 1 := rfl

@[simp] private theorem planeRefl_planeRefl (t : Fin 2 → ℝ) : planeRefl (planeRefl t) = t := by
  ext i; fin_cases i <;> simp [planeRefl_apply]

private theorem planeToC_planeRefl (t : Fin 2 → ℝ) :
    planeToC (planeRefl t) = conj (planeToC t) := by
  apply Complex.ext <;> simp [planeToC]

private theorem planeRefl_vec (x y : ℝ) : planeRefl ![x, y] = ![x, -y] := by
  ext i; fin_cases i <;> rfl

/-- `∂ᵢ(F ∘ R) = ±(∂ᵢF) ∘ R` for the reflection `R`. -/
private theorem coordDeriv_comp_planeRefl (F : (Fin 2 → ℝ) → ℝ) (t : Fin 2 → ℝ) :
    coordDeriv 0 (fun s => F (planeRefl s)) t = coordDeriv 0 F (planeRefl t) ∧
      coordDeriv 1 (fun s => F (planeRefl s)) t = -coordDeriv 1 F (planeRefl t) := by
  have h := planeRefl.comp_right_fderiv (f := F) (x := t)
  have e0 : planeRefl (Pi.single 0 1) = Pi.single 0 1 := by
    ext i; fin_cases i <;> simp
  have e1 : planeRefl (Pi.single 1 1) = -Pi.single 1 1 := by
    ext i; fin_cases i <;> simp
  simp only [coordDeriv]
  change fderiv ℝ (F ∘ planeRefl) t _ = _ ∧ fderiv ℝ (F ∘ planeRefl) t _ = _
  rw [h]
  simp only [ContinuousLinearMap.coe_comp, ContinuousLinearEquiv.coe_coe, Function.comp_apply,
    e0, e1, map_neg]
  exact ⟨trivial, trivial⟩

private theorem coordDeriv_even {F : (Fin 2 → ℝ) → ℝ} (hF : ∀ t, F (planeRefl t) = F t)
    (t : Fin 2 → ℝ) :
    coordDeriv 0 F t = coordDeriv 0 F (planeRefl t) ∧
      coordDeriv 1 F t = -coordDeriv 1 F (planeRefl t) := by
  have e : (fun s => F (planeRefl s)) = F := funext hF
  have h := coordDeriv_comp_planeRefl F t
  rwa [e] at h

private theorem coordDeriv_odd {F : (Fin 2 → ℝ) → ℝ} (hF : ∀ t, F (planeRefl t) = -F t)
    (t : Fin 2 → ℝ) :
    coordDeriv 0 F t = -coordDeriv 0 F (planeRefl t) ∧
      coordDeriv 1 F t = coordDeriv 1 F (planeRefl t) := by
  have e : (fun s => F (planeRefl s)) = fun s => -F s := funext hF
  have h := coordDeriv_comp_planeRefl F t
  have n0 : ∀ i, coordDeriv i (fun s => -F s) t = -coordDeriv i F t := fun i => by
    simp [coordDeriv]
  rw [e, n0, n0] at h
  constructor <;> linarith [h.1, h.2]

/-- **The Vekua-type system in the multiplied form across the axis**: for `A` even and `B` odd in
`t₁`, `∂₀A − ∂₁B = (2N/t₁) B` and `∂₀B + ∂₁A = 0` for `t₁ > 0` give
`t₁ (∂₀A − ∂₁B) = 2N B` and `∂₀B + ∂₁A = 0` everywhere on a reflection-symmetric `U`. -/
private theorem vekua_mul_of_parity {N : ℕ} {A B : (Fin 2 → ℝ) → ℝ} {U : Set (Fin 2 → ℝ)}
    (hU : ∀ t ∈ U, planeRefl t ∈ U) (hA : ∀ t, A (planeRefl t) = A t)
    (hB : ∀ t, B (planeRefl t) = -B t)
    (hV : ∀ t ∈ U, 0 < t 1 → coordDeriv 0 A t - coordDeriv 1 B t = 2 * N / t 1 * B t ∧
      coordDeriv 0 B t + coordDeriv 1 A t = 0) {t : Fin 2 → ℝ} (ht : t ∈ U) :
    t 1 * (coordDeriv 0 A t - coordDeriv 1 B t) = 2 * N * B t ∧
      coordDeriv 0 B t + coordDeriv 1 A t = 0 := by
  obtain ⟨a0, a1⟩ := coordDeriv_even hA t
  obtain ⟨b0, b1⟩ := coordDeriv_odd hB t
  have hBt : B t = -B (planeRefl t) := by rw [hB t, neg_neg]
  rcases lt_trichotomy (t 1) 0 with h | h | h
  · have hR : 0 < planeRefl t 1 := by simp; linarith
    obtain ⟨v1, v2⟩ := hV _ (hU t ht) hR
    simp only [planeRefl_one] at v1
    rw [a0, a1, b0, b1, hBt]
    have h0 : t 1 ≠ 0 := h.ne
    constructor
    · rw [v1]; field_simp
    · linear_combination -v2
  · have hRt : planeRefl t = t := by ext i; fin_cases i <;> simp [h]
    rw [hRt] at a1 b0 hBt
    refine ⟨by rw [h, zero_mul, show B t = 0 by linarith, mul_zero], ?_⟩
    linarith
  · obtain ⟨v1, v2⟩ := hV t ht h
    refine ⟨?_, v2⟩
    have h0 : t 1 ≠ 0 := h.ne'
    rw [v1]; field_simp

/-- A function continuous at a point of the axis `t₁ = 0`, vanishing off the axis near it,
vanishes there. -/
private theorem eq_zero_of_axis {G : (Fin 2 → ℝ) → ℝ} {U : Set (Fin 2 → ℝ)} {t : Fin 2 → ℝ}
    (hU : U ∈ 𝓝 t) (hG : ContinuousAt G t) (ht : t 1 = 0) (h : ∀ s ∈ U, s 1 ≠ 0 → G s = 0) :
    G t = 0 := by
  have hl : Tendsto (fun ε : ℝ => (![t 0, ε] : Fin 2 → ℝ)) (𝓝[>] 0) (𝓝 t) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds ?_
    have hc : Continuous fun ε : ℝ => (![t 0, ε] : Fin 2 → ℝ) := by fun_prop
    have e : (![t 0, 0] : Fin 2 → ℝ) = t := by rw [← ht, vec_zero_one]
    simpa [e] using hc.tendsto 0
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), G ![t 0, ε] = 0 := by
    filter_upwards [hl.eventually hU, self_mem_nhdsWithin] with ε hε hpos
    exact h _ hε (by simpa using ne_of_gt hpos)
  exact tendsto_nhds_unique (hG.tendsto.comp hl) (tendsto_const_nhds.congr' (hev.mono
    fun _ h => h.symm))

private theorem continuousOn_coordDeriv' {V : Set (Fin 2 → ℝ)} (hV : IsOpen V)
    {G : (Fin 2 → ℝ) → ℝ} (hG : ContDiffOn ℝ ∞ G V) (i : Fin 2) :
    ContinuousOn (coordDeriv i G) V :=
  (hG.continuousOn_fderiv_of_isOpen hV (by simp)).clm_apply continuousOn_const

private theorem planeSet_preimage_planeToC (D : Set ℂ) : planeSet (planeToC ⁻¹' D) = D := by
  ext z
  simp [planeSet, planeToC, Complex.re_add_im]

/-- The segment from `x₀` to `x₀ + ir` lies in a vertically convex `D`. -/
private theorem mem_of_mem_uIcc {D : Set ℂ}
    (hvert : ∀ z ∈ D, ∀ s ∈ Icc (0 : ℝ) 1, ((z.re : ℂ) + (s * z.im : ℝ) * I) ∈ D) {z : ℂ}
    (hz : z ∈ D) {s : ℝ} (hs : s ∈ uIcc 0 z.im) : (z.re : ℂ) + (s : ℂ) * I ∈ D := by
  by_cases h0 : z.im = 0
  · rw [h0, uIcc_self, mem_singleton_iff] at hs
    simpa [hs] using hvert z hz 0 ⟨le_rfl, zero_le_one⟩
  have hl : s / z.im ∈ Icc (0 : ℝ) 1 := by
    rcases mem_uIcc.1 hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hp : 0 < z.im := lt_of_le_of_ne (h1.trans h2) (Ne.symm h0)
      exact ⟨div_nonneg h1 hp.le, (div_le_one hp).2 h2⟩
    · have hn : z.im < 0 := lt_of_le_of_ne (h1.trans h2) h0
      exact ⟨div_nonneg_of_nonpos h2 hn.le, (div_le_one_of_neg hn).2 h1⟩
  have := hvert z hz _ hl
  rwa [div_mul_cancel₀ s h0] at this

/-- `I₁(x₀, −r) = I₁(x₀, r)` for `A` even in `t₁`, base line `c = 0`. -/
private theorem vekuaIntegralA_planeRefl {N : ℕ} {A : (Fin 2 → ℝ) → ℝ}
    (hA : ∀ t, A (planeRefl t) = A t) (t : Fin 2 → ℝ) :
    vekuaIntegralA N 0 A (planeRefl t) = vekuaIntegralA N 0 A t := by
  simp only [vekuaIntegralA, planeRefl_zero, planeRefl_one, neg_sq]
  set f : ℝ → ℝ := fun s => s * (t 1 ^ 2 - s ^ 2) ^ (N - 1) * A ![t 0, s]
  have hf : ∀ s, f (-s) = -f s := fun s => by
    have := hA ![t 0, s]
    rw [planeRefl_vec] at this
    simp only [f, neg_sq, this]; ring
  have h := intervalIntegral.integral_comp_neg (a := 0) (b := t 1) f
  simp only [hf, intervalIntegral.integral_neg, neg_zero] at h
  change ∫ s in (0 : ℝ)..-t 1, f s = ∫ s in (0 : ℝ)..t 1, f s
  rw [intervalIntegral.integral_symm, ← h, neg_neg]

/-- `I₂(x₀, −r) = −I₂(x₀, r)` for `B` odd in `t₁`, base line `c = 0`. -/
private theorem vekuaIntegralB_planeRefl {N : ℕ} {B : (Fin 2 → ℝ) → ℝ}
    (hB : ∀ t, B (planeRefl t) = -B t) (t : Fin 2 → ℝ) :
    vekuaIntegralB N 0 B (planeRefl t) = -vekuaIntegralB N 0 B t := by
  simp only [vekuaIntegralB, planeRefl_zero, planeRefl_one, neg_sq]
  set f : ℝ → ℝ := fun s => (t 1 ^ 2 - s ^ 2) ^ (N - 1) * B ![t 0, s]
  have hf : ∀ s, f (-s) = -f s := fun s => by
    have := hB ![t 0, s]
    rw [planeRefl_vec] at this
    simp only [f, neg_sq, this]; ring
  have h := intervalIntegral.integral_comp_neg (a := 0) (b := t 1) f
  simp only [hf, intervalIntegral.integral_neg, neg_zero] at h
  change -t 1 * ∫ s in (0 : ℝ)..-t 1, f s = -(t 1 * ∫ s in (0 : ℝ)..t 1, f s)
  rw [intervalIntegral.integral_symm, ← h]
  ring

/-- `F = u + iv` with `u` even and `v` odd in `t₁` is intrinsic. -/
private theorem planePair_conj {u v : (Fin 2 → ℝ) → ℝ} (hu : ∀ t, u (planeRefl t) = u t)
    (hv : ∀ t, v (planeRefl t) = -v t) (z : ℂ) :
    planePair u v (conj z) = conj (planePair u v z) := by
  have e : (![(conj z).re, (conj z).im] : Fin 2 → ℝ) = planeRefl ![z.re, z.im] := by
    rw [planeRefl_vec]; simp
  simp only [planePair, e, hu, hv]
  apply Complex.ext <;> simp

/-- **The plane part for `N = 0`**, on every open symmetric `D`: for `A` even and `B` odd in
`t₁`, smooth on `{t : t₀ + it₁ ∈ D}`, solving `∂₀A − ∂₁B = 0`, `∂₀B + ∂₁A = 0` off the axis,
`F = A + iB` is intrinsic and holomorphic on `D`. -/
private theorem exists_holomorphic_inverseVekua_zero {D : Set ℂ} (hD : IsOpen D)
    (hsymm : ∀ z ∈ D, conj z ∈ D) {A B : (Fin 2 → ℝ) → ℝ}
    (hAs : ContDiffOn ℝ ∞ A (planeToC ⁻¹' D)) (hBs : ContDiffOn ℝ ∞ B (planeToC ⁻¹' D))
    (hA : ∀ t, A (planeRefl t) = A t) (hB : ∀ t, B (planeRefl t) = -B t)
    (hV : ∀ t ∈ planeToC ⁻¹' D, 0 < t 1 →
      coordDeriv 0 A t - coordDeriv 1 B t = 2 * ((0 : ℕ) : ℝ) / t 1 * B t ∧
        coordDeriv 0 B t + coordDeriv 1 A t = 0) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F D ∧ (∀ z, F (conj z) = conj (F z)) ∧
      ∀ t ∈ planeToC ⁻¹' D, 0 < t 1 →
        (invCoordDeriv 1)^[0] (holPlaneRe F) t = A t / ((2 * 0)‼ : ℝ) ∧
          (derivInvCoord 1)^[0] (holPlaneIm F) t = B t / ((2 * 0)‼ : ℝ) := by
  set U : Set (Fin 2 → ℝ) := planeToC ⁻¹' D with hUdef
  have hU : IsOpen U := isOpen_preimage_planeToC hD
  have hUR : ∀ t ∈ U, planeRefl t ∈ U := fun t ht => by
    simp only [hUdef, mem_preimage, planeToC_planeRefl] at ht ⊢; exact hsymm _ ht
  have hVm := fun t (ht : t ∈ U) => vekua_mul_of_parity hUR hA hB hV ht
  have hDU : planeSet U = D := planeSet_preimage_planeToC D
  have hcr : ∀ t ∈ U, coordDeriv 0 A t - coordDeriv 1 B t = 0 ∧
      coordDeriv 1 A t + coordDeriv 0 B t = 0 := by
    intro t ht
    refine ⟨?_, by linarith [(hVm t ht).2]⟩
    by_cases h0 : t 1 = 0
    · refine eq_zero_of_axis (G := fun t => coordDeriv 0 A t - coordDeriv 1 B t)
        (hU.mem_nhds ht) ?_ h0 fun s hs hs0 => ?_
      · exact ((continuousOn_coordDeriv' hU hAs 0).sub
          (continuousOn_coordDeriv' hU hBs 1)).continuousAt (hU.mem_nhds ht)
      · have := (hVm s hs).1
        simp only [CharP.cast_eq_zero, mul_zero, zero_mul] at this
        exact (mul_eq_zero.1 this).resolve_left hs0
    · have := (hVm t ht).1
      simp only [CharP.cast_eq_zero, mul_zero, zero_mul] at this
      exact (mul_eq_zero.1 this).resolve_left h0
  have hd : ∀ {G : (Fin 2 → ℝ) → ℝ}, ContDiffOn ℝ ∞ G U → ∀ t ∈ U, DifferentiableAt ℝ G t :=
    fun hG t ht => (hG.contDiffAt (hU.mem_nhds ht)).differentiableAt (by simp)
  refine ⟨planePair A B, hDU ▸ differentiableOn_planePair (hd hAs) (hd hBs) hcr,
    planePair_conj hA hB, fun t _ _ => ?_⟩
  simp [holPlaneRe_planePair, holPlaneIm_planePair]

/-- **The plane part of the inverse Fueter–Sce theorem** with base line `t₁ = 0`
([CPSS14, Theorem 3], integrated from the axis): for `A` even and `B` odd in `t₁`, smooth on
`{t : t₀ + it₁ ∈ D}`, `D` open, preconnected, symmetric and vertically convex towards `ℝ`,
solving `∂₀A − ∂₁B = (2N/t₁) B`, `∂₀B + ∂₁A = 0` off the axis, there is an intrinsic
`F = u + iv` holomorphic on `D` with `(r⁻¹∂ᵣ)ᴺ u = A/(2N)!!` and `(∂ᵣ r⁻¹)ᴺ v = B/(2N)!!` for
`r > 0`. -/
private theorem exists_holomorphic_inverseVekua (N : ℕ) {D : Set ℂ} (hD : IsOpen D)
    (hc : IsPreconnected D) (hsymm : ∀ z ∈ D, conj z ∈ D)
    (hvert : ∀ z ∈ D, ∀ s ∈ Icc (0 : ℝ) 1, ((z.re : ℂ) + (s * z.im : ℝ) * I) ∈ D) {x₀ : ℝ}
    (hx₀ : (x₀ : ℂ) ∈ D) {A B : (Fin 2 → ℝ) → ℝ} (hAs : ContDiffOn ℝ ∞ A (planeToC ⁻¹' D))
    (hBs : ContDiffOn ℝ ∞ B (planeToC ⁻¹' D)) (hA : ∀ t, A (planeRefl t) = A t)
    (hB : ∀ t, B (planeRefl t) = -B t)
    (hV : ∀ t ∈ planeToC ⁻¹' D, 0 < t 1 →
      coordDeriv 0 A t - coordDeriv 1 B t = 2 * N / t 1 * B t ∧
        coordDeriv 0 B t + coordDeriv 1 A t = 0) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F D ∧ (∀ z, F (conj z) = conj (F z)) ∧
      ∀ t ∈ planeToC ⁻¹' D, 0 < t 1 →
        (invCoordDeriv 1)^[N] (holPlaneRe F) t = A t / ((2 * N)‼ : ℝ) ∧
          (derivInvCoord 1)^[N] (holPlaneIm F) t = B t / ((2 * N)‼ : ℝ) := by
  set U : Set (Fin 2 → ℝ) := planeToC ⁻¹' D with hUdef
  have hU : IsOpen U := isOpen_preimage_planeToC hD
  have hUR : ∀ t ∈ U, planeRefl t ∈ U := fun t ht => by
    simp only [hUdef, mem_preimage, planeToC_planeRefl] at ht ⊢; exact hsymm _ ht
  have hUV : ∀ t ∈ U, ∀ s ∈ uIcc 0 (t 1), ![t 0, s] ∈ U := fun t ht s hs => by
    have h := mem_of_mem_uIcc hvert (z := planeToC t) ht (s := s) (by simpa [planeToC] using hs)
    simpa [hUdef, planeToC] using h
  have hVm := fun t (ht : t ∈ U) => vekua_mul_of_parity hUR hA hB hV ht
  have hDU : planeSet U = D := planeSet_preimage_planeToC D
  rcases N.eq_zero_or_pos with rfl | hN
  · exact exists_holomorphic_inverseVekua_zero hD hsymm hAs hBs hA hB hV
  -- `N ≥ 1`: (8), (9) with base line `c = 0`
  have hA1 : ContDiffOn ℝ 1 A U := hAs.of_le (by simp)
  have hB1 : ContDiffOn ℝ 1 B U := hBs.of_le (by simp)
  have h₁ : ∀ t ∈ U, ∀ s ∈ uIcc 0 (t 1),
      s * (coordDeriv 0 A ![t 0, s] - coordDeriv 1 B ![t 0, s]) = 2 * N * B ![t 0, s] :=
    fun t ht s hs => by simpa using (hVm _ (hUV t ht s hs)).1
  have h₂ : ∀ t ∈ U, ∀ s ∈ uIcc 0 (t 1),
      coordDeriv 0 B ![t 0, s] + coordDeriv 1 A ![t 0, s] = 0 :=
    fun t ht s hs => (hVm _ (hUV t ht s hs)).2
  -- the interval of `x₀`
  set Iv : Set ℝ := {x : ℝ | (x : ℂ) ∈ D} with hIvdef
  have hIv : IsOpen Iv := hD.preimage continuous_ofReal
  have hIvre : Iv = Complex.re '' D := by
    ext x
    refine ⟨fun hx => ⟨x, hx, by simp⟩, ?_⟩
    rintro ⟨z, hz, rfl⟩
    show ((z.re : ℝ) : ℂ) ∈ D
    simpa using hvert z hz 0 ⟨le_rfl, zero_le_one⟩
  have hIv' : Iv.OrdConnected := by
    rw [hIvre]; exact (hc.image _ continuous_re.continuousOn).ordConnected
  have hline : ∀ x ∈ Iv, (![x, 0] : Fin 2 → ℝ) ∈ U := fun x hx => by
    have hx' : (x : ℂ) ∈ D := hx
    simpa [hUdef, planeToC] using hx'
  have hU0 : ∀ t ∈ U, t 0 ∈ Iv := fun t ht => by
    show ((t 0 : ℝ) : ℂ) ∈ D
    simpa [hUdef, planeToC] using hUV t ht 0 (by simp)
  have cA : ContinuousOn (fun x => A ![x, 0]) Iv :=
    hAs.continuousOn.comp (by fun_prop) hline
  have cB : ContinuousOn (fun x => B ![x, 0]) Iv :=
    hBs.continuousOn.comp (by fun_prop) hline
  set K := inverseFueterConst N
  obtain ⟨α, β, hαd, hβd, hsys⟩ := exists_inverseFueterCoeff hIv hIv' ⟨x₀, hx₀⟩ N
    (R := fun j x => (-1) ^ (N - j - 1) * K * ((N - 1).choose j : ℝ) *
      (0 : ℝ) ^ (2 * (N - j) - 1) * B ![x, 0])
    (S := fun j x => (-1) ^ (N - j) * K * ((N - 1).choose j : ℝ) *
      (0 : ℝ) ^ (2 * (N - j - 1)) * A ![x, 0])
    (T := fun x => -K * A ![x, 0]) (fun j => continuousOn_const.mul cB)
    (fun j => continuousOn_const.mul cA) (continuousOn_const.mul cA)
  have hα : ∀ j < N, ∀ t ∈ U, DifferentiableAt ℝ (α j) (t 0) := fun j hj t ht =>
    (hαd j hj).differentiableAt (hIv.mem_nhds (hU0 t ht))
  have hβ : ∀ j < N, ∀ t ∈ U, DifferentiableAt ℝ (β j) (t 0) := fun j hj t ht =>
    (hβd j hj).differentiableAt (hIv.mem_nhds (hU0 t ht))
  set u := inverseFueterRe N 0 A α
  set v := inverseFueterIm N 0 B β
  have hcr := (inverseFueter_cauchyRiemann_iff hN hU hA1 hB1 hU hUV h₁ h₂ hα hβ).2
    fun t ht => hsys (t 0) (hU0 t ht)
  have hdisp := fun t (ht : t ∈ U) => inverseFueter_cauchyRiemann_eq hN hU hA1 hB1 hU hUV h₁ h₂
    ht (fun j hj => hα j hj t ht) (fun j hj => hβ j hj t ht)
  have hFd : DifferentiableOn ℂ (planePair u v) D := hDU ▸ differentiableOn_planePair
    (fun t ht => (hdisp t ht).1) (fun t ht => (hdisp t ht).2.1)
    fun t ht => ⟨(hcr t ht).1, (hcr t ht).2⟩
  have hue : ∀ t, u (planeRefl t) = u t := fun t => by
    simp only [u, inverseFueterRe, vekuaIntegralA_planeRefl hA, planeRefl_zero, planeRefl_one]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Even.neg_pow (even_two_mul j)]
  have hvo : ∀ t, v (planeRefl t) = -v t := fun t => by
    simp only [v, inverseFueterIm, vekuaIntegralB_planeRefl hB, planeRefl_zero, planeRefl_one,
      neg_add, mul_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Odd.neg_pow (by exact odd_two_mul_add_one j), mul_neg]
  refine ⟨planePair u v, hFd, planePair_conj hue hvo, fun t ht htpos => ?_⟩
  set Ξ : Set (Fin 2 → ℝ) := U ∩ {t | 0 < t 1}
  have hΞ : IsOpen Ξ := hU.inter (isOpen_lt continuous_const (continuous_apply 1))
  have hΞc : ∀ t ∈ Ξ, (0 : ℝ) < t 1 := fun t ht => ht.2
  have hseg : ∀ t ∈ Ξ, ∀ s ∈ Ioc 0 (t 1), ![t 0, s] ∈ Ξ := fun t ht s hs =>
    ⟨hUV t ht.1 s (by rw [uIcc_of_le ht.2.le]; exact Ioc_subset_Icc_self hs), by simpa using hs.1⟩
  have hVΞ : ∀ t ∈ Ξ, ∀ s ∈ Icc 0 (t 1), ![t 0, s] ∈ U := fun t ht s hs =>
    hUV t ht.1 s (by rwa [uIcc_of_le ht.2.le])
  have hΞU : Ξ ⊆ U := inter_subset_left
  have htΞ : t ∈ Ξ := ⟨ht, htpos⟩
  exact ⟨invCoordDeriv_iterate_inverseFueterRe hN le_rfl hΞ hΞc hseg hVΞ hAs.continuousOn
      ((contDiffOn_holPlaneRe hD hFd).mono hΞU) (fun t _ => holPlaneRe_planePair u v t) htΞ,
    derivInvCoord_iterate_inverseFueterIm hN le_rfl hΞ hΞc hseg hVΞ hBs.continuousOn
      ((contDiffOn_holPlaneIm hD hFd).mono hΞU) (fun t _ => holPlaneIm_planePair u v t) htΞ⟩

/-- **The plane part of the inverse Fueter–Sce theorem is solvable on `D`**, weight `N`: for
`A` even and `B` odd in `t₁`, smooth on `{t : t₀ + it₁ ∈ D}`, solving the Vekua-type system
`∂₀A − ∂₁B = (2N/t₁) B`, `∂₀B + ∂₁A = 0` off the axis, there is an intrinsic `F = u + iv`
holomorphic on `D` with `(r⁻¹∂ᵣ)ᴺ u = A/(2N)!!` and `(∂ᵣ r⁻¹)ᴺ v = B/(2N)!!` for `r > 0`. -/
def InverseVekuaSolvable (N : ℕ) (D : Set ℂ) : Prop :=
  ∀ A B : (Fin 2 → ℝ) → ℝ, ContDiffOn ℝ ∞ A (planeToC ⁻¹' D) →
    ContDiffOn ℝ ∞ B (planeToC ⁻¹' D) → (∀ t, A ![t 0, -t 1] = A t) →
    (∀ t, B ![t 0, -t 1] = -B t) →
    (∀ t ∈ planeToC ⁻¹' D, 0 < t 1 →
      coordDeriv 0 A t - coordDeriv 1 B t = 2 * (N : ℝ) / t 1 * B t ∧
        coordDeriv 0 B t + coordDeriv 1 A t = 0) →
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F D ∧ (∀ z, F (conj z) = conj (F z)) ∧
      ∀ t ∈ planeToC ⁻¹' D, 0 < t 1 →
        (invCoordDeriv 1)^[N] (holPlaneRe F) t = A t / ((2 * N)‼ : ℝ) ∧
          (derivInvCoord 1)^[N] (holPlaneIm F) t = B t / ((2 * N)‼ : ℝ)

/-- **The plane part on vertically convex domains** ([CPSS14, Theorem 3], integrated from the
axis): it is solvable on every open, preconnected, symmetric `D` meeting `ℝ` and vertically convex
towards `ℝ`. -/
theorem inverseVekuaSolvable_of_vertical (N : ℕ) {D : Set ℂ} (hD : IsOpen D)
    (hc : IsPreconnected D) (hsymm : ∀ z ∈ D, conj z ∈ D)
    (hvert : ∀ z ∈ D, ∀ s ∈ Icc (0 : ℝ) 1, ((z.re : ℂ) + (s * z.im : ℝ) * I) ∈ D) {x₀ : ℝ}
    (hx₀ : (x₀ : ℂ) ∈ D) : InverseVekuaSolvable N D :=
  fun _ _ hAs hBs hA hB hV => exists_holomorphic_inverseVekua N hD hc hsymm hvert hx₀ hAs hBs
    (fun t => by rw [planeRefl_apply]; exact hA t) (fun t => by rw [planeRefl_apply]; exact hB t) hV

/-- **The plane part for `N = 0`** is solvable on every open symmetric `D`: `F = A + iB`. -/
theorem inverseVekuaSolvable_zero {D : Set ℂ} (hD : IsOpen D) (hsymm : ∀ z ∈ D, conj z ∈ D) :
    InverseVekuaSolvable 0 D :=
  fun _ _ hAs hBs hA hB hV => exists_holomorphic_inverseVekua_zero hD hsymm hAs hBs
    (fun t => by rw [planeRefl_apply]; exact hA t) (fun t => by rw [planeRefl_apply]; exact hB t) hV

end Plane

/-! ## The coefficients of an axial function on the slice through `ω` -/

section Coefficients

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv n

/-- `A_S(t) = [½ (g(t₀ + t₁ω) + g(t₀ − t₁ω))]_S`, the `S`-th coefficient of the even part of `g`
on the slice through `ω`. -/
private def axialCoeffA (g : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n) (η : unitSphere n)
    (S : Finset (Fin n)) (t : Fin 2 → ℝ) : ℝ :=
  𝔈 (sliceEven g η (planeToC t)) S

/-- `B_S(t) = [½ ω (g(t₀ − t₁ω) − g(t₀ + t₁ω))]_S`, the `S`-th coefficient of the odd part. -/
private def axialCoeffB (g : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n) (η : unitSphere n)
    (S : Finset (Fin n)) (t : Fin 2 → ℝ) : ℝ :=
  𝔈 (sliceOdd g η (planeToC t)) S

variable {g : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} {η : unitSphere n}
  {S : Finset (Fin n)}

private theorem axialCoeffA_planeRefl (t : Fin 2 → ℝ) :
    axialCoeffA g η S (planeRefl t) = axialCoeffA g η S t := by
  simp only [axialCoeffA, planeToC_planeRefl, sliceEven_conj]

private theorem axialCoeffB_planeRefl (t : Fin 2 → ℝ) :
    axialCoeffB g η S (planeRefl t) = -axialCoeffB g η S t := by
  simp only [axialCoeffB, planeToC_planeRefl, sliceOdd_conj, map_neg, Pi.neg_apply]

private theorem euclideanNormSq_spherePoint (η : unitSphere n) :
    euclideanNormSq (spherePoint η) = 1 :=
  sum_sq_of_mem_unitSphere η.2

/-- `∑_S (a_S + x b_S) e_S` at `x₀ + cω` is `α + ω β`, `α = ∑ a_S(x₀, c²) e_S`,
`β = ∑ c b_S(x₀, c²) e_S`. -/
private theorem sum_smoothAxial_slice (a b : Finset (Fin n) → ℝ × ℝ → ℝ) (η : unitSphere n)
    (x c : ℝ) :
    (∑ S, smoothAxial n (a S) (b S) (x, c • spherePoint η) * euclideanCliffordBasis n S) =
      (∑ S, a S (x, c ^ 2) • euclideanCliffordBasis n S) +
        sliceUnit η * ∑ S, (c * b S (x, c ^ 2)) • euclideanCliffordBasis n S := by
  have hn : euclideanNormSq (c • spherePoint η) = c ^ 2 := by
    rw [euclideanNormSq_smul, euclideanNormSq_spherePoint, mul_one]
  simp only [smoothAxial, hn, map_smul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ => ?_
  simp only [add_mul, smul_mul_assoc, one_mul, mul_smul_comm, smul_smul]
  rw [mul_comm c]

/-- **The coefficients on the slice**: for `g = ∑_S (a_S + x b_S) e_S` on `Ω_D`,
`A_S(t) = a_S(t₀, t₁²)` and `B_S(t) = t₁ b_S(t₀, t₁²)` for `t₀ + it₁ ∈ D`. -/
private theorem axialCoeff_eq {D : Set ℂ} (hsymm : ∀ z ∈ D, conj z ∈ D)
    {a b : Finset (Fin n) → ℝ × ℝ → ℝ}
    (hax : EqOn g (fun p => ∑ S, smoothAxial n (a S) (b S) p * euclideanCliffordBasis n S)
      (axialSliceDomain D)) (η : unitSphere n) {t : Fin 2 → ℝ} (ht : planeToC t ∈ D)
    (S : Finset (Fin n)) :
    axialCoeffA g η S t = a S (t 0, t 1 ^ 2) ∧ axialCoeffB g η S t = t 1 * b S (t 0, t 1 ^ 2) := by
  set z := planeToC t
  have hre : z.re = t 0 := by simp [z, planeToC]
  have him : z.im = t 1 := by simp [z, planeToC]
  set X := ∑ S, a S (t 0, t 1 ^ 2) • euclideanCliffordBasis n S
  set Y := ∑ S, (t 1 * b S (t 0, t 1 ^ 2)) • euclideanCliffordBasis n S
  have ep : g (slicePoint η z) = X + sliceUnit η * Y := by
    rw [hax ((slicePoint_mem_axialSliceDomain_iff hsymm η z).2 ht)]
    simp only [slicePoint, hre, him]
    exact sum_smoothAxial_slice a b η _ _
  have em : g (slicePoint η (conj z)) = X - sliceUnit η * Y := by
    rw [hax ((slicePoint_mem_axialSliceDomain_iff hsymm η _).2 (hsymm z ht))]
    simp only [slicePoint, Complex.conj_re, Complex.conj_im, hre, him]
    rw [sum_smoothAxial_slice a b η _ _, neg_sq]
    simp only [neg_mul, neg_smul, Finset.sum_neg_distrib, mul_neg]
    rw [sub_eq_add_neg]
  have hE : sliceEven g η z = X := by
    rw [sliceEven, ep, em]; module
  have hO : sliceOdd g η z = Y := by
    have h2 : X - sliceUnit η * Y - (X + sliceUnit η * Y) = (-2 : ℝ) • (sliceUnit η * Y) := by
      module
    rw [sliceOdd, ep, em, h2, mul_smul_comm, ← mul_assoc, sliceUnit_mul_self, neg_one_mul]
    module
  refine ⟨?_, ?_⟩
  · show 𝔈 (sliceEven g η z) S = _
    rw [hE, euclideanCliffordCoordinateEquiv_sum_smul_basis]
  · show 𝔈 (sliceOdd g η z) S = _
    rw [hO, euclideanCliffordCoordinateEquiv_sum_smul_basis]

/-- **The coefficients are smooth** where `g` is. -/
private theorem contDiffOn_axialCoeff {D : Set ℂ} (hsymm : ∀ z ∈ D, conj z ∈ D)
    (hg : ∀ p ∈ axialSliceDomain D, ContDiffAt ℝ ∞ (ckCoordinates g) p) (η : unitSphere n)
    (S : Finset (Fin n)) :
    ContDiffOn ℝ ∞ (axialCoeffA g η S) (planeToC ⁻¹' D) ∧
      ContDiffOn ℝ ∞ (axialCoeffB g η S) (planeToC ⁻¹' D) := by
  have hpl : planeToC = planeToCLM := funext fun t => (planeToCLM_apply t).symm
  have hP : ∀ (σ : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)), (∀ t ∈ planeToC ⁻¹' D, planeToC (σ t) ∈ D) →
      ContDiffOn ℝ ∞ (fun t => ckCoordinates g (slicePoint η (planeToC (σ t))))
        (planeToC ⁻¹' D) := by
    intro σ hσ t ht
    have hs : ContDiff ℝ ∞ fun t => slicePoint η (planeToC (σ t)) := by
      rw [hpl]; exact (contDiff_slicePoint η).comp (planeToCLM.contDiff.comp σ.contDiff)
    exact ((hg _ ((slicePoint_mem_axialSliceDomain_iff hsymm η _).2 (hσ t ht))).comp t
      hs.contDiffAt).contDiffWithinAt
  have hp := hP (ContinuousLinearMap.id ℝ _) fun t ht => ht
  have hm := hP planeRefl fun t ht => by
    simp only [ContinuousLinearEquiv.coe_coe, planeToC_planeRefl]; exact hsymm _ ht
  simp only [ContinuousLinearMap.id_apply, ContinuousLinearEquiv.coe_coe, planeToC_planeRefl]
    at hp hm
  constructor
  · have e : axialCoeffA g η S = fun t => (1 / 2 : ℝ) *
        (ckCoordinates g (slicePoint η (planeToC t)) S +
          ckCoordinates g (slicePoint η (conj (planeToC t))) S) := by
      funext t; simp [axialCoeffA, sliceEven, ckCoordinates]; ring
    rw [e]
    exact contDiffOn_const.mul ((contDiffOn_pi.1 hp S).add (contDiffOn_pi.1 hm S))
  · have e : axialCoeffB g η S = fun t => (1 / 2 : ℝ) *
        cliffordCoordMulLeft (sliceUnit η) (ckCoordinates g (slicePoint η (conj (planeToC t))) -
          ckCoordinates g (slicePoint η (planeToC t))) S := by
      funext t; simp [axialCoeffB, sliceOdd, ckCoordinates, cliffordCoordMulLeft_eq, mul_sub]
    rw [e]
    exact contDiffOn_const.mul (contDiffOn_pi.1
      ((cliffordCoordMulLeft (sliceUnit η)).contDiff.comp_contDiffOn (hm.sub hp)) S)

/-- `Ω_D ∖ ℝ` is `{(x₀, x) : (x₀, |x|) ∈ Ξ}`, `Ξ = {t : t₀ + it₁ ∈ D, t₁ > 0}`. -/
private theorem mem_radialAxialDomain_iff {D : Set ℂ} {p : ℝ × EuclideanPoint n} :
    p ∈ radialAxialDomain n (planeToC ⁻¹' D ∩ {t | 0 < t 1}) ↔
      p ∈ axialSliceDomain D ∧ p.2 ≠ 0 := by
  simp only [radialAxialDomain, axialSliceDomain, mem_inter_iff, mem_preimage, mem_ofPred_eq,
    radialPlanePoint, planeToC, Matrix.cons_val_zero, Matrix.cons_val_one, euclideanNorm,
    Real.sqrt_pos]
  refine and_congr Iff.rfl ⟨fun h h0 => ?_, fun h => euclideanNormSq_pos h⟩
  rw [h0] at h; simp [euclideanNormSq] at h

/-- `(u + ωv)` at `x₀ + cη` is `u(x₀, |c|) + (c/|c|) v(x₀, |c|) η`. -/
private theorem radialAxialMul_smul_spherePoint (u v : (Fin 2 → ℝ) → ℝ) (η : unitSphere n)
    (x c : ℝ) :
    radialAxialMul n u v (fun _ => 1) (x, c • spherePoint η) =
      u ![x, |c|] • 1 + (v ![x, |c|] * (|c|⁻¹ * c)) • sliceUnit η := by
  simp only [radialAxialMul, radialPlanePoint, euclideanNormSq_smul, euclideanNormSq_spherePoint,
    mul_one, Real.sqrt_sq_eq_abs, map_smul, smul_smul]

private theorem sum_smul_one_add_smul_mul (x y : Finset (Fin n) → ℝ) (k : ℝ) (η : unitSphere n) :
    ∑ S, (x S • (1 : EuclideanCliffordAlgebra n) + (y S * k) • sliceUnit η) *
        euclideanCliffordBasis n S =
      (∑ S, x S • euclideanCliffordBasis n S) +
        k • (sliceUnit η * ∑ S, y S • euclideanCliffordBasis n S) := by
  simp only [Finset.mul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ => ?_
  simp only [add_mul, smul_mul_assoc, one_mul, mul_smul_comm, smul_smul, mul_comm k]

private theorem spherePoint_ne_zero (η : unitSphere n) : spherePoint η ≠ 0 := fun h => by
  have := euclideanNormSq_spherePoint η
  rw [h] at this; simp [euclideanNormSq] at this

/-- **Off the axis `g` is `∑_S (A_S + ω B_S) e_S`**, `ω = x/|x|`, with the coefficients read on the
slice through `η`. -/
private theorem eqOn_sum_radialAxialMul_axialCoeff {D : Set ℂ} (hsymm : ∀ z ∈ D, conj z ∈ D)
    {a b : Finset (Fin n) → ℝ × ℝ → ℝ}
    (hax : EqOn g (fun p => ∑ S, smoothAxial n (a S) (b S) p * euclideanCliffordBasis n S)
      (axialSliceDomain D)) (η : unitSphere n) :
    EqOn g (fun q => ∑ S, radialAxialMul n (axialCoeffA g η S) (axialCoeffB g η S)
      (fun _ => 1) q * euclideanCliffordBasis n S)
      (radialAxialDomain n (planeToC ⁻¹' D ∩ {t | 0 < t 1})) := by
  intro p hp
  obtain ⟨hpΩ, hp0⟩ := mem_radialAxialDomain_iff.1 hp
  rw [hax hpΩ]
  refine Finset.sum_congr rfl fun S _ => ?_
  have hr : 0 < Real.sqrt (euclideanNormSq p.2) := Real.sqrt_pos.2 (euclideanNormSq_pos hp0)
  have hz : planeToC ![p.1, Real.sqrt (euclideanNormSq p.2)] ∈ D := by
    simpa [planeToC, axialSliceDomain, euclideanNorm] using hpΩ
  obtain ⟨eA, eB⟩ := axialCoeff_eq hsymm hax η hz S
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.sq_sqrt (euclideanNormSq_nonneg _)]
    at eA eB
  simp only [radialAxialMul, radialPlanePoint, eA, eB, smoothAxial, mul_one, smul_smul]
  congr 3
  field_simp

/-- **The Vekua-type system of the coefficients**, from monogenicity: for
`g = ∑_S (a_S + x b_S) e_S` monogenic on `Ω_D`, `∂₀A_S − ∂₁B_S = ((n − 1)/t₁) B_S` and
`∂₀B_S + ∂₁A_S = 0` for `t₁ > 0`; the components separate because `α + ηβ = 0` at `±η`
forces `α = β = 0`. -/
private theorem vekua_axialCoeff {D : Set ℂ} (hD : IsOpen D) (hsymm : ∀ z ∈ D, conj z ∈ D)
    (hg : SmoothCKMonogenicOnNhd g (axialSliceDomain D)) {a b : Finset (Fin n) → ℝ × ℝ → ℝ}
    (hax : EqOn g (fun p => ∑ S, smoothAxial n (a S) (b S) p * euclideanCliffordBasis n S)
      (axialSliceDomain D)) (η : unitSphere n) (S : Finset (Fin n)) {t : Fin 2 → ℝ}
    (ht : planeToC t ∈ D) (htpos : 0 < t 1) :
    coordDeriv 0 (axialCoeffA g η S) t - coordDeriv 1 (axialCoeffB g η S) t =
        ((n : ℝ) - 1) / t 1 * axialCoeffB g η S t ∧
      coordDeriv 0 (axialCoeffB g η S) t + coordDeriv 1 (axialCoeffA g η S) t = 0 := by
  set Ξ : Set (Fin 2 → ℝ) := planeToC ⁻¹' D ∩ {t | 0 < t 1}
  set W := radialAxialDomain n Ξ
  have hΞ : IsOpen Ξ :=
    (isOpen_preimage_planeToC hD).inter (isOpen_lt continuous_const (continuous_apply 1))
  have hpos : ∀ t ∈ Ξ, 0 < t 1 := fun t ht => ht.2
  have hW : IsOpen W := isOpen_radialAxialDomain hΞ hpos
  have hgs : ∀ p ∈ axialSliceDomain D, ContDiffAt ℝ ∞ (ckCoordinates g) p :=
    fun p hp => (hg p hp).1
  have hA : ∀ S, ContDiffOn ℝ ∞ (axialCoeffA g η S) Ξ := fun S =>
    (contDiffOn_axialCoeff hsymm hgs η S).1.mono inter_subset_left
  have hB : ∀ S, ContDiffOn ℝ ∞ (axialCoeffB g η S) Ξ := fun S =>
    (contDiffOn_axialCoeff hsymm hgs η S).2.mono inter_subset_left
  have hrep := eqOn_sum_radialAxialMul_axialCoeff (D := D) hsymm hax η
  set X : Finset (Fin n) → (Fin 2 → ℝ) → ℝ := fun S t => coordDeriv 0 (axialCoeffA g η S) t -
    coordDeriv 1 (axialCoeffB g η S) t - (n + 2 * ((0 : ℕ) : ℝ) - 1) / t 1 * axialCoeffB g η S t
  set Y : Finset (Fin n) → (Fin 2 → ℝ) → ℝ := fun S t => coordDeriv 0 (axialCoeffB g η S) t +
    coordDeriv 1 (axialCoeffA g η S) t
  have hdir : ∀ p ∈ W,
      ∑ S, radialAxialMul n (X S) (Y S) (fun _ => 1) p * euclideanCliffordBasis n S = 0 := by
    intro p hp
    have h := (hg p (mem_radialAxialDomain_iff.1 hp).1).2
    rw [smoothCKDirac_congr_of_eventuallyEq (hrep.eventuallyEq_of_mem (hW.mem_nhds hp)),
      smoothCKDirac_sum_mul_const Finset.univ _ (fun S _ =>
        ((contDiffOn_ckCoordinates_radialAxialMul hpos (hA S) (hB S)
          smoothMonogenic_one.1).contDiffAt (hW.mem_nhds hp)).differentiableAt (by simp))] at h
    rw [← h]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [smoothCKDirac_radialAxialMul hΞ hpos ((hA S).of_le (by simp)) ((hB S).of_le (by simp))
      smoothMonogenic_one smoothEuler_one hp]
  have htΞ : t ∈ Ξ := ⟨ht, htpos⟩
  have hmem : ∀ c : ℝ, c = t 1 ∨ c = -t 1 → ((t 0, c • spherePoint η) : ℝ × EuclideanPoint n) ∈ W :=
    fun c hc => by
      refine mem_radialAxialDomain_iff.2 ⟨?_, ?_⟩
      · have hz : (if c = t 1 then planeToC t else conj (planeToC t)) ∈ D := by
          split_ifs; exacts [ht, hsymm _ ht]
        have := (slicePoint_mem_axialSliceDomain_iff (n := n) hsymm η _).2 hz
        split_ifs at this with h
        · simpa [slicePoint, planeToC, h] using this
        · have hc' : c = -t 1 := hc.resolve_left h
          simpa [slicePoint, planeToC, hc'] using this
      · exact smul_ne_zero (by rcases hc with rfl | rfl <;> simp [htpos.ne'])
          (spherePoint_ne_zero η)
  have hp := hdir _ (hmem _ (Or.inl rfl))
  have hm := hdir _ (hmem _ (Or.inr rfl))
  simp only [radialAxialMul_smul_spherePoint, abs_of_pos htpos, abs_neg, vec_zero_one] at hp hm
  rw [sum_smul_one_add_smul_mul (fun S => X S t) (fun S => Y S t)] at hp hm
  rw [inv_mul_cancel₀ htpos.ne'] at hp
  rw [mul_neg, inv_mul_cancel₀ htpos.ne'] at hm
  set α := ∑ S, X S t • euclideanCliffordBasis n S
  set β := ∑ S, Y S t • euclideanCliffordBasis n S
  have hα : α = 0 := by
    have h3 : (2 : ℝ) • α = 0 := by
      rw [two_smul]
      calc α + α = (α + (1 : ℝ) • (sliceUnit η * β)) + (α + (-1 : ℝ) • (sliceUnit η * β)) := by
            module
        _ = 0 := by rw [hp, hm, add_zero]
    exact (smul_eq_zero.1 h3).resolve_left two_ne_zero
  have hβ : β = 0 := by
    rw [hα, zero_add, one_smul] at hp
    have : sliceUnit η * (sliceUnit η * β) = 0 := by rw [hp, mul_zero]
    rwa [← mul_assoc, sliceUnit_mul_self, neg_one_mul, neg_eq_zero] at this
  have hcα := congrFun (euclideanCliffordCoordinateEquiv_sum_smul_basis (fun S => X S t)) S
  have hcβ := congrFun (euclideanCliffordCoordinateEquiv_sum_smul_basis (fun S => Y S t)) S
  rw [show (∑ S, X S t • euclideanCliffordBasis n S) = α from rfl, hα, map_zero] at hcα
  rw [show (∑ S, Y S t • euclideanCliffordBasis n S) = β from rfl, hβ, map_zero] at hcβ
  simp only [X, Y, Pi.zero_apply] at hcα hcβ
  rw [show (n : ℝ) + 2 * ((0 : ℕ) : ℝ) - 1 = (n : ℝ) - 1 by simp] at hcα
  constructor <;> linarith

end Coefficients

/-! ## Slice extensions, sums and the axis -/

section Assembly

variable {n : ℕ}

/-- The slice extension of `F` is `(u + ωv)` with `u + iv = F(x₀ + i|x|)`. -/
private theorem sliceExtension_eq_radialAxialMul (F : ℂ → ℂ) :
    sliceExtension (n := n) F = radialAxialMul n (holPlaneRe F) (holPlaneIm F) (fun _ => 1) := by
  funext p
  simp [sliceExtension, radialAxialMul, holPlaneRe, holPlaneIm, planeToC, euclideanNorm,
    Algebra.algebraMap_eq_smul_one, smul_smul]

private theorem isSliceMonogenicOn_finset_sum' {Ω : Set (ℝ × EuclideanPoint n)} {ι : Type*}
    (s : Finset ι) {g : ι → ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hg : ∀ i ∈ s, IsSliceMonogenicOn (g i) Ω) :
    IsSliceMonogenicOn (fun p => ∑ i ∈ s, g i p) Ω := by
  classical
  intro η z hz
  have hfun : sliceCoord (fun p => ∑ i ∈ s, g i p) η = ∑ i ∈ s, sliceCoord (g i) η := by
    funext w
    simp [sliceCoord, map_sum]
  rw [hfun]
  clear hfun
  induction s using Finset.induction_on with
  | empty => exact ⟨differentiableAt_const _, by simp⟩
  | insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact (hg i (Finset.mem_insert_self i s) η z hz).add
        (ih fun j hj => hg j (Finset.mem_insert_of_mem hj))

/-- `Δʲ (∑ᵢ Gᵢ cᵢ) = ∑ᵢ (Δʲ Gᵢ) cᵢ` on an open set where all `Δⁱ Gᵢ` are smooth. -/
private theorem smoothCKLaplacian_iterate_sum_mul_const {ι : Type*} (s : Finset ι)
    {G : ι → ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} (c : ι → EuclideanCliffordAlgebra n)
    {V : Set (ℝ × EuclideanPoint n)} (hV : IsOpen V)
    (hG : ∀ i ∈ s, ∀ j, ContDiffOn ℝ ∞ (ckCoordinates (smoothCKLaplacian^[j] (G i))) V) (j : ℕ) :
    EqOn (smoothCKLaplacian^[j] fun q => ∑ i ∈ s, G i q * c i)
      (fun q => ∑ i ∈ s, smoothCKLaplacian^[j] (G i) q * c i) V := by
  induction j with
  | zero => intro q _; rfl
  | succ j ih =>
    intro q hq
    rw [Function.iterate_succ_apply',
      smoothCKLaplacian_congr_of_eventuallyEq (ih.eventuallyEq_of_mem (hV.mem_nhds hq)),
      smoothCKLaplacian_sum_mul_const s _ hV (fun i hi => hG i hi j) hq]
    exact Finset.sum_congr rfl fun i _ => by rw [Function.iterate_succ_apply']

/-- Two functions continuous at a point of an open set, agreeing off the axis, agree there. -/
theorem eq_of_eqOn_ne_zero {F G : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    {Ω : Set (ℝ × EuclideanPoint n)} (hΩ : IsOpen Ω) {e : EuclideanPoint n} (he : e ≠ 0)
    {p : ℝ × EuclideanPoint n} (hp : p ∈ Ω) (hF : ContinuousAt (ckCoordinates F) p)
    (hG : ContinuousAt (ckCoordinates G) p) (h : ∀ q ∈ Ω, q.2 ≠ 0 → F q = G q) : F p = G p := by
  by_cases h0 : p.2 = 0
  · have hl : Tendsto (fun ε : ℝ => ((p.1, ε • e) : ℝ × EuclideanPoint n)) (𝓝[>] 0) (𝓝 p) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds ?_
      have hc : Continuous fun ε : ℝ => ((p.1, ε • e) : ℝ × EuclideanPoint n) := by fun_prop
      have h := hc.tendsto 0
      rwa [zero_smul, show ((p.1, (0 : EuclideanPoint n)) : ℝ × EuclideanPoint n) = p from
        Prod.ext rfl h0.symm] at h
    have hev : (fun ε : ℝ => ckCoordinates F (p.1, ε • e)) =ᶠ[𝓝[>] 0]
        fun ε => ckCoordinates G (p.1, ε • e) := by
      filter_upwards [hl.eventually (hΩ.mem_nhds hp), self_mem_nhdsWithin] with ε hε hpos
      simp only [ckCoordinates]
      rw [h _ hε (smul_ne_zero (ne_of_gt hpos) he)]
    have := tendsto_nhds_unique ((hF.tendsto.comp hl).congr' hev) (hG.tendsto.comp hl)
    exact (euclideanCliffordCoordinateEquiv n).injective this
  · exact h p hp h0

end Assembly

/-! ## The inverse Fueter–Sce theorem -/

/-- **The inverse Fueter–Sce theorem from the plane part**, `n = 2m + 1`: for `D` open,
preconnected, symmetric under conjugation and meeting `ℝ`, on which the plane problem of weight `m`
is solvable (`InverseVekuaSolvable`), every monogenic `g = ∑_S (a_S(x₀, |x|²) + x b_S(x₀, |x|²)) e_S`
on `Ω_D` is `Δᵐ f` there for some `f` slice monogenic on `Ω_D`: `f = ∑_S S_C[F_S] e_S` with `F_S`
the plane solution for the coefficients `A_S`, `B_S` read off `g`. The coefficients `a_S`, `b_S`
carry no regularity. -/
theorem exists_isSliceMonogenicOn_smoothCKLaplacian_iterate_eq_of_solvable (m : ℕ) {D : Set ℂ}
    (hD : IsOpen D) (hc : IsPreconnected D) (hsymm : ∀ z ∈ D, conj z ∈ D) {x₀ : ℝ}
    (hx₀ : (x₀ : ℂ) ∈ D) (hsol : InverseVekuaSolvable m D)
    {g : ℝ × EuclideanPoint (2 * m + 1) → EuclideanCliffordAlgebra (2 * m + 1)}
    (hg : SmoothCKMonogenicOnNhd g (axialSliceDomain D))
    {a b : Finset (Fin (2 * m + 1)) → ℝ × ℝ → ℝ}
    (hax : EqOn g (fun p => ∑ S, smoothAxial (2 * m + 1) (a S) (b S) p *
      euclideanCliffordBasis (2 * m + 1) S) (axialSliceDomain D)) :
    ∃ f : ℝ × EuclideanPoint (2 * m + 1) → EuclideanCliffordAlgebra (2 * m + 1),
      IsSliceMonogenicOn f (axialSliceDomain D) ∧
        EqOn (smoothCKLaplacian^[m] f) g (axialSliceDomain D) := by
  set η := firstUnitVector m
  set e := euclideanCliffordBasis (2 * m + 1)
  have hΩ : IsOpen (axialSliceDomain (n := 2 * m + 1) D) := isOpen_axialSliceDomain hD hsymm
  have hgs : ∀ p ∈ axialSliceDomain D, ContDiffAt ℝ ∞ (ckCoordinates g) p :=
    fun p hp => (hg p hp).1
  have hex : ∀ S, ∃ F : ℂ → ℂ, DifferentiableOn ℂ F D ∧ (∀ z, F (conj z) = conj (F z)) ∧
      ∀ t ∈ planeToC ⁻¹' D, 0 < t 1 →
        (invCoordDeriv 1)^[m] (holPlaneRe F) t = axialCoeffA g η S t / ((2 * m)‼ : ℝ) ∧
          (derivInvCoord 1)^[m] (holPlaneIm F) t = axialCoeffB g η S t / ((2 * m)‼ : ℝ) :=
    fun S => hsol _ _ (contDiffOn_axialCoeff hsymm hgs η S).1
      (contDiffOn_axialCoeff hsymm hgs η S).2
      (fun t => by rw [← planeRefl_apply]; exact axialCoeffA_planeRefl t)
      (fun t => by rw [← planeRefl_apply]; exact axialCoeffB_planeRefl t) fun t ht htpos => by
        have h := vekua_axialCoeff hD hsymm hg hax η S ht htpos
        rwa [show (((2 * m + 1 : ℕ) : ℝ) - 1) = 2 * m by push_cast; ring] at h
  choose F hFd hFi hFv using hex
  set f : ℝ × EuclideanPoint (2 * m + 1) → EuclideanCliffordAlgebra (2 * m + 1) :=
    fun p => ∑ S, sliceExtension (F S) p * e S
  have hf : IsSliceMonogenicOn f (axialSliceDomain D) :=
    isSliceMonogenicOn_finset_sum' _ fun S _ =>
      isSliceMonogenicOn_sliceExtension_mul hD hsymm (fun z _ => hFi S z) (hFd S) _
  refine ⟨f, hf, ?_⟩
  -- off the axis
  set Ξ : Set (Fin 2 → ℝ) := planeToC ⁻¹' D ∩ {t | 0 < t 1}
  have hΞ : IsOpen Ξ :=
    (isOpen_preimage_planeToC hD).inter (isOpen_lt continuous_const (continuous_apply 1))
  have hpos : ∀ t ∈ Ξ, 0 < t 1 := fun t ht => ht.2
  have hpos' : ∀ t ∈ Ξ, t 1 ≠ 0 := fun t ht => ht.2.ne'
  have hW : IsOpen (radialAxialDomain (2 * m + 1) Ξ) := isOpen_radialAxialDomain hΞ hpos
  have hu : ∀ S, ContDiffOn ℝ ∞ (holPlaneRe (F S)) Ξ := fun S =>
    (contDiffOn_holPlaneRe hD (hFd S)).mono inter_subset_left
  have hv : ∀ S, ContDiffOn ℝ ∞ (holPlaneIm (F S)) Ξ := fun S =>
    (contDiffOn_holPlaneIm hD (hFd S)).mono inter_subset_left
  have hfe : f = fun q => ∑ S, radialAxialMul (2 * m + 1) (holPlaneRe (F S)) (holPlaneIm (F S))
      (fun _ => 1) q * e S := by
    simp only [f, sliceExtension_eq_radialAxialMul]
  have hd2 : ((2 * m)‼ : ℝ) ≠ 0 := by positivity
  have hcoef : lemmaTwoCoeff (2 * (m : ℝ)) m * ((m.choose m : ℕ) : ℝ) = ((2 * m)‼ : ℝ) := by
    rw [lemmaTwoCoeff_two_mul_self, Nat.choose_self, Nat.doubleFactorial_two_mul]
    push_cast; ring
  have hoff : ∀ p ∈ radialAxialDomain (2 * m + 1) Ξ, smoothCKLaplacian^[m] f p = g p := by
    intro p hp
    rw [hfe, smoothCKLaplacian_iterate_sum_mul_const Finset.univ _ hW (fun S _ j =>
      contDiffOn_smoothCKLaplacian_iterate_radialAxialMul hΞ hpos (hu S) (hv S)
        smoothMonogenic_one smoothEuler_one j) m hp,
      eqOn_sum_radialAxialMul_axialCoeff hsymm hax η hp]
    refine Finset.sum_congr rfl fun S _ => ?_
    congr 1
    rw [smoothCKLaplacian_iterate_radialAxialMul hΞ hpos (hu S) (hv S) smoothMonogenic_one
      smoothEuler_one m hp,
      show (((2 * m + 1 : ℕ) : ℝ) + 2 * ((0 : ℕ) : ℝ) - 1) = 2 * (m : ℝ) by push_cast; ring]
    have h₁ : ∀ t ∈ Ξ, coordDeriv 0 (planarLaplacian^[0] (holPlaneRe (F S))) t -
        coordDeriv 1 (planarLaplacian^[0] (holPlaneIm (F S))) t = 0 :=
      fun t ht => (holPlane_cauchyRiemann hD (hFd S) ht.1).1
    have h₂ : ∀ t ∈ Ξ, coordDeriv 0 (planarLaplacian^[0] (holPlaneIm (F S))) t +
        coordDeriv 1 (planarLaplacian^[0] (holPlaneRe (F S))) t = 0 :=
      fun t ht => (holPlane_cauchyRiemann hD (hFd S) ht.1).2
    have eu := planeRadialLaplacian_iterate_eqOn_of_cauchyRiemann hΞ hpos' (hu S) (hv S) h₁ h₂ m
    have ev := planeRadialLaplacian'_iterate_eqOn_of_cauchyRiemann hΞ hpos' (hu S) (hv S) h₁ h₂ m
    rw [zero_add] at eu ev
    refine radialAxialMul_congr (fun t ht => ?_) (fun t ht => ?_) _ hp
    · rw [eu ht]
      simp only [Function.iterate_zero, id, (hFv S t ht.1 ht.2).1]
      rw [hcoef]; field_simp
    · rw [ev ht]
      simp only [Function.iterate_zero, id, (hFv S t ht.1 ht.2).2]
      rw [hcoef]; field_simp
  -- on the axis, by continuity
  have hΔf := smoothCKMonogenicOnNhd_smoothCKLaplacian_iterate_of_isSliceMonogenicOn m hD hc hsymm
    hx₀ hf
  intro p hp
  exact eq_of_eqOn_ne_zero hΩ (spherePoint_ne_zero η) hp (hΔf p hp).1.continuousAt
    (hg p hp).1.continuousAt fun q hq hq0 => hoff q (mem_radialAxialDomain_iff.2 ⟨hq, hq0⟩)

/-- **The inverse Fueter–Sce theorem on vertically convex axially symmetric slice domains**,
`n = 2m + 1`: for `D` open, preconnected, symmetric under conjugation, meeting `ℝ` and vertically
convex towards `ℝ`, every monogenic `g = ∑_S (a_S(x₀, |x|²) + x b_S(x₀, |x|²)) e_S` on `Ω_D` is
`Δᵐ f` there for some `f` slice monogenic on `Ω_D`. It inverts the Fueter–Sce map
`τₙ = Δᵐ : SM(Ω_D) → AM(Ω_D)` of [DDG23, p. 8, Theorems 2.6 and 3.3]
(`smoothCKMonogenicOnNhd_smoothCKLaplacian_iterate_of_isSliceMonogenicOn`), by the method of
[CPSS14, Theorem 3, pp. 7–9]: the Fueter primitive `u + iv` of each component `A + ωB` is the
integral (8), (9) from the axis `r = 0` (instead of from `r = c > 0`), with coefficients solving
(10)–(12). The coefficients `a_S`, `b_S` carry no regularity: `A`, `B` are read off `g`. -/
theorem exists_isSliceMonogenicOn_smoothCKLaplacian_iterate_eq (m : ℕ) {D : Set ℂ}
    (hD : IsOpen D) (hc : IsPreconnected D) (hsymm : ∀ z ∈ D, conj z ∈ D)
    (hvert : ∀ z ∈ D, ∀ s ∈ Icc (0 : ℝ) 1, ((z.re : ℂ) + (s * z.im : ℝ) * I) ∈ D) {x₀ : ℝ}
    (hx₀ : (x₀ : ℂ) ∈ D)
    {g : ℝ × EuclideanPoint (2 * m + 1) → EuclideanCliffordAlgebra (2 * m + 1)}
    (hg : SmoothCKMonogenicOnNhd g (axialSliceDomain D))
    {a b : Finset (Fin (2 * m + 1)) → ℝ × ℝ → ℝ}
    (hax : EqOn g (fun p => ∑ S, smoothAxial (2 * m + 1) (a S) (b S) p *
      euclideanCliffordBasis (2 * m + 1) S) (axialSliceDomain D)) :
    ∃ f : ℝ × EuclideanPoint (2 * m + 1) → EuclideanCliffordAlgebra (2 * m + 1),
      IsSliceMonogenicOn f (axialSliceDomain D) ∧
        EqOn (smoothCKLaplacian^[m] f) g (axialSliceDomain D) :=
  exists_isSliceMonogenicOn_smoothCKLaplacian_iterate_eq_of_solvable m hD hc hsymm hx₀
    (inverseVekuaSolvable_of_vertical m hD hc hsymm hvert hx₀) hg hax

/-! ## [DDG23b, Remark 7.17] where the plane part is solvable -/

/-- **[DDG23b, Remark 7.17], p. 31**, citing its [29]: the second polyanalytic Fueter–Sce map
`τ_{M+1} : SP_{M+1}(Ω) → AM(Ω)` is surjective, `n = 2m + 1`, on axially symmetric slice domains
`Ω = Ω_D` on which the plane part is solvable (`InverseVekuaSolvable`): every axially monogenic
`g = ∑_S (a_S(x₀, |x|²) + x b_S(x₀, |x|²)) e_S` on `Ω` is `τ_{M+1}(f)` off the axis for some `f`
slice polyanalytic of order `M + 1` on `Ω`, `f = x̄ᴹ f_M/(2ᴹ M!)` with `Δᵐ f_M = g`
(`exists_isSliceMonogenicOn_smoothCKLaplacian_iterate_eq_of_solvable`). -/
theorem exists_polyFueterSceTau_eq_of_solvable (m M : ℕ) {D : Set ℂ} (hD : IsOpen D)
    (hc : IsPreconnected D) (hsymm : ∀ z ∈ D, conj z ∈ D)
    {x₀ : ℝ} (hx₀ : (x₀ : ℂ) ∈ D) (hsol : InverseVekuaSolvable m D)
    {g : ℝ × EuclideanPoint (2 * m + 1) → EuclideanCliffordAlgebra (2 * m + 1)}
    (hg : SmoothCKMonogenicOnNhd g (axialSliceDomain D))
    {a b : Finset (Fin (2 * m + 1)) → ℝ × ℝ → ℝ}
    (hax : EqOn g (fun p => ∑ S, smoothAxial (2 * m + 1) (a S) (b S) p *
      euclideanCliffordBasis (2 * m + 1) S) (axialSliceDomain D)) :
    ∃ f : ℝ × EuclideanPoint (2 * m + 1) → EuclideanCliffordAlgebra (2 * m + 1),
      IsSlicePolyanalyticOn M f (axialSliceDomain D) ∧
        EqOn (polyFueterSceTau M m f) g (axialSliceDomain D ∩ {p | p.2 ≠ 0}) := by
  obtain ⟨f₁, hf₁, hΔ⟩ :=
    exists_isSliceMonogenicOn_smoothCKLaplacian_iterate_eq_of_solvable m hD hc hsymm hx₀ hsol hg hax
  set A : ℝ := ((2 ^ M * M.factorial : ℕ) : ℝ)
  have hA : A ≠ 0 := by positivity
  set c := algebraMap ℝ (EuclideanCliffordAlgebra (2 * m + 1)) A⁻¹
  set fs : Fin (M + 1) → ℝ × EuclideanPoint (2 * m + 1) → EuclideanCliffordAlgebra (2 * m + 1) :=
    fun k => if k = Fin.last M then fun q => f₁ q * c else fun _ => 0
  have hfs : ∀ k, IsSliceMonogenicOn (fs k) (axialSliceDomain D) := by
    intro k
    by_cases hk : k = Fin.last M
    · simp only [fs, hk, ite_true]
      intro η z hz
      have h := (hf₁ η z hz).comp_clm (L := cliffordCoordMulRight c) fun e => by
        simp [cliffordCoordMulLeft_eq, cliffordCoordMulRight_eq, mul_assoc]
      refine h.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
      simp [sliceCoord, cliffordCoordMulRight_eq]
    · simp only [fs, hk, ite_false]
      exact isSliceMonogenicOn_zero _
  refine ⟨fun q => ∑ k : Fin (M + 1), ckParavectorConj q ^ (k : ℕ) * fs k q,
    (isSlicePolyanalyticOn_iff (by omega) hD hc hsymm hx₀).2 ⟨fs, hfs, fun _ _ => rfl⟩, ?_⟩
  have hW : IsOpen (axialSliceDomain (n := 2 * m + 1) D ∩ {p | p.2 ≠ 0}) :=
    (isOpen_axialSliceDomain hD hsymm).inter (isOpen_ne_fun continuous_snd continuous_const)
  have hV := eqOn_globalOperator_iterate_sum_ckParavectorConj_pow_mul hD hc hsymm hx₀ hfs
  have hV' : EqOn (globalOperator^[M] fun q =>
      ∑ k : Fin (M + 1), ckParavectorConj q ^ (k : ℕ) * fs k q) f₁
      (axialSliceDomain D ∩ {p | p.2 ≠ 0}) := fun q hq => by
    rw [hV hq]
    simp only [fs, ite_true, c, ← Algebra.commutes, ← Algebra.smul_def, smul_smul]
    rw [show ((2 ^ M * M.factorial : ℕ) : ℝ) = A from rfl, mul_inv_cancel₀ hA, one_smul]
  intro p hp
  rw [polyFueterSceTau, smoothCKLaplacian_iterate_congr hW hV' m hp, hΔ hp.1]

/-- **[DDG23b, Remark 7.17], p. 31**, citing its [29]: the first polyanalytic Fueter–Sce map
`C_{M+1} : SP_{M+1}(Ω) → AM_{M+1}(Ω)` is surjective, `n = 2m + 1`, on axially symmetric slice
domains `Ω = Ω_D` on which the plane part is solvable (`InverseVekuaSolvable`): every `g = ∑_{k≤M} x₀ᵏ gₖ` on `Ω` with
`gₖ` axially monogenic, `gₖ = ∑_S (a_{k,S}(x₀, |x|²) + x b_{k,S}(x₀, |x|²)) e_S`, is `C_{M+1}(f)`
for some `f` slice polyanalytic of order `M + 1` on `Ω`, `f = ∑ₖ x̄ᵏ fₖ` with `Δᵐ fₖ = gₖ`
(`exists_isSliceMonogenicOn_smoothCKLaplacian_iterate_eq_of_solvable`). -/
theorem exists_polyFueterSceC_eq_of_solvable (m M : ℕ) {D : Set ℂ} (hD : IsOpen D)
    (hc : IsPreconnected D) (hsymm : ∀ z ∈ D, conj z ∈ D)
    {x₀ : ℝ} (hx₀ : (x₀ : ℂ) ∈ D) (hsol : InverseVekuaSolvable m D)
    {gs : Fin (M + 1) → ℝ × EuclideanPoint (2 * m + 1) → EuclideanCliffordAlgebra (2 * m + 1)}
    (hgs : ∀ k, SmoothCKMonogenicOnNhd (gs k) (axialSliceDomain D))
    {a b : Fin (M + 1) → Finset (Fin (2 * m + 1)) → ℝ × ℝ → ℝ}
    (hax : ∀ k, EqOn (gs k) (fun p => ∑ S, smoothAxial (2 * m + 1) (a k S) (b k S) p *
      euclideanCliffordBasis (2 * m + 1) S) (axialSliceDomain D))
    {g : ℝ × EuclideanPoint (2 * m + 1) → EuclideanCliffordAlgebra (2 * m + 1)}
    (hg : EqOn g (fun p => ∑ k : Fin (M + 1), p.1 ^ (k : ℕ) • gs k p) (axialSliceDomain D)) :
    ∃ f : ℝ × EuclideanPoint (2 * m + 1) → EuclideanCliffordAlgebra (2 * m + 1),
      IsSlicePolyanalyticOn M f (axialSliceDomain D) ∧
        EqOn (polyFueterSceC D M m f) g (axialSliceDomain D) := by
  choose fs hfs hΔ using fun k =>
    exists_isSliceMonogenicOn_smoothCKLaplacian_iterate_eq_of_solvable m hD hc hsymm hx₀ hsol (hgs k) (hax k)
  refine ⟨fun q => ∑ k : Fin (M + 1), ckParavectorConj q ^ (k : ℕ) * fs k q,
    (isSlicePolyanalyticOn_iff (by omega) hD hc hsymm hx₀).2 ⟨fs, hfs, fun _ _ => rfl⟩,
    fun p hp => ?_⟩
  rw [eqOn_polyFueterSceC hD hsymm hfs (fun _ _ => rfl) hp, hg hp]
  exact Finset.sum_congr rfl fun k _ => by rw [hΔ k hp]

/-- **[DDG23b, Remark 7.17], p. 31**, on axially symmetric slice domains `Ω = Ω_D` with `D`
vertically convex towards `ℝ`: `τ_{M+1}` is onto the axially monogenic functions, `n = 2m + 1`. -/
theorem exists_polyFueterSceTau_eq_of_vertical (m M : ℕ) {D : Set ℂ} (hD : IsOpen D)
    (hc : IsPreconnected D) (hsymm : ∀ z ∈ D, conj z ∈ D)
    (hvert : ∀ z ∈ D, ∀ s ∈ Icc (0 : ℝ) 1, ((z.re : ℂ) + (s * z.im : ℝ) * I) ∈ D) {x₀ : ℝ}
    (hx₀ : (x₀ : ℂ) ∈ D)
    {g : ℝ × EuclideanPoint (2 * m + 1) → EuclideanCliffordAlgebra (2 * m + 1)}
    (hg : SmoothCKMonogenicOnNhd g (axialSliceDomain D))
    {a b : Finset (Fin (2 * m + 1)) → ℝ × ℝ → ℝ}
    (hax : EqOn g (fun p => ∑ S, smoothAxial (2 * m + 1) (a S) (b S) p *
      euclideanCliffordBasis (2 * m + 1) S) (axialSliceDomain D)) :
    ∃ f : ℝ × EuclideanPoint (2 * m + 1) → EuclideanCliffordAlgebra (2 * m + 1),
      IsSlicePolyanalyticOn M f (axialSliceDomain D) ∧
        EqOn (polyFueterSceTau M m f) g (axialSliceDomain D ∩ {p | p.2 ≠ 0}) :=
  exists_polyFueterSceTau_eq_of_solvable m M hD hc hsymm hx₀
    (inverseVekuaSolvable_of_vertical m hD hc hsymm hvert hx₀) hg hax

/-- **[DDG23b, Remark 7.17], p. 31**, on axially symmetric slice domains `Ω = Ω_D` with `D`
vertically convex towards `ℝ`: `C_{M+1}` is onto the polyanalytic monogenic functions
`∑_{k≤M} x₀ᵏ gₖ`, `gₖ` axially monogenic, `n = 2m + 1`. -/
theorem exists_polyFueterSceC_eq_of_vertical (m M : ℕ) {D : Set ℂ} (hD : IsOpen D)
    (hc : IsPreconnected D) (hsymm : ∀ z ∈ D, conj z ∈ D)
    (hvert : ∀ z ∈ D, ∀ s ∈ Icc (0 : ℝ) 1, ((z.re : ℂ) + (s * z.im : ℝ) * I) ∈ D) {x₀ : ℝ}
    (hx₀ : (x₀ : ℂ) ∈ D)
    {gs : Fin (M + 1) → ℝ × EuclideanPoint (2 * m + 1) → EuclideanCliffordAlgebra (2 * m + 1)}
    (hgs : ∀ k, SmoothCKMonogenicOnNhd (gs k) (axialSliceDomain D))
    {a b : Fin (M + 1) → Finset (Fin (2 * m + 1)) → ℝ × ℝ → ℝ}
    (hax : ∀ k, EqOn (gs k) (fun p => ∑ S, smoothAxial (2 * m + 1) (a k S) (b k S) p *
      euclideanCliffordBasis (2 * m + 1) S) (axialSliceDomain D))
    {g : ℝ × EuclideanPoint (2 * m + 1) → EuclideanCliffordAlgebra (2 * m + 1)}
    (hg : EqOn g (fun p => ∑ k : Fin (M + 1), p.1 ^ (k : ℕ) • gs k p) (axialSliceDomain D)) :
    ∃ f : ℝ × EuclideanPoint (2 * m + 1) → EuclideanCliffordAlgebra (2 * m + 1),
      IsSlicePolyanalyticOn M f (axialSliceDomain D) ∧
        EqOn (polyFueterSceC D M m f) g (axialSliceDomain D) :=
  exists_polyFueterSceC_eq_of_solvable m M hD hc hsymm hx₀
    (inverseVekuaSolvable_of_vertical m hD hc hsymm hvert hx₀) hgs hax hg

end CliffordAnalysis
