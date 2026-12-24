/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedPower.FueterHigherOrder
public import ClassicalAnalysis.Calculus.InverseVekua
public import CliffordAnalysis.GeneralizedPower.PolyanalyticFueterSce
public import Mathlib.LinearAlgebra.Vandermonde

/-!
# The inverse Fueter mapping theorem

[CPSS14]: for odd `m = 2M + 1`, `Pₖ` homogeneous monogenic of degree `k` and `N = k + M`, the
Fueter map `Ft[h, Pₖ] = Δ^{k+(m−1)/2} [(u(x₀, r) + ω v(x₀, r)) Pₖ(x)]`, `h = u + iv` holomorphic
on an open `Ξ` of the upper half plane (`fueterMap`), and its inversion on rectangles:

* `fueterMap_eqOn` — the explicit form (7), from [PS10]:
  `Ft[h, Pₖ] = (2N)!! ((r⁻¹∂ᵣ)ᴺ u + ω (∂ᵣ r⁻¹)ᴺ v) Pₖ`;
* `fueterMap_add_smul` — Remark 1, `Ft` is real linear;
* `fueterMap_inverseFueter`, `exists_fueterMap_eq` — Theorem 3: on the rectangle
  `Ω = {(x₀, x) : (x₀, r) ∈ (a, b) × (c, d)}`, `c > 0`, an axial monogenic function
  `H = (A + ωB) Pₖ` of degree `k` (`A`, `B` of class `C¹` near `[a, b] × [c, d]` solving the
  Vekua-type system (2) there) is `Ft[h, Pₖ]` for `h = u + iv` with `u`, `v` given by (8), (9) and
  any coefficients solving (10)–(12), and such coefficients exist;
* `exists_inverseFueterCoeff_of_fueterMap_eq` — Theorem 3, converse: every Fueter primitive of `H`
  is of the form (8), (9) with coefficients solving (10)–(12), `Pₖ ≠ 0`;
* `fueterMap_eq_zero_iff` — Corollary 1: on a connected `Ξ`, `Ft[h, Pₖ] = 0` exactly when `h` is a
  polynomial with real coefficients of degree at most `2k + m − 2`; `fueterMap_eq_iff` — Remark 3.

The plane part — the integrals (13), (14), the Cauchy–Riemann equations for (8), (9) and the
system (10)–(12) — is `Calculus/InverseVekua.lean`; the slices `x₀ = const` are handled by
[CPSS14, Lemma 1 and Theorem 2] (`Calculus/RepeatedIntegration.lean`).

See the reference key in `references.md`.
-/


@[expose] public section

noncomputable section

open Set Filter Topology Complex
open scoped Nat ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis

/-- **The Fueter map** [CPSS14, Theorem 1, p. 2]:
`Ft[h, Pₖ](x₀, x) = Δ^{k+(m−1)/2} [(u(x₀, r) + ω v(x₀, r)) Pₖ(x)]`, `h = u + iv`. -/
def fueterMap (m k : ℕ) (h : ℂ → ℂ) (P : CliffordPolynomial m) :
    ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m :=
  smoothCKLaplacian^[k + (m - 1) / 2]
    (radialAxialMul m (holPlaneRe h) (holPlaneIm h) (cliffordPolynomialRealize m P))

private theorem fueterMap_odd (M k : ℕ) (h : ℂ → ℂ) (P : CliffordPolynomial (2 * M + 1)) :
    fueterMap (2 * M + 1) k h P = smoothCKLaplacian^[k + M]
      (radialAxialMul (2 * M + 1) (holPlaneRe h) (holPlaneIm h)
        (cliffordPolynomialRealize (2 * M + 1) P)) := by
  rw [fueterMap, show (2 * M + 1 - 1) / 2 = M by omega]

variable {M k : ℕ} {P : CliffordPolynomial (2 * M + 1)}

private theorem pos_of_mem_preimage {Ξc : Set ℂ} (hΞc : ∀ z ∈ Ξc, 0 < z.im) :
    ∀ t ∈ planeToC ⁻¹' Ξc, 0 < t 1 := fun t ht => by simpa [planeToC] using hΞc _ ht

private theorem doubleFactorial_eq (N : ℕ) :
    lemmaTwoCoeff (2 * ((N : ℕ) : ℝ)) N * ((N.choose N : ℕ) : ℝ) = ((2 * N)‼ : ℝ) := by
  rw [lemmaTwoCoeff_two_mul_self, Nat.choose_self, Nat.doubleFactorial_two_mul]
  push_cast; ring

/-- **[CPSS14, (7)], p. 6**, from [PS10]: for `h = u + iv` holomorphic on an open `Ξ` of the upper
half plane, `Ft[h, Pₖ] = (2k + m − 1)!! ((r⁻¹∂ᵣ)^{k+(m−1)/2} u + ω (∂ᵣ r⁻¹)^{k+(m−1)/2} v) Pₖ`. -/
theorem fueterMap_eqOn (hP : P ∈ homogeneousMonogenicSubmodule (2 * M + 1) k) {Ξc : Set ℂ}
    (hΞ : IsOpen Ξc) (hΞc : ∀ z ∈ Ξc, 0 < z.im) {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h Ξc) :
    EqOn (fueterMap (2 * M + 1) k h P)
      (radialAxialMul (2 * M + 1)
        (fun t => ((2 * (k + M))‼ : ℝ) * (invCoordDeriv 1)^[k + M] (holPlaneRe h) t)
        (fun t => ((2 * (k + M))‼ : ℝ) * (derivInvCoord 1)^[k + M] (holPlaneIm h) t)
        (cliffordPolynomialRealize (2 * M + 1) P))
      (radialAxialDomain (2 * M + 1) (planeToC ⁻¹' Ξc)) := by
  have h0 := smoothCKLaplacian_iterate_radialAxialMul_eqOn_of_cauchyRiemann
    (isOpen_preimage_planeToC hΞ) (pos_of_mem_preimage hΞc) hP (contDiffOn_holPlaneRe hΞ hh)
    (contDiffOn_holPlaneIm hΞ hh) (p := 0)
    (fun t ht => (holPlane_cauchyRiemann hΞ hh ht).1)
    (fun t ht => (holPlane_cauchyRiemann hΞ hh ht).2)
  rw [zero_add] at h0
  rw [fueterMap_odd]
  refine h0.trans (radialAxialMul_congr (fun t _ => ?_) (fun t _ => ?_) _) <;>
    simp only [Function.iterate_zero, id, doubleFactorial_eq]

/-! ## Theorem 1 and the Vekua system (2) -/

/-- **[CPSS14, Theorem 1], p. 2** ([Som00, Theorem 1]): for `h` holomorphic on an open `Ξ` of the
upper half plane, `Ft[h, Pₖ]` is monogenic on `Ω = {(x₀, x) : x₀ + i|x| ∈ Ξ}`. -/
theorem smoothCKMonogenicOnNhd_fueterMap (hP : P ∈ homogeneousMonogenicSubmodule (2 * M + 1) k)
    {Ξc : Set ℂ} (hΞ : IsOpen Ξc) (hΞc : ∀ z ∈ Ξc, 0 < z.im) {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h Ξc) :
    SmoothCKMonogenicOnNhd (fueterMap (2 * M + 1) k h P)
      (radialAxialDomain (2 * M + 1) (planeToC ⁻¹' Ξc)) := by
  rw [fueterMap_odd]
  exact smoothCKMonogenicOnNhd_smoothCKLaplacian_iterate_radialAxialMul_holomorphic hΞ hΞc hh hP

/-- **[CPSS14, (1)–(2)], p. 3**: the coefficients `A = (r⁻¹∂ᵣ)ᴺ u`, `B = (∂ᵣ r⁻¹)ᴺ v` of
`Ft[h, Pₖ] = (2N)!! (A + ωB) Pₖ` (`fueterMap_eqOn`) solve the Vekua-type system
`∂ₓ₀A − ∂ᵣB = ((2k + m − 1)/r) B`, `∂ₓ₀B + ∂ᵣA = 0`. -/
theorem fueterMap_vekua {Ξc : Set ℂ} (hΞ : IsOpen Ξc) (hΞc : ∀ z ∈ Ξc, 0 < z.im)
    {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h Ξc) :
    (∀ t ∈ planeToC ⁻¹' Ξc, coordDeriv 0 ((invCoordDeriv 1)^[k + M] (holPlaneRe h)) t -
        coordDeriv 1 ((derivInvCoord 1)^[k + M] (holPlaneIm h)) t =
      (2 * k + (2 * M + 1) - 1 : ℝ) / t 1 * (derivInvCoord 1)^[k + M] (holPlaneIm h) t) ∧
    (∀ t ∈ planeToC ⁻¹' Ξc, coordDeriv 0 ((derivInvCoord 1)^[k + M] (holPlaneIm h)) t +
        coordDeriv 1 ((invCoordDeriv 1)^[k + M] (holPlaneRe h)) t = 0) := by
  have h0 := vekua_of_cauchyRiemann (isOpen_preimage_planeToC hΞ)
    (fun t ht => (pos_of_mem_preimage hΞc t ht).ne') (contDiffOn_holPlaneRe hΞ hh)
    (contDiffOn_holPlaneIm hΞ hh) (p := 0) (fun t ht => (holPlane_cauchyRiemann hΞ hh ht).1)
    (fun t ht => (holPlane_cauchyRiemann hΞ hh ht).2) (k + M)
  simp only [Function.iterate_zero, id] at h0
  refine ⟨fun t ht => ?_, h0.2⟩
  rw [h0.1 t ht]; push_cast; ring

/-- **[CPSS14, Remark 1], p. 3**: `Ft[c₁h₁ + c₂h₂, Pₖ] = c₁ Ft[h₁, Pₖ] + c₂ Ft[h₂, Pₖ]`, real
`c₁`, `c₂`, on `Ω̃` for `h₁`, `h₂` holomorphic on `Ξ`. -/
theorem fueterMap_add_smul (hP : P ∈ homogeneousMonogenicSubmodule (2 * M + 1) k) {Ξc : Set ℂ}
    (hΞ : IsOpen Ξc) (hΞc : ∀ z ∈ Ξc, 0 < z.im) {h₁ h₂ : ℂ → ℂ}
    (hh₁ : DifferentiableOn ℂ h₁ Ξc) (hh₂ : DifferentiableOn ℂ h₂ Ξc) (c₁ c₂ : ℝ) :
    EqOn (fueterMap (2 * M + 1) k (fun z => (c₁ : ℂ) * h₁ z + (c₂ : ℂ) * h₂ z) P)
      (fun p => c₁ • fueterMap (2 * M + 1) k h₁ P p + c₂ • fueterMap (2 * M + 1) k h₂ P p)
      (radialAxialDomain (2 * M + 1) (planeToC ⁻¹' Ξc)) := by
  obtain ⟨hQ, hE⟩ := realize_smoothMonogenic_smoothEuler hP
  have hΞ' := isOpen_preimage_planeToC hΞ
  have hpos := pos_of_mem_preimage hΞc
  have hV := isOpen_radialAxialDomain (m := 2 * M + 1) hΞ' hpos
  set Q := cliffordPolynomialRealize (2 * M + 1) P
  have hsm : ∀ {u v : (Fin 2 → ℝ) → ℝ}, ContDiffOn ℝ ∞ u (planeToC ⁻¹' Ξc) →
      ContDiffOn ℝ ∞ v (planeToC ⁻¹' Ξc) → ∀ i, ContDiffOn ℝ ∞
        (ckCoordinates (smoothCKLaplacian^[i] (radialAxialMul (2 * M + 1) u v Q)))
        (radialAxialDomain (2 * M + 1) (planeToC ⁻¹' Ξc)) := fun hu hv i =>
    contDiffOn_smoothCKLaplacian_iterate_radialAxialMul hΞ' hpos hu hv hQ hE i
  have hsmul : ∀ (c : ℝ) (u v : (Fin 2 → ℝ) → ℝ),
      radialAxialMul (2 * M + 1) (c • u) (c • v) Q = fun p => c • radialAxialMul (2 * M + 1) u v Q p :=
    fun c u v => by
      funext p; simp only [radialAxialMul, Pi.smul_apply, smul_eq_mul]
      rw [← smul_mul_assoc, smul_add, smul_smul, smul_smul, smul_smul, smul_smul, mul_assoc]
  have hu₁ := contDiffOn_holPlaneRe hΞ hh₁
  have hv₁ := contDiffOn_holPlaneIm hΞ hh₁
  have hu₂ := contDiffOn_holPlaneRe hΞ hh₂
  have hv₂ := contDiffOn_holPlaneIm hΞ hh₂
  have hsplit : radialAxialMul (2 * M + 1)
      (holPlaneRe fun z => (c₁ : ℂ) * h₁ z + (c₂ : ℂ) * h₂ z)
      (holPlaneIm fun z => (c₁ : ℂ) * h₁ z + (c₂ : ℂ) * h₂ z) Q =
      fun p => radialAxialMul (2 * M + 1) (c₁ • holPlaneRe h₁) (c₁ • holPlaneIm h₁) Q p +
        radialAxialMul (2 * M + 1) (c₂ • holPlaneRe h₂) (c₂ • holPlaneIm h₂) Q p := by
    funext p
    simp only [radialAxialMul, holPlaneRe, holPlaneIm, Pi.smul_apply, smul_eq_mul, add_re,
      add_im, re_ofReal_mul, im_ofReal_mul]
    rw [← add_mul]; congr 1; module
  intro p hp
  simp only [fueterMap_odd]
  have e₁ : ContDiffOn ℝ ∞ (c₁ • holPlaneRe h₁) (planeToC ⁻¹' Ξc) := hu₁.const_smul c₁
  have f₁ : ContDiffOn ℝ ∞ (c₁ • holPlaneIm h₁) (planeToC ⁻¹' Ξc) := hv₁.const_smul c₁
  have e₂ : ContDiffOn ℝ ∞ (c₂ • holPlaneRe h₂) (planeToC ⁻¹' Ξc) := hu₂.const_smul c₂
  have f₂ : ContDiffOn ℝ ∞ (c₂ • holPlaneIm h₂) (planeToC ⁻¹' Ξc) := hv₂.const_smul c₂
  rw [hsplit, smoothCKLaplacian_iterate_add_eqOn hV (hsm e₁ f₁) (hsm e₂ f₂) _ hp, hsmul, hsmul]
  beta_reduce
  rw [
    eqOn_smoothCKLaplacian_iterate_const_smul hV (by simpa using hsm hu₁ hv₁ 0) c₁ _ hp,
    eqOn_smoothCKLaplacian_iterate_const_smul hV (by simpa using hsm hu₂ hv₂ 0) c₂ _ hp]

/-! ## Theorem 3 on rectangles -/

/-- The open rectangle `(a, b) × (c, d)` of the plane `(x₀, r)`. -/
def openRect (a b c d : ℝ) : Set (Fin 2 → ℝ) := {t | t 0 ∈ Ioo a b ∧ t 1 ∈ Ioo c d}

/-- The closed rectangle `[a, b] × [c, d]`. -/
def closedRect (a b c d : ℝ) : Set (Fin 2 → ℝ) := {t | t 0 ∈ Icc a b ∧ t 1 ∈ Icc c d}

private theorem isOpen_openRect (a b c d : ℝ) : IsOpen (openRect a b c d) :=
  (isOpen_Ioo.preimage (continuous_apply 0)).inter (isOpen_Ioo.preimage (continuous_apply 1))

section Rectangle

variable {a b c d : ℝ} {A B : (Fin 2 → ℝ) → ℝ} {V : Set (Fin 2 → ℝ)}

private theorem rect_seg (t : Fin 2 → ℝ) (ht : t ∈ openRect a b c d) {s : ℝ}
    (hs : s ∈ uIcc c (t 1)) : ![t 0, s] ∈ closedRect a b c d := by
  rw [uIcc_of_le ht.2.1.le] at hs
  exact ⟨by simpa using Ioo_subset_Icc_self ht.1, by simpa using ⟨hs.1, hs.2.trans ht.2.2.le⟩⟩

/-- The hypotheses of `InverseVekua` on a rectangle, from the printed Vekua system (2). -/
private theorem rect_vekua {N : ℕ} (hc : 0 < c) (hRV : closedRect a b c d ⊆ V)
    (v₁ : ∀ t ∈ closedRect a b c d,
      coordDeriv 0 A t - coordDeriv 1 B t = (2 * N : ℝ) / t 1 * B t)
    (v₂ : ∀ t ∈ closedRect a b c d, coordDeriv 0 B t + coordDeriv 1 A t = 0) :
    (∀ t ∈ openRect a b c d, ∀ s ∈ uIcc c (t 1), ![t 0, s] ∈ V) ∧
      (∀ t ∈ openRect a b c d, ∀ s ∈ uIcc c (t 1),
        s * (coordDeriv 0 A ![t 0, s] - coordDeriv 1 B ![t 0, s]) = 2 * N * B ![t 0, s]) ∧
      (∀ t ∈ openRect a b c d, ∀ s ∈ uIcc c (t 1),
        coordDeriv 0 B ![t 0, s] + coordDeriv 1 A ![t 0, s] = 0) := by
  refine ⟨fun t ht s hs => hRV (rect_seg t ht hs), fun t ht s hs => ?_,
    fun t ht s hs => v₂ _ (rect_seg t ht hs)⟩
  have h := v₁ _ (rect_seg t ht hs)
  have hs0 : s ≠ 0 := by
    rw [uIcc_of_le ht.2.1.le] at hs; linarith [hs.1]
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h
  rw [h]; field_simp

private theorem openRect_slice :
    ∀ t ∈ openRect a b c d, ∀ s ∈ Ioc c (t 1), ![t 0, s] ∈ openRect a b c d :=
  fun t ht s hs => ⟨by simpa using ht.1, by simpa using ⟨hs.1, hs.2.trans_lt ht.2.2⟩⟩

private theorem openRect_closed :
    ∀ t ∈ openRect a b c d, ∀ s ∈ Icc c (t 1), ![t 0, s] ∈ closedRect a b c d :=
  fun t ht s hs => rect_seg t ht (by rwa [uIcc_of_le ht.2.1.le])

/-- **[CPSS14, Theorem 3], p. 7**, the Fueter primitives (8), (9): for `m = 2M + 1`,
`N = k + M ≥ 1`, `A`, `B` of class `C¹` on an open `V ⊇ [a, b] × [c, d]`, `c > 0`, solving the
Vekua-type system (2) on `[a, b] × [c, d]`, and any `αⱼ`, `βⱼ` differentiable on `(a, b)` solving
(10)–(12) there, `h = u + iv` with `u`, `v` of (8), (9) is holomorphic on `(a, b) × i(c, d)` and
`Ft[h, Pₖ] = (A + ωB) Pₖ` on `Ω = {(x₀, x) : (x₀, r) ∈ (a, b) × (c, d)}`. -/
theorem fueterMap_inverseFueter (hP : P ∈ homogeneousMonogenicSubmodule (2 * M + 1) k)
    (hN : 1 ≤ k + M) (hc : 0 < c) (hV : IsOpen V) (hRV : closedRect a b c d ⊆ V)
    (hA : ContDiffOn ℝ 1 A V) (hB : ContDiffOn ℝ 1 B V)
    (v₁ : ∀ t ∈ closedRect a b c d,
      coordDeriv 0 A t - coordDeriv 1 B t = (2 * k + (2 * M + 1) - 1 : ℝ) / t 1 * B t)
    (v₂ : ∀ t ∈ closedRect a b c d, coordDeriv 0 B t + coordDeriv 1 A t = 0)
    {α β : ℕ → ℝ → ℝ} (hα : ∀ j < k + M, DifferentiableOn ℝ (α j) (Ioo a b))
    (hβ : ∀ j < k + M, DifferentiableOn ℝ (β j) (Ioo a b))
    (h10 : ∀ x ∈ Ioo a b, ∀ j < k + M, deriv (α j) x - (2 * j + 1) * β j x =
      (-1) ^ (k + M - j - 1) * inverseFueterConst (k + M) * ((k + M - 1).choose j : ℝ) *
        c ^ (2 * (k + M - j) - 1) * B ![x, c])
    (h11 : ∀ x ∈ Ioo a b, ∀ j < k + M - 1, deriv (β j) x + 2 * (j + 1) * α (j + 1) x =
      (-1) ^ (k + M - j) * inverseFueterConst (k + M) * ((k + M - 1).choose j : ℝ) *
        c ^ (2 * (k + M - j - 1)) * A ![x, c])
    (h12 : ∀ x ∈ Ioo a b, deriv (β (k + M - 1)) x = -inverseFueterConst (k + M) * A ![x, c]) :
    DifferentiableOn ℂ (planePair (inverseFueterRe (k + M) c A α)
        (inverseFueterIm (k + M) c B β)) (planeSet (openRect a b c d)) ∧
      EqOn (fueterMap (2 * M + 1) k (planePair (inverseFueterRe (k + M) c A α)
          (inverseFueterIm (k + M) c B β)) P)
        (radialAxialMul (2 * M + 1) A B (cliffordPolynomialRealize (2 * M + 1) P))
        (radialAxialDomain (2 * M + 1) (openRect a b c d)) := by
  have v₁' : ∀ t ∈ closedRect a b c d,
      coordDeriv 0 A t - coordDeriv 1 B t = (2 * (k + M : ℕ) : ℝ) / t 1 * B t := fun t ht => by
    rw [v₁ t ht]; push_cast; ring
  obtain ⟨hUV, h₁, h₂⟩ := rect_vekua hc hRV v₁' v₂
  have hU := isOpen_openRect a b c d
  have hα' : ∀ j < k + M, ∀ t ∈ openRect a b c d, DifferentiableAt ℝ (α j) (t 0) :=
    fun j hj t ht => (hα j hj).differentiableAt (isOpen_Ioo.mem_nhds ht.1)
  have hβ' : ∀ j < k + M, ∀ t ∈ openRect a b c d, DifferentiableAt ℝ (β j) (t 0) :=
    fun j hj t ht => (hβ j hj).differentiableAt (isOpen_Ioo.mem_nhds ht.1)
  have hcr := (inverseFueter_cauchyRiemann_iff hN hV hA hB hU hUV h₁ h₂ hα' hβ').2
    fun t ht => ⟨h10 _ ht.1, h11 _ ht.1, h12 _ ht.1⟩
  set u := inverseFueterRe (k + M) c A α
  set v := inverseFueterIm (k + M) c B β
  have hd := fun t (ht : t ∈ openRect a b c d) =>
    inverseFueter_cauchyRiemann_eq hN hV hA hB hU hUV h₁ h₂ ht (fun j hj => hα' j hj t ht)
      (fun j hj => hβ' j hj t ht)
  have hhol : DifferentiableOn ℂ (planePair u v) (planeSet (openRect a b c d)) :=
    differentiableOn_planePair (fun t ht => (hd t ht).1) (fun t ht => (hd t ht).2.1) hcr
  refine ⟨hhol, ?_⟩
  have hΞ := isOpen_planeSet hU
  have hpos : ∀ z ∈ planeSet (openRect a b c d), 0 < z.im := fun z hz => by
    have := hz.2; simp at this; linarith [this.1]
  have h7 := fueterMap_eqOn hP hΞ hpos hhol (k := k)
  rw [preimage_planeSet] at h7
  refine h7.trans (radialAxialMul_congr (fun t ht => ?_) (fun t ht => ?_) _)
  · have hu : ContDiffOn ℝ ∞ (holPlaneRe (planePair u v)) (openRect a b c d) := by
      simpa using contDiffOn_holPlaneRe hΞ hhol
    rw [invCoordDeriv_iterate_inverseFueterRe hN hc.le hU (fun t ht => ht.2.1)
      openRect_slice (fun t ht s hs => hRV (openRect_closed t ht s hs)) hA.continuousOn hu
      (fun t _ => holPlaneRe_planePair u v t) ht]
    field_simp
  · have hv : ContDiffOn ℝ ∞ (holPlaneIm (planePair u v)) (openRect a b c d) := by
      simpa using contDiffOn_holPlaneIm hΞ hhol
    rw [derivInvCoord_iterate_inverseFueterIm hN hc.le hU (fun t ht => ht.2.1)
      openRect_slice (fun t ht s hs => hRV (openRect_closed t ht s hs)) hB.continuousOn hv
      (fun t _ => holPlaneIm_planePair u v t) ht]
    field_simp

/-- **[CPSS14, Theorem 3], p. 7**, existence: the system (10)–(12) has differentiable solutions
`αⱼ`, `βⱼ` on `(a, b)`, so the Fueter primitives (8), (9) exist. -/
theorem exists_inverseFueterCoeff_rect (hab : a < b) (hcd : c < d)
    (hRV : closedRect a b c d ⊆ V) (hA : ContinuousOn A V) (hB : ContinuousOn B V) (N : ℕ) :
    ∃ α β : ℕ → ℝ → ℝ, (∀ j < N, DifferentiableOn ℝ (α j) (Ioo a b)) ∧
      (∀ j < N, DifferentiableOn ℝ (β j) (Ioo a b)) ∧ ∀ x ∈ Ioo a b,
        (∀ j < N, deriv (α j) x - (2 * j + 1) * β j x =
          (-1) ^ (N - j - 1) * inverseFueterConst N * ((N - 1).choose j : ℝ) *
            c ^ (2 * (N - j) - 1) * B ![x, c]) ∧
        (∀ j < N - 1, deriv (β j) x + 2 * (j + 1) * α (j + 1) x =
          (-1) ^ (N - j) * inverseFueterConst N * ((N - 1).choose j : ℝ) *
            c ^ (2 * (N - j - 1)) * A ![x, c]) ∧
        deriv (β (N - 1)) x = -inverseFueterConst N * A ![x, c] := by
  have hcont : ∀ {G : (Fin 2 → ℝ) → ℝ}, ContinuousOn G V →
      ContinuousOn (fun x => G ![x, c]) (Ioo a b) := fun hG =>
    hG.comp (by fun_prop) fun x hx =>
      hRV ⟨by simpa using Ioo_subset_Icc_self hx, by simpa using hcd.le⟩
  exact exists_inverseFueterCoeff isOpen_Ioo ordConnected_Ioo (nonempty_Ioo.2 hab) N
    (fun j => continuousOn_const.mul (hcont hB)) (fun j => continuousOn_const.mul (hcont hA))
    (continuousOn_const.mul (hcont hA))

end Rectangle

/-! ## Theorem 3: every Fueter primitive is of the form (8), (9) -/

section Converse

variable {a b c d : ℝ} {A B : (Fin 2 → ℝ) → ℝ} {V : Set (Fin 2 → ℝ)}

/-- A nonzero homogeneous `Pₖ` does not vanish identically on any sphere `|x| = r`, `r > 0`. -/
private theorem exists_realize_ne_zero (hP : P ∈ homogeneousMonogenicSubmodule (2 * M + 1) k)
    (hP0 : P ≠ 0) {r : ℝ} (hr : 0 < r) :
    ∃ x, euclideanNormSq x = r ^ 2 ∧ cliffordPolynomialRealize (2 * M + 1) P x ≠ 0 := by
  have hsc := cliffordPolynomialRealize_smul_of_mem_homogeneous
    ((mem_homogeneousMonogenicSubmodule _).1 hP).1
  obtain ⟨y, hy⟩ : ∃ y, cliffordPolynomialRealize (2 * M + 1) P y ≠ 0 := by
    by_contra hne
    push Not at hne
    exact hP0 (cliffordPolynomialRealize_injective _ (by funext y; simp [hne y]))
  obtain ⟨z, hz0, hz⟩ : ∃ z : EuclideanPoint (2 * M + 1), z ≠ 0 ∧
      cliffordPolynomialRealize (2 * M + 1) P z ≠ 0 := by
    by_cases hy0 : y = 0
    · subst hy0
      rcases Nat.eq_zero_or_pos k with hk | hk
      · refine ⟨standardBasisVector 0, fun h => ?_, ?_⟩
        · have := congrFun h 0; simp [standardBasisVector] at this
        · have := hsc 0 (standardBasisVector 0)
          rw [zero_smul, hk, pow_zero, one_smul] at this
          rw [← this]; exact hy
      · exfalso
        have := hsc 0 0
        rw [smul_zero, zero_pow hk.ne', zero_smul] at this
        exact hy this
    · exact ⟨y, hy0, hy⟩
  have hn := euclideanNorm_ne_zero hz0
  refine ⟨(r / euclideanNorm z) • z, ?_, ?_⟩
  · rw [euclideanNormSq_smul, ← sq_euclideanNorm]; field_simp
  · rw [hsc]; exact smul_ne_zero (pow_ne_zero _ (div_ne_zero hr.ne' hn)) hz

/-- `(u + ωv) Pₖ = (u' + ωv') Pₖ` on `Ω̃` forces `u = u'`, `v = v'` on `Ξ`, for `Pₖ ≠ 0`. -/
theorem radialAxialMul_cancel (hP : P ∈ homogeneousMonogenicSubmodule (2 * M + 1) k)
    (hP0 : P ≠ 0) {Ξ : Set (Fin 2 → ℝ)} (hpos : ∀ t ∈ Ξ, 0 < t 1)
    {u v u' v' : (Fin 2 → ℝ) → ℝ}
    (h : EqOn (radialAxialMul (2 * M + 1) u v (cliffordPolynomialRealize (2 * M + 1) P))
      (radialAxialMul (2 * M + 1) u' v' (cliffordPolynomialRealize (2 * M + 1) P))
      (radialAxialDomain (2 * M + 1) Ξ)) {t : Fin 2 → ℝ} (ht : t ∈ Ξ) :
    u t = u' t ∧ v t = v' t := by
  have ht1 := hpos t ht
  obtain ⟨x, hx, hQ⟩ := exists_realize_ne_zero hP hP0 ht1
  have hsq : Real.sqrt (euclideanNormSq x) = t 1 := by rw [hx, Real.sqrt_sq ht1.le]
  have hpt : radialPlanePoint (t 0) (t 1) = t := vec_zero_one t
  have hmem : ((t 0, x) : ℝ × EuclideanPoint (2 * M + 1)) ∈ radialAxialDomain (2 * M + 1) Ξ := by
    simp only [radialAxialDomain, mem_ofPred_eq, hsq, hpt]; exact ht
  have e := h hmem
  simp only [radialAxialMul, hsq, hpt] at e
  set Q := cliffordPolynomialRealize (2 * M + 1) P x
  set ι := CliffordAlgebra.ι (euclideanQuadraticForm (2 * M + 1)) x
  set a := u t - u' t
  set b := (v t - v' t) * (t 1)⁻¹
  have key : (a • (1 : EuclideanCliffordAlgebra (2 * M + 1)) + b • ι) * Q = 0 := by
    have : (a • (1 : EuclideanCliffordAlgebra (2 * M + 1)) + b • ι) =
        (u t • 1 + v t • ((t 1)⁻¹ • ι)) - (u' t • 1 + v' t • ((t 1)⁻¹ • ι)) := by
      simp only [a, b, smul_smul]; module
    rw [this, sub_mul, e, sub_self]
  have hexp : (a • (1 : EuclideanCliffordAlgebra (2 * M + 1)) - b • ι) *
      ((a • (1 : EuclideanCliffordAlgebra (2 * M + 1)) + b • ι) * Q) =
        (a ^ 2 + b ^ 2 * euclideanNormSq x) • Q := by
    rw [← mul_assoc, show (a ^ 2 + b ^ 2 * euclideanNormSq x) • Q =
      ((a ^ 2 + b ^ 2 * euclideanNormSq x) • (1 : EuclideanCliffordAlgebra (2 * M + 1))) * Q by
        rw [smul_mul_assoc, one_mul]]
    congr 1
    simp only [sub_mul, mul_add, smul_mul_smul, one_mul, mul_one, ι, ι_mul_ι_self, smul_smul]
    module
  rw [key, mul_zero] at hexp
  have hs : a ^ 2 + b ^ 2 * euclideanNormSq x = 0 :=
    (smul_eq_zero.1 hexp.symm).resolve_right hQ
  rw [hx] at hs
  have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg (b * t 1)]
  have hb : b = 0 := by
    have : (b * t 1) ^ 2 = 0 := by nlinarith [sq_nonneg a, sq_nonneg (b * t 1)]
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
    exact (mul_eq_zero.1 this).resolve_right ht1.ne'
  refine ⟨sub_eq_zero.1 ha, ?_⟩
  have := (mul_eq_zero.1 hb).resolve_right (inv_ne_zero ht1.ne')
  exact sub_eq_zero.1 this

/-- The coefficients of `∑_{j<N} Cⱼ(x) r^{2j+e}` are as differentiable in `x` as the values at
`N` radii (a Vandermonde system in `r²`). -/
private theorem differentiableAt_coeff {N e : ℕ} {c d : ℝ} (hc : 0 ≤ c) (hcd : c < d)
    {C : ℕ → ℝ → ℝ} {F : ℝ → ℝ → ℝ} {x₀ : ℝ} {X : Set ℝ} (hX : X ∈ 𝓝 x₀)
    (hF : ∀ x ∈ X, ∀ r ∈ Ioo c d, F x r = ∑ j ∈ Finset.range N, C j x * r ^ (2 * j + e))
    (hd : ∀ r ∈ Ioo c d, DifferentiableAt ℝ (fun x => F x r) x₀) :
    ∀ j < N, DifferentiableAt ℝ (C j) x₀ := by
  set rr : Fin N → ℝ := fun i => c + ((i : ℕ) + 1) * (d - c) / (N + 1)
  have hrr : ∀ i, rr i ∈ Ioo c d := fun i => by
    have hi := i.2
    have hN : (0 : ℝ) < N + 1 := by positivity
    constructor
    · have : 0 < ((i : ℕ) + 1) * (d - c) / (N + 1) := by
        apply div_pos _ hN; exact mul_pos (by positivity) (by linarith)
      simp only [rr]; linarith
    · have : ((i : ℕ) + 1) * (d - c) / (N + 1) < d - c := by
        rw [div_lt_iff₀ hN]
        have : ((i : ℕ) : ℝ) + 1 < N + 1 := by exact_mod_cast Nat.succ_lt_succ hi
        nlinarith
      simp only [rr]; linarith
  have hinj : Function.Injective fun i => rr i ^ 2 := by
    intro i j hij
    have h1 := (hrr i).1
    have h2 := (hrr j).1
    have : rr i = rr j := by
      have := (sq_eq_sq₀ (by linarith) (by linarith)).1 hij; exact this
    simp only [rr, add_right_inj] at this
    have hN : (N : ℝ) + 1 ≠ 0 := by positivity
    have hdc : d - c ≠ 0 := by linarith
    rw [div_left_inj₀ hN] at this
    have h' : ((i : ℕ) : ℝ) + 1 = (j : ℕ) + 1 := mul_right_cancel₀ hdc this
    exact Fin.ext (by exact_mod_cast add_right_cancel h')
  set V := Matrix.vandermonde fun i => rr i ^ 2
  have hV : IsUnit V.det := isUnit_iff_ne_zero.2 (Matrix.det_vandermonde_ne_zero_iff.2 hinj)
  have hsol : ∀ x ∈ X, (fun j : Fin N => C j x) =
      V⁻¹.mulVec fun i => F x (rr i) / rr i ^ e := fun x hx => by
    have hmv : V.mulVec (fun j : Fin N => C j x) = fun i => F x (rr i) / rr i ^ e := by
      funext i
      have hr0 : rr i ^ e ≠ 0 := pow_ne_zero _ (by linarith [(hrr i).1])
      rw [hF x hx _ (hrr i), Finset.sum_div, Matrix.mulVec, dotProduct,
        ← Fin.sum_univ_eq_sum_range (fun j => C j x * rr i ^ (2 * j + e) / rr i ^ e)]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [V, Matrix.vandermonde_apply]
      rw [pow_add, ← pow_mul]
      field_simp
    rw [← hmv, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hV, Matrix.one_mulVec]
  intro j hj
  have hev : C j =ᶠ[𝓝 x₀] fun x => ∑ i, V⁻¹ ⟨j, hj⟩ i * (F x (rr i) / rr i ^ e) :=
    Filter.eventually_of_mem hX fun x hx => by
      have := congrFun (hsol x hx) ⟨j, hj⟩
      simpa [Matrix.mulVec, dotProduct] using this
  refine (DifferentiableAt.congr_of_eventuallyEq ?_ hev)
  exact DifferentiableAt.fun_sum fun i _ => ((hd _ (hrr i)).div_const _).const_mul _

/-- **[CPSS14, Theorem 3], p. 7**, the Fueter primitives are given by (8), (9): for `Pₖ ≠ 0`
and `A`, `B` as in `fueterMap_inverseFueter`, every `h = u + iv` holomorphic on
`(a, b) × i(c, d)` with `Ft[h, Pₖ] = (A + ωB) Pₖ` on `Ω` is `u = K_N I₁ + ∑ⱼ αⱼ r^{2j}`,
`v = K_N I₂ + ∑ⱼ βⱼ r^{2j+1}` there, for `αⱼ`, `βⱼ` differentiable on `(a, b)` solving (10)–(12). -/
theorem exists_inverseFueterCoeff_of_fueterMap_eq
    (hP : P ∈ homogeneousMonogenicSubmodule (2 * M + 1) k) (hP0 : P ≠ 0)
    (hN : 1 ≤ k + M) (hc : 0 < c) (hcd : c < d) (hV : IsOpen V)
    (hRV : closedRect a b c d ⊆ V) (hA : ContDiffOn ℝ 1 A V) (hB : ContDiffOn ℝ 1 B V)
    (v₁ : ∀ t ∈ closedRect a b c d,
      coordDeriv 0 A t - coordDeriv 1 B t = (2 * k + (2 * M + 1) - 1 : ℝ) / t 1 * B t)
    (v₂ : ∀ t ∈ closedRect a b c d, coordDeriv 0 B t + coordDeriv 1 A t = 0)
    {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h (planeSet (openRect a b c d)))
    (hFt : EqOn (fueterMap (2 * M + 1) k h P)
      (radialAxialMul (2 * M + 1) A B (cliffordPolynomialRealize (2 * M + 1) P))
      (radialAxialDomain (2 * M + 1) (openRect a b c d))) :
    ∃ α β : ℕ → ℝ → ℝ, (∀ j < k + M, DifferentiableOn ℝ (α j) (Ioo a b)) ∧
      (∀ j < k + M, DifferentiableOn ℝ (β j) (Ioo a b)) ∧
      (∀ x ∈ Ioo a b, ∀ j < k + M, deriv (α j) x - (2 * j + 1) * β j x =
        (-1) ^ (k + M - j - 1) * inverseFueterConst (k + M) * ((k + M - 1).choose j : ℝ) *
          c ^ (2 * (k + M - j) - 1) * B ![x, c]) ∧
      (∀ x ∈ Ioo a b, ∀ j < k + M - 1, deriv (β j) x + 2 * (j + 1) * α (j + 1) x =
        (-1) ^ (k + M - j) * inverseFueterConst (k + M) * ((k + M - 1).choose j : ℝ) *
          c ^ (2 * (k + M - j - 1)) * A ![x, c]) ∧
      (∀ x ∈ Ioo a b, deriv (β (k + M - 1)) x = -inverseFueterConst (k + M) * A ![x, c]) ∧
      EqOn (holPlaneRe h) (inverseFueterRe (k + M) c A α) (openRect a b c d) ∧
      EqOn (holPlaneIm h) (inverseFueterIm (k + M) c B β) (openRect a b c d) := by
  set N := k + M with hNdef
  have v₁' : ∀ t ∈ closedRect a b c d,
      coordDeriv 0 A t - coordDeriv 1 B t = (2 * (N : ℕ) : ℝ) / t 1 * B t := fun t ht => by
    rw [v₁ t ht, hNdef]; push_cast; ring
  obtain ⟨hUV, h₁, h₂⟩ := rect_vekua hc hRV v₁' v₂
  have hU := isOpen_openRect a b c d
  have hΞ := isOpen_planeSet hU
  have hpos : ∀ z ∈ planeSet (openRect a b c d), 0 < z.im := fun z hz => by
    have := hz.2; simp at this; linarith [this.1]
  have hpos' : ∀ t ∈ openRect a b c d, 0 < t 1 := fun t ht => hc.trans ht.2.1
  have h0 : ∀ t ∈ openRect a b c d, t 1 ≠ 0 := fun t ht => (hpos' t ht).ne'
  have h7 := fueterMap_eqOn hP hΞ hpos hh (k := k)
  rw [preimage_planeSet] at h7
  have hcanc := fun {t} (ht : t ∈ openRect a b c d) =>
    radialAxialMul_cancel hP hP0 hpos' (h7.symm.trans hFt) ht
  set u := holPlaneRe h
  set v := holPlaneIm h
  have hu : ContDiffOn ℝ ∞ u (openRect a b c d) := by simpa using contDiffOn_holPlaneRe hΞ hh
  have hv : ContDiffOn ℝ ∞ v (openRect a b c d) := by simpa using contDiffOn_holPlaneIm hΞ hh
  have hdf : ((2 * N)‼ : ℝ) ≠ 0 := by positivity
  have hJ : ∀ x ∈ Ioo a b, ∀ y ∈ Ioo c d, ![x, y] ∈ openRect a b c d := fun x hx y hy =>
    ⟨by simpa using hx, by simpa using hy⟩
  have hline : ∀ {w : (Fin 2 → ℝ) → ℝ}, ContDiffOn ℝ ∞ w (openRect a b c d) →
      ∀ x ∈ Ioo a b, DifferentiableOn ℝ (fun y => w ![x, y]) (Ioo c d) := fun hw x hx y hy =>
    (((hw.contDiffAt (hU.mem_nhds (hJ x hx y hy))).differentiableAt (by simp)).comp y
      (differentiableAt_pi.2 fun i => by fin_cases i <;> simp)).differentiableWithinAt
  have hfc : ∀ {G : (Fin 2 → ℝ) → ℝ}, ContinuousOn G V → ∀ x ∈ Ioo a b,
      ContinuousOn (fun s => G ![x, s] / ((2 * N)‼ : ℝ)) (Icc c d) := fun hG x hx =>
    (hG.comp (by fun_prop) fun s hs =>
      hRV ⟨by simpa using Ioo_subset_Icc_self hx, by simpa using hs⟩).div_const _
  have h0' : (0 : ℝ) ∉ Ioo c d := fun h => (not_lt.2 hc.le) h.1
  -- the slices of `u`
  have hcoefU : ∀ x ∈ Ioo a b, ∃ C : ℕ → ℝ, ∀ y ∈ Ioo c d, u ![x, y] =
      inverseFueterConst N * vekuaIntegralA N c A ![x, y] +
        ∑ j ∈ Finset.range N, C j * y ^ (2 * j) := by
    intro x hx
    have hsl := fun i => invCoordDeriv_iterate_eq hU h0 hu isOpen_Ioo (hJ x hx)
      (g := fun y => u ![x, y]) (fun _ _ => rfl) i
    have hRi : ∀ i, ContDiffOn ℝ ∞ ((invCoordDeriv 1)^[i] u) (openRect a b c d) := fun i => by
      simpa using (contDiffOn_invCoordDeriv_iterate_planarLaplacian_iterate hU h0 hu i 0).1
    obtain ⟨C, hC⟩ := (invDeriv_iterate_solution_iff hcd (hfc hA.continuousOn x hx) h0' N).1
      ⟨fun i _ => (hline (hRi i) x hx).congr fun y hy => (hsl i y hy).symm, fun y hy => by
        rw [← hsl N y hy]
        have := (hcanc (hJ x hx y hy)).1
        field_simp; linarith⟩
    refine ⟨C, fun y hy => ?_⟩
    rw [show u ![x, y] = _ from hC hy]
    beta_reduce
    rw [repeatedPhi_eq ordConnected_Icc ⟨le_rfl, hcd.le⟩ (hfc hA.continuousOn x hx) hN
      (Ioo_subset_Icc_self hy)]
    congr 1
    simp only [vekuaIntegralA, inverseFueterConst, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ => ?_
    rw [doubleFactorial_two_mul_eq hN]
    field_simp
  -- the slices of `v`
  have hcoefV : ∀ x ∈ Ioo a b, ∃ C : ℕ → ℝ, ∀ y ∈ Ioo c d, v ![x, y] =
      inverseFueterConst N * vekuaIntegralB N c B ![x, y] +
        ∑ j ∈ Finset.range N, C j * y ^ (2 * j + 1) := by
    intro x hx
    have hsl := fun i => derivInvCoord_iterate_eq hU h0 hv isOpen_Ioo (hJ x hx)
      (g := fun y => v ![x, y]) (fun _ _ => rfl) i
    have hRi : ∀ i, ContDiffOn ℝ ∞ ((derivInvCoord 1)^[i] v) (openRect a b c d) := fun i => by
      simpa using (contDiffOn_invCoordDeriv_iterate_planarLaplacian_iterate hU h0 hv i 0).2
    obtain ⟨C, hC⟩ := (derivInv_iterate_solution_iff hcd (hfc hB.continuousOn x hx) h0' N).1
      ⟨fun i _ => ((hline (hRi i) x hx).div differentiableOn_id fun y hy =>
          (hc.trans hy.1).ne').congr fun y hy => by
          simp only [Pi.div_apply, id]; rw [hsl i y hy],
        fun y hy => by
        rw [← hsl N y hy]
        have := (hcanc (hJ x hx y hy)).2
        field_simp; linarith⟩
    refine ⟨C, fun y hy => ?_⟩
    rw [show v ![x, y] = _ from hC hy]
    beta_reduce
    rw [repeatedPsi_eq ordConnected_Icc ⟨le_rfl, hcd.le⟩ (hfc hB.continuousOn x hx) hN
      (Ioo_subset_Icc_self hy)]
    congr 1
    simp only [vekuaIntegralB, inverseFueterConst, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [← mul_assoc, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ => ?_
    rw [doubleFactorial_two_mul_eq hN]
    field_simp
  classical
  set α : ℕ → ℝ → ℝ := fun j x => if hx : x ∈ Ioo a b then (hcoefU x hx).choose j else 0
  set β : ℕ → ℝ → ℝ := fun j x => if hx : x ∈ Ioo a b then (hcoefV x hx).choose j else 0
  have hpt : ∀ t ∈ openRect a b c d, ![t 0, t 1] = t := fun t _ => vec_zero_one t
  have eu : EqOn u (inverseFueterRe N c A α) (openRect a b c d) := fun t ht => by
    have := (hcoefU (t 0) ht.1).choose_spec (t 1) ht.2
    rw [vec_zero_one] at this
    rw [this, inverseFueterRe]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [α, dite_eq_left_of_eq_true (eq_true ht.1)]
  have ev : EqOn v (inverseFueterIm N c B β) (openRect a b c d) := fun t ht => by
    have := (hcoefV (t 0) ht.1).choose_spec (t 1) ht.2
    rw [vec_zero_one] at this
    rw [this, inverseFueterIm]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [β, dite_eq_left_of_eq_true (eq_true ht.1)]
  -- differentiability of the coefficients
  obtain ⟨hIA, -, -⟩ := contDiffOn_vekuaIntegralA (N := N) hV hA hU hUV
  obtain ⟨hIB', -, -⟩ := contDiffOn_vekuaIntegralB' (N := N) hV hB hU hUV
  have hlin : ∀ {w : (Fin 2 → ℝ) → ℝ}, ContDiffOn ℝ 1 w (openRect a b c d) → ∀ x ∈ Ioo a b,
      ∀ y ∈ Ioo c d, DifferentiableAt ℝ (fun x' => w ![x', y]) x := fun hw x hx y hy =>
    ((hw.contDiffAt (hU.mem_nhds (hJ x hx y hy))).differentiableAt one_ne_zero).comp x
      (differentiableAt_pi.2 fun i => by fin_cases i <;> simp)
  have hα : ∀ j < N, DifferentiableOn ℝ (α j) (Ioo a b) := fun j hj x hx =>
    (differentiableAt_coeff (e := 0) hc.le hcd (isOpen_Ioo.mem_nhds hx)
      (F := fun x r => u ![x, r] - inverseFueterConst N * vekuaIntegralA N c A ![x, r])
      (fun x' hx' r hr => by
        rw [eu (hJ x' hx' r hr), inverseFueterRe]
        simp [add_zero])
      (fun r hr => (hlin (hu.of_le (by simp)) x hx r hr).sub
        ((hlin hIA x hx r hr).const_mul _)) j hj).differentiableWithinAt
  have hβ : ∀ j < N, DifferentiableOn ℝ (β j) (Ioo a b) := fun j hj x hx =>
    (differentiableAt_coeff (e := 1) hc.le hcd (isOpen_Ioo.mem_nhds hx)
      (F := fun x r => v ![x, r] - inverseFueterConst N * (r * vekuaIntegralB' N c B ![x, r]))
      (fun x' hx' r hr => by
        rw [ev (hJ x' hx' r hr), inverseFueterIm, vekuaIntegralB_eq]
        simp)
      (fun r hr => (hlin (hv.of_le (by simp)) x hx r hr).sub
        (((hlin hIB' x hx r hr).const_mul r).const_mul _)) j hj).differentiableWithinAt
  -- the Cauchy–Riemann equations give (10)–(12)
  have hα' : ∀ j < N, ∀ t ∈ openRect a b c d, DifferentiableAt ℝ (α j) (t 0) :=
    fun j hj t ht => (hα j hj).differentiableAt (isOpen_Ioo.mem_nhds ht.1)
  have hβ' : ∀ j < N, ∀ t ∈ openRect a b c d, DifferentiableAt ℝ (β j) (t 0) :=
    fun j hj t ht => (hβ j hj).differentiableAt (isOpen_Ioo.mem_nhds ht.1)
  have hsys := (inverseFueter_cauchyRiemann_iff hN hV hA hB hU hUV h₁ h₂ hα' hβ').1
    fun t ht => by
      have hcr := holPlane_cauchyRiemann hΞ hh
        (show planeToC t ∈ planeSet _ by rw [← mem_preimage, preimage_planeSet]; exact ht)
      rw [← coordDeriv_congr hU 0 eu ht, ← coordDeriv_congr hU 1 eu ht,
        ← coordDeriv_congr hU 0 ev ht, ← coordDeriv_congr hU 1 ev ht]
      exact ⟨hcr.1, by linarith [hcr.2]⟩
  have hmid : ∀ x ∈ Ioo a b, ![x, (c + d) / 2] ∈ openRect a b c d := fun x hx =>
    hJ x hx _ ⟨by linarith, by linarith⟩
  refine ⟨α, β, hα, hβ, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, eu, ev⟩
  · simpa using (hsys _ (hmid x hx)).1
  · simpa using (hsys _ (hmid x hx)).2.1
  · simpa using (hsys _ (hmid x hx)).2.2

end Converse

end CliffordAnalysis
