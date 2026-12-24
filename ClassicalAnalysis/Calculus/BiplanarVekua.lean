/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Calculus.PlanarVekua
public import ClassicalAnalysis.SeveralComplex.PolydiscRunge

/-!
# Functions of two planar variables and the Vekua systems of [PS11]

[PS11] works with real functions of `(x₀, r, y₀, ρ)`, points `t` of `ℝ⁴` read as two planar
variables `z₁ = (t₀, t₁)` and `z₂ = (t₂, t₃)`, on an open set `Ξ` off `t₁ = 0` and `t₃ = 0`, with
`D_r(n) = (t₁⁻¹∂ₜ₁)ⁿ`, `D^r(n)` and `D_ρ(n) = (t₃⁻¹∂ₜ₃)ⁿ`, `D^ρ(n)` of
`Calculus/InverseCoordinateDerivative.lean`.

* **The data of [PS11, Theorem 2]** (`BiCauchyRiemannOn`): `u₁ + iv₁`, `u₂ + iv₂` holomorphic in
  `z₁`, `u₁ + iu₂`, `v₁ + iv₂` holomorphic in `z₂`. The coefficients
  `A = D_r(K)D_ρ(L){u₁}`, `B = D^r(K)D_ρ(L){v₁}`, `C = D_r(K)D^ρ(L){u₂}`, `D = D^r(K)D^ρ(L){v₂}`
  of the proof solve the eight Vekua-type equations of [PS11, Lemma 3] with `2K`, `2L` in place
  of `2k + m − 1`, `2l + m − 1` (`BiCauchyRiemannOn.vekua`): operators in `z₁` commute with
  operators in `z₂`, through the Cauchy–Riemann pairs of
  `Calculus/InverseCoordinateDerivative.lean`; `u₁, …, v₂` are harmonic in `z₂`, and the
  coefficients of `Δ_y^L F` in `z₁` (`BiCauchyRiemannOn.harmonic_snd`,
  `BiCauchyRiemannOn.harmonic_fst`).
* **Holomorphic functions of two variables** [PS11, §3, Remark]: for `f = u + iv` holomorphic in
  `U ⊆ ℂ²`, `(u, v, v, −u)` satisfy the systems (`biCauchyRiemannOn_of_differentiableOn`).
* **Slices.** `t ↦ (t₀, t₁, a, b)` and `t ↦ (a, b, t₀, t₁)` (`biplaneFst`, `biplaneSnd`) carry the
  derivatives, `D(n)`, `D̄(n)` and the Laplacian of `z₁`, resp. `z₂`, to those of the plane
  (`coordDeriv_comp_biplaneFst`, `iterate_comp_biplaneFst`, `planarLaplacian_comp_biplaneFst`
  and their `biplaneSnd` twins).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace ClassicalAnalysis

/-! ## The data of [PS11, Theorem 2] -/

/-- **The Cauchy–Riemann systems of [PS11, §3]** on `Ξ ⊆ ℝ⁴ = {(x₁, y₁, x₂, y₂)}`:
`u₁ + iv₁` and `u₂ + iv₂` are holomorphic in `z₁ = x₁ + iy₁`, `u₁ + iu₂` and `v₁ + iv₂` in
`z₂ = x₂ + iy₂`. -/
structure BiCauchyRiemannOn (Ξ : Set (Fin 4 → ℝ)) (u₁ v₁ u₂ v₂ : (Fin 4 → ℝ) → ℝ) : Prop where
  fst₁ : ∀ t ∈ Ξ, coordDeriv 0 u₁ t = coordDeriv 1 v₁ t
  fst₂ : ∀ t ∈ Ξ, coordDeriv 1 u₁ t = -coordDeriv 0 v₁ t
  fst₃ : ∀ t ∈ Ξ, coordDeriv 0 u₂ t = coordDeriv 1 v₂ t
  fst₄ : ∀ t ∈ Ξ, coordDeriv 1 u₂ t = -coordDeriv 0 v₂ t
  snd₁ : ∀ t ∈ Ξ, coordDeriv 2 u₁ t = coordDeriv 3 u₂ t
  snd₂ : ∀ t ∈ Ξ, coordDeriv 3 u₁ t = -coordDeriv 2 u₂ t
  snd₃ : ∀ t ∈ Ξ, coordDeriv 2 v₁ t = coordDeriv 3 v₂ t
  snd₄ : ∀ t ∈ Ξ, coordDeriv 3 v₁ t = -coordDeriv 2 v₂ t

namespace BiCauchyRiemannOn

variable {Ξ : Set (Fin 4 → ℝ)} (hΞ : IsOpen Ξ) (h₁ : ∀ t ∈ Ξ, t 1 ≠ 0) (h₃ : ∀ t ∈ Ξ, t 3 ≠ 0)
  {u₁ v₁ u₂ v₂ : (Fin 4 → ℝ) → ℝ} (hu₁ : ContDiffOn ℝ ∞ u₁ Ξ) (hv₁ : ContDiffOn ℝ ∞ v₁ Ξ)
  (hu₂ : ContDiffOn ℝ ∞ u₂ Ξ) (hv₂ : ContDiffOn ℝ ∞ v₂ Ξ)
  (h : BiCauchyRiemannOn Ξ u₁ v₁ u₂ v₂)

local notation "∂[" k "]" => smoothOnZeroPartial Ξ hΞ k

include hΞ hu₁ hv₁ hu₂ hv₂ h

/-- `u₁`, `v₁`, `u₂`, `v₂` are harmonic in `z₂`. -/
theorem harmonic_snd :
    (∀ t ∈ Ξ, coordDeriv 2 (coordDeriv 2 u₁) t + coordDeriv 3 (coordDeriv 3 u₁) t = 0) ∧
    (∀ t ∈ Ξ, coordDeriv 2 (coordDeriv 2 v₁) t + coordDeriv 3 (coordDeriv 3 v₁) t = 0) ∧
    (∀ t ∈ Ξ, coordDeriv 2 (coordDeriv 2 u₂) t + coordDeriv 3 (coordDeriv 3 u₂) t = 0) ∧
    (∀ t ∈ Ξ, coordDeriv 2 (coordDeriv 2 v₂) t + coordDeriv 3 (coordDeriv 3 v₂) t = 0) :=
  ⟨(harmonic_of_cauchyRiemann hΞ hu₁ hu₂ h.snd₁ h.snd₂).1,
    (harmonic_of_cauchyRiemann hΞ hv₁ hv₂ h.snd₃ h.snd₄).1,
    (harmonic_of_cauchyRiemann hΞ hu₁ hu₂ h.snd₁ h.snd₂).2,
    (harmonic_of_cauchyRiemann hΞ hv₁ hv₂ h.snd₃ h.snd₄).2⟩

include h₃ in
/-- The coefficients `c D_ρ(L){u₁}`, `c D_ρ(L){v₁}`, `c D^ρ(L){u₂}`, `c D^ρ(L){v₂}` of
`Δ_y^L F` are harmonic in `z₁`. -/
theorem harmonic_fst (c : ℝ) (L : ℕ) :
    (∀ t ∈ Ξ, coordDeriv 0 (coordDeriv 0 (c • (invCoordDeriv 3)^[L] u₁)) t +
      coordDeriv 1 (coordDeriv 1 (c • (invCoordDeriv 3)^[L] u₁)) t = 0) ∧
    (∀ t ∈ Ξ, coordDeriv 0 (coordDeriv 0 (c • (invCoordDeriv 3)^[L] v₁)) t +
      coordDeriv 1 (coordDeriv 1 (c • (invCoordDeriv 3)^[L] v₁)) t = 0) ∧
    (∀ t ∈ Ξ, coordDeriv 0 (coordDeriv 0 (c • (derivInvCoord 3)^[L] u₂)) t +
      coordDeriv 1 (coordDeriv 1 (c • (derivInvCoord 3)^[L] u₂)) t = 0) ∧
    (∀ t ∈ Ξ, coordDeriv 0 (coordDeriv 0 (c • (derivInvCoord 3)^[L] v₂)) t +
      coordDeriv 1 (coordDeriv 1 (c • (derivInvCoord 3)^[L] v₂)) t = 0) := by
  obtain ⟨a0, a1⟩ := commute_smoothOnZeroPartial_pow hΞ (k := 0) (by decide) h₃ L
  obtain ⟨b0, b1⟩ := commute_smoothOnZeroPartial_pow hΞ (k := 1) (by decide) h₃ L
  have hE : Commute (∂[0] * ∂[0] + ∂[1] * ∂[1]) (c • (invCoordMul Ξ h₃ * ∂[3]) ^ L) :=
    (((a0.mul_left a0).add_left (b0.mul_left b0))).smul_right c
  have hE' : Commute (∂[0] * ∂[0] + ∂[1] * ∂[1]) (c • (∂[3] * invCoordMul Ξ h₃) ^ L) :=
    (((a1.mul_left a1).add_left (b1.mul_left b1))).smul_right c
  have rD := ((realizesOn_invCoordDeriv hΞ h₃).iterate L).smul c
  have rD' := ((realizesOn_derivInvCoord hΞ h₃).iterate L).smul c
  obtain ⟨hu₁', hv₁'⟩ := harmonic_of_cauchyRiemann hΞ hu₁ hv₁ h.fst₁ h.fst₂
  obtain ⟨hu₂', hv₂'⟩ := harmonic_of_cauchyRiemann hΞ hu₂ hv₂ h.fst₃ h.fst₄
  exact ⟨harmonic_of_realizesOn hΞ hu₁ rD hE hu₁', harmonic_of_realizesOn hΞ hv₁ rD hE hv₁',
    harmonic_of_realizesOn hΞ hu₂ rD' hE' hu₂', harmonic_of_realizesOn hΞ hv₂ rD' hE' hv₂'⟩

include h₁ h₃ in
/-- **The Vekua-type systems of the proof of [PS11, Theorem 2]**: for
`A = D_r(K)D_ρ(L){u₁}`, `B = D^r(K)D_ρ(L){v₁}`, `C = D_r(K)D^ρ(L){u₂}`,
`D = D^r(K)D^ρ(L){v₂}`, on `Ξ`:
`∂ₓ₀A − ∂ᵣB = (2K/r) B`, `∂ₓ₀B + ∂ᵣA = 0`, `∂ₓ₀C − ∂ᵣD = (2K/r) D`, `∂ₓ₀D + ∂ᵣC = 0`,
`∂_{y₀}A − ∂_ρC = (2L/ρ) C`, `∂_{y₀}C + ∂_ρA = 0`, `∂_{y₀}B − ∂_ρD = (2L/ρ) D`,
`∂_{y₀}D + ∂_ρB = 0`. -/
theorem vekua (K L : ℕ) :
    let A := (invCoordDeriv 1)^[K] ((invCoordDeriv 3)^[L] u₁)
    let B := (derivInvCoord 1)^[K] ((invCoordDeriv 3)^[L] v₁)
    let C := (invCoordDeriv 1)^[K] ((derivInvCoord 3)^[L] u₂)
    let D := (derivInvCoord 1)^[K] ((derivInvCoord 3)^[L] v₂)
    (∀ t ∈ Ξ, coordDeriv 0 A t - coordDeriv 1 B t = 2 * K / t 1 * B t) ∧
    (∀ t ∈ Ξ, coordDeriv 0 B t + coordDeriv 1 A t = 0) ∧
    (∀ t ∈ Ξ, coordDeriv 0 C t - coordDeriv 1 D t = 2 * K / t 1 * D t) ∧
    (∀ t ∈ Ξ, coordDeriv 0 D t + coordDeriv 1 C t = 0) ∧
    (∀ t ∈ Ξ, coordDeriv 2 A t - coordDeriv 3 C t = 2 * L / t 3 * C t) ∧
    (∀ t ∈ Ξ, coordDeriv 2 C t + coordDeriv 3 A t = 0) ∧
    (∀ t ∈ Ξ, coordDeriv 2 B t - coordDeriv 3 D t = 2 * L / t 3 * D t) ∧
    (∀ t ∈ Ξ, coordDeriv 2 D t + coordDeriv 3 B t = 0) := by
  intro A B C D
  -- the realizations
  have r1 := (realizesOn_invCoordDeriv hΞ h₁).iterate K
  have r1' := (realizesOn_derivInvCoord hΞ h₁).iterate K
  have r3 := (realizesOn_invCoordDeriv hΞ h₃).iterate L
  have r3' := (realizesOn_derivInvCoord hΞ h₃).iterate L
  have sm := fun {op : ((Fin 4 → ℝ) → ℝ) → ((Fin 4 → ℝ) → ℝ)}
      {T : Module.End ℝ (smoothOnZero Ξ)} (r : RealizesOn Ξ op T) {w : (Fin 4 → ℝ) → ℝ}
      (hw : ContDiffOn ℝ ∞ w Ξ) => contDiffOn_of_eqOn (r (eqOn_smoothOnZeroOf w hw))
  -- the commutations
  obtain ⟨c03, c03'⟩ := commute_smoothOnZeroPartial_pow hΞ (k := 0) (by decide) h₃ L
  obtain ⟨c13, c13'⟩ := commute_smoothOnZeroPartial_pow hΞ (k := 1) (by decide) h₃ L
  obtain ⟨c21, c21'⟩ := commute_smoothOnZeroPartial_pow hΞ (k := 2) (by decide) h₁ K
  obtain ⟨c31, c31'⟩ := commute_smoothOnZeroPartial_pow hΞ (k := 3) (by decide) h₁ K
  obtain ⟨m13, m13'⟩ := commute_invCoordMul_pow hΞ (by decide) h₁ h₃ L
  have k11 : Commute ((invCoordMul Ξ h₁ * ∂[1]) ^ K) ((invCoordMul Ξ h₃ * ∂[3]) ^ L) :=
    (m13.mul_left c13).pow_left K
  have k11' : Commute ((invCoordMul Ξ h₁ * ∂[1]) ^ K) ((∂[3] * invCoordMul Ξ h₃) ^ L) :=
    (m13'.mul_left c13').pow_left K
  have k12 : Commute ((∂[1] * invCoordMul Ξ h₁) ^ K) ((invCoordMul Ξ h₃ * ∂[3]) ^ L) :=
    (c13.mul_left m13).pow_left K
  have k12' : Commute ((∂[1] * invCoordMul Ξ h₁) ^ K) ((∂[3] * invCoordMul Ξ h₃) ^ L) :=
    (c13'.mul_left m13').pow_left K
  -- the `x`-systems
  obtain ⟨xa, xb⟩ := cauchyRiemann_of_realizesOn hΞ hu₁ hv₁ r3 c03 c13 h.fst₁ h.fst₂
  obtain ⟨xc, xd⟩ := cauchyRiemann_of_realizesOn hΞ hu₂ hv₂ r3' c03' c13' h.fst₃ h.fst₄
  obtain ⟨X₁, X₂⟩ := vekua_of_cauchyRiemann_coord hΞ (sm r3 hu₁) (sm r3 hv₁) (by decide) h₁ xa xb K
  obtain ⟨X₃, X₄⟩ := vekua_of_cauchyRiemann_coord hΞ (sm r3' hu₂) (sm r3' hv₂) (by decide) h₁ xc
    xd K
  -- the `y`-systems, after commuting the operators in `z₁` past those in `z₂`
  obtain ⟨ya, yb⟩ := cauchyRiemann_of_realizesOn hΞ hu₁ hu₂ r1 c21 c31 h.snd₁ h.snd₂
  obtain ⟨yc, yd⟩ := cauchyRiemann_of_realizesOn hΞ hv₁ hv₂ r1' c21' c31' h.snd₃ h.snd₄
  obtain ⟨Y₁, Y₂⟩ := vekua_of_cauchyRiemann_coord hΞ (sm r1 hu₁) (sm r1 hu₂) (by decide) h₃ ya yb L
  obtain ⟨Y₃, Y₄⟩ := vekua_of_cauchyRiemann_coord hΞ (sm r1' hv₁) (sm r1' hv₂) (by decide) h₃ yc
    yd L
  have eA := r1.eqOn_comm r3 k11 hu₁
  have eB := r1'.eqOn_comm r3 k12 hv₁
  have eC := r1.eqOn_comm r3' k11' hu₂
  have eD := r1'.eqOn_comm r3' k12' hv₂
  have d := fun (k : Fin 4) {f g : (Fin 4 → ℝ) → ℝ} (e : EqOn f g Ξ) {t} (ht : t ∈ Ξ) =>
    coordDeriv_congr hΞ k e ht
  refine ⟨X₁, X₂, X₃, X₄, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · rw [d 2 eA ht, d 3 eC ht, show C t = _ from eC ht]; exact Y₁ t ht
  · rw [d 2 eC ht, d 3 eA ht]; exact Y₂ t ht
  · rw [d 2 eB ht, d 3 eD ht, show D t = _ from eD ht]; exact Y₃ t ht
  · rw [d 2 eD ht, d 3 eB ht]; exact Y₄ t ht

end BiCauchyRiemannOn

/-! ## Smoothness of the data of [PS11, §3] -/

section Smoothness

open Complex

/-- `z ↦ (Re z₀, Im z₀, Re z₁, ε Im z₁)`. -/
private noncomputable def biplaneOfC (ε : ℝ) : (Fin 2 → ℂ) →L[ℝ] (Fin 4 → ℝ) :=
  ContinuousLinearMap.pi fun k : Fin 4 =>
    ![reCLM.comp (ContinuousLinearMap.proj 0), imCLM.comp (ContinuousLinearMap.proj 0),
      reCLM.comp (ContinuousLinearMap.proj 1), ε • imCLM.comp (ContinuousLinearMap.proj 1)] k

private theorem biplaneOfC_apply (ε : ℝ) (z : Fin 2 → ℂ) :
    biplaneOfC ε z = ![(z 0).re, (z 0).im, (z 1).re, ε * (z 1).im] := by
  funext k; fin_cases k <;> simp [biplaneOfC]

/-- **A `C¹` pair solving the Cauchy–Riemann systems in `z₁ = (t₀, t₁)` and in
`z₂ = (t₂, t₃)` (or in `z̄₂`, `ε = −1`) is smooth**: `P + iQ` is complex differentiable in
`(z₁, z₂)` (resp. `(z₁, z̄₂)`), hence `C^∞`. -/
theorem contDiffOn_of_biCauchyRiemann {Ξ : Set (Fin 4 → ℝ)} (hΞ : IsOpen Ξ)
    {P Q : (Fin 4 → ℝ) → ℝ} (hP : ContDiffOn ℝ 1 P Ξ) (hQ : ContDiffOn ℝ 1 Q Ξ) {ε : ℝ}
    (hε : ε * ε = 1)
    (h₁ : ∀ t ∈ Ξ, coordDeriv 0 P t = coordDeriv 1 Q t)
    (h₂ : ∀ t ∈ Ξ, coordDeriv 1 P t = -coordDeriv 0 Q t)
    (h₃ : ∀ t ∈ Ξ, coordDeriv 2 P t = ε * coordDeriv 3 Q t)
    (h₄ : ∀ t ∈ Ξ, coordDeriv 3 P t = -(ε * coordDeriv 2 Q t)) :
    ContDiffOn ℝ ∞ P Ξ ∧ ContDiffOn ℝ ∞ Q Ξ := by
  set g : (Fin 4 → ℝ) → ℂ := fun t => (P t : ℂ) + (Q t : ℂ) * I
  set φ := biplaneOfC ε
  set U := φ ⁻¹' Ξ
  have hU : IsOpen U := hΞ.preimage φ.continuous
  -- the derivative of `g` at a point of `Ξ`
  have hd : ∀ t ∈ Ξ, HasFDerivAt g ((ofRealCLM.comp (fderiv ℝ P t)) +
      I • ofRealCLM.comp (fderiv ℝ Q t)) t := by
    intro t ht
    have dP := ((hP.contDiffAt (hΞ.mem_nhds ht)).differentiableAt one_ne_zero).hasFDerivAt
    have dQ := ((hQ.contDiffAt (hΞ.mem_nhds ht)).differentiableAt one_ne_zero).hasFDerivAt
    have := (ofRealCLM.hasFDerivAt.comp t dP).add
      ((ofRealCLM.hasFDerivAt.comp t dQ).mul_const I)
    exact this
  -- complex differentiability of `g ∘ φ`
  have hG : DifferentiableOn ℂ (fun z => g (φ z)) U := by
    intro z hz
    have ht : φ z ∈ Ξ := hz
    set t := φ z
    set a : ℂ := (coordDeriv 0 P t : ℂ) + (coordDeriv 0 Q t : ℂ) * I
    set b : ℂ := (coordDeriv 2 P t : ℂ) + (coordDeriv 2 Q t : ℂ) * I
    let M : (Fin 2 → ℂ) →L[ℂ] ℂ :=
      (ContinuousLinearMap.proj 0 : (Fin 2 → ℂ) →L[ℂ] ℂ).smulRight a +
        (ContinuousLinearMap.proj 1 : (Fin 2 → ℂ) →L[ℂ] ℂ).smulRight b
    refine (hasFDerivAt_of_restrictScalars ℝ (f' := M) ((hd t ht).comp z φ.hasFDerivAt) ?_)
      |>.differentiableAt.differentiableWithinAt
    ext w
    have e1 := h₁ t ht
    have e2 := h₂ t ht
    have e3 := h₃ t ht
    have e4 := h₄ t ht
    simp only [coordDeriv] at e1 e2 e3 e4
    have hw : φ w = (w 0).re • Pi.single 0 1 + (w 0).im • Pi.single 1 1 +
        (w 1).re • Pi.single 2 1 + (ε * (w 1).im) • Pi.single 3 1 := by
      rw [biplaneOfC_apply]; funext k; fin_cases k <;> simp
    simp only [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.coe_comp,
      Function.comp_apply, hw, map_add, map_smul, add_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply, M,
      FunLike.coe_add, Pi.add_apply, a, b, coordDeriv, e2, e4, smul_eq_mul]
    apply Complex.ext <;> simp
    · linear_combination ((w 1).im * fderiv ℝ Q t (Pi.single 2 1)) * hε
    · linear_combination (w 0).im * e1 + (w 1).im * e3
  have hGs := SeveralComplex.contDiffOn_real_of_differentiableOn hU hG
  -- back to `Ξ`
  let pr : Fin 4 → (Fin 4 → ℝ) →L[ℝ] ℝ := fun i => ContinuousLinearMap.proj i
  let χ : (Fin 4 → ℝ) →L[ℝ] (Fin 2 → ℂ) := ContinuousLinearMap.pi fun k : Fin 2 =>
    ![ofRealCLM.comp (pr 0) + (ofRealCLM.smulRight I).comp (pr 1),
      ofRealCLM.comp (pr 2) + ε • (ofRealCLM.smulRight I).comp (pr 3)] k
  have hφχ : ∀ t, φ (χ t) = t := fun t => by
    rw [biplaneOfC_apply]
    funext k; fin_cases k <;> simp [χ, pr, ← mul_assoc, hε]
  have hg : ContDiffOn ℝ ∞ g Ξ :=
    (hGs.comp χ.contDiff.contDiffOn fun t ht => show φ (χ t) ∈ Ξ by rw [hφχ]; exact ht).congr
      fun t _ => by simp only [Function.comp_apply, hφχ]
  exact ⟨(reCLM.contDiff.comp_contDiffOn hg).congr fun t _ => by simp [g],
    (imCLM.contDiff.comp_contDiffOn hg).congr fun t _ => by simp [g]⟩


private theorem coordDeriv_add_apply {f g : (Fin 4 → ℝ) → ℝ} {t : Fin 4 → ℝ}
    (hf : DifferentiableAt ℝ f t) (hg : DifferentiableAt ℝ g t) (j : Fin 4) :
    coordDeriv j (fun s => f s + g s) t = coordDeriv j f t + coordDeriv j g t := by
  simp [coordDeriv, fderiv_fun_add hf hg]

private theorem coordDeriv_sub_apply {f g : (Fin 4 → ℝ) → ℝ} {t : Fin 4 → ℝ}
    (hf : DifferentiableAt ℝ f t) (hg : DifferentiableAt ℝ g t) (j : Fin 4) :
    coordDeriv j (fun s => f s - g s) t = coordDeriv j f t - coordDeriv j g t := by
  simp [coordDeriv, fderiv_fun_sub hf hg]

/-- **The data of [PS11, §3] are smooth**: `C¹` functions `u₁, v₁, u₂, v₂` subject to the
Cauchy–Riemann systems of §3 are `C^∞`. `(u₁ − v₂) + i(v₁ + u₂)` is holomorphic in `(z₁, z₂)` and
`(u₁ + v₂) + i(v₁ − u₂)` in `(z₁, z̄₂)`, and a holomorphic function of two variables is smooth
(`SeveralComplex.contDiffOn_real_of_differentiableOn`). -/
theorem BiCauchyRiemannOn.contDiffOn {Ξ : Set (Fin 4 → ℝ)} (hΞ : IsOpen Ξ)
    {u₁ v₁ u₂ v₂ : (Fin 4 → ℝ) → ℝ} (hu₁ : ContDiffOn ℝ 1 u₁ Ξ) (hv₁ : ContDiffOn ℝ 1 v₁ Ξ)
    (hu₂ : ContDiffOn ℝ 1 u₂ Ξ) (hv₂ : ContDiffOn ℝ 1 v₂ Ξ)
    (h : BiCauchyRiemannOn Ξ u₁ v₁ u₂ v₂) :
    ContDiffOn ℝ ∞ u₁ Ξ ∧ ContDiffOn ℝ ∞ v₁ Ξ ∧ ContDiffOn ℝ ∞ u₂ Ξ ∧ ContDiffOn ℝ ∞ v₂ Ξ := by
  have d := fun {w : (Fin 4 → ℝ) → ℝ} (hw : ContDiffOn ℝ 1 w Ξ) {t} (ht : t ∈ Ξ) =>
    (hw.contDiffAt (hΞ.mem_nhds ht)).differentiableAt one_ne_zero
  obtain ⟨hP, hQ⟩ := contDiffOn_of_biCauchyRiemann hΞ (P := fun t => u₁ t - v₂ t)
    (Q := fun t => v₁ t + u₂ t) (hu₁.sub hv₂) (hv₁.add hu₂) (ε := 1) (by norm_num)
    (fun t ht => by
      rw [coordDeriv_sub_apply (d hu₁ ht) (d hv₂ ht), coordDeriv_add_apply (d hv₁ ht) (d hu₂ ht),
        h.fst₁ t ht, h.fst₄ t ht]; ring)
    (fun t ht => by
      rw [coordDeriv_sub_apply (d hu₁ ht) (d hv₂ ht), coordDeriv_add_apply (d hv₁ ht) (d hu₂ ht),
        h.fst₂ t ht, ← h.fst₃ t ht]; ring)
    (fun t ht => by
      rw [coordDeriv_sub_apply (d hu₁ ht) (d hv₂ ht), coordDeriv_add_apply (d hv₁ ht) (d hu₂ ht),
        h.snd₁ t ht, h.snd₄ t ht]; ring)
    (fun t ht => by
      rw [coordDeriv_sub_apply (d hu₁ ht) (d hv₂ ht), coordDeriv_add_apply (d hv₁ ht) (d hu₂ ht),
        h.snd₂ t ht, ← h.snd₃ t ht]; ring)
  obtain ⟨hP', hQ'⟩ := contDiffOn_of_biCauchyRiemann hΞ (P := fun t => u₁ t + v₂ t)
    (Q := fun t => v₁ t - u₂ t) (hu₁.add hv₂) (hv₁.sub hu₂) (ε := -1) (by norm_num)
    (fun t ht => by
      rw [coordDeriv_add_apply (d hu₁ ht) (d hv₂ ht), coordDeriv_sub_apply (d hv₁ ht) (d hu₂ ht),
        h.fst₁ t ht, h.fst₄ t ht]; ring)
    (fun t ht => by
      rw [coordDeriv_add_apply (d hu₁ ht) (d hv₂ ht), coordDeriv_sub_apply (d hv₁ ht) (d hu₂ ht),
        h.fst₂ t ht, ← h.fst₃ t ht]; ring)
    (fun t ht => by
      rw [coordDeriv_add_apply (d hu₁ ht) (d hv₂ ht), coordDeriv_sub_apply (d hv₁ ht) (d hu₂ ht),
        h.snd₁ t ht, h.snd₄ t ht]; ring)
    (fun t ht => by
      rw [coordDeriv_add_apply (d hu₁ ht) (d hv₂ ht), coordDeriv_sub_apply (d hv₁ ht) (d hu₂ ht),
        h.snd₂ t ht, ← h.snd₃ t ht]; ring)
  refine ⟨((hP.add hP').const_smul (1 / 2 : ℝ)).congr fun t _ => ?_,
    ((hQ.add hQ').const_smul (1 / 2 : ℝ)).congr fun t _ => ?_,
    ((hQ.sub hQ').const_smul (1 / 2 : ℝ)).congr fun t _ => ?_,
    ((hP'.sub hP).const_smul (1 / 2 : ℝ)).congr fun t _ => ?_⟩ <;>
    simp only [smul_eq_mul] <;> ring

end Smoothness

/-! ## Holomorphic functions of two complex variables -/

section Holomorphic

open Complex

/-- The point `(t₀ + it₁, t₂ + it₃)` of `ℂ²`. -/
def biplaneToC (t : Fin 4 → ℝ) : ℂ × ℂ := ((t 0 : ℂ) + (t 1 : ℂ) * I, (t 2 : ℂ) + (t 3 : ℂ) * I)

private def biplaneToCLM : (Fin 4 → ℝ) →L[ℝ] ℂ × ℂ :=
  let pr : Fin 4 → (Fin 4 → ℝ) →L[ℝ] ℝ := fun i => ContinuousLinearMap.proj i
  (ofRealCLM.comp (pr 0) + (ofRealCLM.smulRight I).comp (pr 1)).prod
    (ofRealCLM.comp (pr 2) + (ofRealCLM.smulRight I).comp (pr 3))

private theorem biplaneToCLM_apply (t : Fin 4 → ℝ) : biplaneToCLM t = biplaneToC t := by
  simp [biplaneToCLM, biplaneToC, mul_comm]

/-- **[PS11, §3, Remark]**: for `f = u + iv` holomorphic in an open `U ⊆ ℂ²`, `u₁ = u`,
`v₁ = u₂ = v`, `v₂ = −u` satisfy the Cauchy–Riemann systems of [PS11, §3]. -/
theorem biCauchyRiemannOn_of_differentiableOn {U : Set (ℂ × ℂ)} (hU : IsOpen U)
    {f : ℂ × ℂ → ℂ} (hf : DifferentiableOn ℂ f U) :
    BiCauchyRiemannOn (biplaneToC ⁻¹' U) (fun t => (f (biplaneToC t)).re)
      (fun t => (f (biplaneToC t)).im) (fun t => (f (biplaneToC t)).im)
      (fun t => -(f (biplaneToC t)).re) := by
  have key : ∀ t ∈ biplaneToC ⁻¹' U, ∀ (j : Fin 4) (Λ : ℂ →L[ℝ] ℝ),
      coordDeriv j (fun s => Λ (f (biplaneToC s))) t =
        Λ (fderiv ℂ f (biplaneToC t) (biplaneToCLM (Pi.single j 1))) := by
    intro t ht j Λ
    have hd : HasFDerivAt f (fderiv ℂ f (biplaneToC t)) (biplaneToCLM t) := by
      rw [biplaneToCLM_apply]
      exact (hf.differentiableAt (hU.mem_nhds ht)).hasFDerivAt
    have h3 := Λ.hasFDerivAt.comp t ((hd.restrictScalars ℝ).comp t biplaneToCLM.hasFDerivAt)
    have he : (fun s => Λ (f (biplaneToC s))) = Λ ∘ (f ∘ biplaneToCLM) := by
      funext s; simp [biplaneToCLM_apply]
    rw [coordDeriv, he, h3.fderiv]
    simp
  have v₀ : biplaneToCLM (Pi.single 0 1) = (1, 0) := by simp [biplaneToCLM_apply, biplaneToC]
  have v₁ : biplaneToCLM (Pi.single 1 1) = I • (1, 0) := by
    simp [biplaneToCLM_apply, biplaneToC]
  have v₂ : biplaneToCLM (Pi.single 2 1) = (0, 1) := by simp [biplaneToCLM_apply, biplaneToC]
  have v₃ : biplaneToCLM (Pi.single 3 1) = I • (0, 1) := by
    simp [biplaneToCLM_apply, biplaneToC]
  have hre : (fun t => (f (biplaneToC t)).re) = fun t => reCLM (f (biplaneToC t)) := rfl
  have him : (fun t => (f (biplaneToC t)).im) = fun t => imCLM (f (biplaneToC t)) := rfl
  have hnre : (fun t => -(f (biplaneToC t)).re) = fun t => (-reCLM) (f (biplaneToC t)) := rfl
  constructor <;> intro t ht <;>
    simp only [hre, him, hnre, key t ht, v₀, v₁, v₂, v₃, map_smul, smul_eq_mul,
      neg_apply, reCLM_apply, imCLM_apply, mul_re, mul_im, I_re, I_im] <;>
    ring

end Holomorphic

/-! ## Slices -/

section Slice

variable {a d : ℕ} {e : (Fin a → ℝ) → (Fin d → ℝ)} {σ : Fin a → Fin d}
  (he : ContDiff ℝ ∞ e) (hd : ∀ t i, fderiv ℝ e t (Pi.single i 1) = Pi.single (σ i) 1)
  (hc : ∀ t i, e t (σ i) = t i) {Ω : Set (Fin d → ℝ)} (hΩ : IsOpen Ω)
  {h : (Fin d → ℝ) → ℝ} (hh : ContDiffOn ℝ ∞ h Ω)

include he hd in
private theorem coordDeriv_comp_slice {t : Fin a → ℝ} (hdiff : DifferentiableAt ℝ h (e t))
    (i : Fin a) : coordDeriv i (fun s => h (e s)) t = coordDeriv (σ i) h (e t) := by
  simp only [coordDeriv]
  rw [fderiv_fun_comp t hdiff ((he.differentiable (by simp)) t), ContinuousLinearMap.comp_apply,
    hd]

include he hd hΩ in
private theorem coordDeriv_comp_slice_eqOn (hh₁ : ContDiffOn ℝ 1 h Ω) (i : Fin a) :
    EqOn (coordDeriv i fun s => h (e s)) (fun s => coordDeriv (σ i) h (e s)) (e ⁻¹' Ω) :=
  fun _ ht => coordDeriv_comp_slice he hd
    ((hh₁.contDiffAt (hΩ.mem_nhds ht)).differentiableAt one_ne_zero) i

include he hd hc hΩ hh in
private theorem invCoordDeriv_iterate_comp_slice {i : Fin a} (hi : ∀ s ∈ Ω, s (σ i) ≠ 0)
    (n : ℕ) : EqOn ((invCoordDeriv i)^[n] fun s => h (e s))
      (fun s => (invCoordDeriv (σ i))^[n] h (e s)) (e ⁻¹' Ω) := by
  have hS : IsOpen (e ⁻¹' Ω) := hΩ.preimage he.continuous
  induction n with
  | zero => intro _ _; rfl
  | succ n ih =>
    intro t ht
    have hY := contDiffOn_of_eqOn (((realizesOn_invCoordDeriv hΩ hi).iterate n)
      (eqOn_smoothOnZeroOf h hh))
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    simp only [invCoordDeriv]
    rw [coordDeriv_congr hS i ih ht, coordDeriv_comp_slice he hd (differentiableAt_of_mem hΩ hY ht),
      hc]

include he hd hc hΩ hh in
private theorem derivInvCoord_iterate_comp_slice {i : Fin a} (hi : ∀ s ∈ Ω, s (σ i) ≠ 0)
    (n : ℕ) : EqOn ((derivInvCoord i)^[n] fun s => h (e s))
      (fun s => (derivInvCoord (σ i))^[n] h (e s)) (e ⁻¹' Ω) := by
  have hS : IsOpen (e ⁻¹' Ω) := hΩ.preimage he.continuous
  induction n with
  | zero => intro _ _; rfl
  | succ n ih =>
    intro t ht
    have hY := contDiffOn_of_eqOn (((realizesOn_derivInvCoord hΩ hi).iterate n)
      (eqOn_smoothOnZeroOf h hh))
    have hZ : ContDiffOn ℝ ∞ (fun u => (derivInvCoord (σ i))^[n] h u / u (σ i)) Ω :=
      hY.div (contDiffOn_coord _) hi
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    simp only [derivInvCoord]
    rw [coordDeriv_congr hS i (f := fun s => (derivInvCoord i)^[n] (fun s => h (e s)) s / s i)
      (g := fun s => (fun u => (derivInvCoord (σ i))^[n] h u / u (σ i)) (e s))
      (fun s hs => by simp only [ih hs, hc]) ht,
      coordDeriv_comp_slice he hd (differentiableAt_of_mem hΩ hZ ht)]

include he hd hΩ hh in
private theorem coordDeriv_sq_comp_slice (i : Fin a) :
    EqOn (coordDeriv i (coordDeriv i fun s => h (e s)))
      (fun s => coordDeriv (σ i) (coordDeriv (σ i) h) (e s)) (e ⁻¹' Ω) := by
  have hS : IsOpen (e ⁻¹' Ω) := hΩ.preimage he.continuous
  have hY := contDiffOn_of_eqOn ((realizesOn_coordDeriv hΩ (σ i)) (eqOn_smoothOnZeroOf h hh))
  intro t ht
  rw [coordDeriv_congr hS i (coordDeriv_comp_slice_eqOn he hd hΩ (hh.of_le (by simp)) i) ht,
    coordDeriv_comp_slice he hd (differentiableAt_of_mem hΩ hY ht)]

end Slice

/-- `t ↦ (t₀, t₁, a, b)`: the plane `z₁` at `z₂ = (a, b)`. -/
def biplaneFst (a b : ℝ) (t : Fin 2 → ℝ) : Fin 4 → ℝ := ![t 0, t 1, a, b]

/-- `t ↦ (a, b, t₀, t₁)`: the plane `z₂` at `z₁ = (a, b)`. -/
def biplaneSnd (a b : ℝ) (t : Fin 2 → ℝ) : Fin 4 → ℝ := ![a, b, t 0, t 1]

section Biplane

variable {a b : ℝ}

private theorem biplaneFst_eq (a b : ℝ) : biplaneFst a b = fun t =>
    ![0, 0, a, b] + (ContinuousLinearMap.pi fun k : Fin 4 =>
      ![ContinuousLinearMap.proj 0, ContinuousLinearMap.proj 1, 0, 0] k :
        (Fin 2 → ℝ) →L[ℝ] (Fin 4 → ℝ)) t := by
  funext t k
  fin_cases k <;> simp [biplaneFst]

private theorem biplaneSnd_eq (a b : ℝ) : biplaneSnd a b = fun t =>
    ![a, b, 0, 0] + (ContinuousLinearMap.pi fun k : Fin 4 =>
      ![0, 0, ContinuousLinearMap.proj 0, ContinuousLinearMap.proj 1] k :
        (Fin 2 → ℝ) →L[ℝ] (Fin 4 → ℝ)) t := by
  funext t k
  fin_cases k <;> simp [biplaneSnd]

theorem contDiff_biplaneFst (a b : ℝ) : ContDiff ℝ ∞ (biplaneFst a b) := by
  rw [biplaneFst_eq]
  exact contDiff_const.add (ContinuousLinearMap.contDiff _)

theorem contDiff_biplaneSnd (a b : ℝ) : ContDiff ℝ ∞ (biplaneSnd a b) := by
  rw [biplaneSnd_eq]
  exact contDiff_const.add (ContinuousLinearMap.contDiff _)

private theorem fderiv_biplaneFst (t : Fin 2 → ℝ) (i : Fin 2) :
    fderiv ℝ (biplaneFst a b) t (Pi.single i 1) = Pi.single (![0, 1] i) 1 := by
  rw [biplaneFst_eq, fderiv_const_add, ContinuousLinearMap.fderiv]
  funext k
  fin_cases i <;> fin_cases k <;> simp

private theorem fderiv_biplaneSnd (t : Fin 2 → ℝ) (i : Fin 2) :
    fderiv ℝ (biplaneSnd a b) t (Pi.single i 1) = Pi.single (![2, 3] i) 1 := by
  rw [biplaneSnd_eq, fderiv_const_add, ContinuousLinearMap.fderiv]
  funext k
  fin_cases i <;> fin_cases k <;> simp

private theorem biplaneFst_apply (t : Fin 2 → ℝ) (i : Fin 2) :
    biplaneFst a b t (![0, 1] i) = t i := by
  fin_cases i <;> rfl

private theorem biplaneSnd_apply (t : Fin 2 → ℝ) (i : Fin 2) :
    biplaneSnd a b t (![2, 3] i) = t i := by
  fin_cases i <;> rfl

variable {Ξ : Set (Fin 4 → ℝ)} (hΞ : IsOpen Ξ) {h : (Fin 4 → ℝ) → ℝ}

theorem contDiffOn_comp_biplaneFst {k : ℕ∞} (hh : ContDiffOn ℝ k h Ξ) :
    ContDiffOn ℝ k (fun t => h (biplaneFst a b t)) (biplaneFst a b ⁻¹' Ξ) :=
  hh.comp ((contDiff_biplaneFst a b).of_le (WithTop.coe_le_coe.2 le_top)).contDiffOn
    fun _ ht => ht

theorem contDiffOn_comp_biplaneSnd {k : ℕ∞} (hh : ContDiffOn ℝ k h Ξ) :
    ContDiffOn ℝ k (fun t => h (biplaneSnd a b t)) (biplaneSnd a b ⁻¹' Ξ) :=
  hh.comp ((contDiff_biplaneSnd a b).of_le (WithTop.coe_le_coe.2 le_top)).contDiffOn
    fun _ ht => ht

include hΞ in
/-- `∂ₜᵢ` of the slice `t ↦ h(t₀, t₁, a, b)` is the slice of `∂ₜᵢ h`, for `h` of class `C¹`. -/
theorem coordDeriv_comp_biplaneFst (hh : ContDiffOn ℝ 1 h Ξ) (i : Fin 2) :
    EqOn (coordDeriv i fun t => h (biplaneFst a b t))
      (fun t => coordDeriv (![0, 1] i) h (biplaneFst a b t)) (biplaneFst a b ⁻¹' Ξ) :=
  coordDeriv_comp_slice_eqOn (contDiff_biplaneFst a b) fderiv_biplaneFst hΞ hh i

include hΞ in
/-- `∂ₜᵢ` of the slice `t ↦ h(a, b, t₀, t₁)` is the slice of `∂ₜᵢ₊₂ h`, for `h` of class `C¹`. -/
theorem coordDeriv_comp_biplaneSnd (hh : ContDiffOn ℝ 1 h Ξ) (i : Fin 2) :
    EqOn (coordDeriv i fun t => h (biplaneSnd a b t))
      (fun t => coordDeriv (![2, 3] i) h (biplaneSnd a b t)) (biplaneSnd a b ⁻¹' Ξ) :=
  coordDeriv_comp_slice_eqOn (contDiff_biplaneSnd a b) fderiv_biplaneSnd hΞ hh i

variable (hh : ContDiffOn ℝ ∞ h Ξ)
include hΞ hh

/-- `D(n)`, `D̄(n)` of the slice in `z₁` are the slices of `D_r(n)`, `D^r(n)`. -/
theorem iterate_comp_biplaneFst (h₁ : ∀ t ∈ Ξ, t 1 ≠ 0) (n : ℕ) :
    EqOn ((invCoordDeriv 1)^[n] fun t => h (biplaneFst a b t))
      (fun t => (invCoordDeriv 1)^[n] h (biplaneFst a b t)) (biplaneFst a b ⁻¹' Ξ) ∧
    EqOn ((derivInvCoord 1)^[n] fun t => h (biplaneFst a b t))
      (fun t => (derivInvCoord 1)^[n] h (biplaneFst a b t)) (biplaneFst a b ⁻¹' Ξ) :=
  ⟨invCoordDeriv_iterate_comp_slice (contDiff_biplaneFst a b) fderiv_biplaneFst biplaneFst_apply
      hΞ hh (i := 1) h₁ n,
    derivInvCoord_iterate_comp_slice (contDiff_biplaneFst a b) fderiv_biplaneFst biplaneFst_apply
      hΞ hh (i := 1) h₁ n⟩

/-- `D(n)`, `D̄(n)` of the slice in `z₂` are the slices of `D_ρ(n)`, `D^ρ(n)`. -/
theorem iterate_comp_biplaneSnd (h₃ : ∀ t ∈ Ξ, t 3 ≠ 0) (n : ℕ) :
    EqOn ((invCoordDeriv 1)^[n] fun t => h (biplaneSnd a b t))
      (fun t => (invCoordDeriv 3)^[n] h (biplaneSnd a b t)) (biplaneSnd a b ⁻¹' Ξ) ∧
    EqOn ((derivInvCoord 1)^[n] fun t => h (biplaneSnd a b t))
      (fun t => (derivInvCoord 3)^[n] h (biplaneSnd a b t)) (biplaneSnd a b ⁻¹' Ξ) :=
  ⟨invCoordDeriv_iterate_comp_slice (contDiff_biplaneSnd a b) fderiv_biplaneSnd biplaneSnd_apply
      hΞ hh (i := 1) h₃ n,
    derivInvCoord_iterate_comp_slice (contDiff_biplaneSnd a b) fderiv_biplaneSnd biplaneSnd_apply
      hΞ hh (i := 1) h₃ n⟩

/-- `Δ_z` of the slice in `z₁` is the slice of `∂²ₜ₀ + ∂²ₜ₁`. -/
theorem planarLaplacian_comp_biplaneFst :
    EqOn (planarLaplacian fun t => h (biplaneFst a b t))
      (fun t => coordDeriv 0 (coordDeriv 0 h) (biplaneFst a b t) +
        coordDeriv 1 (coordDeriv 1 h) (biplaneFst a b t)) (biplaneFst a b ⁻¹' Ξ) := fun t ht => by
  simp only [planarLaplacian]
  rw [coordDeriv_sq_comp_slice (contDiff_biplaneFst a b) fderiv_biplaneFst hΞ hh 0 ht,
    coordDeriv_sq_comp_slice (contDiff_biplaneFst a b) fderiv_biplaneFst hΞ hh 1 ht]
  rfl

/-- `Δ_z` of the slice in `z₂` is the slice of `∂²ₜ₂ + ∂²ₜ₃`. -/
theorem planarLaplacian_comp_biplaneSnd :
    EqOn (planarLaplacian fun t => h (biplaneSnd a b t))
      (fun t => coordDeriv 2 (coordDeriv 2 h) (biplaneSnd a b t) +
        coordDeriv 3 (coordDeriv 3 h) (biplaneSnd a b t)) (biplaneSnd a b ⁻¹' Ξ) := fun t ht => by
  simp only [planarLaplacian]
  rw [coordDeriv_sq_comp_slice (contDiff_biplaneSnd a b) fderiv_biplaneSnd hΞ hh 0 ht,
    coordDeriv_sq_comp_slice (contDiff_biplaneSnd a b) fderiv_biplaneSnd hΞ hh 1 ht]
  rfl

end Biplane

end ClassicalAnalysis
