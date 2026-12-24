/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hermitian.HelmholtzHolderCauchy
public import CliffordAnalysis.Hardy.HypersurfacePrivalov

/-!
# The Hermitean boundary values `P^±` on `C^{0,ν}`: Privalov's theorem

[ABBDeSS12b, §2, Theorems 3–4] on `C^{0,ν}(Γ)`, `0 < ν < 1`, for a smooth domain `Γ⁺` of `ℝ^{2n}`
(the paper's `n` written `n + 1`): the boundary values `P^±[G₁₂]` of the Hermitean Cauchy integral
(written through `H` and `H|` as in [BDKDeS08, (4.4)], `matCauchyPlus`, `matCauchyMinus`) of
densities with `ν`-Hölder parts are `ν`-Hölder and bounded on `∂Γ`, with constants `C(M + L)`, `M`
a bound and `L` a Hölder constant of the parts of the densities.

* `IsHolderBound D ν K F`: `F` is `ν`-Hölder with constant `K` and bounded by `K` on `∂Γ`, in the size
  `cnorm` of `ℂ_{2n}`; it is stable under sums, differences, negatives and complex multiples.
* **Privalov's theorem for the rotated Hilbert transform** `H_s[u] = s H[s̄ u s] s̄`
  (`exists_holderOnWith_rotHilbert`), from that for `H` (`Hardy/HypersurfacePrivalov.lean`).
* **`P^±` bounded on `C^{0,ν}`** on any smooth domain (`exists_isHolderBound_matCauchyPlus`), and on
  the unit sphere for `G₁₂ ∈ C^{0,ν}(S)` with constant `C‖G₁₂‖`
  (`exists_isHolderBound_matCauchyPlus_sphereHolder`).
* **`P^±` linear in the density** on `ν`-Hölder densities (`H`, `H|` additive there through the
  integrability of the subtracted integrands), so on the unit sphere **`P^±` and
  `H_Γ = 2c⁻¹P⁺ − I` are continuous linear operators on `C^{0,ν}(S)`** (`sphereHolderPPlus`,
  `sphereHolderPMinus`, `sphereHolderHilbert`): the values `U ↦ circDiag P^±[G₁₂](U)` are
  `ν`-Hölder and bounded with constant `C‖G₁₂‖` in the norm of `CircVal` (through
  `exists_norm_le_coord`); `P⁺ − P⁻ = cI` and `P^± = c(±½I + ½H_Γ)`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set ClassicalAnalysis
open scoped TensorProduct NNReal

namespace CliffordAnalysis

variable {n : ℕ}

local notation "ℛ" => EuclideanCliffordAlgebra (n + 1 + n + 1)
local notation "𝔸" => ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + 1 + n + 1)
local notation "𝔼₂" => EuclideanSpace ℝ (Fin (n + 1 + n + 1))
local notation "𝔈" => euclideanCliffordCoordinateEquiv (n + 1 + n + 1)
local notation "𝕊" => spinGroup (euclideanQuadraticForm (n + 1 + n + 1))

/-! ## Hölder bounds through linear maps -/

private theorem holderOnWith_clm_comp {V W X : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [PseudoMetricSpace X] {L ν : ℝ≥0} {f : X → V}
    {s : Set X} (hf : HolderOnWith L ν f s) (Φ : V →L[ℝ] W) :
    HolderOnWith (‖Φ‖₊ * L) ν (fun x => Φ (f x)) s :=
  holderOnWith_of_dist_le fun x hx y hy => by
    rw [dist_eq_norm, ← map_sub, NNReal.coe_mul, coe_nnNorm, mul_assoc]
    exact (Φ.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      (by rw [← dist_eq_norm]; exact hf.dist_le hx hy) (norm_nonneg _))

/-- **Privalov's theorem for the rotated Hilbert transform** `H_s[u] = s H[s̄ u s] s̄`, `0 < ν < 1`:
`ν`-Hölder on `∂Γ` with constant `C L` and bounded by `C(M + L)`. -/
theorem exists_holderOnWith_rotHilbert (D : SmoothDomain (n + 1 + n + 1)) {ν : ℝ≥0} (hν : 0 < ν)
    (hν1 : ν < 1) (s : 𝕊) :
    ∃ C : ℝ≥0, ∀ (u : 𝔼₂ → ℛ) (L : ℝ≥0) (M : ℝ), 0 ≤ M →
      HolderOnWith L ν (fun ζ => 𝔈 (u ζ)) D.boundary → (∀ ζ ∈ D.boundary, ‖𝔈 (u ζ)‖ ≤ M) →
      HolderOnWith (C * L) ν (fun ξ => 𝔈 (rotHilbert D s u ξ)) D.boundary ∧
        ∀ ξ ∈ D.boundary, ‖𝔈 (rotHilbert D s u ξ)‖ ≤ C * (M + L) := by
  obtain ⟨C, hC⟩ := exists_holderOnWith_hypersurfaceHilbert D (by omega) hν hν1
  set Φ₁ := (spinAdCoord (star s)).toContinuousLinearMap
  set Φ₂ := (spinAdCoord s).toContinuousLinearMap
  refine ⟨‖Φ₂‖₊ * ‖Φ₁‖₊ * (1 + C), fun u L M hM hu huM => ?_⟩
  have hu' : HolderOnWith (‖Φ₁‖₊ * L) ν (fun ζ => 𝔈 (spinAd (star s) (u ζ))) D.boundary := by
    simpa only [Φ₁, ContinuousLinearEquiv.coe_coe, spinAdCoord_apply] using
      holderOnWith_clm_comp hu Φ₁
  have huM' : ∀ ζ ∈ D.boundary, ‖𝔈 (spinAd (star s) (u ζ))‖ ≤ ‖Φ₁‖ * M := fun ζ hζ => by
    rw [← spinAdCoord_apply]
    exact (Φ₁.le_opNorm _).trans (mul_le_mul_of_nonneg_left (huM ζ hζ) (norm_nonneg _))
  obtain ⟨h1, h2⟩ := hC _ _ _ hu' huM'
  have e : ∀ ξ, 𝔈 (rotHilbert D s u ξ) =
      Φ₂ (𝔈 (hypersurfaceHilbert D (fun ζ => spinAd (star s) (u ζ)) ξ)) := fun ξ => by
    simp only [rotHilbert, Φ₂, ContinuousLinearEquiv.coe_coe, spinAdCoord_apply]
  simp only [e]
  have hC0 : (0 : ℝ) ≤ C := C.2
  have hL : (0 : ℝ) ≤ L := L.2
  refine ⟨(holderOnWith_clm_comp h1 Φ₂).mono_const ?_, fun ξ hξ => ?_⟩
  · calc ‖Φ₂‖₊ * (C * (‖Φ₁‖₊ * L)) = ‖Φ₂‖₊ * ‖Φ₁‖₊ * C * L := by ring
      _ ≤ ‖Φ₂‖₊ * ‖Φ₁‖₊ * (1 + C) * L := by gcongr; exact le_add_self
  · have h3 := h2 ξ hξ
    have h4 := Φ₂.le_opNorm (𝔈 (hypersurfaceHilbert D (fun ζ => spinAd (star s) (u ζ)) ξ))
    have n₁ : 0 ≤ ‖Φ₁‖ := norm_nonneg _
    have n₂ : 0 ≤ ‖Φ₂‖ := norm_nonneg _
    simp only [NNReal.coe_mul, NNReal.coe_add, NNReal.coe_one, coe_nnNorm]
    calc ‖Φ₂ (𝔈 (hypersurfaceHilbert D (fun ζ => spinAd (star s) (u ζ)) ξ))‖
        ≤ ‖Φ₂‖ * (‖Φ₁‖ * M + C * (‖Φ₁‖ * L)) :=
          h4.trans (mul_le_mul_of_nonneg_left (by simpa using h3) n₂)
      _ ≤ ‖Φ₂‖ * ‖Φ₁‖ * (1 + C) * (M + L) := by
          have := mul_nonneg n₂ n₁
          nlinarith [mul_nonneg this hM, mul_nonneg this hL, mul_nonneg (mul_nonneg this hC0) hM,
            mul_nonneg (mul_nonneg this hC0) hL]

/-! ## Hölder bounds in the size `cnorm` -/

section HolderBound

variable {D : SmoothDomain (n + 1 + n + 1)} {ν : ℝ≥0}

variable (D ν) in
/-- **`F` is `ν`-Hölder and bounded on `∂Γ` with constant `K`**, measured by the size `cnorm` of
`ℂ_{2n}`: `cnorm (F ξ − F η) ≤ K ‖ξ − η‖^ν` and `cnorm (F ξ) ≤ K`. -/
def IsHolderBound (K : ℝ) (F : 𝔼₂ → 𝔸) : Prop :=
  ∀ ξ ∈ D.boundary, ∀ η ∈ D.boundary,
    cnorm (F ξ - F η) ≤ K * ‖ξ - η‖ ^ (ν : ℝ) ∧ cnorm (F ξ) ≤ K

private theorem cnorm_sub_le (a b : 𝔸) : cnorm (a - b) ≤ cnorm a + cnorm b := by
  rw [sub_eq_add_neg]; exact (cnorm_add_le _ _).trans (by rw [cnorm_neg])

private theorem cnorm_smul_le (z : ℂ) (a : 𝔸) : cnorm (z • a) ≤ 2 * ‖z‖ * cnorm a := by
  unfold cnorm
  rw [complexifyRe_smul, complexifyIm_smul, map_sub, map_add, map_smul, map_smul, map_smul,
    map_smul]
  have h₁ := Complex.abs_re_le_norm z
  have h₂ := Complex.abs_im_le_norm z
  have a₁ := norm_nonneg (𝔈 (complexifyRe a))
  have a₂ := norm_nonneg (𝔈 (complexifyIm a))
  have s₁ := norm_sub_le (z.re • 𝔈 (complexifyRe a)) (z.im • 𝔈 (complexifyIm a))
  have s₂ := norm_add_le (z.re • 𝔈 (complexifyIm a)) (z.im • 𝔈 (complexifyRe a))
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs] at s₁ s₂
  nlinarith [mul_le_mul_of_nonneg_right h₁ a₁, mul_le_mul_of_nonneg_right h₁ a₂,
    mul_le_mul_of_nonneg_right h₂ a₁, mul_le_mul_of_nonneg_right h₂ a₂]

private theorem IsHolderBound.add {K₁ K₂ : ℝ} {F G : 𝔼₂ → 𝔸} (hF : IsHolderBound D ν K₁ F)
    (hG : IsHolderBound D ν K₂ G) : IsHolderBound D ν (K₁ + K₂) (fun ξ => F ξ + G ξ) :=
  fun ξ hξ η hη => by
    obtain ⟨a₁, b₁⟩ := hF ξ hξ η hη
    obtain ⟨a₂, b₂⟩ := hG ξ hξ η hη
    refine ⟨?_, (cnorm_add_le _ _).trans (add_le_add b₁ b₂)⟩
    have e : F ξ + G ξ - (F η + G η) = (F ξ - F η) + (G ξ - G η) := by abel
    rw [e, add_mul]
    exact (cnorm_add_le _ _).trans (add_le_add a₁ a₂)

private theorem IsHolderBound.neg {K : ℝ} {F : 𝔼₂ → 𝔸} (hF : IsHolderBound D ν K F) :
    IsHolderBound D ν K (fun ξ => -F ξ) := fun ξ hξ η hη => by
  obtain ⟨a, b⟩ := hF ξ hξ η hη
  refine ⟨?_, by rw [cnorm_neg]; exact b⟩
  rw [show -F ξ - -F η = -(F ξ - F η) by abel, cnorm_neg]; exact a

private theorem IsHolderBound.sub {K₁ K₂ : ℝ} {F G : 𝔼₂ → 𝔸} (hF : IsHolderBound D ν K₁ F)
    (hG : IsHolderBound D ν K₂ G) : IsHolderBound D ν (K₁ + K₂) (fun ξ => F ξ - G ξ) := by
  have := hF.add hG.neg
  simpa only [← sub_eq_add_neg] using this

private theorem IsHolderBound.smul {K : ℝ} {F : 𝔼₂ → 𝔸} (hF : IsHolderBound D ν K F) (z : ℂ) :
    IsHolderBound D ν (2 * ‖z‖ * K) (fun ξ => z • F ξ) := fun ξ hξ η hη => by
  obtain ⟨a, b⟩ := hF ξ hξ η hη
  have hz : 0 ≤ 2 * ‖z‖ := by positivity
  refine ⟨?_, (cnorm_smul_le _ _).trans (mul_le_mul_of_nonneg_left b hz)⟩
  rw [← smul_sub]
  calc cnorm (z • (F ξ - F η)) ≤ 2 * ‖z‖ * cnorm (F ξ - F η) := cnorm_smul_le _ _
    _ ≤ 2 * ‖z‖ * (K * ‖ξ - η‖ ^ (ν : ℝ)) := mul_le_mul_of_nonneg_left a hz
    _ = 2 * ‖z‖ * K * ‖ξ - η‖ ^ (ν : ℝ) := by ring

private theorem IsHolderBound.mono {K K' : ℝ} {F : 𝔼₂ → 𝔸} (hF : IsHolderBound D ν K F)
    (h : K ≤ K') : IsHolderBound D ν K' F := fun ξ hξ η hη => by
  obtain ⟨a, b⟩ := hF ξ hξ η hη
  exact ⟨a.trans (mul_le_mul_of_nonneg_right h (by positivity)), b.trans h⟩

/-- The parts of a density, `ν`-Hölder with constant `L` and bounded by `M`. -/
private theorem isHolderBound_of_parts {g : 𝔼₂ → 𝔸} {L : ℝ≥0} {M : ℝ}
    (hr : HolderOnWith L ν (fun ζ => 𝔈 (reF g ζ)) D.boundary)
    (hi : HolderOnWith L ν (fun ζ => 𝔈 (imF g ζ)) D.boundary)
    (hM : ∀ ζ ∈ D.boundary, ‖𝔈 (reF g ζ)‖ ≤ M ∧ ‖𝔈 (imF g ζ)‖ ≤ M) (hM0 : 0 ≤ M) :
    IsHolderBound D ν (2 * (M + L)) g := fun ξ hξ η hη => by
  have h₁ := hr.dist_le hξ hη
  have h₂ := hi.dist_le hξ hη
  simp only [dist_eq_norm, reF, imF] at h₁ h₂
  have hL : (0 : ℝ) ≤ L := L.2
  have ht : 0 ≤ ‖ξ - η‖ ^ (ν : ℝ) := by positivity
  refine ⟨?_, ?_⟩
  · unfold cnorm
    rw [map_sub, map_sub, map_sub, map_sub]
    nlinarith [mul_nonneg hM0 ht]
  · have := hM ξ hξ
    simp only [reF, imF] at this
    unfold cnorm; linarith

/-- `C` on `ℂ_{2n}`-valued densities: `H` on both parts. -/
private theorem isHolderBound_cplxHilbert {C : ℝ≥0}
    (hC : ∀ (u : 𝔼₂ → ℛ) (L : ℝ≥0) (M : ℝ),
      HolderOnWith L ν (fun ζ => 𝔈 (u ζ)) D.boundary → (∀ ζ ∈ D.boundary, ‖𝔈 (u ζ)‖ ≤ M) →
      HolderOnWith (C * L) ν (fun ξ => 𝔈 (hypersurfaceHilbert D u ξ)) D.boundary ∧
        ∀ ξ ∈ D.boundary, ‖𝔈 (hypersurfaceHilbert D u ξ)‖ ≤ M + C * L)
    {g : 𝔼₂ → 𝔸} {L : ℝ≥0} {M : ℝ}
    (hr : HolderOnWith L ν (fun ζ => 𝔈 (reF g ζ)) D.boundary)
    (hi : HolderOnWith L ν (fun ζ => 𝔈 (imF g ζ)) D.boundary)
    (hM : ∀ ζ ∈ D.boundary, ‖𝔈 (reF g ζ)‖ ≤ M ∧ ‖𝔈 (imF g ζ)‖ ≤ M) (hM0 : 0 ≤ M) :
    IsHolderBound D ν (2 * (1 + C) * (M + L)) (cplxHilbert D g) := fun ξ hξ η hη => by
  obtain ⟨r₁, r₂⟩ := hC _ L M hr fun ζ hζ => (hM ζ hζ).1
  obtain ⟨i₁, i₂⟩ := hC _ L M hi fun ζ hζ => (hM ζ hζ).2
  have a₁ := r₁.dist_le hξ hη
  have a₂ := i₁.dist_le hξ hη
  simp only [dist_eq_norm, NNReal.coe_mul] at a₁ a₂
  have hL : (0 : ℝ) ≤ L := L.2
  have hC0 : (0 : ℝ) ≤ C := C.2
  have ht : 0 ≤ ‖ξ - η‖ ^ (ν : ℝ) := by positivity
  refine ⟨?_, ?_⟩
  · rw [cplxHilbert, cplxHilbert, cplx_sub_cplx, cnorm_cplx, map_sub, map_sub]
    nlinarith [mul_nonneg (mul_nonneg hC0 hL) ht, mul_nonneg hM0 ht, mul_nonneg hL ht,
      mul_nonneg (mul_nonneg hC0 hM0) ht]
  · rw [cplxHilbert, cnorm_cplx]
    have := r₂ ξ hξ
    have := i₂ ξ hξ
    nlinarith [mul_nonneg hC0 hM0, mul_nonneg hC0 hL]

/-- `C|` on `ℂ_{2n}`-valued densities: `H|` on both parts. -/
private theorem isHolderBound_cplxTwistedHilbert {C : ℝ≥0}
    (hC : ∀ (u : 𝔼₂ → ℛ) (L : ℝ≥0) (M : ℝ), 0 ≤ M →
      HolderOnWith L ν (fun ζ => 𝔈 (u ζ)) D.boundary → (∀ ζ ∈ D.boundary, ‖𝔈 (u ζ)‖ ≤ M) →
      HolderOnWith (C * L) ν (fun ξ => 𝔈 (rotHilbert D (sJSpin n) u ξ)) D.boundary ∧
        ∀ ξ ∈ D.boundary, ‖𝔈 (rotHilbert D (sJSpin n) u ξ)‖ ≤ C * (M + L))
    {g : 𝔼₂ → 𝔸} {L : ℝ≥0} {M : ℝ}
    (hr : HolderOnWith L ν (fun ζ => 𝔈 (reF g ζ)) D.boundary)
    (hi : HolderOnWith L ν (fun ζ => 𝔈 (imF g ζ)) D.boundary)
    (hM : ∀ ζ ∈ D.boundary, ‖𝔈 (reF g ζ)‖ ≤ M ∧ ‖𝔈 (imF g ζ)‖ ≤ M) (hM0 : 0 ≤ M) :
    IsHolderBound D ν (2 * C * (M + L)) (cplxTwistedHilbert D g) := fun ξ hξ η hη => by
  obtain ⟨r₁, r₂⟩ := hC _ L M hM0 hr fun ζ hζ => (hM ζ hζ).1
  obtain ⟨i₁, i₂⟩ := hC _ L M hM0 hi fun ζ hζ => (hM ζ hζ).2
  have a₁ := r₁.dist_le hξ hη
  have a₂ := i₁.dist_le hξ hη
  simp only [dist_eq_norm, NNReal.coe_mul] at a₁ a₂
  have hL : (0 : ℝ) ≤ L := L.2
  have hC0 : (0 : ℝ) ≤ C := C.2
  have ht : 0 ≤ ‖ξ - η‖ ^ (ν : ℝ) := by positivity
  refine ⟨?_, ?_⟩
  · rw [cplxTwistedHilbert, cplxTwistedHilbert, cplx_sub_cplx, cnorm_cplx, map_sub, map_sub]
    nlinarith [mul_nonneg (mul_nonneg hC0 hL) ht, mul_nonneg (mul_nonneg hC0 hM0) ht]
  · rw [cplxTwistedHilbert, cnorm_cplx]
    have := r₂ ξ hξ
    have := i₂ ξ hξ
    linarith

end HolderBound

/-! ## `P^±` on `C^{0,ν}` -/

section Plus

variable {ν : ℝ≥0}

/-- **[ABBDeSS12b, Theorems 3–4] on `C^{0,ν}(Γ)`, Privalov's theorem for `P^±`**, `0 < ν < 1`: for
densities `g₁`, `g₂` whose parts are `ν`-Hölder with constant `L` and bounded by `M` on `∂Γ`, both
entries of `P⁺[G₁₂]` and of `P⁻[G₁₂]` are `ν`-Hölder and bounded on `∂Γ` with constant `C(M + L)`,
`C` depending only on the domain and `ν`. -/
theorem exists_isHolderBound_matCauchyPlus (D : SmoothDomain (n + 1 + n + 1)) (hν : 0 < ν)
    (hν1 : ν < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g₁ g₂ : 𝔼₂ → 𝔸) (L : ℝ≥0) (M : ℝ), 0 ≤ M →
      IsHolderPair D L ν g₁ g₂ →
      (∀ ζ ∈ D.boundary, ‖𝔈 (reF g₁ ζ)‖ ≤ M ∧ ‖𝔈 (imF g₁ ζ)‖ ≤ M ∧
        ‖𝔈 (reF g₂ ζ)‖ ≤ M ∧ ‖𝔈 (imF g₂ ζ)‖ ≤ M) →
      IsHolderBound D ν (C * (M + L)) (fun ξ => (matCauchyPlus D g₁ g₂ ξ).1) ∧
      IsHolderBound D ν (C * (M + L)) (fun ξ => (matCauchyPlus D g₁ g₂ ξ).2) ∧
      IsHolderBound D ν (C * (M + L)) (fun ξ => (matCauchyMinus D g₁ g₂ ξ).1) ∧
      IsHolderBound D ν (C * (M + L)) (fun ξ => (matCauchyMinus D g₁ g₂ ξ).2) := by
  obtain ⟨C₁, hC₁⟩ := exists_holderOnWith_hypersurfaceHilbert D (by omega) hν hν1
  obtain ⟨C₂, hC₂⟩ := exists_holderOnWith_rotHilbert D hν hν1 (sJSpin n)
  set c := hermConst n
  set h := ‖(2 : ℂ)⁻¹‖
  set C : ℝ := 2 * ‖c / 2‖ * (2 * h * (2 * 2 + 2 * (1 + C₁) * 2) + 2 * h * (2 * 2 + 2 * C₂ * 2))
  have hC10 : (0 : ℝ) ≤ C₁ := C₁.2
  have hC20 : (0 : ℝ) ≤ C₂ := C₂.2
  refine ⟨C, by positivity, fun g₁ g₂ L M hM0 hg hM => ?_⟩
  have hL : (0 : ℝ) ≤ L := L.2
  have b₁ := isHolderBound_of_parts (D := D) hg.re₁ hg.im₁ (fun ζ hζ => ⟨(hM ζ hζ).1,
    (hM ζ hζ).2.1⟩) hM0
  have b₂ := isHolderBound_of_parts (D := D) hg.re₂ hg.im₂ (fun ζ hζ => ⟨(hM ζ hζ).2.2.1,
    (hM ζ hζ).2.2.2⟩) hM0
  have sr : HolderOnWith (L + L) ν (fun ζ => 𝔈 (reF (fun ζ => g₁ ζ - g₂ ζ) ζ)) D.boundary := by
    simpa only [reF, map_sub] using holderOnWith_sub' hg.re₁ hg.re₂
  have si : HolderOnWith (L + L) ν (fun ζ => 𝔈 (imF (fun ζ => g₁ ζ - g₂ ζ) ζ)) D.boundary := by
    simpa only [imF, map_sub] using holderOnWith_sub' hg.im₁ hg.im₂
  have ar : HolderOnWith (L + L) ν (fun ζ => 𝔈 (reF (fun ζ => g₁ ζ + g₂ ζ) ζ)) D.boundary := by
    simpa only [reF, map_add] using holderOnWith_add' hg.re₁ hg.re₂
  have ai : HolderOnWith (L + L) ν (fun ζ => 𝔈 (imF (fun ζ => g₁ ζ + g₂ ζ) ζ)) D.boundary := by
    simpa only [imF, map_add] using holderOnWith_add' hg.im₁ hg.im₂
  have sM : ∀ ζ ∈ D.boundary, ‖𝔈 (reF (fun ζ => g₁ ζ - g₂ ζ) ζ)‖ ≤ M + M ∧
      ‖𝔈 (imF (fun ζ => g₁ ζ - g₂ ζ) ζ)‖ ≤ M + M := fun ζ hζ => by
    obtain ⟨m₁, m₂, m₃, m₄⟩ := hM ζ hζ
    simp only [reF, imF, map_sub] at m₁ m₂ m₃ m₄ ⊢
    exact ⟨(norm_sub_le _ _).trans (add_le_add m₁ m₃), (norm_sub_le _ _).trans (add_le_add m₂ m₄)⟩
  have aM : ∀ ζ ∈ D.boundary, ‖𝔈 (reF (fun ζ => g₁ ζ + g₂ ζ) ζ)‖ ≤ M + M ∧
      ‖𝔈 (imF (fun ζ => g₁ ζ + g₂ ζ) ζ)‖ ≤ M + M := fun ζ hζ => by
    obtain ⟨m₁, m₂, m₃, m₄⟩ := hM ζ hζ
    simp only [reF, imF, map_add] at m₁ m₂ m₃ m₄ ⊢
    exact ⟨(norm_add_le _ _).trans (add_le_add m₁ m₃), (norm_add_le _ _).trans (add_le_add m₂ m₄)⟩
  have HX := isHolderBound_cplxHilbert hC₁ sr si sM (by linarith)
  have HY := isHolderBound_cplxTwistedHilbert hC₂ ar ai aM (by linarith)
  have X := (b₁.sub b₂).add HX
  have X' := (b₁.sub b₂).neg.add HX
  have Y := (b₁.add b₂).add HY
  have Y' := (b₁.add b₂).neg.add HY
  have hK : ∀ K, K = 2 * ‖c / 2‖ * (2 * h * (2 * (M + ↑L) + 2 * (M + ↑L) +
      2 * (1 + ↑C₁) * (M + M + ↑(L + L))) + 2 * h * (2 * (M + ↑L) + 2 * (M + ↑L) +
      2 * ↑C₂ * (M + M + ↑(L + L)))) → K ≤ C * (M + L) := fun K hK => by
    rw [hK]; push_cast; simp only [C]; ring_nf; exact le_refl _
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ((X.smul (2 : ℂ)⁻¹).add (Y.smul (2 : ℂ)⁻¹)).smul (c / 2) |>.mono (hK _ rfl)
  · exact ((X.smul (2 : ℂ)⁻¹).neg.add (Y.smul (2 : ℂ)⁻¹)).smul (c / 2) |>.mono (hK _ rfl)
  · exact ((X'.smul (2 : ℂ)⁻¹).add (Y'.smul (2 : ℂ)⁻¹)).smul (c / 2) |>.mono (hK _ rfl)
  · exact ((X'.smul (2 : ℂ)⁻¹).neg.add (Y'.smul (2 : ℂ)⁻¹)).smul (c / 2) |>.mono (hK _ rfl)

/-- **[ABBDeSS12b, Theorems 3–4] on `C^{0,ν}(S)`, the unit sphere, `0 < ν < 1`**: for
`G₁₂ ∈ C^{0,ν}(S)` both entries of `P^±[G₁₂]` are `ν`-Hölder and bounded on `S` with constant
`C‖G₁₂‖`: `P^±` are bounded on `C^{0,ν}(S)`. -/
theorem exists_isHolderBound_matCauchyPlus_sphereHolder (hν : 0 < ν) (hν1 : ν < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : SphereHolder n ν,
      IsHolderBound (unitBallDomain _) ν (C * ‖f‖)
        (fun ξ => (matCauchyPlus (unitBallDomain _) (sphereRow f).1 (sphereRow f).2 ξ).1) ∧
      IsHolderBound (unitBallDomain _) ν (C * ‖f‖)
        (fun ξ => (matCauchyPlus (unitBallDomain _) (sphereRow f).1 (sphereRow f).2 ξ).2) ∧
      IsHolderBound (unitBallDomain _) ν (C * ‖f‖)
        (fun ξ => (matCauchyMinus (unitBallDomain _) (sphereRow f).1 (sphereRow f).2 ξ).1) ∧
      IsHolderBound (unitBallDomain _) ν (C * ‖f‖)
        (fun ξ => (matCauchyMinus (unitBallDomain _) (sphereRow f).1 (sphereRow f).2 ξ).2) := by
  obtain ⟨K, hK⟩ := exists_isHolderPair_sphereRow_le (n := n) (ν := ν)
  obtain ⟨C, hC0, hC⟩ := exists_isHolderBound_matCauchyPlus (unitBallDomain (n + 1 + n + 1)) hν hν1
  have hK0 : (0 : ℝ) ≤ K := K.2
  refine ⟨C * (2 * K), by positivity, fun f => ?_⟩
  obtain ⟨hp, hb⟩ := hK f
  have e : C * ((K : ℝ) * ‖f‖ + ↑(K * ‖f‖₊)) = C * (2 * K) * ‖f‖ := by
    push_cast; ring
  obtain ⟨a, b, c, d⟩ := hC _ _ _ _ (by positivity) hp hb
  rw [e] at a b c d
  exact ⟨a, b, c, d⟩

end Plus

/-! ## Linearity in the density -/

section Linear

variable {D : SmoothDomain (n + 1 + n + 1)} {ν : ℝ≥0}

/-- `u ↦ H[u]` real-linear on `ν`-Hölder densities at boundary points. -/
private theorem hilbert_lincomb (hν : 0 < ν) (hν1 : ν ≤ 1) {u v : 𝔼₂ → ℛ} {L₁ L₂ : ℝ≥0}
    (hu : HolderOnWith L₁ ν (fun ζ => 𝔈 (u ζ)) D.boundary)
    (hv : HolderOnWith L₂ ν (fun ζ => 𝔈 (v ζ)) D.boundary) (a b : ℝ) {ξ : 𝔼₂}
    (hξ : ξ ∈ D.boundary) :
    hypersurfaceHilbert D (fun ζ => a • u ζ + b • v ζ) ξ =
      a • hypersurfaceHilbert D u ξ + b • hypersurfaceHilbert D v ξ := by
  have hau := holderOnWith_clm_comp hu (a • ContinuousLinearMap.id ℝ _)
  have hbv := holderOnWith_clm_comp hv (b • ContinuousLinearMap.id ℝ _)
  simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.coe_id', id_eq,
    ← map_smul] at hau hbv
  rw [hypersurfaceHilbert_add_of_holderOnWith D (by omega) hν hν1 hau hbv hξ,
    hypersurfaceHilbert_smul, hypersurfaceHilbert_smul]

/-- `u ↦ H_s[u]` real-linear on `ν`-Hölder densities at boundary points. -/
private theorem rotHilbert_lincomb (hν : 0 < ν) (hν1 : ν ≤ 1) (s : 𝕊) {u v : 𝔼₂ → ℛ}
    {L₁ L₂ : ℝ≥0} (hu : HolderOnWith L₁ ν (fun ζ => 𝔈 (u ζ)) D.boundary)
    (hv : HolderOnWith L₂ ν (fun ζ => 𝔈 (v ζ)) D.boundary) (a b : ℝ) {ξ : 𝔼₂}
    (hξ : ξ ∈ D.boundary) :
    rotHilbert D s (fun ζ => a • u ζ + b • v ζ) ξ =
      a • rotHilbert D s u ξ + b • rotHilbert D s v ξ := by
  have hu' := holderOnWith_clm_comp hu (spinAdCoord (star s)).toContinuousLinearMap
  have hv' := holderOnWith_clm_comp hv (spinAdCoord (star s)).toContinuousLinearMap
  simp only [ContinuousLinearEquiv.coe_coe, spinAdCoord_apply] at hu' hv'
  simp only [rotHilbert, map_add, map_smul]
  rw [hilbert_lincomb hν hν1 hu' hv' a b hξ, map_add, map_smul, map_smul]

variable (D ν) in
/-- A `ℂ_{2n}`-valued density whose real and imaginary parts are `ν`-Hölder on `∂Γ`. -/
private def IsHolderDensity (g : 𝔼₂ → 𝔸) : Prop :=
  ∃ L : ℝ≥0, HolderOnWith L ν (fun ζ => 𝔈 (reF g ζ)) D.boundary ∧
    HolderOnWith L ν (fun ζ => 𝔈 (imF g ζ)) D.boundary

private theorem IsHolderDensity.add {g h : 𝔼₂ → 𝔸} (hg : IsHolderDensity D ν g)
    (hh : IsHolderDensity D ν h) : IsHolderDensity D ν (fun ζ => g ζ + h ζ) := by
  obtain ⟨L₁, r₁, i₁⟩ := hg
  obtain ⟨L₂, r₂, i₂⟩ := hh
  refine ⟨L₁ + L₂, ?_, ?_⟩
  · simpa only [reF, map_add] using holderOnWith_add' r₁ r₂
  · simpa only [imF, map_add] using holderOnWith_add' i₁ i₂

private theorem IsHolderDensity.sub {g h : 𝔼₂ → 𝔸} (hg : IsHolderDensity D ν g)
    (hh : IsHolderDensity D ν h) : IsHolderDensity D ν (fun ζ => g ζ - h ζ) := by
  obtain ⟨L₁, r₁, i₁⟩ := hg
  obtain ⟨L₂, r₂, i₂⟩ := hh
  refine ⟨L₁ + L₂, ?_, ?_⟩
  · simpa only [reF, map_sub] using holderOnWith_sub' r₁ r₂
  · simpa only [imF, map_sub] using holderOnWith_sub' i₁ i₂

/-- A real-linear operator on real densities, extended to `ℂ_{2n}`-valued ones part by part, is
complex-linear. -/
private theorem cplx_op_add_smul {Φ : (𝔼₂ → ℛ) → 𝔼₂ → ℛ} {ξ : 𝔼₂}
    (hΦ : ∀ (u v : 𝔼₂ → ℛ) (L₁ L₂ : ℝ≥0), HolderOnWith L₁ ν (fun ζ => 𝔈 (u ζ)) D.boundary →
      HolderOnWith L₂ ν (fun ζ => 𝔈 (v ζ)) D.boundary → ∀ a b : ℝ,
      Φ (fun ζ => a • u ζ + b • v ζ) ξ = a • Φ u ξ + b • Φ v ξ)
    {g h : 𝔼₂ → 𝔸} (hg : IsHolderDensity D ν g) (hh : IsHolderDensity D ν h) (z : ℂ) :
    cplx (Φ (reF (fun ζ => g ζ + z • h ζ)) ξ) (Φ (imF (fun ζ => g ζ + z • h ζ)) ξ) =
      cplx (Φ (reF g) ξ) (Φ (imF g) ξ) + z • cplx (Φ (reF h) ξ) (Φ (imF h) ξ) := by
  obtain ⟨L₁, r₁, i₁⟩ := hg
  obtain ⟨L₂, r₂, i₂⟩ := hh
  -- the parts of `h`, recombined
  have hr : reF (fun ζ => g ζ + z • h ζ) =
      fun ζ => (1 : ℝ) • reF g ζ + (1 : ℝ) • (z.re • reF h ζ + (-z.im) • imF h ζ) := by
    funext ζ; simp only [reF, imF, map_add, complexifyRe_smul, one_smul, neg_smul, sub_eq_add_neg]
  have hi : imF (fun ζ => g ζ + z • h ζ) =
      fun ζ => (1 : ℝ) • imF g ζ + (1 : ℝ) • (z.re • imF h ζ + z.im • reF h ζ) := by
    funext ζ; simp only [reF, imF, map_add, complexifyIm_smul, one_smul]
  have hcr := holderOnWith_add' (holderOnWith_clm_comp r₂ (z.re • ContinuousLinearMap.id ℝ _))
    (holderOnWith_clm_comp i₂ ((-z.im) • ContinuousLinearMap.id ℝ _))
  have hci := holderOnWith_add' (holderOnWith_clm_comp i₂ (z.re • ContinuousLinearMap.id ℝ _))
    (holderOnWith_clm_comp r₂ (z.im • ContinuousLinearMap.id ℝ _))
  simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.coe_id', id_eq, ← map_smul,
    ← map_add] at hcr hci
  rw [hr, hi, hΦ _ _ _ _ r₁ hcr, hΦ _ _ _ _ i₁ hci, hΦ _ _ _ _ r₂ i₂, hΦ _ _ _ _ i₂ r₂,
    smul_cplx, cplx_add_cplx]
  simp only [one_smul, neg_smul, sub_eq_add_neg]

/-- **`H` on `ℂ_{2n}`-valued densities is complex-linear** on `ν`-Hölder densities. -/
private theorem cplxHilbert_add_smul (hν : 0 < ν) (hν1 : ν ≤ 1) {g h : 𝔼₂ → 𝔸}
    (hg : IsHolderDensity D ν g) (hh : IsHolderDensity D ν h) (z : ℂ) {ξ : 𝔼₂}
    (hξ : ξ ∈ D.boundary) :
    cplxHilbert D (fun ζ => g ζ + z • h ζ) ξ = cplxHilbert D g ξ + z • cplxHilbert D h ξ :=
  cplx_op_add_smul (fun _ _ _ _ hu hv a b => hilbert_lincomb hν hν1 hu hv a b hξ) hg hh z

/-- **`H|` on `ℂ_{2n}`-valued densities is complex-linear** on `ν`-Hölder densities. -/
private theorem cplxTwistedHilbert_add_smul (hν : 0 < ν) (hν1 : ν ≤ 1) {g h : 𝔼₂ → 𝔸}
    (hg : IsHolderDensity D ν g) (hh : IsHolderDensity D ν h) (z : ℂ) {ξ : 𝔼₂}
    (hξ : ξ ∈ D.boundary) :
    cplxTwistedHilbert D (fun ζ => g ζ + z • h ζ) ξ =
      cplxTwistedHilbert D g ξ + z • cplxTwistedHilbert D h ξ :=
  cplx_op_add_smul (fun _ _ _ _ hu hv a b => rotHilbert_lincomb hν hν1 (sJSpin n) hu hv a b hξ)
    hg hh z

/-- **`P^±` are complex-linear in the density** on `ν`-Hölder densities, at boundary points. -/
private theorem matCauchyPlus_add_smul (hν : 0 < ν) (hν1 : ν ≤ 1) {g₁ g₂ h₁ h₂ : 𝔼₂ → 𝔸}
    (hg₁ : IsHolderDensity D ν g₁) (hg₂ : IsHolderDensity D ν g₂)
    (hh₁ : IsHolderDensity D ν h₁) (hh₂ : IsHolderDensity D ν h₂) (z : ℂ) {ξ : 𝔼₂}
    (hξ : ξ ∈ D.boundary) :
    matCauchyPlus D (fun ζ => g₁ ζ + z • h₁ ζ) (fun ζ => g₂ ζ + z • h₂ ζ) ξ =
        matCauchyPlus D g₁ g₂ ξ + z • matCauchyPlus D h₁ h₂ ξ ∧
      matCauchyMinus D (fun ζ => g₁ ζ + z • h₁ ζ) (fun ζ => g₂ ζ + z • h₂ ζ) ξ =
        matCauchyMinus D g₁ g₂ ξ + z • matCauchyMinus D h₁ h₂ ξ := by
  have e₁ : (fun ζ => g₁ ζ + z • h₁ ζ - (g₂ ζ + z • h₂ ζ)) =
      fun ζ => (g₁ ζ - g₂ ζ) + z • (h₁ ζ - h₂ ζ) := funext fun _ => by rw [smul_sub]; abel
  have e₂ : (fun ζ => g₁ ζ + z • h₁ ζ + (g₂ ζ + z • h₂ ζ)) =
      fun ζ => (g₁ ζ + g₂ ζ) + z • (h₁ ζ + h₂ ζ) := funext fun _ => by rw [smul_add]; abel
  have H₁ := cplxHilbert_add_smul hν hν1 (hg₁.sub hg₂) (hh₁.sub hh₂) z hξ
  have H₂ := cplxTwistedHilbert_add_smul hν hν1 (hg₁.add hg₂) (hh₁.add hh₂) z hξ
  simp only [matCauchyPlus, matCauchyMinus, e₁, e₂, H₁, H₂]
  constructor <;> refine Prod.ext ?_ ?_ <;>
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd] <;> module

end Linear

/-! ## `P^±` and `H_Γ` as operators on `C^{0,ν}(S)` -/

section Operators

variable {ν : ℝ≥0}

local notation "𝔹" => unitBallDomain (n + 1 + n + 1)
local notation "𝕊ₛ" => Metric.sphere (0 : 𝔼₂) 1

private theorem circRow_add_smul (x y : CircVal (n + 1 + n + 1)) (z : ℂ) :
    circRow (x + z • y) = circRow x + z • circRow y := by
  simp only [circRow, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, map_add, map_smul,
    Prod.mk_add_mk, Prod.smul_mk]
  refine Prod.ext ?_ ?_ <;> dsimp only <;> module

/-- The diagonal coordinates are complex-linear. -/
theorem circDiag_add_smul (a b : 𝔸 × 𝔸) (z : ℂ) :
    circDiag (a + z • b) = circDiag a + z • circDiag b := by
  obtain ⟨a₁, a₂⟩ := a
  obtain ⟨b₁, b₂⟩ := b
  refine Prod.ext ?_ ?_
  · change CliffordOpAlg.equiv _ (a₁ + z • b₁ + (a₂ + z • b₂)) =
      CliffordOpAlg.equiv _ (a₁ + a₂) + z • CliffordOpAlg.equiv _ (b₁ + b₂)
    rw [← map_smul, ← map_add]; congr 1; module
  · change CliffordOpAlg.equiv _ (a₁ + z • b₁ - (a₂ + z • b₂)) =
      CliffordOpAlg.equiv _ (a₁ - a₂) + z • CliffordOpAlg.equiv _ (b₁ - b₂)
    rw [← map_smul, ← map_add]; congr 1; module

private theorem circDiag_sub (a b : 𝔸 × 𝔸) : circDiag (a - b) = circDiag a - circDiag b := by
  have h := circDiag_add_smul a b (-1)
  simp only [neg_one_smul, ← sub_eq_add_neg] at h
  exact h

/-- The first row of `G₁₂ ∈ C^{0,ν}(S)` is complex-linear in `G₁₂`. -/
theorem sphereRow_add_smul (f g : SphereHolder n ν) (z : ℂ) :
    (sphereRow (f + z • g)).1 = (fun ζ => (sphereRow f).1 ζ + z • (sphereRow g).1 ζ) ∧
      (sphereRow (f + z • g)).2 = (fun ζ => (sphereRow f).2 ζ + z • (sphereRow g).2 ζ) := by
  have h : ∀ U, SphereHolder.row (f + z • g) U = SphereHolder.row f U + z • SphereHolder.row g U :=
    fun U => by
      rw [SphereHolder.row, SphereHolder.row, SphereHolder.row, HolderSpace.add_apply,
        HolderSpace.smul_apply, circRow_add_smul]
  constructor <;> funext ζ <;> simp only [sphereRow, sphereExtend] <;> split_ifs <;>
    simp [h]

private theorem isHolderDensity_sphereRow (f : SphereHolder n ν) :
    IsHolderDensity 𝔹 ν (sphereRow f).1 ∧ IsHolderDensity 𝔹 ν (sphereRow f).2 := by
  obtain ⟨L, h⟩ := exists_isHolderPair_sphereRow f
  exact ⟨⟨L, h.re₁, h.im₁⟩, ⟨L, h.re₂, h.im₂⟩⟩

/-- The boundary values `P(G₁₂)` on `S` in diagonal coordinates, for `P = P^±`. -/
def sphereBV (P : (𝔼₂ → 𝔸) → (𝔼₂ → 𝔸) → 𝔼₂ → 𝔸 × 𝔸) (f : SphereHolder n ν) (U : 𝕊ₛ) :
    CircVal (n + 1 + n + 1) :=
  circDiag (P (sphereRow f).1 (sphereRow f).2 U)

private theorem mem_boundary (U : 𝕊ₛ) : (U : 𝔼₂) ∈ (unitBallDomain (n + 1 + n + 1)).boundary := by
  rw [boundary_unitBallDomain]; exact U.2

/-- `P^±` on `S` are complex-linear in `G₁₂ ∈ C^{0,ν}(S)`. -/
theorem sphereBV_add_smul (hν : 0 < ν) (hν1 : ν ≤ 1) (f g : SphereHolder n ν) (z : ℂ)
    (U : 𝕊ₛ) :
    sphereBV (matCauchyPlus 𝔹) (f + z • g) U =
        sphereBV (matCauchyPlus 𝔹) f U + z • sphereBV (matCauchyPlus 𝔹) g U ∧
      sphereBV (matCauchyMinus 𝔹) (f + z • g) U =
        sphereBV (matCauchyMinus 𝔹) f U + z • sphereBV (matCauchyMinus 𝔹) g U := by
  obtain ⟨e₁, e₂⟩ := sphereRow_add_smul f g z
  obtain ⟨hf₁, hf₂⟩ := isHolderDensity_sphereRow f
  obtain ⟨hg₁, hg₂⟩ := isHolderDensity_sphereRow g
  obtain ⟨p, m⟩ := matCauchyPlus_add_smul hν hν1 hf₁ hf₂ hg₁ hg₂ z (mem_boundary U)
  simp only [sphereBV, e₁, e₂, p, m, circDiag_add_smul, and_self]

/-- The Hölder bound of `U ↦ P(G₁₂)(U)`, of any exponent `α`, from the bounds of its entries in
`cnorm`. -/
theorem exists_sphereBV_bound {α : ℝ≥0} {P : (𝔼₂ → 𝔸) → (𝔼₂ → 𝔸) → 𝔼₂ → 𝔸 × 𝔸} {K : ℝ}
    (hK : 0 ≤ K) (hP : ∀ f : SphereHolder n ν,
      IsHolderBound 𝔹 α (K * ‖f‖) (fun ξ => (P (sphereRow f).1 (sphereRow f).2 ξ).1) ∧
      IsHolderBound 𝔹 α (K * ‖f‖) (fun ξ => (P (sphereRow f).1 (sphereRow f).2 ξ).2)) :
    ∃ C : ℝ≥0, ∀ f : SphereHolder n ν, HolderWith (C * ‖f‖₊) α (sphereBV P f) ∧
      ∀ U, ‖sphereBV P f U‖ ≤ C * ‖f‖ := by
  obtain ⟨C₀, hC₀, h₀⟩ := exists_norm_le_coord (n := n)
  have hd : ∀ a : 𝔸 × 𝔸, ‖circDiag a‖ ≤ C₀ * (cnorm a.1 + cnorm a.2) := fun a => by
    rw [circDiag, Prod.norm_mk]
    refine max_le ((h₀ _).trans ?_) ((h₀ _).trans ?_) <;> refine mul_le_mul_of_nonneg_left ?_ hC₀
    exacts [cnorm_add_le _ _, cnorm_sub_le _ _]
  set C' : ℝ≥0 := ⟨2 * C₀ * K, by positivity⟩ with hC'
  have hC'r : (C' : ℝ) = 2 * C₀ * K := rfl
  refine ⟨C', fun f => ⟨holderWith_iff_dist_le.2 fun U V => ?_, fun U => ?_⟩⟩
  · obtain ⟨a₁, -⟩ := (hP f).1 U (mem_boundary U) V (mem_boundary V)
    obtain ⟨a₂, -⟩ := (hP f).2 U (mem_boundary U) V (mem_boundary V)
    have ht : 0 ≤ ‖(U : 𝔼₂) - V‖ ^ (α : ℝ) := by positivity
    rw [dist_eq_norm, sphereBV, sphereBV, ← circDiag_sub, Subtype.dist_eq, dist_eq_norm,
      NNReal.coe_mul, hC'r, coe_nnNorm]
    refine (hd _).trans ?_
    rw [Prod.fst_sub, Prod.snd_sub]
    have := mul_le_mul_of_nonneg_left (add_le_add a₁ a₂) hC₀
    nlinarith
  · obtain ⟨-, b₁⟩ := (hP f).1 U (mem_boundary U) U (mem_boundary U)
    obtain ⟨-, b₂⟩ := (hP f).2 U (mem_boundary U) U (mem_boundary U)
    refine (hd _).trans ?_
    rw [hC'r]
    have := mul_le_mul_of_nonneg_left (add_le_add b₁ b₂) hC₀
    nlinarith

/-- The operator `G₁₂ ↦ P(G₁₂)` on `C^{0,ν}(S)` from the bound and the linearity. -/
def sphereBVOp (hν : 0 < ν) (P : (𝔼₂ → 𝔸) → (𝔼₂ → 𝔸) → 𝔼₂ → 𝔸 × 𝔸) (C : ℝ≥0)
    (hC : ∀ f : SphereHolder n ν, HolderWith (C * ‖f‖₊) ν (sphereBV P f) ∧
      ∀ U, ‖sphereBV P f U‖ ≤ C * ‖f‖)
    (hlin : ∀ (f g : SphereHolder n ν) (z : ℂ) U,
      sphereBV P (f + z • g) U = sphereBV P f U + z • sphereBV P g U) :
    SphereHolder n ν →L[ℂ] SphereHolder n ν :=
  LinearMap.mkContinuous
    { toFun := fun f => HolderSpace.ofHolderWith hν (sphereBV P f) (hC f).1
      map_add' := fun f g => HolderSpace.ext fun U => by
        have h := hlin f g 1 U
        rw [one_smul, one_smul] at h
        exact h
      map_smul' := fun z f => HolderSpace.ext fun U => by
        have h0 : sphereBV P (0 : SphereHolder n ν) U = 0 := by
          have h := hlin (0 : SphereHolder n ν) 0 1 U
          rw [one_smul, add_zero, one_smul] at h
          simpa using h
        have h := hlin (0 : SphereHolder n ν) f z U
        rw [zero_add, h0, zero_add] at h
        rw [RingHom.id_apply, HolderSpace.smul_apply]
        exact h }
    (2 * C) fun f => by
      refine (HolderSpace.norm_le_of_holderWith _ (by positivity) (hC f).2 (hC f).1).trans ?_
      simp only [NNReal.coe_mul, coe_nnNorm]
      linarith

/-- `P⁺` on `S` is `ν`-Hölder and bounded with constant `C‖G₁₂‖`, in the norm of `CircVal`. -/
theorem exists_sphereBV_plus_bound (hν : 0 < ν) (hν1 : ν < 1) :
    ∃ C : ℝ≥0, ∀ f : SphereHolder n ν,
      HolderWith (C * ‖f‖₊) ν (sphereBV (matCauchyPlus 𝔹) f) ∧
        ∀ U, ‖sphereBV (matCauchyPlus 𝔹) f U‖ ≤ C * ‖f‖ := by
  obtain ⟨K, hK, h⟩ := exists_isHolderBound_matCauchyPlus_sphereHolder (n := n) hν hν1
  exact exists_sphereBV_bound hK fun f => ⟨(h f).1, (h f).2.1⟩

/-- `P⁻` on `S` is `ν`-Hölder and bounded with constant `C‖G₁₂‖`, in the norm of `CircVal`. -/
theorem exists_sphereBV_minus_bound (hν : 0 < ν) (hν1 : ν < 1) :
    ∃ C : ℝ≥0, ∀ f : SphereHolder n ν,
      HolderWith (C * ‖f‖₊) ν (sphereBV (matCauchyMinus 𝔹) f) ∧
        ∀ U, ‖sphereBV (matCauchyMinus 𝔹) f U‖ ≤ C * ‖f‖ := by
  obtain ⟨K, hK, h⟩ := exists_isHolderBound_matCauchyPlus_sphereHolder (n := n) hν hν1
  exact exists_sphereBV_bound hK fun f => ⟨(h f).2.2.1, (h f).2.2.2⟩

/-- **`P⁺` on `C^{0,ν}(S)`** ([ABBDeSS12b, Theorems 3–4], `0 < ν < 1`): the interior boundary value
of the Hermitean Cauchy integral, a continuous linear operator. -/
def sphereHolderPPlus (hν : 0 < ν) (hν1 : ν < 1) : SphereHolder n ν →L[ℂ] SphereHolder n ν :=
  sphereBVOp hν _ _ (exists_sphereBV_plus_bound hν hν1).choose_spec
    fun f g z U => (sphereBV_add_smul hν hν1.le f g z U).1

/-- **`P⁻` on `C^{0,ν}(S)`**: the exterior boundary value of the Hermitean Cauchy integral, a
continuous linear operator. -/
def sphereHolderPMinus (hν : 0 < ν) (hν1 : ν < 1) : SphereHolder n ν →L[ℂ] SphereHolder n ν :=
  sphereBVOp hν _ _ (exists_sphereBV_minus_bound hν hν1).choose_spec
    fun f g z U => (sphereBV_add_smul hν hν1.le f g z U).2

/-- The first row of `P⁺[G₁₂]` at `U ∈ S` is the boundary value `matCauchyPlus` of the first row of
`G₁₂`. -/
theorem row_sphereHolderPPlus (hν : 0 < ν) (hν1 : ν < 1) (f : SphereHolder n ν) (U : 𝕊ₛ) :
    SphereHolder.row (sphereHolderPPlus hν hν1 f) U =
      matCauchyPlus 𝔹 (sphereRow f).1 (sphereRow f).2 U := by
  change circRow (sphereBV (matCauchyPlus 𝔹) f U) = _
  exact circRow_circDiag _

/-- The first row of `P⁻[G₁₂]` at `U ∈ S`. -/
theorem row_sphereHolderPMinus (hν : 0 < ν) (hν1 : ν < 1) (f : SphereHolder n ν) (U : 𝕊ₛ) :
    SphereHolder.row (sphereHolderPMinus hν hν1 f) U =
      matCauchyMinus 𝔹 (sphereRow f).1 (sphereRow f).2 U := by
  change circRow (sphereBV (matCauchyMinus 𝔹) f U) = _
  exact circRow_circDiag _

/-- **The jump on `C^{0,ν}(S)`**: `P⁺ − P⁻ = c I`. -/
theorem sphereHolderPPlus_sub_sphereHolderPMinus (hν : 0 < ν) (hν1 : ν < 1)
    (f : SphereHolder n ν) :
    sphereHolderPPlus hν hν1 f - sphereHolderPMinus hν hν1 f = hermConst n • f := by
  refine SphereHolder.row_injective (funext fun U => ?_)
  have hsub : ∀ x y : CircVal (n + 1 + n + 1), circRow (x - y) = circRow x - circRow y :=
    fun x y => by
      have h := circRow_add_smul x y (-1)
      simp only [neg_one_smul, ← sub_eq_add_neg] at h
      exact h
  have hsmul : ∀ x : CircVal (n + 1 + n + 1), circRow (hermConst n • x) =
      hermConst n • circRow x := fun x => by
    have h := circRow_add_smul 0 x (hermConst n)
    rw [zero_add, show circRow (0 : CircVal (n + 1 + n + 1)) = 0 by simp [circRow], zero_add] at h
    exact h
  have s : SphereHolder.row (sphereHolderPPlus hν hν1 f - sphereHolderPMinus hν hν1 f) U =
      SphereHolder.row (sphereHolderPPlus hν hν1 f) U -
        SphereHolder.row (sphereHolderPMinus hν hν1 f) U := by
    rw [SphereHolder.row, HolderSpace.sub_apply, hsub]; rfl
  have e : SphereHolder.row (hermConst n • f) U = hermConst n • SphereHolder.row f U := by
    rw [SphereHolder.row, HolderSpace.smul_apply, hsmul]; rfl
  rw [s, e, row_sphereHolderPPlus, row_sphereHolderPMinus, matCauchyPlus_sub_matCauchyMinus]
  simp only [sphereRow, sphereExtend_coe]
  rfl

/-- **The Hermitean Hilbert transform on `C^{0,ν}(S)`**, `H_Γ = 2c⁻¹P⁺ − I`, a continuous linear
operator. -/
def sphereHolderHilbert (hν : 0 < ν) (hν1 : ν < 1) : SphereHolder n ν →L[ℂ] SphereHolder n ν :=
  (2 / hermConst n) • sphereHolderPPlus hν hν1 - ContinuousLinearMap.id ℂ _

/-- `H_Γ G₁₂ = 2c⁻¹P⁺G₁₂ − G₁₂`. -/
private theorem sphereHolderHilbert_apply (hν : 0 < ν) (hν1 : ν < 1) (f : SphereHolder n ν) :
    sphereHolderHilbert hν hν1 f = (2 / hermConst n) • sphereHolderPPlus hν hν1 f - f := rfl

/-- `P⁺ = c(½I + ½H_Γ)` by the definition of `H_Γ`, and `P⁻ = c(−½I + ½H_Γ)` by the jump. -/
theorem sphereHolderPPlus_eq (hν : 0 < ν) (hν1 : ν < 1) (f : SphereHolder n ν) :
    sphereHolderPPlus hν hν1 f =
        hermConst n • ((1 / 2 : ℂ) • f + (1 / 2 : ℂ) • sphereHolderHilbert hν hν1 f) ∧
      sphereHolderPMinus hν hν1 f =
        hermConst n • (-(1 / 2 : ℂ) • f + (1 / 2 : ℂ) • sphereHolderHilbert hν hν1 f) := by
  have hc := hermConst_ne_zero (n := n)
  have hj := sphereHolderPPlus_sub_sphereHolderPMinus hν hν1 f
  have hp : hermConst n • ((1 / 2 : ℂ) • f + (1 / 2 : ℂ) • sphereHolderHilbert hν hν1 f) =
      sphereHolderPPlus hν hν1 f := by
    have h1 : hermConst n * (1 / 2) * (2 / hermConst n) = 1 := by field_simp
    rw [sphereHolderHilbert_apply]
    linear_combination (norm := module) h1 • sphereHolderPPlus hν hν1 f
  have hm : sphereHolderPMinus hν hν1 f = sphereHolderPPlus hν hν1 f - hermConst n • f := by
    rw [← hj]; abel
  refine ⟨hp.symm, ?_⟩
  rw [hm, ← hp]
  module

end Operators

end CliffordAnalysis
