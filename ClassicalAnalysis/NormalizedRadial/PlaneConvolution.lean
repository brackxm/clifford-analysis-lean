/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.NormalizedRadial.Convolution
public import ClassicalAnalysis.Fourier.FourierMultiplierL2

/-!
# `T*_λ`, `U*_λ` and the Riesz transforms in the plane

[BDKD06c] restates [BDKDE04]'s convolutions of `T*_λ`, `U*_λ` and [BDKDE05b]'s Riesz transforms at
`m = 2`.  Here, on `ℝ²`:

* `convConst_plane` — `c(λ, μ) = π Γ(−(λ + μ)/2 − 1)/(Γ(−λ/2)Γ(−μ/2))`;
  `isTemperedConvolutionSum_uStar_uStar_plane` — **`∑ⱼ U*_{λ,j} ∗ U*_{μ,j} = 2π/(λ + μ + 2)
  c(λ − 1, μ − 1)T*_{λ+μ+2}`**, the scalar part of `U*_λ ∗ U*_μ` in `ℝ_{2,0}` (`eⱼ² = 1`);
  `not_isTemperedConvolutionSum_uStar_uStar_plane_printed` — the sign `−2π` (that of `Cl_{0,m}`,
  `eⱼ² = −1`) fails at `λ = −3`, `μ = −1`.
* `rieszTransformL2_toLp_plane` — `R_j = (1/2π) Pv (xⱼ − uⱼ)/|x − u|³ ∗`.
* `tStar_plane_neg_four` — `T*_{−4} = −¼Δδ`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Real Module MeasureTheory
open scoped SchwartzMap FourierTransform Laplacian

namespace ClassicalAnalysis

local notation "E2" => EuclideanSpace ℝ (Fin 2)

/-- **`c(λ, μ) = π Γ(−(λ + μ)/2 − 1)/(Γ(−λ/2)Γ(−μ/2))`**, the constant of [BDKDE04] at `m = 2`. -/
theorem convConst_plane (α β : ℂ) :
    convConst E2 α β = (π : ℂ) * Complex.Gamma (-(α + β) / 2 - 1) * (Complex.Gamma (-α / 2))⁻¹ *
      (Complex.Gamma (-β / 2))⁻¹ := by
  rw [convConst, finrank_euclideanSpace_fin, Nat.cast_ofNat, show ((2 : ℂ) / 2) = 1 by norm_num,
    Complex.cpow_one, show -(α + β + 2) / 2 = -(α + β) / 2 - 1 by ring]

/-- `−π^{2}Γ(−(α + β + 2)/2)/(Γ((1 − α)/2)Γ((1 − β)/2)) = 2π/(α + β + 2) c(α − 1, β − 1)`. -/
theorem neg_convConstUU_plane {α β : ℂ} (h : α + β + 2 ≠ 0) :
    -convConstUU E2 α β = 2 * π / (α + β + 2) * convConst E2 (α - 1) (β - 1) := by
  rw [convConstUU, convConst, finrank_euclideanSpace_fin]
  have hz : -(α - 1 + (β - 1) + ((2 : ℕ) : ℂ)) / 2 = -(α + β + ((2 : ℕ) : ℂ)) / 2 + 1 := by
    push_cast; ring
  rw [hz, Complex.Gamma_add_one _ (by intro h0; apply h; linear_combination -2 * h0)]
  have h1 : -(α - 1) / 2 = (1 - α) / 2 := by ring
  have h2 : -(β - 1) / 2 = (1 - β) / 2 := by ring
  rw [h1, h2]
  have hpi : (π : ℂ) ^ (((2 : ℕ) : ℂ) / 2 + 1) = π * π := by
    rw [show ((2 : ℕ) : ℂ) / 2 + 1 = 2 by norm_num, Complex.cpow_two, sq]
  have hpi' : (π : ℂ) ^ (((2 : ℕ) : ℂ) / 2) = π := by norm_num
  rw [hpi, hpi']
  push_cast at h ⊢
  field_simp

/-- **`∑ⱼ U*_{λ,j} ∗ U*_{μ,j} = 2π/(λ + μ + 2) c(λ − 1, μ − 1)T*_{λ+μ+2}`** on `ℝ²`, a genuine
convolution on [BDKDE06]'s region `Ω`: the scalar part `∑ⱼ eⱼ²U*_{λ,j} ∗ U*_{μ,j}` of
`U*_λ ∗ U*_μ` in `ℝ_{2,0}`. -/
theorem isTemperedConvolutionSum_uStar_uStar_plane {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E2) {α β : ℂ} (h : (α + 1, β + 1) ∈ convOmegaSet 2)
    (hdef : ∀ n : ℕ, α + β + 2 ≠ 2 * n) :
    IsTemperedConvolutionSum (fun i => uStar E2 (b i) α) (fun i => uStar E2 (b i) β)
      ((2 * π / (α + β + 2) * convConst E2 (α - 1) (β - 1)) • tStar E2 (α + β + 2)) := by
  have hd : finrank ℝ E2 = 2 := finrank_euclideanSpace_fin
  have h0 : α + β + 2 ≠ 0 := by simpa using hdef 0
  rw [← neg_convConstUU_plane h0]
  have := isTemperedConvolutionSum_uStar_uStar_of_mem b (by rwa [hd])
    (fun n => by rw [hd]; exact_mod_cast hdef n)
  rwa [hd, Nat.cast_ofNat] at this

theorem tStar_plane_neg_two_ne_zero : tStar E2 (-2) ≠ 0 := by
  obtain ⟨φ, hφ⟩ : ∃ φ : 𝓢(E2, ℂ), φ 0 = 1 := ⟨bumpSchwartz _ 0, bumpSchwartz_self 0⟩
  intro h0
  have h := tStar_neg_finrank_sub_two_mul (V := E2) 0 φ
  rw [finrank_euclideanSpace_fin] at h
  norm_num [hφ] at h
  rw [h0] at h
  simp at h
  exact Real.pi_ne_zero (by exact_mod_cast h.symm)

/-- **[BDKD06c, Proposition 3.5 (iii)], as printed, fails**: `U*_{λ,0} ∗ U*_{μ,0} =
−2π/(λ + μ + 2) c(λ − 1, μ − 1)T*_{λ+μ+2,0}` has the sign of `Cl_{0,m}`; in `ℝ_{2,0}` the scalar
part is `+2π/(λ + μ + 2) c(λ − 1, μ − 1)T*` (`isTemperedConvolutionSum_uStar_uStar_plane`), and at
`λ = −3`, `μ = −1` the constant is `−π² ≠ 0`, `T*_{−2} = πδ ≠ 0`. -/
theorem not_isTemperedConvolutionSum_uStar_uStar_plane_printed {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E2) :
    ¬ IsTemperedConvolutionSum (fun i => uStar E2 (b i) (-3)) (fun i => uStar E2 (b i) (-1))
      ((-(2 * π) / (-3 + -1 + 2) * convConst E2 (-3 - 1) (-1 - 1)) • tStar E2 (-3 + -1 + 2)) := by
  intro hp
  obtain ⟨φ₀, hφ₀⟩ : ∃ φ : 𝓢(E2, ℂ), φ 0 = 1 := ⟨bumpSchwartz _ 0, bumpSchwartz_self 0⟩
  have hmem : ((-3 : ℂ) + 1, (-1 : ℂ) + 1) ∈ convOmegaSet 2 :=
    Or.inl (Or.inl (Or.inr (Or.inl ⟨0, by norm_num⟩)))
  have ht := isTemperedConvolutionSum_uStar_uStar_plane b hmem (fun n h => by
    have := congrArg Complex.re h; simp at this; linarith [n.cast_nonneg (α := ℝ)])
  have hu := congrArg (fun T : 𝓢'(E2, ℂ) => T φ₀) (ht.unique hp)
  have hc : convConst E2 (-3 - 1) (-1 - 1) = π := by
    rw [convConst_plane, show (-(-3 - 1 + (-1 - 1)) / 2 - 1 : ℂ) = 2 by norm_num,
      show (-(-3 - 1) / 2 : ℂ) = 2 by norm_num, show (-(-1 - 1) / 2 : ℂ) = 1 by norm_num,
      show (2 : ℂ) = 1 + 1 by norm_num, Complex.Gamma_add_one _ one_ne_zero, Complex.Gamma_one]
    simp
  have hT : tStar E2 (-3 + -1 + 2) φ₀ = π := by
    have h := tStar_neg_finrank_sub_two_mul (V := E2) 0 φ₀
    rw [finrank_euclideanSpace_fin] at h
    norm_num [hφ₀] at h
    rw [show (-3 + -1 + 2 : ℂ) = -2 by norm_num, h]
  rw [smul_apply, smul_apply, hT, hc, smul_eq_mul,
    smul_eq_mul] at hu
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have : (π : ℂ) ^ 3 = 0 := by linear_combination (-1 / 2 : ℂ) * hu
  exact hπ (pow_eq_zero_iff (by norm_num) |>.1 this)

/-- **[BDKD06c, Proposition 3.4 (ii)] at `p = 0`, as printed, fails**: with `P₀ = 1`,
`W*_{λ,0} = T*_{λ,0}` (`ωω = 1` in `ℝ_{2,0}`), and `F[W*_{λ,0}] = (λ + 2)/λ W*_{−λ−2,0}` says
`F[T*_{−2}] = 0` at `λ = −2`, while `F[T*_{−2}] = T*_0` and `F[T*_0] = T*_{−2} = πδ ≠ 0`. -/
theorem not_fourier_tStar_plane_printed :
    ¬ ∀ s : ℂ, s ≠ 0 → 𝓕 (tStar E2 s) = ((s + 2) / s) • tStar E2 (-s - 2) := by
  intro h
  have h1 := h (-2) (by norm_num)
  have hF : ∀ s : ℂ, 𝓕 (tStar E2 s) = tStar E2 (-s - 2) := fun s => by
    rw [fourier_tStar, finrank_euclideanSpace_fin, Nat.cast_ofNat]
  have h0 : tStar E2 0 = 0 := by
    rw [hF, show (-(-2 : ℂ) - 2) = 0 by norm_num] at h1
    ext φ
    have := congrArg (fun T : 𝓢'(E2, ℂ) => T φ) h1
    simpa [smul_apply] using this
  apply tStar_plane_neg_two_ne_zero
  have := hF 0
  rw [h0, show (-(0 : ℂ) - 2) = -2 by norm_num] at this
  rw [← this]
  ext φ
  simp

/-- **The Riesz transforms of the plane** `R_j = (1/2π) Pv (xⱼ − uⱼ)/|x − u|³ ∗` on Schwartz
functions, `(1/2π)U*_{−2}` in a direction. -/
theorem rieszTransformL2_toLp_plane (v : E2) (f : 𝓢(E2, ℂ)) :
    (rieszTransformL2 E2 v (f.toLp 2) : E2 → ℂ) =ᵐ[volume] fun y =>
      temperedConvolve ((1 / (2 * π) : ℂ) • uStar E2 v (-2)) f y := by
  have h := rieszTransformL2_toLp v f
  have hc : Real.Gamma ((finrank ℝ E2 + 1) / 2) / π ^ (((finrank ℝ E2 : ℝ) + 1) / 2) =
      1 / (2 * π) := by
    rw [finrank_euclideanSpace_fin]
    norm_num
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq, Real.rpow_add Real.pi_pos, Real.rpow_one, Real.sqrt_eq_rpow]
    have : (0 : ℝ) < π ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos Real.pi_pos _
    field_simp
  rw [hc, finrank_euclideanSpace_fin] at h
  simpa using h

/-- **`T*_{−4} = −¼Δδ`** on `ℝ²`: `⟨T*_{−4}, φ⟩ = −¼(Δφ)(0)`. -/
theorem tStar_plane_neg_four (φ : 𝓢(E2, ℂ)) :
    tStar E2 (-4) φ = -(1 / 4 : ℂ) * ((fun ψ : 𝓢(E2, ℂ) => Δ ψ)^[1] φ) 0 := by
  have h := tStar_neg_finrank_sub_two_mul (V := E2) 1 φ
  rw [finrank_euclideanSpace_fin] at h
  norm_num at h ⊢
  rw [h]

end ClassicalAnalysis
