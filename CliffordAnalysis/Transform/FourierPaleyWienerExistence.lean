/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Transform.FourierSchwartz

/-!
# The existence half of the characterization of `Z_(r)(m; A)`

[BDS82, 30.11, pp. 249–250]. Let `f` be monogenic on `ℝ^{n+1}`, `n ≥ 1`, and `R ≥ 0` such that
for every `ε > 0`, every multi-index `β ∈ ℕⁿ` and every `α ∈ ℕ^{n+1}`

`|x^β ∂^α f(x)| ≤ C e^{(R + ε)|x₀|}`,

`∂^α` along coordinate directions of `ℝ^{n+1}` (`ckCoordPartialWord`, `ckDir`), on the coordinates of
`f`. Then the boundary values `f(0, ·)` lie in `S_(r)(ℝⁿ; A)` (`isRapidlyDecreasing_slice_zero`),
`u = F⁻¹ f(0, ·)` is a test function supported in `|t| ≤ R`, `f = Fu` with `F` the generalized
Fourier transform of 30.8, and `u` is the only continuous function with compact support whose
transform is `f` (`exists_eq_cliffordFourier`). With `cliffordFourier_paleyWiener`
(`Transform/FourierPaleyWiener.lean`) this is the theorem of 30.11.

## The argument

As in the source, `u = F⁻¹ f(0, ·)` exists by the inversion on `S_(r)(ℝⁿ; A)` (30.4,
`Transform/FourierSchwartz.lean`), `Fu = f(0, ·)` there, and the uniqueness of monogenic
extensions (`eq_cliffordFourier`) gives `f = Fu` once `u` has compact support. The support is
not obtained by the source's shift of the integral `∫ Ē(t, x⃗) f(x⃗) dx⃗` to `x₀ = δ` with Cauchy's
theorem, but from an equation in `x₀`: for fixed `t`, `H(x₀) = F⁻¹(f(x₀, ·))(t)` is twice
differentiable under the integral (`hasDerivAt_boundaryFourierInv_slice`); the coordinates of `f`
are harmonic (`ckCoordPartialWord_laplacian_eq_zero`) and `F⁻¹(∂ⱼ²v)(t) = −tⱼ² F⁻¹v(t)` (30.7 (i), p. 247,
twice: `boundaryFourierInv_coordPartialWord_two`), so `H'' = |t|² H`; `H` and `H'` grow at most like
`e^{(R+ε)|x₀|}` (`exists_norm_boundaryFourierInv_slice_le`), and `H' ± |t| H = c± e^{±|t| x₀}`
then forces `H(0) = u(t) = 0` for `|t| > R + ε` (`eq_zero_of_hasDerivAt_sq`,
`boundaryFourierInv_slice_zero_eq_zero`). The estimates are used for `α` the spatial multi-indices
at `x₀ = 0`, `∂₀`, `∂₀²`, `∂ⱼ` and `∂ⱼ²`; the source's `R > 0` is relaxed to `R ≥ 0`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set CliffordAlgebra InnerProductSpace Laplacian
open scoped ContDiff

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv n
local notation "𝕄" => cliffordMulCoord n

/-! ## Derivatives on `ℝ^{n+1}` -/

/-- The coordinate directions of `ℝ^{n+1} = ℝ × ℝⁿ`: `none ↦ ε₀`, `some j ↦ εⱼ`. -/
def ckDir : Option (Fin n) → ℝ × EuclideanPoint n
  | none => ((1 : ℝ), (0 : EuclideanPoint n))
  | some j => ((0 : ℝ), standardBasisVector j)

/-- The iterated derivative `∂_{d₁} ⋯ ∂_{dₖ} G` along a list of coordinate directions of
`ℝ^{n+1}`, the source's `∂^α`, `α ∈ ℕ^{n+1}`. -/
def ckCoordPartialWord (A : List (Option (Fin n)))
    (G : ℝ × EuclideanPoint n → EuclideanCliffordCoordinates n) :
    ℝ × EuclideanPoint n → EuclideanCliffordCoordinates n :=
  A.foldr (fun d h p => fderiv ℝ h p (ckDir d)) G

@[deprecated (since := "2026-11-18")] alias ckIterDeriv := ckCoordPartialWord

theorem ckCoordPartialWord_cons (d : Option (Fin n)) (A : List (Option (Fin n)))
    (G : ℝ × EuclideanPoint n → EuclideanCliffordCoordinates n) :
    ckCoordPartialWord (d :: A) G = fun p => fderiv ℝ (ckCoordPartialWord A G) p (ckDir d) :=
  rfl

@[deprecated (since := "2026-11-18")] alias ckIterDeriv_cons := ckCoordPartialWord_cons

theorem contDiff_ckCoordPartialWord {G : ℝ × EuclideanPoint n → EuclideanCliffordCoordinates n}
    (hG : ContDiff ℝ ∞ G) : ∀ A : List (Option (Fin n)), ContDiff ℝ ∞ (ckCoordPartialWord A G)
  | [] => hG
  | d :: A => by
    rw [ckCoordPartialWord_cons]
    exact ((contDiff_ckCoordPartialWord hG A).fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const

@[deprecated (since := "2026-11-18")] alias contDiff_ckIterDeriv := contDiff_ckCoordPartialWord

/-- **Spatial derivatives of a slice**: `∂^α` of `x ↦ G(x₀, x)` is the slice of `∂^α G`. -/
theorem coordPartialWord_slice {G : ℝ × EuclideanPoint n → EuclideanCliffordCoordinates n}
    (hG : ContDiff ℝ ∞ G) (x₀ : ℝ) :
    ∀ A : List (Fin n), coordPartialWord A (fun x => G (x₀, x)) =
      fun x => ckCoordPartialWord (A.map some) G (x₀, x)
  | [] => rfl
  | i :: A => by
    funext x
    rw [coordPartialWord_cons, coordPartialWord_slice hG x₀ A]
    have hK := ((contDiff_ckCoordPartialWord hG (A.map some)).differentiable (by simp)) (x₀, x)
    have h := hK.hasFDerivAt.comp x (hasFDerivAt_prodMk_right x₀ x)
    show lineDeriv ℝ (ckCoordPartialWord (A.map some) G ∘ Prod.mk x₀) x (standardBasisVector i) = _
    rw [(h.hasLineDerivAt (standardBasisVector i)).lineDeriv]
    rfl

@[deprecated (since := "2026-11-18")] alias iterLineDeriv_slice := coordPartialWord_slice

/-- **The `x₀`-derivative of a slice**: `d/dx₀ ∂^α G(x₀, x) = ∂₀ ∂^α G(x₀, x)`. -/
theorem hasDerivAt_ckCoordPartialWord_fst {G : ℝ × EuclideanPoint n → EuclideanCliffordCoordinates n}
    (hG : ContDiff ℝ ∞ G) (A : List (Option (Fin n))) (x₀ : ℝ) (x : EuclideanPoint n) :
    HasDerivAt (fun y => ckCoordPartialWord A G (y, x)) (ckCoordPartialWord (none :: A) G (x₀, x)) x₀ := by
  have hK := ((contDiff_ckCoordPartialWord hG A).differentiable (by simp)) (x₀, x)
  have hl : HasDerivAt (fun y : ℝ => (y, x)) ((1 : ℝ), (0 : EuclideanPoint n)) x₀ :=
    (hasDerivAt_id x₀).prodMk (hasDerivAt_const x₀ x)
  exact hK.hasFDerivAt.comp_hasDerivAt x₀ hl

@[deprecated (since := "2026-11-18")]
alias hasDerivAt_ckIterDeriv_fst := hasDerivAt_ckCoordPartialWord_fst

/-- `∂_d ∂_d G = D²G(d, d)`. -/
theorem ckCoordPartialWord_pair {G : ℝ × EuclideanPoint n → EuclideanCliffordCoordinates n}
    (hG : ContDiff ℝ ∞ G) (d : Option (Fin n)) (p : ℝ × EuclideanPoint n) :
    ckCoordPartialWord [d, d] G p = fderiv ℝ (fderiv ℝ G) p (ckDir d) (ckDir d) := by
  have hS : HasFDerivAt (fderiv ℝ G) (fderiv ℝ (fderiv ℝ G) p) p :=
    (((hG.fderiv_right (m := 1) (by norm_cast)).differentiable (by simp)) p).hasFDerivAt
  have h :=
    (ContinuousLinearMap.apply ℝ (EuclideanCliffordCoordinates n) (ckDir d)).hasFDerivAt.comp p hS
  show fderiv ℝ (⇑(ContinuousLinearMap.apply ℝ (EuclideanCliffordCoordinates n) (ckDir d)) ∘
    fderiv ℝ G) p (ckDir d) = _
  rw [h.fderiv]
  rfl

@[deprecated (since := "2026-11-18")] alias ckIterDeriv_pair := ckCoordPartialWord_pair

/-- **Monogenic functions are harmonic**, in the coordinates of `ℝ × ℝⁿ`:
`∂₀²G + ∑ⱼ ∂ⱼ²G = 0` for the coordinates `G` of `f` monogenic on `ℝ^{n+1}`. -/
theorem ckCoordPartialWord_laplacian_eq_zero
    {f : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} (hf : SmoothCKMonogenicOnNhd f univ)
    (p : ℝ × EuclideanPoint n) :
    ckCoordPartialWord [none, none] (ckCoordinates f) p +
      ∑ j, ckCoordPartialWord [some j, some j] (ckCoordinates f) p = 0 := by
  have hG : ContDiff ℝ ∞ (ckCoordinates f) :=
    contDiffOn_univ.1 ((smoothCKMonogenicOnNhd_iff_of_isOpen isOpen_univ).1 hf).1
  have hH := harmonicOnNhd_ckCoordinates_comp isOpen_univ hf ((ckSpaceEquiv n).symm p)
    (mem_univ _)
  have h0 := hH.2.self_of_nhds
  rw [laplacian_comp_ckSpaceEquiv, ContinuousLinearEquiv.apply_symm_apply] at h0
  rw [ckCoordPartialWord_pair hG]
  simp only [ckCoordPartialWord_pair hG]
  exact h0

@[deprecated (since := "2026-11-18")]
alias ckIterDeriv_laplacian_eq_zero := ckCoordPartialWord_laplacian_eq_zero

/-! ## The inverse transform of a second derivative -/

/-- **[BDS82, 30.7 (i), p. 247], twice**: `F(∂ₖ²u)(y) = −yₖ² Fu(y)`. -/
theorem boundaryFourier_coordPartialWord_two {u : EuclideanPoint n → EuclideanCliffordCoordinates n}
    (hu : ContDiff ℝ ∞ u) (k : Fin n) (hi : Integrable u) (hi1 : Integrable (coordPartialWord [k] u))
    (hi2 : Integrable (coordPartialWord [k, k] u)) (y : EuclideanPoint n) :
    boundaryFourier (coordPartialWord [k, k] u) y = -(y k ^ 2) • boundaryFourier u y := by
  have h2 :=
    boundaryFourier_lineDeriv k hi1 hi2 (fun t => hasLineDerivAt_coordPartialWord hu k [k] t) y
  have h1 := boundaryFourier_lineDeriv k hi hi1 (fun t => hasLineDerivAt_coordPartialWord hu k [] t)
    (coordReflect (Finset.univ.filter (· < k)) y)
  rw [coordReflect_involutive, coordReflect_apply_of_not_mem (by simp)] at h1
  rw [h2, h1, map_neg, map_smul, cliffordCoordMul_ι_ι]
  module

@[deprecated (since := "2026-11-18")]
alias boundaryFourier_iterLineDeriv_two := boundaryFourier_coordPartialWord_two

/-- **The inverse transform of `∂ⱼ²v`**: `F⁻¹(∂ⱼ²v)(t) = −tⱼ² F⁻¹v(t)`, for `v` smooth with `v`,
`∂ⱼv`, `∂ⱼ²v` integrable; through the reversal `F⁻¹v(t) = (2π)⁻ⁿ ρ(F(ρv)(−tₙ, …, −t₁))`. -/
theorem boundaryFourierInv_coordPartialWord_two
    {v : EuclideanPoint n → EuclideanCliffordCoordinates n} (hv : ContDiff ℝ ∞ v) (j : Fin n)
    (hi : Integrable v) (hi1 : Integrable (coordPartialWord [j] v))
    (hi2 : Integrable (coordPartialWord [j, j] v)) (t : EuclideanPoint n) :
    boundaryFourierInv (coordPartialWord [j, j] v) t = -(t j ^ 2) • boundaryFourierInv v t := by
  have hρ1 : coordPartialWord [Fin.rev j] (indexRevFun v) = indexRevFun (coordPartialWord [j] v) := by
    rw [coordPartialWord_indexRevFun hv]; simp
  have hρ2 : coordPartialWord [Fin.rev j, Fin.rev j] (indexRevFun v) =
      indexRevFun (coordPartialWord [j, j] v) := by
    rw [coordPartialWord_indexRevFun hv]; simp
  have h := boundaryFourier_coordPartialWord_two (contDiff_indexRevFun hv) (Fin.rev j)
    (integrable_indexRevFun hi) (by rw [hρ1]; exact integrable_indexRevFun hi1)
    (by rw [hρ2]; exact integrable_indexRevFun hi2) (-pointReverse t)
  rw [hρ2] at h
  rw [boundaryFourierInv_apply_eq, boundaryFourierInv_apply_eq, h, map_smul, smul_comm]
  congr 2
  simp [pointReverse]

@[deprecated (since := "2026-11-18")]
alias boundaryFourierInv_iterLineDeriv_two := boundaryFourierInv_coordPartialWord_two

/-! ## A second-order equation in `x₀` -/

/-- **The solutions of `H'' = s²H` of growth `e^{a|y|}`, `a < s`, vanish at `0`**: with
`w = H' + sH` and `z = H' − sH`, `w' = s w` and `z' = −s z` force `w = w(0) e^{sy}` and
`z = z(0) e^{−sy}`, which the growth allows only for `w(0) = z(0) = 0`. -/
theorem eq_zero_of_hasDerivAt_sq {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {H H1 : ℝ → V} {s a K : ℝ} (hs : 0 < s) (has : a < s)
    (hH : ∀ y, HasDerivAt H (H1 y) y) (hH1 : ∀ y, HasDerivAt H1 ((s ^ 2) • H y) y)
    (hb : ∀ y, ‖H y‖ ≤ K * Real.exp (a * |y|)) (hb1 : ∀ y, ‖H1 y‖ ≤ K * Real.exp (a * |y|)) :
    H 0 = 0 := by
  -- `e^{∓sy}(H' ± sH)` is constant
  have hconst : ∀ σ : ℝ, σ ^ 2 = s ^ 2 → ∀ y,
      Real.exp (-(σ * y)) • (H1 y + σ • H y) = H1 0 + σ • H 0 := by
    intro σ hσ y
    set W : ℝ → V := fun y => Real.exp (-(σ * y)) • (H1 y + σ • H y)
    have hW : ∀ y, HasDerivAt W 0 y := fun y => by
      have he : HasDerivAt (fun y => Real.exp (-(σ * y))) (Real.exp (-(σ * y)) * -σ) y := by
        have := ((hasDerivAt_id y).const_mul σ).neg.exp
        simpa using this
      have h := he.smul ((hH1 y).add ((hH y).const_smul σ))
      convert h using 1
      simp only [Pi.add_apply, Pi.smul_apply]
      rw [← hσ]
      module
    have h := is_const_of_deriv_eq_zero (fun y => (hW y).differentiableAt)
      (fun y => (hW y).deriv) y 0
    simpa [W] using h
  -- a vector `c` with `‖c‖ e^{s y} ≤ M e^{a y}` for all `y ≥ 0` vanishes
  have hvanish : ∀ (c : V) (M : ℝ), (∀ y : ℝ, 0 ≤ y → ‖c‖ * Real.exp (s * y) ≤
      M * Real.exp (a * y)) → c = 0 := by
    intro c M hc
    have hlim : Tendsto (fun y : ℝ => M * Real.exp (-((s - a) * y))) atTop (𝓝 (M * 0)) :=
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop (sub_pos.2 has))).const_mul M
    rw [mul_zero] at hlim
    have hle : ‖c‖ ≤ 0 := by
      refine ge_of_tendsto hlim ((eventually_ge_atTop 0).mono fun y hy => ?_)
      have h := hc y hy
      have hsplit : M * Real.exp (a * y) =
          M * Real.exp (-((s - a) * y)) * Real.exp (s * y) := by
        rw [mul_assoc, ← Real.exp_add]; ring_nf
      rw [hsplit] at h
      exact le_of_mul_le_mul_right h (Real.exp_pos _)
    exact norm_le_zero_iff.1 hle
  have hw : H1 0 + s • H 0 = 0 := by
    refine hvanish _ (K + s * K) fun y hy => ?_
    have h := hconst s rfl y
    have hy' : |y| = y := abs_of_nonneg hy
    have hn : ‖H1 y + s • H y‖ ≤ (K + s * K) * Real.exp (a * y) := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_of_nonneg hs.le]
      have := hb y; have := hb1 y
      rw [hy'] at *
      nlinarith
    rw [← h, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    calc Real.exp (-(s * y)) * ‖H1 y + s • H y‖ * Real.exp (s * y)
        = ‖H1 y + s • H y‖ := by
          rw [mul_comm, ← mul_assoc, ← Real.exp_add]; simp
      _ ≤ _ := hn
  have hz : H1 0 + (-s) • H 0 = 0 := by
    refine hvanish _ (K + s * K) fun y hy => ?_
    have h := hconst (-s) (by ring) (-y)
    have hy' : |-y| = y := by rw [abs_neg, abs_of_nonneg hy]
    have hn : ‖H1 (-y) + (-s) • H (-y)‖ ≤ (K + s * K) * Real.exp (a * y) := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hs]
      have := hb (-y); have := hb1 (-y)
      rw [hy'] at *
      nlinarith
    rw [← h, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    calc Real.exp (-(-s * -y)) * ‖H1 (-y) + (-s) • H (-y)‖ * Real.exp (s * y)
        = ‖H1 (-y) + (-s) • H (-y)‖ := by
          rw [mul_comm, ← mul_assoc, ← Real.exp_add]; ring_nf; simp
      _ ≤ _ := hn
  have h2 : (2 * s) • H 0 = 0 := by
    have := congrArg₂ (· - ·) hw hz
    simp only [sub_self] at this
    rw [← this]; module
  rcases smul_eq_zero.1 h2 with h | h
  · exact absurd h (by positivity)
  · exact h

/-! ## The inverse transforms of the slices -/

/-- A weighted bound `∏ (1 + xᵢ²) ‖K(x₀, x)‖ ≤ C e^{a|x₀|}` bounds each slice by an integrable
function. -/
theorem norm_le_of_prod_one_add_sq_mul_norm_le
    {K : ℝ × EuclideanPoint n → EuclideanCliffordCoordinates n} {C a : ℝ}
    (hb : ∀ p : ℝ × EuclideanPoint n, (∏ i, (1 + p.2 i ^ 2)) * ‖K p‖ ≤ C * Real.exp (a * |p.1|))
    (p : ℝ × EuclideanPoint n) :
    ‖K p‖ ≤ C * Real.exp (a * |p.1|) * ∏ i, (1 + p.2 i ^ 2)⁻¹ := by
  have hpos : 0 < ∏ i, (1 + p.2 i ^ 2) := Finset.prod_pos fun i _ => by positivity
  rw [Finset.prod_inv_distrib, ← div_eq_mul_inv, le_div_iff₀ hpos, mul_comm]
  exact hb p

theorem integrable_slice_of_prod_one_add_sq_mul_norm_le
    {K : ℝ × EuclideanPoint n → EuclideanCliffordCoordinates n} (hK : Continuous K) {C a : ℝ}
    (hb : ∀ p : ℝ × EuclideanPoint n, (∏ i, (1 + p.2 i ^ 2)) * ‖K p‖ ≤ C * Real.exp (a * |p.1|))
    (y : ℝ) : Integrable fun x => K (y, x) := by
  have hc : Continuous fun x : EuclideanPoint n => K (y, x) := by
    have h2 : Continuous fun x : EuclideanPoint n => ((y, x) : ℝ × EuclideanPoint n) :=
      continuous_const.prodMk continuous_id
    have h3 := hK.comp h2
    exact h3
  exact (integrable_prod_inv_one_add_sq.const_mul (C * Real.exp (a * |y|))).mono'
    hc.aestronglyMeasurable (Eventually.of_forall fun x =>
      norm_le_of_prod_one_add_sq_mul_norm_le hb (y, x))

theorem integrable_invKernel_mul {v : EuclideanPoint n → EuclideanCliffordCoordinates n}
    (hv : Integrable v) (t : EuclideanPoint n) :
    Integrable fun x => 𝕄 (𝔈 (cliffordExpProduct (-t) (List.finRange n).reverse x)) (v x) := by
  have hc : Continuous fun x : EuclideanPoint n =>
      𝔈 (cliffordExpProduct (-t) (List.finRange n).reverse x) := by
    have h2 : Continuous fun x : EuclideanPoint n =>
        ((t, x) : EuclideanPoint n × EuclideanPoint n) := continuous_const.prodMk continuous_id
    have h3 := continuous_cliffordExpProduct_neg_reverse.comp h2
    exact h3
  exact integrable_cliffordCoordMul hc (fun x => norm_cliffordExpProduct_neg_reverse_le t x) hv

/-- `‖F⁻¹v(t)‖ ≤ (2π)⁻ⁿ ‖𝕄‖ B ∫ ‖v‖`. -/
theorem norm_boundaryFourierInv_le {v : EuclideanPoint n → EuclideanCliffordCoordinates n}
    (hv : Integrable v) (t : EuclideanPoint n) :
    ‖boundaryFourierInv v t‖ ≤ ((2 * Real.pi) ^ n)⁻¹ *
      (‖𝕄‖ * (‖𝔈 1‖ * (‖𝕄‖ * cliffordExpFactorBound n) ^ n) * ∫ x, ‖v x‖) := by
  rw [boundaryFourierInv, norm_smul, Real.norm_of_nonneg (by positivity)]
  gcongr
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le (hv.norm.const_mul _) (Eventually.of_forall fun x => ?_)
  refine ((𝕄).le_opNorm₂ _ _).trans ?_
  gcongr
  exact norm_cliffordExpProduct_neg_reverse_le t x

theorem boundaryFourierInv_neg (v : EuclideanPoint n → EuclideanCliffordCoordinates n)
    (t : EuclideanPoint n) : boundaryFourierInv (fun x => -v x) t = -boundaryFourierInv v t := by
  simp only [boundaryFourierInv, map_neg, integral_neg, smul_neg]

theorem boundaryFourierInv_sum {ι : Type*} (s : Finset ι)
    {v : ι → EuclideanPoint n → EuclideanCliffordCoordinates n} (hv : ∀ j ∈ s, Integrable (v j))
    (t : EuclideanPoint n) :
    boundaryFourierInv (fun x => ∑ j ∈ s, v j x) t = ∑ j ∈ s, boundaryFourierInv (v j) t := by
  simp only [boundaryFourierInv, map_sum]
  rw [integral_finsetSum s fun j hj => integrable_invKernel_mul (hv j hj) t, Finset.smul_sum]

/-- **Differentiation in `x₀` under the inverse transform**: for `K = ∂^α G`, `G` smooth, with
`∏ (1 + xᵢ²) ‖K‖` and `∏ (1 + xᵢ²) ‖∂₀K‖` at most `C e^{a|x₀|}`,
`d/dx₀ F⁻¹(K(x₀, ·))(t) = F⁻¹(∂₀K(x₀, ·))(t)`. -/
theorem hasDerivAt_boundaryFourierInv_slice
    {G : ℝ × EuclideanPoint n → EuclideanCliffordCoordinates n} (hG : ContDiff ℝ ∞ G)
    (A : List (Option (Fin n))) {C a : ℝ}
    (hb0 : ∀ p : ℝ × EuclideanPoint n,
      (∏ i, (1 + p.2 i ^ 2)) * ‖ckCoordPartialWord A G p‖ ≤ C * Real.exp (a * |p.1|))
    (hb1 : ∀ p : ℝ × EuclideanPoint n,
      (∏ i, (1 + p.2 i ^ 2)) * ‖ckCoordPartialWord (none :: A) G p‖ ≤ C * Real.exp (a * |p.1|))
    (t : EuclideanPoint n) (x₀ : ℝ) :
    HasDerivAt (fun y => boundaryFourierInv (fun x => ckCoordPartialWord A G (y, x)) t)
      (boundaryFourierInv (fun x => ckCoordPartialWord (none :: A) G (x₀, x)) t) x₀ := by
  obtain ⟨B, hB⟩ : ∃ B, B = ‖𝔈 1‖ * (‖𝕄‖ * cliffordExpFactorBound n) ^ n := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by rw [hB]; have := cliffordExpFactorBound_nonneg (n := n); positivity
  have hc0 := (contDiff_ckCoordPartialWord hG A).continuous
  have hc1 := (contDiff_ckCoordPartialWord hG (none :: A)).continuous
  have hi0 := integrable_slice_of_prod_one_add_sq_mul_norm_le hc0 hb0
  have hi1 := integrable_slice_of_prod_one_add_sq_mul_norm_le hc1 hb1
  set M : ℝ := ‖𝕄‖ * B * (C * Real.exp (|a| * (|x₀| + 1)))
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (x₀ := x₀)
    (s := Metric.ball x₀ 1)
    (F := fun y x => 𝕄 (𝔈 (cliffordExpProduct (-t) (List.finRange n).reverse x))
      (ckCoordPartialWord A G (y, x)))
    (F' := fun y x => 𝕄 (𝔈 (cliffordExpProduct (-t) (List.finRange n).reverse x))
      (ckCoordPartialWord (none :: A) G (y, x)))
    (bound := fun x => M * ∏ i, (1 + x i ^ 2)⁻¹) (Metric.ball_mem_nhds x₀ one_pos)
    (Eventually.of_forall fun y => (integrable_invKernel_mul (hi0 y) t).1)
    (integrable_invKernel_mul (hi0 x₀) t) (integrable_invKernel_mul (hi1 x₀) t).1
    (Eventually.of_forall fun x y hy => ?_) (integrable_prod_inv_one_add_sq.const_mul M)
    (Eventually.of_forall fun x y _ =>
      (𝕄 (𝔈 (cliffordExpProduct (-t) (List.finRange n).reverse x))).hasFDerivAt.comp_hasDerivAt
        y (hasDerivAt_ckCoordPartialWord_fst hG A y x))
  · exact h.2.const_smul ((2 * Real.pi) ^ n)⁻¹
  · refine ((𝕄).le_opNorm₂ _ _).trans ?_
    have hk := norm_cliffordExpProduct_neg_reverse_le t x
    rw [← hB] at hk
    have hK := norm_le_of_prod_one_add_sq_mul_norm_le hb1 (y, x)
    have hy : |y| ≤ |x₀| + 1 := by
      rw [Metric.mem_ball, Real.dist_eq] at hy
      have := abs_sub_abs_le_abs_sub y x₀
      linarith
    have hexp : Real.exp (a * |y|) ≤ Real.exp (|a| * (|x₀| + 1)) := by
      refine Real.exp_le_exp.2 ((le_abs_self _).trans ?_)
      rw [abs_mul, abs_abs]
      exact mul_le_mul_of_nonneg_left hy (abs_nonneg a)
    have hC : 0 ≤ C := by
      have := (hb1 (0, 0)).trans' (by positivity)
      exact nonneg_of_mul_nonneg_left this (Real.exp_pos _)
    have hP : 0 ≤ ∏ i, (1 + x i ^ 2)⁻¹ := Finset.prod_nonneg fun i _ => by positivity
    calc ‖𝕄‖ * ‖𝔈 (cliffordExpProduct (-t) (List.finRange n).reverse x)‖ *
          ‖ckCoordPartialWord (none :: A) G (y, x)‖
        ≤ ‖𝕄‖ * B * (C * Real.exp (a * |y|) * ∏ i, (1 + x i ^ 2)⁻¹) := by gcongr
      _ ≤ ‖𝕄‖ * B * (C * Real.exp (|a| * (|x₀| + 1)) * ∏ i, (1 + x i ^ 2)⁻¹) := by
          gcongr
      _ = M * ∏ i, (1 + x i ^ 2)⁻¹ := by ring

/-- **The growth of the inverse transforms of the slices**: `‖F⁻¹(K(x₀, ·))(t)‖ ≤ C' e^{a|x₀|}`. -/
theorem exists_norm_boundaryFourierInv_slice_le
    {K : ℝ × EuclideanPoint n → EuclideanCliffordCoordinates n} (hK : Continuous K) {C a : ℝ}
    (hb : ∀ p : ℝ × EuclideanPoint n, (∏ i, (1 + p.2 i ^ 2)) * ‖K p‖ ≤ C * Real.exp (a * |p.1|))
    (t : EuclideanPoint n) :
    ∃ C', ∀ y, ‖boundaryFourierInv (fun x => K (y, x)) t‖ ≤ C' * Real.exp (a * |y|) := by
  obtain ⟨I, hI⟩ : ∃ I, I = ∫ x : EuclideanPoint n, ∏ i, (1 + x i ^ 2)⁻¹ := ⟨_, rfl⟩
  set c := ((2 * Real.pi) ^ n)⁻¹ * (‖𝕄‖ * (‖𝔈 1‖ * (‖𝕄‖ * cliffordExpFactorBound n) ^ n))
  refine ⟨c * (C * I), fun y => ?_⟩
  have hi := integrable_slice_of_prod_one_add_sq_mul_norm_le hK hb y
  have h1 := norm_boundaryFourierInv_le hi t
  have h2 : ∫ x, ‖K (y, x)‖ ≤ C * Real.exp (a * |y|) * I := by
    rw [hI, ← integral_const_mul]
    exact integral_mono hi.norm
      (integrable_prod_inv_one_add_sq.const_mul _) fun x =>
        norm_le_of_prod_one_add_sq_mul_norm_le hb (y, x)
  have hc : 0 ≤ c := by have := cliffordExpFactorBound_nonneg (n := n); positivity
  calc ‖boundaryFourierInv (fun x => K (y, x)) t‖ ≤ c * ∫ x, ‖K (y, x)‖ :=
        h1.trans_eq (by simp only [c]; ring)
    _ ≤ c * (C * Real.exp (a * |y|) * I) := mul_le_mul_of_nonneg_left h2 hc
    _ = c * (C * I) * Real.exp (a * |y|) := by ring

/-! ## The existence half of 30.11 -/

/-- **The boundary values lie in `S_(r)(ℝⁿ; A)`** [BDS82, 30.11, proof, p. 249]: if
`|x^β ∂^α G(x₀, x)| ≤ C e^{a|x₀|}` for all multi-indices, then `x ↦ G(0, x)` is rapidly
decreasing. -/
theorem isRapidlyDecreasing_slice_zero
    {G : ℝ × EuclideanPoint n → EuclideanCliffordCoordinates n} (hG : ContDiff ℝ ∞ G) {a : ℝ}
    (hgrowth : ∀ (A : List (Option (Fin n))) (L : List (Fin n)), ∃ C, ∀ p : ℝ × EuclideanPoint n,
      (L.map fun j => |p.2 j|).prod * ‖ckCoordPartialWord A G p‖ ≤ C * Real.exp (a * |p.1|)) :
    IsRapidlyDecreasing fun x => G (0, x) := by
  refine ⟨hG.comp (contDiff_const.prodMk contDiff_id), fun A L => ?_⟩
  obtain ⟨C, hC⟩ := hgrowth (A.map some) L
  refine ⟨C, fun x => ?_⟩
  rw [coordPartialWord_slice hG]
  simpa using hC (0, x)

/-- **The inverse transform of the boundary values vanishes off the ball** [BDS82, 30.11, proof,
pp. 249–250]: let `G` be smooth on `ℝ^{n+1}` with `∂₀²G + ∑ⱼ ∂ⱼ²G = 0` and, for every `ε > 0`,
`|x^β ∂^α G(x)| ≤ C e^{(R + ε)|x₀|}`. Then `F⁻¹(G(0, ·))(t) = 0` for `|t| > R ≥ 0`.
With `H(x₀) = F⁻¹(G(x₀, ·))(t)`, differentiation under the integral and `F⁻¹(∂ⱼ²v) = −tⱼ² F⁻¹v`
give `H'' = |t|² H`, and the growth `e^{(R+ε)|x₀|}` of `H` and `H'` forces `H(0) = 0`
(`eq_zero_of_hasDerivAt_sq`). -/
theorem boundaryFourierInv_slice_zero_eq_zero
    {G : ℝ × EuclideanPoint n → EuclideanCliffordCoordinates n} (hG : ContDiff ℝ ∞ G)
    (hΔ : ∀ p, ckCoordPartialWord [none, none] G p + ∑ j, ckCoordPartialWord [some j, some j] G p = 0)
    {R : ℝ} (hR : 0 ≤ R)
    (hgrowth : ∀ ε > 0, ∀ (A : List (Option (Fin n))) (L : List (Fin n)), ∃ C,
      ∀ p : ℝ × EuclideanPoint n,
        (L.map fun j => |p.2 j|).prod * ‖ckCoordPartialWord A G p‖ ≤ C * Real.exp ((R + ε) * |p.1|))
    (t : EuclideanPoint n) (ht : R < √(∑ i, t i ^ 2)) :
    boundaryFourierInv (fun x => G (0, x)) t = 0 := by
  obtain ⟨s, hs_def⟩ : ∃ s, s = √(∑ i, t i ^ 2) := ⟨_, rfl⟩
  rw [← hs_def] at ht
  have hs : 0 < s := hR.trans_lt ht
  obtain ⟨ε, hε_def⟩ : ∃ ε, ε = (s - R) / 2 := ⟨_, rfl⟩
  have hε : 0 < ε := by rw [hε_def]; linarith
  have has : R + ε < s := by rw [hε_def]; linarith
  choose C hC using fun A : List (Option (Fin n)) =>
    exists_prod_one_add_sq_mul_norm_le (hgrowth ε hε A)
  have hD : ∀ A A' : List (Option (Fin n)), ∀ p : ℝ × EuclideanPoint n,
      (∏ i, (1 + p.2 i ^ 2)) * ‖ckCoordPartialWord A G p‖ ≤
        (|C A| + |C A'|) * Real.exp ((R + ε) * |p.1|) := fun A A' p =>
    (hC A p).trans (mul_le_mul_of_nonneg_right
      ((le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _))) (Real.exp_pos _).le)
  have hD' : ∀ A A' : List (Option (Fin n)), ∀ p : ℝ × EuclideanPoint n,
      (∏ i, (1 + p.2 i ^ 2)) * ‖ckCoordPartialWord A' G p‖ ≤
        (|C A| + |C A'|) * Real.exp ((R + ε) * |p.1|) := fun A A' p =>
    (hC A' p).trans (mul_le_mul_of_nonneg_right
      ((le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _))) (Real.exp_pos _).le)
  have hslice : ∀ A y, Integrable fun x => ckCoordPartialWord A G (y, x) := fun A =>
    integrable_slice_of_prod_one_add_sq_mul_norm_le (contDiff_ckCoordPartialWord hG A).continuous (hC A)
  have hH : ∀ y, HasDerivAt (fun y => boundaryFourierInv (fun x => ckCoordPartialWord [] G (y, x)) t)
      (boundaryFourierInv (fun x => ckCoordPartialWord [none] G (y, x)) t) y := fun y =>
    hasDerivAt_boundaryFourierInv_slice hG [] (hD [] [none]) (hD' [] [none]) t y
  have hH1 : ∀ y, HasDerivAt (fun y => boundaryFourierInv (fun x => ckCoordPartialWord [none] G (y, x)) t)
      (boundaryFourierInv (fun x => ckCoordPartialWord [none, none] G (y, x)) t) y := fun y =>
    hasDerivAt_boundaryFourierInv_slice hG [none] (hD [none] [none, none])
      (hD' [none] [none, none]) t y
  have hsq : ∀ y, boundaryFourierInv (fun x => ckCoordPartialWord [none, none] G (y, x)) t =
      (s ^ 2) • boundaryFourierInv (fun x => ckCoordPartialWord [] G (y, x)) t := fun y => by
    have hv : ContDiff ℝ ∞ fun x => G (y, x) := hG.comp (contDiff_const.prodMk contDiff_id)
    have hd : ∀ (A : List (Fin n)), coordPartialWord A (fun x => G (y, x)) =
        fun x => ckCoordPartialWord (A.map some) G (y, x) := coordPartialWord_slice hG y
    have hfun : (fun x => ckCoordPartialWord [none, none] G (y, x)) =
        fun x => -∑ j, coordPartialWord [j, j] (fun x => G (y, x)) x := by
      funext x
      simp only [hd, List.map_cons, List.map_nil]
      exact eq_neg_of_add_eq_zero_left (hΔ (y, x))
    rw [hfun, boundaryFourierInv_neg, boundaryFourierInv_sum _ fun j _ => by
      rw [hd]; exact hslice _ y]
    have hterm : ∀ j, boundaryFourierInv (coordPartialWord [j, j] (fun x => G (y, x))) t =
        -(t j ^ 2) • boundaryFourierInv (fun x => ckCoordPartialWord [] G (y, x)) t := fun j =>
      boundaryFourierInv_coordPartialWord_two hv j (hslice [] y) (by rw [hd]; exact hslice _ y)
        (by rw [hd]; exact hslice _ y) t
    simp only [hterm, ← Finset.sum_smul, ← neg_smul, Finset.sum_neg_distrib, neg_neg]
    congr 1
    rw [hs_def, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
  obtain ⟨K0, hK0⟩ := exists_norm_boundaryFourierInv_slice_le
    (contDiff_ckCoordPartialWord hG []).continuous (hC []) t
  obtain ⟨K1, hK1⟩ := exists_norm_boundaryFourierInv_slice_le
    (contDiff_ckCoordPartialWord hG [none]).continuous (hC [none]) t
  have h := eq_zero_of_hasDerivAt_sq (K := |K0| + |K1|) hs has hH
    (fun y => (hsq y) ▸ hH1 y)
    (fun y => (hK0 y).trans (mul_le_mul_of_nonneg_right
      ((le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _))) (Real.exp_pos _).le))
    (fun y => (hK1 y).trans (mul_le_mul_of_nonneg_right
      ((le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _))) (Real.exp_pos _).le))
  exact h

/-- **The existence half of [BDS82, 30.11, pp. 249–250]**, `n ≥ 1`, `R ≥ 0`: let `f` be monogenic
on `ℝ^{n+1}` such that for every `ε > 0`, every multi-index `β ∈ ℕⁿ` and every `α ∈ ℕ^{n+1}`
(lists of coordinates and of directions) `|x^β ∂^α f(x)| ≤ C e^{(R + ε)|x₀|}`. Then
`f(0, ·)` is rapidly decreasing, `u = F⁻¹ f(0, ·)` is a test function vanishing for `|t| > R`, and
`f = Fu`; `u` is the only continuous function with compact support whose generalized Fourier
transform is `f`. -/
theorem exists_eq_cliffordFourier (hn : 1 ≤ n)
    {f : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} (hf : SmoothCKMonogenicOnNhd f univ)
    {R : ℝ} (hR : 0 ≤ R)
    (hgrowth : ∀ ε > 0, ∀ (A : List (Option (Fin n))) (L : List (Fin n)), ∃ C,
      ∀ p : ℝ × EuclideanPoint n, (L.map fun j => |p.2 j|).prod *
        ‖ckCoordPartialWord A (ckCoordinates f) p‖ ≤ C * Real.exp ((R + ε) * |p.1|)) :
    IsRapidlyDecreasing (fun x => 𝔈 (f (0, x))) ∧
      ContDiff ℝ ∞ (boundaryFourierInv fun x => 𝔈 (f (0, x))) ∧
      HasCompactSupport (boundaryFourierInv fun x => 𝔈 (f (0, x))) ∧
      (∀ t, boundaryFourierInv (fun x => 𝔈 (f (0, x))) t ≠ 0 → √(∑ i, t i ^ 2) ≤ R) ∧
      f = cliffordFourier (boundaryFourierInv fun x => 𝔈 (f (0, x))) ∧
      ∀ v : EuclideanPoint n → EuclideanCliffordCoordinates n, Continuous v →
        HasCompactSupport v → f = cliffordFourier v → v = boundaryFourierInv fun x => 𝔈 (f (0, x))
    := by
  have hG : ContDiff ℝ ∞ (ckCoordinates f) :=
    contDiffOn_univ.1 ((smoothCKMonogenicOnNhd_iff_of_isOpen isOpen_univ).1 hf).1
  have hS : IsRapidlyDecreasing fun x => 𝔈 (f (0, x)) :=
    isRapidlyDecreasing_slice_zero hG (hgrowth 1 one_pos)
  set u := boundaryFourierInv fun x => 𝔈 (f (0, x)) with hu
  have huc : Continuous u := continuous_boundaryFourierInv_of_integrable hS.integrable
  have hsupp : ∀ t, u t ≠ 0 → √(∑ i, t i ^ 2) ≤ R := fun t ht => by
    by_contra hlt
    exact ht (boundaryFourierInv_slice_zero_eq_zero hG (ckCoordPartialWord_laplacian_eq_zero hf) hR
      hgrowth t (not_le.1 hlt))
  have hcs : HasCompactSupport u := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : EuclideanPoint n) R) fun t ht => ?_
    by_contra h0
    refine ht (mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg hR).2 fun i => ?_))
    rw [Real.norm_eq_abs]
    refine (Real.abs_le_sqrt ?_).trans (hsupp t h0)
    exact Finset.single_le_sum (f := fun j => t j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  have hFu : boundaryFourier u = fun x => 𝔈 (f (0, x)) := hS.boundaryFourier_boundaryFourierInv
  have hfu : f = cliffordFourier u := eq_cliffordFourier hn huc hcs hf fun x => by
    show f (0, x) = (𝔈).symm (boundaryFourier u x)
    rw [hFu, LinearEquiv.symm_apply_apply]
  refine ⟨hS, hS.contDiff_boundaryFourierInv, hcs, hsupp, hfu, fun v hv hvs hfv => ?_⟩
  have hFv : boundaryFourier v = fun x => 𝔈 (f (0, x)) := by
    funext x
    rw [hfv, cliffordFourier_zero_fst_eq_boundaryFourier, LinearEquiv.apply_symm_apply]
  rw [← boundaryFourierInv_boundaryFourier_of_integrable hv
    (hv.integrable_of_hasCompactSupport hvs) (hFv ▸ hS.integrable), hFv]

end CliffordAnalysis
