/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Transform.FourierGrowth
public import CliffordAnalysis.Transform.FourierInverse

/-!
# The support of a test function from the growth of its generalized Fourier transform

[BDS82, 30.11, pp. 249–250], for transforms of test functions. Let `φ` be smooth with compact
support and `R ∈ ℝ`. If for every `ε > 0` and every multi-index `β`

`|x^β| ‖Fφ(x)‖ ≤ C e^{(R + ε)|x₀|}` on `ℝ^{n+1}`,

`Fφ(x) = ∫ E(t, x) φ(t) dt` the generalized Fourier transform of 30.8
(`Transform/Fourier.lean`), then `φ(t) = 0` for `|t| > R`
(`sqrt_sum_sq_le_of_cliffordFourier_le`). With the estimates of 30.9
(`Transform/FourierGrowth.lean`) this is a characterization: the estimates hold with `R` if
and only if `φ` vanishes outside `|t| ≤ R` (`cliffordFourier_le_iff`), the source's description of
the module `Z_(r)(m; A)` by its growth, with the radius of the support read off from the growth.

For `f` monogenic on `ℝ^{n+1}`, `n ≥ 1`, with these estimates, and whose values on `x₀ = 0` are
those of `Fφ` for a test function `φ`: `φ` vanishes outside `|t| ≤ R`, `f = Fφ`, and `φ` is the only
test function with `f = Fφ` (`cliffordFourier_paleyWiener`), the conclusions of 30.11; the
uniqueness alone is `eq_of_cliffordFourier_zero_fst_eq`.

Here the existence of `φ` is assumed, as `f = Fφ` on `x₀ = 0`, and the hypothesis is the source's
with `α = 0` only. The existence itself, under the source's hypothesis with the derivatives `∂^α`,
is `exists_eq_cliffordFourier` (`Transform/FourierPaleyWienerExistence.lean`): the source
obtains it from `f(x⃗) ∈ S_(r)(ℝᵐ; A)` and `φ = F⁻¹ f(x⃗)`.

## The argument

The source splits `φ(t) = ∫ Ē(t, x⃗) f(x⃗) dx⃗` and shifts each part by `δ` with Cauchy's theorem,
bounding it by `C e^{(R+ε−|t|)δ}`. Here, `φ` having compact support a priori, the slice formula
(`cliffordFourier_eq_boundaryFourier_series`) replaces it: its sine part is odd in `x₀`, so

`Fφ(x₀, x) + Fφ(−x₀, x) = 2 F(C(|t|² x₀²) φ)(x)`, `C(|t|² x₀²) = cosh(|t| x₀)`
(`cliffordFourier_add_cliffordFourier_neg`),

and the inversion of 30.4 on `ℝⁿ`, with `|x^β Fφ| ≤ C e^{(R+ε)|x₀|}` for the `β` making up
`∏ (1 + xᵢ²)` (`exists_prod_one_add_sq_mul_norm_le`), gives `cosh(|t| x₀) |φ(t)| ≤ C' e^{(R+ε)|x₀|}`
(`norm_le_of_norm_boundaryFourier_le`). For `|t| > R + ε` the limit `x₀ → ∞` gives `φ(t) = 0`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv n
local notation "𝕄" => cliffordMulCoord n

/-- **The even part of a slice of `Fφ`**: `Fφ(x₀, x) + Fφ(−x₀, x) = 2 F(C(|t|² x₀²) φ)(x)`. -/
theorem cliffordFourier_add_cliffordFourier_neg
    {u : EuclideanPoint n → EuclideanCliffordCoordinates n} (hu : Continuous u)
    (huc : HasCompactSupport u) (x₀ : ℝ) (x : EuclideanPoint n) :
    𝔈 (cliffordFourier u (x₀, x)) + 𝔈 (cliffordFourier u (-x₀, x)) =
      (2 : ℝ) • boundaryFourier (fun t => coshSqrtSeries ((∑ i, t i ^ 2) * x₀ ^ 2) • u t) x := by
  rw [cliffordFourier_eq_boundaryFourier_series hu huc x₀ x,
    cliffordFourier_eq_boundaryFourier_series hu huc (-x₀) x, neg_sq, neg_smul, two_smul]
  abel

/-- `t ↦ C(|t|² x₀²) φ(t)` is a test function with `φ`. -/
theorem contDiff_coshSqrtSeries_smul {u : EuclideanPoint n → EuclideanCliffordCoordinates n}
    (hu : ContDiff ℝ ∞ u) (x₀ : ℝ) :
    ContDiff ℝ ∞ fun t : EuclideanPoint n => coshSqrtSeries ((∑ i, t i ^ 2) * x₀ ^ 2) • u t := by
  have hs : ContDiff ℝ ∞ fun t : EuclideanPoint n => (∑ i, t i ^ 2) * x₀ ^ 2 :=
    (ContDiff.sum fun i _ => by fun_prop).mul contDiff_const
  exact (contDiff_coshSqrtSeries.comp hs).smul hu

/-- **A bound from the inversion** [BDS82, 30.4, p. 247]: for a test function `ψ` with
`‖Fψ‖ ≤ g`, `g` integrable, `‖ψ(t)‖ ≤ c ∫ g`, `c` depending on `n` only. -/
theorem norm_le_of_norm_boundaryFourier_le
    {ψ : EuclideanPoint n → EuclideanCliffordCoordinates n} (hψ : ContDiff ℝ ∞ ψ)
    (hs : HasCompactSupport ψ) {g : EuclideanPoint n → ℝ} (hg : Integrable g)
    (hle : ∀ x, ‖boundaryFourier ψ x‖ ≤ g x) (t : EuclideanPoint n) :
    ‖ψ t‖ ≤ ((2 * Real.pi) ^ n)⁻¹ *
      ((‖𝕄‖ * (‖𝔈 1‖ * (‖𝕄‖ * cliffordExpFactorBound n) ^ n)) * ∫ x, g x) := by
  rw [← boundaryFourier_inversion hψ hs t, norm_smul, Real.norm_of_nonneg (by positivity)]
  gcongr
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le (hg.const_mul _) (Eventually.of_forall fun x => ?_)
  have hK := norm_cliffordExpProduct_le (-t) (List.finRange n).reverse x
  rw [List.length_reverse, List.length_finRange] at hK
  have hg0 : 0 ≤ g x := (norm_nonneg _).trans (hle x)
  calc ‖𝕄 (𝔈 (cliffordExpProduct (-t) (List.finRange n).reverse x)) (boundaryFourier ψ x)‖
      ≤ ‖𝕄 (𝔈 (cliffordExpProduct (-t) (List.finRange n).reverse x))‖ *
          ‖boundaryFourier ψ x‖ := (ContinuousLinearMap.le_opNorm _ _)
    _ ≤ (‖𝕄‖ * ‖𝔈 (cliffordExpProduct (-t) (List.finRange n).reverse x)‖) * g x :=
        mul_le_mul ((𝕄).le_opNorm _) (hle x) (norm_nonneg _) (by positivity)
    _ ≤ _ := by gcongr

/-- **From the weights `x^β` to `∏ (1 + xᵢ²)`**: bounds `|x^β| ‖F(x)‖ ≤ C e^{a|x₀|}` for every
multi-index `β` give `∏ᵢ (1 + xᵢ²) ‖F(x)‖ ≤ C e^{a|x₀|}`. -/
theorem exists_prod_one_add_sq_mul_norm_le
    {F : ℝ × EuclideanPoint n → EuclideanCliffordCoordinates n} {a : ℝ}
    (h : ∀ L : List (Fin n), ∃ C, ∀ p : ℝ × EuclideanPoint n,
      (L.map fun j => |p.2 j|).prod * ‖F p‖ ≤ C * Real.exp (a * |p.1|)) :
    ∃ C, ∀ p : ℝ × EuclideanPoint n,
      (∏ i, (1 + p.2 i ^ 2)) * ‖F p‖ ≤ C * Real.exp (a * |p.1|) := by
  choose C hC using fun S : Finset (Fin n) => h (S.toList ++ S.toList)
  refine ⟨∑ S ∈ (Finset.univ : Finset (Fin n)).powerset, C S, fun p => ?_⟩
  have hexp : ∏ i, (1 + p.2 i ^ 2) =
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset, ∏ i ∈ S, p.2 i ^ 2 := by
    simp_rw [add_comm (1 : ℝ)]
    rw [Finset.prod_add]
    simp
  rw [hexp, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun S _ => ?_
  have hsq : ∏ i ∈ S, p.2 i ^ 2 = ((S.toList ++ S.toList).map fun j => |p.2 j|).prod := by
    rw [List.map_append, List.prod_append, Finset.prod_map_toList, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by rw [← sq, sq_abs]
  rw [hsq]
  exact hC S p

/-- `x ↦ ∏ᵢ (1 + xᵢ²)⁻¹` is integrable on `ℝⁿ`. -/
theorem integrable_prod_inv_one_add_sq :
    Integrable fun x : EuclideanPoint n => ∏ i, (1 + x i ^ 2)⁻¹ :=
  Integrable.fintype_prod (f := fun _ (r : ℝ) => (1 + r ^ 2)⁻¹) fun _ =>
    integrable_inv_one_add_sq

/-- **`cosh(|t| x₀) |φ(t)| ≤ C e^{a|x₀|}`** for a test function `φ` with
`∏ᵢ (1 + xᵢ²) ‖Fφ(x)‖ ≤ C e^{a|x₀|}`. -/
theorem exists_cosh_mul_norm_le {u : EuclideanPoint n → EuclideanCliffordCoordinates n}
    (hu : ContDiff ℝ ∞ u) (huc : HasCompactSupport u) {a C : ℝ}
    (hC : ∀ p : ℝ × EuclideanPoint n,
      (∏ i, (1 + p.2 i ^ 2)) * ‖𝔈 (cliffordFourier u p)‖ ≤ C * Real.exp (a * |p.1|)) :
    ∃ K, ∀ (x₀ : ℝ) (t : EuclideanPoint n),
      Real.cosh (√(∑ i, t i ^ 2) * x₀) * ‖u t‖ ≤ K * Real.exp (a * |x₀|) := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = ((2 * Real.pi) ^ n)⁻¹ *
      (‖𝕄‖ * (‖𝔈 1‖ * (‖𝕄‖ * cliffordExpFactorBound n) ^ n)) := ⟨_, rfl⟩
  obtain ⟨I, hI⟩ : ∃ I : ℝ, I = ∫ x : EuclideanPoint n, ∏ i, (1 + x i ^ 2)⁻¹ := ⟨_, rfl⟩
  refine ⟨c * C * I, fun x₀ t => ?_⟩
  obtain ⟨ψ, hψdef⟩ : ∃ ψ : EuclideanPoint n → EuclideanCliffordCoordinates n,
      ψ = fun t => coshSqrtSeries ((∑ i, t i ^ 2) * x₀ ^ 2) • u t := ⟨_, rfl⟩
  have hψ : ContDiff ℝ ∞ ψ := by rw [hψdef]; exact contDiff_coshSqrtSeries_smul hu x₀
  have hψs : HasCompactSupport ψ := by
    rw [hψdef]
    exact huc.smul_left (f := fun t : EuclideanPoint n => coshSqrtSeries ((∑ i, t i ^ 2) * x₀ ^ 2))
  have hbound : ∀ q : ℝ × EuclideanPoint n, |q.1| = |x₀| →
      ‖𝔈 (cliffordFourier u q)‖ ≤ C * Real.exp (a * |x₀|) * ∏ i, (1 + q.2 i ^ 2)⁻¹ := by
    intro q hq
    have hpos : 0 < ∏ i, (1 + q.2 i ^ 2) := Finset.prod_pos fun i _ => by positivity
    rw [Finset.prod_inv_distrib, ← div_eq_mul_inv, le_div_iff₀ hpos, mul_comm, ← hq]
    exact hC q
  have hle : ∀ x, ‖boundaryFourier ψ x‖ ≤
      C * Real.exp (a * |x₀|) * ∏ i, (1 + x i ^ 2)⁻¹ := by
    intro x
    have h2 := cliffordFourier_add_cliffordFourier_neg hu.continuous huc x₀ x
    have h1 := hbound (x₀, x) rfl
    have h1' := hbound (-x₀, x) (abs_neg x₀)
    have h := norm_add_le (𝔈 (cliffordFourier u (x₀, x))) (𝔈 (cliffordFourier u (-x₀, x)))
    rw [h2, norm_smul, Real.norm_two] at h
    rw [hψdef]
    linarith
  have hinv := norm_le_of_norm_boundaryFourier_le hψ hψs
    (integrable_prod_inv_one_add_sq.const_mul (C * Real.exp (a * |x₀|))) hle t
  rw [integral_const_mul, ← hI, ← mul_assoc, ← hc] at hinv
  have hs : 0 ≤ ∑ i, t i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hψt : ‖ψ t‖ = Real.cosh (√(∑ i, t i ^ 2) * x₀) * ‖u t‖ := by
    rw [hψdef, norm_smul, coshSqrtSeries_mul_sq hs, Real.norm_eq_abs,
      abs_of_pos (Real.cosh_pos _)]
  rw [← hψt]
  calc ‖ψ t‖ ≤ c * (C * Real.exp (a * |x₀|) * I) := hinv
    _ = c * C * I * Real.exp (a * |x₀|) := by ring

/-- **The support from the growth** [BDS82, 30.11, pp. 249–250], for transforms of test functions:
if for every `ε > 0` and every multi-index `β` (a list of coordinates) there is `C` with
`|x^β| ‖Fφ(x)‖ ≤ C e^{(R + ε)|x₀|}` on `ℝ^{n+1}`, then `φ(t) = 0` for `|t| > R`. -/
theorem sqrt_sum_sq_le_of_cliffordFourier_le
    {u : EuclideanPoint n → EuclideanCliffordCoordinates n} (hu : ContDiff ℝ ∞ u)
    (huc : HasCompactSupport u) {R : ℝ}
    (hF : ∀ ε > 0, ∀ L : List (Fin n), ∃ C, ∀ p : ℝ × EuclideanPoint n,
      (L.map fun j => |p.2 j|).prod * ‖𝔈 (cliffordFourier u p)‖ ≤
        C * Real.exp ((R + ε) * |p.1|))
    (t : EuclideanPoint n) (ht : u t ≠ 0) : √(∑ i, t i ^ 2) ≤ R := by
  by_contra hlt
  push Not at hlt
  set r := √(∑ i, t i ^ 2)
  set ε := (r - R) / 2
  have hε : 0 < ε := by simp only [ε]; linarith
  obtain ⟨C, hC⟩ := exists_prod_one_add_sq_mul_norm_le (hF ε hε)
  obtain ⟨K, hK⟩ := exists_cosh_mul_norm_le hu huc hC
  have hδ : 0 < r - (R + ε) := by simp only [ε]; linarith
  have hlim : Tendsto (fun x₀ : ℝ => 2 * K * Real.exp (-((r - (R + ε)) * x₀))) atTop
      (𝓝 (2 * K * 0)) :=
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop hδ)).const_mul (2 * K)
  rw [mul_zero] at hlim
  have hle : ‖u t‖ ≤ 0 := by
    refine ge_of_tendsto hlim ((eventually_ge_atTop 0).mono fun x₀ hx₀ => ?_)
    have h := hK x₀ t
    rw [abs_of_nonneg hx₀] at h
    have hcosh : Real.exp (r * x₀) / 2 ≤ Real.cosh (r * x₀) := by
      rw [Real.cosh_eq]
      have := (Real.exp_pos (-(r * x₀))).le
      linarith
    have hu0 := norm_nonneg (u t)
    have h' : Real.exp (r * x₀) * ‖u t‖ ≤ 2 * K * Real.exp ((R + ε) * x₀) := by
      nlinarith
    have hsplit : Real.exp ((R + ε) * x₀) =
        Real.exp (r * x₀) * Real.exp (-((r - (R + ε)) * x₀)) := by
      rw [← Real.exp_add]; ring_nf
    rw [hsplit] at h'
    have he := Real.exp_pos (r * x₀)
    nlinarith
  exact ht (norm_le_zero_iff.1 hle)

/-- **The growth class of `Fφ` determines the support of `φ`** [BDS82, 30.9, pp. 248–249; 30.11,
pp. 249–250]: for a test function `φ` and `R ∈ ℝ`, the estimates
`|x^β| ‖Fφ(x)‖ ≤ C e^{(R + ε)|x₀|}` hold for every multi-index `β` and `ε > 0` if and only if
`φ(t) = 0` for `|t| > R`. -/
theorem cliffordFourier_le_iff {u : EuclideanPoint n → EuclideanCliffordCoordinates n}
    (hu : ContDiff ℝ ∞ u) (huc : HasCompactSupport u) {R : ℝ} :
    (∀ ε > 0, ∀ L : List (Fin n), ∃ C, ∀ p : ℝ × EuclideanPoint n,
      (L.map fun j => |p.2 j|).prod * ‖𝔈 (cliffordFourier u p)‖ ≤
        C * Real.exp ((R + ε) * |p.1|)) ↔
      ∀ t, u t ≠ 0 → √(∑ i, t i ^ 2) ≤ R :=
  ⟨fun hF => sqrt_sum_sq_le_of_cliffordFourier_le hu huc hF,
    fun hR _ hε L => exists_prod_abs_mul_norm_cliffordFourier_le L hu huc hR hε⟩

/-- **Uniqueness** [BDS82, 30.11, pp. 249–250, "a unique testfunction"]: test functions whose
generalized Fourier transforms agree on `x₀ = 0` are equal. -/
theorem eq_of_cliffordFourier_zero_fst_eq
    {u v : EuclideanPoint n → EuclideanCliffordCoordinates n} (hu : ContDiff ℝ ∞ u)
    (huc : HasCompactSupport u) (hv : ContDiff ℝ ∞ v) (hvc : HasCompactSupport v)
    (h : ∀ x, cliffordFourier u (0, x) = cliffordFourier v (0, x)) : u = v := by
  have hF : boundaryFourier u = boundaryFourier v := by
    funext x
    have hx := h x
    rw [cliffordFourier_zero_fst_eq_boundaryFourier,
      cliffordFourier_zero_fst_eq_boundaryFourier] at hx
    exact (𝔈).symm.injective hx
  funext t
  rw [← boundaryFourier_inversion hu huc t, ← boundaryFourier_inversion hv hvc t, hF]

/-- **The characterization of `Z_(r)(m; A)`** [BDS82, 30.11, pp. 249–250], `n ≥ 1`, for `f` whose
values on `x₀ = 0` are those of the transform of a test function: let `f` be monogenic on
`ℝ^{n+1}` with `|x^β| ‖f(x)‖ ≤ C e^{(R + ε)|x₀|}` for every multi-index `β` and `ε > 0`, and
`f = Fφ` on `x₀ = 0` for a test function `φ`. Then `φ(t) = 0` for `|t| > R`, `f = Fφ`, and `φ`
is the only test function with `f = Fφ`. -/
theorem cliffordFourier_paleyWiener (hn : 1 ≤ n)
    {f : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} (hf : SmoothCKMonogenicOnNhd f univ)
    {R : ℝ}
    (hgrowth : ∀ ε > 0, ∀ L : List (Fin n), ∃ C, ∀ p : ℝ × EuclideanPoint n,
      (L.map fun j => |p.2 j|).prod * ‖𝔈 (f p)‖ ≤ C * Real.exp ((R + ε) * |p.1|))
    {u : EuclideanPoint n → EuclideanCliffordCoordinates n} (hu : ContDiff ℝ ∞ u)
    (huc : HasCompactSupport u) (h0 : ∀ x, f (0, x) = cliffordFourier u (0, x)) :
    (∀ t, u t ≠ 0 → √(∑ i, t i ^ 2) ≤ R) ∧ f = cliffordFourier u ∧
      ∀ v : EuclideanPoint n → EuclideanCliffordCoordinates n, ContDiff ℝ ∞ v →
        HasCompactSupport v → f = cliffordFourier v → v = u := by
  have hfu : f = cliffordFourier u :=
    eq_cliffordFourier hn hu.continuous huc hf fun x => by
      rw [h0 x, cliffordFourier_zero_fst]
  refine ⟨sqrt_sum_sq_le_of_cliffordFourier_le hu huc (hfu ▸ hgrowth), hfu,
    fun v hv hvc hfv => ?_⟩
  exact eq_of_cliffordFourier_zero_fst_eq hv hvc hu huc fun x => by rw [← hfv, hfu]

end CliffordAnalysis
