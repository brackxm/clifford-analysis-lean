/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.CKSmooth.RadonDomainsOptimal
public import CliffordAnalysis.Transform.Radon

/-!
# The generalized Radon transform on the domains `Π̃(R)` and `Π*(R)`

[BDS82, 33.12, p. 292] states, "in a completely analogous way" to 33.11, that for an analytic
functional `T` on the closure of `Λ̃(R) = {∑ⱼ Rⱼ |zⱼ| < 1}`, respectively of
`B*(0, R) = {|z| < R}`, the generalized Radon transform `𝒫(T)` of 33.10 is left monogenic in
`Π̃(R) = {|x₀| + |xⱼ| < Rⱼ for all j}`, respectively `Π*(R) = {|x₀| + |x| < 1/R}` (the domains of
[BDS82, 33.2, p. 285], `radonDomainTilde`, `radonDomainStar`), with a multiple Taylor series about
the origin converging absolutely there. This module proves it for densities on the real parameter
space, as `Transform/Radon.lean` does for 33.11: for `φ` continuous with compact support,

* `supp φ ⊆ {∑ⱼ Rⱼ |tⱼ| ≤ 1}`, `Rⱼ > 0`: `𝒫φ` is monogenic in `Π̃(R)`
  (`smoothCKMonogenicOnNhd_generalizedRadonTransform_radonDomainTilde`), and in every point of
  `Π̃(R)`,
  `𝒫φ(x) = ∑ₖ ∫ p(x, t)ᵏ φ(t) dt` with `∑ₖ ‖∫ p(x, t)ᵏ φ(t) dt‖ < ∞`
  (`hasSum_generalizedRadonTransform_radonDomainTilde`);
* `supp φ ⊆ {|t| ≤ R}`, `R > 0`: the same in `Π*(R)`
  (`smoothCKMonogenicOnNhd_generalizedRadonTransform_radonDomainStar`,
  `hasSum_generalizedRadonTransform_radonDomainStar`).

Both rest on one estimate (`hasSum_generalizedRadonTransform_of_le`, `Transform/Radon.lean`): if
`|⟨x, t⟩| + |x₀| |t| ≤ q < 1` on the support, then `|ζ| ≤ q` for `ζ = ⟨x, t⟩ + i x₀ |t|`,
`‖p(x, t)ᵏ‖ ≤ B qᵏ` uniformly in `t`, and the geometric series is integrated term by term. On
`Π̃(R)` the estimate is `|⟨x, t⟩| + |x₀| |t| ≤ ∑ⱼ (|x₀| + |xⱼ|) |tⱼ| ≤ maxⱼ (|x₀| + |xⱼ|)/Rⱼ`, on
`Π*(R)` it is `(|x₀| + |x|) |t| ≤ R (|x₀| + |x|)` by Cauchy–Schwarz.

As for 33.11, the series is the series in the inner spherical monogenics `p(x, t)ᵏ` before the
source's multinomial expansion (33.1). The analytic functionals on the complex domains, and
Martineau's duality theorem of [BDS82, 33.13, p. 292] (the map `T ↦ ⟨T_ξ, 1/(1 − ⟨ξ, z⟩)⟩` is a
topological isomorphism `𝒪'(Ω̄*) → 𝒪(Ω̂*)`), which the source uses for the converse 33.14, are
not formalized.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv n
local notation "𝕄" => cliffordMulCoord n
local notation "ιₙ" => CliffordAlgebra.ι (euclideanQuadraticForm n)

/-- The Radon transform is monogenic on an open set where `|⟨x, t⟩| + |x₀| |t| < 1` for every `t`
in the support. -/
theorem smoothCKMonogenicOnNhd_generalizedRadonTransform_of_lt
    {u : EuclideanPoint n → EuclideanCliffordCoordinates n} (hu : Continuous u)
    (huc : HasCompactSupport u) {U : Set (ℝ × EuclideanPoint n)} (hU : IsOpen U)
    (hUt : ∀ p ∈ U, ∀ t ∈ tsupport u, |∑ j, p.2 j * t j| + |p.1| * √(∑ j, t j ^ 2) < 1) :
    SmoothCKMonogenicOnNhd (generalizedRadonTransform u) U := by
  refine smoothCKMonogenicOnNhd_generalizedRadonTransform hu huc hU fun p hp t ht => ?_
  have h := hUt p hp t ht
  have hlt : ∑ j, p.2 j * t j < 1 := by
    have : 0 ≤ |p.1| * √(∑ j, t j ^ 2) := by positivity
    linarith [le_abs_self (∑ j, p.2 j * t j)]
  rw [radonDen, radonInner_radonParam]
  have h1 : 0 < (1 - ∑ j, p.2 j * t j) ^ 2 := by
    have : 0 < 1 - ∑ j, p.2 j * t j := by linarith
    positivity
  exact (add_pos_of_pos_of_nonneg h1 (by positivity)).ne'

@[deprecated (since := "2026-11-18")] alias smoothCKMonogenicOnNhd_radonTransform_of_lt :=
  smoothCKMonogenicOnNhd_generalizedRadonTransform_of_lt

/-! ### The domain `Π̃(R)` -/

/-- `|t| ≤ ∑ⱼ |tⱼ|`. -/
theorem sqrt_sum_sq_le_sum_abs (t : EuclideanPoint n) : √(∑ j, t j ^ 2) ≤ ∑ j, |t j| := by
  refine Real.sqrt_le_iff.2 ⟨Finset.sum_nonneg fun j _ => abs_nonneg _, ?_⟩
  calc ∑ j, t j ^ 2 = ∑ j, |t j| ^ 2 := by simp only [sq_abs]
    _ ≤ (∑ j, |t j|) ^ 2 := Finset.sum_sq_le_sq_sum_of_nonneg fun j _ => abs_nonneg _

/-- The estimate on `Π̃(R)`: for `x ∈ Π̃(R)` there is `q < 1` with
`|⟨x, t⟩| + |x₀| |t| ≤ q` whenever `∑ⱼ Rⱼ |tⱼ| ≤ 1`, `q = maxⱼ (|x₀| + |xⱼ|)/Rⱼ`. -/
theorem exists_bound_radonDomainTilde {R : EuclideanPoint n} (hR : ∀ j, 0 < R j)
    {p : ℝ × EuclideanPoint n} (hp : p ∈ radonDomainTilde R) :
    ∃ q, 0 ≤ q ∧ q < 1 ∧ ∀ t : EuclideanPoint n, ∑ j, R j * |t j| ≤ 1 →
      |∑ j, p.2 j * t j| + |p.1| * √(∑ j, t j ^ 2) ≤ q := by
  have hq : ∃ q, 0 ≤ q ∧ q < 1 ∧ ∀ j, |p.1| + |p.2 j| ≤ q * R j := by
    rcases isEmpty_or_nonempty (Fin n) with hn | hn
    · exact ⟨0, le_rfl, one_pos, fun j => isEmptyElim j⟩
    obtain ⟨j₀, hj₀⟩ := Finite.exists_max fun j => (|p.1| + |p.2 j|) / R j
    refine ⟨(|p.1| + |p.2 j₀|) / R j₀, div_nonneg (by positivity) (hR j₀).le,
      (div_lt_one (hR j₀)).2 (hp j₀), fun j => ?_⟩
    rw [← div_le_iff₀ (hR j)]
    exact hj₀ j
  obtain ⟨q, hq0, hq1, hqj⟩ := hq
  refine ⟨q, hq0, hq1, fun t ht => ?_⟩
  calc |∑ j, p.2 j * t j| + |p.1| * √(∑ j, t j ^ 2)
      ≤ ∑ j, |p.2 j| * |t j| + |p.1| * ∑ j, |t j| := by
        gcongr
        · exact (Finset.abs_sum_le_sum_abs _ _).trans_eq (by simp only [abs_mul])
        · exact sqrt_sum_sq_le_sum_abs t
    _ = ∑ j, (|p.1| + |p.2 j|) * |t j| := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
    _ ≤ ∑ j, q * R j * |t j| :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hqj j) (abs_nonneg _)
    _ = q * ∑ j, R j * |t j| := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
    _ ≤ q := by nlinarith

/-- **The Radon transform of a density on the closure of `Λ̃(R)` is monogenic in `Π̃(R)`**
[BDS82, 33.12, p. 292], for densities supported in `∑ⱼ Rⱼ |tⱼ| ≤ 1`, `Rⱼ > 0`. -/
theorem smoothCKMonogenicOnNhd_generalizedRadonTransform_radonDomainTilde
    {u : EuclideanPoint n → EuclideanCliffordCoordinates n} (hu : Continuous u)
    (huc : HasCompactSupport u) {R : EuclideanPoint n} (hR : ∀ j, 0 < R j)
    (hsupp : tsupport u ⊆ {t | ∑ j, R j * |t j| ≤ 1}) :
    SmoothCKMonogenicOnNhd (generalizedRadonTransform u) (radonDomainTilde R) :=
  smoothCKMonogenicOnNhd_generalizedRadonTransform_of_lt hu huc (isOpen_radonDomainTilde R)
    fun p hp t ht => by
      obtain ⟨q, -, hq1, hq⟩ := exists_bound_radonDomainTilde hR hp
      exact (hq t (hsupp ht)).trans_lt hq1

@[deprecated (since := "2026-11-18")]
alias smoothCKMonogenicOnNhd_radonTransform_radonDomainTilde :=
  smoothCKMonogenicOnNhd_generalizedRadonTransform_radonDomainTilde

/-- **The Radon transform on `Π̃(R)` as an absolutely convergent series** [BDS82, 33.12,
p. 292]: for a density supported in `∑ⱼ Rⱼ |tⱼ| ≤ 1`, `Rⱼ > 0`, and `x ∈ Π̃(R)`,
`𝒫φ(x) = ∑ₖ ∫ p(x, t)ᵏ φ(t) dt`, in coordinates, with `∑ₖ ‖∫ p(x, t)ᵏ φ(t) dt‖ < ∞`. -/
theorem hasSum_generalizedRadonTransform_radonDomainTilde
    {u : EuclideanPoint n → EuclideanCliffordCoordinates n} (hu : Continuous u)
    (huc : HasCompactSupport u) {R : EuclideanPoint n} (hR : ∀ j, 0 < R j)
    (hsupp : tsupport u ⊆ {t | ∑ j, R j * |t j| ≤ 1}) {p : ℝ × EuclideanPoint n}
    (hp : p ∈ radonDomainTilde R) :
    HasSum (fun k => ∫ t, 𝕄 (𝔈 (planeWavePoly (radonParam t) p ^ k)) (u t))
        (𝔈 (generalizedRadonTransform u p)) ∧
      Summable fun k => ‖∫ t, 𝕄 (𝔈 (planeWavePoly (radonParam t) p ^ k)) (u t)‖ := by
  obtain ⟨q, hq0, hq1, hq⟩ := exists_bound_radonDomainTilde hR hp
  exact hasSum_generalizedRadonTransform_of_le hu huc hq0 hq1 fun t ht => hq t (hsupp ht)

@[deprecated (since := "2026-11-18")] alias hasSum_radonTransform_radonDomainTilde :=
  hasSum_generalizedRadonTransform_radonDomainTilde

/-! ### The domain `Π*(R)` -/

/-- The estimate on `Π*(R)`: for `|t| ≤ R`, `|⟨x, t⟩| + |x₀| |t| ≤ R (|x₀| + |x|)`. -/
theorem abs_sum_mul_add_le_radonDomainStar {R : ℝ} (p : ℝ × EuclideanPoint n)
    {t : EuclideanPoint n} (ht : √(∑ j, t j ^ 2) ≤ R) :
    |∑ j, p.2 j * t j| + |p.1| * √(∑ j, t j ^ 2) ≤ R * (|p.1| + √(∑ j, p.2 j ^ 2)) := by
  have hcs : |∑ j, p.2 j * t j| ≤ √(∑ j, p.2 j ^ 2) * √(∑ j, t j ^ 2) := by
    calc |∑ j, p.2 j * t j| ≤ ∑ j, |p.2 j| * |t j| :=
          (Finset.abs_sum_le_sum_abs _ _).trans_eq (by simp only [abs_mul])
      _ ≤ √(∑ j, |p.2 j| ^ 2) * √(∑ j, |t j| ^ 2) := Real.sum_mul_le_sqrt_mul_sqrt _ _ _
      _ = √(∑ j, p.2 j ^ 2) * √(∑ j, t j ^ 2) := by simp only [sq_abs]
  have h1 : √(∑ j, p.2 j ^ 2) * √(∑ j, t j ^ 2) ≤ √(∑ j, p.2 j ^ 2) * R :=
    mul_le_mul_of_nonneg_left ht (Real.sqrt_nonneg _)
  have h2 : |p.1| * √(∑ j, t j ^ 2) ≤ |p.1| * R := mul_le_mul_of_nonneg_left ht (abs_nonneg _)
  nlinarith

theorem radonDomainStar_bound_lt_one {R : ℝ} (hR : 0 < R) {p : ℝ × EuclideanPoint n}
    (hp : p ∈ radonDomainStar R) : R * (|p.1| + √(∑ j, p.2 j ^ 2)) < 1 := by
  have hp' : |p.1| + √(∑ j, p.2 j ^ 2) < R⁻¹ := hp
  calc R * (|p.1| + √(∑ j, p.2 j ^ 2)) < R * R⁻¹ := mul_lt_mul_of_pos_left hp' hR
    _ = 1 := mul_inv_cancel₀ hR.ne'

/-- **The Radon transform of a density on the closed ball `B̄(0, R)` is monogenic in `Π*(R)`**
[BDS82, 33.12, p. 292], for densities supported in `|t| ≤ R`, `R > 0`. -/
theorem smoothCKMonogenicOnNhd_generalizedRadonTransform_radonDomainStar
    {u : EuclideanPoint n → EuclideanCliffordCoordinates n} (hu : Continuous u)
    (huc : HasCompactSupport u) {R : ℝ} (hR : 0 < R)
    (hsupp : tsupport u ⊆ {t | √(∑ j, t j ^ 2) ≤ R}) :
    SmoothCKMonogenicOnNhd (generalizedRadonTransform u) (radonDomainStar R) :=
  smoothCKMonogenicOnNhd_generalizedRadonTransform_of_lt hu huc (isOpen_radonDomainStar R)
    fun p hp _ ht => (abs_sum_mul_add_le_radonDomainStar p (hsupp ht)).trans_lt
      (radonDomainStar_bound_lt_one hR hp)

@[deprecated (since := "2026-11-18")] alias smoothCKMonogenicOnNhd_radonTransform_radonDomainStar :=
  smoothCKMonogenicOnNhd_generalizedRadonTransform_radonDomainStar

/-- **The Radon transform on `Π*(R)` as an absolutely convergent series** [BDS82, 33.12,
p. 292]: for a density supported in `|t| ≤ R`, `R > 0`, and `x ∈ Π*(R)`,
`𝒫φ(x) = ∑ₖ ∫ p(x, t)ᵏ φ(t) dt`, in coordinates, with `∑ₖ ‖∫ p(x, t)ᵏ φ(t) dt‖ < ∞`. -/
theorem hasSum_generalizedRadonTransform_radonDomainStar
    {u : EuclideanPoint n → EuclideanCliffordCoordinates n} (hu : Continuous u)
    (huc : HasCompactSupport u) {R : ℝ} (hR : 0 < R)
    (hsupp : tsupport u ⊆ {t | √(∑ j, t j ^ 2) ≤ R}) {p : ℝ × EuclideanPoint n}
    (hp : p ∈ radonDomainStar R) :
    HasSum (fun k => ∫ t, 𝕄 (𝔈 (planeWavePoly (radonParam t) p ^ k)) (u t))
        (𝔈 (generalizedRadonTransform u p)) ∧
      Summable fun k => ‖∫ t, 𝕄 (𝔈 (planeWavePoly (radonParam t) p ^ k)) (u t)‖ :=
  hasSum_generalizedRadonTransform_of_le hu huc (mul_nonneg hR.le (by positivity))
    (radonDomainStar_bound_lt_one hR hp)
    fun t ht => abs_sum_mul_add_le_radonDomainStar p (hsupp ht)

@[deprecated (since := "2026-11-18")] alias hasSum_radonTransform_radonDomainStar :=
  hasSum_generalizedRadonTransform_radonDomainStar

end CliffordAnalysis
