/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedPower.HarmonicGeneralizedCK
public import CliffordAnalysis.CKSmooth.GeneralizedCKGaussian

/-!
# Examples of harmonic generalized CK extensions

[DG26, §3, Examples, p. 12]. The three examples after Proposition 3.3 compute
`HGCK[A₀, A₁]` (`harmonicGeneralizedCK`) for exponential and Gaussian initial functions, from
(3.9), (3.15) and (3.16). The source's `m` is the library's `n ≥ 1`; `J̃_ν(ρ) = ρ^{−ν} J_ν(ρ)`,
`J_ν = besselJ ν`; `H_k` are the probabilists' Hermite polynomials (`Polynomial.hermite`); a real
initial function `a` is `fun t => a t • 𝔈 1` in coordinates, and the source's `ω|x|^{2ℓ+1}` is
written `x|x|^{2ℓ}`.

* **Example 1**, `A₀ = A₁ = e^{x₀}`, as printed, for `|x| > 0`
  (`harmonicGeneralizedCK_exp_exp`):
  `HGCK[A₀, A₁] = Γ(m/2) 2^{m/2−1} (J̃_{m/2−1}(|x|) + m J̃_{m/2}(|x|) x) e^{x₀}`.
* **Example 2**, corrected to `A₀ = e^{x₀}`, `A₁ = −x₀ e^{−x₀²/2}`
  (`harmonicGeneralizedCK_exp_gaussianDeriv`), for `|x| > 0`:
  `HGCK[A₀, A₁] = Γ(m/2)[2^{m/2−1} J̃_{m/2−1}(|x|) e^{x₀}
    − m ∑_ℓ (−1)^ℓ |x|^{2ℓ} H_{2ℓ+1}(x₀)/(Γ(m/2 + ℓ + 1) 2^{2ℓ+1} ℓ!) x e^{−x₀²/2}]`,
  through Remark 3.2 (`harmonicGeneralizedCK_add_zero`), the even–odd split
  (`harmonicGeneralizedCK_eq_half`) and (3.16) at `x` and `−x`
  (`generalizedCKAnalytic_gaussian_eq`).
* **Example 3**, corrected to `A₀ = e^{−x₀²/2}`, `A₁ = e^{x₀}`
  (`harmonicGeneralizedCK_gaussian_exp`), for `|x| > 0`:
  `HGCK[A₀, A₁] = Γ(m/2)[∑_ℓ (−1)^ℓ |x|^{2ℓ} H_{2ℓ}(x₀)/(Γ(m/2 + ℓ) 2^{2ℓ} ℓ!) e^{−x₀²/2}
    + m 2^{m/2−1} J̃_{m/2}(|x|) x e^{x₀}]`.

## Departures from the source

* **Example 2 as printed fails** (`not_harmonicGeneralizedCK_exp_gaussian_printed`). The source
  takes `A₁ = −2x₀ e^{−x₀²}`, primitive `𝒜₁ = e^{−x₀²}`, but substitutes (3.16), the extension of
  `e^{−x₀²/2}`; its display is the extension for `A₁ = −x₀ e^{−x₀²/2}`. Were the display also the
  extension of the printed couple off the axis, the two extensions would agree off the axis, and
  on it, where both are `A₀` (`harmonicGeneralizedCK_axis`); then `∂_x` at `(1, 0)` would agree,
  `−m A₁(1)` (`smoothCKSpatialDirac_harmonicGeneralizedCK_axis`), i.e. `−2e^{−1} = −e^{−1/2}`.
* **Example 3 as printed fails twice** (`not_harmonicGeneralizedCK_gaussian_exp_printed`): its
  scalar part is the extension of `e^{−x₀²/2}`, not of the printed `A₀ = e^{−x₀²}`, and its vector
  part lacks the factor `2^{m/2−1}` of (3.15). The printed display is refuted off the axis: it is
  `HGCK[e^{−x₀²/2}, 0] + 2^{1−m/2} HGCK[0, e^{x₀}]` there, so equality with
  `HGCK[e^{−x₀²}, e^{x₀}]` off the axis would give it on the axis by continuity (each extension is
  harmonic near the axis, `exists_smoothCKHarmonicOnNhd_harmonicGeneralizedCK`), and at `(1, 0)`
  the values are `e^{−1}` and `e^{−1/2}`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Real Polynomial Set

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv n
local notation "ιₙ" => CliffordAlgebra.ι (euclideanQuadraticForm n)

/-! ## Auxiliary computations -/

private theorem iteratedDeriv_exp_smul (v : EuclideanCliffordCoordinates n) (k : ℕ) (t : ℝ) :
    iteratedDeriv k (fun u => exp u • v) t = exp t • v := by
  rw [iteratedDeriv_smul_const (by fun_prop : ContDiffAt ℝ k (fun u => exp u) t) v,
    iteratedDeriv_eq_iterate, Real.iter_deriv_exp]

private theorem besselEvenOp_exp (hn : n ≠ 0) (v : EuclideanCliffordCoordinates n) (t : ℝ)
    {r : ℝ} (hr : 0 < r) :
    generalizedCKBesselEvenOp n r (fun u => exp u • v) t =
      (generalizedCKBesselEven n r * exp t) • v := by
  rw [generalizedCKBesselEvenOp, generalizedCKBesselEven_eq_tsum hn hr, ← tsum_mul_right,
    ← ((summable_generalizedCKEvenCoeff_mul hn r).mul_right (exp t)).tsum_smul_const]
  refine tsum_congr fun k => ?_
  rw [iteratedDeriv_exp_smul, smul_smul]

private theorem besselOddOp_exp (hn : n ≠ 0) (v : EuclideanCliffordCoordinates n) (t : ℝ)
    {r : ℝ} (hr : 0 < r) :
    generalizedCKBesselOddOp n r (fun u => exp u • v) t =
      (generalizedCKBesselOdd n r * exp t) • v := by
  rw [generalizedCKBesselOddOp, generalizedCKBesselOdd_eq_tsum hn hr, ← tsum_mul_right,
    ← ((summable_generalizedCKOddCoeff_mul hn r).mul_right (exp t)).tsum_smul_const]
  refine tsum_congr fun k => ?_
  rw [iteratedDeriv_exp_smul, smul_smul]

private theorem besselEvenOp_zero (r t : ℝ) :
    generalizedCKBesselEvenOp n r (0 : ℝ → EuclideanCliffordCoordinates n) t = 0 := by
  simp [generalizedCKBesselEvenOp]

private theorem besselOddOp_zero (r t : ℝ) :
    generalizedCKBesselOddOp n r (0 : ℝ → EuclideanCliffordCoordinates n) t = 0 := by
  simp [generalizedCKBesselOddOp]

private theorem deriv_gaussian_smul (v : EuclideanCliffordCoordinates n) :
    deriv (fun u => exp (-(u ^ 2 / 2)) • v) = fun u => (-u * exp (-(u ^ 2 / 2))) • v := by
  funext t
  have h := iteratedDeriv_gaussian_smul v 1 t
  rw [iteratedDeriv_one] at h
  rw [h]
  simp

private theorem tsum_axisTerm (g : ℝ → EuclideanCliffordCoordinates n) (t : ℝ)
    (x : EuclideanPoint n) :
    ∑' j, generalizedCKAxisTerm g t x j = 𝔈 (generalizedCKAnalytic g (t, x)) := by
  rw [generalizedCKAnalytic, LinearEquiv.apply_symm_apply]
  rfl

private theorem summable_axisTerm_zero (t : ℝ) (x : EuclideanPoint n) :
    Summable (generalizedCKAxisTerm (0 : ℝ → EuclideanCliffordCoordinates n) t x) := by
  have e : generalizedCKAxisTerm (0 : ℝ → EuclideanCliffordCoordinates n) t x = 0 :=
    funext (generalizedCKAxisTerm_zero _ _)
  rw [e]
  exact summable_zero

/-- `HGCK[e^{x₀}, 0] = Γ(m/2) 2^{m/2−1} J̃_{m/2−1}(|x|) e^{x₀}` for `|x| > 0`. -/
private theorem harmonicGeneralizedCK_exp_zero (hn : n ≠ 0) (t : ℝ) {x : EuclideanPoint n}
    (hx : 0 < euclideanNorm x) :
    𝔈 (harmonicGeneralizedCK n (fun u => exp u • 𝔈 1) 0 (t, x)) =
      (Gamma (n / 2) * 2 ^ ((n : ℝ) / 2 - 1) * (euclideanNorm x ^ (-((n : ℝ) / 2 - 1)) *
        besselJ ((n : ℝ) / 2 - 1) (euclideanNorm x)) * exp t) • 𝔈 1 := by
  rw [euclideanCliffordCoordinateEquiv_harmonicGeneralizedCK]
  dsimp only
  rw [besselEvenOp_exp hn _ t hx, besselOddOp_zero, map_zero, mul_zero, map_zero, smul_zero,
    add_zero, generalizedCKBesselEven_eq_besselTilde hx]

/-- `HGCK[0, e^{x₀}] = m Γ(m/2) 2^{m/2−1} J̃_{m/2}(|x|) x e^{x₀}` for `|x| > 0`. -/
private theorem harmonicGeneralizedCK_zero_exp (hn : n ≠ 0) (t : ℝ) {x : EuclideanPoint n}
    (hx : 0 < euclideanNorm x) :
    𝔈 (harmonicGeneralizedCK n 0 (fun u => exp u • 𝔈 1) (t, x)) =
      ((n : ℝ) * (Gamma (n / 2) * 2 ^ ((n : ℝ) / 2 - 1) * (euclideanNorm x ^ (-((n : ℝ) / 2)) *
        besselJ ((n : ℝ) / 2) (euclideanNorm x)) * exp t)) • 𝔈 (ιₙ x) := by
  rw [euclideanCliffordCoordinateEquiv_harmonicGeneralizedCK]
  dsimp only
  rw [besselEvenOp_zero, besselOddOp_exp hn _ t hx, zero_add, map_smul,
    LinearEquiv.symm_apply_apply, mul_smul_comm, mul_one, map_smul, smul_smul,
    generalizedCKBesselOdd_eq_besselTilde hx]

/-- `HGCK[e^{−x₀²/2}, 0]` is the even part of (3.16), on all of `ℝ^{n+1}`. -/
private theorem harmonicGeneralizedCK_gaussian_zero (hn : n ≠ 0) (t : ℝ) (x : EuclideanPoint n) :
    𝔈 (harmonicGeneralizedCK n (fun u => exp (-(u ^ 2 / 2)) • 𝔈 1) 0 (t, x)) =
      (Gamma (n / 2) * (∑' ℓ : ℕ, (-1) ^ ℓ * euclideanNorm x ^ (2 * ℓ) *
          aeval t (hermite (2 * ℓ)) / (Gamma (n / 2 + ℓ) * 2 ^ (2 * ℓ) * ℓ.factorial)) *
          exp (-(t ^ 2 / 2))) • 𝔈 1 := by
  have hd : deriv (0 : ℝ → EuclideanCliffordCoordinates n) =ᶠ[𝓝 t] 0 := by
    rw [show deriv (0 : ℝ → EuclideanCliffordCoordinates n) = 0 from funext fun s => by simp]
  rw [harmonicGeneralizedCK_eq_half EventuallyEq.rfl hd
    (summable_generalizedCKAxisTerm_gaussian hn _ t x) (summable_axisTerm_zero t x)]
  simp only [generalizedCKAxisTerm_zero, tsum_zero, sub_self, smul_zero, add_zero]
  rw [tsum_axisTerm, tsum_axisTerm, generalizedCKAnalytic_gaussian_eq hn,
    generalizedCKAnalytic_gaussian_eq hn, euclideanNorm_neg]
  simp only [map_neg, neg_mul]
  module

/-- `HGCK[0, −x₀e^{−x₀²/2}]` is `m` times the odd part of (3.16), on all of `ℝ^{n+1}`. -/
private theorem harmonicGeneralizedCK_zero_gaussianDeriv (hn : n ≠ 0) (t : ℝ)
    (x : EuclideanPoint n) :
    𝔈 (harmonicGeneralizedCK n 0 (fun u => (-u * exp (-(u ^ 2 / 2))) • 𝔈 1) (t, x)) =
      -(((n : ℝ) * (Gamma (n / 2) * (∑' ℓ : ℕ, (-1) ^ ℓ * euclideanNorm x ^ (2 * ℓ) *
          aeval t (hermite (2 * ℓ + 1)) /
            (Gamma (n / 2 + ℓ + 1) * 2 ^ (2 * ℓ + 1) * ℓ.factorial)) *
          exp (-(t ^ 2 / 2)))) • 𝔈 (ιₙ x)) := by
  have hd : deriv (fun u => exp (-(u ^ 2 / 2)) • 𝔈 1) =ᶠ[𝓝 t]
      fun u => (-u * exp (-(u ^ 2 / 2))) • 𝔈 1 := by
    rw [deriv_gaussian_smul]
  rw [harmonicGeneralizedCK_eq_half EventuallyEq.rfl hd (summable_axisTerm_zero t x)
    (summable_generalizedCKAxisTerm_gaussian hn _ t x)]
  simp only [generalizedCKAxisTerm_zero, tsum_zero, add_zero, smul_zero, zero_add]
  rw [tsum_axisTerm, tsum_axisTerm, generalizedCKAnalytic_gaussian_eq hn,
    generalizedCKAnalytic_gaussian_eq hn, euclideanNorm_neg]
  simp only [map_neg, LinearEquiv.symm_apply_apply, mul_one]
  module

/-! ## Example 1 -/

/-- **[DG26, §3, Example 1, p. 12]**, `n ≥ 1`, `|x| > 0`: for `A₀(x₀) = A₁(x₀) = e^{x₀}`,

`HGCK[A₀, A₁](x₀, x) = Γ(m/2) 2^{m/2−1} (J̃_{m/2−1}(|x|) + m J̃_{m/2}(|x|) x) e^{x₀}`,

`J̃_ν(ρ) = ρ^{−ν} J_ν(ρ)`, in coordinates. -/
theorem harmonicGeneralizedCK_exp_exp (hn : n ≠ 0) (t : ℝ) {x : EuclideanPoint n}
    (hx : 0 < euclideanNorm x) :
    𝔈 (harmonicGeneralizedCK n (fun u => exp u • 𝔈 1) (fun u => exp u • 𝔈 1) (t, x)) =
      (Gamma (n / 2) * 2 ^ ((n : ℝ) / 2 - 1) * exp t) •
        ((euclideanNorm x ^ (-((n : ℝ) / 2 - 1)) *
            besselJ ((n : ℝ) / 2 - 1) (euclideanNorm x)) • 𝔈 1 +
          ((n : ℝ) * (euclideanNorm x ^ (-((n : ℝ) / 2)) *
            besselJ ((n : ℝ) / 2) (euclideanNorm x))) • 𝔈 (ιₙ x)) := by
  rw [harmonicGeneralizedCK_add_zero, map_add, harmonicGeneralizedCK_exp_zero hn t hx,
    harmonicGeneralizedCK_zero_exp hn t hx]
  module

/-! ## Example 2 -/

/-- **[DG26, §3, Example 2, p. 12], corrected**, `n ≥ 1`, `|x| > 0`: for `A₀(x₀) = e^{x₀}` and
`A₁(x₀) = −x₀ e^{−x₀²/2}` (primitive `e^{−x₀²/2}`, whose extension is (3.16)),

`HGCK[A₀, A₁](x₀, x) = Γ(m/2)[2^{m/2−1} J̃_{m/2−1}(|x|) e^{x₀}
  − m ∑_ℓ (−1)^ℓ |x|^{2ℓ} H_{2ℓ+1}(x₀)/(Γ(m/2 + ℓ + 1) 2^{2ℓ+1} ℓ!) x e^{−x₀²/2}]`,

in coordinates. The source prints this display for `A₁(x₀) = −2x₀ e^{−x₀²}`
(`not_harmonicGeneralizedCK_exp_gaussian_printed`). -/
theorem harmonicGeneralizedCK_exp_gaussianDeriv (hn : n ≠ 0) (t : ℝ) {x : EuclideanPoint n}
    (hx : 0 < euclideanNorm x) :
    𝔈 (harmonicGeneralizedCK n (fun u => exp u • 𝔈 1)
        (fun u => (-u * exp (-(u ^ 2 / 2))) • 𝔈 1) (t, x)) =
      Gamma (n / 2) • ((2 ^ ((n : ℝ) / 2 - 1) * (euclideanNorm x ^ (-((n : ℝ) / 2 - 1)) *
          besselJ ((n : ℝ) / 2 - 1) (euclideanNorm x)) * exp t) • 𝔈 1 -
        ((n : ℝ) * (∑' ℓ : ℕ, (-1) ^ ℓ * euclideanNorm x ^ (2 * ℓ) *
          aeval t (hermite (2 * ℓ + 1)) /
            (Gamma (n / 2 + ℓ + 1) * 2 ^ (2 * ℓ + 1) * ℓ.factorial)) *
          exp (-(t ^ 2 / 2))) • 𝔈 (ιₙ x)) := by
  rw [harmonicGeneralizedCK_add_zero, map_add, harmonicGeneralizedCK_exp_zero hn t hx,
    harmonicGeneralizedCK_zero_gaussianDeriv hn t x]
  module

/-- `HGCK[A₀, A₁]` is determined by its values off the axis. -/
private theorem harmonicGeneralizedCK_eq_of_offAxis {A₀ A₁ A₁' : ℝ → EuclideanCliffordCoordinates n}
    (h : ∀ p : ℝ × EuclideanPoint n, 0 < euclideanNorm p.2 →
      harmonicGeneralizedCK n A₀ A₁ p = harmonicGeneralizedCK n A₀ A₁' p) :
    harmonicGeneralizedCK n A₀ A₁ = harmonicGeneralizedCK n A₀ A₁' := by
  funext p
  by_cases hp : 0 < euclideanNorm p.2
  · exact h p hp
  · have h0 : p.2 = 0 := by
      by_contra h0
      exact hp (euclideanNorm_pos_of_ne_zero h0)
    obtain ⟨t, x⟩ := p
    dsimp only at h0
    subst h0
    apply (𝔈).injective
    rw [harmonicGeneralizedCK_axis, harmonicGeneralizedCK_axis]

/-- **[DG26, §3, Example 2, p. 12] as printed fails**, `n ≥ 1`: for `A₀(x₀) = e^{x₀}` and the
printed `A₁(x₀) = −2x₀ e^{−x₀²}`, the printed display (the right side of
`harmonicGeneralizedCK_exp_gaussianDeriv`) is not `HGCK[A₀, A₁]` off the axis: it is the
extension of `A₁(x₀) = −x₀ e^{−x₀²/2}`, and two extensions agreeing off the axis agree everywhere,
so `∂_x` at `(1, 0)` would give `−2e^{−1} = −e^{−1/2}`
(`smoothCKSpatialDirac_harmonicGeneralizedCK_axis`). -/
theorem not_harmonicGeneralizedCK_exp_gaussian_printed (hn : n ≠ 0) :
    ¬ ∀ p : ℝ × EuclideanPoint n, 0 < euclideanNorm p.2 →
      𝔈 (harmonicGeneralizedCK n (fun u => exp u • 𝔈 1)
          (fun u => (-2 * u * exp (-u ^ 2)) • 𝔈 1) p) =
        Gamma (n / 2) • ((2 ^ ((n : ℝ) / 2 - 1) * (euclideanNorm p.2 ^ (-((n : ℝ) / 2 - 1)) *
            besselJ ((n : ℝ) / 2 - 1) (euclideanNorm p.2)) * exp p.1) • 𝔈 1 -
          ((n : ℝ) * (∑' ℓ : ℕ, (-1) ^ ℓ * euclideanNorm p.2 ^ (2 * ℓ) *
            aeval p.1 (hermite (2 * ℓ + 1)) /
              (Gamma (n / 2 + ℓ + 1) * 2 ^ (2 * ℓ + 1) * ℓ.factorial)) *
            exp (-(p.1 ^ 2 / 2))) • 𝔈 (ιₙ p.2)) := by
  intro h
  have hEq := harmonicGeneralizedCK_eq_of_offAxis (A₀ := fun u => exp u • 𝔈 1)
    (A₁ := fun u => (-2 * u * exp (-u ^ 2)) • 𝔈 1)
    (A₁' := fun u => (-u * exp (-(u ^ 2 / 2))) • 𝔈 1) fun p hp => by
      apply (𝔈).injective
      rw [h p hp]
      obtain ⟨t, x⟩ := p
      exact (harmonicGeneralizedCK_exp_gaussianDeriv hn t hp).symm
  have h1 := smoothCKSpatialDirac_harmonicGeneralizedCK_axis hn (t := 1)
    (A₀ := fun u => exp u • 𝔈 1) (A₁ := fun u => (-2 * u * exp (-u ^ 2)) • 𝔈 1)
    (by fun_prop) (by fun_prop)
  have h2 := smoothCKSpatialDirac_harmonicGeneralizedCK_axis hn (t := 1)
    (A₀ := fun u => exp u • 𝔈 1) (A₁ := fun u => (-u * exp (-(u ^ 2 / 2))) • 𝔈 1)
    (by fun_prop) (by fun_prop)
  rw [hEq, h2, neg_inj, smul_smul, smul_smul] at h1
  have hv : 𝔈 1 ≠ 0 := (𝔈).map_ne_zero_iff.2 euclideanClifford_one_ne_zero
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have h3 := smul_left_injective ℝ hv h1
  have h4 : exp (-(1 / 2 : ℝ)) = 2 * exp (-1) := by
    have := mul_left_cancel₀ hn' h3
    norm_num at this ⊢
    linarith
  have h5 : exp (-1 : ℝ) = exp (-(1 / 2 : ℝ)) ^ 2 := by
    rw [← exp_nat_mul]
    norm_num
  have hy : 0 < exp (-(1 / 2 : ℝ)) := exp_pos _
  have h6 : exp (-(1 / 2 : ℝ)) = 1 / 2 := by
    rw [h5] at h4
    nlinarith
  have h7 := add_one_lt_exp (x := -(1 / 2 : ℝ)) (by norm_num)
  linarith

/-! ## Example 3 -/

/-- **[DG26, §3, Example 3, p. 12], corrected**, `n ≥ 1`, `|x| > 0`: for `A₀(x₀) = e^{−x₀²/2}`
and `A₁(x₀) = e^{x₀}`,

`HGCK[A₀, A₁](x₀, x) = Γ(m/2)[∑_ℓ (−1)^ℓ |x|^{2ℓ} H_{2ℓ}(x₀)/(Γ(m/2 + ℓ) 2^{2ℓ} ℓ!) e^{−x₀²/2}
  + m 2^{m/2−1} J̃_{m/2}(|x|) x e^{x₀}]`,

in coordinates. The source prints `A₀(x₀) = e^{−x₀²}` and omits `2^{m/2−1}`
(`not_harmonicGeneralizedCK_gaussian_exp_printed`). -/
theorem harmonicGeneralizedCK_gaussian_exp (hn : n ≠ 0) (t : ℝ) {x : EuclideanPoint n}
    (hx : 0 < euclideanNorm x) :
    𝔈 (harmonicGeneralizedCK n (fun u => exp (-(u ^ 2 / 2)) • 𝔈 1) (fun u => exp u • 𝔈 1)
        (t, x)) =
      Gamma (n / 2) • (((∑' ℓ : ℕ, (-1) ^ ℓ * euclideanNorm x ^ (2 * ℓ) *
          aeval t (hermite (2 * ℓ)) / (Gamma (n / 2 + ℓ) * 2 ^ (2 * ℓ) * ℓ.factorial)) *
          exp (-(t ^ 2 / 2))) • 𝔈 1 +
        ((n : ℝ) * 2 ^ ((n : ℝ) / 2 - 1) * (euclideanNorm x ^ (-((n : ℝ) / 2)) *
          besselJ ((n : ℝ) / 2) (euclideanNorm x)) * exp t) • 𝔈 (ιₙ x)) := by
  rw [harmonicGeneralizedCK_add_zero, map_add, harmonicGeneralizedCK_gaussian_zero hn t x,
    harmonicGeneralizedCK_zero_exp hn t hx]
  module

/-- `𝔈 ∘ HGCK[A₀, A₁]` is continuous at the axis points, for entire data. -/
private theorem continuousAt_harmonicGeneralizedCK (hn : n ≠ 0)
    {A₀ A₁ : ℝ → EuclideanCliffordCoordinates n} (h₀ : AnalyticOnNhd ℝ A₀ univ)
    (h₁ : AnalyticOnNhd ℝ A₁ univ) (t : ℝ) :
    ContinuousAt (fun p => 𝔈 (harmonicGeneralizedCK n A₀ A₁ p)) (t, 0) := by
  obtain ⟨V, -, hV, hH⟩ := exists_smoothCKHarmonicOnNhd_harmonicGeneralizedCK hn h₀ h₁
  have hmem : ((t, 0) : ℝ × EuclideanPoint n) ∈ axialDomain n V := by
    simpa [mem_axialDomain, euclideanNormSq] using hV t (mem_univ t)
  exact (hH _ hmem).1.continuousAt

/-- **[DG26, §3, Example 3, p. 12] as printed fails**, `n ≥ 1`: for the printed
`A₀(x₀) = e^{−x₀²}` and `A₁(x₀) = e^{x₀}`, the printed display

`Γ(m/2)[∑_ℓ (−1)^ℓ |x|^{2ℓ} H_{2ℓ}(x₀)/(Γ(m/2 + ℓ) 2^{2ℓ} ℓ!) e^{−x₀²/2}
  + m J̃_{m/2}(|x|) x e^{x₀}]`

is not `HGCK[A₀, A₁]` off the axis: off the axis it is
`HGCK[e^{−x₀²/2}, 0] + 2^{1−m/2} HGCK[0, e^{x₀}]`, and equality would pass to the axis by
continuity, where at `(1, 0)` the two sides are `e^{−1}` and `e^{−1/2}`. -/
theorem not_harmonicGeneralizedCK_gaussian_exp_printed (hn : n ≠ 0) :
    ¬ ∀ p : ℝ × EuclideanPoint n, 0 < euclideanNorm p.2 →
      𝔈 (harmonicGeneralizedCK n (fun u => exp (-u ^ 2) • 𝔈 1) (fun u => exp u • 𝔈 1) p) =
        Gamma (n / 2) • (((∑' ℓ : ℕ, (-1) ^ ℓ * euclideanNorm p.2 ^ (2 * ℓ) *
            aeval p.1 (hermite (2 * ℓ)) / (Gamma (n / 2 + ℓ) * 2 ^ (2 * ℓ) * ℓ.factorial)) *
            exp (-(p.1 ^ 2 / 2))) • 𝔈 1 +
          ((n : ℝ) * (euclideanNorm p.2 ^ (-((n : ℝ) / 2)) *
            besselJ ((n : ℝ) / 2) (euclideanNorm p.2)) * exp p.1) • 𝔈 (ιₙ p.2)) := by
  intro h
  set c : ℝ := (2 ^ ((n : ℝ) / 2 - 1))⁻¹
  have hc : c * 2 ^ ((n : ℝ) / 2 - 1) = 1 := inv_mul_cancel₀ (by positivity)
  set F : ℝ × EuclideanPoint n → EuclideanCliffordCoordinates n := fun p =>
    𝔈 (harmonicGeneralizedCK n (fun u => exp (-u ^ 2) • 𝔈 1) (fun u => exp u • 𝔈 1) p) -
      𝔈 (harmonicGeneralizedCK n (fun u => exp (-(u ^ 2 / 2)) • 𝔈 1) 0 p) -
        c • 𝔈 (harmonicGeneralizedCK n 0 (fun u => exp u • 𝔈 1) p) with hF
  have hoff : ∀ p : ℝ × EuclideanPoint n, 0 < euclideanNorm p.2 → F p = 0 := by
    rintro ⟨t, x⟩ hp
    rw [hF]
    dsimp only
    rw [h (t, x) hp, harmonicGeneralizedCK_gaussian_zero hn t x,
      harmonicGeneralizedCK_zero_exp hn t hp]
    dsimp only
    rw [smul_smul]
    have e : c * ((n : ℝ) * (Gamma (n / 2) * 2 ^ ((n : ℝ) / 2 - 1) *
        (euclideanNorm x ^ (-((n : ℝ) / 2)) * besselJ ((n : ℝ) / 2) (euclideanNorm x)) *
          exp t)) = Gamma (n / 2) * ((n : ℝ) * (euclideanNorm x ^ (-((n : ℝ) / 2)) *
            besselJ ((n : ℝ) / 2) (euclideanNorm x)) * exp t) := by
      linear_combination ((n : ℝ) * Gamma (n / 2) * (euclideanNorm x ^ (-((n : ℝ) / 2)) *
        besselJ ((n : ℝ) / 2) (euclideanNorm x)) * exp t) * hc
    rw [e]
    module
  have han : ∀ (a : ℝ → ℝ), (∀ t, AnalyticAt ℝ a t) →
      AnalyticOnNhd ℝ (fun u => a u • 𝔈 1) univ := fun a ha t _ => (ha t).smul analyticAt_const
  have hF1 : ContinuousAt F ((1 : ℝ), 0) := by
    refine ((continuousAt_harmonicGeneralizedCK hn (han _ fun t => by fun_prop)
      (han _ fun t => by fun_prop) 1).sub (continuousAt_harmonicGeneralizedCK hn
        (han _ fun t => by fun_prop) (fun _ _ => analyticAt_const) 1)).sub
      ((continuousAt_harmonicGeneralizedCK hn (fun _ _ => analyticAt_const)
        (han _ fun t => by fun_prop) 1).const_smul c)
  set e : EuclideanPoint n := standardBasisVector ⟨0, Nat.pos_of_ne_zero hn⟩
  have he : euclideanNorm e = 1 := euclideanNorm_standardBasisVector _
  set γ : ℝ → ℝ × EuclideanPoint n := fun r => ((1 : ℝ), r • e)
  have hγ : Tendsto γ (𝓝[>] 0) (𝓝 ((1 : ℝ), 0)) := by
    have hc : Continuous γ := by fun_prop
    have h0 : γ 0 = ((1 : ℝ), 0) := by simp [γ]
    rw [← h0]
    exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hlim := hF1.tendsto.comp hγ
  have hzero : (F ∘ γ) =ᶠ[𝓝[>] 0] fun _ => 0 := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    refine hoff _ ?_
    simp only [γ, euclideanNorm_smul, he, mul_one]
    exact abs_pos.2 (ne_of_gt hr)
  have hF0 : F ((1 : ℝ), 0) = 0 :=
    tendsto_nhds_unique hlim (tendsto_const_nhds.congr' hzero.symm)
  rw [hF] at hF0
  dsimp only at hF0
  rw [harmonicGeneralizedCK_axis, harmonicGeneralizedCK_axis, harmonicGeneralizedCK_axis,
    Pi.zero_apply, smul_zero, sub_zero, ← sub_smul] at hF0
  have hv : 𝔈 1 ≠ 0 := (𝔈).map_ne_zero_iff.2 euclideanClifford_one_ne_zero
  have h1 := (smul_eq_zero.1 hF0).resolve_right hv
  have h2 : exp (-(1 : ℝ) ^ 2) < exp (-((1 : ℝ) ^ 2 / 2)) := exp_lt_exp.2 (by norm_num)
  linarith

end CliffordAnalysis
