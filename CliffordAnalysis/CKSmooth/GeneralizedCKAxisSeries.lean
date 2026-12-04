/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.CKSmooth.AbelLemma
public import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# The generalized CK extension as a series in `x`

[DDG23, Theorem 2.10, (2.8), and Remark 2.9, p. 7], for power series. The generalized CK
extension of `f₀(x₀) = ∑ₖ (x₀ − t₀)ᵏ cₖ` (`generalizedCKSeries`,
`CKSmooth/GeneralizedCKExtension.lean`) is

`GCK[f₀](x₀, x) = ∑ⱼ xʲ f₀⁽ʲ⁾(x₀)/P(j)`,   `P(j) = κ(1) ⋯ κ(j)`

(`generalizedCKSeries_eq_tsum_iteratedDeriv`): the source's `∑ⱼ xʲ fⱼ(x₀)` with `fⱼ = f₀⁽ʲ⁾/P(j)`,
which is its Bessel formula (2.8) expanded. The identity regroups `∑ₖ Q_k(x₀ − t₀, x) cₖ`,
`Q_k = ∑_{a+b=k} k!/(a! P(b)) x₀ᵃ xᵇ`, by the power of `x`
(`generalizedCKSeries_eq_tsum_ι_pow_mul`), the double series converging absolutely for
`|x₀ − t₀| + |x| < R`; the inner series `∑ₐ (a + b)!/a! (x₀ − t₀)ᵃ c_{a+b}` are the derivatives of
`f₀`, differentiated termwise (`hasDerivAt_powDerivSeries`, `iteratedDeriv_powSeries`).

The Bessel functions of (2.8) are `CKSmooth/GeneralizedCKBessel.lean`; the series above is their
expansion.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv n

/-! ## Termwise derivatives of a vector-valued power series -/

section PowSeries

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The `b`-th derivative series `∑ₐ (a + b)!/a! (t − t₀)ᵃ v_{a+b}` of `∑ₖ (t − t₀)ᵏ vₖ`. -/
def powDerivSeries (t₀ : ℝ) (v : ℕ → E) (b : ℕ) (t : ℝ) : E :=
  ∑' a, (((a + b).descFactorial b : ℝ) * (t - t₀) ^ a) • v (a + b)

omit [NormedSpace ℝ E] [CompleteSpace E] in
/-- A polynomial factor and a shift do not change the radius: `∑ₐ (a + b + c)^c ‖v_{a+b}‖ ρᵃ < ∞`
for `0 < ρ < R`. -/
theorem summable_shift_pow_mul {v : ℕ → E} {R ρ : ℝ} (hρ : 0 < ρ) (hρR : ρ < R)
    (hv : ∀ r, 0 ≤ r → r < R → Summable fun k => ‖v k‖ * r ^ k) (b c : ℕ) :
    Summable fun a => ((a + b + c : ℕ) : ℝ) ^ c * (‖v (a + b)‖ * ρ ^ a) := by
  obtain ⟨r, hρr, hrR⟩ : ∃ r, ρ < r ∧ r < R := ⟨(ρ + R) / 2, by linarith, by linarith⟩
  have h := summable_pow_mul_of_lt (a := fun k => ‖v k‖) hρ hρr
    (by simpa using hv r (by linarith) hrR) c
  have h' := h.comp_injective (add_left_injective b)
  refine (h'.mul_left (ρ ^ b)⁻¹).congr fun a => ?_
  simp only [Function.comp, abs_norm, pow_add]
  field_simp

/-- **Termwise differentiation**: on `|t − t₀| < R`, the derivative of the `b`-th derivative series
is the `(b + 1)`-th. -/
theorem hasDerivAt_powDerivSeries {t₀ R : ℝ} {v : ℕ → E}
    (hv : ∀ r, 0 ≤ r → r < R → Summable fun k => ‖v k‖ * r ^ k) (b : ℕ) {t : ℝ}
    (ht : |t - t₀| < R) :
    HasDerivAt (powDerivSeries t₀ v b) (powDerivSeries t₀ v (b + 1) t) t := by
  set ρ := (|t - t₀| + R) / 2
  have hρ : 0 < ρ := by have := abs_nonneg (t - t₀); simp only [ρ]; linarith
  have hρR : ρ < R := by simp only [ρ]; linarith
  set U := Metric.ball t₀ ρ
  have htU : t ∈ U := by rw [Metric.mem_ball, Real.dist_eq]; simp only [ρ]; linarith
  set g : ℕ → ℝ → E := fun a z => (((a + b).descFactorial b : ℝ) * (z - t₀) ^ a) • v (a + b)
  set g' : ℕ → ℝ → E := fun a z =>
    (((a + b).descFactorial b : ℝ) * (a * (z - t₀) ^ (a - 1))) • v (a + b)
  have hg : ∀ a z, z ∈ U → HasDerivAt (g a) (g' a z) z := fun a z _ => by
    have h := ((((hasDerivAt_id z).sub_const t₀).pow a).const_mul
      ((a + b).descFactorial b : ℝ)).smul_const (v (a + b))
    simpa [g, g'] using h
  set u : ℕ → ℝ := fun a => ((a + b + (b + 1) : ℕ) : ℝ) ^ (b + 1) * (‖v (a + b)‖ * ρ ^ a) / ρ
  have hu : Summable u := ((summable_shift_pow_mul hρ hρR hv b (b + 1)).div_const ρ)
  have hg' : ∀ a z, z ∈ U → ‖g' a z‖ ≤ u a := by
    intro a z hz
    have hz' : |z - t₀| ≤ ρ := by
      rw [Metric.mem_ball, Real.dist_eq] at hz; exact hz.le
    simp only [g', u, norm_smul, Real.norm_eq_abs, abs_mul, Nat.abs_cast, abs_pow]
    have h1 : ((a + b).descFactorial b : ℝ) ≤ ((a + b + (b + 1) : ℕ) : ℝ) ^ b := by
      have := Nat.descFactorial_le_pow (a + b) b
      calc ((a + b).descFactorial b : ℝ) ≤ ((a + b : ℕ) : ℝ) ^ b := by exact_mod_cast this
        _ ≤ _ := pow_le_pow_left₀ (by positivity) (by push_cast; linarith) b
    have h2 : (a : ℝ) * |z - t₀| ^ (a - 1) ≤ ((a + b + (b + 1) : ℕ) : ℝ) * ρ ^ a / ρ := by
      rcases Nat.eq_zero_or_pos a with rfl | ha
      · simp; positivity
      · have : ρ ^ a / ρ = ρ ^ (a - 1) := by
          rw [div_eq_iff hρ.ne', ← pow_succ, Nat.sub_add_cancel ha]
        rw [mul_div_assoc, this]
        refine mul_le_mul (by push_cast; linarith) (pow_le_pow_left₀ (abs_nonneg _) hz' _)
          (by positivity) (by positivity)
    calc ((a + b).descFactorial b : ℝ) * ((a : ℝ) * |z - t₀| ^ (a - 1)) * ‖v (a + b)‖
        ≤ ((a + b + (b + 1) : ℕ) : ℝ) ^ b * (((a + b + (b + 1) : ℕ) : ℝ) * ρ ^ a / ρ) *
            ‖v (a + b)‖ := by gcongr
      _ = _ := by ring
  have h0 : Summable fun a => g a t₀ := by
    refine summable_of_ne_finset_zero (s := {0}) fun a ha => ?_
    have ha' : a ≠ 0 := by simpa using ha
    simp [g, zero_pow ha']
  have hD := hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
    (convex_ball _ _).isPreconnected hg hg' (Metric.mem_ball_self hρ) h0 htU
  rw [show powDerivSeries t₀ v b = fun z => ∑' a, g a z from rfl]
  convert hD using 1
  -- reindex: the `a = 0` term vanishes
  unfold powDerivSeries
  rw [(Summable.of_norm_bounded hu fun a => hg' a t htU).tsum_eq_zero_add]
  simp only [g', Nat.cast_zero, zero_mul, mul_zero, zero_smul, zero_add]
  refine tsum_congr fun a => ?_
  rw [show a + 1 + b = a + (b + 1) by ring, Nat.add_sub_cancel]
  congr 1
  have h : (a + (b + 1)).descFactorial (b + 1) = (a + 1) * (a + (b + 1)).descFactorial b := by
    rw [Nat.descFactorial_succ, show a + (b + 1) - b = a + 1 by omega]
  push_cast [h]
  ring

/-- **The derivatives of a power series are its derivative series**: on `|t − t₀| < R`, the `b`-th
derivative of `∑ₖ (t − t₀)ᵏ vₖ` is `∑ₐ (a + b)!/a! (t − t₀)ᵃ v_{a+b}`. -/
theorem iteratedDeriv_powSeries {t₀ R : ℝ} {v : ℕ → E}
    (hv : ∀ r, 0 ≤ r → r < R → Summable fun k => ‖v k‖ * r ^ k) (b : ℕ) {t : ℝ}
    (ht : |t - t₀| < R) :
    iteratedDeriv b (fun t => ∑' k, (t - t₀) ^ k • v k) t = powDerivSeries t₀ v b t := by
  have h0 : (fun t => ∑' k, (t - t₀) ^ k • v k) = powDerivSeries t₀ v 0 := by
    funext t
    simp [powDerivSeries]
  rw [h0]
  induction b generalizing t with
  | zero => simp
  | succ b ih =>
    rw [iteratedDeriv_succ]
    have hU : IsOpen {t : ℝ | |t - t₀| < R} :=
      isOpen_lt (continuous_abs.comp (continuous_id.sub continuous_const)) continuous_const
    have hEq : iteratedDeriv b (powDerivSeries t₀ v 0) =ᶠ[𝓝 t] powDerivSeries t₀ v b := by
      filter_upwards [hU.mem_nhds ht] with s hs
      exact ih hs
    rw [hEq.deriv_eq]
    exact (hasDerivAt_powDerivSeries hv b ht).deriv

end PowSeries

/-! ## Regrouping by the power of `x` -/

/-- `fⱼ(t) = f₀⁽ʲ⁾(t)/P(j)`, from the coefficients of `f₀`. -/
def generalizedCKAxisCoeff (t₀ : ℝ) (c : ℕ → EuclideanCliffordAlgebra n) (b : ℕ) (t : ℝ) :
    EuclideanCliffordAlgebra n :=
  (𝔈).symm ((appellDenominator n b)⁻¹ • powDerivSeries t₀ (fun k => 𝔈 (c k)) b t)

/-- The coefficient of `x₀ᵃ xᵇ` in `Q_{a+b}`: `(a + b)!/(a! P(b))`. -/
theorem appellCoeff_add (hn : n ≠ 0) (a b : ℕ) :
    appellCoeff n (a + b) a b = ((a + b).descFactorial b : ℝ) / appellDenominator n b := by
  have h := Nat.factorial_mul_descFactorial (show b ≤ a + b by omega)
  rw [Nat.add_sub_cancel] at h
  have hP := appellDenominator_ne_zero hn b
  have ha : (a.factorial : ℝ) ≠ 0 := by positivity
  rw [appellCoeff, ite_eq_left rfl, ← h]
  push_cast
  field_simp

/-- The double series of `GCK[f₀](x₀, x)` in the powers of `x₀ − t₀` and of `x`. -/
def generalizedCKDouble (t₀ : ℝ) (c : ℕ → EuclideanCliffordAlgebra n) (p : ℝ × EuclideanPoint n)
    (q : ℕ × ℕ) : EuclideanCliffordCoordinates n :=
  (appellCoeff n (q.1 + q.2) q.1 q.2 * (p.1 - t₀) ^ q.1) •
    𝔈 (CliffordAlgebra.ι (euclideanQuadraticForm n) p.2 ^ q.2 * c (q.1 + q.2))

/-- **The double series converges absolutely to `GCK[f₀]`** on `|x₀ − t₀| + |x| < R`, `n ≥ 1`. -/
theorem summable_generalizedCKDouble_and_eq (hn : n ≠ 0) (t₀ : ℝ) {R : ℝ}
    {c : ℕ → EuclideanCliffordAlgebra n}
    (hc : ∀ r, 0 ≤ r → r < R → Summable fun k => ‖𝔈 (c k)‖ * r ^ k) {p : ℝ × EuclideanPoint n}
    (hp : |p.1 - t₀| + euclideanNorm p.2 < R) :
    Summable (generalizedCKDouble t₀ c p) ∧ 𝔈 (generalizedCKSeries t₀ c p) = ∑' q,
        generalizedCKDouble t₀ c p q := by
  obtain ⟨K, hK, hKx⟩ := exists_norm_ι_mul_le (n := n)
  set u := p.1 - t₀
  set x := p.2
  set X := CliffordAlgebra.ι (euclideanQuadraticForm n) x
  have hx0 := euclideanNorm_nonneg x
  -- the double series
  set g : ℕ × ℕ → EuclideanCliffordCoordinates n := fun q =>
    (appellCoeff n (q.1 + q.2) q.1 q.2 * u ^ q.1) • 𝔈 (X ^ q.2 * c (q.1 + q.2))
  set h : ℕ × ℕ → ℝ := fun q =>
    ((q.1 + q.2).choose q.1 : ℝ) * |u| ^ q.1 * (K * euclideanNorm x ^ q.2) * ‖𝔈 (c (q.1 + q.2))‖
  have hgh : ∀ q, ‖g q‖ ≤ h q := by
    intro q
    obtain ⟨a, b⟩ := q
    simp only [g, h, norm_smul, Real.norm_eq_abs, abs_mul, abs_pow]
    have h1 : |appellCoeff n (a + b) a b| ≤ ((a + b).choose a : ℝ) := by
      have := appellCoeff_le_choose (n := n) hn (show a ≤ a + b by omega)
      rw [show a + b - a = b by omega] at this
      have h0' : 0 ≤ appellCoeff n (a + b) a b := by
        have := appellCoeff_nonneg (n := n) (a + b) a
        rwa [show a + b - a = b by omega] at this
      rwa [abs_of_nonneg h0']
    have h2 := norm_ι_pow_mul_le hK hKx x (c (a + b)) b
    calc |appellCoeff n (a + b) a b| * |u| ^ a * ‖𝔈 (X ^ b * c (a + b))‖
        ≤ ((a + b).choose a : ℝ) * |u| ^ a * (K * euclideanNorm x ^ b * ‖𝔈 (c (a + b))‖) :=
          mul_le_mul (mul_le_mul_of_nonneg_right h1 (by positivity)) h2 (norm_nonneg _)
            (by positivity)
      _ = _ := by ring
  have hh0 : ∀ q, 0 ≤ h q := fun q => by
    simp only [h]; have := hK; positivity
  -- summable along the antidiagonals
  set e := Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)
  have hdiag : ∀ k, ∑ q ∈ Finset.antidiagonal k, h q =
      K * ‖𝔈 (c k)‖ * (|u| + euclideanNorm x) ^ k := by
    intro k
    rw [add_pow, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    have hak : a ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    simp only [h, show a + (k - a) = k by omega]
    ring
  have hsumk : Summable fun k => K * ‖𝔈 (c k)‖ * (|u| + euclideanNorm x) ^ k := by
    have := (hc _ (by positivity) hp).mul_left K
    refine this.congr fun k => by ring
  have hhs : Summable h := by
    rw [← e.summable_iff]
    refine (summable_sigma_of_nonneg fun _ => hh0 _).2 ⟨fun k => Summable.of_finite, ?_⟩
    refine hsumk.congr fun k => ?_
    rw [← hdiag k, ← Finset.tsum_subtype]
    rfl
  have hgs : Summable g := Summable.of_norm_bounded hhs hgh
  -- the terms of the series in `k`
  have hterm : ∀ k, 𝔈 (generalizedCKTerm t₀ (c k) k p) = ∑ q ∈ Finset.antidiagonal k, g q := by
    intro k
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, generalizedCKTerm, ckAppellPolynomial,
      ckAxialSum_antidiagonal k _ fun a b h => by simp [appellCoeff, h], map_sum, Finset.sum_apply,
      Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    have hak : a ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    simp only [g, show a + (k - a) = k by omega]
    rw [map_smul, Pi.smul_apply, ckRealize_ckAxialMonomial, smul_mul_assoc, smul_mul_assoc,
      map_smul, map_smul, smul_smul]
  refine ⟨hgs, ?_⟩
  have hgdef : g = generalizedCKDouble t₀ c p := rfl
  rw [← hgdef]
  clear_value g
  calc 𝔈 (generalizedCKSeries t₀ c p) = ∑' k, ∑ q ∈ Finset.antidiagonal k, g q := by
        simp only [generalizedCKSeries, LinearEquiv.apply_symm_apply, hterm]
    _ = ∑' q, g q := by
        have hS : Summable fun σ : (Σ k : ℕ, Finset.antidiagonal k) => g (e σ) :=
          (e.summable_iff).2 hgs
        have hfin : ∀ k, Summable fun q : Finset.antidiagonal k => g (e ⟨k, q⟩) :=
          fun k => (Finset.antidiagonal k).summable g
        rw [← e.tsum_eq g, Summable.tsum_sigma' hfin hS]
        refine tsum_congr fun k => ?_
        rw [← Finset.tsum_subtype (Finset.antidiagonal k) g]
        rfl

/-- **The generalized CK extension regrouped by the power of `x`** [DDG23, Remark 2.9, p. 7],
`n ≥ 1`:
`GCK[f₀](x₀, x) = ∑ᵦ xᵇ fᵦ(x₀)` on `|x₀ − t₀| + |x| < R`, in coordinates. -/
theorem generalizedCKSeries_eq_tsum_ι_pow_mul (hn : n ≠ 0) (t₀ : ℝ) {R : ℝ}
    {c : ℕ → EuclideanCliffordAlgebra n}
    (hc : ∀ r, 0 ≤ r → r < R → Summable fun k => ‖𝔈 (c k)‖ * r ^ k) {p : ℝ × EuclideanPoint n}
    (hp : |p.1 - t₀| + euclideanNorm p.2 < R) :
    𝔈 (generalizedCKSeries t₀ c p) = ∑' b, 𝔈 (CliffordAlgebra.ι (euclideanQuadraticForm n) p.2 ^ b *
      generalizedCKAxisCoeff t₀ c b p.1) := by
  obtain ⟨K, hK, hKx⟩ := exists_norm_ι_mul_le (n := n)
  set u := p.1 - t₀
  set x := p.2
  set X := CliffordAlgebra.ι (euclideanQuadraticForm n) x
  have hx0 := euclideanNorm_nonneg x
  obtain ⟨hgs, heq⟩ := summable_generalizedCKDouble_and_eq hn t₀ hc hp
  set g := generalizedCKDouble t₀ c p
  -- the inner series in `a`, for fixed `b`
  set L : ℕ → EuclideanCliffordCoordinates n →L[ℝ] EuclideanCliffordCoordinates n := fun b =>
    LinearMap.toContinuousLinearMap ((𝔈).toLinearMap ∘ₗ LinearMap.mulLeft ℝ (X ^ b) ∘ₗ
      (𝔈).symm.toLinearMap)
  have hL : ∀ b w, L b w = 𝔈 (X ^ b * (𝔈).symm w) := fun b w => rfl
  have hinner : ∀ b, Summable fun a =>
      (((a + b).descFactorial b : ℝ) * u ^ a) • 𝔈 (c (a + b)) := by
    intro b
    obtain ⟨r, hur, hrR⟩ : ∃ r, |u| < r ∧ r < R :=
      ⟨(|u| + R) / 2, by linarith, by linarith⟩
    have hr : 0 < r := (abs_nonneg u).trans_lt hur
    refine Summable.of_norm_bounded (summable_shift_pow_mul hr hrR hc b b) fun a => ?_
    rw [norm_smul, Real.norm_eq_abs, abs_mul, Nat.abs_cast, abs_pow]
    have h1 : ((a + b).descFactorial b : ℝ) ≤ ((a + b + b : ℕ) : ℝ) ^ b := by
      calc ((a + b).descFactorial b : ℝ) ≤ ((a + b : ℕ) : ℝ) ^ b := by
            exact_mod_cast Nat.descFactorial_le_pow (a + b) b
        _ ≤ _ := by gcongr; omega
    calc ((a + b).descFactorial b : ℝ) * |u| ^ a * ‖𝔈 (c (a + b))‖
        ≤ ((a + b + b : ℕ) : ℝ) ^ b * r ^ a * ‖𝔈 (c (a + b))‖ := by
          gcongr
      _ = _ := by ring
  have hrow : ∀ b, ∑' a, g (a, b) =
      𝔈 (X ^ b * generalizedCKAxisCoeff t₀ c b p.1) := by
    intro b
    rw [← LinearEquiv.symm_apply_apply (𝔈) (generalizedCKAxisCoeff t₀ c b p.1), ← hL,
        generalizedCKAxisCoeff,
      LinearEquiv.apply_symm_apply, map_smul, powDerivSeries, (L b).map_tsum (hinner b),
      ← tsum_const_smul'']
    refine tsum_congr fun a => ?_
    simp only [g, generalizedCKDouble, map_smul, hL, LinearEquiv.symm_apply_apply, mul_smul_comm,
        smul_smul,
      appellCoeff_add hn]
    congr 1
    ring
  rw [heq]
  calc ∑' q, g q = ∑' q : ℕ × ℕ, g q.swap := ((Equiv.prodComm ℕ ℕ).tsum_eq g).symm
    _ = ∑' b, ∑' a, g (a, b) :=
        Summable.tsum_prod' (f := fun q : ℕ × ℕ => g q.swap) hgs.prod_symm
          fun b => hgs.prod_symm.prod_factor b
    _ = _ := tsum_congr hrow

/-- **The generalized CK extension is `∑ⱼ xʲ f₀⁽ʲ⁾(x₀)/P(j)`** [DDG23, Theorem 2.10, (2.8) expanded,
and Remark 2.9, p. 7], `n ≥ 1`: on `|x₀ − t₀| + |x| < R`, for `f₀(t) = ∑ₖ (t − t₀)ᵏ cₖ` in
coordinates. -/
theorem generalizedCKSeries_eq_tsum_iteratedDeriv (hn : n ≠ 0) (t₀ : ℝ) {R : ℝ}
    {c : ℕ → EuclideanCliffordAlgebra n}
    (hc : ∀ r, 0 ≤ r → r < R → Summable fun k => ‖𝔈 (c k)‖ * r ^ k) {p : ℝ × EuclideanPoint n}
    (hp : |p.1 - t₀| + euclideanNorm p.2 < R) :
    𝔈 (generalizedCKSeries t₀ c p) = ∑' j, 𝔈 (CliffordAlgebra.ι (euclideanQuadraticForm n) p.2 ^ j *
      (𝔈).symm ((appellDenominator n j)⁻¹ •
        iteratedDeriv j (fun t => ∑' k, (t - t₀) ^ k • 𝔈 (c k)) p.1)) := by
  rw [generalizedCKSeries_eq_tsum_ι_pow_mul hn t₀ hc hp]
  refine tsum_congr fun j => ?_
  rw [iteratedDeriv_powSeries hc j
    (lt_of_le_of_lt (le_add_of_nonneg_right (euclideanNorm_nonneg _)) hp), generalizedCKAxisCoeff]

/-! ## Real-analytic data on an arbitrary set of the axis -/

/-- **The generalized CK extension of a function on the axis**, by the source's formula:
`∑ⱼ xʲ f₀⁽ʲ⁾(x₀)/P(j)`, summed in coordinates. -/
def generalizedCKAnalytic (f₀ : ℝ → EuclideanCliffordCoordinates n) (p : ℝ × EuclideanPoint n) :
    EuclideanCliffordAlgebra n :=
  (𝔈).symm (∑' j, 𝔈 (CliffordAlgebra.ι (euclideanQuadraticForm n) p.2 ^ j *
    (𝔈).symm ((appellDenominator n j)⁻¹ • iteratedDeriv j f₀ p.1)))

/-- On the axis the extension is `f₀`. -/
theorem generalizedCKAnalytic_axis (f₀ : ℝ → EuclideanCliffordCoordinates n) (t : ℝ) :
    𝔈 (generalizedCKAnalytic f₀ (t, 0)) = f₀ t := by
  rw [generalizedCKAnalytic, LinearEquiv.apply_symm_apply, tsum_eq_single 0]
  · simp [appellDenominator]
  · intro j hj
    simp [zero_pow hj]

/-- A function analytic at `t` is given near `t` by a power series with Clifford coefficients,
absolutely convergent below a positive radius. -/
theorem exists_powSeries_of_analyticAt {f₀ : ℝ → EuclideanCliffordCoordinates n} {t : ℝ}
    (hf : AnalyticAt ℝ f₀ t) :
    ∃ R : ℝ, 0 < R ∧ ∃ c : ℕ → EuclideanCliffordAlgebra n,
      (∀ r, 0 ≤ r → r < R → Summable fun k => ‖𝔈 (c k)‖ * r ^ k) ∧
        ∀ s, |s - t| < R → f₀ s = ∑' k, (s - t) ^ k • 𝔈 (c k) := by
  obtain ⟨P, r, hP⟩ := hf
  obtain ⟨R, hR0, hR1, hRr⟩ := ENNReal.lt_iff_exists_real_btwn.1 hP.r_pos
  have hRpos : 0 < R := ENNReal.ofReal_pos.1 hR1
  refine ⟨R, hRpos, fun k => (𝔈).symm (P.coeff k), fun r' hr' hr'R => ?_, fun s hs => ?_⟩
  · have hlt : ((r'.toNNReal : NNReal) : ENNReal) < P.radius := by
      rw [ENNReal.ofNNReal_toNNReal]
      exact ((ENNReal.ofReal_lt_ofReal_iff hRpos).2 hr'R).trans (hRr.trans_le hP.r_le)
    have := P.summable_norm_mul_pow hlt
    simpa [← FormalMultilinearSeries.norm_apply_eq_norm_coef, Real.coe_toNNReal _ hr'] using this
  · have hy : s - t ∈ Metric.eball (0 : ℝ) r := by
      rw [Metric.mem_eball, edist_zero_right]
      refine lt_of_le_of_lt ?_ hRr
      rw [← ofReal_norm, Real.norm_eq_abs]
      exact ENNReal.ofReal_le_ofReal hs.le
    have h := hP.hasSum hy
    simp only [FormalMultilinearSeries.apply_eq_pow_smul_coeff, add_sub_cancel] at h
    simpa using h.tsum_eq.symm

/-- **Near `(t, 0)` the formula is the generalized CK extension of the power series at `t`**: if
`f₀ = ∑ₖ (x₀ − t)ᵏ cₖ` on `|x₀ − t| < R`, then `∑ⱼ xʲ f₀⁽ʲ⁾(x₀)/P(j) = GCK[f₀]` on
`|x₀ − t| + |x| < R`, `n ≥ 1`. -/
theorem generalizedCKSeries_eq_generalizedCKAnalytic (hn : n ≠ 0)
    {f₀ : ℝ → EuclideanCliffordCoordinates n} {t R : ℝ}
    {c : ℕ → EuclideanCliffordAlgebra n}
    (hc : ∀ r, 0 ≤ r → r < R → Summable fun k => ‖𝔈 (c k)‖ * r ^ k)
    (hfc : ∀ s, |s - t| < R → f₀ s = ∑' k, (s - t) ^ k • 𝔈 (c k)) {q : ℝ × EuclideanPoint n}
    (hq : |q.1 - t| + euclideanNorm q.2 < R) :
    generalizedCKSeries t c q = generalizedCKAnalytic f₀ q := by
  apply (𝔈).injective
  rw [generalizedCKSeries_eq_tsum_iteratedDeriv hn t hc hq, generalizedCKAnalytic,
      LinearEquiv.apply_symm_apply]
  refine tsum_congr fun j => ?_
  -- the derivatives of the power series are those of `f₀`
  have hq1 : |q.1 - t| < R := lt_of_le_of_lt (le_add_of_nonneg_right (euclideanNorm_nonneg _)) hq
  have hI : IsOpen {s : ℝ | |s - t| < R} :=
    isOpen_lt (continuous_abs.comp (continuous_id.sub continuous_const)) continuous_const
  have hev : (fun s => ∑' k, (s - t) ^ k • 𝔈 (c k)) =ᶠ[𝓝 q.1] f₀ := by
    filter_upwards [hI.mem_nhds hq1] with s hs
    exact (hfc s hs).symm
  rw [iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_eq_iteratedFDeriv,
    ((hev.iteratedFDeriv ℝ j).eq_of_nhds)]

/-- **The generalized CK extension of a real-analytic function** [DDG23, Theorem 2.10, p. 7],
existence, `n ≥ 1`: for `f₀` real-analytic near every point of `Ω₁ ⊆ ℝ`, the series
`∑ⱼ xʲ f₀⁽ʲ⁾(x₀)/P(j)` is monogenic on an open `U ⊆ ℝ^{n+1}` containing `Ω₁ × {0}`, and is `f₀` on
the axis. Near `(t, 0)` it is the generalized CK extension of the power series of `f₀` at `t`
(`generalizedCKSeries_eq_generalizedCKAnalytic`), so the local extensions need no gluing: they are
one formula. -/
theorem smoothCKMonogenicOnNhd_generalizedCKAnalytic (hn : n ≠ 0)
    {f₀ : ℝ → EuclideanCliffordCoordinates n}
    {Ω₁ : Set ℝ} (hf : AnalyticOnNhd ℝ f₀ Ω₁) :
    ∃ U : Set (ℝ × EuclideanPoint n), IsOpen U ∧ (∀ t ∈ Ω₁, ((t, 0) : ℝ × EuclideanPoint n) ∈ U) ∧
      SmoothCKMonogenicOnNhd (generalizedCKAnalytic f₀) U := by
  choose! R hR c hc hfc using fun t ht => exists_powSeries_of_analyticAt (hf t ht)
  set D : ℝ → Set (ℝ × EuclideanPoint n) := fun t => {p | |p.1 - t| + euclideanNorm p.2 < R t}
  have hDo : ∀ t, IsOpen (D t) := fun t =>
    isOpen_lt ((continuous_fst.sub continuous_const).abs.add
      (continuous_euclideanNorm.comp continuous_snd)) continuous_const
  refine ⟨⋃ t ∈ Ω₁, D t, isOpen_biUnion fun t _ => hDo t, fun t ht => ?_, ?_⟩
  · refine Set.mem_biUnion ht ?_
    simp [D, hR t ht, euclideanNorm, euclideanNormSq]
  intro p hp
  obtain ⟨t, ht, hpt⟩ := Set.mem_iUnion₂.1 hp
  have hmono := smoothCKMonogenicOnNhd_generalizedCKSeries hn t (R := ENNReal.ofReal (R t))
    (c := c t) (fun r hr => hc t ht r r.2 ((ENNReal.ofReal_lt_ofReal_iff (hR t ht)).1
      (by simpa using hr))) p (by
      simp only [Set.mem_ofPred_eq]
      exact (ENNReal.ofReal_lt_ofReal_iff (hR t ht)).2 hpt)
  refine hmono.congr_of_eventuallyEq ?_
  filter_upwards [(hDo t).mem_nhds hpt] with q hq
  exact generalizedCKSeries_eq_generalizedCKAnalytic hn (hc t ht) (hfc t ht) hq

end CliffordAnalysis
