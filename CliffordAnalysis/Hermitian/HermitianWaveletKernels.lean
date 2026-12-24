/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hermitian.HermitianCliffordHermiteCWT
public import CliffordAnalysis.Hermitian.HermitianWaveletSphere
public import CliffordAnalysis.Hermitian.ComplexCliffordSplitting
public import CliffordAnalysis.Hermitian.CliffordHermiteRadial

/-!
# The Hermitean Clifford–Hermite wavelet kernels with rotation

[BDeSDeSS06]: the first construction of the Hermitean Clifford–Hermite continuous wavelet
transform, with the wavelet kernels `ψ^{a,b,s} = a^{−n} s ψ(s̄ (X − B) s/a) s̄`, `s ∈ Ũ(n)`, and an
isometry claimed on all of `L²(ℝ^{2n})`; [BDeSDeSS08b] is its corrected version.

* `hCliffordHermiteOdd₁_neg`, `integral_radial_smul_hCliffordHermiteOdd₁` — `H_{2p+1}^{(1)}` is odd,
  so it is orthogonal to `1` for any radial weight: `∫ φ(|X|) H_{2p+1}^{(1)}(X) dV(X) = 0` for every
  `φ : ℝ → ℂ` (no integrability needed: an odd integrand has integral zero or none);
* `cliffordWaveletFamily_smoothSpinH_hchWavelet₁` — for `s ∈ Ũ(n)` the kernels with rotation are
  those without: `a^{−n} H(s)[ψ]((X − B)/a) = ψ^{a,b}(X)`, `H(s)[g](X) = s g(s̄ X s) s̄`, by the
  `Ũ(n)`-invariance of the mother wavelet (`smoothSpinH_hchWavelet`), so that the transform
  `G(a, b, s)` does not depend on `s`;
* `sum_witt_mul_wittDagger_smoothOneC_ne`, `not_hCliffordHermiteEven_sum_witt_mul_wittDagger` —
  `∑ⱼ 𝔣ⱼ𝔣ⱼ† ≠ ∑ⱼ 𝔣ⱼ†𝔣ⱼ` for `n ≥ 1` (`β = ∑ⱼ 𝔣ⱼ†𝔣ⱼ` has `Iβ = 0`, `∑ⱼ 𝔣ⱼ𝔣ⱼ† = n − β`), so the
  Laguerre forms of `H_{2p+2}^{(3)}`, `H_{2p+2}^{(4)}` fail with `∑ⱼ 𝔣ⱼ𝔣ⱼ†` for `β`;
* `exists_pPlus_hTildeC_ne_zero`, `not_forall_parseval_hchCWT` — `ℋ⁺ = ℙ_h^+[L²] ≠ 0`
  (`H̃ = iH_XH_X| ≠ −1`, `H_X`, `H_X|` anticommuting involutions), and the type-one transform
  vanishes on `ℋ⁺`, so no constant `C` makes `C^{−1}[⟨T g₁, T g₂⟩]₀ = [⟨g₁, g₂⟩]₀` on all of `L²`;
* `integral_admissibility_hchWavelet₁` — the radial integral of the printed admissibility constant,
  `∫_{ℝ^{2n}} ¼|w|^{4p+2}|w|^{−2n}e^{−|w|²} dV = (2p)!/8 a_{2n}`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ClassicalAnalysis ClassicalAnalysis.DiracWeylSystem ClassicalAnalysis.AnticommInvolutions
open Polynomial Set

open scoped TensorProduct

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝒮" => smoothDiracWeylC (n + n)
local notation "𝔈" => complexEucGens (n + n)
local notation "𝔼" => EuclideanSpace ℝ (Fin (n + n))
local notation "V" => CliffordCoordVec (n + n)
local notation "L2" => Lp (CliffordCoordVec (n + n)) 2 (volume : Measure (EuclideanSpace ℝ (Fin (n + n))))

/-! ## `H_{2p+1}^{(1)}` is odd -/

private theorem halfNormSq_apply_neg {g : cliffordSmoothFun (n + n)} (hg : ∀ ξ, g (-ξ) = g ξ) (ξ : 𝔼) :
    (𝒮).halfNormSq g (-ξ) = (𝒮).halfNormSq g ξ := by
  simp only [halfNormSq, LinearMap.smul_apply, cliffordSmoothFun.smul_apply, hNormSq_apply,
    sum_zAt_mul_conj, norm_neg, hg]

private theorem radOp_apply_neg (a : ℂ[X]) {g : cliffordSmoothFun (n + n)} (hg : ∀ ξ, g (-ξ) = g ξ)
    (ξ : 𝔼) : (𝒮).radOp a g (-ξ) = (𝒮).radOp a g ξ := by
  induction a using Polynomial.induction_on generalizing ξ with
  | C c => simp only [radOp, aeval_C, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply,
      one_apply_eq_self, cliffordSmoothFun.smul_apply, hg]
  | add a b ha hb => simp only [radOp_add, LinearMap.add_apply, cliffordSmoothFun.add_apply, ha, hb]
  | monomial k c h =>
    rw [show C c * X ^ (k + 1) = X * (C c * X ^ k) by ring, radOp_X_mul, mul_apply_eq_comp]
    exact halfNormSq_apply_neg h ξ

private theorem hz_apply_neg {g : cliffordSmoothFun (n + n)} (hg : ∀ ξ, g (-ξ) = g ξ) (ξ : 𝔼) :
    (𝒮).hz g (-ξ) = -(𝒮).hz g ξ := by
  obtain ⟨mu, hmu⟩ := coordOf_surjective (g ξ)
  rw [hz_apply_of_eq (hmu.trans (hg ξ).symm).symm, hz_apply_of_eq hmu.symm, zAt_neg]
  have : (𝔈).hvec (-zAt ξ) = -(𝔈).hvec (zAt ξ) := by
    simp [CliffordGens.hvec, Finset.sum_neg_distrib]
  rw [this]
  exact (congrArg coordOf (neg_mul _ _)).trans ((coordOfLinear (m := n + n)).map_neg _)

/-- **`H_{2p+1}^{(1)}(−X) = −H_{2p+1}^{(1)}(X)`**: `H_{2p+1}^{(1)} = (−1)ᵖ(−½z)H̃_{2p}` with `H̃_{2p}`
radial. -/
theorem hCliffordHermiteOdd₁_neg (p : ℕ) (ξ : 𝔼) :
    hCliffordHermiteOdd₁ n p (-ξ) = -hCliffordHermiteOdd₁ n p ξ := by
  have he : ∀ η, hTildeFun n p (-η) = hTildeFun n p η := fun η => radOp_apply_neg _ (fun _ => rfl) η
  rw [(odd_eq_hTildeFun (n := n) p).1, cliffordSmoothFun.smul_apply, cliffordSmoothFun.smul_apply,
    hz_apply_neg he, smul_neg]

/-- **[BDeSDeSS06, §4]: `H_{2p+1}^{(1)}` is orthogonal to `1` for every radial weight**,
`∫ φ(|X|) H_{2p+1}^{(1)}(X) dV(X) = 0`. -/
theorem integral_radial_smul_hCliffordHermiteOdd₁ (φ : ℝ → ℂ) (p : ℕ) :
    ∫ x : 𝔼, φ ‖x‖ • hCliffordHermiteOdd₁ n p x = 0 := by
  have h := integral_neg_eq_self (fun x : 𝔼 => φ ‖x‖ • hCliffordHermiteOdd₁ n p x) volume
  simp only [norm_neg, hCliffordHermiteOdd₁_neg, smul_neg, integral_neg] at h
  have h2 : (2 : ℝ) • ∫ x : 𝔼, φ ‖x‖ • hCliffordHermiteOdd₁ n p x = 0 := by
    rw [two_smul]; nth_rewrite 1 [← h]; exact neg_add_cancel _
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

/-! ## The kernels with rotation -/

/-- **[BDeSDeSS06, (4.4), (5.1)]: the kernels and the transform with rotation**: for `s ∈ Ũ(n)`,
`a^{−n} s ψ(s̄ ((X − B)/a) s) s̄ = a^{−n} ψ((X − B)/a)`, so `G(a, b, s) = T_{(1)}[g](a, b)`. -/
theorem cliffordWaveletFamily_smoothSpinH_hchWavelet₁ {s : EuclideanCliffordAlgebra (n + n)}
    (hs : s ∈ unitarySpin n) (p : ℕ) (a : ℝ) (b : 𝔼) (g : 𝔼 → V) :
    cliffordWaveletFamily (smoothSpinH ⟨s, hs.1⟩ (toSmoothC (hchWavelet₁ n p)) : 𝔼 → V) a b =
        cliffordWaveletFamily (hchWavelet₁ n p : 𝔼 → V) a b ∧
      cliffordWaveletTransform (smoothSpinH ⟨s, hs.1⟩ (toSmoothC (hchWavelet₁ n p)) : 𝔼 → V) g a b =
        cliffordWaveletTransform (hchWavelet₁ n p : 𝔼 → V) g a b := by
  rw [(smoothSpinH_hchWavelet hs p).1, coe_toSmoothC]
  exact ⟨rfl, rfl⟩

/-! ## `β` is `∑ⱼ 𝔣ⱼ†𝔣ⱼ`, not `∑ⱼ 𝔣ⱼ𝔣ⱼ†` -/

/-- **`∑ⱼ 𝔣ⱼ𝔣ⱼ† ≠ ∑ⱼ 𝔣ⱼ†𝔣ⱼ`** on the constant `1`, `n ≥ 1`. -/
theorem sum_witt_mul_wittDagger_smoothOneC_ne (hn : 0 < n) :
    (∑ j, (𝒮).witt j * (𝒮).wittDagger j) (smoothOneC (n + n)) ≠ (𝒮).spinEuler (smoothOneC (n + n)) := by
  intro h
  have h1 : ∑ j, (𝒮).witt j * (𝒮).wittDagger j = smoothCliffordOpCC (𝔈).spinEltC := by
    simp only [CliffordGens.spinEltC, map_sum, map_mul, smoothCliffordOpCC_witt, smoothCliffordOpCC_wittDagger]
  rw [h1, spinEuler_eq_smoothCliffordOpCC] at h
  have h2 := congrArg (fun g : cliffordSmoothFun (n + n) => g 0) h
  have h3 : cliffordC (n + n) 1 = coordOf 1 := by simp [coordOf]
  simp only [smoothCliffordOpCC_apply, smoothOneC_apply, h3, cliffordMulCC_coordOf, mul_one] at h2
  have h4 : (𝔈).spinEltC = (𝔈).spinElt := coordOf_injective h2
  obtain ⟨hI, -⟩ := (𝔈).hermIdem_spinElt
  rw [(𝔈).spinEltC_eq] at h4
  have h5 : (𝔈).hermIdem * (𝔈).spinElt = (n : ℂ) • (𝔈).hermIdem := by
    conv_lhs => rw [← h4]
    rw [mul_sub, hI, zero_smul, sub_zero, Nat.cast_smul_eq_nsmul, nsmul_eq_mul']
  rw [hI, zero_smul] at h5
  rcases smul_eq_zero.1 h5.symm with h6 | h6
  · exact hn.ne' (by exact_mod_cast h6)
  · exact hermIdem_ne_zero h6

/-- **The Laguerre forms of `H_{2p+2}^{(3)}`, `H_{2p+2}^{(4)}` fail with `β = ∑ⱼ 𝔣ⱼ𝔣ⱼ†`**, `n ≥ 1`:
already for `p = 0`. -/
theorem not_hCliffordHermiteEven_sum_witt_mul_wittDagger (hn : 0 < n) :
    (¬ ∀ p : ℕ, hCliffordHermiteEven₁ n p = ((-1 : ℂ) ^ (p + 1) * 2 ^ p * p.factorial / 2) •
      ((∑ j, (𝒮).witt j * (𝒮).wittDagger j) ((𝒮).radOp (lagC n p) (smoothOneC (n + n))) -
        (1 / 2 : ℂ) • (𝒮).hzDagger ((𝒮).hz ((𝒮).radOp (lagC ((n : ℝ) + 1) p) (smoothOneC (n + n)))))) ∧
    (¬ ∀ p : ℕ, hCliffordHermiteEven₂ n p = ((-1 : ℂ) ^ (p + 1) * 2 ^ p * p.factorial / 2) •
      (((n : Module.End ℂ (cliffordSmoothFun (n + n))) - ∑ j, (𝒮).witt j * (𝒮).wittDagger j)
          ((𝒮).radOp (lagC n p) (smoothOneC (n + n))) -
        (1 / 2 : ℂ) • (𝒮).hz ((𝒮).hzDagger ((𝒮).radOp (lagC ((n : ℝ) + 1) p) (smoothOneC (n + n)))))) := by
  have hR : (𝒮).radOp (lagC n 0) (smoothOneC (n + n)) = smoothOneC (n + n) := by
    rw [lagC, generalizedLaguerre_zero, Polynomial.map_one, radOp, map_one, one_apply_eq_self]
  have hc : ((-1 : ℂ) ^ (0 + 1) * 2 ^ 0 * (Nat.factorial 0 : ℂ) / 2) ≠ 0 := by norm_num
  obtain ⟨-, -, e3, e4⟩ := hCliffordHermite_laguerre_paper (n := n) 0
  refine ⟨fun h => sum_witt_mul_wittDagger_smoothOneC_ne hn ?_,
    fun h => sum_witt_mul_wittDagger_smoothOneC_ne hn ?_⟩
  · have e := (h 0).symm.trans e3
    rw [hR] at e
    exact sub_left_injective (smul_right_injective _ hc e)
  · have e := (h 0).symm.trans e4
    rw [hR] at e
    have e' := sub_left_injective (smul_right_injective _ hc e)
    simp only [LinearMap.sub_apply] at e'
    exact sub_right_injective e'

/-! ## The transform is not an isometry on `L²` -/

private theorem exists_ne_zero_L2 : ∃ f : L2, f ≠ 0 := by
  refine ⟨indicatorConstLp 2 (s := Metric.ball (0 : 𝔼) 1) measurableSet_ball measure_ball_lt_top.ne
    (EuclideanSpace.single (∅ : Finset (Fin (n + n))) (1 : ℂ)), fun h => ?_⟩
  have hn := congrArg norm h
  rw [norm_indicatorConstLp (by norm_num) (by norm_num), norm_zero] at hn
  have hs : EuclideanSpace.single (∅ : Finset (Fin (n + n))) (1 : ℂ) ≠ 0 := fun h0 => by
    have := congrArg (fun v : V => v ∅) h0
    simp at this
  have hpos : 0 < volume.real (Metric.ball (0 : 𝔼) 1) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
  rcases mul_eq_zero.1 hn with h1 | h1
  · exact hs (norm_eq_zero.1 h1)
  · exact (Real.rpow_pos_of_pos hpos _).ne' h1

/-- **`ℋ⁺ ≠ 0`**: `ℙ_h^+ = ½(1 + H̃)` is not zero, as `H̃ = iH_XH_X| = −1` would make the
anticommuting involutions `H_X`, `H_X|` commute. -/
theorem exists_pPlus_hTildeC_ne_zero (hn : 0 < n) : ∃ g : L2, pPlus (hTildeC n) g = g ∧ g ≠ 0 := by
  by_contra H
  push Not at H
  have A := anticommInvolutions_hilbertXC (n := n) hn
  have hK : ∀ f : L2, hTildeC n f = -f := fun f => by
    have h0 := H _ ((hTildeC_decomp hn f).2.1)
    simp only [pPlus, smul_apply, add_apply,
      one_apply_eq_self, smul_eq_zero, one_div, inv_eq_zero, OfNat.ofNat_ne_zero,
      false_or] at h0
    exact eq_neg_of_add_eq_zero_right h0
  have hUV : ∀ f : L2, hilbertXC n (hilbertXJC n f) = Complex.I • f := fun f => by
    have h := hK f
    simp only [hTildeC, kOp, smul_apply, ContinuousLinearMap.comp_apply] at h
    have h' := congrArg (fun v => (-Complex.I) • v) h
    simp only [smul_smul, smul_neg] at h'
    rw [show -Complex.I * Complex.I = 1 by rw [neg_mul, Complex.I_mul_I, neg_neg], one_smul] at h'
    rw [h', neg_smul, neg_neg]
  have hU : ∀ f : L2, hilbertXC n f = Complex.I • hilbertXJC n f := fun f => by
    rw [← hUV (hilbertXJC n f), A.V_V]
  obtain ⟨f, hf⟩ := exists_ne_zero_L2 (n := n)
  have e1 := A.U_V f
  rw [hUV, hU, map_smul, A.V_V] at e1
  have e2 : (2 * Complex.I) • f = 0 := by rw [two_mul, add_smul]; nth_rewrite 2 [e1]; exact add_neg_cancel _
  exact hf ((smul_eq_zero.1 e2).resolve_left (by simp))

/-- **The type-one transform is not an isometry on all of `L²`**: for every `C`, the formula
`C^{−1} [∫ (T g₁)† T g₂ a^{−(2n+1)} da dB]₀ = [∫ g₁† g₂ dV]₀` fails for some `g₁ = g₂ ∈ ℋ⁺`. -/
theorem not_forall_parseval_hchCWT (hn : 0 < n) (p : ℕ) (C : ℝ) :
    ¬ ∀ g₁ g₂ : L2, C⁻¹ • (∫ q, cliffordPairingC (n + n) (cliffordWaveletTransform (hchWavelet₁ n p) g₁ q.1 q.2)
        (cliffordWaveletTransform (hchWavelet₁ n p) g₂ q.1 q.2) ∂cliffordWaveletMeasure (n + n) 1) ∅ =
      (∫ x, cliffordPairingC (n + n) ((g₁ : 𝔼 → V) x) ((g₂ : 𝔼 → V) x)) ∅ := by
  intro h
  obtain ⟨g, hg, hg0⟩ := exists_pPlus_hTildeC_ne_zero (n := n) hn
  have e := h g g
  have hL : ∫ q, cliffordPairingC (n + n) (cliffordWaveletTransform (hchWavelet₁ n p) g q.1 q.2)
      (cliffordWaveletTransform (hchWavelet₁ n p) g q.1 q.2) ∂cliffordWaveletMeasure (n + n) 1 = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_pos_fst_cliffordWaveletMeasure (m := n + n) 1] with q hq
    rw [((hchCWT_kernel hn p hq q.2).1 hg).1]
    simp
  have hI := (integral_cliffordPairingC_eq_sum_inner g g).1
  rw [hL, PiLp.zero_apply, smul_zero, ← cliffordEmptyCoordL_apply,
    ← (cliffordEmptyCoordL (n + n)).integral_comp_comm hI] at e
  simp_rw [cliffordEmptyCoordL_apply, cliffordPairingC_self_empty] at e
  rw [integral_complex_ofReal] at e
  have hint : Integrable fun x => ‖(g : 𝔼 → V) x‖ ^ 2 := (Lp.memLp g).integrable_norm_pow two_ne_zero
  have h0 : ∫ x, ‖(g : 𝔼 → V) x‖ ^ 2 = 0 := by exact_mod_cast e.symm
  have hae := (integral_eq_zero_iff_of_nonneg (fun x => by positivity) hint).1 h0
  refine hg0 (Lp.eq_zero_iff_ae_eq_zero.2 ?_)
  filter_upwards [hae] with x hx
  simpa using hx

/-! ## The admissibility integral -/

/-- **[BDeSDeSS06, §5]: the radial integral of the admissibility constant**,
`∫_{ℝ^{2n}} ¼ |w|^{4p+2}|w|^{−2n} e^{−|w|²} dV(w) = (2p)!/8 a_{2n}`, `a_{2n}` the area of `S^{2n−1}`. -/
theorem integral_admissibility_hchWavelet₁ (hn : 0 < n) (p : ℕ) :
    ∫ w : EuclideanPoint (n + n), (1 / 4 : ℝ) * (euclideanNorm w ^ (4 * p + 2) / euclideanNorm w ^ (2 * n)) *
      Real.exp (-euclideanNorm w ^ 2) = (2 * p).factorial / 8 * sphereArea (n + n) := by
  rw [integral_radial (by omega) (fun r => (1 / 4 : ℝ) * (r ^ (4 * p + 2) / r ^ (2 * n)) * Real.exp (-r ^ 2))]
  have hI : ∫ r in Ioi (0 : ℝ), r ^ (n + n - 1) • ((1 / 4 : ℝ) * (r ^ (4 * p + 2) / r ^ (2 * n)) *
      Real.exp (-r ^ 2)) = ∫ r in Ioi (0 : ℝ), (1 / 4 : ℝ) * (r ^ ((4 * p + 1 : ℕ) : ℝ) * Real.exp (-r ^ (2 : ℝ))) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) => ?_
    rw [Real.rpow_natCast, Real.rpow_two, smul_eq_mul]
    have h1 : r ^ (n + n - 1) * r = r ^ (2 * n) := by rw [← pow_succ]; congr 1; omega
    have h2 : r ^ (4 * p + 2) = r ^ (4 * p + 1) * r := pow_succ r _
    field_simp
    rw [h2, ← h1]; ring
  rw [hI, integral_const_mul, integral_rpow_mul_exp_neg_rpow (by norm_num) (lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg _))]
  have hg : ((((4 * p + 1 : ℕ) : ℝ) + 1) / 2) = ((2 * p : ℕ) : ℝ) + 1 := by push_cast; ring
  rw [hg, Real.Gamma_nat_eq_factorial, smul_eq_mul]
  ring

end CliffordAnalysis
