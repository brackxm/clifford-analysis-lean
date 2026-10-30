/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.CKSmooth.AxialUniqueness
public import CliffordAnalysis.Axial.FueterSceLocal
public import CliffordAnalysis.Axial.AxialExponential

/-!
# Axial monogenic functions of degree `k` are determined by their leading coefficient

[DSS92, II.5.1, Theorem 5.1.3, pp. 267–268, one-dimensional axis]. For `Q` homogeneous of degree
`k` and monogenic on `ℝⁿ`, not identically zero, an axial monogenic function of degree `k`,

`F(x₀, x) = (a(x₀, |x|²) + x b(x₀, |x|²)) Q(x)`,

monogenic on a connected `axialDomain n U` meeting the axis, with `a(x₀, 0) = 0` there, vanishes
(`eqOn_zero_of_smoothAxialMul_axis`): the source's `T_k(f) = A₀ = 0` forces `f = 0`, the uniqueness
in Theorem 5.1.3 (ii), and two such functions with the same leading coefficient coincide
(`eqOn_smoothAxialMul_of_axis`). For `Q = 1`, `k = 0` this is
`eqOn_zero_of_smoothAxial_axis` [DDG23, Theorem 2.10, p. 7, used in the proof of Theorem 4.2,
p. 10, and in §4.2, pp. 10–12]: an axially monogenic `a(x₀, |x|²) + x b(x₀, |x|²)` is determined
by its restriction to the real axis; the source cites the generalized CK extension [14]. The
leading coefficient is the source's generalized Taylor
coefficient, `ρ^{−k} F(t, ρξ) → a(t, 0) Q(ξ)` (`tendsto_smoothAxialMul_div_pow`, Theorem 5.1.3 (i)),
so `F` is determined by it (`eqOn_smoothAxialMul_of_tendsto`).

## The argument

* monogenicity gives the axial Cauchy–Riemann system of weight `n + 2k` on `s ≥ 0`
  (`axialCauchyRiemann_of_smoothCKMonogenicOnNhd_smoothAxialMul`, for `k = 0`
  `axialCauchyRiemann_of_smoothCKMonogenicOnNhd`): `(∂₀ + D) F = (V₁ + x V₂) Q(x)`
  (`smoothCKDirac_smoothAxialMul`), and `(V₁ − x V₂)(V₁ + x V₂) = V₁² + |x|² V₂²` is a real number,
  so `V₁ = V₂ = 0` wherever `Q(x) ≠ 0`, which on every sphere `|x|² = s > 0` happens, and at
  `s = 0` by continuity;
* in `r` with `r² = s`, `α(t, r) = a(t, r²)` and `γ(t, r) = b(t, r²)` satisfy
  `∂_r α = −r ∂_t γ` and `∂_t α = (n + 2k) γ + r ∂_r γ`, and, with Leibniz for `r f` and Clairaut
  (`CKSmooth/AxialUniqueness.lean`), every `∂_r^j α`, `∂_r^j γ` vanishes on the axis, by
  induction from `α(t, 0) = 0`;
* along a ray `r e` with `Q(e) ≠ 0`, `F(t, r e) = r^k α(t, r) Q(e) + r^{k+1} γ(t, r) e Q(e)` is
  analytic in `r` with all derivatives zero at `0`, hence zero; with `−e`, `α(t, r) Q(e) = 0` and
  `γ(t, r) e Q(e) = 0`, so `a = b = 0` near the axis point, and the identity theorem does the rest.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Set
open scoped ContDiff

namespace CliffordAnalysis

variable {n : ℕ}

local notation "ιₙ" => CliffordAlgebra.ι (euclideanQuadraticForm n)

/-- `(c − d x)(c + d x) = c² + d² |x|²`. -/
theorem smul_one_sub_mul_smul_one_add (c d : ℝ) (x : EuclideanPoint n) :
    (c • (1 : EuclideanCliffordAlgebra n) - d • ιₙ x) *
        (c • (1 : EuclideanCliffordAlgebra n) + d • ιₙ x) =
      (c ^ 2 + d ^ 2 * euclideanSqNorm x) • (1 : EuclideanCliffordAlgebra n) := by
  have hX := ι_mul_ι_self (n := n) x
  simp only [sub_mul, mul_add, smul_mul_smul_comm, one_mul, mul_one, hX, smul_smul]
  module

/-- A homogeneous `Q` of degree `k`, not identically zero, is nonzero at some `x ≠ 0` with
`|x|² = s`, for every `s > 0`. -/
theorem exists_sqNorm_eq_of_homogeneous {k : ℕ} {Q : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hn : 1 ≤ n) (hhom : ∀ (r : ℝ) x, Q (r • x) = r ^ k • Q x) (hQ0 : ∃ x, Q x ≠ 0) {s : ℝ}
    (hs : 0 < s) : ∃ x, euclideanSqNorm x = s ∧ Q x ≠ 0 := by
  obtain ⟨w₀, hw₀⟩ := hQ0
  -- a nonzero `w` with `Q w ≠ 0`
  obtain ⟨w, hw0, hw⟩ : ∃ w : EuclideanPoint n, w ≠ 0 ∧ Q w ≠ 0 := by
    by_cases h : w₀ = 0
    · set e : EuclideanPoint n := Pi.single ⟨0, by omega⟩ 1
      have he : e ≠ 0 := fun h => by simpa [e] using congrFun h ⟨0, by omega⟩
      rcases k with _ | k
      · refine ⟨e, he, ?_⟩
        have := hhom 0 e
        rw [zero_smul, pow_zero, one_smul, ← h] at this
        rwa [← this]
      · exfalso
        have := hhom 0 w₀
        rw [zero_smul, zero_pow (Nat.succ_ne_zero k), zero_smul, ← h] at this
        exact hw₀ (h ▸ this)
    · exact ⟨w₀, h, hw₀⟩
  have hwpos : 0 < euclideanSqNorm w :=
    (euclideanSqNorm_nonneg _).lt_of_ne' fun h => hw0 (euclideanSqNorm_eq_zero_iff.1 h)
  set c := Real.sqrt (s / euclideanSqNorm w)
  have hc : 0 < c := Real.sqrt_pos.2 (div_pos hs hwpos)
  have hc2 : c ^ 2 = s / euclideanSqNorm w := Real.sq_sqrt (div_pos hs hwpos).le
  refine ⟨c • w, ?_, ?_⟩
  · have : euclideanSqNorm (c • w) = c ^ 2 * euclideanSqNorm w := by
      simp only [euclideanSqNorm, euclideanNormSq, Pi.smul_apply, smul_eq_mul, mul_pow,
        ← Finset.mul_sum]
    rw [this, hc2]
    field_simp
  · rw [hhom]
    exact smul_ne_zero (pow_ne_zero _ hc.ne') hw

/-- **Monogenicity of `(a + x b) Q` gives the axial Cauchy–Riemann system of weight `n + 2k` on
`s ≥ 0`**, for `Q` homogeneous monogenic of degree `k`, not identically zero. -/
theorem axialCauchyRiemann_of_smoothCKMonogenicOnNhd_smoothAxialMul (hn : 1 ≤ n) {k : ℕ}
    {Q : EuclideanPoint n → EuclideanCliffordAlgebra n} (hQ : SmoothMonogenic Q)
    (hE : ∀ x, smoothEuler Q x = (k : ℝ) • Q x) (hhom : ∀ (r : ℝ) x, Q (r • x) = r ^ k • Q x)
    (hQ0 : ∃ x, Q x ≠ 0) {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {a b : ℝ × ℝ → ℝ} (ha : ContDiffOn ℝ ∞ a U) (hb : ContDiffOn ℝ ∞ b U)
    (hF : SmoothCKMonogenicOnNhd (smoothAxialMul n a b Q) (axialDomain n U)) {q : ℝ × ℝ}
    (hq : q ∈ U) (hs : 0 ≤ q.2) :
    axialTimeDeriv a q - ((n : ℝ) + 2 * k) * b q - 2 * q.2 * axialRadialDeriv b q = 0 ∧
      axialTimeDeriv b q + 2 * axialRadialDeriv a q = 0 := by
  set V₁ : ℝ × ℝ → ℝ := fun q =>
    axialTimeDeriv a q - ((n : ℝ) + 2 * k) * b q - 2 * q.2 * axialRadialDeriv b q
  set V₂ : ℝ × ℝ → ℝ := fun q => axialTimeDeriv b q + 2 * axialRadialDeriv a q
  have hpos : ∀ q ∈ U, 0 < q.2 → V₁ q = 0 ∧ V₂ q = 0 := by
    intro q hq hs
    obtain ⟨x, hxsq, hQx⟩ := exists_sqNorm_eq_of_homogeneous hn hhom hQ0 hs
    have hp : (q.1, x) ∈ axialDomain n U := by
      rw [mem_axialDomain]; simpa [hxsq] using hq
    have hD := (hF _ hp).2
    obtain ⟨a', ha', haa'⟩ := exists_contDiff_eventuallyEq_of_contDiffOn ha hU hq
    obtain ⟨b', hb', hbb'⟩ := exists_contDiff_eventuallyEq_of_contDiffOn hb hU hq
    have hq' : ((q.1, x).1, euclideanSqNorm (q.1, x).2) = q := by simp [hxsq]
    have hev : smoothAxialMul n a b Q =ᶠ[𝓝 (q.1, x)] smoothAxialMul n a' b' Q := by
      rw [← hq'] at haa' hbb'
      filter_upwards [smoothAxial_eventuallyEq haa' hbb'] with p' hp'
      simp only [smoothAxialMul, hp']
    rw [smoothCKDirac_congr_of_eventuallyEq hev,
      smoothCKDirac_smoothAxialMul (ha'.of_le (by simp)) (hb'.of_le (by simp)) hQ hE] at hD
    rw [smoothAxialMul] at hD
    simp only [smoothAxial] at hD
    rw [hq'] at hD
    simp only [hxsq] at hD
    set A := axialTimeDeriv a' q - ((n : ℝ) + 2 * k) * b' q - 2 * q.2 * axialRadialDeriv b' q
    set B := axialTimeDeriv b' q + 2 * axialRadialDeriv a' q
    have hAB : (A ^ 2 + B ^ 2 * euclideanSqNorm x) • Q x = 0 := by
      rw [← one_mul (Q x), ← smul_mul_assoc, ← smul_one_sub_mul_smul_one_add, mul_assoc, hD,
        mul_zero]
    have h0 : A ^ 2 + B ^ 2 * q.2 = 0 := by
      rw [← hxsq]
      exact (smul_eq_zero.1 hAB).resolve_right hQx
    have hA : A = 0 := by nlinarith [sq_nonneg A, sq_nonneg B]
    have hB : B = 0 := by
      have : B ^ 2 * q.2 = 0 := by nlinarith [sq_nonneg A, sq_nonneg B]
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 ((mul_eq_zero.1 this).resolve_right hs.ne')
    refine ⟨?_, ?_⟩
    · simp only [V₁]
      rw [(axialTimeDeriv_eventuallyEq haa').eq_of_nhds, hbb'.eq_of_nhds,
        (axialRadialDeriv_eventuallyEq hbb').eq_of_nhds]
      exact hA
    · simp only [V₂]
      rw [(axialTimeDeriv_eventuallyEq hbb').eq_of_nhds,
        (axialRadialDeriv_eventuallyEq haa').eq_of_nhds]
      exact hB
  exact axialCauchyRiemann_of_pos hU ha hb _ hpos hq hs

/-- **Monogenicity gives the axial Cauchy–Riemann system on `s ≥ 0`**: for `F = a(x₀, |x|²) +
x b(x₀, |x|²)` monogenic on `axialDomain n U`, `∂₀ a = n b + 2s ∂_s b` and `∂₀ b = −2 ∂_s a` at the
points of `U` with `s ≥ 0`. The case `Q = 1`, `k = 0` of
`axialCauchyRiemann_of_smoothCKMonogenicOnNhd_smoothAxialMul`. -/
theorem axialCauchyRiemann_of_smoothCKMonogenicOnNhd (hn : 1 ≤ n) {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {a b : ℝ × ℝ → ℝ} (ha : ContDiffOn ℝ ∞ a U) (hb : ContDiffOn ℝ ∞ b U)
    (hF : SmoothCKMonogenicOnNhd (smoothAxial n a b) (axialDomain n U)) {q : ℝ × ℝ} (hq : q ∈ U)
    (hs : 0 ≤ q.2) :
    axialTimeDeriv a q - n * b q - 2 * q.2 * axialRadialDeriv b q = 0 ∧
      axialTimeDeriv b q + 2 * axialRadialDeriv a q = 0 := by
  rw [← smoothAxialMul_one] at hF
  simpa only [Nat.cast_zero, mul_zero, add_zero] using
    axialCauchyRiemann_of_smoothCKMonogenicOnNhd_smoothAxialMul hn smoothMonogenic_one
      smoothEuler_one (by simp) ⟨0, one_ne_zero⟩ hU ha hb hF hq hs

/-! ### Flatness on the axis -/

section Flat

variable {W : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}

/-- If every `∂_rʲ f` vanishes at `(t, 0)`, so does every `∂_rʲ (r f)`. -/
theorem axialRadialDeriv_iterate_snd_mul_axis (hW : IsOpen W) (hf : ContDiffOn ℝ ∞ f W) {t : ℝ}
    (ht : (t, (0 : ℝ)) ∈ W) (h : ∀ j, axialRadialDeriv^[j] f (t, 0) = 0) (j : ℕ) :
    axialRadialDeriv^[j] (fun q => q.2 * f q) (t, 0) = 0 := by
  rcases j with _ | j
  · simp
  · rw [axialRadialDeriv_iterate_snd_mul hW hf j ht]
    simp [h]

/-- If every `∂_rʲ f` vanishes at `(t, 0)`, so does every `∂_rʲ (rᵐ f)`. -/
theorem axialRadialDeriv_iterate_snd_pow_mul_axis (hW : IsOpen W) (hf : ContDiffOn ℝ ∞ f W)
    {t : ℝ} (ht : (t, (0 : ℝ)) ∈ W) (h : ∀ j, axialRadialDeriv^[j] f (t, 0) = 0) (m : ℕ) :
    ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => q.2 ^ m * f q) W ∧
      ∀ j, axialRadialDeriv^[j] (fun q : ℝ × ℝ => q.2 ^ m * f q) (t, 0) = 0 := by
  induction m with
  | zero =>
    have hfun : (fun q : ℝ × ℝ => q.2 ^ 0 * f q) = f := funext fun q => by simp
    rw [hfun]
    exact ⟨hf, h⟩
  | succ m ih =>
    have hfun : (fun q : ℝ × ℝ => q.2 ^ (m + 1) * f q) = fun q => q.2 * (q.2 ^ m * f q) :=
      funext fun q => by ring
    rw [hfun]
    exact ⟨contDiffOn_snd.mul ih.1, axialRadialDeriv_iterate_snd_mul_axis hW ih.1 ht ih.2⟩

end Flat

/-! ### The theorem -/

/-- **An axial monogenic function of degree `k` with vanishing leading coefficient vanishes**
[DSS92, II.5.1, Theorem 5.1.3 (ii), p. 268, one-dimensional axis], `n ≥ 1`: for `Q` homogeneous of
degree `k`, monogenic and not identically zero, if `F = (a(x₀, |x|²) + x b(x₀, |x|²)) Q(x)`, `a`,
`b` smooth on an open `U`, is monogenic on the connected `axialDomain n U`, which meets the axis,
and `a(x₀, 0) = 0` there, then `F = 0`. -/
theorem eqOn_zero_of_smoothAxialMul_axis (hn : 1 ≤ n) {k : ℕ}
    {Q : EuclideanPoint n → EuclideanCliffordAlgebra n} (hQ : SmoothMonogenic Q)
    (hE : ∀ x, smoothEuler Q x = (k : ℝ) • Q x) (hhom : ∀ (r : ℝ) x, Q (r • x) = r ^ k • Q x)
    (hQ0 : ∃ x, Q x ≠ 0) {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hUc : IsPreconnected (axialDomain n U)) {a b : ℝ × ℝ → ℝ} (ha : ContDiffOn ℝ ∞ a U)
    (hb : ContDiffOn ℝ ∞ b U)
    (hF : SmoothCKMonogenicOnNhd (smoothAxialMul n a b Q) (axialDomain n U))
    {t₀ : ℝ} (ht₀ : (t₀, (0 : ℝ)) ∈ U) (h0 : ∀ t, (t, (0 : ℝ)) ∈ U → a (t, 0) = 0) :
    EqOn (smoothAxialMul n a b Q) 0 (axialDomain n U) := by
  set ν : ℝ := (n : ℝ) + 2 * k with hνdef
  -- the coefficients in `(t, r)`, `r² = s`
  set W : Set (ℝ × ℝ) := {q | (q.1, q.2 ^ 2) ∈ U} with hWdef
  have hm : ContDiff ℝ ∞ fun q : ℝ × ℝ => ((q.1, q.2 ^ 2) : ℝ × ℝ) := by fun_prop
  have hW : IsOpen W := hU.preimage hm.continuous
  set α : ℝ × ℝ → ℝ := fun q => a (q.1, q.2 ^ 2) with hαdef
  set γ : ℝ × ℝ → ℝ := fun q => b (q.1, q.2 ^ 2) with hγdef
  have hαs : ContDiffOn ℝ ∞ α W := ha.comp hm.contDiffOn fun q hq => hq
  have hγs : ContDiffOn ℝ ∞ γ W := hb.comp hm.contDiffOn fun q hq => hq
  have hda : ∀ q ∈ W, DifferentiableAt ℝ a (q.1, q.2 ^ 2) := fun q hq =>
    (ha.contDiffAt (hU.mem_nhds hq)).differentiableAt (by simp)
  have hdb : ∀ q ∈ W, DifferentiableAt ℝ b (q.1, q.2 ^ 2) := fun q hq =>
    (hb.contDiffAt (hU.mem_nhds hq)).differentiableAt (by simp)
  have hCR : ∀ q ∈ W, _ := fun q hq =>
    axialCauchyRiemann_of_smoothCKMonogenicOnNhd_smoothAxialMul hn hQ hE hhom hQ0 hU ha hb hF
      (q := (q.1, q.2 ^ 2)) hq (sq_nonneg _)
  -- the system in `(t, r)`
  have hsys₁ : ∀ q ∈ W, axialRadialDeriv α q = q.2 * ((-1) * axialTimeDeriv γ q) := fun q hq => by
    rw [hαdef, hγdef, axialRadialDeriv_comp_sq (hda q hq), axialTimeDeriv_comp_sq (hdb q hq)]
    have := (hCR q hq).2
    linear_combination q.2 * this
  have hsys₂ : ∀ q ∈ W, axialTimeDeriv α q = ν * γ q + q.2 * axialRadialDeriv γ q :=
    fun q hq => by
      rw [hαdef, hγdef, axialRadialDeriv_comp_sq (hdb q hq), axialTimeDeriv_comp_sq (hda q hq)]
      have := (hCR q hq).1
      linear_combination this
  have hW0 : ∀ t, (t, (0 : ℝ)) ∈ W ↔ (t, (0 : ℝ)) ∈ U := fun t => by simp [hWdef]
  -- every `r`-derivative vanishes on the axis
  have hvan : ∀ j, ∀ t, (t, (0 : ℝ)) ∈ W →
      axialRadialDeriv^[j] α (t, 0) = 0 ∧ axialRadialDeriv^[j] γ (t, 0) = 0 := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      have hαk : ∀ t, (t, (0 : ℝ)) ∈ W → axialRadialDeriv^[j] α (t, 0) = 0 := by
        intro t ht
        rcases j with _ | i
        · simpa [hαdef] using h0 t ((hW0 t).1 ht)
        rw [Function.iterate_succ_apply, axialRadialDeriv_iterate_eqOn hW hsys₁ i ht]
        rcases i with _ | l
        · simp
        have hg : ContDiffOn ℝ ∞ (fun q => (-1 : ℝ) * axialTimeDeriv γ q) W :=
          contDiffOn_const.mul (contDiffOn_axialTimeDeriv_of_isOpen hγs hW)
        rw [axialRadialDeriv_iterate_snd_mul hW hg l ht]
        dsimp only
        rw [axialRadialDeriv_iterate_const_mul hW (contDiffOn_axialTimeDeriv_of_isOpen hγs hW) _ l
          ht]
        dsimp only
        rw [← axialTimeDeriv_axialRadialDeriv_iterate hW hγs l ht,
          axialTimeDeriv_eq_zero_of_axis hW (contDiffOn_axialRadialDeriv_iterate_of_isOpen hγs hW l)
            (fun t' ht' => (ih l (by omega) t' ht').2) ht]
        simp
      refine fun t ht => ⟨hαk t ht, ?_⟩
      have hT := axialTimeDeriv_eq_zero_of_axis hW
        (contDiffOn_axialRadialDeriv_iterate_of_isOpen hαs hW j) hαk ht
      rw [axialTimeDeriv_axialRadialDeriv_iterate hW hαs j ht,
        axialRadialDeriv_iterate_eqOn hW hsys₂ j ht] at hT
      have hRγ := contDiffOn_axialRadialDeriv_of_isOpen hγs hW
      rw [axialRadialDeriv_iterate_add hW (contDiffOn_const.mul hγs)
        (contDiffOn_snd.mul hRγ) j ht] at hT
      try dsimp only at hT
      rw [axialRadialDeriv_iterate_const_mul hW hγs _ j ht] at hT
      try dsimp only at hT
      have hpos : (0 : ℝ) < ν + j := by
        have : (1 : ℝ) ≤ n := by exact_mod_cast hn
        simp only [hνdef]
        positivity
      rcases j with _ | i
      · simp only [Function.iterate_zero, id, zero_mul, add_zero] at hT
        have := (mul_eq_zero.1 hT).resolve_left (by simpa using hpos.ne')
        simpa using this
      · rw [axialRadialDeriv_iterate_snd_mul hW hRγ i ht] at hT
        dsimp only at hT
        simp only [zero_mul, zero_add] at hT
        have h' : (ν + (i + 1)) * axialRadialDeriv^[i + 1] γ (t, 0) = 0 := by
          rw [Function.iterate_succ_apply] at hT ⊢
          linear_combination hT
        push_cast at hpos
        exact (mul_eq_zero.1 h').resolve_left hpos.ne'
  -- `F` is analytic
  have hΩo : IsOpen (axialDomain n U) := isOpen_axialDomain hU
  have hAn : AnalyticOnNhd ℝ (ckCoordinates (smoothAxialMul n a b Q) ∘ ckSpaceEquiv n)
      (ckSpaceEquiv n ⁻¹' axialDomain n U) :=
    analyticOnNhd_of_harmonicOnNhd_pi (by omega) (hΩo.preimage (ckSpaceEquiv n).continuous)
      (harmonicOnNhd_ckCoordinates_comp hΩo hF)
  -- a box about `(t₀, 0)`
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU _ ht₀
  set δ := min (ε / 2) 1 with hδdef
  have hδ : 0 < δ := lt_min (half_pos hε) one_pos
  have hbox : ∀ t r : ℝ, |t - t₀| < δ → |r| < δ → (t, r ^ 2) ∈ U := fun t r ht hr => by
    refine hball ?_
    have hδ1 : δ ≤ 1 := min_le_right _ _
    have hδ2 : δ ≤ ε / 2 := min_le_left _ _
    have hr2 : r ^ 2 < ε := by
      have : r ^ 2 < δ ^ 2 := by
        rw [← sq_abs]; exact pow_lt_pow_left₀ hr (abs_nonneg r) (by norm_num)
      nlinarith
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero,
      abs_of_nonneg (sq_nonneg r)]
    exact max_lt (by linarith) hr2
  -- a unit `e` with `Q(e) ≠ 0`
  obtain ⟨e, he1, hQe⟩ := exists_sqNorm_eq_of_homogeneous hn hhom hQ0 one_pos
  have hesq : ∀ r : ℝ, euclideanSqNorm (r • e) = r ^ 2 := fun r => by
    have : euclideanSqNorm (r • e) = r ^ 2 * euclideanSqNorm e := by
      simp only [euclideanSqNorm, euclideanNormSq, Pi.smul_apply, smul_eq_mul, mul_pow,
        ← Finset.mul_sum]
    rw [this, he1, mul_one]
  have hee : ιₙ e * ιₙ e = -1 := by
    rw [ι_mul_ι_self, he1]
    simp
  have heQ : ιₙ e * Q e ≠ 0 := fun h => hQe (by
    have := congrArg (fun v => -(ιₙ e * v)) h
    simpa [← mul_assoc, hee] using this)
  have hFre : ∀ t r : ℝ, smoothAxialMul n a b Q (t, r • e) =
      (r ^ k * α (t, r)) • Q e + (r ^ (k + 1) * γ (t, r)) • (ιₙ e * Q e) := fun t r => by
    rw [smoothAxialMul_apply]
    simp only [hesq, hhom, map_smul, smul_mul_smul_comm, smul_smul, hαdef, hγdef]
    congr 1
    · ring_nf
    · congr 1
      ring
  -- along the ray `r e`, `F` vanishes
  have hray : ∀ t : ℝ, |t - t₀| < δ → ∀ r ∈ Ioo (-δ) δ, smoothAxialMul n a b Q (t, r • e) = 0 := by
    intro t ht
    have htW : (t, (0 : ℝ)) ∈ W := by simpa [hWdef] using hbox t 0 ht (by simpa using hδ)
    have hmemΩ : ∀ r ∈ Ioo (-δ) δ, ((t, r • e) : ℝ × EuclideanPoint n) ∈ axialDomain n U :=
      fun r hr => by
        rw [mem_axialDomain]
        simpa [hesq] using hbox t r ht (abs_lt.2 ⟨hr.1, hr.2⟩)
    set ℓ : ℝ → EuclideanSpace ℝ (Fin (n + 1)) := fun r =>
      (ckSpaceEquiv n).symm (t, 0) + r • (ckSpaceEquiv n).symm (0, e) with hℓdef
    have hℓ : ∀ r, ckSpaceEquiv n (ℓ r) = (t, r • e) := fun r => by
      simp only [hℓdef, map_add, map_smul, ContinuousLinearEquiv.apply_symm_apply]
      simp
    have hanal : ∀ L : EuclideanCliffordCoordinates n →L[ℝ] ℝ,
        AnalyticOnNhd ℝ (fun r => L (euclideanCliffordCoordinateEquiv n
          (smoothAxialMul n a b Q (t, r • e)))) (Ioo (-δ) δ) := fun L r hr => by
      have h1 : AnalyticAt ℝ ℓ r := analyticAt_const.add (analyticAt_id.smul analyticAt_const)
      have h2 := hAn (ℓ r) (by simpa [hℓ] using hmemΩ r hr)
      have h3 := (L.analyticAt _).comp (h2.comp h1)
      refine h3.congr (Filter.Eventually.of_forall fun r' => ?_)
      simp [Function.comp_apply, hℓ, ckCoordinates]
    have hfα := axialRadialDeriv_iterate_snd_pow_mul_axis hW hαs htW (fun j => (hvan j t htW).1) k
    have hfγ := axialRadialDeriv_iterate_snd_pow_mul_axis hW hγs htW
      (fun j => (hvan j t htW).2) (k + 1)
    have hcoord : ∀ S : Finset (Fin n), EqOn (fun r => euclideanCliffordCoordinateEquiv n
        (smoothAxialMul n a b Q (t, r • e)) S) 0 (Ioo (-δ) δ) := by
      intro S
      set L : EuclideanCliffordCoordinates n →L[ℝ] ℝ := ContinuousLinearMap.proj S
      set c := euclideanCliffordCoordinateEquiv n (Q e) S
      set d := euclideanCliffordCoordinateEquiv n (ιₙ e * Q e) S
      set g : ℝ × ℝ → ℝ := fun q => c * (q.2 ^ k * α q) + d * (q.2 ^ (k + 1) * γ q)
      have hg : ContDiffOn ℝ ∞ g W := (contDiffOn_const.mul hfα.1).add (contDiffOn_const.mul hfγ.1)
      have hfun : (fun r => L (euclideanCliffordCoordinateEquiv n
          (smoothAxialMul n a b Q (t, r • e)))) = fun r => g (t, r) := funext fun r => by
        simp only [L, ContinuousLinearMap.proj_apply, hFre, map_add, map_smul, smul_eq_mul, g, c, d]
        ring
      have h := eqOn_zero_of_iteratedDeriv_eq_zero hδ (hfun ▸ hanal L) fun j => by
        rw [iteratedDeriv_slice hW hg j htW, axialRadialDeriv_iterate_add hW
          (contDiffOn_const.mul hfα.1) (contDiffOn_const.mul hfγ.1) j htW]
        dsimp only
        rw [axialRadialDeriv_iterate_const_mul hW hfα.1 _ j htW,
          axialRadialDeriv_iterate_const_mul hW hfγ.1 _ j htW]
        dsimp only
        rw [hfα.2 j, hfγ.2 j]
        ring
      intro r hr
      have h' := congrFun hfun r
      simp only [L, ContinuousLinearMap.proj_apply] at h'
      show _ = (0 : ℝ)
      dsimp only
      rw [h']
      exact h hr
    intro r hr
    apply (euclideanCliffordCoordinateEquiv n).injective
    funext S
    simpa using hcoord S hr
  -- hence `α` and `γ` vanish near the axis point
  have hαγ : ∀ t : ℝ, |t - t₀| < δ → ∀ r ∈ Ioo (-δ) δ, α (t, r) = 0 ∧ γ (t, r) = 0 := by
    intro t ht r hr
    have htW : (t, (0 : ℝ)) ∈ W := by simpa [hWdef] using hbox t 0 ht (by simpa using hδ)
    rcases eq_or_ne r 0 with rfl | hr0
    · exact ⟨(hvan 0 t htW).1, (hvan 0 t htW).2⟩
    have hneg : -r ∈ Ioo (-δ) δ := ⟨by linarith [hr.2], by linarith [hr.1]⟩
    have h1 := hray t ht r hr
    have h2 := hray t ht (-r) hneg
    rw [hFre] at h1 h2
    have hα' : α (t, -r) = α (t, r) := by simp [hαdef]
    have hγ' : γ (t, -r) = γ (t, r) := by simp [hγdef]
    rw [hα', hγ', neg_pow, neg_pow] at h2
    set u := (r ^ k * α (t, r)) • Q e
    set v := (r ^ (k + 1) * γ (t, r)) • (ιₙ e * Q e)
    have h2' : (-1 : ℝ) ^ k • (u - v) = 0 := by
      rw [← h2, smul_sub]
      simp only [u, v, smul_smul, pow_succ]
      module
    have hsub : u - v = 0 := (smul_eq_zero.1 h2').resolve_left (pow_ne_zero _ (by norm_num))
    have hu : u = 0 := by
      have : (2 : ℝ) • u = 0 := by
        rw [show (2 : ℝ) • u = (u + v) + (u - v) by module, h1, hsub, add_zero]
      exact (smul_eq_zero.1 this).resolve_left (by norm_num)
    have hv : v = 0 := by rw [← sub_eq_zero.1 hsub]; exact hu
    refine ⟨?_, ?_⟩
    · have := (smul_eq_zero.1 hu).resolve_right hQe
      exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ hr0)
    · have := (smul_eq_zero.1 hv).resolve_right heQ
      exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ hr0)
  -- `F = 0` near `(t₀, 0)`
  have hloc : smoothAxialMul n a b Q =ᶠ[𝓝 ((t₀, 0) : ℝ × EuclideanPoint n)] fun _ => 0 := by
    have hN : IsOpen {p : ℝ × EuclideanPoint n | |p.1 - t₀| < δ ∧ euclideanSqNorm p.2 < δ ^ 2} :=
      (isOpen_lt (continuous_abs.comp (continuous_fst.sub continuous_const)) continuous_const).inter
        (isOpen_lt ((show Continuous fun x : EuclideanPoint n => euclideanSqNorm x from
          continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2).comp continuous_snd)
          continuous_const)
    refine Filter.eventually_of_mem (hN.mem_nhds ⟨by simpa using hδ, by
      simpa [euclideanSqNorm, euclideanNormSq] using pow_pos hδ 2⟩) fun p hp => ?_
    obtain ⟨hp1, hp2⟩ := hp
    set r := Real.sqrt (euclideanSqNorm p.2)
    have hr2 : r ^ 2 = euclideanSqNorm p.2 := Real.sq_sqrt (euclideanSqNorm_nonneg _)
    have hr : r ∈ Ioo (-δ) δ := by
      refine ⟨by linarith [Real.sqrt_nonneg (euclideanSqNorm p.2)], ?_⟩
      rw [Real.sqrt_lt' hδ]; exact hp2
    obtain ⟨hα0, hγ0⟩ := hαγ p.1 hp1 r hr
    have ha0 : a (p.1, euclideanSqNorm p.2) = 0 := by simpa [hαdef, hr2] using hα0
    have hb0 : b (p.1, euclideanSqNorm p.2) = 0 := by simpa [hγdef, hr2] using hγ0
    simp [smoothAxialMul_apply, ha0, hb0]
  intro p hp
  exact eqOn_of_smoothCKMonogenicOnNhd_of_eventuallyEq hn hΩo hUc hF smoothCKMonogenicOnNhd_zero
    (p₀ := ((t₀, 0) : ℝ × EuclideanPoint n))
    (by rw [mem_axialDomain]; simpa [euclideanSqNorm, euclideanNormSq] using ht₀) hloc hp

/-- **An axial monogenic function vanishing on the axis vanishes** ([DDG23, Theorem 2.10, p. 7],
used in the proof of Theorem 4.2, p. 10), `n ≥ 1`: if `F = a(x₀, |x|²) + x b(x₀, |x|²)`, `a`, `b`
smooth on an open `U`, is monogenic on the connected `axialDomain n U`, which meets the axis, and
`F(x₀, 0) = a(x₀, 0) = 0` there, then `F = 0`. The case `Q = 1`, `k = 0` of
`eqOn_zero_of_smoothAxialMul_axis`. -/
theorem eqOn_zero_of_smoothAxial_axis (hn : 1 ≤ n) {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hUc : IsPreconnected (axialDomain n U)) {a b : ℝ × ℝ → ℝ} (ha : ContDiffOn ℝ ∞ a U)
    (hb : ContDiffOn ℝ ∞ b U) (hF : SmoothCKMonogenicOnNhd (smoothAxial n a b) (axialDomain n U))
    {t₀ : ℝ} (ht₀ : (t₀, (0 : ℝ)) ∈ U) (h0 : ∀ t, (t, (0 : ℝ)) ∈ U → a (t, 0) = 0) :
    EqOn (smoothAxial n a b) 0 (axialDomain n U) := by
  rw [← smoothAxialMul_one] at hF ⊢
  exact eqOn_zero_of_smoothAxialMul_axis hn smoothMonogenic_one smoothEuler_one (by simp)
    ⟨0, one_ne_zero⟩ hU hUc ha hb hF ht₀ h0

/-- **Axial monogenic functions of degree `k` with the same leading coefficient coincide**
[DSS92, II.5.1, Theorem 5.1.3 (ii), p. 268, one-dimensional axis], `n ≥ 1`. -/
theorem eqOn_smoothAxialMul_of_axis (hn : 1 ≤ n) {k : ℕ}
    {Q : EuclideanPoint n → EuclideanCliffordAlgebra n} (hQ : SmoothMonogenic Q)
    (hE : ∀ x, smoothEuler Q x = (k : ℝ) • Q x) (hhom : ∀ (r : ℝ) x, Q (r • x) = r ^ k • Q x)
    (hQ0 : ∃ x, Q x ≠ 0) {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hUc : IsPreconnected (axialDomain n U)) {a₁ b₁ a₂ b₂ : ℝ × ℝ → ℝ}
    (ha₁ : ContDiffOn ℝ ∞ a₁ U) (hb₁ : ContDiffOn ℝ ∞ b₁ U) (ha₂ : ContDiffOn ℝ ∞ a₂ U)
    (hb₂ : ContDiffOn ℝ ∞ b₂ U)
    (hF₁ : SmoothCKMonogenicOnNhd (smoothAxialMul n a₁ b₁ Q) (axialDomain n U))
    (hF₂ : SmoothCKMonogenicOnNhd (smoothAxialMul n a₂ b₂ Q) (axialDomain n U))
    {t₀ : ℝ} (ht₀ : (t₀, (0 : ℝ)) ∈ U) (h0 : ∀ t, (t, (0 : ℝ)) ∈ U → a₁ (t, 0) = a₂ (t, 0)) :
    EqOn (smoothAxialMul n a₁ b₁ Q) (smoothAxialMul n a₂ b₂ Q) (axialDomain n U) := by
  have hfun : smoothAxialMul n (fun q => a₁ q - a₂ q) (fun q => b₁ q - b₂ q) Q =
      fun p => smoothAxialMul n a₁ b₁ Q p - smoothAxialMul n a₂ b₂ Q p := by
    funext p
    simp only [smoothAxialMul_apply, sub_smul]
    abel
  have hD : SmoothCKMonogenicOnNhd (smoothAxialMul n (fun q => a₁ q - a₂ q)
      (fun q => b₁ q - b₂ q) Q) (axialDomain n U) := by
    rw [hfun]
    exact hF₁.sub (isOpen_axialDomain hU) hF₂
  intro p hp
  have h := eqOn_zero_of_smoothAxialMul_axis hn hQ hE hhom hQ0 hU hUc (ha₁.sub ha₂) (hb₁.sub hb₂)
    hD ht₀ (fun t ht => sub_eq_zero.2 (h0 t ht)) hp
  rw [hfun] at h
  exact sub_eq_zero.1 h

/-- **The generalized Taylor coefficient** [DSS92, II.5.1, Theorem 5.1.3 (i), p. 267],
one-dimensional axis: for `Q` homogeneous of degree `k` and `a`, `b` continuous at `(t, 0)`,
`ρ^{−k} F(t, ρξ) → a(t, 0) Q(ξ)` as `ρ → 0`, in coordinates. -/
theorem tendsto_smoothAxialMul_div_pow {k : ℕ} {Q : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hhom : ∀ (r : ℝ) x, Q (r • x) = r ^ k • Q x) {a b : ℝ × ℝ → ℝ} {t : ℝ}
    (ha : ContinuousAt a (t, 0)) (hb : ContinuousAt b (t, 0)) (ξ : EuclideanPoint n) :
    Tendsto (fun ρ : ℝ => euclideanCliffordCoordinateEquiv n
        ((ρ ^ k)⁻¹ • smoothAxialMul n a b Q (t, ρ • ξ))) (𝓝[≠] 0)
      (𝓝 (euclideanCliffordCoordinateEquiv n (a (t, 0) • Q ξ))) := by
  set c := euclideanSqNorm ξ
  have hsq : ∀ ρ : ℝ, euclideanSqNorm (ρ • ξ) = ρ ^ 2 * c := fun ρ => by
    simp only [c, euclideanSqNorm, euclideanNormSq, Pi.smul_apply, smul_eq_mul, mul_pow,
      ← Finset.mul_sum]
  have hform : ∀ ρ : ℝ, ρ ≠ 0 → euclideanCliffordCoordinateEquiv n
      ((ρ ^ k)⁻¹ • smoothAxialMul n a b Q (t, ρ • ξ)) =
        a (t, ρ ^ 2 * c) • euclideanCliffordCoordinateEquiv n (Q ξ) +
          (ρ * b (t, ρ ^ 2 * c)) • euclideanCliffordCoordinateEquiv n (ιₙ ξ * Q ξ) := by
    intro ρ hρ
    rw [smoothAxialMul_apply]
    simp only [hsq, hhom, map_smul, smul_mul_smul_comm, smul_smul, smul_add, map_add]
    congr 1
    · congr 1
      field_simp
    · congr 1
      field_simp
  have hpath : Tendsto (fun ρ : ℝ => ((t, ρ ^ 2 * c) : ℝ × ℝ)) (𝓝 0) (𝓝 (t, 0)) := by
    have : Continuous fun ρ : ℝ => ((t, ρ ^ 2 * c) : ℝ × ℝ) := by fun_prop
    simpa using this.tendsto 0
  have h1 : Tendsto (fun ρ : ℝ => a (t, ρ ^ 2 * c)) (𝓝[≠] 0) (𝓝 (a (t, 0))) :=
    (ha.tendsto.comp hpath).mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun ρ : ℝ => ρ * b (t, ρ ^ 2 * c)) (𝓝[≠] 0) (𝓝 0) := by
    have := (tendsto_id (x := 𝓝 (0 : ℝ))).mul (hb.tendsto.comp hpath)
    simpa using this.mono_left nhdsWithin_le_nhds
  have h := (h1.smul_const (euclideanCliffordCoordinateEquiv n (Q ξ))).add
    (h2.smul_const (euclideanCliffordCoordinateEquiv n (ιₙ ξ * Q ξ)))
  rw [zero_smul, add_zero, ← map_smul] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ρ hρ
  exact (hform ρ hρ).symm

/-- **An axial monogenic function of degree `k` is determined by its generalized Taylor
coefficient** [DSS92, II.5.1, Theorem 5.1.3, p. 268], `n ≥ 1`: if `ρ^{−k} F₁(t, ρξ)` and
`ρ^{−k} F₂(t, ρξ)` have the same limit at every axis point, for one `ξ` with `Q(ξ) ≠ 0`, then
`F₁ = F₂`. -/
theorem eqOn_smoothAxialMul_of_tendsto (hn : 1 ≤ n) {k : ℕ}
    {Q : EuclideanPoint n → EuclideanCliffordAlgebra n} (hQ : SmoothMonogenic Q)
    (hE : ∀ x, smoothEuler Q x = (k : ℝ) • Q x) (hhom : ∀ (r : ℝ) x, Q (r • x) = r ^ k • Q x)
    {ξ : EuclideanPoint n} (hξ : Q ξ ≠ 0) {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hUc : IsPreconnected (axialDomain n U)) {a₁ b₁ a₂ b₂ : ℝ × ℝ → ℝ}
    (ha₁ : ContDiffOn ℝ ∞ a₁ U) (hb₁ : ContDiffOn ℝ ∞ b₁ U) (ha₂ : ContDiffOn ℝ ∞ a₂ U)
    (hb₂ : ContDiffOn ℝ ∞ b₂ U)
    (hF₁ : SmoothCKMonogenicOnNhd (smoothAxialMul n a₁ b₁ Q) (axialDomain n U))
    (hF₂ : SmoothCKMonogenicOnNhd (smoothAxialMul n a₂ b₂ Q) (axialDomain n U))
    {t₀ : ℝ} (ht₀ : (t₀, (0 : ℝ)) ∈ U) {L : ℝ → EuclideanCliffordCoordinates n}
    (h₁ : ∀ t, (t, (0 : ℝ)) ∈ U → Tendsto (fun ρ : ℝ => euclideanCliffordCoordinateEquiv n
      ((ρ ^ k)⁻¹ • smoothAxialMul n a₁ b₁ Q (t, ρ • ξ))) (𝓝[≠] 0) (𝓝 (L t)))
    (h₂ : ∀ t, (t, (0 : ℝ)) ∈ U → Tendsto (fun ρ : ℝ => euclideanCliffordCoordinateEquiv n
      ((ρ ^ k)⁻¹ • smoothAxialMul n a₂ b₂ Q (t, ρ • ξ))) (𝓝[≠] 0) (𝓝 (L t))) :
    EqOn (smoothAxialMul n a₁ b₁ Q) (smoothAxialMul n a₂ b₂ Q) (axialDomain n U) := by
  refine eqOn_smoothAxialMul_of_axis hn hQ hE hhom ⟨ξ, hξ⟩ hU hUc ha₁ hb₁ ha₂ hb₂ hF₁ hF₂ ht₀
    fun t ht => ?_
  have hc : ∀ {g : ℝ × ℝ → ℝ}, ContDiffOn ℝ ∞ g U → ContinuousAt g (t, 0) := fun hg =>
    hg.continuousOn.continuousAt (hU.mem_nhds ht)
  have e₁ := tendsto_nhds_unique (h₁ t ht) (tendsto_smoothAxialMul_div_pow hhom (hc ha₁) (hc hb₁) ξ)
  have e₂ := tendsto_nhds_unique (h₂ t ht) (tendsto_smoothAxialMul_div_pow hhom (hc ha₂) (hc hb₂) ξ)
  have h := e₁.symm.trans e₂
  rw [map_smul, map_smul] at h
  have hQξ : euclideanCliffordCoordinateEquiv n (Q ξ) ≠ 0 := by
    simpa using hξ
  exact smul_left_injective ℝ hQξ h

/-- **The axially exponential function is the only axial monogenic function of degree `k` with
leading coefficient `e^{x₀}`** [DSS92, III.2.4, pp. 326–327], `n ≥ 1`: for `Pₖ` homogeneous
monogenic of degree `k`, not zero, `(a + x b) Pₖ` monogenic on a connected `axialDomain n U`
meeting the axis with `a(x₀, 0) = e^{x₀}` is `e^{x₀}(α(|x|²) − 2x α'(|x|²)) Pₖ`. -/
theorem eqOn_axialExponential_of_axis (hn : 1 ≤ n) {k : ℕ} {P : CliffordPolynomial n}
    (hP : P ∈ homogeneousCliffordSubmodule n k) (hmono : PolynomialMonogenic P) (hP0 : P ≠ 0)
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hUc : IsPreconnected (axialDomain n U)) {a b : ℝ × ℝ → ℝ}
    (ha : ContDiffOn ℝ ∞ a U) (hb : ContDiffOn ℝ ∞ b U)
    (hF : SmoothCKMonogenicOnNhd (smoothAxialMul n a b (cliffordPolynomialRealize n P))
      (axialDomain n U))
    {t₀ : ℝ} (ht₀ : (t₀, (0 : ℝ)) ∈ U) (h0 : ∀ t, (t, (0 : ℝ)) ∈ U → a (t, 0) = Real.exp t) :
    EqOn (smoothAxialMul n a b (cliffordPolynomialRealize n P))
      (axialExponential n k (cliffordPolynomialRealize n P)) (axialDomain n U) := by
  set ν : ℝ := (n : ℝ) + 2 * k
  have hν : 1 ≤ ν := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    simp only [ν]
    linarith
  have hc := entireCoeffs_axialExpCoeff hν
  have hα := contDiff_entirePowerSeries hc
  have hα' := contDiff_entirePowerSeries hc.derivCoeffs
  have ha₂ : ContDiff ℝ ∞ fun q : ℝ × ℝ => Real.exp q.1 * entirePowerSeries (axialExpCoeff ν) q.2 :=
    (Real.contDiff_exp.comp contDiff_fst).mul (hα.comp contDiff_snd)
  have hb₂ : ContDiff ℝ ∞ fun q : ℝ × ℝ =>
      Real.exp q.1 * (-2 * entirePowerSeries (derivCoeffs (axialExpCoeff ν)) q.2) :=
    (Real.contDiff_exp.comp contDiff_fst).mul (contDiff_const.mul (hα'.comp contDiff_snd))
  obtain ⟨hsm, hD⟩ := smoothCKDirac_axialExponential (by omega) hP hmono
  have hF₂ : SmoothCKMonogenicOnNhd (axialExponential n k (cliffordPolynomialRealize n P))
      (axialDomain n U) := fun p _ => ⟨hsm.contDiffAt, congrFun hD p⟩
  have hQ0 : ∃ x, cliffordPolynomialRealize n P x ≠ 0 := by
    by_contra h
    push Not at h
    apply hP0
    apply cliffordPolynomialRealize_injective n
    rw [map_zero]
    funext x
    exact h x
  exact eqOn_smoothAxialMul_of_axis hn (polynomialMonogenic_realize_smoothMonogenic hmono)
    (smoothEuler_cliffordPolynomialRealize_of_mem_homogeneous hP)
    (cliffordPolynomialRealize_smul_of_mem_homogeneous hP) hQ0 hU hUc ha hb ha₂.contDiffOn
    hb₂.contDiffOn hF hF₂ ht₀ fun t ht => by
      rw [h0 t ht, entirePowerSeries_axialExpCoeff_zero, mul_one]

end CliffordAnalysis
