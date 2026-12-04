/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.CK.CKCauchyTransformMeasure
public import ClassicalAnalysis.Lp.YoungConvolution
public import ClassicalAnalysis.Lp.SingularKernelConvolution

/-!
# Bounds for the Newtonian potential

[BP82, Property 8]: for `ρ ∈ L_p(S; A)`, `S` compact, with `(m + 1)/k < p < m/(k − 1)`, or `k = m + 1`,
`|Φ_S(x)|₀ ≤ M ‖ρ‖_{L_p(S)}` for every `x` (`exists_norm_ckNewtonianPotential_le_eLpNorm`), in the
library's indexing `g_{k+1}` with `n + 1 < p(k + 1)` and `pk < n`, or `k = n`.  [BP82, Property 2 (ii)]:
if `k ≥ m + 1` and `p ≥ 1`, or `k < m + 1` and `(m + 1)/k < p`, the potential is continuous and
`|Φ_S(x)|₀ ≤ M ‖ρ‖_{L_p(S)}` on `S` (`exists_continuous_and_norm_ckNewtonianPotential_le`).
[BP82, 2.1 (ii), 2.2] for the derivatives: `|Dⁱg_{k+1}(z)| ≤ B |z|^{k−n−i}`
(`exists_norm_iteratedFDeriv_ckPolyFundamentalSolution_le`), `g_{k+1}` being homogeneous of degree
`k − n`, so `Dⁱg_{k+1}` is bounded on bounded sets for `k − i ≥ n` and `|Dⁱg_{k+1}|^q ∈ L¹_loc` for
`q(n − (k − i)) < n + 1`.  [BP82, Lemma 4.10]: for `x ≠ y` in a compact `S`,
`∫_S |u − x|^{−α} |u − y|^{−β} du` is at most `M |x − y|^{n+1−α−β}`, `M + C |log |x − y||` or `M`
as `α + β` exceeds, equals or is less than `n + 1`
(`exists_setIntegral_rpow_neg_mul_rpow_neg_le`): `a^{−α} b^{−β}` is split at
`max(a, b) ≥ |x − y|/2` into two radial profiles (`rpow_neg_mul_rpow_neg_le`), integrated in polar
coordinates (`setIntegral_profile_le`).  [BP82, Properties 6–7]: for `ρ` bounded by `B` (continuous
on `S`, or essentially bounded) and vanishing off `S`, `|Φ_S| ≤ M B` on `S` and
`|Φ_S(x) − Φ_S(y)| ≤ M₁ B |x − y| log(2R/|x − y|)` (`exists_norm_ckNewtonianPotential_le_and_sub_le`):
`|g_{k+1}(a) − g_{k+1}(b)| ≤ K |a − b| (T₁ + T₂ + T₃)` with products of powers of `|a|` and `|b|`
of total degree `−(n + 1)` (`exists_norm_ckPolyFundamentalSolution_sub_le`), by the mean value
inequality when `|a − b| ≤ min(|a|, |b|)/2` and the size of `g_{k+1}` otherwise, and Lemma 4.10 in
the case `α + β = n + 1`.  [BP82, Property 2 (i)]: for `ρ ∈ L_p`, `p ≥ 1`, with compact support,
`|Φ|^r ∈ L¹_loc` for `r ≥ p`, `r(n + 1 − (k + 1)p) < p(n + 1)`
(`locallyIntegrable_norm_ckNewtonianPotential_rpow`), by Young's inequality
(`ClassicalAnalysis/Lp/YoungConvolution.lean`) against `g_{k+1}` cut off to a ball, `g_{k+1} ∈ L_q^{loc}`
for `1/p + 1/q = 1 + 1/r`.  [BP82, Property 5]: for `ρ ∈ L_p`, `n + 1 < p`, vanishing off `S`,
`Φ` is Hölder continuous on `S` with exponent `1 − (n + 1)/p`, and for `g₁` on the whole space
(`exists_holder_ckNewtonianPotential`): the kernel difference is at most `K |x − y| (P_x + P_y)`,
`P_z(u) = |u − z|^{−n} max(|u − z|, |x − y|/2)^{−1}` (`exists_norm_ckPolyFundamentalSolution_sub_le_profile`),
and Hölder's inequality with `∫ P_z^q ≤ c |x − y|^{(n+1)(1−q)}` (`setIntegral_profile_rpow_le`).
[BP82, Property 2 (iii)]: for `ρ` essentially bounded with compact support, `n ≥ 1`, `Φ` is of class
`C^k` (`contDiff_ckNewtonianPotential_of_memLp_top`): `Φ` is the convolution of `g_{k+1}`, smooth off
`0` with `Dⁱg_{k+1} ∈ L¹_loc` for `i ≤ k`, against `ρ` (`ClassicalAnalysis/Lp/SingularKernelConvolution.lean`).

## The argument

Hölder's inequality with the conjugate exponent `q` (`norm_ckNewtonianPotential_le_holder`): `|g_{k+1}|^q`
is locally integrable since `q(n − k) < n + 1`, and `|g_{k+1}(z)| ≤ C` for `|z| ≥ 1` since `k ≤ n`, so
`∫_S |g_{k+1}(x − y)|^q dy ≤ ∫_{|z|<1} |g_{k+1}|^q + C^q |S|` for every `x`
(`exists_setIntegral_norm_ckPolyFundamentalSolution_rpow_le`). For `p = 1`, `k = n` and `g_{n+1}` is
bounded.  Continuity: for `k ≥ n` the kernel is bounded on `S − S` and continuous, and dominated
convergence applies (`continuous_ckNewtonianPotential_of_le`); for `k < n` the potentials of the
kernels cut off near `0` are continuous and converge uniformly, by Hölder and the smallness of
`∫_{|z|<ε} |g_{k+1}|^q` (`continuous_ckNewtonianPotential_of_lt`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv

/-- **Hölder's inequality against a density**: for `a ≥ 0` measurable with `a^q` integrable and
`ρ ∈ L_p`, `∫ a |ρ| ≤ (∫ a^q)^{1/q} ‖ρ‖_p`; and `a |ρ|` is integrable. -/
theorem integral_mul_norm_le_of_holder {p q : ℝ} (hpq : p.HolderConjugate q)
    {ρ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hρ : MemLp (fun y => 𝔈 n (ρ y)) (ENNReal.ofReal p)) {a : EuclideanPoint (n + 1) → ℝ}
    (ha0 : ∀ y, 0 ≤ a y) (ham : Measurable a) (haq : Integrable fun y => a y ^ q) :
    Integrable (fun y => a y * ‖𝔈 n (ρ y)‖) ∧
      ∫ y, a y * ‖𝔈 n (ρ y)‖ ≤ (∫ y, a y ^ q) ^ (1 / q) *
        (eLpNorm (fun y => 𝔈 n (ρ y)) (ENNReal.ofReal p) volume).toReal := by
  have hp0 : 0 < p := hpq.pos
  have hq0 : 0 < q := hpq.symm.pos
  set b : EuclideanPoint (n + 1) → ℝ := fun y => ‖𝔈 n (ρ y)‖
  have hb0 : ∀ y, 0 ≤ b y := fun y => norm_nonneg _
  have ha : MemLp a (ENNReal.ofReal q) := by
    rw [← integrable_norm_rpow_iff ham.aestronglyMeasurable (by simp [hq0]) (by simp),
      ENNReal.toReal_ofReal hq0.le]
    exact haq.congr (Eventually.of_forall fun y => by
      show a y ^ q = ‖a y‖ ^ q
      rw [Real.norm_of_nonneg (ha0 y)])
  have hb : MemLp b (ENNReal.ofReal p) := hρ.norm
  have hbpi : Integrable (fun y => b y ^ p) := by
    have := hb.integrable_norm_rpow (by simp [hp0]) (by simp)
    rw [ENNReal.toReal_ofReal hp0.le] at this
    exact this.congr (Eventually.of_forall fun y => by
      show ‖b y‖ ^ p = b y ^ p
      rw [Real.norm_of_nonneg (hb0 y)])
  have hab : Integrable (fun y => a y * b y) := by
    refine Integrable.mono' ((haq.div_const q).add (hbpi.div_const p))
      (ham.aestronglyMeasurable.mul hρ.aestronglyMeasurable.norm) (Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (ha0 y) (hb0 y))]
    exact Real.young_inequality_of_nonneg (ha0 y) (hb0 y) hpq.symm
  have hnorm : (∫ y, b y ^ p) ^ (1 / p) =
      (eLpNorm (fun y => 𝔈 n (ρ y)) (ENNReal.ofReal p) volume).toReal := by
    rw [hρ.eLpNorm_eq_integral_rpow_norm (by simp [hp0]) (by simp), ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal hp0.le, one_div]
  refine ⟨hab, ?_⟩
  rw [← hnorm]
  exact integral_mul_le_Lp_mul_Lq_of_nonneg hpq.symm (Eventually.of_forall ha0)
    (Eventually.of_forall hb0) ha hb

/-- **Hölder's inequality for the Newtonian potential**: for `p, q` conjugate and `ρ ∈ L_p`
vanishing off `S`, `|Φ(x)| ≤ ‖M‖ (∫_S |g_{k+1}(x − y)|^q dy)^{1/q} ‖ρ‖_p`. -/
theorem norm_ckNewtonianPotential_le_holder (k : ℕ) {p q : ℝ} (hpq : p.HolderConjugate q)
    {ρ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hρ : MemLp (fun y => 𝔈 n (ρ y)) (ENNReal.ofReal p)) {S : Set (EuclideanPoint (n + 1))}
    (hSm : MeasurableSet S) (hρS : ∀ y ∉ S, ρ y = 0) (x : EuclideanPoint (n + 1))
    (hg : IntegrableOn (fun y => ‖𝔈 n (ckPolyFundamentalSolution n k (x - y))‖ ^ q) S) :
    ‖𝔈 n (ckNewtonianPotential k ρ x)‖ ≤ ‖cliffordMulCoord n‖ *
      ((∫ y in S, ‖𝔈 n (ckPolyFundamentalSolution n k (x - y))‖ ^ q) ^ (1 / q) *
        (eLpNorm (fun y => 𝔈 n (ρ y)) (ENNReal.ofReal p) volume).toReal) := by
  have hp0 : 0 < p := hpq.pos
  have hq0 : 0 < q := hpq.symm.pos
  set a : EuclideanPoint (n + 1) → ℝ :=
    S.indicator fun y => ‖𝔈 n (ckPolyFundamentalSolution n k (x - y))‖
  set b : EuclideanPoint (n + 1) → ℝ := fun y => ‖𝔈 n (ρ y)‖
  have ha0 : ∀ y, 0 ≤ a y := fun y => by
    by_cases hy : y ∈ S
    · simp [a, hy]
    · simp [a, hy]
  have hb0 : ∀ y, 0 ≤ b y := fun y => norm_nonneg _
  have hgm : Measurable fun y => ‖𝔈 n (ckPolyFundamentalSolution n k (x - y))‖ :=
    ((measurable_ckPolyFundamentalSolution k).comp (measurable_const.sub measurable_id)).norm
  have haq : ∀ y, a y ^ q = S.indicator (fun y =>
      ‖𝔈 n (ckPolyFundamentalSolution n k (x - y))‖ ^ q) y := fun y => by
    by_cases hy : y ∈ S
    · simp [a, hy]
    · simp [a, hy, Real.zero_rpow hq0.ne']
  have ham : Measurable a := hgm.indicator hSm
  have haqi : Integrable (fun y => a y ^ q) := by
    rw [show (fun y => a y ^ q) = S.indicator (fun y =>
      ‖𝔈 n (ckPolyFundamentalSolution n k (x - y))‖ ^ q) from funext haq]
    exact (integrable_indicator_iff hSm).2 hg
  have ha : MemLp a (ENNReal.ofReal q) := by
    rw [← integrable_norm_rpow_iff ham.aestronglyMeasurable (by simp [hq0]) (by simp),
      ENNReal.toReal_ofReal hq0.le]
    exact haqi.congr (Eventually.of_forall fun y => by
      show a y ^ q = ‖a y‖ ^ q
      rw [Real.norm_of_nonneg (ha0 y)])
  have hb : MemLp b (ENNReal.ofReal p) := hρ.norm
  have hbpi : Integrable (fun y => b y ^ p) := by
    have := hb.integrable_norm_rpow (by simp [hp0]) (by simp)
    rw [ENNReal.toReal_ofReal hp0.le] at this
    exact this.congr (Eventually.of_forall fun y => by
      show ‖b y‖ ^ p = b y ^ p
      rw [Real.norm_of_nonneg (hb0 y)])
  have hab : Integrable (fun y => a y * b y) := by
    refine Integrable.mono' ((haqi.div_const q).add (hbpi.div_const p))
      (ham.aestronglyMeasurable.mul hρ.aestronglyMeasurable.norm) (Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (ha0 y) (hb0 y))]
    exact Real.young_inequality_of_nonneg (ha0 y) (hb0 y) hpq.symm
  set M := cliffordMulCoord n
  have hpt : ∀ y, ‖𝔈 n (ckPolyFundamentalSolution n k (x - y) * ρ y)‖ ≤ ‖M‖ * (a y * b y) := by
    intro y
    by_cases hy : y ∈ S
    · rw [← cliffordMulCoord_apply]
      calc ‖M (𝔈 n (ckPolyFundamentalSolution n k (x - y))) (𝔈 n (ρ y))‖
          ≤ ‖M‖ * ‖𝔈 n (ckPolyFundamentalSolution n k (x - y))‖ * ‖𝔈 n (ρ y)‖ := M.le_opNorm₂ _ _
        _ = ‖M‖ * (a y * b y) := by simp [a, b, hy, mul_assoc]
    · simp [hρS y hy, a, b, hy]
  have hnorm : (∫ y, b y ^ p) ^ (1 / p) =
      (eLpNorm (fun y => 𝔈 n (ρ y)) (ENNReal.ofReal p) volume).toReal := by
    rw [hρ.eLpNorm_eq_integral_rpow_norm (by simp [hp0]) (by simp), ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal hp0.le, one_div]
  rw [coords_ckNewtonianPotential]
  calc ‖∫ y, 𝔈 n (ckPolyFundamentalSolution n k (x - y) * ρ y)‖
      ≤ ∫ y, ‖M‖ * (a y * b y) := norm_integral_le_of_norm_le (hab.const_mul _)
        (Eventually.of_forall hpt)
    _ = ‖M‖ * ∫ y, a y * b y := integral_const_mul _ _
    _ ≤ ‖M‖ * ((∫ y, a y ^ q) ^ (1 / q) * (∫ y, b y ^ p) ^ (1 / p)) := by
        gcongr
        exact integral_mul_le_Lp_mul_Lq_of_nonneg hpq.symm (Eventually.of_forall ha0)
          (Eventually.of_forall hb0) ha hb
    _ = _ := by
        rw [hnorm, show (fun y => a y ^ q) = S.indicator (fun y =>
          ‖𝔈 n (ckPolyFundamentalSolution n k (x - y))‖ ^ q) from funext haq,
          integral_indicator hSm]

/-- **The translates of `|g_{k+1}|^q` are uniformly integrable on a compact set**, `k ≤ n`,
`q(n − k) < n + 1`: `∫_S |g_{k+1}(x − y)|^q dy ≤ ∫_{|z|≤1} |g_{k+1}|^q + C^q |S|` for every `x`. -/
theorem exists_setIntegral_norm_ckPolyFundamentalSolution_rpow_le {k : ℕ} (hk : k ≤ n) {q : ℝ}
    (hq : 0 ≤ q) (hqk : q * (n - k) < n + 1) {S : Set (EuclideanPoint (n + 1))} (hS : IsCompact S) :
    ∃ B : ℝ, ∀ x : EuclideanPoint (n + 1),
      IntegrableOn (fun y => ‖𝔈 n (ckPolyFundamentalSolution n k (x - y))‖ ^ q) S ∧
        ∫ y in S, ‖𝔈 n (ckPolyFundamentalSolution n k (x - y))‖ ^ q ≤ B := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_ckPolyFundamentalSolution_le (n := n) k
  have hli := locallyIntegrable_norm_ckPolyFundamentalSolution_rpow k hq hqk
  set G : EuclideanPoint (n + 1) → ℝ := fun z => ‖𝔈 n (ckPolyFundamentalSolution n k z)‖ ^ q
  set h0 : EuclideanPoint (n + 1) → ℝ := (closedBall (0 : EuclideanPoint (n + 1)) 1).indicator G
  have hh0 : Integrable h0 :=
    (integrable_indicator_iff measurableSet_closedBall).2
      (hli.integrableOn_isCompact (isCompact_closedBall 0 1))
  have hG0 : ∀ z, 0 ≤ G z := fun z => Real.rpow_nonneg (norm_nonneg _) q
  have hpt : ∀ z, G z ≤ h0 z + C ^ q := fun z => by
    by_cases hz : z ∈ closedBall (0 : EuclideanPoint (n + 1)) 1
    · rw [show h0 z = G z from indicator_of_mem hz G]
      exact le_add_of_nonneg_right (Real.rpow_nonneg hC0 q)
    · rw [show h0 z = 0 from indicator_of_notMem hz G, zero_add]
      have h1 : 1 ≤ euclideanNorm z := by
        rw [mem_closedBall, dist_zero_right, not_le] at hz
        exact hz.le.trans (norm_le_euclideanNorm z)
      have h2 : euclideanNorm z ^ ((k : ℝ) - n) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos h1 (by
          have : (k : ℝ) ≤ n := by exact_mod_cast hk
          linarith)
      exact Real.rpow_le_rpow (norm_nonneg _) ((hC z).trans (mul_le_of_le_one_right hC0 h2)) hq
  have hh00 : ∀ z, 0 ≤ h0 z := fun z => by
    by_cases hz : z ∈ closedBall (0 : EuclideanPoint (n + 1)) 1
    · rw [show h0 z = G z from indicator_of_mem hz G]; exact hG0 z
    · rw [show h0 z = 0 from indicator_of_notMem hz G]
  have hGm : Measurable G :=
    (measurable_ckPolyFundamentalSolution k).norm.pow_const q
  have hSm : MeasurableSet S := hS.isClosed.measurableSet
  have hSf : volume S < ⊤ := hS.measure_lt_top
  refine ⟨(∫ z, h0 z) + C ^ q * volume.real S, fun x => ?_⟩
  have hbd : IntegrableOn (fun y => h0 (x - y) + C ^ q) S :=
    ((hh0.comp_sub_left x).integrableOn).add (integrableOn_const (C := C ^ q) hSf.ne)
  have hint : IntegrableOn (fun y => G (x - y)) S :=
    Integrable.mono' hbd ((hGm.comp (measurable_const.sub measurable_id)).aestronglyMeasurable)
      (Eventually.of_forall fun y => by
        show ‖G (x - y)‖ ≤ h0 (x - y) + C ^ q
        rw [Real.norm_of_nonneg (hG0 _)]; exact hpt (x - y))
  refine ⟨hint, ?_⟩
  calc ∫ y in S, G (x - y) ≤ ∫ y in S, (h0 (x - y) + C ^ q) :=
        setIntegral_mono_on hint hbd hSm fun y _ => hpt (x - y)
    _ = (∫ y in S, h0 (x - y)) + C ^ q * volume.real S := by
        rw [integral_add (hh0.comp_sub_left x).integrableOn (integrableOn_const (C := C ^ q) hSf.ne),
          setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ (∫ y, h0 (x - y)) + C ^ q * volume.real S := by
        exact add_le_add (setIntegral_le_integral (hh0.comp_sub_left x)
          (Eventually.of_forall fun y => hh00 _)) le_rfl
    _ = (∫ z, h0 z) + C ^ q * volume.real S := by rw [integral_sub_left_eq_self]

/-- **[BP82, Property 8]**: for `ρ ∈ L_p(S; A)`, `S` compact, with `n + 1 < p(k + 1)` and `pk < n`,
or `k = n`, `|Φ(x)| ≤ M ‖ρ‖_{L_p(S)}` for every `x`. -/
theorem exists_norm_ckNewtonianPotential_le_eLpNorm (k : ℕ) {p : ℝ} (hp : 1 ≤ p)
    (hkp : (n + 1 < p * (k + 1) ∧ p * k < n) ∨ k = n) {S : Set (EuclideanPoint (n + 1))}
    (hS : IsCompact S) :
    ∃ M : ℝ, ∀ ρ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n,
      MemLp (fun y => 𝔈 n (ρ y)) (ENNReal.ofReal p) → (∀ y ∉ S, ρ y = 0) → ∀ x,
        ‖𝔈 n (ckNewtonianPotential k ρ x)‖ ≤
          M * (eLpNorm (fun y => 𝔈 n (ρ y)) (ENNReal.ofReal p) volume).toReal := by
  have hSm : MeasurableSet S := hS.isClosed.measurableSet
  have hk : k ≤ n := by
    rcases hkp with ⟨_, h2⟩ | h
    · have : (k : ℝ) ≤ p * k := le_mul_of_one_le_left (Nat.cast_nonneg k) hp
      exact_mod_cast (this.trans h2.le)
    · exact h.le
  set M := cliffordMulCoord n
  rcases eq_or_lt_of_le hp with hp1 | hp1
  · -- `p = 1`: then `k = n` and `g_{n+1}` is bounded
    subst hp1
    have hkn : k = n := by
      rcases hkp with ⟨h1, h2⟩ | h
      · exfalso
        have : (n : ℝ) + 1 < k + 1 := by linarith
        have : (k : ℝ) < n := by linarith
        linarith
      · exact h
    obtain ⟨C, hC0, hC⟩ := exists_norm_ckPolyFundamentalSolution_le (n := n) k
    refine ⟨‖M‖ * C, fun ρ hρ hρS x => ?_⟩
    have hρ1 : Integrable fun y => 𝔈 n (ρ y) := by
      rw [← memLp_one_iff_integrable]; simpa using hρ
    have hg : ∀ z, ‖𝔈 n (ckPolyFundamentalSolution n k z)‖ ≤ C := fun z => by
      have := hC z
      rwa [show ((k : ℝ) - n) = 0 by rw [hkn, sub_self], Real.rpow_zero, mul_one] at this
    have hnorm : (eLpNorm (fun y => 𝔈 n (ρ y)) (ENNReal.ofReal 1) volume).toReal =
        ∫ y, ‖𝔈 n (ρ y)‖ := by
      rw [hρ.eLpNorm_eq_integral_rpow_norm (by simp) (by simp), ENNReal.toReal_ofReal
        (Real.rpow_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _) _)]
      simp
    rw [hnorm, coords_ckNewtonianPotential, ← integral_const_mul]
    refine norm_integral_le_of_norm_le (hρ1.norm.const_mul _) (Eventually.of_forall fun y => ?_)
    rw [← cliffordMulCoord_apply]
    calc ‖M (𝔈 n (ckPolyFundamentalSolution n k (x - y))) (𝔈 n (ρ y))‖
        ≤ ‖M‖ * ‖𝔈 n (ckPolyFundamentalSolution n k (x - y))‖ * ‖𝔈 n (ρ y)‖ := M.le_opNorm₂ _ _
      _ ≤ ‖M‖ * C * ‖𝔈 n (ρ y)‖ := by gcongr; exact hg _
  · -- `p > 1`: Hölder with the conjugate exponent
    set q := Real.conjExponent p
    have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp1
    have hq0 : 0 < q := hpq.symm.pos
    have hqk : q * (n - k) < n + 1 := by
      rcases hkp with ⟨h1, _⟩ | h
      · have hq : q = p / (p - 1) := rfl
        rw [hq, div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
        nlinarith
      · rw [h, sub_self, mul_zero]; positivity
    obtain ⟨B, hB⟩ := exists_setIntegral_norm_ckPolyFundamentalSolution_rpow_le hk hq0.le hqk hS
    refine ⟨‖M‖ * B ^ (1 / q), fun ρ hρ hρS x => ?_⟩
    obtain ⟨hint, hle⟩ := hB x
    refine (norm_ckNewtonianPotential_le_holder k hpq hρ hSm hρS x hint).trans ?_
    rw [mul_assoc]
    gcongr

/-- `ρ ∈ L_p`, `p ≥ 1`, vanishing off a compact set is integrable. -/
theorem integrable_of_memLp_of_compact {p : ℝ} (hp : 1 ≤ p)
    {ρ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hρ : MemLp (fun y => 𝔈 n (ρ y)) (ENNReal.ofReal p)) {S : Set (EuclideanPoint (n + 1))}
    (hS : IsCompact S) (hρS : ∀ y ∉ S, ρ y = 0) : Integrable fun y => 𝔈 n (ρ y) := by
  have hSm : MeasurableSet S := hS.isClosed.measurableSet
  have : Fact (volume S < ⊤) := ⟨hS.measure_lt_top⟩
  have hS' : IntegrableOn (fun y => 𝔈 n (ρ y)) S :=
    (hρ.restrict S).integrable (by simpa using hp)
  have heq : (fun y => 𝔈 n (ρ y)) = S.indicator fun y => 𝔈 n (ρ y) := by
    funext y
    by_cases hy : y ∈ S
    · rw [indicator_of_mem hy]
    · rw [indicator_of_notMem hy, hρS y hy, map_zero]
  rw [heq]
  exact (integrable_indicator_iff hSm).2 hS'

/-- **The Newtonian potential is continuous**, `k < n`, `ρ ∈ L_p` vanishing off a compact set with
`q(n − k) < n + 1`, `q` conjugate to `p`: the potentials of the kernels `φ_δ g_{k+1}`, `φ_δ` a
continuous cutoff vanishing near `0`, are continuous, and they converge uniformly by Hölder's
inequality, `∫_{|z|<2δ} |g_{k+1}|^q → 0`. -/
theorem continuous_ckNewtonianPotential_of_lt {k : ℕ} (hk : k < n) {p q : ℝ}
    (hpq : p.HolderConjugate q) (hqk : q * (n - k) < n + 1)
    {ρ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hρ : MemLp (fun y => 𝔈 n (ρ y)) (ENNReal.ofReal p)) {S : Set (EuclideanPoint (n + 1))}
    (hS : IsCompact S) (hρS : ∀ y ∉ S, ρ y = 0) :
    Continuous fun x => 𝔈 n (ckNewtonianPotential k ρ x) := by
  have hp1 : 1 ≤ p := hpq.lt.le
  have hq0 : 0 < q := hpq.symm.pos
  have hρi := integrable_of_memLp_of_compact hp1 hρ hS hρS
  have hSm : MeasurableSet S := hS.isClosed.measurableSet
  set M := cliffordMulCoord n
  set g' : EuclideanPoint (n + 1) → EuclideanCliffordCoordinates n :=
    fun z => 𝔈 n (ckPolyFundamentalSolution n k z)
  have hg'm : Measurable g' := measurable_ckPolyFundamentalSolution k
  have hg'c : ∀ z, z ≠ 0 → ContinuousAt g' z := fun z hz =>
    (contDiffOn_ckPolyFundamentalSolution k).continuousOn.continuousAt (isOpen_ne.mem_nhds hz)
  obtain ⟨C, hC0, hC⟩ := exists_norm_ckPolyFundamentalSolution_le (n := n) k
  have hkn : (k : ℝ) - n ≤ 0 := sub_nonpos.2 (by exact_mod_cast hk.le)
  -- the cutoff
  set φ : ℝ → EuclideanPoint (n + 1) → ℝ := fun δ z => min 1 (max 0 (euclideanNorm z / δ - 1))
  have hφc : ∀ δ, Continuous (φ δ) := fun δ =>
    continuous_const.min (continuous_const.max ((continuous_euclideanNorm.div_const δ).sub
      continuous_const))
  have hφ0 : ∀ δ, 0 < δ → ∀ z, euclideanNorm z ≤ δ → φ δ z = 0 := fun δ hδ z hz => by
    have : euclideanNorm z / δ - 1 ≤ 0 := by rw [sub_nonpos, div_le_one hδ]; exact hz
    simp [φ, max_eq_left this]
  have hφ1 : ∀ δ, 0 < δ → ∀ z, 2 * δ ≤ euclideanNorm z → φ δ z = 1 := fun δ hδ z hz => by
    have : 1 ≤ euclideanNorm z / δ - 1 := by rw [le_sub_iff_add_le, le_div_iff₀ hδ]; linarith
    simp [φ, max_eq_right (by linarith : (0 : ℝ) ≤ euclideanNorm z / δ - 1), min_eq_left this]
  have hφI : ∀ δ z, 0 ≤ φ δ z ∧ φ δ z ≤ 1 := fun δ z =>
    ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
  -- the cut-off kernels
  set G : ℝ → EuclideanPoint (n + 1) → EuclideanCliffordCoordinates n := fun δ z => φ δ z • g' z
  have hGc : ∀ δ, 0 < δ → Continuous (G δ) := fun δ hδ => continuous_iff_continuousAt.2 fun z => by
    by_cases hz : euclideanNorm z < δ
    · have hev : G δ =ᶠ[𝓝 z] fun _ => 0 := by
        filter_upwards [(isOpen_lt continuous_euclideanNorm continuous_const).mem_nhds hz] with w hw
        simp only [G, hφ0 δ hδ w (le_of_lt hw), zero_smul]
      exact (continuousAt_const.congr hev.symm)
    · have hz0 : z ≠ 0 := fun h => hz (by rw [h]; simpa [euclideanNorm, euclideanNormSq] using hδ)
      exact ((hφc δ).continuousAt).smul (hg'c z hz0)
  have hGb : ∀ δ, 0 < δ → ∀ z, ‖G δ z‖ ≤ C * δ ^ ((k : ℝ) - n) := fun δ hδ z => by
    by_cases hz : euclideanNorm z ≤ δ
    · simp [G, hφ0 δ hδ z hz]; positivity
    · push Not at hz
      calc ‖G δ z‖ = φ δ z * ‖g' z‖ := by
            rw [norm_smul, Real.norm_of_nonneg (hφI δ z).1]
        _ ≤ 1 * (C * euclideanNorm z ^ ((k : ℝ) - n)) :=
            mul_le_mul (hφI δ z).2 (hC z) (norm_nonneg _) zero_le_one
        _ ≤ C * δ ^ ((k : ℝ) - n) := by
            rw [one_mul]; exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hδ hz.le hkn) hC0
  -- the potentials of the cut-off kernels are continuous
  set Φd : ℝ → EuclideanPoint (n + 1) → EuclideanCliffordCoordinates n :=
    fun δ x => ∫ y, M (G δ (x - y)) (𝔈 n (ρ y))
  have hΦdc : ∀ δ, 0 < δ → Continuous (Φd δ) := fun δ hδ => by
    refine continuous_of_dominated (bound := fun y => ‖M‖ * (C * δ ^ ((k : ℝ) - n)) * ‖𝔈 n (ρ y)‖)
      (fun x => ?_) (fun x => Eventually.of_forall fun y => ?_) (hρi.norm.const_mul _)
      (Eventually.of_forall fun y => ?_)
    · exact M.continuous₂.comp_aestronglyMeasurable₂
        ((hGc δ hδ).comp (continuous_const.sub continuous_id)).aestronglyMeasurable hρi.1
    · exact (M.le_opNorm₂ _ _).trans (by gcongr; exact hGb δ hδ _)
    · exact M.continuous₂.comp₂ ((hGc δ hδ).comp (continuous_id.sub continuous_const))
        continuous_const
  -- the difference is small
  set E : ℝ → Set (EuclideanPoint (n + 1)) := fun r => {z | euclideanNorm z < r}
  have hEm : ∀ r, MeasurableSet (E r) := fun r =>
    (isOpen_lt continuous_euclideanNorm continuous_const).measurableSet
  have hli := locallyIntegrable_norm_ckPolyFundamentalSolution_rpow k hq0.le hqk
  have hEint : ∀ r, IntegrableOn (fun z => ‖g' z‖ ^ q) (E r) := fun r =>
    (hli.integrableOn_isCompact (isCompact_closedBall (0 : EuclideanPoint (n + 1)) r)).mono_set
      fun z hz => by
        rw [mem_closedBall, dist_zero_right]
        exact (norm_le_euclideanNorm z).trans (le_of_lt hz)
  obtain ⟨B, hBS⟩ := exists_setIntegral_norm_ckPolyFundamentalSolution_rpow_le hk.le hq0.le hqk hS
  have hdiff : ∀ δ, 0 < δ → ∀ x, ‖𝔈 n (ckNewtonianPotential k ρ x) - Φd δ x‖ ≤
      ‖M‖ * ((∫ z in E (2 * δ), ‖g' z‖ ^ q) ^ (1 / q) *
        (eLpNorm (fun y => 𝔈 n (ρ y)) (ENNReal.ofReal p) volume).toReal) := by
    intro δ hδ x
    -- the integrand of the potential is integrable
    set a : EuclideanPoint (n + 1) → ℝ := S.indicator fun y => ‖g' (x - y)‖
    have ha0 : ∀ y, 0 ≤ a y := fun y => by
      by_cases hy : y ∈ S
      · simp only [a, indicator_of_mem hy]; exact norm_nonneg _
      · simp only [a, indicator_of_notMem hy, le_refl]
    have ham : Measurable a := ((hg'm.comp (measurable_const.sub measurable_id)).norm).indicator hSm
    have haq : Integrable fun y => a y ^ q := by
      have : (fun y => a y ^ q) = S.indicator fun y => ‖g' (x - y)‖ ^ q := by
        funext y
        by_cases hy : y ∈ S
        · simp [a, hy]
        · simp [a, hy, Real.zero_rpow hq0.ne']
      rw [this]; exact (integrable_indicator_iff hSm).2 (hBS x).1
    obtain ⟨hab, -⟩ := integral_mul_norm_le_of_holder hpq hρ ha0 ham haq
    have hI1 : Integrable fun y => M (g' (x - y)) (𝔈 n (ρ y)) := by
      refine (hab.const_mul ‖M‖).mono' (M.continuous₂.comp_aestronglyMeasurable₂
        (hg'm.comp (measurable_const.sub measurable_id)).aestronglyMeasurable hρi.1)
        (Eventually.of_forall fun y => ?_)
      by_cases hy : y ∈ S
      · calc ‖M (g' (x - y)) (𝔈 n (ρ y))‖ ≤ ‖M‖ * ‖g' (x - y)‖ * ‖𝔈 n (ρ y)‖ := M.le_opNorm₂ _ _
          _ = ‖M‖ * (a y * ‖𝔈 n (ρ y)‖) := by simp only [a, indicator_of_mem hy]; ring
      · simp [hρS y hy, a, hy]
    have hI2 : Integrable fun y => M (G δ (x - y)) (𝔈 n (ρ y)) :=
      (hρi.norm.const_mul (‖M‖ * (C * δ ^ ((k : ℝ) - n)))).mono'
        (M.continuous₂.comp_aestronglyMeasurable₂
          ((hGc δ hδ).comp (continuous_const.sub continuous_id)).aestronglyMeasurable hρi.1)
        (Eventually.of_forall fun y => (M.le_opNorm₂ _ _).trans (by gcongr; exact hGb δ hδ _))
    -- the difference kernel
    set a₂ : EuclideanPoint (n + 1) → ℝ := fun y => (1 - φ δ (x - y)) * ‖g' (x - y)‖
    have ha₂0 : ∀ y, 0 ≤ a₂ y := fun y => mul_nonneg (by linarith [(hφI δ (x - y)).2]) (norm_nonneg _)
    have ha₂m : Measurable a₂ :=
      (measurable_const.sub ((hφc δ).measurable.comp (measurable_const.sub measurable_id))).mul
        (hg'm.comp (measurable_const.sub measurable_id)).norm
    have ha₂le : ∀ y, a₂ y ^ q ≤ (E (2 * δ)).indicator (fun z => ‖g' z‖ ^ q) (x - y) := fun y => by
      by_cases hy : x - y ∈ E (2 * δ)
      · rw [indicator_of_mem hy, Real.mul_rpow (by linarith [(hφI δ (x - y)).2]) (norm_nonneg _)]
        exact mul_le_of_le_one_left (Real.rpow_nonneg (norm_nonneg _) _)
          (Real.rpow_le_one (by linarith [(hφI δ (x - y)).2]) (by linarith [(hφI δ (x - y)).1])
            hq0.le)
      · have h1 : φ δ (x - y) = 1 := hφ1 δ hδ _ (by simpa [E] using hy)
        rw [indicator_of_notMem hy]
        simp [a₂, h1, Real.zero_rpow hq0.ne']
    have hEi : Integrable fun y => (E (2 * δ)).indicator (fun z => ‖g' z‖ ^ q) (x - y) :=
      ((integrable_indicator_iff (hEm _)).2 (hEint (2 * δ))).comp_sub_left x
    have ha₂q : Integrable fun y => a₂ y ^ q :=
      hEi.mono' (ha₂m.pow_const q).aestronglyMeasurable (Eventually.of_forall fun y => by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (ha₂0 y) _)]; exact ha₂le y)
    obtain ⟨hab₂, hle₂⟩ := integral_mul_norm_le_of_holder hpq hρ ha₂0 ha₂m ha₂q
    have hint₂ : ∫ y, a₂ y ^ q ≤ ∫ z in E (2 * δ), ‖g' z‖ ^ q := by
      calc ∫ y, a₂ y ^ q ≤ ∫ y, (E (2 * δ)).indicator (fun z => ‖g' z‖ ^ q) (x - y) :=
            integral_mono ha₂q hEi ha₂le
        _ = ∫ z, (E (2 * δ)).indicator (fun z => ‖g' z‖ ^ q) z := integral_sub_left_eq_self _ _ x
        _ = ∫ z in E (2 * δ), ‖g' z‖ ^ q := integral_indicator (hEm _)
    have hΦ : 𝔈 n (ckNewtonianPotential k ρ x) = ∫ y, M (g' (x - y)) (𝔈 n (ρ y)) := by
      rw [coords_ckNewtonianPotential]
      exact integral_congr_ae (Eventually.of_forall fun y => (cliffordMulCoord_apply _ _).symm)
    rw [hΦ, ← integral_sub hI1 hI2]
    calc ‖∫ y, (M (g' (x - y)) (𝔈 n (ρ y)) - M (G δ (x - y)) (𝔈 n (ρ y)))‖
        ≤ ∫ y, ‖M‖ * (a₂ y * ‖𝔈 n (ρ y)‖) := by
          refine norm_integral_le_of_norm_le (hab₂.const_mul _) (Eventually.of_forall fun y => ?_)
          rw [← sub_apply, ← map_sub]
          have : g' (x - y) - G δ (x - y) = (1 - φ δ (x - y)) • g' (x - y) := by
            simp only [G, sub_smul, one_smul]
          rw [this]
          calc ‖M ((1 - φ δ (x - y)) • g' (x - y)) (𝔈 n (ρ y))‖
              ≤ ‖M‖ * ‖(1 - φ δ (x - y)) • g' (x - y)‖ * ‖𝔈 n (ρ y)‖ := M.le_opNorm₂ _ _
            _ = ‖M‖ * (a₂ y * ‖𝔈 n (ρ y)‖) := by
                rw [norm_smul, Real.norm_of_nonneg (by linarith [(hφI δ (x - y)).2])]; ring
      _ = ‖M‖ * ∫ y, a₂ y * ‖𝔈 n (ρ y)‖ := integral_const_mul _ _
      _ ≤ ‖M‖ * ((∫ y, a₂ y ^ q) ^ (1 / q) *
            (eLpNorm (fun y => 𝔈 n (ρ y)) (ENNReal.ofReal p) volume).toReal) := by gcongr
      _ ≤ _ := by
          gcongr
          exact integral_nonneg fun y => Real.rpow_nonneg (ha₂0 y) _
  -- uniform convergence along `δⱼ = 1/(j + 1)`
  set δj : ℕ → ℝ := fun j => 1 / ((j : ℝ) + 1)
  have hδj : ∀ j, 0 < δj j := fun j => by positivity
  have hI : Tendsto (fun j => ∫ z in E (2 * δj j), ‖g' z‖ ^ q) atTop (𝓝 0) := by
    have hanti : Antitone fun j => E (2 * δj j) := fun i j hij z hz => by
      have h1 : δj j ≤ δj i := one_div_le_one_div_of_le (by positivity) (by
        have := (Nat.cast_le (α := ℝ)).2 hij; linarith)
      show euclideanNorm z < 2 * δj i
      exact lt_of_lt_of_le hz (by linarith)
    have h := tendsto_setIntegral_of_antitone (μ := volume) (fun j => hEm _) hanti ⟨0, hEint _⟩
    have hinter : (⋂ j, E (2 * δj j)) = {0} := by
      ext z
      simp only [mem_iInter, mem_singleton_iff, E, mem_ofPred_eq]
      constructor
      · intro hz
        have h0 : euclideanNorm z = 0 := by
          refine le_antisymm (le_of_forall_pos_lt_add fun ε hε => ?_) (Real.sqrt_nonneg _)
          obtain ⟨j, hj⟩ := exists_nat_one_div_lt (show 0 < ε / 2 by positivity)
          have := hz j
          simp only [δj] at this
          linarith
        have : euclideanNormSq z = 0 := by
          have := sq_euclideanNorm z; rw [h0] at this; linarith
        funext i
        have h' := Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (z i)) |>.1 this i
          (Finset.mem_univ i)
        exact pow_eq_zero_iff (two_ne_zero) |>.1 h'
      · rintro rfl j
        simpa [euclideanNorm, euclideanNormSq] using mul_pos two_pos (hδj j)
    rwa [hinter, setIntegral_measure_zero _ (measure_singleton _)] at h
  have hB : Tendsto (fun j => ‖M‖ * ((∫ z in E (2 * δj j), ‖g' z‖ ^ q) ^ (1 / q) *
      (eLpNorm (fun y => 𝔈 n (ρ y)) (ENNReal.ofReal p) volume).toReal)) atTop (𝓝 0) := by
    have h1 := (hI.rpow_const (Or.inr (one_div_nonneg.2 hq0.le)))
    rw [Real.zero_rpow (one_div_pos.2 hq0).ne'] at h1
    simpa using (h1.mul_const _).const_mul ‖M‖
  have hU : TendstoUniformly (fun j => Φd (δj j)) (fun x => 𝔈 n (ckNewtonianPotential k ρ x))
      atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    filter_upwards [hB.eventually (gt_mem_nhds hε)] with j hj x
    rw [dist_eq_norm]
    exact (hdiff _ (hδj j) x).trans_lt hj
  exact hU.continuous (Eventually.of_forall fun j => hΦdc _ (hδj j)).frequently

/-- A bound for `|x − y|` over `x ∈ K`, `y ∈ S`, both compact. -/
theorem exists_euclideanNorm_sub_le {K S : Set (EuclideanPoint (n + 1))} (hK : IsCompact K)
    (hS : IsCompact S) : ∃ R : ℝ, ∀ x ∈ K, ∀ y ∈ S, euclideanNorm (x - y) ≤ R := by
  obtain ⟨R₁, hR₁⟩ := hK.exists_bound_of_continuousOn continuous_euclideanNorm.continuousOn
  obtain ⟨R₂, hR₂⟩ := hS.exists_bound_of_continuousOn continuous_euclideanNorm.continuousOn
  refine ⟨R₁ + R₂, fun x hx y hy => ?_⟩
  have h1 := (le_abs_self _).trans (hR₁ x hx)
  have h2 := (le_abs_self _).trans (hR₂ y hy)
  calc euclideanNorm (x - y) = euclideanNorm (x + -y) := by rw [sub_eq_add_neg]
    _ ≤ euclideanNorm x + euclideanNorm (-y) := euclideanNorm_add_le _ _
    _ ≤ R₁ + R₂ := by
      have : euclideanNorm (-y) = euclideanNorm y := by simp [euclideanNorm, euclideanNormSq]
      linarith

/-- **The Newtonian potential is continuous**, `k ≥ n`, `ρ ∈ L_p`, `p ≥ 1`, vanishing off a compact
set: `g_{k+1}` is bounded on bounded sets and continuous off `0`, so dominated convergence applies. -/
theorem continuous_ckNewtonianPotential_of_le {k : ℕ} (hk : n ≤ k) {p : ℝ} (hp : 1 ≤ p)
    {ρ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hρ : MemLp (fun y => 𝔈 n (ρ y)) (ENNReal.ofReal p)) {S : Set (EuclideanPoint (n + 1))}
    (hS : IsCompact S) (hρS : ∀ y ∉ S, ρ y = 0) :
    Continuous fun x => 𝔈 n (ckNewtonianPotential k ρ x) := by
  have hρi := integrable_of_memLp_of_compact hp hρ hS hρS
  set M := cliffordMulCoord n
  set g' : EuclideanPoint (n + 1) → EuclideanCliffordCoordinates n :=
    fun z => 𝔈 n (ckPolyFundamentalSolution n k z)
  have hg'm : Measurable g' := measurable_ckPolyFundamentalSolution k
  have hfun : (fun x => 𝔈 n (ckNewtonianPotential k ρ x)) =
      fun x => ∫ y, M (g' (x - y)) (𝔈 n (ρ y)) := by
    funext x
    rw [coords_ckNewtonianPotential]
    exact integral_congr_ae (Eventually.of_forall fun y => (cliffordMulCoord_apply _ _).symm)
  rw [hfun, continuous_iff_continuousAt]
  intro x₀
  obtain ⟨R, hR⟩ := exists_euclideanNorm_sub_le (isCompact_closedBall x₀ 1) hS
  obtain ⟨C, hC⟩ := exists_norm_ckPolyFundamentalSolution_le_of_le (n := n) hk R
  refine continuousAt_of_dominated (bound := fun y => ‖M‖ * C * ‖𝔈 n (ρ y)‖)
    (Eventually.of_forall fun x => M.continuous₂.comp_aestronglyMeasurable₂
      (hg'm.comp (measurable_const.sub measurable_id)).aestronglyMeasurable hρi.1) ?_
    (hρi.norm.const_mul _) ?_
  · filter_upwards [closedBall_mem_nhds x₀ one_pos] with x hx
    refine Eventually.of_forall fun y => ?_
    by_cases hy : y ∈ S
    · exact (M.le_opNorm₂ _ _).trans (by gcongr; exact hC _ (hR x hx y hy))
    · simp only [hρS y hy, map_zero, norm_zero, mul_zero, le_refl]
  · have hne : ∀ᵐ y : EuclideanPoint (n + 1) ∂volume, y ≠ x₀ := by
      rw [ae_iff]; simp
    filter_upwards [hne] with y hy
    have hc : ContinuousAt g' (x₀ - y) :=
      (contDiffOn_ckPolyFundamentalSolution k).continuousOn.continuousAt
        (isOpen_ne.mem_nhds (sub_ne_zero.2 hy.symm))
    have h2 : ContinuousAt (fun x => g' (x - y)) x₀ :=
      ContinuousAt.comp (f := fun x => x - y) (x := x₀) hc (continuous_sub_right y).continuousAt
    exact (M.continuous.continuousAt.comp h2).clm_apply continuousAt_const

/-- **[BP82, Property 2 (ii)]**: if `k ≥ n` and `p ≥ 1`, or `k < n` and `n + 1 < p(k + 1)`, then for
`ρ ∈ L_p(S; A)`, `S` compact, the Newtonian potential is continuous and `|Φ(x)| ≤ M ‖ρ‖_{L_p(S)}`
for `x ∈ S`. -/
theorem exists_continuous_and_norm_ckNewtonianPotential_le (k : ℕ) {p : ℝ} (hp : 1 ≤ p)
    (hkp : n ≤ k ∨ (k < n ∧ n + 1 < p * (k + 1))) {S : Set (EuclideanPoint (n + 1))}
    (hS : IsCompact S) :
    ∃ M : ℝ, ∀ ρ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n,
      MemLp (fun y => 𝔈 n (ρ y)) (ENNReal.ofReal p) → (∀ y ∉ S, ρ y = 0) →
      Continuous (fun x => 𝔈 n (ckNewtonianPotential k ρ x)) ∧
        ∀ x ∈ S, ‖𝔈 n (ckNewtonianPotential k ρ x)‖ ≤
          M * (eLpNorm (fun y => 𝔈 n (ρ y)) (ENNReal.ofReal p) volume).toReal := by
  have hSm : MeasurableSet S := hS.isClosed.measurableSet
  have hSf : volume S < ⊤ := hS.measure_lt_top
  set M := cliffordMulCoord n
  rcases hkp with hk | ⟨hk, hpk⟩
  · -- `k ≥ n`: `g_{k+1}` is bounded on `S − S`
    obtain ⟨R, hR⟩ := exists_euclideanNorm_sub_le hS hS
    obtain ⟨C, hC⟩ := exists_norm_ckPolyFundamentalSolution_le_of_le (n := n) hk R
    set C' := max C 0
    have hC' : ∀ x ∈ S, ∀ y ∈ S, ‖𝔈 n (ckPolyFundamentalSolution n k (x - y))‖ ≤ C' :=
      fun x hx y hy => (hC _ (hR x hx y hy)).trans (le_max_left _ _)
    rcases eq_or_lt_of_le hp with hp1 | hp1
    · subst hp1
      refine ⟨‖M‖ * C', fun ρ hρ hρS => ⟨continuous_ckNewtonianPotential_of_le hk le_rfl hρ hS hρS,
        fun x hx => ?_⟩⟩
      have hρ1 : Integrable fun y => 𝔈 n (ρ y) := by
        rw [← memLp_one_iff_integrable]; simpa using hρ
      have hnorm : (eLpNorm (fun y => 𝔈 n (ρ y)) (ENNReal.ofReal 1) volume).toReal =
          ∫ y, ‖𝔈 n (ρ y)‖ := by
        rw [hρ.eLpNorm_eq_integral_rpow_norm (by simp) (by simp), ENNReal.toReal_ofReal
          (Real.rpow_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _) _)]
        simp
      rw [hnorm, coords_ckNewtonianPotential, ← integral_const_mul]
      refine norm_integral_le_of_norm_le (hρ1.norm.const_mul _) (Eventually.of_forall fun y => ?_)
      by_cases hy : y ∈ S
      · rw [← cliffordMulCoord_apply]
        calc ‖M (𝔈 n (ckPolyFundamentalSolution n k (x - y))) (𝔈 n (ρ y))‖
            ≤ ‖M‖ * ‖𝔈 n (ckPolyFundamentalSolution n k (x - y))‖ * ‖𝔈 n (ρ y)‖ :=
              M.le_opNorm₂ _ _
          _ ≤ ‖M‖ * C' * ‖𝔈 n (ρ y)‖ := by gcongr; exact hC' x hx y hy
      · simp [hρS y hy]
    · set q := Real.conjExponent p
      have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp1
      have hq0 : 0 < q := hpq.symm.pos
      refine ⟨‖M‖ * (C' ^ q * volume.real S) ^ (1 / q), fun ρ hρ hρS =>
        ⟨continuous_ckNewtonianPotential_of_le hk hp hρ hS hρS, fun x hx => ?_⟩⟩
      have hle : ∀ y ∈ S, ‖𝔈 n (ckPolyFundamentalSolution n k (x - y))‖ ^ q ≤ C' ^ q :=
        fun y hy => Real.rpow_le_rpow (norm_nonneg _) (hC' x hx y hy) hq0.le
      have hint : IntegrableOn (fun y => ‖𝔈 n (ckPolyFundamentalSolution n k (x - y))‖ ^ q) S :=
        Integrable.mono' (integrableOn_const (C := C' ^ q) hSf.ne)
          (((measurable_ckPolyFundamentalSolution k).comp (measurable_const.sub measurable_id)).norm.pow_const
            q).aestronglyMeasurable ((ae_restrict_iff' hSm).2 (Eventually.of_forall fun y hy => by
              rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]; exact hle y hy))
      refine (norm_ckNewtonianPotential_le_holder k hpq hρ hSm hρS x hint).trans ?_
      rw [mul_assoc]
      gcongr
      calc ∫ y in S, ‖𝔈 n (ckPolyFundamentalSolution n k (x - y))‖ ^ q
          ≤ ∫ y in S, C' ^ q := setIntegral_mono_on hint (integrableOn_const hSf.ne) hSm hle
        _ = C' ^ q * volume.real S := by rw [setIntegral_const, smul_eq_mul, mul_comm]
  · -- `k < n`: Hölder, the translates of `|g_{k+1}|^q` being uniformly integrable
    have hp1 : 1 < p := by
      by_contra h
      push Not at h
      have : p * (k + 1) ≤ (k : ℝ) + 1 := mul_le_of_le_one_left (by positivity) h
      have : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk
      linarith
    set q := Real.conjExponent p
    have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp1
    have hq0 : 0 < q := hpq.symm.pos
    have hqk : q * (n - k) < n + 1 := by
      have hq : q = p / (p - 1) := rfl
      rw [hq, div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
      nlinarith
    obtain ⟨B, hB⟩ := exists_setIntegral_norm_ckPolyFundamentalSolution_rpow_le hk.le hq0.le hqk hS
    refine ⟨‖M‖ * B ^ (1 / q), fun ρ hρ hρS =>
      ⟨continuous_ckNewtonianPotential_of_lt hk hpq hqk hρ hS hρS, fun x _ => ?_⟩⟩
    obtain ⟨hint, hle⟩ := hB x
    refine (norm_ckNewtonianPotential_le_holder k hpq hρ hSm hρS x hint).trans ?_
    rw [mul_assoc]
    gcongr

/-! ## The derivatives of `g_{k+1}` -/

/-- **Derivatives of a homogeneous function**: for `f` smooth off `0` with `f(c t) = cᵃ f(t)`,
`c > 0`, `|Dⁱf(t)| ≤ B |t|^{a−i}` for `t ≠ 0`; at `t = c u`, `|u| = 1`, `Dⁱf(t)` is `c^{a−i}` times
`Dⁱf(u)`. -/
theorem exists_norm_iteratedFDeriv_le_of_homogeneous {m : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : EuclideanPoint m → F} (hf : ContDiffOn ℝ ∞ f {t | t ≠ 0}) {a : ℝ}
    (hhom : ∀ c : ℝ, 0 < c → ∀ t, f (c • t) = c ^ a • f t) (i : ℕ) :
    ∃ B, 0 ≤ B ∧ ∀ t, t ≠ 0 → ‖iteratedFDeriv ℝ i f t‖ ≤ B * euclideanNorm t ^ (a - i) := by
  set U : Set (EuclideanPoint m) := {t | t ≠ 0}
  have hUo : IsOpen U := isOpen_ne
  have hU : UniqueDiffOn ℝ U := hUo.uniqueDiffOn
  set S : Set (EuclideanPoint m) := {u | euclideanNorm u = 1}
  have hS : IsCompact S := (isCompact_closedBall (0 : EuclideanPoint m) 1).of_isClosed_subset
    (isClosed_eq continuous_euclideanNorm continuous_const) fun u hu => by
      rw [mem_closedBall_zero_iff]
      exact (norm_le_euclideanNorm u).trans (le_of_eq hu)
  have hSU : S ⊆ U := fun u hu h0 => by
    have : euclideanNorm u = 1 := hu
    rw [h0] at this
    simp [euclideanNorm, euclideanNormSq] at this
  obtain ⟨B0, hB0⟩ := hS.exists_bound_of_continuousOn
    ((hf.continuousOn_iteratedFDerivWithin (m := i) (mod_cast le_top) hU).mono hSU)
  refine ⟨|B0|, abs_nonneg _, fun t ht => ?_⟩
  rw [← iteratedFDerivWithin_of_isOpen i hUo ht]
  set c := euclideanNorm t
  have hc0 : 0 < c := (norm_pos_iff.2 ht).trans_le (norm_le_euclideanNorm t)
  set u := c⁻¹ • t
  have hu : u ∈ S := by
    change euclideanNorm (c⁻¹ • t) = 1
    rw [euclideanNorm_smul, abs_of_pos (inv_pos.2 hc0)]
    exact inv_mul_cancel₀ hc0.ne'
  set L : EuclideanPoint m →L[ℝ] EuclideanPoint m := c • ContinuousLinearMap.id ℝ _
  have hpre : L ⁻¹' U = U := by
    ext s
    simp [L, U, hc0.ne']
  have hLu : L u = t := by
    simp [L, u, smul_smul, inv_mul_cancel₀ hc0.ne']
  have key1 := L.iteratedFDerivWithin_comp_right hf hU (by rw [hpre]; exact hU)
    (show L u ∈ U from hLu ▸ ht) (i := i) (mod_cast le_top)
  have hcomp : f ∘ L = (c ^ a : ℝ) • f := by
    funext s
    simp [L, hhom c hc0 s]
  rw [hcomp, hpre, iteratedFDerivWithin_const_smul_apply
    ((hf u (hSU hu)).of_le (mod_cast le_top)) hU (hSU hu), hLu] at key1
  have hsmul : ((iteratedFDerivWithin ℝ i f U t).compContinuousLinearMap fun _ => L) =
      (c ^ i) • iteratedFDerivWithin ℝ i f U t := by
    ext v
    simp [L, ContinuousMultilinearMap.map_smul_univ, Finset.prod_const]
  rw [hsmul] at key1
  have hnorm := congrArg norm key1
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (pow_pos hc0 i),
    abs_of_pos (Real.rpow_pos_of_pos hc0 a)] at hnorm
  have hci : 0 < c ^ i := pow_pos hc0 i
  have hBu : ‖iteratedFDerivWithin ℝ i f U u‖ ≤ |B0| := (hB0 u hu).trans (le_abs_self _)
  have hDt : ‖iteratedFDerivWithin ℝ i f U t‖ = c ^ a * ‖iteratedFDerivWithin ℝ i f U u‖ / c ^ i := by
    rw [eq_div_iff hci.ne', mul_comm, ← hnorm]
  rw [hDt, Real.rpow_sub hc0, Real.rpow_natCast]
  calc c ^ a * ‖iteratedFDerivWithin ℝ i f U u‖ / c ^ i ≤ c ^ a * |B0| / c ^ i := by gcongr
    _ = |B0| * (c ^ a / c ^ i) := by ring

/-- **`g_{k+1}` is homogeneous of degree `k − n`**: `g_{k+1}(c z) = c^{k−n} g_{k+1}(z)`, `c > 0`. -/
theorem coords_ckPolyFundamentalSolution_smul (k : ℕ) {c : ℝ} (hc : 0 < c)
    (z : EuclideanPoint (n + 1)) :
    𝔈 n (ckPolyFundamentalSolution n k (c • z)) =
      c ^ ((k : ℝ) - n) • 𝔈 n (ckPolyFundamentalSolution n k z) := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [ckPolyFundamentalSolution_zero_apply]
  have hcz : c • z ≠ 0 := smul_ne_zero hc.ne' hz
  have ht := euclideanNorm_pos_of_ne_zero hz
  rw [ckPolyFundamentalSolution_eq k hcz, ckPolyFundamentalSolution_eq k hz, euclideanNorm_smul,
    abs_of_pos hc, map_smul (ckParavectorConjLinear n)]
  simp only [ckAxisMonomial, Pi.smul_apply, smul_eq_mul, map_smul, smul_smul]
  congr 1
  rw [Real.rpow_sub hc, Real.rpow_natCast, Real.rpow_natCast]
  field_simp
  ring

/-- **`|Dⁱg_{k+1}(z)| ≤ B |z|^{k−n−i}`** [BP82, 2.2], `z ≠ 0`. -/
theorem exists_norm_iteratedFDeriv_ckPolyFundamentalSolution_le (k i : ℕ) :
    ∃ B, 0 ≤ B ∧ ∀ z : EuclideanPoint (n + 1), z ≠ 0 →
      ‖iteratedFDeriv ℝ i (fun y => 𝔈 n (ckPolyFundamentalSolution n k y)) z‖ ≤
        B * euclideanNorm z ^ ((k : ℝ) - n - i) :=
  exists_norm_iteratedFDeriv_le_of_homogeneous (contDiffOn_ckPolyFundamentalSolution k)
    (fun _ hc z => coords_ckPolyFundamentalSolution_smul k hc z) i

/-- **`|Dⁱg_{k+1}|^q ∈ L¹_loc` for `(k − n − i) q > −(n + 1)`** [BP82, 2.1 (ii), 2.2]. -/
theorem locallyIntegrable_norm_iteratedFDeriv_ckPolyFundamentalSolution_rpow (k i : ℕ) {q : ℝ}
    (hq : 0 ≤ q) (hqk : -((n : ℝ) + 1) < ((k : ℝ) - n - i) * q) :
    LocallyIntegrable (fun z =>
      ‖iteratedFDeriv ℝ i (fun y => 𝔈 n (ckPolyFundamentalSolution n k y)) z‖ ^ q) := by
  set g := fun y => 𝔈 n (ckPolyFundamentalSolution n k y)
  obtain ⟨B, hB0, hB⟩ := exists_norm_iteratedFDeriv_ckPolyFundamentalSolution_le (n := n) k i
  have hne : ∀ᵐ z : EuclideanPoint (n + 1) ∂volume, z ≠ 0 := by
    rw [ae_iff]; simp
  have hcont : ContinuousOn (fun z => ‖iteratedFDeriv ℝ i g z‖ ^ q) {z | z ≠ 0} := by
    have h := (contDiffOn_ckPolyFundamentalSolution (n := n) k).continuousOn_iteratedFDerivWithin
      (m := i) (mod_cast le_top) isOpen_ne.uniqueDiffOn
    refine ((h.congr fun z hz => (iteratedFDerivWithin_of_isOpen i isOpen_ne hz).symm).norm).rpow_const
      fun _ _ => Or.inr hq
  have hmeas : AEStronglyMeasurable (fun z => ‖iteratedFDeriv ℝ i g z‖ ^ q) volume := by
    have := hcont.aestronglyMeasurable (μ := volume) isOpen_ne.measurableSet
    have hne' : ∀ᵐ z ∂(volume : Measure (EuclideanPoint (n + 1))), z ∈ {z | z ≠ 0} := hne
    rwa [Measure.restrict_eq_self_of_ae_mem hne'] at this
  have hball : ∀ R, IntegrableOn (fun z => ‖iteratedFDeriv ℝ i g z‖ ^ q)
      {z | euclideanNorm z < R} := fun R => by
    have hs : -(((n + 1 : ℕ)) : ℝ) < ((k : ℝ) - n - i) * q := by push_cast; linarith
    refine ((integrableOn_euclideanNorm_rpow_ball (Nat.succ_pos n) hs R).const_mul
      (B ^ q)).mono' hmeas.restrict ((ae_restrict_iff' (measurableSet_lt
        continuous_euclideanNorm.measurable measurable_const)).2 ?_)
    filter_upwards [hne] with z hz _
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
      Real.rpow_mul (euclideanNorm_nonneg z), ← Real.mul_rpow hB0
        (Real.rpow_nonneg (euclideanNorm_nonneg z) _)]
    exact Real.rpow_le_rpow (norm_nonneg _) (hB z hz) hq
  refine locallyIntegrable_iff.2 fun K hK => ?_
  obtain ⟨R, hR⟩ := hK.exists_bound_of_continuousOn continuous_euclideanNorm.continuousOn
  refine (hball (R + 1)).mono_set fun z hz => ?_
  have := hR z hz
  rw [Real.norm_eq_abs, abs_of_nonneg (euclideanNorm_nonneg z)] at this
  show euclideanNorm z < R + 1
  linarith

/-- **[BP82, 2.1 (ii)]**: `Dⁱg_{k+1} ∈ L¹_loc` for `i ≤ k`. -/
theorem locallyIntegrable_norm_iteratedFDeriv_ckPolyFundamentalSolution {k i : ℕ} (hi : i ≤ k) :
    LocallyIntegrable
      (fun z => ‖iteratedFDeriv ℝ i (fun y => 𝔈 n (ckPolyFundamentalSolution n k y)) z‖) := by
  have hik : (i : ℝ) ≤ k := by exact_mod_cast hi
  simpa using locallyIntegrable_norm_iteratedFDeriv_ckPolyFundamentalSolution_rpow (n := n) k i
    zero_le_one (by linarith)

/-- **[BP82, 2.2 (A)]**, the derivatives: `Dⁱg_{k+1}` is bounded on bounded sets for `k − i ≥ n`. -/
theorem exists_norm_iteratedFDeriv_ckPolyFundamentalSolution_le_of_le {k i : ℕ} (hi : i ≤ k)
    (hk : n ≤ k - i) (R : ℝ) :
    ∃ C : ℝ, ∀ z : EuclideanPoint (n + 1), z ≠ 0 → euclideanNorm z ≤ R →
      ‖iteratedFDeriv ℝ i (fun y => 𝔈 n (ckPolyFundamentalSolution n k y)) z‖ ≤ C := by
  obtain ⟨B, hB0, hB⟩ := exists_norm_iteratedFDeriv_ckPolyFundamentalSolution_le (n := n) k i
  have hs : 0 ≤ (k : ℝ) - n - i := by
    have : (n : ℝ) ≤ ((k - i : ℕ) : ℝ) := by exact_mod_cast hk
    rw [Nat.cast_sub hi] at this
    linarith
  refine ⟨B * R ^ ((k : ℝ) - n - i), fun z hz hzR => (hB z hz).trans ?_⟩
  gcongr

/-- **[BP82, 2.2 (B)]**, the derivatives: `|Dⁱg_{k+1}|^q ∈ L¹_loc` for `q (n − (k − i)) < n + 1`. -/
theorem locallyIntegrable_norm_iteratedFDeriv_ckPolyFundamentalSolution_rpow_of_mul_lt {k i : ℕ}
    (hi : i ≤ k) {q : ℝ} (hq : 0 ≤ q) (hqk : q * (n - (k - i : ℕ)) < n + 1) :
    LocallyIntegrable (fun z =>
      ‖iteratedFDeriv ℝ i (fun y => 𝔈 n (ckPolyFundamentalSolution n k y)) z‖ ^ q) := by
  refine locallyIntegrable_norm_iteratedFDeriv_ckPolyFundamentalSolution_rpow k i hq ?_
  rw [Nat.cast_sub hi] at hqk
  linarith


/-! ## [BP82, Lemma 4.10] -/

/-- **The pointwise splitting of [BP82, Lemma 4.10]**: for `a + b ≥ d > 0`,
`a^{−α} b^{−β} ≤ a^{−α} max(a, d/2)^{−β} + b^{−β} max(b, d/2)^{−α}`. -/
theorem rpow_neg_mul_rpow_neg_le {a b d α β : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 < d)
    (hab : d ≤ a + b) (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    a ^ (-α) * b ^ (-β) ≤
      a ^ (-α) * max a (d / 2) ^ (-β) + b ^ (-β) * max b (d / 2) ^ (-α) := by
  have hd2 : 0 < d / 2 := half_pos hd
  rcases le_total a b with h | h
  · have hm : max a (d / 2) ≤ b := max_le h (by linarith)
    have : b ^ (-β) ≤ max a (d / 2) ^ (-β) :=
      Real.rpow_le_rpow_of_nonpos (hd2.trans_le (le_max_right _ _)) hm (by linarith)
    have h1 : a ^ (-α) * b ^ (-β) ≤ a ^ (-α) * max a (d / 2) ^ (-β) :=
      mul_le_mul_of_nonneg_left this (Real.rpow_nonneg ha _)
    have h2 : 0 ≤ b ^ (-β) * max b (d / 2) ^ (-α) :=
      mul_nonneg (Real.rpow_nonneg hb _) (Real.rpow_nonneg (hd2.le.trans (le_max_right _ _)) _)
    linarith
  · have hm : max b (d / 2) ≤ a := max_le h (by linarith)
    have : a ^ (-α) ≤ max b (d / 2) ^ (-α) :=
      Real.rpow_le_rpow_of_nonpos (hd2.trans_le (le_max_right _ _)) hm (by linarith)
    have h1 : a ^ (-α) * b ^ (-β) ≤ b ^ (-β) * max b (d / 2) ^ (-α) := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left this (Real.rpow_nonneg hb _)
    have h2 : 0 ≤ a ^ (-α) * max a (d / 2) ^ (-β) :=
      mul_nonneg (Real.rpow_nonneg ha _) (Real.rpow_nonneg (hd2.le.trans (le_max_right _ _)) _)
    linarith

/-- `∫₀^δ r^s dr = δ^{s+1}/(s + 1)`, `s > −1`. -/
theorem setIntegral_Ioc_rpow {s δ : ℝ} (hs : -1 < s) (hδ : 0 ≤ δ) :
    ∫ r in Ioc 0 δ, r ^ s = δ ^ (s + 1) / (s + 1) := by
  rw [← intervalIntegral.integral_of_le hδ, integral_rpow (Or.inl hs),
    Real.zero_rpow (by linarith), sub_zero]

/-- The radial profile `r^n r^{−α} max(r, δ)^{−β}` integrated over `(0, R)`, split at `δ`. -/
theorem setIntegral_Ioo_radial_le {n : ℕ} {α β δ R : ℝ} (hα : α < n + 1) (hβ : 0 ≤ β)
    (hδ : 0 < δ) (hδR : δ < R) :
    ∫ r in Ioo 0 R, r ^ n * (r ^ (-α) * max r δ ^ (-β)) ≤
      δ ^ (-β) * (δ ^ ((n : ℝ) - α + 1) / ((n : ℝ) - α + 1)) +
        ∫ r in Ioo δ R, r ^ ((n : ℝ) - α - β) := by
  set f : ℝ → ℝ := fun r => r ^ n * (r ^ (-α) * max r δ ^ (-β))
  have hs : -1 < (n : ℝ) - α := by linarith
  have hf0 : ∀ r ∈ Ioo 0 R, f r = r ^ ((n : ℝ) - α) * max r δ ^ (-β) := fun r hr => by
    simp only [f]
    rw [← mul_assoc, ← Real.rpow_natCast, ← Real.rpow_add hr.1, sub_eq_add_neg]
  have hle : ∀ r ∈ Ioo 0 R, f r ≤ r ^ ((n : ℝ) - α) * δ ^ (-β) := fun r hr => by
    rw [hf0 r hr]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hδ (le_max_right _ _) (by linarith)) (Real.rpow_nonneg hr.1.le _)
  have hnn : ∀ r ∈ Ioo 0 R, 0 ≤ f r := fun r hr => by
    rw [hf0 r hr]
    exact mul_nonneg (Real.rpow_nonneg hr.1.le _) (Real.rpow_nonneg (hδ.le.trans (le_max_right _ _)) _)
  have hint0 : IntegrableOn (fun r : ℝ => r ^ ((n : ℝ) - α)) (Ioo 0 R) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le (hδ.le.trans hδR.le)).1
      (intervalIntegral.intervalIntegrable_rpow' hs)).mono_set Ioo_subset_Ioc_self
  have hmeas : MeasurableSet (Ioo (0 : ℝ) R) := measurableSet_Ioo
  have hfi : IntegrableOn f (Ioo 0 R) := by
    refine (hint0.mul_const (δ ^ (-β))).mono' ?_ ((ae_restrict_iff' hmeas).2
      (Eventually.of_forall fun r hr => ?_))
    · exact (by fun_prop : Measurable f).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (hnn r hr)]
      exact hle r hr
  have hsplit : Ioo 0 R = Ioc 0 δ ∪ Ioo δ R := by
    ext r
    simp only [mem_Ioo, mem_Ioc, mem_union]
    constructor
    · rintro ⟨h0, hR⟩
      rcases le_or_gt r δ with h | h
      · exact Or.inl ⟨h0, h⟩
      · exact Or.inr ⟨h, hR⟩
    · rintro (⟨h0, h⟩ | ⟨h, hR⟩)
      · exact ⟨h0, h.trans_lt hδR⟩
      · exact ⟨hδ.trans h, hR⟩
  rw [hsplit, setIntegral_union (Set.disjoint_left.2 fun r (h1 : r ∈ Ioc 0 δ) (h2 : r ∈ Ioo δ R) =>
      absurd h1.2 (not_le.2 h2.1)) measurableSet_Ioo
    (hfi.mono_set (hsplit ▸ subset_union_left)) (hfi.mono_set (hsplit ▸ subset_union_right))]
  refine add_le_add (le_of_eq ?_) (le_of_eq ?_)
  · calc ∫ r in Ioc 0 δ, f r = ∫ r in Ioc 0 δ, δ ^ (-β) * r ^ ((n : ℝ) - α) := by
          refine setIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
          rw [hf0 r ⟨hr.1, hr.2.trans_lt hδR⟩, max_eq_right hr.2, mul_comm]
      _ = _ := by rw [integral_const_mul, setIntegral_Ioc_rpow hs hδ.le]
  · refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
    rw [hf0 r ⟨hδ.trans hr.1, hr.2⟩, max_eq_left hr.1.le, ← Real.rpow_add (hδ.trans hr.1)]
    ring_nf

/-- `∫_δ^R r^s dr ≤ δ^{s+1}/(−(s + 1))`, `s < −1`. -/
theorem setIntegral_Ioo_rpow_le_of_lt {s δ R : ℝ} (hs : s < -1) (hδ : 0 < δ) (hδR : δ ≤ R) :
    ∫ r in Ioo δ R, r ^ s ≤ δ ^ (s + 1) / (-(s + 1)) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hδR,
    integral_rpow (Or.inr ⟨by linarith, notMem_uIcc_of_lt hδ (hδ.trans_le hδR)⟩)]
  have h1 : 0 < -(s + 1) := by linarith
  have hR : 0 ≤ R ^ (s + 1) := Real.rpow_nonneg (hδ.le.trans hδR) _
  rw [show (R ^ (s + 1) - δ ^ (s + 1)) / (s + 1) = (δ ^ (s + 1) - R ^ (s + 1)) / (-(s + 1)) by
    rw [← neg_div_neg_eq, neg_sub]]
  exact div_le_div_of_nonneg_right (by linarith) h1.le

/-- `∫_δ^R r^{−1} dr = log R − log δ`. -/
theorem setIntegral_Ioo_rpow_neg_one {δ R : ℝ} (hδ : 0 < δ) (hδR : δ ≤ R) :
    ∫ r in Ioo δ R, r ^ (-1 : ℝ) = Real.log R - Real.log δ := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hδR]
  have : ∫ r in δ..R, r ^ (-1 : ℝ) = ∫ r in δ..R, r⁻¹ :=
    intervalIntegral.integral_congr fun r _ => Real.rpow_neg_one r
  rw [this, integral_inv_of_pos hδ (hδ.trans_le hδR), Real.log_div (hδ.trans_le hδR).ne' hδ.ne']

/-- `∫_δ^R r^s dr ≤ R^{s+1}/(s + 1)`, `s > −1`. -/
theorem setIntegral_Ioo_rpow_le_of_gt {s δ R : ℝ} (hs : -1 < s) (hδ : 0 ≤ δ) (hδR : δ ≤ R) :
    ∫ r in Ioo δ R, r ^ s ≤ R ^ (s + 1) / (s + 1) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hδR,
    integral_rpow (Or.inl hs)]
  have h1 : 0 < s + 1 := by linarith
  exact div_le_div_of_nonneg_right (by linarith [Real.rpow_nonneg hδ (s + 1)]) h1.le


/-- **The `n`-dimensional profile integral**: for `S` inside `B(x, R)`,
`∫_S |u − x|^{−α} max(|u − x|, δ)^{−β} du ≤ σ(Sⁿ) (δ^{−β} δ^{n+1−α}/(n + 1 − α) + ∫_δ^R r^{n−α−β} dr)`. -/
theorem setIntegral_profile_le {α β δ R : ℝ} (hα : α < n + 1) (hβ : 0 ≤ β) (hδ : 0 < δ)
    (hδR : δ < R) (x : EuclideanPoint (n + 1)) {S : Set (EuclideanPoint (n + 1))}
    (hS : S ⊆ {u | euclideanNorm (u - x) < R}) :
    IntegrableOn (fun u => euclideanNorm (u - x) ^ (-α) * max (euclideanNorm (u - x)) δ ^ (-β)) S ∧
    ∫ u in S, euclideanNorm (u - x) ^ (-α) * max (euclideanNorm (u - x)) δ ^ (-β) ≤
      (sphereMeasure (n + 1)).real univ * (δ ^ (-β) * (δ ^ ((n : ℝ) - α + 1) / ((n : ℝ) - α + 1)) +
        ∫ r in Ioo δ R, r ^ ((n : ℝ) - α - β)) := by
  set φ : ℝ → ℝ := fun r => r ^ (-α) * max r δ ^ (-β)
  set B : Set (EuclideanPoint (n + 1)) := {z | euclideanNorm z < R}
  have hBm : MeasurableSet B := measurableSet_lt continuous_euclideanNorm.measurable measurable_const
  have hφ0 : ∀ r, 0 ≤ r → 0 ≤ φ r := fun r hr =>
    mul_nonneg (Real.rpow_nonneg hr _) (Real.rpow_nonneg (hδ.le.trans (le_max_right _ _)) _)
  have hφm : Measurable φ := by fun_prop
  -- `φ(|z|)` is integrable on `B`
  have hBi : IntegrableOn (fun z => φ (euclideanNorm z)) B := by
    have hs : -((n + 1 : ℕ) : ℝ) < -α := by push_cast; linarith
    refine ((integrableOn_euclideanNorm_rpow_ball (Nat.succ_pos n) hs R).mul_const
      (δ ^ (-β))).mono' (hφm.comp continuous_euclideanNorm.measurable).aestronglyMeasurable
      (Eventually.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (hφ0 _ (euclideanNorm_nonneg z))]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hδ (le_max_right _ _)
      (by linarith)) (Real.rpow_nonneg (euclideanNorm_nonneg z) _)
  have hBi' : Integrable (B.indicator fun z => φ (euclideanNorm z)) :=
    (integrable_indicator_iff hBm).2 hBi
  -- translate to `x`
  have hxi : Integrable fun u => B.indicator (fun z => φ (euclideanNorm z)) (u - x) :=
    hBi'.comp_sub_right x
  have hpre : ∀ u, B.indicator (fun z => φ (euclideanNorm z)) (u - x) =
      {u | euclideanNorm (u - x) < R}.indicator (fun u => φ (euclideanNorm (u - x))) u := fun u => by
    by_cases hu : euclideanNorm (u - x) < R
    · rw [indicator_of_mem (show u - x ∈ B from hu), indicator_of_mem (show u ∈ _ from hu)]
    · rw [indicator_of_notMem (show u - x ∉ B from hu), indicator_of_notMem (show u ∉ _ from hu)]
  have hxBm : MeasurableSet {u : EuclideanPoint (n + 1) | euclideanNorm (u - x) < R} :=
    measurableSet_lt (continuous_euclideanNorm.comp (continuous_id.sub continuous_const)).measurable
      measurable_const
  have hxBi : IntegrableOn (fun u => φ (euclideanNorm (u - x)))
      {u | euclideanNorm (u - x) < R} := by
    rw [← integrable_indicator_iff hxBm]
    simpa only [hpre] using hxi
  refine ⟨hxBi.mono_set hS, ?_⟩
  calc ∫ u in S, φ (euclideanNorm (u - x))
      ≤ ∫ u in {u | euclideanNorm (u - x) < R}, φ (euclideanNorm (u - x)) :=
        setIntegral_mono_set hxBi ((ae_restrict_iff' hxBm).2 (Eventually.of_forall fun u _ =>
          hφ0 _ (euclideanNorm_nonneg _))) (Eventually.of_forall hS)
    _ = ∫ z, B.indicator (fun z => φ (euclideanNorm z)) z := by
        rw [← integral_indicator hxBm, show (∫ z, B.indicator (fun z => φ (euclideanNorm z)) z) =
          ∫ u, B.indicator (fun z => φ (euclideanNorm z)) (u - x) from
            (integral_sub_right_eq_self _ x).symm]
        exact integral_congr_ae (Eventually.of_forall fun u => (hpre u).symm)
    _ = ∫ z, (Iio R).indicator φ (euclideanNorm z) := rfl
    _ = (sphereMeasure (n + 1)).real univ * ∫ r in Ioi (0 : ℝ), r ^ n * (Iio R).indicator φ r := by
        rw [integral_radial (Nat.succ_pos n), smul_eq_mul]
        simp
    _ = (sphereMeasure (n + 1)).real univ * ∫ r in Ioo 0 R, r ^ n * φ r := by
        congr 1
        rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioo]
        congr 1
        funext r
        by_cases h0 : 0 < r <;> by_cases hR : r < R <;>
          simp [indicator, h0, hR, mem_Ioo, mem_Ioi, mem_Iio]
    _ ≤ _ := by
        gcongr
        exact setIntegral_Ioo_radial_le hα hβ hδ hδR

/-- `|x − y| ≤ |u − x| + |u − y|`. -/
theorem euclideanNorm_sub_le_add (u x y : EuclideanPoint (n + 1)) :
    euclideanNorm (x - y) ≤ euclideanNorm (u - x) + euclideanNorm (u - y) := by
  have h := euclideanNorm_add_le (u - y) (-(u - x))
  have hneg : euclideanNorm (-(u - x)) = euclideanNorm (u - x) := by
    rw [show -(u - x) = (-1 : ℝ) • (u - x) by simp, euclideanNorm_smul, abs_neg, abs_one, one_mul]
  rw [hneg, show u - y + -(u - x) = x - y by abel] at h
  linarith

/-- **[BP82, Lemma 4.10]**: `I = ∫_S |u − x|^{−α} |u − y|^{−β} du`, `0 < α, β < n + 1`, `x ≠ y` in
the compact `S`, satisfies `I ≤ M |x − y|^{n+1−α−β}` if `α + β > n + 1`, `I ≤ M + C |log |x − y||`
if `α + β = n + 1` and `I ≤ M` if `α + β < n + 1`. -/
theorem exists_setIntegral_rpow_neg_mul_rpow_neg_le {S : Set (EuclideanPoint (n + 1))}
    (hS : IsCompact S) {α β : ℝ} (hα : 0 < α) (hαn : α < n + 1) (hβ : 0 < β) (hβn : β < n + 1) :
    ∃ M C : ℝ, ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      (n + 1 < α + β → ∫ u in S, euclideanNorm (u - x) ^ (-α) * euclideanNorm (u - y) ^ (-β) ≤
        M * euclideanNorm (x - y) ^ (n + 1 - α - β)) ∧
      (α + β = n + 1 → ∫ u in S, euclideanNorm (u - x) ^ (-α) * euclideanNorm (u - y) ^ (-β) ≤
        M + C * |Real.log (euclideanNorm (x - y))|) ∧
      (α + β < n + 1 → ∫ u in S, euclideanNorm (u - x) ^ (-α) * euclideanNorm (u - y) ^ (-β) ≤
        M) := by
  obtain ⟨R0, hR0⟩ := exists_euclideanNorm_sub_le hS hS
  set R := |R0| + 1
  have hR1 : 1 ≤ R := by simp only [R]; linarith [abs_nonneg R0]
  set σ := (sphereMeasure (n + 1)).real univ
  have hσ : 0 ≤ σ := measureReal_nonneg
  set e : ℝ := (n : ℝ) + 1 - α - β
  have ha : 0 < (n : ℝ) + 1 - α := by linarith
  have hb : 0 < (n : ℝ) + 1 - β := by linarith
  set M1 := σ * (2 : ℝ) ^ (-e) * (1 / ((n : ℝ) + 1 - α) + 1 / ((n : ℝ) + 1 - β) + 2 / (-e))
  set M2 := σ * (1 / ((n : ℝ) + 1 - α) + 1 / ((n : ℝ) + 1 - β) + 2 * (|Real.log R| + Real.log 2))
  set M3 := σ * (R ^ e / ((n : ℝ) + 1 - α) + R ^ e / ((n : ℝ) + 1 - β) + 2 * (R ^ e / e))
  refine ⟨max (max M1 M2) M3, 2 * σ, fun x hx y hy hxy => ?_⟩
  set d := euclideanNorm (x - y)
  have hd : 0 < d := (norm_pos_iff.2 (sub_ne_zero.2 hxy)).trans_le (norm_le_euclideanNorm _)
  have hdR : d < R := (hR0 x hx y hy).trans_lt (by simp only [R]; linarith [le_abs_self R0])
  set δ := d / 2
  have hδ : 0 < δ := half_pos hd
  have hδR : δ < R := by simp only [δ]; linarith
  have hSx : S ⊆ {u | euclideanNorm (u - x) < R} := fun u hu =>
    (hR0 u hu x hx).trans_lt (by simp only [R]; linarith [le_abs_self R0])
  have hSy : S ⊆ {u | euclideanNorm (u - y) < R} := fun u hu =>
    (hR0 u hu y hy).trans_lt (by simp only [R]; linarith [le_abs_self R0])
  obtain ⟨hix, hIx⟩ := setIntegral_profile_le hαn hβ.le hδ hδR x hSx
  obtain ⟨hiy, hIy⟩ := setIntegral_profile_le hβn hα.le hδ hδR y hSy
  set T := ∫ r in Ioo δ R, r ^ ((n : ℝ) - α - β)
  have hT : ∫ r in Ioo δ R, r ^ ((n : ℝ) - β - α) = T := by
    simp only [T]; congr 1; funext r; congr 1; ring
  rw [hT] at hIy
  -- the integral is at most `σ (δ^e/(n + 1 − α) + δ^e/(n + 1 − β) + 2T)`
  have hδe1 : δ ^ (-β) * δ ^ ((n : ℝ) - α + 1) = δ ^ e := by
    rw [← Real.rpow_add hδ]; congr 1; simp only [e]; ring
  have hδe2 : δ ^ (-α) * δ ^ ((n : ℝ) - β + 1) = δ ^ e := by
    rw [← Real.rpow_add hδ]; congr 1; simp only [e]; ring
  have hmain : ∫ u in S, euclideanNorm (u - x) ^ (-α) * euclideanNorm (u - y) ^ (-β) ≤
      σ * (δ ^ e / ((n : ℝ) + 1 - α) + δ ^ e / ((n : ℝ) + 1 - β) + 2 * T) := by
    calc ∫ u in S, euclideanNorm (u - x) ^ (-α) * euclideanNorm (u - y) ^ (-β)
        ≤ ∫ u in S, (euclideanNorm (u - x) ^ (-α) * max (euclideanNorm (u - x)) δ ^ (-β) +
            euclideanNorm (u - y) ^ (-β) * max (euclideanNorm (u - y)) δ ^ (-α)) := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun u =>
            mul_nonneg (Real.rpow_nonneg (euclideanNorm_nonneg _) _)
              (Real.rpow_nonneg (euclideanNorm_nonneg _) _)) (hix.add hiy)
            (Eventually.of_forall fun u => ?_)
          exact rpow_neg_mul_rpow_neg_le (euclideanNorm_nonneg _) (euclideanNorm_nonneg _) hd
            (euclideanNorm_sub_le_add u x y) hα.le hβ.le
      _ = (∫ u in S, euclideanNorm (u - x) ^ (-α) * max (euclideanNorm (u - x)) δ ^ (-β)) +
            ∫ u in S, euclideanNorm (u - y) ^ (-β) * max (euclideanNorm (u - y)) δ ^ (-α) :=
          integral_add hix hiy
      _ ≤ σ * (δ ^ (-β) * (δ ^ ((n : ℝ) - α + 1) / ((n : ℝ) - α + 1)) + T) +
            σ * (δ ^ (-α) * (δ ^ ((n : ℝ) - β + 1) / ((n : ℝ) - β + 1)) + T) := add_le_add hIx hIy
      _ = σ * (δ ^ e / ((n : ℝ) + 1 - α) + δ ^ e / ((n : ℝ) + 1 - β) + 2 * T) := by
          rw [mul_div_assoc', mul_div_assoc', hδe1, hδe2]
          ring_nf
  refine ⟨fun hgt => ?_, fun heq => ?_, fun hlt => ?_⟩
  · -- `α + β > n + 1`
    have he : e < 0 := by simp only [e]; linarith
    have hTle : T ≤ δ ^ e / (-e) := by
      have := setIntegral_Ioo_rpow_le_of_lt (s := (n : ℝ) - α - β) (by linarith) hδ hδR.le
      have h1 : (n : ℝ) - α - β + 1 = e := by simp only [e]; ring
      rw [h1] at this
      exact this
    have hδd : δ ^ e = (2 : ℝ) ^ (-e) * d ^ e := by
      rw [Real.div_rpow hd.le (by norm_num), Real.rpow_neg (by norm_num), div_eq_mul_inv, mul_comm]
    have hstep : ∫ u in S, euclideanNorm (u - x) ^ (-α) * euclideanNorm (u - y) ^ (-β) ≤
        M1 * d ^ e := by
      refine hmain.trans ?_
      calc σ * (δ ^ e / ((n : ℝ) + 1 - α) + δ ^ e / ((n : ℝ) + 1 - β) + 2 * T)
          ≤ σ * (δ ^ e / ((n : ℝ) + 1 - α) + δ ^ e / ((n : ℝ) + 1 - β) + 2 * (δ ^ e / (-e))) := by
            gcongr
        _ = M1 * d ^ e := by simp only [M1]; rw [hδd]; ring
    refine hstep.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hd.le _))
    exact (le_max_left _ _).trans (le_max_left _ _)
  · -- `α + β = n + 1`
    have he : e = 0 := by simp only [e]; linarith
    have hTeq : T = Real.log R - Real.log δ := by
      have := setIntegral_Ioo_rpow_neg_one hδ hδR.le
      rw [← this]; simp only [T]; congr 1; funext r; congr 1; linarith
    have hlogδ : Real.log δ = Real.log d - Real.log 2 := Real.log_div hd.ne' (by norm_num)
    have hT : T ≤ |Real.log R| + Real.log 2 + |Real.log d| := by
      rw [hTeq, hlogδ]
      linarith [le_abs_self (Real.log R), neg_abs_le (Real.log d)]
    refine hmain.trans ?_
    rw [he, Real.rpow_zero]
    calc σ * (1 / ((n : ℝ) + 1 - α) + 1 / ((n : ℝ) + 1 - β) + 2 * T)
        ≤ σ * (1 / ((n : ℝ) + 1 - α) + 1 / ((n : ℝ) + 1 - β) +
            2 * (|Real.log R| + Real.log 2 + |Real.log d|)) := by gcongr
      _ = M2 + 2 * σ * |Real.log d| := by simp only [M2]; ring
      _ ≤ max (max M1 M2) M3 + 2 * σ * |Real.log d| := by
          gcongr
          exact (le_max_right _ _).trans (le_max_left _ _)
  · -- `α + β < n + 1`
    have he : 0 < e := by simp only [e]; linarith
    have hTle : T ≤ R ^ e / e := by
      have := setIntegral_Ioo_rpow_le_of_gt (s := (n : ℝ) - α - β) (by linarith) hδ.le hδR.le
      have h1 : (n : ℝ) - α - β + 1 = e := by simp only [e]; ring
      rw [h1] at this
      exact this
    have hδRe : δ ^ e ≤ R ^ e := Real.rpow_le_rpow hδ.le hδR.le he.le
    refine hmain.trans ?_
    calc σ * (δ ^ e / ((n : ℝ) + 1 - α) + δ ^ e / ((n : ℝ) + 1 - β) + 2 * T)
        ≤ M3 := by simp only [M3]; gcongr
      _ ≤ _ := le_max_right _ _


/-! ## [BP82, Properties 6–7] -/

/-- Points of the segment `[a, b]` with `|a − b| ≤ |a|/2` have `|a|/2 ≤ |z| ≤ |a| + |a − b|`. -/
theorem euclideanNorm_mem_segment {a b z : EuclideanPoint (n + 1)} (hz : z ∈ segment ℝ a b) :
    euclideanNorm a - euclideanNorm (a - b) ≤ euclideanNorm z ∧
      euclideanNorm z ≤ euclideanNorm a + euclideanNorm (a - b) := by
  rw [segment_eq_image'] at hz
  obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hz
  have hd : euclideanNorm (t • (b - a)) ≤ euclideanNorm (a - b) := by
    rw [euclideanNorm_smul, abs_of_nonneg ht0, euclideanNorm_sub_comm b a]
    exact mul_le_of_le_one_left (euclideanNorm_nonneg _) ht1
  have h1 := euclideanNorm_add_le a (t • (b - a))
  have h2 := euclideanNorm_add_le (a + t • (b - a)) (-(t • (b - a)))
  have hneg : euclideanNorm (-(t • (b - a))) = euclideanNorm (t • (b - a)) := by
    rw [show -(t • (b - a)) = (-1 : ℝ) • (t • (b - a)) by simp, euclideanNorm_smul, abs_neg,
      abs_one, one_mul]
  rw [hneg, add_neg_cancel_right] at h2
  constructor <;> linarith

/-- **A Lipschitz estimate for kernels homogeneous of degree `s ≥ −n`**: for `g` differentiable off
`0` with `|g(z)| ≤ C₀|z|^s` and `|Dg(z)| ≤ B₁|z|^{s−1}`, and `0 < |a| ≤ |b| ≤ R`,
`|g(a) − g(b)| ≤ K |a − b| (|a|^{−(n+1)/2} |b|^{−(n+1)/2} + |a|^{−(n+1/2)} |b|^{−1/2})`. -/
theorem exists_norm_sub_le_of_homogeneous_bounds {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {g : EuclideanPoint (n + 1) → F} {s C₀ B₁ R : ℝ} (hs : -(n : ℝ) ≤ s)
    (hR : 1 ≤ R) (hC₀ : 0 ≤ C₀) (hB₁ : 0 ≤ B₁)
    (hgd : ∀ z, z ≠ 0 → DifferentiableAt ℝ g z)
    (hg : ∀ z, z ≠ 0 → ‖g z‖ ≤ C₀ * euclideanNorm z ^ s)
    (hDg : ∀ z, z ≠ 0 → ‖fderiv ℝ g z‖ ≤ B₁ * euclideanNorm z ^ (s - 1)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ a b : EuclideanPoint (n + 1), a ≠ 0 →
      euclideanNorm a ≤ euclideanNorm b → euclideanNorm b ≤ R →
      ‖g a - g b‖ ≤ K * euclideanNorm (a - b) *
        (euclideanNorm a ^ (-(((n : ℝ) + 1) / 2)) * euclideanNorm b ^ (-(((n : ℝ) + 1) / 2)) +
          euclideanNorm a ^ (-((n : ℝ) + 1 / 2)) * euclideanNorm b ^ (-(1 / 2 : ℝ))) := by
  set γ : ℝ := ((n : ℝ) + 1) / 2
  -- the constants of the two cases
  set KA := B₁ * (2 ^ (1 - s) * R ^ (s + n) + (2 * R) ^ (s - 1) * R ^ ((n : ℝ) + 1)) * 2 ^ γ
  set KB := C₀ * (2 * R ^ (s + n) + R ^ (s + n)) * Real.sqrt 6
  refine ⟨KA + KB, by positivity, fun a b ha hab hbR => ?_⟩
  set m := euclideanNorm a
  set M := euclideanNorm b
  set d := euclideanNorm (a - b)
  have hm : 0 < m := (norm_pos_iff.2 ha).trans_le (norm_le_euclideanNorm a)
  have hM : 0 < M := hm.trans_le hab
  have hd0 : 0 ≤ d := euclideanNorm_nonneg _
  have hmR : m ≤ R := hab.trans hbR
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have hT1 : 0 ≤ m ^ (-γ) * M ^ (-γ) := by positivity
  have hT2 : 0 ≤ m ^ (-((n : ℝ) + 1 / 2)) * M ^ (-(1 / 2 : ℝ)) := by positivity
  have hMle : M ≤ m + d := by
    have := euclideanNorm_add_le a (b - a)
    rw [add_sub_cancel, euclideanNorm_sub_comm b a] at this
    exact this
  rcases le_or_gt d (m / 2) with hdm | hdm
  · -- the segment stays in `m/2 ≤ |z| ≤ 2R`; the mean value inequality
    have hseg : ∀ z ∈ segment ℝ a b, m / 2 ≤ euclideanNorm z ∧ euclideanNorm z ≤ 2 * R := by
      intro z hz
      obtain ⟨h1, h2⟩ := euclideanNorm_mem_segment hz
      exact ⟨by linarith, by linarith⟩
    have hz0 : ∀ z ∈ segment ℝ a b, z ≠ 0 := fun z hz h0 => by
      have := (hseg z hz).1
      rw [h0] at this
      have : euclideanNorm (0 : EuclideanPoint (n + 1)) = 0 := by simp [euclideanNorm, euclideanNormSq]
      linarith
    set Cs := B₁ * ((m / 2) ^ (s - 1) + (2 * R) ^ (s - 1))
    have hbound : ∀ z ∈ segment ℝ a b, ‖fderiv ℝ g z‖ ≤ Cs := fun z hz => by
      refine (hDg z (hz0 z hz)).trans (mul_le_mul_of_nonneg_left ?_ hB₁)
      obtain ⟨h1, h2⟩ := hseg z hz
      have hzpos : 0 < euclideanNorm z := (half_pos hm).trans_le h1
      rcases le_or_gt (s - 1) 0 with hs1 | hs1
      · have := Real.rpow_le_rpow_of_nonpos (half_pos hm) h1 hs1
        linarith [Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ 2 * R) (s - 1)]
      · have := Real.rpow_le_rpow hzpos.le h2 hs1.le
        linarith [Real.rpow_nonneg (half_pos hm).le (s - 1)]
    have hmv := (convex_segment a b).norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => hgd z (hz0 z hz)) hbound (right_mem_segment ℝ a b) (left_mem_segment ℝ a b)
    have hab' : ‖a - b‖ ≤ d := norm_le_euclideanNorm _
    -- `Cs ≤ KA m^{−γ} M^{−γ}`
    have hMm : M ≤ 2 * m := by linarith
    have hm1 : (m / 2) ^ (s - 1) ≤ 2 ^ (1 - s) * R ^ (s + n) * m ^ (-((n : ℝ) + 1)) := by
      rw [Real.div_rpow hm.le (by norm_num), div_eq_mul_inv, ← Real.rpow_neg (by norm_num),
        neg_sub, mul_comm (m ^ (s - 1))]
      rw [mul_assoc]
      gcongr
      rw [show s - 1 = (s + n) + (-((n : ℝ) + 1)) by ring, Real.rpow_add hm]
      gcongr
      linarith
    have hm2 : (2 * R) ^ (s - 1) ≤ (2 * R) ^ (s - 1) * R ^ ((n : ℝ) + 1) * m ^ (-((n : ℝ) + 1)) := by
      rw [mul_assoc]
      refine le_mul_of_one_le_right (Real.rpow_nonneg (by linarith) _) ?_
      rw [Real.rpow_neg hm.le, ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos hm _)]
      exact Real.rpow_le_rpow hm.le hmR (by positivity)
    have hkey : m ^ (-γ) ≤ 2 ^ γ * M ^ (-γ) := by
      have hγ : 0 ≤ γ := by positivity
      rw [Real.rpow_neg hm.le, Real.rpow_neg hM.le, ← div_eq_mul_inv,
        le_div_iff₀ (Real.rpow_pos_of_pos hM _), inv_mul_le_iff₀ (Real.rpow_pos_of_pos hm _),
        ← Real.mul_rpow hm.le (by norm_num)]
      exact Real.rpow_le_rpow hM.le (by linarith) hγ
    have hmM : m ^ (-((n : ℝ) + 1)) ≤ 2 ^ γ * (m ^ (-γ) * M ^ (-γ)) := by
      have h2γ : -((n : ℝ) + 1) = -γ + -γ := by simp only [γ]; ring
      rw [h2γ, Real.rpow_add hm]
      calc m ^ (-γ) * m ^ (-γ) ≤ m ^ (-γ) * (2 ^ γ * M ^ (-γ)) :=
            mul_le_mul_of_nonneg_left hkey (by positivity)
        _ = 2 ^ γ * (m ^ (-γ) * M ^ (-γ)) := by ring
    calc ‖g a - g b‖ ≤ Cs * ‖a - b‖ := hmv
      _ ≤ Cs * d := mul_le_mul_of_nonneg_left hab' (by positivity)
      _ ≤ KA * (m ^ (-γ) * M ^ (-γ)) * d := by
          rw [mul_comm Cs d, mul_comm _ d]
          refine mul_le_mul_of_nonneg_left ?_ hd0
          simp only [Cs, KA]
          calc B₁ * ((m / 2) ^ (s - 1) + (2 * R) ^ (s - 1))
              ≤ B₁ * ((2 ^ (1 - s) * R ^ (s + n) + (2 * R) ^ (s - 1) * R ^ ((n : ℝ) + 1)) *
                  m ^ (-((n : ℝ) + 1))) := by
                gcongr
                rw [add_mul]
                exact add_le_add hm1 hm2
            _ ≤ B₁ * ((2 ^ (1 - s) * R ^ (s + n) + (2 * R) ^ (s - 1) * R ^ ((n : ℝ) + 1)) *
                  (2 ^ γ * (m ^ (-γ) * M ^ (-γ)))) := by gcongr
            _ = _ := by ring
      _ ≤ (KA + KB) * d * (m ^ (-γ) * M ^ (-γ) + m ^ (-((n : ℝ) + 1 / 2)) * M ^ (-(1 / 2 : ℝ))) := by
          have : 0 ≤ KB := by positivity
          nlinarith [mul_nonneg (mul_nonneg this hd0) hT1, mul_nonneg (mul_nonneg (by positivity : (0:ℝ) ≤ KA + KB) hd0) hT2]
  · -- `|a − b| > |a|/2`: `|g(a)| + |g(b)| ≤ 2 C₀ R^{s+n} m^{−n}` and `m^{−n} ≤ √6 d T₂`
    have hb : b ≠ 0 := fun h0 => by
      have : euclideanNorm (0 : EuclideanPoint (n + 1)) = 0 := by
        simp [euclideanNorm, euclideanNormSq]
      rw [← h0] at this
      exact hM.ne' this
    have hsn : 0 ≤ s + n := by linarith
    have hms : m ^ s ≤ R ^ (s + n) * m ^ (-(n : ℝ)) := by
      have : m ^ s = m ^ (s + n) * m ^ (-(n : ℝ)) := by rw [← Real.rpow_add hm]; ring_nf
      rw [this]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hm.le hmR hsn) (by positivity)
    have hMs : M ^ s ≤ R ^ (s + n) * m ^ (-(n : ℝ)) := by
      rcases le_or_gt s 0 with hs0 | hs0
      · exact (Real.rpow_le_rpow_of_nonpos hm hab hs0).trans hms
      · have h1 : M ^ s ≤ R ^ s := Real.rpow_le_rpow hM.le hbR hs0.le
        have h2 : R ^ s = R ^ (s + n) * R ^ (-(n : ℝ)) := by
          rw [← Real.rpow_add hR0]; ring_nf
        have h3 : R ^ (-(n : ℝ)) ≤ m ^ (-(n : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos hm hmR (by simp)
        calc M ^ s ≤ R ^ (s + n) * R ^ (-(n : ℝ)) := h1.trans h2.le
          _ ≤ R ^ (s + n) * m ^ (-(n : ℝ)) :=
            mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg hR0.le _)
    have hsum : ‖g a - g b‖ ≤ C₀ * (2 * R ^ (s + n) + R ^ (s + n)) * m ^ (-(n : ℝ)) := by
      calc ‖g a - g b‖ ≤ ‖g a‖ + ‖g b‖ := norm_sub_le _ _
        _ ≤ C₀ * m ^ s + C₀ * M ^ s := add_le_add (hg a ha) (hg b hb)
        _ ≤ C₀ * (R ^ (s + n) * m ^ (-(n : ℝ))) + C₀ * (R ^ (s + n) * m ^ (-(n : ℝ))) := by
            gcongr
        _ ≤ C₀ * (2 * R ^ (s + n) + R ^ (s + n)) * m ^ (-(n : ℝ)) := by
            have : 0 ≤ C₀ * (R ^ (s + n) * m ^ (-(n : ℝ))) := by positivity
            nlinarith
    -- `m^{−n} ≤ √6 d m^{−(n+1/2)} M^{−1/2}`
    have hmM6 : m * M ≤ 6 * d ^ 2 := by nlinarith
    have hsq : Real.sqrt (m * M) ≤ Real.sqrt 6 * d := by
      rw [show Real.sqrt 6 * d = Real.sqrt (6 * d ^ 2) by
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hd0]]
      exact Real.sqrt_le_sqrt hmM6
    have hT2eq : m ^ (-((n : ℝ) + 1 / 2)) * M ^ (-(1 / 2 : ℝ)) =
        m ^ (-(n : ℝ)) / Real.sqrt (m * M) := by
      have h1 : (m * M) ^ (-(1 / 2 : ℝ)) = (Real.sqrt (m * M))⁻¹ := by
        rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow]
      rw [show -((n : ℝ) + 1 / 2) = -(n : ℝ) + -(1 / 2 : ℝ) by ring, Real.rpow_add hm, mul_assoc,
        ← Real.mul_rpow hm.le hM.le, h1, div_eq_mul_inv]
    have hmn : m ^ (-(n : ℝ)) ≤ Real.sqrt 6 * d * (m ^ (-((n : ℝ) + 1 / 2)) * M ^ (-(1 / 2 : ℝ))) := by
      rw [hT2eq, mul_div_assoc', le_div_iff₀ (Real.sqrt_pos.2 (by positivity)), mul_comm]
      exact mul_le_mul_of_nonneg_right hsq (by positivity)
    calc ‖g a - g b‖ ≤ C₀ * (2 * R ^ (s + n) + R ^ (s + n)) * m ^ (-(n : ℝ)) := hsum
      _ ≤ C₀ * (2 * R ^ (s + n) + R ^ (s + n)) *
            (Real.sqrt 6 * d * (m ^ (-((n : ℝ) + 1 / 2)) * M ^ (-(1 / 2 : ℝ)))) := by gcongr
      _ = KB * d * (m ^ (-((n : ℝ) + 1 / 2)) * M ^ (-(1 / 2 : ℝ))) := by simp only [KB]; ring
      _ ≤ (KA + KB) * d * (m ^ (-γ) * M ^ (-γ) + m ^ (-((n : ℝ) + 1 / 2)) * M ^ (-(1 / 2 : ℝ))) := by
          have : 0 ≤ KA := by positivity
          nlinarith [mul_nonneg (mul_nonneg this hd0) hT2,
            mul_nonneg (mul_nonneg (by positivity : (0:ℝ) ≤ KA + KB) hd0) hT1]

/-- `|u − x|^{−α} |u − y|^{−β}` is integrable on a bounded `S`, `x ≠ y`, `0 ≤ α, β < n + 1`. -/
theorem integrableOn_rpow_neg_mul_rpow_neg {S : Set (EuclideanPoint (n + 1))} {R : ℝ} {α β : ℝ}
    (hα : 0 ≤ α) (hαn : α < n + 1) (hβ : 0 ≤ β) (hβn : β < n + 1) {x y : EuclideanPoint (n + 1)}
    (hxy : x ≠ y) (hSx : S ⊆ {u | euclideanNorm (u - x) < R})
    (hSy : S ⊆ {u | euclideanNorm (u - y) < R}) (hdR : euclideanNorm (x - y) / 2 < R) :
    IntegrableOn (fun u => euclideanNorm (u - x) ^ (-α) * euclideanNorm (u - y) ^ (-β)) S := by
  have hd : 0 < euclideanNorm (x - y) :=
    (norm_pos_iff.2 (sub_ne_zero.2 hxy)).trans_le (norm_le_euclideanNorm _)
  obtain ⟨hix, -⟩ := setIntegral_profile_le hαn hβ (half_pos hd) hdR x hSx
  obtain ⟨hiy, -⟩ := setIntegral_profile_le hβn hα (half_pos hd) hdR y hSy
  refine (hix.add hiy).mono' ?_ (Eventually.of_forall fun u => ?_)
  · exact (((continuous_euclideanNorm.comp (continuous_id.sub continuous_const)).measurable.pow_const
      _).mul ((continuous_euclideanNorm.comp (continuous_id.sub continuous_const)).measurable.pow_const
      _)).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (euclideanNorm_nonneg _) _)
      (Real.rpow_nonneg (euclideanNorm_nonneg _) _))]
    exact rpow_neg_mul_rpow_neg_le (euclideanNorm_nonneg _) (euclideanNorm_nonneg _) hd
      (euclideanNorm_sub_le_add u x y) hα hβ

/-- **The kernel difference for `g_{k+1}`**, `0 < |a|, |b| ≤ R`, `R ≥ 1`:
`|g_{k+1}(a) − g_{k+1}(b)| ≤ K |a − b| (T₁ + T₂ + T₃)`, the three products of powers of `|a|` and
`|b|` with exponents summing to `−(n + 1)`. -/
theorem exists_norm_ckPolyFundamentalSolution_sub_le (k : ℕ) {R : ℝ} (hR : 1 ≤ R) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ a b : EuclideanPoint (n + 1), a ≠ 0 → b ≠ 0 → euclideanNorm a ≤ R →
      euclideanNorm b ≤ R →
      ‖𝔈 n (ckPolyFundamentalSolution n k a) - 𝔈 n (ckPolyFundamentalSolution n k b)‖ ≤
        K * euclideanNorm (a - b) *
          (euclideanNorm a ^ (-(((n : ℝ) + 1) / 2)) * euclideanNorm b ^ (-(((n : ℝ) + 1) / 2)) +
            euclideanNorm a ^ (-((n : ℝ) + 1 / 2)) * euclideanNorm b ^ (-(1 / 2 : ℝ)) +
            euclideanNorm a ^ (-(1 / 2 : ℝ)) * euclideanNorm b ^ (-((n : ℝ) + 1 / 2))) := by
  set g := fun z : EuclideanPoint (n + 1) => 𝔈 n (ckPolyFundamentalSolution n k z)
  obtain ⟨C₀, hC₀, hC⟩ := exists_norm_ckPolyFundamentalSolution_le (n := n) k
  obtain ⟨B₁, hB₁, hB⟩ := exists_norm_iteratedFDeriv_ckPolyFundamentalSolution_le (n := n) k 1
  have hgd : ∀ z, z ≠ 0 → DifferentiableAt ℝ g z := fun z hz =>
    ((contDiffOn_ckPolyFundamentalSolution (n := n) k).contDiffAt
      (isOpen_ne.mem_nhds hz)).differentiableAt (by simp)
  have hDg : ∀ z, z ≠ 0 → ‖fderiv ℝ g z‖ ≤ B₁ * euclideanNorm z ^ (((k : ℝ) - n) - 1) :=
    fun z hz => by
      rw [← norm_iteratedFDeriv_one]
      have := hB z hz
      simpa using this
  obtain ⟨K, hK, hKab⟩ := exists_norm_sub_le_of_homogeneous_bounds (g := g) (s := (k : ℝ) - n)
    (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]) hR hC₀ hB₁ hgd (fun z _ => hC z) hDg
  refine ⟨K, hK, fun a b ha hb haR hbR => ?_⟩
  set A := euclideanNorm a
  set B := euclideanNorm b
  have hT : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → ∀ p q : ℝ, 0 ≤ u ^ p * v ^ q := fun u v hu hv p q =>
    mul_nonneg (Real.rpow_nonneg hu _) (Real.rpow_nonneg hv _)
  have hA := euclideanNorm_nonneg a
  have hB' := euclideanNorm_nonneg b
  have hd := euclideanNorm_nonneg (a - b)
  rcases le_total A B with h | h
  · refine (hKab a b ha h hbR).trans ?_
    have := hT A B hA hB' (-((n : ℝ) + 1 / 2)) (-(1 / 2 : ℝ))
    have := hT A B hA hB' (-(1 / 2 : ℝ)) (-((n : ℝ) + 1 / 2))
    have := hT A B hA hB' (-(((n : ℝ) + 1) / 2)) (-(((n : ℝ) + 1) / 2))
    exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hK hd)
  · have h1 := hKab b a hb h haR
    rw [norm_sub_rev, euclideanNorm_sub_comm] at h1
    refine h1.trans ?_
    have := hT A B hA hB' (-((n : ℝ) + 1 / 2)) (-(1 / 2 : ℝ))
    rw [mul_comm (B ^ _) (A ^ _), mul_comm (B ^ (-((n : ℝ) + 1 / 2))) (A ^ _)]
    exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hK hd)

/-- `∫_S |u − x|^{−n} du ≤ I₀` uniformly for `S ⊆ B(x, R)`, `R ≥ 1`. -/
theorem setIntegral_rpow_neg_le {R : ℝ} (hR : 1 ≤ R) (x : EuclideanPoint (n + 1))
    {S : Set (EuclideanPoint (n + 1))} (hS : S ⊆ {u | euclideanNorm (u - x) < R}) :
    IntegrableOn (fun u => euclideanNorm (u - x) ^ (-(n : ℝ))) S ∧
      ∫ u in S, euclideanNorm (u - x) ^ (-(n : ℝ)) ≤
        (sphereMeasure (n + 1)).real univ * (1 / 2 + R) := by
  obtain ⟨hi, hI⟩ := setIntegral_profile_le (α := n) (β := 0) (by linarith) le_rfl
    (by norm_num : (0 : ℝ) < 1 / 2) (by linarith) x hS
  simp only [neg_zero, Real.rpow_zero, mul_one, sub_self, zero_add, Real.rpow_one,
    div_one, one_mul] at hi hI
  refine ⟨hi, hI.trans (mul_le_mul_of_nonneg_left ?_ measureReal_nonneg)⟩
  have := setIntegral_Ioo_rpow_le_of_gt (s := 0) (by norm_num) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by linarith : (1 / 2 : ℝ) ≤ R)
  simp only [Real.rpow_zero, zero_add, Real.rpow_one, div_one] at this
  linarith

/-- **[BP82, Properties 6–7]** for a density `ρ` a.e. bounded by `B` and vanishing off the compact
`S`, `R` bounding the distances in `S`: `|Φ_S(x)| ≤ M B` on `S`, and
`|Φ_S(x) − Φ_S(y)| ≤ M₁ B |x − y| log(2R/|x − y|)` for `x ≠ y` in `S`. -/
theorem exists_norm_ckNewtonianPotential_le_and_sub_le (k : ℕ) {S : Set (EuclideanPoint (n + 1))}
    (hS : IsCompact S) {R : ℝ} (hR : ∀ x ∈ S, ∀ y ∈ S, euclideanNorm (x - y) ≤ R) :
    ∃ M M₁ : ℝ, ∀ ρ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n,
      AEStronglyMeasurable (fun y => 𝔈 n (ρ y)) volume → (∀ y ∉ S, ρ y = 0) → ∀ B : ℝ,
      (∀ᵐ y, ‖𝔈 n (ρ y)‖ ≤ B) →
      (∀ x ∈ S, ‖𝔈 n (ckNewtonianPotential k ρ x)‖ ≤ M * B) ∧
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ‖𝔈 n (ckNewtonianPotential k ρ x) -
        𝔈 n (ckNewtonianPotential k ρ y)‖ ≤
          M₁ * B * euclideanNorm (x - y) * Real.log (2 * R / euclideanNorm (x - y)) := by
  set R' := max R 1
  have hR' : 1 ≤ R' := le_max_right _ _
  set R'' := R' + 1
  have hSb : ∀ x ∈ S, S ⊆ {u | euclideanNorm (u - x) < R''} := fun x hx u hu =>
    (hR u hu x hx).trans_lt (by simp only [R'', R']; linarith [le_max_left R 1])
  set Lm := cliffordMulCoord n
  set σ := (sphereMeasure (n + 1)).real univ
  have hσ : 0 ≤ σ := measureReal_nonneg
  obtain ⟨C₀, hC₀, hC⟩ := exists_norm_ckPolyFundamentalSolution_le (n := n) k
  -- `|g_{k+1}(z)| ≤ C₀ R''^k |z|^{−n}` for `0 < |z| ≤ R''`
  have hG : ∀ z : EuclideanPoint (n + 1), z ≠ 0 → euclideanNorm z ≤ R'' →
      ‖𝔈 n (ckPolyFundamentalSolution n k z)‖ ≤ C₀ * R'' ^ (k : ℝ) * euclideanNorm z ^ (-(n : ℝ)) :=
    fun z hz hzR => by
      have hzp : 0 < euclideanNorm z := (norm_pos_iff.2 hz).trans_le (norm_le_euclideanNorm z)
      refine (hC z).trans ?_
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hC₀
      rw [show ((k : ℝ) - n) = (k : ℝ) + (-(n : ℝ)) by ring, Real.rpow_add hzp]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hzp.le hzR (Nat.cast_nonneg k))
        (Real.rpow_nonneg hzp.le _)
  obtain ⟨K, hK, hKab⟩ := exists_norm_ckPolyFundamentalSolution_sub_le (n := n) k
    (show 1 ≤ R'' by simp only [R'']; linarith)
  set γ : ℝ := ((n : ℝ) + 1) / 2
  have hγ0 : 0 < γ := by positivity
  have hγn : γ < n + 1 := by simp only [γ]; linarith
  obtain ⟨M₁', C₁', h₁⟩ := exists_setIntegral_rpow_neg_mul_rpow_neg_le hS hγ0 hγn hγ0 hγn
  obtain ⟨M₂', C₂', h₂⟩ := exists_setIntegral_rpow_neg_mul_rpow_neg_le hS
    (by positivity : (0 : ℝ) < n + 1 / 2) (by linarith) (by norm_num : (0 : ℝ) < 1 / 2)
    (by linarith)
  obtain ⟨M₃', C₃', h₃⟩ := exists_setIntegral_rpow_neg_mul_rpow_neg_le hS
    (by norm_num : (0 : ℝ) < 1 / 2) (by linarith) (by positivity : (0 : ℝ) < n + 1 / 2)
    (by linarith)
  set sM := max M₁' 0 + max M₂' 0 + max M₃' 0
  set sC := max C₁' 0 + max C₂' 0 + max C₃' 0
  set L := (sM + sC * |Real.log (2 * R)|) / Real.log 2 + sC
  refine ⟨‖Lm‖ * (C₀ * R'' ^ (k : ℝ)) * (σ * (1 / 2 + R'')), ‖Lm‖ * K * L,
    fun ρ hρm hρS B hB => ?_⟩
  have hR''1 : 1 ≤ R'' := by simp only [R'']; linarith
  have hSm : MeasurableSet S := hS.isClosed.measurableSet
  -- `B ≥ 0`
  have : (ae (volume : Measure (EuclideanPoint (n + 1)))).NeBot := ae_neBot.2 (NeZero.ne _)
  obtain ⟨y₀, hy₀⟩ := hB.exists
  have hB0 : 0 ≤ B := (norm_nonneg _).trans hy₀
  have hm : ∀ x, AEStronglyMeasurable
      (fun u => 𝔈 n (ckPolyFundamentalSolution n k (x - u) * ρ u)) volume := fun x => by
    simp_rw [← cliffordMulCoord_apply]
    exact Lm.continuous₂.comp_aestronglyMeasurable₂ ((measurable_ckPolyFundamentalSolution k).comp
      (measurable_const.sub measurable_id)).aestronglyMeasurable hρm
  -- the majorant of the integrand
  have hmaj : ∀ x ∈ S, Integrable (fun u => ‖Lm‖ * (C₀ * R'' ^ (k : ℝ)) * B *
      S.indicator (fun u => euclideanNorm (u - x) ^ (-(n : ℝ))) u) ∧
      ∀ᵐ u, ‖𝔈 n (ckPolyFundamentalSolution n k (x - u) * ρ u)‖ ≤ ‖Lm‖ * (C₀ * R'' ^ (k : ℝ)) * B *
        S.indicator (fun u => euclideanNorm (u - x) ^ (-(n : ℝ))) u := by
    intro x hx
    obtain ⟨hi, -⟩ := setIntegral_rpow_neg_le hR''1 x (hSb x hx)
    refine ⟨((integrable_indicator_iff hSm).2 hi).const_mul _, ?_⟩
    have hne : ∀ᵐ u : EuclideanPoint (n + 1), u ≠ x := by rw [ae_iff]; simp
    filter_upwards [hB, hne] with u hu hux
    by_cases huS : u ∈ S
    · rw [indicator_of_mem huS, ← cliffordMulCoord_apply]
      have hxu : x - u ≠ 0 := sub_ne_zero.2 (Ne.symm hux)
      have hxuR : euclideanNorm (x - u) ≤ R'' := by
        rw [euclideanNorm_sub_comm]; exact (hSb x hx huS).le
      calc ‖Lm (𝔈 n (ckPolyFundamentalSolution n k (x - u))) (𝔈 n (ρ u))‖
          ≤ ‖Lm‖ * ‖𝔈 n (ckPolyFundamentalSolution n k (x - u))‖ * ‖𝔈 n (ρ u)‖ :=
            Lm.le_opNorm₂ _ _
        _ ≤ ‖Lm‖ * (C₀ * R'' ^ (k : ℝ) * euclideanNorm (x - u) ^ (-(n : ℝ))) * B :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hG _ hxu hxuR) Lm.opNorm_nonneg) hu
              (norm_nonneg _) (mul_nonneg Lm.opNorm_nonneg (mul_nonneg (mul_nonneg hC₀
                (Real.rpow_nonneg (by linarith) _)) (Real.rpow_nonneg (euclideanNorm_nonneg _) _)))
        _ = _ := by rw [euclideanNorm_sub_comm]; ring
    · rw [hρS u huS, mul_zero, map_zero, norm_zero, indicator_of_notMem huS, mul_zero]
  refine ⟨fun x hx => ?_, fun x hx y hy hxy => ?_⟩
  · obtain ⟨hint, hle⟩ := hmaj x hx
    obtain ⟨-, hI⟩ := setIntegral_rpow_neg_le hR''1 x (hSb x hx)
    rw [coords_ckNewtonianPotential]
    refine (norm_integral_le_of_norm_le hint hle).trans ?_
    rw [integral_const_mul, integral_indicator hSm]
    have h0 : 0 ≤ ‖Lm‖ * (C₀ * R'' ^ (k : ℝ)) * B :=
      mul_nonneg (mul_nonneg Lm.opNorm_nonneg (mul_nonneg hC₀ (Real.rpow_nonneg (by linarith) _))) hB0
    calc ‖Lm‖ * (C₀ * R'' ^ (k : ℝ)) * B * ∫ u in S, euclideanNorm (u - x) ^ (-(n : ℝ))
        ≤ ‖Lm‖ * (C₀ * R'' ^ (k : ℝ)) * B * (σ * (1 / 2 + R'')) :=
          mul_le_mul_of_nonneg_left hI h0
      _ = _ := by ring
  · set d := euclideanNorm (x - y)
    have hd : 0 < d := (norm_pos_iff.2 (sub_ne_zero.2 hxy)).trans_le (norm_le_euclideanNorm _)
    have hdR : d ≤ R := hR x hx y hy
    have hdR'' : d / 2 < R'' := by simp only [R'', R']; linarith [le_max_left R 1]
    obtain ⟨hix, hlex⟩ := hmaj x hx
    obtain ⟨hiy, hley⟩ := hmaj y hy
    have hfx := hix.mono' (hm x) hlex
    have hfy := hiy.mono' (hm y) hley
    rw [coords_ckNewtonianPotential, coords_ckNewtonianPotential, ← integral_sub hfx hfy]
    set T : EuclideanPoint (n + 1) → ℝ := fun u =>
      euclideanNorm (u - x) ^ (-γ) * euclideanNorm (u - y) ^ (-γ) +
        euclideanNorm (u - x) ^ (-((n : ℝ) + 1 / 2)) * euclideanNorm (u - y) ^ (-(1 / 2 : ℝ)) +
        euclideanNorm (u - x) ^ (-(1 / 2 : ℝ)) * euclideanNorm (u - y) ^ (-((n : ℝ) + 1 / 2))
    have hi1 := integrableOn_rpow_neg_mul_rpow_neg hγ0.le hγn hγ0.le hγn hxy (hSb x hx) (hSb y hy)
      hdR''
    have hi2 := integrableOn_rpow_neg_mul_rpow_neg (α := (n : ℝ) + 1 / 2) (β := 1 / 2)
      (by positivity) (by linarith) (by norm_num) (by linarith) hxy (hSb x hx) (hSb y hy) hdR''
    have hi3 := integrableOn_rpow_neg_mul_rpow_neg (α := 1 / 2) (β := (n : ℝ) + 1 / 2)
      (by norm_num) (by linarith) (by positivity) (by linarith) hxy (hSb x hx) (hSb y hy) hdR''
    have hTi : IntegrableOn T S := (hi1.add hi2).add hi3
    have hle : ∀ᵐ u, ‖𝔈 n (ckPolyFundamentalSolution n k (x - u) * ρ u) -
        𝔈 n (ckPolyFundamentalSolution n k (y - u) * ρ u)‖ ≤ ‖Lm‖ * K * d * B * S.indicator T u := by
      have hnx : ∀ᵐ u : EuclideanPoint (n + 1), u ≠ x := by rw [ae_iff]; simp
      have hny : ∀ᵐ u : EuclideanPoint (n + 1), u ≠ y := by rw [ae_iff]; simp
      filter_upwards [hB, hnx, hny] with u hu hux huy
      by_cases huS : u ∈ S
      · have hsub : ∀ A B C : EuclideanCliffordCoordinates n, Lm A C - Lm B C = Lm (A - B) C :=
          fun A B C => by simp
        rw [indicator_of_mem huS, ← cliffordMulCoord_apply, ← cliffordMulCoord_apply, hsub]
        have hxu : x - u ≠ 0 := sub_ne_zero.2 (Ne.symm hux)
        have hyu : y - u ≠ 0 := sub_ne_zero.2 (Ne.symm huy)
        have hxuR : euclideanNorm (x - u) ≤ R'' := by
          rw [euclideanNorm_sub_comm]; exact (hSb x hx huS).le
        have hyuR : euclideanNorm (y - u) ≤ R'' := by
          rw [euclideanNorm_sub_comm]; exact (hSb y hy huS).le
        have hΔ := hKab (x - u) (y - u) hxu hyu hxuR hyuR
        rw [show x - u - (y - u) = x - y by abel, euclideanNorm_sub_comm x u,
          euclideanNorm_sub_comm y u] at hΔ
        calc ‖Lm (𝔈 n (ckPolyFundamentalSolution n k (x - u)) -
              𝔈 n (ckPolyFundamentalSolution n k (y - u))) (𝔈 n (ρ u))‖
            ≤ ‖Lm‖ * ‖𝔈 n (ckPolyFundamentalSolution n k (x - u)) -
              𝔈 n (ckPolyFundamentalSolution n k (y - u))‖ * ‖𝔈 n (ρ u)‖ := Lm.le_opNorm₂ _ _
          _ ≤ ‖Lm‖ * (K * d * T u) * B := by
              have hTu : 0 ≤ T u := by
                have e := euclideanNorm_nonneg (u - x)
                have f := euclideanNorm_nonneg (u - y)
                simp only [T]
                exact add_nonneg (add_nonneg (mul_nonneg (Real.rpow_nonneg e _)
                  (Real.rpow_nonneg f _)) (mul_nonneg (Real.rpow_nonneg e _) (Real.rpow_nonneg f _)))
                  (mul_nonneg (Real.rpow_nonneg e _) (Real.rpow_nonneg f _))
              exact mul_le_mul (mul_le_mul_of_nonneg_left hΔ Lm.opNorm_nonneg) hu (norm_nonneg _)
                (mul_nonneg Lm.opNorm_nonneg (mul_nonneg (mul_nonneg hK hd.le) hTu))
          _ = _ := by ring
      · rw [hρS u huS]
        simp [indicator_of_notMem huS]
    refine (norm_integral_le_of_norm_le (((integrable_indicator_iff hSm).2 hTi).const_mul _)
      hle).trans ?_
    rw [integral_const_mul, integral_indicator hSm]
    -- `∫_S T ≤ ΣM + ΣC |log d|` by Lemma 4.10
    have hlogabs := abs_nonneg (Real.log d)
    have hIT : ∫ u in S, T u ≤ sM + sC * |Real.log d| := by
      simp only [T]
      rw [integral_add (f := fun u => euclideanNorm (u - x) ^ (-γ) * euclideanNorm (u - y) ^ (-γ) +
          euclideanNorm (u - x) ^ (-((n : ℝ) + 1 / 2)) * euclideanNorm (u - y) ^ (-(1 / 2 : ℝ)))
          (hi1.add hi2) hi3, integral_add hi1 hi2]
      have e1 := (h₁ x hx y hy hxy).2.1 (by simp only [γ]; ring)
      have e2 := (h₂ x hx y hy hxy).2.1 (by ring)
      have e3 := (h₃ x hx y hy hxy).2.1 (by ring)
      have c1 : C₁' * |Real.log d| ≤ max C₁' 0 * |Real.log d| :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) hlogabs
      have c2 : C₂' * |Real.log d| ≤ max C₂' 0 * |Real.log d| :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) hlogabs
      have c3 : C₃' * |Real.log d| ≤ max C₃' 0 * |Real.log d| :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) hlogabs
      simp only [sM, sC]
      linarith [le_max_left M₁' 0, le_max_left M₂' 0, le_max_left M₃' 0]
    -- `ΣM + ΣC |log d| ≤ L log(2R/d)`
    have hR0 : 0 < R := hd.trans_le hdR
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hℓ : Real.log 2 ≤ Real.log (2 * R / d) :=
      Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hd]; linarith)
    have habs : |Real.log d| ≤ |Real.log (2 * R)| + Real.log (2 * R / d) := by
      have h : Real.log d = Real.log (2 * R) - Real.log (2 * R / d) := by
        rw [Real.log_div (by positivity) hd.ne']; ring
      rw [h]
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg (hlog2.le.trans hℓ)]
    have hsM : 0 ≤ sM := by
      simp only [sM]; linarith [le_max_right M₁' 0, le_max_right M₂' 0, le_max_right M₃' 0]
    have hsC : 0 ≤ sC := by
      simp only [sC]; linarith [le_max_right C₁' 0, le_max_right C₂' 0, le_max_right C₃' 0]
    have hfin : sM + sC * |Real.log d| ≤ L * Real.log (2 * R / d) := by
      set ℓ := Real.log (2 * R / d)
      set c := |Real.log (2 * R)|
      have hA : 0 ≤ sM + sC * c := add_nonneg hsM (mul_nonneg hsC (abs_nonneg _))
      have hratio : sM + sC * c ≤ (sM + sC * c) / Real.log 2 * ℓ := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
        exact mul_le_mul_of_nonneg_left hℓ hA
      calc sM + sC * |Real.log d| ≤ sM + sC * (c + ℓ) := by gcongr
        _ = (sM + sC * c) + sC * ℓ := by ring
        _ ≤ (sM + sC * c) / Real.log 2 * ℓ + sC * ℓ := by linarith
        _ = L * ℓ := by simp only [L]; ring
    have h0 : 0 ≤ ‖Lm‖ * K * d * B :=
      mul_nonneg (mul_nonneg (mul_nonneg Lm.opNorm_nonneg hK) hd.le) hB0
    calc ‖Lm‖ * K * d * B * ∫ u in S, T u ≤ ‖Lm‖ * K * d * B * (sM + sC * |Real.log d|) :=
          mul_le_mul_of_nonneg_left hIT h0
      _ ≤ ‖Lm‖ * K * d * B * (L * Real.log (2 * R / d)) := mul_le_mul_of_nonneg_left hfin h0
      _ = ‖Lm‖ * K * L * B * d * Real.log (2 * R / d) := by ring

/-- **[BP82, Property 6]**: for `ρ` continuous on the compact `S` and vanishing off it,
`|Φ_S(x)| ≤ M sup_S |ρ|` on `S` and `|Φ_S(x) − Φ_S(y)| ≤ M₁ sup_S |ρ| |x − y| log(2R/|x − y|)`. -/
theorem exists_norm_ckNewtonianPotential_le_and_sub_le_of_continuousOn (k : ℕ)
    {S : Set (EuclideanPoint (n + 1))} (hS : IsCompact S) {R : ℝ}
    (hR : ∀ x ∈ S, ∀ y ∈ S, euclideanNorm (x - y) ≤ R) :
    ∃ M M₁ : ℝ, ∀ ρ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n,
      ContinuousOn (fun y => 𝔈 n (ρ y)) S → (∀ y ∉ S, ρ y = 0) → ∀ B : ℝ,
      (∀ y ∈ S, ‖𝔈 n (ρ y)‖ ≤ B) →
      (∀ x ∈ S, ‖𝔈 n (ckNewtonianPotential k ρ x)‖ ≤ M * B) ∧
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ‖𝔈 n (ckNewtonianPotential k ρ x) -
        𝔈 n (ckNewtonianPotential k ρ y)‖ ≤
          M₁ * B * euclideanNorm (x - y) * Real.log (2 * R / euclideanNorm (x - y)) := by
  obtain ⟨M, M₁, h⟩ := exists_norm_ckNewtonianPotential_le_and_sub_le k hS hR
  refine ⟨M, M₁, fun ρ hc hρS B hB => ?_⟩
  rcases S.eq_empty_or_nonempty with rfl | ⟨y₀, hy₀⟩
  · simp
  have hSm : MeasurableSet S := hS.isClosed.measurableSet
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB y₀ hy₀)
  have hind : (fun y => 𝔈 n (ρ y)) = S.indicator fun y => 𝔈 n (ρ y) := by
    funext y
    by_cases hy : y ∈ S
    · rw [indicator_of_mem hy]
    · rw [indicator_of_notMem hy, hρS y hy, map_zero]
  refine h ρ ?_ hρS B (Eventually.of_forall fun y => ?_)
  · rw [hind, aestronglyMeasurable_indicator_iff hSm]
    exact hc.aestronglyMeasurable hSm
  · by_cases hy : y ∈ S
    · exact hB y hy
    · rw [hρS y hy, map_zero, norm_zero]; exact hB0


/-! ## [BP82, Property 2 (i)] -/

/-- **[BP82, Property 2 (i)]**: for `ρ ∈ L_p`, `p ≥ 1`, with compact support, `|Φ|^r ∈ L¹_loc` for
`r ≥ p` with `r (n + 1 − (k + 1) p) < p (n + 1)`: Young's inequality against `g_{k+1}` cut off to a
ball, `g_{k+1} ∈ L_q^{loc}` for `1/p + 1/q = 1 + 1/r`. -/
theorem locallyIntegrable_norm_ckNewtonianPotential_rpow (k : ℕ) {p : ℝ} (hp : 1 ≤ p)
    {ρ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hρ : MemLp (fun y => 𝔈 n (ρ y)) (ENNReal.ofReal p)) (hρc : HasCompactSupport ρ)
    {r : ℝ} (hr : p ≤ r) (hrp : r * (n + 1 - (k + 1) * p) < p * (n + 1)) :
    LocallyIntegrable (fun x => ‖𝔈 n (ckNewtonianPotential k ρ x)‖ ^ r) := by
  have hp0 : 0 < p := by linarith
  have hr0 : 0 < r := by linarith
  -- the exponent `q`, `1/p + 1/q = 1 + 1/r`
  set q := 1 / (1 + 1 / r - 1 / p)
  have hden : 0 < 1 + 1 / r - 1 / p := by
    have : 1 / p ≤ 1 := by rw [div_le_one hp0]; exact hp
    have : 0 < 1 / r := by positivity
    linarith
  have hq1 : 1 ≤ q := by
    rw [le_div_iff₀ hden, one_mul]
    have : 1 / r ≤ 1 / p := one_div_le_one_div_of_le hp0 hr
    linarith
  have hqr : q ≤ r := by
    rw [div_le_iff₀ hden]
    have e : r * (1 + 1 / r - 1 / p) = r + 1 - r * (1 / p) := by field_simp
    have h1p : 1 / p ≤ 1 := by rw [div_le_one hp0]; exact hp
    have : r * (1 / p) ≤ r := by nlinarith
    rw [e]; linarith
  have hpqr : 1 / p + 1 / q = 1 + 1 / r := by simp only [q, one_div_one_div]; ring
  have hqk : q * (n - k) < n + 1 := by
    rw [div_mul_eq_mul_div, one_mul, div_lt_iff₀ hden]
    have h1 : (n + 1 : ℝ) * (1 + 1 / r - 1 / p) - (n - k) =
        (p * (n + 1) - r * (n + 1 - (k + 1) * p)) / (p * r) := by
      field_simp; ring
    have h2 : 0 < (p * (n + 1) - r * (n + 1 - (k + 1) * p)) / (p * r) :=
      div_pos (by linarith) (by positivity)
    linarith
  -- the supports
  obtain ⟨R₂, hR₂⟩ := hρc.isCompact.exists_bound_of_continuousOn
    continuous_euclideanNorm.continuousOn
  refine locallyIntegrable_iff.2 fun K hK => ?_
  obtain ⟨R₁, hR₁⟩ := hK.exists_bound_of_continuousOn continuous_euclideanNorm.continuousOn
  set Rt := R₁ + R₂ + 1
  set B : Set (EuclideanPoint (n + 1)) := {z | euclideanNorm z < Rt}
  have hBm : MeasurableSet B := measurableSet_lt continuous_euclideanNorm.measurable measurable_const
  set M := cliffordMulCoord n
  set g₁ : EuclideanPoint (n + 1) → ENNReal :=
    B.indicator fun z => ‖𝔈 n (ckPolyFundamentalSolution n k z)‖ₑ
  set f₁ : EuclideanPoint (n + 1) → ENNReal := fun y => ‖𝔈 n (ρ y)‖ₑ
  have hg₁m : AEMeasurable g₁ volume :=
    ((measurable_ckPolyFundamentalSolution k).eNorm.indicator hBm).aemeasurable
  have hf₁m : AEMeasurable f₁ volume := hρ.aestronglyMeasurable.eNorm
  -- `∫⁻ g₁^q < ⊤`
  have hgq : ∫⁻ z, g₁ z ^ q < ⊤ := by
    have hsub : B ⊆ euclideanClosedBall 0 Rt := fun z hz => by
      show euclideanNorm (z - 0) ≤ Rt
      rw [sub_zero]; exact (show euclideanNorm z < Rt from hz).le
    have hint : IntegrableOn (fun z => ‖𝔈 n (ckPolyFundamentalSolution n k z)‖ ^ q) B :=
      ((locallyIntegrable_norm_ckPolyFundamentalSolution_rpow k (by linarith) hqk).integrableOn_isCompact
        (isCompact_euclideanClosedBall 0 Rt)).mono_set hsub
    have e : ∫⁻ z, g₁ z ^ q = ∫⁻ z in B, ‖‖𝔈 n (ckPolyFundamentalSolution n k z)‖ ^ q‖ₑ := by
      rw [← lintegral_indicator hBm]
      refine lintegral_congr fun z => ?_
      simp only [g₁]
      by_cases hz : z ∈ B
      · rw [indicator_of_mem hz, indicator_of_mem hz, Real.eNorm_of_nonneg
          (Real.rpow_nonneg (norm_nonneg _) _), ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _)
          (by linarith), ofReal_norm]
      · rw [indicator_of_notMem hz, indicator_of_notMem hz, ENNReal.zero_rpow_of_pos (by linarith)]
    rw [e]
    exact hint.2
  -- `∫⁻ f₁^p < ⊤`
  have hfp : ∫⁻ y, f₁ y ^ p < ⊤ := by
    have h := lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top (by simp; linarith) (by simp)
      hρ.eLpNorm_lt_top
    rwa [ENNReal.toReal_ofReal hp0.le] at h
  -- the pointwise bound on `K`
  have hpt : ∀ x ∈ K, ‖𝔈 n (ckNewtonianPotential k ρ x)‖ₑ ≤ ‖M‖ₑ * ∫⁻ y, f₁ y * g₁ (x - y) := by
    intro x hx
    rw [coords_ckNewtonianPotential]
    refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
    rw [← lintegral_const_mul' _ _ eNorm_ne_top]
    refine lintegral_mono fun y => ?_
    by_cases hy : ρ y = 0
    · simp [hy]
    · have hys : y ∈ tsupport ρ := subset_tsupport _ hy
      have hxy : x - y ∈ B := by
        have h1 := hR₁ x hx
        have h2 := hR₂ y hys
        rw [Real.norm_eq_abs, abs_of_nonneg (euclideanNorm_nonneg _)] at h1 h2
        have h3 := euclideanNorm_sub_le_add 0 x y
        rw [euclideanNorm_sub_comm 0 x, euclideanNorm_sub_comm 0 y, sub_zero, sub_zero] at h3
        show euclideanNorm (x - y) < Rt
        simp only [Rt]; linarith
      simp only [g₁]
      rw [indicator_of_mem hxy, ← cliffordMulCoord_apply]
      calc ‖M (𝔈 n (ckPolyFundamentalSolution n k (x - y))) (𝔈 n (ρ y))‖ₑ
          ≤ ‖M‖ₑ * ‖𝔈 n (ckPolyFundamentalSolution n k (x - y))‖ₑ * ‖𝔈 n (ρ y)‖ₑ :=
            M.le_opENorm₂ _ _
        _ = ‖M‖ₑ * (f₁ y * ‖𝔈 n (ckPolyFundamentalSolution n k (x - y))‖ₑ) := by
            simp only [f₁]; ring
  -- Young
  have hY := ClassicalAnalysis.lintegral_convolution_rpow_le (μ := volume) hf₁m hg₁m hp hq1 hr hqr
    hpqr
  -- `‖Φ‖^r` integrable on `K`
  have hΦm : AEStronglyMeasurable (fun x => 𝔈 n (ckNewtonianPotential k ρ x)) volume := by
    have hF : AEStronglyMeasurable (Function.uncurry fun x y =>
        𝔈 n (ckPolyFundamentalSolution n k (x - y) * ρ y)) (volume.prod volume) := by
      simp_rw [Function.uncurry_def, ← cliffordMulCoord_apply]
      exact M.continuous₂.comp_aestronglyMeasurable₂
        (((measurable_ckPolyFundamentalSolution k).comp
          (measurable_fst.sub measurable_snd)).aestronglyMeasurable)
        (hρ.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
    simp_rw [coords_ckNewtonianPotential]
    exact hF.integral_prod_right'
  refine ⟨(hΦm.norm.aemeasurable.pow_const r).aestronglyMeasurable.restrict, ?_⟩
  have hfin : ∫⁻ x in K, ‖‖𝔈 n (ckNewtonianPotential k ρ x)‖ ^ r‖ₑ ≤
      ‖M‖ₑ ^ r * ((∫⁻ y, f₁ y ^ p) ^ (r / p) * (∫⁻ z, g₁ z ^ q) ^ (r / q)) := by
    calc ∫⁻ x in K, ‖‖𝔈 n (ckNewtonianPotential k ρ x)‖ ^ r‖ₑ
        = ∫⁻ x in K, ‖𝔈 n (ckNewtonianPotential k ρ x)‖ₑ ^ r := by
          refine lintegral_congr fun x => ?_
          rw [Real.eNorm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
            ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr0.le, ofReal_norm]
      _ ≤ ∫⁻ x in K, (‖M‖ₑ * ∫⁻ y, f₁ y * g₁ (x - y)) ^ r :=
          setLIntegral_mono' hK.measurableSet fun x hx => ENNReal.rpow_le_rpow (hpt x hx) hr0.le
      _ ≤ ∫⁻ x, (‖M‖ₑ * ∫⁻ y, f₁ y * g₁ (x - y)) ^ r := setLIntegral_le_lintegral _ _
      _ = ‖M‖ₑ ^ r * ∫⁻ x, (∫⁻ y, f₁ y * g₁ (x - y)) ^ r := by
          simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hr0.le]
          rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hr0.le eNorm_ne_top)]
      _ ≤ _ := by gcongr
  refine hfin.trans_lt (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hr0.le eNorm_ne_top)
    (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity) hfp.ne)
      (ENNReal.rpow_lt_top_of_nonneg (by positivity) hgq.ne)))


/-! ## [BP82, Property 5] -/

/-- **The kernel difference with the split `|a|^{−n} |b|^{−1}`**: for `g` differentiable off `0` with
`|g(z)| ≤ C₀|z|^s`, `|Dg(z)| ≤ B₁|z|^{s−1}`, `s ≥ −n`, and `0 < |a| ≤ |b| ≤ R`,
`|g(a) − g(b)| ≤ K |a − b| |a|^{−n} |b|^{−1}`. -/
theorem exists_norm_sub_le_of_homogeneous_bounds' {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {g : EuclideanPoint (n + 1) → F} {s C₀ B₁ R : ℝ} (hs : -(n : ℝ) ≤ s)
    (hR : 1 ≤ R) (hC₀ : 0 ≤ C₀) (hB₁ : 0 ≤ B₁)
    (hgd : ∀ z, z ≠ 0 → DifferentiableAt ℝ g z)
    (hg : ∀ z, z ≠ 0 → ‖g z‖ ≤ C₀ * euclideanNorm z ^ s)
    (hDg : ∀ z, z ≠ 0 → ‖fderiv ℝ g z‖ ≤ B₁ * euclideanNorm z ^ (s - 1)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ a b : EuclideanPoint (n + 1), a ≠ 0 →
      euclideanNorm a ≤ euclideanNorm b → euclideanNorm b ≤ R →
      ‖g a - g b‖ ≤ K * euclideanNorm (a - b) *
        (euclideanNorm a ^ (-(n : ℝ)) * euclideanNorm b ^ (-1 : ℝ)) := by
  set KA := B₁ * (2 ^ (1 - s) * R ^ (s + n) + (2 * R) ^ (s - 1) * R ^ ((n : ℝ) + 1)) * 2
  set KB := C₀ * (2 * R ^ (s + n)) * 3
  refine ⟨KA + KB, by positivity, fun a b ha hab hbR => ?_⟩
  set m := euclideanNorm a
  set M := euclideanNorm b
  set d := euclideanNorm (a - b)
  have hm : 0 < m := (norm_pos_iff.2 ha).trans_le (norm_le_euclideanNorm a)
  have hM : 0 < M := hm.trans_le hab
  have hd0 : 0 ≤ d := euclideanNorm_nonneg _
  have hmR : m ≤ R := hab.trans hbR
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have hT : 0 ≤ m ^ (-(n : ℝ)) * M ^ (-1 : ℝ) := by positivity
  have hMle : M ≤ m + d := by
    have := euclideanNorm_add_le a (b - a)
    rw [add_sub_cancel, euclideanNorm_sub_comm b a] at this
    exact this
  -- `m^{−(n+1)} = m^{−n} m^{−1}`
  have hsplit : m ^ (-((n : ℝ) + 1)) = m ^ (-(n : ℝ)) * m ^ (-1 : ℝ) := by
    rw [← Real.rpow_add hm]; ring_nf
  rcases le_or_gt d (m / 2) with hdm | hdm
  · have hseg : ∀ z ∈ segment ℝ a b, m / 2 ≤ euclideanNorm z ∧ euclideanNorm z ≤ 2 * R := by
      intro z hz
      obtain ⟨h1, h2⟩ := euclideanNorm_mem_segment hz
      exact ⟨by linarith, by linarith⟩
    have hz0 : ∀ z ∈ segment ℝ a b, z ≠ 0 := fun z hz h0 => by
      have := (hseg z hz).1
      rw [h0] at this
      have : euclideanNorm (0 : EuclideanPoint (n + 1)) = 0 := by
        simp [euclideanNorm, euclideanNormSq]
      linarith
    set Cs := B₁ * ((m / 2) ^ (s - 1) + (2 * R) ^ (s - 1))
    have hbound : ∀ z ∈ segment ℝ a b, ‖fderiv ℝ g z‖ ≤ Cs := fun z hz => by
      refine (hDg z (hz0 z hz)).trans (mul_le_mul_of_nonneg_left ?_ hB₁)
      obtain ⟨h1, h2⟩ := hseg z hz
      have hzpos : 0 < euclideanNorm z := (half_pos hm).trans_le h1
      rcases le_or_gt (s - 1) 0 with hs1 | hs1
      · have := Real.rpow_le_rpow_of_nonpos (half_pos hm) h1 hs1
        linarith [Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ 2 * R) (s - 1)]
      · have := Real.rpow_le_rpow hzpos.le h2 hs1.le
        linarith [Real.rpow_nonneg (half_pos hm).le (s - 1)]
    have hmv := (convex_segment a b).norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => hgd z (hz0 z hz)) hbound (right_mem_segment ℝ a b) (left_mem_segment ℝ a b)
    have hab' : ‖a - b‖ ≤ d := norm_le_euclideanNorm _
    have hMm : M ≤ 2 * m := by linarith
    have hm1 : (m / 2) ^ (s - 1) ≤ 2 ^ (1 - s) * R ^ (s + n) * m ^ (-((n : ℝ) + 1)) := by
      rw [Real.div_rpow hm.le (by norm_num), div_eq_mul_inv, ← Real.rpow_neg (by norm_num),
        neg_sub, mul_comm (m ^ (s - 1))]
      rw [mul_assoc]
      gcongr
      rw [show s - 1 = (s + n) + (-((n : ℝ) + 1)) by ring, Real.rpow_add hm]
      gcongr
      linarith
    have hm2 : (2 * R) ^ (s - 1) ≤ (2 * R) ^ (s - 1) * R ^ ((n : ℝ) + 1) * m ^ (-((n : ℝ) + 1)) := by
      rw [mul_assoc]
      refine le_mul_of_one_le_right (Real.rpow_nonneg (by linarith) _) ?_
      rw [Real.rpow_neg hm.le, ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos hm _)]
      exact Real.rpow_le_rpow hm.le hmR (by positivity)
    have hkey : m ^ (-(1 : ℝ)) ≤ 2 * M ^ (-(1 : ℝ)) := by
      rw [Real.rpow_neg_one, Real.rpow_neg_one, ← div_eq_mul_inv, le_div_iff₀ hM]
      rw [inv_mul_le_iff₀ hm]; linarith
    have hmM : m ^ (-((n : ℝ) + 1)) ≤ 2 * (m ^ (-(n : ℝ)) * M ^ (-1 : ℝ)) := by
      rw [hsplit]
      calc m ^ (-(n : ℝ)) * m ^ (-1 : ℝ) ≤ m ^ (-(n : ℝ)) * (2 * M ^ (-1 : ℝ)) :=
            mul_le_mul_of_nonneg_left hkey (by positivity)
        _ = 2 * (m ^ (-(n : ℝ)) * M ^ (-1 : ℝ)) := by ring
    calc ‖g a - g b‖ ≤ Cs * ‖a - b‖ := hmv
      _ ≤ Cs * d := mul_le_mul_of_nonneg_left hab' (by positivity)
      _ ≤ KA * (m ^ (-(n : ℝ)) * M ^ (-1 : ℝ)) * d := by
          rw [mul_comm Cs d, mul_comm _ d]
          refine mul_le_mul_of_nonneg_left ?_ hd0
          simp only [Cs, KA]
          calc B₁ * ((m / 2) ^ (s - 1) + (2 * R) ^ (s - 1))
              ≤ B₁ * ((2 ^ (1 - s) * R ^ (s + n) + (2 * R) ^ (s - 1) * R ^ ((n : ℝ) + 1)) *
                  m ^ (-((n : ℝ) + 1))) := by
                gcongr
                rw [add_mul]
                exact add_le_add hm1 hm2
            _ ≤ B₁ * ((2 ^ (1 - s) * R ^ (s + n) + (2 * R) ^ (s - 1) * R ^ ((n : ℝ) + 1)) *
                  (2 * (m ^ (-(n : ℝ)) * M ^ (-1 : ℝ)))) := by gcongr
            _ = _ := by ring
      _ ≤ (KA + KB) * d * (m ^ (-(n : ℝ)) * M ^ (-1 : ℝ)) := by
          have : 0 ≤ KB := by positivity
          nlinarith [mul_nonneg (mul_nonneg this hd0) hT]
  · have hb : b ≠ 0 := fun h0 => by
      have : euclideanNorm (0 : EuclideanPoint (n + 1)) = 0 := by
        simp [euclideanNorm, euclideanNormSq]
      rw [← h0] at this
      exact hM.ne' this
    have hsn : 0 ≤ s + n := by linarith
    have hms : m ^ s ≤ R ^ (s + n) * m ^ (-(n : ℝ)) := by
      have : m ^ s = m ^ (s + n) * m ^ (-(n : ℝ)) := by rw [← Real.rpow_add hm]; ring_nf
      rw [this]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hm.le hmR hsn) (by positivity)
    have hMs : M ^ s ≤ R ^ (s + n) * m ^ (-(n : ℝ)) := by
      rcases le_or_gt s 0 with hs0 | hs0
      · exact (Real.rpow_le_rpow_of_nonpos hm hab hs0).trans hms
      · have h1 : M ^ s ≤ R ^ s := Real.rpow_le_rpow hM.le hbR hs0.le
        have h2 : R ^ s = R ^ (s + n) * R ^ (-(n : ℝ)) := by
          rw [← Real.rpow_add hR0]; ring_nf
        have h3 : R ^ (-(n : ℝ)) ≤ m ^ (-(n : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos hm hmR (by simp)
        calc M ^ s ≤ R ^ (s + n) * R ^ (-(n : ℝ)) := h1.trans h2.le
          _ ≤ R ^ (s + n) * m ^ (-(n : ℝ)) :=
            mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg hR0.le _)
    have hsum : ‖g a - g b‖ ≤ C₀ * (2 * R ^ (s + n)) * m ^ (-(n : ℝ)) := by
      calc ‖g a - g b‖ ≤ ‖g a‖ + ‖g b‖ := norm_sub_le _ _
        _ ≤ C₀ * m ^ s + C₀ * M ^ s := add_le_add (hg a ha) (hg b hb)
        _ ≤ C₀ * (R ^ (s + n) * m ^ (-(n : ℝ))) + C₀ * (R ^ (s + n) * m ^ (-(n : ℝ))) := by
            gcongr
        _ = C₀ * (2 * R ^ (s + n)) * m ^ (-(n : ℝ)) := by ring
    -- `1 ≤ 3 d M^{−1}`
    have hM3 : M < 3 * d := by linarith
    have hone : 1 ≤ 3 * d * M ^ (-1 : ℝ) := by
      rw [Real.rpow_neg_one, ← div_eq_mul_inv, le_div_iff₀ hM]; linarith
    calc ‖g a - g b‖ ≤ C₀ * (2 * R ^ (s + n)) * m ^ (-(n : ℝ)) := hsum
      _ ≤ C₀ * (2 * R ^ (s + n)) * m ^ (-(n : ℝ)) * (3 * d * M ^ (-1 : ℝ)) :=
          le_mul_of_one_le_right (by positivity) hone
      _ = KB * d * (m ^ (-(n : ℝ)) * M ^ (-1 : ℝ)) := by simp only [KB]; ring
      _ ≤ (KA + KB) * d * (m ^ (-(n : ℝ)) * M ^ (-1 : ℝ)) := by
          have : 0 ≤ KA := by positivity
          nlinarith [mul_nonneg (mul_nonneg this hd0) hT]

/-- **The kernel difference for `s = −n`**, without a bound on `|a|, |b|`: for `g` differentiable off
`0` with `|g(z)| ≤ C₀|z|^{−n}` and `|Dg(z)| ≤ B₁|z|^{−n−1}`, and `0 < |a| ≤ |b|`,
`|g(a) − g(b)| ≤ K |a − b| |a|^{−n} |b|^{−1}`. -/
theorem exists_norm_sub_le_of_homogeneous_neg {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {g : EuclideanPoint (n + 1) → F} {C₀ B₁ : ℝ} (hC₀ : 0 ≤ C₀) (hB₁ : 0 ≤ B₁)
    (hgd : ∀ z, z ≠ 0 → DifferentiableAt ℝ g z)
    (hg : ∀ z, z ≠ 0 → ‖g z‖ ≤ C₀ * euclideanNorm z ^ (-(n : ℝ)))
    (hDg : ∀ z, z ≠ 0 → ‖fderiv ℝ g z‖ ≤ B₁ * euclideanNorm z ^ (-(n : ℝ) - 1)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ a b : EuclideanPoint (n + 1), a ≠ 0 →
      euclideanNorm a ≤ euclideanNorm b →
      ‖g a - g b‖ ≤ K * euclideanNorm (a - b) *
        (euclideanNorm a ^ (-(n : ℝ)) * euclideanNorm b ^ (-1 : ℝ)) := by
  set KA := B₁ * 2 ^ ((n : ℝ) + 1) * 2
  set KB := C₀ * 2 * 3
  refine ⟨KA + KB, by positivity, fun a b ha hab => ?_⟩
  set m := euclideanNorm a
  set M := euclideanNorm b
  set d := euclideanNorm (a - b)
  have hm : 0 < m := (norm_pos_iff.2 ha).trans_le (norm_le_euclideanNorm a)
  have hM : 0 < M := hm.trans_le hab
  have hd0 : 0 ≤ d := euclideanNorm_nonneg _
  have hT : 0 ≤ m ^ (-(n : ℝ)) * M ^ (-1 : ℝ) := by positivity
  have hMle : M ≤ m + d := by
    have := euclideanNorm_add_le a (b - a)
    rw [add_sub_cancel, euclideanNorm_sub_comm b a] at this
    exact this
  have hsplit : m ^ (-(n : ℝ) - 1) = m ^ (-(n : ℝ)) * m ^ (-1 : ℝ) := by
    rw [← Real.rpow_add hm]; ring_nf
  rcases le_or_gt d (m / 2) with hdm | hdm
  · have hseg : ∀ z ∈ segment ℝ a b, m / 2 ≤ euclideanNorm z := fun z hz => by
      obtain ⟨h1, -⟩ := euclideanNorm_mem_segment hz
      linarith
    have hz0 : ∀ z ∈ segment ℝ a b, z ≠ 0 := fun z hz h0 => by
      have := hseg z hz
      rw [h0] at this
      have : euclideanNorm (0 : EuclideanPoint (n + 1)) = 0 := by
        simp [euclideanNorm, euclideanNormSq]
      linarith
    set Cs := B₁ * (m / 2) ^ (-(n : ℝ) - 1)
    have hbound : ∀ z ∈ segment ℝ a b, ‖fderiv ℝ g z‖ ≤ Cs := fun z hz =>
      (hDg z (hz0 z hz)).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (half_pos hm) (hseg z hz) (by linarith)) hB₁)
    have hmv := (convex_segment a b).norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => hgd z (hz0 z hz)) hbound (right_mem_segment ℝ a b) (left_mem_segment ℝ a b)
    have hab' : ‖a - b‖ ≤ d := norm_le_euclideanNorm _
    have hMm : M ≤ 2 * m := by linarith
    have hkey : m ^ (-(1 : ℝ)) ≤ 2 * M ^ (-(1 : ℝ)) := by
      rw [Real.rpow_neg_one, Real.rpow_neg_one, ← div_eq_mul_inv, le_div_iff₀ hM]
      rw [inv_mul_le_iff₀ hm]; linarith
    have hCs : Cs ≤ KA * (m ^ (-(n : ℝ)) * M ^ (-1 : ℝ)) := by
      simp only [Cs, KA]
      rw [Real.div_rpow hm.le (by norm_num), div_eq_mul_inv, ← Real.rpow_neg (by norm_num),
        hsplit, neg_sub, sub_neg_eq_add]
      have h2 : (0 : ℝ) ≤ 2 ^ (1 + (n : ℝ)) := by positivity
      calc B₁ * (m ^ (-(n : ℝ)) * m ^ (-1 : ℝ) * 2 ^ (1 + (n : ℝ)))
          ≤ B₁ * (m ^ (-(n : ℝ)) * (2 * M ^ (-1 : ℝ)) * 2 ^ (1 + (n : ℝ))) := by
            gcongr
        _ = B₁ * 2 ^ ((n : ℝ) + 1) * 2 * (m ^ (-(n : ℝ)) * M ^ (-1 : ℝ)) := by
            rw [add_comm (1 : ℝ)]; ring
    calc ‖g a - g b‖ ≤ Cs * ‖a - b‖ := hmv
      _ ≤ Cs * d := mul_le_mul_of_nonneg_left hab' (by positivity)
      _ ≤ KA * (m ^ (-(n : ℝ)) * M ^ (-1 : ℝ)) * d := mul_le_mul_of_nonneg_right hCs hd0
      _ ≤ (KA + KB) * d * (m ^ (-(n : ℝ)) * M ^ (-1 : ℝ)) := by
          have : 0 ≤ KB := by positivity
          nlinarith [mul_nonneg (mul_nonneg this hd0) hT]
  · have hb : b ≠ 0 := fun h0 => by
      have : euclideanNorm (0 : EuclideanPoint (n + 1)) = 0 := by
        simp [euclideanNorm, euclideanNormSq]
      rw [← h0] at this
      exact hM.ne' this
    have hMs : M ^ (-(n : ℝ)) ≤ m ^ (-(n : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hm hab (by simp)
    have hsum : ‖g a - g b‖ ≤ C₀ * 2 * m ^ (-(n : ℝ)) := by
      calc ‖g a - g b‖ ≤ ‖g a‖ + ‖g b‖ := norm_sub_le _ _
        _ ≤ C₀ * m ^ (-(n : ℝ)) + C₀ * M ^ (-(n : ℝ)) := add_le_add (hg a ha) (hg b hb)
        _ ≤ C₀ * m ^ (-(n : ℝ)) + C₀ * m ^ (-(n : ℝ)) := by gcongr
        _ = C₀ * 2 * m ^ (-(n : ℝ)) := by ring
    have hone : 1 ≤ 3 * d * M ^ (-1 : ℝ) := by
      rw [Real.rpow_neg_one, ← div_eq_mul_inv, le_div_iff₀ hM]; linarith
    calc ‖g a - g b‖ ≤ C₀ * 2 * m ^ (-(n : ℝ)) := hsum
      _ ≤ C₀ * 2 * m ^ (-(n : ℝ)) * (3 * d * M ^ (-1 : ℝ)) :=
          le_mul_of_one_le_right (by positivity) hone
      _ = KB * d * (m ^ (-(n : ℝ)) * M ^ (-1 : ℝ)) := by simp only [KB]; ring
      _ ≤ (KA + KB) * d * (m ^ (-(n : ℝ)) * M ^ (-1 : ℝ)) := by
          have : 0 ≤ KA := by positivity
          nlinarith [mul_nonneg (mul_nonneg this hd0) hT]

/-- `|a| ≤ |b|` gives `|a|^{−n} |b|^{−1} ≤ |a|^{−n} max(|a|, |a − b|/2)^{−1}`. -/
theorem rpow_neg_mul_rpow_neg_one_le_profile {a b : EuclideanPoint (n + 1)} (ha : a ≠ 0)
    (hab : euclideanNorm a ≤ euclideanNorm b) :
    euclideanNorm a ^ (-(n : ℝ)) * euclideanNorm b ^ (-1 : ℝ) ≤
      euclideanNorm a ^ (-(n : ℝ)) * max (euclideanNorm a) (euclideanNorm (a - b) / 2) ^ (-1 : ℝ) := by
  have hm : 0 < euclideanNorm a := (norm_pos_iff.2 ha).trans_le (norm_le_euclideanNorm a)
  have hdb : euclideanNorm (a - b) / 2 ≤ euclideanNorm b := by
    have h := euclideanNorm_sub_le_add 0 a b
    rw [euclideanNorm_sub_comm 0 a, euclideanNorm_sub_comm 0 b, sub_zero, sub_zero] at h
    linarith
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hm.le _)
  exact Real.rpow_le_rpow_of_nonpos (lt_max_of_lt_left hm) (max_le hab hdb) (by norm_num)

/-- **The kernel difference of `g_{k+1}` by two profiles**: for `0 < |a|, |b| ≤ R`,
`|g_{k+1}(a) − g_{k+1}(b)| ≤ K |a − b| (P(|a|) + P(|b|))`, `P(r) = r^{−n} max(r, |a − b|/2)^{−1}`. -/
theorem exists_norm_ckPolyFundamentalSolution_sub_le_profile (k : ℕ) {R : ℝ} (hR : 1 ≤ R) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ a b : EuclideanPoint (n + 1), a ≠ 0 → b ≠ 0 → euclideanNorm a ≤ R →
      euclideanNorm b ≤ R →
      ‖𝔈 n (ckPolyFundamentalSolution n k a) - 𝔈 n (ckPolyFundamentalSolution n k b)‖ ≤
        K * euclideanNorm (a - b) *
          (euclideanNorm a ^ (-(n : ℝ)) * max (euclideanNorm a) (euclideanNorm (a - b) / 2) ^ (-1 : ℝ) +
            euclideanNorm b ^ (-(n : ℝ)) *
              max (euclideanNorm b) (euclideanNorm (a - b) / 2) ^ (-1 : ℝ)) := by
  set g := fun z : EuclideanPoint (n + 1) => 𝔈 n (ckPolyFundamentalSolution n k z)
  obtain ⟨C₀, hC₀, hC⟩ := exists_norm_ckPolyFundamentalSolution_le (n := n) k
  obtain ⟨B₁, hB₁, hB⟩ := exists_norm_iteratedFDeriv_ckPolyFundamentalSolution_le (n := n) k 1
  have hgd : ∀ z, z ≠ 0 → DifferentiableAt ℝ g z := fun z hz =>
    ((contDiffOn_ckPolyFundamentalSolution (n := n) k).contDiffAt
      (isOpen_ne.mem_nhds hz)).differentiableAt (by simp)
  have hDg : ∀ z, z ≠ 0 → ‖fderiv ℝ g z‖ ≤ B₁ * euclideanNorm z ^ (((k : ℝ) - n) - 1) :=
    fun z hz => by
      rw [← norm_iteratedFDeriv_one]
      simpa using hB z hz
  obtain ⟨K, hK, hKab⟩ := exists_norm_sub_le_of_homogeneous_bounds' (g := g) (s := (k : ℝ) - n)
    (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]) hR hC₀ hB₁ hgd (fun z _ => hC z) hDg
  refine ⟨K, hK, fun a b ha hb haR hbR => ?_⟩
  have hP : ∀ z : EuclideanPoint (n + 1), 0 ≤ euclideanNorm z ^ (-(n : ℝ)) *
      max (euclideanNorm z) (euclideanNorm (a - b) / 2) ^ (-1 : ℝ) := fun z =>
    mul_nonneg (Real.rpow_nonneg (euclideanNorm_nonneg _) _)
      (Real.rpow_nonneg ((euclideanNorm_nonneg _).trans (le_max_left _ _)) _)
  have hd := euclideanNorm_nonneg (a - b)
  rcases le_total (euclideanNorm a) (euclideanNorm b) with h | h
  · refine (hKab a b ha h hbR).trans ?_
    have := rpow_neg_mul_rpow_neg_one_le_profile ha h
    have := hP b
    exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hK hd)
  · have h1 := hKab b a hb h haR
    rw [norm_sub_rev, euclideanNorm_sub_comm] at h1
    refine h1.trans ?_
    have h2 := rpow_neg_mul_rpow_neg_one_le_profile hb h
    rw [euclideanNorm_sub_comm b a] at h2
    have := hP a
    exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hK hd)

/-- **The kernel difference of `g₁` by two profiles**, for all `a, b ≠ 0`. -/
theorem exists_norm_ckPolyFundamentalSolution_zero_sub_le_profile :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ a b : EuclideanPoint (n + 1), a ≠ 0 → b ≠ 0 →
      ‖𝔈 n (ckPolyFundamentalSolution n 0 a) - 𝔈 n (ckPolyFundamentalSolution n 0 b)‖ ≤
        K * euclideanNorm (a - b) *
          (euclideanNorm a ^ (-(n : ℝ)) * max (euclideanNorm a) (euclideanNorm (a - b) / 2) ^ (-1 : ℝ) +
            euclideanNorm b ^ (-(n : ℝ)) *
              max (euclideanNorm b) (euclideanNorm (a - b) / 2) ^ (-1 : ℝ)) := by
  set g := fun z : EuclideanPoint (n + 1) => 𝔈 n (ckPolyFundamentalSolution n 0 z)
  obtain ⟨C₀, hC₀, hC⟩ := exists_norm_ckPolyFundamentalSolution_le (n := n) 0
  obtain ⟨B₁, hB₁, hB⟩ := exists_norm_iteratedFDeriv_ckPolyFundamentalSolution_le (n := n) 0 1
  have hgd : ∀ z, z ≠ 0 → DifferentiableAt ℝ g z := fun z hz =>
    ((contDiffOn_ckPolyFundamentalSolution (n := n) 0).contDiffAt
      (isOpen_ne.mem_nhds hz)).differentiableAt (by simp)
  have hDg : ∀ z, z ≠ 0 → ‖fderiv ℝ g z‖ ≤ B₁ * euclideanNorm z ^ (-(n : ℝ) - 1) :=
    fun z hz => by
      rw [← norm_iteratedFDeriv_one]
      simpa using hB z hz
  obtain ⟨K, hK, hKab⟩ := exists_norm_sub_le_of_homogeneous_neg (g := g) hC₀ hB₁ hgd
    (fun z _ => by simpa using hC z) hDg
  refine ⟨K, hK, fun a b ha hb => ?_⟩
  have hP : ∀ z : EuclideanPoint (n + 1), 0 ≤ euclideanNorm z ^ (-(n : ℝ)) *
      max (euclideanNorm z) (euclideanNorm (a - b) / 2) ^ (-1 : ℝ) := fun z =>
    mul_nonneg (Real.rpow_nonneg (euclideanNorm_nonneg _) _)
      (Real.rpow_nonneg ((euclideanNorm_nonneg _).trans (le_max_left _ _)) _)
  have hd := euclideanNorm_nonneg (a - b)
  rcases le_total (euclideanNorm a) (euclideanNorm b) with h | h
  · refine (hKab a b ha h).trans ?_
    have := rpow_neg_mul_rpow_neg_one_le_profile ha h
    have := hP b
    exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hK hd)
  · have h1 := hKab b a hb h
    rw [norm_sub_rev, euclideanNorm_sub_comm] at h1
    refine h1.trans ?_
    have h2 := rpow_neg_mul_rpow_neg_one_le_profile hb h
    rw [euclideanNorm_sub_comm b a] at h2
    have := hP a
    exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hK hd)

/-- **The `q`-th power of a profile**: for `S ⊆ B(z, R)`, `δ < R`, `1 < q < (n + 1)/n`,
`∫_S (|u − z|^{−n} max(|u − z|, δ)^{−1})^q du ≤ σ(Sⁿ) c δ^{(n+1)(1−q)}`. -/
theorem setIntegral_profile_rpow_le {q δ R : ℝ} (hq : 1 < q) (hnq : (n : ℝ) * q < n + 1)
    (hδ : 0 < δ) (hδR : δ < R) (z : EuclideanPoint (n + 1)) {S : Set (EuclideanPoint (n + 1))}
    (hS : S ⊆ {u | euclideanNorm (u - z) < R}) :
    IntegrableOn (fun u => (euclideanNorm (u - z) ^ (-(n : ℝ)) *
      max (euclideanNorm (u - z)) δ ^ (-1 : ℝ)) ^ q) S ∧
    ∫ u in S, (euclideanNorm (u - z) ^ (-(n : ℝ)) * max (euclideanNorm (u - z)) δ ^ (-1 : ℝ)) ^ q ≤
      (sphereMeasure (n + 1)).real univ *
        (1 / ((n : ℝ) + 1 - n * q) + 1 / (((n : ℝ) + 1) * (q - 1))) *
          δ ^ (((n : ℝ) + 1) * (1 - q)) := by
  have hq0 : 0 ≤ q := by linarith
  have e : ∀ u, (euclideanNorm (u - z) ^ (-(n : ℝ)) * max (euclideanNorm (u - z)) δ ^ (-1 : ℝ)) ^ q =
      euclideanNorm (u - z) ^ (-((n : ℝ) * q)) * max (euclideanNorm (u - z)) δ ^ (-q) := fun u => by
    have h1 := euclideanNorm_nonneg (u - z)
    have h2 : 0 ≤ max (euclideanNorm (u - z)) δ := h1.trans (le_max_left _ _)
    rw [Real.mul_rpow (Real.rpow_nonneg h1 _) (Real.rpow_nonneg h2 _), ← Real.rpow_mul h1,
      ← Real.rpow_mul h2]
    ring_nf
  simp only [e]
  obtain ⟨hi, hI⟩ := setIntegral_profile_le (α := (n : ℝ) * q) (β := q) hnq hq0 hδ hδR z hS
  refine ⟨hi, hI.trans ?_⟩
  have hσ : 0 ≤ (sphereMeasure (n + 1)).real univ := measureReal_nonneg
  have hT := setIntegral_Ioo_rpow_le_of_lt (s := (n : ℝ) - n * q - q) (by nlinarith) hδ hδR.le
  have h1 : (n : ℝ) - n * q - q + 1 = ((n : ℝ) + 1) * (1 - q) := by ring
  rw [h1] at hT
  have h2 : δ ^ (-q) * (δ ^ ((n : ℝ) - n * q + 1) / ((n : ℝ) - n * q + 1)) =
      δ ^ (((n : ℝ) + 1) * (1 - q)) / ((n : ℝ) + 1 - n * q) := by
    rw [mul_div_assoc', ← Real.rpow_add hδ]; congr 1 <;> ring_nf
  rw [h2]
  have h3 : -(((n : ℝ) + 1) * (1 - q)) = ((n : ℝ) + 1) * (q - 1) := by ring
  rw [h3] at hT
  have hpos : 0 < (n : ℝ) + 1 - n * q := by linarith
  have hpos2 : 0 < ((n : ℝ) + 1) * (q - 1) := by
    have : (0 : ℝ) < n + 1 := by positivity
    nlinarith
  calc (sphereMeasure (n + 1)).real univ * (δ ^ (((n : ℝ) + 1) * (1 - q)) / ((n : ℝ) + 1 - n * q) +
        ∫ r in Ioo δ R, r ^ ((n : ℝ) - n * q - q))
      ≤ (sphereMeasure (n + 1)).real univ * (δ ^ (((n : ℝ) + 1) * (1 - q)) / ((n : ℝ) + 1 - n * q) +
        δ ^ (((n : ℝ) + 1) * (1 - q)) / (((n : ℝ) + 1) * (q - 1))) := by gcongr
    _ = _ := by ring

/-- `|g_{k+1}(x − ·)|^q` is integrable on a compact `S`, `q (n − k) < n + 1`. -/
theorem integrableOn_norm_ckPolyFundamentalSolution_sub_rpow (k : ℕ) {q : ℝ} (hq : 0 ≤ q)
    (hqk : q * (n - k) < n + 1) {S : Set (EuclideanPoint (n + 1))} (hS : IsCompact S)
    (x : EuclideanPoint (n + 1)) :
    IntegrableOn (fun u => ‖𝔈 n (ckPolyFundamentalSolution n k (x - u))‖ ^ q) S := by
  set h := fun z : EuclideanPoint (n + 1) => ‖𝔈 n (ckPolyFundamentalSolution n k z)‖ ^ q
  set T := (fun u => x - u) '' S
  have hT : IsCompact T := hS.image (continuous_const.sub continuous_id)
  have hTm : MeasurableSet T := hT.isClosed.measurableSet
  have hi : Integrable (T.indicator h) :=
    (integrable_indicator_iff hTm).2
      ((locallyIntegrable_norm_ckPolyFundamentalSolution_rpow k hq hqk).integrableOn_isCompact hT)
  refine (hi.comp_sub_left x).integrableOn.congr_fun (fun u hu => ?_)
    hS.isClosed.measurableSet
  exact indicator_of_mem (mem_image_of_mem _ hu) h

/-- The integrand of `Φ(x)` is integrable for `ρ ∈ L_p` vanishing off a compact `S`, `q` conjugate
to `p`, `q (n − k) < n + 1`. -/
theorem integrable_ckNewtonianPotential_integrand_of_memLp (k : ℕ) {p q : ℝ}
    (hpq : p.HolderConjugate q) (hqk : q * (n - k) < n + 1)
    {ρ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hρ : MemLp (fun y => 𝔈 n (ρ y)) (ENNReal.ofReal p)) {S : Set (EuclideanPoint (n + 1))}
    (hS : IsCompact S) (hρS : ∀ y ∉ S, ρ y = 0) (x : EuclideanPoint (n + 1)) :
    Integrable (fun u => 𝔈 n (ckPolyFundamentalSolution n k (x - u) * ρ u)) := by
  have hq0 : 0 < q := hpq.symm.pos
  have hSm : MeasurableSet S := hS.isClosed.measurableSet
  set M := cliffordMulCoord n
  set a := S.indicator fun u => ‖𝔈 n (ckPolyFundamentalSolution n k (x - u))‖
  have ha0 : ∀ u, 0 ≤ a u := fun u => indicator_nonneg (fun _ _ => norm_nonneg _) u
  have ham : Measurable a :=
    (((measurable_ckPolyFundamentalSolution k).comp (measurable_const.sub measurable_id)).norm).indicator hSm
  have haq : Integrable fun u => a u ^ q := by
    have h := integrableOn_norm_ckPolyFundamentalSolution_sub_rpow k hq0.le hqk hS x
    rw [← integrable_indicator_iff hSm] at h
    refine h.congr (Eventually.of_forall fun u => ?_)
    by_cases hu : u ∈ S
    · simp only [a, indicator_of_mem hu]
    · simp only [a, indicator_of_notMem hu, Real.zero_rpow hq0.ne']
  obtain ⟨hint, -⟩ := integral_mul_norm_le_of_holder hpq hρ ha0 ham haq
  refine (hint.const_mul ‖M‖).mono' ?_ (Eventually.of_forall fun u => ?_)
  · simp_rw [← cliffordMulCoord_apply]
    exact M.continuous₂.comp_aestronglyMeasurable₂
      ((measurable_ckPolyFundamentalSolution k).comp
        (measurable_const.sub measurable_id)).aestronglyMeasurable hρ.aestronglyMeasurable
  · by_cases hu : u ∈ S
    · rw [← cliffordMulCoord_apply]
      simp only [a, indicator_of_mem hu]
      calc ‖M (𝔈 n (ckPolyFundamentalSolution n k (x - u))) (𝔈 n (ρ u))‖
          ≤ ‖M‖ * ‖𝔈 n (ckPolyFundamentalSolution n k (x - u))‖ * ‖𝔈 n (ρ u)‖ := M.le_opNorm₂ _ _
        _ = _ := by ring
    · simp [hρS u hu, a, indicator_of_notMem hu]

theorem add_rpow_le_two_rpow_mul {a b q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hq : 0 ≤ q) :
    (a + b) ^ q ≤ 2 ^ q * (a ^ q + b ^ q) := by
  have h1 : a + b ≤ 2 * max a b := by
    rcases le_total a b with h | h <;> simp [h] <;> linarith
  calc (a + b) ^ q ≤ (2 * max a b) ^ q := Real.rpow_le_rpow (by positivity) h1 hq
    _ = 2 ^ q * max a b ^ q := Real.mul_rpow (by norm_num) (le_max_of_le_left ha)
    _ ≤ 2 ^ q * (a ^ q + b ^ q) := by
        gcongr
        rcases le_total a b with h | h
        · rw [max_eq_right h]; linarith [Real.rpow_nonneg ha q]
        · rw [max_eq_left h]; linarith [Real.rpow_nonneg hb q]

/-- **The Hölder estimate behind [BP82, Property 5]**: if on `S ⊆ B(x, R) ∩ B(y, R)` the kernel
difference is at most `K |x − y| (P_x + P_y)`, `P_z(u) = |u − z|^{−n} max(|u − z|, |x − y|/2)^{−1}`,
then `|Φ(x) − Φ(y)| ≤ ‖M‖ K |x − y| 2 (2σ c (|x − y|/2)^{(n+1)(1−q)})^{1/q} ‖ρ‖_p`. -/
theorem norm_ckNewtonianPotential_sub_le_of_profile (k : ℕ) {p q : ℝ} (hpq : p.HolderConjugate q)
    (hnq : (n : ℝ) * q < n + 1) {ρ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hρ : MemLp (fun y => 𝔈 n (ρ y)) (ENNReal.ofReal p)) {S : Set (EuclideanPoint (n + 1))}
    (hS : IsCompact S) (hρS : ∀ y ∉ S, ρ y = 0) {x y : EuclideanPoint (n + 1)} (hxy : x ≠ y)
    {R : ℝ} (hSx : S ⊆ {u | euclideanNorm (u - x) < R}) (hSy : S ⊆ {u | euclideanNorm (u - y) < R})
    (hδR : euclideanNorm (x - y) / 2 < R) {K : ℝ} (hK : 0 ≤ K)
    (hΔ : ∀ u ∈ S, u ≠ x → u ≠ y →
      ‖𝔈 n (ckPolyFundamentalSolution n k (x - u)) - 𝔈 n (ckPolyFundamentalSolution n k (y - u))‖ ≤
        K * euclideanNorm (x - y) *
          (euclideanNorm (u - x) ^ (-(n : ℝ)) *
              max (euclideanNorm (u - x)) (euclideanNorm (x - y) / 2) ^ (-1 : ℝ) +
            euclideanNorm (u - y) ^ (-(n : ℝ)) *
              max (euclideanNorm (u - y)) (euclideanNorm (x - y) / 2) ^ (-1 : ℝ))) :
    ‖𝔈 n (ckNewtonianPotential k ρ x) - 𝔈 n (ckNewtonianPotential k ρ y)‖ ≤
      ‖cliffordMulCoord n‖ * (K * euclideanNorm (x - y) * 2 *
        (2 * ((sphereMeasure (n + 1)).real univ *
          (1 / ((n : ℝ) + 1 - n * q) + 1 / (((n : ℝ) + 1) * (q - 1))) *
            (euclideanNorm (x - y) / 2) ^ (((n : ℝ) + 1) * (1 - q)))) ^ (1 / q)) *
        (eLpNorm (fun y => 𝔈 n (ρ y)) (ENNReal.ofReal p) volume).toReal := by
  have hq0 : 0 < q := hpq.symm.pos
  have hq1 : 1 < q := hpq.symm.lt
  have hqk : q * (n - k) < n + 1 := by
    have : q * ((n : ℝ) - k) ≤ q * n := by
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      nlinarith
    linarith
  have hSm : MeasurableSet S := hS.isClosed.measurableSet
  set M := cliffordMulCoord n
  set d := euclideanNorm (x - y)
  have hd : 0 < d := (norm_pos_iff.2 (sub_ne_zero.2 hxy)).trans_le (norm_le_euclideanNorm _)
  set δ := d / 2
  have hδ : 0 < δ := half_pos hd
  set P : EuclideanPoint (n + 1) → EuclideanPoint (n + 1) → ℝ := fun z u =>
    euclideanNorm (u - z) ^ (-(n : ℝ)) * max (euclideanNorm (u - z)) δ ^ (-1 : ℝ)
  have hP0 : ∀ z u, 0 ≤ P z u := fun z u =>
    mul_nonneg (Real.rpow_nonneg (euclideanNorm_nonneg _) _)
      (Real.rpow_nonneg ((euclideanNorm_nonneg _).trans (le_max_left _ _)) _)
  obtain ⟨hIx, hBx⟩ := setIntegral_profile_rpow_le hq1 hnq hδ hδR x hSx
  obtain ⟨hIy, hBy⟩ := setIntegral_profile_rpow_le hq1 hnq hδ hδR y hSy
  set B := (sphereMeasure (n + 1)).real univ *
    (1 / ((n : ℝ) + 1 - n * q) + 1 / (((n : ℝ) + 1) * (q - 1))) * δ ^ (((n : ℝ) + 1) * (1 - q))
  have hix := integrable_ckNewtonianPotential_integrand_of_memLp k hpq hqk hρ hS hρS x
  have hiy := integrable_ckNewtonianPotential_integrand_of_memLp k hpq hqk hρ hS hρS y
  set Δ := fun u => ‖𝔈 n (ckPolyFundamentalSolution n k (x - u)) -
    𝔈 n (ckPolyFundamentalSolution n k (y - u))‖
  set a := S.indicator Δ
  have ha0 : ∀ u, 0 ≤ a u := fun u => indicator_nonneg (fun _ _ => norm_nonneg _) u
  have ham : Measurable a :=
    ((((measurable_ckPolyFundamentalSolution k).comp (measurable_const.sub measurable_id)).sub
      ((measurable_ckPolyFundamentalSolution k).comp (measurable_const.sub measurable_id))).norm).indicator hSm
  have hne : ∀ᵐ u : EuclideanPoint (n + 1), u ≠ x ∧ u ≠ y := by
    have h1 : ∀ᵐ u : EuclideanPoint (n + 1), u ≠ x := by rw [ae_iff]; simp
    have h2 : ∀ᵐ u : EuclideanPoint (n + 1), u ≠ y := by rw [ae_iff]; simp
    filter_upwards [h1, h2] with u h1 h2 using ⟨h1, h2⟩
  -- `a^q ≤ (K d)^q 2^q (P_x^q + P_y^q)` on `S`
  have hKd : 0 ≤ K * d := mul_nonneg hK hd.le
  set c := (K * d) ^ q * 2 ^ q
  have hc : 0 ≤ c := by positivity
  have haq_le : ∀ᵐ u, a u ^ q ≤ S.indicator (fun u => c * (P x u ^ q + P y u ^ q)) u := by
    filter_upwards [hne] with u hu
    by_cases huS : u ∈ S
    · simp only [a, indicator_of_mem huS]
      calc Δ u ^ q ≤ (K * d * (P x u + P y u)) ^ q :=
            Real.rpow_le_rpow (norm_nonneg _) (hΔ u huS hu.1 hu.2) hq0.le
        _ = (K * d) ^ q * (P x u + P y u) ^ q := Real.mul_rpow hKd (add_nonneg (hP0 x u) (hP0 y u))
        _ ≤ (K * d) ^ q * (2 ^ q * (P x u ^ q + P y u ^ q)) :=
            mul_le_mul_of_nonneg_left (add_rpow_le_two_rpow_mul (hP0 x u) (hP0 y u) hq0.le)
              (by positivity)
        _ = c * (P x u ^ q + P y u ^ q) := by simp only [c]; ring
    · simp only [a, indicator_of_notMem huS, Real.zero_rpow hq0.ne', le_refl]
  have hsum_int : IntegrableOn (fun u => c * (P x u ^ q + P y u ^ q)) S :=
    (hIx.add hIy).const_mul c
  have haq : Integrable fun u => a u ^ q := by
    refine ((integrable_indicator_iff hSm).2 hsum_int).mono' ?_ ?_
    · exact (ham.pow_const q).aestronglyMeasurable
    · filter_upwards [haq_le] with u hu
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (ha0 u) _)]
      exact hu
  have hInt : ∫ u, a u ^ q ≤ c * (2 * B) := by
    calc ∫ u, a u ^ q ≤ ∫ u, S.indicator (fun u => c * (P x u ^ q + P y u ^ q)) u :=
          integral_mono_ae haq ((integrable_indicator_iff hSm).2 hsum_int) haq_le
      _ = ∫ u in S, c * (P x u ^ q + P y u ^ q) := integral_indicator hSm
      _ = c * ((∫ u in S, P x u ^ q) + ∫ u in S, P y u ^ q) := by
          rw [integral_const_mul, integral_add hIx hIy]
      _ ≤ c * (B + B) := by gcongr
      _ = c * (2 * B) := by ring
  obtain ⟨hint, hHol⟩ := integral_mul_norm_le_of_holder hpq hρ ha0 ham haq
  rw [coords_ckNewtonianPotential, coords_ckNewtonianPotential, ← integral_sub hix hiy]
  have hpt : ∀ u, ‖𝔈 n (ckPolyFundamentalSolution n k (x - u) * ρ u) -
      𝔈 n (ckPolyFundamentalSolution n k (y - u) * ρ u)‖ ≤ ‖M‖ * (a u * ‖𝔈 n (ρ u)‖) := fun u => by
    by_cases huS : u ∈ S
    · simp only [a, indicator_of_mem huS, Δ]
      have hsub : ∀ A B C : EuclideanCliffordCoordinates n, M A C - M B C = M (A - B) C :=
        fun A B C => by simp
      rw [← cliffordMulCoord_apply, ← cliffordMulCoord_apply, hsub]
      calc ‖M (𝔈 n (ckPolyFundamentalSolution n k (x - u)) -
            𝔈 n (ckPolyFundamentalSolution n k (y - u))) (𝔈 n (ρ u))‖
          ≤ ‖M‖ * ‖𝔈 n (ckPolyFundamentalSolution n k (x - u)) -
            𝔈 n (ckPolyFundamentalSolution n k (y - u))‖ * ‖𝔈 n (ρ u)‖ := M.le_opNorm₂ _ _
        _ = _ := by ring
    · simp [hρS u huS, a, indicator_of_notMem huS]
  have hB0 : 0 ≤ B := by
    have := integral_nonneg (μ := volume.restrict S) (f := fun u => P x u ^ q)
      fun u => Real.rpow_nonneg (hP0 x u) q
    linarith
  calc ‖∫ u, (𝔈 n (ckPolyFundamentalSolution n k (x - u) * ρ u) -
        𝔈 n (ckPolyFundamentalSolution n k (y - u) * ρ u))‖
      ≤ ∫ u, ‖M‖ * (a u * ‖𝔈 n (ρ u)‖) :=
        norm_integral_le_of_norm_le (hint.const_mul _) (Eventually.of_forall hpt)
    _ = ‖M‖ * ∫ u, a u * ‖𝔈 n (ρ u)‖ := integral_const_mul _ _
    _ ≤ ‖M‖ * ((∫ u, a u ^ q) ^ (1 / q) *
          (eLpNorm (fun y => 𝔈 n (ρ y)) (ENNReal.ofReal p) volume).toReal) :=
        mul_le_mul_of_nonneg_left hHol M.opNorm_nonneg
    _ ≤ ‖M‖ * ((c * (2 * B)) ^ (1 / q) *
          (eLpNorm (fun y => 𝔈 n (ρ y)) (ENNReal.ofReal p) volume).toReal) := by
        gcongr
        exact integral_nonneg fun u => Real.rpow_nonneg (ha0 u) _
    _ = _ := by
        have e1 : (c * (2 * B)) ^ (1 / q) = K * d * 2 * (2 * B) ^ (1 / q) := by
          simp only [c]
          rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity)
            (by positivity), ← Real.rpow_mul hKd, ← Real.rpow_mul (by norm_num),
            mul_one_div_cancel hq0.ne', Real.rpow_one, Real.rpow_one]
        rw [e1]
        ring

/-- The constant of the Hölder estimate: `d (2 σ c (d/2)^{(n+1)(1−q)})^{1/q} =
(2σc)^{1/q} 2^{(n+1)/p} d^{1−(n+1)/p}`, `1/p + 1/q = 1`. -/
theorem mul_rpow_profile_eq {p q d A : ℝ} (hpq : p.HolderConjugate q) (hd : 0 < d) (hA : 0 ≤ A) :
    d * (2 * (A * (d / 2) ^ (((n : ℝ) + 1) * (1 - q)))) ^ (1 / q) =
      (2 * A) ^ (1 / q) * 2 ^ (((n : ℝ) + 1) / p) * d ^ (1 - ((n : ℝ) + 1) / p) := by
  have hq0 : 0 < q := hpq.symm.pos
  have hp0 : 0 < p := hpq.pos
  have hinv : 1 / p + 1 / q = 1 := by
    have := hpq.inv_add_inv_eq_one
    simpa [one_div] using this
  have hd2 : 0 < d / 2 := half_pos hd
  rw [← mul_assoc, Real.mul_rpow (by positivity) (Real.rpow_nonneg hd2.le _), ← Real.rpow_mul hd2.le]
  have he : ((n : ℝ) + 1) * (1 - q) * (1 / q) = -(((n : ℝ) + 1) / p) := by
    field_simp
    have : 1 / q = 1 - 1 / p := by linarith
    field_simp at this
    nlinarith [this]
  rw [he, Real.div_rpow hd.le (by norm_num), Real.rpow_neg hd.le, Real.rpow_neg (by norm_num),
    Real.rpow_sub hd, Real.rpow_one]
  field_simp

/-- **[BP82, Property 5]**: for `ρ ∈ L_p(S; A)`, `m + 1 < p < ∞`, `S` compact, `Φ_S` is Hölder
continuous on `S` with exponent `1 − (m+1)/p`, and for `k = 1` (`g₁`) on the whole space. -/
theorem exists_holder_ckNewtonianPotential (k : ℕ) {p : ℝ} (hp : n + 1 < p)
    {S : Set (EuclideanPoint (n + 1))} (hS : IsCompact S)
    {ρ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hρ : MemLp (fun y => 𝔈 n (ρ y)) (ENNReal.ofReal p)) (hρS : ∀ y ∉ S, ρ y = 0) :
    (∃ C : ℝ, ∀ x ∈ S, ∀ y ∈ S, ‖𝔈 n (ckNewtonianPotential k ρ x) -
      𝔈 n (ckNewtonianPotential k ρ y)‖ ≤ C * euclideanNorm (x - y) ^ (1 - (n + 1) / p)) ∧
    (k = 0 → ∃ C : ℝ, ∀ x y, ‖𝔈 n (ckNewtonianPotential k ρ x) -
      𝔈 n (ckNewtonianPotential k ρ y)‖ ≤ C * euclideanNorm (x - y) ^ (1 - (n + 1) / p)) := by
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hp1 : 1 < p := by linarith
  set q := Real.conjExponent p
  have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp1
  have hq0 : 0 < q := hpq.symm.pos
  have hnq : (n : ℝ) * q < n + 1 := by
    have hq : q = p / (p - 1) := rfl
    rw [hq, mul_div_assoc', div_lt_iff₀ (by linarith)]
    nlinarith
  have hexp : 0 < 1 - ((n : ℝ) + 1) / p := by
    rw [sub_pos, div_lt_one (by linarith)]; exact hp
  obtain ⟨R₀, hR₀⟩ := hS.exists_bound_of_continuousOn continuous_euclideanNorm.continuousOn
  have hR₀' : ∀ u ∈ S, euclideanNorm u ≤ |R₀| := fun u hu => by
    have := hR₀ u hu
    rw [Real.norm_eq_abs, abs_of_nonneg (euclideanNorm_nonneg _)] at this
    exact this.trans (le_abs_self _)
  have htri : ∀ u z : EuclideanPoint (n + 1), euclideanNorm (u - z) ≤ euclideanNorm u + euclideanNorm z :=
    fun u z => by
      have h := euclideanNorm_sub_le_add 0 u z
      rw [euclideanNorm_sub_comm 0 u, euclideanNorm_sub_comm 0 z, sub_zero, sub_zero] at h
      exact h
  set σc := (sphereMeasure (n + 1)).real univ *
    (1 / ((n : ℝ) + 1 - n * q) + 1 / (((n : ℝ) + 1) * (q - 1)))
  have hσc : 0 ≤ σc := by
    have : 0 < (n : ℝ) + 1 - n * q := by linarith
    have : 0 < ((n : ℝ) + 1) * (q - 1) := by nlinarith [hpq.symm.lt]
    exact mul_nonneg measureReal_nonneg (by positivity)
  set N := (eLpNorm (fun y => 𝔈 n (ρ y)) (ENNReal.ofReal p) volume).toReal
  have hN : 0 ≤ N := ENNReal.toReal_nonneg
  set M := cliffordMulCoord n
  -- the common estimate for `x ≠ y`
  have key : ∀ (K : ℝ), 0 ≤ K → ∀ x y : EuclideanPoint (n + 1), x ≠ y → ∀ R : ℝ,
      S ⊆ {u | euclideanNorm (u - x) < R} → S ⊆ {u | euclideanNorm (u - y) < R} →
      euclideanNorm (x - y) / 2 < R →
      (∀ u ∈ S, u ≠ x → u ≠ y →
        ‖𝔈 n (ckPolyFundamentalSolution n k (x - u)) - 𝔈 n (ckPolyFundamentalSolution n k (y - u))‖ ≤
          K * euclideanNorm (x - y) *
            (euclideanNorm (u - x) ^ (-(n : ℝ)) *
                max (euclideanNorm (u - x)) (euclideanNorm (x - y) / 2) ^ (-1 : ℝ) +
              euclideanNorm (u - y) ^ (-(n : ℝ)) *
                max (euclideanNorm (u - y)) (euclideanNorm (x - y) / 2) ^ (-1 : ℝ))) →
      ‖𝔈 n (ckNewtonianPotential k ρ x) - 𝔈 n (ckNewtonianPotential k ρ y)‖ ≤
        ‖M‖ * K * 2 * ((2 * σc) ^ (1 / q) * 2 ^ (((n : ℝ) + 1) / p)) * N *
          euclideanNorm (x - y) ^ (1 - ((n : ℝ) + 1) / p) := by
    intro K hK x y hxy R hSx hSy hδR hΔ
    have hd : 0 < euclideanNorm (x - y) :=
      (norm_pos_iff.2 (sub_ne_zero.2 hxy)).trans_le (norm_le_euclideanNorm _)
    have h := norm_ckNewtonianPotential_sub_le_of_profile k hpq hnq hρ hS hρS hxy hSx hSy hδR hK hΔ
    have e := mul_rpow_profile_eq (n := n) hpq hd hσc
    calc _ ≤ _ := h
      _ = ‖M‖ * K * 2 * N * (euclideanNorm (x - y) *
            (2 * (σc * (euclideanNorm (x - y) / 2) ^ (((n : ℝ) + 1) * (1 - q)))) ^ (1 / q)) := by
          simp only [σc, M]; ring
      _ = _ := by rw [e]; ring
  have hzero : ∀ x : EuclideanPoint (n + 1), ∀ C : ℝ,
      ‖𝔈 n (ckNewtonianPotential k ρ x) - 𝔈 n (ckNewtonianPotential k ρ x)‖ ≤
        C * euclideanNorm (x - x) ^ (1 - ((n : ℝ) + 1) / p) := fun x C => by
    have : euclideanNorm (x - x) = 0 := by simp [euclideanNorm, euclideanNormSq]
    rw [sub_self, norm_zero, this, Real.zero_rpow hexp.ne', mul_zero]
  refine ⟨?_, fun hk => ?_⟩
  · -- on `S`
    set R := 2 * |R₀| + 1
    obtain ⟨K, hK, hKab⟩ := exists_norm_ckPolyFundamentalSolution_sub_le_profile (n := n) k
      (show 1 ≤ R by simp only [R]; linarith [abs_nonneg R₀])
    refine ⟨‖M‖ * K * 2 * ((2 * σc) ^ (1 / q) * 2 ^ (((n : ℝ) + 1) / p)) * N,
      fun x hx y hy => ?_⟩
    rcases eq_or_ne x y with rfl | hxy
    · exact hzero x _
    have hball : ∀ z ∈ S, S ⊆ {u | euclideanNorm (u - z) < R} := fun z hz u hu => by
      show euclideanNorm (u - z) < R
      linarith [htri u z, hR₀' u hu, hR₀' z hz]
    refine key K hK x y hxy R (hball x hx) (hball y hy) ?_ fun u hu hux huy => ?_
    · show euclideanNorm (x - y) / 2 < 2 * |R₀| + 1
      linarith [htri x y, hR₀' x hx, hR₀' y hy, abs_nonneg R₀]
    · have h := hKab (x - u) (y - u) (sub_ne_zero.2 (Ne.symm hux)) (sub_ne_zero.2 (Ne.symm huy))
        (by rw [euclideanNorm_sub_comm]; exact (hball x hx hu).le)
        (by rw [euclideanNorm_sub_comm]; exact (hball y hy hu).le)
      rwa [show x - u - (y - u) = x - y by abel, euclideanNorm_sub_comm x u,
        euclideanNorm_sub_comm y u] at h
  · -- `k = 0`: everywhere
    subst hk
    obtain ⟨K, hK, hKab⟩ := exists_norm_ckPolyFundamentalSolution_zero_sub_le_profile (n := n)
    refine ⟨‖M‖ * K * 2 * ((2 * σc) ^ (1 / q) * 2 ^ (((n : ℝ) + 1) / p)) * N, fun x y => ?_⟩
    rcases eq_or_ne x y with rfl | hxy
    · exact hzero x _
    set R := euclideanNorm x + euclideanNorm y + |R₀| + euclideanNorm (x - y) + 1
    have hx0 := euclideanNorm_nonneg x
    have hy0 := euclideanNorm_nonneg y
    have hd0 := euclideanNorm_nonneg (x - y)
    have hball : ∀ z, euclideanNorm z ≤ euclideanNorm x + euclideanNorm y →
        S ⊆ {u | euclideanNorm (u - z) < R} := fun z hz u hu => by
      show euclideanNorm (u - z) < R
      linarith [htri u z, hR₀' u hu]
    have hδR : euclideanNorm (x - y) / 2 < R := by simp only [R]; linarith [abs_nonneg R₀]
    refine key K hK x y hxy R (hball x (by linarith)) (hball y (by linarith)) hδR
      fun u _ hux huy => ?_
    have h := hKab (x - u) (y - u) (sub_ne_zero.2 (Ne.symm hux)) (sub_ne_zero.2 (Ne.symm huy))
    rwa [show x - u - (y - u) = x - y by abel, euclideanNorm_sub_comm x u,
      euclideanNorm_sub_comm y u] at h


/-- The coordinates of `Φ` are the convolution of `g_{k+1}` with `ρ` by the coordinate product. -/
theorem coords_ckNewtonianPotential_eq_kernelConvolution (k : ℕ)
    (ρ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n) :
    (fun x => 𝔈 n (ckNewtonianPotential k ρ x)) =
      ClassicalAnalysis.kernelConvolution volume (cliffordMulCoord n)
        (fun z => 𝔈 n (ckPolyFundamentalSolution n k z)) (fun y => 𝔈 n (ρ y)) := by
  funext x
  rw [coords_ckNewtonianPotential, ClassicalAnalysis.kernelConvolution]
  simp only [cliffordMulCoord_apply]

/-- **[BP82, Property 2 (iii)]**: for `ρ` essentially bounded with compact support, `n ≥ 1`, the
Newtonian potential `Φ` of `D^{k+1}` is of class `C^k`: the convolution of `g_{k+1}`, smooth off `0`
with `Dⁱg_{k+1} ∈ L¹_loc` for `i ≤ k`, against `ρ`. -/
theorem contDiff_ckNewtonianPotential_of_memLp_top (hn : 1 ≤ n) (k : ℕ)
    {ρ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hρ : MemLp (fun y => 𝔈 n (ρ y)) ⊤) (hρc : HasCompactSupport ρ) :
    ContDiff ℝ k (fun x => 𝔈 n (ckNewtonianPotential k ρ x)) := by
  have hfin : eLpNormEssSup (fun y => 𝔈 n (ρ y)) volume ≠ ⊤ := by
    have := hρ.eLpNorm_lt_top
    rw [eLpNorm_exponent_top hρ.aestronglyMeasurable] at this
    exact this.ne
  have hC : ∀ᵐ y ∂(volume : Measure (EuclideanPoint (n + 1))),
      ‖𝔈 n (ρ y)‖ ≤ (eLpNormEssSup (fun y => 𝔈 n (ρ y)) volume).toReal := by
    filter_upwards [ae_le_eLpNormEssSup (μ := volume) (f := fun y => 𝔈 n (ρ y))] with y hy
    rw [← toReal_eNorm]
    exact ENNReal.toReal_mono hfin hy
  rw [coords_ckNewtonianPotential_eq_kernelConvolution]
  exact ClassicalAnalysis.contDiff_kernelConvolution (by simp; omega) hρ.aestronglyMeasurable hC
    (hρc.comp_left (map_zero _)) k (contDiffOn_ckPolyFundamentalSolution k)
    fun i hi => locallyIntegrable_norm_iteratedFDeriv_ckPolyFundamentalSolution hi

end CliffordAnalysis
