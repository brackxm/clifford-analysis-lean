/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.Quaternion.QuaternionExponential

/-!
# [Bra79]: The exponential function of a quaternion variable

F. Brackx, "The exponential function of a quaternion variable," *Applicable Analysis* 8, 265–276,
1979.

The paper's numbered results, each stated as the paper states it and proved by one declaration
of the library.  The setting is [Bra76a]'s: `f : ℝ⁴ → ℍ`, `D = ∂₀ + i∂₁ + j∂₂ + k∂₃` acting on the
left (`quaternionDirac`) and on the right (`quaternionRightDirac`); `f` is left-`(k)`-monogenic in
`Ω` when `f ∈ C_k(Ω)` and `Dᵏf = 0` there, and left-`(k)`-entire when that holds in `ℝ⁴`
(Definitions 1–2, read as these hypotheses). Theorems 1–2 recall [Bra76a, Theorem 9.1 (ii)] and
[Bra76b, Theorem 5.1]. The library builds `exp` in `FunctionTheory/Quaternion/QuaternionExponential.lean` as
the quaternion exponential of `W(x) = z₁ + z₂ + z₃`, the sum over all sequences of the products
`z_{l₁} ⋯ z_{lₙ}` being `Wⁿ`.

Where the formal statement departs from the paper:

* in Theorem 1 Fueter's polynomials are written as in [Bra76a, Theorem 9.1 (ii)], the sum over
  all sequences with `1/(n−m)!`, and the neighbourhood `Ω_a` is an open set containing `a`;
  Theorem 2 is [Bra76b, Theorem 5.1] as `Literature/Brackx1976NonKMonogenicPoints.lean` states it;
* in Theorem 3 "converges absolutely as a multiple series" is: the family of the norms of the terms
  `(1/n!) z_{l₁}(x) ⋯ z_{lₙ}(x)`, indexed by the pairs `(n, (l))`, is summable; "uniformly on the
  compact subsets" is: on each compact `K` the partial sums over `n < N` converge uniformly to
  `exp`;
* Definition 3 is the definition of `quaternionExp`;
* in Property 2 two-sided-`(1)`-entire is stated as: `exp ∈ C_1(ℝ⁴)` with `D exp = 0` and
  `exp D = 0` in `ℝ⁴`;
* in Property 3 "`lim exp(x/r)` does not exist" is: `exp` has no limit as `|x| → ∞`; the residue at
  `∞` is `Res(∞)` on every sphere `|x| = ρ` [Bra78, Definition 4.1];
* in Property 4 and Definition 4 `e₁ + e₂ + e₃` is the quaternion `⟨0, 1, 1, 1⟩` and `e₀ = 1`;
* the Remark after Definition 4, the "supplementary result" there, the formula for the right
  `d/dx`-derivative of a left-`(1)`-monogenic function before Theorem 4, and the closing Remarks
  (i)–(ii) are not numbered results and are not stated.

Each declaration's docstring gives the page. This file is [Bra79]'s reference key: `references.md`
points here and records how the paper was read.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis.Bra79

local notation "ℍ" => Quaternion ℝ

/-- **[Bra79, Theorem 1], p. 266** (Taylor expansion for a `(k)`-monogenic function): if `f` is
left-`(k)`-monogenic in `Ω`, then for each `a ∈ Ω` there exists an open neighbourhood `Ω_a` of `a` in
which `f(x) = ∑ₙ ∑_{m ≤ min(k−1, n)} ∑_{(l)} ((x₀ − a₀)ᵐ/m!) P_{l₁…l_{n−m}}(x − a)
∂^{n−m}Dᵐf/∂x_{l₁}⋯∂x_{l_{n−m}}(a)`. -/
theorem theorem_1 {k : ℕ} {f : EuclideanPoint 4 → ℍ} {U : Set (EuclideanPoint 4)}
    (hU : IsOpen U) (hf : ContDiffOn ℝ k f U) (hD : EqOn (quaternionDirac^[k] f) 0 U)
    {a : EuclideanPoint 4} (ha : a ∈ U) :
    ∃ V : Set (EuclideanPoint 4), IsOpen V ∧ a ∈ V ∧ ∀ x ∈ V,
      HasSum (fun n => ∑ m ∈ Finset.range (min k (n + 1)), ∑ s : Fin (n - m) → Fin 3,
        ((x 0 - a 0) ^ m / m.factorial * ((n - m).factorial : ℝ)⁻¹) •
          (fueterProduct s (x - a) * quaternionPartialWord (Fin.succ ∘ s) (quaternionDirac^[m] f) a))
        (f x) :=
  have ⟨V, hV, hVo, haV⟩ := eventually_nhds_iff.1 (eventually_hasSum_fueterSeries hU hf hD ha)
  ⟨V, hVo, haV, hV⟩

/-- **[Bra79, Theorem 2], p. 267**: if `f` is left-`(k)`-entire, then for all `x ∈ ℝ⁴`
`f(x) = ∑ₙ ∑_{(l)} P_{l₁…lₙ}(x) ∑_{s<k} (x₀ˢ/s!) a^{(s)}_{l₁…lₙ}`. -/
theorem theorem_2 {k : ℕ} {f : EuclideanPoint 4 → ℍ} (hf : ContDiff ℝ k f)
    (hD : ∀ x, (quaternionDirac^[k] f) x = 0) (x : EuclideanPoint 4) :
    HasSum (fun n => ∑ m ∈ Finset.range (min k (n + 1)), ∑ s : Fin (n - m) → Fin 3,
      (x 0 ^ m / m.factorial * ((n - m).factorial : ℝ)⁻¹) •
        (fueterProduct s x * quaternionPartialWord (Fin.succ ∘ s) (quaternionDirac^[m] f) 0))
      (f x) :=
  hasSum_fueterSeries_of_entire hf hD x

/-- **[Bra79, Theorem 3], p. 267**: the series `∑ₙ ∑_{(l)} (1/n!) z_{l₁} ⋯ z_{lₙ}`, considered as a
multiple series, converges absolutely in `ℝ⁴` and uniformly on the compact subsets of `ℝ⁴`. -/
theorem theorem_3 :
    (∀ x : EuclideanPoint 4, Summable fun p : (Σ n : ℕ, Fin n → Fin 3) =>
      ‖((p.1.factorial : ℝ)⁻¹) • fueterProduct p.2 x‖) ∧
    ∀ K : Set (EuclideanPoint 4), IsCompact K →
      TendstoUniformlyOn (fun N x => ∑ n ∈ Finset.range N,
        (n.factorial : ℝ)⁻¹ • ∑ s : Fin n → Fin 3, fueterProduct s x)
        (fun x => ∑' n, (n.factorial : ℝ)⁻¹ • ∑ s : Fin n → Fin 3, fueterProduct s x) atTop K :=
  ⟨summable_norm_fueterProduct, fun _ hK => tendstoUniformlyOn_quaternionExp hK⟩

/-- **[Bra79, Definition 3], p. 268**: for each `x ∈ ℝ⁴`,
`exp(x) = ∑ₙ ∑_{(l)} (1/n!) z_{l₁} ⋯ z_{lₙ}`. -/
theorem definition_3 (x : EuclideanPoint 4) :
    quaternionExp x = ∑' n, (n.factorial : ℝ)⁻¹ • ∑ s : Fin n → Fin 3, fueterProduct s x :=
  rfl

/-- **[Bra79, Property 1], p. 268**: for all `x` and `y` in `ℝ⁴`,
`exp(x + y) = exp(x) exp(y) = exp(y) exp(x)`. -/
theorem property_1 (x y : EuclideanPoint 4) :
    quaternionExp (x + y) = quaternionExp x * quaternionExp y ∧
      quaternionExp (x + y) = quaternionExp y * quaternionExp x :=
  quaternionExp_add x y

/-- **[Bra79, Property 2], p. 270**: the function `exp` is two-sided-`(1)`-entire. -/
theorem property_2 :
    ContDiffOn ℝ 1 quaternionExp univ ∧ EqOn (quaternionDirac^[1] quaternionExp) 0 univ ∧
      EqOn (quaternionRightDirac^[1] quaternionExp) 0 univ :=
  ⟨contDiff_quaternionExp.contDiffOn.of_le (by exact_mod_cast le_top),
    fun x _ => (quaternionDirac_quaternionExp x).1, fun x _ => (quaternionDirac_quaternionExp x).2⟩

/-- **[Bra79, Property 3], pp. 270–271**: the function `exp` has an isolated non-`(1)`-monogenic
point at `∞`, with residue `Res_∞(exp) = 0`; `lim_{r→0+} exp(x/r)` does not exist. -/
theorem property_3 :
    (¬ ∃ c, Tendsto quaternionExp (comap euclideanNorm atTop) (𝓝 c)) ∧
      IsQuaternionIsolatedInfinity 1 quaternionExp ∧
      ∀ ρ, 0 < ρ → quaternionResidueInfinity 1 quaternionExp ρ = 0 :=
  quaternionExp_infinity

/-- **[Bra79, Property 4], p. 271**: for all `x ∈ ℝ⁴`,
`exp(x) = e^{x₁+x₂+x₃}(cos(x₀√3) e₀ + sin(x₀√3) I)`, `I = −(1/√3)(e₁ + e₂ + e₃)`. -/
theorem property_4 (x : EuclideanPoint 4) :
    quaternionExp x = Real.exp (x 1 + x 2 + x 3) • (Real.cos (x 0 * Real.sqrt 3) • (1 : ℍ) +
      Real.sin (x 0 * Real.sqrt 3) • (-(1 / Real.sqrt 3) • (⟨0, 1, 1, 1⟩ : ℍ))) :=
  quaternionExp_eq_cos_add_sin x

/-- **[Bra79, Definition 4], p. 272**: for `f ∈ C₁(Ω)`,
`df/dx = −(1/√3) I ∂f/∂x₀ = (1/3)(e₁ + e₂ + e₃) ∂f/∂x₀` and
`f d/dx = −(1/√3) ∂f/∂x₀ I = (1/3) ∂f/∂x₀ (e₁ + e₂ + e₃)`. -/
theorem definition_4 (f : EuclideanPoint 4 → ℍ) (x : EuclideanPoint 4) :
    (quaternionDDx f x = -(1 / Real.sqrt 3) •
        ((-(1 / Real.sqrt 3) • (⟨0, 1, 1, 1⟩ : ℍ)) * quaternionPartial 0 f x) ∧
      quaternionDDx f x = (1 / 3 : ℝ) • ((⟨0, 1, 1, 1⟩ : ℍ) * quaternionPartial 0 f x)) ∧
    (quaternionDDxRight f x = -(1 / Real.sqrt 3) •
        (quaternionPartial 0 f x * (-(1 / Real.sqrt 3) • (⟨0, 1, 1, 1⟩ : ℍ))) ∧
      quaternionDDxRight f x = (1 / 3 : ℝ) • (quaternionPartial 0 f x * (⟨0, 1, 1, 1⟩ : ℍ))) :=
  quaternionDDx_eq f x

/-- **[Bra79, Theorem 4], p. 274**: the exponential function satisfies
`(d/dx) exp = exp (d/dx) = exp` in the whole `ℝ⁴`. -/
theorem theorem_4 (x : EuclideanPoint 4) :
    quaternionDDx quaternionExp x = quaternionExp x ∧
      quaternionDDxRight quaternionExp x = quaternionExp x :=
  quaternionDDx_quaternionExp x

end CliffordAnalysis.Bra79
