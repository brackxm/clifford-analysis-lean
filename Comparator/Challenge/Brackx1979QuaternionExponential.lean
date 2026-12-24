/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.FunctionTheory.Quaternion.QuaternionExponential

/-!
# The comparator challenge: [Bra79]

Generated from `CliffordAnalysis/Literature/Brackx1979QuaternionExponential.lean`, not written by hand:
its statements, word for word, with `sorry`, importing what it imports.
-/

public section

open Filter Set Topology

open scoped ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis.Comparator.Bra79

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
        (f x) := sorry

/-- **[Bra79, Theorem 2], p. 267**: if `f` is left-`(k)`-entire, then for all `x ∈ ℝ⁴`
`f(x) = ∑ₙ ∑_{(l)} P_{l₁…lₙ}(x) ∑_{s<k} (x₀ˢ/s!) a^{(s)}_{l₁…lₙ}`. -/
theorem theorem_2 {k : ℕ} {f : EuclideanPoint 4 → ℍ} (hf : ContDiff ℝ k f)
    (hD : ∀ x, (quaternionDirac^[k] f) x = 0) (x : EuclideanPoint 4) :
    HasSum (fun n => ∑ m ∈ Finset.range (min k (n + 1)), ∑ s : Fin (n - m) → Fin 3,
      (x 0 ^ m / m.factorial * ((n - m).factorial : ℝ)⁻¹) •
        (fueterProduct s x * quaternionPartialWord (Fin.succ ∘ s) (quaternionDirac^[m] f) 0))
      (f x) := sorry

/-- **[Bra79, Theorem 3], p. 267**: the series `∑ₙ ∑_{(l)} (1/n!) z_{l₁} ⋯ z_{lₙ}`, considered as a
multiple series, converges absolutely in `ℝ⁴` and uniformly on the compact subsets of `ℝ⁴`. -/
theorem theorem_3 :
    (∀ x : EuclideanPoint 4, Summable fun p : (Σ n : ℕ, Fin n → Fin 3) =>
      ‖((p.1.factorial : ℝ)⁻¹) • fueterProduct p.2 x‖) ∧
    ∀ K : Set (EuclideanPoint 4), IsCompact K →
      TendstoUniformlyOn (fun N x => ∑ n ∈ Finset.range N,
        (n.factorial : ℝ)⁻¹ • ∑ s : Fin n → Fin 3, fueterProduct s x)
        (fun x => ∑' n, (n.factorial : ℝ)⁻¹ • ∑ s : Fin n → Fin 3, fueterProduct s x) atTop K := sorry

/-- **[Bra79, Definition 3], p. 268**: for each `x ∈ ℝ⁴`,
`exp(x) = ∑ₙ ∑_{(l)} (1/n!) z_{l₁} ⋯ z_{lₙ}`. -/
theorem definition_3 (x : EuclideanPoint 4) :
    quaternionExp x = ∑' n, (n.factorial : ℝ)⁻¹ • ∑ s : Fin n → Fin 3, fueterProduct s x := sorry

/-- **[Bra79, Property 1], p. 268**: for all `x` and `y` in `ℝ⁴`,
`exp(x + y) = exp(x) exp(y) = exp(y) exp(x)`. -/
theorem property_1 (x y : EuclideanPoint 4) :
    quaternionExp (x + y) = quaternionExp x * quaternionExp y ∧
      quaternionExp (x + y) = quaternionExp y * quaternionExp x := sorry

/-- **[Bra79, Property 2], p. 270**: the function `exp` is two-sided-`(1)`-entire. -/
theorem property_2 :
    ContDiffOn ℝ 1 quaternionExp univ ∧ EqOn (quaternionDirac^[1] quaternionExp) 0 univ ∧
      EqOn (quaternionRightDirac^[1] quaternionExp) 0 univ := sorry

/-- **[Bra79, Property 3], pp. 270–271**: the function `exp` has an isolated non-`(1)`-monogenic
point at `∞`, with residue `Res_∞(exp) = 0`; `lim_{r→0+} exp(x/r)` does not exist. -/
theorem property_3 :
    (¬ ∃ c, Tendsto quaternionExp (comap euclideanNorm atTop) (𝓝 c)) ∧
      IsQuaternionIsolatedInfinity 1 quaternionExp ∧
      ∀ ρ, 0 < ρ → quaternionResidueInfinity 1 quaternionExp ρ = 0 := sorry

/-- **[Bra79, Property 4], p. 271**: for all `x ∈ ℝ⁴`,
`exp(x) = e^{x₁+x₂+x₃}(cos(x₀√3) e₀ + sin(x₀√3) I)`, `I = −(1/√3)(e₁ + e₂ + e₃)`. -/
theorem property_4 (x : EuclideanPoint 4) :
    quaternionExp x = Real.exp (x 1 + x 2 + x 3) • (Real.cos (x 0 * Real.sqrt 3) • (1 : ℍ) +
      Real.sin (x 0 * Real.sqrt 3) • (-(1 / Real.sqrt 3) • (⟨0, 1, 1, 1⟩ : ℍ))) := sorry

/-- **[Bra79, Definition 4], p. 272**: for `f ∈ C₁(Ω)`,
`df/dx = −(1/√3) I ∂f/∂x₀ = (1/3)(e₁ + e₂ + e₃) ∂f/∂x₀` and
`f d/dx = −(1/√3) ∂f/∂x₀ I = (1/3) ∂f/∂x₀ (e₁ + e₂ + e₃)`. -/
theorem definition_4 (f : EuclideanPoint 4 → ℍ) (x : EuclideanPoint 4) :
    (quaternionDDx f x = -(1 / Real.sqrt 3) •
        ((-(1 / Real.sqrt 3) • (⟨0, 1, 1, 1⟩ : ℍ)) * quaternionPartial 0 f x) ∧
      quaternionDDx f x = (1 / 3 : ℝ) • ((⟨0, 1, 1, 1⟩ : ℍ) * quaternionPartial 0 f x)) ∧
    (quaternionDDxRight f x = -(1 / Real.sqrt 3) •
        (quaternionPartial 0 f x * (-(1 / Real.sqrt 3) • (⟨0, 1, 1, 1⟩ : ℍ))) ∧
      quaternionDDxRight f x = (1 / 3 : ℝ) • (quaternionPartial 0 f x * (⟨0, 1, 1, 1⟩ : ℍ))) := sorry

/-- **[Bra79, Remark after Definition 4], p. 272**: between `D = ∑ₐ eₐ∂ₐ` and `d/dx`,
`d/dx = (1/3)(e₁ + e₂ + e₃)(D − ∑ᵢ eᵢ∂ᵢ) = (1/3)(D − ∑ᵢ eᵢ∂ᵢ)(e₁ + e₂ + e₃)`, the second as the
operator `f ↦ (D − ∑ᵢ eᵢ∂ᵢ)[(e₁ + e₂ + e₃)f]` on `f` differentiable at `x`. -/
theorem remark_definition_4 {f : EuclideanPoint 4 → ℍ} {x : EuclideanPoint 4}
    (hf : DifferentiableAt ℝ f x) :
    quaternionDDx f x = (1 / 3 : ℝ) • ((⟨0, 1, 1, 1⟩ : ℍ) * (quaternionDirac f x -
      ∑ i : Fin 3, quaternionImagUnit i * quaternionPartial i.succ f x)) ∧
    quaternionDDx f x = (1 / 3 : ℝ) • (quaternionDirac (fun y => (⟨0, 1, 1, 1⟩ : ℍ) * f y) x -
      ∑ i : Fin 3, quaternionImagUnit i *
        quaternionPartial i.succ (fun y => (⟨0, 1, 1, 1⟩ : ℍ) * f y) x) := sorry

/-- **[Bra79, p. 273]**: "after some computation", `d/dx = (1/3)(div + rot) + (1/3)(e₁ + e₂ + e₃)D`
and `d/dx = (1/3)(div − rot) + (1/3)D·(e₁ + e₂ + e₃)` on the right, with
`div = (∂₁ + ∂₂ + ∂₃)e₀` and `rot = (∂₂ − ∂₃)e₁ + (∂₃ − ∂₁)e₂ + (∂₁ − ∂₂)e₃`. -/
theorem page_273 (f : EuclideanPoint 4 → ℍ) (x : EuclideanPoint 4) :
    quaternionDDx f x = (1 / 3 : ℝ) • (quaternionDiv f x + quaternionRot f x) +
        (1 / 3 : ℝ) • ((⟨0, 1, 1, 1⟩ : ℍ) * quaternionDirac f x) ∧
      quaternionDDxRight f x = (1 / 3 : ℝ) • (quaternionDiv f x - quaternionRotRight f x) +
        (1 / 3 : ℝ) • (quaternionRightDirac f x * (⟨0, 1, 1, 1⟩ : ℍ)) := sorry

/-- **[Bra79, p. 273]**, the "supplementary result": `f ∈ C₁(Ω)` is left-`(1)`-monogenic in `Ω` iff
`df/dx = (1/3)(div f + rot f)` in `Ω`, and right-`(1)`-monogenic in `Ω` iff
`f d/dx = (1/3)(f div − f rot)` in `Ω`. -/
theorem supplementary_result (f : EuclideanPoint 4 → ℍ) (U : Set (EuclideanPoint 4)) :
    (EqOn (quaternionDirac^[1] f) 0 U ↔
      ∀ x ∈ U, quaternionDDx f x = (1 / 3 : ℝ) • (quaternionDiv f x + quaternionRot f x)) ∧
    (EqOn (quaternionRightDirac^[1] f) 0 U ↔
      ∀ x ∈ U, quaternionDDxRight f x =
        (1 / 3 : ℝ) • (quaternionDiv f x - quaternionRotRight f x)) := sorry

/-- **[Bra79, pp. 273–274]**: the right-`d/dx`-derivative of a left-`(1)`-monogenic function: if
`f` is left-`(1)`-monogenic in the open set `Ω ∋ a` with Taylor coefficients
`a_{l₁…lₙ} = ∂ⁿf/∂x_{l₁}⋯∂x_{lₙ}(a)` (Theorem 1), then near `a`
`f d/dx(x) = ∑ₙ ∑_{(l₁,…,l_{n−1})} p_{l₁…l_{n−1}}(x − a) a'_{l₁…l_{n−1}}` with
`a'_{l₁…l_{n−1}} = −(1/3) ∑ᵢ eᵢ a_{l₁…l_{n−1}i}(e₁ + e₂ + e₃)`. -/
theorem page_274 {f : EuclideanPoint 4 → ℍ} {U : Set (EuclideanPoint 4)} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 1 f U) (hD : EqOn (quaternionDirac^[1] f) 0 U)
    {a : EuclideanPoint 4} (ha : a ∈ U) :
    ∃ V : Set (EuclideanPoint 4), IsOpen V ∧ a ∈ V ∧ ∀ x ∈ V,
      HasSum (fun n => ∑ s : Fin n → Fin 3, (n.factorial : ℝ)⁻¹ •
        (fueterProduct s (x - a) * (-(1 / 3 : ℝ) • ∑ i : Fin 3, quaternionImagUnit i *
          quaternionPartialWord (Fin.succ ∘ Fin.cons i s) f a * (⟨0, 1, 1, 1⟩ : ℍ))))
        (quaternionDDxRight f x) := sorry

/-- **[Bra79, p. 274]**, first display, as printed: "the polynomials `p_{l₁…lₙ}` are
two-sided-`(1)`-entire, and thus `∂p/∂x₀ = −∑ᵢ (∂p/∂x₀)·eᵢ`"; it fails for `p = z₁`. The right
monogenicity of `p` gives `−∑ᵢ (∂p/∂xᵢ)eᵢ`, the form the next display uses. -/
theorem page_274_printed :
    ¬ ∀ x : EuclideanPoint 4, quaternionPartial 0 (quaternionZ 0) x =
      -∑ i : Fin 3, quaternionPartial 0 (quaternionZ 0) x * quaternionImagUnit i := sorry

/-- **[Bra79, Theorem 4], p. 274**: the exponential function satisfies
`(d/dx) exp = exp (d/dx) = exp` in the whole `ℝ⁴`. -/
theorem theorem_4 (x : EuclideanPoint 4) :
    quaternionDDx quaternionExp x = quaternionExp x ∧
      quaternionDDxRight quaternionExp x = quaternionExp x := sorry

end CliffordAnalysis.Comparator.Bra79
