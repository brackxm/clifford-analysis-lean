/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Axial.Domain

/-!
# Fueter–Sce for holomorphic functions off the axis

[DDG23, Theorems 3.2–3.3] start from a holomorphic `f = α + iβ` in the plane and its slice function
`F(x₀ + x) = α(x₀, |x|) + (x/|x|) β(x₀, |x|)`. Off the axis `x = 0` this is `a(x₀, |x|²) + x b(x₀, |x|²)`
with `a(t, s) = α(t, √s)` and `b(t, s) = β(t, √s)/√s`, both smooth for `s > 0`, and the Cauchy–Riemann
equations `∂ₜα = ∂ᵣβ`, `∂ᵣα = −∂ₜβ` become the axial ones of `Axial/FueterSce.lean`
(`axialCauchyRiemann_sliceA_sliceB`). So for odd `n = 2m + 1`, `Δᵐ F` is monogenic on every
`O(n)`-invariant open set missing the axis (`smoothCKMonogenicOnNhd_smoothCKLaplacian_iterate_slice`).

On the axis `a` must be smooth across `s = 0`, the library's derivatives being taken on `ℝ²`; for
`α + iβ` holomorphic that is `Axial/FueterSceHolomorphic.lean`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis

/-- The coefficient `a(t, s) = α(t, √s)`. -/
def sliceA (α : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ := fun q => α (q.1, Real.sqrt q.2)

/-- The coefficient `b(t, s) = β(t, √s)/√s`. -/
def sliceB (β : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ := fun q => β (q.1, Real.sqrt q.2) / Real.sqrt q.2

/-- The time derivative of a coefficient is the derivative along the line `s = const`. -/
theorem axialTimeDeriv_eq_deriv {g : ℝ × ℝ → ℝ} {q : ℝ × ℝ} (hg : DifferentiableAt ℝ g q) :
    axialTimeDeriv g q = deriv (fun t => g (t, q.2)) q.1 := by
  have hl : HasDerivAt (fun t : ℝ => (t, q.2)) ((1 : ℝ), (0 : ℝ)) q.1 :=
    (hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2)
  have hq : (q.1, q.2) = q := rfl
  rw [← hq] at hg
  exact ((hg.hasFDerivAt.comp_hasDerivAt q.1 hl).deriv).symm

/-- The radial derivative of a coefficient is the derivative along the line `t = const`. -/
theorem axialRadialDeriv_eq_deriv {g : ℝ × ℝ → ℝ} {q : ℝ × ℝ} (hg : DifferentiableAt ℝ g q) :
    axialRadialDeriv g q = deriv (fun s => g (q.1, s)) q.2 := by
  have hl : HasDerivAt (fun s : ℝ => (q.1, s)) ((0 : ℝ), (1 : ℝ)) q.2 :=
    (hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2)
  have hq : (q.1, q.2) = q := rfl
  rw [← hq] at hg
  exact ((hg.hasFDerivAt.comp_hasDerivAt q.2 hl).deriv).symm

theorem differentiableAt_sliceA {α : ℝ × ℝ → ℝ} {q : ℝ × ℝ} (hq : 0 < q.2)
    (hα : DifferentiableAt ℝ α (q.1, Real.sqrt q.2)) : DifferentiableAt ℝ (sliceA α) q :=
  hα.comp q (differentiableAt_fst.prodMk ((Real.hasDerivAt_sqrt hq.ne').differentiableAt.comp q
    differentiableAt_snd))

theorem differentiableAt_sliceB {β : ℝ × ℝ → ℝ} {q : ℝ × ℝ} (hq : 0 < q.2)
    (hβ : DifferentiableAt ℝ β (q.1, Real.sqrt q.2)) : DifferentiableAt ℝ (sliceB β) q := by
  have hs : DifferentiableAt ℝ (fun p : ℝ × ℝ => Real.sqrt p.2) q :=
    (Real.hasDerivAt_sqrt hq.ne').differentiableAt.comp q differentiableAt_snd
  have h1 : DifferentiableAt ℝ (fun p : ℝ × ℝ => β (p.1, Real.sqrt p.2)) q :=
    hβ.comp q (differentiableAt_fst.prodMk hs)
  have heq : sliceB β = fun p : ℝ × ℝ => β (p.1, Real.sqrt p.2) * (Real.sqrt p.2)⁻¹ := by
    funext p; simp [sliceB, div_eq_mul_inv]
  rw [heq]
  exact h1.mul (hs.inv (Real.sqrt_pos.2 hq).ne')

/-- **The Cauchy–Riemann equations become the axial ones**: for `α`, `β` differentiable at
`(t, √s)`, `s > 0`, with `∂ₜα = ∂ᵣβ` and `∂ᵣα = −∂ₜβ` there, `a = sliceA α`, `b = sliceB β` satisfy
`∂ₜa = b + 2s ∂ₛb` and `∂ₜb = −2 ∂ₛa` at `(t, s)`. -/
theorem axialCauchyRiemann_sliceA_sliceB {α β : ℝ × ℝ → ℝ} {q : ℝ × ℝ} (hq : 0 < q.2)
    (hα : DifferentiableAt ℝ α (q.1, Real.sqrt q.2)) (hβ : DifferentiableAt ℝ β (q.1, Real.sqrt q.2))
    (h₁ : axialTimeDeriv α (q.1, Real.sqrt q.2) = axialRadialDeriv β (q.1, Real.sqrt q.2))
    (h₂ : axialRadialDeriv α (q.1, Real.sqrt q.2) = -axialTimeDeriv β (q.1, Real.sqrt q.2)) :
    axialTimeDeriv (sliceA α) q = sliceB β q + 2 * q.2 * axialRadialDeriv (sliceB β) q ∧
      axialTimeDeriv (sliceB β) q = -(2 * axialRadialDeriv (sliceA α) q) := by
  set r := Real.sqrt q.2 with hrdef
  have hr : 0 < r := Real.sqrt_pos.2 hq
  have hrs : r ^ 2 = q.2 := Real.sq_sqrt hq.le
  have hsq : HasDerivAt Real.sqrt (1 / (2 * r)) q.2 := by
    simpa [one_div] using Real.hasDerivAt_sqrt hq.ne'
  -- the partial derivatives of `α`, `β` at `(t, r)` as line derivatives
  have hαt := axialTimeDeriv_eq_deriv hα
  have hαr := axialRadialDeriv_eq_deriv hα
  have hβt := axialTimeDeriv_eq_deriv hβ
  have hβr := axialRadialDeriv_eq_deriv hβ
  have dαr : HasDerivAt (fun u => α (q.1, u)) (axialRadialDeriv α (q.1, r)) r := by
    rw [hαr]
    exact (hα.comp r ((differentiableAt_const q.1).prodMk differentiableAt_id)).hasDerivAt
  have dβr : HasDerivAt (fun u => β (q.1, u)) (axialRadialDeriv β (q.1, r)) r := by
    rw [hβr]
    exact (hβ.comp r ((differentiableAt_const q.1).prodMk differentiableAt_id)).hasDerivAt
  have dβt : HasDerivAt (fun t => β (t, r)) (axialTimeDeriv β (q.1, r)) q.1 := by
    rw [hβt]
    exact (hβ.comp q.1 (differentiableAt_id.prodMk (differentiableAt_const r))).hasDerivAt
  -- the derivatives of `a` and `b`
  have eat : axialTimeDeriv (sliceA α) q = axialTimeDeriv α (q.1, r) := by
    rw [axialTimeDeriv_eq_deriv (differentiableAt_sliceA hq hα), hαt]
    rfl
  have ear : axialRadialDeriv (sliceA α) q = axialRadialDeriv α (q.1, r) * (1 / (2 * r)) := by
    rw [axialRadialDeriv_eq_deriv (differentiableAt_sliceA hq hα)]
    exact (dαr.comp q.2 hsq).deriv
  have ebt : axialTimeDeriv (sliceB β) q = axialTimeDeriv β (q.1, r) / r := by
    rw [axialTimeDeriv_eq_deriv (differentiableAt_sliceB hq hβ)]
    exact (dβt.div_const r).deriv
  have ebr : axialRadialDeriv (sliceB β) q = (axialRadialDeriv β (q.1, r) * (1 / (2 * r)) * r -
      β (q.1, r) * (1 / (2 * r))) / r ^ 2 := by
    rw [axialRadialDeriv_eq_deriv (differentiableAt_sliceB hq hβ)]
    exact ((dβr.comp q.2 hsq).div hsq hr.ne').deriv
  have eb : sliceB β q = β (q.1, r) / r := rfl
  rw [eat, ear, ebt, ebr, eb, ← hrs]
  have hr0 := hr.ne'
  constructor
  · rw [h₁]; field_simp; ring
  · rw [h₂]; field_simp

theorem contDiffAt_sliceA {α : ℝ × ℝ → ℝ} {q : ℝ × ℝ} (hq : 0 < q.2)
    (hα : ContDiffAt ℝ ∞ α (q.1, Real.sqrt q.2)) : ContDiffAt ℝ ∞ (sliceA α) q :=
  hα.comp q (contDiffAt_fst.prodMk ((Real.contDiffAt_sqrt hq.ne').comp q contDiffAt_snd))

theorem contDiffAt_sliceB {β : ℝ × ℝ → ℝ} {q : ℝ × ℝ} (hq : 0 < q.2)
    (hβ : ContDiffAt ℝ ∞ β (q.1, Real.sqrt q.2)) : ContDiffAt ℝ ∞ (sliceB β) q := by
  have hs : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => Real.sqrt p.2) q :=
    (Real.contDiffAt_sqrt hq.ne').comp q contDiffAt_snd
  have heq : sliceB β = fun p : ℝ × ℝ => β (p.1, Real.sqrt p.2) * (Real.sqrt p.2)⁻¹ := by
    funext p; simp [sliceB, div_eq_mul_inv]
  rw [heq]
  exact (hβ.comp q (contDiffAt_fst.prodMk hs)).mul (hs.inv (Real.sqrt_pos.2 hq).ne')

/-- The function of the theorem is the slice function: `a(x₀, |x|²) + x b(x₀, |x|²) =
α(x₀, |x|) + x β(x₀, |x|)/|x|`. -/
theorem smoothAxial_sliceA_sliceB (n : ℕ) (α β : ℝ × ℝ → ℝ) (p : ℝ × EuclideanPoint n) :
    smoothAxial n (sliceA α) (sliceB β) p =
      α (p.1, Real.sqrt (euclideanNormSq p.2)) • (1 : EuclideanCliffordAlgebra n) +
        (β (p.1, Real.sqrt (euclideanNormSq p.2)) / Real.sqrt (euclideanNormSq p.2)) •
          CliffordAlgebra.ι (euclideanQuadraticForm n) p.2 := rfl

/-- **Fueter–Sce for holomorphic functions off the axis** [DDG23, Theorems 3.2–3.3, off the axis],
odd `n = 2m + 1`: for `α`, `β` smooth on an open `V ⊆ ℝ²` satisfying the Cauchy–Riemann equations
`∂ₜα = ∂ᵣβ`, `∂ᵣα = −∂ₜβ`, and `Ω ⊆ ℝ^{n+1}` open, `O(n)`-invariant, missing the axis, with
`(x₀, |x|) ∈ V` on `Ω`, `Δᵐ F` is monogenic on `Ω`, `F(x₀, x) = α(x₀, |x|) + (x/|x|) β(x₀, |x|)`
(`smoothAxial_sliceA_sliceB`). -/
theorem smoothCKMonogenicOnNhd_smoothCKLaplacian_iterate_slice (m : ℕ)
    {Ω : Set (ℝ × EuclideanPoint (2 * m + 1))} (hΩ : IsOpen Ω) (hinv : OrthogonalInvariant Ω)
    (haxis : ∀ p ∈ Ω, p.2 ≠ 0) {α β : ℝ × ℝ → ℝ} {V : Set (ℝ × ℝ)} (hV : IsOpen V)
    (hα : ContDiffOn ℝ ∞ α V) (hβ : ContDiffOn ℝ ∞ β V)
    (hΩV : ∀ p ∈ Ω, (p.1, Real.sqrt (euclideanNormSq p.2)) ∈ V)
    (h₁ : ∀ q ∈ V, axialTimeDeriv α q = axialRadialDeriv β q)
    (h₂ : ∀ q ∈ V, axialRadialDeriv α q = -axialTimeDeriv β q) :
    SmoothCKMonogenicOnNhd
      (smoothCKLaplacian^[m] (smoothAxial (2 * m + 1) (sliceA α) (sliceB β))) Ω := by
  have hprof : ∀ q ∈ axialProfile (2 * m + 1) Ω, 0 < q.2 ∧ (q.1, Real.sqrt q.2) ∈ V := by
    intro q hq
    have hq' := (mem_axialProfile).1 hq
    have hpos : 0 < q.2 := by
      by_contra h
      have h0 : Real.sqrt q.2 = 0 := Real.sqrt_eq_zero'.2 (not_lt.1 h)
      exact haxis _ hq' (by simp [axialProfilePoint, h0])
    refine ⟨hpos, ?_⟩
    have := hΩV _ hq'
    rwa [euclideanNormSq_axialProfilePoint hpos.le] at this
  have hαa : ∀ q ∈ axialProfile (2 * m + 1) Ω, ContDiffAt ℝ ∞ α (q.1, Real.sqrt q.2) :=
    fun q hq => hα.contDiffAt (hV.mem_nhds (hprof q hq).2)
  have hβa : ∀ q ∈ axialProfile (2 * m + 1) Ω, ContDiffAt ℝ ∞ β (q.1, Real.sqrt q.2) :=
    fun q hq => hβ.contDiffAt (hV.mem_nhds (hprof q hq).2)
  have hCR : ∀ q ∈ axialProfile (2 * m + 1) Ω, _ := fun q hq =>
    axialCauchyRiemann_sliceA_sliceB (hprof q hq).1 ((hαa q hq).differentiableAt (by simp))
      ((hβa q hq).differentiableAt (by simp)) (h₁ _ (hprof q hq).2) (h₂ _ (hprof q hq).2)
  exact smoothCKMonogenicOnNhd_smoothCKLaplacian_iterate_smoothAxial_of_invariant m hΩ hinv
    (fun q hq => (contDiffAt_sliceA (hprof q hq).1 (hαa q hq)).contDiffWithinAt)
    (fun q hq => (contDiffAt_sliceB (hprof q hq).1 (hβa q hq)).contDiffWithinAt)
    (fun q hq => (hCR q hq).1) (fun q hq => (hCR q hq).2)

end CliffordAnalysis
