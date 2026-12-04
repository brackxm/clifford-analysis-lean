/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.RadialDistribution.RieszSymbolPoles
public import CliffordAnalysis.GeneralizedPower.IntegralPoles
public import ClassicalAnalysis.Calculus.SimplePoleCircleAverage
public import CliffordAnalysis.Harmonic.Riesz.RieszSymbol

/-!
# The Riesz kernel `R^{(α)}` through its singularities

[DSS92, III.5.3, p. 355]: the formula `F⁻¹ρ^α = 2^α π^{−m/2} Γ((α + m)/2)/Γ(−α/2) |x|^{−α−m}` "holds
normally only for `α, −α − m ∉ 2ℕ` but it may be extended through the singularities if we define
the value of a holomorphic function in a singular point by its coefficient of `z⁰` in the
corresponding Laurent series", and so does the kernel
`R^{(α)}(x) = 2^α π^{−m/2} |x|^{−α−m} [F(α)Γ((m+α)/2)/Γ(−α/2) − G(α)Γ((m+α+1)/2)/Γ((1−α)/2) x/|x|]`.
At a fixed `x ≠ 0` the singularities in `α` are the poles of `Γ((m + α)/2)` (scalar part, at
`α = −m − 2k`) and of `Γ((m + α + 1)/2)` (vector part, at `α = −m − 1 − 2k`), all simple, the
factors `1/Γ` being entire. The coefficient of `z⁰` is the limit of the function minus its polar
part, and equals the circle average about the pole (`tendsto_sub_div_sub_circleAverage`).

* `tendsto_mul_Gamma_half_sub_div_circleAverage` — for `E` entire and `α₀ = −c − 2k`,
  `E(α) Γ((α + c)/2)` has the residue `2 E(α₀) (−1)^k/k!` at `α₀`, and minus its polar part tends
  to its circle average on every circle of radius `0 < ε < 2`.
* `rieszKernelScalarCoeff`, `rieszKernelVectorCoeff`, `rieszKernel_eq_coeff` —
  `R^{(α)}(x) = S(α) − V(α) x` with `S`, `V` the scalar and vector coefficients.
* `tendsto_rieszKernelScalarCoeff_sub_div_circleAverage` — **the scalar part at `α₀ = −m − 2k`**:
  `S(α) − Res/(α − α₀)` tends to the circle average of `S`, the value of `S` at `α₀` by the
  source's convention.
* `tendsto_rieszKernelVectorCoeff_sub_div_circleAverage` — **the vector part at
  `α₀ = −m − 1 − 2k`**, likewise.

## Deviations from the source

The inverse Fourier transform behind the formula is not formalized; the kernel is the explicit
expression, at a fixed `x ≠ 0`, and its value at a singular `α` is identified with the circle
average, the constant Laurent coefficient being the limit of the function minus its polar part.
Mathlib's `Γ` takes the value `0` at its poles, so `cliffordRieszKernel` itself is not the extended
value
there; the theorems name the extended value.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric Real TensorProduct

namespace CliffordAnalysis

open ClassicalAnalysis

/-- **The residues of `E(α) Γ((α + c)/2)` and its constant Laurent coefficient**: for `E` entire
and `α₀ = −c − 2k`, `(α − α₀) E(α) Γ((α + c)/2) → 2 E(α₀) (−1)^k/k!`, and
`E(α) Γ((α + c)/2) − 2 E(α₀) (−1)^k/(k! (α − α₀))` tends to the circle average of
`E(α) Γ((α + c)/2)` about `α₀` of any radius `0 < ε < 2`. -/
theorem tendsto_mul_Gamma_half_sub_div_circleAverage {E : ℂ → ℂ} (hE : Differentiable ℂ E)
    (c : ℂ) (k : ℕ) {ε : ℝ} (hε : 0 < ε) (hε2 : ε < 2) :
    Tendsto (fun α => E α * Complex.Gamma ((α + c) / 2) -
        E (-c - 2 * k) * (2 * ((-1) ^ k / k.factorial)) / (α - (-c - 2 * k)))
      (𝓝[≠] (-c - 2 * k))
      (𝓝 (circleAverage (fun α => E α * Complex.Gamma ((α + c) / 2)) (-c - 2 * k) ε)) := by
  set α₀ : ℂ := -c - 2 * k with hα₀
  have hmap : Tendsto (fun α : ℂ => (α + c) / 2) (𝓝[≠] α₀) (𝓝[≠] (-(k : ℂ))) := by
    have hc : ContinuousWithinAt (fun α : ℂ => (α + c) / 2) {α₀}ᶜ α₀ :=
      ((continuous_id.add continuous_const).div_const 2).continuousWithinAt
    have h1 := hc.tendsto_nhdsWithin (t := {-(k : ℂ)}ᶜ) fun α hα h' => hα (by
      rw [Set.mem_singleton_iff] at h' ⊢
      rw [hα₀]
      linear_combination 2 * h')
    rwa [show (α₀ + c) / 2 = -(k : ℂ) by rw [hα₀]; ring] at h1
  have hΓ := (tendsto_add_mul_complexGamma_nhdsNE k).comp hmap
  have hEt := (hE.continuous.tendsto α₀).mono_left (nhdsWithin_le_nhds (s := {α₀}ᶜ))
  have hr : Tendsto (fun α => (α - α₀) * (E α * Complex.Gamma ((α + c) / 2))) (𝓝[≠] α₀)
      (𝓝 (E α₀ * (2 * ((-1) ^ k / k.factorial)))) := by
    refine (hEt.mul (hΓ.const_mul 2)).congr fun α => ?_
    simp only [Function.comp_apply, hα₀]
    ring
  have hd : DifferentiableOn ℂ (fun α => E α * Complex.Gamma ((α + c) / 2))
      (ball α₀ 2 \ {α₀}) := by
    rintro α ⟨hα, hne⟩
    refine ((hE α).mul ((Complex.differentiableAt_Gamma _ fun j hj => ?_).comp α
      ((differentiableAt_id.add_const c).div_const 2))).differentiableWithinAt
    have hαj : α - α₀ = ((k : ℤ) - j : ℤ) * 2 := by
      simp only [id] at hj
      push_cast
      rw [hα₀]
      linear_combination 2 * hj
    rw [mem_ball, dist_eq_norm, hαj, norm_mul, Complex.norm_intCast] at hα
    by_cases hkj : (k : ℤ) - j = 0
    · exact hne (by rw [mem_singleton_iff, ← sub_eq_zero, hαj, hkj]; simp)
    · have h1 : (1 : ℝ) ≤ |((k : ℤ) - j : ℤ)| := by exact_mod_cast Int.one_le_abs hkj
      norm_num at hα
      push_cast at h1
      linarith
  exact tendsto_sub_div_sub_circleAverage hd hr hε hε2

variable {n : ℕ}

/-- The scalar coefficient `S(α) = 2^α π^{−n/2} |x|^{−α−n} F(α) Γ((n+α)/2)/Γ(−α/2)` of
`R^{(α)}(x)`. -/
def rieszKernelScalarCoeff (a b : ℤ) (x : EuclideanPoint n) (α : ℂ) : ℂ :=
  (2 : ℂ) ^ α * (π : ℂ) ^ (-(n : ℂ) / 2) * rieszRadius x ^ (-α - n) *
    (rieszF a b α * Complex.Gamma ((n + α) / 2) / Complex.Gamma (-α / 2))

/-- The vector coefficient
`V(α) = 2^α π^{−n/2} |x|^{−α−n} G(α) Γ((n+α+1)/2)/Γ((1−α)/2) |x|⁻¹` of `R^{(α)}(x)`. -/
def rieszKernelVectorCoeff (a b : ℤ) (x : EuclideanPoint n) (α : ℂ) : ℂ :=
  (2 : ℂ) ^ α * (π : ℂ) ^ (-(n : ℂ) / 2) * rieszRadius x ^ (-α - n) *
    (rieszG a b α * Complex.Gamma ((n + α + 1) / 2) / Complex.Gamma ((1 - α) / 2) *
      (rieszRadius x)⁻¹)

/-- `R^{(α)}(x) = S(α) − V(α) x`. -/
theorem rieszKernel_eq_coeff (a b : ℤ) (α : ℂ) (x : EuclideanPoint n) :
    cliffordRieszKernel a b α x = rieszKernelScalarCoeff a b x α • 1 -
      rieszKernelVectorCoeff a b x α •
        ((1 : ℂ) ⊗ₜ[ℝ] CliffordAlgebra.ι (euclideanQuadraticForm n) x) := by
  rw [cliffordRieszKernel, rieszKernelScalarCoeff, rieszKernelVectorCoeff, smul_sub, smul_smul,
      smul_smul]

/-- `α ↦ ρ^{−α−n}` is entire for `ρ ≠ 0`, and so is `α ↦ 2^α`. -/
theorem differentiable_rieszKernel_prefactor {x : EuclideanPoint n} (hx : x ≠ 0) :
    Differentiable ℂ fun α : ℂ =>
      (2 : ℂ) ^ α * (π : ℂ) ^ (-(n : ℂ) / 2) * rieszRadius x ^ (-α - n) := fun _ =>
  (((differentiableAt_id.const_cpow (Or.inl two_ne_zero)).mul_const _).mul
    ((differentiableAt_id.neg.sub_const _).const_cpow (Or.inl (rieszRadius_ne_zero hx))))

/-- **The scalar part of `R^{(α)}(x)` through its singularity at `α₀ = −n − 2k`**: with
`Res = 2 E(α₀) (−1)^k/k!`, `E(α) = 2^α π^{−n/2} |x|^{−α−n} F(α)/Γ(−α/2)`, the function
`S(α) − Res/(α − α₀)` tends to the circle average of `S` about `α₀` of any radius `0 < ε < 2`,
the value of `S` at `α₀` by the source's convention. -/
theorem tendsto_rieszKernelScalarCoeff_sub_div_circleAverage (a b : ℤ) {x : EuclideanPoint n}
    (hx : x ≠ 0) (k : ℕ) {ε : ℝ} (hε : 0 < ε) (hε2 : ε < 2) :
    Tendsto (fun α => rieszKernelScalarCoeff a b x α -
        (2 : ℂ) ^ (-(n : ℂ) - 2 * k) * (π : ℂ) ^ (-(n : ℂ) / 2) *
          rieszRadius x ^ (-(-(n : ℂ) - 2 * k) - n) *
          (rieszF a b (-(n : ℂ) - 2 * k) * (Complex.Gamma (-(-(n : ℂ) - 2 * k) / 2))⁻¹) *
          (2 * ((-1) ^ k / k.factorial)) / (α - (-(n : ℂ) - 2 * k)))
      (𝓝[≠] (-(n : ℂ) - 2 * k))
      (𝓝 (circleAverage (rieszKernelScalarCoeff a b x) (-(n : ℂ) - 2 * k) ε)) := by
  have hE : Differentiable ℂ fun α : ℂ =>
      (2 : ℂ) ^ α * (π : ℂ) ^ (-(n : ℂ) / 2) * rieszRadius x ^ (-α - n) *
        (rieszF a b α * (Complex.Gamma (-α / 2))⁻¹) :=
    (differentiable_rieszKernel_prefactor hx).mul ((differentiable_rieszF a b).mul
      (Complex.differentiable_one_div_Gamma.comp (differentiable_id.neg.div_const 2)))
  have h := tendsto_mul_Gamma_half_sub_div_circleAverage hE (n : ℂ) k hε hε2
  have hfun : (fun α : ℂ => (2 : ℂ) ^ α * (π : ℂ) ^ (-(n : ℂ) / 2) * rieszRadius x ^ (-α - n) *
      (rieszF a b α * (Complex.Gamma (-α / 2))⁻¹) * Complex.Gamma ((α + n) / 2)) =
      rieszKernelScalarCoeff a b x := by
    funext α
    rw [rieszKernelScalarCoeff, add_comm α]
    ring
  rw [hfun] at h
  refine h.congr fun α => ?_
  rw [← congrFun hfun α]

/-- **The vector part of `R^{(α)}(x)` through its singularity at `α₀ = −n − 1 − 2k`**: with
`Res = 2 E(α₀) (−1)^k/k!`, `E(α) = 2^α π^{−n/2} |x|^{−α−n} G(α)/(Γ((1−α)/2) |x|)`, the function
`V(α) − Res/(α − α₀)` tends to the circle average of `V` about `α₀` of any radius `0 < ε < 2`. -/
theorem tendsto_rieszKernelVectorCoeff_sub_div_circleAverage (a b : ℤ) {x : EuclideanPoint n}
    (hx : x ≠ 0) (k : ℕ) {ε : ℝ} (hε : 0 < ε) (hε2 : ε < 2) :
    Tendsto (fun α => rieszKernelVectorCoeff a b x α -
        (2 : ℂ) ^ (-((n : ℂ) + 1) - 2 * k) * (π : ℂ) ^ (-(n : ℂ) / 2) *
          rieszRadius x ^ (-(-((n : ℂ) + 1) - 2 * k) - n) *
          (rieszG a b (-((n : ℂ) + 1) - 2 * k) *
            (Complex.Gamma ((1 - (-((n : ℂ) + 1) - 2 * k)) / 2))⁻¹ * (rieszRadius x)⁻¹) *
          (2 * ((-1) ^ k / k.factorial)) / (α - (-((n : ℂ) + 1) - 2 * k)))
      (𝓝[≠] (-((n : ℂ) + 1) - 2 * k))
      (𝓝 (circleAverage (rieszKernelVectorCoeff a b x) (-((n : ℂ) + 1) - 2 * k) ε)) := by
  have hE : Differentiable ℂ fun α : ℂ =>
      (2 : ℂ) ^ α * (π : ℂ) ^ (-(n : ℂ) / 2) * rieszRadius x ^ (-α - n) *
        (rieszG a b α * (Complex.Gamma ((1 - α) / 2))⁻¹ * (rieszRadius x)⁻¹) :=
    (differentiable_rieszKernel_prefactor hx).mul (((differentiable_rieszG a b).mul
      (Complex.differentiable_one_div_Gamma.comp
        ((differentiable_const 1 |>.sub differentiable_id).div_const 2))).mul_const _)
  have h := tendsto_mul_Gamma_half_sub_div_circleAverage hE ((n : ℂ) + 1) k hε hε2
  have hfun : (fun α : ℂ => (2 : ℂ) ^ α * (π : ℂ) ^ (-(n : ℂ) / 2) * rieszRadius x ^ (-α - n) *
      (rieszG a b α * (Complex.Gamma ((1 - α) / 2))⁻¹ * (rieszRadius x)⁻¹) *
        Complex.Gamma ((α + ((n : ℂ) + 1)) / 2)) = rieszKernelVectorCoeff a b x := by
    funext α
    rw [rieszKernelVectorCoeff, show α + ((n : ℂ) + 1) = n + α + 1 by ring]
    ring
  rw [hfun] at h
  refine h.congr fun α => ?_
  rw [← congrFun hfun α]

end CliffordAnalysis
