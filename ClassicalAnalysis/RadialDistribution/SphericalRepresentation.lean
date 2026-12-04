/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.RadialDistribution.FinitePartRadialPseudofunction
public import ClassicalAnalysis.RadialDistribution.RadialDeltaRelations
public import ClassicalAnalysis.Calculus.AnalyticDerivativeEstimate

/-!
# Spherical representations of a distribution and their radial derivatives

[Bra18, §1, pp. 2–4; §2, Example 1]. Written in spherical co-ordinates `x = rω`, a test function
`φ ∈ D(ℝ^m)` becomes `φ̃(r, ω) = φ(rω)` on `ℝ × S^{m−1}`; a distribution `T` becomes a functional
`T̃` on the space `V` of these `φ̃`, and an extension `T` of `T̃` to all test functions on
`ℝ × S^{m−1}` is a **spherical representation** of `T`. On a spherical representation the radial
derivative is an honest distributional derivative, `⟨∂_rT, Ξ⟩ = −⟨T, ∂_rΞ⟩` [Bra18, (5)], and
`⟨∂_rⁿT, φ̃⟩` is a distribution on `ℝ^m` in its own right. It depends on the representation, since
`∂_rⁿφ̃` leaves `V`.

Clifford-free. Test functions on `ℝ × S^{m−1}` are read, as in [Bra19, Lemma 1], as smooth
functions `Ξ` on `ℝ × ℝ^m` taken on the Euclidean sphere `|ω| = 1` (`polarSmooth`), the radial
derivative being the derivative in the first variable:

* `polarSmooth`, `polarTest` — the smooth functions on `ℝ × ℝ^m`, and `φ ↦ φ̃`,
  `φ̃(r, v) = φ(rv)`;
* `polarRadialDeriv n` — `∂_rⁿΞ`, with `∂_rⁿΞ(r, v) = (d/ds)ⁿΞ(s, v)|_{s=r}`
  (`polarRadialDeriv_apply`) and `∂_rⁿφ̃(r, v) = (d/ds)ⁿφ(sv)|_{s=r}`
  (`polarRadialDeriv_polarTest_apply`);
* `IsSphericalRep R T` — `R` restricts to `T` on `V`; `sphericalRepDeriv n R` — the derivative
  `⟨∂_rⁿR, Ξ⟩ = (−1)ⁿ⟨R, ∂_rⁿΞ⟩` [Bra18, (5)];
* `deltaSphericalRep`, `isSphericalRep_deltaSphericalRep` — **[Bra18, Example 1]**:
  `⟨T, Ξ⟩ = Σ⁰[Ξ(0, ·)]` is a spherical representation of `δ`; so is the evaluation at `(0, v)`
  for any `v` (`pointSphericalRep`, `isSphericalRep_pointSphericalRep`);
* `sphericalRepDeriv_deltaSphericalRep_polarTest` — on `V` the radial derivatives of Example 1's
  representation are `(−1)ⁿ∂_rⁿΣ⁰[φ](0)`: the odd ones vanish, and
  `⟨∂_r^{2l}T, φ̃⟩ = Δˡφ(0)/C(l)` (`sphericalRepDeriv_two_mul_deltaSphericalRep_polarTest`,
  `C(l) = 2^{2l}l!/(2l)! · Γ(m/2 + l)/Γ(m/2)`), a multiple of `Δˡδ`: at `l = 1`, `(1/m)Δδ`;
* `exists_sphericalRepDeriv_one_ne` — the first derivatives of two spherical representations of
  `δ` differ on `V`, as [Bra18, p. 4] says;
* `exists_sphericalRepDeriv_two_ne` — **so do the second derivatives**, for `m ≥ 2`: the even order
  radial derivatives are not determined by `T` either, against [Bra18, p. 4].

The topology of `D(ℝ × S^{m−1})` is not built: the representations are linear functionals, the two
used here being visibly continuous.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ContDiff Distributions

namespace ClassicalAnalysis

variable {m : ℕ}

/-! ## Test functions on `ℝ × S^{m−1}` and the space `V` -/

variable (m) in
/-- **Test functions on `ℝ × S^{m−1}`**, read as the smooth functions on `ℝ × ℝ^m`. -/
def polarSmooth : Submodule ℝ (ℝ × EuclideanPoint m → ℝ) where
  carrier := {Ξ | ContDiff ℝ ∞ Ξ}
  add_mem' {a b} ha hb := show ContDiff ℝ ∞ (fun p => a p + b p) from
    (show ContDiff ℝ ∞ a from ha).add (show ContDiff ℝ ∞ b from hb)
  zero_mem' := show ContDiff ℝ ∞ (fun _ => (0 : ℝ)) from contDiff_const
  smul_mem' c Ξ ha := show ContDiff ℝ ∞ (fun p => c • Ξ p) from
    (show ContDiff ℝ ∞ Ξ from ha).const_smul c

theorem mem_polarSmooth {Ξ : ℝ × EuclideanPoint m → ℝ} : Ξ ∈ polarSmooth m ↔ ContDiff ℝ ∞ Ξ :=
  Iff.rfl

theorem contDiff_polarSmooth (Ξ : polarSmooth m) : ContDiff ℝ ∞ (Ξ : ℝ × EuclideanPoint m → ℝ) :=
  mem_polarSmooth.1 Ξ.2

theorem contDiff_polarTest (φ : 𝓓(euclideanOpens m, ℝ)) :
    ContDiff ℝ ∞ (fun p : ℝ × EuclideanPoint m => φ (p.1 • p.2)) :=
  φ.contDiff.comp (contDiff_fst.smul contDiff_snd)

variable (m) in
/-- **`φ ↦ φ̃`, `φ̃(r, ω) = φ(rω)`** [Bra18, §1, p. 3]: its image is the space `V`. -/
def polarTest : 𝓓(euclideanOpens m, ℝ) →ₗ[ℝ] polarSmooth m where
  toFun φ := ⟨fun p => φ (p.1 • p.2), mem_polarSmooth.2 (contDiff_polarTest φ)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem polarTest_apply (φ : 𝓓(euclideanOpens m, ℝ)) (r : ℝ) (v : EuclideanPoint m) :
    (polarTest m φ : ℝ × EuclideanPoint m → ℝ) (r, v) = φ (r • v) := rfl

/-! ## The radial derivatives -/

theorem contDiff_polarRadialDeriv (Ξ : polarSmooth m) (n : ℕ) :
    ContDiff ℝ ∞ (fun p : ℝ × EuclideanPoint m =>
      iteratedFDeriv ℝ n (Ξ : ℝ × EuclideanPoint m → ℝ) p (fun _ => ((1 : ℝ), (0 : EuclideanPoint m)))) :=
  (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => ℝ × EuclideanPoint m) ℝ
    (fun _ => ((1 : ℝ), (0 : EuclideanPoint m)))).contDiff.comp
    ((contDiff_polarSmooth Ξ).iteratedFDeriv_right (by simp))

variable (m) in
/-- **The radial derivative `∂_rⁿ` of test functions on `ℝ × S^{m−1}`**, the `n`-th derivative in the
first variable. -/
def polarRadialDeriv (n : ℕ) : polarSmooth m →ₗ[ℝ] polarSmooth m where
  toFun Ξ := ⟨fun p => iteratedFDeriv ℝ n (Ξ : ℝ × EuclideanPoint m → ℝ) p
    (fun _ => ((1 : ℝ), (0 : EuclideanPoint m))), mem_polarSmooth.2 (contDiff_polarRadialDeriv Ξ n)⟩
  map_add' Ξ Ψ := by
    ext p
    change iteratedFDeriv ℝ n (Ξ.1 + Ψ.1) p _ = _
    rw [iteratedFDeriv_add_apply ((contDiff_polarSmooth Ξ).contDiffAt.of_le (mod_cast le_top))
      ((contDiff_polarSmooth Ψ).contDiffAt.of_le (mod_cast le_top))]
    rfl
  map_smul' c Ξ := by
    ext p
    change iteratedFDeriv ℝ n (fun q => c * Ξ.1 q) p _ = c * _
    rw [show (fun q => c * Ξ.1 q) = c • Ξ.1 from rfl,
      iteratedFDeriv_const_smul_apply ((contDiff_polarSmooth Ξ).contDiffAt.of_le (mod_cast le_top))]
    rfl

/-- **`∂_rⁿΞ(r, v) = (d/ds)ⁿΞ(s, v)|_{s=r}`**. -/
theorem polarRadialDeriv_apply (n : ℕ) (Ξ : polarSmooth m) (r : ℝ) (v : EuclideanPoint m) :
    (polarRadialDeriv m n Ξ : ℝ × EuclideanPoint m → ℝ) (r, v) =
      iteratedDeriv n (fun s => (Ξ : ℝ × EuclideanPoint m → ℝ) (s, v)) r := by
  have h := iteratedDeriv_line isOpen_univ (contDiff_polarSmooth Ξ).contDiffOn
    ((0 : ℝ), v) ((1 : ℝ), (0 : EuclideanPoint m)) n (s := r) (mem_univ _)
  have hp : ∀ s : ℝ, ((0 : ℝ), v) + s • ((1 : ℝ), (0 : EuclideanPoint m)) = (s, v) := fun s => by
    ext <;> simp
  simp only [hp] at h
  exact h.symm

/-- **`∂_rⁿφ̃(r, v) = (d/ds)ⁿφ(sv)|_{s=r}`**. -/
theorem polarRadialDeriv_polarTest_apply (n : ℕ) (φ : 𝓓(euclideanOpens m, ℝ)) (r : ℝ)
    (v : EuclideanPoint m) :
    (polarRadialDeriv m n (polarTest m φ) : ℝ × EuclideanPoint m → ℝ) (r, v) =
      iteratedDeriv n (fun s => φ (s • v)) r :=
  polarRadialDeriv_apply n _ r v

/-- At `r = 0`: `∂_rⁿφ̃(0, v) = Dⁿφ(0)(v, …, v)`. -/
theorem polarRadialDeriv_polarTest_zero (n : ℕ) (φ : 𝓓(euclideanOpens m, ℝ))
    (v : EuclideanPoint m) :
    (polarRadialDeriv m n (polarTest m φ) : ℝ × EuclideanPoint m → ℝ) (0, v) =
      iteratedFDeriv ℝ n φ 0 (fun _ => v) := by
  rw [polarRadialDeriv_polarTest_apply, iteratedDeriv_comp_smul_eq φ.contDiff, zero_smul]

/-! ## Spherical representations -/

/-- **A spherical representation of `T`** [Bra18, §1, p. 3]: a functional on the test functions
on `ℝ × S^{m−1}` that restricts to `T` on `V`, `⟨R, φ̃⟩ = ⟨T, φ⟩`. -/
def IsSphericalRep (R : polarSmooth m →ₗ[ℝ] ℝ) (T : 𝓓(euclideanOpens m, ℝ) →ₗ[ℝ] ℝ) : Prop :=
  ∀ φ, R (polarTest m φ) = T φ

/-- **The radial derivatives of a spherical representation** [Bra18, (5)]:
`⟨∂_rⁿR, Ξ⟩ = (−1)ⁿ⟨R, ∂_rⁿΞ⟩`. -/
def sphericalRepDeriv (n : ℕ) (R : polarSmooth m →ₗ[ℝ] ℝ) : polarSmooth m →ₗ[ℝ] ℝ :=
  ((-1 : ℝ) ^ n) • (R ∘ₗ polarRadialDeriv m n)

theorem sphericalRepDeriv_apply (n : ℕ) (R : polarSmooth m →ₗ[ℝ] ℝ) (Ξ : polarSmooth m) :
    sphericalRepDeriv n R Ξ = (-1) ^ n * R (polarRadialDeriv m n Ξ) := rfl

/-- **[Bra18, (5)]**: `⟨∂_rR, Ξ⟩ = −⟨R, ∂_rΞ⟩`. -/
theorem sphericalRepDeriv_one_apply (R : polarSmooth m →ₗ[ℝ] ℝ) (Ξ : polarSmooth m) :
    sphericalRepDeriv 1 R Ξ = -R (polarRadialDeriv m 1 Ξ) := by
  rw [sphericalRepDeriv_apply, pow_one, neg_one_mul]

theorem integrable_polarSmooth_zero (Ξ : polarSmooth m) :
    Integrable (fun w : unitSphere m =>
      (Ξ : ℝ × EuclideanPoint m → ℝ) (0, euclideanSpaceEquiv m w)) (sphereMeasure m) :=
  integrable_sphereMeasure_of_continuous ((contDiff_polarSmooth Ξ).continuous.comp
    (continuous_const.prodMk ((euclideanSpaceEquiv m).continuous.comp continuous_subtype_val)))

variable (m) in
/-- **[Bra18, Example 1]**: `⟨T, Ξ⟩ = Σ⁰[Ξ(r, ω)]|_{r=0} = (1/a_m)∫_{S^{m−1}} Ξ(0, ω) dS(ω)`. -/
def deltaSphericalRep : polarSmooth m →ₗ[ℝ] ℝ where
  toFun Ξ := ((sphereMeasure m).real univ)⁻¹ *
    ∫ w, (Ξ : ℝ × EuclideanPoint m → ℝ) (0, euclideanSpaceEquiv m w) ∂sphereMeasure m
  map_add' Ξ Ψ := by
    rw [← mul_add, ← integral_add (integrable_polarSmooth_zero Ξ) (integrable_polarSmooth_zero Ψ)]
    rfl
  map_smul' c Ξ := by
    rw [RingHom.id_apply, smul_eq_mul, ← mul_assoc, mul_comm c, mul_assoc, ← smul_eq_mul c,
      ← integral_smul]
    rfl

/-- The evaluation at `(0, v)`, `⟨R_v, Ξ⟩ = Ξ(0, v)`. -/
def pointSphericalRep (v : EuclideanPoint m) : polarSmooth m →ₗ[ℝ] ℝ where
  toFun Ξ := (Ξ : ℝ × EuclideanPoint m → ℝ) (0, v)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- **[Bra18, Example 1]**: `Σ⁰[Ξ](0)` is a spherical representation of `δ`, by
`Σ⁰[φ](0) = φ(0)` (2). -/
theorem isSphericalRep_deltaSphericalRep (hm : 0 < m) :
    IsSphericalRep (deltaSphericalRep m) (deltaLinear m) := fun φ => by
  change ((sphereMeasure m).real univ)⁻¹ * sphereIntegralRadial m φ 0 = φ 0
  rw [sphereIntegralRadial_zero, inv_mul_cancel_left₀ (sphereMeasure_real_univ_pos hm).ne']

/-- **The evaluation at `(0, v)` is a spherical representation of `δ`** too, for every `v`: the
representations of `δ` are many. -/
theorem isSphericalRep_pointSphericalRep (v : EuclideanPoint m) :
    IsSphericalRep (pointSphericalRep v) (deltaLinear m) := fun φ => by
  change φ ((0 : ℝ) • v) = φ 0
  rw [zero_smul]

/-- **The radial derivatives of Example 1's representation on `V`**: `⟨∂_rⁿT, φ̃⟩ =
(−1)ⁿ{∂_rⁿΣ⁰[φ](r)}|_{r=0}`. -/
theorem sphericalRepDeriv_deltaSphericalRep_polarTest (n : ℕ) (φ : 𝓓(euclideanOpens m, ℝ)) :
    sphericalRepDeriv n (deltaSphericalRep m) (polarTest m φ) =
      (-1) ^ n * iteratedDeriv n (sphericalMean m φ) 0 := by
  rw [sphericalRepDeriv_apply]
  congr 1
  have hM := contDiff_sphereIntegralRadial (m := m) φ.contDiff
  have hd : iteratedDeriv n (sphericalMean m φ) 0 =
      ((sphereMeasure m).real univ)⁻¹ * iteratedDeriv n (sphereIntegralRadial m φ) 0 :=
    iteratedDeriv_const_mul _ (hM.contDiffAt.of_le (mod_cast le_top))
  rw [hd, iteratedDeriv_sphereIntegralRadial_zero φ.contDiff]
  change ((sphereMeasure m).real univ)⁻¹ * ∫ w, (polarRadialDeriv m n (polarTest m φ) :
    ℝ × EuclideanPoint m → ℝ) (0, euclideanSpaceEquiv m w) ∂sphereMeasure m = _
  simp only [polarRadialDeriv_polarTest_zero]
  rfl

/-- **The odd radial derivatives of Example 1's representation vanish on `V`**, `Σ⁰[φ]` being
even. -/
theorem sphericalRepDeriv_odd_deltaSphericalRep_polarTest (hm : 0 < m) {n : ℕ} (hn : Odd n)
    (φ : 𝓓(euclideanOpens m, ℝ)) :
    sphericalRepDeriv n (deltaSphericalRep m) (polarTest m φ) = 0 := by
  rw [sphericalRepDeriv_deltaSphericalRep_polarTest,
    (sphericalMean_taylor hm φ.contDiff φ.hasCompactSupport).2.2.2.1 n hn, mul_zero]

/-- **The even radial derivatives of Example 1's representation on `V`**: `⟨∂_r^{2l}T, φ̃⟩ =
Δˡφ(0)/C(l)`, `C(l) = 2^{2l}l!/(2l)! · Γ(m/2 + l)/Γ(m/2)` — a multiple of `Δˡδ`, a distribution
on `ℝ^m` in its own right. -/
theorem sphericalRepDeriv_two_mul_deltaSphericalRep_polarTest (hm : 0 < m) (l : ℕ)
    (φ : 𝓓(euclideanOpens m, ℝ)) :
    sphericalRepDeriv (2 * l) (deltaSphericalRep m) (polarTest m φ) =
      (hessianTrace^[l] ⇑φ) 0 / sphericalMeanCoeff m l := by
  rw [sphericalRepDeriv_deltaSphericalRep_polarTest, pow_mul, neg_one_sq, one_pow, one_mul]
  have h := (sphericalMean_taylor hm φ.contDiff φ.hasCompactSupport).2.2.2.2 l
  have hC := (sphericalMeanCoeff_pos hm l).ne'
  have hs : ((-1 : ℝ) ^ l) ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [mul_assoc] at h
  rw [mul_left_cancel₀ hs h]
  field_simp

/-- **At `l = 1`: `⟨∂_r²T, φ̃⟩ = (1/m)Δφ(0)`**, `C(1) = m`. -/
theorem sphericalRepDeriv_two_deltaSphericalRep_polarTest (hm : 0 < m)
    (φ : 𝓓(euclideanOpens m, ℝ)) :
    sphericalRepDeriv 2 (deltaSphericalRep m) (polarTest m φ) = hessianTrace (⇑φ) 0 / m := by
  have h := sphericalRepDeriv_two_mul_deltaSphericalRep_polarTest hm 1 φ
  rw [mul_one, Function.iterate_one] at h
  rw [h]
  congr 1
  rw [sphericalMeanCoeff, Nat.cast_one, Real.Gamma_add_one (by positivity)]
  have hg := (Real.Gamma_pos_of_pos (show (0 : ℝ) < m / 2 by positivity)).ne'
  norm_num [Nat.factorial]
  field_simp

/-! ## The radial derivatives depend on the representation -/

/-- `(d/ds)(s h(s))|_{s=0} = h(0)`. -/
theorem deriv_mul_self_zero {h : ℝ → ℝ} (hh : Differentiable ℝ h) :
    deriv (fun s => s * h s) 0 = h 0 := by
  have := ((hasDerivAt_id' (0 : ℝ)).fun_mul (hh 0).hasDerivAt).deriv
  simpa using this

/-- `(d/ds)²(s² h(s))|_{s=0} = 2h(0)`. -/
theorem iteratedDeriv_two_sq_mul_zero {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h) :
    iteratedDeriv 2 (fun s => s ^ 2 * h s) 0 = 2 * h 0 := by
  have hd : Differentiable ℝ h := hh.differentiable (by norm_num)
  have hd' : Differentiable ℝ (deriv h) := (hh.iterate_deriv' 1 1).differentiable (by norm_num)
  have h1 : deriv (fun s => s ^ 2 * h s) = fun s => 2 * s * h s + s ^ 2 * deriv h s := by
    funext s
    have := ((hasDerivAt_pow 2 s).fun_mul (hd s).hasDerivAt).deriv
    rw [this]
    push_cast
    ring
  rw [iteratedDeriv_succ, iteratedDeriv_one, h1]
  have := (((hasDerivAt_id (0 : ℝ)).const_mul 2).mul (hd 0).hasDerivAt).add
    ((hasDerivAt_pow 2 (0 : ℝ)).mul (hd' 0).hasDerivAt)
  simp only [id, mul_one, mul_zero, zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow] at this
  convert this.deriv using 1
  · simp

/-- `D¹(xⱼχ)(0)(v) = vⱼχ(0)`. -/
theorem iteratedFDeriv_one_coordMul_zero (j : Fin m) (χ : 𝓓(euclideanOpens m, ℝ))
    (v : EuclideanPoint m) :
    iteratedFDeriv ℝ 1 (testCoordMul m j χ) 0 (fun _ => v) = v j * χ 0 := by
  rw [← zero_smul ℝ v, ← iteratedDeriv_comp_smul_eq (testCoordMul m j χ).contDiff, zero_smul,
    iteratedDeriv_one, coe_testCoordMul]
  have hc : (fun s : ℝ => (s • v) j * χ (s • v)) = fun s => s * (v j * χ (s • v)) := by
    funext s
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  have hd : Differentiable ℝ (fun s : ℝ => v j * χ (s • v)) := by
    intro s
    exact ((χ.contDiff.differentiable (by simp)).differentiableAt.comp s
      ((differentiable_id.smul_const v) s)).const_mul (v j)
  rw [hc, deriv_mul_self_zero hd]
  simp

/-- `D²(xⱼ²χ)(0)(v, v) = 2vⱼ²χ(0)`. -/
theorem iteratedFDeriv_two_coordMul_coordMul_zero (j : Fin m) (χ : 𝓓(euclideanOpens m, ℝ))
    (v : EuclideanPoint m) :
    iteratedFDeriv ℝ 2 (testCoordMul m j (testCoordMul m j χ)) 0 (fun _ => v) =
      2 * (v j ^ 2 * χ 0) := by
  rw [← zero_smul ℝ v, ← iteratedDeriv_comp_smul_eq
    (testCoordMul m j (testCoordMul m j χ)).contDiff, zero_smul, coe_testCoordMul]
  have hc : (fun s : ℝ => (s • v) j * (testCoordMul m j χ) (s • v)) =
      fun s => s ^ 2 * (v j ^ 2 * χ (s • v)) := by
    funext s
    rw [coe_testCoordMul]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  have hcd : ContDiff ℝ 2 (fun s : ℝ => v j ^ 2 * χ (s • v)) :=
    (contDiff_const.mul (χ.contDiff.comp (contDiff_id.smul contDiff_const))).of_le
      (by simp)
  rw [hc, iteratedDeriv_two_sq_mul_zero hcd]
  simp

/-- **[Bra18, §1, p. 4]**: the first radial derivatives of two spherical representations of the
same distribution differ on `V` (`m ≥ 1`): for `δ`, Example 1's representation gives `0`, the
evaluation at `(0, e₀)` gives `−∂₀φ(0)`. -/
theorem exists_sphericalRepDeriv_one_ne (hm : 0 < m) :
    ∃ R₁ R₂ : polarSmooth m →ₗ[ℝ] ℝ, IsSphericalRep R₁ (deltaLinear m) ∧
      IsSphericalRep R₂ (deltaLinear m) ∧ ∃ φ : 𝓓(euclideanOpens m, ℝ),
        sphericalRepDeriv 1 R₁ (polarTest m φ) ≠ sphericalRepDeriv 1 R₂ (polarTest m φ) := by
  set j : Fin m := ⟨0, hm⟩
  refine ⟨deltaSphericalRep m, pointSphericalRep (Pi.single j 1),
    isSphericalRep_deltaSphericalRep hm, isSphericalRep_pointSphericalRep _,
    testCoordMul m j (originBumpTest m), ?_⟩
  rw [sphericalRepDeriv_odd_deltaSphericalRep_polarTest hm odd_one, sphericalRepDeriv_one_apply]
  change (0 : ℝ) ≠ -(polarRadialDeriv m 1 (polarTest m _) : ℝ × EuclideanPoint m → ℝ) (0, _)
  rw [polarRadialDeriv_polarTest_zero, iteratedFDeriv_one_coordMul_zero, originBumpTest_zero]
  simp

/-- **The even radial derivatives depend on the representation too** (`m ≥ 2`), against
[Bra18, §1, p. 4] ("even order derivatives … are well-defined instead … `∂_r^{2ℓ}Ξ` belongs to
`D_E(ℝ × S^{m−1})` which enables restriction to test functions in `V` in an unambiguous way"): for
`δ` and `φ = x₁²χ`, `χ = 1` near `0`, Example 1's representation gives `⟨∂_r²T, φ̃⟩ = (1/m)Δφ(0) =
2/m`, the evaluation at `(0, e₀)` gives `∂₀²φ(0) = 0`. `∂_r²φ̃` is even but not in `V`. -/
theorem exists_sphericalRepDeriv_two_ne (hm : 2 ≤ m) :
    ∃ R₁ R₂ : polarSmooth m →ₗ[ℝ] ℝ, IsSphericalRep R₁ (deltaLinear m) ∧
      IsSphericalRep R₂ (deltaLinear m) ∧ ∃ φ : 𝓓(euclideanOpens m, ℝ),
        sphericalRepDeriv 2 R₁ (polarTest m φ) ≠ sphericalRepDeriv 2 R₂ (polarTest m φ) := by
  have hm0 : 0 < m := by omega
  set i : Fin m := ⟨0, hm0⟩
  set j : Fin m := ⟨1, by omega⟩
  have hij : i ≠ j := by simp [i, j, Fin.ext_iff]
  set φ := testCoordMul m j (testCoordMul m j (originBumpTest m))
  refine ⟨deltaSphericalRep m, pointSphericalRep (Pi.single i 1),
    isSphericalRep_deltaSphericalRep hm0, isSphericalRep_pointSphericalRep _, φ, ?_⟩
  rw [sphericalRepDeriv_two_deltaSphericalRep_polarTest hm0, sphericalRepDeriv_apply]
  change _ ≠ (-1) ^ 2 * (polarRadialDeriv m 2 (polarTest m φ) : ℝ × EuclideanPoint m → ℝ) (0, _)
  rw [polarRadialDeriv_polarTest_zero, iteratedFDeriv_two_coordMul_coordMul_zero]
  have hL : hessianTrace (⇑φ) 0 = 2 := by
    rw [hessianTrace]
    simp only [φ, iteratedFDeriv_two_coordMul_coordMul_zero, originBumpTest_zero, mul_one]
    rw [Finset.sum_eq_single j (fun k _ hk => by simp [Ne.symm hk])
      (by simp)]
    simp
  rw [hL, Pi.single_eq_of_ne hij.symm]
  have : (0 : ℝ) < m := by exact_mod_cast hm0
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, mul_zero,
    div_eq_zero_iff, Nat.cast_eq_zero, false_or]
  omega

end ClassicalAnalysis
