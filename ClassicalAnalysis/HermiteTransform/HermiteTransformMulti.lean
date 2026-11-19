/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.HermiteTransform.HermiteTransform
public import Mathlib.MeasureTheory.Integral.Pi
public import ClassicalAnalysis.Operator.MultiIndexIterate

/-!
# The classical higher dimensional Hermite transform

The tensor product Hermite transform on `ℝᵐ` of [BDeSS03, §3], for a scale `σ > 0`, with the
points of `ℝᵐ` in `EuclideanSpace ℝ (Fin m)`. The source indexes its objects by nested indices
`i₁ ≥ i₂ ≥ … ≥ iₘ ≥ 0` with exponents `i₁ − i₂, …, iₘ`; here they are indexed by the multi-index
`α : Fin m → ℕ` of these exponents, `αⱼ = iⱼ − iⱼ₊₁` (so `iⱼ = αⱼ + ⋯ + αₘ`), with
`|α| = ∑ⱼ αⱼ = i₁` and `α! = ∏ⱼ αⱼ!`.

## Main results

* `hermiteWindowMulti_eq_prod`, `hermiteTransformPolyMulti_eq_prod` — the window
  `Ṽ^σ(x) = (√π σ)^{−m/2} e^{−|x|²/(2σ²)}` and the polynomials
  `G_α^σ(x) = (2^{|α|} α!)^{−1/2} ∏ⱼ H_{αⱼ}(xⱼ/σ)` are separable,
  `Ṽ^σ(x) = ∏ⱼ Ṽ^σ(xⱼ)`, `G_α^σ(x) = ∏ⱼ G_{αⱼ}^σ(xⱼ)`;
* `integral_hermiteWindowMulti_sq_mul_hermiteTransformPolyMulti` — the orthonormality
  `∫ (Ṽ^σ)² G_α^σ G_β^σ = δ_{αβ}`;
* `ae_eq_zero_of_integral_mul_prod_eq_zero`, `ae_eq_zero_of_integral_mul_prod_pi_eq_zero` —
  products of complete families of `L²` functions are complete in `L²` of the product measure;
* `hermiteTransformBasisMulti` — the translates `K_α^σ(· − a) = Ṽ^σ(· − a) G_α^σ(· − a)` form a
  Hilbert basis of `L²(ℝᵐ)`; `hasSum_hermiteCoefficientMulti_smul_hermiteTransformLpMulti` and
  `hasSum_hermiteCoefficientMulti_sq` — the localized decomposition and Parseval's theorem, with
  the coefficients `L_α^σ(a) = ∫ L(x) G_α^σ(x − a) (Ṽ^σ(x − a))² dx`;
* `hermiteFilterMulti_eq`, `hermiteFilterMulti_eq_prod`,
  `hermiteFilterMulti_eq_euclideanPartialMulti` — the filter functions
  `D_α^σ(x) = (Ṽ^σ(−x))² G_α^σ(−x)` in closed form, as products and as derivatives
  `σ^{|α|} (2^{|α|} α!)^{−1/2} (√π σ)^{−m} ∂^α e^{−|x|²/σ²}` of a Gaussian, with the partial
  derivatives `euclideanPartial`, `euclideanPartialMulti`;
  `hermiteCoefficientMulti_eq_convolution` — the coefficients are `L ⋆ D_α^σ`.

The objects of the pattern-function expansion are in
`ClassicalAnalysis/HermiteTransform/HermiteTransformMultiPattern.lean`, the generating functions in
`ClassicalAnalysis/HermiteTransform/HermiteTransformGenerating.lean`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Real MeasureTheory Filter Topology

namespace ClassicalAnalysis

/-! ### Products of complete families -/

section Tensor

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- **Cauchy–Schwarz** for square integrable functions: `(∫ f g)² ≤ ∫ f² ∫ g²`. -/
theorem integral_mul_sq_le {f g : X → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ x, f x * g x ∂μ) ^ 2 ≤ (∫ x, f x ^ 2 ∂μ) * ∫ x, g x ^ 2 ∂μ := by
  have h := abs_real_inner_le_norm (hf.toLp f) (hg.toLp g)
  rw [real_inner_toLp_toLp] at h
  have hf2 : ‖hf.toLp f‖ ^ 2 = ∫ x, f x ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, real_inner_toLp_toLp]; simp only [sq]
  have hg2 : ‖hg.toLp g‖ ^ 2 = ∫ x, g x ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, real_inner_toLp_toLp]; simp only [sq]
  rw [← hf2, ← hg2, ← mul_pow, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) h 2

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}

/-- `(x, y) ↦ e(x) f(y)` is square integrable for the product measure. -/
theorem memLp_mul_prod {e : X → ℝ} {f : Y → ℝ} (he : MemLp e 2 μ) (hf : MemLp f 2 ν) :
    MemLp (fun z : X × Y => e z.1 * f z.2) 2 (μ.prod ν) := by
  refine (memLp_two_iff_integrable_sq
    (he.aestronglyMeasurable.comp_fst.mul hf.aestronglyMeasurable.comp_snd)).2 ?_
  refine (he.integrable_sq.mul_prod hf.integrable_sq).congr (ae_of_all _ fun z => ?_)
  simp only [Pi.mul_apply, mul_pow]

/-- **Products of complete families are complete** in `L²(μ × ν)`: if `(eᵢ)` and `(fⱼ)` are
families of square integrable functions, `(fⱼ)` countable, such that only `0` is orthogonal to all
of them, then a square integrable `F` on `X × Y` orthogonal to all `eᵢ(x) fⱼ(y)` vanishes a.e. -/
theorem ae_eq_zero_of_integral_mul_prod_eq_zero [SFinite μ] [SFinite ν] {ι κ : Type*}
    [Countable κ] {e : ι → X → ℝ} {f : κ → Y → ℝ} (hf : ∀ j, MemLp (f j) 2 ν)
    (hce : ∀ g : X → ℝ, MemLp g 2 μ → (∀ i, ∫ x, g x * e i x ∂μ = 0) → g =ᵐ[μ] 0)
    (hcf : ∀ g : Y → ℝ, MemLp g 2 ν → (∀ j, ∫ y, g y * f j y ∂ν = 0) → g =ᵐ[ν] 0)
    (he : ∀ i, MemLp (e i) 2 μ)
    {F : X × Y → ℝ} (hF : MemLp F 2 (μ.prod ν))
    (h : ∀ i j, ∫ z, F z * (e i z.1 * f j z.2) ∂(μ.prod ν) = 0) : F =ᵐ[μ.prod ν] 0 := by
  have hF2 : Integrable (fun z => F z ^ 2) (μ.prod ν) := hF.integrable_sq
  have hsl : ∀ᵐ x ∂μ, MemLp (fun y => F (x, y)) 2 ν := by
    filter_upwards [hF.aestronglyMeasurable.prodMk_left, hF2.prod_right_ae] with x h1 h2
    exact (memLp_two_iff_integrable_sq h1).2 h2
  have hA : Integrable (fun x => ∫ y, F (x, y) ^ 2 ∂ν) μ := hF2.integral_prod_left
  set g : κ → X → ℝ := fun j x => ∫ y, F (x, y) * f j y ∂ν
  have hg : ∀ j, MemLp (g j) 2 μ := fun j => by
    have hm : AEStronglyMeasurable (g j) μ :=
      (hF.aestronglyMeasurable.mul (hf j).aestronglyMeasurable.comp_snd).integral_prod_right'
    refine (memLp_two_iff_integrable_sq hm).2 ?_
    refine Integrable.mono' (hA.mul_const (∫ y, f j y ^ 2 ∂ν)) (hm.pow 2) ?_
    filter_upwards [hsl] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact integral_mul_sq_le hx (hf j)
  have hg0 : ∀ j, g j =ᵐ[μ] 0 := fun j => hce _ (hg j) fun i => by
    have hint : Integrable (fun z : X × Y => F z * (e i z.1 * f j z.2)) (μ.prod ν) :=
      hF.integrable_mul (memLp_mul_prod (he i) (hf j))
    rw [← h i j, integral_prod _ hint]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [g]
    rw [← integral_mul_const]
    congr 1; funext y; ring
  have hall : ∀ᵐ x ∂μ, ∀ j, g j x = 0 := ae_all_iff.2 hg0
  have hz : ∀ᵐ x ∂μ, ∫ y, F (x, y) ^ 2 ∂ν = 0 := by
    filter_upwards [hsl, hall] with x h1 h2
    have h3 := hcf _ h1 fun j => h2 j
    rw [integral_congr_ae (h3.mono fun y (hy : F (x, y) = 0) =>
      show F (x, y) ^ 2 = (0 : Y → ℝ) y by rw [hy]; simp)]
    simp
  have htot : ∫ z, F z ^ 2 ∂(μ.prod ν) = 0 := by
    rw [integral_prod _ hF2, integral_congr_ae hz]; simp
  have := (integral_eq_zero_iff_of_nonneg (fun z => sq_nonneg (F z)) hF2).1 htot
  filter_upwards [this] with z hz
  simpa using hz

end Tensor

/-- A product `∏ⱼ eⱼ(xⱼ)` of square integrable functions of one variable is square integrable on
`ℝᵐ = Fin m → ℝ`. -/
theorem memLp_prod_pi {m : ℕ} {e : Fin m → ℝ → ℝ} (he : ∀ j, MemLp (e j) 2 volume) :
    MemLp (fun x : Fin m → ℝ => ∏ j, e j (x j)) 2 volume := by
  refine (memLp_two_iff_integrable_sq (Finset.aestronglyMeasurable_fun_prod _ fun j _ =>
    (he j).aestronglyMeasurable.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_eval _ j))).2 ?_
  refine (Integrable.fintype_prod (f := fun j t => e j t ^ 2) fun j => (he j).integrable_sq).congr
    (ae_of_all _ fun x => ?_)
  simp only [Finset.prod_pow, Function.comp_apply, Function.eval]

/-- **Tensor products of complete families on the line are complete** in `L²(ℝᵐ)`,
`ℝᵐ = Fin m → ℝ`: if for each coordinate `j` the square integrable `(e j n)ₙ` admit only `0` as an
orthogonal function, then so do the products `∏ⱼ e j (αⱼ) (xⱼ)`, `α ∈ ℕᵐ`; by induction on `m`
with `ae_eq_zero_of_integral_mul_prod_eq_zero`. -/
theorem ae_eq_zero_of_integral_mul_prod_pi_eq_zero : ∀ {m : ℕ} {e : Fin m → ℕ → ℝ → ℝ},
    (∀ j n, MemLp (e j n) 2 volume) →
    (∀ j (g : ℝ → ℝ), MemLp g 2 volume → (∀ n, ∫ t, g t * e j n t = 0) → g =ᵐ[volume] 0) →
    ∀ {F : (Fin m → ℝ) → ℝ}, MemLp F 2 volume →
    (∀ α : Fin m → ℕ, ∫ x, F x * ∏ j, e j (α j) (x j) = 0) → F =ᵐ[volume] 0
  | 0, e, _, _, F, _, h => by
    have h0 := h Fin.elim0
    simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one] at h0
    rw [volume_pi, Measure.pi_of_empty (x := Fin.elim0), integral_dirac] at h0
    rw [volume_pi, Measure.pi_of_empty (x := Fin.elim0)]
    refine ae_of_all _ fun x => ?_
    rw [Subsingleton.elim x Fin.elim0]
    exact h0
  | m + 1, e, he, hc, F, hF, h => by
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => (volume : Measure ℝ)) 0
    set Φ := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
    have hF' : MemLp (F ∘ Φ.symm) 2 ((volume : Measure ℝ).prod volume) :=
      hF.comp_measurePreserving hmp.symm
    have key := ae_eq_zero_of_integral_mul_prod_eq_zero (μ := (volume : Measure ℝ))
      (ν := (volume : Measure (Fin m → ℝ))) (e := e 0)
      (f := fun β : Fin m → ℕ => fun y : Fin m → ℝ => ∏ j, e j.succ (β j) (y j))
      (fun β => memLp_prod_pi fun j => he _ _) (hc 0)
      (fun g hg hg0 => ae_eq_zero_of_integral_mul_prod_pi_eq_zero (fun j => he j.succ)
        (fun j => hc j.succ) hg hg0) (he 0) hF' fun i β => by
      rw [← h (Fin.cons i β)]
      have := hmp.symm.integral_comp'
        (g := fun x => F x * ∏ j, e j ((Fin.cons i β : Fin (m + 1) → ℕ) j) (x j))
      refine Eq.trans ?_ this
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      simp only [Function.comp_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Φ,
        MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Equiv.coe_fn_mk,
        Fin.insertNth_zero', Fin.cons_zero, Fin.cons_succ]
    have := hmp.quasiMeasurePreserving.ae_eq_comp key
    filter_upwards [this] with x hx
    simpa only [Function.comp_apply, MeasurableEquiv.symm_apply_apply, Pi.zero_apply] using hx

/-! ### Integrals on `ℝᵐ` -/

section Euclidean

variable {m : ℕ}

/-- The Bochner integral on `EuclideanSpace ℝ (Fin m)` is the integral on `Fin m → ℝ`. -/
theorem integral_euclideanSpace_eq (f : EuclideanSpace ℝ (Fin m) → ℝ) :
    ∫ x, f x = ∫ y : Fin m → ℝ, f (WithLp.toLp 2 y) :=
  ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin m)).symm.integral_comp' f).symm

/-- **Fubini's theorem for products** on `ℝᵐ`: `∫ ∏ⱼ fⱼ(xⱼ) dx = ∏ⱼ ∫ fⱼ`. -/
theorem integral_euclideanSpace_prod (f : Fin m → ℝ → ℝ) :
    ∫ x : EuclideanSpace ℝ (Fin m), ∏ j, f j (x j) = ∏ j, ∫ t, f j t := by
  rw [integral_euclideanSpace_eq]
  exact integral_fintype_prod_volume_eq_prod (E := fun _ => ℝ) f

/-- A product `∏ⱼ eⱼ(xⱼ)` of square integrable functions is square integrable on `ℝᵐ`. -/
theorem memLp_euclideanSpace_prod {e : Fin m → ℝ → ℝ} (he : ∀ j, MemLp (e j) 2 volume) :
    MemLp (fun x : EuclideanSpace ℝ (Fin m) => ∏ j, e j (x j)) 2 volume :=
  (memLp_prod_pi he).comp_measurePreserving (PiLp.volume_preserving_ofLp (Fin m))

/-- `F ∈ L²(ℝᵐ)` read on `Fin m → ℝ`. -/
theorem memLp_comp_toLp {F : EuclideanSpace ℝ (Fin m) → ℝ} (hF : MemLp F 2 volume) :
    MemLp (fun y : Fin m → ℝ => F (WithLp.toLp 2 y)) 2 volume :=
  hF.comp_measurePreserving (PiLp.volume_preserving_toLp (Fin m))

/-- **Tensor products of complete families on the line are complete** in `L²(ℝᵐ)`, on
`EuclideanSpace ℝ (Fin m)`. -/
theorem ae_eq_zero_of_integral_mul_prod_euclidean_eq_zero {e : Fin m → ℕ → ℝ → ℝ}
    (he : ∀ j n, MemLp (e j n) 2 volume)
    (hc : ∀ j (g : ℝ → ℝ), MemLp g 2 volume → (∀ n, ∫ t, g t * e j n t = 0) → g =ᵐ[volume] 0)
    {F : EuclideanSpace ℝ (Fin m) → ℝ} (hF : MemLp F 2 volume)
    (h : ∀ α : Fin m → ℕ, ∫ x, F x * ∏ j, e j (α j) (x j) = 0) : F =ᵐ[volume] 0 := by
  have h0 := ae_eq_zero_of_integral_mul_prod_pi_eq_zero he hc (memLp_comp_toLp hF) fun α => by
    rw [← h α, integral_euclideanSpace_eq]
  have := (PiLp.volume_preserving_ofLp (Fin m)).quasiMeasurePreserving.ae_eq_comp h0
  filter_upwards [this] with x hx
  simpa using hx

end Euclidean

/-! ### Partial derivatives on `ℝᵐ` -/

section Partial

variable {m : ℕ}

/-- The partial derivative `∂f/∂xⱼ (x)` of a function on `ℝᵐ`, the derivative of `f` along the
`j`-th coordinate line through `x` (the line derivative in the direction `eⱼ`). -/
def euclideanPartial (j : Fin m) (f : EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) : ℝ :=
  lineDeriv ℝ f x (EuclideanSpace.single j 1)

/-- The partial derivative `∂^α f = ∂^{α₀}/∂x₀^{α₀} ⋯ ∂^{α_{m−1}}/∂x_{m−1}^{α_{m−1}} f` of a
multi-index `α : Fin m → ℕ`, the last coordinate differentiated first as in [BDeSS03, §3]. -/
def euclideanPartialMulti (α : Fin m → ℕ) (f : EuclideanSpace ℝ (Fin m) → ℝ) :
    EuclideanSpace ℝ (Fin m) → ℝ :=
  multiIndexIterate euclideanPartial α f

@[deprecated (since := "2026-11-18")] alias euclideanMultiPartial := euclideanPartialMulti

/-- **The partial derivative of a product** `∏ᵢ φᵢ(xᵢ)` in `xⱼ` differentiates the `j`-th
factor. -/
theorem euclideanPartial_prod (j : Fin m) (φ : Fin m → ℝ → ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    euclideanPartial j (fun y => ∏ i, φ i (y i)) x =
      ∏ i, Function.update φ j (deriv (φ j)) i (x i) := by
  classical
  have h1 : (fun t : ℝ => ∏ i, φ i ((x + t • EuclideanSpace.single j (1 : ℝ)) i)) =
      fun t => φ j (x j + t) * ∏ i ∈ Finset.univ.erase j, φ i (x i) := by
    funext t
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    congr 1
    · simp
    · refine Finset.prod_congr rfl fun i hi => ?_
      simp [Finset.ne_of_mem_erase hi]
  unfold euclideanPartial lineDeriv
  rw [h1, deriv_mul_const_field, deriv_comp_const_add, add_zero,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]

/-- `∂ⁿ/∂xⱼⁿ ∏ᵢ φᵢ(xᵢ)` differentiates the `j`-th factor `n` times. -/
theorem iterate_euclideanPartial_prod (j : Fin m) (n : ℕ) (φ : Fin m → ℝ → ℝ) :
    (euclideanPartial j)^[n] (fun y => ∏ i, φ i (y i)) =
      fun x => ∏ i, Function.update φ j (iteratedDeriv n (φ j)) i (x i) := by
  induction n with
  | zero =>
    funext x
    simp only [Function.iterate_zero, id_eq, iteratedDeriv_zero, Function.update_eq_self]
  | succ n ih =>
    funext x
    rw [Function.iterate_succ_apply', ih, euclideanPartial_prod, Function.update_idem,
      Function.update_self, iteratedDeriv_succ]

/-- **`∂^α` of a product** `∏ᵢ φᵢ(xᵢ)` is `∏ᵢ φᵢ^{(αᵢ)}(xᵢ)`. -/
theorem euclideanPartialMulti_prod (α : Fin m → ℕ) (φ : Fin m → ℝ → ℝ) :
    euclideanPartialMulti α (fun y => ∏ i, φ i (y i)) =
      fun x => ∏ i, iteratedDeriv (α i) (φ i) (x i) := by
  classical
  have key : ∀ l : List (Fin m), l.Nodup →
      l.foldr (fun j g => (euclideanPartial j)^[α j] g) (fun y => ∏ i, φ i (y i)) =
        fun x => ∏ i, (if i ∈ l then iteratedDeriv (α i) (φ i) else φ i) (x i) := by
    intro l hl
    induction l with
    | nil => simp
    | cons j l ih =>
      rw [List.nodup_cons] at hl
      rw [List.foldr_cons, ih hl.2, iterate_euclideanPartial_prod]
      funext x
      refine Finset.prod_congr rfl fun i _ => ?_
      by_cases hij : i = j
      · subst hij
        simp [hl.1]
      · rw [Function.update_of_ne hij]
        simp [hij]
  unfold euclideanPartialMulti multiIndexIterate
  rw [key _ (List.nodup_finRange m)]
  simp

@[deprecated (since := "2026-11-18")] alias euclideanMultiPartial_prod := euclideanPartialMulti_prod

end Partial

/-! ### The window, the polynomials `G_α^σ` and the functions `K_α^σ` -/

section Hermite

variable {m : ℕ}

/-- The Gaussian window `Ṽ^σ(x) = (1/√(√π σ))ᵐ exp(−(x₁² + ⋯ + xₘ²)/(2σ²))` on `ℝᵐ`
[BDeSS03, §3]. -/
def hermiteWindowMulti (σ : ℝ) (x : EuclideanSpace ℝ (Fin m)) : ℝ :=
  (1 / √(√π * σ)) ^ m * rexp (-(∑ j, x j ^ 2) / (2 * σ ^ 2))

/-- The polynomials `G_α^σ(x) = (2^{|α|} α!)^{−1/2} ∏ⱼ H_{αⱼ}(xⱼ/σ)` on `ℝᵐ` [BDeSS03, §3],
`|α| = ∑ⱼ αⱼ`, `α! = ∏ⱼ αⱼ!`. -/
def hermiteTransformPolyMulti (σ : ℝ) (α : Fin m → ℕ) (x : EuclideanSpace ℝ (Fin m)) : ℝ :=
  1 / √(2 ^ (∑ j, α j) * ∏ j, ((α j).factorial : ℝ)) * ∏ j, physHermite (α j) (x j / σ)

/-- The orthonormal functions `K_α^σ = Ṽ^σ G_α^σ` on `ℝᵐ`. -/
def hermiteTransformFunctionMulti (σ : ℝ) (α : Fin m → ℕ) (x : EuclideanSpace ℝ (Fin m)) : ℝ :=
  hermiteWindowMulti σ x * hermiteTransformPolyMulti σ α x

/-- **The window is separable** [BDeSS03, §3]: `Ṽ^σ(x) = Ṽ^σ(x₁) ⋯ Ṽ^σ(xₘ)`. -/
theorem hermiteWindowMulti_eq_prod (σ : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    hermiteWindowMulti σ x = ∏ j, hermiteWindow σ (x j) := by
  simp only [hermiteWindowMulti, hermiteWindow, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, ← Real.exp_sum, one_div]
  congr 2
  rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
  simp only [neg_div]

/-- `Ṽ^σ(x) = (√π σ)^{−m/2} e^{−|x|²/(2σ²)}`. -/
theorem hermiteWindowMulti_eq_norm (σ : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    hermiteWindowMulti σ x = (1 / √(√π * σ)) ^ m * rexp (-‖x‖ ^ 2 / (2 * σ ^ 2)) := by
  rw [hermiteWindowMulti, EuclideanSpace.real_norm_sq_eq]

/-- **The polynomials are separable** [BDeSS03, §3]: `G_α^σ(x) = G_{α₁}^σ(x₁) ⋯ G_{αₘ}^σ(xₘ)`. -/
theorem hermiteTransformPolyMulti_eq_prod (σ : ℝ) (α : Fin m → ℕ)
    (x : EuclideanSpace ℝ (Fin m)) :
    hermiteTransformPolyMulti σ α x = ∏ j, hermiteTransformPoly σ (α j) (x j) := by
  simp only [hermiteTransformPolyMulti, hermiteTransformPoly, Finset.prod_mul_distrib]
  congr 1
  rw [one_div, Finset.prod_inv_distrib, ← Real.sqrt_prod _ fun j _ => by positivity,
    Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

/-- `K_α^σ(x) = ∏ⱼ K_{αⱼ}^σ(xⱼ)`. -/
theorem hermiteTransformFunctionMulti_eq_prod (σ : ℝ) (α : Fin m → ℕ)
    (x : EuclideanSpace ℝ (Fin m)) :
    hermiteTransformFunctionMulti σ α x = ∏ j, hermiteTransformFunction σ (α j) (x j) := by
  simp only [hermiteTransformFunctionMulti, hermiteTransformFunction, Finset.prod_mul_distrib,
    hermiteWindowMulti_eq_prod, hermiteTransformPolyMulti_eq_prod]

/-- `∏ⱼ δ_{αⱼβⱼ} = δ_{αβ}`. -/
theorem prod_ite_eq_ite_eq {ι : Type*} [Fintype ι] (α β : ι → ℕ) :
    ∏ j, (if α j = β j then (1 : ℝ) else 0) = if α = β then 1 else 0 := by
  rw [Finset.prod_boole]
  congr 1
  simp only [Finset.mem_univ, true_imp_iff, funext_iff]

/-- **The orthonormality of the `G_α^σ`** for the weight `(Ṽ^σ)²` [BDeSS03, §3]:
`∫ (Ṽ^σ(x))² G_α^σ(x) G_β^σ(x) dx = δ_{αβ}`, the Bochner integral on `ℝᵐ` for the source's
iterated integral `∫dx₁ ⋯ ∫dxₘ`. -/
theorem integral_hermiteWindowMulti_sq_mul_hermiteTransformPolyMulti {σ : ℝ} (hσ : 0 < σ)
    (α β : Fin m → ℕ) :
    ∫ x, hermiteWindowMulti σ x ^ 2 * hermiteTransformPolyMulti σ α x *
      hermiteTransformPolyMulti σ β x = if α = β then 1 else 0 := by
  have h : ∀ x : EuclideanSpace ℝ (Fin m), hermiteWindowMulti σ x ^ 2 *
      hermiteTransformPolyMulti σ α x * hermiteTransformPolyMulti σ β x = ∏ j,
        (hermiteWindow σ (x j) ^ 2 * hermiteTransformPoly σ (α j) (x j) *
          hermiteTransformPoly σ (β j) (x j)) := fun x => by
    rw [hermiteWindowMulti_eq_prod, hermiteTransformPolyMulti_eq_prod,
      hermiteTransformPolyMulti_eq_prod, ← Finset.prod_pow, ← Finset.prod_mul_distrib,
      ← Finset.prod_mul_distrib]
  simp_rw [h]
  rw [integral_euclideanSpace_prod (fun j t => hermiteWindow σ t ^ 2 *
    hermiteTransformPoly σ (α j) t * hermiteTransformPoly σ (β j) t)]
  simp_rw [integral_hermiteWindow_sq_mul_hermiteTransformPoly hσ]
  exact prod_ite_eq_ite_eq α β

/-- The translates `x ↦ K_α^σ(x − a)` are square integrable on `ℝᵐ`. -/
theorem memLp_hermiteTransformFunctionMulti_sub (σ : ℝ) (α : Fin m → ℕ)
    (a : EuclideanSpace ℝ (Fin m)) :
    MemLp (fun x => hermiteTransformFunctionMulti σ α (x - a)) 2 volume := by
  simp_rw [hermiteTransformFunctionMulti_eq_prod, PiLp.sub_apply]
  exact memLp_euclideanSpace_prod (e := fun j t => hermiteTransformFunction σ (α j) (t - a j))
    fun j => memLp_hermiteTransformFunction_sub σ (α j) (a j)

/-- The class in `L²(ℝᵐ)` of the translate `x ↦ K_α^σ(x − a)`. -/
def hermiteTransformLpMulti (σ : ℝ) (α : Fin m → ℕ) (a : EuclideanSpace ℝ (Fin m)) :
    Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin m))) :=
  (memLp_hermiteTransformFunctionMulti_sub σ α a).toLp _

/-- **The translates `K_α^σ(· − a)` are orthonormal** in `L²(ℝᵐ)`. -/
theorem orthonormal_hermiteTransformLpMulti {σ : ℝ} (hσ : 0 < σ)
    (a : EuclideanSpace ℝ (Fin m)) :
    Orthonormal ℝ fun α => hermiteTransformLpMulti σ α a := by
  rw [orthonormal_iff_ite]
  intro α β
  rw [hermiteTransformLpMulti, hermiteTransformLpMulti, real_inner_toLp_toLp,
    integral_sub_right_eq_self (fun x => hermiteTransformFunctionMulti σ α x *
      hermiteTransformFunctionMulti σ β x)]
  simp_rw [hermiteTransformFunctionMulti_eq_prod, ← Finset.prod_mul_distrib]
  rw [integral_euclideanSpace_prod (fun j t => hermiteTransformFunction σ (α j) t *
    hermiteTransformFunction σ (β j) t)]
  simp_rw [integral_hermiteTransformFunction_mul hσ]
  exact prod_ite_eq_ite_eq α β

/-- The inner product with `K_α^σ(· − a)` is `∫ K_α^σ(x − a) F(x) dx`. -/
theorem inner_hermiteTransformLpMulti (σ : ℝ) (α : Fin m → ℕ) (a : EuclideanSpace ℝ (Fin m))
    (F : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))) :
    inner ℝ (hermiteTransformLpMulti σ α a) F =
      ∫ x, hermiteTransformFunctionMulti σ α (x - a) * F x := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_hermiteTransformFunctionMulti_sub σ α a).coeFn_toLp] with y h1
  change inner ℝ (((memLp_hermiteTransformFunctionMulti_sub σ α a).toLp _ :
    EuclideanSpace ℝ (Fin m) → ℝ) y) (F y) = _
  rw [h1, real_inner_eq_re_inner, RCLike.inner_apply', conj_trivial]
  rfl

/-- The completeness of `(K_n^σ(· − a))ₙ` in function form: a square integrable `g` with
`∫ g(t) K_n^σ(t − a) dt = 0` for all `n` vanishes a.e. -/
theorem ae_eq_zero_of_integral_mul_hermiteTransformFunction_sub {σ : ℝ} (hσ : 0 < σ) (a : ℝ)
    {g : ℝ → ℝ} (hg : MemLp g 2 volume)
    (h : ∀ n, ∫ t, g t * hermiteTransformFunction σ n (t - a) = 0) : g =ᵐ[volume] 0 := by
  have h0 := eq_zero_of_inner_hermiteTransformLp hσ a (F := hg.toLp g) fun n => by
    rw [inner_hermiteTransformLp, ← h n]
    refine integral_congr_ae ?_
    filter_upwards [hg.coeFn_toLp] with t ht
    rw [ht, mul_comm]
  filter_upwards [hg.coeFn_toLp, Lp.coeFn_zero ℝ 2 (volume : Measure ℝ)] with t h1 h2
  rw [← h1, h0, h2]

/-- **Completeness of the translates `K_α^σ(· − a)`** in `L²(ℝᵐ)`: an `F ∈ L²(ℝᵐ)` orthogonal to
all of them vanishes; the tensor products of the complete one-dimensional families. -/
theorem eq_zero_of_inner_hermiteTransformLpMulti {σ : ℝ} (hσ : 0 < σ)
    (a : EuclideanSpace ℝ (Fin m)) {F : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))}
    (h : ∀ α, inner ℝ (hermiteTransformLpMulti σ α a) F = 0) : F = 0 := by
  rw [Lp.eq_zero_iff_ae_eq_zero]
  refine ae_eq_zero_of_integral_mul_prod_euclidean_eq_zero
    (e := fun j n t => hermiteTransformFunction σ n (t - a j))
    (fun j n => memLp_hermiteTransformFunction_sub σ n (a j))
    (fun j g hg hg0 => ae_eq_zero_of_integral_mul_hermiteTransformFunction_sub hσ (a j) hg hg0)
    (Lp.memLp F) fun α => ?_
  rw [← h α, inner_hermiteTransformLpMulti]
  congr 1
  funext x
  rw [hermiteTransformFunctionMulti_eq_prod, mul_comm]
  simp only [PiLp.sub_apply]

/-- **The Hilbert basis `(K_α^σ(· − a))_α` of `L²(ℝᵐ)`** [BDeSS03, §3]: the window at `a` is
expanded in it. -/
def hermiteTransformBasisMulti {σ : ℝ} (hσ : 0 < σ) (a : EuclideanSpace ℝ (Fin m)) :
    HilbertBasis (Fin m → ℕ) ℝ (Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_hermiteTransformLpMulti hσ a) <| by
    rw [Submodule.eq_bot_iff]
    intro F hF
    exact eq_zero_of_inner_hermiteTransformLpMulti hσ a fun α =>
      Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span (Set.mem_range_self α)) hF

/-- The vectors of `hermiteTransformBasisMulti` are the classes of the `K_α^σ(· − a)`. -/
theorem coe_hermiteTransformBasisMulti {σ : ℝ} (hσ : 0 < σ) (a : EuclideanSpace ℝ (Fin m)) :
    ⇑(hermiteTransformBasisMulti hσ a) = fun α => hermiteTransformLpMulti σ α a :=
  HilbertBasis.coe_mkOfOrthogonalEqBot _ _

/-! ### The localized decomposition and Parseval's theorem -/

/-- The Hermite coefficients `L_α^σ(t) = ∫ L(x) G_α^σ(x − t) (Ṽ^σ(x − t))² dx` of a signal `L` on
`ℝᵐ` [BDeSS03, §3], at the window position `t` (a grid point `p` in the source). -/
def hermiteCoefficientMulti (σ : ℝ) (L : EuclideanSpace ℝ (Fin m) → ℝ) (α : Fin m → ℕ)
    (t : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ∫ x, L x * hermiteTransformPolyMulti σ α (x - t) * hermiteWindowMulti σ (x - t) ^ 2

/-- **The Hermite coefficient is an inner product**:
`L_α^σ(a) = ⟨K_α^σ(· − a), Ṽ^σ(· − a) L⟩` in `L²(ℝᵐ)`. -/
theorem hermiteCoefficientMulti_eq_inner (σ : ℝ) {L : EuclideanSpace ℝ (Fin m) → ℝ}
    (α : Fin m → ℕ) {a : EuclideanSpace ℝ (Fin m)}
    (hL : MemLp (fun x => hermiteWindowMulti σ (x - a) * L x) 2 volume) :
    hermiteCoefficientMulti σ L α a = inner ℝ (hermiteTransformLpMulti σ α a) (hL.toLp _) := by
  rw [hermiteTransformLpMulti, real_inner_toLp_toLp, hermiteCoefficientMulti]
  congr 1
  funext x
  simp only [hermiteTransformFunctionMulti]
  ring

/-- **The decomposition of the localized signal** [BDeSS03, §3], in `L²(ℝᵐ)`: for
`Ṽ^σ(· − a) L ∈ L²(ℝᵐ)`, `Ṽ^σ(x − a) L(x) = ∑_α L_α^σ(a) K_α^σ(x − a)`. -/
theorem hasSum_hermiteCoefficientMulti_smul_hermiteTransformLpMulti {σ : ℝ} (hσ : 0 < σ)
    {L : EuclideanSpace ℝ (Fin m) → ℝ} {a : EuclideanSpace ℝ (Fin m)}
    (hL : MemLp (fun x => hermiteWindowMulti σ (x - a) * L x) 2 volume) :
    HasSum (fun α => hermiteCoefficientMulti σ L α a • hermiteTransformLpMulti σ α a)
      (hL.toLp _) := by
  have h := (hermiteTransformBasisMulti hσ a).hasSum_repr (hL.toLp _)
  simp only [HilbertBasis.repr_apply_apply, coe_hermiteTransformBasisMulti] at h
  simpa only [hermiteCoefficientMulti_eq_inner σ _ hL] using h

/-- **Parseval's theorem within each window** [BDeSS03, §3]:
`∫ L²(x) (Ṽ^σ(x − a))² dx = ∑_α (L_α^σ(a))²` for `Ṽ^σ(· − a) L ∈ L²(ℝᵐ)`. -/
theorem hasSum_hermiteCoefficientMulti_sq {σ : ℝ} (hσ : 0 < σ)
    {L : EuclideanSpace ℝ (Fin m) → ℝ} {a : EuclideanSpace ℝ (Fin m)}
    (hL : MemLp (fun x => hermiteWindowMulti σ (x - a) * L x) 2 volume) :
    HasSum (fun α => hermiteCoefficientMulti σ L α a ^ 2)
      (∫ x, L x ^ 2 * hermiteWindowMulti σ (x - a) ^ 2) := by
  have h := (hermiteTransformBasisMulti hσ a).hasSum_inner_mul_inner (hL.toLp _) (hL.toLp _)
  simp only [coe_hermiteTransformBasisMulti, real_inner_toLp_toLp] at h
  convert h using 1
  · funext α
    rw [hermiteCoefficientMulti_eq_inner σ α hL, real_inner_comm (hL.toLp _), sq]
  · congr 1; funext x; ring

/-! ### The filter functions -/

/-- The filter functions `D_α^σ(x) = (Ṽ^σ(−x))² G_α^σ(−x)` on `ℝᵐ` [BDeSS03, §3]. -/
def hermiteFilterMulti (σ : ℝ) (α : Fin m → ℕ) (x : EuclideanSpace ℝ (Fin m)) : ℝ :=
  hermiteWindowMulti σ (-x) ^ 2 * hermiteTransformPolyMulti σ α (-x)

/-- **The filter functions are separable** [BDeSS03, §3]: `D_α^σ(x) = ∏ⱼ D_{αⱼ}^σ(xⱼ)`. -/
theorem hermiteFilterMulti_eq_prod (σ : ℝ) (α : Fin m → ℕ) (x : EuclideanSpace ℝ (Fin m)) :
    hermiteFilterMulti σ α x = ∏ j, hermiteFilter σ (α j) (x j) := by
  simp only [hermiteFilterMulti, hermiteFilter, hermiteWindowMulti_eq_prod,
    hermiteTransformPolyMulti_eq_prod, PiLp.neg_apply, ← Finset.prod_pow,
    ← Finset.prod_mul_distrib, mul_comm]

/-- **The filter functions in closed form** [BDeSS03, §3]:
`D_α^σ(x) = (−1)^{|α|} (2^{|α|} α!)^{−1/2} (1/(√π σ))ᵐ ∏ⱼ H_{αⱼ}(xⱼ/σ) e^{−(x₁² + ⋯ + xₘ²)/σ²}`. -/
theorem hermiteFilterMulti_eq {σ : ℝ} (hσ : 0 < σ) (α : Fin m → ℕ)
    (x : EuclideanSpace ℝ (Fin m)) :
    hermiteFilterMulti σ α x =
      (-1) ^ (∑ j, α j) / √(2 ^ (∑ j, α j) * ∏ j, ((α j).factorial : ℝ)) *
        (1 / (√π * σ)) ^ m * (∏ j, physHermite (α j) (x j / σ)) *
          rexp (-(∑ j, x j ^ 2) / σ ^ 2) := by
  have hw : hermiteWindowMulti σ (-x) ^ 2 =
      (1 / (√π * σ)) ^ m * rexp (-(∑ j, x j ^ 2) / σ ^ 2) := by
    rw [hermiteWindowMulti, mul_pow, ← pow_mul, mul_comm m 2, pow_mul, div_pow, one_pow,
      Real.sq_sqrt (by positivity), ← Real.exp_nat_mul]
    congr 2
    simp only [PiLp.neg_apply, neg_sq]
    field_simp
    ring
  have hp : ∏ j, physHermite (α j) ((-x) j / σ) =
      (-1) ^ (∑ j, α j) * ∏ j, physHermite (α j) (x j / σ) := by
    simp only [PiLp.neg_apply, neg_div, physHermite_neg, Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum]
  rw [hermiteFilterMulti, hw, hermiteTransformPolyMulti, hp]
  ring

/-- `e^{−(x₁² + ⋯ + xₘ²)/σ²} = ∏ⱼ e^{−xⱼ²/σ²}`. -/
theorem exp_neg_sum_sq_div_eq_prod (σ : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    rexp (-(∑ j, x j ^ 2) / σ ^ 2) = ∏ j, rexp (-x j ^ 2 / σ ^ 2) := by
  rw [← Real.exp_sum, neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
  simp only [neg_div]

/-- **The filter functions are derivatives of a Gaussian** [BDeSS03, §3]:
`D_α^σ(x) = σ^{|α|} (2^{|α|} α!)^{−1/2} (1/(√π σ))ᵐ ∂^α e^{−(x₁² + ⋯ + xₘ²)/σ²}`. -/
theorem hermiteFilterMulti_eq_euclideanPartialMulti {σ : ℝ} (hσ : 0 < σ) (α : Fin m → ℕ)
    (x : EuclideanSpace ℝ (Fin m)) :
    hermiteFilterMulti σ α x =
      σ ^ (∑ j, α j) / √(2 ^ (∑ j, α j) * ∏ j, ((α j).factorial : ℝ)) * (1 / (√π * σ)) ^ m *
        euclideanPartialMulti α (fun y => rexp (-(∑ j, y j ^ 2) / σ ^ 2)) x := by
  simp_rw [exp_neg_sum_sq_div_eq_prod]
  rw [euclideanPartialMulti_prod (φ := fun _ t => rexp (-t ^ 2 / σ ^ 2)),
    hermiteFilterMulti_eq_prod]
  simp_rw [hermiteFilter_eq_iteratedDeriv hσ, iteratedDeriv_const_mul_field]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_div_distrib,
    Finset.prod_pow_eq_pow_sum, ← Real.sqrt_prod _ fun j _ => by positivity,
    Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, mul_comm (√π) σ]
  ring

@[deprecated (since := "2026-11-18")]
alias hermiteFilterMulti_eq_euclideanMultiPartial := hermiteFilterMulti_eq_euclideanPartialMulti

/-- **The Hermite coefficients are a convolution with the filter function** [BDeSS03, §3]:
`L_α^σ(t) = ∫ L(x) D_α^σ(t − x) dx`. -/
theorem hermiteCoefficientMulti_eq_integral_hermiteFilterMulti (σ : ℝ)
    (L : EuclideanSpace ℝ (Fin m) → ℝ) (α : Fin m → ℕ) (t : EuclideanSpace ℝ (Fin m)) :
    hermiteCoefficientMulti σ L α t = ∫ x, L x * hermiteFilterMulti σ α (t - x) := by
  rw [hermiteCoefficientMulti]
  congr 1
  funext x
  rw [hermiteFilterMulti, neg_sub]
  ring

/-- `L_α^σ = L ⋆ D_α^σ` as mathlib's `convolution`. -/
theorem hermiteCoefficientMulti_eq_convolution (σ : ℝ) (L : EuclideanSpace ℝ (Fin m) → ℝ)
    (α : Fin m → ℕ) (t : EuclideanSpace ℝ (Fin m)) :
    hermiteCoefficientMulti σ L α t =
      convolution L (hermiteFilterMulti σ α) (ContinuousLinearMap.mul ℝ ℝ) volume t := by
  rw [hermiteCoefficientMulti_eq_integral_hermiteFilterMulti, convolution_def]
  rfl

end Hermite

end ClassicalAnalysis
