/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.PotentialTheory.HarmonicConstructions
public import ClassicalAnalysis.PotentialTheory.MaximumPrinciple

/-!
# Polyharmonic functions under `x₀`, `|x|²` and the Euler operator

Clifford-free, for real functions on a finite-dimensional real inner product space `E`:

* `laplacian_mul` — **the product rule** `Δ(φu) = φ Δu + 2 ∑ᵢ ∂ᵢφ ∂ᵢu + u Δφ`, along any orthonormal
  basis, for `φ`, `u` `C²` at the point;
* `laplacian_inner_mul`, `laplacian_inner_pow_mul`, `laplacian_normSq_mul`, `laplacian_euler` — the
  commutators [BDDeSS12, pp. 4–5]: `Δ(x₀u) = x₀Δu + 2∂₀u`, its powers
  `Δ(x₀ʲu) = x₀ʲΔu + 2j x₀ʲ⁻¹∂₀u + j(j − 1) x₀ʲ⁻²u` for a unit direction, `Δ(|x|²u) =
  |x|²Δu + 4Eu + 2N u` and `Δ(Eu) = EΔu + 2Δu`, with `x₀ = ⟨e, x⟩` and `E u(x) = Du(x)x`;
* `PolyharmonicOn` — `(p)`-polyharmonic: `C^{2p}` with `Δᵖu = 0`;
* `laplacian_iterate_*_eqOn_zero` — **[BDDeSS12, Propositions 1–3]** for smooth `u` on an open set:
  if `Δᵖu = 0` then `Δ^{p+j}(x₀ʲu) = 0`, `Δᵖ(Eu) = 0` and `Δ^{p+k}(|x|^{2k}u) = 0`, by the paper's
  inductions on the commutators.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Laplacian InnerProductSpace Set
open scoped ContDiff

namespace ClassicalAnalysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ### The product rule -/

/-- The Laplacian along an orthonormal basis, as the trace of the second derivative. -/
theorem laplacian_eq_sum_fderiv_fderiv {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (f : E → ℝ) (y : E) :
    Δ f y = ∑ i, fderiv ℝ (fderiv ℝ f) y (b i) (b i) := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis f b]
  simp [iteratedFDeriv_two_apply]

omit [FiniteDimensional ℝ E] in
/-- The second derivative of a product, for `φ`, `u` `C²` at `y`. -/
theorem fderiv_fderiv_mul_apply {φ u : E → ℝ} {y : E} (hφ : ContDiffAt ℝ 2 φ y)
    (hu : ContDiffAt ℝ 2 u y) (v w : E) :
    fderiv ℝ (fderiv ℝ (fun z => φ z * u z)) y v w =
      φ y * fderiv ℝ (fderiv ℝ u) y v w + fderiv ℝ φ y v * fderiv ℝ u y w +
        fderiv ℝ φ y w * fderiv ℝ u y v + u y * fderiv ℝ (fderiv ℝ φ) y v w := by
  have hφe : ∀ᶠ z in 𝓝 y, ContDiffAt ℝ 2 φ z := hφ.eventually (by simp)
  have hue : ∀ᶠ z in 𝓝 y, ContDiffAt ℝ 2 u z := hu.eventually (by simp)
  have hev : fderiv ℝ (fun z => φ z * u z) =ᶠ[𝓝 y]
      fun z => φ z • fderiv ℝ u z + u z • fderiv ℝ φ z := by
    filter_upwards [hφe, hue] with z hz hz'
    exact fderiv_fun_mul (hz.differentiableAt (by norm_num)) (hz'.differentiableAt (by norm_num))
  have hdφ : DifferentiableAt ℝ φ y := hφ.differentiableAt (by norm_num)
  have hdu : DifferentiableAt ℝ u y := hu.differentiableAt (by norm_num)
  have hddφ : DifferentiableAt ℝ (fderiv ℝ φ) y :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hddu : DifferentiableAt ℝ (fderiv ℝ u) y :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hD : HasFDerivAt (fun z => φ z • fderiv ℝ u z + u z • fderiv ℝ φ z)
      (φ y • fderiv ℝ (fderiv ℝ u) y + (fderiv ℝ φ y).smulRight (fderiv ℝ u y) +
        (u y • fderiv ℝ (fderiv ℝ φ) y + (fderiv ℝ u y).smulRight (fderiv ℝ φ y))) y :=
    (hdφ.hasFDerivAt.smul hddu.hasFDerivAt).add (hdu.hasFDerivAt.smul hddφ.hasFDerivAt)
  rw [hev.fderiv_eq, hD.fderiv]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  ring

/-- **The product rule for the Laplacian**: `Δ(φu) = φ Δu + 2 ∑ᵢ ∂ᵢφ ∂ᵢu + u Δφ` along an
orthonormal basis `b`, for `φ`, `u` `C²` at `y`. -/
theorem laplacian_mul {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) {φ u : E → ℝ} {y : E}
    (hφ : ContDiffAt ℝ 2 φ y) (hu : ContDiffAt ℝ 2 u y) :
    Δ (fun z => φ z * u z) y =
      φ y * Δ u y + 2 * ∑ i, fderiv ℝ φ y (b i) * fderiv ℝ u y (b i) + u y * Δ φ y := by
  rw [laplacian_eq_sum_fderiv_fderiv b (fun z => φ z * u z), laplacian_eq_sum_fderiv_fderiv b u,
    laplacian_eq_sum_fderiv_fderiv b φ, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [fderiv_fderiv_mul_apply hφ hu]
  ring

omit [FiniteDimensional ℝ E] in
/-- `∑ᵢ ⟨w, bᵢ⟩ L bᵢ = L w` for a linear functional `L` and an orthonormal basis `b`. -/
theorem sum_inner_mul_apply {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) (w : E)
    (L : E →L[ℝ] ℝ) : ∑ i, inner ℝ w (b i) * L (b i) = L w := by
  conv_rhs => rw [← b.sum_repr' w]
  simp [map_sum, real_inner_comm]

/-! ### The commutators -/

/-- **`Δ(x₀u) = x₀Δu + 2∂₀u`** with `x₀ = ⟨e, x⟩`, for `u` `C²` at `y` [BDDeSS12, Proposition 1,
p. 5]: `[Δ, x₀] = 2∂₀`. -/
theorem laplacian_inner_mul (e : E) {u : E → ℝ} {y : E} (hu : ContDiffAt ℝ 2 u y) :
    Δ (fun z => inner ℝ e z * u z) y = inner ℝ e y * Δ u y + 2 * fderiv ℝ u y e := by
  have hφ : ContDiffAt ℝ 2 (fun z => inner ℝ e z) y := (innerSL ℝ e).contDiff.contDiffAt
  rw [laplacian_mul (stdOrthonormalBasis ℝ E) hφ hu]
  have hd : ∀ z, fderiv ℝ (fun z => inner ℝ e z) z = innerSL ℝ e := fun z => (innerSL ℝ e).fderiv
  have hΔ : Δ (fun z => inner ℝ e z) y = 0 := by
    rw [laplacian_eq_sum_fderiv_fderiv (stdOrthonormalBasis ℝ E)]
    simp [show fderiv ℝ (fun z => inner ℝ e z) = fun _ => innerSL ℝ e from funext hd]
  simp only [hd, innerSL_apply_apply, hΔ, mul_zero, add_zero]
  rw [show ∑ i, inner ℝ e ((stdOrthonormalBasis ℝ E) i) * fderiv ℝ u y ((stdOrthonormalBasis ℝ E) i) =
    fderiv ℝ u y e from sum_inner_mul_apply _ e _]

omit [FiniteDimensional ℝ E] in
/-- The derivative of the coordinate power `⟨e, x⟩ʲ`. -/
theorem hasFDerivAt_inner_pow (e : E) (j : ℕ) (z : E) :
    HasFDerivAt (fun z => inner ℝ e z ^ j) (((j : ℝ) * inner ℝ e z ^ (j - 1)) • innerSL ℝ e) z := by
  have h1 : HasFDerivAt (fun z => inner ℝ e z) (innerSL ℝ e) z := (innerSL ℝ e).hasFDerivAt
  simpa [nsmul_eq_mul] using h1.pow j

/-- `Δ` of the coordinate power `⟨e, x⟩ʲ`: `j(j − 1)⟨e, x⟩ʲ⁻² |e|²`. -/
theorem laplacian_inner_pow (e : E) (j : ℕ) (y : E) :
    Δ (fun z => inner ℝ e z ^ j) y = j * (j - 1 : ℕ) * inner ℝ e y ^ (j - 2) * ‖e‖ ^ 2 := by
  have hd : fderiv ℝ (fun z => inner ℝ e z ^ j) =
      fun z => ((j : ℝ) * inner ℝ e z ^ (j - 1)) • innerSL ℝ e :=
    funext fun z => (hasFDerivAt_inner_pow e j z).fderiv
  have hc : HasFDerivAt (fun z => (j : ℝ) * inner ℝ e z ^ (j - 1))
      ((j : ℝ) • ((((j - 1 : ℕ) : ℝ) * inner ℝ e y ^ (j - 1 - 1)) • innerSL ℝ e)) y :=
    (hasFDerivAt_inner_pow e (j - 1) y).const_mul _
  have hdd : fderiv ℝ (fderiv ℝ (fun z => inner ℝ e z ^ j)) y =
      ((j : ℝ) • ((((j - 1 : ℕ) : ℝ) * inner ℝ e y ^ (j - 1 - 1)) • innerSL ℝ e)).smulRight
        (innerSL ℝ e) := by
    rw [hd]; exact (hc.smul_const (innerSL ℝ e)).fderiv
  rw [laplacian_eq_sum_fderiv_fderiv (stdOrthonormalBasis ℝ E), hdd]
  simp only [ContinuousLinearMap.smulRight_apply, smul_apply,
    innerSL_apply_apply, smul_eq_mul, Nat.sub_sub]
  have hs := sum_inner_mul_apply (stdOrthonormalBasis ℝ E) e (innerSL ℝ e)
  simp only [innerSL_apply_apply, real_inner_self_eq_norm_sq] at hs
  rw [← hs, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- **`Δ(x₀ʲu) = x₀ʲΔu + 2j x₀ʲ⁻¹∂₀u + j(j − 1) x₀ʲ⁻²u`** for `x₀ = ⟨e, x⟩` with `|e| = 1` and `u`
`C²` at `y`. -/
theorem laplacian_inner_pow_mul {e : E} (he : ‖e‖ = 1) (j : ℕ) {u : E → ℝ} {y : E}
    (hu : ContDiffAt ℝ 2 u y) :
    Δ (fun z => inner ℝ e z ^ j * u z) y =
      inner ℝ e y ^ j * Δ u y + 2 * j * inner ℝ e y ^ (j - 1) * fderiv ℝ u y e +
        j * (j - 1 : ℕ) * inner ℝ e y ^ (j - 2) * u y := by
  have hφ : ContDiffAt ℝ 2 (fun z => inner ℝ e z ^ j) y := ((innerSL ℝ e).contDiff.pow j).contDiffAt
  rw [laplacian_mul (stdOrthonormalBasis ℝ E) hφ hu, laplacian_inner_pow e j y, he, one_pow, mul_one,
    (hasFDerivAt_inner_pow e j y).fderiv]
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, mul_assoc,
    ← Finset.mul_sum]
  rw [sum_inner_mul_apply]
  ring

/-- `Δ` is additive on functions `C²` at the point, over a finite sum. -/
theorem laplacian_finsetSum {ι : Type*} (s : Finset ι) {f : ι → E → ℝ} {y : E}
    (hf : ∀ i ∈ s, ContDiffAt ℝ 2 (f i) y) :
    Δ (fun z => ∑ i ∈ s, f i z) y = ∑ i ∈ s, Δ (f i) y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [laplacian_eq_sum_fderiv_fderiv (stdOrthonormalBasis ℝ E)]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    have hs : ContDiffAt ℝ 2 (fun z => ∑ i ∈ s, f i z) y :=
      ContDiffAt.sum fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [show (fun z => f a z + ∑ i ∈ s, f i z) = f a + fun z => ∑ i ∈ s, f i z from rfl,
      (hf a (Finset.mem_insert_self a s)).laplacian_add hs,
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

/-- **`Δ(|x|²u) = |x|²Δu + 4Eu + 2N u`**, `E u(x) = Du(x)x`, `N = dim E`, for `u` `C²` at `y`
[BDDeSS12, Proposition 3, p. 5]: `[Δ, ρ²] = 4E + 2N`. -/
theorem laplacian_normSq_mul {u : E → ℝ} {y : E} (hu : ContDiffAt ℝ 2 u y) :
    Δ (fun z => ‖z‖ ^ 2 * u z) y =
      ‖y‖ ^ 2 * Δ u y + 4 * fderiv ℝ u y y + 2 * Module.finrank ℝ E * u y := by
  have hφ : ContDiffAt ℝ 2 (fun z : E => ‖z‖ ^ 2) y := (contDiff_norm_sq ℝ).contDiffAt
  rw [laplacian_mul (stdOrthonormalBasis ℝ E) hφ hu, laplacian_norm_sq]
  rw [fderiv_norm_sq]
  simp only [Pi.smul_apply, smul_apply, innerSL_apply_apply, nsmul_eq_mul, mul_assoc,
    ← Finset.mul_sum]
  rw [sum_inner_mul_apply]
  ring

omit [FiniteDimensional ℝ E] in
/-- The Euler operator in an orthonormal basis: `Du(x)x = ∑ₖ ⟨bₖ, x⟩ ∂_{bₖ}u(x)`. -/
theorem fderiv_apply_self_eq_sum_inner {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) (u : E → ℝ)
    (z : E) : fderiv ℝ u z z = ∑ k, inner ℝ (b k) z * fderiv ℝ u z (b k) := by
  rw [← sum_inner_mul_apply b z (fderiv ℝ u z)]
  simp [real_inner_comm]

/-- **`Δ(Eu) = EΔu + 2Δu`**, `E u(x) = Du(x)x`, for `u` `C³` near `y` [BDDeSS12, Proposition 2,
p. 5]: `[Δ, E] = 2Δ`. -/
theorem laplacian_euler {u : E → ℝ} {y : E} (hu : ∀ᶠ z in 𝓝 y, ContDiffAt ℝ 3 u z) :
    Δ (fun z => fderiv ℝ u z z) y = fderiv ℝ (Δ u) y y + 2 * Δ u y := by
  set b := stdOrthonormalBasis ℝ E
  have hu3 : ContDiffAt ℝ 3 u y := hu.self_of_nhds
  have hk : ∀ k, ContDiffAt ℝ 2 (fun z => fderiv ℝ u z (b k)) y := fun k =>
    (hu3.fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const
  have heq : (fun z => fderiv ℝ u z z) =
      fun z => ∑ k, inner ℝ (b k) z * fderiv ℝ u z (b k) :=
    funext fun z => fderiv_apply_self_eq_sum_inner b u z
  rw [heq, laplacian_finsetSum (f := fun k z => inner ℝ (b k) z * fderiv ℝ u z (b k)) _ fun k _ =>
    ((innerSL ℝ (b k)).contDiff.contDiffAt : ContDiffAt ℝ 2 (fun z => inner ℝ (b k) z) y).mul (hk k)]
  simp only [laplacian_inner_mul _ (hk _), laplacian_fderiv_apply hu3, Finset.sum_add_distrib]
  rw [← fderiv_apply_self_eq_sum_inner b (Δ u) y, ← Finset.mul_sum]
  congr 2
  rw [laplacian_eq_sum_fderiv_fderiv b]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hdd : DifferentiableAt ℝ (fderiv ℝ u) y :=
    (hu3.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  rw [fderiv_clm_apply hdd (differentiableAt_const _)]
  simp

/-! ### Iterated Laplacians on an open set -/

variable {Ω : Set E}

/-- `Δ` of a function smooth on an open set is smooth there. -/
theorem contDiffOn_laplacian_of_isOpen {f : E → ℝ} (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ ∞ f Ω) :
    ContDiffOn ℝ ∞ (Δ f) Ω := by
  set b := stdOrthonormalBasis ℝ E
  have h2 : ContDiffOn ℝ ∞ (fderiv ℝ (fderiv ℝ f)) Ω :=
    (hf.fderiv_of_isOpen (m := ∞) hΩ (by simp)).fderiv_of_isOpen hΩ (by simp)
  have : ContDiffOn ℝ ∞ (fun z => ∑ i, fderiv ℝ (fderiv ℝ f) z (b i) (b i)) Ω :=
    ContDiffOn.sum fun i _ => (h2.clm_apply contDiffOn_const).clm_apply contDiffOn_const
  exact this.congr fun z _ => laplacian_eq_sum_fderiv_fderiv b f z

/-- `Δ` of a `C^{k+2}` function on an open set is `Cᵏ` there. -/
theorem contDiffOn_laplacian_of_contDiffOn {f : E → ℝ} (hΩ : IsOpen Ω) {k : ℕ}
    (hf : ContDiffOn ℝ (k + 2 : ℕ) f Ω) : ContDiffOn ℝ k (Δ f) Ω := by
  set b := stdOrthonormalBasis ℝ E
  have h2 : ContDiffOn ℝ k (fderiv ℝ (fderiv ℝ f)) Ω :=
    (hf.fderiv_of_isOpen (m := (k + 1 : ℕ)) hΩ (by norm_cast)).fderiv_of_isOpen hΩ (by norm_cast)
  have : ContDiffOn ℝ k (fun z => ∑ i, fderiv ℝ (fderiv ℝ f) z (b i) (b i)) Ω :=
    ContDiffOn.sum fun i _ => (h2.clm_apply contDiffOn_const).clm_apply contDiffOn_const
  exact this.congr fun z _ => laplacian_eq_sum_fderiv_fderiv b f z

/-- `Δᵏ` of a function smooth on an open set is smooth there. -/
theorem contDiffOn_laplacian_iterate_of_isOpen {f : E → ℝ} (hΩ : IsOpen Ω)
    (hf : ContDiffOn ℝ ∞ f Ω) (k : ℕ) : ContDiffOn ℝ ∞ (laplacian^[k] f) Ω := by
  induction k with
  | zero => simpa using hf
  | succ k ih => rw [Function.iterate_succ_apply']; exact contDiffOn_laplacian_of_isOpen hΩ ih

/-- `Δᵏ` sees only the values on an open set. -/
theorem laplacian_iterate_eqOn_of_eqOn (hΩ : IsOpen Ω) {f g : E → ℝ} (h : EqOn f g Ω) (k : ℕ) :
    EqOn (laplacian^[k] f) (laplacian^[k] g) Ω := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    intro y hy
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (laplacian_congr_nhds (Filter.eventuallyEq_of_mem (hΩ.mem_nhds hy) ih)).self_of_nhds

/-- `Δᵏ` is additive on functions smooth on an open set. -/
theorem laplacian_iterate_add_eqOn (hΩ : IsOpen Ω) {f g : E → ℝ} (hf : ContDiffOn ℝ ∞ f Ω)
    (hg : ContDiffOn ℝ ∞ g Ω) (k : ℕ) :
    EqOn (laplacian^[k] (f + g)) (laplacian^[k] f + laplacian^[k] g) Ω := by
  induction k generalizing f g with
  | zero => intro y _; rfl
  | succ k ih =>
    intro y hy
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply]
    have h1 : EqOn (Δ (f + g)) (Δ f + Δ g) Ω := fun z hz =>
      ((hf.contDiffAt (hΩ.mem_nhds hz)).of_le (by norm_cast)).laplacian_add
        ((hg.contDiffAt (hΩ.mem_nhds hz)).of_le (by norm_cast))
    rw [laplacian_iterate_eqOn_of_eqOn hΩ h1 k hy]
    exact ih (contDiffOn_laplacian_of_isOpen hΩ hf) (contDiffOn_laplacian_of_isOpen hΩ hg) hy

/-- `Δᵏ` is homogeneous on functions smooth on an open set. -/
theorem laplacian_iterate_smul_eqOn (hΩ : IsOpen Ω) {f : E → ℝ} (hf : ContDiffOn ℝ ∞ f Ω)
    (c : ℝ) (k : ℕ) : EqOn (laplacian^[k] (c • f)) (c • laplacian^[k] f) Ω := by
  induction k generalizing f with
  | zero => intro y _; rfl
  | succ k ih =>
    intro y hy
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    have h1 : EqOn (Δ (c • f)) (c • Δ f) Ω := fun z hz =>
      laplacian_smul c ((hf.contDiffAt (hΩ.mem_nhds hz)).of_le (by norm_cast))
    rw [laplacian_iterate_eqOn_of_eqOn hΩ h1 k hy]
    exact ih (contDiffOn_laplacian_of_isOpen hΩ hf) hy

/-- **`Δᵏ ∂ᵥ = ∂ᵥ Δᵏ`** on functions smooth on an open set. -/
theorem laplacian_iterate_fderiv_eqOn (hΩ : IsOpen Ω) {f : E → ℝ} (hf : ContDiffOn ℝ ∞ f Ω)
    (v : E) (k : ℕ) :
    EqOn (laplacian^[k] (fun z => fderiv ℝ f z v)) (fun z => fderiv ℝ (laplacian^[k] f) z v) Ω := by
  induction k generalizing f with
  | zero => intro y _; rfl
  | succ k ih =>
    intro y hy
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    have h1 : EqOn (Δ (fun z => fderiv ℝ f z v)) (fun z => fderiv ℝ (Δ f) z v) Ω := fun z hz =>
      laplacian_fderiv_apply ((hf.contDiffAt (hΩ.mem_nhds hz)).of_le (by norm_cast)) v
    rw [laplacian_iterate_eqOn_of_eqOn hΩ h1 k hy]
    exact ih (contDiffOn_laplacian_of_isOpen hΩ hf) hy

omit [FiniteDimensional ℝ E] in
/-- A function vanishing on an open set has vanishing derivative there. -/
theorem fderiv_eq_zero_of_eqOn_zero (hΩ : IsOpen Ω) {f : E → ℝ} (h : ∀ y ∈ Ω, f y = 0) {y : E}
    (hy : y ∈ Ω) : fderiv ℝ f y = 0 := by
  have hev : f =ᶠ[𝓝 y] fun _ => (0 : ℝ) := Filter.eventuallyEq_of_mem (hΩ.mem_nhds hy) h
  rw [hev.fderiv_eq]
  simp

/-- `Δ` of a function vanishing on an open set vanishes there. -/
theorem laplacian_eq_zero_of_eqOn_zero (hΩ : IsOpen Ω) {f : E → ℝ} (h : ∀ y ∈ Ω, f y = 0) {y : E}
    (hy : y ∈ Ω) : Δ f y = 0 := by
  have hev : f =ᶠ[𝓝 y] fun _ => (0 : ℝ) := Filter.eventuallyEq_of_mem (hΩ.mem_nhds hy) h
  rw [(laplacian_congr_nhds hev).self_of_nhds]
  simp [laplacian_eq_sum_fderiv_fderiv (stdOrthonormalBasis ℝ E)]

/-! ### Propositions 1–3 for smooth functions -/

/-- **[BDDeSS12, Proposition 1], the step `j = 1`**: for `u` smooth on an open `Ω` with `Δᵖu = 0`
there, `Δ^{p+1}(x₀u) = 0` on `Ω`, `x₀ = ⟨e, x⟩`. -/
theorem laplacian_iterate_inner_mul_eqOn_zero (hΩ : IsOpen Ω) (e : E) (p : ℕ) {u : E → ℝ}
    (hu : ContDiffOn ℝ ∞ u Ω) (h : ∀ y ∈ Ω, (laplacian^[p] u) y = 0) :
    ∀ y ∈ Ω, (laplacian^[p + 1] (fun z => inner ℝ e z * u z)) y = 0 := by
  induction p generalizing u with
  | zero =>
    intro y hy
    rw [zero_add, Function.iterate_one]
    exact laplacian_eq_zero_of_eqOn_zero hΩ (fun z hz => by
      simp [show u z = 0 from h z hz]) hy
  | succ p ih =>
    intro y hy
    have hs1 : ContDiffOn ℝ ∞ (fun z => inner ℝ e z * Δ u z) Ω :=
      (innerSL ℝ e).contDiff.contDiffOn.mul (contDiffOn_laplacian_of_isOpen hΩ hu)
    have hs2 : ContDiffOn ℝ ∞ (fun z => fderiv ℝ u z e) Ω :=
      (hu.fderiv_of_isOpen hΩ (by simp)).clm_apply contDiffOn_const
    have hs2' : ContDiffOn ℝ ∞ ((2 : ℝ) • fun z => fderiv ℝ u z e) Ω := by
      rw [Pi.smul_def]; exact hs2.const_smul 2
    have h1 : EqOn (Δ (fun z => inner ℝ e z * u z))
        ((fun z => inner ℝ e z * Δ u z) + (2 : ℝ) • fun z => fderiv ℝ u z e) Ω := fun z hz => by
      rw [laplacian_inner_mul e ((hu.contDiffAt (hΩ.mem_nhds hz)).of_le (by norm_cast))]
      simp
    rw [Function.iterate_succ_apply, laplacian_iterate_eqOn_of_eqOn hΩ h1 _ hy,
      laplacian_iterate_add_eqOn hΩ hs1 hs2' _ hy, Pi.add_apply,
      laplacian_iterate_smul_eqOn hΩ hs2 2 _ hy, Pi.smul_apply,
      laplacian_iterate_fderiv_eqOn hΩ hu e _ hy]
    dsimp only
    rw [fderiv_eq_zero_of_eqOn_zero hΩ h hy,
      ih (contDiffOn_laplacian_of_isOpen hΩ hu) (fun z hz => by
        rw [← Function.iterate_succ_apply]; exact h z hz) y hy]
    simp

omit [FiniteDimensional ℝ E] in
/-- `x₀ʲu` is smooth where `u` is. -/
theorem contDiffOn_inner_pow_mul (e : E) (j : ℕ) {u : E → ℝ} (hu : ContDiffOn ℝ ∞ u Ω) :
    ContDiffOn ℝ ∞ (fun z => inner ℝ e z ^ j * u z) Ω :=
  ((innerSL ℝ e).contDiff.pow j).contDiffOn.mul hu

/-- **[BDDeSS12, Proposition 1, p. 4]**, for smooth functions: for `u` smooth on an open `Ω` with
`Δᵖu = 0` there, `Δ^{p+j}(x₀ʲu) = 0` on `Ω`, `x₀ = ⟨e, x⟩`. -/
theorem laplacian_iterate_inner_pow_mul_eqOn_zero (hΩ : IsOpen Ω) (e : E) (p j : ℕ) {u : E → ℝ}
    (hu : ContDiffOn ℝ ∞ u Ω) (h : ∀ y ∈ Ω, (laplacian^[p] u) y = 0) :
    ∀ y ∈ Ω, (laplacian^[p + j] (fun z => inner ℝ e z ^ j * u z)) y = 0 := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    have := laplacian_iterate_inner_mul_eqOn_zero hΩ e (p + j) (contDiffOn_inner_pow_mul e j hu) ih
    intro y hy
    rw [show p + (j + 1) = p + j + 1 by ring]
    convert this y hy using 3
    ring

omit [FiniteDimensional ℝ E] in
/-- The Euler operator `E u(x) = Du(x)x` of a function smooth on an open set is smooth there. -/
theorem contDiffOn_euler {u : E → ℝ} (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ ∞ u Ω) :
    ContDiffOn ℝ ∞ (fun z => fderiv ℝ u z z) Ω :=
  (hu.fderiv_of_isOpen hΩ (by simp)).clm_apply contDiffOn_id

/-- **[BDDeSS12, Proposition 2, p. 5]**, for smooth functions: for `u` smooth on an open `Ω` with
`Δᵖu = 0` there, `Δᵖ(Eu) = 0` on `Ω`, `E u(x) = Du(x)x` the Euler operator. -/
theorem laplacian_iterate_euler_eqOn_zero (hΩ : IsOpen Ω) (p : ℕ) {u : E → ℝ}
    (hu : ContDiffOn ℝ ∞ u Ω) (h : ∀ y ∈ Ω, (laplacian^[p] u) y = 0) :
    ∀ y ∈ Ω, (laplacian^[p] (fun z => fderiv ℝ u z z)) y = 0 := by
  induction p generalizing u with
  | zero =>
    intro y hy
    simp [fderiv_eq_zero_of_eqOn_zero hΩ (by simpa using h) hy]
  | succ p ih =>
    intro y hy
    have hΔ := contDiffOn_laplacian_of_isOpen hΩ hu
    have hs2' : ContDiffOn ℝ ∞ ((2 : ℝ) • Δ u) Ω := by
      rw [Pi.smul_def]; exact hΔ.const_smul 2
    have h1 : EqOn (Δ (fun z => fderiv ℝ u z z))
        ((fun z => fderiv ℝ (Δ u) z z) + (2 : ℝ) • Δ u) Ω := fun z hz => by
      rw [laplacian_euler (Filter.eventually_of_mem (hΩ.mem_nhds hz) fun w hw =>
        (hu.contDiffAt (hΩ.mem_nhds hw)).of_le (by norm_cast))]
      simp
    rw [Function.iterate_succ_apply, laplacian_iterate_eqOn_of_eqOn hΩ h1 _ hy,
      laplacian_iterate_add_eqOn hΩ (contDiffOn_euler hΩ hΔ) hs2' _ hy, Pi.add_apply,
      laplacian_iterate_smul_eqOn hΩ hΔ 2 _ hy, Pi.smul_apply,
      ih hΔ (fun z hz => by rw [← Function.iterate_succ_apply]; exact h z hz) y hy,
      ← Function.iterate_succ_apply, h y hy]
    simp

/-- **[BDDeSS12, Proposition 3], the step `k = 1`**: for `u` smooth on an open `Ω` with `Δᵖu = 0`
there, `Δ^{p+1}(|x|²u) = 0` on `Ω`. -/
theorem laplacian_iterate_normSq_mul_eqOn_zero (hΩ : IsOpen Ω) (p : ℕ) {u : E → ℝ}
    (hu : ContDiffOn ℝ ∞ u Ω) (h : ∀ y ∈ Ω, (laplacian^[p] u) y = 0) :
    ∀ y ∈ Ω, (laplacian^[p + 1] (fun z => ‖z‖ ^ 2 * u z)) y = 0 := by
  induction p generalizing u with
  | zero =>
    intro y hy
    rw [zero_add, Function.iterate_one]
    exact laplacian_eq_zero_of_eqOn_zero hΩ (fun z hz => by
      simp [show u z = 0 from h z hz]) hy
  | succ p ih =>
    intro y hy
    set N : ℝ := (Module.finrank ℝ E : ℝ)
    have hΔ := contDiffOn_laplacian_of_isOpen hΩ hu
    have hs1 : ContDiffOn ℝ ∞ (fun z => ‖z‖ ^ 2 * Δ u z) Ω :=
      (contDiff_norm_sq ℝ).contDiffOn.mul hΔ
    have hE := contDiffOn_euler hΩ hu
    have hs2 : ContDiffOn ℝ ∞ ((4 : ℝ) • fun z => fderiv ℝ u z z) Ω := by
      rw [Pi.smul_def]; exact hE.const_smul 4
    have hs3 : ContDiffOn ℝ ∞ ((2 * N) • u) Ω := by
      rw [Pi.smul_def]; exact hu.const_smul _
    have h1 : EqOn (Δ (fun z => ‖z‖ ^ 2 * u z))
        ((fun z => ‖z‖ ^ 2 * Δ u z) + ((4 : ℝ) • (fun z => fderiv ℝ u z z) + (2 * N) • u)) Ω :=
      fun z hz => by
        rw [laplacian_normSq_mul ((hu.contDiffAt (hΩ.mem_nhds hz)).of_le (by norm_cast))]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, N]
        ring
    rw [Function.iterate_succ_apply, laplacian_iterate_eqOn_of_eqOn hΩ h1 _ hy,
      laplacian_iterate_add_eqOn hΩ hs1 (by rw [Pi.add_def]; exact hs2.add hs3) _ hy,
      Pi.add_apply, laplacian_iterate_add_eqOn hΩ hs2 hs3 _ hy,
      Pi.add_apply, laplacian_iterate_smul_eqOn hΩ hE 4 _ hy,
      laplacian_iterate_smul_eqOn hΩ hu _ _ hy, Pi.smul_apply, Pi.smul_apply,
      laplacian_iterate_euler_eqOn_zero hΩ (p + 1) hu h y hy, h y hy,
      ih hΔ (fun z hz => by rw [← Function.iterate_succ_apply]; exact h z hz) y hy]
    simp

omit [FiniteDimensional ℝ E] in
/-- `|x|^{2k}u` is smooth where `u` is. -/
theorem contDiffOn_normSq_pow_mul (k : ℕ) {u : E → ℝ} (hu : ContDiffOn ℝ ∞ u Ω) :
    ContDiffOn ℝ ∞ (fun z => (‖z‖ ^ 2) ^ k * u z) Ω :=
  ((contDiff_norm_sq ℝ).pow k).contDiffOn.mul hu

/-- **[BDDeSS12, Proposition 3, p. 5]**, for smooth functions: for `u` smooth on an open `Ω` with
`Δᵖu = 0` there, `Δ^{p+k}(|x|^{2k}u) = 0` on `Ω`. -/
theorem laplacian_iterate_normSq_pow_mul_eqOn_zero (hΩ : IsOpen Ω) (p k : ℕ) {u : E → ℝ}
    (hu : ContDiffOn ℝ ∞ u Ω) (h : ∀ y ∈ Ω, (laplacian^[p] u) y = 0) :
    ∀ y ∈ Ω, (laplacian^[p + k] (fun z => (‖z‖ ^ 2) ^ k * u z)) y = 0 := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    have := laplacian_iterate_normSq_mul_eqOn_zero hΩ (p + k) (contDiffOn_normSq_pow_mul k hu) ih
    intro y hy
    rw [show p + (k + 1) = p + k + 1 by ring]
    convert this y hy using 3
    ring

/-- `Δᵖu = 0` gives `Δ^{p+1}u = 0`. -/
theorem laplacian_iterate_succ_eqOn_zero (hΩ : IsOpen Ω) {p : ℕ} {u : E → ℝ}
    (h : ∀ y ∈ Ω, (laplacian^[p] u) y = 0) : ∀ y ∈ Ω, (laplacian^[p + 1] u) y = 0 := by
  intro y hy
  rw [Function.iterate_succ_apply']
  exact laplacian_eq_zero_of_eqOn_zero hΩ h hy

/-- `Δᵖu = 0` gives `Δ^qu = 0` for `q ≥ p`. -/
theorem laplacian_iterate_eqOn_zero_of_le (hΩ : IsOpen Ω) {p q : ℕ} (hpq : p ≤ q) {u : E → ℝ}
    (h : ∀ y ∈ Ω, (laplacian^[p] u) y = 0) : ∀ y ∈ Ω, (laplacian^[q] u) y = 0 := by
  induction q, hpq using Nat.le_induction with
  | base => exact h
  | succ q _ ih => exact laplacian_iterate_succ_eqOn_zero hΩ ih

/-! ### Polyharmonic functions -/

/-- **`(p)`-polyharmonic** in `Ω` [BDDeSS12, §3, p. 4]: `u` is `C^{2p}` on `Ω` with `Δᵖu = 0`
there. -/
def PolyharmonicOn (p : ℕ) (u : E → ℝ) (Ω : Set E) : Prop :=
  ContDiffOn ℝ (2 * p : ℕ) u Ω ∧ ∀ y ∈ Ω, (laplacian^[p] u) y = 0

/-- `Δᵏ(f + g) = 0` where `Δᵏf = 0` and `Δᵏg = 0`, for `f`, `g` smooth on an open set. -/
theorem laplacian_iterate_add_eqOn_zero (hΩ : IsOpen Ω) {k : ℕ} {f g : E → ℝ}
    (hf : ContDiffOn ℝ ∞ f Ω) (hg : ContDiffOn ℝ ∞ g Ω) (h₁ : ∀ y ∈ Ω, (laplacian^[k] f) y = 0)
    (h₂ : ∀ y ∈ Ω, (laplacian^[k] g) y = 0) : ∀ y ∈ Ω, (laplacian^[k] (f + g)) y = 0 := fun y hy => by
  rw [laplacian_iterate_add_eqOn hΩ hf hg k hy, Pi.add_apply, h₁ y hy, h₂ y hy, add_zero]

/-- `Δᵏ(c f) = 0` where `Δᵏf = 0`, for `f` smooth on an open set. -/
theorem laplacian_iterate_smul_eqOn_zero (hΩ : IsOpen Ω) {k : ℕ} {f : E → ℝ}
    (hf : ContDiffOn ℝ ∞ f Ω) (c : ℝ) (h : ∀ y ∈ Ω, (laplacian^[k] f) y = 0) :
    ∀ y ∈ Ω, (laplacian^[k] (c • f)) y = 0 := fun y hy => by
  rw [laplacian_iterate_smul_eqOn hΩ hf c k hy, Pi.smul_apply, h y hy, smul_zero]

/-- `Δᵏ` of a finite sum of smooth functions with `Δᵏ = 0` vanishes. -/
theorem laplacian_iterate_finsetSum_eqOn_zero (hΩ : IsOpen Ω) {k : ℕ} {ι : Type*} (s : Finset ι)
    {f : ι → E → ℝ} (hf : ∀ i ∈ s, ContDiffOn ℝ ∞ (f i) Ω)
    (h : ∀ i ∈ s, ∀ y ∈ Ω, (laplacian^[k] (f i)) y = 0) :
    ∀ y ∈ Ω, (laplacian^[k] (fun z => ∑ i ∈ s, f i z)) y = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro y _
    have h0 : Δ (fun _ : E => (0 : ℝ)) = fun _ => 0 := laplacian_const
    simp only [Finset.sum_empty]
    rw [Function.iterate_fixed h0 k]
  | insert a s ha ih =>
    have hs : ContDiffOn ℝ ∞ (fun z => ∑ i ∈ s, f i z) Ω :=
      ContDiffOn.sum fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun z => ∑ i ∈ insert a s, f i z) = f a + fun z => ∑ i ∈ s, f i z := by
      funext z; simp [Finset.sum_insert ha]
    rw [heq]
    exact laplacian_iterate_add_eqOn_zero hΩ (hf a (Finset.mem_insert_self a s)) hs
      (h a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- On an open set, harmonic is `(1)`-polyharmonic. -/
theorem harmonicOnNhd_iff_polyharmonicOn_one (hΩ : IsOpen Ω) {u : E → ℝ} :
    HarmonicOnNhd u Ω ↔ PolyharmonicOn 1 u Ω := by
  refine ⟨fun h => ⟨by simpa using h.contDiffOn, fun y hy => by
    simpa using (h y hy).2.self_of_nhds⟩, fun h y hy => ⟨?_, ?_⟩⟩
  · exact (h.1.contDiffAt (hΩ.mem_nhds hy)).of_le (by norm_num)
  · filter_upwards [hΩ.mem_nhds hy] with z hz
    simpa using h.2 z hz

/-- A smooth function with `Δᵖu = 0` is `(p)`-polyharmonic. -/
theorem polyharmonicOn_of_contDiffOn {p : ℕ} {u : E → ℝ} (hu : ContDiffOn ℝ ∞ u Ω)
    (h : ∀ y ∈ Ω, (laplacian^[p] u) y = 0) : PolyharmonicOn p u Ω :=
  ⟨contDiffOn_infty.1 hu (2 * p), h⟩

end ClassicalAnalysis
