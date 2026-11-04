/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Constructions of harmonic functions

Clifford-free, on a finite-dimensional real inner product space `E`, offered to mathlib as they
stand (`plan.md` §4, M2):

* **translations and dilations**: `Δ[u(c + r ·)](y) = r² Δu(c + r y)` (`laplacian_comp_add_smul`), so
  `u(c + r ·)` is harmonic wherever `u` is harmonic at the image point (`harmonicAt_comp_add_smul`);
  mathlib composes harmonic functions with linear maps on the left only;
* **linear isometries**: `Δ(u ∘ e) = (Δu) ∘ e` (`laplacian_comp_linearIsometryEquiv`), so harmonicity
  is invariant under them (`harmonicAt_comp_linearIsometryEquiv`);
* **coordinates**: for values in `ι → ℝ`, harmonicity is coordinatewise (`harmonicAt_pi`);
* **derivatives**: `Δ(∂ᵥ f) = ∂ᵥ(Δ f)` for `f` `C³` (`laplacian_fderiv_apply`, through the symmetry of
  second derivatives twice, `fderiv_fderiv_fderiv_apply_comm`), so directional derivatives of a
  harmonic function `C³` near the point are harmonic (`harmonicAt_fderiv_apply`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Laplacian InnerProductSpace

namespace ClassicalAnalysis

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **The Laplacian under `z ↦ c + r z`**: `Δ[u(c + r ·)](y) = r² Δu(c + r y)` for `u` `C²` at
`c + r y`. -/
theorem laplacian_comp_add_smul {u : E → F} {c y : E} {r : ℝ}
    (hu : ContDiffAt ℝ 2 u (c + r • y)) :
    Δ (fun z => u (c + r • z)) y = (r ^ 2) • Δ u (c + r • y) := by
  set A : E → E := fun z => c + r • z
  have hA : ∀ z, HasFDerivAt A (r • ContinuousLinearMap.id ℝ E) z := fun z =>
    ((ContinuousLinearMap.id ℝ E).hasFDerivAt.const_smul r).const_add c
  have hAc : Continuous A := by fun_prop
  have hud : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ u (A z) :=
    hAc.continuousAt.eventually ((hu.eventually (by simp)).mono fun w hw =>
      hw.differentiableAt (by norm_num))
  have hfd : fderiv ℝ (fun z => u (A z)) =ᶠ[𝓝 y] fun z => r • fderiv ℝ u (A z) := by
    filter_upwards [hud] with z hz
    have := (hz.hasFDerivAt.comp z (hA z)).fderiv
    rw [show (fun z => u (A z)) = u ∘ A from rfl, this]
    ext v; simp
  have hdd : DifferentiableAt ℝ (fderiv ℝ u) (A y) :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h2 : HasFDerivAt (fun z => r • fderiv ℝ u (A z))
      (r • (fderiv ℝ (fderiv ℝ u) (A y)).comp (r • ContinuousLinearMap.id ℝ E)) y :=
    (hdd.hasFDerivAt.comp y (hA y)).const_smul r
  have h2f : fderiv ℝ (fderiv ℝ fun z => u (A z)) y =
      r • (fderiv ℝ (fderiv ℝ u) (A y)).comp (r • ContinuousLinearMap.id ℝ E) :=
    (h2.congr_of_eventuallyEq hfd).fderiv
  rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis,
    laplacian_eq_iteratedFDeriv_stdOrthonormalBasis, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [iteratedFDeriv_two_apply]
  change fderiv ℝ (fderiv ℝ fun z => u (A z)) y _ _ = _
  rw [h2f]
  simp [A, smul_smul, pow_two]

/-- Harmonicity is invariant under `z ↦ c + r z`. -/
theorem harmonicAt_comp_add_smul {u : E → F} {c y : E} {r : ℝ} (hu : HarmonicAt u (c + r • y)) :
    HarmonicAt (fun z => u (c + r • z)) y := by
  have hAc : Continuous fun z : E => c + r • z := by fun_prop
  refine ⟨hu.1.comp y (by fun_prop), ?_⟩
  have hev := hAc.continuousAt.eventually hu.eventually
  filter_upwards [hev] with z hz
  rw [laplacian_comp_add_smul hz.1, hz.2.self_of_nhds]
  simp

/-- `Δ[u ∘ e] = (Δu) ∘ e` for a linear isometry `e`: an orthonormal basis goes to one. -/
theorem laplacian_comp_linearIsometryEquiv (e : E ≃ₗᵢ[ℝ] E) (u : E → F) (y : E) :
    Δ (u ∘ e) y = Δ u (e y) := by
  set b := stdOrthonormalBasis ℝ E
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis (u ∘ e) b,
    laplacian_eq_iteratedFDeriv_orthonormalBasis u (b.map e)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := (e.toContinuousLinearEquiv).iteratedFDerivWithin_comp_right u uniqueDiffOn_univ
    (Set.mem_univ (e y)) 2
  simp only [Set.preimage_univ, iteratedFDerivWithin_univ] at h
  change iteratedFDeriv ℝ 2 (u ∘ e.toContinuousLinearEquiv) y _ = _
  rw [h]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, OrthonormalBasis.map_apply]
  congr 1
  ext j
  fin_cases j <;> rfl

/-- Harmonicity is invariant under linear isometries. -/
theorem harmonicAt_comp_linearIsometryEquiv (e : E ≃ₗᵢ[ℝ] E) {u : E → F} {y : E}
    (hu : HarmonicAt u (e y)) : HarmonicAt (u ∘ e) y := by
  refine ⟨hu.1.comp y e.contDiff.contDiffAt, ?_⟩
  have hev := e.continuous.continuousAt.eventually hu.2
  filter_upwards [hev] with z hz
  rw [laplacian_comp_linearIsometryEquiv, hz]
  rfl

/-- **Harmonicity is coordinatewise** for functions with values in `ι → ℝ`, `ι` finite: the
Laplacian commutes with each projection. -/
theorem harmonicAt_pi {ι : Type*} [Fintype ι] {g : E → ι → ℝ} {x : E}
    (h : ∀ i, HarmonicAt (fun y => g y i) x) : HarmonicAt g x := by
  have hc : ContDiffAt ℝ 2 g x := contDiffAt_pi.2 fun i => (h i).1
  refine ⟨hc, ?_⟩
  have hev : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 g y ∧ ∀ i, Δ (fun y => g y i) y = 0 :=
    (hc.eventually (by simp)).and (eventually_all.2 fun i => (h i).2)
  filter_upwards [hev] with y ⟨hy, hyi⟩
  funext i
  have := hy.laplacian_CLM_comp_left (l := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i)
  have h2 := hyi i
  change Δ (⇑(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i) ∘ g) y = 0 at h2
  rw [this] at h2
  simpa using h2

/-! ## Derivatives -/

omit [FiniteDimensional ℝ E] in
/-- `∂_v ∂_w ∂_w f(y) = ∂_w ∂_w ∂_v f(y)` for `f` `C³` at `y`, stated for `g = ∂_v f`. -/
theorem fderiv_fderiv_fderiv_apply_comm {f : E → ℝ} {y : E} (hf : ContDiffAt ℝ 3 f y) (v w : E) :
    fderiv ℝ (fderiv ℝ (fun z => fderiv ℝ f z v)) y w w =
      fderiv ℝ (fun z => fderiv ℝ (fderiv ℝ f) z w w) y v := by
  have hev : ∀ᶠ z in 𝓝 y, ContDiffAt ℝ 3 f z := hf.eventually (by simp)
  set ψ : E → ℝ := fun z => fderiv ℝ f z w
  have hdf : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ (fderiv ℝ f) z := hev.mono fun z hz =>
    (hz.fderiv_right (m := 2) (by norm_num)).differentiableAt (by norm_num)
  -- `D(∂_v f)(z) w = D ψ(z) v` near `y`
  have h1 : (fun z => fderiv ℝ (fun z => fderiv ℝ f z v) z w) =ᶠ[𝓝 y]
      fun z => fderiv ℝ ψ z v := by
    filter_upwards [hev, hdf] with z hz hzd
    rw [fderiv_clm_apply hzd (differentiableAt_const v), fderiv_clm_apply hzd
      (differentiableAt_const w)]
    simp only [fderiv_const_apply, ContinuousLinearMap.comp_zero, zero_add,
      ContinuousLinearMap.flip_apply]
    exact (hz.isSymmSndFDerivAt (by simp; norm_num)) w v
  have hψ : ContDiffAt ℝ 2 ψ y :=
    (hf.fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const
  have hψd : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ (fderiv ℝ ψ) z := by
    have := (hψ.fderiv_right (m := 1) (by norm_num)).eventually (by simp)
    exact this.mono fun z hz => hz.differentiableAt (by norm_num)
  -- `D ψ(z) w = D²f(z)(w, w)` near `y`
  have h2 : (fun z => fderiv ℝ ψ z w) =ᶠ[𝓝 y] fun z => fderiv ℝ (fderiv ℝ f) z w w := by
    filter_upwards [hdf] with z hzd
    simp only [ψ]
    rw [fderiv_clm_apply hzd (differentiableAt_const w)]
    simp
  have hdiff1 : DifferentiableAt ℝ (fderiv ℝ (fun z => fderiv ℝ f z v)) y := by
    have hg : ContDiffAt ℝ 2 (fun z => fderiv ℝ f z v) y :=
      (hf.fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const
    exact (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  calc fderiv ℝ (fderiv ℝ (fun z => fderiv ℝ f z v)) y w w
      = fderiv ℝ (fun z => fderiv ℝ (fun z => fderiv ℝ f z v) z w) y w := by
        rw [fderiv_clm_apply hdiff1 (differentiableAt_const w)]
        simp
    _ = fderiv ℝ (fun z => fderiv ℝ ψ z v) y w := by rw [h1.fderiv_eq]
    _ = fderiv ℝ (fderiv ℝ ψ) y w v := by
        rw [fderiv_clm_apply hψd.self_of_nhds (differentiableAt_const v)]
        simp
    _ = fderiv ℝ (fderiv ℝ ψ) y v w := (hψ.isSymmSndFDerivAt (by simp)) w v
    _ = fderiv ℝ (fun z => fderiv ℝ ψ z w) y v := by
        rw [fderiv_clm_apply hψd.self_of_nhds (differentiableAt_const w)]
        simp
    _ = fderiv ℝ (fun z => fderiv ℝ (fderiv ℝ f) z w w) y v := by rw [h2.fderiv_eq]

/-- **The Laplacian commutes with directional derivatives**: `Δ(∂_v f)(y) = ∂_v(Δf)(y)` for `f` `C³`
at `y`. -/
theorem laplacian_fderiv_apply {f : E → ℝ} {y : E} (hf : ContDiffAt ℝ 3 f y) (v : E) :
    Δ (fun z => fderiv ℝ f z v) y = fderiv ℝ (Δ f) y v := by
  set b := stdOrthonormalBasis ℝ E
  have hΔ : Δ f = fun z => ∑ i, fderiv ℝ (fderiv ℝ f) z (b i) (b i) := funext fun z => by
    rw [laplacian_eq_iteratedFDeriv_orthonormalBasis f b]
    simp [iteratedFDeriv_two_apply]
  have hd2 : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ f)) y :=
    ((hf.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by norm_num)
  have hdi : ∀ i, DifferentiableAt ℝ (fun z => fderiv ℝ (fderiv ℝ f) z (b i) (b i)) y := fun i =>
    (hd2.clm_apply (differentiableAt_const _)).clm_apply (differentiableAt_const _)
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ b, hΔ, fderiv_fun_sum fun i _ => hdi i]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    sum_apply]
  exact Finset.sum_congr rfl fun i _ => fderiv_fderiv_fderiv_apply_comm hf v (b i)

/-- **Directional derivatives of harmonic functions are harmonic**, for `f` `C³` near the point. -/
theorem harmonicAt_fderiv_apply {f : E → ℝ} {y : E} (hf : HarmonicAt f y)
    (h3 : ∀ᶠ z in 𝓝 y, ContDiffAt ℝ 3 f z) (v : E) :
    HarmonicAt (fun z => fderiv ℝ f z v) y := by
  refine ⟨(h3.self_of_nhds.fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const, ?_⟩
  filter_upwards [h3, hf.eventually] with z hz hzH
  rw [laplacian_fderiv_apply hz, hzH.2.fderiv_eq]
  simp

end ClassicalAnalysis
