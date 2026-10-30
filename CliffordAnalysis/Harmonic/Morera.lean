/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Harmonic.HarmonicConvergence
public import CliffordAnalysis.Harmonic.HarmonicRegularity
public import CliffordAnalysis.Spherical.CauchyKernel
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-!
# Cauchy's theorem on boxes and Morera's theorem

For a box `[a, b] ⊆ ℝⁿ`, `boxFlux a b g` is the flux `∫_{∂[a, b]} dσ g` of the coordinates `g` of a
Clifford-valued function, the face `xᵢ = bᵢ` carrying the outer normal `eᵢ` and `xᵢ = aᵢ` the normal
`−eᵢ`.  Main results, `n ≥ 2` for the last three:

* **Stokes' theorem on a box**, `∫_{∂[a, b]} dσ f = ∫_{[a, b]} D f` for `f` of class `C¹`
  (`boxFlux_eq_integral_smoothDirac`), from mathlib's divergence theorem; hence **Cauchy's theorem**
  `∫_{∂[a, b]} dσ f = 0` for `f` monogenic [BDS82, 9.4, 10.1, pp. 52–53, 60] (`boxFlux_eq_zero`);
* **Morera's theorem** [BDS82, 10.4, p. 63]: `f` is monogenic on an open `U` iff it is continuous
  there with vanishing flux through every box in `U` (`smoothMonogenicOnNhd_of_boxFlux_eq_zero`,
  `smoothMonogenicOnNhd_iff_boxFlux_eq_zero`);
* **monogenic functions of class `C¹` are smooth** [BDS82, 8.4, p. 47]
  (`smoothMonogenicOnNhd_of_cliffordContDiffOn_one`), the `C²` case being
  `smoothMonogenicOnNhd_of_cliffordContDiffOn`;
* **Stokes' theorem for `g dσ f`** [BDS82, 9.2, p. 52], `∫_{∂[a, b]} g dσ f = ∫_{[a, b]} ((g D) f + g (D f))`
  (`boxFluxMul_eq_integral`), and so `∫_{∂[a, b]} g dσ f = 0` for `g` right and `f` left monogenic
  [BDS82, 9.3, p. 52] (`boxFluxMul_eq_zero`);
* **harmonic functions by fluxes** [BDS82, 10.5, p. 64]: a `C²` function is harmonic iff the flux of
  `D f` through every box vanishes (`harmonicOnNhd_iff_boxFlux_smoothDirac_eq_zero`);
* **Painlevé's theorem** [BDS82, 10.6, p. 64]: a function continuous on an open set and monogenic
  off a hyperplane `xₖ = c` is monogenic (`smoothMonogenicOnNhd_of_smoothMonogenicOnNhd_diff_hyperplane`),
  the flux being additive (`boxFlux_split`) and small through thin slices
  (`exists_norm_boxFlux_update_le`).

## The argument

[BDS82, 10.2–10.3] subdivides boxes to reach the Cauchy formula on a box.  Here `f` is mollified
instead: `φ ⋆ f` has the flux `∫ φ(t) (flux of f through [a − t, b − t]) dt` (`boxFlux_convolution`,
by Fubini), which vanishes for boxes near `x₀`; so `D(φ ⋆ f)` integrates to `0` over every small
box, by Stokes, and vanishes (`eqOn_zero_of_setIntegral_Icc_eq_zero`).  The mollifications
converge uniformly to `f` near `x₀`, and Weierstrass' theorem
(`smoothDirac_eqOn_zero_of_tendstoLocallyUniformlyOn`) makes `f` monogenic there.  Everything but
the flux step is `smoothMonogenicOnNhd_of_convolution`, which the version with spheres
(`Harmonic/CauchyBall.lean`) shares.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Metric Set
open scoped ContDiff Convolution

namespace CliffordAnalysis

variable {n : ℕ}

/-- The flux `∫_{∂[a, b]} dσ g` of `g` through the boundary of the box `[a, b]`, in coordinates:
the face `xᵢ = bᵢ` carries the outer normal `eᵢ` and `xᵢ = aᵢ` the normal `−eᵢ`, `dσ = n dS`. -/
def boxFlux (a b : EuclideanPoint (n + 1))
    (g : EuclideanPoint (n + 1) → EuclideanCliffordCoordinates (n + 1)) :
    EuclideanCliffordCoordinates (n + 1) :=
  ∑ i, cliffordCoordinateMulι i
    ((∫ x in Icc (a ∘ i.succAbove) (b ∘ i.succAbove), g (i.insertNth (b i) x)) -
      ∫ x in Icc (a ∘ i.succAbove) (b ∘ i.succAbove), g (i.insertNth (a i) x))

/-- `D` in coordinates, `D f(x) = ∑ᵢ eᵢ ∂ᵢ f(x)`, at a point where `f` is differentiable. -/
theorem cliffordCoordinates_smoothDirac_apply {f : EuclideanPoint n → EuclideanCliffordAlgebra n}
    {x : EuclideanPoint n} (hf : DifferentiableAt ℝ (cliffordCoordinates f) x) :
    cliffordCoordinates (smoothDirac f) x =
      ∑ i, (cliffordCoordinateMulι i).comp (fderiv ℝ (cliffordCoordinates f) x) (Pi.single i 1) := by
  rw [cliffordCoordinates_apply]
  simp only [smoothDirac, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ContinuousLinearMap.comp_apply, ← standardBasisVector,
    ← cliffordCoordinates_smoothPartial_apply i f x hf, cliffordCoordinates_apply]
  simp [cliffordCoordinateMulι, smul_eq_mul]

/-- `D f` is continuous where `f` is `C¹`. -/
theorem continuousOn_cliffordCoordinates_smoothDirac {f : EuclideanPoint n → EuclideanCliffordAlgebra n}
    {U : Set (EuclideanPoint n)} (hU : IsOpen U) (hf : CliffordContDiffOn 1 f U) :
    ContinuousOn (cliffordCoordinates (smoothDirac f)) U := by
  have hg : ContDiffOn ℝ 1 (cliffordCoordinates f) U := hf
  have hd := hg.continuousOn_fderiv_of_isOpen hU le_rfl
  have hc : ContinuousOn (fun x => ∑ i, (cliffordCoordinateMulι i).comp
      (fderiv ℝ (cliffordCoordinates f) x) (Pi.single i 1)) U :=
    continuousOn_finsetSum _ fun i _ =>
      (cliffordCoordinateMulι i).continuous.comp_continuousOn (hd.clm_apply continuousOn_const)
  refine hc.congr fun x hx => ?_
  exact cliffordCoordinates_smoothDirac_apply
    ((hg.contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero)

/-- A point of a face of `[a, b]`, embedded, lies in `[a, b]`. -/
theorem insertNth_mem_Icc {a b : EuclideanPoint (n + 1)} (i : Fin (n + 1)) {c : ℝ}
    (hc : c ∈ Icc (a i) (b i)) {x : Fin n → ℝ} (hx : x ∈ Icc (a ∘ i.succAbove) (b ∘ i.succAbove)) :
    i.insertNth c x ∈ Icc a b := by
  refine ⟨fun j => ?_, fun j => ?_⟩ <;> rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨k, rfl⟩
  · simpa using hc.1
  · simpa using hx.1 k
  · simpa using hc.2
  · simpa using hx.2 k

/-- A function continuous on `[a, b]` is integrable on each face. -/
theorem integrableOn_face {E : Type*} [NormedAddCommGroup E] {a b : EuclideanPoint (n + 1)}
    {g : EuclideanPoint (n + 1) → E} (hg : ContinuousOn g (Icc a b)) (i : Fin (n + 1)) {c : ℝ}
    (hc : c ∈ Icc (a i) (b i)) :
    IntegrableOn (fun x => g (i.insertNth c x)) (Icc (a ∘ i.succAbove) (b ∘ i.succAbove)) :=
  (hg.comp (continuous_const.finInsertNth i continuous_id).continuousOn
    fun _ hx => insertNth_mem_Icc i hc hx).integrableOn_compact isCompact_Icc

/-- **Stokes' theorem on a box**: `∫_{∂[a, b]} dσ f = ∫_{[a, b]} D f` for `f` of class `C¹` near the
box. -/
theorem boxFlux_eq_integral_smoothDirac {a b : EuclideanPoint (n + 1)} (hab : a ≤ b)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} {U : Set (EuclideanPoint (n + 1))}
    (hU : IsOpen U) (hsub : Icc a b ⊆ U) (hf : CliffordContDiffOn 1 f U) :
    boxFlux a b (cliffordCoordinates f) =
      ∫ x in Icc a b, cliffordCoordinates (smoothDirac f) x := by
  set g := cliffordCoordinates f
  have hg : ContDiffOn ℝ 1 g U := hf
  have hdiff : ∀ x ∈ U, HasFDerivAt g (fderiv ℝ g x) x := fun x hx =>
    ((hg.contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero).hasFDerivAt
  have hkey : ∀ x ∈ U, cliffordCoordinates (smoothDirac f) x =
      ∑ i, (cliffordCoordinateMulι i).comp (fderiv ℝ g x) (Pi.single i 1) := fun x hx =>
    cliffordCoordinates_smoothDirac_apply (hdiff x hx).differentiableAt
  have hcont : ContinuousOn (fun x => ∑ i, (cliffordCoordinateMulι i).comp (fderiv ℝ g x)
      (Pi.single i 1)) U :=
    (continuousOn_cliffordCoordinates_smoothDirac hU hf).congr fun x hx => (hkey x hx).symm
  have hdiv := integral_divergence_of_hasFDerivAt_off_countable' a b hab
    (fun i x => cliffordCoordinateMulι i (g x))
    (fun i x => (cliffordCoordinateMulι i).comp (fderiv ℝ g x)) ∅ countable_empty
    (fun i => (cliffordCoordinateMulι i).continuous.comp_continuousOn (hg.continuousOn.mono hsub))
    (fun x hx i => (cliffordCoordinateMulι i).hasFDerivAt.comp x
      (hdiff x (hsub ⟨fun j => (hx.1 j trivial).1.le, fun j => (hx.1 j trivial).2.le⟩)))
    ((hcont.mono hsub).integrableOn_compact isCompact_Icc)
  rw [setIntegral_congr_fun measurableSet_Icc fun x hx => hkey x (hsub hx), hdiv, boxFlux]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sub, (cliffordCoordinateMulι i).integral_comp_comm, (cliffordCoordinateMulι i).integral_comp_comm]
  · exact integrableOn_face (hg.continuousOn.mono hsub) i ⟨le_rfl, hab i⟩
  · exact integrableOn_face (hg.continuousOn.mono hsub) i ⟨hab i, le_rfl⟩

/-- **Cauchy's theorem on a box**: `∫_{∂[a, b]} dσ f = 0` for `f` monogenic of class `C¹` near the
box. -/
theorem boxFlux_eq_zero {a b : EuclideanPoint (n + 1)} (hab : a ≤ b)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} {U : Set (EuclideanPoint (n + 1))}
    (hU : IsOpen U) (hsub : Icc a b ⊆ U) (hf : CliffordContDiffOn 1 f U)
    (hD : EqOn (smoothDirac f) 0 U) :
    boxFlux a b (cliffordCoordinates f) = 0 := by
  rw [boxFlux_eq_integral_smoothDirac hab hU hsub hf,
    setIntegral_congr_fun (g := fun _ => 0) measurableSet_Icc fun x hx => by
      simp [cliffordCoordinates_apply, hD (hsub hx)]]
  simp

/-- A continuous function whose integral over every box in an open set vanishes vanishes there. -/
theorem eqOn_zero_of_setIntegral_Icc_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {m : ℕ} {V : Set (Fin m → ℝ)} (hV : IsOpen V) {u : (Fin m → ℝ) → E}
    (hu : ContinuousOn u V) (h : ∀ a b, a ≤ b → Icc a b ⊆ V → ∫ x in Icc a b, u x = 0) :
    EqOn u 0 V := by
  intro y hy
  refine norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_)
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hV y hy
  obtain ⟨η, hη, hcont⟩ := Metric.continuousWithinAt_iff.1 (hu y hy) ε hε
  set ρ := min δ η / 2 with hρ
  have hρ0 : 0 < ρ := by positivity
  have hsub : Icc (y - fun _ => ρ) (y + fun _ => ρ) ⊆ ball y (min δ η) := fun z hz => by
    rw [mem_ball, dist_pi_lt_iff (by positivity)]
    intro j
    rw [Real.dist_eq, abs_lt]
    have h1 := hz.1 j; have h2 := hz.2 j
    simp only [Pi.sub_apply, Pi.add_apply] at h1 h2
    constructor <;> linarith
  have hle : (y - fun _ => ρ) ≤ y + fun _ => ρ := fun j => by simp; linarith
  have hV' : Icc (y - fun _ => ρ) (y + fun _ => ρ) ⊆ V := fun z hz =>
    hball (ball_subset_ball (min_le_left _ _) (hsub hz))
  have hvol : 0 < volume.real (Icc (y - fun _ => ρ) (y + fun _ => ρ)) := by
    rw [measureReal_def, Real.volume_Icc_pi_toReal hle]
    exact Finset.prod_pos fun j _ => by simp; linarith
  have hint : IntegrableOn u (Icc (y - fun _ => ρ) (y + fun _ => ρ)) :=
    (hu.mono hV').integrableOn_compact isCompact_Icc
  have hbound := norm_setIntegral_le_of_norm_le_const (f := fun z => u z - u y)
    (isCompact_Icc.measure_lt_top (μ := volume)) fun z hz => by
      rw [← dist_eq_norm]
      exact (hcont (hV' hz) (ball_subset_ball (min_le_right _ _) (hsub hz))).le
  rw [integral_sub hint (integrableOn_const isCompact_Icc.measure_lt_top.ne), h _ _ hle hV',
    setIntegral_const, zero_sub, norm_neg, norm_smul, Real.norm_of_nonneg hvol.le] at hbound
  have := le_of_mul_le_mul_left (by linarith [hbound] : volume.real _ * ‖u y‖ ≤ volume.real _ * ε)
    hvol
  simpa using this.trans (le_add_of_nonneg_left le_rfl)

section Convolution

variable {ψ : EuclideanPoint (n + 1) → ℝ} {h : EuclideanPoint (n + 1) → EuclideanCliffordCoordinates (n + 1)}

theorem continuous_integral_face_sub (hh : Continuous h) (i : Fin (n + 1)) (c : ℝ)
    (a' b' : Fin n → ℝ) :
    Continuous fun t => ∫ x in Icc a' b', h (Fin.insertNth (α := fun _ => ℝ) i c x - t) :=
  continuous_parametric_integral_of_continuous
    (by fun_prop : Continuous fun p : EuclideanPoint (n + 1) × (Fin n → ℝ) =>
      h (Fin.insertNth (α := fun _ => ℝ) i c p.2 - p.1)) isCompact_Icc

/-- A face integral of `ψ ⋆ h` is `ψ` integrated against the face integrals of the translates. -/
theorem integral_face_convolution (hψ : Continuous ψ) (hψs : HasCompactSupport ψ)
    (hh : Continuous h) (i : Fin (n + 1)) (c : ℝ) (a' b' : Fin n → ℝ) :
    ∫ x in Icc a' b', (ψ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h) (i.insertNth c x) =
      ∫ t, ψ t • ∫ x in Icc a' b', h (Fin.insertNth (α := fun _ => ℝ) i c x - t) := by
  simp_rw [convolution_lsmul]
  have hcont : Continuous (Function.uncurry fun (x : Fin n → ℝ) (t : EuclideanPoint (n + 1)) =>
      ψ t • h (Fin.insertNth (α := fun _ => ℝ) i c x - t)) :=
    by fun_prop
  have hint : Integrable (Function.uncurry fun (x : Fin n → ℝ) (t : EuclideanPoint (n + 1)) =>
      ψ t • h (Fin.insertNth (α := fun _ => ℝ) i c x - t)) ((volume.restrict (Icc a' b')).prod volume) := by
    rw [← Measure.restrict_univ (μ := (volume : Measure (EuclideanPoint (n + 1)))),
      Measure.prod_restrict]
    refine IntegrableOn.of_forall_sdiff_eq_zero (s := Icc a' b' ×ˢ tsupport ψ)
      (hcont.continuousOn.integrableOn_compact (isCompact_Icc.prod hψs))
      (measurableSet_Icc.prod MeasurableSet.univ) ?_
    rintro ⟨x, t⟩ ⟨⟨hx, -⟩, hn⟩
    have ht : t ∉ tsupport ψ := fun ht => hn ⟨hx, ht⟩
    simp [image_eq_zero_of_notMem_tsupport ht]
  rw [integral_integral_swap hint]
  simp_rw [integral_smul]

/-- A translated face integral is the face integral of the translated box. -/
theorem integral_face_sub (i : Fin (n + 1)) (c : ℝ) (a' b' : Fin n → ℝ)
    (t : EuclideanPoint (n + 1)) :
    ∫ x in Icc a' b', h (Fin.insertNth (α := fun _ => ℝ) i c x - t) =
      ∫ x in Icc (a' - t ∘ i.succAbove) (b' - t ∘ i.succAbove), h (i.insertNth (c - t i) x) := by
  have hins : ∀ x : Fin n → ℝ,
      Fin.insertNth (α := fun _ => ℝ) i c x - t = i.insertNth (c - t i) (x - t ∘ i.succAbove) := fun x => by
    funext j
    rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨k, rfl⟩ <;> simp
  simp_rw [hins]
  have := (measurePreserving_sub_right volume (t ∘ i.succAbove)).setIntegral_preimage_emb
    (measurableEmbedding_subRight _) (fun x => h (i.insertNth (c - t i) x))
    (Icc (a' - t ∘ i.succAbove) (b' - t ∘ i.succAbove))
  rw [preimage_sub_const_Icc, sub_add_cancel, sub_add_cancel] at this
  exact this

/-- **The flux of a mollified function** is the mollifier integrated against the fluxes through
the translated boxes. -/
theorem boxFlux_convolution (hψ : Continuous ψ) (hψs : HasCompactSupport ψ) (hh : Continuous h)
    (a b : EuclideanPoint (n + 1)) :
    boxFlux a b (ψ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h) =
      ∫ t, ψ t • boxFlux (a - t) (b - t) h := by
  have hI : ∀ i c, Integrable fun t => ψ t • ∫ x in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
      h (Fin.insertNth (α := fun _ => ℝ) i c x - t) := fun i c =>
    (hψ.smul (continuous_integral_face_sub hh i c _ _)).integrable_of_hasCompactSupport
      (hψs.smul_right)
  have hsub : ∀ t, boxFlux (a - t) (b - t) h = ∑ i, cliffordCoordinateMulι i
      ((∫ x in Icc (a ∘ i.succAbove) (b ∘ i.succAbove), h (Fin.insertNth (α := fun _ => ℝ) i (b i) x - t)) -
        ∫ x in Icc (a ∘ i.succAbove) (b ∘ i.succAbove), h (Fin.insertNth (α := fun _ => ℝ) i (a i) x - t)) := by
    intro t
    simp only [boxFlux, integral_face_sub]
    rfl
  simp only [hsub]
  simp only [boxFlux, integral_face_convolution hψ hψs hh]
  simp_rw [Finset.smul_sum, ← map_smul, smul_sub]
  rw [integral_finsetSum _ fun i _ => ?_]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [← integral_sub (hI i _) (hI i _)]
    exact ((cliffordCoordinateMulι i).integral_comp_comm ((hI i _).sub (hI i _))).symm
  · exact (cliffordCoordinateMulι i).integrable_comp ((hI i _).sub (hI i _))

end Convolution

/-- The flux depends only on the values on the box. -/
theorem boxFlux_congr {a b : EuclideanPoint (n + 1)} (hab : a ≤ b)
    {g₁ g₂ : EuclideanPoint (n + 1) → EuclideanCliffordCoordinates (n + 1)}
    (h : EqOn g₁ g₂ (Icc a b)) : boxFlux a b g₁ = boxFlux a b g₂ := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [setIntegral_congr_fun measurableSet_Icc fun x hx => h (insertNth_mem_Icc i ⟨hab i, le_rfl⟩ hx),
    setIntegral_congr_fun measurableSet_Icc fun x hx => h (insertNth_mem_Icc i ⟨le_rfl, hab i⟩ hx)]

/-- **The mollification principle behind Morera's theorems**, `n ≥ 2`: `f` continuous on an open `U` is
monogenic there if, whenever `B̄_∞(x₀, 3r) ⊆ U`, the mollification `φ ⋆ h` of every continuous `h`
agreeing with `f` on `B̄_∞(x₀, 3r)`, by a bump `φ` of radius at most `r`, is monogenic on `B_∞(x₀, r)`.
The mollifications converge uniformly to `f` on `B_∞(x₀, r)`, so Weierstrass' theorem applies. -/
theorem smoothMonogenicOnNhd_of_convolution (hn : 2 ≤ n + 1)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} {U : Set (EuclideanPoint (n + 1))}
    (hU : IsOpen U) (hf : ContinuousOn (cliffordCoordinates f) U)
    (hmol : ∀ x₀ r, 0 < r → closedBall x₀ (3 * r) ⊆ U →
      ∀ φ : ContDiffBump (0 : EuclideanPoint (n + 1)), φ.rOut ≤ r →
      ∀ h : EuclideanPoint (n + 1) → EuclideanCliffordCoordinates (n + 1), Continuous h →
      EqOn h (cliffordCoordinates f) (closedBall x₀ (3 * r)) →
      EqOn (smoothDirac fun y => (euclideanCliffordCoordinateEquiv (n + 1)).symm
        ((φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h) y)) 0 (ball x₀ r)) :
    SmoothMonogenicOnNhd f U := by
  intro x₀ hx₀
  obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.1 hU x₀ hx₀
  set r := R / 4 with hr
  have hr0 : 0 < r := by positivity
  set K := closedBall x₀ (3 * r)
  have hKU : K ⊆ U := (closedBall_subset_ball (by linarith)).trans hball
  -- a continuous extension of the coordinates of `f` from `K`
  set p : EuclideanPoint (n + 1) → EuclideanPoint (n + 1) :=
    fun y j => max (x₀ j - 3 * r) (min (y j) (x₀ j + 3 * r))
  have hpK : ∀ y, p y ∈ K := fun y => by
    refine (mem_closedBall.2 ((dist_pi_le_iff (by positivity)).2 fun j => ?_))
    rw [Real.dist_eq, abs_le]
    constructor
    · simp only [p]; linarith [le_max_left (x₀ j - 3 * r) (min (y j) (x₀ j + 3 * r))]
    · simp only [p]
      have := min_le_right (y j) (x₀ j + 3 * r)
      have : max (x₀ j - 3 * r) (min (y j) (x₀ j + 3 * r)) ≤ x₀ j + 3 * r :=
        max_le (by linarith) this
      linarith
  have hpid : ∀ y ∈ K, p y = y := fun y hy => by
    funext j
    have := (dist_pi_le_iff (by positivity)).1 (mem_closedBall.1 hy) j
    rw [Real.dist_eq, abs_le] at this
    simp only [p]
    rw [min_eq_left (by linarith), max_eq_right (by linarith)]
  have hpc : Continuous p := continuous_pi fun j =>
    continuous_const.max ((continuous_apply j).min continuous_const)
  set h := cliffordCoordinates f ∘ p
  have hh : Continuous h := (hf.mono hKU).comp_continuous hpc hpK
  have hhK : EqOn h (cliffordCoordinates f) K := fun y hy => by simp [h, hpid y hy]
  -- the mollified functions
  let φ : ℕ → ContDiffBump (0 : EuclideanPoint (n + 1)) := fun k =>
    ⟨r / (k + 2) / 2, r / (k + 2), by positivity, half_lt_self (by positivity)⟩
  set g : ℕ → EuclideanPoint (n + 1) → EuclideanCliffordCoordinates (n + 1) := fun k =>
    (φ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h
  have hgs : ∀ k, ContDiff ℝ ∞ (g k) := fun k =>
    (φ k).hasCompactSupport_normed.contDiff_convolution_left _ (φ k).contDiff_normed
      hh.locallyIntegrable
  set F : ℕ → EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1) := fun k y =>
    (euclideanCliffordCoordinateEquiv (n + 1)).symm (g k y)
  have hFc : ∀ k, cliffordCoordinates (F k) = g k := fun k => by
    funext y; simp [cliffordCoordinates_apply, F]
  have hrk : ∀ k : ℕ, r / (k + 2) ≤ r := fun k =>
    div_le_self hr0.le (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
  set V := ball x₀ r
  have hFD : ∀ k, EqOn (smoothDirac (F k)) 0 V := fun k =>
    hmol x₀ r hr0 hKU (φ k) (hrk k) h hh hhK
  -- and converge uniformly to `f` on `V`
  have hunif : TendstoUniformlyOn g (cliffordCoordinates f) atTop V := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨δ, hδ, hucont⟩ := Metric.uniformContinuousOn_iff.1
      ((isCompact_closedBall x₀ (3 * r)).uniformContinuousOn_of_continuous (hf.mono hKU))
      (ε / 2) (half_pos hε)
    obtain ⟨N, hN⟩ := exists_nat_gt (r / δ)
    refine eventually_atTop.2 ⟨N, fun k hk y hy => ?_⟩
    have hkδ : r / (k + 2) < δ := by
      rw [div_lt_iff₀ (by positivity)]
      rw [div_lt_iff₀ hδ] at hN
      have : (N : ℝ) ≤ k := by exact_mod_cast hk
      nlinarith
    have hyK : y ∈ K := ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith)) hy
    have hle := (φ k).dist_normed_convolution_le (μ := volume) hh.aestronglyMeasurable
      (x₀ := y) (ε := ε / 2) fun z hz => by
        have hzK : z ∈ K := by
          rw [mem_closedBall]
          have := mem_ball.1 hz; have := mem_ball.1 hy
          linarith [dist_triangle z y x₀, hrk k, show (φ k).rOut = r / (k + 2) from rfl]
        rw [hhK hzK, hhK hyK]
        exact (hucont z hzK y hyK (lt_of_lt_of_le (mem_ball.1 hz) (le_of_lt (by
          simpa [φ] using hkδ)))).le
    rw [dist_comm, ← hhK hyK]
    exact hle.trans_lt (half_lt_self hε)
  -- Weierstrass' theorem
  set e := euclideanSpaceEquiv (n + 1)
  have hlim : TendstoLocallyUniformlyOn (fun k => cliffordCoordinatesL2 (F k))
      (cliffordCoordinatesL2 f) atTop (e ⁻¹' V) := by
    have h1 : ∀ k, cliffordCoordinatesL2 (F k) = g k ∘ e := fun k => by
      funext y; rw [← hFc k]; rfl
    have h2 : cliffordCoordinatesL2 f = cliffordCoordinates f ∘ e := rfl
    simp_rw [h1, h2]
    exact (hunif.comp e).tendstoLocallyUniformlyOn
  have hW := smoothDirac_eqOn_zero_of_tendstoLocallyUniformlyOn hn isOpen_ball
    (Eventually.of_forall fun k => ⟨by
      unfold CliffordContDiffOn
      rw [hFc]; exact (hgs k).contDiffOn.of_le (by simp), hFD k⟩) hlim
  exact smoothMonogenicOnNhd_of_cliffordContDiffOn hn isOpen_ball hW.1 hW.2 x₀ (mem_ball_self hr0)


/-- **Morera's theorem** [BDS82, 10.4, p. 63]: a function continuous on an open set, with vanishing
flux `∫_{∂I} dσ f` through every box `I` in it, is monogenic there, `n ≥ 2`. -/
theorem smoothMonogenicOnNhd_of_boxFlux_eq_zero (hn : 2 ≤ n + 1)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} {U : Set (EuclideanPoint (n + 1))}
    (hU : IsOpen U) (hf : ContinuousOn (cliffordCoordinates f) U)
    (hflux : ∀ a b, a ≤ b → Icc a b ⊆ U → boxFlux a b (cliffordCoordinates f) = 0) :
    SmoothMonogenicOnNhd f U := by
  refine smoothMonogenicOnNhd_of_convolution hn hU hf fun x₀ r hr0 hKU φ hφ h hh hhK => ?_
  set g := φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h
  have hgs : ContDiff ℝ ∞ g :=
    φ.hasCompactSupport_normed.contDiff_convolution_left _ φ.contDiff_normed hh.locallyIntegrable
  set F : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1) := fun y =>
    (euclideanCliffordCoordinateEquiv (n + 1)).symm (g y)
  have hFc : cliffordCoordinates F = g := by
    funext y; simp [cliffordCoordinates_apply, F]
  -- the mollified function has vanishing flux through boxes in `B_∞(x₀, r)`
  have hgflux : ∀ a b, a ≤ b → Icc a b ⊆ ball x₀ r → boxFlux a b g = 0 := by
    intro a b hab hsub
    rw [boxFlux_convolution (φ.contDiff_normed (n := 0)).continuous φ.hasCompactSupport_normed hh]
    rw [← integral_zero (EuclideanPoint (n + 1)) (EuclideanCliffordCoordinates (n + 1))]
    congr 1
    funext t
    by_cases ht : φ.normed volume t = 0
    · simp [ht]
    have htb : t ∈ ball 0 φ.rOut := by
      rw [← φ.support_normed_eq (μ := volume)]; exact ht
    have hsubK : Icc (a - t) (b - t) ⊆ closedBall x₀ (3 * r) := fun z hz => by
      have hz' : z + t ∈ ball x₀ r := hsub ⟨fun j => by
          have := hz.1 j; simp only [Pi.sub_apply] at this; simp only [Pi.add_apply]; linarith,
        fun j => by have := hz.2 j; simp only [Pi.sub_apply] at this; simp only [Pi.add_apply]; linarith⟩
      rw [mem_ball_zero_iff] at htb
      rw [mem_closedBall]
      calc dist z x₀ ≤ dist z (z + t) + dist (z + t) x₀ := dist_triangle _ _ _
        _ = ‖t‖ + dist (z + t) x₀ := by rw [dist_eq_norm, sub_add_cancel_left, norm_neg]
        _ ≤ 3 * r := by linarith [mem_ball.1 hz']
    have hab' : a - t ≤ b - t := sub_le_sub_right hab t
    rw [boxFlux_congr hab' (hhK.mono hsubK), hflux _ _ hab' (hsubK.trans hKU), smul_zero]
  -- so it is monogenic there
  have hF1 : CliffordContDiffOn 1 F univ := by
    change ContDiffOn ℝ 1 (cliffordCoordinates F) univ
    rw [hFc]; exact hgs.contDiffOn.of_le (by simp)
  have hz := eqOn_zero_of_setIntegral_Icc_eq_zero isOpen_ball
    ((continuousOn_cliffordCoordinates_smoothDirac isOpen_univ hF1).mono (subset_univ _))
    fun a b hab hsub => by
      rw [← boxFlux_eq_integral_smoothDirac hab isOpen_univ (subset_univ _) hF1, hFc]
      exact hgflux a b hab hsub
  intro y hy
  have := hz hy
  simp only [cliffordCoordinates_apply, Pi.zero_apply] at this
  simpa using this

/-- **Monogenic functions of class `C¹` are smooth** [BDS82, 8.4, p. 47], `n ≥ 2`: `f` `C¹` with
`D f = 0` on an open `U` is monogenic on `U` in the library's `C^∞` sense. -/
theorem smoothMonogenicOnNhd_of_cliffordContDiffOn_one (hn : 2 ≤ n + 1)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} {U : Set (EuclideanPoint (n + 1))}
    (hU : IsOpen U) (hf : CliffordContDiffOn 1 f U) (hD : EqOn (smoothDirac f) 0 U) :
    SmoothMonogenicOnNhd f U := by
  have hg : ContDiffOn ℝ 1 (cliffordCoordinates f) U := hf
  exact smoothMonogenicOnNhd_of_boxFlux_eq_zero hn hU hg.continuousOn
    fun _ _ hab hsub => boxFlux_eq_zero hab hU hsub hf hD

/-- **Morera's theorem** [BDS82, 10.4, p. 63], `n ≥ 2`: `f` is monogenic on an open `U` iff it is
continuous there with `∫_{∂I} dσ f = 0` for every box `I ⊆ U`. -/
theorem smoothMonogenicOnNhd_iff_boxFlux_eq_zero (hn : 2 ≤ n + 1)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} {U : Set (EuclideanPoint (n + 1))}
    (hU : IsOpen U) :
    SmoothMonogenicOnNhd f U ↔ ContinuousOn (cliffordCoordinates f) U ∧
      ∀ a b, a ≤ b → Icc a b ⊆ U → boxFlux a b (cliffordCoordinates f) = 0 := by
  refine ⟨fun h => ?_, fun h => smoothMonogenicOnNhd_of_boxFlux_eq_zero hn hU h.1 h.2⟩
  obtain ⟨hs, hD⟩ := (smoothMonogenicOnNhd_iff_of_isOpen hU).1 h
  have hs' : ContDiffOn ℝ ∞ (cliffordCoordinates f) U := hs
  exact ⟨hs'.continuousOn, fun _ _ hab hsub =>
    boxFlux_eq_zero hab hU hsub (hs.cliffordContDiffOn 1) hD⟩

/-- `D f` is `C¹` where `f` is `C²`. -/
theorem cliffordContDiffOn_one_smoothDirac {f : EuclideanPoint n → EuclideanCliffordAlgebra n}
    {U : Set (EuclideanPoint n)} (hU : IsOpen U) (hf : CliffordContDiffOn 2 f U) :
    CliffordContDiffOn 1 (smoothDirac f) U := by
  have hg : ContDiffOn ℝ 2 (cliffordCoordinates f) U := hf
  have hd : ContDiffOn ℝ 1 (fderiv ℝ (cliffordCoordinates f)) U :=
    hg.fderiv_of_isOpen hU (by norm_num)
  have hs : ContDiffOn ℝ 1 (fun x => ∑ i, (cliffordCoordinateMulι i).comp
      (fderiv ℝ (cliffordCoordinates f) x) (Pi.single i 1)) U :=
    ContDiffOn.sum fun i _ =>
      (cliffordCoordinateMulι i).contDiff.comp_contDiffOn (hd.clm_apply contDiffOn_const)
  unfold CliffordContDiffOn
  exact hs.congr fun x hx => cliffordCoordinates_smoothDirac_apply
    ((hg.contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num))

/-- **Harmonic functions by fluxes** [BDS82, 10.5, p. 64], `n ≥ 2`: a `C²` function is harmonic on an
open `U` iff the flux of `D f` through every box in `U` vanishes. -/
theorem harmonicOnNhd_iff_boxFlux_smoothDirac_eq_zero (hn : 2 ≤ n + 1)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} {U : Set (EuclideanPoint (n + 1))}
    (hU : IsOpen U) (hf : CliffordContDiffOn 2 f U) :
    InnerProductSpace.HarmonicOnNhd (cliffordCoordinatesL2 f) (euclideanSpaceEquiv (n + 1) ⁻¹' U) ↔
      ∀ a b, a ≤ b → Icc a b ⊆ U → boxFlux a b (cliffordCoordinates (smoothDirac f)) = 0 := by
  have hDf := cliffordContDiffOn_one_smoothDirac hU hf
  have hsq := hf.smoothDirac_smoothDirac_eqOn hU
  constructor
  · intro hH a b hab hsub
    refine boxFlux_eq_zero hab hU hsub hDf fun x hx => ?_
    have hy : (euclideanSpaceEquiv (n + 1)).symm x ∈ euclideanSpaceEquiv (n + 1) ⁻¹' U := by
      simpa using hx
    rw [hsq hx, Pi.neg_apply, Pi.zero_apply, neg_eq_zero, smoothLaplacian,
      (hH _ hy).2.eq_of_nhds]
    simp
  · intro h
    have hc : ContinuousOn (cliffordCoordinates (smoothDirac f)) U :=
      (show ContDiffOn ℝ 1 (cliffordCoordinates (smoothDirac f)) U from hDf).continuousOn
    obtain ⟨-, hDD⟩ := (smoothMonogenicOnNhd_iff_of_isOpen hU).1
      (smoothMonogenicOnNhd_of_boxFlux_eq_zero hn hU hc h)
    have hlap : EqOn (smoothLaplacian f) 0 U := fun x hx => by
      have := hsq hx
      rw [hDD hx, Pi.neg_apply, Pi.zero_apply, eq_comm, neg_eq_zero] at this
      exact this
    exact fun y hy => harmonicAt_of_smoothLaplacian_eqOn_zero hf hU hlap hy

/-! ## Painlevé's theorem -/

/-- Splitting a box by the hyperplane `xⱼ = c` splits the integral. -/
theorem setIntegral_Icc_split {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    {α β : Fin m → ℝ} (j : Fin m) {c : ℝ} (hc₁ : α j ≤ c) (hc₂ : c ≤ β j) {u : (Fin m → ℝ) → E}
    (hu : IntegrableOn u (Icc α β)) :
    ∫ x in Icc α β, u x =
      (∫ x in Icc α (Function.update β j c), u x) + ∫ x in Icc (Function.update α j c) β, u x := by
  have hle₁ : Function.update β j c ≤ β := fun l => by
    rcases eq_or_ne l j with rfl | hl <;> simp [*]
  have hle₂ : α ≤ Function.update α j c := fun l => by
    rcases eq_or_ne l j with rfl | hl <;> simp [*]
  have hunion : Icc α β = Icc α (Function.update β j c) ∪ Icc (Function.update α j c) β := by
    refine (union_subset (Icc_subset_Icc_right hle₁) (Icc_subset_Icc_left hle₂)).antisymm' ?_
    intro x hx
    by_cases hxj : x j ≤ c
    · refine Or.inl ⟨hx.1, fun l => ?_⟩
      rcases eq_or_ne l j with rfl | hl <;> simp [*, hx.2 l]
    · refine Or.inr ⟨fun l => ?_, hx.2⟩
      rcases eq_or_ne l j with rfl | hl
      · simpa using (not_le.1 hxj).le
      · simp [hl, hx.1 l]
  have hnull : volume (Icc α (Function.update β j c) ∩ Icc (Function.update α j c) β) = 0 := by
    refine measure_mono_null (t := Icc (Function.update α j c) (Function.update β j c))
      (fun x hx => ⟨hx.2.1, hx.1.2⟩) ?_
    rw [Real.volume_Icc_pi]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
  rw [hunion, setIntegral_union₀ hnull measurableSet_Icc.nullMeasurableSet
    (hu.mono_set (Icc_subset_Icc_right hle₁)) (hu.mono_set (Icc_subset_Icc_left hle₂))]

/-- **The flux is additive**: splitting a box by the hyperplane `xₖ = c` splits the flux, the two
fluxes through the common face cancelling. -/
theorem boxFlux_split {a b : EuclideanPoint (n + 1)} (hab : a ≤ b)
    {g : EuclideanPoint (n + 1) → EuclideanCliffordCoordinates (n + 1)} (hg : ContinuousOn g (Icc a b))
    (k : Fin (n + 1)) {c : ℝ} (hc₁ : a k ≤ c) (hc₂ : c ≤ b k) :
    boxFlux a b g = boxFlux a (Function.update b k c) g + boxFlux (Function.update a k c) b g := by
  simp only [boxFlux, ← Finset.sum_add_distrib, ← map_add]
  refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
  rcases eq_or_ne i k with rfl | hik
  · have hb : Function.update b i c ∘ i.succAbove = b ∘ i.succAbove := by
      funext j; simp [Fin.succAbove_ne i j]
    have ha : Function.update a i c ∘ i.succAbove = a ∘ i.succAbove := by
      funext j; simp [Fin.succAbove_ne i j]
    simp only [hb, ha, Function.update_self]
    abel
  · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hik.symm
    have hb : Function.update b (i.succAbove j) c ∘ i.succAbove =
        Function.update (b ∘ i.succAbove) j c :=
      Function.update_comp_eq_of_injective _ Fin.succAbove_right_injective _ _
    have ha : Function.update a (i.succAbove j) c ∘ i.succAbove =
        Function.update (a ∘ i.succAbove) j c :=
      Function.update_comp_eq_of_injective _ Fin.succAbove_right_injective _ _
    simp only [hb, ha, Function.update_of_ne hik]
    rw [setIntegral_Icc_split j hc₁ hc₂ (integrableOn_face hg i ⟨hab i, le_rfl⟩),
      setIntegral_Icc_split j hc₁ hc₂ (integrableOn_face hg i ⟨le_rfl, hab i⟩)]
    abel

/-- The flux through a thin slice `sₖ ≤ xₖ ≤ tₖ` of a box is small, uniformly. -/
theorem exists_norm_boxFlux_update_le {a b : EuclideanPoint (n + 1)} (hab : a ≤ b)
    {g : EuclideanPoint (n + 1) → EuclideanCliffordCoordinates (n + 1)} (hg : ContinuousOn g (Icc a b))
    (k : Fin (n + 1)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ s t, a k ≤ s → s ≤ t → t ≤ b k → t - s < δ →
      ‖boxFlux (Function.update a k s) (Function.update b k t) g‖ ≤ ε := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  set Λ := ∑ i : Fin (n + 1), ‖cliffordCoordinateMulι i‖
  have hΛ : 0 ≤ Λ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  set η := ε / (Λ + 1)
  have hη : 0 < η := by positivity
  set D := 1 + ∑ l, (b l - a l)
  have hDl : ∀ l, b l - a l ≤ D := fun l => by
    have := Finset.single_le_sum (fun l (_ : l ∈ Finset.univ) => sub_nonneg.2 (hab l))
      (Finset.mem_univ l)
    linarith
  have hD1 : 1 ≤ D := le_add_of_nonneg_right (Finset.sum_nonneg fun l _ => sub_nonneg.2 (hab l))
  set Vk := volume.real (Icc (a ∘ k.succAbove) (b ∘ k.succAbove))
  have hVk : 0 ≤ Vk := measureReal_nonneg
  obtain ⟨δ₁, hδ₁, hu⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous hg) (η / (Vk + 1)) (by positivity)
  set C := 2 * (|B| + 1) * D ^ n
  have hC : 0 < C := by positivity
  refine ⟨min δ₁ (η / C), by positivity, fun s t hs hst ht hδ => ?_⟩
  have hab' : Function.update a k s ≤ Function.update b k t := fun l => by
    rcases eq_or_ne l k with rfl | hl <;> simp [*, hab l]
  have hsub : Icc (Function.update a k s) (Function.update b k t) ⊆ Icc a b := fun x hx =>
    ⟨fun l => le_trans (by rcases eq_or_ne l k with rfl | hl <;> simp [*]) (hx.1 l),
     fun l => le_trans (hx.2 l) (by rcases eq_or_ne l k with rfl | hl <;> simp [*])⟩
  have hg' := hg.mono hsub
  have hface : ∀ i : Fin (n + 1), ‖(∫ x in Icc (Function.update a k s ∘ i.succAbove)
      (Function.update b k t ∘ i.succAbove), g (i.insertNth (Function.update b k t i) x)) -
      ∫ x in Icc (Function.update a k s ∘ i.succAbove) (Function.update b k t ∘ i.succAbove),
        g (i.insertNth (Function.update a k s i) x)‖ ≤ η := by
    intro i
    have hmem : ∀ c ∈ Icc (Function.update a k s i) (Function.update b k t i), ∀ x ∈
        Icc (Function.update a k s ∘ i.succAbove) (Function.update b k t ∘ i.succAbove),
        i.insertNth c x ∈ Icc a b := fun c hc x hx => hsub (insertNth_mem_Icc i hc hx)
    have h₁ := integrableOn_face hg' i ⟨hab' i, le_rfl⟩
    have h₂ := integrableOn_face hg' i ⟨le_rfl, hab' i⟩
    rcases eq_or_ne i k with rfl | hik
    · have hbk : Function.update b i t ∘ i.succAbove = b ∘ i.succAbove := by
        funext j; simp [Fin.succAbove_ne i j]
      have hak : Function.update a i s ∘ i.succAbove = a ∘ i.succAbove := by
        funext j; simp [Fin.succAbove_ne i j]
      rw [← integral_sub h₁ h₂]
      simp only [hbk, hak, Function.update_self] at hmem ⊢
      refine (norm_setIntegral_le_of_norm_le_const (C := η / (Vk + 1))
        isCompact_Icc.measure_lt_top fun x hx => ?_).trans ?_
      · rw [← dist_eq_norm]
        refine (hu _ (hmem t ⟨hst, le_rfl⟩ x hx) _ (hmem s ⟨le_rfl, hst⟩ x hx) ?_).le
        refine lt_of_le_of_lt ((dist_pi_le_iff (by linarith)).2 fun j => ?_)
          (lt_of_lt_of_le hδ (min_le_left _ _))
        rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨l, rfl⟩
        · simp [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hst)]
        · simp; linarith
      · rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hik.symm
      have hb : Function.update b (i.succAbove j) t ∘ i.succAbove =
          Function.update (b ∘ i.succAbove) j t :=
        Function.update_comp_eq_of_injective _ Fin.succAbove_right_injective _ _
      have ha : Function.update a (i.succAbove j) s ∘ i.succAbove =
          Function.update (a ∘ i.succAbove) j s :=
        Function.update_comp_eq_of_injective _ Fin.succAbove_right_injective _ _
      simp only [hb, ha, Function.update_of_ne hik] at hmem ⊢
      have hle : Function.update (a ∘ i.succAbove) j s ≤ Function.update (b ∘ i.succAbove) j t :=
        fun l => by rcases eq_or_ne l j with rfl | hl <;> simp [*, hab (i.succAbove l)]
      have hvol : volume.real (Icc (Function.update (a ∘ i.succAbove) j s)
          (Function.update (b ∘ i.succAbove) j t)) ≤ (t - s) * D ^ n := by
        rw [measureReal_def, Real.volume_Icc_pi_toReal hle]
        have hfun : (fun l => Function.update (b ∘ i.succAbove) j t l -
            Function.update (a ∘ i.succAbove) j s l) =
            Function.update (fun l => b (i.succAbove l) - a (i.succAbove l)) j (t - s) := by
          funext l; rcases eq_or_ne l j with rfl | hl <;> simp [*]
        rw [hfun, Finset.prod_update_of_mem (Finset.mem_univ j)]
        refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.2 hst)
        calc ∏ l ∈ Finset.univ \ {j}, (b (i.succAbove l) - a (i.succAbove l))
            ≤ ∏ l ∈ Finset.univ \ {j}, D :=
              Finset.prod_le_prod₀ (fun l _ => sub_nonneg.2 (hab _)) fun l _ => hDl _
          _ = D ^ (Finset.univ \ {j}).card := Finset.prod_const _
          _ ≤ D ^ n := pow_le_pow_right₀ hD1 ((Finset.card_le_card Finset.sdiff_subset).trans
              (by simp))
      have hint : ∀ c ∈ Icc (a i) (b i), ‖∫ x in Icc (Function.update (a ∘ i.succAbove) j s)
          (Function.update (b ∘ i.succAbove) j t), g (i.insertNth c x)‖ ≤
            (|B| + 1) * ((t - s) * D ^ n) := fun c hc =>
        (norm_setIntegral_le_of_norm_le_const isCompact_Icc.measure_lt_top fun x hx =>
          (hB _ (hmem c hc x hx)).trans ((le_abs_self B).trans (le_add_of_nonneg_right zero_le_one))).trans
          (mul_le_mul_of_nonneg_left hvol (by positivity))
      calc _ ≤ _ := norm_sub_le _ _
        _ ≤ (|B| + 1) * ((t - s) * D ^ n) + (|B| + 1) * ((t - s) * D ^ n) :=
          add_le_add (hint _ ⟨hab i, le_rfl⟩) (hint _ ⟨le_rfl, hab i⟩)
        _ = C * (t - s) := by ring
        _ ≤ C * (η / C) := mul_le_mul_of_nonneg_left
          ((lt_of_lt_of_le hδ (min_le_right _ _)).le) hC.le
        _ = η := mul_div_cancel₀ _ hC.ne'
  calc ‖boxFlux (Function.update a k s) (Function.update b k t) g‖
      ≤ ∑ i : Fin (n + 1), ‖cliffordCoordinateMulι i‖ * η := by
        unfold boxFlux
        refine (norm_sum_le _ _).trans ?_
        gcongr with i
        exact ((cliffordCoordinateMulι i).le_opNorm _).trans
          (mul_le_mul_of_nonneg_left (hface i) (norm_nonneg _))
    _ = Λ * η := (Finset.sum_mul _ _ _).symm
    _ ≤ ε := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith

/-- **Painlevé's theorem** [BDS82, 10.6, p. 64], `n ≥ 2`: a function continuous on an open `U` and
monogenic off the hyperplane `xₖ = c` is monogenic on `U`. -/
theorem smoothMonogenicOnNhd_of_smoothMonogenicOnNhd_diff_hyperplane (hn : 2 ≤ n + 1)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} {U : Set (EuclideanPoint (n + 1))}
    (hU : IsOpen U) (k : Fin (n + 1)) (c : ℝ) (hf : ContinuousOn (cliffordCoordinates f) U)
    (hm : SmoothMonogenicOnNhd f (U \ {x | x k = c})) :
    SmoothMonogenicOnNhd f U := by
  have hV : IsOpen (U \ {x : EuclideanPoint (n + 1) | x k = c}) :=
    hU.sdiff (isClosed_eq (continuous_apply k) continuous_const)
  obtain ⟨hs, hD⟩ := (smoothMonogenicOnNhd_iff_of_isOpen hV).1 hm
  have hoff : ∀ a b, a ≤ b → Icc a b ⊆ U → (∀ x ∈ Icc a b, x k ≠ c) →
      boxFlux a b (cliffordCoordinates f) = 0 := fun a b hab hsub hne =>
    boxFlux_eq_zero hab hV (fun x hx => ⟨hsub hx, hne x hx⟩) (hs.cliffordContDiffOn 1) hD
  refine smoothMonogenicOnNhd_of_boxFlux_eq_zero hn hU hf fun a b hab hsub => ?_
  have hg : ContinuousOn (cliffordCoordinates f) (Icc a b) := hf.mono hsub
  by_cases hlo : c < a k
  · exact hoff a b hab hsub fun x hx => (lt_of_lt_of_le hlo (hx.1 k)).ne'
  by_cases hhi : b k < c
  · exact hoff a b hab hsub fun x hx => (lt_of_le_of_lt (hx.2 k) hhi).ne
  push Not at hlo hhi
  have hupd_le : ∀ {t : ℝ}, t ≤ b k → Function.update b k t ≤ b := fun ht l => by
    rcases eq_or_ne l k with rfl | hl <;> simp [*]
  have hle_upd : ∀ {t : ℝ}, a k ≤ t → a ≤ Function.update a k t := fun ht l => by
    rcases eq_or_ne l k with rfl | hl <;> simp [*]
  have hle_upd' : ∀ {t : ℝ}, a k ≤ t → a ≤ Function.update b k t := fun ht l => by
    rcases eq_or_ne l k with rfl | hl <;> simp [*, hab l]
  have hupd_le' : ∀ {t : ℝ}, t ≤ b k → Function.update a k t ≤ b := fun ht l => by
    rcases eq_or_ne l k with rfl | hl <;> simp [*, hab l]
  rw [boxFlux_split hab hg k hlo hhi]
  have hsmall : ∀ x : EuclideanCliffordCoordinates (n + 1), (∀ ε > 0, ‖x‖ ≤ ε) → x = 0 :=
    fun x hx => norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε hε => by simpa using hx ε hε)
  have hlower : boxFlux a (Function.update b k c) (cliffordCoordinates f) = 0 := by
    refine hsmall _ fun ε hε => ?_
    obtain ⟨δ, hδ, hthin⟩ := exists_norm_boxFlux_update_le hab hg k hε
    rcases hlo.eq_or_lt with hak | hak
    · have ha : Function.update a k c = a := by rw [← hak]; exact Function.update_eq_self k a
      simpa [ha] using hthin c c hlo le_rfl hhi (by simpa using hδ)
    · set s := max (a k) (c - δ / 2)
      have hs₁ : a k ≤ s := le_max_left _ _
      have hs₂ : s < c := max_lt hak (by linarith)
      have hs₃ : c - s < δ := by linarith [le_max_right (a k) (c - δ / 2)]
      have hsplit := boxFlux_split (hle_upd' hlo) (hg.mono (Icc_subset_Icc_right (hupd_le hhi))) k
        hs₁ (by simpa using hs₂.le)
      rw [Function.update_idem] at hsplit
      rw [hsplit, hoff a (Function.update b k s) (hle_upd' hs₁)
        ((Icc_subset_Icc_right (hupd_le (hs₂.le.trans hhi))).trans hsub)
        (fun x hx => (lt_of_le_of_lt (by simpa using hx.2 k) hs₂).ne), zero_add]
      exact hthin s c hs₁ hs₂.le hhi hs₃
  have hupper : boxFlux (Function.update a k c) b (cliffordCoordinates f) = 0 := by
    refine hsmall _ fun ε hε => ?_
    obtain ⟨δ, hδ, hthin⟩ := exists_norm_boxFlux_update_le hab hg k hε
    rcases hhi.eq_or_lt with hbk | hbk
    · have hb : Function.update b k c = b := by rw [hbk]; exact Function.update_eq_self k b
      simpa [hb] using hthin c c hlo le_rfl hhi (by simpa using hδ)
    · set t := min (b k) (c + δ / 2)
      have ht₁ : t ≤ b k := min_le_left _ _
      have ht₂ : c < t := lt_min hbk (by linarith)
      have ht₃ : t - c < δ := by linarith [min_le_right (b k) (c + δ / 2)]
      have hsplit := boxFlux_split (hupd_le' hhi) (hg.mono (Icc_subset_Icc_left (hle_upd hlo))) k
        (by simpa using ht₂.le) ht₁
      rw [Function.update_idem] at hsplit
      rw [hsplit, hoff (Function.update a k t) b (hupd_le' ht₁)
        ((Icc_subset_Icc_left (hle_upd (hlo.trans ht₂.le))).trans hsub)
        (fun x hx => (lt_of_lt_of_le ht₂ (by simpa using hx.1 k)).ne'), add_zero]
      exact hthin c t hlo ht₂.le ht₁ ht₃
  rw [hlower, hupper, add_zero]

/-! ## Stokes' theorem for `g dσ f` -/

local notation "𝕄" => cliffordMulCoord (n + 1)
local notation "𝔈" => euclideanCliffordCoordinateEquiv (n + 1)
local notation "ιv" i => CliffordAlgebra.ι (euclideanQuadraticForm (n + 1)) (standardBasisVector i)

/-- The flux `∫_{∂[a, b]} g dσ f` of the pair `g`, `f` through the boundary of the box `[a, b]`, in
coordinates. -/
def boxFluxMul (a b : EuclideanPoint (n + 1))
    (g f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)) :
    EuclideanCliffordCoordinates (n + 1) :=
  ∑ i, ((∫ x in Icc (a ∘ i.succAbove) (b ∘ i.succAbove), cliffordCoordinates
      (fun y => g y * CliffordAlgebra.ι (euclideanQuadraticForm (n + 1)) (standardBasisVector i) * f y)
      (i.insertNth (b i) x)) -
    ∫ x in Icc (a ∘ i.succAbove) (b ∘ i.succAbove), cliffordCoordinates
      (fun y => g y * CliffordAlgebra.ι (euclideanQuadraticForm (n + 1)) (standardBasisVector i) * f y)
      (i.insertNth (a i) x))

/-- **Stokes' theorem on a box** [BDS82, 9.2, p. 52]: `∫_{∂[a, b]} g dσ f = ∫_{[a, b]} ((g D) f + g (D f))`
for `f`, `g` of class `C¹` near the box. -/
theorem boxFluxMul_eq_integral {a b : EuclideanPoint (n + 1)} (hab : a ≤ b)
    {g f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} {U : Set (EuclideanPoint (n + 1))}
    (hU : IsOpen U) (hsub : Icc a b ⊆ U) (hg : CliffordContDiffOn 1 g U)
    (hf : CliffordContDiffOn 1 f U) :
    boxFluxMul a b g f = ∫ x in Icc a b,
      cliffordCoordinates (fun y => smoothRightDirac g y * f y + g y * smoothDirac f y) x := by
  set G := cliffordCoordinates g
  set F := cliffordCoordinates f
  have hG : ContDiffOn ℝ 1 G U := hg
  have hF : ContDiffOn ℝ 1 F U := hf
  have hdG : ∀ x ∈ U, HasFDerivAt G (fderiv ℝ G x) x := fun x hx =>
    ((hG.contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero).hasFDerivAt
  have hdF : ∀ x ∈ U, HasFDerivAt F (fderiv ℝ F x) x := fun x hx =>
    ((hF.contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero).hasFDerivAt
  have hfield : ∀ i, (fun y => cliffordCoordinates (fun y => g y * (ιv i) * f y) y) =
      fun y => 𝕄 (𝕄 (G y) (𝔈 (ιv i))) (F y) := fun i => by
    funext y; simp only [cliffordCoordinates_apply, G, F, cliffordMulCoord_apply]
  set Φ' : Fin (n + 1) → EuclideanPoint (n + 1) → EuclideanPoint (n + 1) →L[ℝ]
      EuclideanCliffordCoordinates (n + 1) := fun i x =>
    (𝕄 (𝕄 (G x) (𝔈 (ιv i)))).comp (fderiv ℝ F x) +
      ((𝕄).flip (F x)).comp (((𝕄).flip (𝔈 (ιv i))).comp (fderiv ℝ G x))
  have hΦ : ∀ i, ∀ x ∈ U, HasFDerivAt (fun y => 𝕄 (𝕄 (G y) (𝔈 (ιv i))) (F y)) (Φ' i x) x :=
    fun i x hx => ((𝕄).hasFDerivAt_of_bilinear
      (((𝕄).flip (𝔈 (ιv i))).hasFDerivAt.comp x (hdG x hx)) (hdF x hx)).congr_fderiv
      (ContinuousLinearMap.ext fun _ => by
        simp only [add_apply, ContinuousLinearMap.precompR_apply,
          ContinuousLinearMap.precompL_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply, Φ', Function.comp_apply])
  set S : EuclideanPoint (n + 1) → EuclideanCliffordCoordinates (n + 1) := fun x =>
    ∑ i, (𝕄 (𝕄 (G x) (𝔈 (ιv i))) (fderiv ℝ F x (Pi.single i 1)) +
      𝕄 (𝕄 (fderiv ℝ G x (Pi.single i 1)) (𝔈 (ιv i))) (F x))
  have hSΦ : ∀ x, ∑ i, Φ' i x (Pi.single i 1) = S x := fun _ => by
    simp only [Φ', S, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply]
  have hS : ∀ x ∈ U, S x =
      cliffordCoordinates (fun y => smoothRightDirac g y * f y + g y * smoothDirac f y) x := by
    intro x hx
    have h1 : ∀ i, fderiv ℝ F x (Pi.single i 1) = 𝔈 (smoothPartial i f x) := fun i => by
      rw [← standardBasisVector, ← cliffordCoordinates_smoothPartial_apply i f x
        (hdF x hx).differentiableAt, cliffordCoordinates_apply]
    have h2 : ∀ i, fderiv ℝ G x (Pi.single i 1) = 𝔈 (smoothPartial i g x) := fun i => by
      rw [← standardBasisVector, ← cliffordCoordinates_smoothPartial_apply i g x
        (hdG x hx).differentiableAt, cliffordCoordinates_apply]
    simp only [S, h1, h2]
    simp only [G, F, cliffordCoordinates_apply, cliffordMulCoord_apply, ← map_add, ← map_sum]
    congr 1
    simp only [smoothRightDirac, smoothDirac, smul_eq_mul, Finset.sum_mul, Finset.mul_sum,
      Finset.sum_add_distrib, mul_assoc]
    exact add_comm _ _
  have hcont : ContinuousOn S U := by
    have hG' := hG.continuousOn_fderiv_of_isOpen hU le_rfl
    have hF' := hF.continuousOn_fderiv_of_isOpen hU le_rfl
    refine continuousOn_finsetSum _ fun i _ => ContinuousOn.add ?_ ?_
    · exact ((𝕄).continuous.comp_continuousOn (((𝕄).continuous.comp_continuousOn
        hG.continuousOn).clm_apply continuousOn_const)).clm_apply (hF'.clm_apply continuousOn_const)
    · have h1 : ContinuousOn (fun x => fderiv ℝ G x (Pi.single i 1)) U :=
        hG'.clm_apply continuousOn_const
      have h2 : ContinuousOn (fun x => 𝕄 (fderiv ℝ G x (Pi.single i 1)) (𝔈 (ιv i))) U :=
        ((𝕄).continuous.comp_continuousOn h1).clm_apply continuousOn_const
      exact ((𝕄).continuous.comp_continuousOn h2).clm_apply hF.continuousOn
  have hdiv := integral_divergence_of_hasFDerivAt_off_countable' a b hab
    (fun i y => 𝕄 (𝕄 (G y) (𝔈 (ιv i))) (F y)) Φ' ∅ countable_empty
    (fun i => ?_)
    (fun x hx i => hΦ i x (hsub ⟨fun j => (hx.1 j trivial).1.le, fun j => (hx.1 j trivial).2.le⟩))
    (((hcont.mono hsub).integrableOn_compact isCompact_Icc).congr_fun
      (fun x _ => (hSΦ x).symm) measurableSet_Icc)
  · simp only [hSΦ] at hdiv
    rw [← setIntegral_congr_fun measurableSet_Icc fun x hx => hS x (hsub hx), hdiv, boxFluxMul]
    simp only [hfield]
  · exact ((𝕄).continuous.comp_continuousOn (((𝕄).continuous.comp_continuousOn
      (hG.continuousOn.mono hsub)).clm_apply continuousOn_const)).clm_apply (hF.continuousOn.mono hsub)

/-- **Cauchy's theorem on a box** [BDS82, 9.3, p. 52]: `∫_{∂[a, b]} g dσ f = 0` for `g` right and
`f` left monogenic, of class `C¹` near the box. -/
theorem boxFluxMul_eq_zero {a b : EuclideanPoint (n + 1)} (hab : a ≤ b)
    {g f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} {U : Set (EuclideanPoint (n + 1))}
    (hU : IsOpen U) (hsub : Icc a b ⊆ U) (hg : CliffordContDiffOn 1 g U)
    (hf : CliffordContDiffOn 1 f U) (hDg : EqOn (smoothRightDirac g) 0 U)
    (hDf : EqOn (smoothDirac f) 0 U) :
    boxFluxMul a b g f = 0 := by
  rw [boxFluxMul_eq_integral hab hU hsub hg hf,
    setIntegral_congr_fun (g := fun _ => 0) measurableSet_Icc fun x hx => by
      simp [cliffordCoordinates_apply, hDg (hsub hx), hDf (hsub hx)]]
  simp

end CliffordAnalysis
