/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.HalfSpace.PaleyWiener
public import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
public import Mathlib.Analysis.Distribution.FourierMultiplier
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# The `L²` Poisson representation of harmonic functions on the upper half space

A function `U : ℝⁿ × ℝ → F` of class `C²` on the upper half space `z > 0`, with values in a complex
inner product space, harmonic there (`ΔU = ∂_z²U + ∑ⱼ ∂ⱼ²U = 0`, `halfSpaceLaplacian`), whose
slices `U(·, z)` are square integrable with `∫ |U(x, z)|² dx ≤ M`, is the Poisson–Fourier
extension `𝓕⁻(e^{−2π|ξ|z} G)` (`halfSpaceExt`, `ClassicalAnalysis/HalfSpace/FourierExtension.lean`)
of a square-integrable `G`, and conversely every such extension is harmonic:

* `harmonic_halfSpaceExt` — **the extension is harmonic**: `𝓕⁻(e^{−2π|ξ|z} G)` is `C²` on
  `z > 0` (`contDiffOn_two_halfSpaceExt`) with `ΔU = 0` (`halfSpaceLaplacian_halfSpaceExt`): for
  `0 < s < z` its derivatives are the extensions of the square-integrable
  `(2πi⟨ξ, v⟩ − 2π|ξ|t) e^{−2π|ξ|s} G` (`fderiv_halfSpaceExt_eq_shift`), and the symbols of
  `∂_z²` and `∂ⱼ²` add up to `(2π|ξ|)² + ∑ⱼ (2πiξⱼ)² = 0`;
* `integral_inner_slice_second_difference` — with `h_g(t) = ∫ ⟪g, U(·, t)⟫`,
  `h_g(s + δ) + h_g(s − δ) − 2h_g(s) = −∫₀^δ (δ − r)(h_{Δg}(s + r) + h_{Δg}(s − r)) dr` for every
  Schwartz `g`: for compactly supported `g` by differentiating under the integral twice and
  integrating by parts twice in `x`, then by density of the compactly supported Schwartz
  functions (`SchwartzMap.dense_hasCompactSupport`);
* `halfSpaceCoshDefect_eq_zero`, `ae_halfSpaceSliceFourier_cosh` — **the cosh law**: on the
  Fourier side, `v_t = 𝓕[U(·, t)]` (`halfSpaceSliceFourier`) satisfies
  `v_{s+δ} + v_{s−δ} = 2cosh(2π|ξ|δ) v_s` almost everywhere, `0 ≤ δ < s`: the defect `E_G(δ)`
  against a test function `G` supported in a ball solves `E_G(δ) = ∫₀^δ (δ − r) E_{ΛG}(r) dr`,
  `ΛG = (2π)²|ξ|²G` (`fourierNegLaplacian`), and iterating the a priori bound gives
  `|E_G(δ)| ≤ K (s(2πR)²δ)ᵏ/k!` for every `k`;
* `ae_halfSpaceSliceFourier_lattice` — on every lattice `kτ`, `v_{(k+1)τ} = e^{−2π|ξ|τ} v_{kτ}`
  for `k ≥ 1`: the growing solution `e^{2π|ξ|t}` of the recursion would violate the `L²` bound
  (`ae_eq_zero_of_integral_exp_mul_le`);
* `exists_eq_halfSpaceExt_of_harmonic` — **the representation** `U = 𝓕⁻(e^{−2π|ξ|z} G)` with
  `G = e^{2π|ξ|} v₁` and `∫ |G|² ≤ M` (Fatou's lemma), first at the rational heights
  `(a + 1)/(b + 1)`, then everywhere by continuity; `n ≥ 1`;
* `eq_halfSpaceExt_of_harmonic_of_tendsto` — if moreover `U(·, z) → g` in `L²` as `z → 0⁺`, then
  `U = 𝓕⁻(e^{−2π|ξ|z} 𝓕g)`, `L²` limits being unique (`ae_eq_of_tendsto_integral_norm_sub_sq`).

This is the second-order companion of the first-order Paley–Wiener theorem of
`ClassicalAnalysis/HalfSpace/PaleyWiener.lean`. Clifford-free; read in `ℂ_{m+1}` in
`Hardy/MultivectorHarmonicConjugate.lean`.
-/

@[expose] public section

noncomputable section

open MeasureTheory FourierTransform Filter Topology SchwartzMap Set
open scoped InnerProductSpace ContDiff LineDeriv Laplacian

namespace ClassicalAnalysis

variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

set_option hygiene false in
local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-- **The Laplacian** `ΔU = ∂_z²U + ∑ⱼ ∂ⱼ²U` of a function `U` of `(x, z) ∈ ℝⁿ × ℝ`. -/
def halfSpaceLaplacian (U : EuclideanSpace ℝ (Fin n) × ℝ → F)
    (q : EuclideanSpace ℝ (Fin n) × ℝ) : F :=
  fderiv ℝ (fun p => fderiv ℝ U p (0, 1)) q (0, 1) +
    ∑ j : Fin n, fderiv ℝ (fun p => fderiv ℝ U p (EuclideanSpace.single j 1, 0)) q
      (EuclideanSpace.single j 1, 0)

omit [CompleteSpace F] in
/-- The Laplacian on the open upper half space only sees the function there. -/
theorem halfSpaceLaplacian_congr {U U' : 𝔼 × ℝ → F} (h : ∀ p : 𝔼 × ℝ, 0 < p.2 → U p = U' p)
    {q : 𝔼 × ℝ} (hq : 0 < q.2) : halfSpaceLaplacian U q = halfSpaceLaplacian U' q := by
  have hS : IsOpen {p : 𝔼 × ℝ | 0 < p.2} := isOpen_lt continuous_const continuous_snd
  have hD : ∀ y : 𝔼 × ℝ, (fun p => fderiv ℝ U p y) =ᶠ[𝓝 q] fun p => fderiv ℝ U' p y :=
    fun y => Filter.eventually_of_mem (hS.mem_nhds hq) fun p hp => by
      have hev : U =ᶠ[𝓝 p] U' := Filter.eventually_of_mem (hS.mem_nhds hp) fun p' hp' => h p' hp'
      simp only [hev.fderiv_eq]
  simp only [halfSpaceLaplacian, (hD _).fderiv_eq]

/-! ## Pairing the slices against compactly supported test functions -/

omit [CompleteSpace F] in
/-- **Differentiating a slice pairing**: for `w` of class `C¹` on the upper half space and a
continuous compactly supported `ψ`, `d/dt ∫ ⟪ψ, w(·, t)⟫ = ∫ ⟪ψ, ∂_z w(·, t)⟫` at `t > 0`. -/
theorem hasDerivAt_integral_inner_slice_of_continuous {w : 𝔼 × ℝ → F}
    (hw : ContDiffOn ℝ 1 w {q | 0 < q.2}) {ψ : 𝔼 → F} (hψ : Continuous ψ)
    (hψc : HasCompactSupport ψ) {z : ℝ} (hz : 0 < z) :
    HasDerivAt (fun t => ∫ x, ⟪ψ x, w (x, t)⟫_ℂ) (∫ x, ⟪ψ x, fderiv ℝ w (x, z) (0, 1)⟫_ℂ) z := by
  have hUo : IsOpen {q : 𝔼 × ℝ | 0 < q.2} := isOpen_lt continuous_const continuous_snd
  have hdiff : ∀ q : 𝔼 × ℝ, 0 < q.2 → HasFDerivAt w (fderiv ℝ w q) q := fun q hq =>
    ((hw.differentiableOn one_ne_zero).differentiableAt (hUo.mem_nhds hq)).hasFDerivAt
  have hcontD : ContinuousOn (fderiv ℝ w) {q : 𝔼 × ℝ | 0 < q.2} :=
    hw.continuousOn_fderiv_of_isOpen hUo le_rfl
  have hslice : ∀ t : ℝ, 0 < t → Continuous fun x : 𝔼 => w (x, t) := fun t ht =>
    hw.continuousOn.comp_continuous (continuous_id.prodMk continuous_const) fun _ => ht
  have hsliceD : ∀ t : ℝ, 0 < t → ∀ v, Continuous fun x : 𝔼 => fderiv ℝ w (x, t) v :=
    fun t ht v => (hcontD.comp_continuous (continuous_id.prodMk continuous_const)
      fun _ => ht).clm_apply continuous_const
  have hK : IsCompact (tsupport ψ) := hψc
  have hψ0 : ∀ x ∉ tsupport ψ, ψ x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport hx
  obtain ⟨C, hC⟩ := (hK.prod (isCompact_Icc (a := z / 2) (b := 2 * z))).exists_bound_of_continuousOn
    ((hcontD.clm_apply (continuousOn_const (c := ((0 : 𝔼), (1 : ℝ))))).mono fun q hq => by
      have := hq.2.1
      simp only [Set.mem_ofPred_eq]
      linarith)
  obtain ⟨-, hderiv⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun t x => ⟪ψ x, w (x, t)⟫_ℂ) (F' := fun t x => ⟪ψ x, fderiv ℝ w (x, t) (0, 1)⟫_ℂ)
    (x₀ := z) (bound := fun x => ‖ψ x‖ * C) (s := Set.Ioo (z / 2) (2 * z))
    (Ioo_mem_nhds (by linarith) (by linarith))
    (Filter.Eventually.mono (Ioi_mem_nhds hz) fun t ht =>
      (hψ.inner (hslice t ht)).aestronglyMeasurable)
    ((hψ.inner (hslice z hz)).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hK fun x hx => by simp [hψ0 x hx]))
    (hψ.inner (hsliceD z hz _)).aestronglyMeasurable
    (ae_of_all _ fun x t ht => by
      by_cases hx : x ∈ tsupport ψ
      · exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
          (hC _ (Set.mk_mem_prod hx ⟨ht.1.le, ht.2.le⟩)) (norm_nonneg _))
      · simp [hψ0 x hx])
    ((hψ.norm.mul continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hK fun x hx => by simp [hψ0 x hx]))
    (ae_of_all _ fun x t ht => by
      have ht0 : 0 < t := by linarith [ht.1]
      have h1 : HasDerivAt (fun s : ℝ => (x, s)) ((0 : 𝔼), (1 : ℝ)) t :=
        (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
      have h2 := (hdiff (x, t) ht0).comp_hasDerivAt t h1
      simpa using (hasDerivAt_const t (ψ x)).inner ℂ h2)
  exact hderiv

omit [CompleteSpace F] in
/-- **Integration by parts on a slice**: for `W` of class `C¹` on the upper half space and `ψ` of
class `C¹` with compact support, `∫ ⟪ψ, ∂ᵥW(·, z)⟫ = −∫ ⟪∂ᵥψ, W(·, z)⟫` for `z > 0`. -/
theorem integral_inner_fderiv_slice_eq_neg {W : 𝔼 × ℝ → F} (hW : ContDiffOn ℝ 1 W {q | 0 < q.2})
    {ψ : 𝔼 → F} (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ) {z : ℝ} (hz : 0 < z) (v : 𝔼) :
    ∫ x, ⟪ψ x, fderiv ℝ W (x, z) (v, 0)⟫_ℂ = -∫ x, ⟪fderiv ℝ ψ x v, W (x, z)⟫_ℂ := by
  have hUo : IsOpen {q : 𝔼 × ℝ | 0 < q.2} := isOpen_lt continuous_const continuous_snd
  have hdiff : ∀ q : 𝔼 × ℝ, 0 < q.2 → HasFDerivAt W (fderiv ℝ W q) q := fun q hq =>
    ((hW.differentiableOn one_ne_zero).differentiableAt (hUo.mem_nhds hq)).hasFDerivAt
  have hcontD : ContinuousOn (fderiv ℝ W) {q : 𝔼 × ℝ | 0 < q.2} :=
    hW.continuousOn_fderiv_of_isOpen hUo le_rfl
  have hslice : Continuous fun x : 𝔼 => W (x, z) :=
    hW.continuousOn.comp_continuous (continuous_id.prodMk continuous_const) fun _ => hz
  have hsliceD : Continuous fun x : 𝔼 => fderiv ℝ W (x, z) (v, 0) :=
    (hcontD.comp_continuous (continuous_id.prodMk continuous_const)
      fun _ => hz).clm_apply continuous_const
  have hK : IsCompact (tsupport ψ) := hψc
  have hψ0 : ∀ x ∉ tsupport ψ, ψ x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport hx
  have hψ'0 : ∀ x ∉ tsupport ψ, fderiv ℝ ψ x = 0 := fun x hx => fderiv_of_notMem_tsupport ℝ hx
  have hψ' : Continuous (fderiv ℝ ψ) := hψ.continuous_fderiv one_ne_zero
  have hψd : Differentiable ℝ ψ := hψ.differentiable one_ne_zero
  have hint : ∀ φ w : 𝔼 → F, Continuous φ → (∀ x ∉ tsupport ψ, φ x = 0) → Continuous w →
      Integrable (fun x => ⟪φ x, w x⟫_ℂ) := by
    intro φ w hφ hφK hw
    refine (hφ.inner hw).integrable_of_hasCompactSupport (HasCompactSupport.intro hK fun x hx => ?_)
    simp [hφK x hx]
  have hg : ∀ x, HasFDerivAt (fun y : 𝔼 => W (y, z))
      ((fderiv ℝ W (x, z)).comp (ContinuousLinearMap.inl ℝ 𝔼 ℝ)) x := fun x =>
    (hdiff (x, z) hz).comp x (hasFDerivAt_prodMk_left x z)
  exact integral_bilinear_hasFDerivAt_right_eq_neg_left_of_integrable
    (B := (isBoundedBilinearMap_inner (𝕜 := ℂ) (E := F)).toContinuousLinearMap) (v := v)
    (hint _ _ (hψ'.clm_apply continuous_const) (fun x hx => by simp [hψ'0 x hx]) hslice)
    (hint _ _ hψ.continuous hψ0 hsliceD) (hint _ _ hψ.continuous hψ0 hslice)
    (fun x _ => (hψd x).hasFDerivAt) (fun x _ => hg x)

omit [CompleteSpace F] in
theorem integrable_inner_of_hasCompactSupport {φ w : 𝔼 → F} (hφ : Continuous φ)
    (hφc : HasCompactSupport φ) (hw : Continuous w) : Integrable fun x => ⟪φ x, w x⟫_ℂ :=
  (hφ.inner hw).integrable_of_hasCompactSupport (HasCompactSupport.intro hφc fun x hx => by
    simp [image_eq_zero_of_notMem_tsupport hx])

omit [CompleteSpace F] in
theorem hasCompactSupport_lineDerivOp {ψ : 𝓢(𝔼, F)} (hψ : HasCompactSupport (ψ : 𝔼 → F))
    (v : 𝔼) : HasCompactSupport ((∂_{v} ψ : 𝓢(𝔼, F)) : 𝔼 → F) :=
  HasCompactSupport.intro hψ fun x hx => by
    simp [lineDerivOp_apply_eq_fderiv, fderiv_of_notMem_tsupport ℝ hx]

omit [CompleteSpace F] in
theorem hasCompactSupport_laplacian {ψ : 𝓢(𝔼, F)} (hψ : HasCompactSupport (ψ : 𝔼 → F)) :
    HasCompactSupport ((Δ ψ : 𝓢(𝔼, F)) : 𝔼 → F) := by
  rw [laplacian_eq_sum (EuclideanSpace.basisFun (Fin n) ℝ)]
  refine HasCompactSupport.intro hψ fun x hx => ?_
  simp only [sum_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  have h := hasCompactSupport_lineDerivOp hψ (EuclideanSpace.basisFun (Fin n) ℝ j)
  rw [lineDerivOp_apply_eq_fderiv, fderiv_of_notMem_tsupport ℝ (fun h' => hx ?_)]
  · simp
  exact (tsupport_fderiv_apply_subset ℝ _).trans (closure_minimal (fun y hy => subset_tsupport _
    (by simpa [lineDerivOp_apply_eq_fderiv] using hy)) (isClosed_tsupport _)) h'

omit [CompleteSpace F] in
theorem laplacian_apply_eq_sum (ψ : 𝓢(𝔼, F)) (x : 𝔼) :
    (Δ ψ : 𝓢(𝔼, F)) x = ∑ j : Fin n,
      (∂_{EuclideanSpace.single j (1 : ℝ)} (∂_{EuclideanSpace.single j (1 : ℝ)} ψ) : 𝓢(𝔼, F))
        x := by
  rw [laplacian_eq_sum (EuclideanSpace.basisFun (Fin n) ℝ), sum_apply]
  simp only [EuclideanSpace.basisFun_apply]

variable {U : 𝔼 × ℝ → F}

omit [CompleteSpace F] in
theorem contDiffOn_fderiv_apply_of_contDiffOn_two (hU : ContDiffOn ℝ 2 U {q | 0 < q.2})
    (y : 𝔼 × ℝ) : ContDiffOn ℝ 1 (fun p => fderiv ℝ U p y) {q | 0 < q.2} :=
  (hU.fderiv_of_isOpen (isOpen_lt continuous_const continuous_snd) (m := 1)
    (by norm_num)).clm_apply contDiffOn_const

omit [CompleteSpace F] in
/-- **The second derivative of a slice pairing**: for a harmonic `U` of class `C²` and a compactly
supported Schwartz function `ψ`, `d/dt ∫ ⟪ψ, ∂_zU(·, t)⟫ = −∫ ⟪Δψ, U(·, t)⟫` at `t > 0`. -/
theorem hasDerivAt_integral_inner_deriv_slice (hU : ContDiffOn ℝ 2 U {q | 0 < q.2})
    (hΔ : ∀ q : 𝔼 × ℝ, 0 < q.2 → halfSpaceLaplacian U q = 0) (ψ : 𝓢(𝔼, F))
    (hψ : HasCompactSupport (ψ : 𝔼 → F)) {z : ℝ} (hz : 0 < z) :
    HasDerivAt (fun t => ∫ x, ⟪ψ x, fderiv ℝ U (x, t) (0, 1)⟫_ℂ)
      (-∫ x, ⟪(Δ ψ : 𝓢(𝔼, F)) x, U (x, z)⟫_ℂ) z := by
  have h1 := hasDerivAt_integral_inner_slice_of_continuous
    (contDiffOn_fderiv_apply_of_contDiffOn_two hU (0, 1)) ψ.continuous hψ hz
  convert h1 using 1
  set e : Fin n → 𝔼 := fun j => EuclideanSpace.single j 1
  have hU1 : ContDiffOn ℝ 1 U {q | 0 < q.2} := hU.of_le (by norm_num)
  have hUo : IsOpen {q : 𝔼 × ℝ | 0 < q.2} := isOpen_lt continuous_const continuous_snd
  have hcont : ∀ y : 𝔼 × ℝ, Continuous fun x : 𝔼 =>
      fderiv ℝ (fun p => fderiv ℝ U p y) (x, z) y := fun y =>
    (((contDiffOn_fderiv_apply_of_contDiffOn_two hU y).continuousOn_fderiv_of_isOpen hUo
      le_rfl).comp_continuous (continuous_id.prodMk continuous_const) fun _ => hz).clm_apply
      continuous_const
  have hslice : Continuous fun x : 𝔼 => U (x, z) :=
    hU.continuousOn.comp_continuous (continuous_id.prodMk continuous_const) fun _ => hz
  have hzz : ∀ x, fderiv ℝ (fun p => fderiv ℝ U p (0, 1)) (x, z) (0, 1) =
      -∑ j, fderiv ℝ (fun p => fderiv ℝ U p (e j, 0)) (x, z) (e j, 0) := fun x =>
    eq_neg_of_add_eq_zero_left (hΔ (x, z) hz)
  have hj : ∀ j, ∫ x, ⟪ψ x, fderiv ℝ (fun p => fderiv ℝ U p (e j, 0)) (x, z) (e j, 0)⟫_ℂ =
      ∫ x, ⟪(∂_{e j} (∂_{e j} ψ) : 𝓢(𝔼, F)) x, U (x, z)⟫_ℂ := fun j => by
    rw [integral_inner_fderiv_slice_eq_neg (contDiffOn_fderiv_apply_of_contDiffOn_two hU (e j, 0))
      (ψ.smooth 1) hψ hz (e j)]
    have h2 := integral_inner_fderiv_slice_eq_neg hU1 ((∂_{e j} ψ).smooth 1)
      (hasCompactSupport_lineDerivOp hψ (e j)) hz (e j)
    simp only [lineDerivOp_apply_eq_fderiv] at h2 ⊢
    rw [h2, neg_neg]
  simp only [hzz, inner_neg_right, inner_sum, integral_neg, laplacian_apply_eq_sum, sum_inner]
  rw [integral_finsetSum _ fun j _ => integrable_inner_of_hasCompactSupport ψ.continuous hψ
      (hcont (e j, 0)),
    integral_finsetSum _ fun j _ => integrable_inner_of_hasCompactSupport
      (∂_{e j} (∂_{e j} ψ)).continuous
      (hasCompactSupport_lineDerivOp (hasCompactSupport_lineDerivOp hψ _) _) hslice]
  exact congrArg Neg.neg (Finset.sum_congr rfl fun j _ => (hj j).symm)

/-- **A second-order Taylor identity**: if `f'' ` is the continuous second derivative of `f` on
`(0, ∞)`, then `f(s + δ) + f(s − δ) − 2f(s) = ∫₀^δ (δ − r)(f''(s + r) + f''(s − r)) dr` for
`0 ≤ δ < s`. -/
theorem add_add_sub_two_mul_eq_integral {f f' f'' : ℝ → ℂ}
    (hf : ∀ t, 0 < t → HasDerivAt f (f' t) t) (hf' : ∀ t, 0 < t → HasDerivAt f' (f'' t) t)
    (hc : ContinuousOn f'' (Ioi 0)) {s δ : ℝ} (hδ : 0 ≤ δ) (hδs : δ < s) :
    f (s + δ) + f (s - δ) - 2 * f s =
      ∫ r in (0 : ℝ)..δ, ((δ - r : ℝ) : ℂ) * (f'' (s + r) + f'' (s - r)) := by
  have hI : ∀ r ∈ uIcc (0 : ℝ) δ, 0 < s + r ∧ 0 < s - r := fun r hr => by
    rw [uIcc_of_le hδ] at hr
    exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hA : ∀ r ∈ uIcc (0 : ℝ) δ, HasDerivAt (fun r => f (s + r) + f (s - r))
      (f' (s + r) - f' (s - r)) r := fun r hr => by
    rw [sub_eq_add_neg]
    exact ((hf _ (hI r hr).1).comp_const_add s r).add ((hf _ (hI r hr).2).comp_const_sub s r)
  have hA' : ∀ r ∈ uIcc (0 : ℝ) δ, HasDerivAt (fun r => f' (s + r) - f' (s - r))
      (f'' (s + r) + f'' (s - r)) r := fun r hr => by
    rw [← sub_neg_eq_add]
    exact ((hf' _ (hI r hr).1).comp_const_add s r).sub ((hf' _ (hI r hr).2).comp_const_sub s r)
  have hcA' : ContinuousOn (fun r => f' (s + r) - f' (s - r)) (uIcc 0 δ) := fun r hr =>
    (hA' r hr).continuousAt.continuousWithinAt
  have hcA'' : ContinuousOn (fun r => f'' (s + r) + f'' (s - r)) (uIcc 0 δ) := by
    refine ContinuousOn.add ?_ ?_
    · exact hc.comp (continuousOn_const.add continuousOn_id) fun r hr => (hI r hr).1
    · exact hc.comp (continuousOn_const.sub continuousOn_id) fun r hr => (hI r hr).2
  have hu : ∀ r ∈ uIcc (0 : ℝ) δ, HasDerivAt (fun r : ℝ => ((δ - r : ℝ) : ℂ)) (-1) r :=
    fun r _ => by simpa using ((hasDerivAt_id r).const_sub δ).ofReal_comp
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hA' intervalIntegrable_const
    hcA''.intervalIntegrable]
  simp only [sub_self, Complex.ofReal_zero, zero_mul, sub_zero, add_zero, neg_one_mul,
    intervalIntegral.integral_neg, sub_neg_eq_add, zero_sub]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hA hcA'.intervalIntegrable]
  simp only [add_zero, sub_zero]
  ring

omit [CompleteSpace F] in
/-- **The pairing identity for compactly supported test functions**: for harmonic `U` of class `C²`
and a compactly supported Schwartz function `ψ`, with `h_ψ(t) = ∫ ⟪ψ, U(·, t)⟫`,
`h_ψ(s + δ) + h_ψ(s − δ) − 2h_ψ(s) = −∫₀^δ (δ − r)(h_{Δψ}(s + r) + h_{Δψ}(s − r)) dr`. -/
theorem integral_inner_slice_second_difference_of_hasCompactSupport
    (hU : ContDiffOn ℝ 2 U {q | 0 < q.2})
    (hΔ : ∀ q : 𝔼 × ℝ, 0 < q.2 → halfSpaceLaplacian U q = 0) (ψ : 𝓢(𝔼, F))
    (hψ : HasCompactSupport (ψ : 𝔼 → F)) {s δ : ℝ} (hδ : 0 ≤ δ) (hδs : δ < s) :
    (∫ x, ⟪ψ x, U (x, s + δ)⟫_ℂ) + (∫ x, ⟪ψ x, U (x, s - δ)⟫_ℂ) - 2 * ∫ x, ⟪ψ x, U (x, s)⟫_ℂ =
      -∫ r in (0 : ℝ)..δ, ((δ - r : ℝ) : ℂ) * ((∫ x, ⟪(Δ ψ : 𝓢(𝔼, F)) x, U (x, s + r)⟫_ℂ) +
        ∫ x, ⟪(Δ ψ : 𝓢(𝔼, F)) x, U (x, s - r)⟫_ℂ) := by
  have hU1 : ContDiffOn ℝ 1 U {q | 0 < q.2} := hU.of_le (by norm_num)
  have hc : ContinuousOn (fun t => -∫ x, ⟪(Δ ψ : 𝓢(𝔼, F)) x, U (x, t)⟫_ℂ) (Ioi 0) :=
    fun t ht => ((hasDerivAt_integral_inner_slice_of_continuous hU1 (Δ ψ).continuous
      (hasCompactSupport_laplacian hψ) ht).continuousAt.neg).continuousWithinAt
  rw [add_add_sub_two_mul_eq_integral
    (fun t ht => hasDerivAt_integral_inner_slice_of_continuous hU1 ψ.continuous hψ ht)
    (fun t ht => hasDerivAt_integral_inner_deriv_slice hU hΔ ψ hψ ht) hc hδ hδs,
    ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun r _ => ?_
  ring

/-! ## Schwartz test functions -/

omit [CompleteSpace F] in
theorem continuousOn_integral_inner_slice_of_hasCompactSupport
    (hU : ContDiffOn ℝ 1 U {q | 0 < q.2}) {φ : 𝔼 → F} (hφ : Continuous φ)
    (hφc : HasCompactSupport φ) : ContinuousOn (fun t => ∫ x, ⟪φ x, U (x, t)⟫_ℂ) (Ioi 0) :=
  fun _ ht => (hasDerivAt_integral_inner_slice_of_continuous hU hφ hφc
    ht).continuousAt.continuousWithinAt

omit [CompleteSpace F] in
theorem integral_inner_slice_eq_inner {t : ℝ} (hL2 : MemLp (fun x => U (x, t)) 2)
    (g : 𝓢(𝔼, F)) :
    ∫ x, ⟪g x, U (x, t)⟫_ℂ = ⟪g.toLp 2 (volume : Measure 𝔼), halfSpaceSlice U t⟫_ℂ := by
  rw [halfSpaceSlice_of_memLp hL2, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [g.coeFn_toLp 2, hL2.coeFn_toLp] with x h1 h2
  rw [h1, h2]

omit [CompleteSpace F] in
theorem norm_halfSpaceSlice_le {t M : ℝ} (hL2 : MemLp (fun x => U (x, t)) 2)
    (hM : ∫ x, ‖U (x, t)‖ ^ 2 ≤ M) : ‖halfSpaceSlice U t‖ ≤ Real.sqrt M := by
  rw [← Real.sqrt_sq (norm_nonneg (halfSpaceSlice U t)), L2_norm_sq_eq_integral (𝕜 := ℂ)]
  refine Real.sqrt_le_sqrt (Eq.trans_le ?_ hM)
  rw [halfSpaceSlice_of_memLp hL2]
  refine integral_congr_ae ?_
  filter_upwards [hL2.coeFn_toLp] with x hx
  rw [hx]

omit [CompleteSpace F] in
theorem norm_integral_inner_slice_le {t M : ℝ} (hL2 : MemLp (fun x => U (x, t)) 2)
    (hM : ∫ x, ‖U (x, t)‖ ^ 2 ≤ M) (g : 𝓢(𝔼, F)) :
    ‖∫ x, ⟪g x, U (x, t)⟫_ℂ‖ ≤ ‖g.toLp 2 (volume : Measure 𝔼)‖ * Real.sqrt M := by
  rw [integral_inner_slice_eq_inner hL2]
  exact (norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (norm_halfSpaceSlice_le hL2 hM) (norm_nonneg _))

omit [CompleteSpace F] in
theorem tendsto_integral_inner_slice {t : ℝ} (hL2 : MemLp (fun x => U (x, t)) 2)
    {ψ : ℕ → 𝓢(𝔼, F)} {g : 𝓢(𝔼, F)} (hψ : Tendsto ψ atTop (𝓝 g)) :
    Tendsto (fun k => ∫ x, ⟪ψ k x, U (x, t)⟫_ℂ) atTop (𝓝 (∫ x, ⟪g x, U (x, t)⟫_ℂ)) := by
  simp only [integral_inner_slice_eq_inner hL2]
  exact ((continuous_toLp.tendsto g).comp hψ).inner tendsto_const_nhds

omit [CompleteSpace F] in
/-- **The slice pairings are continuous** for Schwartz test functions: uniform limits of those of
compactly supported ones. -/
theorem continuousOn_integral_inner_slice (hU : ContDiffOn ℝ 1 U {q | 0 < q.2})
    (hL2 : ∀ z, 0 < z → MemLp (fun x => U (x, z)) 2)
    {M : ℝ} (hM : ∀ z, 0 < z → ∫ x, ‖U (x, z)‖ ^ 2 ≤ M) (g : 𝓢(𝔼, F)) :
    ContinuousOn (fun t => ∫ x, ⟪g x, U (x, t)⟫_ℂ) (Ioi 0) := by
  obtain ⟨ψ, hψc, hψ⟩ := mem_closure_iff_seq_limit.1
    (SchwartzMap.dense_hasCompactSupport (E := 𝔼) (F := F) g)
  have hT : Tendsto (fun k => ‖g.toLp 2 (volume : Measure 𝔼) - (ψ k).toLp 2 (volume : Measure 𝔼)‖ *
      Real.sqrt M) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := g.toLp 2 (volume : Measure 𝔼))).sub
      ((continuous_toLp.tendsto g).comp hψ)).norm.mul_const (Real.sqrt M)
  refine TendstoUniformlyOn.continuousOn (F := fun k t => ∫ x, ⟪ψ k x, U (x, t)⟫_ℂ)
    (p := atTop) ?_ (Frequently.of_forall fun k =>
      continuousOn_integral_inner_slice_of_hasCompactSupport hU (ψ k).continuous (hψc k))
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [hT.eventually (gt_mem_nhds hε)] with k hk t ht
  rw [dist_eq_norm, integral_inner_slice_eq_inner (hL2 t ht),
    integral_inner_slice_eq_inner (hL2 t ht), ← inner_sub_left]
  exact ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
    (norm_halfSpaceSlice_le (hL2 t ht) (hM t ht)) (norm_nonneg _))).trans_lt hk

omit [CompleteSpace F] in
/-- **The pairing identity for Schwartz test functions**: for harmonic `U` of class `C²` with
square-integrable slices of bounded norm, and every Schwartz `g`, with `h_g(t) = ∫ ⟪g, U(·, t)⟫`,
`h_g(s + δ) + h_g(s − δ) − 2h_g(s) = −∫₀^δ (δ − r)(h_{Δg}(s + r) + h_{Δg}(s − r)) dr` for
`0 ≤ δ < s`; by density of the compactly supported Schwartz functions. -/
theorem integral_inner_slice_second_difference (hU : ContDiffOn ℝ 2 U {q | 0 < q.2})
    (hΔ : ∀ q : 𝔼 × ℝ, 0 < q.2 → halfSpaceLaplacian U q = 0)
    (hL2 : ∀ z, 0 < z → MemLp (fun x => U (x, z)) 2)
    {M : ℝ} (hM : ∀ z, 0 < z → ∫ x, ‖U (x, z)‖ ^ 2 ≤ M) (g : 𝓢(𝔼, F)) {s δ : ℝ} (hδ : 0 ≤ δ)
    (hδs : δ < s) :
    (∫ x, ⟪g x, U (x, s + δ)⟫_ℂ) + (∫ x, ⟪g x, U (x, s - δ)⟫_ℂ) - 2 * ∫ x, ⟪g x, U (x, s)⟫_ℂ =
      -∫ r in (0 : ℝ)..δ, ((δ - r : ℝ) : ℂ) * ((∫ x, ⟪(Δ g : 𝓢(𝔼, F)) x, U (x, s + r)⟫_ℂ) +
        ∫ x, ⟪(Δ g : 𝓢(𝔼, F)) x, U (x, s - r)⟫_ℂ) := by
  have hU1 : ContDiffOn ℝ 1 U {q | 0 < q.2} := hU.of_le (by norm_num)
  obtain ⟨ψ, hψc, hψ⟩ := mem_closure_iff_seq_limit.1
    (SchwartzMap.dense_hasCompactSupport (E := 𝔼) (F := F) g)
  have hΔψ : Tendsto (fun k => (Δ (ψ k) : 𝓢(𝔼, F))) atTop (𝓝 (Δ g)) :=
    ((LineDeriv.laplacianCLM ℝ 𝔼 𝓢(𝔼, F)).continuous.tendsto g).comp hψ
  have hs : 0 < s := by linarith
  have hL := ((tendsto_integral_inner_slice (hL2 _ (by linarith : 0 < s + δ)) hψ).add
    (tendsto_integral_inner_slice (hL2 _ (by linarith : 0 < s - δ)) hψ)).sub
      ((tendsto_integral_inner_slice (hL2 _ hs) hψ).const_mul 2)
  have hI : ∀ r ∈ Set.uIoc (0 : ℝ) δ, 0 < s + r ∧ 0 < s - r ∧ 0 ≤ δ - r ∧ δ - r ≤ δ :=
      fun r hr => by
    rw [uIoc_of_le hδ] at hr
    exact ⟨by linarith [hr.1], by linarith [hr.2], by linarith [hr.2], by linarith [hr.1]⟩
  set B := ‖(Δ g : 𝓢(𝔼, F)).toLp 2‖ + 1
  have hB : ∀ᶠ k in atTop, ‖(Δ (ψ k) : 𝓢(𝔼, F)).toLp 2‖ ≤ B :=
    (((continuous_toLp.tendsto _).comp hΔψ).norm.eventually (gt_mem_nhds (lt_add_one _))).mono
      fun k hk => hk.le
  have hR : Tendsto (fun k => ∫ r in (0 : ℝ)..δ, ((δ - r : ℝ) : ℂ) *
      ((∫ x, ⟪(Δ (ψ k) : 𝓢(𝔼, F)) x, U (x, s + r)⟫_ℂ) +
        ∫ x, ⟪(Δ (ψ k) : 𝓢(𝔼, F)) x, U (x, s - r)⟫_ℂ)) atTop
      (𝓝 (∫ r in (0 : ℝ)..δ, ((δ - r : ℝ) : ℂ) * ((∫ x, ⟪(Δ g : 𝓢(𝔼, F)) x, U (x, s + r)⟫_ℂ) +
        ∫ x, ⟪(Δ g : 𝓢(𝔼, F)) x, U (x, s - r)⟫_ℂ))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ => δ * (B * Real.sqrt M + B * Real.sqrt M)) (Eventually.of_forall fun k => ?_) ?_
      intervalIntegrable_const (ae_of_all _ fun r hr => ?_)
    · have hc := continuousOn_integral_inner_slice_of_hasCompactSupport hU1 (Δ (ψ k)).continuous
        (hasCompactSupport_laplacian (hψc k))
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_uIoc
      refine (Complex.continuous_ofReal.comp_continuousOn
        (continuousOn_const.sub continuousOn_id)).mul (ContinuousOn.add ?_ ?_)
      · exact hc.comp (continuousOn_const.add continuousOn_id) fun r hr => (hI r hr).1
      · exact hc.comp (continuousOn_const.sub continuousOn_id) fun r hr => (hI r hr).2.1
    · filter_upwards [hB] with k hk
      refine ae_of_all _ fun r hr => ?_
      obtain ⟨h1, h2, h3, h4⟩ := hI r hr
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h3]
      refine mul_le_mul h4 ((norm_add_le _ _).trans (add_le_add ?_ ?_)) (norm_nonneg _) hδ
      · exact (norm_integral_inner_slice_le (hL2 _ h1) (hM _ h1) _).trans
          (mul_le_mul_of_nonneg_right hk (Real.sqrt_nonneg _))
      · exact (norm_integral_inner_slice_le (hL2 _ h2) (hM _ h2) _).trans
          (mul_le_mul_of_nonneg_right hk (Real.sqrt_nonneg _))
    · obtain ⟨h1, h2, -, -⟩ := hI r hr
      exact ((tendsto_integral_inner_slice (hL2 _ h1) hΔψ).add
        (tendsto_integral_inner_slice (hL2 _ h2) hΔψ)).const_mul _
  refine tendsto_nhds_unique hL (hR.neg.congr fun k => ?_)
  exact (integral_inner_slice_second_difference_of_hasCompactSupport hU hΔ (ψ k) (hψc k) hδ
    hδs).symm

/-! ## The Fourier side -/

/-- The Fourier transforms `v_t = 𝓕[U(·, t)]` of the slices (`0` when a slice is not square
integrable). -/
def halfSpaceSliceFourier (U : EuclideanSpace ℝ (Fin n) × ℝ → F) (t : ℝ) :
    EuclideanSpace ℝ (Fin n) → F :=
  ((𝓕 (halfSpaceSlice U t) : Lp F 2 (volume : Measure 𝔼)) : 𝔼 → F)

theorem memLp_halfSpaceSliceFourier (t : ℝ) : MemLp (halfSpaceSliceFourier U t) 2 :=
  Lp.memLp _

/-- **The symbol of `−Δ`**: `ΛG = −𝓕(Δ(𝓕⁻G)) = (2π)²|ξ|²G` (`fourierNegLaplacian_apply`). -/
def fourierNegLaplacian (G : 𝓢(EuclideanSpace ℝ (Fin n), F)) :
    𝓢(EuclideanSpace ℝ (Fin n), F) :=
  -𝓕 (Δ (𝓕⁻ G))

theorem fourierNegLaplacian_apply (G : 𝓢(𝔼, F)) (ξ : 𝔼) :
    fourierNegLaplacian G ξ = ((2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 : ℝ) • G ξ := by
  rw [fourierNegLaplacian, laplacian_eq_fourierMultiplierCLM, fourierMultiplierCLM_apply]
  have h : (fun ξ : 𝔼 => ‖ξ‖ ^ 2).HasTemperateGrowth := by fun_prop
  simp [FourierTransform.fourier_smul, smulLeftCLM_apply_apply h, smul_smul]

/-- **Parseval for the slice pairings**: `∫ ⟪g, U(·, t)⟫ = ∫ ⟪𝓕g, v_t⟫`. -/
theorem integral_inner_slice_eq_fourier {t : ℝ} (hL2 : MemLp (fun x => U (x, t)) 2)
    (g : 𝓢(𝔼, F)) :
    ∫ x, ⟪g x, U (x, t)⟫_ℂ = ∫ ξ, ⟪𝓕 g ξ, halfSpaceSliceFourier U t ξ⟫_ℂ := by
  rw [integral_inner_eq_integral_inner_fourier g hL2, halfSpaceSliceFourier,
    halfSpaceSlice_of_memLp hL2]

theorem continuousOn_integral_inner_fourier (hU : ContDiffOn ℝ 1 U {q | 0 < q.2})
    (hL2 : ∀ z, 0 < z → MemLp (fun x => U (x, z)) 2)
    {M : ℝ} (hM : ∀ z, 0 < z → ∫ x, ‖U (x, z)‖ ^ 2 ≤ M) (G : 𝓢(𝔼, F)) :
    ContinuousOn (fun t => ∫ ξ, ⟪G ξ, halfSpaceSliceFourier U t ξ⟫_ℂ) (Ioi 0) := by
  refine (continuousOn_integral_inner_slice hU hL2 hM (𝓕⁻ G)).congr fun t ht => ?_
  simp only
  rw [integral_inner_slice_eq_fourier (hL2 t ht), fourier_fourierInv_eq]

/-- **The pairing identity on the Fourier side**: with `H_G(t) = ∫ ⟪G, v_t⟫`,
`H_G(s + δ) + H_G(s − δ) − 2H_G(s) = ∫₀^δ (δ − r)(H_{ΛG}(s + r) + H_{ΛG}(s − r)) dr`. -/
theorem integral_inner_fourier_second_difference (hU : ContDiffOn ℝ 2 U {q | 0 < q.2})
    (hΔ : ∀ q : 𝔼 × ℝ, 0 < q.2 → halfSpaceLaplacian U q = 0)
    (hL2 : ∀ z, 0 < z → MemLp (fun x => U (x, z)) 2)
    {M : ℝ} (hM : ∀ z, 0 < z → ∫ x, ‖U (x, z)‖ ^ 2 ≤ M) (G : 𝓢(𝔼, F)) {s δ : ℝ} (hδ : 0 ≤ δ)
    (hδs : δ < s) :
    (∫ ξ, ⟪G ξ, halfSpaceSliceFourier U (s + δ) ξ⟫_ℂ) +
        (∫ ξ, ⟪G ξ, halfSpaceSliceFourier U (s - δ) ξ⟫_ℂ) -
        2 * ∫ ξ, ⟪G ξ, halfSpaceSliceFourier U s ξ⟫_ℂ =
      ∫ r in (0 : ℝ)..δ, ((δ - r : ℝ) : ℂ) *
        ((∫ ξ, ⟪fourierNegLaplacian G ξ, halfSpaceSliceFourier U (s + r) ξ⟫_ℂ) +
          ∫ ξ, ⟪fourierNegLaplacian G ξ, halfSpaceSliceFourier U (s - r) ξ⟫_ℂ) := by
  have h := integral_inner_slice_second_difference hU hΔ hL2 hM (𝓕⁻ G) hδ hδs
  have hΛ : 𝓕 (Δ (𝓕⁻ G)) = -fourierNegLaplacian G := by simp [fourierNegLaplacian]
  rw [integral_inner_slice_eq_fourier (hL2 _ (by linarith)),
    integral_inner_slice_eq_fourier (hL2 _ (by linarith)),
    integral_inner_slice_eq_fourier (hL2 _ (by linarith)), fourier_fourierInv_eq] at h
  rw [h, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun r hr => ?_
  rw [uIcc_of_le hδ] at hr
  rw [integral_inner_slice_eq_fourier (hL2 _ (by linarith [hr.1])),
    integral_inner_slice_eq_fourier (hL2 _ (by linarith [hr.2])), hΛ]
  simp only [neg_apply, inner_neg_left, integral_neg]
  ring

/-! ## Uniqueness for the slice equation `v'' = 4π²|ξ|²v` -/

/-- `∫₀^δ (δ − r) 2a² cosh(ar) dr = 2cosh(aδ) − 2`. -/
theorem integral_sub_mul_cosh (a δ : ℝ) :
    ∫ r in (0 : ℝ)..δ, (δ - r) * (2 * Real.cosh (a * r) * a ^ 2) = 2 * Real.cosh (a * δ) - 2 := by
  have hd : ∀ r, HasDerivAt (fun r => (δ - r) * (2 * a * Real.sinh (a * r)) +
      2 * Real.cosh (a * r)) ((δ - r) * (2 * Real.cosh (a * r) * a ^ 2)) r := fun r => by
    have h1 : HasDerivAt (fun r => a * r) a r := by simpa using (hasDerivAt_id r).const_mul a
    have h2 := ((hasDerivAt_id r).const_sub δ).mul (h1.sinh.const_mul (2 * a))
    have h3 := h1.cosh.const_mul 2
    convert h2.add h3 using 1
    · rfl
    · simp only [id]
      ring
  have hc : Continuous fun r => (δ - r) * (2 * Real.cosh (a * r) * a ^ 2) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r) (hc.intervalIntegrable _ _)]
  simp

omit [CompleteSpace F] in
theorem memLp_smul_and_sqrt_le {G : 𝔼 → F} (hG : MemLp G 2) {c : 𝔼 → ℝ} (hc : Continuous c)
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ ξ, G ξ ≠ 0 → |c ξ| ≤ C) :
    MemLp (fun ξ => c ξ • G ξ) 2 ∧
      Real.sqrt (∫ ξ, ‖c ξ • G ξ‖ ^ 2) ≤ C * Real.sqrt (∫ ξ, ‖G ξ‖ ^ 2) := by
  have hle : ∀ ξ, ‖c ξ • G ξ‖ ≤ C * ‖G ξ‖ := fun ξ => by
    by_cases h : G ξ = 0
    · simp [h]
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hC ξ h) (norm_nonneg _)
  have hm : MemLp (fun ξ => c ξ • G ξ) 2 :=
    hG.of_le_mul (hc.aestronglyMeasurable.smul hG.aestronglyMeasurable) (ae_of_all _ hle)
  refine ⟨hm, ?_⟩
  rw [← Real.sqrt_sq hC0, ← Real.sqrt_mul (sq_nonneg _), ← integral_const_mul]
  refine Real.sqrt_le_sqrt (integral_mono (hm.integrable_norm_pow two_ne_zero)
    ((hG.integrable_norm_pow two_ne_zero).const_mul _) fun ξ => ?_)
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (hle ξ) 2

theorem norm_integral_inner_fourier_le (hL2 : ∀ z, 0 < z → MemLp (fun x => U (x, z)) 2)
    {M : ℝ} (hM : ∀ z, 0 < z → ∫ x, ‖U (x, z)‖ ^ 2 ≤ M) {Φ : 𝔼 → F} (hΦ : MemLp Φ 2) {t : ℝ}
    (ht : 0 < t) :
    ‖∫ ξ, ⟪Φ ξ, halfSpaceSliceFourier U t ξ⟫_ℂ‖ ≤
      Real.sqrt (∫ ξ, ‖Φ ξ‖ ^ 2) * Real.sqrt M :=
  (norm_integral_inner_le hΦ (memLp_halfSpaceSliceFourier t)).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
      ((integral_norm_sq_fourier_halfSpaceSlice (hL2 t ht)).trans_le (hM t ht)))
      (Real.sqrt_nonneg _))

theorem cosh_le_cosh_of_le {ρ R r δ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ R) (hr : 0 ≤ r)
    (hrδ : r ≤ δ) : Real.cosh (2 * Real.pi * ρ * r) ≤ Real.cosh (2 * Real.pi * R * δ) := by
  have hπ := Real.pi_pos
  have hR : 0 ≤ R := hρ0.trans hρ
  have hδ : 0 ≤ δ := hr.trans hrδ
  rw [Real.cosh_le_cosh, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  gcongr

theorem abs_two_cosh_le {ρ R r δ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ R) (hr : 0 ≤ r) (hrδ : r ≤ δ) :
    |2 * Real.cosh (2 * Real.pi * ρ * r)| ≤ 2 * Real.cosh (2 * Real.pi * R * δ) := by
  rw [abs_of_pos (by positivity)]
  exact mul_le_mul_of_nonneg_left (cosh_le_cosh_of_le hρ0 hρ hr hrδ) zero_le_two

omit [CompleteSpace F] in
/-- **The comparison solution `2cosh(2π|ξ|δ)` in integrated form**: for `G ∈ L²` supported in a
ball and `w ∈ L²`, `∫ ⟪2cosh(2π|ξ|δ)G, w⟫ − 2∫ ⟪G, w⟫ = ∫₀^δ (δ − r) ∫ ⟪2cosh(2π|ξ|r) G', w⟫ dr`,
`G' = (2π)²|ξ|²G`, by Fubini. -/
theorem integral_cosh_smul_inner_sub {G G' : 𝔼 → F} (hG : MemLp G 2) {R : ℝ}
    (hR : ∀ ξ, R < ‖ξ‖ → G ξ = 0) (hG' : ∀ ξ, G' ξ = ((2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 : ℝ) • G ξ)
    {w : 𝔼 → F} (hw : MemLp w 2) {δ : ℝ} (hδ : 0 ≤ δ) :
    IntervalIntegrable (fun r : ℝ => ((δ - r : ℝ) : ℂ) *
      ∫ ξ, ⟪(2 * Real.cosh (2 * Real.pi * ‖ξ‖ * r)) • G' ξ, w ξ⟫_ℂ) volume 0 δ ∧
    (∫ ξ, ⟪(2 * Real.cosh (2 * Real.pi * ‖ξ‖ * δ)) • G ξ, w ξ⟫_ℂ) - 2 * ∫ ξ, ⟪G ξ, w ξ⟫_ℂ =
      ∫ r in (0 : ℝ)..δ, ((δ - r : ℝ) : ℂ) *
        ∫ ξ, ⟪(2 * Real.cosh (2 * Real.pi * ‖ξ‖ * r)) • G' ξ, w ξ⟫_ℂ := by
  set p : 𝔼 → ℂ := fun ξ => ⟪G ξ, w ξ⟫_ℂ
  have hp : Integrable p := integrable_inner_of_memLp hG hw
  set k : ℝ → 𝔼 → ℝ := fun r ξ =>
    (δ - r) * (2 * Real.cosh (2 * Real.pi * ‖ξ‖ * r) * (2 * Real.pi * ‖ξ‖) ^ 2)
  have hk : Continuous fun z : ℝ × 𝔼 => k z.1 z.2 := by
    simp only [k]
    fun_prop
  have hint : ∀ r : ℝ, ((δ - r : ℝ) : ℂ) *
      ∫ ξ, ⟪(2 * Real.cosh (2 * Real.pi * ‖ξ‖ * r)) • G' ξ, w ξ⟫_ℂ = ∫ ξ, (k r ξ : ℂ) * p ξ :=
    fun r => by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
      simp only [k, p, hG', smul_smul, inner_smul_left_eq_smul, Complex.real_smul]
      push_cast
      ring
  have hmeas : (volume.restrict (Ioc (0 : ℝ) δ)).prod (volume : Measure 𝔼) =
      ((volume : Measure ℝ).prod (volume : Measure 𝔼)).restrict (Ioc 0 δ ×ˢ univ) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  have hprod : Integrable (fun z : ℝ × 𝔼 => (k z.1 z.2 : ℂ) * p z.2)
      ((volume.restrict (Ioc (0 : ℝ) δ)).prod volume) := by
    set K0 := δ * (2 * Real.cosh (2 * Real.pi * R * δ) * (2 * Real.pi * R) ^ 2)
    refine ((hp.norm.const_mul K0).comp_snd (volume.restrict (Ioc (0 : ℝ) δ))).mono'
      ((Complex.continuous_ofReal.comp hk).aestronglyMeasurable.mul
        hp.aestronglyMeasurable.comp_snd)
      ?_
    rw [hmeas]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ)] with z hz
    obtain ⟨⟨h0, hδ'⟩, -⟩ := hz
    rw [norm_mul, Complex.norm_real]
    by_cases hξ : G z.2 = 0
    · simp [p, hξ]
    have hξR : ‖z.2‖ ≤ R := not_lt.1 fun h => hξ (hR _ h)
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    simp only [k, K0, Real.norm_eq_abs]
    rw [abs_of_nonneg (by have := Real.cosh_pos (2 * Real.pi * ‖z.2‖ * z.1); positivity)]
    have hπ := Real.pi_pos
    have hc : Real.cosh (2 * Real.pi * ‖z.2‖ * z.1) ≤ Real.cosh (2 * Real.pi * R * δ) :=
      cosh_le_cosh_of_le (norm_nonneg _) hξR h0.le hδ'
    have hsq : (2 * Real.pi * ‖z.2‖) ^ 2 ≤ (2 * Real.pi * R) ^ 2 := by gcongr
    have h1 : δ - z.1 ≤ δ := by linarith
    have h2 : 0 ≤ δ - z.1 := by linarith
    gcongr
  constructor
  · simp only [hint]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hδ).2 hprod.integral_prod_left
  rw [intervalIntegral.integral_congr fun r _ => hint r, intervalIntegral.integral_of_le hδ,
    integral_integral_swap hprod]
  have hl : ∀ ξ, (∫ r in Ioc (0 : ℝ) δ, (k r ξ : ℂ) * p ξ) =
      ((2 * Real.cosh (2 * Real.pi * ‖ξ‖ * δ) - 2 : ℝ) : ℂ) * p ξ := fun ξ => by
    rw [integral_mul_const, integral_complex_ofReal, ← intervalIntegral.integral_of_le hδ]
    exact congrArg (fun c : ℝ => (c : ℂ) * p ξ) (integral_sub_mul_cosh _ δ)
  simp only [hl]
  rw [← integral_const_mul, ← integral_sub _ (hp.const_mul _)]
  · refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
    simp only [p, inner_smul_left_eq_smul, Complex.real_smul]
    push_cast
    ring
  · exact integrable_inner_of_memLp ((memLp_smul_and_sqrt_le hG (by fun_prop) (by positivity)
      fun ξ hξ => abs_two_cosh_le (norm_nonneg _) (not_lt.1 fun h => hξ (hR _ h)) hδ le_rfl).1) hw

/-- **The defect of the cosh law** `E_G(δ) = ∫ ⟪G, v_{s+δ} + v_{s−δ} − 2cosh(2π|ξ|δ) v_s⟫`,
written through the three pairings. -/
def halfSpaceCoshDefect (U : EuclideanSpace ℝ (Fin n) × ℝ → F) (s : ℝ)
    (G : EuclideanSpace ℝ (Fin n) → F) (δ : ℝ) : ℂ :=
  (∫ ξ, ⟪G ξ, halfSpaceSliceFourier U (s + δ) ξ⟫_ℂ) +
    (∫ ξ, ⟪G ξ, halfSpaceSliceFourier U (s - δ) ξ⟫_ℂ) -
    ∫ ξ, ⟪(2 * Real.cosh (2 * Real.pi * ‖ξ‖ * δ)) • G ξ, halfSpaceSliceFourier U s ξ⟫_ℂ

/-- **The defect solves its own integrated equation**: `E_G(δ) = ∫₀^δ (δ − r) E_{ΛG}(r) dr`. -/
theorem halfSpaceCoshDefect_eq_integral (hU : ContDiffOn ℝ 2 U {q | 0 < q.2})
    (hΔ : ∀ q : 𝔼 × ℝ, 0 < q.2 → halfSpaceLaplacian U q = 0)
    (hL2 : ∀ z, 0 < z → MemLp (fun x => U (x, z)) 2)
    {M : ℝ} (hM : ∀ z, 0 < z → ∫ x, ‖U (x, z)‖ ^ 2 ≤ M) {R : ℝ} (G : 𝓢(𝔼, F))
    (hR : ∀ ξ, R < ‖ξ‖ → G ξ = 0) {s δ : ℝ} (hδ : 0 ≤ δ) (hδs : δ < s) :
    halfSpaceCoshDefect U s G δ =
      ∫ r in (0 : ℝ)..δ, ((δ - r : ℝ) : ℂ) * halfSpaceCoshDefect U s (fourierNegLaplacian G) r := by
  have hU1 : ContDiffOn ℝ 1 U {q | 0 < q.2} := hU.of_le (by norm_num)
  obtain ⟨hii, hII⟩ := integral_cosh_smul_inner_sub (G.memLp 2) hR
    (fourierNegLaplacian_apply G) (memLp_halfSpaceSliceFourier (U := U) s) hδ
  have hI := integral_inner_fourier_second_difference hU hΔ hL2 hM G hδ hδs
  have hc := continuousOn_integral_inner_fourier hU1 hL2 hM (fourierNegLaplacian G)
  have hpos : ∀ r ∈ uIcc (0 : ℝ) δ, 0 < s + r ∧ 0 < s - r := fun r hr => by
    rw [uIcc_of_le hδ] at hr
    exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hi1 : IntervalIntegrable (fun r : ℝ => ((δ - r : ℝ) : ℂ) *
      ((∫ ξ, ⟪fourierNegLaplacian G ξ, halfSpaceSliceFourier U (s + r) ξ⟫_ℂ) +
        ∫ ξ, ⟪fourierNegLaplacian G ξ, halfSpaceSliceFourier U (s - r) ξ⟫_ℂ)) volume 0 δ := by
    refine ContinuousOn.intervalIntegrable ((Complex.continuous_ofReal.comp_continuousOn
      (continuousOn_const.sub continuousOn_id)).mul (ContinuousOn.add ?_ ?_))
    · exact hc.comp (continuousOn_const.add continuousOn_id) fun r hr => (hpos r hr).1
    · exact hc.comp (continuousOn_const.sub continuousOn_id) fun r hr => (hpos r hr).2
  rw [halfSpaceCoshDefect, show ∀ a b c d : ℂ, a + b - d = (a + b - 2 * c) - (d - 2 * c) by
    intros; ring, hI, hII, ← intervalIntegral.integral_sub hi1 hii]
  refine intervalIntegral.integral_congr fun r _ => ?_
  simp only [halfSpaceCoshDefect]
  ring

theorem norm_halfSpaceCoshDefect_le (hL2 : ∀ z, 0 < z → MemLp (fun x => U (x, z)) 2)
    {M : ℝ} (hM : ∀ z, 0 < z → ∫ x, ‖U (x, z)‖ ^ 2 ≤ M) {R : ℝ} {G : 𝔼 → F}
    (hG : MemLp G 2) (hR : ∀ ξ, R < ‖ξ‖ → G ξ = 0) {s δ : ℝ} (hδ : 0 ≤ δ) (hδs : δ < s) :
    ‖halfSpaceCoshDefect U s G δ‖ ≤
      (2 + 2 * Real.cosh (2 * Real.pi * R * s)) * Real.sqrt M * Real.sqrt (∫ ξ, ‖G ξ‖ ^ 2) := by
  obtain ⟨hm, hle⟩ := memLp_smul_and_sqrt_le hG
    (c := fun ξ => 2 * Real.cosh (2 * Real.pi * ‖ξ‖ * δ)) (by fun_prop)
    (C := 2 * Real.cosh (2 * Real.pi * R * s)) (by positivity)
    fun ξ hξ => abs_two_cosh_le (norm_nonneg _) (not_lt.1 fun h => hξ (hR _ h)) hδ hδs.le
  have h1 := norm_integral_inner_fourier_le hL2 hM hG (t := s + δ) (by linarith)
  have h2 := norm_integral_inner_fourier_le hL2 hM hG (t := s - δ) (by linarith)
  have h3 := (norm_integral_inner_fourier_le hL2 hM hm (t := s) (by linarith)).trans
    (mul_le_mul_of_nonneg_right hle (Real.sqrt_nonneg M))
  calc ‖halfSpaceCoshDefect U s G δ‖
      ≤ ‖∫ ξ, ⟪G ξ, halfSpaceSliceFourier U (s + δ) ξ⟫_ℂ‖ +
          ‖∫ ξ, ⟪G ξ, halfSpaceSliceFourier U (s - δ) ξ⟫_ℂ‖ +
          ‖∫ ξ, ⟪(2 * Real.cosh (2 * Real.pi * ‖ξ‖ * δ)) • G ξ, halfSpaceSliceFourier U s ξ⟫_ℂ‖ :=
        (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    _ ≤ Real.sqrt (∫ ξ, ‖G ξ‖ ^ 2) * Real.sqrt M + Real.sqrt (∫ ξ, ‖G ξ‖ ^ 2) * Real.sqrt M +
          2 * Real.cosh (2 * Real.pi * R * s) * Real.sqrt (∫ ξ, ‖G ξ‖ ^ 2) * Real.sqrt M := by
        gcongr
    _ = _ := by ring

/-- **The cosh law on the Fourier side**: `E_G(δ) = 0` for Schwartz `G` supported in a ball, by
iterating `E_G(δ) = ∫₀^δ (δ − r) E_{ΛG}(r) dr` from the bound `|E_G(δ)| ≤ K‖G‖₂`:
`|E_G(δ)| ≤ K‖G‖₂ (s(2πR)²δ)ᵏ/k!` for every `k`. -/
theorem halfSpaceCoshDefect_eq_zero (hU : ContDiffOn ℝ 2 U {q | 0 < q.2})
    (hΔ : ∀ q : 𝔼 × ℝ, 0 < q.2 → halfSpaceLaplacian U q = 0)
    (hL2 : ∀ z, 0 < z → MemLp (fun x => U (x, z)) 2)
    {M : ℝ} (hM : ∀ z, 0 < z → ∫ x, ‖U (x, z)‖ ^ 2 ≤ M) {R : ℝ} (G : 𝓢(𝔼, F))
    (hR : ∀ ξ, R < ‖ξ‖ → G ξ = 0) {s δ : ℝ} (hδ : 0 ≤ δ) (hδs : δ < s) :
    halfSpaceCoshDefect U s G δ = 0 := by
  set K := (2 + 2 * Real.cosh (2 * Real.pi * R * s)) * Real.sqrt M
  set C := s * (2 * Real.pi * R) ^ 2
  have hs : 0 < s := by linarith
  have hK : 0 ≤ K := by positivity
  have hC : 0 ≤ C := by positivity
  have hΛR : ∀ G : 𝓢(𝔼, F), (∀ ξ, R < ‖ξ‖ → G ξ = 0) → ∀ ξ, R < ‖ξ‖ →
      fourierNegLaplacian G ξ = 0 :=
    fun G hG ξ hξ => by rw [fourierNegLaplacian_apply, hG ξ hξ, smul_zero]
  have hΛN : ∀ G : 𝓢(𝔼, F), (∀ ξ, R < ‖ξ‖ → G ξ = 0) →
      Real.sqrt (∫ ξ, ‖fourierNegLaplacian G ξ‖ ^ 2) ≤
        (2 * Real.pi * R) ^ 2 * Real.sqrt (∫ ξ, ‖G ξ‖ ^ 2) := by
    intro G hG
    have h := (memLp_smul_and_sqrt_le (G.memLp 2) (c := fun ξ => (2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2)
      (by fun_prop) (C := (2 * Real.pi * R) ^ 2) (by positivity) fun ξ hξ => by
        have hξR : ‖ξ‖ ≤ R := not_lt.1 fun h => hξ (hG _ h)
        rw [abs_of_nonneg (by positivity), ← mul_pow]
        gcongr).2
    simpa only [fourierNegLaplacian_apply] using h
  have key : ∀ k : ℕ, ∀ G : 𝓢(𝔼, F), (∀ ξ, R < ‖ξ‖ → G ξ = 0) → ∀ δ, 0 ≤ δ → δ < s →
      ‖halfSpaceCoshDefect U s G δ‖ ≤
        K * Real.sqrt (∫ ξ, ‖G ξ‖ ^ 2) * (C * δ) ^ k / k.factorial := by
    intro k
    induction k with
    | zero =>
      intro G hG δ hδ hδs
      simpa using norm_halfSpaceCoshDefect_le hL2 hM (G.memLp 2) hG hδ hδs
    | succ k ih =>
      intro G hG δ hδ hδs
      rw [halfSpaceCoshDefect_eq_integral hU hΔ hL2 hM G hG hδ hδs]
      set N := Real.sqrt (∫ ξ, ‖G ξ‖ ^ 2)
      have hb : ∀ r ∈ Ioc (0 : ℝ) δ,
          ‖((δ - r : ℝ) : ℂ) * halfSpaceCoshDefect U s (fourierNegLaplacian G) r‖ ≤
            K * N * C ^ (k + 1) / k.factorial * r ^ k := by
        intro r hr
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [hr.2])]
        have h1 := ih (fourierNegLaplacian G) (hΛR G hG) r hr.1.le (by linarith [hr.2])
        have h2 := hΛN G hG
        calc (δ - r) * ‖halfSpaceCoshDefect U s (fourierNegLaplacian G) r‖
            ≤ s * (K * Real.sqrt (∫ ξ, ‖fourierNegLaplacian G ξ‖ ^ 2) * (C * r) ^ k /
                k.factorial) := mul_le_mul (by linarith [hr.1]) h1 (norm_nonneg _) hs.le
          _ ≤ s * (K * ((2 * Real.pi * R) ^ 2 * N) * (C * r) ^ k / k.factorial) := by
              gcongr
              exact pow_nonneg (mul_nonneg hC hr.1.le) k
          _ = K * N * C ^ (k + 1) / k.factorial * r ^ k := by
              simp only [C]
              ring
      refine (intervalIntegral.norm_integral_le_of_norm_le hδ (ae_of_all _ hb)
        ((continuous_const.mul (continuous_pow k)).intervalIntegrable _ _)).trans (le_of_eq ?_)
      rw [intervalIntegral.integral_const_mul, integral_pow]
      push_cast [Nat.factorial_succ]
      field_simp
      ring
  have hlim : Tendsto (fun k : ℕ => K * Real.sqrt (∫ ξ, ‖G ξ‖ ^ 2) *
      ((C * δ) ^ k / k.factorial)) atTop (𝓝 0) := by
    simpa using (FloorSemiring.tendsto_pow_div_factorial_atTop (C * δ)).const_mul
      (K * Real.sqrt (∫ ξ, ‖G ξ‖ ^ 2))
  have h0 : ‖halfSpaceCoshDefect U s G δ‖ ≤ 0 := ge_of_tendsto' hlim fun k => by
    rw [← mul_div_assoc]
    exact key k G hR δ hδ hδs
  exact norm_le_zero_iff.1 h0

/-- **The cosh law**: `v_{s+δ} + v_{s−δ} = 2cosh(2π|ξ|δ) v_s` almost everywhere, `0 ≤ δ < s`. -/
theorem ae_halfSpaceSliceFourier_cosh (hU : ContDiffOn ℝ 2 U {q | 0 < q.2})
    (hΔ : ∀ q : 𝔼 × ℝ, 0 < q.2 → halfSpaceLaplacian U q = 0)
    (hL2 : ∀ z, 0 < z → MemLp (fun x => U (x, z)) 2)
    {M : ℝ} (hM : ∀ z, 0 < z → ∫ x, ‖U (x, z)‖ ^ 2 ≤ M) {s δ : ℝ} (hδ : 0 ≤ δ) (hδs : δ < s) :
    ∀ᵐ ξ, halfSpaceSliceFourier U (s + δ) ξ + halfSpaceSliceFourier U (s - δ) ξ =
      (2 * Real.cosh (2 * Real.pi * ‖ξ‖ * δ)) • halfSpaceSliceFourier U s ξ := by
  set v := halfSpaceSliceFourier U
  set c : 𝔼 → ℝ := fun ξ => 2 * Real.cosh (2 * Real.pi * ‖ξ‖ * δ)
  have hc : Continuous c := by fun_prop
  set w : 𝔼 → F := fun ξ => v (s + δ) ξ + v (s - δ) ξ - c ξ • v s ξ
  have hloc : ∀ t, LocallyIntegrable (v t) := fun t =>
    (memLp_halfSpaceSliceFourier t).locallyIntegrable one_le_two
  have hwl : LocallyIntegrable w := by
    have h3 : LocallyIntegrable fun ξ => c ξ • v s ξ :=
      locallyIntegrableOn_univ.1 (((hloc s).locallyIntegrableOn univ).continuousOn_smul
        isOpen_univ.isLocallyClosed hc.continuousOn)
    exact ((hloc _).add (hloc _)).sub h3
  have h := ae_eq_zero_of_integral_contDiff_smul_eq_zero hwl fun φ hφ hφc => ?_
  · filter_upwards [h] with ξ hξ
    exact sub_eq_zero.1 hξ
  obtain ⟨R, hR⟩ := hφc.isCompact.isBounded.subset_closedBall 0
  have hφR : ∀ ξ, max R 0 < ‖ξ‖ → φ ξ = 0 := fun ξ hξ =>
    image_eq_zero_of_notMem_tsupport fun h => by
      have := hR h
      rw [Metric.mem_closedBall, dist_zero_right] at this
      linarith [le_max_left R 0]
  refine ext_inner_left ℂ fun e => ?_
  have hi : Integrable fun ξ => φ ξ • w ξ :=
    integrable_smul_of_tsupport_subset hφ.continuous hφc (subset_univ _) (hwl.locallyIntegrableOn _)
  rw [inner_zero_right, ← integral_inner hi]
  set G : 𝓢(𝔼, F) := (hφc.smul_right (f' := fun _ => e)).toSchwartzMap (hφ.smul contDiff_const)
  have hG : ∀ ξ, G ξ = φ ξ • e := fun ξ => rfl
  have hGR : ∀ ξ, max R 0 < ‖ξ‖ → G ξ = 0 := fun ξ hξ => by rw [hG, hφR ξ hξ, zero_smul]
  have hE := halfSpaceCoshDefect_eq_zero hU hΔ hL2 hM G hGR hδ hδs
  have i1 := integrable_inner_of_memLp (G.memLp 2) (memLp_halfSpaceSliceFourier (U := U) (s + δ))
  have i2 := integrable_inner_of_memLp (G.memLp 2) (memLp_halfSpaceSliceFourier (U := U) (s - δ))
  have i3 := integrable_inner_of_memLp (memLp_smul_and_sqrt_le (G.memLp 2) hc
    (C := 2 * Real.cosh (2 * Real.pi * max R 0 * δ)) (by positivity) fun ξ hξ =>
      abs_two_cosh_le (norm_nonneg _) (not_lt.1 fun h => hξ (hGR _ h)) hδ le_rfl).1
    (memLp_halfSpaceSliceFourier (U := U) s)
  rw [halfSpaceCoshDefect, ← integral_add i1 i2, ← integral_sub ?_ ?_] at hE
  rotate_left
  · exact i1.add i2
  · exact i3
  rw [← hE]
  refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
  simp only [w, hG, smul_sub, smul_add, inner_add_right, inner_sub_right,
    inner_smul_left_eq_smul, inner_smul_right_eq_smul, Complex.real_smul, smul_smul, c, v]
  push_cast
  ring

/-! ## The growing part vanishes -/

/-- **Exponential growth against a bound**: if `∫ e^{a|ξ|k} g ≤ B` for every `k ∈ ℕ`, `a > 0`,
`g ≥ 0`, then `g = 0` almost everywhere off the origin. -/
theorem ae_eq_zero_of_integral_exp_mul_le {g : 𝔼 → ℝ} (hg0 : ∀ ξ, 0 ≤ g ξ) {a B : ℝ}
    (ha : 0 < a) (hgi : ∀ k : ℕ, Integrable fun ξ => Real.exp (a * ‖ξ‖ * k) * g ξ)
    (hB : ∀ k : ℕ, ∫ ξ, Real.exp (a * ‖ξ‖ * k) * g ξ ≤ B) : ∀ᵐ ξ, ξ ≠ 0 → g ξ = 0 := by
  have hgm : AEStronglyMeasurable g volume := by
    simpa using (hgi 0).aestronglyMeasurable
  set h : 𝔼 → ℝ := fun ξ => ‖ξ‖ * g ξ
  have hh0 : ∀ ξ, 0 ≤ h ξ := fun ξ => mul_nonneg (norm_nonneg _) (hg0 ξ)
  have hle : ∀ (k : ℕ) ξ, a * k * h ξ ≤ Real.exp (a * ‖ξ‖ * k) * g ξ := fun k ξ => by
    have h1 := Real.add_one_le_exp (a * ‖ξ‖ * k)
    have : a * k * h ξ = (a * ‖ξ‖ * k) * g ξ := by simp only [h]; ring
    rw [this]
    exact mul_le_mul_of_nonneg_right (by linarith) (hg0 ξ)
  have hhi : Integrable h := by
    refine ((hgi 1).const_mul a⁻¹).mono' (continuous_norm.aestronglyMeasurable.mul hgm)
      (ae_of_all _ fun ξ => ?_)
    rw [Real.norm_of_nonneg (hh0 ξ), ← div_eq_inv_mul, le_div_iff₀ ha]
    have := hle 1 ξ
    simp only [Nat.cast_one, mul_one] at this ⊢
    linarith
  have hk : ∀ k : ℕ, ∫ ξ, h ξ ≤ B / (a * (k + 1)) := fun k => by
    rw [le_div_iff₀ (by positivity), mul_comm, ← integral_const_mul]
    refine (integral_mono (hhi.const_mul _) (hgi (k + 1)) fun ξ => ?_).trans (hB (k + 1))
    have := hle (k + 1) ξ
    push_cast at this ⊢
    linarith
  have h0 : ∫ ξ, h ξ ≤ 0 := by
    have : Tendsto (fun k : ℕ => a * ((k : ℝ) + 1)) atTop atTop :=
      Tendsto.const_mul_atTop ha (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    exact ge_of_tendsto' (tendsto_const_nhds.div_atTop this) hk
  have hz : h =ᵐ[volume] 0 := (integral_eq_zero_iff_of_nonneg hh0 hhi).1
    (le_antisymm h0 (integral_nonneg hh0))
  filter_upwards [hz] with ξ hξ hξ0
  have : ‖ξ‖ * g ξ = 0 := hξ
  exact (mul_eq_zero.1 this).resolve_left (norm_ne_zero_iff.2 hξ0)

theorem integral_norm_sq_halfSpaceSliceFourier_le (hL2 : ∀ z, 0 < z → MemLp (fun x => U (x, z)) 2)
    {M : ℝ} (hM : ∀ z, 0 < z → ∫ x, ‖U (x, z)‖ ^ 2 ≤ M) {t : ℝ} (ht : 0 < t) :
    ∫ ξ, ‖halfSpaceSliceFourier U t ξ‖ ^ 2 ≤ M :=
  (integral_norm_sq_fourier_halfSpaceSlice (hL2 t ht)).trans_le (hM t ht)

/-- **The slices decay on every lattice**: `v_{(k+1)τ} = e^{−2π|ξ|τ} v_{kτ}` for `k ≥ 1`, `τ > 0`:
`d_k = v_{(k+1)τ} − e^{−2π|ξ|τ}v_{kτ}` satisfies `d_{k+1} = e^{2π|ξ|τ}d_k` by the cosh law, and
stays bounded in `L²`. -/
theorem ae_halfSpaceSliceFourier_lattice (hn : 0 < n) (hU : ContDiffOn ℝ 2 U {q | 0 < q.2})
    (hΔ : ∀ q : 𝔼 × ℝ, 0 < q.2 → halfSpaceLaplacian U q = 0)
    (hL2 : ∀ z, 0 < z → MemLp (fun x => U (x, z)) 2)
    {M : ℝ} (hM : ∀ z, 0 < z → ∫ x, ‖U (x, z)‖ ^ 2 ≤ M) {τ : ℝ} (hτ : 0 < τ) (k : ℕ) :
    ∀ᵐ ξ, halfSpaceSliceFourier U ((k + 2) * τ) ξ =
      Real.exp (-(2 * Real.pi * ‖ξ‖ * τ)) • halfSpaceSliceFourier U ((k + 1) * τ) ξ := by
  set μ : 𝔼 → ℝ := fun ξ => Real.exp (2 * Real.pi * ‖ξ‖ * τ)
  set d : ℕ → 𝔼 → F := fun k ξ =>
    halfSpaceSliceFourier U ((k + 2) * τ) ξ -
      Real.exp (-(2 * Real.pi * ‖ξ‖ * τ)) • halfSpaceSliceFourier U ((k + 1) * τ) ξ
  have hne : ∀ᵐ ξ : 𝔼, ξ ≠ 0 := by
    have : Nontrivial 𝔼 :=
      ⟨⟨0, EuclideanSpace.single ⟨0, hn⟩ 1, fun h => by
        simpa using congrArg (fun x : 𝔼 => x ⟨0, hn⟩) h⟩⟩
    rw [ae_iff]
    simp only [ne_eq, not_not, Set.ofPred_eq_eq_singleton]
    exact measure_singleton _
  -- the recursion
  have hrec : ∀ k : ℕ, ∀ᵐ ξ, d (k + 1) ξ = μ ξ • d k ξ := fun k => by
    have h := ae_halfSpaceSliceFourier_cosh hU hΔ hL2 hM (s := (k + 2) * τ) (δ := τ) hτ.le
      (by nlinarith)
    filter_upwards [h] with ξ hξ
    have e1 : (((k + 1 : ℕ) : ℝ) + 2) * τ = (k + 2) * τ + τ := by push_cast; ring
    have e2 : (((k + 1 : ℕ) : ℝ) + 1) * τ = (k + 2) * τ := by push_cast; ring
    have e3 : ((k : ℝ) + 1) * τ = (k + 2) * τ - τ := by ring
    simp only [d, μ]
    rw [e1, e2, e3, eq_sub_of_add_eq hξ, Real.cosh_eq, smul_sub, smul_smul, ← Real.exp_add,
      add_neg_cancel, Real.exp_zero, one_smul]
    module
  have hiter : ∀ j : ℕ, ∀ᵐ ξ, d j ξ = μ ξ ^ j • d 0 ξ := fun j => by
    induction j with
    | zero => exact ae_of_all _ fun ξ => by rw [pow_zero, one_smul]
    | succ j ih =>
      filter_upwards [hrec j, ih] with ξ h1 h2
      rw [h1, h2, smul_smul, pow_succ']
  -- the bound
  have hx0 : ∀ ξ : 𝔼, 0 ≤ 2 * Real.pi * ‖ξ‖ * τ := fun ξ => by
    have := Real.pi_pos; positivity
  have hdm : ∀ j : ℕ, MemLp (d j) 2 ∧ ∫ ξ, ‖d j ξ‖ ^ 2 ≤ 4 * M := fun j => by
    obtain ⟨hm, -⟩ := memLp_smul_and_sqrt_le (memLp_halfSpaceSliceFourier (U := U) ((j + 1) * τ))
      (c := fun ξ => Real.exp (-(2 * Real.pi * ‖ξ‖ * τ))) (by fun_prop) zero_le_one fun ξ _ => by
        rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff, neg_nonpos]
        exact hx0 ξ
    have hd : MemLp (d j) 2 := (memLp_halfSpaceSliceFourier _).sub hm
    refine ⟨hd, ?_⟩
    have i1 := (memLp_halfSpaceSliceFourier (U := U) ((j + 2) * τ)).integrable_norm_pow
      two_ne_zero
    have i2 := (memLp_halfSpaceSliceFourier (U := U) ((j + 1) * τ)).integrable_norm_pow
      two_ne_zero
    calc ∫ ξ, ‖d j ξ‖ ^ 2
        ≤ ∫ ξ, (2 * ‖halfSpaceSliceFourier U ((j + 2) * τ) ξ‖ ^ 2 +
            2 * ‖halfSpaceSliceFourier U ((j + 1) * τ) ξ‖ ^ 2) := by
          refine integral_mono (hd.integrable_norm_pow two_ne_zero)
            ((i1.const_mul 2).add (i2.const_mul 2)) fun ξ => ?_
          have h1 : ‖d j ξ‖ ≤ ‖halfSpaceSliceFourier U ((j + 2) * τ) ξ‖ +
              ‖halfSpaceSliceFourier U ((j + 1) * τ) ξ‖ := by
            refine (norm_sub_le _ _).trans (add_le_add_right ?_ _)
            rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
            refine mul_le_of_le_one_left (norm_nonneg _) ?_
            rw [Real.exp_le_one_iff, neg_nonpos]
            exact hx0 ξ
          have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
          nlinarith [sq_nonneg (‖halfSpaceSliceFourier U ((j + 2) * τ) ξ‖ -
            ‖halfSpaceSliceFourier U ((j + 1) * τ) ξ‖)]
      _ = 2 * (∫ ξ, ‖halfSpaceSliceFourier U ((j + 2) * τ) ξ‖ ^ 2) +
            2 * ∫ ξ, ‖halfSpaceSliceFourier U ((j + 1) * τ) ξ‖ ^ 2 := by
          rw [integral_add (i1.const_mul 2) (i2.const_mul 2), integral_const_mul,
            integral_const_mul]
      _ ≤ 2 * M + 2 * M := by
          gcongr
          · exact integral_norm_sq_halfSpaceSliceFourier_le hL2 hM (by positivity)
          · exact integral_norm_sq_halfSpaceSliceFourier_le hL2 hM (by positivity)
      _ = 4 * M := by ring
  -- the growth
  have hexp : ∀ j : ℕ, ∀ᵐ ξ, Real.exp (4 * Real.pi * τ * ‖ξ‖ * j) * ‖d 0 ξ‖ ^ 2 =
      ‖d j ξ‖ ^ 2 := fun j => by
    filter_upwards [hiter j] with ξ hξ
    rw [hξ, norm_smul, mul_pow, Real.norm_of_nonneg (by positivity), ← pow_mul,
      ← Real.exp_nat_mul]
    congr 2
    push_cast
    ring
  have h0 := ae_eq_zero_of_integral_exp_mul_le (g := fun ξ => ‖d 0 ξ‖ ^ 2)
    (fun ξ => sq_nonneg _) (a := 4 * Real.pi * τ) (B := 4 * M) (by positivity)
    (fun j => ((hdm j).1.integrable_norm_pow two_ne_zero).congr
      ((hexp j).mono fun ξ h => h.symm))
    (fun j => (integral_congr_ae (hexp j)).trans_le (hdm j).2)
  filter_upwards [hiter k, h0, hne] with ξ h1 h2 h3
  have hd0 : d 0 ξ = 0 := by simpa using h2 h3
  have : d k ξ = 0 := by rw [h1, hd0, smul_zero]
  exact sub_eq_zero.1 this

/-! ## The representation -/

/-- **The `L²` Poisson representation of harmonic functions on the upper half space**: a harmonic
`U` of class `C²` on `ℝⁿ × (0, ∞)`, `n ≥ 1`, whose slices `U(·, z)` are square integrable with
`∫ |U(x, z)|² dx ≤ M`, is the extension `U = 𝓕⁻(e^{−2π|ξ|z} G)` (`halfSpaceExt`) of a
square-integrable `G` with `∫ |G|² ≤ M`. -/
theorem exists_eq_halfSpaceExt_of_harmonic (hn : 0 < n) (hU : ContDiffOn ℝ 2 U {q | 0 < q.2})
    (hΔ : ∀ q : 𝔼 × ℝ, 0 < q.2 → halfSpaceLaplacian U q = 0)
    (hL2 : ∀ z, 0 < z → MemLp (fun x => U (x, z)) 2)
    {M : ℝ} (hM : ∀ z, 0 < z → ∫ x, ‖U (x, z)‖ ^ 2 ≤ M) :
    ∃ G : 𝔼 → F, MemLp G 2 ∧ (∫ ξ, ‖G ξ‖ ^ 2 ≤ M) ∧
      ∀ q : 𝔼 × ℝ, 0 < q.2 → U q = halfSpaceExt G q := by
  -- `e^{2π|ξ|t} v_t` is the same at all the points of a lattice
  have hQ : ∀ τ : ℝ, 0 < τ → ∀ k : ℕ, ∀ᵐ ξ, Real.exp (2 * Real.pi * ‖ξ‖ * ((k + 1) * τ)) •
      halfSpaceSliceFourier U ((k + 1) * τ) ξ =
        Real.exp (2 * Real.pi * ‖ξ‖ * τ) • halfSpaceSliceFourier U τ ξ := by
    intro τ hτ k
    induction k with
    | zero => exact ae_of_all _ fun ξ => by simp
    | succ k ih =>
      filter_upwards [ih, ae_halfSpaceSliceFourier_lattice hn hU hΔ hL2 hM hτ k] with ξ h1 h2
      have e : (((k + 1 : ℕ) : ℝ) + 1) * τ = (k + 2) * τ := by push_cast; ring
      rw [e, h2, smul_smul, ← Real.exp_add, ← h1]
      congr 2
      ring
  set G : 𝔼 → F := fun ξ => Real.exp (2 * Real.pi * ‖ξ‖) • halfSpaceSliceFourier U 1 ξ
  have hvG : ∀ a b : ℕ, halfSpaceSliceFourier U (((a : ℝ) + 1) / ((b : ℝ) + 1)) =ᵐ[volume]
      fun ξ => Real.exp (-(2 * Real.pi * ‖ξ‖ * (((a : ℝ) + 1) / ((b : ℝ) + 1)))) • G ξ := by
    intro a b
    have hτ : (0 : ℝ) < 1 / ((b : ℝ) + 1) := by positivity
    filter_upwards [hQ _ hτ a, hQ _ hτ b] with ξ h1 h2
    have e1 : ((a : ℝ) + 1) / ((b : ℝ) + 1) = (a + 1) * (1 / ((b : ℝ) + 1)) := by ring
    have e2 : ((b : ℝ) + 1) * (1 / ((b : ℝ) + 1)) = 1 := by field_simp
    rw [e2, mul_one] at h2
    rw [e1]
    calc halfSpaceSliceFourier U ((a + 1) * (1 / ((b : ℝ) + 1))) ξ
        = Real.exp (-(2 * Real.pi * ‖ξ‖ * ((a + 1) * (1 / ((b : ℝ) + 1))))) •
            (Real.exp (2 * Real.pi * ‖ξ‖ * ((a + 1) * (1 / ((b : ℝ) + 1)))) •
              halfSpaceSliceFourier U ((a + 1) * (1 / ((b : ℝ) + 1))) ξ) := by
          rw [smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]
      _ = _ := by rw [h1, ← h2]
  -- `G` is square integrable, by Fatou's lemma
  have hGm : AEStronglyMeasurable G volume :=
    (by fun_prop : Continuous fun ξ : 𝔼 => Real.exp (2 * Real.pi * ‖ξ‖)).aestronglyMeasurable.smul
      (memLp_halfSpaceSliceFourier 1).aestronglyMeasurable
  set z : ℕ → ℝ := fun k => (((0 : ℕ) : ℝ) + 1) / ((k : ℝ) + 1)
  have hz : ∀ k, 0 < z k := fun k => by positivity
  have hlin : ∫⁻ ξ, ENNReal.ofReal (‖G ξ‖ ^ 2) ≤ ENNReal.ofReal M := by
    have hk : ∀ k, ∫⁻ ξ, ENNReal.ofReal (Real.exp (-(4 * Real.pi * ‖ξ‖ * z k)) * ‖G ξ‖ ^ 2) ≤
        ENNReal.ofReal M := fun k => by
      have hae : (fun ξ => ‖halfSpaceSliceFourier U (z k) ξ‖ ^ 2) =ᵐ[volume]
          fun ξ => Real.exp (-(4 * Real.pi * ‖ξ‖ * z k)) * ‖G ξ‖ ^ 2 := by
        filter_upwards [hvG 0 k] with ξ hξ
        rw [hξ, norm_smul, mul_pow, Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_nat_mul]
        congr 2
        push_cast
        ring
      rw [← lintegral_congr_ae (hae.mono fun ξ h => congrArg ENNReal.ofReal h),
        ← ofReal_integral_eq_lintegral_ofReal
        ((memLp_halfSpaceSliceFourier _).integrable_norm_pow two_ne_zero)
        (Eventually.of_forall fun ξ => by positivity)]
      exact ENNReal.ofReal_le_ofReal (integral_norm_sq_halfSpaceSliceFourier_le hL2 hM (hz k))
    calc ∫⁻ ξ, ENNReal.ofReal (‖G ξ‖ ^ 2)
        = ∫⁻ ξ, liminf (fun k => ENNReal.ofReal
            (Real.exp (-(4 * Real.pi * ‖ξ‖ * z k)) * ‖G ξ‖ ^ 2)) atTop := by
          refine lintegral_congr fun ξ => (Tendsto.liminf_eq ?_).symm
          refine ENNReal.tendsto_ofReal ?_
          have h0 : Tendsto z atTop (𝓝 0) := by
            refine (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).congr fun k => ?_
            simp only [z, Nat.cast_zero, zero_add]
          have : Tendsto (fun k => Real.exp (-(4 * Real.pi * ‖ξ‖ * z k))) atTop (𝓝 1) := by
            simpa using ((h0.const_mul (4 * Real.pi * ‖ξ‖)).neg).rexp
          simpa using this.mul_const (‖G ξ‖ ^ 2)
      _ ≤ liminf (fun k => ∫⁻ ξ, ENNReal.ofReal
            (Real.exp (-(4 * Real.pi * ‖ξ‖ * z k)) * ‖G ξ‖ ^ 2)) atTop :=
          lintegral_liminf_le' fun k => (((by fun_prop : Continuous fun ξ : 𝔼 =>
            Real.exp (-(4 * Real.pi * ‖ξ‖ * z k))).aemeasurable.mul
              (hGm.norm.aemeasurable.pow_const 2)).ennreal_ofReal)
      _ ≤ ENNReal.ofReal M := liminf_le_of_le (by isBoundedDefault) fun b hb => by
          obtain ⟨k, hk'⟩ := hb.exists
          exact hk'.trans (hk k)
  have hGi : Integrable fun ξ => ‖G ξ‖ ^ 2 :=
    ⟨hGm.norm.pow 2, (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun ξ => by
      positivity)).2 (hlin.trans_lt ENNReal.ofReal_lt_top)⟩
  have hG : MemLp G 2 := (memLp_two_iff_integrable_sq_norm hGm).2 hGi
  have hM0 : 0 ≤ M := (integral_nonneg fun x => by positivity).trans (hM 1 one_pos)
  refine ⟨G, hG, ?_, ?_⟩
  · rw [← ofReal_integral_eq_lintegral_ofReal hGi (Eventually.of_forall fun ξ => by positivity)]
      at hlin
    exact (ENNReal.ofReal_le_ofReal_iff hM0).1 hlin
  -- the slices agree at the lattice points, both being continuous
  have hS : IsOpen {q : 𝔼 × ℝ | 0 < q.2} := isOpen_lt continuous_const continuous_snd
  have hlat : ∀ (a b : ℕ) (x : 𝔼), U (x, ((a : ℝ) + 1) / ((b : ℝ) + 1)) =
      halfSpaceExt G (x, ((a : ℝ) + 1) / ((b : ℝ) + 1)) := by
    intro a b x
    set t := ((a : ℝ) + 1) / ((b : ℝ) + 1)
    have ht : 0 < t := by positivity
    have hsl : (hL2 t ht).toLp _ = (memLp_halfSpaceExt hG ht).toLp _ := by
      rw [toLp_halfSpaceExt hG ht, ← halfSpaceSlice_of_memLp (hL2 t ht)]
      have h𝓕 : 𝓕 (halfSpaceSlice U t) = (memLp_exp_smul hG ht.le).toLp _ := by
        refine Lp.ext ?_
        filter_upwards [hvG a b, (memLp_exp_smul hG ht.le).coeFn_toLp] with ξ h1 h2
        rw [h2]
        exact h1
      rw [← h𝓕, fourierInv_fourier_eq]
    have hae := (MemLp.toLp_eq_toLp_iff _ _).1 hsl
    have hc1 : Continuous fun x => U (x, t) :=
      hU.continuousOn.comp_continuous (continuous_id.prodMk continuous_const) fun _ => ht
    have hc2 : Continuous fun x => halfSpaceExt G (x, t) :=
      (contDiffOn_halfSpaceExt hG.halfSpaceSymbol).continuousOn.comp_continuous
        (continuous_id.prodMk continuous_const) fun _ => ht
    exact congrFun ((Continuous.ae_eq_iff_eq volume hc1 hc2).1 hae) x
  -- and everywhere by continuity
  intro q hq
  set t : ℕ → ℝ := fun k => ((⌊q.2 * (k + 1)⌋₊ : ℝ) + 1) / ((k : ℝ) + 1)
  have ht : Tendsto t atTop (𝓝 q.2) := by
    have hlow : ∀ k, q.2 ≤ t k := fun k => by
      rw [le_div_iff₀ (by positivity)]
      exact (Nat.lt_floor_add_one _).le
    have hup : ∀ k, t k ≤ q.2 + 1 / ((k : ℝ) + 1) := fun k => by
      rw [div_le_iff₀ (by positivity), add_mul, one_div_mul_cancel (by positivity)]
      linarith [Nat.floor_le (by positivity : 0 ≤ q.2 * (k + 1))]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ hlow hup
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat).const_add q.2
  have hq' : Tendsto (fun k => (q.1, t k)) atTop (𝓝 q) := by
    simpa using (tendsto_const_nhds (x := q.1)).prodMk_nhds ht
  have h1 := ((hU.continuousOn.continuousAt (hS.mem_nhds hq)).tendsto).comp hq'
  have h2 := (((contDiffOn_halfSpaceExt hG.halfSpaceSymbol).continuousOn.continuousAt
    (hS.mem_nhds hq)).tendsto).comp hq'
  refine tendsto_nhds_unique h1 (h2.congr fun k => ?_)
  exact (hlat _ k q.1).symm

omit [InnerProductSpace ℂ F] [CompleteSpace F] in
/-- **`L²` limits are unique**: if `V_z → g` and `V_z → g'` in `L²` as `z → 0⁺`, then `g = g'`
almost everywhere. -/
theorem ae_eq_of_tendsto_integral_norm_sub_sq {V : ℝ → 𝔼 → F}
    (hV : ∀ z, 0 < z → MemLp (V z) 2) {g g' : 𝔼 → F} (hg : MemLp g 2) (hg' : MemLp g' 2)
    (h₁ : Tendsto (fun z => ∫ x, ‖V z x - g x‖ ^ 2) (𝓝[>] 0) (𝓝 0))
    (h₂ : Tendsto (fun z => ∫ x, ‖V z x - g' x‖ ^ 2) (𝓝[>] 0) (𝓝 0)) : g =ᵐ[volume] g' := by
  have hint : Integrable fun x => ‖g x - g' x‖ ^ 2 := (hg.sub hg').integrable_norm_pow two_ne_zero
  have hle : ∀ z, 0 < z → ∫ x, ‖g x - g' x‖ ^ 2 ≤
      2 * (∫ x, ‖V z x - g x‖ ^ 2) + 2 * ∫ x, ‖V z x - g' x‖ ^ 2 := fun z hz => by
    have i1 : Integrable fun x => ‖V z x - g x‖ ^ 2 :=
      ((hV z hz).sub hg).integrable_norm_pow two_ne_zero
    have i2 : Integrable fun x => ‖V z x - g' x‖ ^ 2 :=
      ((hV z hz).sub hg').integrable_norm_pow two_ne_zero
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (i1.const_mul 2)
      (i2.const_mul 2)]
    refine integral_mono_of_nonneg (Eventually.of_forall fun x => by positivity)
      ((i1.const_mul 2).add (i2.const_mul 2)) (Eventually.of_forall fun x => ?_)
    have h := norm_sub_le_norm_sub_add_norm_sub (g x) (V z x) (g' x)
    rw [norm_sub_rev (g x) (V z x)] at h
    show ‖g x - g' x‖ ^ 2 ≤ 2 * ‖V z x - g x‖ ^ 2 + 2 * ‖V z x - g' x‖ ^ 2
    nlinarith [norm_nonneg (g x - g' x), sq_nonneg (‖V z x - g x‖ - ‖V z x - g' x‖)]
  have hlim : Tendsto (fun z => 2 * (∫ x, ‖V z x - g x‖ ^ 2) +
      2 * ∫ x, ‖V z x - g' x‖ ^ 2) (𝓝[>] 0) (𝓝 0) := by
    simpa using (h₁.const_mul 2).add (h₂.const_mul 2)
  have h0 : ∫ x, ‖g x - g' x‖ ^ 2 ≤ 0 :=
    ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun z hz => hle z hz)
  have hz := (integral_eq_zero_iff_of_nonneg (fun x => by positivity) hint).1
    (le_antisymm h0 (integral_nonneg fun x => by positivity))
  filter_upwards [hz] with x hx
  have h' : ‖g x - g' x‖ ^ 2 = 0 := hx
  exact sub_eq_zero.1 (norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h'))

/-- **The `L²` Poisson representation with a boundary value**: if moreover `U(·, z) → g` in `L²`
as `z → 0⁺`, then `U = 𝓕⁻(e^{−2π|ξ|z} 𝓕g)` on the upper half space. -/
theorem eq_halfSpaceExt_of_harmonic_of_tendsto (hn : 0 < n)
    (hU : ContDiffOn ℝ 2 U {q | 0 < q.2})
    (hΔ : ∀ q : 𝔼 × ℝ, 0 < q.2 → halfSpaceLaplacian U q = 0)
    (hL2 : ∀ z, 0 < z → MemLp (fun x => U (x, z)) 2)
    {M : ℝ} (hM : ∀ z, 0 < z → ∫ x, ‖U (x, z)‖ ^ 2 ≤ M) {g : 𝔼 → F} (hg : MemLp g 2)
    (hlim : Tendsto (fun z => ∫ x, ‖U (x, z) - g x‖ ^ 2) (𝓝[>] 0) (𝓝 0)) :
    ∀ q : 𝔼 × ℝ, 0 < q.2 →
      U q = halfSpaceExt ((𝓕 (hg.toLp g) : Lp F 2 (volume : Measure 𝔼)) : 𝔼 → F) q := by
  obtain ⟨G, hG, -, hUG⟩ := exists_eq_halfSpaceExt_of_harmonic hn hU hΔ hL2 hM
  have h₂ : Tendsto (fun z => ∫ x, ‖U (x, z) -
      ((𝓕⁻ (hG.toLp G) : Lp F 2 volume) : 𝔼 → F) x‖ ^ 2) (𝓝[>] 0) (𝓝 0) := by
    refine (tendsto_halfSpaceExt hG).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only
    rw [hUG (x, z) hz]
  have hae := ae_eq_of_tendsto_integral_norm_sub_sq (V := fun z x => U (x, z)) hL2 hg
    (Lp.memLp _) hlim h₂
  have hgG : hg.toLp g = 𝓕⁻ (hG.toLp G) := by
    refine Lp.ext ?_
    filter_upwards [hg.coeFn_toLp, hae] with x h1 h2
    rw [h1, h2]
  have h𝓕 : ((𝓕 (hg.toLp g) : Lp F 2 (volume : Measure 𝔼)) : 𝔼 → F) =ᵐ[volume] G := by
    rw [hgG, fourier_fourierInv_eq]
    exact hG.coeFn_toLp
  intro q hq
  rw [hUG q hq, halfSpaceExt_congr_ae h𝓕]

/-! ## The extension is harmonic -/

section Extension

variable {G : EuclideanSpace ℝ (Fin n) → F}

/-- The symbol `2πi⟨ξ, v⟩ − 2π|ξ|t` of the derivative of the extension in the direction `(v, t)`,
damped by `e^{−2π|ξ|s}`. -/
def halfSpaceExtSymbol (s : ℝ) (y : EuclideanSpace ℝ (Fin n) × ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) : ℂ :=
  (2 * Real.pi * Complex.I * (inner ℝ ξ y.1 : ℂ) - (2 * Real.pi * ‖ξ‖ * y.2 : ℝ)) *
    (Real.exp (-(2 * Real.pi * ‖ξ‖ * s)) : ℂ)

/-- **The damped symbol is bounded** for `s > 0`. -/
theorem norm_halfSpaceExtSymbol_le {s : ℝ} (hs : 0 < s) (y : 𝔼 × ℝ) (ξ : 𝔼) :
    ‖halfSpaceExtSymbol s y ξ‖ ≤ 2 * Real.pi * (‖y.1‖ + |y.2|) * (1 + 1 / (2 * Real.pi * s)) := by
  have hπ := Real.pi_pos
  have h1 : ‖(2 * Real.pi * Complex.I * (inner ℝ ξ y.1 : ℂ) - (2 * Real.pi * ‖ξ‖ * y.2 : ℝ))‖ ≤
      2 * Real.pi * (‖y.1‖ + |y.2|) * (1 + ‖ξ‖) := by
    refine (norm_sub_le _ _).trans ?_
    simp only [norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_ofNat, Real.norm_eq_abs,
      abs_norm, mul_one, abs_of_pos hπ, abs_two]
    have := abs_real_inner_le_norm ξ y.1
    nlinarith [norm_nonneg ξ, norm_nonneg y.1, abs_nonneg y.2,
      mul_nonneg (norm_nonneg ξ) (abs_nonneg y.2)]
  have h2 : (1 + ‖ξ‖) * Real.exp (-(2 * Real.pi * ‖ξ‖ * s)) ≤ 1 + 1 / (2 * Real.pi * s) := by
    have he := Real.add_one_le_exp (2 * Real.pi * ‖ξ‖ * s)
    have hle : Real.exp (-(2 * Real.pi * ‖ξ‖ * s)) ≤ 1 := by
      rw [Real.exp_le_one_iff, neg_nonpos]; positivity
    have hpos := Real.exp_pos (-(2 * Real.pi * ‖ξ‖ * s))
    have hmul : Real.exp (2 * Real.pi * ‖ξ‖ * s) * Real.exp (-(2 * Real.pi * ‖ξ‖ * s)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have h3 : ‖ξ‖ * Real.exp (-(2 * Real.pi * ‖ξ‖ * s)) ≤ 1 / (2 * Real.pi * s) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [norm_nonneg ξ]
    nlinarith
  rw [halfSpaceExtSymbol, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  calc ‖(2 * Real.pi * Complex.I * (inner ℝ ξ y.1 : ℂ) - (2 * Real.pi * ‖ξ‖ * y.2 : ℝ))‖ *
        Real.exp (-(2 * Real.pi * ‖ξ‖ * s))
      ≤ 2 * Real.pi * (‖y.1‖ + |y.2|) * (1 + ‖ξ‖) * Real.exp (-(2 * Real.pi * ‖ξ‖ * s)) := by
        gcongr
    _ = 2 * Real.pi * (‖y.1‖ + |y.2|) * ((1 + ‖ξ‖) * Real.exp (-(2 * Real.pi * ‖ξ‖ * s))) := by
        ring
    _ ≤ _ := by gcongr

omit [CompleteSpace F] in
/-- **The damped symbol keeps a symbol admissible**: `e^{−2π|ξ|s}σ G` is admissible for an
admissible `G`, `s > 0`. -/
theorem HalfSpaceSymbol.halfSpaceExtSymbol_smul (hG : HalfSpaceSymbol G) {s : ℝ} (hs : 0 < s)
    (y : 𝔼 × ℝ) : HalfSpaceSymbol fun ξ => halfSpaceExtSymbol s y ξ • G ξ := by
  have hm : AEStronglyMeasurable (fun ξ : 𝔼 => halfSpaceExtSymbol s y ξ) volume :=
    (by simp only [halfSpaceExtSymbol]; fun_prop : Continuous fun ξ : 𝔼 =>
      halfSpaceExtSymbol s y ξ).aestronglyMeasurable
  refine ⟨hm.smul hG.1, fun z hz => ((hG.2 z hz).const_mul
    (2 * Real.pi * (‖y.1‖ + |y.2|) * (1 + 1 / (2 * Real.pi * s)))).mono'
    ((by fun_prop : Continuous fun ξ : 𝔼 => (1 + ‖ξ‖) * Real.exp (-(2 * Real.pi * ‖ξ‖ * z))
      ).aestronglyMeasurable.mul (hm.smul hG.1).norm) (ae_of_all _ fun ξ => ?_)⟩
  rw [Real.norm_of_nonneg (by positivity), norm_smul]
  have h := norm_halfSpaceExtSymbol_le hs y ξ
  have h0 : 0 ≤ (1 + ‖ξ‖) * Real.exp (-(2 * Real.pi * ‖ξ‖ * z)) := by positivity
  calc (1 + ‖ξ‖) * Real.exp (-(2 * Real.pi * ‖ξ‖ * z)) * (‖halfSpaceExtSymbol s y ξ‖ * ‖G ξ‖)
      ≤ (1 + ‖ξ‖) * Real.exp (-(2 * Real.pi * ‖ξ‖ * z)) *
          ((2 * Real.pi * (‖y.1‖ + |y.2|) * (1 + 1 / (2 * Real.pi * s))) * ‖G ξ‖) := by
        gcongr
    _ = _ := by ring

omit [CompleteSpace F] in
/-- **The derivatives of the extension are extensions**: for `0 < s < p.2`,
`DU(p)(v, t) = 𝓕⁻(e^{−2π|ξ|(p.2 − s)} σ G)(p.1)`, `σ = (2πi⟨ξ, v⟩ − 2π|ξ|t)e^{−2π|ξ|s}`. -/
theorem fderiv_halfSpaceExt_eq_shift (hG : HalfSpaceSymbol G) {s : ℝ} (hs : 0 < s) {p : 𝔼 × ℝ}
    (hp : s < p.2) (y : 𝔼 × ℝ) :
    fderiv ℝ (halfSpaceExt G) p y =
      halfSpaceExt (fun ξ => halfSpaceExtSymbol s y ξ • G ξ) (p + (0, -s)) := by
  rw [show y = (y.1, y.2) from rfl, fderiv_halfSpaceExt hG (by linarith) y.1 y.2,
    halfSpaceExt]
  simp only [Prod.fst_add, Prod.snd_add, add_zero]
  refine congrArg (fun f : 𝔼 → F => 𝓕⁻ f p.1) (funext fun ξ => ?_)
  rw [← Complex.coe_smul, smul_smul, halfSpaceExtSymbol]
  congr 1
  have h : Real.exp (-(2 * Real.pi * ‖ξ‖ * (p.2 + -s))) * Real.exp (-(2 * Real.pi * ‖ξ‖ * s)) =
      Real.exp (-(2 * Real.pi * ‖ξ‖ * p.2)) := by
    rw [← Real.exp_add]
    ring_nf
  rw [← h]
  push_cast
  ring

omit [CompleteSpace F] in
theorem contDiffOn_fderiv_halfSpaceExt_apply (hG : HalfSpaceSymbol G) (y : 𝔼 × ℝ) :
    ContDiffOn ℝ 1 (fun p => fderiv ℝ (halfSpaceExt G) p y) {q | 0 < q.2} := by
  intro q hq
  have hq : (0 : ℝ) < q.2 := hq
  have hs : 0 < q.2 / 2 := half_pos hq
  have hO : IsOpen {p : 𝔼 × ℝ | q.2 / 2 < p.2} := isOpen_lt continuous_const continuous_snd
  have hc : ContDiffOn ℝ 1 (fun p => halfSpaceExt (fun ξ => halfSpaceExtSymbol (q.2 / 2) y ξ • G ξ)
      (p + (0, -(q.2 / 2)))) {p : 𝔼 × ℝ | q.2 / 2 < p.2} :=
    (contDiffOn_halfSpaceExt (hG.halfSpaceExtSymbol_smul hs y)).comp
      (contDiff_id.add contDiff_const).contDiffOn fun p hp => by
        change q.2 / 2 < p.2 at hp
        change 0 < p.2 + -(q.2 / 2)
        linarith
  refine ((hc.congr fun p hp => fderiv_halfSpaceExt_eq_shift hG hs hp y).contDiffAt
    (hO.mem_nhds (by change q.2 / 2 < q.2; linarith))).contDiffWithinAt

omit [CompleteSpace F] in
/-- **The extension is `C²`** on the open upper half space. -/
theorem contDiffOn_two_halfSpaceExt (hG : HalfSpaceSymbol G) :
    ContDiffOn ℝ 2 (halfSpaceExt G) {q | 0 < q.2} := by
  have hS : IsOpen {q : 𝔼 × ℝ | 0 < q.2} := isOpen_lt continuous_const continuous_snd
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiffOn_succ_iff_fderiv_of_isOpen hS]
  refine ⟨fun q hq =>
    (hasFDerivAt_halfSpaceExt hG hq).differentiableAt.differentiableWithinAt,
    by simp, ?_⟩
  exact contDiffOn_clm_apply.2 fun y => contDiffOn_fderiv_halfSpaceExt_apply hG y

omit [CompleteSpace F] in
/-- The second derivative of the extension, `D(DU(·)(v, t))(p)(w, r)`, through the shift. -/
theorem fderiv_fderiv_halfSpaceExt (hG : HalfSpaceSymbol G) {p : 𝔼 × ℝ} (hp : 0 < p.2) (y y' : 𝔼 × ℝ) :
    fderiv ℝ (fun p => fderiv ℝ (halfSpaceExt G) p y) p y' =
      𝓕⁻ (fun ξ => ((2 * Real.pi * Complex.I * (inner ℝ ξ y'.1 : ℂ) -
        (2 * Real.pi * ‖ξ‖ * y'.2 : ℝ)) * (Real.exp (-(2 * Real.pi * ‖ξ‖ * (p.2 / 2))) : ℂ)) •
          halfSpaceExtSymbol (p.2 / 2) y ξ • G ξ) p.1 := by
  have hs : 0 < p.2 / 2 := half_pos hp
  have hO : IsOpen {q : 𝔼 × ℝ | p.2 / 2 < q.2} := isOpen_lt continuous_const continuous_snd
  have hev : (fun q => fderiv ℝ (halfSpaceExt G) q y) =ᶠ[𝓝 p] fun q =>
      halfSpaceExt (fun ξ => halfSpaceExtSymbol (p.2 / 2) y ξ • G ξ) (q + (0, -(p.2 / 2))) :=
    Filter.eventually_of_mem (hO.mem_nhds (by change p.2 / 2 < p.2; linarith))
      fun q hq => fderiv_halfSpaceExt_eq_shift hG hs hq y
  rw [hev.fderiv_eq, fderiv_comp_add_right, show y' = (y'.1, y'.2) from rfl,
    fderiv_halfSpaceExt (hG.halfSpaceExtSymbol_smul hs y) (by
      simp only [Prod.snd_add]; linarith) y'.1 y'.2]
  simp only [Prod.fst_add, Prod.snd_add, add_zero]
  rw [show p.2 + -(p.2 / 2) = p.2 / 2 by ring]

omit [CompleteSpace F] in
/-- **The extension is harmonic**: `ΔU = 0` on the open upper half space, the symbols adding up
to `(2π|ξ|)² + ∑ⱼ (2πiξⱼ)² = 0`. -/
theorem halfSpaceLaplacian_halfSpaceExt (hG : HalfSpaceSymbol G) {q : 𝔼 × ℝ} (hq : 0 < q.2) :
    halfSpaceLaplacian (halfSpaceExt G) q = 0 := by
  have hs : 0 < q.2 / 2 := half_pos hq
  have hint : ∀ (y : 𝔼 × ℝ) (v : 𝔼) (t : ℝ), Integrable fun ξ =>
      ((2 * Real.pi * Complex.I * (inner ℝ ξ v : ℂ) - (2 * Real.pi * ‖ξ‖ * t : ℝ)) *
        (Real.exp (-(2 * Real.pi * ‖ξ‖ * (q.2 / 2))) : ℂ)) •
          halfSpaceExtSymbol (q.2 / 2) y ξ • G ξ := fun y v t =>
    integrable_fderiv_halfSpaceExt_integrand (hG.halfSpaceExtSymbol_smul hs y) hs
      v t
  rw [halfSpaceLaplacian]
  simp only [fderiv_fderiv_halfSpaceExt hG hq]
  rw [← fourierInv_sum_of_integrable _
    (fun j _ => hint (EuclideanSpace.single j 1, 0) (EuclideanSpace.single j 1) 0) q.1,
    ← fourierInv_add_of_integrable (hint (0, 1) 0 1)
      (integrable_finsetSum _ fun j _ => hint (EuclideanSpace.single j 1, 0)
        (EuclideanSpace.single j 1) 0) q.1]
  have h0 : (fun ξ : 𝔼 =>
      ((2 * Real.pi * Complex.I * (inner ℝ ξ (0 : 𝔼) : ℂ) - (2 * Real.pi * ‖ξ‖ * 1 : ℝ)) *
        (Real.exp (-(2 * Real.pi * ‖ξ‖ * (q.2 / 2))) : ℂ)) •
          halfSpaceExtSymbol (q.2 / 2) (0, 1) ξ • G ξ +
      ∑ j, ((2 * Real.pi * Complex.I * (inner ℝ ξ (EuclideanSpace.single j 1) : ℂ) -
        (2 * Real.pi * ‖ξ‖ * 0 : ℝ)) * (Real.exp (-(2 * Real.pi * ‖ξ‖ * (q.2 / 2))) : ℂ)) •
          halfSpaceExtSymbol (q.2 / 2) (EuclideanSpace.single j 1, 0) ξ • G ξ) = fun _ => 0 := by
    funext ξ
    simp only [halfSpaceExtSymbol, smul_smul, ← Finset.sum_smul, ← add_smul, inner_zero_right,
      EuclideanSpace.inner_single_right]
    refine (congrArg (· • G ξ) ?_).trans (zero_smul _ _)
    have hn : ∑ i, ((ξ.ofLp i : ℝ) : ℂ) ^ 2 = ((‖ξ‖ : ℝ) : ℂ) ^ 2 := by
      have : ‖ξ‖ ^ 2 = ∑ i, ξ.ofLp i ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [Real.norm_eq_abs, sq_abs]
      exact_mod_cast this.symm
    set E : ℂ := (Real.exp (-(2 * Real.pi * ‖ξ‖ * (q.2 / 2))) : ℂ)
    have hsum : ∑ i, (2 * (Real.pi : ℂ) * Complex.I * ((1 * (starRingEnd ℝ) (ξ.ofLp i) : ℝ) : ℂ) -
        ((2 * Real.pi * ‖ξ‖ * 0 : ℝ) : ℂ)) * E *
          ((2 * (Real.pi : ℂ) * Complex.I * ((1 * (starRingEnd ℝ) (ξ.ofLp i) : ℝ) : ℂ) -
            ((2 * Real.pi * ‖ξ‖ * 0 : ℝ) : ℂ)) * E) =
        (2 * (Real.pi : ℂ) * Complex.I * E) ^ 2 * ∑ i, ((ξ.ofLp i : ℝ) : ℂ) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [starRingEnd_apply, star_trivial, one_mul, mul_zero, Complex.ofReal_zero, sub_zero]
      ring
    rw [hsum, hn]
    push_cast
    linear_combination (4 * (Real.pi : ℂ) ^ 2 * E ^ 2 * (‖ξ‖ : ℂ) ^ 2) * Complex.I_sq
  rw [h0]
  simp [Real.fourierInv_eq]

omit [CompleteSpace F] in
/-- **The extension of `G ∈ L²` is harmonic and `C²`** on the open upper half space. -/
theorem harmonic_halfSpaceExt (hG : HalfSpaceSymbol G) :
    ContDiffOn ℝ 2 (halfSpaceExt G) {q | 0 < q.2} ∧
      ∀ q : 𝔼 × ℝ, 0 < q.2 → halfSpaceLaplacian (halfSpaceExt G) q = 0 :=
  ⟨contDiffOn_two_halfSpaceExt hG, fun _ hq => halfSpaceLaplacian_halfSpaceExt hG hq⟩

end Extension

end ClassicalAnalysis
