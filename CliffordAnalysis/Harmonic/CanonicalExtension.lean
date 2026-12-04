/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Harmonic.Morera

/-!
# The canonical extension of a function monogenic off a hyperplane

[BDS82, 26.4–26.5, pp. 205–206]: a function `f` monogenic in `Ω ∖ Ω̃`, `Ω̃` the trace of `Ω` on the
hyperplane, with boundary values `∂±f` from both sides, has a distributional extension `f*` to `Ω`
with `D f* = δ(x₀) ⊗ BV f`, `BV f = ∂⁺f − ∂⁻f`, the canonical extension of `f`; the same identity
characterizes it in [BDS82, 27.3, p. 210]. Here for boundary values that are continuous
extensions of `f` from each side, in the model `ℝ^{n+1}`, `D = ∑ eᵢ ∂ᵢ`, of the library, with the
hyperplane `x_k = 0`, where the jump picks up the normal `e_k`:

* `boxFlux_smul_eq_integral` — **Stokes' theorem on a box for `ψ f`**, `ψ` a real `C¹` function,
  `f` continuous on the closed box and monogenic in the open box near the support of `ψ`:
  `∫_{∂[a, b]} dσ (ψ f) = ∫_{[a, b]} ∑ᵢ ∂ᵢψ eᵢ f` (mathlib's divergence theorem only asks for
  continuity on the closed box and differentiability inside);
* `integral_sum_fderiv_smul_cliffordCoordinateMulι_eq` — **the canonical extension** [BDS82, 26.4,
  26.5]: for `f` `C¹` and monogenic in `Ω ∩ {x_k ≠ 0}`, `Ω` open, equal there to functions `f₊`,
  `f₋` continuous on `Ω ∩ {x_k ≥ 0}`, `Ω ∩ {x_k ≤ 0}`, and every real `C¹` test function `ψ` with
  compact support in `Ω`,
  `∫ ∑ᵢ ∂ᵢψ(x) eᵢ f(x) dx = e_k ∫_{ℝⁿ} ψ(0, y) (f₋(0, y) − f₊(0, y)) dy`,
  that is `D f = δ(x_k) ⊗ e_k (f₊ − f₋)` in the sense of distributions, `(0, y)` the point with
  `x_k = 0` and the other coordinates `y`.

The proof cuts a box around the support of `ψ` along `x_k = 0` and applies Stokes on each half:
the faces of the large box carry no flux, `ψ` vanishing there, and the two faces on the
hyperplane carry `∓ e_k ∫ ψ f±`. The hyperplane is a null set, so the two halves add up.

## Deviations from the source

The source's boundary values are distributional limits `lim_{x₀ → 0+} f(x + x₀)` in
`𝒟'_{(l)}(Ω̃; A)` and its extension `f*` is a distribution; here the boundary values are
continuous extensions of `f` up to the hyperplane, the extension is `f` itself (the hyperplane is
null), and the identity is stated against real `C¹` test functions with compact support in `Ω`.
The source's `x₀`-normal `Ω` becomes any open `Ω`, and its `x₀`, with `e₀ = 1`, becomes any
coordinate `x_k` of `ℝ^{n+1}` with the operator `D = ∑ eᵢ ∂ᵢ` of `Cl_{0,n+1}`, so that the jump
carries the factor `e_k`. Uniqueness of the extension and the case of `S'` (26.9–26.10) are not
formalized.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Metric Set

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

/-- The integrand `∑ᵢ ∂ᵢψ eᵢ h` is continuous on a set where `h` is continuous near the support
of `ψ`. -/
private theorem continuousOn_fluxIntegrand {s : Set (EuclideanPoint (n + 1))}
    {ψ : EuclideanPoint (n + 1) → ℝ} (hψ : ContDiff ℝ 1 ψ)
    {h : EuclideanPoint (n + 1) → EuclideanCliffordCoordinates (n + 1)}
    (hc : ∀ x ∈ s, x ∈ tsupport ψ → ContinuousWithinAt h s x) :
    ContinuousOn (fun x => ∑ i, fderiv ℝ ψ x (Pi.single i 1) • cliffordCoordinateMulι i (h x))
      s := by
  intro x hx
  by_cases hxs : x ∈ tsupport ψ
  · refine tendsto_finsetSum _ fun i _ => ?_
    exact (((hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const).continuousWithinAt).smul
      ((cliffordCoordinateMulι i).continuous.continuousAt.comp_continuousWithinAt (hc x hx hxs))
  · have hev : (fun x => ∑ i, fderiv ℝ ψ x (Pi.single i 1) • cliffordCoordinateMulι i (h x))
        =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hxs] with y hy
      simp [fderiv_of_notMem_tsupport ℝ hy]
    exact (continuousAt_const.congr hev.symm).continuousWithinAt

/-- **Stokes' theorem on a box for `ψ f`**: for `ψ` real of class `C¹` and coordinates `h`
continuous on `[a, b]` and monogenic (`∑ᵢ eᵢ ∂ᵢ h = 0`) inside it, near the support of `ψ`,
`∫_{∂[a, b]} dσ (ψ h) = ∫_{[a, b]} ∑ᵢ ∂ᵢψ eᵢ h`. -/
theorem boxFlux_smul_eq_integral {a b : EuclideanPoint (n + 1)} (hab : a ≤ b)
    {ψ : EuclideanPoint (n + 1) → ℝ} (hψ : ContDiff ℝ 1 ψ)
    {h : EuclideanPoint (n + 1) → EuclideanCliffordCoordinates (n + 1)}
    (hc : ∀ x ∈ Icc a b, x ∈ tsupport ψ → ContinuousWithinAt h (Icc a b) x)
    (hd : ∀ x ∈ univ.pi (fun i => Ioo (a i) (b i)), x ∈ tsupport ψ → DifferentiableAt ℝ h x)
    (hD : ∀ x ∈ univ.pi (fun i => Ioo (a i) (b i)), x ∈ tsupport ψ →
      ∑ i, cliffordCoordinateMulι i (fderiv ℝ h x (Pi.single i 1)) = 0) :
    boxFlux a b (fun x => ψ x • h x) =
      ∫ x in Icc a b, ∑ i, fderiv ℝ ψ x (Pi.single i 1) • cliffordCoordinateMulι i (h x) := by
  set G := fun x => ψ x • h x with hGdef
  have hGsupp : ∀ x, x ∉ tsupport ψ → x ∉ tsupport G := fun x hx h' =>
    hx (tsupport_smul_subset_left ψ h h')
  have hGc : ContinuousOn G (Icc a b) := by
    intro x hx
    by_cases hxs : x ∈ tsupport ψ
    · exact hψ.continuous.continuousWithinAt.smul (hc x hx hxs)
    · exact (HasFDerivAt.of_notMem_tsupport ℝ (hGsupp x hxs)).continuousAt.continuousWithinAt
  have hGd : ∀ x ∈ univ.pi (fun i => Ioo (a i) (b i)), DifferentiableAt ℝ G x := by
    intro x hx
    by_cases hxs : x ∈ tsupport ψ
    · exact (hψ.differentiable one_ne_zero x).smul (hd x hx hxs)
    · exact (HasFDerivAt.of_notMem_tsupport ℝ (hGsupp x hxs)).differentiableAt
  set N := fun x => ∑ i, fderiv ℝ ψ x (Pi.single i 1) • cliffordCoordinateMulι i (h x)
  have hN : ContinuousOn N (Icc a b) := continuousOn_fluxIntegrand hψ hc
  -- the divergence equals `N` inside the box
  have hdivN : ∀ x ∈ univ.pi (fun i => Ioo (a i) (b i)),
      ∑ i, (cliffordCoordinateMulι i).comp (fderiv ℝ G x) (Pi.single i 1) = N x := by
    intro x hx
    by_cases hxs : x ∈ tsupport ψ
    · have hfd : fderiv ℝ G x = ψ x • fderiv ℝ h x + (fderiv ℝ ψ x).smulRight (h x) :=
        fderiv_fun_smul (hψ.differentiable one_ne_zero x) (hd x hx hxs)
      simp only [ContinuousLinearMap.comp_apply, hfd]
      simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, map_add, map_smul,
        Finset.sum_add_distrib, N]
      rw [← Finset.smul_sum, hD x hx hxs, smul_zero, zero_add]
    · simp only [N, fderiv_of_notMem_tsupport ℝ (hGsupp x hxs), fderiv_of_notMem_tsupport ℝ hxs,
        ContinuousLinearMap.comp_zero, zero_apply, zero_smul,
        Finset.sum_const_zero]
  have hae : ∀ᵐ x ∂(volume.restrict (Icc a b)), x ∈ univ.pi (fun i => Ioo (a i) (b i)) := by
    rw [ae_restrict_iff' measurableSet_Icc]
    have h1 := (Measure.univ_pi_Ioo_ae_eq_Icc (μ := fun _ : Fin (n + 1) => volume)
      (f := a) (g := b))
    rw [← volume_pi] at h1
    filter_upwards [h1.symm.mem_iff] with x hx hxI
    exact hx.1 hxI
  have hdiv := integral_divergence_of_hasFDerivAt_off_countable' a b hab
    (fun i x => cliffordCoordinateMulι i (G x))
    (fun i x => (cliffordCoordinateMulι i).comp (fderiv ℝ G x)) ∅ countable_empty
    (fun i => (cliffordCoordinateMulι i).continuous.comp_continuousOn hGc)
    (fun x hx i => (cliffordCoordinateMulι i).hasFDerivAt.comp x
      (hGd x (by simpa using hx)).hasFDerivAt)
    ((hN.integrableOn_compact isCompact_Icc).congr_fun_ae
      (by filter_upwards [hae] with x hx using (hdivN x hx).symm))
  rw [integral_congr_ae (by filter_upwards [hae] with x hx using (hdivN x hx).symm), hdiv,
    boxFlux]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sub, (cliffordCoordinateMulι i).integral_comp_comm,
    (cliffordCoordinateMulι i).integral_comp_comm]
  · exact integrableOn_face hGc i ⟨le_rfl, hab i⟩
  · exact integrableOn_face hGc i ⟨hab i, le_rfl⟩

/-- Inside `Ω ∩ {x_k ≠ 0}`, a coordinate function `g'` agreeing with `f` near `x` is differentiable
at `x` and monogenic there. -/
private theorem differentiableAt_and_sum_eq_zero {Ω : Set (EuclideanPoint (n + 1))}
    (hΩ : IsOpen Ω) (k : Fin (n + 1))
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf : CliffordContDiffOn 1 f (Ω ∩ {x | x k ≠ 0}))
    (hD : EqOn (smoothDirac f) 0 (Ω ∩ {x | x k ≠ 0}))
    {g' : EuclideanPoint (n + 1) → EuclideanCliffordCoordinates (n + 1)}
    {V : Set (EuclideanPoint (n + 1))} (hV : IsOpen V) (hVsub : V ⊆ Ω ∩ {x | x k ≠ 0})
    (hEq : EqOn (cliffordCoordinates f) g' V) {x : EuclideanPoint (n + 1)} (hx : x ∈ V) :
    DifferentiableAt ℝ g' x ∧
      ∑ i, cliffordCoordinateMulι i (fderiv ℝ g' x (Pi.single i 1)) = 0 := by
  have hW : IsOpen (Ω ∩ {x : EuclideanPoint (n + 1) | x k ≠ 0}) :=
    hΩ.inter (isOpen_ne_fun (continuous_apply k) continuous_const)
  have hf' : ContDiffOn ℝ 1 (cliffordCoordinates f) (Ω ∩ {x | x k ≠ 0}) := hf
  have hgd : DifferentiableAt ℝ (cliffordCoordinates f) x :=
    (hf'.contDiffAt (hW.mem_nhds (hVsub hx))).differentiableAt one_ne_zero
  have heq : g' =ᶠ[𝓝 x] cliffordCoordinates f := by
    filter_upwards [hV.mem_nhds hx] with y hy using (hEq hy).symm
  refine ⟨hgd.congr_of_eventuallyEq heq, ?_⟩
  rw [heq.fderiv_eq]
  have h := cliffordCoordinates_smoothDirac_apply hgd
  rw [cliffordCoordinates_apply, hD (hVsub hx), Pi.zero_apply, map_zero] at h
  rw [h]
  rfl

/-- A face of a box whose other coordinates run over `[−R, R]` carries the integral over the whole
hyperplane, when `ψ` vanishes outside the cube `(−R, R)^{n+1}`. -/
private theorem setIntegral_face_eq_integral {ψ : EuclideanPoint (n + 1) → ℝ} {R : ℝ}
    (hR : ∀ x, x ∈ tsupport ψ → ∀ i, |x i| < R)
    {h : EuclideanPoint (n + 1) → EuclideanCliffordCoordinates (n + 1)} (k : Fin (n + 1))
    (c : ℝ) {a b : EuclideanPoint (n + 1)} (ha : ∀ j, a (k.succAbove j) = -R)
    (hb : ∀ j, b (k.succAbove j) = R) :
    ∫ y in Icc (a ∘ k.succAbove) (b ∘ k.succAbove), ψ (k.insertNth c y) • h (k.insertNth c y) =
      ∫ y, ψ (k.insertNth c y) • h (k.insertNth c y) := by
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_
  have hψ0 : ψ (k.insertNth c y) = 0 := by
    refine image_eq_zero_of_notMem_tsupport fun hs => hy ⟨fun j => ?_, fun j => ?_⟩
    · have := hR _ hs (k.succAbove j)
      rw [Fin.insertNth_apply_succAbove] at this
      simp only [Function.comp_apply, ha]
      linarith [neg_abs_le (y j)]
    · have := hR _ hs (k.succAbove j)
      rw [Fin.insertNth_apply_succAbove] at this
      simp only [Function.comp_apply, hb]
      linarith [le_abs_self (y j)]
  rw [hψ0, zero_smul]

/-- The flux through a face at `x_i = ±R` vanishes when `ψ` vanishes outside `(−R, R)^{n+1}`. -/
private theorem face_eq_zero {ψ : EuclideanPoint (n + 1) → ℝ} {R : ℝ}
    (hR : ∀ x, x ∈ tsupport ψ → ∀ i, |x i| < R)
    {h : EuclideanPoint (n + 1) → EuclideanCliffordCoordinates (n + 1)} (i : Fin (n + 1))
    {c : ℝ} (hc : R ≤ |c|) (s : Set (Fin n → ℝ)) :
    ∫ y in s, ψ (i.insertNth c y) • h (i.insertNth c y) = 0 := by
  have : ∀ y, ψ (i.insertNth c y) • h (i.insertNth c y) = 0 := by
    intro y
    have hψ0 : ψ (i.insertNth c y) = 0 := by
      refine image_eq_zero_of_notMem_tsupport fun hs => ?_
      have := hR _ hs i
      rw [Fin.insertNth_apply_same] at this
      linarith
    rw [hψ0, zero_smul]
  simp [this]

/-- **The canonical extension** [BDS82, 26.4–26.5, pp. 205–206; 27.3, p. 210], for continuous
boundary values: for `f` of class `C¹` and monogenic in `Ω ∩ {x_k ≠ 0}`, `Ω` open, whose
coordinates agree there with `f₊` continuous on `Ω ∩ {x_k ≥ 0}` and `f₋` continuous on
`Ω ∩ {x_k ≤ 0}`, and every real `C¹` function `ψ` with compact support in `Ω`,
`∫ ∑ᵢ ∂ᵢψ(x) eᵢ f(x) dx = e_k ∫ ψ(0, y) (f₋(0, y) − f₊(0, y)) dy`: in the sense of
distributions, `D f = δ(x_k) ⊗ e_k (f₊ − f₋)`. -/
theorem integral_sum_fderiv_smul_cliffordCoordinateMulι_eq {Ω : Set (EuclideanPoint (n + 1))}
    (hΩ : IsOpen Ω) (k : Fin (n + 1))
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf : CliffordContDiffOn 1 f (Ω ∩ {x | x k ≠ 0}))
    (hD : EqOn (smoothDirac f) 0 (Ω ∩ {x | x k ≠ 0}))
    {gp gm : EuclideanPoint (n + 1) → EuclideanCliffordCoordinates (n + 1)}
    (hgp : ContinuousOn gp (Ω ∩ {x | 0 ≤ x k}))
    (hfp : EqOn (cliffordCoordinates f) gp (Ω ∩ {x | 0 < x k}))
    (hgm : ContinuousOn gm (Ω ∩ {x | x k ≤ 0}))
    (hfm : EqOn (cliffordCoordinates f) gm (Ω ∩ {x | x k < 0}))
    {ψ : EuclideanPoint (n + 1) → ℝ} (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ)
    (hψΩ : tsupport ψ ⊆ Ω) :
    ∫ x, ∑ i, fderiv ℝ ψ x (Pi.single i 1) • cliffordCoordinateMulι i (cliffordCoordinates f x) =
      cliffordCoordinateMulι k ((∫ y, ψ (k.insertNth 0 y) • gm (k.insertNth 0 y)) -
        ∫ y, ψ (k.insertNth 0 y) • gp (k.insertNth 0 y)) := by
  -- a cube `(−R, R)^{n+1}` around the support
  obtain ⟨R, hR0, hRsub⟩ := hψc.isBounded.subset_ball_lt 0 0
  have hR : ∀ x, x ∈ tsupport ψ → ∀ i, |x i| < R := by
    intro x hx i
    have h1 := hRsub hx
    rw [mem_ball, dist_zero_right] at h1
    exact (norm_le_pi_norm x i).trans_lt h1
  set A : EuclideanPoint (n + 1) := fun _ => -R
  set B : EuclideanPoint (n + 1) := fun _ => R
  set ap := Function.update A k 0
  set bm := Function.update B k 0
  have hapB : ap ≤ B := by
    intro i; simp only [ap, A, B, Function.update_apply]; split_ifs <;> linarith
  have hAbm : A ≤ bm := by
    intro i; simp only [bm, A, B, Function.update_apply]; split_ifs <;> linarith
  -- membership in the two half boxes
  have hmemp : ∀ x, x ∈ tsupport ψ → 0 ≤ x k → x ∈ Icc ap B := by
    intro x hx hxk
    refine ⟨fun i => ?_, fun i => ?_⟩
    · simp only [ap, A, Function.update_apply]
      split_ifs with hi
      · subst hi; exact hxk
      · linarith [neg_abs_le (x i), hR x hx i]
    · linarith [le_abs_self (x i), hR x hx i]
  have hmemm : ∀ x, x ∈ tsupport ψ → x k ≤ 0 → x ∈ Icc A bm := by
    intro x hx hxk
    refine ⟨fun i => ?_, fun i => ?_⟩
    · linarith [neg_abs_le (x i), hR x hx i]
    · simp only [bm, B, Function.update_apply]
      split_ifs with hi
      · subst hi; exact hxk
      · linarith [le_abs_self (x i), hR x hx i]
  have hkp : ∀ x ∈ Icc ap B, 0 ≤ x k := fun x hx => by
    have := hx.1 k; simpa [ap] using this
  have hkm : ∀ x ∈ Icc A bm, x k ≤ 0 := fun x hx => by
    have := hx.2 k; simpa [bm] using this
  -- continuity up to the hyperplane
  have hcp : ∀ x ∈ Icc ap B, x ∈ tsupport ψ → ContinuousWithinAt gp (Icc ap B) x := by
    intro x hx hxs
    refine (hgp x ⟨hψΩ hxs, hkp x hx⟩).mono_of_mem_nhdsWithin ?_
    filter_upwards [nhdsWithin_le_nhds (hΩ.mem_nhds (hψΩ hxs)), self_mem_nhdsWithin]
      with y hy1 hy2
    exact ⟨hy1, hkp y hy2⟩
  have hcm : ∀ x ∈ Icc A bm, x ∈ tsupport ψ → ContinuousWithinAt gm (Icc A bm) x := by
    intro x hx hxs
    refine (hgm x ⟨hψΩ hxs, hkm x hx⟩).mono_of_mem_nhdsWithin ?_
    filter_upwards [nhdsWithin_le_nhds (hΩ.mem_nhds (hψΩ hxs)), self_mem_nhdsWithin]
      with y hy1 hy2
    exact ⟨hy1, hkm y hy2⟩
  -- the interiors
  have hVp : IsOpen (Ω ∩ {x : EuclideanPoint (n + 1) | 0 < x k}) :=
    hΩ.inter (isOpen_lt continuous_const (continuous_apply k))
  have hVm : IsOpen (Ω ∩ {x : EuclideanPoint (n + 1) | x k < 0}) :=
    hΩ.inter (isOpen_lt (continuous_apply k) continuous_const)
  have hVpsub : Ω ∩ {x : EuclideanPoint (n + 1) | 0 < x k} ⊆ Ω ∩ {x | x k ≠ 0} :=
    fun x hx => ⟨hx.1, ne_of_gt hx.2⟩
  have hVmsub : Ω ∩ {x : EuclideanPoint (n + 1) | x k < 0} ⊆ Ω ∩ {x | x k ≠ 0} :=
    fun x hx => ⟨hx.1, ne_of_lt hx.2⟩
  have hintp : ∀ x ∈ univ.pi (fun i => Ioo (ap i) (B i)), x ∈ tsupport ψ →
      x ∈ Ω ∩ {x | 0 < x k} := fun x hx hxs => ⟨hψΩ hxs, by
        have := (hx k (mem_univ _)).1; simpa [ap] using this⟩
  have hintm : ∀ x ∈ univ.pi (fun i => Ioo (A i) (bm i)), x ∈ tsupport ψ →
      x ∈ Ω ∩ {x | x k < 0} := fun x hx hxs => ⟨hψΩ hxs, by
        have := (hx k (mem_univ _)).2; simpa [bm] using this⟩
  have hboxp := boxFlux_smul_eq_integral hapB hψ hcp
    (fun x hx hxs => (differentiableAt_and_sum_eq_zero hΩ k hf hD hVp hVpsub hfp
      (hintp x hx hxs)).1)
    (fun x hx hxs => (differentiableAt_and_sum_eq_zero hΩ k hf hD hVp hVpsub hfp
      (hintp x hx hxs)).2)
  have hboxm := boxFlux_smul_eq_integral hAbm hψ hcm
    (fun x hx hxs => (differentiableAt_and_sum_eq_zero hΩ k hf hD hVm hVmsub hfm
      (hintm x hx hxs)).1)
    (fun x hx hxs => (differentiableAt_and_sum_eq_zero hΩ k hf hD hVm hVmsub hfm
      (hintm x hx hxs)).2)
  -- the fluxes
  have hsA : ∀ (i : Fin (n + 1)) (j : Fin n), A (i.succAbove j) = -R := fun _ _ => rfl
  have hsB : ∀ (i : Fin (n + 1)) (j : Fin n), B (i.succAbove j) = R := fun _ _ => rfl
  have hsap : ∀ j, ap (k.succAbove j) = -R := fun j => by
    simp [ap, A]
  have hsbm : ∀ j, bm (k.succAbove j) = R := fun j => by
    simp [bm, B]
  have hRabs : R ≤ |R| := le_abs_self R
  have hRabs' : R ≤ |-R| := by rw [abs_neg]; exact le_abs_self R
  have hfluxp : boxFlux ap B (fun x => ψ x • gp x) =
      -cliffordCoordinateMulι k (∫ y, ψ (k.insertNth 0 y) • gp (k.insertNth 0 y)) := by
    rw [boxFlux, Finset.sum_eq_single k]
    · rw [face_eq_zero hR k (c := B k) (by simpa [B] using hRabs), show ap k = 0 by simp [ap],
        setIntegral_face_eq_integral hR k 0 hsap (hsB k), zero_sub, map_neg]
    · intro i _ hik
      have hi : ap i = -R := by simp [ap, A, Function.update_of_ne hik]
      rw [face_eq_zero hR i (by simpa [B] using hRabs), hi, face_eq_zero hR i hRabs', sub_zero,
        map_zero]
    · intro h; exact absurd (Finset.mem_univ k) h
  have hfluxm : boxFlux A bm (fun x => ψ x • gm x) =
      cliffordCoordinateMulι k (∫ y, ψ (k.insertNth 0 y) • gm (k.insertNth 0 y)) := by
    rw [boxFlux, Finset.sum_eq_single k]
    · rw [face_eq_zero hR k (c := A k) (by simpa [A] using hRabs'), show bm k = 0 by simp [bm],
        setIntegral_face_eq_integral hR k 0 (hsA k) hsbm, sub_zero]
    · intro i _ hik
      have hi : bm i = R := by simp [bm, B, Function.update_of_ne hik]
      rw [hi, face_eq_zero hR i hRabs, face_eq_zero hR i (by simpa [A] using hRabs'), sub_zero,
        map_zero]
    · intro h; exact absurd (Finset.mem_univ k) h
  -- the integral splits along the hyperplane
  set H := fun x => ∑ i, fderiv ℝ ψ x (Pi.single i 1) • cliffordCoordinateMulι i
    (cliffordCoordinates f x)
  set Np := fun x => ∑ i, fderiv ℝ ψ x (Pi.single i 1) • cliffordCoordinateMulι i (gp x)
  set Nm := fun x => ∑ i, fderiv ℝ ψ x (Pi.single i 1) • cliffordCoordinateMulι i (gm x)
  have hNp : ContinuousOn Np (Icc ap B) := continuousOn_fluxIntegrand hψ hcp
  have hNm : ContinuousOn Nm (Icc A bm) := continuousOn_fluxIntegrand hψ hcm
  have hzeroN : ∀ (g : EuclideanPoint (n + 1) → EuclideanCliffordCoordinates (n + 1)) x,
      x ∉ tsupport ψ →
        ∑ i, fderiv ℝ ψ x (Pi.single i 1) • cliffordCoordinateMulι i (g x) = 0 := by
    intro g x hx
    simp [fderiv_of_notMem_tsupport ℝ hx]
  have hsplit : H =ᵐ[volume]
      fun x => (Icc ap B).indicator Np x + (Icc A bm).indicator Nm x := by
    have hne := Measure.ae_eval_ne (μ := fun _ : Fin (n + 1) => (volume : Measure ℝ)) k 0
    rw [← volume_pi] at hne
    filter_upwards [hne] with x hxk
    by_cases hxs : x ∈ tsupport ψ
    · rcases lt_or_gt_of_ne hxk with hlt | hgt
      · have hnot : x ∉ Icc ap B := fun h => absurd (hkp x h) (not_le.2 hlt)
        rw [indicator_of_notMem hnot, indicator_of_mem (hmemm x hxs hlt.le), zero_add]
        simp only [H, Nm, hfm ⟨hψΩ hxs, hlt⟩]
      · have hnot : x ∉ Icc A bm := fun h => absurd (hkm x h) (not_le.2 hgt)
        rw [indicator_of_notMem hnot, indicator_of_mem (hmemp x hxs hgt.le), add_zero]
        simp only [H, Np, hfp ⟨hψΩ hxs, hgt⟩]
    · have h1 : H x = 0 := hzeroN _ x hxs
      have h2 : (Icc ap B).indicator Np x = 0 := by
        by_cases h : x ∈ Icc ap B
        · rw [indicator_of_mem h]; exact hzeroN _ x hxs
        · rw [indicator_of_notMem h]
      have h3 : (Icc A bm).indicator Nm x = 0 := by
        by_cases h : x ∈ Icc A bm
        · rw [indicator_of_mem h]; exact hzeroN _ x hxs
        · rw [indicator_of_notMem h]
      rw [h1, h2, h3, add_zero]
  rw [integral_congr_ae hsplit, integral_add
    ((integrable_indicator_iff measurableSet_Icc).2 (hNp.integrableOn_compact isCompact_Icc))
    ((integrable_indicator_iff measurableSet_Icc).2 (hNm.integrableOn_compact isCompact_Icc)),
    integral_indicator measurableSet_Icc, integral_indicator measurableSet_Icc, ← hboxp, ← hboxm,
    hfluxp, hfluxm, map_sub]
  abel

end CliffordAnalysis
