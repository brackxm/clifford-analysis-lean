/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hardy.HardyHpHalfSpace

/-!
# Spatial mollification of monogenic functions in a half space

On a half space `{x₀ > a}` of `ℝᵐ × ℝ`, for a monogenic `F` (`IsMonogenicHS`,
`Hardy/MultivectorHardyHalfSpace.lean`) and a test function `ψ ∈ C_c^∞(ℝᵐ)`, the mollification in
the spatial variable only, `mollifyHS ψ F (x̲, x₀) = ∫ ψ(u) F(x̲ − u, x₀) du` (the
regularity step of the bounded-harmonic proof of the semigroup property of
`Hᵖ(ℝ₊^{m+1})`):

* `IsMonogenicHS.comp_add_snd` — **vertical translates of monogenic functions are monogenic**:
  `F(x̲, x₀ + c)` is monogenic in `{x₀ > a − c}`;
* `differentiableAt_mollifyHS`, `fderiv_mollifyHS_apply` — **the derivatives of `ψ ⋆ F`**:
  `∂_{(v, τ)}(ψ ⋆ F) = (∂_vψ) ⋆ F + τ ∑ⱼ Aⱼ ((∂ⱼψ) ⋆ F)`, `Aⱼ = e₀e_{j+1}` (`systemHS`):
  differentiating under the integral on the compact `supp ψ`
  (`hasFDerivAt_integral_of_contDiffOn`), integrating by parts in `u`, and `∂_{x₀}F = ∑ⱼ Aⱼ∂ⱼF`
  (`diracHS_eq_zero_iff`);
* `contDiffOn_two_mollifyHS` — **`ψ ⋆ F` is `C²` in the half space**, its first derivatives being
  mollifications again;
* `halfSpaceLaplacian_mollifyHS` — **`ψ ⋆ F` is harmonic**: `∂₀²(ψ ⋆ F) = ∑ⱼₖ AⱼAₖ (∂ₖ∂ⱼψ) ⋆ F`,
  and `AⱼAₖ + AₖAⱼ = −2δⱼₖ` with the symmetry of `∂ₖ∂ⱼψ` cancel it against
  `∑ⱼ ∂ⱼ²(ψ ⋆ F) = ∑ⱼ (∂ⱼ²ψ) ⋆ F`;
* `norm_mollifyHS_le` — **Hölder**: `|(ψ ⋆ F)(x̲, x₀)| ≤ ‖ψ‖_Q ‖F(·, x₀)‖_P`, `1/P + 1/Q = 1`;
* `eLpNorm_mollifyHS_le`, `memLp_mollifyHS` — **Young**: `‖(ψ ⋆ F)(·, t)‖_p ≤ ‖ψ‖₁ ‖F(·, t)‖_p`,
  `1 ≤ p < ∞` (`ClassicalAnalysis.lintegral_convolution_rpow_le`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ClassicalAnalysis Filter Topology Set
open scoped ENNReal ContDiff

namespace CliffordAnalysis

variable {m : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin m)

local notation "ι" => CliffordAlgebra.ι (euclideanQuadraticForm (m + 1))

/-- **Mollification in `x̲`**: `(ψ ⋆ F)(x̲, x₀) = ∫ ψ(u) F(x̲ − u, x₀) du`. -/
def mollifyHS (ψ : EuclideanSpace ℝ (Fin m) → ℝ)
    (F : EuclideanSpace ℝ (Fin m) × ℝ → CliffordC m) (q : EuclideanSpace ℝ (Fin m) × ℝ) :
    CliffordC m :=
  ∫ u, ψ u • F (q - (u, 0))

/-- **A vertical translate of a monogenic function is monogenic.** -/
theorem IsMonogenicHS.comp_add_snd {F : 𝔼 × ℝ → CliffordC m} {a : ℝ}
    (hF : IsMonogenicHS F {q | a < q.2}) (c : ℝ) :
    IsMonogenicHS (fun q => F (q.1, q.2 + c)) {q | a - c < q.2} := by
  have he : (fun q : 𝔼 × ℝ => F (q.1, q.2 + c)) = fun q => F (q + (0, c)) :=
    funext fun q => congrArg F (Prod.ext (add_zero _).symm rfl)
  rw [he]
  refine ⟨hF.1.comp (contDiffOn_id.add contDiffOn_const) fun q hq => ?_, fun q hq => ?_⟩
  · change a < q.2 + c
    simp only [mem_ofPred_eq] at hq
    linarith
  · have h := hF.2 (q + (0, c)) (by change a < q.2 + c; simp only [mem_ofPred_eq] at hq; linarith)
    unfold diracHS at h ⊢
    simpa only [fderiv_comp_add_right] using h

/-! ## Derivatives -/

variable {a : ℝ} {F : EuclideanSpace ℝ (Fin m) × ℝ → CliffordC m}

private theorem isOpen_halfSpace (a : ℝ) : IsOpen {q : 𝔼 × ℝ | a < q.2} :=
  isOpen_lt continuous_const continuous_snd

private theorem sub_mem_halfSpace {q : 𝔼 × ℝ} (hq : a < q.2) (u : 𝔼) :
    q - (u, 0) ∈ {q : 𝔼 × ℝ | a < q.2} := by
  simpa using hq

private theorem continuous_sub_inl (q : 𝔼 × ℝ) : Continuous fun u : 𝔼 => q - (u, (0 : ℝ)) :=
  continuous_const.sub (continuous_id.prodMk continuous_const)

private theorem contDiff_sub_inl :
    ContDiff ℝ 1 fun p : (𝔼 × ℝ) × 𝔼 => p.1 - (p.2, (0 : ℝ)) :=
  contDiff_fst.sub (contDiff_snd.prodMk contDiff_const)

private theorem continuous_comp_sub {G : 𝔼 × ℝ → (𝔼 × ℝ →L[ℝ] CliffordC m)}
    (hG : ContinuousOn G {q | a < q.2}) {q : 𝔼 × ℝ} (hq : a < q.2) :
    Continuous fun u : 𝔼 => G (q - (u, 0)) :=
  hG.comp_continuous (continuous_sub_inl q) fun u => sub_mem_halfSpace hq u

private theorem continuous_comp_sub' (hF : ContDiffOn ℝ 1 F {q | a < q.2}) {q : 𝔼 × ℝ}
    (hq : a < q.2) : Continuous fun u : 𝔼 => F (q - (u, 0)) :=
  hF.continuousOn.comp_continuous (continuous_sub_inl q) fun u => sub_mem_halfSpace hq u

private theorem integrable_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : 𝔼 → ℝ} (hφ : Continuous φ) (hφc : HasCompactSupport φ) {G : 𝔼 → E}
    (hG : Continuous G) : Integrable fun u => φ u • G u :=
  (hφ.smul hG).integrable_of_hasCompactSupport hφc.smul_right

private theorem hasFDerivAt_mollifyHS_aux (hF : ContDiffOn ℝ 1 F {q | a < q.2}) {φ : 𝔼 → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) {q : 𝔼 × ℝ} (hq : a < q.2) :
    HasFDerivAt (mollifyHS φ F) (∫ u, φ u • fderiv ℝ F (q - (u, 0))) q := by
  set K := tsupport φ
  have hS := isOpen_halfSpace (m := m) a
  have h1 : mollifyHS φ F = fun q' => ∫ u in K, φ u • F (q' - (u, 0)) := by
    funext q'
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu => by
      rw [image_eq_zero_of_notMem_tsupport hu, zero_smul]).symm
  have hdiff : ∀ u, fderiv ℝ (fun q' => φ u • F (q' - (u, 0))) q =
      φ u • fderiv ℝ F (q - (u, 0)) := fun u => by
    have hd : DifferentiableAt ℝ F (q - (u, 0)) :=
      (hF.differentiableOn one_ne_zero _ (sub_mem_halfSpace hq u)).differentiableAt
        (hS.mem_nhds (sub_mem_halfSpace hq u))
    have hd' : DifferentiableAt ℝ (fun q' => F (q' - (u, 0))) q :=
      hd.comp q (differentiableAt_id.sub_const _)
    rw [fderiv_fun_const_smul hd', fderiv_comp_sub]
  have h2 : ∫ u, φ u • fderiv ℝ F (q - (u, 0)) =
      ∫ u in K, fderiv ℝ (fun q' => φ u • F (q' - (u, 0))) q := by
    simp only [hdiff]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu => by
      rw [image_eq_zero_of_notMem_tsupport hu]; exact zero_smul ℝ (fderiv ℝ F (q - (u, 0)))).symm
  rw [h1, h2]
  refine hasFDerivAt_integral_of_contDiffOn (hS.mem_nhds hq) hφc.isCompact
    hφc.isCompact.measure_lt_top.ne subset_rfl ?_
  exact (hφ.comp contDiff_snd).contDiffOn.smul
    (hF.comp contDiff_sub_inl.contDiffOn fun p hp => sub_mem_halfSpace hp.1 p.2)

/-- `∂_v` of the mollification falls on `φ`, integrating by parts in `u`. -/
private theorem integral_smul_fderiv_spatial (hF : ContDiffOn ℝ 1 F {q | a < q.2}) {φ : 𝔼 → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) {q : 𝔼 × ℝ} (hq : a < q.2) (v : 𝔼) :
    ∫ u, φ u • fderiv ℝ F (q - (u, 0)) (v, 0) = mollifyHS (fun u => fderiv ℝ φ u v) F q := by
  have hS := isOpen_halfSpace (m := m) a
  set g : 𝔼 → CliffordC m := fun u => F (q - (u, 0))
  have hg : ∀ u, HasFDerivAt g
      ((fderiv ℝ F (q - (u, 0))).comp (0 - ContinuousLinearMap.inl ℝ 𝔼 ℝ)) u := fun u => by
    have hd : DifferentiableAt ℝ F (q - (u, 0)) :=
      (hF.differentiableOn one_ne_zero _ (sub_mem_halfSpace hq u)).differentiableAt
        (hS.mem_nhds (sub_mem_halfSpace hq u))
    exact hd.hasFDerivAt.comp u ((hasFDerivAt_const q u).sub
      (ContinuousLinearMap.inl ℝ 𝔼 ℝ).hasFDerivAt)
  have hg' : ∀ u, fderiv ℝ g u v = -fderiv ℝ F (q - (u, 0)) (v, 0) := fun u => by
    rw [(hg u).fderiv]
    simp
  have hgc : Continuous g := continuous_comp_sub' hF hq
  have hFc : Continuous fun u => fderiv ℝ F (q - (u, 0)) (v, 0) :=
    (continuous_comp_sub (hF.continuousOn_fderiv_of_isOpen hS le_rfl) hq).clm_apply
      continuous_const
  have hibp := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable (μ := volume) (f := φ)
    (g := g) (v := v)
    (integrable_smul ((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const)
      (hφc.fderiv_apply (𝕜 := ℝ) v) hgc)
    (by simpa only [hg', Pi.neg_apply] using integrable_smul hφ.continuous hφc hFc.neg)
    (integrable_smul hφ.continuous hφc hgc)
    (fun u _ => (hφ.differentiable one_ne_zero).differentiableAt)
    (fun u _ => (hg u).differentiableAt)
  simp only [hg', smul_neg, integral_neg, neg_inj] at hibp
  exact hibp

/-- `∫ φ(u) • ∂F(q − (u, 0)) (v, τ)` as a mollification. -/
private theorem fderiv_mollifyHS_aux (hF : IsMonogenicHS F {q | a < q.2}) {φ : 𝔼 → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) {q : 𝔼 × ℝ} (hq : a < q.2) (v : 𝔼)
    (τ : ℝ) :
    fderiv ℝ (mollifyHS φ F) q (v, τ) = mollifyHS (fun u => fderiv ℝ φ u v) F q +
      τ • ∑ j : Fin m, systemHS m j
        (mollifyHS (fun u => fderiv ℝ φ u (EuclideanSpace.single j 1)) F q) := by
  have hS := isOpen_halfSpace (m := m) a
  have hc := continuous_comp_sub (hF.1.continuousOn_fderiv_of_isOpen hS le_rfl) hq
  have hint : Integrable fun u => φ u • fderiv ℝ F (q - (u, 0)) :=
    integrable_smul hφ.continuous hφc hc
  have hint' : ∀ w : 𝔼 × ℝ, Integrable fun u => φ u • fderiv ℝ F (q - (u, 0)) w := fun w =>
    integrable_smul hφ.continuous hφc (hc.clm_apply continuous_const)
  rw [(hasFDerivAt_mollifyHS_aux hF.1 hφ hφc hq).fderiv, ContinuousLinearMap.integral_apply hint]
  have hpt : ∀ u, (φ u • fderiv ℝ F (q - (u, 0))) (v, τ) =
      φ u • fderiv ℝ F (q - (u, 0)) (v, 0) + τ • ∑ j : Fin m, systemHS m j
        (φ u • fderiv ℝ F (q - (u, 0)) (EuclideanSpace.single j 1, 0)) := fun u => by
    have hv : ((v, τ) : 𝔼 × ℝ) = (v, 0) + τ • ((0 : 𝔼), (1 : ℝ)) := by simp
    rw [smul_apply, hv, map_add, map_smul,
      (diracHS_eq_zero_iff F _).1 (hF.2 _ (sub_mem_halfSpace hq u)), smul_add,
      smul_comm (φ u) τ, Finset.smul_sum]
    simp only [ContinuousLinearMap.map_smul_of_tower]
  have hj : ∀ j : Fin m, Integrable fun u => systemHS m j
      (φ u • fderiv ℝ F (q - (u, 0)) (EuclideanSpace.single j 1, 0)) := fun j =>
    (systemHS m j).integrable_comp (hint' _)
  have hsum : Integrable fun u => τ • ∑ j : Fin m, systemHS m j
      (φ u • fderiv ℝ F (q - (u, 0)) (EuclideanSpace.single j 1, 0)) :=
    (integrable_finsetSum _ fun j _ => hj j).smul τ
  simp only [hpt]
  rw [integral_add (hint' _) hsum, integral_smul,
    integral_finsetSum _ fun j _ => hj j, integral_smul_fderiv_spatial hF.1 hφ hφc hq]
  congr 2
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ContinuousLinearMap.integral_comp_comm _ (hint' _),
    integral_smul_fderiv_spatial hF.1 hφ hφc hq]

/-- **The mollification is differentiable in the half space.** -/
theorem differentiableAt_mollifyHS (hF : IsMonogenicHS F {q | a < q.2}) {ψ : 𝔼 → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) {q : 𝔼 × ℝ} (hq : a < q.2) :
    DifferentiableAt ℝ (mollifyHS ψ F) q :=
  (hasFDerivAt_mollifyHS_aux hF.1 (hψ.of_le (by simp)) hψc hq).differentiableAt

/-- **The derivatives of the mollification**: `∂_v(ψ ⋆ F) = (∂_vψ) ⋆ F` and, `F` being monogenic,
`∂_{x₀}(ψ ⋆ F) = ∑ⱼ Aⱼ (∂ⱼψ) ⋆ F`, `Aⱼ = e₀e_{j+1}` (`systemHS`). -/
theorem fderiv_mollifyHS_apply (hF : IsMonogenicHS F {q | a < q.2}) {ψ : 𝔼 → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) {q : 𝔼 × ℝ} (hq : a < q.2) (v : 𝔼)
    (τ : ℝ) :
    fderiv ℝ (mollifyHS ψ F) q (v, τ) = mollifyHS (fun u => fderiv ℝ ψ u v) F q +
      τ • ∑ j : Fin m, systemHS m j
        (mollifyHS (fun u => fderiv ℝ ψ u (EuclideanSpace.single j 1)) F q) :=
  fderiv_mollifyHS_aux hF (hψ.of_le (by simp)) hψc hq v τ

private theorem contDiff_fderiv_apply {ψ : 𝔼 → ℝ} (hψ : ContDiff ℝ ∞ ψ) (v : 𝔼) :
    ContDiff ℝ ∞ fun u => fderiv ℝ ψ u v :=
  (hψ.fderiv_right le_rfl).clm_apply contDiff_const

private theorem mollifyHS_zero (F : 𝔼 × ℝ → CliffordC m) :
    mollifyHS (fun _ => (0 : ℝ)) F = 0 := by
  funext q
  simp [mollifyHS]

private theorem continuousOn_mollifyHS (hF : IsMonogenicHS F {q | a < q.2}) {φ : 𝔼 → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    ContinuousOn (mollifyHS φ F) {q | a < q.2} := fun _ hq =>
  (differentiableAt_mollifyHS hF hφ hφc hq).continuousAt.continuousWithinAt

/-- The derivatives of `ψ ⋆ F` are as regular as the mollifications `φ ⋆ F`, `φ ∈ C_c^∞`. -/
private theorem contDiffOn_fderiv_mollifyHS_apply {n : WithTop ℕ∞}
    (h : ∀ φ : 𝔼 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ContDiffOn ℝ n (mollifyHS φ F) {q | a < q.2})
    (hF : IsMonogenicHS F {q | a < q.2}) {ψ : 𝔼 → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (w : 𝔼 × ℝ) :
    ContDiffOn ℝ n (fun q => fderiv ℝ (mollifyHS ψ F) q w) {q | a < q.2} := by
  obtain ⟨v, τ⟩ := w
  refine ContDiffOn.congr ?_ fun q hq => fderiv_mollifyHS_apply hF hψ hψc hq v τ
  refine (h _ (contDiff_fderiv_apply hψ v) (hψc.fderiv_apply (𝕜 := ℝ) v)).add
    (ContDiffOn.const_smul τ (ContDiffOn.sum fun j _ => ?_))
  exact ((systemHS m j).restrictScalars ℝ).contDiff.comp_contDiffOn
    (h _ (contDiff_fderiv_apply hψ _) (hψc.fderiv_apply (𝕜 := ℝ) _))

private theorem contDiffOn_one_mollifyHS (hF : IsMonogenicHS F {q | a < q.2}) {φ : 𝔼 → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    ContDiffOn ℝ 1 (mollifyHS φ F) {q | a < q.2} := by
  rw [show (1 : WithTop ℕ∞) = 0 + 1 from (zero_add 1).symm,
    contDiffOn_succ_iff_fderiv_of_isOpen (isOpen_halfSpace a)]
  refine ⟨fun q hq => (differentiableAt_mollifyHS hF hφ hφc hq).differentiableWithinAt,
    by simp, ?_⟩
  rw [contDiffOn_clm_apply]
  exact contDiffOn_fderiv_mollifyHS_apply
    (fun φ' h1 h2 => contDiffOn_zero.2 (continuousOn_mollifyHS hF h1 h2)) hF hφ hφc

/-- **The mollification is `C²` in the half space.** -/
theorem contDiffOn_two_mollifyHS (hF : IsMonogenicHS F {q | a < q.2}) {ψ : 𝔼 → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) :
    ContDiffOn ℝ 2 (mollifyHS ψ F) {q | a < q.2} := by
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num,
    contDiffOn_succ_iff_fderiv_of_isOpen (isOpen_halfSpace a)]
  refine ⟨fun q hq => (differentiableAt_mollifyHS hF hψ hψc hq).differentiableWithinAt,
    by simp, ?_⟩
  rw [contDiffOn_clm_apply]
  exact contDiffOn_fderiv_mollifyHS_apply
    (fun φ' h1 h2 => contDiffOn_one_mollifyHS hF h1 h2) hF hψ hψc

/-- Symmetry of second derivatives of a smooth `ψ`, read on the directional derivatives. -/
private theorem fderiv_fderiv_apply_comm {ψ : 𝔼 → ℝ} (hψ : ContDiff ℝ ∞ ψ) (u v w : 𝔼) :
    fderiv ℝ (fun x => fderiv ℝ ψ x v) u w = fderiv ℝ (fun x => fderiv ℝ ψ x w) u v := by
  have hd : DifferentiableAt ℝ (fderiv ℝ ψ) u :=
    (contDiff_infty_iff_fderiv.1 hψ).2.differentiable (by simp) u
  have hs := hψ.contDiffAt (x := u) |>.isSymmSndFDerivAt (by simp)
  rw [fderiv_clm_apply hd (differentiableAt_const v),
    fderiv_clm_apply hd (differentiableAt_const w)]
  simp only [fderiv_fun_const, Pi.zero_apply, ContinuousLinearMap.comp_zero, zero_add,
    ContinuousLinearMap.flip_apply]
  exact hs w v

/-! ## The Laplacian -/

local notation "Cl" => EuclideanCliffordAlgebra (m + 1)

/-- **`AⱼAₖ + AₖAⱼ = −2δⱼₖ`** for `Aⱼ = e₀e_{j+1}`: `AⱼAₖ = e_{j+1}e_{k+1}`. -/
private theorem systemHS_anticomm (j k : Fin m) (w : CliffordC m) :
    systemHS m j (systemHS m k w) + systemHS m k (systemHS m j w) =
      if j = k then (-2 : ℂ) • w else 0 := by
  have hp : ∀ i l : Fin m, ι (standardBasisVector 0) * ι (standardBasisVector i.succ) *
      (ι (standardBasisVector 0) * ι (standardBasisVector l.succ)) =
        ι (standardBasisVector i.succ) * ι (standardBasisVector l.succ) := fun i l => by
    have h := ι_standardBasisVector_mul_comm (n := m + 1) (Fin.succ_ne_zero i)
    calc _ = ι (standardBasisVector 0) * (ι (standardBasisVector i.succ) *
          ι (standardBasisVector 0)) * ι (standardBasisVector l.succ) := by noncomm_ring
      _ = -(ι (standardBasisVector 0) * ι (standardBasisVector 0)) *
          (ι (standardBasisVector i.succ) * ι (standardBasisVector l.succ)) := by
        rw [h]; noncomm_ring
      _ = _ := by rw [gen_mul_gen_self]; noncomm_ring
  simp only [systemHS]
  rw [cliffordLift_lmul_mul_apply, cliffordLift_lmul_mul_apply, hp, hp,
    ← add_apply, ← map_add, ← map_add]
  split_ifs with hjk
  · subst hjk
    rw [gen_mul_gen_self, show (-1 + -1 : Cl) = (-2 : ℝ) • (1 : Cl) by
      rw [neg_smul, two_smul, neg_add], map_smul, cliffordLift_smul,
      smul_apply, cliffordLift_lmul_one_apply]
    norm_num
  · rw [ι_standardBasisVector_mul_comm ((Fin.succ_injective _).ne hjk), neg_add_cancel,
      map_zero, map_zero, zero_apply]

/-- `∑ⱼ Aⱼ ∑ₖ Aₖ cⱼₖ + ∑ⱼ cⱼⱼ = 0` for symmetric `c`. -/
private theorem sum_systemHS_add_trace (c : Fin m → Fin m → CliffordC m)
    (hc : ∀ j k, c j k = c k j) :
    ∑ j, systemHS m j (∑ k, systemHS m k (c j k)) + ∑ j, c j j = 0 := by
  set T := ∑ j, systemHS m j (∑ k, systemHS m k (c j k))
  have h1 : T = ∑ j, ∑ k, systemHS m j (systemHS m k (c j k)) := by simp only [T, map_sum]
  have h2 : T = ∑ j, ∑ k, systemHS m k (systemHS m j (c j k)) := by
    rw [h1, Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by rw [hc]
  have h3 : T + T = ∑ j, (-2 : ℂ) • c j j := by
    nth_rewrite 1 [h1]
    rw [h2, ← Finset.sum_add_distrib]
    simp only [← Finset.sum_add_distrib, systemHS_anticomm, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
  have h4 : (2 : ℂ) • (T + ∑ j, c j j) = 0 := by
    rw [smul_add, two_smul, h3, Finset.smul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun j _ => by rw [← add_smul]; norm_num
  exact (smul_eq_zero.1 h4).resolve_left two_ne_zero

/-- **The mollification is harmonic in the half space**: `Δ(ψ ⋆ F) = 0`. -/
theorem halfSpaceLaplacian_mollifyHS
    (hF : IsMonogenicHS F {q | a < q.2}) {ψ : 𝔼 → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) {q : 𝔼 × ℝ} (hq : a < q.2) :
    halfSpaceLaplacian (mollifyHS ψ F) q = 0 := by
  have hS := isOpen_halfSpace (m := m) a
  set e : Fin m → 𝔼 := fun j => EuclideanSpace.single j 1
  set ψ' : Fin m → 𝔼 → ℝ := fun j u => fderiv ℝ ψ u (e j)
  set c : Fin m → Fin m → CliffordC m :=
    fun j k => mollifyHS (fun u => fderiv ℝ (ψ' j) u (e k)) F q
  have hψ' : ∀ j, ContDiff ℝ ∞ (ψ' j) := fun j => contDiff_fderiv_apply hψ _
  have hψ'c : ∀ j, HasCompactSupport (ψ' j) := fun j => hψc.fderiv_apply (𝕜 := ℝ) _
  have hsymm : ∀ j k, c j k = c k j := fun j k => by
    simp only [c, ψ']
    congr 1
    funext u
    exact fderiv_fderiv_apply_comm hψ u (e j) (e k)
  have h0 : (fun p => fderiv ℝ (mollifyHS ψ F) p (0, 1)) =ᶠ[𝓝 q]
      fun p => ∑ j, systemHS m j (mollifyHS (ψ' j) F p) := by
    filter_upwards [hS.mem_nhds hq] with p hp
    rw [fderiv_mollifyHS_apply hF hψ hψc hp, one_smul]
    simp [mollifyHS_zero, ψ', e]
  have hT : HasFDerivAt (fun p => ∑ j, systemHS m j (mollifyHS (ψ' j) F p))
      (∑ j, ((systemHS m j).restrictScalars ℝ).comp (fderiv ℝ (mollifyHS (ψ' j) F) q)) q :=
    HasFDerivAt.fun_sum fun j _ => ((systemHS m j).restrictScalars ℝ).hasFDerivAt.comp q
      (differentiableAt_mollifyHS hF (hψ' j) (hψ'c j) hq).hasFDerivAt
  have hxx : fderiv ℝ (fun p => fderiv ℝ (mollifyHS ψ F) p (0, 1)) q (0, 1) =
      ∑ j, systemHS m j (∑ k, systemHS m k (c j k)) := by
    rw [h0.fderiv_eq, hT.fderiv]
    simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_restrictScalars']
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [fderiv_mollifyHS_apply hF (hψ' j) (hψ'c j) hq, one_smul]
    simp [mollifyHS_zero, c, e]
  have hjj : ∀ j, fderiv ℝ (fun p => fderiv ℝ (mollifyHS ψ F) p (e j, 0)) q (e j, 0) =
      c j j := fun j => by
    have h1 : (fun p => fderiv ℝ (mollifyHS ψ F) p (e j, 0)) =ᶠ[𝓝 q] mollifyHS (ψ' j) F := by
      filter_upwards [hS.mem_nhds hq] with p hp
      rw [fderiv_mollifyHS_apply hF hψ hψc hp, zero_smul, add_zero]
    rw [h1.fderiv_eq, fderiv_mollifyHS_apply hF (hψ' j) (hψ'c j) hq, zero_smul, add_zero]
  unfold halfSpaceLaplacian
  rw [hxx]
  simp only [e] at hjj
  simp only [hjj]
  exact sum_systemHS_add_trace c hsymm

/-! ## `Lᵖ` bounds -/

/-- **Hölder's inequality for the mollification**:
`|(ψ ⋆ F)(x̲, x₀)| ≤ ‖ψ‖_Q ‖F(·, x₀)‖_P`, `1/P + 1/Q = 1`. -/
theorem norm_mollifyHS_le {P Q : ℝ} (hPQ : P.HolderConjugate Q) {ψ : 𝔼 → ℝ}
    (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) {q : 𝔼 × ℝ}
    (hF : MemLp (fun x => F (x, q.2)) (ENNReal.ofReal P)) :
    ‖mollifyHS ψ F q‖ ≤ (eLpNorm ψ (ENNReal.ofReal Q) volume).toReal *
      (eLpNorm (fun x => F (x, q.2)) (ENNReal.ofReal P) volume).toReal := by
  set G : 𝔼 → CliffordC m := fun x => F (x, q.2)
  have hP := hPQ.pos
  have hQ := hPQ.symm.pos
  have hmp : MeasurePreserving (fun u : 𝔼 => q.1 - u) volume volume :=
    Measure.measurePreserving_sub_left volume q.1
  have hG' : MemLp (fun u => G (q.1 - u)) (ENNReal.ofReal P) := hF.comp_measurePreserving hmp
  have heq : ∀ u, F (q - (u, 0)) = G (q.1 - u) := fun u => congrArg F (Prod.ext rfl (sub_zero _))
  have hψL : MemLp ψ (ENNReal.ofReal Q) := hψ.memLp_of_hasCompactSupport hψc
  have e2 : eLpNorm G (ENNReal.ofReal P) volume =
      eLpNorm (fun u => G (q.1 - u)) (ENNReal.ofReal P) volume :=
    (eLpNorm_comp_measurePreserving hF.aestronglyMeasurable hmp).symm
  calc ‖mollifyHS ψ F q‖ ≤ ∫ u, ‖ψ u‖ * ‖G (q.1 - u)‖ := by
        unfold mollifyHS
        refine (norm_integral_le_integral_norm _).trans_eq ?_
        simp [norm_smul, heq]
    _ ≤ (∫ u, ‖ψ u‖ ^ Q) ^ (1 / Q) * (∫ u, ‖G (q.1 - u)‖ ^ P) ^ (1 / P) :=
        integral_mul_le_Lp_mul_Lq_of_nonneg hPQ.symm (ae_of_all _ fun _ => norm_nonneg _)
          (ae_of_all _ fun _ => norm_nonneg _) hψL.norm hG'.norm
    _ = _ := by
        rw [e2, hψL.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_pos.2 hQ).ne'
          ENNReal.ofReal_ne_top, hG'.eLpNorm_eq_integral_rpow_norm
          (ENNReal.ofReal_pos.2 hP).ne' ENNReal.ofReal_ne_top,
          ENNReal.toReal_ofReal hQ.le, ENNReal.toReal_ofReal hP.le,
          ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity),
          one_div, one_div]

private theorem continuous_slice (hF : IsMonogenicHS F {q | a < q.2}) {t : ℝ} (ht : a < t) :
    Continuous fun x : 𝔼 => F (x, t) :=
  hF.1.continuousOn.comp_continuous (continuous_id.prodMk continuous_const) fun _ => ht

private theorem continuous_mollifyHS_slice (hF : IsMonogenicHS F {q | a < q.2}) {ψ : 𝔼 → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) {t : ℝ} (ht : a < t) :
    Continuous fun x : 𝔼 => mollifyHS ψ F (x, t) :=
  continuous_iff_continuousAt.2 fun x =>
    ContinuousAt.comp (f := fun x : 𝔼 => (x, t))
      (differentiableAt_mollifyHS hF hψ hψc (q := (x, t)) ht).continuousAt
      (continuous_id.prodMk continuous_const).continuousAt

/-- **Young's inequality for the mollification**: `‖(ψ ⋆ F)(·, t)‖_p ≤ ‖ψ‖₁ ‖F(·, t)‖_p`,
`1 ≤ p < ∞`. -/
theorem eLpNorm_mollifyHS_le (hF : IsMonogenicHS F {q | a < q.2}) {ψ : 𝔼 → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ⊤)
    {t : ℝ} (ht : a < t) :
    eLpNorm (fun x => mollifyHS ψ F (x, t)) p volume ≤
      eLpNorm ψ 1 volume * eLpNorm (fun x => F (x, t)) p volume := by
  set G : 𝔼 → CliffordC m := fun x => F (x, t)
  have hG := continuous_slice hF ht
  have hp0 : p ≠ 0 := (lt_of_lt_of_le one_pos hp).ne'
  have hr : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hpt hp
  set r := p.toReal
  have hr0 : 0 < r := by linarith
  -- the pointwise bound
  have hpt' : ∀ x : 𝔼, ‖mollifyHS ψ F (x, t)‖ₑ ≤ ∫⁻ y, ‖G y‖ₑ * ‖ψ (x - y)‖ₑ := fun x => by
    refine (eNorm_integral_le_lintegral_eNorm _).trans_eq ?_
    rw [← lintegral_sub_left_eq_self (fun u => ‖ψ u • F ((x, t) - (u, 0))‖ₑ) x]
    refine lintegral_congr fun y => ?_
    simp [G, eNorm_smul, mul_comm]
  have hY := lintegral_convolution_rpow_le (μ := volume) hG.measurable.eNorm.aemeasurable
    hψ.continuous.measurable.eNorm.aemeasurable hr le_rfl le_rfl hr (by ring)
  rw [div_self hr0.ne', ENNReal.rpow_one, div_one] at hY
  simp only [ENNReal.rpow_one] at hY
  have hle : ∫⁻ x, ‖mollifyHS ψ F (x, t)‖ₑ ^ r ≤
      (∫⁻ y, ‖G y‖ₑ ^ r) * (∫⁻ y, ‖ψ y‖ₑ) ^ r :=
    (lintegral_mono fun x => ENNReal.rpow_le_rpow (hpt' x) hr0.le).trans hY
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt
      (continuous_mollifyHS_slice hF hψ hψc ht).aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt hG.aestronglyMeasurable,
    eLpNorm_one_eq_lintegral_eNorm hψ.continuous.aestronglyMeasurable]
  calc (∫⁻ x, ‖mollifyHS ψ F (x, t)‖ₑ ^ r) ^ (1 / r)
      ≤ ((∫⁻ y, ‖G y‖ₑ ^ r) * (∫⁻ y, ‖ψ y‖ₑ) ^ r) ^ (1 / r) :=
        ENNReal.rpow_le_rpow hle (by positivity)
    _ = (∫⁻ y, ‖ψ y‖ₑ) * (∫⁻ y, ‖G y‖ₑ ^ r) ^ (1 / r) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), one_div,
          ENNReal.rpow_rpow_inv hr0.ne', mul_comm]

/-- **The slices of the mollification are in `Lᵖ`** when those of `F` are, `1 ≤ p < ∞`. -/
theorem memLp_mollifyHS (hF : IsMonogenicHS F {q | a < q.2}) {ψ : 𝔼 → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ⊤)
    {t : ℝ} (ht : a < t) (hFt : MemLp (fun x => F (x, t)) p) :
    MemLp (fun x => mollifyHS ψ F (x, t)) p :=
  (eLpNorm_mollifyHS_le hF hψ hψc hp hpt ht).trans_lt (ENNReal.mul_lt_top
    (hψ.continuous.memLp_of_hasCompactSupport hψc).eLpNorm_lt_top hFt.eLpNorm_lt_top)

end CliffordAnalysis
