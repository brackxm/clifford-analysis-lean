/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Distribution.SignumFourierTransform

/-!
# Products and convolutions of tempered distributions with values in `ℂ ⊗ ℝ_{0,m}`

[Bra24b, §2, pp. 7–8, and §7]. Distributions cannot be multiplied in general; [Bra24b] defines
`S · T = F[F⁻¹[S] ∗ F⁻¹[T]]` "whenever the Fourier transforms and the convolution involved do
exist". Here, as in `ClassicalAnalysis/DistributionTheory/TemperedProduct.lean` and
`ClassicalAnalysis/DistributionTheory/AlgebraValuedConvolution.lean`, the product is the genuine
one, read in the coordinates `P_I`, `Q_J` of Chevalley's basis `e_I` of `ℂ ⊗ ℝ_{0,m}`
(`complexCliffordBasisC`): `ℓ(P · Q) = ∑_{I,J} ℓ(e_Ie_J) P_I · Q_J` for every functional `ℓ`, each
`P_I · Q_J` a product of functions or with a smooth factor of temperate growth (`IsProductD`); the
convolution `S ∗ T = W` is genuine when `F[W] = F[S] · F[T]` is (`IsConvolutionD`). Both are unique.

* `IsFunctionD` — `T` is the `ℂ ⊗ ℝ_{0,m}`-valued function `p`, through every `ℓ`;
  `isProductD_of_isFunctionD`, `isProductD_of_isFunctionD_bounded`, `IsProductD.isFunctionD`;
* `isProductD_oneD` — **[Bra24b, Example 3]** `1 · T = T`; `isProductD_vecMulD_oneD` — `y · T = yT`;
  the products of the functions `ξ = U_0`, `y = U_1`, `ρ = T_1`: `ξ · ξ = −1`, `iξ · iξ = 1`
  (**Example 4**), `ξ · 1 = ξ`, `ξ · y = y · ξ = −ρ`, `ρ · ρ = r²`, `iξ · 2πiy = 2πρ`;
* `hilbertKernelD` — the Hilbert kernel `H = −Γ((m + 1)/2)/π^{(m+1)/2} U_{−m}`;
  `fourierD_hilbertKernelD` (`F[H] = iξ`), `isConvolutionD_hilbertKernelD` (**(7)** `H ∗ H = δ`);
* `isConvolutionD_deltaD` (`δ ∗ T = T`), `isConvolutionD_diracD_deltaD` (`∂δ ∗ T = ∂T`, p. 8),
  `isConvolutionD_fourierInvD_vecMulD` (`F⁻¹[x · T] = F⁻¹[x] ∗ F⁻¹[T]`);
* `diracD_hilbertKernelD`, `rightDiracD_hilbertKernelD` — `∂H = H∂ = −Γ((m + 1)/2)/π^{(m+1)/2}
  T_{−m−1}`, with `F[H∂] = 2πρ`, `H ∗ ∂δ = H∂` and `H∂ ∗ H∂ = −Δδ` (`(−Δ)^{1/2}`, p. 6 (iv));
  `not_exists_isConvolutionD_hilbertDirac_inv_printed` — the printed `(−Δ)^{−1/2}` of p. 23 fails;
  `not_isProductD_I_distU_zero_two_pi_vecMulD_printed` — the printed `2πy F[T]` of p. 24 fails.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open scoped Distributions SchwartzMap FourierTransform Pointwise

namespace CliffordAnalysis

open ClassicalAnalysis MeasureTheory

variable {m : ℕ}

set_option hygiene false in
local notation "𝔼" => EuclideanSpace ℝ (Fin m)

/-! ## Genuine products and convolutions -/

/-- **The genuine product `C = A · B` of extensions**, in the coordinates of `e_I`:
`ℓ(C) = ∑_{I,J} ℓ(e_Ie_J) A_I · B_J` for every `ℓ`, a genuine product of scalar tempered
distributions (`IsTemperedProductSum`). -/
def IsProductT (A B C : CliffordTempered m) : Prop :=
  ∀ ℓ : Module.Dual ℂ (ComplexClifford m),
    IsTemperedProductSum (V := 𝔼) (ι := Finset (Fin m) × Finset (Fin m))
      (fun I => ℓ (complexCliffordBasisC m I.1 * complexCliffordBasisC m I.2) •
        A ((complexCliffordBasisC m).coord I.1))
      (fun I => B ((complexCliffordBasisC m).coord I.2)) (C ℓ)

/-- **The genuine product `R = P · Q`** of tempered distributions with values in `ℂ ⊗ ℝ_{0,m}`. -/
def IsProductD (P Q R : CliffordDist m) : Prop :=
  IsTemperedD P ∧ IsTemperedD Q ∧ IsTemperedD R ∧ IsProductT (extendT P) (extendT Q) (extendT R)

/-- **The genuine convolution `W = S ∗ T`**: `F[W] = F[S] · F[T]` as a genuine product. -/
def IsConvolutionD (S T W : CliffordDist m) : Prop :=
  IsTemperedD S ∧ IsTemperedD T ∧ IsTemperedD W ∧ IsProductD (fourierD S) (fourierD T) (fourierD W)

/-- `ℓ(xy) = ∑_{I,J} x_I y_J ℓ(e_Ie_J)` in the coordinates of `e_I`. -/
theorem dual_mul_eq_sum_complexCliffordBasisC (ℓ : Module.Dual ℂ (ComplexClifford m))
    (x y : ComplexClifford m) :
    ℓ (x * y) = ∑ I : Finset (Fin m) × Finset (Fin m),
      (complexCliffordBasisC m).coord I.1 x * (complexCliffordBasisC m).coord I.2 y *
        ℓ (complexCliffordBasisC m I.1 * complexCliffordBasisC m I.2) := by
  set bs := complexCliffordBasisC m
  conv_lhs => rw [← bs.sum_repr x, ← bs.sum_repr y]
  rw [Finset.sum_mul_sum, map_sum, ← Finset.univ_product_univ, Finset.sum_product]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [smul_mul_smul_comm, map_smul, smul_eq_mul, Module.Basis.coord_apply,
    Module.Basis.coord_apply]

/-- `ℓ ∘ (a·) = ∑_{I,J} ℓ(e_Ie_J) a_I e_J^*`. -/
theorem dualMulLeft_eq_sum (a : ComplexClifford m) (ℓ : Module.Dual ℂ (ComplexClifford m)) :
    dualMulLeft a ℓ = ∑ I : Finset (Fin m) × Finset (Fin m),
      (ℓ (complexCliffordBasisC m I.1 * complexCliffordBasisC m I.2) *
        (complexCliffordBasisC m).coord I.1 a) • (complexCliffordBasisC m).coord I.2 := by
  refine LinearMap.ext fun y => ?_
  change ℓ (a * y) = _
  rw [dual_mul_eq_sum_complexCliffordBasisC, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun I _ => by rw [LinearMap.smul_apply, smul_eq_mul]; ring

/-- `ℓ ∘ (·a) = ∑_{I,J} ℓ(e_Ie_J) a_J e_I^*`. -/
theorem dualMulRight_eq_sum (a : ComplexClifford m) (ℓ : Module.Dual ℂ (ComplexClifford m)) :
    dualMulRight a ℓ = ∑ I : Finset (Fin m) × Finset (Fin m),
      (ℓ (complexCliffordBasisC m I.1 * complexCliffordBasisC m I.2) *
        (complexCliffordBasisC m).coord I.2 a) • (complexCliffordBasisC m).coord I.1 := by
  refine LinearMap.ext fun y => ?_
  change ℓ (y * a) = _
  rw [dual_mul_eq_sum_complexCliffordBasisC, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun I _ => by rw [LinearMap.smul_apply, smul_eq_mul]; ring

theorem extendT_smul {T : CliffordDist m} (hT : IsTemperedD T) (c : ℂ) :
    extendT (c • T) = c • extendT T := by
  conv_lhs => rw [← restrictT_extendT hT, ← map_smul]
  exact extendT_restrictT _

/-- **The genuine product is unique.** -/
theorem IsProductD.unique {P Q R R' : CliffordDist m} (h : IsProductD P Q R)
    (h' : IsProductD P Q R') : R = R' := by
  obtain ⟨-, -, hR, h⟩ := h
  obtain ⟨-, -, hR', h'⟩ := h'
  have e : extendT R = extendT R' := LinearMap.ext fun ℓ => (h ℓ).unique (h' ℓ)
  rw [← restrictT_extendT hR, ← restrictT_extendT hR', e]

/-- **The genuine convolution is unique.** -/
theorem IsConvolutionD.unique {S T W W' : CliffordDist m} (h : IsConvolutionD S T W)
    (h' : IsConvolutionD S T W') : W = W' := by
  rw [← fourierInvD_fourierD h.2.2.1, ← fourierInvD_fourierD h'.2.2.1, h.2.2.2.unique h'.2.2.2]

theorem IsProductD.smul_left {P Q R : CliffordDist m} (h : IsProductD P Q R) (c : ℂ) :
    IsProductD (c • P) Q (c • R) := by
  obtain ⟨hP, hQ, hR, h⟩ := h
  refine ⟨hP.smul c, hQ, hR.smul c, fun ℓ => ?_⟩
  rw [extendT_smul hP, extendT_smul hR]
  convert (h ℓ).smul_left c using 2 with I
  rw [LinearMap.smul_apply, smul_comm]

theorem IsProductD.smul_right {P Q R : CliffordDist m} (h : IsProductD P Q R) (c : ℂ) :
    IsProductD P (c • Q) (c • R) := by
  obtain ⟨hP, hQ, hR, h⟩ := h
  refine ⟨hP, hQ.smul c, hR.smul c, fun ℓ => ?_⟩
  rw [extendT_smul hQ, extendT_smul hR]
  exact (h ℓ).smul_right c

theorem IsConvolutionD.smul_left {S T W : CliffordDist m} (h : IsConvolutionD S T W) (c : ℂ) :
    IsConvolutionD (c • S) T (c • W) := by
  obtain ⟨hS, hT, hW, h⟩ := h
  refine ⟨hS.smul c, hT, hW.smul c, ?_⟩
  rw [fourierD_smul hS, fourierD_smul hW]
  exact h.smul_left c

/-! ## Functions -/

/-- **`T` is the `ℂ ⊗ ℝ_{0,m}`-valued function `p`**: `T` is tempered and `ℓ(T)` is the function
`ℓ ∘ p` for every `ℓ`. -/
def IsFunctionD (T : CliffordDist m) (p : 𝔼 → ComplexClifford m) : Prop :=
  IsTemperedD T ∧
    ∀ ℓ : Module.Dual ℂ (ComplexClifford m), IsFunctionDist (extendT T ℓ) (fun x => ℓ (p x))

theorem IsFunctionD.congr_ae {T : CliffordDist m} {p p' : 𝔼 → ComplexClifford m}
    (h : IsFunctionD T p) (hp : p =ᵐ[volume] p') : IsFunctionD T p' :=
  ⟨h.1, fun ℓ => (h.2 ℓ).congr_ae (by filter_upwards [hp] with x hx; rw [hx])⟩

theorem IsFunctionD.smul {T : CliffordDist m} {p : 𝔼 → ComplexClifford m} (h : IsFunctionD T p)
    (c : ℂ) : IsFunctionD (c • T) (fun x => c • p x) :=
  ⟨h.1.smul c, fun ℓ => by
    rw [extendT_smul h.1, LinearMap.smul_apply]
    simpa only [map_smul, smul_eq_mul] using (h.2 ℓ).smul c⟩

theorem IsFunctionD.neg {T : CliffordDist m} {p : 𝔼 → ComplexClifford m} (h : IsFunctionD T p) :
    IsFunctionD (-T) (fun x => -p x) := by
  simpa only [neg_one_smul] using h.smul (-1)

/-- **A product of functions is genuine** when the products of their coordinates are integrable
against every Schwartz function. -/
theorem isProductD_of_isFunctionD {P Q R : CliffordDist m} {p q : 𝔼 → ComplexClifford m}
    (hP : IsFunctionD P p) (hQ : IsFunctionD Q q) (hR : IsFunctionD R (fun x => p x * q x))
    (hi : ∀ (I J : Finset (Fin m)) (φ : 𝓢(𝔼, ℂ)), Integrable (fun x =>
      (complexCliffordBasisC m).coord I (p x) * (complexCliffordBasisC m).coord J (q x) * φ x)) :
    IsProductD P Q R := by
  set b := complexCliffordBasisC m
  refine ⟨hP.1, hQ.1, hR.1, fun ℓ => isTemperedProductSum_of_functions
    (p := fun I x => ℓ (b I.1 * b I.2) * b.coord I.1 (p x)) (q := fun I x => b.coord I.2 (q x))
    (fun I => (hP.2 _).smul _) (fun I => hQ.2 _) (fun I φ => ?_) ?_⟩
  · simpa only [mul_assoc] using (hi I.1 I.2 φ).const_mul (ℓ (b I.1 * b I.2))
  · refine (hR.2 ℓ).congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    rw [dual_mul_eq_sum_complexCliffordBasisC]
    exact Finset.sum_congr rfl fun I _ => by ring

/-- **A product with a bounded measurable function is genuine.** -/
theorem isProductD_of_isFunctionD_bounded {P Q R : CliffordDist m} {p q : 𝔼 → ComplexClifford m}
    (hP : IsFunctionD P p) (hQ : IsFunctionD Q q) (hR : IsFunctionD R (fun x => p x * q x))
    (hpm : ∀ ℓ : Module.Dual ℂ (ComplexClifford m), AEStronglyMeasurable (fun x => ℓ (p x)))
    (hpb : ∀ ℓ : Module.Dual ℂ (ComplexClifford m), ∃ C, ∀ x, ‖ℓ (p x)‖ ≤ C) :
    IsProductD P Q R := by
  refine isProductD_of_isFunctionD hP hQ hR fun I J φ => ?_
  obtain ⟨C, hC⟩ := hpb ((complexCliffordBasisC m).coord I)
  simpa only [mul_assoc] using ((hQ.2 ((complexCliffordBasisC m).coord J)).integrable φ).bdd_mul
    (hpm _) (Filter.Eventually.of_forall hC)

/-- **A genuine product of functions is the function `pq`.** -/
theorem IsProductD.isFunctionD {P Q R : CliffordDist m} {p q : 𝔼 → ComplexClifford m}
    (h : IsProductD P Q R) (hP : IsFunctionD P p) (hQ : IsFunctionD Q q) :
    IsFunctionD R (fun x => p x * q x) := by
  obtain ⟨-, -, hR, h⟩ := h
  refine ⟨hR, fun ℓ => ?_⟩
  set b := complexCliffordBasisC m
  have hsum : (fun x => ℓ (p x * q x)) =
      fun x => ∑ I : Finset (Fin m) × Finset (Fin m),
        ℓ (b I.1 * b I.2) * b.coord I.1 (p x) * b.coord I.2 (q x) :=
    funext fun x => by
      rw [dual_mul_eq_sum_complexCliffordBasisC]
      exact Finset.sum_congr rfl fun I _ => by ring
  rw [hsum]
  have hPI : ∀ I : Finset (Fin m) × Finset (Fin m),
      IsFunctionDist (ℓ (b I.1 * b I.2) • extendT P (b.coord I.1))
        (fun x => ℓ (b I.1 * b I.2) * b.coord I.1 (p x)) := fun I => (hP.2 _).smul _
  have hQI : ∀ I : Finset (Fin m) × Finset (Fin m),
      IsFunctionDist (extendT Q (b.coord I.2)) (fun x => b.coord I.2 (q x)) := fun I => hQ.2 _
  rcases h ℓ with ⟨p', q', hp', hq', -, hR'⟩ | ⟨p', hp', hR'⟩ | ⟨q', hq', hR'⟩
  · refine hR'.congr_ae ?_
    filter_upwards [ae_all_iff.2 fun I => (hp' I).ae_eq (hPI I),
      ae_all_iff.2 fun I => (hq' I).ae_eq (hQI I)] with x hx hy
    exact Finset.sum_congr rfl fun I _ => by rw [hx I, hy I]
  · rw [hR']
    refine (IsFunctionDist.sum Finset.univ fun I _ =>
      (hQI I).smulLeftCLM (hp' I).1).congr_ae ?_
    filter_upwards [ae_all_iff.2 fun I => (hp' I).2.ae_eq (hPI I)] with x hx
    exact Finset.sum_congr rfl fun I _ => by rw [hx I]
  · rw [hR']
    refine (IsFunctionDist.sum Finset.univ fun I _ =>
      (hPI I).smulLeftCLM (hq' I).1).congr_ae ?_
    filter_upwards [ae_all_iff.2 fun I => (hq' I).2.ae_eq (hQI I)] with x hx
    exact Finset.sum_congr rfl fun I _ => by rw [hx I]; ring

/-- `1` is the constant function. -/
theorem isFunctionD_oneD : IsFunctionD (oneD m) (fun _ => 1) := by
  refine ⟨isTemperedD_oneD, fun ℓ => ?_⟩
  rw [oneD, extendT_restrictT, ofCoordT_apply]
  exact (isFunctionDist_volume_one.smul (ℓ 1)).congr_ae
    (Filter.Eventually.of_forall fun _ => mul_one _)

/-- **`ξ = U_0` is the function `x/|x| = ∑ⱼ (xⱼ/|x|) eⱼ`.** -/
theorem isFunctionD_distU_zero (hm : 0 < m) :
    IsFunctionD (distU m 0) (fun x => ∑ j, ((x j / ‖x‖ : ℝ) : ℂ) • cliffordE j) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h0 : -(Module.finrank ℝ 𝔼 : ℝ) < (0 : ℂ).re := by simp [hm']
  have hN : radialNormalizer 𝔼 (0 + 1) ≠ 0 :=
    radialNormalizer_ne_zero_of_re_pos (by simp; positivity)
  rw [← restrictT_tempU hm (ClassicalAnalysis.ne_neg_natCast_sub_two_mul_sub_one (by simp; linarith))]
  refine ⟨isTemperedD_restrictT _, fun ℓ => ?_⟩
  rw [extendT_restrictT, tempU, LinearMap.sum_apply]
  simp only [ofCoordT_apply]
  refine (IsFunctionDist.sum Finset.univ fun j _ => (((isFunctionDist_uStar
    (EuclideanSpace.single j (1 : ℝ)) h0).smul _).smul _)).congr_ae
    (Filter.Eventually.of_forall fun x => ?_)
  simp only [map_sum, map_smul, smul_eq_mul, Complex.cpow_zero, one_mul,
    inv_mul_cancel_left₀ hN, EuclideanSpace.inner_single_right]
  exact Finset.sum_congr rfl fun j _ => by simp [mul_comm]

/-- **`y = y·1 = U_1` is the function `∑ⱼ yⱼeⱼ`.** -/
theorem isFunctionD_vecMulD_oneD (hm : 0 < m) :
    IsFunctionD (vecMulD (oneD m)) (fun x => ∑ j, ((x j : ℝ) : ℂ) • cliffordE j) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h1 : -(Module.finrank ℝ 𝔼 : ℝ) < (1 : ℂ).re := by simp; linarith
  rw [← distT_zero_eq_oneD hm, vecMulD_distT, zero_add,
    ← restrictT_tempU hm (ClassicalAnalysis.ne_neg_natCast_sub_two_mul_sub_one (by simp; linarith))]
  have hN : radialNormalizer 𝔼 (1 + 1) ≠ 0 :=
    radialNormalizer_ne_zero_of_re_pos (by simp; positivity)
  refine ⟨isTemperedD_restrictT _, fun ℓ => ?_⟩
  rw [extendT_restrictT, tempU, LinearMap.sum_apply]
  simp only [ofCoordT_apply]
  refine (IsFunctionDist.sum Finset.univ fun j _ => (((isFunctionDist_uStar
    (EuclideanSpace.single j (1 : ℝ)) h1).smul _).smul _)).congr_ae ?_
  have : Nontrivial 𝔼 := Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hm)
  filter_upwards [MeasureTheory.Measure.ae_ne volume 0] with x hx
  have hn : (‖x‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hx
  simp only [map_sum, map_smul, smul_eq_mul, Complex.cpow_one, inv_mul_cancel_left₀ hN,
    EuclideanSpace.inner_single_right]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [one_mul, conj_trivial]
  push_cast
  field_simp

/-- **`ρ = T_1` is the function `|y|`.** -/
theorem isFunctionD_distT_one (hm : 0 < m) :
    IsFunctionD (distT m 1) (fun x => ((‖x‖ : ℝ) : ℂ) • (1 : ComplexClifford m)) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h1 : -(Module.finrank ℝ 𝔼 : ℝ) < (1 : ℂ).re := by simp; linarith
  have hN : radialNormalizer 𝔼 1 ≠ 0 :=
    radialNormalizer_ne_zero_of_re_pos (by simp; positivity)
  rw [← restrictT_tempT hm (ClassicalAnalysis.ne_neg_natCast_sub_two_mul (by simp; linarith))]
  refine ⟨isTemperedD_restrictT _, fun ℓ => ?_⟩
  rw [extendT_restrictT, tempT, ofCoordT_apply]
  refine (((isFunctionDist_tStar h1).smul _).smul _).congr_ae
    (Filter.Eventually.of_forall fun x => ?_)
  simp only [map_smul, smul_eq_mul, Complex.cpow_one, inv_mul_cancel_left₀ hN]
  ring

/-- **`r² = r²·1` is the function `|y|²`.** -/
theorem isFunctionD_normSqMulD_oneD (hm : 0 < m) :
    IsFunctionD (normSqMulD (oneD m)) (fun x => ((‖x‖ ^ 2 : ℝ) : ℂ) • (1 : ComplexClifford m)) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h2 : -(Module.finrank ℝ 𝔼 : ℝ) < (2 : ℂ).re := by simp; linarith
  have hN : radialNormalizer 𝔼 2 ≠ 0 :=
    radialNormalizer_ne_zero_of_re_pos (by simp; positivity)
  rw [← distT_zero_eq_oneD hm, normSqMulD_distT, zero_add,
    ← restrictT_tempT hm (ClassicalAnalysis.ne_neg_natCast_sub_two_mul (by simp; linarith))]
  refine ⟨isTemperedD_restrictT _, fun ℓ => ?_⟩
  rw [extendT_restrictT, tempT, ofCoordT_apply]
  refine (((isFunctionDist_tStar h2).smul _).smul _).congr_ae
    (Filter.Eventually.of_forall fun x => ?_)
  simp only [map_smul, smul_eq_mul, Complex.cpow_ofNat, inv_mul_cancel_left₀ hN]
  push_cast
  ring

/-! ## Products with smooth factors: [Bra24b, Example 3], p. 8 -/

/-- **A product with a smooth left factor** `∑ₖ gₖaₖ`, `gₖ` of temperate growth:
`ℓ(C) = ∑ₖ gₖ · ℓ(aₖB)`. -/
theorem isProductT_of_smooth_left {κ : Type*} [Fintype κ] {g : κ → 𝔼 → ℂ} {G : κ → 𝓢'(𝔼, ℂ)}
    (a : κ → ComplexClifford m) (hg : ∀ k, (g k).HasTemperateGrowth)
    (hG : ∀ k, IsFunctionDist (G k) (g k)) {A B C : CliffordTempered m}
    (hA : ∀ ℓ, A ℓ = ∑ k, ℓ (a k) • G k)
    (hC : ∀ ℓ, C ℓ = ∑ k, TemperedDistribution.smulLeftCLM ℂ (g k) (B (dualMulLeft (a k) ℓ))) :
    IsProductT A B C := by
  intro ℓ
  set b := complexCliffordBasisC m
  have hp : ∀ I : Finset (Fin m) × Finset (Fin m),
      (fun x => ℓ (b I.1 * b I.2) * ∑ k, b.coord I.1 (a k) * g k x).HasTemperateGrowth :=
    fun I => (Function.HasTemperateGrowth.const _).mul (Function.HasTemperateGrowth.sum fun k _ =>
      (Function.HasTemperateGrowth.const _).mul (hg k))
  have e : ∀ I : Finset (Fin m) × Finset (Fin m),
      TemperedDistribution.smulLeftCLM ℂ
        (fun x => ℓ (b I.1 * b I.2) * ∑ k, b.coord I.1 (a k) * g k x) (B (b.coord I.2)) =
      ∑ k, (ℓ (b I.1 * b I.2) * b.coord I.1 (a k)) •
        TemperedDistribution.smulLeftCLM ℂ (g k) (B (b.coord I.2)) := fun I => by
    have hf : (fun x => ℓ (b I.1 * b I.2) * ∑ k, b.coord I.1 (a k) * g k x) =
        fun x => ∑ k, (ℓ (b I.1 * b I.2) * b.coord I.1 (a k)) * g k x :=
      funext fun x => by rw [Finset.mul_sum]; simp only [mul_assoc]
    have hg' : ∀ k ∈ Finset.univ,
        (fun x => (ℓ (b I.1 * b I.2) * b.coord I.1 (a k)) * g k x).HasTemperateGrowth :=
      fun k _ => (Function.HasTemperateGrowth.const _).mul (hg k)
    rw [hf, TemperedDistribution.smulLeftCLM_sum hg', sum_apply]
    exact Finset.sum_congr rfl fun k _ => smulLeftCLM_const_mul _ (hg k) _
  refine Or.inr (Or.inl ⟨fun I x => ℓ (b I.1 * b I.2) * ∑ k, b.coord I.1 (a k) * g k x,
    fun I => ⟨hp I, ?_⟩, ?_⟩)
  · dsimp only
    rw [hA]
    exact (IsFunctionDist.sum Finset.univ fun k _ => (hG k).smul _).smul _
  · simp only [e]
    rw [hC]
    simp only [dualMulLeft_eq_sum, map_sum, map_smul]
    exact Finset.sum_comm

/-- **A product with a smooth right factor** `∑ₖ gₖaₖ`, `gₖ` of temperate growth:
`ℓ(C) = ∑ₖ gₖ · ℓ(Aaₖ)`. -/
theorem isProductT_of_smooth_right {κ : Type*} [Fintype κ] {g : κ → 𝔼 → ℂ} {G : κ → 𝓢'(𝔼, ℂ)}
    (a : κ → ComplexClifford m) (hg : ∀ k, (g k).HasTemperateGrowth)
    (hG : ∀ k, IsFunctionDist (G k) (g k)) {A B C : CliffordTempered m}
    (hB : ∀ ℓ, B ℓ = ∑ k, ℓ (a k) • G k)
    (hC : ∀ ℓ, C ℓ = ∑ k, TemperedDistribution.smulLeftCLM ℂ (g k) (A (dualMulRight (a k) ℓ))) :
    IsProductT A B C := by
  intro ℓ
  set b := complexCliffordBasisC m
  have hq : ∀ I : Finset (Fin m) × Finset (Fin m),
      (fun x => ∑ k, b.coord I.2 (a k) * g k x).HasTemperateGrowth :=
    fun I => Function.HasTemperateGrowth.sum fun k _ =>
      (Function.HasTemperateGrowth.const _).mul (hg k)
  have e : ∀ I : Finset (Fin m) × Finset (Fin m),
      TemperedDistribution.smulLeftCLM ℂ (fun x => ∑ k, b.coord I.2 (a k) * g k x)
        (ℓ (b I.1 * b I.2) • A (b.coord I.1)) =
      ∑ k, (ℓ (b I.1 * b I.2) * b.coord I.2 (a k)) •
        TemperedDistribution.smulLeftCLM ℂ (g k) (A (b.coord I.1)) := fun I => by
    have hg' : ∀ k ∈ Finset.univ,
        (fun x => b.coord I.2 (a k) * g k x).HasTemperateGrowth :=
      fun k _ => (Function.HasTemperateGrowth.const _).mul (hg k)
    rw [TemperedDistribution.smulLeftCLM_sum hg', sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [smulLeftCLM_const_mul _ (hg k), map_smul, smul_smul, mul_comm]
  refine Or.inr (Or.inr ⟨fun I x => ∑ k, b.coord I.2 (a k) * g k x,
    fun I => ⟨hq I, ?_⟩, ?_⟩)
  · dsimp only
    rw [hB]
    exact IsFunctionDist.sum Finset.univ fun k _ => (hG k).smul _
  · simp only [e]
    rw [hC]
    simp only [dualMulRight_eq_sum, map_sum, map_smul]
    exact Finset.sum_comm

theorem dualMulLeft_one (ℓ : Module.Dual ℂ (ComplexClifford m)) : dualMulLeft 1 ℓ = ℓ :=
  LinearMap.ext fun y => by change ℓ (1 * y) = ℓ y; rw [one_mul]

theorem dualMulRight_one (ℓ : Module.Dual ℂ (ComplexClifford m)) : dualMulRight 1 ℓ = ℓ :=
  LinearMap.ext fun y => by change ℓ (y * 1) = ℓ y; rw [mul_one]

theorem extendT_oneD_apply (ℓ : Module.Dual ℂ (ComplexClifford m)) :
    extendT (oneD m) ℓ = ℓ 1 • (volume.toTemperedDistribution : 𝓢'(𝔼, ℂ)) := by
  rw [oneD, extendT_restrictT, ofCoordT_apply]

theorem extendT_vecMulD {T : CliffordDist m} (hT : IsTemperedD T) :
    extendT (vecMulD T) = ∑ j, lmulT (cliffordE j) (coordMulT j (extendT T)) := by
  rw [show vecMulD T = restrictT (∑ j, lmulT (cliffordE j) (coordMulT j (extendT T))) by
    rw [map_sum, vecMulD_apply]
    simp only [restrictT_lmulT, restrictT_coordMulT, restrictT_extendT hT]]
  exact extendT_restrictT _

/-- **[Bra24b, Example 3]**: `1 · T = T` for every tempered `T`. -/
theorem isProductD_oneD {T : CliffordDist m} (hT : IsTemperedD T) : IsProductD (oneD m) T T := by
  refine ⟨isTemperedD_oneD, hT, hT, isProductT_of_smooth_left (κ := Unit) (g := fun _ _ => 1)
    (G := fun _ => volume.toTemperedDistribution) (fun _ => 1)
    (fun _ => Function.HasTemperateGrowth.const 1) (fun _ => isFunctionDist_volume_one)
    (fun ℓ => ?_) (fun ℓ => ?_)⟩
  · rw [extendT_oneD_apply, Fintype.sum_unique]
  · rw [Fintype.sum_unique, TemperedDistribution.smulLeftCLM_const, one_smul, dualMulLeft_one]

/-- `T · 1 = T` for every tempered `T`. -/
theorem isProductD_oneD_right {T : CliffordDist m} (hT : IsTemperedD T) :
    IsProductD T (oneD m) T := by
  refine ⟨hT, isTemperedD_oneD, hT, isProductT_of_smooth_right (κ := Unit) (g := fun _ _ => 1)
    (G := fun _ => volume.toTemperedDistribution) (fun _ => 1)
    (fun _ => Function.HasTemperateGrowth.const 1) (fun _ => isFunctionDist_volume_one)
    (fun ℓ => ?_) (fun ℓ => ?_)⟩
  · rw [extendT_oneD_apply, Fintype.sum_unique]
  · rw [Fintype.sum_unique, TemperedDistribution.smulLeftCLM_const, one_smul, dualMulRight_one]

/-- **`y · T = yT`**: the product by the smooth function `y` is the multiplication by `y`. -/
theorem isProductD_vecMulD_oneD {T : CliffordDist m} (hT : IsTemperedD T) :
    IsProductD (vecMulD (oneD m)) T (vecMulD T) := by
  refine ⟨isTemperedD_oneD.vecMulD, hT, hT.vecMulD, isProductT_of_smooth_left
    (g := fun j x => ((inner ℝ x (EuclideanSpace.single j (1 : ℝ)) : ℝ) : ℂ))
    (G := fun j => innerCoordMul 𝔼 (EuclideanSpace.single j (1 : ℝ))
      volume.toTemperedDistribution) cliffordE (fun j => hasTemperateGrowth_ofReal_inner _)
    (fun j => ?_) (fun ℓ => ?_) (fun ℓ => ?_)⟩
  · exact (isFunctionDist_volume_one.smulLeftCLM (hasTemperateGrowth_ofReal_inner _)).congr_ae
      (Filter.Eventually.of_forall fun x => mul_one _)
  · rw [extendT_vecMulD isTemperedD_oneD, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    change innerCoordMul 𝔼 _ (extendT (oneD m) (dualMulLeft (cliffordE j) ℓ)) = _
    rw [extendT_oneD_apply, map_smul]
    congr 1
    change ℓ (cliffordE j * 1) = _
    rw [mul_one]
  · rw [extendT_vecMulD hT, LinearMap.sum_apply]
    rfl

/-! ## Products of the functions `ξ`, `y`, `ρ` -/

/-- `(∑ⱼ cⱼeⱼ)(∑ₖ dₖeₖ) = −∑ⱼ cⱼdⱼ` when `cⱼdₖ = cₖdⱼ`. -/
theorem sum_smul_cliffordE_mul_sum {c d : Fin m → ℂ} (h : ∀ j k, c j * d k = c k * d j) :
    (∑ j, c j • cliffordE j) * (∑ k, d k • cliffordE k) =
      -(∑ j, c j * d j) • (1 : ComplexClifford m) := by
  rw [Finset.sum_mul_sum]
  simp only [smul_mul_smul_comm]
  exact sum_smul_cliffordE_mul_symm (c := fun j k => c j * d k) h

/-- The coordinates of `ξ = x/|x|` are measurable. -/
theorem aestronglyMeasurable_dual_distU_zero_fun (ℓ : Module.Dual ℂ (ComplexClifford m)) :
    AEStronglyMeasurable (fun x : 𝔼 => ℓ (∑ j, ((x j / ‖x‖ : ℝ) : ℂ) • cliffordE j)) := by
  have e : (fun x : 𝔼 => ℓ (∑ j, ((x j / ‖x‖ : ℝ) : ℂ) • cliffordE j)) =
      fun x => ∑ j, ((x j / ‖x‖ : ℝ) : ℂ) * ℓ (cliffordE j) :=
    funext fun x => by simp only [map_sum, map_smul, smul_eq_mul]
  rw [e]
  refine (Finset.measurable_sum _ fun j _ => ?_).aestronglyMeasurable
  exact (Complex.measurable_ofReal.comp
    ((EuclideanSpace.proj j : 𝔼 →L[ℝ] ℝ).continuous.measurable.div measurable_norm)).mul_const _

/-- The coordinates of `ξ = x/|x|` are bounded. -/
theorem exists_norm_dual_distU_zero_fun_le (ℓ : Module.Dual ℂ (ComplexClifford m)) :
    ∃ C, ∀ x : 𝔼, ‖ℓ (∑ j, ((x j / ‖x‖ : ℝ) : ℂ) • cliffordE j)‖ ≤ C := by
  refine ⟨∑ j, ‖ℓ (cliffordE j)‖, fun x => ?_⟩
  rw [map_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [map_smul, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  refine mul_le_of_le_one_left (norm_nonneg _) ?_
  rw [abs_div, abs_norm]
  exact div_le_one_of_le₀ (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x j)
    (norm_nonneg _)

theorem isTemperedD_distU_zero (hm : 0 < m) : IsTemperedD (distU m 0) :=
  isTemperedD_distU hm (ClassicalAnalysis.ne_neg_natCast_sub_two_mul_sub_one (by
    simp; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]))

/-- `ξ · ξ = −1`. -/
theorem isProductD_distU_zero_self (hm : 0 < m) :
    IsProductD (distU m 0) (distU m 0) (-oneD m) := by
  have : Nontrivial 𝔼 := Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hm)
  refine isProductD_of_isFunctionD_bounded (isFunctionD_distU_zero hm) (isFunctionD_distU_zero hm)
    (isFunctionD_oneD.neg.congr_ae ?_) aestronglyMeasurable_dual_distU_zero_fun
    exists_norm_dual_distU_zero_fun_le
  filter_upwards [MeasureTheory.Measure.ae_ne volume 0] with x hx
  rw [sum_smul_cliffordE_mul_sum fun j k => by push_cast; ring]
  have hr : ∑ j, (x j / ‖x‖) * (x j / ‖x‖) = 1 := by
    simp_rw [div_mul_div_comm, ← sq]
    rw [← Finset.sum_div, ← EuclideanSpace.real_norm_sq_eq,
      div_self (pow_ne_zero 2 (norm_ne_zero_iff.2 hx))]
  have hc := congrArg (fun r : ℝ => (r : ℂ)) hr
  push_cast at hc ⊢
  rw [hc, neg_one_smul]

/-- **[Bra24b, Example 4]**: `iξ · iξ = 1`. -/
theorem isProductD_I_distU_zero (hm : 0 < m) :
    IsProductD (Complex.I • distU m 0) (Complex.I • distU m 0) (oneD m) := by
  have h := ((isProductD_distU_zero_self hm).smul_left Complex.I).smul_right Complex.I
  rwa [smul_smul, smul_neg, ← neg_smul, Complex.I_mul_I, neg_neg, one_smul] at h

/-- `ξ · 1 = ξ`. -/
theorem isProductD_distU_zero_oneD (hm : 0 < m) :
    IsProductD (distU m 0) (oneD m) (distU m 0) :=
  isProductD_oneD_right (isTemperedD_distU_zero hm)

/-- **`ξ · y = −ρ`** [Bra24b, p. 21]. -/
theorem isProductD_distU_zero_vecMulD_oneD (hm : 0 < m) :
    IsProductD (distU m 0) (vecMulD (oneD m)) (-distT m 1) := by
  have : Nontrivial 𝔼 := Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hm)
  refine isProductD_of_isFunctionD_bounded (isFunctionD_distU_zero hm)
    (isFunctionD_vecMulD_oneD hm) ((isFunctionD_distT_one hm).neg.congr_ae ?_)
    aestronglyMeasurable_dual_distU_zero_fun exists_norm_dual_distU_zero_fun_le
  filter_upwards [MeasureTheory.Measure.ae_ne volume 0] with x hx
  rw [sum_smul_cliffordE_mul_sum fun j k => by push_cast; ring]
  have hr : ∑ j, (x j / ‖x‖) * x j = ‖x‖ := by
    simp_rw [div_mul_eq_mul_div, ← sq]
    rw [← Finset.sum_div, ← EuclideanSpace.real_norm_sq_eq, sq,
      mul_div_cancel_right₀ _ (norm_ne_zero_iff.2 hx)]
  have hc := congrArg (fun r : ℝ => (r : ℂ)) hr
  push_cast at hc ⊢
  rw [hc, neg_smul]

/-- `y · ξ = −ρ`. -/
theorem isProductD_vecMulD_oneD_distU_zero (hm : 0 < m) :
    IsProductD (vecMulD (oneD m)) (distU m 0) (-distT m 1) := by
  have h := isProductD_vecMulD_oneD (isTemperedD_distU_zero hm)
  rwa [vecMulD_distU, zero_add] at h

/-- `ρ · ρ = r²`. -/
theorem isProductD_distT_one_self (hm : 0 < m) :
    IsProductD (distT m 1) (distT m 1) (normSqMulD (oneD m)) := by
  refine isProductD_of_isFunctionD (isFunctionD_distT_one hm) (isFunctionD_distT_one hm)
    ((isFunctionD_normSqMulD_oneD hm).congr_ae (Filter.Eventually.of_forall fun x => ?_))
    fun I J φ => ?_
  · dsimp only
    rw [smul_mul_smul_comm, one_mul, Complex.ofReal_pow, sq]
  · refine ((((isFunctionD_normSqMulD_oneD hm).2 ((complexCliffordBasisC m).coord I)).integrable
      φ).const_mul ((complexCliffordBasisC m).coord J 1)).congr
      (Filter.Eventually.of_forall fun x => ?_)
    simp only [map_smul, smul_eq_mul]
    push_cast
    ring

/-- **`iξ · 2πiy = 2πρ`** [Bra24b, p. 21]. -/
theorem isProductD_I_distU_zero_vecMulD (hm : 0 < m) :
    IsProductD (Complex.I • distU m 0) ((2 * Real.pi * Complex.I) • vecMulD (oneD m))
      ((2 * Real.pi : ℂ) • distT m 1) := by
  have h := ((isProductD_distU_zero_vecMulD_oneD hm).smul_left Complex.I).smul_right
    (2 * Real.pi * Complex.I)
  convert h using 1
  rw [smul_smul, smul_neg, ← neg_smul]
  congr 1
  ring_nf
  rw [Complex.I_sq]
  ring

/-! ## The Hilbert kernel -/

variable (m) in
/-- **The Hilbert kernel** `H = −Γ((m + 1)/2)/π^{(m+1)/2} U_{−m} = −(2/a_{m+1}) Pv ω/r^m`. -/
def hilbertKernelD : CliffordDist m := (-hilbertConst 𝔼) • distU m (-m)

/-- `2/a_{m+1} = Γ((m + 1)/2)/π^{(m+1)/2}`. -/
theorem two_div_sphereArea_succ : ((2 / sphereArea (m + 1) : ℝ) : ℂ) = hilbertConst 𝔼 := by
  rw [sphereArea, sphereMeasure_real_univ_eq_two_mul, ClassicalAnalysis.sqrt_pi_pow,
    hilbertConst_euclidean, div_div_eq_mul_div, mul_div_mul_left _ _ (two_ne_zero' ℝ),
    Complex.ofReal_div, ← Complex.Gamma_ofReal, Complex.ofReal_cpow Real.pi_pos.le,
    div_eq_mul_inv]
  push_cast
  rfl

theorem isTemperedD_distU_neg (hm : 0 < m) : IsTemperedD (distU m (-m)) :=
  isTemperedD_distU hm (ClassicalAnalysis.ne_neg_natCast_sub_two_mul_sub_one (by simp))

theorem isTemperedD_hilbertKernelD (hm : 0 < m) : IsTemperedD (hilbertKernelD m) :=
  (isTemperedD_distU_neg hm).smul _

/-- **`F[H] = iξ`** [Bra24b, (8)]. -/
theorem fourierD_hilbertKernelD (hm : 0 < m) :
    fourierD (hilbertKernelD m) = Complex.I • distU m 0 := by
  have hc := hilbertConst_ne_zero (V := EuclideanSpace ℝ (Fin m))
  rw [hilbertKernelD, fourierD_smul (isTemperedD_distU_neg hm), fourierD_distU_neg hm, smul_smul]
  congr 1
  field_simp

/-- **`F⁻¹[iξ] = H`.** -/
theorem fourierInvD_I_distU_zero (hm : 0 < m) :
    fourierInvD (Complex.I • distU m 0) = hilbertKernelD m := by
  rw [← fourierD_hilbertKernelD hm, fourierInvD_fourierD (isTemperedD_hilbertKernelD hm)]

/-- **`F⁻¹[−ξ] = iH`** [Bra24b, Example 24]. -/
theorem fourierInvD_neg_distU_zero (hm : 0 < m) :
    fourierInvD (-distU m 0) = Complex.I • hilbertKernelD m := by
  have e : -distU m 0 = fourierD (Complex.I • hilbertKernelD m) := by
    rw [fourierD_smul (isTemperedD_hilbertKernelD hm), fourierD_hilbertKernelD hm, smul_smul,
      Complex.I_mul_I, neg_one_smul]
  rw [e, fourierInvD_fourierD ((isTemperedD_hilbertKernelD hm).smul _)]

/-- **[Bra24b, (7)]: `H ∗ H = δ`**, a genuine convolution. -/
theorem isConvolutionD_hilbertKernelD (hm : 0 < m) :
    IsConvolutionD (hilbertKernelD m) (hilbertKernelD m) (deltaD m) := by
  refine ⟨isTemperedD_hilbertKernelD hm, isTemperedD_hilbertKernelD hm, isTemperedD_deltaD, ?_⟩
  rw [fourierD_hilbertKernelD hm, fourierD_deltaD]
  exact isProductD_I_distU_zero hm

/-! ## Convolutions with `δ` and `∂δ`: [Bra24b, pp. 7–8] -/

/-- **`δ ∗ T = T`** for every tempered `T`. -/
theorem isConvolutionD_deltaD {T : CliffordDist m} (hT : IsTemperedD T) :
    IsConvolutionD (deltaD m) T T := by
  refine ⟨isTemperedD_deltaD, hT, hT, ?_⟩
  rw [fourierD_deltaD]
  exact isProductD_oneD hT.fourierD

/-- `T ∗ δ = T` for every tempered `T`. -/
theorem isConvolutionD_deltaD_right {T : CliffordDist m} (hT : IsTemperedD T) :
    IsConvolutionD T (deltaD m) T := by
  refine ⟨hT, isTemperedD_deltaD, hT, ?_⟩
  rw [fourierD_deltaD]
  exact isProductD_oneD_right hT.fourierD

/-- **[Bra24b, p. 8]: `∂T = ∂δ ∗ T`**, `F[∂T] = F[∂δ] · F[T] = 2πiy · F[T]`. -/
theorem isConvolutionD_diracD_deltaD {T : CliffordDist m} (hT : IsTemperedD T) :
    IsConvolutionD (diracD (deltaD m)) T (diracD T) := by
  refine ⟨isTemperedD_deltaD.diracD, hT, hT.diracD, ?_⟩
  rw [fourierD_diracD_deltaD, fourierD_diracD hT]
  exact (isProductD_vecMulD_oneD hT.fourierD).smul_left _

/-- **`F⁻¹[x] = (1/2πi)∂δ`** [Bra24b, p. 8]. -/
theorem fourierInvD_vecMulD_oneD :
    fourierInvD (vecMulD (oneD m)) = (1 / (2 * Real.pi * Complex.I)) • diracD (deltaD m) := by
  have hd := (isTemperedD_deltaD (m := m)).diracD.smul (1 / (2 * Real.pi * Complex.I))
  rw [← fourierInvD_fourierD hd, fourierD_smul isTemperedD_deltaD.diracD, fourierD_diracD_deltaD,
    smul_smul, two_pi_I_inv_mul_self, one_smul]

/-- **[Bra24b, p. 8]: `F⁻¹[x · T] = F⁻¹[x] ∗ F⁻¹[T]`**, for tempered `T`. -/
theorem isConvolutionD_fourierInvD_vecMulD {T : CliffordDist m} (hT : IsTemperedD T) :
    IsConvolutionD (fourierInvD (vecMulD (oneD m))) (fourierInvD T) (fourierInvD (vecMulD T)) := by
  refine ⟨isTemperedD_oneD.vecMulD.fourierInvD, hT.fourierInvD, hT.vecMulD.fourierInvD, ?_⟩
  rw [fourierD_fourierInvD isTemperedD_oneD.vecMulD, fourierD_fourierInvD hT,
    fourierD_fourierInvD hT.vecMulD]
  exact isProductD_vecMulD_oneD hT

/-! ## The Hilbert–Dirac kernel `H∂ = ∂H` and `(−Δ)^{1/2}` -/

/-- **`∂H = −Γ((m + 1)/2)/π^{(m+1)/2} T_{−m−1}`** [Bra24b, p. 21]. -/
theorem diracD_hilbertKernelD :
    diracD (hilbertKernelD m) = (-hilbertConst 𝔼) • distT m (-m - 1) := by
  rw [hilbertKernelD, map_smul, diracD_distU ClassicalAnalysis.neg_natCast_ne_sub_two_mul_add_one, smul_smul]
  congr 1
  ring

/-- **`H∂ = ∂H`** [Bra24b, p. 21]. -/
theorem rightDiracD_hilbertKernelD :
    rightDiracD (hilbertKernelD m) = (-hilbertConst 𝔼) • distT m (-m - 1) := by
  rw [← diracD_hilbertKernelD, hilbertKernelD, map_smul, map_smul, rightDiracD_distU]

/-- **`F[H∂] = 2πρ`** [Bra24b, p. 21]. -/
theorem fourierD_hilbertDiracKernel (hm : 0 < m) :
    fourierD ((-hilbertConst 𝔼) • distT m (-m - 1)) = (2 * Real.pi : ℂ) • distT m 1 := by
  rw [← diracD_hilbertKernelD, fourierD_diracD (isTemperedD_hilbertKernelD hm),
    fourierD_hilbertKernelD hm, map_smul, vecMulD_distU, zero_add, smul_smul, smul_neg, ← neg_smul]
  congr 1
  ring_nf
  rw [Complex.I_sq]
  ring

theorem isTemperedD_hilbertDiracKernel (hm : 0 < m) :
    IsTemperedD ((-hilbertConst 𝔼) • distT m (-m - 1)) := by
  rw [← diracD_hilbertKernelD]
  exact (isTemperedD_hilbertKernelD hm).diracD

/-- **`H[∂δ] = H ∗ ∂δ = H∂`** [Bra24b, p. 21]. -/
theorem isConvolutionD_hilbertKernelD_diracD_deltaD (hm : 0 < m) :
    IsConvolutionD (hilbertKernelD m) (diracD (deltaD m))
      ((-hilbertConst 𝔼) • distT m (-m - 1)) := by
  refine ⟨isTemperedD_hilbertKernelD hm, isTemperedD_deltaD.diracD,
    isTemperedD_hilbertDiracKernel hm, ?_⟩
  rw [fourierD_hilbertKernelD hm, fourierD_diracD_deltaD, fourierD_hilbertDiracKernel hm]
  exact isProductD_I_distU_zero_vecMulD hm

/-- **[Bra24b, §2 (iv)], p. 6**: `H∂ = −(2/a_{m+1}) Fp 1/r^{m+1}` is the convolution kernel of
`(−Δ)^{1/2}`: `H∂ ∗ H∂ = −Δδ`. -/
theorem isConvolutionD_hilbertDirac_self (hm : 0 < m) :
    IsConvolutionD ((-hilbertConst 𝔼) • distT m (-m - 1)) ((-hilbertConst 𝔼) • distT m (-m - 1))
      (-lapD (deltaD m)) := by
  refine ⟨isTemperedD_hilbertDiracKernel hm, isTemperedD_hilbertDiracKernel hm,
    isTemperedD_deltaD.lapD.neg, ?_⟩
  rw [fourierD_hilbertDiracKernel hm, fourierD_neg isTemperedD_deltaD.lapD,
    fourierD_lapD isTemperedD_deltaD, fourierD_deltaD]
  have h := ((isProductD_distT_one_self hm).smul_left (2 * Real.pi : ℂ)).smul_right
    (2 * Real.pi : ℂ)
  convert h using 1
  rw [smul_smul, ← neg_smul, neg_neg]
  congr 1
  ring

/-- **[Bra24b, p. 23], as printed, fails**: `H∂` is not the kernel of `(−Δ)^{−1/2}`: no `W` with
`H∂ ∗ H∂ = W` is a fundamental solution of `−Δ`. -/
theorem not_exists_isConvolutionD_hilbertDirac_inv_printed (hm : 0 < m) :
    ¬ ∃ W : CliffordDist m, IsConvolutionD ((-hilbertConst 𝔼) • distT m (-m - 1))
      ((-hilbertConst 𝔼) • distT m (-m - 1)) W ∧ -lapD W = deltaD m := by
  rintro ⟨W, hW, hlap⟩
  rw [hW.unique (isConvolutionD_hilbertDirac_self hm)] at hlap
  have h4 : diracDeltaPow m 4 = deltaD m := by
    rw [show (4 : ℕ) = 0 + 1 + 1 + 1 + 1 from rfl, diracDeltaPow_succ, diracDeltaPow_succ,
      diracD_diracD, diracDeltaPow_succ, diracDeltaPow_succ, diracD_diracD, diracDeltaPow_zero,
      hlap]
  have he := eulerD_diracDeltaPow (m := m) 4
  rw [h4, eulerD_deltaD] at he
  push_cast at he
  have h0 : (4 : ℂ) • deltaD m = 0 := by
    rw [show (4 : ℂ) = -(m : ℂ) - -((m : ℂ) + 4) by ring, sub_smul, he, sub_self]
  exact deltaD_ne_zero ((smul_eq_zero.1 h0).resolve_left (by norm_num))

/-- `T_1 = ρ` does not vanish. -/
theorem distT_one_ne_zero (hm : 0 < m) : distT m 1 ≠ 0 := by
  have : Nontrivial 𝔼 := Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hm)
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hs : ∀ l : ℕ, (1 : ℂ) ≠ -(m : ℂ) - 2 * l :=
    ClassicalAnalysis.ne_neg_natCast_sub_two_mul (by simp; linarith)
  have hN : radialNormalizer 𝔼 (1 : ℂ) ≠ 0 :=
    radialNormalizer_ne_zero_of_re_pos (by simp; positivity)
  intro h
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : Module.Dual ℂ (ComplexClifford m), ℓ 1 ≠ 0 := by
    by_contra h'
    push Not at h'
    exact one_ne_zero ((Module.forall_dual_apply_eq_zero_iff ℂ (1 : ComplexClifford m)).1 h')
  have h0 : tempT (m := m) 1 = 0 :=
    restrictT_injective (by rw [restrictT_tempT hm hs, h, map_zero])
  have h1 := LinearMap.congr_fun h0 ℓ
  rw [tempT, ofCoordT_apply, LinearMap.zero_apply] at h1
  have hc : ‖(EuclideanSpace.single (⟨0, hm⟩ : Fin m) (2 : ℝ) : 𝔼)‖ = 2 := by simp
  have ht : -(Module.finrank ℝ 𝔼 : ℝ) < (1 : ℝ) := by
    rw [finrank_euclideanSpace_fin]
    linarith
  have h2 := tStar_bump_ne_zero ht hc
  push_cast at h2
  set ψ := bumpSchwartz 𝔼 (EuclideanSpace.single (⟨0, hm⟩ : Fin m) (2 : ℝ))
  have h3 : ℓ 1 * ((radialNormalizer 𝔼 1)⁻¹ * tStar 𝔼 1 ψ) = 0 := by
    have := congrArg (fun S : 𝓢'(𝔼, ℂ) => S ψ) h1
    simpa using this
  rcases mul_eq_zero.1 h3 with h3 | h3
  · exact hℓ h3
  rcases mul_eq_zero.1 h3 with h3 | h3
  · exact inv_ne_zero hN h3
  · exact h2 h3

/-- **[Bra24b, p. 24], as printed, fails**: `iξ · 2πy = 2πρ` is false (`iξ · 2πiy = 2πρ`). -/
theorem not_isProductD_I_distU_zero_two_pi_vecMulD_printed (hm : 0 < m) :
    ¬ IsProductD (Complex.I • distU m 0) ((2 * Real.pi : ℂ) • vecMulD (oneD m))
      ((2 * Real.pi : ℂ) • distT m 1) := by
  intro h
  have e := h.unique (((isProductD_distU_zero_vecMulD_oneD hm).smul_left Complex.I).smul_right
    (2 * Real.pi : ℂ))
  have hz : ((2 * Real.pi : ℂ) + 2 * Real.pi * Complex.I) • distT m 1 = 0 := by
    have := sub_eq_zero.2 e
    rwa [smul_neg, smul_neg, sub_neg_eq_add, smul_smul, ← add_smul] at this
  refine distT_one_ne_zero hm ((smul_eq_zero.1 hz).resolve_left fun h0 => ?_)
  have := congrArg Complex.im h0
  simp [Real.pi_ne_zero] at this

/-- **[Bra24b, p. 6 (iii)]**: `H = −(2/a_{m+1}) Pv ω/r^m = −(2/a_{m+1}) U_{−m}`. -/
theorem hilbertKernelD_eq_sphereArea :
    hilbertKernelD m = (-((2 / sphereArea (m + 1) : ℝ) : ℂ)) • distU m (-m) := by
  rw [two_div_sphereArea_succ, hilbertKernelD]

/-- **[Bra24b, p. 6 (iv)]**: `∂H = H∂ = −(2/a_{m+1}) Fp 1/r^{m+1} = −(2/a_{m+1}) T_{−m−1}`, the
kernel of the Hilbert–Dirac operator, `H∂ ∗ H∂ = −Δδ`: the kernel of `(−Δ)^{1/2}`. -/
theorem hilbertDiracKernel_eq_sphereArea (hm : 0 < m) :
    diracD (hilbertKernelD m) = (-((2 / sphereArea (m + 1) : ℝ) : ℂ)) • distT m (-m - 1) ∧
      rightDiracD (hilbertKernelD m) = (-((2 / sphereArea (m + 1) : ℝ) : ℂ)) • distT m (-m - 1) ∧
      IsConvolutionD ((-((2 / sphereArea (m + 1) : ℝ) : ℂ)) • distT m (-m - 1))
        ((-((2 / sphereArea (m + 1) : ℝ) : ℂ)) • distT m (-m - 1)) (-lapD (deltaD m)) := by
  rw [two_div_sphereArea_succ]
  exact ⟨diracD_hilbertKernelD, rightDiracD_hilbertKernelD, isConvolutionD_hilbertDirac_self hm⟩

end CliffordAnalysis
