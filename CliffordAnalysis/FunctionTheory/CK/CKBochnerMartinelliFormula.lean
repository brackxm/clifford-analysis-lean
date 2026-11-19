/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.CK.CKBochnerMartinelli
public import CliffordAnalysis.Spherical.Polyaxial.PolyaxialOrthogonality

/-!
# The Bochner–Martinelli formula of the biregular setting

[BPbm, Lemma 2.2, Theorem 2.3, Proposition 3.3] on balls of `ℝ^{2n+2} = ℝ^{n+1} × ℝ^{n+1}`, for the
kernels `K₁`, `K₂` of `FunctionTheory/CK/CKBochnerMartinelli.lean`.

* **Stokes' theorem** (`ckBMStokes`, [BPbm, Lemma 2.2]): for `f, g, h, k` of class `C¹` near the
  closed ball `M`, `∫_{∂M} (f ν̃_v g + h ν̃_u k) dS = ∫_M ((f D_v) g + f (D_v g) + (h D_u) k + h (D_u k))`:
  the divergence theorem on balls (`Spherical/BallDivergence.lean`) for the field
  `ν ↦ f ν̃_v g + h ν̃_u k` (`ckBMField`), whose divergence is the integrand
  (`ballDiv_ckBMField`), transported along `ℝ^{2n+2} ≃ ℝ^{n+1} × ℝ^{n+1}` (`ckBMSplitEquiv`, measure
  preserving).
* **The Bochner–Martinelli formula** (`ckBMFlux_sub_integral`, [BPbm, Theorem 2.3]): for `f` of class
  `C¹` near `M`, `∫_{∂M} (f ν̃_v K₁(q − z) + K₂(q − z) ν̃_u f) dS − ∫_M ((f D_v) K₁(q − z) +
  K₂(q − z)(D_u f))` is `f(z)` in `M̊` and `0` off `M`.  Off `z` the divergence of the field of
  `(f, K₁(· − z), K₂(· − z), f)` is the volume integrand, `D_v K₁ + K₂ D_u = 0` being
  [BPbm, Proposition 2.1] (`ballDiv_ckBMField_kernel`); the divergence theorem on `M` minus a small
  ball (`integral_ball_sdiff_ball_ballDiv`, through a bump function) leaves the flux over the small
  sphere, which is exactly the mean of `f` there (`sphereFlux_ckBMField_kernel`); the volume term
  is integrable, `|K₁|, |K₂| ≤ C|q − z|^{−(2n+1)}` (`integrableOn_ckBMVolume`).
* **`dk = δ`** (`neg_integral_ckBMKernel_eq`, [BPbm, Proposition 3.3]): the formula on a ball
  containing the support of a test function; inside the ball the formula is
  `f = T_{∂M} f − T_M ∂̄f` (`ckCoords_eq_ckBMFlux_sub_integral`, [BPst, §4, Theorem]).
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv
local notation "ιₙ" => CliffordAlgebra.ι (euclideanQuadraticForm n)

/-! ## `ℝ^{2n+2} = ℝ^{n+1} × ℝ^{n+1}` -/

/-- `ckBMSplit` as a linear equivalence. -/
def ckBMSplitLinearEquiv (n : ℕ) : EuclideanSpace ℝ (Fin (n + 1 + (n + 1))) ≃ₗ[ℝ]
    EuclideanPoint (n + 1) × EuclideanPoint (n + 1) where
  toFun := ckBMSplit
  map_add' x y := by ext i <;> simp [ckBMSplit]
  map_smul' c x := by ext i <;> simp [ckBMSplit]
  invFun p := (euclideanSpaceEquiv (n + 1 + (n + 1))).symm (Fin.append p.1 p.2)
  left_inv w := by
    ext i
    change Fin.append (fun j => w (Fin.castAdd (n + 1) j)) (fun j => w (Fin.natAdd (n + 1) j)) i = w i
    exact congrFun Fin.append_castAdd_natAdd i
  right_inv p := by
    ext i
    · exact Fin.append_left p.1 p.2 i
    · exact Fin.append_right p.1 p.2 i

/-- `ckBMSplit` as a continuous linear equivalence. -/
def ckBMSplitEquiv (n : ℕ) : EuclideanSpace ℝ (Fin (n + 1 + (n + 1))) ≃L[ℝ]
    EuclideanPoint (n + 1) × EuclideanPoint (n + 1) :=
  (ckBMSplitLinearEquiv n).toContinuousLinearEquiv

@[simp]
theorem ckBMSplitEquiv_apply (w : EuclideanSpace ℝ (Fin (n + 1 + (n + 1)))) :
    ckBMSplitEquiv n w = ckBMSplit w :=
  rfl

/-- **The splitting is measure preserving.** -/
theorem measurePreserving_ckBMSplitEquiv :
    MeasurePreserving (ckBMSplitEquiv n) volume volume := by
  have h : ⇑(ckBMSplitEquiv n) =
      (appendMeasurableEquiv (n + 1) (n + 1)).symm ∘ euclideanSpaceEquiv (n + 1 + (n + 1)) := by
    funext w
    apply (appendMeasurableEquiv (n + 1) (n + 1)).injective
    rw [Function.comp_apply, MeasurableEquiv.apply_symm_apply, appendMeasurableEquiv_apply]
    exact Fin.append_castAdd_natAdd
  rw [h]
  exact (measurePreserving_appendMeasurableEquiv.symm _).comp measurePreserving_euclideanSpaceEquiv

/-- `|(u, v)|² = |w|²`. -/
theorem ckBMRadiusSq_ckBMSplit (w : EuclideanSpace ℝ (Fin (n + 1 + (n + 1)))) :
    ckBMRadiusSq (ckBMSplit w) = ‖w‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_add, ckBMRadiusSq]
  simp [ckBMSplit, euclideanNormSq]

/-- The ball `|(u, v) − c| < R` of `ℝ^{n+1} × ℝ^{n+1}` is the image of a Euclidean ball. -/
theorem preimage_ckBMSplitEquiv_ball (c : EuclideanPoint (n + 1) × EuclideanPoint (n + 1)) {R : ℝ}
    (hR : 0 ≤ R) : ckBMSplitEquiv n ⁻¹' {q | ckBMRadiusSq (q - c) < R ^ 2} =
      ball ((ckBMSplitEquiv n).symm c) R := by
  ext w
  have h : ckBMSplitEquiv n w - c = ckBMSplitEquiv n (w - (ckBMSplitEquiv n).symm c) := by
    rw [map_sub, ContinuousLinearEquiv.apply_symm_apply]
  rw [mem_preimage, mem_ofPred_eq, h, ckBMSplitEquiv_apply, ckBMRadiusSq_ckBMSplit, mem_ball,
    dist_eq_norm]
  exact sq_lt_sq₀ (norm_nonneg _) hR

/-- The closed ball `|(u, v) − c| ≤ R` is the image of a closed Euclidean ball. -/
theorem preimage_ckBMSplitEquiv_closedBall (c : EuclideanPoint (n + 1) × EuclideanPoint (n + 1))
    {R : ℝ} (hR : 0 ≤ R) : ckBMSplitEquiv n ⁻¹' {q | ckBMRadiusSq (q - c) ≤ R ^ 2} =
      closedBall ((ckBMSplitEquiv n).symm c) R := by
  ext w
  have h : ckBMSplitEquiv n w - c = ckBMSplitEquiv n (w - (ckBMSplitEquiv n).symm c) := by
    rw [map_sub, ContinuousLinearEquiv.apply_symm_apply]
  rw [mem_preimage, mem_ofPred_eq, h, ckBMSplitEquiv_apply, ckBMRadiusSq_ckBMSplit, mem_closedBall,
    dist_eq_norm]
  exact sq_le_sq₀ (norm_nonneg _) hR

/-- Integrals over the ball `|(u, v) − c| < R` are integrals over a Euclidean ball. -/
theorem setIntegral_ckBMBall {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (φ : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → V)
    (c : EuclideanPoint (n + 1) × EuclideanPoint (n + 1)) {R : ℝ} (hR : 0 ≤ R) :
    ∫ q in {q | ckBMRadiusSq (q - c) < R ^ 2}, φ q =
      ∫ w in ball ((ckBMSplitEquiv n).symm c) R, φ (ckBMSplitEquiv n w) := by
  rw [← preimage_ckBMSplitEquiv_ball c hR, measurePreserving_ckBMSplitEquiv.setIntegral_preimage_emb
    (ckBMSplitEquiv n).toHomeomorph.measurableEmbedding]

theorem ckBMSplit_single_castAdd (j : Fin (n + 1)) :
    ckBMSplit (EuclideanSpace.single (Fin.castAdd (n + 1) j) (1 : ℝ)) =
      (standardBasisVector j, 0) := by
  ext i <;> simp [ckBMSplit, standardBasisVector, Pi.single_apply, eq_comm, Fin.ext_iff]
  omega

theorem ckBMSplit_single_natAdd (j : Fin (n + 1)) :
    ckBMSplit (EuclideanSpace.single (Fin.natAdd (n + 1) j) (1 : ℝ)) =
      (0, standardBasisVector j) := by
  ext i <;> simp [ckBMSplit, standardBasisVector, Pi.single_apply, eq_comm, Fin.ext_iff]
  omega

/-! ## The paravector of a point, linearly -/

/-- `v ↦ v₀ + ∑ vᵢ₊₁ eᵢ` as a linear map. -/
def ckParavectorPointLinear (n : ℕ) : EuclideanPoint (n + 1) →ₗ[ℝ] EuclideanCliffordAlgebra n :=
  (Algebra.linearMap ℝ (EuclideanCliffordAlgebra n)).comp (LinearMap.proj 0) +
    (CliffordAlgebra.ι (euclideanQuadraticForm n)).comp (LinearMap.funLeft ℝ ℝ Fin.succ)

theorem ckParavectorPointLinear_apply (v : EuclideanPoint (n + 1)) :
    ckParavectorPointLinear n v = ckParavectorPoint v :=
  rfl

theorem ckParavectorPoint_zero : ckParavectorPoint (0 : EuclideanPoint (n + 1)) = 0 := by
  rw [← ckParavectorPointLinear_apply, map_zero]

/-! ## The field `ν ↦ f ν̃_v g + h ν̃_u k` -/

/-- **The Bochner–Martinelli field** of `f, g, h, k` on `ℝ^{2n+2}`: at `w`, the linear map
`ν ↦ f ν̃_v g + h ν̃_u k`, `(ν_u, ν_v)` the split of `ν` and `ν̃` the paravector. -/
def ckBMField (f g h k : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n)
    (w : EuclideanSpace ℝ (Fin (n + 1 + (n + 1)))) :
    EuclideanSpace ℝ (Fin (n + 1 + (n + 1))) →L[ℝ] EuclideanCliffordCoordinates n :=
  LinearMap.toContinuousLinearMap ((𝔈 n).toLinearMap ∘ₗ
    ((LinearMap.mulLeft ℝ (f (ckBMSplit w)) ∘ₗ LinearMap.mulRight ℝ (g (ckBMSplit w)) ∘ₗ
        ckParavectorPointLinear n ∘ₗ LinearMap.snd ℝ _ _ ∘ₗ (ckBMSplitLinearEquiv n).toLinearMap) +
      (LinearMap.mulLeft ℝ (h (ckBMSplit w)) ∘ₗ LinearMap.mulRight ℝ (k (ckBMSplit w)) ∘ₗ
        ckParavectorPointLinear n ∘ₗ LinearMap.fst ℝ _ _ ∘ₗ (ckBMSplitLinearEquiv n).toLinearMap)))

theorem ckBMField_apply (f g h k : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) →
    EuclideanCliffordAlgebra n) (w ν : EuclideanSpace ℝ (Fin (n + 1 + (n + 1)))) :
    ckBMField f g h k w ν = 𝔈 n (f (ckBMSplit w) * ckParavectorPoint (ckBMSplit ν).2 * g (ckBMSplit w) +
      h (ckBMSplit w) * ckParavectorPoint (ckBMSplit ν).1 * k (ckBMSplit w)) := by
  simp only [ckBMField, LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply,
    LinearMap.add_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply, LinearMap.snd_apply,
    LinearMap.fst_apply, ckParavectorPointLinear_apply, LinearEquiv.coe_coe, mul_assoc]
  rfl

/-- `𝔈(a b c) = M(M(𝔈 a, 𝔈 b), 𝔈 c)`. -/
theorem coords_mul_mul (a b c : EuclideanCliffordAlgebra n) :
    𝔈 n (a * b * c) = cliffordMulCoord n (cliffordMulCoord n (𝔈 n a) (𝔈 n b)) (𝔈 n c) := by
  rw [cliffordMulCoord_apply, cliffordMulCoord_apply]

section Calculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The coordinates of `a(q) c b(q)` are `C¹` where those of `a` and `b` are. -/
theorem ContDiffOn.coords_mul_const_mul {s : Set E} {a b : E → EuclideanCliffordAlgebra n}
    (ha : ContDiffOn ℝ 1 (fun q => 𝔈 n (a q)) s) (hb : ContDiffOn ℝ 1 (fun q => 𝔈 n (b q)) s)
    (c : EuclideanCliffordAlgebra n) : ContDiffOn ℝ 1 (fun q => 𝔈 n (a q * c * b q)) s := by
  have h1 : ContDiffOn ℝ 1 (fun q => cliffordMulCoord n (𝔈 n (a q)) (𝔈 n c)) s :=
    ((cliffordMulCoord n).contDiff.comp_contDiffOn ha).clm_apply contDiffOn_const
  have h2 : ContDiffOn ℝ 1 (fun q => cliffordMulCoord n (cliffordMulCoord n (𝔈 n (a q)) (𝔈 n c))
      (𝔈 n (b q))) s :=
    ((cliffordMulCoord n).contDiff.comp_contDiffOn h1).clm_apply hb
  exact h2.congr fun q _ => coords_mul_mul _ _ _

/-- **The product rule** for `a(q) c b(q)`, in a direction `d`. -/
theorem fderiv_coords_mul_const_mul_apply {a b : E → EuclideanCliffordAlgebra n} {q : E}
    (ha : DifferentiableAt ℝ (fun q => 𝔈 n (a q)) q) (hb : DifferentiableAt ℝ (fun q => 𝔈 n (b q)) q)
    (c : EuclideanCliffordAlgebra n) (d : E) :
    fderiv ℝ (fun q => 𝔈 n (a q * c * b q)) q d =
      𝔈 n ((𝔈 n).symm (fderiv ℝ (fun q => 𝔈 n (a q)) q d) * c * b q +
        a q * c * (𝔈 n).symm (fderiv ℝ (fun q => 𝔈 n (b q)) q d)) := by
  have h1 : HasFDerivAt (fun q => (cliffordMulCoord n).flip (𝔈 n c) (𝔈 n (a q)))
      (((cliffordMulCoord n).flip (𝔈 n c)).comp (fderiv ℝ (fun q => 𝔈 n (a q)) q)) q :=
    ((cliffordMulCoord n).flip (𝔈 n c)).hasFDerivAt.comp q ha.hasFDerivAt
  have h2 := (cliffordMulCoord n).hasFDerivAt_of_bilinear h1 hb.hasFDerivAt
  have hfun : (fun q => 𝔈 n (a q * c * b q)) = fun q =>
      cliffordMulCoord n ((cliffordMulCoord n).flip (𝔈 n c) (𝔈 n (a q))) (𝔈 n (b q)) := by
    funext q
    rw [ContinuousLinearMap.flip_apply, coords_mul_mul]
  rw [hfun, h2.fderiv]
  rw [add_apply, ContinuousLinearMap.precompR_apply,
    ContinuousLinearMap.precompL_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, map_add, coords_mul_mul, coords_mul_mul,
    LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, add_comm]
  simp only [ContinuousLinearMap.compL_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply]

end Calculus

/-- The `u`-slice partial derivatives are the partial derivatives in the directions `(eⱼ, 0)`. -/
theorem ckPartial_slice_fst {a : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) →
    EuclideanCliffordAlgebra n} {q : EuclideanPoint (n + 1) × EuclideanPoint (n + 1)}
    (ha : DifferentiableAt ℝ (fun q => 𝔈 n (a q)) q) (j : Fin (n + 1)) :
    ckPartial j (fun u => a (u, q.2)) q.1 =
      (𝔈 n).symm (fderiv ℝ (fun q => 𝔈 n (a q)) q (standardBasisVector j, 0)) := by
  have hl : HasFDerivAt (fun u : EuclideanPoint (n + 1) => (u, q.2))
      (ContinuousLinearMap.inl ℝ (EuclideanPoint (n + 1)) (EuclideanPoint (n + 1))) q.1 :=
    (hasFDerivAt_id q.1).prodMk (hasFDerivAt_const q.2 q.1)
  have h := (ha.hasFDerivAt.comp q.1 hl).fderiv
  simp only [Function.comp_def] at h
  rw [ckPartial, h]
  rfl

/-- The `v`-slice partial derivatives are the partial derivatives in the directions `(0, eⱼ)`. -/
theorem ckPartial_slice_snd {a : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) →
    EuclideanCliffordAlgebra n} {q : EuclideanPoint (n + 1) × EuclideanPoint (n + 1)}
    (ha : DifferentiableAt ℝ (fun q => 𝔈 n (a q)) q) (j : Fin (n + 1)) :
    ckPartial j (fun v => a (q.1, v)) q.2 =
      (𝔈 n).symm (fderiv ℝ (fun q => 𝔈 n (a q)) q (0, standardBasisVector j)) := by
  have hl : HasFDerivAt (fun v : EuclideanPoint (n + 1) => (q.1, v))
      (ContinuousLinearMap.inr ℝ (EuclideanPoint (n + 1)) (EuclideanPoint (n + 1))) q.2 :=
    (hasFDerivAt_const q.1 q.2).prodMk (hasFDerivAt_id q.2)
  have h := (ha.hasFDerivAt.comp q.2 hl).fderiv
  simp only [Function.comp_def] at h
  rw [ckPartial, h]
  rfl

/-- `∑ⱼ ((∂ⱼh) ẽⱼ k + h ẽⱼ (∂ⱼk)) = (h D) k + h (D k)`, `ẽ₀ = 1`, `ẽᵢ₊₁ = eᵢ`. -/
theorem sum_ckPartial_paravector (A B : Fin (n + 1) → EuclideanCliffordAlgebra n)
    (h k : EuclideanCliffordAlgebra n) :
    ∑ j : Fin (n + 1), (A j * ckParavectorPoint (standardBasisVector j) * k +
      h * ckParavectorPoint (standardBasisVector j) * B j) =
    (A 0 + ∑ i : Fin n, A i.succ * ιₙ (standardBasisVector i)) * k +
      h * (B 0 + ∑ i : Fin n, ιₙ (standardBasisVector i) * B i.succ) := by
  rw [Fin.sum_univ_succ]
  simp only [ckParavectorPoint_standardBasisVector_zero, ckParavectorPoint_standardBasisVector_succ,
    mul_one, add_mul, mul_add, Finset.sum_mul, Finset.mul_sum, Finset.sum_add_distrib, mul_assoc]
  abel

/-- **The field is `C¹`** on the preimage of `Ω`. -/
theorem contDiffOn_ckBMField {Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))}
    {f g h k : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : ContDiffOn ℝ 1 (fun q => 𝔈 n (f q)) Ω) (hg : ContDiffOn ℝ 1 (fun q => 𝔈 n (g q)) Ω)
    (hh : ContDiffOn ℝ 1 (fun q => 𝔈 n (h q)) Ω) (hk : ContDiffOn ℝ 1 (fun q => 𝔈 n (k q)) Ω) :
    ContDiffOn ℝ 1 (ckBMField f g h k) (ckBMSplitEquiv n ⁻¹' Ω) := by
  rw [contDiffOn_clm_apply]
  intro ν
  simp only [ckBMField_apply, map_add]
  have hΘ := (ckBMSplitEquiv n).contDiff (n := 1)
  have hc : ∀ {a : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n},
      ContDiffOn ℝ 1 (fun q => 𝔈 n (a q)) Ω →
      ContDiffOn ℝ 1 (fun w => 𝔈 n (a (ckBMSplit w))) (ckBMSplitEquiv n ⁻¹' Ω) :=
    fun ha => ha.comp hΘ.contDiffOn fun w hw => hw
  exact (ContDiffOn.coords_mul_const_mul (hc hf) (hc hg) _).add
    (ContDiffOn.coords_mul_const_mul (hc hh) (hc hk) _)

/-- **The divergence of the field** `ν ↦ f ν̃_v g + h ν̃_u k` is
`(f D_v) g + f (D_v g) + (h D_u) k + h (D_u k)`. -/
theorem ballDiv_ckBMField {Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))}
    (hΩ : IsOpen Ω)
    {f g h k : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : ContDiffOn ℝ 1 (fun q => 𝔈 n (f q)) Ω) (hg : ContDiffOn ℝ 1 (fun q => 𝔈 n (g q)) Ω)
    (hh : ContDiffOn ℝ 1 (fun q => 𝔈 n (h q)) Ω) (hk : ContDiffOn ℝ 1 (fun q => 𝔈 n (k q)) Ω)
    {w : EuclideanSpace ℝ (Fin (n + 1 + (n + 1)))} (hw : ckBMSplit w ∈ Ω) :
    ballDiv (ckBMField f g h k) w = 𝔈 n
      (ckPointRightDirac (fun v => f ((ckBMSplit w).1, v)) (ckBMSplit w).2 * g (ckBMSplit w) +
        f (ckBMSplit w) * ckPointDirac (fun v => g ((ckBMSplit w).1, v)) (ckBMSplit w).2 +
        ckPointRightDirac (fun u => h (u, (ckBMSplit w).2)) (ckBMSplit w).1 * k (ckBMSplit w) +
        h (ckBMSplit w) * ckPointDirac (fun u => k (u, (ckBMSplit w).2)) (ckBMSplit w).1) := by
  set q := ckBMSplit w with hq
  have hd : ∀ {a : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n},
      ContDiffOn ℝ 1 (fun q => 𝔈 n (a q)) Ω → DifferentiableAt ℝ (fun q => 𝔈 n (a q)) q :=
    fun ha => (ha.contDiffAt (hΩ.mem_nhds hw)).differentiableAt one_ne_zero
  have hFd : DifferentiableAt ℝ (ckBMField f g h k) w :=
    ((contDiffOn_ckBMField hf hg hh hk).contDiffAt
      ((hΩ.preimage (ckBMSplitEquiv n).continuous).mem_nhds hw)).differentiableAt one_ne_zero
  -- each term of the divergence is a directional derivative
  have hterm : ∀ ν : EuclideanSpace ℝ (Fin (n + 1 + (n + 1))),
      fderiv ℝ (ckBMField f g h k) w ν ν =
        𝔈 n ((𝔈 n).symm (fderiv ℝ (fun q => 𝔈 n (f q)) q (ckBMSplit ν)) *
            ckParavectorPoint (ckBMSplit ν).2 * g q +
          f q * ckParavectorPoint (ckBMSplit ν).2 *
            (𝔈 n).symm (fderiv ℝ (fun q => 𝔈 n (g q)) q (ckBMSplit ν)) +
          ((𝔈 n).symm (fderiv ℝ (fun q => 𝔈 n (h q)) q (ckBMSplit ν)) *
            ckParavectorPoint (ckBMSplit ν).1 * k q +
          h q * ckParavectorPoint (ckBMSplit ν).1 *
            (𝔈 n).symm (fderiv ℝ (fun q => 𝔈 n (k q)) q (ckBMSplit ν)))) := by
    intro ν
    have h1 := hFd.hasFDerivAt.clm_apply (hasFDerivAt_const ν w)
    have h2 : fderiv ℝ (fun y => ckBMField f g h k y ν) w ν = fderiv ℝ (ckBMField f g h k) w ν ν := by
      rw [h1.fderiv]
      simp
    rw [← h2]
    set φ : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordCoordinates n :=
      fun q => 𝔈 n (f q * ckParavectorPoint (ckBMSplit ν).2 * g q) +
        𝔈 n (h q * ckParavectorPoint (ckBMSplit ν).1 * k q)
    have hfun : (fun y => ckBMField f g h k y ν) = φ ∘ ckBMSplitEquiv n := by
      funext y
      simp only [ckBMField_apply, map_add, Function.comp_apply, ckBMSplitEquiv_apply, φ]
    have hφd : DifferentiableAt ℝ φ q :=
      (((ContDiffOn.coords_mul_const_mul hf hg _).contDiffAt (hΩ.mem_nhds hw)).differentiableAt one_ne_zero).add
        (((ContDiffOn.coords_mul_const_mul hh hk _).contDiffAt (hΩ.mem_nhds hw)).differentiableAt one_ne_zero)
    rw [hfun, (ckBMSplitEquiv n).comp_right_fderiv, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, ckBMSplitEquiv_apply]
    simp only [φ]
    rw [fderiv_fun_add (((ContDiffOn.coords_mul_const_mul hf hg _).contDiffAt (hΩ.mem_nhds hw)).differentiableAt
        one_ne_zero) (((ContDiffOn.coords_mul_const_mul hh hk _).contDiffAt (hΩ.mem_nhds hw)).differentiableAt one_ne_zero),
      add_apply, fderiv_coords_mul_const_mul_apply (hd hf) (hd hg),
      fderiv_coords_mul_const_mul_apply (hd hh) (hd hk)]
    simp only [ckBMSplitEquiv_apply, map_add]
  rw [ballDiv, Fin.sum_univ_add]
  simp only [hterm, ckBMSplit_single_castAdd, ckBMSplit_single_natAdd, ckParavectorPoint_zero,
    mul_zero, zero_mul, zero_add, add_zero, ← map_sum]
  rw [← map_add]
  congr 1
  simp only [← ckPartial_slice_fst (hd hh), ← ckPartial_slice_fst (hd hk),
    ← ckPartial_slice_snd (hd hf), ← ckPartial_slice_snd (hd hg)]
  rw [sum_ckPartial_paravector, sum_ckPartial_paravector, ckPointRightDirac, ckPointRightDirac,
    ckPointDirac, ckPointDirac]
  abel

/-- **[BPbm, Lemma 2.2]**, Stokes' theorem on a ball of `ℝ^{2n+2}`:
`∫_{∂M} (f ν̃_v g + h ν̃_u k) dS = ∫_M ((f D_v) g + f (D_v g) + (h D_u) k + h (D_u k))`. -/
theorem ckBMStokes {Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))} (hΩ : IsOpen Ω)
    {c : EuclideanPoint (n + 1) × EuclideanPoint (n + 1)} {R : ℝ} (hR : 0 < R)
    (hsub : {q | ckBMRadiusSq (q - c) ≤ R ^ 2} ⊆ Ω)
    {f g h k : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : ContDiffOn ℝ 1 (fun q => 𝔈 n (f q)) Ω) (hg : ContDiffOn ℝ 1 (fun q => 𝔈 n (g q)) Ω)
    (hh : ContDiffOn ℝ 1 (fun q => 𝔈 n (h q)) Ω) (hk : ContDiffOn ℝ 1 (fun q => 𝔈 n (k q)) Ω) :
    ∫ w, R ^ (n + 1 + n) • 𝔈 n
        (f (c + R • ckBMSplit w) * ckParavectorPoint (ckBMSplit w).2 * g (c + R • ckBMSplit w) +
          h (c + R • ckBMSplit w) * ckParavectorPoint (ckBMSplit w).1 * k (c + R • ckBMSplit w))
        ∂sphereMeasure (n + 1 + (n + 1)) =
      ∫ q in {q | ckBMRadiusSq (q - c) < R ^ 2}, 𝔈 n
        (ckPointRightDirac (fun v => f (q.1, v)) q.2 * g q +
          f q * ckPointDirac (fun v => g (q.1, v)) q.2 +
          ckPointRightDirac (fun u => h (u, q.2)) q.1 * k q +
          h q * ckPointDirac (fun u => k (u, q.2)) q.1) := by
  set c' := (ckBMSplitEquiv n).symm c
  have hU : IsOpen (ckBMSplitEquiv n ⁻¹' Ω) := hΩ.preimage (ckBMSplitEquiv n).continuous
  have hball : closedBall c' R ⊆ ckBMSplitEquiv n ⁻¹' Ω := by
    rw [← preimage_ckBMSplitEquiv_closedBall c hR.le]
    exact preimage_mono hsub
  have hdiv := integral_ball_ballDiv_center (by omega) hU (contDiffOn_ckBMField hf hg hh hk) c' hR
    hball
  rw [setIntegral_ckBMBall _ c hR.le]
  simp only [ckBMSplitEquiv_apply]
  rw [← setIntegral_congr_fun measurableSet_ball fun w hw =>
    ballDiv_ckBMField hΩ hf hg hh hk (hball (ball_subset_closedBall hw)), hdiv, sphereFlux]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  have hsplit : ckBMSplit (c' + R • (u : EuclideanSpace ℝ (Fin (n + 1 + (n + 1))))) =
      c + R • ckBMSplit u := by
    rw [← ckBMSplitEquiv_apply, map_add, map_smul, ContinuousLinearEquiv.apply_symm_apply]
    rfl
  simp only [ckBMField_apply, show n + 1 + (n + 1) - 1 = n + 1 + n by omega, hsplit]

/-! ## A ball with a hole -/

section Punctured

variable {N : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- **The divergence theorem on a ball with a hole**: for `F` of class `C¹` off `z₀` near the
closed ball `B̄(c, R)`, and `B̄(z₀, ε) ⊆ B(c, R)`,
`∫_{B(c, R) ∖ B(z₀, ε)} div F = R^{N−1} ∫ F(c + Rω) ω dσ − ε^{N−1} ∫ F(z₀ + εω) ω dσ`: the
ball theorem twice, for `(1 − χ) F`, `χ` a bump equal to `1` near `z₀`. -/
theorem integral_ball_sdiff_ball_ballDiv (hN : 0 < N)
    {F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) →L[ℝ] V}
    {U : Set (EuclideanSpace ℝ (Fin N))} (hU : IsOpen U) {z₀ : EuclideanSpace ℝ (Fin N)}
    (hF : ContDiffOn ℝ 1 F (U \ {z₀})) {c : EuclideanSpace ℝ (Fin N)} {R ε : ℝ} (hR : 0 < R)
    (hε : 0 < ε) (hball : closedBall c R ⊆ U) (hz : closedBall z₀ ε ⊆ ball c R) :
    ∫ x in ball c R \ ball z₀ ε, ballDiv F x =
      sphereFlux (fun y => F (c + y)) R - sphereFlux (fun y => F (z₀ + y)) ε := by
  let χ : ContDiffBump z₀ := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  set G : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) →L[ℝ] V := fun x => (1 - χ x) • F x
  have hFG : ∀ x, ε / 2 < dist x z₀ → G =ᶠ[𝓝 x] F := fun x hx => by
    filter_upwards [isOpen_lt continuous_const (continuous_id.dist continuous_const) |>.mem_nhds hx]
      with y hy
    have h0 : χ y = 0 := χ.zero_of_le_dist (show ε / 2 ≤ dist y z₀ from le_of_lt hy)
    simp only [G, h0, sub_zero, one_smul]
  have hG : ContDiffOn ℝ 1 G U := by
    intro x hx
    by_cases hx0 : x ∈ ball z₀ (ε / 4)
    · have hev : G =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [isOpen_ball.mem_nhds hx0] with y hy
        simp only [G, χ.one_of_mem_closedBall (ball_subset_closedBall hy), sub_self, zero_smul]
      exact (contDiffAt_const.congr_of_eventuallyEq hev).contDiffWithinAt
    · have hxz : x ≠ z₀ := fun h => hx0 (h ▸ mem_ball_self (by positivity))
      have hxU : U \ {z₀} ∈ 𝓝 x := (hU.sdiff isClosed_singleton).mem_nhds ⟨hx, hxz⟩
      exact ((contDiffAt_const.sub χ.contDiffAt).smul (hF.contDiffAt hxU)).contDiffWithinAt
  have hzU : closedBall z₀ ε ⊆ U := hz.trans (ball_subset_closedBall.trans hball)
  have h1 := integral_ball_ballDiv_center hN hU hG c hR hball
  have h2 := integral_ball_ballDiv_center hN hU hG z₀ hε hzU
  have hint : IntegrableOn (ballDiv G) (ball c R) :=
    ((continuousOn_ballDiv hU hG).mono hball).integrableOn_compact (isCompact_closedBall c R)
      |>.mono_set ball_subset_closedBall
  have hsub : ball z₀ ε ⊆ ball c R := ball_subset_closedBall.trans hz
  have heq : ∫ x in ball c R \ ball z₀ ε, ballDiv F x = ∫ x in ball c R \ ball z₀ ε, ballDiv G x := by
    refine setIntegral_congr_fun (measurableSet_ball.diff measurableSet_ball) fun x hx => ?_
    have hd : ε / 2 < dist x z₀ := by
      have := hx.2; rw [mem_ball, not_lt] at this; linarith
    simp only [ballDiv, (hFG x hd).fderiv_eq]
  rw [heq, setIntegral_sdiff measurableSet_ball hint hsub, h1, h2]
  congr 1
  · refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    have hd : ε / 2 < dist (c + R • (u : EuclideanSpace ℝ (Fin N))) z₀ := by
      have hnot : c + R • (u : EuclideanSpace ℝ (Fin N)) ∉ closedBall z₀ ε := fun h => by
        have := hz h
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hR.le,
          norm_coe_unitSphere, mul_one] at this
        exact lt_irrefl _ this
      rw [mem_closedBall, not_le] at hnot
      linarith
    have h0 : χ (c + R • (u : EuclideanSpace ℝ (Fin N))) = 0 :=
      χ.zero_of_le_dist (show ε / 2 ≤ _ from hd.le)
    simp only [G, h0, sub_zero, one_smul]
  · refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    have hd : ε / 2 < dist (z₀ + ε • (u : EuclideanSpace ℝ (Fin N))) z₀ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hε.le,
        norm_coe_unitSphere, mul_one]
      linarith
    have h0 : χ (z₀ + ε • (u : EuclideanSpace ℝ (Fin N))) = 0 :=
      χ.zero_of_le_dist (show ε / 2 ≤ _ from hd.le)
    simp only [G, h0, sub_zero, one_smul]

end Punctured

/-! ## The Bochner–Martinelli field -/

theorem ckBMRadiusSq_eq_norm_symm_sq (p : EuclideanPoint (n + 1) × EuclideanPoint (n + 1)) :
    ckBMRadiusSq p = ‖(ckBMSplitEquiv n).symm p‖ ^ 2 := by
  rw [← ckBMRadiusSq_ckBMSplit, ← ckBMSplitEquiv_apply, ContinuousLinearEquiv.apply_symm_apply]

theorem ckBMRadiusSq_ne_zero {p : EuclideanPoint (n + 1) × EuclideanPoint (n + 1)} (hp : p ≠ 0) :
    ckBMRadiusSq p ≠ 0 := by
  rw [ckBMRadiusSq_eq_norm_symm_sq]
  refine pow_ne_zero 2 (norm_ne_zero_iff.2 fun h => hp ?_)
  have := congrArg (ckBMSplitEquiv n) h
  rwa [ContinuousLinearEquiv.apply_symm_apply, map_zero] at this

theorem zpow_neg_succ_eq_inv_pow (r : ℝ) : r ^ (-((n : ℤ) + 1)) = (r ^ (n + 1))⁻¹ := by
  rw [show -((n : ℤ) + 1) = -((n + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast]

theorem contDiff_ckBMRadiusSq {k : WithTop ℕ∞} : ContDiff ℝ k (ckBMRadiusSq (n := n)) :=
  (contDiff_euclideanNormSq.comp contDiff_fst).add (contDiff_euclideanNormSq.comp contDiff_snd)

/-- **`K₁(· − z)` is smooth off `z`.** -/
theorem contDiffOn_ckBMKernelOne_sub (z : EuclideanPoint (n + 1) × EuclideanPoint (n + 1)) :
    ContDiffOn ℝ 1 (fun q => 𝔈 n (ckBMKernelOne (q - z))) {q | q ≠ z} := fun q hq => by
  have hr : ckBMRadiusSq (q - z) ≠ 0 := ckBMRadiusSq_ne_zero (sub_ne_zero.2 hq)
  have hs : ContDiffAt ℝ 1 (fun q => (ckBMArea n)⁻¹ * (ckBMRadiusSq (q - z) ^ (n + 1))⁻¹) q :=
    contDiffAt_const.mul (ContDiffAt.inv
      ((contDiff_ckBMRadiusSq.comp (contDiff_id.sub contDiff_const)).pow (n + 1)).contDiffAt
      (pow_ne_zero _ hr))
  have hl : ContDiff ℝ 1 (fun q : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) =>
      ckParavectorConjCLM n (q - z).2) :=
    (ckParavectorConjCLM n).contDiff.comp (contDiff_snd.comp (contDiff_id.sub contDiff_const))
  refine (hs.smul hl.contDiffAt).contDiffWithinAt.congr_of_mem (fun y _ => ?_) hq
  rw [ckBMKernelOne, zpow_neg_succ_eq_inv_pow]
  simp [ckParavectorConjCLM_apply, map_smul]

/-- **`K₂(· − z)` is smooth off `z`.** -/
theorem contDiffOn_ckBMKernelTwo_sub (z : EuclideanPoint (n + 1) × EuclideanPoint (n + 1)) :
    ContDiffOn ℝ 1 (fun q => 𝔈 n (ckBMKernelTwo (q - z))) {q | q ≠ z} := fun q hq => by
  have hr : ckBMRadiusSq (q - z) ≠ 0 := ckBMRadiusSq_ne_zero (sub_ne_zero.2 hq)
  have hs : ContDiffAt ℝ 1 (fun q => (ckBMArea n)⁻¹ * (ckBMRadiusSq (q - z) ^ (n + 1))⁻¹) q :=
    contDiffAt_const.mul (ContDiffAt.inv
      ((contDiff_ckBMRadiusSq.comp (contDiff_id.sub contDiff_const)).pow (n + 1)).contDiffAt
      (pow_ne_zero _ hr))
  have hl : ContDiff ℝ 1 (fun q : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) =>
      ckParavectorConjCLM n (q - z).1) :=
    (ckParavectorConjCLM n).contDiff.comp (contDiff_fst.comp (contDiff_id.sub contDiff_const))
  refine (hs.smul hl.contDiffAt).contDiffWithinAt.congr_of_mem (fun y _ => ?_) hq
  rw [ckBMKernelTwo, zpow_neg_succ_eq_inv_pow]
  simp [ckParavectorConjCLM_apply, map_smul]

theorem ckPointDirac_comp_sub (G : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n)
    (a y : EuclideanPoint (n + 1)) :
    ckPointDirac (fun v => G (v - a)) y = ckPointDirac G (y - a) := by
  simp only [ckPointDirac, ckPartial_comp_sub]

/-- **The divergence of the Bochner–Martinelli field** off `z`:
`(f D_v) K₁ + f (D_v K₁) + (K₂ D_u) f + K₂ (D_u f) = (f D_v) K₁ + K₂ (D_u f)`, by
[BPbm, Proposition 2.1]. -/
theorem ballDiv_ckBMField_kernel {Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))}
    (hΩ : IsOpen Ω) {f : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : ContDiffOn ℝ 1 (fun q => 𝔈 n (f q)) Ω) (z : EuclideanPoint (n + 1) × EuclideanPoint (n + 1))
    {w : EuclideanSpace ℝ (Fin (n + 1 + (n + 1)))} (hw : ckBMSplit w ∈ Ω) (hwz : ckBMSplit w ≠ z) :
    ballDiv (ckBMField f (fun q => ckBMKernelOne (q - z)) (fun q => ckBMKernelTwo (q - z)) f) w =
      𝔈 n (ckPointRightDirac (fun v => f ((ckBMSplit w).1, v)) (ckBMSplit w).2 *
          ckBMKernelOne (ckBMSplit w - z) +
        ckBMKernelTwo (ckBMSplit w - z) * ckPointDirac (fun u => f (u, (ckBMSplit w).2)) (ckBMSplit w).1) := by
  set q := ckBMSplit w
  have hΩ' : IsOpen (Ω ∩ {q | q ≠ z}) := hΩ.inter isOpen_ne
  rw [ballDiv_ckBMField hΩ' (hf.mono inter_subset_left)
    ((contDiffOn_ckBMKernelOne_sub z).mono inter_subset_right)
    ((contDiffOn_ckBMKernelTwo_sub z).mono inter_subset_right) (hf.mono inter_subset_left) ⟨hw, hwz⟩]
  have hp : ckBMRadiusSq (q - z) ≠ 0 := ckBMRadiusSq_ne_zero (sub_ne_zero.2 hwz)
  have h1 : ckPointDirac (fun v => ckBMKernelOne ((q.1, v) - z)) q.2 =
      ckPointDirac (fun y => ckBMKernelOne ((q - z).1, y)) (q - z).2 := by
    exact ckPointDirac_comp_sub (fun y => ckBMKernelOne ((q - z).1, y)) z.2 q.2
  have h2 : ckPointRightDirac (fun u => ckBMKernelTwo ((u, q.2) - z)) q.1 =
      ckPointRightDirac (fun x => ckBMKernelTwo (x, (q - z).2)) (q - z).1 := by
    have := congrFun (ckPointRightDirac_comp_sub (fun x => ckBMKernelTwo (x, (q - z).2)) z.1) q.1
    rw [show (fun u => ckBMKernelTwo ((u, q.2) - z)) =
      fun u => ckBMKernelTwo (u - z.1, (q - z).2) from rfl, this]
    rfl
  have h0 := ckPointDirac_ckBMKernelOne_add_ckPointRightDirac_ckBMKernelTwo hp
  rw [ckPointDirac_ckBMKernelOne hp] at h0
  rw [h1, h2, ckPointDirac_ckBMKernelOne hp]
  set s₁ := algebraMap ℝ (EuclideanCliffordAlgebra n) ((ckBMArea n)⁻¹ * (2 * (-((n : ℝ) + 1)) *
    ckBMRadiusSq (q - z) ^ (-((n : ℤ) + 1) - 1) * euclideanNormSq (q - z).2 +
      ((n : ℝ) + 1) * ckBMRadiusSq (q - z) ^ (-((n : ℤ) + 1))))
  set s₂ := ckPointRightDirac (fun x => ckBMKernelTwo (x, (q - z).2)) (q - z).1
  have hc : f q * s₁ + s₂ * f q = 0 := by
    rw [show f q * s₁ = s₁ * f q from (Algebra.commutes _ _).symm, ← add_mul, h0, zero_mul]
  congr 1
  rw [show ∀ A B : EuclideanCliffordAlgebra n, A + f q * s₁ + s₂ * f q + B = A + B + (f q * s₁ + s₂ * f q)
    from fun A B => by abel, hc, add_zero]

/-- **The flux over a small sphere around the pole** is the mean of `f` over that sphere:
`ε^{2n+1} ∫ (f ν̃_v K₁ + K₂ ν̃_u f)(z + εω) dσ(ω) = ω_{2n+2}⁻¹ ∫ f(z + εω) dσ(ω)`. -/
theorem sphereFlux_ckBMField_kernel
    (f : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n)
    (z : EuclideanPoint (n + 1) × EuclideanPoint (n + 1)) {ε : ℝ} (hε : 0 < ε) :
    sphereFlux (fun y => ckBMField f (fun q => ckBMKernelOne (q - z)) (fun q => ckBMKernelTwo (q - z))
      f ((ckBMSplitEquiv n).symm z + y)) ε =
      (ckBMArea n)⁻¹ • ∫ u, 𝔈 n (f (z + ε • ckBMSplit u)) ∂sphereMeasure (n + 1 + (n + 1)) := by
  rw [sphereFlux, ← integral_smul]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  set p := ckBMSplit (u : EuclideanSpace ℝ (Fin (n + 1 + (n + 1))))
  have hsplit : ckBMSplit ((ckBMSplitEquiv n).symm z + ε • (u : EuclideanSpace ℝ (Fin (n + 1 + (n + 1))))) =
      z + ε • p := by
    rw [← ckBMSplitEquiv_apply, map_add, map_smul, ContinuousLinearEquiv.apply_symm_apply]
    rfl
  have hp : ckBMRadiusSq p = 1 := by
    rw [ckBMRadiusSq_ckBMSplit, norm_coe_unitSphere, one_pow]
  have hR : ckBMRadiusSq (ε • p) = ε ^ 2 := by
    simp only [ckBMRadiusSq, Prod.smul_fst, Prod.smul_snd, euclideanNormSq, Pi.smul_apply, smul_eq_mul,
      mul_pow, ← Finset.mul_sum, ← mul_add]
    rw [show ∑ i, p.1 i ^ 2 + ∑ i, p.2 i ^ 2 = ckBMRadiusSq p from rfl, hp, mul_one]
  have hscal : ε ^ (n + 1 + (n + 1) - 1) * ((ckBMArea n)⁻¹ * (ε ^ 2) ^ (-((n : ℤ) + 1)) * ε) =
      (ckBMArea n)⁻¹ := by
    rw [show n + 1 + (n + 1) - 1 = 2 * n + 1 by omega, show (-((n : ℤ) + 1)) = -((n + 1 : ℕ) : ℤ) by
      push_cast; ring, zpow_neg, zpow_natCast, ← pow_mul]
    field_simp
    ring
  set c := (ckBMArea n)⁻¹ * (ε ^ 2) ^ (-((n : ℤ) + 1))
  have e1 : ∀ a : EuclideanCliffordAlgebra n, a * ckParavectorPoint p.2 * ckBMKernelOne (ε • p) =
      (c * ε * euclideanNormSq p.2) • a := fun a => by
    rw [ckBMKernelOne, hR, Prod.smul_snd, map_smul, smul_smul, mul_smul_comm, mul_assoc a,
      ckParavectorPoint_mul_ckParavectorConjLinear, ← Algebra.commutes, ← Algebra.smul_def, smul_smul]
  have e2 : ∀ a : EuclideanCliffordAlgebra n, ckBMKernelTwo (ε • p) * ckParavectorPoint p.1 * a =
      (c * ε * euclideanNormSq p.1) • a := fun a => by
    rw [ckBMKernelTwo, hR, Prod.smul_fst, map_smul, smul_smul, smul_mul_assoc, smul_mul_assoc,
      ckParavectorConjLinear_mul_ckParavectorPoint, ← Algebra.smul_def, smul_smul]
  have hsum : c * ε * euclideanNormSq p.2 + c * ε * euclideanNormSq p.1 = c * ε := by
    rw [← mul_add, add_comm, show euclideanNormSq p.1 + euclideanNormSq p.2 = ckBMRadiusSq p from rfl,
      hp, mul_one]
  simp only [ckBMField_apply, hsplit, add_sub_cancel_left]
  rw [e1, e2, ← add_smul, hsum, map_smul, smul_smul, hscal]

/-! ## The volume term -/

/-- `|w − z₀|^{1−N}` is integrable on balls of `ℝᴺ`. -/
theorem integrableOn_norm_sub_rpow_one_sub {N : ℕ} (hN : 0 < N) (z₀ : EuclideanSpace ℝ (Fin N))
    (r : ℝ) : IntegrableOn (fun w => ‖w - z₀‖ ^ (1 - (N : ℝ))) (ball z₀ r) := by
  have h0 : IntegrableOn (fun w : EuclideanSpace ℝ (Fin N) => ‖w‖ ^ (1 - (N : ℝ))) (ball 0 r) := by
    have h := integrableOn_euclideanNorm_rpow_ball hN (s := 1 - (N : ℝ)) (by linarith) r
    rw [← measurePreserving_euclideanSpaceEquiv.integrableOn_comp_preimage
      (euclideanSpaceEquiv N).toHomeomorph.measurableEmbedding] at h
    have hpre : (euclideanSpaceEquiv N) ⁻¹' {x | euclideanNorm x < r} = ball 0 r := by
      ext w; simp [euclideanNorm_euclideanSpaceEquiv]
    rw [hpre] at h
    exact h.congr_fun (fun w _ => by simp [euclideanNorm_euclideanSpaceEquiv]) measurableSet_ball
  have hpre : (fun w : EuclideanSpace ℝ (Fin N) => w - z₀) ⁻¹' ball 0 r = ball z₀ r := by
    ext w; simp [dist_eq_norm]
  rw [← hpre]
  exact ((measurePreserving_sub_right volume z₀).integrableOn_comp_preimage
    (Homeomorph.subRight z₀).measurableEmbedding).2 h0

/-- **The size of the kernels**: `|K₁(w)|, |K₂(w)| ≤ C |w|^{1−(2n+2)}`. -/
theorem exists_norm_ckBMKernel_le : ∃ C : ℝ, ∀ w : EuclideanSpace ℝ (Fin (n + 1 + (n + 1))), w ≠ 0 →
    ‖𝔈 n (ckBMKernelOne (ckBMSplit w))‖ ≤ C * ‖w‖ ^ (1 - ((n + 1 + (n + 1) : ℕ) : ℝ)) ∧
      ‖𝔈 n (ckBMKernelTwo (ckBMSplit w))‖ ≤ C * ‖w‖ ^ (1 - ((n + 1 + (n + 1) : ℕ) : ℝ)) := by
  set Θ : EuclideanSpace ℝ (Fin (n + 1 + (n + 1))) →L[ℝ] EuclideanPoint (n + 1) × EuclideanPoint (n + 1) :=
    (ckBMSplitEquiv n).toContinuousLinearMap
  refine ⟨(ckBMArea n)⁻¹ * ‖ckParavectorConjCLM n‖ * ‖Θ‖, fun w hw => ?_⟩
  have hw0 : 0 < ‖w‖ := norm_pos_iff.2 hw
  have hA : 0 ≤ (ckBMArea n)⁻¹ := inv_nonneg.2 measureReal_nonneg
  have hR : ckBMRadiusSq (ckBMSplit w) = ‖w‖ ^ 2 := ckBMRadiusSq_ckBMSplit w
  have hpow : ((‖w‖ ^ 2) ^ (n + 1))⁻¹ * ‖w‖ = ‖w‖ ^ (1 - ((n + 1 + (n + 1) : ℕ) : ℝ)) := by
    rw [Real.rpow_sub hw0, Real.rpow_one, Real.rpow_natCast, ← pow_mul,
      show 2 * (n + 1) = n + 1 + (n + 1) by ring, inv_mul_eq_div]
  have hΘw : ‖ckBMSplit w‖ ≤ ‖Θ‖ * ‖w‖ := Θ.le_opNorm w
  have key : ∀ v : EuclideanPoint (n + 1), ‖v‖ ≤ ‖ckBMSplit w‖ →
      ‖𝔈 n (((ckBMArea n)⁻¹ * ckBMRadiusSq (ckBMSplit w) ^ (-((n : ℤ) + 1))) •
        ckParavectorConjLinear n v)‖ ≤
        (ckBMArea n)⁻¹ * ‖ckParavectorConjCLM n‖ * ‖Θ‖ * ‖w‖ ^ (1 - ((n + 1 + (n + 1) : ℕ) : ℝ)) := by
    intro v hv
    rw [map_smul, norm_smul, ← ckParavectorConjCLM_apply, hR, zpow_neg_succ_eq_inv_pow,
      Real.norm_of_nonneg (mul_nonneg hA (inv_nonneg.2 (by positivity))), ← hpow]
    calc (ckBMArea n)⁻¹ * ((‖w‖ ^ 2) ^ (n + 1))⁻¹ * ‖ckParavectorConjCLM n v‖
        ≤ (ckBMArea n)⁻¹ * ((‖w‖ ^ 2) ^ (n + 1))⁻¹ * (‖ckParavectorConjCLM n‖ * (‖Θ‖ * ‖w‖)) := by
          gcongr
          exact ((ckParavectorConjCLM n).le_opNorm v).trans (by gcongr; exact hv.trans hΘw)
      _ = _ := by ring
  exact ⟨key _ (norm_snd_le _), key _ (norm_fst_le _)⟩

/-- The `v`-slice right Dirac operator of a `C¹` function has continuous coordinates. -/
theorem continuousOn_coords_ckPointRightDirac_slice_snd
    {Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))} (hΩ : IsOpen Ω)
    {f : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : ContDiffOn ℝ 1 (fun q => 𝔈 n (f q)) Ω) :
    ContinuousOn (fun q => 𝔈 n (ckPointRightDirac (fun v => f (q.1, v)) q.2)) Ω := by
  have hD := hf.continuousOn_fderiv_of_isOpen hΩ le_rfl
  have hcont : ContinuousOn (fun q => fderiv ℝ (fun q => 𝔈 n (f q)) q (0, standardBasisVector 0) +
      ∑ i : Fin n, cliffordMulCoord n (fderiv ℝ (fun q => 𝔈 n (f q)) q (0, standardBasisVector i.succ))
        (𝔈 n (ιₙ (standardBasisVector i)))) Ω :=
    (hD.clm_apply continuousOn_const).add (continuousOn_finsetSum _ fun i _ =>
      ((cliffordMulCoord n).continuous.comp_continuousOn (hD.clm_apply continuousOn_const)).clm_apply
        continuousOn_const)
  refine hcont.congr fun q hq => ?_
  have hd := (hf.contDiffAt (hΩ.mem_nhds hq)).differentiableAt one_ne_zero
  simp only [ckPointRightDirac, ckPartial_slice_snd hd, map_add, map_sum, LinearEquiv.apply_symm_apply,
    ← cliffordMulCoord_apply]

/-- The `u`-slice Dirac operator of a `C¹` function has continuous coordinates. -/
theorem continuousOn_coords_ckPointDirac_slice_fst
    {Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))} (hΩ : IsOpen Ω)
    {f : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : ContDiffOn ℝ 1 (fun q => 𝔈 n (f q)) Ω) :
    ContinuousOn (fun q => 𝔈 n (ckPointDirac (fun u => f (u, q.2)) q.1)) Ω := by
  have hD := hf.continuousOn_fderiv_of_isOpen hΩ le_rfl
  have hcont : ContinuousOn (fun q => fderiv ℝ (fun q => 𝔈 n (f q)) q (standardBasisVector 0, 0) +
      ∑ i : Fin n, cliffordMulCoord n (𝔈 n (ιₙ (standardBasisVector i)))
        (fderiv ℝ (fun q => 𝔈 n (f q)) q (standardBasisVector i.succ, 0))) Ω :=
    (hD.clm_apply continuousOn_const).add (continuousOn_finsetSum _ fun i _ =>
      (cliffordMulCoord n (𝔈 n (ιₙ (standardBasisVector i)))).continuous.comp_continuousOn
        (hD.clm_apply continuousOn_const))
  refine hcont.congr fun q hq => ?_
  have hd := (hf.contDiffAt (hΩ.mem_nhds hq)).differentiableAt one_ne_zero
  simp only [ckPointDirac, ckPartial_slice_fst hd, map_add, map_sum, LinearEquiv.apply_symm_apply,
    ← cliffordMulCoord_apply]

theorem ckBMKernelOne_zero : ckBMKernelOne (0 : EuclideanPoint (n + 1) × EuclideanPoint (n + 1)) = 0 := by
  simp [ckBMKernelOne]

theorem ckBMKernelTwo_zero : ckBMKernelTwo (0 : EuclideanPoint (n + 1) × EuclideanPoint (n + 1)) = 0 := by
  simp [ckBMKernelTwo]

theorem ckBMSplit_sub_symm (w : EuclideanSpace ℝ (Fin (n + 1 + (n + 1))))
    (z : EuclideanPoint (n + 1) × EuclideanPoint (n + 1)) :
    ckBMSplit w - z = ckBMSplit (w - (ckBMSplitEquiv n).symm z) := by
  rw [← ckBMSplitEquiv_apply, ← ckBMSplitEquiv_apply, map_sub, ContinuousLinearEquiv.apply_symm_apply]

/-- **The volume term of the Bochner–Martinelli formula is integrable** on the ball:
`(f D_v) K₁(q − z) + K₂(q − z) (D_u f)`, of size `|q − z|^{−(2n+1)}`. -/
theorem integrableOn_ckBMVolume {Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))}
    (hΩ : IsOpen Ω) {c : EuclideanPoint (n + 1) × EuclideanPoint (n + 1)} {R : ℝ} (hR : 0 < R)
    (hsub : {q | ckBMRadiusSq (q - c) ≤ R ^ 2} ⊆ Ω)
    {f : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : ContDiffOn ℝ 1 (fun q => 𝔈 n (f q)) Ω) (z : EuclideanPoint (n + 1) × EuclideanPoint (n + 1)) :
    IntegrableOn (fun w => 𝔈 n (ckPointRightDirac (fun v => f ((ckBMSplit w).1, v)) (ckBMSplit w).2 *
        ckBMKernelOne (ckBMSplit w - z) +
      ckBMKernelTwo (ckBMSplit w - z) * ckPointDirac (fun u => f (u, (ckBMSplit w).2)) (ckBMSplit w).1))
      (ball ((ckBMSplitEquiv n).symm c) R) := by
  set c' := (ckBMSplitEquiv n).symm c
  set z₀ := (ckBMSplitEquiv n).symm z
  set M := cliffordMulCoord n
  have hcl : closedBall c' R ⊆ ckBMSplitEquiv n ⁻¹' Ω := by
    rw [← preimage_ckBMSplitEquiv_closedBall c hR.le]; exact preimage_mono hsub
  have hΘc := (ckBMSplitEquiv n).continuous.continuousOn (s := closedBall c' R)
  have hA := ((continuousOn_coords_ckPointRightDirac_slice_snd hΩ hf).comp hΘc fun w hw => hcl hw)
  have hB := ((continuousOn_coords_ckPointDirac_slice_fst hΩ hf).comp hΘc fun w hw => hcl hw)
  obtain ⟨MA, hMA⟩ := (isCompact_closedBall c' R).exists_bound_of_continuousOn hA
  obtain ⟨MB, hMB⟩ := (isCompact_closedBall c' R).exists_bound_of_continuousOn hB
  obtain ⟨C, hC⟩ := exists_norm_ckBMKernel_le (n := n)
  set g : EuclideanSpace ℝ (Fin (n + 1 + (n + 1))) → ℝ := fun w =>
    ‖M‖ * (|MA| * |C| + |C| * |MB|) * ‖w - z₀‖ ^ (1 - ((n + 1 + (n + 1) : ℕ) : ℝ))
  have hg : IntegrableOn g (ball c' R) :=
    ((integrableOn_norm_sub_rpow_one_sub (by omega) z₀ (R + dist c' z₀)).mono_set
      (ball_subset_ball' le_rfl)).const_mul _
  have hcont : ContinuousOn (fun w => 𝔈 n (ckPointRightDirac (fun v => f ((ckBMSplit w).1, v))
      (ckBMSplit w).2 * ckBMKernelOne (ckBMSplit w - z) + ckBMKernelTwo (ckBMSplit w - z) *
        ckPointDirac (fun u => f (u, (ckBMSplit w).2)) (ckBMSplit w).1)) (ball c' R \ {z₀}) := by
    have hne : ∀ w ∈ ball c' R \ {z₀}, ckBMSplitEquiv n w ∈ {q | q ≠ z} := fun w hw h => hw.2 (by
      rw [mem_singleton_iff, show z₀ = (ckBMSplitEquiv n).symm z from rfl, ← h,
        ContinuousLinearEquiv.symm_apply_apply])
    have hK1 := ((contDiffOn_ckBMKernelOne_sub z).continuousOn.comp
      (ckBMSplitEquiv n).continuous.continuousOn hne)
    have hK2 := ((contDiffOn_ckBMKernelTwo_sub z).continuousOn.comp
      (ckBMSplitEquiv n).continuous.continuousOn hne)
    have hsd : ball c' R \ {z₀} ⊆ closedBall c' R := sdiff_subset.trans ball_subset_closedBall
    have hA' := hA.mono hsd
    have hB' := hB.mono hsd
    refine ((M.continuous₂.comp_continuousOn (hA'.prodMk hK1)).add
      (M.continuous₂.comp_continuousOn (hK2.prodMk hB'))).congr fun w _ => ?_
    simp only [Pi.add_apply, Function.comp_apply, Function.uncurry_apply_pair, map_add,
      ckBMSplitEquiv_apply, M, cliffordMulCoord_apply]
  have hmeas : AEStronglyMeasurable (fun w => 𝔈 n (ckPointRightDirac (fun v => f ((ckBMSplit w).1, v))
      (ckBMSplit w).2 * ckBMKernelOne (ckBMSplit w - z) + ckBMKernelTwo (ckBMSplit w - z) *
        ckPointDirac (fun u => f (u, (ckBMSplit w).2)) (ckBMSplit w).1)) (volume.restrict (ball c' R)) := by
    rw [← Measure.restrict_congr_set (sdiff_null_ae_eq_self (measure_singleton z₀))]
    exact hcont.aestronglyMeasurable (measurableSet_ball.diff (measurableSet_singleton z₀))
  refine Integrable.mono' hg hmeas ((ae_restrict_iff' measurableSet_ball).2 (ae_of_all _ fun w hw => ?_))
  have hw' := ball_subset_closedBall hw
  have hsplit := ckBMSplit_sub_symm w z
  by_cases hwz : w = z₀
  · subst hwz
    rw [hsplit, sub_self, show ckBMSplit (0 : EuclideanSpace ℝ (Fin (n + 1 + (n + 1)))) = 0 from
      map_zero (ckBMSplitEquiv n), ckBMKernelOne_zero, ckBMKernelTwo_zero, mul_zero, zero_mul,
      add_zero, map_zero, norm_zero]
    positivity
  · have hw0 : w - z₀ ≠ 0 := sub_ne_zero.2 hwz
    obtain ⟨hC1, hC2⟩ := hC _ hw0
    rw [← hsplit] at hC1 hC2
    have hA1 := hMA w hw'
    have hB1 := hMB w hw'
    simp only [Function.comp_apply, ckBMSplitEquiv_apply] at hA1 hB1
    rw [map_add, ← cliffordMulCoord_apply, ← cliffordMulCoord_apply]
    set r := ‖w - z₀‖ ^ (1 - ((n + 1 + (n + 1) : ℕ) : ℝ))
    have hr : 0 ≤ r := by positivity
    calc ‖M (𝔈 n (ckPointRightDirac (fun v => f ((ckBMSplit w).1, v)) (ckBMSplit w).2))
          (𝔈 n (ckBMKernelOne (ckBMSplit w - z))) +
        M (𝔈 n (ckBMKernelTwo (ckBMSplit w - z)))
          (𝔈 n (ckPointDirac (fun u => f (u, (ckBMSplit w).2)) (ckBMSplit w).1))‖
        ≤ ‖M‖ * |MA| * (|C| * r) + ‖M‖ * (|C| * r) * |MB| := by
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · refine (M.le_opNorm₂ _ _).trans ?_
            gcongr
            · exact hA1.trans (le_abs_self _)
            · exact hC1.trans (by gcongr; exact le_abs_self _)
          · refine (M.le_opNorm₂ _ _).trans ?_
            gcongr
            · exact hC2.trans (by gcongr; exact le_abs_self _)
            · exact hB1.trans (le_abs_self _)
      _ = g w := by simp only [g, r]; ring

/-! ## The Bochner–Martinelli formula -/

/-- **[BPbm, Theorem 2.3]**, the Bochner–Martinelli formula on a ball: for `f` of class `C¹` near
the closed ball `M`, `∫_{∂M} (f ν̃_v K₁(q − z) + K₂(q − z) ν̃_u f) dS
− ∫_M ((f D_v) K₁(q − z) + K₂(q − z)(D_u f))` is `f(z)` in `M̊` and `0` off `M`.  Inside,
Stokes' theorem on `M` minus a small ball around `z`, where the flux is the mean of `f` over the
small sphere, and the volume term is integrable. -/
theorem ckBMFlux_sub_integral {Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))}
    (hΩ : IsOpen Ω) {c : EuclideanPoint (n + 1) × EuclideanPoint (n + 1)} {R : ℝ} (hR : 0 < R)
    (hsub : {q | ckBMRadiusSq (q - c) ≤ R ^ 2} ⊆ Ω)
    {f : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : ContDiffOn ℝ 1 (fun q => 𝔈 n (f q)) Ω) (z : EuclideanPoint (n + 1) × EuclideanPoint (n + 1))
    (hzS : ckBMRadiusSq (z - c) ≠ R ^ 2) :
    ckBMFlux c R f z - ∫ q in {q | ckBMRadiusSq (q - c) < R ^ 2}, 𝔈 n
        (ckPointRightDirac (fun v => f (q.1, v)) q.2 * ckBMKernelOne (q - z) +
          ckBMKernelTwo (q - z) * ckPointDirac (fun u => f (u, q.2)) q.1) =
      if ckBMRadiusSq (z - c) < R ^ 2 then 𝔈 n (f z) else 0 := by
  set Θ := ckBMSplitEquiv n
  set c' := Θ.symm c
  set z₀ := Θ.symm z
  set F := ckBMField f (fun q => ckBMKernelOne (q - z)) (fun q => ckBMKernelTwo (q - z)) f
  have hU : IsOpen (Θ ⁻¹' Ω) := hΩ.preimage Θ.continuous
  have hcl : closedBall c' R ⊆ Θ ⁻¹' Ω := by
    rw [← preimage_ckBMSplitEquiv_closedBall c hR.le]; exact preimage_mono hsub
  have hΘz : ∀ w, Θ w = z → w = z₀ := fun w h => by
    rw [show z₀ = Θ.symm z from rfl, ← h, ContinuousLinearEquiv.symm_apply_apply]
  have hF : ContDiffOn ℝ 1 F (Θ ⁻¹' Ω \ {z₀}) :=
    (contDiffOn_ckBMField (hf.mono inter_subset_left)
      ((contDiffOn_ckBMKernelOne_sub z).mono inter_subset_right)
      ((contDiffOn_ckBMKernelTwo_sub z).mono inter_subset_right) (hf.mono inter_subset_left)).mono
      fun w hw => ⟨hw.1, fun h => hw.2 (hΘz w h)⟩
  have hdivV : ∀ w ∈ Θ ⁻¹' Ω, w ≠ z₀ → ballDiv F w = 𝔈 n
      (ckPointRightDirac (fun v => f ((ckBMSplit w).1, v)) (ckBMSplit w).2 *
        ckBMKernelOne (ckBMSplit w - z) +
      ckBMKernelTwo (ckBMSplit w - z) * ckPointDirac (fun u => f (u, (ckBMSplit w).2)) (ckBMSplit w).1) :=
    fun w hw hwz => ballDiv_ckBMField_kernel hΩ hf z hw fun h => hwz (hΘz w h)
  have hflux : sphereFlux (fun y => F (c' + y)) R = ckBMFlux c R f z := by
    rw [sphereFlux, ckBMFlux]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    have hsplit : ckBMSplit (c' + R • (u : EuclideanSpace ℝ (Fin (n + 1 + (n + 1))))) =
        c + R • ckBMSplit u := by
      rw [← ckBMSplitEquiv_apply, map_add, map_smul, ContinuousLinearEquiv.apply_symm_apply]
      rfl
    simp only [F, ckBMField_apply, show n + 1 + (n + 1) - 1 = n + 1 + n by omega, hsplit]
  have hint := integrableOn_ckBMVolume hΩ hR hsub hf z
  rw [setIntegral_ckBMBall _ c hR.le]
  simp only [ckBMSplitEquiv_apply]
  by_cases hin : ckBMRadiusSq (z - c) < R ^ 2
  · simp only [hin, ↓reduceIte]
    have hz₀ : z₀ ∈ ball c' R := by
      rw [← preimage_ckBMSplitEquiv_ball c hR.le]
      show ckBMRadiusSq (Θ z₀ - c) < R ^ 2
      rwa [ContinuousLinearEquiv.apply_symm_apply]
    have hz₀' := mem_ball.1 hz₀
    set δ := (R - dist z₀ c') / 2
    have hδ : 0 < δ := by simp only [δ]; linarith
    have hδball : closedBall z₀ δ ⊆ ball c' R := fun w hw => by
      rw [mem_closedBall] at hw
      rw [mem_ball]
      calc dist w c' ≤ dist w z₀ + dist z₀ c' := dist_triangle _ _ _
        _ < R := by simp only [δ] at hw; linarith
    set ε : ℕ → ℝ := fun k => δ / ((k + 2 : ℕ) : ℝ)
    have hε : ∀ k, 0 < ε k := fun k => by positivity
    have hεδ : ∀ k, ε k ≤ δ := fun k =>
      div_le_self hδ.le (by exact_mod_cast (by omega : 1 ≤ k + 2))
    have hεball : ∀ k, closedBall z₀ (ε k) ⊆ ball c' R := fun k =>
      (closedBall_subset_closedBall (hεδ k)).trans hδball
    have hεlim : Tendsto ε atTop (𝓝 0) :=
      (tendsto_const_div_atTop_nhds_zero_nat δ).comp (tendsto_add_atTop_nat 2)
    -- Stokes on the ball with a hole, for every `k`
    have hk : ∀ k, (∫ w in ball c' R, 𝔈 n
        (ckPointRightDirac (fun v => f ((ckBMSplit w).1, v)) (ckBMSplit w).2 *
          ckBMKernelOne (ckBMSplit w - z) +
        ckBMKernelTwo (ckBMSplit w - z) * ckPointDirac (fun u => f (u, (ckBMSplit w).2)) (ckBMSplit w).1)) -
        ∫ w in ball z₀ (ε k), 𝔈 n
        (ckPointRightDirac (fun v => f ((ckBMSplit w).1, v)) (ckBMSplit w).2 *
          ckBMKernelOne (ckBMSplit w - z) +
        ckBMKernelTwo (ckBMSplit w - z) * ckPointDirac (fun u => f (u, (ckBMSplit w).2)) (ckBMSplit w).1) =
        ckBMFlux c R f z - (ckBMArea n)⁻¹ •
          ∫ u, 𝔈 n (f (z + ε k • ckBMSplit u)) ∂sphereMeasure (n + 1 + (n + 1)) := by
      intro k
      have hann := integral_ball_sdiff_ball_ballDiv (by omega) hU hF hR (hε k) hcl (hεball k)
      rw [hflux, sphereFlux_ckBMField_kernel f z (hε k)] at hann
      rw [← hann, ← setIntegral_sdiff measurableSet_ball hint (ball_subset_closedBall.trans (hεball k))]
      refine setIntegral_congr_fun (measurableSet_ball.diff measurableSet_ball) fun w hw => ?_
      have hwz : w ≠ z₀ := fun h => hw.2 (h ▸ mem_ball_self (hε k))
      exact (hdivV w (hcl (ball_subset_closedBall hw.1)) hwz).symm
    -- the integral over the small ball tends to `0`
    have hlim1 : Tendsto (fun k => ∫ w in ball z₀ (ε k), 𝔈 n
        (ckPointRightDirac (fun v => f ((ckBMSplit w).1, v)) (ckBMSplit w).2 *
          ckBMKernelOne (ckBMSplit w - z) +
        ckBMKernelTwo (ckBMSplit w - z) * ckPointDirac (fun u => f (u, (ckBMSplit w).2)) (ckBMSplit w).1))
        atTop (𝓝 0) := by
      have hanti : Antitone fun k => ball z₀ (ε k) := fun i j hij =>
        ball_subset_ball (div_le_div_of_nonneg_left hδ.le (by positivity)
          (by exact_mod_cast (by omega : i + 2 ≤ j + 2)))
      have h := tendsto_setIntegral_of_antitone (μ := volume) (fun k => measurableSet_ball) hanti
        ⟨0, hint.mono_set (ball_subset_closedBall.trans (hεball 0))⟩
      have hinter : (⋂ k, ball z₀ (ε k)) = {z₀} := by
        ext w
        simp only [mem_iInter, mem_ball, mem_singleton_iff]
        constructor
        · intro hw
          by_contra hne
          obtain ⟨k, hk⟩ := (hεlim.eventually (gt_mem_nhds (dist_pos.2 hne))).exists
          exact lt_asymm (hw k) hk
        · rintro rfl k
          simpa using hε k
      rwa [hinter, setIntegral_measure_zero _ (measure_singleton z₀)] at h
    -- the mean over the small sphere tends to `f(z)`
    have hlim2 : Tendsto (fun k => (ckBMArea n)⁻¹ •
        ∫ u, 𝔈 n (f (z + ε k • ckBMSplit u)) ∂sphereMeasure (n + 1 + (n + 1))) atTop
        (𝓝 (𝔈 n (f z))) := by
      have hK : IsCompact (Θ '' closedBall z₀ δ) := (isCompact_closedBall z₀ δ).image Θ.continuous
      have hKΩ : Θ '' closedBall z₀ δ ⊆ Ω := by
        rintro _ ⟨w, hw, rfl⟩
        exact hcl (ball_subset_closedBall (hδball hw))
      obtain ⟨Mf, hMf⟩ := hK.exists_bound_of_continuousOn (hf.continuousOn.mono hKΩ)
      have hmem : ∀ k (u : unitSphere (n + 1 + (n + 1))),
          z + ε k • ckBMSplit u ∈ Θ '' closedBall z₀ δ := fun k u => by
        refine ⟨z₀ + ε k • (u : EuclideanSpace ℝ (Fin (n + 1 + (n + 1)))), ?_, ?_⟩
        · rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg (hε k).le, norm_coe_unitSphere, mul_one]
          exact hεδ k
        · rw [map_add, map_smul, ContinuousLinearEquiv.apply_symm_apply]
          rfl
      have hfz : ContinuousAt (fun q => 𝔈 n (f q)) z := by
        have hzΩ : z ∈ Ω := hsub (le_of_lt hin)
        exact hf.continuousOn.continuousAt (hΩ.mem_nhds hzΩ)
      have hmeasK : ∀ k, AEStronglyMeasurable
          (fun u : unitSphere (n + 1 + (n + 1)) => 𝔈 n (f (z + ε k • ckBMSplit u)))
          (sphereMeasure (n + 1 + (n + 1))) := fun k => by
        have hc : Continuous fun u : unitSphere (n + 1 + (n + 1)) => z + ε k • ckBMSplit u := by
          have h1 : Continuous fun u : unitSphere (n + 1 + (n + 1)) => Θ u :=
            Θ.continuous.comp continuous_subtype_val
          exact continuous_const.add (h1.const_smul (ε k))
        exact ((hf.continuousOn.mono hKΩ).comp_continuous hc (hmem k)).aestronglyMeasurable
      have hptK : ∀ u : unitSphere (n + 1 + (n + 1)),
          Tendsto (fun k => 𝔈 n (f (z + ε k • ckBMSplit u))) atTop (𝓝 (𝔈 n (f z))) := fun u => by
        have ht : Tendsto (fun k => z + ε k • ckBMSplit u) atTop (𝓝 z) := by
          simpa using tendsto_const_nhds.add
            (hεlim.smul_const (ckBMSplit (u : EuclideanSpace ℝ (Fin (n + 1 + (n + 1))))))
        exact hfz.tendsto.comp ht
      have hdct := tendsto_integral_of_dominated_convergence (μ := sphereMeasure (n + 1 + (n + 1)))
        (fun _ => Mf) hmeasK (integrable_const _) (fun k => ae_of_all _ fun u => hMf _ (hmem k u))
        (ae_of_all _ hptK)
      have h' := hdct.const_smul (ckBMArea n)⁻¹
      have hA : ckBMArea n ≠ 0 := (sphereMeasure_real_univ_pos (n := n + 1 + (n + 1)) (by omega)).ne'
      rwa [integral_const, smul_smul, show (sphereMeasure (n + 1 + (n + 1))).real univ = ckBMArea n
        from rfl, inv_mul_cancel₀ hA, one_smul] at h'
    have hlim := tendsto_nhds_unique (hlim1.const_sub _)
      ((hlim2.const_sub (ckBMFlux c R f z)).congr' (Eventually.of_forall fun k => (hk k).symm))
    rw [sub_zero] at hlim
    rw [hlim]
    abel
  · simp only [hin, ↓reduceIte]
    have hout : z₀ ∉ closedBall c' R := fun h => by
      rw [← preimage_ckBMSplitEquiv_closedBall c hR.le] at h
      have h' : ckBMRadiusSq (Θ z₀ - c) ≤ R ^ 2 := h
      rw [ContinuousLinearEquiv.apply_symm_apply] at h'
      exact hin (lt_of_le_of_ne h' hzS)
    have hcl' : closedBall c' R ⊆ Θ ⁻¹' Ω \ {z₀} := fun w hw =>
      ⟨hcl hw, fun h => hout ((mem_singleton_iff.1 h) ▸ hw)⟩
    have h := integral_ball_ballDiv_center (by omega) (hU.sdiff isClosed_singleton) hF c' hR hcl'
    rw [hflux] at h
    rw [← h, sub_eq_zero]
    refine setIntegral_congr_fun measurableSet_ball fun w hw => hdivV w
      (hcl (ball_subset_closedBall hw)) fun h' => hout (h' ▸ ball_subset_closedBall hw)

/-- **The Bochner–Martinelli formula inside the ball** [BPst, §4, Theorem]:
`f = T_{∂M} f − T_M ∂̄f` in `M̊` for `f` of class `C¹` near `M`. -/
theorem ckCoords_eq_ckBMFlux_sub_integral {Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))}
    (hΩ : IsOpen Ω) {c : EuclideanPoint (n + 1) × EuclideanPoint (n + 1)} {R : ℝ} (hR : 0 < R)
    (hsub : {q | ckBMRadiusSq (q - c) ≤ R ^ 2} ⊆ Ω)
    {f : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : ContDiffOn ℝ 1 (fun q => 𝔈 n (f q)) Ω)
    {z : EuclideanPoint (n + 1) × EuclideanPoint (n + 1)} (hz : ckBMRadiusSq (z - c) < R ^ 2) :
    𝔈 n (f z) = ckBMFlux c R f z - ∫ q in {q | ckBMRadiusSq (q - c) < R ^ 2}, 𝔈 n
        (ckPointRightDirac (fun v => f (q.1, v)) q.2 * ckBMKernelOne (q - z) +
          ckBMKernelTwo (q - z) * ckPointDirac (fun u => f (u, q.2)) q.1) := by
  have h := ckBMFlux_sub_integral hΩ hR hsub hf z hz.ne
  simp only [hz, ↓reduceIte] at h
  exact h.symm

theorem ckPartial_eq_zero_of_eventuallyEq_zero {g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    {y : EuclideanPoint (n + 1)} (h : g =ᶠ[𝓝 y] 0) (j : Fin (n + 1)) : ckPartial j g y = 0 := by
  have h' : (fun x => 𝔈 n (g x)) =ᶠ[𝓝 y] fun _ => 0 := h.mono fun x hx => by simp [hx]
  rw [ckPartial, h'.fderiv_eq]
  simp

theorem ckPointDirac_eq_zero_of_eventuallyEq_zero {g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    {y : EuclideanPoint (n + 1)} (h : g =ᶠ[𝓝 y] 0) : ckPointDirac g y = 0 := by
  simp [ckPointDirac, ckPartial_eq_zero_of_eventuallyEq_zero h]

theorem ckPointRightDirac_eq_zero_of_eventuallyEq_zero
    {g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} {y : EuclideanPoint (n + 1)}
    (h : g =ᶠ[𝓝 y] 0) : ckPointRightDirac g y = 0 := by
  simp [ckPointRightDirac, ckPartial_eq_zero_of_eventuallyEq_zero h]

/-- **[BPbm, Proposition 3.3]**, `dk = δ`: for a smooth test function `φ`,
`−∫ ((φ D_y) K₁ + K₂ (D_x φ)) dx dy = φ(0, 0)`: the Bochner–Martinelli formula on a ball containing
the support, where the boundary integral vanishes. -/
theorem neg_integral_ckBMKernel_eq {φ : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) →
    EuclideanCliffordAlgebra n} (hφ : ContDiff ℝ 1 (fun q => 𝔈 n (φ q))) (hφc : HasCompactSupport φ) :
    -∫ q, 𝔈 n (ckPointRightDirac (fun v => φ (q.1, v)) q.2 * ckBMKernelOne q +
        ckBMKernelTwo q * ckPointDirac (fun u => φ (u, q.2)) q.1) = 𝔈 n (φ 0) := by
  obtain ⟨B, hB⟩ := hφc.isCompact.exists_bound_of_continuousOn
    (contDiff_ckBMRadiusSq (k := 0)).continuous.continuousOn
  set R := |B| + 1
  have hR : 0 < R := by positivity
  have hsupp : ∀ q ∈ tsupport φ, ckBMRadiusSq q < R ^ 2 := fun q hq => by
    have h1 : ckBMRadiusSq q ≤ B := (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hB q hq)
    have h2 : |B| < R ^ 2 := by simp only [R]; nlinarith [abs_nonneg B]
    exact lt_of_le_of_lt (h1.trans (le_abs_self B)) h2
  have hzero : ∀ q, q ∉ tsupport φ → 𝔈 n (ckPointRightDirac (fun v => φ (q.1, v)) q.2 *
      ckBMKernelOne q + ckBMKernelTwo q * ckPointDirac (fun u => φ (u, q.2)) q.1) = 0 := by
    intro q hq
    have hev : ∀ᶠ p in 𝓝 q, φ p = 0 := by
      filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hq] with p hp
      exact image_eq_zero_of_notMem_tsupport hp
    have hv : (fun v => φ (q.1, v)) =ᶠ[𝓝 q.2] 0 :=
      ((continuous_const.prodMk continuous_id).tendsto q.2).eventually hev
    have hu : (fun u => φ (u, q.2)) =ᶠ[𝓝 q.1] 0 :=
      ((continuous_id.prodMk continuous_const).tendsto q.1).eventually hev
    rw [ckPointRightDirac_eq_zero_of_eventuallyEq_zero hv, ckPointDirac_eq_zero_of_eventuallyEq_zero hu,
      zero_mul, mul_zero, add_zero, map_zero]
  have h00 : ckBMRadiusSq ((0 : EuclideanPoint (n + 1) × EuclideanPoint (n + 1)) - 0) = 0 := by
    simp [ckBMRadiusSq, euclideanNormSq]
  have h := ckBMFlux_sub_integral isOpen_univ hR (subset_univ _) hφ.contDiffOn (c := 0) 0
    (by rw [h00]; exact (pow_pos hR 2).ne)
  have hin : ckBMRadiusSq ((0 : EuclideanPoint (n + 1) × EuclideanPoint (n + 1)) - 0) < R ^ 2 := by
    rw [h00]; exact pow_pos hR 2
  simp only [hin, ↓reduceIte] at h
  simp only [sub_zero] at h
  have hflux : ckBMFlux 0 R φ 0 = 0 := by
    rw [ckBMFlux]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun u => ?_)
    have hnot : (0 : EuclideanPoint (n + 1) × EuclideanPoint (n + 1)) + R • ckBMSplit u ∉ tsupport φ :=
      fun hq => by
        have := hsupp _ hq
        rw [zero_add, show ckBMRadiusSq (R • ckBMSplit (u : EuclideanSpace ℝ (Fin (n + 1 + (n + 1))))) =
          ckBMRadiusSq (ckBMSplit (R • (u : EuclideanSpace ℝ (Fin (n + 1 + (n + 1)))))) by
            rw [← ckBMSplitEquiv_apply, ← ckBMSplitEquiv_apply, map_smul], ckBMRadiusSq_ckBMSplit,
          norm_smul, norm_coe_unitSphere, mul_one, Real.norm_of_nonneg hR.le] at this
        exact lt_irrefl _ this
    beta_reduce
    rw [image_eq_zero_of_notMem_tsupport hnot]
    simp
  have hall : ∫ q in {q | ckBMRadiusSq q < R ^ 2}, 𝔈 n (ckPointRightDirac (fun v => φ (q.1, v)) q.2 *
      ckBMKernelOne q + ckBMKernelTwo q * ckPointDirac (fun u => φ (u, q.2)) q.1) =
      ∫ q, 𝔈 n (ckPointRightDirac (fun v => φ (q.1, v)) q.2 * ckBMKernelOne q +
        ckBMKernelTwo q * ckPointDirac (fun u => φ (u, q.2)) q.1) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun q hq =>
      hzero q fun hs => hq (hsupp q hs)
  rw [hflux, zero_sub, hall] at h
  exact h

end CliffordAnalysis
