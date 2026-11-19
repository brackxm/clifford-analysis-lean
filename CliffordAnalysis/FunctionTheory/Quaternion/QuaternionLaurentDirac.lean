/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.Quaternion.QuaternionLaurent

/-!
# Laurent's expansion differentiated term by term

[Bra76b, Theorem 3.2, p. 143]: the Laurent expansion of a left-`(k)`-monogenic function may be
"D-derived" term by term: `D` of its `n`-th group is the `(n−1)`-th group of the Laurent expansion of
`Df` (`hasSum_quaternionDirac_quaternionLaurent`).

## The argument

The inner group of degree `n` is the Taylor term `Dⁿf₂(0)(x, …, x)/n!` (`fueterSeries_term_eq_taylor`),
and `D T_{n+1}[f₂] = (n + 1) T_n[Df₂]`; `Df₂` is left-`(k)`-monogenic in the ball, so these converge
to `Df₂` there. On the outer side `D((x₀ᵐ/m!) Q_s(x) b) = (x₀^{m−1}/(m−1)!) Q_s(x) b`, the outer functions
being left monogenic off `0` (`quaternionDirac_quaternionOuterFunction_mul`), and the coefficients
of `F₁[f]` for `m + 1` are those of the outer integral of `Df` for `m`; this integral is `DF₁[f]`
(`quaternionDirac_quaternionCauchyTypeIntegral`), `D g_{j+1}(u − x) = −g_j(u − x)`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace CliffordAnalysis

local notation "ℍ" => Quaternion ℝ
local notation "𝔢" => euclideanSpaceEquiv 4

/-! ## `D` of the Cauchy-type integral -/

/-- The Cauchy-type integral as one integral of `Ψ = ∑_j (−1)ʲ g_{j+1}(y − x) q_j`, off the sphere. -/
theorem quaternionCauchyTypeIntegral_eq_integral {k : ℕ} {c : EuclideanPoint 4} {R : ℝ}
    {G : ℕ → EuclideanPoint 4 → ℍ}
    (hG : ∀ i < k, Continuous fun u : unitSphere 4 => G i (c + R • 𝔢 u))
    {x : EuclideanPoint 4} (hx : euclideanNorm (x - c) ≠ R) (hR : 0 ≤ R) :
    quaternionCauchyTypeIntegral k c R G x = ∫ u, quaternionCauchyTypeKernel k
      (x, (c + R • 𝔢 u, fun i : Fin k => R ^ 3 • (quaternionPoint (𝔢 u) * G i (c + R • 𝔢 u))))
      ∂sphereMeasure 4 := by
  have : CompactSpace (unitSphere 4) := isCompact_iff_compactSpace.1 (isCompact_sphere 0 1)
  have hsph : Continuous fun u : unitSphere 4 => c + R • 𝔢 u :=
    continuous_const.add (((𝔢).continuous.comp continuous_subtype_val).const_smul R)
  have hne : ∀ u : unitSphere 4, c + R • 𝔢 u - x ∈ {z : EuclideanPoint 4 | z ≠ 0} := fun u h => by
    apply hx
    have h' : c + R • 𝔢 u - x = 0 := h
    rw [show x - c = R • 𝔢 u by rw [sub_eq_zero] at h'; rw [← h']; abel,
      euclideanNorm_smul_euclideanSpaceEquiv hR]
  have hint : ∀ j ∈ Finset.range k, Integrable (fun u : unitSphere 4 => (-1 : ℝ) ^ j •
      (R ^ 3 • (quaternionKernel (j + 1) (c + R • 𝔢 u - x) * quaternionPoint (𝔢 u) *
        G j (c + R • 𝔢 u)))) (sphereMeasure 4) := fun j hj => by
    refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)
    refine (((Continuous.mul ?_ ?_).mul (hG j (Finset.mem_range.1 hj))).const_smul
      (R ^ 3)).const_smul ((-1 : ℝ) ^ j)
    · exact (contDiffOn_quaternionKernel (j + 1)).continuousOn.comp_continuous
        (hsph.sub continuous_const) hne
    · exact continuous_quaternionPoint.comp ((𝔢).continuous.comp continuous_subtype_val)
  simp only [quaternionCauchyTypeIntegral, quaternionBallFlux]
  simp_rw [← integral_smul]
  rw [← integral_finsetSum _ hint]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only [quaternionCauchyTypeKernel, Fin.sum_univ_eq_sum_range
    (fun j => quaternionKernel (j + 1) (c + R • 𝔢 u - x) * ((-1 : ℝ) ^ j •
      R ^ 3 • (quaternionPoint (𝔢 u) * G j (c + R • 𝔢 u))))]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [mul_smul_comm, smul_smul, mul_assoc]

/-- **`D_x Ψ_{k+1}(x, (y, q)) = Ψ_k(x, (y, q ∘ succ))`** for `y ≠ x`:
`D_x[g_{j+1}(y − x)] = −g_j(y − x)`, `D g₁ = 0`. -/
theorem quaternionDiracFst_quaternionCauchyTypeKernel_succ {k : ℕ} {x y : EuclideanPoint 4}
    (hxy : y - x ≠ 0) (q : Fin (k + 1) → ℍ) :
    quaternionDirac (fun z => quaternionCauchyTypeKernel (k + 1) (z, (y, q))) x =
      quaternionCauchyTypeKernel k (x, (y, fun i => q i.succ)) := by
  have hd : ∀ j : ℕ, DifferentiableAt ℝ (quaternionKernel (j + 1)) (y - x) := fun j =>
    ((contDiffOn_quaternionKernel (j + 1)).contDiffAt (isOpen_ne.mem_nhds hxy)).differentiableAt
      (by simp)
  have hK : (fun z => quaternionCauchyTypeKernel (k + 1) (z, (y, q))) =
      fun z => ∑ j : Fin (k + 1), quaternionKernel (j + 1) (y - z) * ((-1 : ℝ) ^ (j : ℕ) • q j) := rfl
  rw [hK, quaternionDirac_finset_sum_apply (s := Finset.univ)
    (F := fun (j : Fin (k + 1)) z => quaternionKernel (j + 1) (y - z) * ((-1 : ℝ) ^ (j : ℕ) • q j))
    fun j _ => ((hd j).comp x ((differentiableAt_const y).sub differentiableAt_id)).mul_const _]
  simp only [quaternionDirac_comp_sub_mul (hd _)]
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, zero_add, Fin.val_succ]
  rw [quaternionDirac_quaternionKernel_one hxy, zero_mul, neg_zero, zero_add]
  simp only [quaternionCauchyTypeKernel]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show (i : ℕ) + 1 + 1 = (i : ℕ) + 2 by ring, quaternionDirac_quaternionKernel_succ_succ _ hxy,
    pow_succ, mul_neg_one, neg_smul, mul_neg, neg_neg]

/-- **`D` of the Cauchy-type integral**: off the sphere,
`D ∑_{j<k} (−1)ʲ ∫ g_{j+1}(u − x) dσ_u G_j(u) = ∑_{j<k−1} (−1)ʲ ∫ g_{j+1}(u − x) dσ_u G_{j+1}(u)`. -/
theorem quaternionDirac_quaternionCauchyTypeIntegral {k : ℕ} {c : EuclideanPoint 4} {R : ℝ}
    (hR : 0 < R) {G : ℕ → EuclideanPoint 4 → ℍ}
    (hG : ∀ i < k, Continuous fun u : unitSphere 4 => G i (c + R • 𝔢 u))
    {x : EuclideanPoint 4} (hx : euclideanNorm (x - c) ≠ R) :
    quaternionDirac (quaternionCauchyTypeIntegral k c R G) x =
      quaternionCauchyTypeIntegral (k - 1) c R (fun j => G (j + 1)) x := by
  have : CompactSpace (unitSphere 4) := isCompact_iff_compactSpace.1 (isCompact_sphere 0 1)
  rcases k with _ | k
  · have h0 : quaternionCauchyTypeIntegral 0 c R G = fun _ => 0 :=
      funext fun _ => by simp [quaternionCauchyTypeIntegral]
    rw [h0]
    simp [quaternionCauchyTypeIntegral, quaternionDirac, quaternionPartial]
  set U := {x : EuclideanPoint 4 | euclideanNorm (x - c) ≠ R}
  have hU : IsOpen U := isOpen_ne_fun (continuous_euclideanNorm.comp (by fun_prop)) continuous_const
  set W := {p : EuclideanPoint 4 × (EuclideanPoint 4 × (Fin (k + 1) → ℍ)) | p.2.1 - p.1 ≠ 0}
  have hW : IsOpen W := isOpen_ne_fun (by fun_prop) continuous_const
  set ju : unitSphere 4 → EuclideanPoint 4 × (Fin (k + 1) → ℍ) := fun u =>
    (c + R • 𝔢 u, fun i => R ^ 3 • (quaternionPoint (𝔢 u) * G i (c + R • 𝔢 u)))
  have hsph : Continuous fun u : unitSphere 4 => c + R • 𝔢 u :=
    continuous_const.add (((𝔢).continuous.comp continuous_subtype_val).const_smul R)
  have hj : Continuous ju := by
    refine hsph.prodMk
      (continuous_pi fun i : Fin (k + 1) => (Continuous.mul ?_ (hG i.1 i.2)).const_smul (R ^ 3))
    exact continuous_quaternionPoint.comp ((𝔢).continuous.comp continuous_subtype_val)
  have hUW : ∀ x ∈ U, ∀ u, (x, ju u) ∈ W := fun x hx u => by
    show c + R • 𝔢 u - x ≠ 0
    intro h
    apply hx
    rw [show x - c = R • 𝔢 u by rw [sub_eq_zero] at h; rw [← h]; abel,
      euclideanNorm_smul_euclideanSpaceEquiv hR.le]
  have hF : EqOn (quaternionCauchyTypeIntegral (k + 1) c R G)
      (fun x => ∫ u, quaternionCauchyTypeKernel (k + 1) (x, ju u) ∂sphereMeasure 4) U :=
    fun y hy => quaternionCauchyTypeIntegral_eq_integral hG hy hR.le
  rw [quaternionDirac_congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (hU.mem_nhds hx) hF)]
  change quaternionDirac (fun y => ∫ u, quaternionCauchyTypeKernel (k + 1) (y, ju u) ∂sphereMeasure 4) x = _
  rw [quaternionDirac_integral hW (contDiffOn_quaternionCauchyTypeKernel (k + 1)) hj hU hUW hx,
    Nat.add_sub_cancel, quaternionCauchyTypeIntegral_eq_integral (fun i hi => hG (i + 1) (by omega))
      hx hR.le]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  exact quaternionDiracFst_quaternionCauchyTypeKernel_succ (hUW x hx u) _

/-! ## The outer functions are monogenic -/

theorem contDiffOn_quaternionPartialWord {V : Set (EuclideanPoint 4)} (hV : IsOpen V) :
    ∀ {d : ℕ} (s : Fin d → Fin 4) {g : EuclideanPoint 4 → ℍ}, ContDiffOn ℝ ∞ g V →
      ContDiffOn ℝ ∞ (quaternionPartialWord s g) V
  | 0, _, _, hg => hg
  | _ + 1, s, _, hg =>
    contDiffOn_quaternionPartialWord hV (Fin.tail s) (contDiffOn_quaternionPartial hV hg (s 0))

@[deprecated (since := "2026-11-18")]
alias contDiffOn_quaternionIterPartial := contDiffOn_quaternionPartialWord

/-- `∂ₐ∂_b f(x) = D²f(x)(e_a, e_b)`, `f` smooth near `x`. -/
theorem quaternionPartial_quaternionPartial_of_contDiffAt {f : EuclideanPoint 4 → ℍ}
    {x : EuclideanPoint 4} (hf : ContDiffAt ℝ ∞ f x) (a b : Fin 4) :
    quaternionPartial a (quaternionPartial b f) x =
      fderiv ℝ (fderiv ℝ f) x (standardBasisVector a) (standardBasisVector b) := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  have h := (hd.hasFDerivAt.clm_apply
    (hasFDerivAt_const (standardBasisVector b : EuclideanPoint 4) x)).fderiv
  show fderiv ℝ (fun y => fderiv ℝ f y (standardBasisVector b)) x (standardBasisVector a) = _
  rw [h]
  simp

/-- **`D` commutes with `∂_α`** at a point near which `Q` is smooth. -/
theorem quaternionDirac_quaternionPartial_of_contDiffAt {Q : EuclideanPoint 4 → ℍ}
    {x : EuclideanPoint 4} (hQ : ContDiffAt ℝ ∞ Q x) (α : Fin 4) :
    quaternionDirac (quaternionPartial α Q) x = quaternionPartial α (quaternionDirac Q) x := by
  have hd : ∀ b, DifferentiableAt ℝ (quaternionPartial b Q) x := fun b =>
    ((hQ.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)).clm_apply
      (differentiableAt_const _)
  have h0 : DifferentiableAt ℝ (fun _ : EuclideanPoint 4 => (0 : ℍ)) x := differentiableAt_const _
  have hD : quaternionDirac Q = fun y => (1 : ℍ) * quaternionPartial 0 Q y +
      ((⟨0, 1, 0, 0⟩ : ℍ) * quaternionPartial 1 Q y + ((⟨0, 0, 1, 0⟩ : ℍ) * quaternionPartial 2 Q y +
        ((⟨0, 0, 0, 1⟩ : ℍ) * quaternionPartial 3 Q y + 0))) := by
    funext y; simp only [quaternionDirac]; noncomm_ring
  have h3 : DifferentiableAt ℝ (fun y => (⟨0, 0, 0, 1⟩ : ℍ) * quaternionPartial 3 Q y + 0) x :=
    ((hd 3).const_mul _).add h0
  have h2 : DifferentiableAt ℝ (fun y => (⟨0, 0, 1, 0⟩ : ℍ) * quaternionPartial 2 Q y +
      ((⟨0, 0, 0, 1⟩ : ℍ) * quaternionPartial 3 Q y + 0)) x := ((hd 2).const_mul _).add h3
  have h1 : DifferentiableAt ℝ (fun y => (⟨0, 1, 0, 0⟩ : ℍ) * quaternionPartial 1 Q y +
      ((⟨0, 0, 1, 0⟩ : ℍ) * quaternionPartial 2 Q y +
        ((⟨0, 0, 0, 1⟩ : ℍ) * quaternionPartial 3 Q y + 0))) x := ((hd 1).const_mul _).add h2
  rw [hD, quaternionPartial_const_mul_add (hd 0) h1, quaternionPartial_const_mul_add (hd 1) h2,
    quaternionPartial_const_mul_add (hd 2) h3, quaternionPartial_const_mul_add (hd 3) h0]
  have hs := hQ.isSymmSndFDerivAt (n := ∞) (by simp)
  simp only [quaternionDirac, quaternionPartial_quaternionPartial_of_contDiffAt hQ,
    hs (standardBasisVector α), one_mul]
  rw [show quaternionPartial α (fun _ => (0 : ℍ)) x = 0 by
    simp [CliffordAnalysis.quaternionPartial]]
  simp only [add_zero, add_assoc]

/-- **The partials of a monogenic function are monogenic**, on an open set. -/
theorem quaternionDirac_quaternionPartialWord_eqOn_zero {V : Set (EuclideanPoint 4)}
    (hV : IsOpen V) : ∀ {d : ℕ} (s : Fin d → Fin 4) {g : EuclideanPoint 4 → ℍ},
      ContDiffOn ℝ ∞ g V → EqOn (quaternionDirac g) 0 V →
        EqOn (quaternionDirac (quaternionPartialWord s g)) 0 V
  | 0, _, _, _, hD => hD
  | _ + 1, s, g, hg, hD => by
    refine quaternionDirac_quaternionPartialWord_eqOn_zero hV (Fin.tail s)
      (contDiffOn_quaternionPartial hV hg (s 0)) fun y hy => ?_
    rw [quaternionDirac_quaternionPartial_of_contDiffAt (hg.contDiffAt (hV.mem_nhds hy))]
    have hz : quaternionDirac g =ᶠ[𝓝 y] fun _ => 0 :=
      Filter.eventuallyEq_of_mem (hV.mem_nhds hy) hD
    simp only [quaternionPartial, hz.fderiv_eq]
    simp

@[deprecated (since := "2026-11-18")]
alias quaternionDirac_quaternionIterPartial_eqOn_zero :=
  quaternionDirac_quaternionPartialWord_eqOn_zero

theorem contDiffOn_quaternionOuterFunction {n : ℕ} (s : Fin n → Fin 3) :
    ContDiffOn ℝ ∞ (quaternionOuterFunction s) {x | x ≠ 0} :=
  (contDiffOn_quaternionPartialWord isOpen_ne _ (contDiffOn_quaternionKernel 1)).const_smul _

/-- **The outer functions are left monogenic off `0`**: `D(Q_s(x) b) = 0`. -/
theorem quaternionDirac_quaternionOuterFunction_mul {n : ℕ} (s : Fin n → Fin 3) (b : ℍ)
    {x : EuclideanPoint 4} (hx : x ≠ 0) :
    quaternionDirac (fun y => quaternionOuterFunction s y * b) x = 0 := by
  have hd : DifferentiableAt ℝ (quaternionOuterFunction s) x :=
    ((contDiffOn_quaternionOuterFunction s).contDiffAt (isOpen_ne.mem_nhds hx)).differentiableAt
      (by simp)
  have hp : DifferentiableAt ℝ (quaternionPartialWord (Fin.succ ∘ s) (quaternionKernel 1)) x :=
    ((contDiffOn_quaternionPartialWord isOpen_ne _ (contDiffOn_quaternionKernel 1)).contDiffAt
      (isOpen_ne.mem_nhds hx)).differentiableAt (by simp)
  rw [quaternionDirac_mul_const hd]
  have : quaternionOuterFunction s = fun y => ((-1 : ℝ) ^ (n + 1)) •
      quaternionPartialWord (Fin.succ ∘ s) (quaternionKernel 1) y := rfl
  rw [this, quaternionDirac_const_smul _ hp,
    quaternionDirac_quaternionPartialWord_eqOn_zero isOpen_ne _ (contDiffOn_quaternionKernel 1)
      (fun y hy => quaternionDirac_quaternionKernel_one hy) hx]
  simp

/-! ## `D` of the groups of the outer series -/

/-- The outer group `(x₀ᵐ/m!)(1/d!) ∑_{s ∈ {1,2,3}^d} Q_s(x) ∫_{|u|=r} z_s(u) dσ_u G^{(m)}(u)`. -/
def quaternionOuterGroup (k : ℕ) (G : ℕ → EuclideanPoint 4 → ℍ) (r : ℝ) (m d : ℕ)
    (y : EuclideanPoint 4) : ℍ :=
  (axisPower m (y 0) * (d.factorial : ℝ)⁻¹) • ∑ s : Fin d → Fin 3,
    quaternionOuterFunction s y * quaternionBallFlux 0 r (fueterProduct s) (quaternionOuterData k G m)

/-- `G^{(m+1)}` for the data `G` is `G^{(m)}` for the data `j ↦ G_{j+1}`. -/
theorem quaternionOuterData_succ (k : ℕ) (G : ℕ → EuclideanPoint 4 → ℍ) (m : ℕ) :
    quaternionOuterData k G (m + 1) = quaternionOuterData (k - 1) (fun j => G (j + 1)) m := by
  funext u
  rcases k with _ | k
  · simp [quaternionOuterData]
  simp only [quaternionOuterData, Nat.add_sub_cancel]
  rw [← Finset.sum_Ico_add' (c := 1)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Nat.add_sub_add_right]

theorem differentiableAt_quaternionOuterGroup (k : ℕ) (G : ℕ → EuclideanPoint 4 → ℍ) (r : ℝ)
    (m d : ℕ) {x : EuclideanPoint 4} (hx : x ≠ 0) :
    DifferentiableAt ℝ (quaternionOuterGroup k G r m d) x := by
  have hQ : ∀ s : Fin d → Fin 3, DifferentiableAt ℝ (quaternionOuterFunction s) x := fun s =>
    ((contDiffOn_quaternionOuterFunction s).contDiffAt (isOpen_ne.mem_nhds hx)).differentiableAt
      (by simp)
  have hφ : DifferentiableAt ℝ (fun y : EuclideanPoint 4 => axisPower m (y 0) * (d.factorial : ℝ)⁻¹) x := by
    unfold axisPower; fun_prop
  exact hφ.smul (DifferentiableAt.fun_sum fun s _ => (hQ s).mul_const _)

/-- **`D` of an outer group**: `D[(x₀^{m+1}/(m+1)!) ⋯] = (x₀ᵐ/m!) ⋯` with the data `G_{j+1}`, and
the group with `m = 0` is left monogenic. -/
theorem quaternionDirac_quaternionOuterGroup (k : ℕ) (G : ℕ → EuclideanPoint 4 → ℍ) (r : ℝ)
    (m d : ℕ) {x : EuclideanPoint 4} (hx : x ≠ 0) :
    quaternionDirac (quaternionOuterGroup k G r m d) x =
      if m = 0 then 0 else quaternionOuterGroup (k - 1) (fun j => G (j + 1)) r (m - 1) d x := by
  set M : EuclideanPoint 4 → ℍ := fun y => (d.factorial : ℝ)⁻¹ • ∑ s : Fin d → Fin 3,
    quaternionOuterFunction s y * quaternionBallFlux 0 r (fueterProduct s) (quaternionOuterData k G m)
  have hQ : ∀ s : Fin d → Fin 3, DifferentiableAt ℝ (quaternionOuterFunction s) x := fun s =>
    ((contDiffOn_quaternionOuterFunction s).contDiffAt (isOpen_ne.mem_nhds hx)).differentiableAt
      (by simp)
  have hsum : DifferentiableAt ℝ (fun y => ∑ s : Fin d → Fin 3, quaternionOuterFunction s y *
      quaternionBallFlux 0 r (fueterProduct s) (quaternionOuterData k G m)) x :=
    DifferentiableAt.fun_sum fun s _ => (hQ s).mul_const _
  have hM : DifferentiableAt ℝ M x := hsum.fun_const_smul _
  have hDM : quaternionDirac M x = 0 := by
    simp only [M]
    rw [quaternionDirac_const_smul _ hsum, quaternionDirac_finset_sum_apply fun s _ =>
      (hQ s).mul_const _]
    simp [quaternionDirac_quaternionOuterFunction_mul _ _ hx]
  have hG : quaternionOuterGroup k G r m d = fun y => axisPower m (y 0) • M y := by
    funext y; simp only [quaternionOuterGroup, M, mul_smul]
  rw [hG]
  rcases m with _ | m
  · have h0 : (fun y : EuclideanPoint 4 => axisPower 0 (y 0) • M y) = M := by
      funext y; rw [axisPower_zero, one_smul]
    rw [h0, hDM]; simp
  · rw [quaternionDirac_smul_axis (hasDerivAt_axisPower m (x 0)) hM, hDM, smul_zero, add_zero]
    simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, quaternionOuterGroup, M,
      mul_smul, quaternionOuterData_succ]

/-- The outer series of [Bra76b, Theorem 2.2 (ii)] in groups. -/
theorem hasSum_quaternionOuterGroup {k : ℕ} {R : ℝ} (hR : 0 < R)
    {G : ℕ → EuclideanPoint 4 → ℍ}
    (hG : ∀ i < k, Continuous fun u : unitSphere 4 => G i ((0 : EuclideanPoint 4) + R • 𝔢 u))
    {x : EuclideanPoint 4} (hx : R < euclideanNorm x) :
    HasSum (fun n => ∑ m ∈ Finset.range (min k (n + 1)), quaternionOuterGroup k G R m (n - m) x)
      (quaternionCauchyTypeIntegral k 0 R G x) :=
  (hasSum_quaternionCauchyTypeIntegral_outer hR hG hx).congr_fun fun n =>
    Finset.sum_congr rfl fun m _ => by simp only [quaternionOuterGroup, Finset.smul_sum]; rfl

/-- **Laurent's expansion differentiated term by term** [Bra76b, Theorem 3.2]: for `f`
left-`(k)`-monogenic near the closed annulus `r₁ ≤ |y| ≤ R₁`, `k ≥ 1`, and `r₁ < |x| < R₁`, `D` of
the `n`-th group of the Laurent expansion of `f` (`hasSum_quaternionLaurent`), summed over `n`, is
`Df(x)`. -/
theorem hasSum_quaternionDirac_quaternionLaurent {k : ℕ} (hk : 0 < k) {r₁ R₁ : ℝ} (h1 : 0 < r₁)
    (h12 : r₁ < R₁) {f : EuclideanPoint 4 → ℍ} {U : Set (EuclideanPoint 4)} (hU : IsOpen U)
    (hsub : euclideanClosedAnnulus 0 r₁ R₁ ⊆ U) (hf : ContDiffOn ℝ k f U)
    (hD : EqOn (quaternionDirac^[k] f) 0 U) {x : EuclideanPoint 4}
    (hx : x ∈ euclideanAnnulus 0 r₁ R₁) :
    HasSum (fun n => quaternionDirac (fun y => ∑ m ∈ Finset.range (min k (n + 1)),
      ∑ s : Fin (n - m) → Fin 3, (y 0 ^ m / m.factorial * ((n - m).factorial : ℝ)⁻¹) •
        (fueterProduct s y * quaternionPartialWord (Fin.succ ∘ s) (quaternionDirac^[m]
          (quaternionCauchyTypeIntegral k 0 R₁ fun j => quaternionDirac^[j] f)) 0 -
        quaternionOuterFunction s y * quaternionBallFlux 0 r₁ (fueterProduct s)
          (quaternionOuterData k (fun j => quaternionDirac^[j] f) m))) x)
      (quaternionDirac f x) := by
  set G : ℕ → EuclideanPoint 4 → ℍ := fun j => quaternionDirac^[j] f
  have hg : ContDiffOn ℝ (k - 1 : ℕ) f U := hf.of_le (by exact_mod_cast Nat.sub_le k 1)
  have hsph : ∀ R, r₁ ≤ R → R ≤ R₁ → ∀ u, euclideanNorm u = R → u ∈ U :=
    fun R hR1 hR2 u hu => hsub ⟨by simpa [hu] using hR1, by simpa [hu] using hR2⟩
  have hx0 : x ≠ 0 := fun h => by
    have := hx.1; rw [h, sub_zero] at this
    rw [show (0 : EuclideanPoint 4) = euclideanSpaceEquiv 4 0 from (map_zero _).symm,
      euclideanNorm_euclideanSpaceEquiv, norm_zero] at this
    linarith
  -- the inner part
  obtain ⟨h2s, h2D⟩ := quaternionCauchyTypeIntegral_dirac_spec (c := 0) (h1.trans h12) hU
    (fun u hu => hsph R₁ h12.le le_rfl u (by simpa using hu)) hg
  set F₂ := quaternionCauchyTypeIntegral k 0 R₁ G
  set B : Set (EuclideanPoint 4) := {y | euclideanNorm (y - 0) ≠ R₁}
  have hBo : IsOpen B := isOpen_ne_fun (continuous_euclideanNorm.comp (by fun_prop)) continuous_const
  have h0B : (0 : EuclideanPoint 4) ∈ B := by
    change euclideanNorm (0 - 0) ≠ R₁
    rw [sub_zero, show (0 : EuclideanPoint 4) = euclideanSpaceEquiv 4 0 from (map_zero _).symm,
      euclideanNorm_euclideanSpaceEquiv, norm_zero]
    linarith
  have hxB : x ∈ B := ne_of_lt hx.2
  have hA₂ : AnalyticOnNhd ℝ F₂ B := analyticOnNhd_of_quaternionDirac_iterate_eqOn_zero hBo
    (h2s.of_le (by exact_mod_cast le_top)) h2D
  have hinner : ∀ n y, (∑ m ∈ Finset.range (min k (n + 1)), ∑ s : Fin (n - m) → Fin 3,
      (y 0 ^ m / m.factorial * ((n - m).factorial : ℝ)⁻¹) •
        (fueterProduct s y * quaternionPartialWord (Fin.succ ∘ s) (quaternionDirac^[m] F₂) 0)) =
      (n.factorial : ℝ)⁻¹ • quaternionTaylorTerm F₂ 0 n y := fun n y => by
    have := fueterSeries_term_eq_taylor hBo hA₂ h2D h0B n y
    simp only [sub_zero, Pi.zero_apply] at this
    exact this
  -- `D` of the inner groups
  have hDF₂ : ContDiffOn ℝ k (quaternionDirac F₂) B := by
    have := contDiffOn_quaternionDirac_iterate (m := k) 1 hBo (f := F₂)
      (h2s.of_le (by exact_mod_cast le_top))
    exact this
  have hDF₂D : EqOn (quaternionDirac^[k] (quaternionDirac F₂)) 0 B := by
    intro y hy
    rw [← Function.iterate_succ_apply, Function.iterate_succ_apply']
    exact quaternionDirac_iterate_eqOn_zero_of_eqOn_zero hBo h2D 1 hy
  have hball : euclideanBall (0 : EuclideanPoint 4) R₁ ⊆ B := fun y hy => ne_of_lt hy
  have hTin := hasSum_taylor_of_euclideanBall_subset hBo hDF₂ hDF₂D hball hx.2
  simp only [sub_zero] at hTin
  have hω : ContDiffAt ℝ ω F₂ 0 := (hA₂ 0 h0B).contDiffAt
  have hin : HasSum (fun n => quaternionDirac (fun y => (n.factorial : ℝ)⁻¹ •
      quaternionTaylorTerm F₂ 0 n y) x) (quaternionDirac F₂ x) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.range_one, Finset.sum_singleton, Nat.factorial_zero, Nat.cast_one, inv_one,
      one_smul]
    have h00 : quaternionDirac (fun y => quaternionTaylorTerm F₂ 0 0 y) x = 0 := by
      simp only [quaternionTaylorTerm_zero]
      simp [quaternionDirac, quaternionPartial]
    rw [h00, sub_zero]
    refine hTin.congr_fun fun d => ?_
    rw [quaternionDirac_const_smul _ ((contDiff_quaternionTaylorTerm F₂ 0 (d + 1)).differentiable
      (by simp) x), quaternionDirac_quaternionTaylorTerm_succ hω d x, smul_smul,
      Nat.factorial_succ, Nat.cast_mul]
    have hd : (d.factorial : ℝ) ≠ 0 := by positivity
    show _ = (d.factorial : ℝ)⁻¹ • quaternionTaylorTerm (quaternionDirac F₂) 0 d x
    congr 1
    push_cast
    field_simp
  -- the outer part
  have hG1 := continuous_quaternionDirac_iterate_sphere h1 hU (fun u hu => hsph r₁ le_rfl h12.le u hu) hg
  have hG' : ∀ i < k - 1, Continuous fun u : unitSphere 4 =>
      (fun j => G (j + 1)) i ((0 : EuclideanPoint 4) + r₁ • 𝔢 u) := fun i hi =>
    hG1 (i + 1) (by omega)
  have hrx : r₁ < euclideanNorm x := by simpa using hx.1
  have hO' := hasSum_quaternionOuterGroup h1 hG' hrx
  rw [← quaternionDirac_quaternionCauchyTypeIntegral h1 hG1 (by simpa using (ne_of_gt hx.1))] at hO'
  have hout : HasSum (fun n => quaternionDirac (fun y => ∑ m ∈ Finset.range (min k (n + 1)),
      quaternionOuterGroup k G r₁ m (n - m) y) x)
      (quaternionDirac (quaternionCauchyTypeIntegral k 0 r₁ G) x) := by
    rw [← hasSum_nat_add_iff' 1]
    have hk1 : min k (0 + 1) = 1 := by omega
    simp only [Finset.range_one, Finset.sum_singleton, zero_add]
    rw [quaternionDirac_finset_sum_apply fun m _ => differentiableAt_quaternionOuterGroup _ _ _ _ _ hx0]
    simp only [hk1, Finset.range_one, Finset.sum_singleton, quaternionDirac_quaternionOuterGroup _ _ _ _ _ hx0,
      ↓reduceIte, sub_zero]
    refine hO'.congr_fun fun n => ?_
    rw [quaternionDirac_finset_sum_apply fun m _ => differentiableAt_quaternionOuterGroup _ _ _ _ _ hx0]
    have hmin : min k (n + 1 + 1) = min (k - 1) (n + 1) + 1 := by omega
    rw [hmin, Finset.sum_range_succ']
    simp only [quaternionDirac_quaternionOuterGroup _ _ _ _ _ hx0, ↓reduceIte, add_zero,
      Nat.add_one_ne_zero, Nat.add_sub_cancel, Nat.add_sub_add_right]
  -- `f = F₂ − F₁` near `x`
  have hannO : IsOpen (euclideanAnnulus (0 : EuclideanPoint 4) r₁ R₁) :=
    (isOpen_lt continuous_const (continuous_euclideanNorm.comp (by fun_prop))).inter
      (isOpen_lt (continuous_euclideanNorm.comp (by fun_prop)) continuous_const)
  have hfe : f =ᶠ[𝓝 x] fun y => F₂ y - quaternionCauchyTypeIntegral k 0 r₁ G y :=
    Filter.eventuallyEq_of_mem (hannO.mem_nhds hx) fun y hy => by
      rw [eq_sum_quaternionBallFlux_sub_annulus hk h1 hy hU hsub hf hD]
      simp only [F₂, G, quaternionCauchyTypeIntegral, smul_sub, Finset.sum_sub_distrib]
  obtain ⟨h1s, -⟩ := quaternionCauchyTypeIntegral_dirac_spec (c := 0) h1 hU
    (fun u hu => hsph r₁ le_rfl h12.le u (by simpa using hu)) hg
  have hd2 : DifferentiableAt ℝ F₂ x := (h2s.contDiffAt (hBo.mem_nhds hxB)).differentiableAt (by simp)
  have hB1 : IsOpen {y : EuclideanPoint 4 | euclideanNorm (y - 0) ≠ r₁} :=
    isOpen_ne_fun (continuous_euclideanNorm.comp (by fun_prop)) continuous_const
  have hd1 : DifferentiableAt ℝ (quaternionCauchyTypeIntegral k 0 r₁ G) x :=
    (h1s.contDiffAt (hB1.mem_nhds (by simpa using (ne_of_gt hx.1)))).differentiableAt (by simp)
  rw [quaternionDirac_congr_of_eventuallyEq hfe, quaternionDirac_sub_apply hd2 hd1]
  refine (hin.sub hout).congr_fun fun n => ?_
  -- the `n`-th group
  have hsplit : (fun y => ∑ m ∈ Finset.range (min k (n + 1)), ∑ s : Fin (n - m) → Fin 3,
      (y 0 ^ m / m.factorial * ((n - m).factorial : ℝ)⁻¹) •
        (fueterProduct s y * quaternionPartialWord (Fin.succ ∘ s) (quaternionDirac^[m] F₂) 0 -
        quaternionOuterFunction s y * quaternionBallFlux 0 r₁ (fueterProduct s)
          (quaternionOuterData k G m))) = fun y => (n.factorial : ℝ)⁻¹ •
        quaternionTaylorTerm F₂ 0 n y - ∑ m ∈ Finset.range (min k (n + 1)),
          quaternionOuterGroup k G r₁ m (n - m) y := by
    funext y
    rw [← hinner n y, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [quaternionOuterGroup, smul_sub, Finset.sum_sub_distrib, Finset.smul_sum]
    rfl
  have hdi : DifferentiableAt ℝ (fun y => (n.factorial : ℝ)⁻¹ • quaternionTaylorTerm F₂ 0 n y) x :=
    ((contDiff_quaternionTaylorTerm F₂ 0 n).differentiable (by simp) x).fun_const_smul _
  have hdo : DifferentiableAt ℝ (fun y => ∑ m ∈ Finset.range (min k (n + 1)),
      quaternionOuterGroup k G r₁ m (n - m) y) x :=
    DifferentiableAt.fun_sum fun m _ => differentiableAt_quaternionOuterGroup _ _ _ _ _ hx0
  rw [hsplit, quaternionDirac_sub_apply hdi hdo]

/-- **[Bra76b, Theorem 3.2]** in a Laurent domain of conditions (S). -/
theorem hasSum_quaternionDirac_quaternionLaurent_laurentDomain {k : ℕ} (hk : 0 < k)
    {r R r₁ R₁ : ℝ} (hr : 0 < r) (hrr : r < r₁) (hRR : R₁ < R)
    (hS : (Real.sqrt 2 + 1) * r₁ < (Real.sqrt 2 - 1) * R₁) {f : EuclideanPoint 4 → ℍ}
    (hf : ContDiffOn ℝ k f (euclideanAnnulus 0 r R))
    (hD : EqOn (quaternionDirac^[k] f) 0 (euclideanAnnulus 0 r R)) {x : EuclideanPoint 4}
    (hx : x ∈ euclideanAnnulus 0 ((Real.sqrt 2 + 1) * r₁) ((Real.sqrt 2 - 1) * R₁)) :
    HasSum (fun n => quaternionDirac (fun y => ∑ m ∈ Finset.range (min k (n + 1)),
      ∑ s : Fin (n - m) → Fin 3, (y 0 ^ m / m.factorial * ((n - m).factorial : ℝ)⁻¹) •
        (fueterProduct s y * quaternionPartialWord (Fin.succ ∘ s) (quaternionDirac^[m]
          (quaternionCauchyTypeIntegral k 0 R₁ fun j => quaternionDirac^[j] f)) 0 -
        quaternionOuterFunction s y * quaternionBallFlux 0 r₁ (fueterProduct s)
          (quaternionOuterData k (fun j => quaternionDirac^[j] f) m))) x)
      (quaternionDirac f x) :=
  have ⟨hr₁, h12, hU, hsub, hx'⟩ := laurentDomain_spec hr hrr hRR hS hx
  hasSum_quaternionDirac_quaternionLaurent hk hr₁ h12 hU hsub hf hD hx'

end CliffordAnalysis
