/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
import CliffordAnalysis.Hardy.CKPrimitive
import CliffordAnalysis.Euclidean.RealMatrix

/-!
# Primitives of monogenic functions in every variable

For `G` monogenic for `∂₀ + D` on an open `Ω ⊆ ℝ × ℝ^{n+1}` containing with each point `(t, x)` the segment from
`(t, x − xⱼ eⱼ)`, there is `F` monogenic on `Ω` with `∂ⱼ F = G` [BDS82, 20.4, p. 167], `n + 1 ≥ 2`; on a set
containing these segments in every variable, `x₀` included, `∂^α F = G` for every multi-index, in any order of
the derivatives [BDS82, 20.5].

* `ckSwapHom` — the involutive automorphism of `Cl_{0,n}` with `eⱼ ↦ −eⱼ`, `eₖ ↦ −eⱼeₖ` (`k ≠ j`);
  `ckSwap` — the exchange `x₀ ↔ xⱼ` of `ℝ × ℝⁿ`.
* `smoothCKDirac_ckSwapHom_comp_ckSwap` — **`(∂₀ + D)(α ∘ H ∘ σ) = eⱼ α((∂₀ + D) H ∘ σ)`**;
  `SmoothCKMonogenicOnNhd.ckSwap` — so `α ∘ H ∘ σ` is monogenic with `H`.
* `exists_smoothCKMonogenicOnNhd_smoothPartial_eq` — **monogenic primitives in `xⱼ`** [BDS82, 20.4].
* `smoothCKPartial` — `∂₀` or `∂ⱼ`; `exists_smoothCKMonogenicOnNhd_foldr_smoothCKPartial_eq` — **`∂^α F = G`**
  [BDS82, 20.5].

## The argument

The source repeats the argument of 20.3 for `∂ⱼ`, which would need `D f = g` solved on the slice
`{xⱼ = 0}` for `∂₀ + ∑_{k ≠ j} eₖ∂ₖ`. Here it is instead reduced to 20.3
(`exists_smoothCKMonogenicOnNhd_smoothCKTimeDerivative_eq`): with `σ` exchanging `x₀` and `xⱼ` and `α` the
automorphism above, `eⱼ α(eⱼ) = 1` and `eⱼ α(eₖ) = eₖ`, so `(∂₀ + D)(α ∘ H ∘ σ) = eⱼ α((∂₀ + D) H ∘ σ)`. For `G`
monogenic, `G' = α ∘ G ∘ σ` is monogenic on `σ⁻¹ Ω`, which has the segments in `x₀`; a monogenic `F'` with
`∂₀ F' = G'` gives `F = α ∘ F' ∘ σ`, monogenic, with `∂ⱼ F = α(∂₀ F' ∘ σ) = α(α(G)) = G`, `α` and `σ` being
involutions. Iterating gives 20.5.

See the reference key in `references.md`.
-/

noncomputable section

open Filter Topology Set CliffordAlgebra

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔢 " k:max => ι (euclideanQuadraticForm n) (standardBasisVector k)

/-! ## The automorphism `α` and the exchange `σ` -/

/-- `eₖ eₗ = −eₗ eₖ`, `k ≠ l`. -/
theorem ι_standardBasisVector_mul_comm {k l : Fin n} (h : k ≠ l) : 𝔢 k * 𝔢 l = -(𝔢 l * 𝔢 k) := by
  have h' := ι_mul_ι_add_swap (Q := euclideanQuadraticForm n) (standardBasisVector k) (standardBasisVector l)
  rw [euclideanQuadraticForm_polar_standardBasisVector h, map_zero] at h'
  exact eq_neg_of_add_eq_zero_left h'

/-- `eₖ (eₗ x) = −eₗ (eₖ x)`, `k ≠ l`. -/
theorem ι_standardBasisVector_mul_mul_comm {k l : Fin n} (h : k ≠ l) (x : EuclideanCliffordAlgebra n) :
    𝔢 k * (𝔢 l * x) = -(𝔢 l * (𝔢 k * x)) := by
  rw [← mul_assoc, ι_standardBasisVector_mul_comm h, neg_mul, mul_assoc]

/-- `eₖ (eₖ x) = −x`. -/
theorem ι_standardBasisVector_mul_mul_self (k : Fin n) (x : EuclideanCliffordAlgebra n) :
    𝔢 k * (𝔢 k * x) = -x := by
  rw [← mul_assoc, gen_mul_gen_self, neg_one_mul]

/-- The generators `−eⱼ` and `−eⱼeₖ`, `k ≠ j`. -/
def ckSwapGen (j k : Fin n) : EuclideanCliffordAlgebra n :=
  if k = j then -𝔢 j else -(𝔢 j * 𝔢 k)

/-- The generators square to `−1`. -/
theorem ckSwapGen_mul_self (j k : Fin n) : ckSwapGen j k * ckSwapGen j k = -1 := by
  unfold ckSwapGen
  split_ifs with h
  · rw [neg_mul_neg, gen_mul_gen_self]
  · rw [neg_mul_neg, mul_assoc, ι_standardBasisVector_mul_mul_comm h, mul_neg,
      ι_standardBasisVector_mul_mul_self, neg_neg, gen_mul_gen_self]

/-- Distinct generators anticommute. -/
theorem ckSwapGen_anticommute (j k l : Fin n) (hkl : k ≠ l) :
    ckSwapGen j k * ckSwapGen j l = -(ckSwapGen j l * ckSwapGen j k) := by
  unfold ckSwapGen
  split_ifs with hk hl hl
  · exact absurd (hk.trans hl.symm) hkl
  · subst hk
    rw [neg_mul_neg, neg_mul_neg, ι_standardBasisVector_mul_mul_self, mul_assoc,
      ι_standardBasisVector_mul_mul_comm (Ne.symm hl)]
    simp only [gen_mul_gen_self, mul_neg_one, neg_neg]
  · subst hl
    rw [neg_mul_neg, neg_mul_neg, ι_standardBasisVector_mul_mul_self, mul_assoc,
      ι_standardBasisVector_mul_mul_comm (Ne.symm hk)]
    simp only [gen_mul_gen_self, mul_neg_one, neg_neg]
  · rw [neg_mul_neg, neg_mul_neg, mul_assoc, mul_assoc, ι_standardBasisVector_mul_mul_comm hk,
      ι_standardBasisVector_mul_mul_comm hl, mul_neg, mul_neg, ι_standardBasisVector_mul_mul_self,
      ι_standardBasisVector_mul_mul_self, neg_neg, neg_neg, ι_standardBasisVector_mul_comm hkl]

/-- **The automorphism `α`** of `Cl_{0,n}`: `eⱼ ↦ −eⱼ`, `eₖ ↦ −eⱼeₖ` for `k ≠ j`. -/
def ckSwapHom (j : Fin n) : EuclideanCliffordAlgebra n →ₐ[ℝ] EuclideanCliffordAlgebra n :=
  CliffordAlgebra.lift _ ⟨Fintype.linearCombination ℝ (ckSwapGen j),
    linearCombination_mul_self_of_anticommute _ (ckSwapGen_mul_self j) (ckSwapGen_anticommute j)⟩

/-- `α(eₖ)` is the `k`th generator. -/
theorem ckSwapHom_ι (j k : Fin n) : ckSwapHom j (𝔢 k) = ckSwapGen j k := by
  classical
  rw [ckSwapHom, CliffordAlgebra.lift_ι_apply]
  simp only [standardBasisVector]
  rw [Fintype.linearCombination_apply_single, one_smul]

/-- `eⱼ α(eⱼ) = 1`. -/
theorem ι_mul_ckSwapHom_ι_self (j : Fin n) : 𝔢 j * ckSwapHom j (𝔢 j) = 1 := by
  rw [ckSwapHom_ι, ckSwapGen, ite_eq_left rfl, mul_neg, gen_mul_gen_self, neg_neg]

/-- `eⱼ α(eₖ) = eₖ`, `k ≠ j`. -/
theorem ι_mul_ckSwapHom_ι_of_ne {j k : Fin n} (h : k ≠ j) : 𝔢 j * ckSwapHom j (𝔢 k) = 𝔢 k := by
  rw [ckSwapHom_ι, ckSwapGen, ite_eq_right h, mul_neg, ι_standardBasisVector_mul_mul_self, neg_neg]

/-- **`α` is an involution.** -/
theorem ckSwapHom_ckSwapHom (j : Fin n) (x : EuclideanCliffordAlgebra n) : ckSwapHom j (ckSwapHom j x) = x := by
  classical
  have h : (ckSwapHom j).comp (ckSwapHom j) = AlgHom.id ℝ _ := by
    refine CliffordAlgebra.hom_ext (LinearMap.pi_ext fun k r => ?_)
    have hv : Pi.single k r = r • standardBasisVector k := by
      rw [standardBasisVector, ← Pi.single_smul, smul_eq_mul, mul_one]
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.comp_apply, AlgHom.id_apply, hv,
      map_smul, ckSwapHom_ι]
    congr 1
    unfold ckSwapGen
    split_ifs with hk
    · subst hk; rw [map_neg, ckSwapHom_ι, ckSwapGen, ite_eq_left rfl, neg_neg]
    · rw [map_neg, map_mul, ckSwapHom_ι, ckSwapHom_ι, ckSwapGen, ckSwapGen, ite_eq_left rfl, ite_eq_right hk, neg_mul_neg,
        ι_standardBasisVector_mul_mul_self, neg_neg]
  exact congrArg (fun φ : EuclideanCliffordAlgebra n →ₐ[ℝ] EuclideanCliffordAlgebra n => φ x) h

/-- `α` in coordinates. -/
def ckSwapCoord (j : Fin n) : EuclideanCliffordCoordinates n →L[ℝ] EuclideanCliffordCoordinates n :=
  LinearMap.toContinuousLinearMap
    ((euclideanCliffordCoordinateEquiv n).toLinearMap ∘ₗ (ckSwapHom j).toLinearMap ∘ₗ
      (euclideanCliffordCoordinateEquiv n).symm.toLinearMap)

/-- `α` in coordinates is `𝔈 ∘ α ∘ 𝔈⁻¹`. -/
theorem ckSwapCoord_apply (j : Fin n) (c : EuclideanCliffordCoordinates n) :
    ckSwapCoord j c =
      euclideanCliffordCoordinateEquiv n (ckSwapHom j ((euclideanCliffordCoordinateEquiv n).symm c)) :=
  rfl

/-- `Mₖ c = 𝔈(eₖ 𝔈⁻¹ c)`. -/
theorem cliffordCoordinateMulι_apply' (k : Fin n) (c : EuclideanCliffordCoordinates n) :
    cliffordCoordinateMulι k c =
      euclideanCliffordCoordinateEquiv n (𝔢 k * (euclideanCliffordCoordinateEquiv n).symm c) :=
  rfl

/-- **The exchange `σ(t, x) = (xⱼ, x + (t − xⱼ) eⱼ)`** of `x₀` and `xⱼ`. -/
def ckSwap (j : Fin n) : (ℝ × EuclideanPoint n) →L[ℝ] ℝ × EuclideanPoint n :=
  ((ContinuousLinearMap.proj j).comp (ContinuousLinearMap.snd ℝ ℝ (EuclideanPoint n))).prod
    (ContinuousLinearMap.snd ℝ ℝ (EuclideanPoint n) +
      (ContinuousLinearMap.fst ℝ ℝ (EuclideanPoint n) -
        (ContinuousLinearMap.proj j).comp (ContinuousLinearMap.snd ℝ ℝ (EuclideanPoint n))).smulRight
        (standardBasisVector j))

/-- `σ(t, x) = (xⱼ, x` with `xⱼ` replaced by `t)`. -/
theorem ckSwap_apply (j : Fin n) (p : ℝ × EuclideanPoint n) :
    ckSwap j p = (p.2 j, Function.update p.2 j p.1) := by
  classical
  refine Prod.ext rfl (funext fun k => ?_)
  simp only [ckSwap, ContinuousLinearMap.prod_apply, add_apply,
    ContinuousLinearMap.smulRight_apply, sub_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', ContinuousLinearMap.proj_apply, Pi.add_apply,
    Pi.smul_apply, standardBasisVector, Function.update_apply, Pi.single_apply, smul_eq_mul]
  split_ifs with h
  · subst h; ring
  · ring

/-- **`σ` is an involution.** -/
theorem ckSwap_ckSwap (j : Fin n) (p : ℝ × EuclideanPoint n) : ckSwap j (ckSwap j p) = p := by
  rw [ckSwap_apply, ckSwap_apply]
  simp

/-- `σ(1, 0) = (0, eⱼ)`. -/
theorem ckSwap_one_zero (j : Fin n) :
    ckSwap j ((1 : ℝ), (0 : EuclideanPoint n)) = ((0 : ℝ), standardBasisVector j) := by
  classical
  rw [ckSwap_apply]
  simp only [standardBasisVector, Pi.zero_apply]
  rfl

/-- `σ(0, eⱼ) = (1, 0)`. -/
theorem ckSwap_zero_self (j : Fin n) :
    ckSwap j ((0 : ℝ), standardBasisVector j) = ((1 : ℝ), (0 : EuclideanPoint n)) := by
  rw [← ckSwap_one_zero, ckSwap_ckSwap]

/-- `σ(0, eₖ) = (0, eₖ)`, `k ≠ j`. -/
theorem ckSwap_zero_of_ne {j k : Fin n} (h : k ≠ j) :
    ckSwap j ((0 : ℝ), standardBasisVector k) = ((0 : ℝ), standardBasisVector k) := by
  classical
  rw [ckSwap_apply]
  refine Prod.ext ?_ ?_
  · simp [standardBasisVector, Ne.symm h]
  · simp only [standardBasisVector]
    exact Function.update_eq_self_iff.2 (by simp [Ne.symm h])

/-! ## `∂₀ + D` under the exchange -/

/-- The coordinates of `α ∘ H ∘ σ`. -/
theorem ckCoordinates_ckSwapHom_comp_ckSwap (j : Fin n) (H : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n) :
    ckCoordinates (fun q => ckSwapHom j (H (ckSwap j q))) = ckSwapCoord j ∘ ckCoordinates H ∘ ckSwap j := by
  funext q
  simp [ckCoordinates, ckSwapCoord_apply]

/-- The derivative of the coordinates of `α ∘ H ∘ σ`, by the chain rule. -/
theorem hasFDerivAt_ckCoordinates_ckSwapHom_comp_ckSwap (j : Fin n)
    {H : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} {p : ℝ × EuclideanPoint n}
    (hH : DifferentiableAt ℝ (ckCoordinates H) (ckSwap j p)) :
    HasFDerivAt (ckCoordinates fun q => ckSwapHom j (H (ckSwap j q)))
      ((ckSwapCoord j).comp ((fderiv ℝ (ckCoordinates H) (ckSwap j p)).comp (ckSwap j))) p := by
  rw [ckCoordinates_ckSwapHom_comp_ckSwap]
  exact (ckSwapCoord j).hasFDerivAt.comp p (hH.hasFDerivAt.comp p (ckSwap j).hasFDerivAt)

/-- **`(∂₀ + D)(α ∘ H ∘ σ) = eⱼ α((∂₀ + D) H ∘ σ)`**, at a point where the coordinates of `H` are differentiable:
`∂₀` and `∂ⱼ` exchange, and `eⱼ α(eⱼ) = 1`, `eⱼ α(eₖ) = eₖ` for `k ≠ j`. -/
theorem smoothCKDirac_ckSwapHom_comp_ckSwap (j : Fin n)
    {H : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} {p : ℝ × EuclideanPoint n}
    (hH : DifferentiableAt ℝ (ckCoordinates H) (ckSwap j p)) :
    smoothCKDirac (fun q => ckSwapHom j (H (ckSwap j q))) p = 𝔢 j * ckSwapHom j (smoothCKDirac H (ckSwap j p)) := by
  have hd := hasFDerivAt_ckCoordinates_ckSwapHom_comp_ckSwap j hH
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n,
      Y = fun v => (euclideanCliffordCoordinateEquiv n).symm (fderiv ℝ (ckCoordinates H) (ckSwap j p) v) :=
    ⟨_, rfl⟩
  have hYc : ∀ v, fderiv ℝ (ckCoordinates H) (ckSwap j p) v = euclideanCliffordCoordinateEquiv n (Y v) := by
    intro v; rw [hY]; simp
  have hH' : smoothCKDirac H (ckSwap j p) = Y (1, 0) + ∑ k, 𝔢 k * Y ((0 : ℝ), standardBasisVector k) := by
    apply (euclideanCliffordCoordinateEquiv n).injective
    rw [euclideanCliffordCoordinateEquiv_smoothCKDirac hH, map_add, map_sum]
    simp only [hYc, cliffordCoordinateMulι_apply', LinearEquiv.symm_apply_apply]
  have key : ckSwapHom j (Y (ckSwap j (1, 0))) +
      ∑ k, 𝔢 k * ckSwapHom j (Y (ckSwap j ((0 : ℝ), standardBasisVector k))) =
      𝔢 j * ckSwapHom j (Y (1, 0) + ∑ k, 𝔢 k * Y ((0 : ℝ), standardBasisVector k)) := by
    simp only [map_add, map_sum, map_mul]
    rw [ckSwap_one_zero, Fintype.sum_eq_add_sum_compl j, Fintype.sum_eq_add_sum_compl j, ckSwap_zero_self,
      mul_add, mul_add, Finset.mul_sum, ← mul_assoc, ι_mul_ckSwapHom_ι_self, one_mul]
    have hrest : ∑ k ∈ {j}ᶜ, 𝔢 k * ckSwapHom j (Y (ckSwap j ((0 : ℝ), standardBasisVector k))) =
        ∑ k ∈ {j}ᶜ, 𝔢 j * (ckSwapHom j (𝔢 k) * ckSwapHom j (Y ((0 : ℝ), standardBasisVector k))) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' : k ≠ j := by simpa using hk
      rw [ckSwap_zero_of_ne hk', ← mul_assoc, ι_mul_ckSwapHom_ι_of_ne hk']
    rw [hrest]
    abel
  apply (euclideanCliffordCoordinateEquiv n).injective
  rw [hH', ← key, euclideanCliffordCoordinateEquiv_smoothCKDirac hd.differentiableAt, hd.fderiv, map_add, map_sum]
  simp only [ContinuousLinearMap.comp_apply, hYc, ckSwapCoord_apply, cliffordCoordinateMulι_apply',
    LinearEquiv.symm_apply_apply]

/-- **`α ∘ H ∘ σ` is monogenic with `H`.** -/
theorem SmoothCKMonogenicAt.ckSwap (j : Fin n) {H : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    {p : ℝ × EuclideanPoint n} (hH : SmoothCKMonogenicAt H (ckSwap j p)) :
    SmoothCKMonogenicAt (fun q => ckSwapHom j (H (ckSwap j q))) p := by
  refine ⟨?_, ?_⟩
  · rw [ckCoordinates_ckSwapHom_comp_ckSwap]
    exact (ckSwapCoord j).contDiff.contDiffAt.comp p
      (hH.1.comp p (CliffordAnalysis.ckSwap j).contDiff.contDiffAt)
  · rw [smoothCKDirac_ckSwapHom_comp_ckSwap j (hH.1.differentiableAt (by simp)), hH.2, map_zero, mul_zero]

/-- `α ∘ H ∘ σ` is monogenic on `σ⁻¹ Ω` for `H` monogenic on `Ω`. -/
theorem SmoothCKMonogenicOnNhd.ckSwap (j : Fin n) {H : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    {Ω : Set (ℝ × EuclideanPoint n)} (hH : SmoothCKMonogenicOnNhd H Ω) :
    SmoothCKMonogenicOnNhd (fun q => ckSwapHom j (H (ckSwap j q))) (ckSwap j ⁻¹' Ω) :=
  fun _ hp => (hH _ hp).ckSwap j

/-! ## Spatial derivatives -/

/-- `∂ₖ F` in coordinates: the derivative of the coordinates along `(0, eₖ)`. -/
theorem euclideanCliffordCoordinateEquiv_smoothPartial_slice (k : Fin n)
    {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} {p : ℝ × EuclideanPoint n}
    (hF : DifferentiableAt ℝ (ckCoordinates F) p) :
    euclideanCliffordCoordinateEquiv n (smoothPartial k (fun x => F (p.1, x)) p.2) =
      fderiv ℝ (ckCoordinates F) p ((0 : ℝ), standardBasisVector k) := by
  have hF' : HasFDerivAt (ckCoordinates F) (fderiv ℝ (ckCoordinates F) p) (p.1, p.2) := hF.hasFDerivAt
  have hc := hF'.comp p.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1 p.2)
  have h := cliffordCoordinates_smoothPartial_apply k (fun x => F (p.1, x)) p.2 hc.differentiableAt
  rw [cliffordCoordinates_apply] at h
  rw [h, show cliffordCoordinates (fun x => F (p.1, x)) = ckCoordinates F ∘ Prod.mk p.1 from rfl, hc.fderiv]
  rfl

/-- **`∂ⱼ(α ∘ F ∘ σ) = α(∂₀ F ∘ σ)`.** -/
theorem smoothPartial_ckSwapHom_comp_ckSwap (j : Fin n)
    {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} {p : ℝ × EuclideanPoint n}
    (hF : DifferentiableAt ℝ (ckCoordinates F) (ckSwap j p)) :
    smoothPartial j (fun x => ckSwapHom j (F (ckSwap j (p.1, x)))) p.2 =
      ckSwapHom j (smoothCKTimeDerivative F (ckSwap j p)) := by
  have hd := hasFDerivAt_ckCoordinates_ckSwapHom_comp_ckSwap j hF
  apply (euclideanCliffordCoordinateEquiv n).injective
  rw [euclideanCliffordCoordinateEquiv_smoothPartial_slice j (F := fun q => ckSwapHom j (F (ckSwap j q)))
    hd.differentiableAt, hd.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ckSwap_zero_self, ckSwapCoord_apply, ← euclideanCliffordCoordinateEquiv_smoothCKTimeDerivative hF,
    LinearEquiv.symm_apply_apply]

/-- **Monogenic primitives in `xⱼ`** [BDS82, 20.4, p. 167], `n + 1 ≥ 2`: for `Ω ⊆ ℝ × ℝ^{n+1}` open, containing with
each `(t, x)` the segment from `(t, x − xⱼ eⱼ)`, and `G` monogenic for `∂₀ + D` on `Ω`, some `F` monogenic on `Ω` has
`∂ⱼ F = G`: `F = α ∘ F' ∘ σ` for a primitive `F'` in `x₀` of `α ∘ G ∘ σ` (20.3). -/
theorem exists_smoothCKMonogenicOnNhd_smoothPartial_eq (hn : 2 ≤ n + 1) (j : Fin (n + 1))
    {Ω : Set (ℝ × EuclideanPoint (n + 1))} (hΩ : IsOpen Ω)
    (hseg : ∀ p ∈ Ω, ∀ s ∈ uIcc (0 : ℝ) (p.2 j), (p.1, Function.update p.2 j s) ∈ Ω)
    {G : ℝ × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} (hG : SmoothCKMonogenicOnNhd G Ω) :
    ∃ F : ℝ × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      SmoothCKMonogenicOnNhd F Ω ∧ ∀ p ∈ Ω, smoothPartial j (fun x => F (p.1, x)) p.2 = G p := by
  have hΩ' : IsOpen (ckSwap j ⁻¹' Ω) := hΩ.preimage (ckSwap j).continuous
  have hseg' : ∀ q ∈ ckSwap j ⁻¹' Ω, ∀ s ∈ uIcc (0 : ℝ) q.1, (s, q.2) ∈ ckSwap j ⁻¹' Ω := by
    intro q hq s hs
    have h := hseg _ hq s (by simpa [ckSwap_apply] using hs)
    rw [ckSwap_apply, Function.update_idem] at h
    rwa [mem_preimage, ckSwap_apply]
  obtain ⟨F', hF', hF'G⟩ := exists_smoothCKMonogenicOnNhd_smoothCKTimeDerivative_eq hn hΩ' hseg' (hG.ckSwap j)
  have hΩσ : ckSwap j ⁻¹' (ckSwap j ⁻¹' Ω) = Ω := by
    ext p; simp [ckSwap_ckSwap]
  refine ⟨fun q => ckSwapHom j (F' (ckSwap j q)), hΩσ ▸ hF'.ckSwap j, fun p hp => ?_⟩
  have hp' : ckSwap j p ∈ ckSwap j ⁻¹' Ω := by rw [mem_preimage, ckSwap_ckSwap]; exact hp
  rw [smoothPartial_ckSwapHom_comp_ckSwap j ((hF' _ hp').1.differentiableAt (by simp)), hF'G _ hp',
    ckSwap_ckSwap, ckSwapHom_ckSwapHom]

/-! ## `∂^α F = G` [BDS82, 20.5] -/

/-- The derivative in a variable of `ℝ × ℝⁿ`: `∂₀` for `none`, the spatial `∂ⱼ` for `some j`. -/
def smoothCKPartial : Option (Fin n) → (ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n) →
    ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n
  | none => smoothCKTimeDerivative
  | some j => fun F p => smoothPartial j (fun x => F (p.1, x)) p.2

/-- The derivative in a variable only sees the germ of its argument. -/
theorem smoothCKPartial_congr_of_eventuallyEq (d : Option (Fin n))
    {F G : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} {p : ℝ × EuclideanPoint n} (h : F =ᶠ[𝓝 p] G) :
    smoothCKPartial d F p = smoothCKPartial d G p := by
  cases d with
  | none => exact (smoothCKTimeDerivative_congr_of_eventuallyEq h :)
  | some j =>
    obtain ⟨t, x⟩ := p
    have hx : Tendsto (fun y : EuclideanPoint n => (t, y)) (𝓝 x) (𝓝 (t, x)) :=
      (continuous_const.prodMk continuous_id).tendsto x
    exact smoothPartial_congr_of_eventuallyEq (f := fun y => F (t, y)) (g := fun y => G (t, y)) j
      (hx.eventually h)

/-- **A monogenic primitive in any variable**, `n + 1 ≥ 2`, on an open set containing the segments in that variable
to the hyperplane through the origin: 20.3 for `x₀`, 20.4 for `xⱼ`. -/
theorem exists_smoothCKMonogenicOnNhd_smoothCKPartial_eq (hn : 2 ≤ n + 1) (d : Option (Fin (n + 1)))
    {Ω : Set (ℝ × EuclideanPoint (n + 1))} (hΩ : IsOpen Ω)
    (hseg₀ : ∀ p ∈ Ω, ∀ s ∈ uIcc (0 : ℝ) p.1, (s, p.2) ∈ Ω)
    (hseg : ∀ j, ∀ p ∈ Ω, ∀ s ∈ uIcc (0 : ℝ) (p.2 j), (p.1, Function.update p.2 j s) ∈ Ω)
    {G : ℝ × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} (hG : SmoothCKMonogenicOnNhd G Ω) :
    ∃ F : ℝ × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      SmoothCKMonogenicOnNhd F Ω ∧ ∀ p ∈ Ω, smoothCKPartial d F p = G p := by
  cases d with
  | none => exact exists_smoothCKMonogenicOnNhd_smoothCKTimeDerivative_eq hn hΩ hseg₀ hG
  | some j => exact exists_smoothCKMonogenicOnNhd_smoothPartial_eq hn j hΩ (hseg j) hG

/-- **`∂^α F = G`** [BDS82, 20.5, p. 167], `n + 1 ≥ 2`: for `Ω ⊆ ℝ × ℝ^{n+1}` open, containing with each point the
segments in every variable to the hyperplanes through the origin, and `G` monogenic on `Ω`, for every finite sequence
of variables `d₁, …, dₖ` some `F` monogenic on `Ω` has `∂_{d₁} ⋯ ∂_{dₖ} F = G` on `Ω`; a multi-index `α` is the
sequence taking each variable `αᵢ` times. -/
theorem exists_smoothCKMonogenicOnNhd_foldr_smoothCKPartial_eq (hn : 2 ≤ n + 1)
    {Ω : Set (ℝ × EuclideanPoint (n + 1))} (hΩ : IsOpen Ω)
    (hseg₀ : ∀ p ∈ Ω, ∀ s ∈ uIcc (0 : ℝ) p.1, (s, p.2) ∈ Ω)
    (hseg : ∀ j, ∀ p ∈ Ω, ∀ s ∈ uIcc (0 : ℝ) (p.2 j), (p.1, Function.update p.2 j s) ∈ Ω)
    (l : List (Option (Fin (n + 1))))
    {G : ℝ × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} (hG : SmoothCKMonogenicOnNhd G Ω) :
    ∃ F : ℝ × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      SmoothCKMonogenicOnNhd F Ω ∧ ∀ p ∈ Ω, l.foldr smoothCKPartial F p = G p := by
  induction l generalizing G with
  | nil => exact ⟨G, hG, fun _ _ => rfl⟩
  | cons d l ih =>
    obtain ⟨F₁, hF₁, hF₁G⟩ := exists_smoothCKMonogenicOnNhd_smoothCKPartial_eq hn d hΩ hseg₀ hseg hG
    obtain ⟨F, hF, hFF₁⟩ := ih hF₁
    refine ⟨F, hF, fun p hp => ?_⟩
    rw [List.foldr_cons, ← hF₁G p hp]
    exact smoothCKPartial_congr_of_eventuallyEq d
      (Filter.eventuallyEq_of_mem (hΩ.mem_nhds hp) fun q hq => hFF₁ q hq)

end CliffordAnalysis
