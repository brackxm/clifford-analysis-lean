/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedTaylor.LaurentSeriesCK

/-!
# The terms of the generalized Laurent series in the `(x₀, x)` model

[DSS92, II.5.3.2, Theorem 5.3.4, p. 273; II.5.2, Theorem 5.2.2 (i), p. 269], the existence half of
the generalized Laurent series read back in the `(x₀, x)` model of the source (`Cl_{0,n}` values,
`∂₀ + D`). For `F` CK-monogenic on `(ℝ × ℝⁿ) ∖ (L × {0})`, `L ⊂ ℝ` closed, the series `f = ∑_k f_k`
of `f = ckAxisLast F` on `ℝ^{n+1} ∖ ({0} × L)`
(`GeneralizedTaylor/LaurentSeriesAxisComplement.lean`) is read back through the inverse change of
model (`ckAxisLastInv`, `ckAxisLastHomeomorph`) and the decomposition `Cl_{0,n+1} = ψ(Cl_{0,n}) ⊕
ψ(Cl_{0,n}) e₀` (`ckPairEquiv`, `ckAxisLastComponents`, `ckAxisLastFstCoord`, `ckAxisLastSndCoord`):

* `ckGeneralizedLaurentTerm` — **the `k`-th term** `(F¹_k, F²_k)`, the components of `f_k` at
  `(x, x₀)`.
* `smoothCKMonogenicOnNhd_ckGeneralizedLaurentTerm` — **both components are CK-monogenic off
  `L × {0}`**.
* `hasSum_ckGeneralizedLaurentTerm` — **`F = ∑_k F¹_k` and `0 = ∑_k F²_k`** pointwise at the points
  of the axis region (the union of the balls about the axis inside the domain), in coordinates.
* `tendsto_ckGeneralizedLaurentTerm_cocompact` — **every term vanishes at infinity** when `L` is
  compact and `F → 0` at infinity: `F¹_k, F²_k ∈ M_{l,0}`.

## Deviations from the source

The series of `ψ ∘ F` is carried back as pairs; that the second components vanish termwise and that
the terms have order `k` in the sense of `IsGeneralizedLaurentOrder` are
`GeneralizedTaylor/LaurentOrderUnique.lean` and `GeneralizedTaylor/LaurentOrderTerms.lean`. The
pointwise sum is proved on the axis region only.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Metric
open scoped ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

/-! ## The inverse change of model -/

/-- `(x₀, x) ↦ (x, x₀)`, the inverse of `ckAxisLastMap`. -/
def ckAxisLastInv (n : ℕ) (p : ℝ × EuclideanPoint n) : EuclideanPoint (n + 1) :=
  linearSubstMap (permMatrix (axisLastPerm n).symm) ((ckPointEquiv n).symm p)

theorem ckAxisLastMap_ckAxisLastInv (p : ℝ × EuclideanPoint n) :
    ckAxisLastMap n (ckAxisLastInv n p) = p := by
  rw [ckAxisLastMap, ckAxisLastInv, linearSubstMap_permMatrix_linearSubstMap_symm,
    ContinuousLinearEquiv.apply_symm_apply]

theorem ckAxisLastInv_ckAxisLastMap (z : EuclideanPoint (n + 1)) :
    ckAxisLastInv n (ckAxisLastMap n z) = z := by
  rw [ckAxisLastMap, ckAxisLastInv, ContinuousLinearEquiv.symm_apply_apply]
  exact linearSubstMap_permMatrix_symm _ z

/-- `ckAxisLastMap` as a homeomorphism. -/
def ckAxisLastHomeomorph (n : ℕ) : EuclideanPoint (n + 1) ≃ₜ ℝ × EuclideanPoint n where
  toFun := ckAxisLastMap n
  invFun := ckAxisLastInv n
  left_inv := ckAxisLastInv_ckAxisLastMap
  right_inv := ckAxisLastMap_ckAxisLastInv
  continuous_toFun := (ckPointEquiv n).continuous.comp (linearSubstMap _).continuous
  continuous_invFun := (linearSubstMap _).continuous.comp (ckPointEquiv n).symm.continuous

/-! ## The components `Cl_{0,n+1} = ψ(Cl_{0,n}) ⊕ ψ(Cl_{0,n}) e₀` -/

/-- `(b, c) ↦ ψ(b) + ψ(c) e₀` as a linear equivalence. -/
def ckPairEquiv (n : ℕ) :
    (EuclideanCliffordAlgebra n × EuclideanCliffordAlgebra n) ≃ₗ[ℝ]
      EuclideanCliffordAlgebra (n + 1) :=
  LinearEquiv.ofBijective (ckIdentificationPair n) ⟨ckIdentificationPair_injective, fun a => by
    obtain ⟨b, c, h⟩ := exists_ckIdentification_add_mul_ckE0 a
    exact ⟨(b, c), by simp [ckIdentificationPair, h]⟩⟩

theorem ckPairEquiv_apply (b c : EuclideanCliffordAlgebra n) :
    ckPairEquiv n (b, c) = ckIdentification n b + ckIdentification n c * ckE0 n := by
  simp [ckPairEquiv, ckIdentificationPair]

/-- **The `(x₀, x)` components of a value with the axis last**: `α⁻¹`, then the components in
`ψ(Cl_{0,n}) ⊕ ψ(Cl_{0,n}) e₀`. -/
def ckAxisLastComponents (n : ℕ) :
    EuclideanCliffordAlgebra (n + 1) →ₗ[ℝ]
      EuclideanCliffordAlgebra n × EuclideanCliffordAlgebra n :=
  (ckPairEquiv n).symm.toLinearMap ∘ₗ (permCliffordHom (axisLastPerm n).symm).toLinearMap

theorem ckAxisLastComponents_apply_permCliffordHom (b c : EuclideanCliffordAlgebra n) :
    ckAxisLastComponents n (permCliffordHom (axisLastPerm n)
      (ckIdentification n b + ckIdentification n c * ckE0 n)) = (b, c) := by
  simp only [ckAxisLastComponents, LinearMap.coe_comp, Function.comp_apply,
    AlgHom.toLinearMap_apply, permCliffordHom_symm_apply, LinearEquiv.coe_coe]
  rw [← ckPairEquiv_apply, LinearEquiv.symm_apply_apply]

/-- The first component in coordinates, a continuous linear map. -/
def ckAxisLastFstCoord (n : ℕ) :
    EuclideanCliffordCoordinates (n + 1) →L[ℝ] EuclideanCliffordCoordinates n :=
  LinearMap.toContinuousLinearMap ((euclideanCliffordCoordinateEquiv n).toLinearMap ∘ₗ
    LinearMap.fst ℝ _ _ ∘ₗ ckAxisLastComponents n ∘ₗ
      (euclideanCliffordCoordinateEquiv (n + 1)).symm.toLinearMap)

/-- The second component in coordinates, a continuous linear map. -/
def ckAxisLastSndCoord (n : ℕ) :
    EuclideanCliffordCoordinates (n + 1) →L[ℝ] EuclideanCliffordCoordinates n :=
  LinearMap.toContinuousLinearMap ((euclideanCliffordCoordinateEquiv n).toLinearMap ∘ₗ
    LinearMap.snd ℝ _ _ ∘ₗ ckAxisLastComponents n ∘ₗ
      (euclideanCliffordCoordinateEquiv (n + 1)).symm.toLinearMap)

theorem ckAxisLastFstCoord_apply (c : EuclideanCliffordAlgebra (n + 1)) :
    ckAxisLastFstCoord n (euclideanCliffordCoordinateEquiv (n + 1) c) =
      euclideanCliffordCoordinateEquiv n (ckAxisLastComponents n c).1 := by
  simp [ckAxisLastFstCoord]

theorem ckAxisLastSndCoord_apply (c : EuclideanCliffordAlgebra (n + 1)) :
    ckAxisLastSndCoord n (euclideanCliffordCoordinateEquiv (n + 1) c) =
      euclideanCliffordCoordinateEquiv n (ckAxisLastComponents n c).2 := by
  simp [ckAxisLastSndCoord]

/-! ## The terms -/

/-- **The `k`-th term of the generalized Laurent series of `F`, in the `(x₀, x)` model**: the
components of `f_k`, `f = ckAxisLast F` on `ℝ^{n+1} ∖ ({0} × L)`, at `(x, x₀)`. -/
def ckGeneralizedLaurentTerm (hn : 0 < n) (L : Set ℝ)
    (F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n) (k : ℕ)
    (p : ℝ × EuclideanPoint n) : EuclideanCliffordAlgebra n × EuclideanCliffordAlgebra n :=
  ckAxisLastComponents n (generalizedTaylorFunctionDomain (a := n) (b := 1) hn one_pos
    (axisComplement n (axisLastSet L)) (ckAxisLast F) k (ckAxisLastInv n p))

section Terms

variable (hn : 0 < n) {L : Set ℝ} (hL : IsClosed L)
  {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
  (hF : SmoothCKMonogenicOnNhd F (ckAxisComplement n L))
include hn hL hF

/-- **Both components of every term are CK-monogenic off `L × {0}`**
[DSS92, II.5.3.2, Theorem 5.3.4, p. 273]. -/
theorem smoothCKMonogenicOnNhd_ckGeneralizedLaurentTerm (k : ℕ) :
    SmoothCKMonogenicOnNhd (fun p => (ckGeneralizedLaurentTerm hn L F k p).1)
        (ckAxisComplement n L) ∧
      SmoothCKMonogenicOnNhd (fun p => (ckGeneralizedLaurentTerm hn L F k p).2)
        (ckAxisComplement n L) := by
  obtain ⟨F₁, F₂, h₁, h₂, heq⟩ := exists_ckGeneralizedLaurentTerm hn hL hF k
  have hterm : ∀ p, ckGeneralizedLaurentTerm hn L F k p = (F₁ p, F₂ p) := fun p => by
    rw [ckGeneralizedLaurentTerm, heq]
    simp only [ckAxisLastMap_ckAxisLastInv]
    exact ckAxisLastComponents_apply_permCliffordHom _ _
  simp only [hterm]
  exact ⟨h₁, h₂⟩

/-- **`F = ∑_k F¹_k` and `0 = ∑_k F²_k` on the axis region** [DSS92, II.5.3.2, Theorem 5.3.4,
p. 273; II.5.2, Theorem 5.2.2 (i), p. 269]: at a point whose image lies in the axis region of
`ℝ^{n+1} ∖ ({0} × L)`, pointwise, in coordinates. -/
theorem hasSum_ckGeneralizedLaurentTerm {p : ℝ × EuclideanPoint n}
    (hp : (euclideanSpaceEquiv (n + 1)).symm (ckAxisLastInv n p) ∈
      axisBallRegion (a := n) (b := 1) (axisComplement n (axisLastSet L))) :
    HasSum (fun k => euclideanCliffordCoordinateEquiv n (ckGeneralizedLaurentTerm hn L F k p).1)
        (euclideanCliffordCoordinateEquiv n (F p)) ∧
      HasSum (fun k => euclideanCliffordCoordinateEquiv n
          (ckGeneralizedLaurentTerm hn L F k p).2) 0 := by
  have hL' := isClosed_axisLastSet hL
  have hΩ := isOpen_axisComplement (a := n) hL'
  have hH : SmoothMonogenicOnNhd (ckAxisLast F) (axisComplement n (axisLastSet L)) := by
    rw [← preimage_ckAxisComplement]
    exact hF.ckAxisLast
  obtain ⟨hs, hD⟩ := (smoothMonogenicOnNhd_iff_of_isOpen hΩ).1 hH
  have hf2 : CliffordContDiffOn 2 (ckAxisLast F) (axisComplement n (axisLastSet L)) :=
    hs.of_le (by simp)
  have h := hasSum_generalizedTaylorFunctionDomain (a := n) (b := 1) hn one_pos hΩ hf2 hD hp
  simp only [cliffordCoordinatesL2, cliffordCoordinates_apply,
    ContinuousLinearEquiv.apply_symm_apply] at h
  have hval : ckAxisLastComponents n (ckAxisLast F (ckAxisLastInv n p)) = (F p, 0) := by
    rw [ckAxisLast, ckAxisLastMap_ckAxisLastInv,
      show ckIdentification n (F p) = ckIdentification n (F p) + ckIdentification n 0 * ckE0 n
        by simp]
    exact ckAxisLastComponents_apply_permCliffordHom _ _
  constructor
  · have h1 := (ckAxisLastFstCoord n).hasSum h
    simp only [ckAxisLastFstCoord_apply, hval] at h1
    exact h1
  · have h2 := (ckAxisLastSndCoord n).hasSum h
    simp only [ckAxisLastSndCoord_apply, hval, map_zero] at h2
    exact h2

end Terms

/-- **Every term vanishes at infinity** [DSS92, II.5.3.2, Theorem 5.3.4, p. 273,
`L_{l,k} ⊂ M_{l,0}`]: for `L` compact and `F → 0` at infinity, both components of every term
tend to `0` at infinity, in coordinates. -/
theorem tendsto_ckGeneralizedLaurentTerm_cocompact (hn : 0 < n) {L : Set ℝ} (hLc : IsCompact L)
    {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hF : SmoothCKMonogenicOnNhd F (ckAxisComplement n L))
    (hFi : Tendsto (ckCoordinates F) (cocompact _) (𝓝 0)) (k : ℕ) :
    Tendsto (fun p => euclideanCliffordCoordinateEquiv n (ckGeneralizedLaurentTerm hn L F k p).1)
        (cocompact _) (𝓝 0) ∧
      Tendsto (fun p => euclideanCliffordCoordinateEquiv n (ckGeneralizedLaurentTerm hn L F k p).2)
        (cocompact _) (𝓝 0) := by
  have hL := hLc.isClosed
  have hL' := isClosed_axisLastSet hL
  have hL'c : IsCompact (axisLastSet L) := by
    have : axisLastSet L = (fun t : ℝ => (fun _ : Fin 1 => t : EuclideanPoint 1)) '' L := by
      ext y
      simp only [axisLastSet, Set.mem_ofPred_eq, Set.mem_image]
      constructor
      · intro hy; exact ⟨y 0, hy, funext fun i => by rw [Subsingleton.elim i 0]⟩
      · rintro ⟨t, ht, rfl⟩; exact ht
    rw [this]
    exact hLc.image (continuous_pi fun _ => continuous_id)
  have hΩ := isOpen_axisComplement (a := n) hL'
  have hH : SmoothMonogenicOnNhd (ckAxisLast F) (axisComplement n (axisLastSet L)) := by
    rw [← preimage_ckAxisComplement]
    exact hF.ckAxisLast
  obtain ⟨hs, hD⟩ := (smoothMonogenicOnNhd_iff_of_isOpen hΩ).1 hH
  have hf2 : CliffordContDiffOn 2 (ckAxisLast F) (axisComplement n (axisLastSet L)) :=
    hs.of_le (by simp)
  have hmap : Tendsto (ckAxisLastMap n) (cocompact _) (cocompact _) :=
    (ckAxisLastHomeomorph n).map_cocompact.le
  have hinv : Tendsto (ckAxisLastInv n) (cocompact _) (cocompact _) :=
    (ckAxisLastHomeomorph n).symm.map_cocompact.le
  -- `ckAxisLast F → 0`
  set Φ : EuclideanCliffordCoordinates n →L[ℝ] EuclideanCliffordCoordinates (n + 1) :=
    LinearMap.toContinuousLinearMap ((euclideanCliffordCoordinateEquiv (n + 1)).toLinearMap ∘ₗ
      (permCliffordHom (axisLastPerm n)).toLinearMap ∘ₗ (ckIdentification n).toLinearMap ∘ₗ
        (euclideanCliffordCoordinateEquiv n).symm.toLinearMap) with hΦ
  have hHi : Tendsto (cliffordCoordinates (ckAxisLast F)) (cocompact _) (𝓝 0) := by
    have h := (Φ.continuous.tendsto 0).comp (hFi.comp hmap)
    rw [map_zero] at h
    refine h.congr fun z => ?_
    simp [hΦ, ckCoordinates, cliffordCoordinates, ckAxisLast]
  have hk := tendsto_generalizedLaurentTerm_cocompact (a := n) (b := 1) hn one_pos hL'c hf2 hD hHi k
  have hk' := hk.comp hinv
  constructor
  · have h := ((ckAxisLastFstCoord n).continuous.tendsto 0).comp hk'
    rw [map_zero] at h
    refine h.congr fun p => ?_
    simp only [Function.comp_apply, cliffordCoordinates_apply, ckAxisLastFstCoord_apply,
      ckGeneralizedLaurentTerm]
  · have h := ((ckAxisLastSndCoord n).continuous.tendsto 0).comp hk'
    rw [map_zero] at h
    refine h.congr fun p => ?_
    simp only [Function.comp_apply, cliffordCoordinates_apply, ckAxisLastSndCoord_apply,
      ckGeneralizedLaurentTerm]

end CliffordAnalysis
