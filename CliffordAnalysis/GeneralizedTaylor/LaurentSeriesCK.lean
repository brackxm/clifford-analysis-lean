/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedTaylor.LaurentSeriesAxisComplement
public import CliffordAnalysis.Smooth.PermutationSubstitution
public import CliffordAnalysis.CKSmooth.Identification

/-!
# The generalized Laurent series in the `(x₀, x)` model

[DSS92, II.5.3.2, Theorem 5.3.4, p. 273; II.0.1.2, (0.10), p. 135], the model transfer for the
generalized Laurent series. The source works in `ℝ^m = ℝ^p × ℝ^q` with the Dirac operator of `ℝ^m`;
the `(x₀, x)` model of `GeneralizedTaylor/CauchyTransform.lean` and
`GeneralizedTaylor/LaurentOrder.lean` is `Cl_{0,n}`-valued with `∂₀ + D`, and
`GeneralizedTaylor/LaurentSeriesAxisComplement.lean` puts the rotated block first and the axis last.
Two steps connect them:

* the `e₀` identification `ψ : Cl_{0,n} → Cl_{0,n+1}` of `CKSmooth/Identification.lean`, under
  which `(∂₀ + D) F = 0` is `D_{n+1}(ψ ∘ F ∘ split) = 0` with `x₀` the first coordinate;
* the permutation `axisLastPerm` (`0 ↦ n`, `j + 1 ↦ j`) with the relabelling `α` of
  `Smooth/PermutationSubstitution.lean`, moving `x₀` to the last place
  (`ckAxisLastMap`, `ckAxisLastMap_apply`: `(x, x₀) ↦ (x₀, x)`).

* `ckAxisLast`, `SmoothCKMonogenicOnNhd.ckAxisLast` — **`F` CK-monogenic near `Ω` makes
  `α ∘ ψ ∘ F ∘ split ∘ A` monogenic on `ℝ^{n+1}`** near the corresponding set.
* `exists_ckAxisLast_add` — **back**: a function monogenic on `ℝ^{n+1}` (axis last) near that set
  is `α(ψ(F₁) + ψ(F₂) e₀)` with `F₁`, `F₂` CK-monogenic near `Ω`.
* `ckAxisComplement`, `axisLastSet`, `preimage_ckAxisComplement` — **the domains correspond**:
  `(ℝ × ℝⁿ) ∖ (L × {0})` pulls back to `ℝ^{n+1} ∖ ({0} × L)`.
* `exists_ckGeneralizedLaurentTerm` — **the terms of the series in the `(x₀, x)` model**: for
  `n ≥ 1`, `L` closed and `F` CK-monogenic on `(ℝ × ℝⁿ) ∖ (L × {0})`, the `k`-th term of the series
  of `ckAxisLast F` is `α(ψ(F¹_k) + ψ(F²_k) e₀)` with `F¹_k`, `F²_k` CK-monogenic on
  `(ℝ × ℝⁿ) ∖ (L × {0})`.

## Deviations from the source

The terms are carried back as pairs `(F¹_k, F²_k)`: the series of `ψ ∘ F` need not have
vanishing `e₀` components termwise unless `D(k)` commutes with right multiplication by `e₀`,
which is not proved here. The `L²` series, the order `k` on the spheres (`T_k` against
`M⁺(n, k) ⊕ ξ M⁺(n, k)` of `IsGeneralizedLaurentOrder`) and the vanishing at infinity are not yet
carried to the `(x₀, x)` model.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Metric
open scoped ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

/-! ## Moving `x₀` to the last place -/

/-- The permutation `0 ↦ n`, `j + 1 ↦ j` of `{0, …, n}`. -/
abbrev axisLastPerm (n : ℕ) : Equiv.Perm (Fin (n + 1)) := (finRotate (n + 1)).symm

theorem axisLastPerm_zero : axisLastPerm n 0 = Fin.last n := by
  rw [axisLastPerm, Equiv.symm_apply_eq, finRotate_last]

theorem axisLastPerm_succ (j : Fin n) : axisLastPerm n j.succ = j.castSucc := by
  rw [axisLastPerm, Equiv.symm_apply_eq, finRotate_apply, Fin.coeSucc_eq_succ]

/-- **`z = (x, x₀) ↦ (x₀, x)`**: the point of the `(x₀, x)` model of a point of `ℝ^{n+1}` with
the axis coordinate last. -/
def ckAxisLastMap (n : ℕ) (z : EuclideanPoint (n + 1)) : ℝ × EuclideanPoint n :=
  ckPointEquiv n (linearSubstMap (permMatrix (axisLastPerm n)) z)

theorem ckAxisLastMap_apply (z : EuclideanPoint (n + 1)) :
    ckAxisLastMap n z = (z (Fin.last n), fun j => z j.castSucc) := by
  simp only [ckAxisLastMap, ckPointEquiv_apply, linearSubstMap_permMatrix_apply,
    axisLastPerm_zero]
  congr 1
  funext j
  rw [Fin.tail, linearSubstMap_permMatrix_apply, axisLastPerm_succ]

/-- **A CK function in the model with the axis last**: `z ↦ α(ψ(F(x₀, x)))`, `ψ` the `e₀`
identification `Cl_{0,n} → Cl_{0,n+1}` and `α` the relabelling `e₀ ↦ eₙ`, `e_{j+1} ↦ e_j`. -/
def ckAxisLast (F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n)
    (z : EuclideanPoint (n + 1)) : EuclideanCliffordAlgebra (n + 1) :=
  permCliffordHom (axisLastPerm n) (ckIdentification n (F (ckAxisLastMap n z)))

/-- **CK monogenicity is monogenicity with the axis last**: `(∂₀ + D) F = 0` near `Ω` makes
`α ∘ ψ ∘ F ∘ split ∘ A` monogenic for the Dirac operator of `ℝ^{n+1}` near the corresponding set. -/
theorem SmoothCKMonogenicOnNhd.ckAxisLast {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    {Ω : Set (ℝ × EuclideanPoint n)} (hF : SmoothCKMonogenicOnNhd F Ω) :
    SmoothMonogenicOnNhd (ckAxisLast F) (ckAxisLastMap n ⁻¹' Ω) :=
  (smoothCKMonogenicOnNhd_iff_smoothMonogenicOnNhd_ckIdentification.1 hF).permCliffordHom_comp
    (axisLastPerm n)

/-- **Back to the `(x₀, x)` model**: a function monogenic on `ℝ^{n+1}` (axis last) near the set
corresponding to `Ω` is `α(ψ(F₁(x₀, x)) + ψ(F₂(x₀, x)) e₀)` with `F₁`, `F₂` CK-monogenic near
`Ω`. -/
theorem exists_ckAxisLast_add {G : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {Ω : Set (ℝ × EuclideanPoint n)} (hG : SmoothMonogenicOnNhd G (ckAxisLastMap n ⁻¹' Ω)) :
    ∃ F₁ F₂ : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n,
      SmoothCKMonogenicOnNhd F₁ Ω ∧ SmoothCKMonogenicOnNhd F₂ Ω ∧
      G = fun z => permCliffordHom (axisLastPerm n)
        (ckIdentification n (F₁ (ckAxisLastMap n z)) +
          ckIdentification n (F₂ (ckAxisLastMap n z)) * ckE0 n) := by
  set σ := axisLastPerm n
  set G' : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1) :=
    fun y => permCliffordHom σ.symm (G (linearSubstMap (permMatrix σ.symm) y)) with hG'
  have hG'm : SmoothMonogenicOnNhd G' (ckPointEquiv n ⁻¹' Ω) := by
    have h := hG.permCliffordHom_comp σ.symm
    refine h.mono fun y hy => ?_
    show ckPointEquiv n (linearSubstMap (permMatrix σ) (linearSubstMap (permMatrix σ.symm) y)) ∈ Ω
    rw [linearSubstMap_permMatrix_linearSubstMap_symm]
    exact hy
  obtain ⟨F₁, F₂, hF⟩ := exists_eq_ckIdentification_add G'
  rw [hF] at hG'm
  obtain ⟨h₁, h₂⟩ := smoothMonogenicOnNhd_ckIdentification_add_iff.1 hG'm
  refine ⟨F₁, F₂, h₁, h₂, funext fun z => ?_⟩
  have hz := congrFun hF (linearSubstMap (permMatrix σ) z)
  simp only [hG', linearSubstMap_permMatrix_symm] at hz
  rw [show ckAxisLastMap n z = ckPointEquiv n (linearSubstMap (permMatrix σ) z) from rfl, ← hz]
  have := permCliffordHom_symm_apply σ.symm (G z)
  rw [Equiv.symm_symm] at this
  exact this.symm

/-! ## The domain off a piece of the axis -/

/-- `(ℝ × ℝⁿ) ∖ (L × {0})`: the points `(x₀, x)` with `x ≠ 0` or `x₀ ∉ L`. -/
def ckAxisComplement (n : ℕ) (L : Set ℝ) : Set (ℝ × EuclideanPoint n) :=
  {p | p.2 ≠ 0 ∨ p.1 ∉ L}

/-- `L ⊂ ℝ` as a subset of `ℝ¹`. -/
def axisLastSet (L : Set ℝ) : Set (EuclideanPoint 1) := {y | y 0 ∈ L}

theorem isClosed_axisLastSet {L : Set ℝ} (hL : IsClosed L) : IsClosed (axisLastSet L) :=
  hL.preimage (continuous_apply 0)

/-- **The domains correspond**: `(x, x₀) ↦ (x₀, x)` pulls `(ℝ × ℝⁿ) ∖ (L × {0})` back to
`ℝ^{n+1} ∖ ({0} × L)` with the axis last. -/
theorem preimage_ckAxisComplement (L : Set ℝ) :
    ckAxisLastMap n ⁻¹' ckAxisComplement n L = axisComplement n (axisLastSet L) := by
  ext z
  have hlast : axialYPart (a := n) (b := 1) z 0 = z (Fin.last n) := by
    simp only [axialYPart]
    congr 1
  have hx : (‖axialXPart (a := n) (b := 1) z‖ ≠ 0) ↔ (fun j : Fin n => z j.castSucc) ≠ 0 := by
    rw [norm_ne_zero_iff, axialXPart, Ne, Ne,
      map_eq_zero_iff _ (euclideanSpaceEquiv n).symm.injective]
    rfl
  simp only [Set.mem_preimage, ckAxisComplement, axisComplement, axisLastSet,
    Set.mem_ofPred_eq, ckAxisLastMap_apply, hx, hlast]

/-- **The terms of the generalized Laurent series in the `(x₀, x)` model**
[DSS92, II.5.3.2, Theorem 5.3.4, p. 273]: for `n ≥ 1`, `L ⊂ ℝ` closed and `F` CK-monogenic on `(ℝ ×
ℝⁿ) ∖ (L × {0})`, the `k`-th term `f_k = D(k) f` of the series of `f = α ∘ ψ ∘ F ∘ split` (axis
last, `GeneralizedTaylor/LaurentSeriesAxisComplement.lean`) is `α(ψ(F¹_k) + ψ(F²_k) e₀)` read back
in the `(x₀, x)` model, with `F¹_k`, `F²_k` CK-monogenic on `(ℝ × ℝⁿ) ∖ (L × {0})`. -/
theorem exists_ckGeneralizedLaurentTerm (hn : 0 < n) {L : Set ℝ} (hL : IsClosed L)
    {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hF : SmoothCKMonogenicOnNhd F (ckAxisComplement n L)) (k : ℕ) :
    ∃ F₁ F₂ : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n,
      SmoothCKMonogenicOnNhd F₁ (ckAxisComplement n L) ∧
      SmoothCKMonogenicOnNhd F₂ (ckAxisComplement n L) ∧
      generalizedTaylorFunctionDomain (a := n) (b := 1) hn one_pos
          (axisComplement n (axisLastSet L)) (ckAxisLast F) k =
        fun z => permCliffordHom (axisLastPerm n)
          (ckIdentification n (F₁ (ckAxisLastMap n z)) +
            ckIdentification n (F₂ (ckAxisLastMap n z)) * ckE0 n) := by
  have hL' := isClosed_axisLastSet hL
  have hΩ := isOpen_axisComplement (a := n) hL'
  have hH : SmoothMonogenicOnNhd (ckAxisLast F) (axisComplement n (axisLastSet L)) := by
    rw [← preimage_ckAxisComplement]
    exact hF.ckAxisLast
  obtain ⟨hs, hD⟩ := (smoothMonogenicOnNhd_iff_of_isOpen hΩ).1 hH
  have hf2 : CliffordContDiffOn 2 (ckAxisLast F) (axisComplement n (axisLastSet L)) :=
    hs.of_le (by simp)
  obtain ⟨h2k, hDk⟩ := generalizedLaurentTerm_monogenic hn one_pos hL' hf2 hD k
  have hsk := contDiffOn_cliffordCoordinates_of_monogenic (by omega) hΩ h2k hDk
  have hmk := (smoothMonogenicOnNhd_iff_of_isOpen hΩ).2 ⟨hsk, hDk⟩
  have hmk' : SmoothMonogenicOnNhd (generalizedTaylorFunctionDomain (a := n) (b := 1) hn one_pos
      (axisComplement n (axisLastSet L)) (ckAxisLast F) k)
      (ckAxisLastMap n ⁻¹' ckAxisComplement n L) := by
    rw [preimage_ckAxisComplement]; exact hmk
  exact exists_ckAxisLast_add hmk'

end CliffordAnalysis
