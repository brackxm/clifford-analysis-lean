/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.DiracSolvabilityOpen
public import CliffordAnalysis.Harmonic.Meromorphic
public import CliffordAnalysis.Harmonic.HarmonicRegularity

/-!
# The classical Mittag-Leffler theorem as a corollary of the cocycle form

[BDS82, 21.1, p. 167]: the classical Mittag-Leffler theorem of 12.3.6, proved in
`Harmonic/MittagLeffler.lean` by approximating the singular parts by Taylor polynomials, "may be
obtained as a corollary to another form of the Mittag-Leffler theorem", the cocycle form
[BDS82, 21.2, p. 167] (`exists_sub_eq_of_cocycle`), through [BDS82, 21.5, pp. 168–169]
(`exists_smoothMonogenicOnNhd_eq_add_of_discrete`). This module carries that out.

* `exists_smoothMonogenicOnNhd_eq_add_of_forall_not_accPt` — **Mittag-Leffler's theorem**
  [BDS82, 21.5, pp. 168–169] in the source's setting: for `S ⊆ ℝ^{n+1}` without limit point and
  `Gₐ` monogenic off `a ∈ S`, some `f` is monogenic off `S` with `f − Gₐ` monogenic near each `a`.
* `exists_hasSingularParts_of_cocycle` — **12.3.6 from 21.2** [BDS82, 21.1, p. 167; 12.3.6,
  pp. 95–97]: for distinct `aᵢ` with `|aᵢ| → ∞` and `Gᵢ` `C²` with `D Gᵢ = 0` off `aᵢ`, there is
  `f` with the singular parts `Gᵢ` (`HasSingularParts`, the conclusion of `exists_mittagLeffler`),
  obtained from the cocycle form and not from the Taylor approximation.

## The argument

The points `aᵢ` have no accumulation point (`not_accPt_range_of_tendsto`, [BDS82, 12.3.3]), so
their set `S` is as in 21.5; the singular part at `a = aᵢ` is `Gᵢ`, the index being recovered by
`Function.invFun` from the injectivity of `i ↦ aᵢ`. A `C²` function with `D = 0` on an open set
is smooth there (`smoothMonogenicOnNhd_of_cliffordContDiffOn`), and conversely; the balls of 21.5
are those of the sup norm on `EuclideanPoint (n + 1)`, and contain the Euclidean balls of 12.3.6
of the same radius (`norm_le_euclideanNorm`).

## Deviations

The source's principal parts `Gᵢ ∈ R_(r)(S)` are finite sums `∑_k ∑ W^{(aᵢ)}_{l₁…l_k} λ_{l₁…l_k}` of
derivatives of the Cauchy kernel; here, as in `Harmonic/MittagLeffler.lean` and
`FunctionTheory/DiracSolvabilityOpen.lean`, they are any functions monogenic off `aᵢ`, and "admits
`aᵢ` as poles and `Gᵢ` as corresponding principal parts" is read as: `f − Gᵢ` extends monogenically
across `aᵢ`. The dimension is `n + 1 ≥ 2` in 21.5 and `n ≥ 2` in 12.3.6, as in the cited modules.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Metric Set Function

namespace CliffordAnalysis

/-- **Mittag-Leffler's theorem** [BDS82, 21.5, pp. 168–169], `n + 1 ≥ 2`, in the source's
setting: for `S ⊆ ℝ^{n+1}` without limit point and `Gₐ` monogenic off `a ∈ S`, some `f` monogenic
on `ℝ^{n+1} ∖ S` has `f = Gₐ + hₐ` off `a` near each `a ∈ S`, `hₐ` monogenic on a ball about `a`:
`exists_smoothMonogenicOnNhd_eq_add_of_discrete` with `Ω = ℝ^{n+1}`. -/
theorem exists_smoothMonogenicOnNhd_eq_add_of_forall_not_accPt {n : ℕ} (hn : 2 ≤ n + 1)
    {S : Set (EuclideanPoint (n + 1))} (hS : ∀ x, ¬ AccPt x (𝓟 S))
    {G : EuclideanPoint (n + 1) → EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hG : ∀ a ∈ S, SmoothMonogenicOnNhd (G a) {a}ᶜ) :
    ∃ f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1), SmoothMonogenicOnNhd f Sᶜ ∧
      ∀ a ∈ S, ∃ r > 0, ∃ h : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
        SmoothMonogenicOnNhd h (ball a r) ∧ ∀ x ∈ ball a r \ {a}, f x = G a x + h x := by
  have hS' : ∀ x ∈ (univ : Set (EuclideanPoint (n + 1))), ∃ r > 0, ball x r ∩ S ⊆ {x} := by
    intro x _
    have h := hS x
    rw [accPt_iff_nhds, not_forall] at h
    obtain ⟨U, hU⟩ := h
    rw [Classical.not_imp] at hU
    obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.1 hU.1
    refine ⟨r, hr, fun y hy => ?_⟩
    by_contra hyx
    exact hU.2 ⟨y, ⟨hrU hy.1, hy.2⟩, hyx⟩
  obtain ⟨f, hf, hfa⟩ :=
    exists_smoothMonogenicOnNhd_eq_add_of_discrete hn isOpen_univ (subset_univ S) hS' hG
  exact ⟨f, by simpa [compl_eq_univ_sdiff] using hf, hfa⟩

/-- **The classical Mittag-Leffler theorem from the cocycle form** [BDS82, 21.1, p. 167; 12.3.6,
pp. 95–97], `n ≥ 2`: for distinct points `aᵢ` of `ℝⁿ` with `|aᵢ| → ∞` and functions `Gᵢ`, `C²`
with `D Gᵢ = 0` off `aᵢ`, some `f` has the singular parts `Gᵢ` at the `aᵢ` — the statement of
`exists_hasSingularParts`, here derived from Mittag-Leffler's theorem for an open cover
[BDS82, 21.2] through 21.5 (`exists_smoothMonogenicOnNhd_eq_add_of_forall_not_accPt`). -/
theorem exists_hasSingularParts_of_cocycle {n : ℕ} (hn : 2 ≤ n) (a : ℕ → EuclideanPoint n)
    (ha : Injective a) (hlim : Tendsto (fun i => euclideanNorm (a i)) atTop atTop)
    (G : ℕ → EuclideanPoint n → EuclideanCliffordAlgebra n)
    (hG : ∀ i, CliffordContDiffOn 2 (G i) {a i}ᶜ ∧ Set.EqOn (smoothDirac (G i)) 0 {a i}ᶜ) :
    ∃ f, HasSingularParts a G f := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  -- the singular part at a point of `range a`
  have hG' : ∀ b ∈ range a, SmoothMonogenicOnNhd (G (invFun a b)) {b}ᶜ := by
    rintro b ⟨i, rfl⟩
    rw [leftInverse_invFun ha i]
    exact smoothMonogenicOnNhd_of_cliffordContDiffOn hn isOpen_compl_singleton (hG i).1 (hG i).2
  obtain ⟨f, hf, hfa⟩ := exists_smoothMonogenicOnNhd_eq_add_of_forall_not_accPt hn
    (not_accPt_range_of_tendsto hlim) hG'
  obtain ⟨hfs, hfD⟩ :=
    (smoothMonogenicOnNhd_iff_of_isOpen (isOpen_compl_range_of_tendsto hlim)).1 hf
  refine ⟨f, hfs.cliffordContDiffOn 2, hfD, fun i => ?_⟩
  obtain ⟨r, hr, h, hh, hfh⟩ := hfa (a i) ⟨i, rfl⟩
  obtain ⟨hhs, hhD⟩ := (smoothMonogenicOnNhd_iff_of_isOpen isOpen_ball).1 hh
  have hsub : {x : EuclideanPoint (m + 1) | euclideanNorm (x - a i) < r} ⊆ ball (a i) r :=
    fun x hx => by
      rw [mem_ball, dist_eq_norm]
      exact (norm_le_euclideanNorm _).trans_lt hx
  refine ⟨r, hr, h, (show ContDiffOn ℝ 2 _ _ from hhs.cliffordContDiffOn 2).mono hsub,
    hhD.mono hsub, fun x hxa hx => ?_⟩
  rw [hfh x ⟨hsub hx, hxa⟩, leftInverse_invFun ha i]
  exact add_comm _ _

end CliffordAnalysis
