/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Algebra.Module.Submodule.Map

/-!
# Internal direct sums inside a submodule

A family of submodules of `M` that is independent and whose supremum is a submodule `p` decomposes
`p` as an internal direct sum.  mathlib's `DirectSum.IsInternal` is stated for a family whose
supremum is `⊤`, so the statement has to be read inside `↥p`, with each piece pulled back along
`p.subtype`.  This file does that transport once, generically.

It exists because the Fischer decompositions of this library are of exactly that shape: the pieces
`Xˢ·M_{d-s}` and `|x|^{2j}·H_{d-2j}` are submodules of the *whole* polynomial space whose
supremum is the degree-`d` homogeneous piece, not `⊤`.

Nothing here is Clifford-specific, and nothing here is new mathematics: it is
`Submodule.map_comap_subtype` and injectivity of `Submodule.map` along an injective map, arranged
so that the two Fischer files can state `DirectSum.IsInternal` without repeating the argument.
Also here, for the regrouped Fischer decompositions: grouping an independent finite family along
the fibres of a map keeps it independent in a modular lattice (`iSupIndep.iSup_fiber`).
-/

@[expose] public section

namespace CliffordAnalysis

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- Independence is inherited by the pullbacks along a submodule inclusion: an element of the
pullback that lies in the supremum of the others has an image doing the same, and the image
determines it. -/
theorem iSupIndep_comap_subtype {ι : Type*} {p : Submodule R M} {A : ι → Submodule R M}
    (hA : iSupIndep A) :
    iSupIndep fun i => (A i).comap p.subtype := by
  rw [iSupIndep_def] at hA ⊢
  intro i
  rw [Submodule.disjoint_def]
  intro x hx hrest
  have hmem : (x : M) ∈ ⨆ (j) (_ : j ≠ i), A j := by
    have hle : (⨆ (j) (_ : j ≠ i), (A j).comap p.subtype) ≤
        (⨆ (j) (_ : j ≠ i), A j).comap p.subtype :=
      iSup_le fun j => iSup_le fun hj => Submodule.comap_mono (le_iSup₂ (f := fun j _ => A j) j hj)
    exact hle hrest
  exact Subtype.ext (Submodule.disjoint_def.mp (hA i) (x : M) hx hmem)

/-- If a family of submodules of `M` has supremum `p`, its pullbacks to `↥p` have supremum `⊤`.
Proved by pushing forward: `Submodule.map p.subtype` is injective, and it takes both sides
to `p`.

`A i ≤ p` is not a hypothesis: it follows from `hsup` by `le_iSup`, and requiring it separately
only made every call site discharge it twice. -/
theorem iSup_comap_subtype_eq_top {ι : Type*} {p : Submodule R M} {A : ι → Submodule R M}
    (hsup : ⨆ i, A i = p) :
    (⨆ i, (A i).comap p.subtype) = ⊤ := by
  have hle : ∀ i, A i ≤ p := fun i => hsup ▸ le_iSup A i
  refine Submodule.map_injective_of_injective p.injective_subtype ?_
  rw [Submodule.map_iSup, Submodule.map_subtype_top]
  calc
    ⨆ i, Submodule.map p.subtype ((A i).comap p.subtype)
        = ⨆ i, p ⊓ A i := by
          exact iSup_congr fun i => Submodule.map_comap_subtype p (A i)
    _ = ⨆ i, A i := iSup_congr fun i => inf_eq_right.mpr (hle i)
    _ = p := hsup

/-- **An independent family with supremum `p` decomposes `p` as an internal direct sum.**  This is
the `DirectSum.IsInternal` reading of "independent, and they span `p`", taken inside `↥p` because
that is where mathlib's predicate lives. -/
theorem directSum_isInternal_comap_subtype
    {ι : Type*} [DecidableEq ι] {p : Submodule R M} {A : ι → Submodule R M}
    (hindep : iSupIndep A) (hsup : ⨆ i, A i = p) :
    DirectSum.IsInternal fun i => (A i).comap p.subtype :=
  (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr
    ⟨iSupIndep_comap_subtype hindep, iSup_comap_subtype_eq_top hsup⟩

/-- Grouping an independent finite family along the fibres of a map gives an independent family:
the fibre suprema `⨆_{φ i = k} t i` are independent.  Needs modularity. -/
theorem iSupIndep.iSup_fiber {ι κ α : Type*} [CompleteLattice α] [IsModularLattice α]
    [Fintype ι] [Fintype κ] {t : ι → α} (ht : iSupIndep t) (φ : ι → κ) :
    iSupIndep fun k => ⨆ (i) (_ : φ i = k), t i := by
  classical
  have hsup : ∀ (p : ι → Prop) [DecidablePred p],
      ⨆ (i) (_ : p i), t i = (Finset.univ.filter p).sup t := by
    intro p _
    simp [Finset.sup_eq_iSup]
  rw [iSupIndep_iff_supIndep_univ, Finset.supIndep_iff_disjoint_erase]
  intro k _
  have hrest : (Finset.univ.erase k).sup (fun k => ⨆ (i) (_ : φ i = k), t i) ≤
      (Finset.univ.filter fun i => φ i ≠ k).sup t := by
    refine Finset.sup_le fun k' hk' => ?_
    rw [hsup]
    refine Finset.sup_mono fun i hi => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase] at hi hk' ⊢
    rw [hi]
    exact hk'.1
  refine Disjoint.mono_right hrest ?_
  rw [hsup]
  exact (ht.supIndep' Finset.univ).disjoint_sup_sup (Finset.subset_univ _)
    (Finset.subset_univ _) (Finset.disjoint_filter.mpr fun _ _ h h' => h' h)

end CliffordAnalysis
