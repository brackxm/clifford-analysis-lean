/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Algebra.InternalDirectSum
public import CliffordAnalysis.Polynomial.FischerRadialOrthogonal
public import Mathlib.LinearAlgebra.DFinsupp

/-!
# The Clifford-valued harmonic grading as an internal direct sum

`Polynomial/FischerRadialOrthogonal.lean` names the radial-harmonic pieces `|x|^{2j} H_{d-2j}` of
the degree-`d` homogeneous Clifford polynomials and proves them pairwise orthogonal, and audit
finding `W21` records that their independence and spanning were left in the linear-equivalence
spelling of `harmonicFischerAssemblyEquiv`.  This file restates them in mathlib's: the family
is `iSupIndep`, its supremum is the degree-`d` homogeneous piece, and the two together are
`DirectSum.IsInternal` inside that piece — the same packaging that
`Polynomial/FischerDirectSum.lean` gives the monogenic grading and `Scalar/FischerDirectSum.lean`
the scalar one.

Both facts are read off the assembly map: independence from its injectivity
(`harmonicFischerAssembly_injective`), spanning from its surjectivity
(`harmonicFischerAssembly_surjective`).  Nothing is re-proved.
-/

@[expose] public section

open scoped BigOperators

noncomputable section

namespace CliffordAnalysis

/-- Over a finite index the `DFinsupp` sum map is the plain sum of the underlying elements. -/
private theorem lsum_radialHarmonicCliffordPiece_eq_sum
    {n d : ℕ} (v : Π₀ j : Fin (d / 2 + 1), ↥(radialHarmonicCliffordPiece n d j)) :
    DFinsupp.lsum ℕ (fun j => (radialHarmonicCliffordPiece n d j).subtype) v =
      ∑ j : Fin (d / 2 + 1), ((v j : CliffordPolynomial n)) := by
  classical
  simp [DFinsupp.lsum_apply_apply, DFinsupp.sumAddHom_apply]

/-- **The radial-harmonic pieces are independent**: injectivity of the assembly map, read on the
submodule family. -/
theorem radialHarmonicCliffordPiece_iSupIndep {n : ℕ} (hn : 0 < n) (d : ℕ) :
    iSupIndep (radialHarmonicCliffordPiece n d) := by
  classical
  refine iSupIndep_of_dfinsupp_lsum_injective _ ?_
  intro v w hvw
  choose Hv hHv hHv' using fun j : Fin (d / 2 + 1) => mem_radialHarmonicCliffordPiece.mp (v j).2
  choose Hw hHw hHw' using fun j : Fin (d / 2 + 1) => mem_radialHarmonicCliffordPiece.mp (w j).2
  have hassembly : harmonicFischerAssembly n d (fun j => ⟨Hv j, hHv j⟩) =
      harmonicFischerAssembly n d (fun j => ⟨Hw j, hHw j⟩) := by
    refine Subtype.ext ?_
    rw [harmonicFischerAssembly_apply, harmonicFischerAssembly_apply]
    have hv := lsum_radialHarmonicCliffordPiece_eq_sum v
    have hw := lsum_radialHarmonicCliffordPiece_eq_sum w
    rw [hvw] at hv
    have hvw' : ∑ j : Fin (d / 2 + 1), ((v j : CliffordPolynomial n)) =
        ∑ j : Fin (d / 2 + 1), ((w j : CliffordPolynomial n)) := hv.symm.trans hw
    calc
      ∑ j : Fin (d / 2 + 1), polynomialRadiusPower (j : ℕ) (Hv j)
          = ∑ j : Fin (d / 2 + 1), ((v j : CliffordPolynomial n)) :=
            Finset.sum_congr rfl fun j _ => hHv' j
      _ = ∑ j : Fin (d / 2 + 1), ((w j : CliffordPolynomial n)) := hvw'
      _ = ∑ j : Fin (d / 2 + 1), polynomialRadiusPower (j : ℕ) (Hw j) :=
            (Finset.sum_congr rfl fun j _ => hHw' j).symm
  have htuple := harmonicFischerAssembly_injective hn hassembly
  ext j
  have hj : Hv j = Hw j := congrArg Subtype.val (congrFun htuple j)
  rw [← hHv' j, ← hHw' j, hj]

/-- **The radial-harmonic pieces span**: surjectivity of the assembly map, read on the
submodule family. -/
theorem iSup_radialHarmonicCliffordPiece {n : ℕ} (hn : 0 < n) (d : ℕ) :
    ⨆ j, radialHarmonicCliffordPiece n d j =
      (homogeneousCliffordSubmodule n d).restrictScalars ℝ := by
  refine le_antisymm (iSup_le fun j => radialHarmonicCliffordPiece_le n d j) ?_
  intro f hf
  obtain ⟨h, hh⟩ := harmonicFischerAssembly_surjective hn ⟨f, hf⟩
  have hf' : f = ∑ j : Fin (d / 2 + 1), polynomialRadiusPower (j : ℕ) (h j).1 := by
    rw [← harmonicFischerAssembly_apply, hh]
  rw [hf']
  refine Submodule.sum_mem _ fun j _ => Submodule.mem_iSup_of_mem j ?_
  exact mem_radialHarmonicCliffordPiece.mpr ⟨(h j).1, (h j).2, rfl⟩

/-- **The Clifford-valued harmonic Fischer decomposition** `P_d = ⨁_j |x|^{2j} H_{d-2j}`, as an
independent spanning family. -/
theorem cliffordHarmonicFischer_internal_directSum {n : ℕ} (hn : 0 < n) (d : ℕ) :
    iSupIndep (radialHarmonicCliffordPiece n d) ∧
      ⨆ j, radialHarmonicCliffordPiece n d j =
        (homogeneousCliffordSubmodule n d).restrictScalars ℝ :=
  ⟨radialHarmonicCliffordPiece_iSupIndep hn d, iSup_radialHarmonicCliffordPiece hn d⟩

/-- The same as `DirectSum.IsInternal`, inside the degree-`d` homogeneous subtype. -/
theorem cliffordHarmonicFischer_isInternal {n : ℕ} (hn : 0 < n) (d : ℕ) :
    DirectSum.IsInternal fun j : Fin (d / 2 + 1) =>
      (radialHarmonicCliffordPiece n d j).comap
        ((homogeneousCliffordSubmodule n d).restrictScalars ℝ).subtype :=
  directSum_isInternal_comap_subtype
    (radialHarmonicCliffordPiece_iSupIndep hn d) (iSup_radialHarmonicCliffordPiece hn d)

end CliffordAnalysis
