/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Spherical.Spin.Rotation
public import CliffordAnalysis.Euclidean.Centre

/-!
# The kernel of `Spin(n) → SO(n)` is `{±1}`

[DSS92, I.1.10.1–2, pp. 71–73]: the map `s ↦ (x ↦ s x s̄)` of `Spin(n)` to the orthogonal group
(`spinOrthogonal`) has kernel `{1, −1}` (`spinOrthogonal_eq_one_iff_eq_one_or_eq_neg_one`).
An `s` in the kernel fixes every generator, `s eⱼ s̄ = eⱼ` (`spinOrthogonal_eq_one_iff`), hence,
`s̄ s = 1`, commutes with them and is central (`Euclidean/Centre.lean`). Being even it is a scalar:
the centre is `ℝ` for even `n`, and `ℝ ⊕ ℝ e_N` with `e_N` odd for odd `n`. A scalar `a` with
`ā a = a² = 1` is `±1`. Surjectivity onto `SO(n)`, through the Cartan–Dieudonné theorem, is
`Spherical/Spin/SpinSurjective.lean`.
-/

@[expose] public section

noncomputable section

open CliffordAlgebra

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

/-- `s` maps to the identity exactly when it fixes every generator: `s eⱼ s̄ = eⱼ`. -/
theorem spinOrthogonal_eq_one_iff (s : spinGroup (euclideanQuadraticForm n)) :
    spinOrthogonal s = 1 ↔ ∀ j, (s : EuclideanCliffordAlgebra n) *
      ι (euclideanQuadraticForm n) (standardBasisVector j) * star s =
        ι (euclideanQuadraticForm n) (standardBasisVector j) := by
  classical
  have hid : ∀ j, (∑ i, idMatrix n j i • ι (euclideanQuadraticForm n) (standardBasisVector i)) =
      ι (euclideanQuadraticForm n) (standardBasisVector j) := fun j => by
    simp [idMatrix]
  constructor
  · intro h j
    have hM : spinMatrix s = idMatrix n := by
      funext j i
      have := congrArg (fun A : Matrix.orthogonalGroup (Fin n) ℝ => (A : Matrix _ _ ℝ) j i) h
      simpa [spinOrthogonal, idMatrix, Matrix.one_apply] using this
    rw [← spinMatrix_spec, hM, hid]
  · intro h
    have hM : spinMatrix s = idMatrix n :=
      funext fun j => row_eq_of_sum_eq (by rw [spinMatrix_spec, h, hid])
    apply Subtype.ext
    ext j i
    simp [spinOrthogonal, hM, idMatrix, Matrix.one_apply]

/-- **The kernel of `Spin(n) → SO(n)` is `{±1}`** [DSS92, I.1.10.2, p. 73]. -/
theorem spinOrthogonal_eq_one_iff_eq_one_or_eq_neg_one (s : spinGroup (euclideanQuadraticForm n)) :
    spinOrthogonal s = 1 ↔
      (s : EuclideanCliffordAlgebra n) = 1 ∨ (s : EuclideanCliffordAlgebra n) = -1 := by
  rw [spinOrthogonal_eq_one_iff]
  constructor
  · intro h₀
    have h : ∀ j, (s : EuclideanCliffordAlgebra n) *
        ι (euclideanQuadraticForm n) (standardBasisVector j) *
          star (s : EuclideanCliffordAlgebra n) =
            ι (euclideanQuadraticForm n) (standardBasisVector j) := fun j => by
      rw [← spinGroup.coe_star]
      exact h₀ j
    have hss : star (s : EuclideanCliffordAlgebra n) * s = 1 := spinGroup.coe_star_mul_self s
    have hcomm : ∀ j, Commute (ι (euclideanQuadraticForm n) (standardBasisVector j))
        (s : EuclideanCliffordAlgebra n) := fun j => by
      show _ * _ = _ * _
      calc ι (euclideanQuadraticForm n) (standardBasisVector j) * (s : EuclideanCliffordAlgebra n)
          = (s : EuclideanCliffordAlgebra n) *
              ι (euclideanQuadraticForm n) (standardBasisVector j) *
              star (s : EuclideanCliffordAlgebra n) * s := by rw [h j]
        _ = (s : EuclideanCliffordAlgebra n) *
              ι (euclideanQuadraticForm n) (standardBasisVector j) := by
            rw [mul_assoc _ (star _), hss, mul_one]
    have hcen := mem_center_of_forall_commute_gen hcomm
    have hev : (s : EuclideanCliffordAlgebra n) ∈ evenOdd (euclideanQuadraticForm n) 0 := by
      have := spinGroup.mem_even s.2
      rwa [← SetLike.mem_coe, ← Subalgebra.coe_toSubmodule, even_toSubmodule,
        SetLike.mem_coe] at this
    obtain ⟨a, ha⟩ : ∃ a : ℝ, (s : EuclideanCliffordAlgebra n) = algebraMap ℝ _ a := by
      rcases Nat.even_or_odd n with hn | hn
      · rw [center_eq_bot_of_even hn, Algebra.mem_bot] at hcen
        obtain ⟨a, ha⟩ := hcen
        exact ⟨a, ha.symm⟩
      · obtain ⟨a, b, hab⟩ := (mem_center_iff_of_odd hn _).mp hcen
        refine ⟨a, ?_⟩
        have h0 : b • euclideanPseudoscalar n ∈ evenOdd (euclideanQuadraticForm n) 0 := by
          have := sub_mem hev (show algebraMap ℝ (EuclideanCliffordAlgebra n) a ∈ _ from
            one_le_evenOdd_zero _ (Submodule.algebraMap_mem a))
          rwa [hab, add_sub_cancel_left] at this
        have h1 : b • euclideanPseudoscalar n ∈ evenOdd (euclideanQuadraticForm n) 1 := by
          have := euclideanPseudoscalar_mem_evenOdd (n := n)
          rw [(ZMod.natCast_eq_one_iff_odd).mpr hn] at this
          exact Submodule.smul_mem _ b this
        have hz := Submodule.disjoint_def.mp (evenOdd_isCompl (euclideanQuadraticForm n)).disjoint
          _ h0 h1
        rw [hab, hz, add_zero]
    have haa : a * a = 1 := by
      rw [ha, star_algebraMap, ← map_mul] at hss
      have hne : (1 : EuclideanCliffordAlgebra n) ≠ 0 := by
        rw [← euclideanCliffordBasis_empty]
        exact (euclideanCliffordBasis n).ne_zero ∅
      have hinj : Function.Injective (algebraMap ℝ (EuclideanCliffordAlgebra n)) := by
        intro x y hxy
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one] at hxy
        exact smul_left_injective ℝ hne hxy
      exact hinj (by rw [hss, map_one])
    rcases mul_self_eq_one_iff.mp haa with rfl | rfl
    · exact Or.inl (by rw [ha, map_one])
    · exact Or.inr (by rw [ha, map_neg, map_one])
  · rintro (h | h) j
    · rw [spinGroup.coe_star, show star (s : EuclideanCliffordAlgebra n) = 1 by rw [h, star_one],
        h, one_mul, mul_one]
    · rw [spinGroup.coe_star,
        show star (s : EuclideanCliffordAlgebra n) = -1 by rw [h, star_neg, star_one], h,
        neg_one_mul, mul_neg_one, neg_neg]

end CliffordAnalysis
