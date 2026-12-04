/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Spherical.Spin.PinSurjective
public import CliffordAnalysis.Spherical.Spin.SpinThree

/-!
# `Pin(3)`: the odd part and the vectorial representation

[DSS92, 0.4.3.4–0.4.3.5, pp. 30–31], completing `Spherical/Spin/SpinThree.lean`: the odd part of
`Pin(3)` is the unit sphere `{x ∈ Cl⁻_{0,3} : x̄ x = 1}` and consists of the products `u v w` of three
unit vectors (`mem_pinGroup_odd_three_iff`, Proposition 2 and Theorem 3); so a rotation of `ℝ³` is
`x ↦ ŝ x s̄` with `s = w v` and an antirotation one with `s = u v w`
(`exists_pinOrthogonal_eq_three`, the Theorem of 0.4.3.5, through `Spherical/Spin/PinSurjective.lean`).

For odd `x` with `x̄ x = 1`, `x e₁` is even with `\overline{x e₁} x e₁ = ē₁ e₁ = 1`, hence `w v`
(Proposition 1, `exists_eq_ι_mul_ι_three`), and `x = w v (−e₁)`
(`exists_eq_ι_mul_ι_mul_ι_three`). The source writes the representation `χ(c)(a) = c a ĉ⁻¹`; here
it is `pinOrthogonal`, `x ↦ ĉ x c̄`, the same on unit vectors.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open CliffordAlgebra
open Matrix

open ClassicalAnalysis

namespace CliffordAnalysis

local notation "ι₃" => ι (euclideanQuadraticForm 3)
local notation "𝔢" i:max => ι (euclideanQuadraticForm 3) (standardBasisVector (n := 3) i)

/-- `ē₁ = −e₁` in `Cl_{0,3}`. -/
theorem star_gen_zero_three : star (𝔢 0) = -(𝔢 0) := by
  rw [CliffordAlgebra.star_def, CliffordAlgebra.involute_ι, map_neg, CliffordAlgebra.reverse_ι]

/-- **[DSS92, 0.4.3.4, Proposition 2 and Theorem 3, p. 30]**: an odd `x ∈ Cl_{0,3}` with `x̄ x = 1`
is a product of three unit vectors: `x e₁` is even of norm one, so `w v` (Proposition 1), and
`x = w v (−e₁)`. -/
theorem exists_eq_ι_mul_ι_mul_ι_three {x : EuclideanCliffordAlgebra 3}
    (hx : x ∈ evenOdd (euclideanQuadraticForm 3) 1) (hn : star x * x = 1) :
    ∃ u v w : Fin 3 → ℝ, u ⬝ᵥ u = 1 ∧ v ⬝ᵥ v = 1 ∧ w ⬝ᵥ w = 1 ∧ x = ι₃ u * ι₃ v * ι₃ w := by
  have hy : x * 𝔢 0 ∈ evenOdd (euclideanQuadraticForm 3) 0 := by
    have := evenOdd_mul_le (euclideanQuadraticForm 3) 1 1
      (Submodule.mul_mem_mul hx (ι_mem_evenOdd_one _ (standardBasisVector (n := 3) 0)))
    rwa [show (1 : ZMod 2) + 1 = 0 by decide] at this
  have hyn : star (x * 𝔢 0) * (x * 𝔢 0) = 1 := by
    rw [star_mul, star_gen_zero_three, mul_assoc, ← mul_assoc (star x), hn, one_mul, neg_mul,
      gen_mul_gen_self 0, neg_neg]
  obtain ⟨u, v, hu, hv, huv⟩ := exists_eq_ι_mul_ι_three hy hyn
  refine ⟨u, v, -standardBasisVector 0, hu, hv, by simp [standardBasisVector, dotProduct,
    Fin.sum_univ_three], ?_⟩
  rw [map_neg, mul_neg, ← huv, mul_assoc, gen_mul_gen_self 0, mul_neg, mul_one, neg_neg]

/-- **The odd part of `Pin(3)` is the unit sphere of `Cl⁻_{0,3}`, and consists of the products of
three unit vectors** [DSS92, 0.4.3.4, Proposition 2 and Theorem 3, p. 30]. -/
theorem mem_pinGroup_odd_three_iff (x : EuclideanCliffordAlgebra 3) :
    (x ∈ pinGroup (euclideanQuadraticForm 3) ∧ x ∈ evenOdd (euclideanQuadraticForm 3) 1 ↔
      x ∈ evenOdd (euclideanQuadraticForm 3) 1 ∧ star x * x = 1) ∧
    (x ∈ pinGroup (euclideanQuadraticForm 3) ∧ x ∈ evenOdd (euclideanQuadraticForm 3) 1 ↔
      ∃ u v w : Fin 3 → ℝ, u ⬝ᵥ u = 1 ∧ v ⬝ᵥ v = 1 ∧ w ⬝ᵥ w = 1 ∧ x = ι₃ u * ι₃ v * ι₃ w) := by
  have h2 : (∃ u v w : Fin 3 → ℝ, u ⬝ᵥ u = 1 ∧ v ⬝ᵥ v = 1 ∧ w ⬝ᵥ w = 1 ∧
      x = ι₃ u * ι₃ v * ι₃ w) →
      x ∈ pinGroup (euclideanQuadraticForm 3) ∧ x ∈ evenOdd (euclideanQuadraticForm 3) 1 := by
    rintro ⟨u, v, w, hu, hv, hw, rfl⟩
    refine ⟨Submonoid.mul_mem _ (Submonoid.mul_mem _
      (ι_mem_pinGroup (by simpa [dotProduct, sq] using hu))
      (ι_mem_pinGroup (by simpa [dotProduct, sq] using hv)))
      (ι_mem_pinGroup (by simpa [dotProduct, sq] using hw)), ?_⟩
    have h1 := evenOdd_mul_le (euclideanQuadraticForm 3) 1 1
      (Submodule.mul_mem_mul (ι_mem_evenOdd_one _ u) (ι_mem_evenOdd_one _ v))
    have h3 := evenOdd_mul_le (euclideanQuadraticForm 3) _ 1
      (Submodule.mul_mem_mul h1 (ι_mem_evenOdd_one _ w))
    rwa [show (1 : ZMod 2) + 1 + 1 = 1 by decide] at h3
  refine ⟨⟨fun h => ⟨h.2, pinGroup.star_mul_self_of_mem h.1⟩,
    fun h => h2 (exists_eq_ι_mul_ι_mul_ι_three h.1 h.2)⟩,
    ⟨fun h => exists_eq_ι_mul_ι_mul_ι_three h.2 (pinGroup.star_mul_self_of_mem h.1), h2⟩⟩

/-- **Rotations and antirotations of `ℝ³` from unit vectors** [DSS92, 0.4.3.5, Theorem, p. 31]: a
rotation is `x ↦ ŝ x s̄` with `s = w v`, an antirotation with `s = u v w`, products of unit
vectors. -/
theorem exists_pinOrthogonal_eq_three (A : Matrix.orthogonalGroup (Fin 3) ℝ) :
    ((A : Matrix (Fin 3) (Fin 3) ℝ).det = 1 → ∃ (s : pinGroup (euclideanQuadraticForm 3))
      (w v : Fin 3 → ℝ), w ⬝ᵥ w = 1 ∧ v ⬝ᵥ v = 1 ∧ (s : EuclideanCliffordAlgebra 3) = ι₃ w * ι₃ v ∧
        pinOrthogonal s = A) ∧
    ((A : Matrix (Fin 3) (Fin 3) ℝ).det = -1 → ∃ (s : pinGroup (euclideanQuadraticForm 3))
      (u v w : Fin 3 → ℝ), u ⬝ᵥ u = 1 ∧ v ⬝ᵥ v = 1 ∧ w ⬝ᵥ w = 1 ∧
        (s : EuclideanCliffordAlgebra 3) = ι₃ u * ι₃ v * ι₃ w ∧ pinOrthogonal s = A) := by
  obtain ⟨s, m, hpar, hdet, hs, -⟩ := exists_pinOrthogonal_eq A
  refine ⟨fun h1 => ?_, fun h1 => ?_⟩
  · have hm : Even m := (neg_one_pow_eq_one_iff_even (by norm_num : (-1 : ℝ) ≠ 1)).1 (hdet ▸ h1)
    rw [(ZMod.natCast_eq_zero_iff_even).mpr hm] at hpar
    have hspin := ((mem_spinGroup_three_iff s).1.2 ⟨hpar, pinGroup.star_mul_self_of_mem s.2⟩)
    obtain ⟨w, v, hw, hv, hwv⟩ := (mem_spinGroup_three_iff s).2.1 hspin
    exact ⟨s, w, v, hw, hv, hwv, hs⟩
  · have hm : Odd m := (neg_one_pow_eq_neg_one_iff_odd (by norm_num : (-1 : ℝ) ≠ 1)).1 (hdet ▸ h1)
    rw [(ZMod.natCast_eq_one_iff_odd).mpr hm] at hpar
    obtain ⟨u, v, w, hu, hv, hw, huvw⟩ := (mem_pinGroup_odd_three_iff s).2.1 ⟨s.2, hpar⟩
    exact ⟨s, u, v, w, hu, hv, hw, huvw, hs⟩

end CliffordAnalysis
