/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedTaylor.LaurentSeriesCKTerms

/-!
# The `(x₀, x)` components of `x`-vector multiples

[DSS92, II.0.1.2, (0.10), p. 135; II, Theorem 1.3.1, p. 161], the algebra behind reading the
order `k` of the generalized Laurent series (`IsXSphereOrder`, `M⁺(a, k) ⊕ ω M⁺(a, k)` with the
axis last, `GeneralizedTaylor/SphereDegreeSpace.lean`) in the `(x₀, x)` model
(`IsGeneralizedLaurentOrder`, `M⁺(n, k) ⊕ ξ M⁺(n, k)` with `Cl_{0,n}` values). A value
`V ∈ Cl_{0,n+1}` with the axis last has components `(b, c)` (`ckAxisLastComponents`):
`α⁻¹ V = ψ(b) + ψ(c) e₀`.

* `permCliffordHom_axisLastPerm_symm_ι_snoc` — **`α⁻¹` on the `x`-vector**: `α⁻¹(x, 0) = (0, x)`.
* `ι_cons_zero_eq_ckE0_mul` — **the `x`-vector through `ψ`**: `(0, x) = e₀ ψ(x)`.
* `ckPairEquiv_symm_ι_cons_mul` — `(0, x)(ψ(b) + ψ(c) e₀) = ψ(x ĉ) + ψ(−x b̂) e₀`, `ˆ` the grade
  involution (`e₀ ψ(b) = ψ(b̂) e₀`, `e₀² = −1`).
* `ckAxisLastComponents_ι_snoc_mul` — **the components of `x · V`**: if `V` has components
  `(b, c)`, then `(x, 0) V` has components `(x ĉ, −x b̂)`.

So the outer part `ω Q(ω)` of an order-`k` value with the axis last contributes `ω Ĉ_Q(ω)` and
`−ω B̂_Q(ω)` to the two `(x₀, x)` components, outer spherical monogenics of order `k` in `Cl_{0,n}`
once the components `B_Q`, `C_Q` of `Q` are inner ones.

## Deviations from the source

The source identifies the models implicitly; here the identification is the explicit `α⁻¹` and
`ψ ⊕ ψ e₀`. The polynomial half is `GeneralizedTaylor/LaurentOrderPolynomial.lean`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

local notation "ιₙ" => CliffordAlgebra.ι (euclideanQuadraticForm n)
local notation "ι₁" => CliffordAlgebra.ι (euclideanQuadraticForm (n + 1))

/-- **`α⁻¹` on the `x`-block vector**: `α⁻¹(x, 0) = (0, x)`, the `x`-block first again. -/
theorem permCliffordHom_axisLastPerm_symm_ι_snoc (x : EuclideanPoint n) :
    permCliffordHom (axisLastPerm n).symm (ι₁ (Fin.snoc x 0)) = ι₁ (Fin.cons 0 x) := by
  rw [permCliffordHom, CliffordAlgebra.map_apply_ι, permIsometry_apply]
  congr 1
  funext k
  rw [Equiv.symm_symm]
  refine Fin.cases ?_ (fun j => ?_) k
  · rw [axisLastPerm_zero, Fin.snoc_last, Fin.cons_zero]
  · rw [axisLastPerm_succ, Fin.snoc_castSucc, Fin.cons_succ]

/-- **The `x`-vector through the `e₀` identification**: `(0, x) = e₀ ψ(x)`. -/
theorem ι_cons_zero_eq_ckE0_mul (x : EuclideanPoint n) :
    ι₁ (Fin.cons 0 x) = ckE0 n * ckIdentification n (ιₙ x) := by
  rw [ckIdentification_ι, mul_neg, ← mul_assoc, ckE0_mul_ckE0, neg_one_mul, neg_neg]

/-- **Multiplying by the `x`-vector, in components**: `(0, x)(ψ(b) + ψ(c) e₀) =
ψ(x ĉ) + ψ(−x b̂) e₀`, `ˆ` the grade involution. -/
theorem ckPairEquiv_symm_ι_cons_mul (x : EuclideanPoint n) (b c : EuclideanCliffordAlgebra n) :
    (ckPairEquiv n).symm (ι₁ (Fin.cons 0 x) * ckPairEquiv n (b, c)) =
      (ιₙ x * CliffordAlgebra.involute c, -(ιₙ x * CliffordAlgebra.involute b)) := by
  rw [LinearEquiv.symm_apply_eq, ckPairEquiv_apply, ckPairEquiv_apply, ι_cons_zero_eq_ckE0_mul,
    mul_add]
  have h1 : ckE0 n * ckIdentification n (ιₙ x) * ckIdentification n b =
      ckIdentification n (-(ιₙ x * CliffordAlgebra.involute b)) * ckE0 n := by
    rw [mul_assoc, ← map_mul, ckE0_mul_ckIdentification, map_mul, CliffordAlgebra.involute_ι,
      neg_mul]
  have h2 : ckE0 n * ckIdentification n (ιₙ x) * ckIdentification n c * ckE0 n =
      ckIdentification n (ιₙ x * CliffordAlgebra.involute c) := by
    rw [mul_assoc (ckE0 n), ← map_mul, ckE0_mul_ckIdentification, mul_assoc, ckE0_mul_ckE0,
      mul_neg_one, map_mul, CliffordAlgebra.involute_ι, neg_mul, map_neg, neg_neg]
  rw [h1, ← mul_assoc, h2]
  exact add_comm _ _

/-- **The `(x₀, x)` components of `x · V`** (axis last): if `V` has components `(b, c)`, then
`(x, 0) V` has components `(x ĉ, −x b̂)`. -/
theorem ckAxisLastComponents_ι_snoc_mul (x : EuclideanPoint n)
    (V : EuclideanCliffordAlgebra (n + 1)) :
    ckAxisLastComponents n (ι₁ (Fin.snoc x 0) * V) =
      (ιₙ x * CliffordAlgebra.involute (ckAxisLastComponents n V).2,
        -(ιₙ x * CliffordAlgebra.involute (ckAxisLastComponents n V).1)) := by
  have hV : permCliffordHom (axisLastPerm n).symm V =
      ckPairEquiv n (ckAxisLastComponents n V) := by
    simp [ckAxisLastComponents]
  simp only [ckAxisLastComponents, LinearMap.coe_comp, Function.comp_apply,
    AlgHom.toLinearMap_apply, map_mul, permCliffordHom_axisLastPerm_symm_ι_snoc,
    LinearEquiv.coe_coe]
  rw [show permCliffordHom (axisLastPerm n).symm V = ckPairEquiv n (ckAxisLastComponents n V)
    from hV, ckPairEquiv_symm_ι_cons_mul, LinearEquiv.symm_apply_apply]

end CliffordAnalysis
