/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Polyaxial.Toroidal.ToroidalLaurentRadial

/-!
# The toroidal building blocks of all orders as one family

[DSS92, II.2.4.3, p. 242] renames the building blocks `A^σ_{(k)}` of a toroidally monogenic
function, over all orders `(k)` and signs `σ`, as a single family `A_γ`, `γ ∈ ℤᴺ`,
`γ_j = (−1)^{σ_j} k_j − σ_j`, and states the Laurent equations (2.14) for that family.
`toroidalLaurent_polySignProfile` (`Polyaxial/Toroidal/ToroidalLaurentRadial.lean`) states (2.14) for the
coordinates `A_{σ,i}` of `A^σ_{(k)}` in a basis `P_i` of `M⁺_{(k)}` at one fixed order. This file
removes the basis from the family: `A_γ(ρ)` is the element of `M⁺_{(k(γ))}` itself, a
`CliffordPolynomial` lying in the submodule, so the family is indexed by `γ` alone.

* `toroidalOrder`, `toroidalIndex_toroidalOrder`, `toroidalOrder_toroidalIndex`,
  `toroidalOrder_update` — the order `(k)` of `γ` (the inverse of the reindexing
  `toroidalIndexEquiv`), and the flip `γ_j ↦ −γ_j − 1` keeps it.
* `toroidalProfile`, `toroidalProfile_mem` — `A_γ(ρ) ∈ M⁺_{(k(γ))}`, for every `γ ∈ ℤᴺ`.
* `polySignComponent_eq_toroidalProfile`, `toroidalProfile_eq_of_component` — **(2.6) without a
  basis**: at radii `ρ` in the ball, `A_γ(ρ)` is the unique `P ∈ M⁺_{(k)}` with
  `x^σ A^σ_{(k)}(ρω) = ω^σ P(ω)` on `S`, `(σ, (k)) = γ⁻¹`; so the family does not depend on the
  basis used to build it.
* `toroidalLaurent_toroidalProfile` — **(2.14) for the family** ([DSS92, II.2.4.3, (2.14),
  p. 242]): for `m_j = 2`, every linear functional `ℓ` on Clifford polynomials and every
  `γ ∈ ℤᴺ`, at radii `ρ_j > 0` in the ball,
  `∑_j (∏_{l ≤ j} sgn γ_l)(∂_{r_j} + (γ_j + 1)/r_j) ℓ(A_{(γ_1, …, −γ_j − 1, …, γ_N)}) = 0`.

## Deviations from the source

The source's `A_γ` is a function of the radii with values in the space `M_{(k)}`; here its value
is the polynomial `P ∈ M⁺_{(k)}` with `x^σ A^σ_{(k)}(ρω) = ω^σ P(ω)` (the source's element of
`M_{(k)}` is the restriction of `P` to the torus). `CliffordPolynomial` carries no topology, so
(2.14) is stated weakly, after every linear functional `ℓ`: the `2ᴺ` blocks entering (2.14) at
`γ` all lie in the one finite-dimensional space `M⁺_{(k(γ))}` (`toroidalOrder_update`), where
this is the vector equation. The domain is a ball about the origin, at radii `r_j > 0`;
`sgn 0 = 1`, as in `toroidalSign`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Metric

open ClassicalAnalysis

namespace CliffordAnalysis

variable {N : ℕ}

/-! ## The order of a toroidal index -/

/-- **The order `(k)` of a toroidal index** `γ ∈ ℤᴺ` ([DSS92, II.2.4.3, p. 242]):
`k_j = γ_j` for `γ_j ≥ 0` and `k_j = −γ_j − 1` for `γ_j < 0`. -/
def toroidalOrder (γ : Fin N → ℤ) : Fin N → ℕ :=
  ((toroidalIndexEquiv N).symm γ).2

/-- The sign of `γ` read off `γ` itself: `σ_j = [γ_j < 0]`. -/
theorem toroidalIndexEquiv_symm_fst (γ : Fin N → ℤ) :
    ((toroidalIndexEquiv N).symm γ).1 = fun j => decide (γ j < 0) := by
  obtain ⟨⟨s, k⟩, rfl⟩ := (toroidalIndexEquiv N).surjective γ
  rw [Equiv.symm_apply_apply]
  funext j
  simp [toroidalIndex_neg_iff]

/-- `γ = γ(σ, (k))` for `σ_j = [γ_j < 0]` and `(k)` the order of `γ`. -/
theorem toroidalIndex_toroidalOrder (γ : Fin N → ℤ) :
    toroidalIndex (fun j => decide (γ j < 0)) (toroidalOrder γ) = γ := by
  rw [← toroidalIndexEquiv_symm_fst, toroidalOrder]
  exact (toroidalIndexEquiv N).apply_symm_apply γ

/-- The order of `γ(σ, (k))` is `(k)`. -/
@[simp]
theorem toroidalOrder_toroidalIndex (s : Fin N → Bool) (k : Fin N → ℕ) :
    toroidalOrder (toroidalIndex s k) = k := by
  rw [toroidalOrder, ← toroidalIndexEquiv_apply (s, k), Equiv.symm_apply_apply]

/-- **The flip `γ_j ↦ −γ_j − 1` keeps the order** ([DSS92, II.2.4.3, p. 242]): the blocks
entering (2.14) at `γ` are all of order `(k(γ))`. -/
theorem toroidalOrder_update (γ : Fin N → ℤ) (j : Fin N) :
    toroidalOrder (Function.update γ j (-γ j - 1)) = toroidalOrder γ := by
  obtain ⟨⟨s, k⟩, rfl⟩ := (toroidalIndexEquiv N).surjective γ
  simp only [toroidalIndexEquiv_apply]
  rw [← toroidalIndex_blockFlip, toroidalOrder_toroidalIndex, toroidalOrder_toroidalIndex]

/-! ## The family `A_γ` -/

variable {m : Fin N → ℕ}

/-- **The toroidal building block `A_γ(ρ)`** ([DSS92, II.2.4.3, p. 242]), as an element of
`M⁺_{(k)}`, `(k)` the order of `γ` and `σ_j = [γ_j < 0]`: the polynomial
`∑_i A_{σ,i}(ρ) P_i` with `x^σ A^σ_{(k)}(ρω) = ω^σ A_γ(ρ)(ω)` on `S`. -/
def toroidalProfile (m : Fin N → ℕ)
    (f : EuclideanPoint (polyDim m) → EuclideanCliffordAlgebra (polyDim m)) (γ : Fin N → ℤ)
    (ρ : Fin N → ℝ) : CliffordPolynomial (polyDim m) :=
  ((polySignBasis m (toroidalOrder γ)).equivFun.symm
    (polySignProfile m f (fun j => decide (γ j < 0)) (toroidalOrder γ) ρ) :
      blockMonogenicSubmodule (polyBlock m) (toroidalOrder γ))

/-- `A_γ(ρ) ∈ M⁺_{(k(γ))}`. -/
theorem toroidalProfile_mem
    (f : EuclideanPoint (polyDim m) → EuclideanCliffordAlgebra (polyDim m)) (γ : Fin N → ℤ)
    (ρ : Fin N → ℝ) :
    toroidalProfile m f γ ρ ∈ blockMonogenicSubmodule (polyBlock m) (toroidalOrder γ) :=
  Submodule.coe_mem _

/-- `ℓ(A_γ)` is `∑_i A_{σ,i} ℓ(P_i)` in the basis of `M⁺_{(k)}`, `(k)` the order of `γ`. -/
theorem toroidalProfile_apply_eq_sum
    (f : EuclideanPoint (polyDim m) → EuclideanCliffordAlgebra (polyDim m))
    (ℓ : CliffordPolynomial (polyDim m) →ₗ[ℝ] ℝ) (γ : Fin N → ℤ) {k : Fin N → ℕ}
    (hk : toroidalOrder γ = k) :
    (fun ρ => ℓ (toroidalProfile m f γ ρ)) = fun ρ => ∑ i,
      polySignProfile m f (fun j => decide (γ j < 0)) k ρ i *
        ℓ (polySignBasis m k i : CliffordPolynomial (polyDim m)) := by
  subst hk
  funext ρ
  simp [toroidalProfile, Module.Basis.equivFun_symm_apply, map_sum, map_smul]

/-- `∂_{r_j}` of a finite linear combination of functions differentiable at `r`. -/
theorem radialPartial_sum_mul_const {ι : Type*} (s : Finset ι) (F : ι → (Fin N → ℝ) → ℝ)
    (c : ι → ℝ) (j : Fin N) {r : Fin N → ℝ} (hF : ∀ i ∈ s, DifferentiableAt ℝ (F i) r) :
    radialPartial j (fun r => ∑ i ∈ s, F i r * c i) r = ∑ i ∈ s, radialPartial j (F i) r * c i := by
  have h : ∀ i ∈ s, HasDerivAt (fun t => F i (Function.update r j t))
      (radialPartial j (F i) r) (r j) := by
    intro i hi
    have hF' : HasFDerivAt (F i) (fderiv ℝ (F i) r) (Function.update r j (r j)) := by
      rw [Function.update_eq_self]; exact (hF i hi).hasFDerivAt
    exact (hF'.comp_hasDerivAt (r j) (hasDerivAt_update r j (r j))).differentiableAt.hasDerivAt
  exact (HasDerivAt.fun_sum fun i hi => (h i hi).mul_const (c i)).deriv

variable (hm : ∀ j, 0 < m j) (hn : 2 ≤ polyDim m)
  {f : EuclideanPoint (polyDim m) → EuclideanCliffordAlgebra (polyDim m)}
  {Ω : Set (EuclideanPoint (polyDim m))} (hΩ : IsOpen Ω) (hf : CliffordContDiffOn 2 f Ω)
  (hD : Set.EqOn (smoothDirac f) 0 Ω) {R : ℝ}
  (hB : ball (0 : EuclideanSpace ℝ (Fin (polyDim m))) R ⊆ euclideanSpaceEquiv (polyDim m) ⁻¹' Ω)
include hm hn hΩ hf hD hB

/-- **(2.6) without a basis** ([DSS92, II.2.3.4, (2.6), p. 238]): at radii `ρ`,
`√(∑_j ρ_j²) < R`, `x^σ A^σ_{(k)}(ρω) = ω^σ A_γ(ρ)(ω)` on `S`, `(σ, (k)) = γ⁻¹`. -/
theorem polySignComponent_eq_toroidalProfile (γ : Fin N → ℤ) {ρ : Fin N → ℝ}
    (hρ : Real.sqrt (∑ l, ρ l ^ 2) < R) (q : PolySphere m) :
    polySignComponent m f (fun j => decide (γ j < 0)) (toroidalOrder γ)
        (polySphereRadialPoint m ρ q) =
      cliffordPolynomialRealize (polyDim m) (blockPositionMonomial (polyBlock m)
        (fun j => decide (γ j < 0)) (toroidalProfile m f γ ρ)) (polySpherePoint m q) := by
  rw [polySignComponent_polySphereRadialPoint_eq_frame hm hn hΩ hf hD hB _ _ hρ,
    polySignFrame_apply, toroidalProfile]

/-- **`A_γ(ρ)` does not depend on the basis** ([DSS92, II.2.3.4, (2.6), p. 238]): at radii `ρ`,
`√(∑_j ρ_j²) < R`, if `P ∈ M⁺_{(k(γ))}` has `x^σ A^σ_{(k)}(ρω) = ω^σ P(ω)` on `S`, then
`A_γ(ρ) = P`. -/
theorem toroidalProfile_eq_of_component (γ : Fin N → ℤ) {ρ : Fin N → ℝ}
    (hρ : Real.sqrt (∑ l, ρ l ^ 2) < R) {P : CliffordPolynomial (polyDim m)}
    (hP : P ∈ blockMonogenicSubmodule (polyBlock m) (toroidalOrder γ))
    (h : ∀ q, polySignComponent m f (fun j => decide (γ j < 0)) (toroidalOrder γ)
        (polySphereRadialPoint m ρ q) =
      cliffordPolynomialRealize (polyDim m) (blockPositionMonomial (polyBlock m)
        (fun j => decide (γ j < 0)) P) (polySpherePoint m q)) :
    toroidalProfile m f γ ρ = P := by
  have hc := polySignProfile_eq_of_frame hm hn hΩ hf hD hB (fun j => decide (γ j < 0))
    (toroidalOrder γ) hρ (c := (polySignBasis m (toroidalOrder γ)).equivFun ⟨P, hP⟩)
    fun q => by rw [h q, polySignFrame_apply, LinearEquiv.symm_apply_apply]
  rw [toroidalProfile, hc, LinearEquiv.symm_apply_apply]

/-- **The toroidal Laurent equations (2.14) for the family of all orders** ([DSS92, II.2.4.3,
(2.14), p. 242]): for blocks of size `m_j = 2` and `f` monogenic near `B(0, R)`, the building
blocks `A_γ`, `γ ∈ ℤᴺ`, with values in `M⁺_{(k(γ))}` (`toroidalProfile`), satisfy, after every
linear functional `ℓ`, at every `γ ∈ ℤᴺ` and radii `ρ_j > 0`, `√(∑_j ρ_j²) < R`:

`∑_j (∏_{l ≤ j} sgn γ_l)(∂_{r_j} + (γ_j + 1)/r_j) ℓ(A_{(γ_1, …, −γ_j − 1, …, γ_N)}) = 0`. -/
theorem toroidalLaurent_toroidalProfile (hm2 : ∀ j, m j = 2)
    (ℓ : CliffordPolynomial (polyDim m) →ₗ[ℝ] ℝ) (γ : Fin N → ℤ) {ρ : Fin N → ℝ}
    (hρ0 : ∀ l, 0 < ρ l) (hρ : Real.sqrt (∑ l, ρ l ^ 2) < R) :
    toroidalLaurent (fun γ ρ => ℓ (toroidalProfile m f γ ρ)) γ ρ = 0 := by
  obtain ⟨⟨s, k⟩, rfl⟩ := (toroidalIndexEquiv N).surjective γ
  simp only [toroidalIndexEquiv_apply]
  obtain ⟨B, hB'⟩ : ∃ B : Fin (polySignDim m k) → (Fin N → ℤ) → (Fin N → ℝ) → ℝ,
      B = fun i γ ρ => polySignProfile m f (fun j => decide (γ j < 0)) k ρ i := ⟨_, rfl⟩
  have hfl : ∀ j, (fun ρ => ℓ (toroidalProfile m f (Function.update (toroidalIndex s k) j
      (-toroidalIndex s k j - 1)) ρ)) = fun ρ => ∑ i,
        B i (Function.update (toroidalIndex s k) j (-toroidalIndex s k j - 1)) ρ *
          ℓ (polySignBasis m k i : CliffordPolynomial (polyDim m)) := fun j => by
    rw [hB', toroidalProfile_apply_eq_sum f ℓ _
      (by rw [toroidalOrder_update, toroidalOrder_toroidalIndex])]
  have hdiff : ∀ i γ', DifferentiableAt ℝ (B i γ') ρ := fun i γ' => by
    rw [hB']; exact differentiableAt_polySignProfile hm hn hΩ hf hD hB _ k i hρ
  have key : toroidalLaurent (fun γ ρ => ℓ (toroidalProfile m f γ ρ)) (toroidalIndex s k) ρ =
      ∑ i, ℓ (polySignBasis m k i : CliffordPolynomial (polyDim m)) *
        toroidalLaurent (B i) (toroidalIndex s k) ρ := by
    have hpt : ∀ j, ℓ (toroidalProfile m f (Function.update (toroidalIndex s k) j
        (-toroidalIndex s k j - 1)) ρ) = ∑ i,
          B i (Function.update (toroidalIndex s k) j (-toroidalIndex s k j - 1)) ρ *
            ℓ (polySignBasis m k i : CliffordPolynomial (polyDim m)) := fun j =>
      congrFun (hfl j) ρ
    simp only [toroidalLaurent, hfl, hpt]
    simp only [radialPartial_sum_mul_const _ _ _ _ fun i _ => hdiff i _, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [key]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [hB', toroidalLaurent_polySignProfile hm hn hΩ hf hD hB hm2 s k i hρ0 hρ, mul_zero]

end CliffordAnalysis
