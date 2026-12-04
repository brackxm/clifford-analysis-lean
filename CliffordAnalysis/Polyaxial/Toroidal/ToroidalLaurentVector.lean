/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Polyaxial.Block.BlockRadialSumOrders
public import CliffordAnalysis.Polyaxial.Toroidal.ToroidalLaurentSmooth
public import CliffordAnalysis.Polyaxial.Toroidal.ToroidalLaurentFamily

/-!
# The toroidal Laurent equations (2.14) as vector equations in `M⁺_{(k)}`

[DSS92, II.2.4.3, (2.14), p. 242] states the toroidal Laurent equations for building blocks
`A_γ`, `γ ∈ ℤᴺ`, with values in the space of order `(k(γ))`. `Polyaxial/Toroidal/ToroidalLaurentFamily.lean`
states them after every linear functional; this file states them as vector equations in the
finite-dimensional space `M⁺_{(k)}` itself, with its canonical topology, and proves the converse
for finitely many orders: a toroidal radial sum is monogenic off the axes iff its building blocks
satisfy (2.14).

* `radialPartialVec`, `toroidalLaurentVec`, `toroidalLaurentVec_real` — `∂_{r_j}` and the left
  side of (2.14) for building blocks with values in a normed space; for real values they are
  `radialPartial` and `toroidalLaurent`.
* `radialPartialVec_sum_smul`, `toroidalLaurentVec_eq_sum_smul` — for blocks `∑_i a_i v_i` with
  differentiable `a_i`, the left side of (2.14) is `∑_i (2.14)(a_i) v_i`.
* `polySignCoordExt`, `polyMonogenicProj`, `polyMonogenicProj_coe`, `polyMonogenicProj_apply`,
  `equivFun_polyMonogenicProj` — the coordinates of `M⁺_{(k)}` extended linearly to all Clifford
  polynomials, and the linear projection onto `M⁺_{(k)}` it defines (the identity on
  `M⁺_{(k)}`).
* `blockMonogenicNormedAddCommGroup`, `blockMonogenicNormedSpace` — a norm on `M⁺_{(k)}` (local
  instances); `continuous_blockMonogenic_linearMap`: every linear map out of `M⁺_{(k)}` into a
  normed space is continuous, so the topology is the canonical one of a finite-dimensional space;
  `differentiableOn_polySignCoordExt`: the coordinates of a differentiable `M⁺_{(k)}`-valued map
  are differentiable.
* `toroidalRadialSum`, `toroidalRadialSum_eq_sum_polyRadialSum` — the toroidal sum
  `∑_{(k) ∈ K} ∑_σ x^σ H_{γ(σ, (k))}(r²)`, `H_γ` with values in `M⁺_{(k(γ))}`; it is the sum over
  the orders of the radial sums of the coordinates of `H`.
* `smoothDirac_toroidalRadialSum_eq_zero_iff` — **toroidally monogenic iff (2.14), vector form,
  all orders**: for `m_j = 2` and `H_{γ(σ, (k))}` differentiable on an open `V` in `s_j > 0`, the
  toroidal sum is monogenic on `{x : r²(x) ∈ V}` iff, for every `(k) ∈ K`, the blocks
  `A_γ(r) = r^{|γ|} H_γ(r²) ∈ M⁺_{(k)}` satisfy
  `∑_j (∏_{l ≤ j} sgn γ_l)(∂_{r_j} + (γ_j + 1)/r_j) A_{(γ_1, …, −γ_j − 1, …, γ_N)} = 0` in
  `M⁺_{(k)}` at every `γ = γ(τ, (k))` and every `r` with `r_j > 0`, `r² ∈ V`.
* `toroidalLaurentVec_toroidalProfile` — **(2.14) in `M⁺_{(k)}` for a monogenic function**: the
  basis-free building blocks `toroidalProfile` of `f` monogenic near `B(0, R)` satisfy (2.14) as
  a vector equation.

## Deviations from the source

The norm on `M⁺_{(k)}` is transported from `ℝ^D` by the coordinates of the fixed basis; every
norm on a finite-dimensional space gives the same topology (`continuous_blockMonogenic_linearMap`),
so the derivatives `∂_{r_j}` do not depend on that choice. Blocks with values in other orders are
read in `M⁺_{(k)}` through the projection `polyMonogenicProj`, which is the identity on the `2ᴺ`
blocks entering (2.14) at `γ(τ, (k))`. The source does not state a converse; here the building
blocks are `r^{|γ|} H_γ(r²)` with `H_γ` differentiable on an open set `V` of squared radii in the
open orthant, finitely many orders at a time, and monogenicity is `∂ₓ = 0` pointwise on
`{x : r²(x) ∈ V}`. `sgn 0 = 1`, as in `toroidalSign`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Metric

open ClassicalAnalysis

namespace CliffordAnalysis

variable {N : ℕ}

/-! ## (2.14) for building blocks with values in a normed space -/

section Vector

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The partial derivative `∂_{r_j} F(r)` along the `j`-th coordinate line, for `F` with values
in a normed space. -/
def radialPartialVec (j : Fin N) (F : (Fin N → ℝ) → E) (r : Fin N → ℝ) : E :=
  deriv (fun t => F (Function.update r j t)) (r j)

/-- **The left side of the toroidal Laurent equations (2.14)** ([DSS92, II.2.4.3, p. 242]) for
building blocks `A_γ` with values in a normed space:
`∑_j (∏_{l ≤ j} sgn γ_l)(∂_{r_j} + (γ_j + 1)/r_j) A_{(γ_1, …, −γ_j − 1, …, γ_N)}`. -/
def toroidalLaurentVec (A : (Fin N → ℤ) → (Fin N → ℝ) → E) (γ : Fin N → ℤ)
    (r : Fin N → ℝ) : E :=
  ∑ j, (∏ l ∈ Finset.univ.filter (· ≤ j), toroidalSign (γ l)) •
    (radialPartialVec j (A (Function.update γ j (-γ j - 1))) r +
      (((γ j : ℝ) + 1) / r j) • A (Function.update γ j (-γ j - 1)) r)

/-- For real building blocks, `toroidalLaurentVec` is `toroidalLaurent`. -/
theorem toroidalLaurentVec_real (A : (Fin N → ℤ) → (Fin N → ℝ) → ℝ) (γ : Fin N → ℤ)
    (r : Fin N → ℝ) : toroidalLaurentVec A γ r = toroidalLaurent A γ r := by
  simp only [toroidalLaurentVec, toroidalLaurent, radialPartialVec, radialPartial, smul_eq_mul]

/-- `∂_{r_j}` of `∑_i a_i v_i` is `∑_i (∂_{r_j} a_i) v_i` for `a_i` differentiable at `r`. -/
theorem radialPartialVec_sum_smul {ι : Type*} [Fintype ι] (a : ι → (Fin N → ℝ) → ℝ)
    (v : ι → E) (j : Fin N) {r : Fin N → ℝ} (ha : ∀ i, DifferentiableAt ℝ (a i) r) :
    radialPartialVec j (fun r => ∑ i, a i r • v i) r = ∑ i, radialPartial j (a i) r • v i := by
  have h : ∀ i ∈ (Finset.univ : Finset ι), HasDerivAt (fun t => a i (Function.update r j t))
      (radialPartial j (a i) r) (r j) := by
    intro i _
    have hF' : HasFDerivAt (a i) (fderiv ℝ (a i) r) (Function.update r j (r j)) := by
      rw [Function.update_eq_self]; exact (ha i).hasFDerivAt
    exact (hF'.comp_hasDerivAt (r j) (hasDerivAt_update r j (r j))).differentiableAt.hasDerivAt
  exact (HasDerivAt.fun_sum fun i hi => (h i hi).smul_const (v i)).deriv

/-- **(2.14) for `∑_i a_i v_i` is `∑_i (2.14)(a_i) v_i`**: if the blocks entering (2.14) at `γ`
are `A = ∑_i a_i v_i` with `a_i` differentiable at `r`, then the left side of (2.14) at `γ` is
`∑_i v_i` times the left side of (2.14) for `a_i`. -/
theorem toroidalLaurentVec_eq_sum_smul {ι : Type*} [Fintype ι]
    (A : (Fin N → ℤ) → (Fin N → ℝ) → E) (a : ι → (Fin N → ℤ) → (Fin N → ℝ) → ℝ) (v : ι → E)
    (γ : Fin N → ℤ) {r : Fin N → ℝ}
    (hA : ∀ j, A (Function.update γ j (-γ j - 1)) =
      fun r => ∑ i, a i (Function.update γ j (-γ j - 1)) r • v i)
    (ha : ∀ j i, DifferentiableAt ℝ (a i (Function.update γ j (-γ j - 1))) r) :
    toroidalLaurentVec A γ r = ∑ i, toroidalLaurent (a i) γ r • v i := by
  simp only [toroidalLaurentVec, toroidalLaurent, hA, radialPartialVec_sum_smul _ _ _ (ha _),
    Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.smul_sum, ← Finset.sum_add_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_smul, ← add_smul, smul_smul]

end Vector

/-! ## The projection onto `M⁺_{(k)}` and its canonical topology -/

variable {m : Fin N → ℕ}

/-- The coordinates in the basis `P_i` of `M⁺_{(k)}`, extended linearly to all Clifford
polynomials. -/
def polySignCoordExt (m k : Fin N → ℕ) :
    CliffordPolynomial (polyDim m) →ₗ[ℝ] (Fin (polySignDim m k) → ℝ) :=
  (LinearMap.exists_extend (polySignBasis m k).equivFun.toLinearMap).choose

/-- On `M⁺_{(k)}`, `polySignCoordExt` is the coordinate map. -/
theorem polySignCoordExt_coe (k : Fin N → ℕ) (P : blockMonogenicSubmodule (polyBlock m) k) :
    polySignCoordExt m k P = (polySignBasis m k).equivFun P :=
  LinearMap.congr_fun (LinearMap.exists_extend (polySignBasis m k).equivFun.toLinearMap).choose_spec
    P

/-- **The linear projection onto `M⁺_{(k)}`** defined by `polySignCoordExt`. -/
def polyMonogenicProj (m k : Fin N → ℕ) :
    CliffordPolynomial (polyDim m) →ₗ[ℝ] blockMonogenicSubmodule (polyBlock m) k :=
  (polySignBasis m k).equivFun.symm.toLinearMap ∘ₗ polySignCoordExt m k

/-- `polyMonogenicProj` is the identity on `M⁺_{(k)}`. -/
theorem polyMonogenicProj_coe (k : Fin N → ℕ) (P : blockMonogenicSubmodule (polyBlock m) k) :
    polyMonogenicProj m k P = P := by
  simp [polyMonogenicProj, polySignCoordExt_coe]

/-- `polyMonogenicProj P = ∑_i c_i(P) P_i`. -/
theorem polyMonogenicProj_apply (k : Fin N → ℕ) (P : CliffordPolynomial (polyDim m)) :
    polyMonogenicProj m k P = ∑ i, polySignCoordExt m k P i • polySignBasis m k i := by
  simp [polyMonogenicProj, Module.Basis.equivFun_symm_apply]

/-- The coordinates of `polyMonogenicProj P` are `polySignCoordExt P`. -/
theorem equivFun_polyMonogenicProj (k : Fin N → ℕ) (P : CliffordPolynomial (polyDim m)) :
    (polySignBasis m k).equivFun (polyMonogenicProj m k P) = polySignCoordExt m k P := by
  simp only [polyMonogenicProj, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply]

/-- A norm on `M⁺_{(k)}`, transported from `ℝ^D` by the coordinates. -/
abbrev blockMonogenicNormedAddCommGroup (m k : Fin N → ℕ) :
    NormedAddCommGroup (blockMonogenicSubmodule (polyBlock m) k) :=
  NormedAddCommGroup.induced _ _ (polySignBasis m k).equivFun
    (polySignBasis m k).equivFun.injective

attribute [local instance] blockMonogenicNormedAddCommGroup

/-- The norm of `blockMonogenicNormedAddCommGroup` is a vector space norm. -/
abbrev blockMonogenicNormedSpace (m k : Fin N → ℕ) :
    @NormedSpace ℝ (blockMonogenicSubmodule (polyBlock m) k) _
      (blockMonogenicNormedAddCommGroup m k).toSeminormedAddCommGroup :=
  NormedSpace.induced ℝ _ _ (polySignBasis m k).equivFun

attribute [local instance] blockMonogenicNormedSpace

/-- **The topology of `M⁺_{(k)}` is the canonical one**: every linear map out of `M⁺_{(k)}`
into a normed space is continuous. -/
theorem continuous_blockMonogenic_linearMap (k : Fin N → ℕ) {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (L : blockMonogenicSubmodule (polyBlock m) k →ₗ[ℝ] F) : Continuous L :=
  L.continuous_of_finiteDimensional

/-! ## Toroidal radial sums over finitely many orders -/

/-- **The toroidal radial sum** `∑_{(k) ∈ K} ∑_σ x^σ H_{γ(σ, (k))}(r²)`, for building blocks
`H_γ` with values in Clifford polynomials. -/
def toroidalRadialSum (m : Fin N → ℕ) (K : Finset (Fin N → ℕ))
    (H : (Fin N → ℤ) → (Fin N → ℝ) → CliffordPolynomial (polyDim m)) :
    EuclideanPoint (polyDim m) → EuclideanCliffordAlgebra (polyDim m) :=
  fun y => ∑ k ∈ K, ∑ σ, cliffordPolynomialRealize (polyDim m)
    (blockPositionMonomial (polyBlock m) σ (H (toroidalIndex σ k) (polyBlockRadiusSq m y))) y

/-- **The toroidal sum is the sum of the radial sums of the coordinates**: for `H_{γ(σ, (k))}`
with values in `M⁺_{(k)}`, `∑_σ x^σ H_{γ(σ, (k))}(r²) = ∑_σ x^σ ∑_i c_i(H_{γ(σ, (k))}(r²)) P_i`. -/
theorem toroidalRadialSum_eq_sum_polyRadialSum (K : Finset (Fin N → ℕ))
    (H : (Fin N → ℤ) → (Fin N → ℝ) → CliffordPolynomial (polyDim m))
    (hmem : ∀ k ∈ K, ∀ σ s, H (toroidalIndex σ k) s ∈ blockMonogenicSubmodule (polyBlock m) k) :
    toroidalRadialSum m K H = fun y => ∑ k ∈ K, polyRadialSum m k
      (fun σ i s => polySignCoordExt m k (H (toroidalIndex σ k) s) i) y := by
  funext y
  refine Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun σ _ => ?_
  obtain ⟨P, hP⟩ : ∃ P : blockMonogenicSubmodule (polyBlock m) k,
      (P : CliffordPolynomial (polyDim m)) = H (toroidalIndex σ k) (polyBlockRadiusSq m y) :=
    ⟨⟨_, hmem k hk σ _⟩, rfl⟩
  beta_reduce
  rw [← hP, polySignCoordExt_coe, ← (polySignBasis m k).sum_equivFun P,
    ← polyaxialFischerPiece_zero]
  simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul, Finset.sum_apply,
    Pi.smul_apply, polySignPoly, polyaxialFischerPiece_zero,
    Module.Basis.equivFun_self, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp

/-- The coordinates of a function differentiable in `M⁺_{(k)}` (through `polyMonogenicProj`) are
differentiable. -/
theorem differentiableOn_polySignCoordExt (k : Fin N → ℕ)
    {H : (Fin N → ℝ) → CliffordPolynomial (polyDim m)} {V : Set (Fin N → ℝ)}
    (hH : DifferentiableOn ℝ (fun s => polyMonogenicProj m k (H s)) V)
    (i : Fin (polySignDim m k)) :
    DifferentiableOn ℝ (fun s => polySignCoordExt m k (H s) i) V := by
  obtain ⟨L, hL⟩ : ∃ L : blockMonogenicSubmodule (polyBlock m) k →L[ℝ] ℝ,
      ∀ P, L P = (polySignBasis m k).equivFun P i :=
    ⟨LinearMap.toContinuousLinearMap
      ((LinearMap.proj i).comp (polySignBasis m k).equivFun.toLinearMap), fun P => rfl⟩
  refine (L.differentiable.comp_differentiableOn hH).congr fun s _ => ?_
  simp only [Function.comp_apply, hL, equivFun_polyMonogenicProj]

/-- **Toroidally monogenic iff (2.14), as vector equations in `M⁺_{(k)}`, over finitely many
orders** ([DSS92, II.2.4, p. 240; II.2.4.3, (2.14), p. 242]): for blocks of size `m_j = 2`, a
finite set `K` of orders and `H_γ` with `H_{γ(σ, (k))}` valued in `M⁺_{(k)}` and differentiable
(in `M⁺_{(k)}`) on an open `V` in `s_j > 0`, the toroidal sum
`∑_{(k) ∈ K} ∑_σ x^σ H_{γ(σ, (k))}(r²)` is monogenic on `{x : r²(x) ∈ V}` iff for every
`(k) ∈ K` the building blocks `A_γ(r) = r^{|γ|} H_γ(r²)`, read in `M⁺_{(k)}`, satisfy

`∑_j (∏_{l ≤ j} sgn γ_l)(∂_{r_j} + (γ_j + 1)/r_j) A_{(γ_1, …, −γ_j − 1, …, γ_N)} = 0`

at every `γ = γ(τ, (k))` and every `r` with `r_j > 0` and `r² ∈ V`. -/
theorem smoothDirac_toroidalRadialSum_eq_zero_iff (hm2 : ∀ j, m j = 2)
    (K : Finset (Fin N → ℕ)) (H : (Fin N → ℤ) → (Fin N → ℝ) → CliffordPolynomial (polyDim m))
    {V : Set (Fin N → ℝ)} (hpos : ∀ s ∈ V, ∀ j, 0 < s j) (hV : IsOpen V)
    (hmem : ∀ k ∈ K, ∀ σ s, H (toroidalIndex σ k) s ∈ blockMonogenicSubmodule (polyBlock m) k)
    (hH : ∀ k ∈ K, ∀ σ,
      DifferentiableOn ℝ (fun s => polyMonogenicProj m k (H (toroidalIndex σ k) s)) V) :
    Set.EqOn (smoothDirac (toroidalRadialSum m K H)) 0 (polyBlockRadiusSq m ⁻¹' V) ↔
      ∀ k ∈ K, ∀ τ, ∀ ρ : Fin N → ℝ, (∀ l, 0 < ρ l) → (fun l => ρ l ^ 2) ∈ V →
        toroidalLaurentVec (fun γ r => polyMonogenicProj m k
          ((∏ l, r l ^ (γ l).natAbs) • H γ (fun l => r l ^ 2))) (toroidalIndex τ k) ρ = 0 := by
  have hm : ∀ j, 0 < m j := fun j => by rw [hm2 j]; norm_num
  have hG : ∀ k ∈ K, ∀ σ i, DifferentiableOn ℝ
      (fun s => polySignCoordExt m k (H (toroidalIndex σ k) s) i) V :=
    fun k hk σ i => differentiableOn_polySignCoordExt k (hH k hk σ) i
  rw [toroidalRadialSum_eq_sum_polyRadialSum K H hmem]
  refine (smoothDirac_sum_polyRadialSum_eq_zero_iff hm K _ hpos hG hV).trans
    (forall₂_congr fun k hk => ?_)
  obtain ⟨h, hh⟩ : ∃ h : (Fin N → ℤ) → Fin (polySignDim m k) → (Fin N → ℝ) → ℝ,
      h = fun γ i s => polySignCoordExt m k
        (H (toroidalIndex (fun j => decide (γ j < 0)) k) s) i := ⟨_, rfl⟩
  have hsgn : ∀ σ : Fin N → Bool, (fun j => decide (toroidalIndex σ k j < 0)) = σ := fun σ =>
    funext fun j => by simp [toroidalIndex_neg_iff]
  have hfam : (fun σ => h (toroidalIndex σ k)) =
      fun σ i s => polySignCoordExt m k (H (toroidalIndex σ k) s) i := by
    funext σ; rw [hh]; simp only [hsgn]
  have hhd : ∀ γ i, DifferentiableOn ℝ (h γ i) V := fun γ i => by rw [hh]; exact hG k hk _ i
  refine (smoothDirac_polyRadialSum_eq_zero_iff hm k _ hpos (hG k hk) hV).symm.trans ?_
  rw [← hfam, smoothDirac_polyRadialSum_eq_zero_iff_toroidalLaurent hm2 k h hpos hhd hV]
  refine forall_congr' fun τ => ?_
  have hvec : ∀ ρ : Fin N → ℝ, (fun l => ρ l ^ 2) ∈ V →
      toroidalLaurentVec (fun γ r => polyMonogenicProj m k
          ((∏ l, r l ^ (γ l).natAbs) • H γ (fun l => r l ^ 2))) (toroidalIndex τ k) ρ =
        ∑ i, toroidalLaurent (fun γ r => (∏ l, r l ^ (γ l).natAbs) * h γ i (fun l => r l ^ 2))
          (toroidalIndex τ k) ρ • polySignBasis m k i := by
    intro ρ hs
    refine toroidalLaurentVec_eq_sum_smul _ _ _ _ (fun j => ?_) (fun j i => ?_)
    · rw [← toroidalIndex_blockFlip]
      funext r
      rw [map_smul, polyMonogenicProj_apply, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_smul, hh]
      simp only [hsgn]
    · rw [← toroidalIndex_blockFlip]
      have hd : DifferentiableAt ℝ (h (toroidalIndex (blockFlip j τ) k) i) (fun l => ρ l ^ 2) :=
        (hhd _ i _ hs).differentiableAt (hV.mem_nhds hs)
      have hsq : DifferentiableAt ℝ (fun r : Fin N → ℝ => fun l => r l ^ 2) ρ := by fun_prop
      have hp : DifferentiableAt ℝ
          (fun r : Fin N → ℝ => ∏ l, r l ^ (toroidalIndex (blockFlip j τ) k l).natAbs) ρ := by
        fun_prop
      exact hp.mul (hd.comp ρ hsq)
  constructor
  · intro h1 ρ hρ hs
    rw [hvec ρ hs]
    exact Finset.sum_eq_zero fun i _ => by rw [h1 i ρ hρ hs, zero_smul]
  · intro h1 i ρ hρ hs
    have h2 := h1 ρ hρ hs
    rw [hvec ρ hs] at h2
    exact Fintype.linearIndependent_iff.1 (polySignBasis m k).linearIndependent _ h2 i

/-! ## (2.14) in `M⁺_{(k)}` for a monogenic function -/

section Monogenic

variable (hm : ∀ j, 0 < m j) (hn : 2 ≤ polyDim m)
  {f : EuclideanPoint (polyDim m) → EuclideanCliffordAlgebra (polyDim m)}
  {Ω : Set (EuclideanPoint (polyDim m))} (hΩ : IsOpen Ω) (hf : CliffordContDiffOn 2 f Ω)
  (hD : Set.EqOn (smoothDirac f) 0 Ω) {R : ℝ}
  (hB : ball (0 : EuclideanSpace ℝ (Fin (polyDim m))) R ⊆ euclideanSpaceEquiv (polyDim m) ⁻¹' Ω)
include hm hn hΩ hf hD hB

/-- **The toroidal Laurent equations (2.14) in `M⁺_{(k)}` for a monogenic function**
([DSS92, II.2.4.3, (2.14), p. 242]): for blocks of size `m_j = 2` and `f` monogenic near
`B(0, R)`, the building blocks `A_γ = toroidalProfile`, all lying in `M⁺_{(k)}` at the
`γ` entering (2.14) at `γ(τ, (k))`, satisfy at radii `ρ_j > 0`, `√(∑_j ρ_j²) < R`, the vector
equation in `M⁺_{(k)}`

`∑_j (∏_{l ≤ j} sgn γ_l)(∂_{r_j} + (γ_j + 1)/r_j) A_{(γ_1, …, −γ_j − 1, …, γ_N)} = 0`. -/
theorem toroidalLaurentVec_toroidalProfile (hm2 : ∀ j, m j = 2) (k : Fin N → ℕ)
    (τ : Fin N → Bool) {ρ : Fin N → ℝ} (hρ0 : ∀ l, 0 < ρ l)
    (hρ : Real.sqrt (∑ l, ρ l ^ 2) < R) :
    toroidalLaurentVec (fun γ r => polyMonogenicProj m k (toroidalProfile m f γ r))
      (toroidalIndex τ k) ρ = 0 := by
  rw [toroidalLaurentVec_eq_sum_smul (a := fun i γ r =>
      polySignProfile m f (fun j => decide (γ j < 0)) k r i)
    (v := fun i => polySignBasis m k i)]
  · exact Finset.sum_eq_zero fun i _ => by
      rw [toroidalLaurent_polySignProfile hm hn hΩ hf hD hB hm2 τ k i hρ0 hρ, zero_smul]
  · intro j
    funext r
    rw [polyMonogenicProj_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h := congrFun (toroidalProfile_apply_eq_sum f
      ((LinearMap.proj i).comp (polySignCoordExt m k))
      (Function.update (toroidalIndex τ k) j (-toroidalIndex τ k j - 1))
      (by rw [toroidalOrder_update, toroidalOrder_toroidalIndex])) r
    simp only [LinearMap.comp_apply, LinearMap.proj_apply] at h
    rw [h]
    simp [polySignCoordExt_coe]
  · intro j i
    exact differentiableAt_polySignProfile hm hn hΩ hf hD hB _ k i hρ

end Monogenic

end CliffordAnalysis
