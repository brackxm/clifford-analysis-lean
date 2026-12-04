/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Spherical.Polyaxial.PolyaxialCompleteness

/-!
# The projections `Π_{(k)}` on polynomials and their commutation relations

[DSS92, II.2.3, pp. 235–238] lets the projections `Π_{(k)}` of `L₂(S; V)` onto the separately
spherical monogenics `M_{(k)}` act on functions in a `Spin(m₁) × ⋯ × Spin(m_n)`-invariant domain
`Ω ⊂ ℝᵐ` through the sphere variables for fixed radii: `Π_{(k)} f(r₁ω₁, …, r_nω_n)` is
`Π_{(k)}` applied to `ω ↦ f(r₁ω₁, …, r_nω_n)` (2.3.1, p. 235; (2.4)–(2.5), p. 236). The Lemma of
2.3.1 (p. 235) gives `f = ∑_{(k)} Π_{(k)} f` in `L₂(Ω; V)`; the Lemma of 2.3.2 (pp. 236–237)
shows that `Π_{(k)}` commutes with `∂_{r_j}`, with the multiplication `R_j` by `r_j`, with
`Γ_{ω_j}` and with the multiplication `Ω_j` by `ω_j`; and the Theorem of 2.3.3 (pp. 237–238)
concludes from `∂ₓ = ∑_j ω_j(∂_{r_j} + Γ_{ω_j}/r_j)` that for `f` monogenic in `Ω` every
`Π_{(k)} f` is monogenic and `f = ∑_{(k)} Π_{(k)} f` locally uniformly. This file proves these
statements for Clifford polynomials on `ℝⁿ`, where `Π_{(k)}` is algebraic and the sums are finite,
and ties `Π_{(k)}` to the `L₂` projection on `S^{a−1} × S^{b−1}` of
`Spherical/Polyaxial/PolyaxialCompleteness.lean` at every pair of radii.

## Main results

* `polyaxialProjection` — **`Π_{(k)}` on polynomials**: by the block Fischer decomposition
  `polyaxialFischer_isInternal`, every polynomial is uniquely `∑ r^{2i} x^σ P_{i,σ,(k)}` with
  `P_{i,σ,(k)} ∈ M⁺_{(k)}`, and `Π_{(k)}` keeps the pieces of degree `(k)`
  (`polyaxialProjection_piece`); its range is `polyaxialDegreeSpace M k`, the polynomials
  `∑_{i,σ} r^{2i} x^σ P_{i,σ}` with `P_{i,σ} ∈ M⁺_{(k)}` (`polyaxialProjection_mem`,
  `polyaxialProjection_of_mem_degreeSpace`); `Π_{(k)}² = Π_{(k)}`, `Π_{(k)} Π_{(l)} = 0` for
  `(k) ≠ (l)`.
* `polyaxialProjection_finsum` — **`f = ∑_{(k)} Π_{(k)} f`**, a finite sum (the Lemma of 2.3.1,
  p. 235, for polynomials).
* **The commutation relations** (the Lemma of 2.3.2, pp. 236–237, for polynomials):
  `polyaxialProjection_blockEuler` (`r_j ∂_{r_j}`), `polyaxialProjection_blockRadial`
  (multiplication by `G(r_1², …, r_N²)`, in particular `R_j²`),
  `polyaxialProjection_blockAngular` (`Γ_{ω_j}`; with it the Casimir operator `C(L_j)`,
  `polyaxialProjection_blockSpinCasimir`), `polyaxialProjection_blockPosition`
  (`x_j = R_j Ω_j`), all from `polyaxialProjection_comm_of_mapsTo`; and
  `polyaxialProjection_blockDirac` (`∂_{x_j}`), `polyaxialProjection_polynomialDirac` (`∂ₓ`).
* `polynomialMonogenic_polyaxialProjection` — **every `Π_{(k)} f` of a monogenic `f` is
  monogenic** (the Theorem of 2.3.3, p. 237, for polynomials), and
  `polynomialMonogenic_iff_forall_polyaxialProjection` — `f` is monogenic iff every
  `Π_{(k)} f` is.
* `starProjection_biSphereRadialRestrictL2` — **`Π_{(k)}` acts on the sphere variables for
  fixed radii** ((2.4)–(2.5), p. 236), for two blocks `ℝ^{a+b} = ℝ^a × ℝ^b`: for `ρ₁, ρ₂ ∈ ℝ`,
  the class in `L₂(S; V)` of `ω ↦ (Π_{(k)} f)(ρ₁ω₁, ρ₂ω₂)` is the orthogonal projection onto
  `M_{(k)}` of that of `ω ↦ f(ρ₁ω₁, ρ₂ω₂)`; `hasSum_biSphereRadialRestrictL2_polyaxialProjection`
  — the sum `∑_{(k)} Π_{(k)} f` restricted to every product of spheres is the expansion of
  Theorem 2.2.1.

## Conventions and deviations

`V` is `Cl_{0,n}` itself, real, and the blocks `M_1, …, M_N` are as in
`Polynomial/PolyaxialFischer.lean` (disjoint, nonempty); the commutation with `∂ₓ` and the
monogenicity statements assume that they cover the coordinates. The source works with
`f ∈ L₂(Ω; V) ∩ E(Ω; V)` on an invariant open `Ω` avoiding the coordinate subspaces and defines
`Π_{(k)} f` through the kernels `C⁺_{m_j,k_j}` ((2.5), p. 236); here `f` is a polynomial and
`Π_{(k)}` is read off its block Fischer decomposition, which is how the source's projection acts on
the restriction of `f` to each product of spheres (`starProjection_biSphereRadialRestrictL2`, for
two blocks). `∂_{r_j}`, `R_j` and `Ω_j` do not act on polynomials; they enter through the
polynomial operators `r_j ∂_{r_j} = E_j`, `R_j² = r_j²` and `R_j Ω_j = x_j`, and the source's
proof of 2.3.3 through `∂_{x_j}` itself. The `L₂(Ω; V)` decomposition of 2.3.1 is vacuous for
polynomials, whose expansion is finite, and is not formalized for general `f`; the locally uniform
convergence of 2.3.3 is `Polyaxial/PolyaxialExpansion.lean`, for two blocks on a ball about `0`.

## What is not here

`Π_{(k)}` on `L₂(Ω; V)` and on smooth or monogenic functions in an invariant domain `Ω` other
than a ball about `0` (`Polyaxial/PolyaxialExpansion.lean`, two blocks); the measurability argument of
2.3.1 (p. 235); more than two blocks in the `L₂` statement.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators
open MeasureTheory

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n N : ℕ}

/-! ### The fine and coarse spaces of the block Fischer decomposition -/

/-- The index `(i, σ, (k)) ∈ ℕᴺ × {0, 1}ᴺ × ℕᴺ` of a piece `r^{2i} x^σ M⁺_{(k)}`. -/
abbrev PolyaxialIndex (N : ℕ) := (Fin N →₀ ℕ) × (Fin N → Bool) × (Fin N → ℕ)

/-- The space `r^{2i} x^σ M⁺_{(k)}` of pieces of index `t = (i, σ, (k))` of the block Fischer
decomposition ([DSS92, II.2.2, p. 231]). -/
def polyaxialFischerSpace (M : Fin N → Finset (Fin n)) (t : PolyaxialIndex N) :
    Submodule ℝ (CliffordPolynomial n) :=
  (blockMonogenicSubmodule M t.2.2).map (polyaxialFischerPiece M t.1 t.2.1)

/-- **The polynomials of spherical degree `(k)`**: the sums `∑_{i,σ} r^{2i} x^σ P_{i,σ}` with
`P_{i,σ} ∈ M⁺_{(k)}`, whose restrictions to every product of spheres lie in
`M_{(k)} = ∑_σ ⊕ M^σ_{(k)}` ([DSS92, II.2.2, p. 231]). -/
def polyaxialDegreeSpace (M : Fin N → Finset (Fin n)) (k : Fin N → ℕ) :
    Submodule ℝ (CliffordPolynomial n) :=
  ⨆ p : (Fin N →₀ ℕ) × (Fin N → Bool),
    (blockMonogenicSubmodule M k).map (polyaxialFischerPiece M p.1 p.2)

/-- A piece `r^{2i} x^σ P`, `P ∈ M⁺_{(k)}`, has spherical degree `(k)`. -/
theorem polyaxialFischerPiece_mem_degreeSpace {M : Fin N → Finset (Fin n)} {k : Fin N → ℕ}
    (i : Fin N →₀ ℕ) (s : Fin N → Bool) {P : CliffordPolynomial n}
    (hP : P ∈ blockMonogenicSubmodule M k) :
    polyaxialFischerPiece M i s P ∈ polyaxialDegreeSpace M k :=
  Submodule.mem_iSup_of_mem (i, s) ⟨P, hP, rfl⟩

/-- **Radial multiples have the degree of `P`**: `G(r_1², …, r_N²) x^σ P ∈` the space of degree
`(k)` for every real polynomial `G` and `P ∈ M⁺_{(k)}`. -/
theorem blockRadial_mul_mem_degreeSpace {M : Fin N → Finset (Fin n)} {k : Fin N → ℕ}
    (G : MvPolynomial (Fin N) ℝ) (s : Fin N → Bool) {P : CliffordPolynomial n}
    (hP : P ∈ blockMonogenicSubmodule M k) :
    polynomialScalarMul (blockRadial M G) (blockPositionMonomial M s P) ∈
      polyaxialDegreeSpace M k := by
  induction G using MvPolynomial.induction_on' with
  | monomial u c =>
      rw [show MvPolynomial.monomial u c = c • MvPolynomial.monomial u (1 : ℝ) by
        rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]]
      simp only [blockRadial, map_smul]
      rw [polynomialScalarMul_smul]
      exact Submodule.smul_mem _ _ (polyaxialFischerPiece_mem_degreeSpace u s hP)
  | add G G' hG hG' =>
      simp only [blockRadial, map_add] at hG hG' ⊢
      rw [polynomialScalarMul_add]
      exact Submodule.add_mem _ hG hG'

/-- **Induction over the block Fischer decomposition**: a property that holds for `0` and for
every piece `r^{2i} x^σ P`, `P ∈ M⁺_{(k)}`, and is stable under sums, holds for every
polynomial. -/
theorem polyaxialFischer_induction {M : Fin N → Finset (Fin n)}
    (hdisj : ∀ j j', j ≠ j' → Disjoint (M j) (M j')) (hne : ∀ j, (M j).Nonempty)
    {motive : CliffordPolynomial n → Prop}
    (piece : ∀ (i : Fin N →₀ ℕ) (s : Fin N → Bool) (k : Fin N → ℕ) (P : CliffordPolynomial n),
      P ∈ blockMonogenicSubmodule M k → motive (polyaxialFischerPiece M i s P))
    (zero : motive 0) (add : ∀ f g, motive f → motive g → motive (f + g))
    (f : CliffordPolynomial n) : motive f := by
  have h : DirectSum.IsInternal (polyaxialFischerSpace M) := polyaxialFischer_isInternal M hdisj hne
  refine Submodule.iSup_induction (polyaxialFischerSpace M) (motive := motive) (x := f)
    (by rw [h.submodule_iSup_eq_top]; trivial) (fun t x hx => ?_) zero add
  obtain ⟨P, hP, rfl⟩ := hx
  exact piece t.1 t.2.1 t.2.2 P hP

/-! ### The projection `Π_{(k)}` -/

open Classical in
/-- **`Π_{(k)}` on polynomials** ([DSS92, II.2.3.2, (2.4), p. 236]): the projection of the
block Fischer decomposition `f = ∑ r^{2i} x^σ P_{i,σ,(l)}` onto the pieces with `(l) = (k)`. It is
defined for any family of blocks, as `0` when the decomposition is not direct; for disjoint
nonempty blocks it is the projection (`polyaxialProjection_piece`). -/
def polyaxialProjection (M : Fin N → Finset (Fin n)) (k : Fin N → ℕ) :
    CliffordPolynomial n →ₗ[ℝ] CliffordPolynomial n :=
  if h : DirectSum.IsInternal (polyaxialFischerSpace M) then
    DirectSum.toModule ℝ (PolyaxialIndex N) (CliffordPolynomial n)
        (fun t => if t.2.2 = k then (polyaxialFischerSpace M t).subtype else 0) ∘ₗ
      (LinearEquiv.ofBijective (DirectSum.coeLinearMap (polyaxialFischerSpace M))
        h).symm.toLinearMap
  else 0

/-- **`Π_{(k)}` on a piece**: `Π_{(k)}(r^{2i} x^σ P) = r^{2i} x^σ P` for `P ∈ M⁺_{(k)}` and
`0` for `P ∈ M⁺_{(l)}`, `(l) ≠ (k)`. -/
theorem polyaxialProjection_piece {M : Fin N → Finset (Fin n)}
    (hdisj : ∀ j j', j ≠ j' → Disjoint (M j) (M j')) (hne : ∀ j, (M j).Nonempty)
    (k l : Fin N → ℕ) (i : Fin N →₀ ℕ) (s : Fin N → Bool) {P : CliffordPolynomial n}
    (hP : P ∈ blockMonogenicSubmodule M l) :
    polyaxialProjection M k (polyaxialFischerPiece M i s P) =
      if l = k then polyaxialFischerPiece M i s P else 0 := by
  have h : DirectSum.IsInternal (polyaxialFischerSpace M) := polyaxialFischer_isInternal M hdisj hne
  have hx : polyaxialFischerPiece M i s P ∈ polyaxialFischerSpace M (i, s, l) := ⟨P, hP, rfl⟩
  have he : (LinearEquiv.ofBijective (DirectSum.coeLinearMap (polyaxialFischerSpace M)) h).symm
      (polyaxialFischerPiece M i s P) =
        DirectSum.lof ℝ (PolyaxialIndex N) (fun t => polyaxialFischerSpace M t) (i, s, l)
          ⟨_, hx⟩ := by
    rw [LinearEquiv.symm_apply_eq]
    exact (DirectSum.coeLinearMap_lof (R := ℝ) (polyaxialFischerSpace M) (i, s, l) ⟨_, hx⟩).symm
  simp only [polyaxialProjection, h, ↓reduceDIte]
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe, he, DirectSum.toModule_lof]
  split_ifs <;> rfl

/-- **`Π_{(k)}` is the identity on the polynomials of degree `(k)` and `0` on those of degree
`(l) ≠ (k)`.** -/
theorem polyaxialProjection_of_mem_degreeSpace {M : Fin N → Finset (Fin n)}
    (hdisj : ∀ j j', j ≠ j' → Disjoint (M j) (M j')) (hne : ∀ j, (M j).Nonempty)
    (k l : Fin N → ℕ) {f : CliffordPolynomial n} (hf : f ∈ polyaxialDegreeSpace M l) :
    polyaxialProjection M k f = if l = k then f else 0 := by
  refine Submodule.iSup_induction _ (motive := fun f => polyaxialProjection M k f =
    if l = k then f else 0) hf (fun p x hx => ?_) (by simp) (fun x y hx hy => ?_)
  · obtain ⟨P, hP, rfl⟩ := hx
    exact polyaxialProjection_piece hdisj hne k l p.1 p.2 hP
  · rw [map_add, hx, hy]
    split_ifs <;> simp

/-- **`Π_{(k)} f` has degree `(k)`.** -/
theorem polyaxialProjection_mem {M : Fin N → Finset (Fin n)}
    (hdisj : ∀ j j', j ≠ j' → Disjoint (M j) (M j')) (hne : ∀ j, (M j).Nonempty)
    (k : Fin N → ℕ) (f : CliffordPolynomial n) :
    polyaxialProjection M k f ∈ polyaxialDegreeSpace M k := by
  induction f using polyaxialFischer_induction hdisj hne with
  | piece i s l P hP =>
      rw [polyaxialProjection_piece hdisj hne k l i s hP]
      split_ifs with h
      · exact polyaxialFischerPiece_mem_degreeSpace i s (h ▸ hP)
      · exact Submodule.zero_mem _
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add f g hf hg => rw [map_add]; exact Submodule.add_mem _ hf hg

/-- **`Π_{(k)}² = Π_{(k)}`.** -/
theorem polyaxialProjection_idem {M : Fin N → Finset (Fin n)}
    (hdisj : ∀ j j', j ≠ j' → Disjoint (M j) (M j')) (hne : ∀ j, (M j).Nonempty)
    (k : Fin N → ℕ) (f : CliffordPolynomial n) :
    polyaxialProjection M k (polyaxialProjection M k f) = polyaxialProjection M k f := by
  rw [polyaxialProjection_of_mem_degreeSpace hdisj hne k k (polyaxialProjection_mem hdisj hne k f)]
  simp

/-- **`Π_{(k)} Π_{(l)} = 0` for `(k) ≠ (l)`** ([DSS92, II.2.3.1, p. 235]: `Π_{(k)} ⊥ Π_{(l)}`). -/
theorem polyaxialProjection_polyaxialProjection_of_ne {M : Fin N → Finset (Fin n)}
    (hdisj : ∀ j j', j ≠ j' → Disjoint (M j) (M j')) (hne : ∀ j, (M j).Nonempty)
    {k l : Fin N → ℕ} (hkl : k ≠ l) (f : CliffordPolynomial n) :
    polyaxialProjection M k (polyaxialProjection M l f) = 0 := by
  rw [polyaxialProjection_of_mem_degreeSpace hdisj hne k l (polyaxialProjection_mem hdisj hne l f)]
  simp [Ne.symm hkl]

/-- **`f = ∑_{(k)} Π_{(k)} f`** ([DSS92, II.2.3.1, Lemma, p. 235; II.2.3.2, p. 236], for
polynomials): only finitely many `Π_{(k)} f` are nonzero, and they sum to `f`. -/
theorem polyaxialProjection_finsum {M : Fin N → Finset (Fin n)}
    (hdisj : ∀ j j', j ≠ j' → Disjoint (M j) (M j')) (hne : ∀ j, (M j).Nonempty)
    (f : CliffordPolynomial n) :
    (Function.support fun k => polyaxialProjection M k f).Finite ∧
      ∑ᶠ k, polyaxialProjection M k f = f := by
  induction f using polyaxialFischer_induction hdisj hne with
  | piece i s l P hP =>
      have h : ∀ k, polyaxialProjection M k (polyaxialFischerPiece M i s P) =
          if l = k then polyaxialFischerPiece M i s P else 0 :=
        fun k => polyaxialProjection_piece hdisj hne k l i s hP
      refine ⟨(Set.finite_singleton l).subset fun k hk =>
        Classical.byContradiction fun hkl => hk (by simp only [h, Ne.symm hkl, ite_false]), ?_⟩
      rw [finsum_eq_single _ l fun k hk => by simp only [h, Ne.symm hk, ite_false]]
      simp [h]
  | zero => simp
  | add f g hf hg =>
      simp only [map_add]
      exact ⟨(hf.1.union hg.1).subset (Function.support_add _ _), by
        rw [finsum_add_distrib hf.1 hg.1, hf.2, hg.2]⟩

/-! ### The commutation relations -/

/-- **An operator preserving the degree commutes with `Π_{(k)}`**: if `A` maps every piece
`r^{2i} x^σ P`, `P ∈ M⁺_{(l)}`, into the polynomials of degree `(l)`, then
`Π_{(k)} A = A Π_{(k)}` ([DSS92, II.2.3.2, proof of the Lemma, p. 237]). -/
theorem polyaxialProjection_comm_of_mapsTo {M : Fin N → Finset (Fin n)}
    (hdisj : ∀ j j', j ≠ j' → Disjoint (M j) (M j')) (hne : ∀ j, (M j).Nonempty)
    (A : CliffordPolynomial n →ₗ[ℝ] CliffordPolynomial n)
    (hA : ∀ (i : Fin N →₀ ℕ) (s : Fin N → Bool) (l : Fin N → ℕ) (P : CliffordPolynomial n),
      P ∈ blockMonogenicSubmodule M l → A (polyaxialFischerPiece M i s P) ∈
        polyaxialDegreeSpace M l)
    (k : Fin N → ℕ) (f : CliffordPolynomial n) :
    polyaxialProjection M k (A f) = A (polyaxialProjection M k f) := by
  induction f using polyaxialFischer_induction hdisj hne with
  | piece i s l P hP =>
      rw [polyaxialProjection_of_mem_degreeSpace hdisj hne k l (hA i s l P hP),
        polyaxialProjection_piece hdisj hne k l i s hP]
      split_ifs <;> simp
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, hf, hg, map_add, map_add]

/-- **`[Π_{(k)}, r_j ∂_{r_j}] = 0`** ([DSS92, II.2.3.2, Lemma (i), p. 236], through the block
Euler operator `E_j = r_j ∂_{r_j}`): each piece is an eigenvector of `E_j`. -/
theorem polyaxialProjection_blockEuler {M : Fin N → Finset (Fin n)}
    (hdisj : ∀ j j', j ≠ j' → Disjoint (M j) (M j')) (hne : ∀ j, (M j).Nonempty)
    (k : Fin N → ℕ) (j : Fin N) (f : CliffordPolynomial n) :
    polyaxialProjection M k (blockEuler (M j) f) =
      blockEuler (M j) (polyaxialProjection M k f) := by
  refine polyaxialProjection_comm_of_mapsTo hdisj hne _ (fun i s l P hP => ?_) k f
  rw [blockEuler_polyaxialFischerPiece hdisj l (fun j => (hP j).2) i s j]
  exact Submodule.smul_mem _ _ (polyaxialFischerPiece_mem_degreeSpace i s hP)

/-- **`[Π_{(k)}, Γ_{ω_j}] = 0`** ([DSS92, II.2.3.2, Lemma (iii), p. 236]): each piece is an
eigenvector of `Γ_{ω_j}` ([DSS92, II.2.3.4, (2.7), p. 238]). -/
theorem polyaxialProjection_blockAngular {M : Fin N → Finset (Fin n)}
    (hdisj : ∀ j j', j ≠ j' → Disjoint (M j) (M j')) (hne : ∀ j, (M j).Nonempty)
    (k : Fin N → ℕ) (j : Fin N) (f : CliffordPolynomial n) :
    polyaxialProjection M k (blockAngular (M j) f) =
      blockAngular (M j) (polyaxialProjection M k f) := by
  refine polyaxialProjection_comm_of_mapsTo hdisj hne _ (fun i s l P hP => ?_) k f
  rw [blockAngular_polyaxialFischerPiece hdisj l (fun j => (hP j).1) (fun j => (hP j).2) i s j]
  exact Submodule.smul_mem _ _ (polyaxialFischerPiece_mem_degreeSpace i s hP)

/-- **`[Π_{(k)}, C(L_j)] = 0`** for the Casimir operator
`C(L_j) = Γ_{ω_j}(m_j − 1 − Γ_{ω_j}) − ¼ (m_j choose 2)` ([DSS92, II.2.3.2, proof of the Lemma
(iii), p. 237]). -/
theorem polyaxialProjection_blockSpinCasimir {M : Fin N → Finset (Fin n)}
    (hdisj : ∀ j j', j ≠ j' → Disjoint (M j) (M j')) (hne : ∀ j, (M j).Nonempty)
    (k : Fin N → ℕ) (j : Fin N) (f : CliffordPolynomial n) :
    polyaxialProjection M k (blockSpinCasimir (M j) f) =
      blockSpinCasimir (M j) (polyaxialProjection M k f) := by
  simp only [blockSpinCasimir, map_sub, map_smul, polyaxialProjection_blockAngular hdisj hne]

/-- **`Π_{(k)}` commutes with radial multiplications**`G(r_1², …, r_N²)`, in particular with
`R_j² = r_j²` ([DSS92, II.2.3.2, Lemma (ii), p. 236]). -/
theorem polyaxialProjection_blockRadial {M : Fin N → Finset (Fin n)}
    (hdisj : ∀ j j', j ≠ j' → Disjoint (M j) (M j')) (hne : ∀ j, (M j).Nonempty)
    (k : Fin N → ℕ) (G : MvPolynomial (Fin N) ℝ) (f : CliffordPolynomial n) :
    polyaxialProjection M k (polynomialScalarMul (blockRadial M G) f) =
      polynomialScalarMul (blockRadial M G) (polyaxialProjection M k f) := by
  refine polyaxialProjection_comm_of_mapsTo hdisj hne
    ((polynomialScalarMul (blockRadial M G)).restrictScalars ℝ) (fun i s l P hP => ?_) k f
  rw [LinearMap.restrictScalars_apply, polyaxialFischerPiece_apply, ← polynomialScalarMul_mul,
    show blockRadial M G * blockRadial M (MvPolynomial.monomial i 1) =
      blockRadial M (G * MvPolynomial.monomial i 1) by simp [blockRadial]]
  exact blockRadial_mul_mem_degreeSpace _ s hP

/-- **`[Π_{(k)}, R_j²] = 0`**: the case `G = s_j` of `polyaxialProjection_blockRadial`. -/
theorem polyaxialProjection_blockRadiusSq {M : Fin N → Finset (Fin n)}
    (hdisj : ∀ j j', j ≠ j' → Disjoint (M j) (M j')) (hne : ∀ j, (M j).Nonempty)
    (k : Fin N → ℕ) (j : Fin N) (f : CliffordPolynomial n) :
    polyaxialProjection M k (polynomialScalarMul (blockRadiusSq (M j)) f) =
      polynomialScalarMul (blockRadiusSq (M j)) (polyaxialProjection M k f) := by
  have h : blockRadial M (MvPolynomial.X j) = blockRadiusSq (M j) := by simp [blockRadial]
  rw [← h, polyaxialProjection_blockRadial hdisj hne]

/-- **`[Π_{(k)}, x_j] = 0`** for the left multiplication by `x_j = R_j Ω_j`
([DSS92, II.2.3.2, Lemma (ii) and (iv), pp. 236–237]): by the sign rule (2.8), `x_j` maps
`r^{2i} x^σ P` to `± r^{2i} x^{σ + e_j} P` or `∓ r^{2i} r_j² x^{σ − e_j} P`. -/
theorem polyaxialProjection_blockPosition {M : Fin N → Finset (Fin n)}
    (hdisj : ∀ j j', j ≠ j' → Disjoint (M j) (M j')) (hne : ∀ j, (M j).Nonempty)
    (k : Fin N → ℕ) (j : Fin N) (f : CliffordPolynomial n) :
    polyaxialProjection M k (blockPosition (M j) f) =
      blockPosition (M j) (polyaxialProjection M k f) := by
  refine polyaxialProjection_comm_of_mapsTo hdisj hne _ (fun i s l P hP => ?_) k f
  rw [polyaxialFischerPiece_apply, ← polynomialScalarMul_blockPosition]
  cases hs : s j
  · rw [blockPosition_blockPositionMonomial_of_false M hdisj hs, LinearMap.map_smul_of_tower]
    exact Submodule.smul_mem _ _ (blockRadial_mul_mem_degreeSpace _ _ hP)
  · have h : blockRadial M (MvPolynomial.X j) = blockRadiusSq (M j) := by simp [blockRadial]
    rw [blockPosition_blockPositionMonomial_of_true M hdisj hs, LinearMap.map_smul_of_tower, ← h,
      ← polynomialScalarMul_mul, show blockRadial M (MvPolynomial.monomial i 1) *
        blockRadial M (MvPolynomial.X j) = blockRadial M (MvPolynomial.monomial i 1 *
          MvPolynomial.X j) by simp [blockRadial]]
    exact Submodule.smul_mem _ _ (blockRadial_mul_mem_degreeSpace _ _ hP)

/-- **`[Π_{(k)}, ∂_{x_j}] = 0`** ([DSS92, II.2.3.3, proof of the Theorem, pp. 237–238]:
`∂_{x_j} = ω_j(∂_{r_j} + Γ_{ω_j}/r_j)` with Lemma 2.3.2): `∂_{x_j}(r^{2i} x^σ P)` is
`c(r²) x^{σ ± e_j} P` ([DSS92, II.2.3.4, p. 239]). -/
theorem polyaxialProjection_blockDirac {M : Fin N → Finset (Fin n)}
    (hdisj : ∀ j j', j ≠ j' → Disjoint (M j) (M j')) (hne : ∀ j, (M j).Nonempty)
    (k : Fin N → ℕ) (j : Fin N) (f : CliffordPolynomial n) :
    polyaxialProjection M k (blockDirac (M j) f) =
      blockDirac (M j) (polyaxialProjection M k f) := by
  refine polyaxialProjection_comm_of_mapsTo hdisj hne _ (fun i s l P hP => ?_) k f
  rw [polyaxialFischerPiece_apply, blockDirac_blockRadial_blockPositionMonomial M hdisj l
    (fun j => (hP j).1) (fun j => (hP j).2)]
  exact Submodule.smul_mem _ _ (blockRadial_mul_mem_degreeSpace _ _ hP)

/-- **`[Π_{(k)}, ∂ₓ] = 0`** ([DSS92, II.2.3.3, proof of the Theorem, p. 238],
`∂ₓ = ∑_j ∂_{x_j}`), for disjoint nonempty blocks covering the coordinates. -/
theorem polyaxialProjection_polynomialDirac {M : Fin N → Finset (Fin n)}
    (hdisj : ∀ j j', j ≠ j' → Disjoint (M j) (M j')) (hne : ∀ j, (M j).Nonempty)
    (hcover : ∀ i, ∃ j, i ∈ M j) (k : Fin N → ℕ) (f : CliffordPolynomial n) :
    polyaxialProjection M k (polynomialDirac f) = polynomialDirac (polyaxialProjection M k f) := by
  rw [polynomialDirac_eq_sum_blockDirac M hdisj hcover, polynomialDirac_eq_sum_blockDirac M hdisj
    hcover, map_sum]
  exact Finset.sum_congr rfl fun j _ => polyaxialProjection_blockDirac hdisj hne k j f

/-- **The Laurent expansion of a monogenic polynomial** ([DSS92, II.2.3.3, Theorem,
pp. 237–238], for polynomials): for disjoint nonempty blocks covering the coordinates and `f`
monogenic, every `Π_{(k)} f` is monogenic (and `f = ∑_{(k)} Π_{(k)} f`, a finite sum,
`polyaxialProjection_finsum`). -/
theorem polynomialMonogenic_polyaxialProjection {M : Fin N → Finset (Fin n)}
    (hdisj : ∀ j j', j ≠ j' → Disjoint (M j) (M j')) (hne : ∀ j, (M j).Nonempty)
    (hcover : ∀ i, ∃ j, i ∈ M j) (k : Fin N → ℕ) {f : CliffordPolynomial n}
    (hf : PolynomialMonogenic f) : PolynomialMonogenic (polyaxialProjection M k f) := by
  rw [PolynomialMonogenic, ← polyaxialProjection_polynomialDirac hdisj hne hcover, hf, map_zero]

/-- **`f` is monogenic iff every `Π_{(k)} f` is**, for disjoint nonempty blocks covering the
coordinates. -/
theorem polynomialMonogenic_iff_forall_polyaxialProjection {M : Fin N → Finset (Fin n)}
    (hdisj : ∀ j j', j ≠ j' → Disjoint (M j) (M j')) (hne : ∀ j, (M j).Nonempty)
    (hcover : ∀ i, ∃ j, i ∈ M j) {f : CliffordPolynomial n} :
    PolynomialMonogenic f ↔ ∀ k, PolynomialMonogenic (polyaxialProjection M k f) := by
  refine ⟨fun hf k => polynomialMonogenic_polyaxialProjection hdisj hne hcover k hf, fun h => ?_⟩
  rw [PolynomialMonogenic, ← (polyaxialProjection_finsum hdisj hne (polynomialDirac f)).2]
  exact finsum_eq_zero_of_forall_eq_zero fun k =>
    (polyaxialProjection_polynomialDirac hdisj hne hcover k f).trans (h k)

/-! ### `Π_{(k)}` acts on the sphere variables for fixed radii (two blocks) -/

section TwoBlocks

variable {a b : ℕ}

/-- Scaling the coordinates of one block is continuous. -/
theorem continuous_blockScale (S : Finset (Fin n)) (t : ℝ) :
    Continuous (blockScale S t) := by
  refine continuous_pi fun i => ?_
  show Continuous fun x : EuclideanPoint n => if i ∈ S then t * x i else x i
  split_ifs <;> fun_prop

/-- Scaling by `1` is the identity. -/
theorem blockScale_one (S : Finset (Fin n)) (x : EuclideanPoint n) : blockScale S 1 x = x := by
  funext i
  simp [blockScale]

/-- The point `(ρ₁ω₁, ρ₂ω₂)` of the product of spheres of radii `ρ₁`, `ρ₂`
([DSS92, II.2.3.1, p. 235]: `x = ∑_j r_j ω_j`). -/
def biSphereRadialPoint (ρ : Fin 2 → ℝ) (q : unitSphere a × unitSphere b) :
    EuclideanPoint (a + b) :=
  blockScale (twoBlocks a b 0) (ρ 0) (blockScale (twoBlocks a b 1) (ρ 1) (biSpherePoint q))

/-- `ω ↦ (ρ₁ω₁, ρ₂ω₂)` is continuous. -/
theorem continuous_biSphereRadialPoint (ρ : Fin 2 → ℝ) :
    Continuous (biSphereRadialPoint (a := a) (b := b) ρ) :=
  (continuous_blockScale _ _).comp ((continuous_blockScale _ _).comp continuous_biSpherePoint)

/-- `ω ↦ P(ρ₁ω₁, ρ₂ω₂)` on `S = S^{a−1} × S^{b−1}`, as continuous coordinate functions. -/
def biSphereRadialRestrictCoord (ρ : Fin 2 → ℝ) :
    CliffordPolynomial (a + b) →ₗ[ℝ]
      C(unitSphere a × unitSphere b, EuclideanCliffordCoordinates (a + b)) where
  toFun P := ⟨fun q => euclideanCliffordCoordinateEquiv (a + b)
      (cliffordPolynomialRealize (a + b) P (biSphereRadialPoint ρ q)),
    (cliffordPolynomialRealize_smooth P).continuous.comp (continuous_biSphereRadialPoint ρ)⟩
  map_add' P Q := ContinuousMap.ext fun q => by simp
  map_smul' c P := ContinuousMap.ext fun q => by simp

/-- **The restriction of `P` to the product of spheres of radii `ρ₁`, `ρ₂`**, as a class in
`L₂(S; V)`: `ω ↦ P(ρ₁ω₁, ρ₂ω₂)` ([DSS92, II.2.3.1, p. 235]). -/
def biSphereRadialRestrictL2 (ρ : Fin 2 → ℝ) : CliffordPolynomial (a + b) →ₗ[ℝ] BiSphereL2 a b :=
  (biSphereContinuousL2 a b).toLinearMap ∘ₗ biSphereRadialRestrictCoord ρ

/-- At radii `1` the radial restriction is the restriction to `S`. -/
theorem biSphereRadialRestrictL2_one :
    biSphereRadialRestrictL2 (a := a) (b := b) (fun _ => 1) = biSphereRestrictL2 a b := by
  refine LinearMap.ext fun P => ?_
  have hc : biSphereRadialRestrictCoord (fun _ => 1) P = biSphereRestrictCoord a b P :=
    ContinuousMap.ext fun q => by
      simp [biSphereRadialRestrictCoord, biSphereRadialPoint, blockScale_one, biSphereRestrict]
  simp only [biSphereRadialRestrictL2, biSphereRestrictL2, LinearMap.comp_apply, hc]

/-- **Homogeneity on the product of spheres**: if `P` has degree `d_j` in the block `j`, then
`P(ρ₁ω₁, ρ₂ω₂) = ρ₁^{d₁} ρ₂^{d₂} P(ω)`. -/
theorem biSphereRadialRestrictL2_of_blockEuler (ρ : Fin 2 → ℝ) {d : Fin 2 → ℕ}
    {P : CliffordPolynomial (a + b)}
    (hE : ∀ j, blockEuler (twoBlocks a b j) P = (d j : ℝ) • P) :
    biSphereRadialRestrictL2 ρ P = (ρ 0 ^ d 0 * ρ 1 ^ d 1) • biSphereRestrictL2 a b P := by
  have hc : biSphereRadialRestrictCoord ρ P =
      (ρ 0 ^ d 0 * ρ 1 ^ d 1) • biSphereRestrictCoord a b P := by
    refine ContinuousMap.ext fun q => ?_
    simp only [biSphereRadialRestrictCoord, LinearMap.coe_mk, AddHom.coe_mk,
      ContinuousMap.coe_mk, ContinuousMap.smul_apply, biSphereRestrictCoord_apply,
      biSphereRadialPoint, biSphereRestrict]
    rw [cliffordPolynomialRealize_blockScale_of_blockEuler _ (hE 0),
      cliffordPolynomialRealize_blockScale_of_blockEuler _ (hE 1), smul_smul, map_smul]
  simp only [biSphereRadialRestrictL2, biSphereRestrictL2, LinearMap.comp_apply, hc, map_smul]

/-- The restriction of a piece `r^{2i} x^σ P`, `P ∈ M⁺_{(k)}`, to any product of spheres lies in
`M_{(k)}`. -/
theorem biSphereRadialRestrictL2_piece_mem (ρ : Fin 2 → ℝ) (i : Fin 2 →₀ ℕ) (s : Fin 2 → Bool)
    {k : Fin 2 → ℕ} {P : CliffordPolynomial (a + b)}
    (hP : P ∈ blockMonogenicSubmodule (twoBlocks a b) k) :
    biSphereRadialRestrictL2 ρ (polyaxialFischerPiece (twoBlocks a b) i s P) ∈
      separatelySphericalMonogenicL2 a b k := by
  rw [biSphereRadialRestrictL2_of_blockEuler ρ
    (blockEuler_polyaxialFischerPiece (twoBlocks_disjoint a b) k (fun j => (hP j).2) i s)]
  refine Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem s (mem_biSpherePieceL2.2 ⟨P, hP, ?_⟩))
  exact (biSphereRestrictL2_polyaxialFischerPiece i s P).symm

/-- **`Π_{(k)}` acts on the sphere variables for fixed radii** ([DSS92, II.2.3.2, (2.4)–(2.5),
p. 236; II.2.3.1, p. 235]), for `ℝ^{a+b} = ℝ^a × ℝ^b`, `0 < a`, `0 < b`: for every polynomial
`f` and radii `ρ₁`, `ρ₂`, the class in `L₂(S; V)` of `ω ↦ (Π_{(k)} f)(ρ₁ω₁, ρ₂ω₂)` is the
orthogonal projection onto `M_{(k)}` of the class of `ω ↦ f(ρ₁ω₁, ρ₂ω₂)`. -/
theorem starProjection_biSphereRadialRestrictL2 (ha : 0 < a) (hb : 0 < b) (ρ : Fin 2 → ℝ)
    (k : Fin 2 → ℕ) (f : CliffordPolynomial (a + b)) :
    (separatelySphericalMonogenicL2 a b k).starProjection (biSphereRadialRestrictL2 ρ f) =
      biSphereRadialRestrictL2 ρ (polyaxialProjection (twoBlocks a b) k f) := by
  induction f using polyaxialFischer_induction (twoBlocks_disjoint a b) (twoBlocks_nonempty ha hb)
    with
  | piece i s l P hP =>
      have hmem := biSphereRadialRestrictL2_piece_mem ρ i s hP
      rw [polyaxialProjection_piece (twoBlocks_disjoint a b) (twoBlocks_nonempty ha hb) k l i s hP]
      split_ifs with hl
      · subst hl
        exact Submodule.starProjection_eq_self_iff.2 hmem
      · rw [map_zero]
        exact (Submodule.starProjection_apply_eq_zero_iff _).2
          ((separatelySphericalMonogenicL2_isOrtho ha hb hl).le hmem)
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, hf, hg, map_add, map_add]

/-- **`f = ∑_{(k)} Π_{(k)} f` on every product of spheres** ([DSS92, II.2.3.1, Lemma, p. 235;
II.2.2, Theorem 2.2.1, printed "Theorem 1.2.1", pp. 232–234]): for every polynomial `f` and radii
`ρ₁`, `ρ₂`, the restrictions of the `Π_{(k)} f` sum to that of `f` in `L₂(S; V)`, and they are
the components of the Hilbert sum `L₂(S; V) = ⨁̂_{(k)} M_{(k)}`. -/
theorem hasSum_biSphereRadialRestrictL2_polyaxialProjection (ha : 0 < a) (hb : 0 < b)
    (ρ : Fin 2 → ℝ) (f : CliffordPolynomial (a + b)) :
    HasSum (fun k => biSphereRadialRestrictL2 ρ (polyaxialProjection (twoBlocks a b) k f))
      (biSphereRadialRestrictL2 ρ f) := by
  simp only [← starProjection_biSphereRadialRestrictL2 ha hb]
  exact hasSum_separatelySphericalMonogenicProjection ha hb _

/-- **On `S` itself**: the restriction of `Π_{(k)} f` to `S = S^{a−1} × S^{b−1}` is the
orthogonal projection `Π_{(k)}` of `L₂(S; V)` applied to the restriction of `f`
([DSS92, II.2.2, Remarks 2.2.2 (1), p. 234, printed "Remarks 1.2.2"]). -/
theorem starProjection_biSphereRestrictL2 (ha : 0 < a) (hb : 0 < b) (k : Fin 2 → ℕ)
    (f : CliffordPolynomial (a + b)) :
    (separatelySphericalMonogenicL2 a b k).starProjection (biSphereRestrictL2 a b f) =
      biSphereRestrictL2 a b (polyaxialProjection (twoBlocks a b) k f) := by
  rw [← biSphereRadialRestrictL2_one]
  exact starProjection_biSphereRadialRestrictL2 ha hb _ k f

end TwoBlocks

end CliffordAnalysis
