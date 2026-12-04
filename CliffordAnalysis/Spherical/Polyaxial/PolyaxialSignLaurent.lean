/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Spherical.Polyaxial.PolyaxialSignProjection

/-!
# The sign spaces, the Laurent equations, and the block operators on smooth functions

[DSS92, II.2.3.4, pp. 238–239] splits `Π_{(k)} f = ∑_σ x^σ A^σ_{(k)}`. This file records how the
operators of the source act on that splitting, for polynomials and any disjoint nonempty blocks
covering the coordinates, and introduces the block operators on smooth functions.

* `polyaxialSignSpace` — the sign space `∑_i r^{2i} x^σ M⁺_{(k)}`; it contains every
  `G(r²) x^σ P` (`polynomialScalarMul_blockRadial_mem_polyaxialSignSpace`) and `Π^σ_{(k)} f`
  (`polyaxialSignProjection_mem_polyaxialSignSpace`), and `Π^τ_{(l)}` is the identity or `0` on it
  (`polyaxialSignProjection_of_mem_polyaxialSignSpace`).
* `blockDirac_mem_polyaxialSignSpace` — `∂_{x_j}` maps the sign space of `σ` into that of
  `σ ± e_j` ([DSS92, II.2.3.4, p. 239]).
* `polyaxialSignProjection_blockDirac_blockDirac`,
  `polynomialLaplacian_eq_neg_sum_blockDirac_blockDirac`,
  `polyaxialSignProjection_polynomialLaplacian` — `Π^σ_{(k)}` commutes with `∂_{x_j}²` and with
  the Laplacian `Δ = −∑_j ∂_{x_j}²`; so it maps harmonic polynomials to harmonic polynomials.
* `polyaxialSignProjection_polynomialDirac_polyaxialProjection`,
  `sum_blockDirac_polyaxialSignProjection_blockFlip_eq_zero` — **the Laurent equations for
  polynomials** ([DSS92, II.2.3.4, (2.8)–(2.9), pp. 238–239]): the `τ`-piece of `∂ₓ Π_{(k)} f` is
  `∑_j ∂_{x_j} Π^{τ ± e_j}_{(k)} f`, which vanishes for `f` monogenic.
* `smoothBlockDirac`, `smoothBlockEuler`, `smoothBlockPosition`, `smoothBlockAngular` — the block
  operators `∂_{x_S}`, `E_S`, `x_S` and `Γ_S = −x_S ∂_{x_S} − E_S` on smooth functions, the
  one-block forms of `smoothDirac`, `smoothEuler`, `smoothPosition` and `smoothAngular`; on
  realized polynomials they are `blockDirac`, `blockEuler`, `blockPosition` and `blockAngular`
  (`smoothBlockAngular_cliffordPolynomialRealize` and its companions).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open ClassicalAnalysis

namespace CliffordAnalysis

section Polynomials

variable {n N : ℕ}

/-- **The sign space** `∑_i r^{2i} x^σ M⁺_{(k)}`: the polynomials whose pieces in the block Fischer
decomposition all have sign `σ` and degree `(k)`. -/
def polyaxialSignSpace (M : Fin N → Finset (Fin n)) (σ : Fin N → Bool) (k : Fin N → ℕ) :
    Submodule ℝ (CliffordPolynomial n) :=
  ⨆ i : Fin N →₀ ℕ, (blockMonogenicSubmodule M k).map (polyaxialFischerPiece M i σ)

/-- `G(r²) x^σ P` lies in the sign space of `σ` and `(k)` for `P ∈ M⁺_{(k)}`. -/
theorem polynomialScalarMul_blockRadial_mem_polyaxialSignSpace (M : Fin N → Finset (Fin n))
    (σ : Fin N → Bool) {k : Fin N → ℕ} {P : CliffordPolynomial n}
    (hP : P ∈ blockMonogenicSubmodule M k) (G : MvPolynomial (Fin N) ℝ) :
    polynomialScalarMul (blockRadial M G) (blockPositionMonomial M σ P) ∈
      polyaxialSignSpace M σ k := by
  induction G using MvPolynomial.induction_on' with
  | monomial u a =>
      have hu : MvPolynomial.monomial u a = a • MvPolynomial.monomial u (1 : ℝ) := by
        rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
      rw [hu, blockRadial, map_smul, ← blockRadial, polynomialScalarMul_smul]
      exact Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem u ⟨P, hP, rfl⟩)
  | add p q hp hq =>
      rw [blockRadial, map_add, ← blockRadial, ← blockRadial, polynomialScalarMul_add]
      exact add_mem hp hq

/-- The piece `r^{2i} x^σ P` lies in the sign space of `σ` and `(k)`. -/
theorem polyaxialFischerPiece_mem_polyaxialSignSpace (M : Fin N → Finset (Fin n))
    (i : Fin N →₀ ℕ) (σ : Fin N → Bool) {k : Fin N → ℕ} {P : CliffordPolynomial n}
    (hP : P ∈ blockMonogenicSubmodule M k) :
    polyaxialFischerPiece M i σ P ∈ polyaxialSignSpace M σ k :=
  Submodule.mem_iSup_of_mem i ⟨P, hP, rfl⟩

/-- **`∂_{x_j}` flips the `j`-th sign**: it maps the sign space of `σ` into that of `σ ± e_j`
([DSS92, II.2.3.4, p. 239]; `blockDirac_blockRadial_blockPositionMonomial`). -/
theorem blockDirac_mem_polyaxialSignSpace {M : Fin N → Finset (Fin n)}
    (hdisj : ∀ j j', j ≠ j' → Disjoint (M j) (M j')) {σ : Fin N → Bool} {k : Fin N → ℕ}
    (j : Fin N) {h : CliffordPolynomial n} (hh : h ∈ polyaxialSignSpace M σ k) :
    blockDirac (M j) h ∈ polyaxialSignSpace M (blockFlip j σ) k := by
  refine Submodule.iSup_induction _ (motive := fun h =>
    blockDirac (M j) h ∈ polyaxialSignSpace M (blockFlip j σ) k) hh (fun i x hx => ?_)
    (by simp) (fun x y hx hy => by rw [map_add]; exact add_mem hx hy)
  obtain ⟨P, hP, rfl⟩ := hx
  change blockDirac (M j) (polynomialScalarMul (blockRadial M (MvPolynomial.monomial i 1))
    (blockPositionMonomial M σ P)) ∈ _
  rw [blockDirac_blockRadial_blockPositionMonomial M hdisj k (fun j => (hP j).1)
    (fun j => (hP j).2)]
  exact Submodule.smul_mem _ _ (polynomialScalarMul_blockRadial_mem_polyaxialSignSpace M _ hP _)

/-- `Π^τ_{(l)}` on a sign space: the identity on that of `τ` and `(l)`, `0` on the others. -/
theorem polyaxialSignProjection_of_mem_polyaxialSignSpace {M : Fin N → Finset (Fin n)}
    (hdisj : ∀ j j', j ≠ j' → Disjoint (M j) (M j')) (hne : ∀ j, (M j).Nonempty)
    (τ : Fin N → Bool) (l : Fin N → ℕ) {σ : Fin N → Bool} {k : Fin N → ℕ}
    {h : CliffordPolynomial n} (hh : h ∈ polyaxialSignSpace M σ k) :
    polyaxialSignProjection M τ l h = if (σ, k) = (τ, l) then h else 0 := by
  refine Submodule.iSup_induction _ (motive := fun h =>
    polyaxialSignProjection M τ l h = if (σ, k) = (τ, l) then h else 0) hh (fun i x hx => ?_)
    (by simp) (fun x y hx hy => by rw [map_add, hx, hy]; split_ifs <;> simp)
  obtain ⟨P, hP, rfl⟩ := hx
  exact polyaxialSignProjection_piece hdisj hne τ l k i σ hP

/-- `Π^σ_{(k)} f` lies in the sign space of `σ` and `(k)`. -/
theorem polyaxialSignProjection_mem_polyaxialSignSpace {M : Fin N → Finset (Fin n)}
    (hdisj : ∀ j j', j ≠ j' → Disjoint (M j) (M j')) (hne : ∀ j, (M j).Nonempty)
    (σ : Fin N → Bool) (k : Fin N → ℕ) (f : CliffordPolynomial n) :
    polyaxialSignProjection M σ k f ∈ polyaxialSignSpace M σ k := by
  induction f using polyaxialFischer_induction hdisj hne with
  | piece i s l P hP =>
      rw [polyaxialSignProjection_piece hdisj hne σ k l i s hP]
      split_ifs with h
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        exact polyaxialFischerPiece_mem_polyaxialSignSpace M i s hP
      · exact zero_mem _
  | zero => simp
  | add f g hf hg => rw [map_add]; exact add_mem hf hg

/-- **`Π^σ_{(k)}` commutes with `∂_{x_j}²`**: `∂_{x_j}²` maps every sign space into itself. -/
theorem polyaxialSignProjection_blockDirac_blockDirac {M : Fin N → Finset (Fin n)}
    (hdisj : ∀ j j', j ≠ j' → Disjoint (M j) (M j')) (hne : ∀ j, (M j).Nonempty)
    (σ : Fin N → Bool) (k : Fin N → ℕ) (j : Fin N) (f : CliffordPolynomial n) :
    polyaxialSignProjection M σ k (blockDirac (M j) (blockDirac (M j) f)) =
      blockDirac (M j) (blockDirac (M j) (polyaxialSignProjection M σ k f)) := by
  induction f using polyaxialFischer_induction hdisj hne with
  | piece i s l P hP =>
      have hmem := blockDirac_mem_polyaxialSignSpace hdisj j
        (blockDirac_mem_polyaxialSignSpace hdisj j
          (polyaxialFischerPiece_mem_polyaxialSignSpace M i s hP))
      have hflip : blockFlip j (blockFlip j s) = s := (blockFlip j).apply_symm_apply s
      rw [hflip] at hmem
      rw [polyaxialSignProjection_of_mem_polyaxialSignSpace hdisj hne σ k hmem,
        polyaxialSignProjection_piece hdisj hne σ k l i s hP]
      split_ifs <;> simp
  | zero => simp
  | add f g hf hg => simp only [map_add, hf, hg]

/-- **The Laplacian is `−∑_j ∂_{x_j}²`** for disjoint blocks covering the coordinates. -/
theorem polynomialLaplacian_eq_neg_sum_blockDirac_blockDirac (M : Fin N → Finset (Fin n))
    (hdisj : ∀ j j', j ≠ j' → Disjoint (M j) (M j')) (hcover : ∀ i, ∃ j, i ∈ M j)
    (f : CliffordPolynomial n) :
    polynomialLaplacian f = -∑ j, blockDirac (M j) (blockDirac (M j) f) := by
  simp only [blockDirac_blockDirac, Finset.sum_neg_distrib, neg_neg]
  rw [polynomialLaplacian_eq_sum, sum_eq_sum_blocks M hdisj hcover]

/-- **`Π^σ_{(k)}` commutes with the Laplacian**, for disjoint nonempty blocks covering the
coordinates; in particular `Π^σ_{(k)}` maps harmonic polynomials to harmonic polynomials. -/
theorem polyaxialSignProjection_polynomialLaplacian {M : Fin N → Finset (Fin n)}
    (hdisj : ∀ j j', j ≠ j' → Disjoint (M j) (M j')) (hne : ∀ j, (M j).Nonempty)
    (hcover : ∀ i, ∃ j, i ∈ M j) (σ : Fin N → Bool) (k : Fin N → ℕ) (f : CliffordPolynomial n) :
    polyaxialSignProjection M σ k (polynomialLaplacian f) =
      polynomialLaplacian (polyaxialSignProjection M σ k f) := by
  rw [polynomialLaplacian_eq_neg_sum_blockDirac_blockDirac M hdisj hcover,
    polynomialLaplacian_eq_neg_sum_blockDirac_blockDirac M hdisj hcover, map_neg, map_sum]
  simp only [polyaxialSignProjection_blockDirac_blockDirac hdisj hne]

/-- **The Laurent equations for polynomials** ([DSS92, II.2.3.4, (2.8)–(2.9), pp. 238–239]):
the `τ`-piece of `∂ₓ Π_{(k)} f` is `∑_j ∂_{x_j} Π^{τ ± e_j}_{(k)} f`. -/
theorem polyaxialSignProjection_polynomialDirac_polyaxialProjection
    {M : Fin N → Finset (Fin n)}
    (hdisj : ∀ j j', j ≠ j' → Disjoint (M j) (M j')) (hne : ∀ j, (M j).Nonempty)
    (hcover : ∀ i, ∃ j, i ∈ M j) (τ : Fin N → Bool) (k : Fin N → ℕ) (f : CliffordPolynomial n) :
    polyaxialSignProjection M τ k (polynomialDirac (polyaxialProjection M k f)) =
      ∑ j, blockDirac (M j) (polyaxialSignProjection M (blockFlip j τ) k f) := by
  classical
  rw [← sum_polyaxialSignProjection hdisj hne, polynomialDirac_eq_sum_blockDirac M hdisj hcover]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : ∀ σ, polyaxialSignProjection M τ k
      (blockDirac (M j) (polyaxialSignProjection M σ k f)) =
        if σ = blockFlip j τ then blockDirac (M j) (polyaxialSignProjection M σ k f) else 0 :=
    fun σ => by
      rw [polyaxialSignProjection_of_mem_polyaxialSignSpace hdisj hne τ k
        (blockDirac_mem_polyaxialSignSpace hdisj j
          (polyaxialSignProjection_mem_polyaxialSignSpace hdisj hne σ k f))]
      have hiff : (blockFlip j σ, k) = (τ, k) ↔ σ = blockFlip j τ := by
        rw [Prod.mk.injEq, and_iff_left rfl]
        constructor
        · rintro rfl
          exact ((blockFlip j).symm_apply_apply σ).symm.trans rfl
        · rintro rfl
          exact (blockFlip j).apply_symm_apply τ
      simp only [hiff]
  simp only [h, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- **The Laurent equations of a monogenic polynomial** ([DSS92, II.2.3.4, (2.8)–(2.9),
pp. 238–239]): for `f` monogenic, `∑_j ∂_{x_j} Π^{τ ± e_j}_{(k)} f = 0` for every `τ`. -/
theorem sum_blockDirac_polyaxialSignProjection_blockFlip_eq_zero {M : Fin N → Finset (Fin n)}
    (hdisj : ∀ j j', j ≠ j' → Disjoint (M j) (M j')) (hne : ∀ j, (M j).Nonempty)
    (hcover : ∀ i, ∃ j, i ∈ M j) (τ : Fin N → Bool) (k : Fin N → ℕ) {f : CliffordPolynomial n}
    (hf : PolynomialMonogenic f) :
    ∑ j, blockDirac (M j) (polyaxialSignProjection M (blockFlip j τ) k f) = 0 := by
  rw [← polyaxialSignProjection_polynomialDirac_polyaxialProjection hdisj hne hcover,
    polynomialMonogenic_polyaxialProjection hdisj hne hcover k hf, map_zero]

end Polynomials

/-! ## The block operators on smooth functions -/

section Smooth

variable {n : ℕ}

/-- **The block Dirac operator on functions**, `∂_{x_S} f = ∑_{i ∈ S} eᵢ ∂ᵢ f`. -/
def smoothBlockDirac (S : Finset (Fin n)) (f : EuclideanPoint n → EuclideanCliffordAlgebra n) :
    EuclideanPoint n → EuclideanCliffordAlgebra n :=
  fun x => ∑ i ∈ S, euclideanCliffordGenerator i * smoothPartial i f x

/-- **The block Euler operator on functions**, `E_S f = ∑_{i ∈ S} xᵢ ∂ᵢ f`. -/
def smoothBlockEuler (S : Finset (Fin n)) (f : EuclideanPoint n → EuclideanCliffordAlgebra n) :
    EuclideanPoint n → EuclideanCliffordAlgebra n :=
  fun x => ∑ i ∈ S, x i • smoothPartial i f x

/-- Multiplication by `x_S = ∑_{i ∈ S} eᵢ xᵢ` on functions. -/
def smoothBlockPosition (S : Finset (Fin n))
    (f : EuclideanPoint n → EuclideanCliffordAlgebra n) :
    EuclideanPoint n → EuclideanCliffordAlgebra n :=
  fun x => ∑ i ∈ S, x i • (euclideanCliffordGenerator i * f x)

/-- **The spherical Dirac operator of a block on functions**, `Γ_S f = −x_S ∂_{x_S} f − E_S f`
([DSS92, II.2.1, p. 230]: `Γ_{ω_j}`), the one-block form of `smoothAngular`. -/
def smoothBlockAngular (S : Finset (Fin n))
    (f : EuclideanPoint n → EuclideanCliffordAlgebra n) :
    EuclideanPoint n → EuclideanCliffordAlgebra n :=
  fun x => -smoothBlockPosition S (smoothBlockDirac S f) x - smoothBlockEuler S f x

/-- `∂_{x_S}` on realized polynomials is the polynomial `blockDirac`. -/
theorem smoothBlockDirac_cliffordPolynomialRealize (S : Finset (Fin n))
    (P : CliffordPolynomial n) :
    smoothBlockDirac S (cliffordPolynomialRealize n P) =
      cliffordPolynomialRealize n (blockDirac S P) := by
  funext x
  simp [smoothBlockDirac, blockDirac_apply, map_sum, Finset.sum_apply,
    cliffordPolynomialRealize_clifford_smul, smoothPartial_cliffordPolynomialRealize]

/-- `E_S` on realized polynomials is the polynomial `blockEuler`. -/
theorem smoothBlockEuler_cliffordPolynomialRealize (S : Finset (Fin n))
    (P : CliffordPolynomial n) :
    smoothBlockEuler S (cliffordPolynomialRealize n P) =
      cliffordPolynomialRealize n (blockEuler S P) := by
  funext x
  simp [smoothBlockEuler, blockEuler_apply, map_sum, Finset.sum_apply,
    cliffordPolynomialRealize_polynomialCoordinateMultiplication,
    smoothPartial_cliffordPolynomialRealize]

/-- `x_S` on realized polynomials is the polynomial `blockPosition`. -/
theorem smoothBlockPosition_cliffordPolynomialRealize (S : Finset (Fin n))
    (P : CliffordPolynomial n) :
    smoothBlockPosition S (cliffordPolynomialRealize n P) =
      cliffordPolynomialRealize n (blockPosition S P) := by
  funext x
  simp [smoothBlockPosition, blockPosition_apply, map_sum, Finset.sum_apply,
    cliffordPolynomialRealize_clifford_smul,
    cliffordPolynomialRealize_polynomialCoordinateMultiplication]

/-- **`Γ_S` on realized polynomials is the polynomial `blockAngular`.** -/
theorem smoothBlockAngular_cliffordPolynomialRealize (S : Finset (Fin n))
    (P : CliffordPolynomial n) :
    smoothBlockAngular S (cliffordPolynomialRealize n P) =
      cliffordPolynomialRealize n (blockAngular S P) := by
  funext x
  simp only [smoothBlockAngular, smoothBlockDirac_cliffordPolynomialRealize,
    smoothBlockPosition_cliffordPolynomialRealize, smoothBlockEuler_cliffordPolynomialRealize,
    blockAngular, LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.comp_apply, map_sub,
    map_neg, Pi.sub_apply, Pi.neg_apply]

end Smooth

end CliffordAnalysis
