/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Spherical.HodgeDeRhamAction
public import CliffordAnalysis.Spherical.MultivectorSphericalMonogenic

/-!
# Equivariant families of Hodge–de Rham polynomials vanishing at a pole

The uniqueness step behind the irreducibility of the `O(m)`-modules `H^s_k` ([DLS11, Theorem 2],
`Spherical/HodgeDeRhamIrreducibility.lean`): a family `c ↦ T(c)` of elements of `H^s_k`, linear in
`c ∈ Cl_{0,m}` and equivariant for the stabilizer of a pole `e_a` in `Spin(m)`, is determined by
its values at `e_a`. This is the vector-valued counterpart of `eq_zero_of_spinConj_stabilizer`
(`Spherical/MonogenicCommutant.lean`), whose plane recursion it extends.

* `cliffordScalarPair` — the scalar product `⟨a, b⟩ = [ā b]₀ = ∑_S a_S b_S`;
  `bivectorDerivation b j = J`, `J a = ½[e_b e_j, a]`, skew
  (`cliffordScalarPair_bivectorDerivation`) with `J³ = −J` (`bivectorDerivation_three`),
  `J e_S = κ e_{S ∆ {b} ∆ {j}}`, `κ² ≤ 1` (`exists_bivectorDerivation_monomial`), and
 `⟨y, e_b e_j z⟩ = ⟨y, J z⟩` for two `s`-vectors
  (`cliffordScalarPair_bivector_mul`);
* `sum_cliffordScalarPair_bivectorDerivation_le` — **the positivity**: for every linear `G` of
  `Cl_{0,m}`, `∑_S ⟨J G e_S, G J e_S⟩ ≤ ∑_S |J G e_S|²`;
* `polynomialAngularMomentum_eq_of_spinConj_spinRotor_eq` — **infinitesimal equivariance**:
  `L_{ij} T(c) = ½[eᵢ eⱼ, T(c)] − T(J c)` from the equivariance along the rotors;
* `planeCoeff_succ_eq_zero_of_family` — **the recursion along the `(e_a, e_b)`-plane**: the
  coefficients `G_r(c)` of `x_a^{k−r} x_b^r` in `T(c)` vanish with `G_{r−1}`;
* `eq_zero_of_spinConj_equivariant_of_eval_eq_zero` — **the result**, `m ≥ 3`: `T(c)(e_a) = 0` for
  every `c` forces `T = 0`.

## The argument

From `∂ T(c) = 0` at `x_a^{k−r−1} x_b^r` and `L_{bj} T(c) = ½[B_j, T(c)] − T(J_j c)`,
`B_j = e_b e_j`, once
 `G_r = 0`: `(r + 1) G(c) + ∑_{j ≠ a, b} (½(G(c) + B_j G(c) B_j) + B_j G(J_j c)) = 0`,
`G = G_{r+1}`. Pairing with `G(c)` and summing over `c = e_S`, the `j`-th term is
`∑_S (|J_j G e_S|² − ⟨J_j G e_S, G J_j e_S⟩) ≥ 0`: `J_j` is an isometry on the range of `−J_j²`
and maps each `e_S` to at most one `±e_{S'}`. So `∑_S |G e_S|² = 0`. Then `T(c)` vanishes on the
plane, and the stabilizer of `e_a` moves `e_b` to every unit vector orthogonal to `e_a`
(`exists_spinGroup_star_mul_ι_mul_of_fix`); here the vanishing on the plane holds for every `c`,
so `T(c)(x) = s T(s̄ c s)(y) s̄ = 0`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Finset MvPolynomial

open ClassicalAnalysis

namespace CliffordAnalysis

variable {m : ℕ}

local notation "𝔢" => euclideanCliffordGenerator

/-! ## The scalar product `[ā b]₀` and the bivector derivations -/

/-- The scalar product `⟨a, b⟩ = [ā b]₀ = ∑_S a_S b_S` of `Cl_{0,m}`. -/
def cliffordScalarPair (m : ℕ) :
    EuclideanCliffordAlgebra m →ₗ[ℝ] EuclideanCliffordAlgebra m →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun a b => cliffordScalarCoord m (cliffordConj a * b))
    (fun a a' b => by rw [map_add, add_mul, map_add])
    (fun c a b => by rw [map_smul, smul_mul_assoc, map_smul, smul_eq_mul])
    (fun a b b' => by rw [mul_add, map_add])
    (fun c a b => by rw [mul_smul_comm, map_smul, smul_eq_mul])

local notation "⟪" a ", " b "⟫" => cliffordScalarPair m a b

/-- Unfolding the scalar product; true by `rfl`. -/
theorem cliffordScalarPair_apply (a b : EuclideanCliffordAlgebra m) :
    ⟪a, b⟫ = cliffordScalarCoord m (cliffordConj a * b) :=
  rfl

/-- The scalar product is symmetric. -/
private theorem cliffordScalarPair_comm (a b : EuclideanCliffordAlgebra m) : ⟪a, b⟫ = ⟪b, a⟫ :=
  cliffordScalarCoord_cliffordConj_mul_comm a b

/-- `⟨a, a⟩ ≥ 0`. -/
private theorem cliffordScalarPair_self_nonneg (a : EuclideanCliffordAlgebra m) : 0 ≤ ⟪a, a⟫ :=
  cliffordScalarCoord_cliffordConj_mul_self_nonneg a

/-- `⟨a, a⟩ = 0` only for `a = 0`. -/
private theorem cliffordScalarPair_self_eq_zero_iff (a : EuclideanCliffordAlgebra m) :
    ⟪a, a⟫ = 0 ↔ a = 0 :=
  cliffordScalarCoord_cliffordConj_mul_self_eq_zero_iff a

/-- `2⟨a, b⟩ ≤ ⟨a, a⟩ + ⟨b, b⟩`. -/
private theorem two_mul_cliffordScalarPair_le (a b : EuclideanCliffordAlgebra m) :
    2 * ⟪a, b⟫ ≤ ⟪a, a⟫ + ⟪b, b⟫ := by
  have h := cliffordScalarPair_self_nonneg (a - b)
  simp only [map_sub, LinearMap.sub_apply] at h
  rw [cliffordScalarPair_comm b a] at h
  linarith

/-- The scalar part is invariant under the reversion. -/
private theorem cliffordScalarCoord_reverse (a : EuclideanCliffordAlgebra m) :
    cliffordScalarCoord m (CliffordAlgebra.reverse a) = cliffordScalarCoord m a := by
  conv_lhs => rw [← (euclideanCliffordBasis m).sum_repr a]
  conv_rhs => rw [← (euclideanCliffordBasis m).sum_repr a]
  simp only [map_sum, map_smul, euclideanCliffordBasis_eq_monomial,
    reverse_euclideanCliffordMonomial]
  refine sum_congr rfl fun S _ => ?_
  rcases eq_or_ne S ∅ with rfl | hS
  · simp
  · simp [cliffordScalarCoord_euclideanCliffordMonomial, hS]

private theorem bivector_sq_aux {B a : EuclideanCliffordAlgebra m} (hBB : B * B = -1) :
    (1 / 2 : ℝ) • (B * ((1 / 2 : ℝ) • (B * a - a * B)) - (1 / 2 : ℝ) • (B * a - a * B) * B) =
      (-1 / 2 : ℝ) • (a + B * a * B) := by
  simp only [mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul]
  have e1 : B * (B * a) = -a := by rw [← mul_assoc, hBB, neg_one_mul]
  have e2 : a * B * B = -a := by rw [mul_assoc, hBB, mul_neg_one]
  have e3 : B * (a * B) = B * a * B := (mul_assoc _ _ _).symm
  rw [e1, e2, e3]
  module

private theorem bivector_conj_aux {B a : EuclideanCliffordAlgebra m} (hBB : B * B = -1) :
    B * ((1 / 2 : ℝ) • (B * a - a * B)) * B = (1 / 2 : ℝ) • (B * a - a * B) := by
  simp only [mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul]
  rw [show B * (B * a) * B = B * B * a * B by noncomm_ring,
    show B * (a * B) * B = B * a * (B * B) by noncomm_ring, hBB]
  congr 1
  noncomm_ring

section Bivector

variable {b j : Fin m}

/-- **The derivation `J(a) = ½[e_b e_j, a]`**, the infinitesimal rotation in the
`(e_b, e_j)`-plane acting on `Cl_{0,m}` by conjugation. -/
def bivectorDerivation (b j : Fin m) : Module.End ℝ (EuclideanCliffordAlgebra m) :=
  (1 / 2 : ℝ) • (LinearMap.mulLeft ℝ (𝔢 b * 𝔢 j) - LinearMap.mulRight ℝ (𝔢 b * 𝔢 j))

/-- Unfolding `J`; true by `rfl`. -/
theorem bivectorDerivation_apply (a : EuclideanCliffordAlgebra m) :
    bivectorDerivation b j a = (1 / 2 : ℝ) • (𝔢 b * 𝔢 j * a - a * (𝔢 b * 𝔢 j)) :=
  rfl

/-- `J` is skew for `[ā b]₀`. -/
theorem cliffordScalarPair_bivectorDerivation (hbj : b ≠ j) (a a' : EuclideanCliffordAlgebra m) :
    ⟪bivectorDerivation b j a, a'⟫ = -⟪a, bivectorDerivation b j a'⟫ := by
  have hconj : cliffordConj (𝔢 b * 𝔢 j) = -(𝔢 b * 𝔢 j) := by
    rw [cliffordConj_mul, cliffordConj_generator, cliffordConj_generator, neg_mul_neg]
    exact eq_neg_of_add_eq_zero_left (euclideanCliffordGenerator_anticommute (Ne.symm hbj))
  simp only [bivectorDerivation_apply, map_smul, map_sub, LinearMap.smul_apply,
    LinearMap.sub_apply, cliffordScalarPair_apply, smul_eq_mul]
  rw [cliffordConj_mul (𝔢 b * 𝔢 j) a, cliffordConj_mul a (𝔢 b * 𝔢 j), hconj]
  generalize 𝔢 b * 𝔢 j = B
  have h1 : cliffordScalarCoord m (cliffordConj a * -B * a') =
      -cliffordScalarCoord m (cliffordConj a * (B * a')) := by
    rw [mul_neg, neg_mul, map_neg, mul_assoc]
  have h2 : cliffordScalarCoord m (-B * cliffordConj a * a') =
      -cliffordScalarCoord m (cliffordConj a * (a' * B)) := by
    rw [neg_mul, neg_mul, map_neg, mul_assoc, cliffordScalarCoord_mul_comm, mul_assoc]
  rw [h1, h2]
  ring

/-- `J² a = −½(a + B a B)`, `B = e_b e_j`. -/
private theorem bivectorDerivation_bivectorDerivation (hbj : b ≠ j)
    (a : EuclideanCliffordAlgebra m) :
    bivectorDerivation b j (bivectorDerivation b j a) =
      (-1 / 2 : ℝ) • (a + 𝔢 b * 𝔢 j * a * (𝔢 b * 𝔢 j)) := by
  rw [bivectorDerivation_apply, bivectorDerivation_apply]
  exact bivector_sq_aux (planeVar_bivector_sq hbj)

/-- `J³ = −J`. -/
theorem bivectorDerivation_three (hbj : b ≠ j) (a : EuclideanCliffordAlgebra m) :
    bivectorDerivation b j (bivectorDerivation b j (bivectorDerivation b j a)) =
      -bivectorDerivation b j a := by
  rw [bivectorDerivation_bivectorDerivation hbj, bivectorDerivation_apply,
    bivector_conj_aux (planeVar_bivector_sq hbj)]
  module

/-- `⟨J a, a'⟩ = ⟨J a, −J² a'⟩`: `J a` lies in the range of the projection `−J²`. -/
private theorem cliffordScalarPair_bivectorDerivation_eq (hbj : b ≠ j)
    (a a' : EuclideanCliffordAlgebra m) :
    ⟪bivectorDerivation b j a, a'⟫ =
      -⟪bivectorDerivation b j a, bivectorDerivation b j (bivectorDerivation b j a')⟫ := by
  calc ⟪bivectorDerivation b j a, a'⟫
      = -⟪bivectorDerivation b j (bivectorDerivation b j (bivectorDerivation b j a)), a'⟫ := by
        rw [bivectorDerivation_three hbj, map_neg, LinearMap.neg_apply, neg_neg]
    _ = ⟪bivectorDerivation b j (bivectorDerivation b j a), bivectorDerivation b j a'⟫ := by
        rw [cliffordScalarPair_bivectorDerivation hbj, neg_neg]
    _ = _ := cliffordScalarPair_bivectorDerivation hbj _ _

/-- `|J² a|² = |J a|²`. -/
private theorem cliffordScalarPair_bivectorDerivation_sq (hbj : b ≠ j)
    (a : EuclideanCliffordAlgebra m) :
    ⟪bivectorDerivation b j (bivectorDerivation b j a),
        bivectorDerivation b j (bivectorDerivation b j a)⟫ =
      ⟪bivectorDerivation b j a, bivectorDerivation b j a⟫ := by
  rw [cliffordScalarPair_bivectorDerivation hbj, bivectorDerivation_three hbj, map_neg, neg_neg]

/-- **`⟨y, B z⟩ = ⟨y, J z⟩` for two `s`-vectors**: the part `½(B z + z B)` of `B z` has grades
`s ± 2`. -/
theorem cliffordScalarPair_bivector_mul (hbj : b ≠ j) {s : ℕ} {y z : EuclideanCliffordAlgebra m}
    (hy : y ∈ euclideanGrade m s) (hz : z ∈ euclideanGrade m s) :
    ⟪y, 𝔢 b * 𝔢 j * z⟫ = ⟪y, bivectorDerivation b j z⟫ := by
  set B := 𝔢 b * 𝔢 j
  have hrevB : CliffordAlgebra.reverse B = -B := by
    have hjb : 𝔢 j * 𝔢 b = -(𝔢 b * 𝔢 j) :=
      eq_neg_of_add_eq_zero_left (euclideanCliffordGenerator_anticommute (Ne.symm hbj))
    rw [CliffordAlgebra.reverse.map_mul, euclideanCliffordGenerator, euclideanCliffordGenerator,
      CliffordAlgebra.reverse_ι, CliffordAlgebra.reverse_ι]
    exact hjb
  have hy' : cliffordConj y = ((-1 : ℝ) ^ s * (-1 : ℝ) ^ (s * (s - 1) / 2)) • y := by
    rw [cliffordConj_apply, involute_eq_neg_one_pow_smul hy, map_smul,
      reverse_eq_neg_one_pow_smul_of_mem_euclideanGrade hy, smul_smul]
  have hrevz := reverse_eq_neg_one_pow_smul_of_mem_euclideanGrade hz
  have hrevy : CliffordAlgebra.reverse (cliffordConj y) = ((-1 : ℝ) ^ s) • y := by
    rw [cliffordConj_apply, CliffordAlgebra.reverse_reverse, involute_eq_neg_one_pow_smul hy]
  have key : cliffordScalarCoord m (cliffordConj y * (B * z)) =
      -cliffordScalarCoord m (cliffordConj y * (z * B)) := by
    rw [← cliffordScalarCoord_reverse (cliffordConj y * (B * z)), CliffordAlgebra.reverse.map_mul,
      CliffordAlgebra.reverse.map_mul, hrevB, hrevz, hrevy, hy']
    simp only [smul_mul_assoc, mul_smul_comm, neg_mul, mul_neg, map_neg, map_smul, smul_eq_mul]
    rw [cliffordScalarCoord_mul_comm (z * B) y, ← mul_assoc]
  simp only [bivectorDerivation_apply, map_smul, map_sub, cliffordScalarPair_apply, smul_eq_mul]
  rw [key]
  ring

/-- **`J` on a monomial**: `J e_S = κ e_{S ∆ {b} ∆ {j}}` with `κ² ≤ 1`. -/
theorem exists_bivectorDerivation_monomial (S : Finset (Fin m)) :
    ∃ κ : ℝ, κ ^ 2 ≤ 1 ∧ bivectorDerivation b j (euclideanCliffordMonomial m S) =
      κ • euclideanCliffordMonomial m (symmDiff (symmDiff S {b}) {j}) := by
  have hb : 𝔢 b = euclideanCliffordMonomial m {b} := (euclideanCliffordMonomial_singleton b).symm
  have hj : 𝔢 j = euclideanCliffordMonomial m {j} := (euclideanCliffordMonomial_singleton j).symm
  have hset : symmDiff {b} (symmDiff {j} S) = symmDiff (symmDiff S {b}) {j} := by
    ext x
    simp only [mem_symmDiff, mem_singleton]
    tauto
  set α := euclideanMonomialSign {j} S * euclideanMonomialSign {b} (symmDiff {j} S)
  set β := euclideanMonomialSign S {b} * euclideanMonomialSign (symmDiff S {b}) {j}
  have hα : α * α = 1 := by
    rw [show α * α = (euclideanMonomialSign {j} S * euclideanMonomialSign {j} S) *
      (euclideanMonomialSign {b} (symmDiff {j} S) * euclideanMonomialSign {b} (symmDiff {j} S))
      by ring, euclideanMonomialSign_mul_self, euclideanMonomialSign_mul_self, one_mul]
  have hβ : β * β = 1 := by
    rw [show β * β = (euclideanMonomialSign S {b} * euclideanMonomialSign S {b}) *
      (euclideanMonomialSign (symmDiff S {b}) {j} * euclideanMonomialSign (symmDiff S {b}) {j})
      by ring, euclideanMonomialSign_mul_self, euclideanMonomialSign_mul_self, one_mul]
  have hL : 𝔢 b * 𝔢 j * euclideanCliffordMonomial m S =
      α • euclideanCliffordMonomial m (symmDiff (symmDiff S {b}) {j}) := by
    rw [mul_assoc, hb, hj, euclideanCliffordMonomial_mul, mul_smul_comm,
      euclideanCliffordMonomial_mul, smul_smul, hset]


  have hR : euclideanCliffordMonomial m S * (𝔢 b * 𝔢 j) =
      β • euclideanCliffordMonomial m (symmDiff (symmDiff S {b}) {j}) := by
    rw [← mul_assoc, hb, hj, euclideanCliffordMonomial_mul, smul_mul_assoc,
      euclideanCliffordMonomial_mul, smul_smul]
  refine ⟨(1 / 2) * (α - β), ?_, ?_⟩
  · nlinarith [sq_nonneg (α + β)]
  · rw [bivectorDerivation_apply, hL, hR, ← sub_smul, smul_smul]

/-- **The cross term of the recursion is dominated**: for a linear `G` of `Cl_{0,m}`,
`∑_S ⟨J G e_S, G J e_S⟩ ≤ ∑_S |J G e_S|²`, `J = ½[e_b e_j, ·]`. The point is `J³ = −J`, so that
`J` is an isometry on the range of the projection `−J²`, and `J e_S = κ e_{S ∆ {b, j}}` with
`|κ| ≤ 1`. -/
theorem sum_cliffordScalarPair_bivectorDerivation_le (hbj : b ≠ j)
    (G : EuclideanCliffordAlgebra m →ₗ[ℝ] EuclideanCliffordAlgebra m) :
    ∑ S : Finset (Fin m), ⟪bivectorDerivation b j (G (euclideanCliffordMonomial m S)),
        G (bivectorDerivation b j (euclideanCliffordMonomial m S))⟫ ≤
      ∑ S : Finset (Fin m), ⟪bivectorDerivation b j (G (euclideanCliffordMonomial m S)),
        bivectorDerivation b j (G (euclideanCliffordMonomial m S))⟫ := by
  set J := bivectorDerivation b j
  set f : Finset (Fin m) → Finset (Fin m) := fun S => symmDiff (symmDiff S {b}) {j}
  have hf : Function.Involutive f := fun S => by
    ext x
    simp only [f, mem_symmDiff, mem_singleton]
    tauto
  set q : Finset (Fin m) → ℝ := fun S => ⟪J (G (euclideanCliffordMonomial m S)),
    J (G (euclideanCliffordMonomial m S))⟫
  have hterm : ∀ S, ⟪J (G (euclideanCliffordMonomial m S)),
      G (J (euclideanCliffordMonomial m S))⟫ ≤ (1 / 2) * q S + (1 / 2) * q (f S) := by
    intro S
    obtain ⟨κ, hκ, hJ⟩ := exists_bivectorDerivation_monomial (b := b) (j := j) S
    set w := G (J (euclideanCliffordMonomial m S))
    have hw : J (J w) = κ • J (J (G (euclideanCliffordMonomial m (f S)))) := by
      simp only [w]
      rw [show J (euclideanCliffordMonomial m S) = _ from hJ, map_smul, map_smul, map_smul]
    rw [cliffordScalarPair_bivectorDerivation_eq hbj]
    have h2 := two_mul_cliffordScalarPair_le (J (G (euclideanCliffordMonomial m S))) (-J (J w))
    have h3 : ⟪-J (J w), -J (J w)⟫ = κ ^ 2 * q (f S) := by
      simp only [map_neg, LinearMap.neg_apply, neg_neg]
      rw [hw]
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
      rw [cliffordScalarPair_bivectorDerivation_sq hbj]
      ring


    have h4 : 0 ≤ q (f S) := cliffordScalarPair_self_nonneg _
    rw [map_neg] at h2
    have h5 : κ ^ 2 * q (f S) ≤ q (f S) := by nlinarith
    linarith
  calc _ ≤ ∑ S, ((1 / 2) * q S + (1 / 2) * q (f S)) := sum_le_sum fun S _ => hterm S
    _ = ∑ S, q S := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum,
        show ∑ S, q (f S) = ∑ S, q S from Equiv.sum_comp (hf.toPerm f) q]
      ring

end Bivector

/-! ## Infinitesimal equivariance along a rotor -/

/-- **Infinitesimal equivariance**: if the conjugation action of the rotors
`s(t) = cos(t/2) + sin(t/2) eᵢ eⱼ` on `F` is `cos²(t/2) F₁ + sin(t/2) cos(t/2) F₂ + sin²(t/2) F₃`,
then `L_{ij} F = ½[eᵢ eⱼ, F] − ½ F₂`; for `F₂ = 0` this is
`polynomialAngularMomentum_eq_of_spinConj_spinRotor`. -/
theorem polynomialAngularMomentum_eq_of_spinConj_spinRotor_eq {i j : Fin m} (hij : i ≠ j)
    {F F₁ F₂ F₃ : CliffordPolynomial m}
    (h : ∀ t, spinConj (spinRotor hij t) F = (Real.cos (t / 2) ^ 2) • F₁ +
      (Real.sin (t / 2) * Real.cos (t / 2)) • F₂ + (Real.sin (t / 2) ^ 2) • F₃) :
    polynomialAngularMomentum i j F =
      (1 / 2 : ℝ) • ((𝔢 i * 𝔢 j) • F - polynomialRightMul (𝔢 i * 𝔢 j) F) - (1 / 2 : ℝ) • F₂ := by
  apply cliffordPolynomialRealize_injective m
  funext x
  set B := 𝔢 i * 𝔢 j with hB
  set MR := cliffordCoordinateMap (LinearMap.mulRight ℝ B)
  set A : ℝ → EuclideanCliffordCoordinates m := fun t =>
    cliffordCoordinates (cliffordPolynomialRealize m (spinActionLinear (spinRotor hij t) F)) x
  set c₁ := cliffordCoordinates (cliffordPolynomialRealize m F₁) x
  set c₂ := cliffordCoordinates (cliffordPolynomialRealize m F₂) x
  set c₃ := cliffordCoordinates (cliffordPolynomialRealize m F₃) x
  have hA := hasDerivAt_spinAction_spinRotor hij F x
  have hc : HasDerivAt (fun t : ℝ => Real.cos (t / 2)) 0 0 :=
    ((hasDerivAt_id' (0 : ℝ)).div_const 2).cos.congr_deriv (by simp)
  have hS : HasDerivAt (fun t : ℝ => Real.sin (t / 2)) (1 / 2) 0 :=
    ((hasDerivAt_id' (0 : ℝ)).div_const 2).sin.congr_deriv (by simp)
  have hf := (hc.smul hA).sub (hS.smul (MR.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hA))
  have hfun : (fun t => Real.cos (t / 2) • A t - Real.sin (t / 2) • MR (A t)) =
      fun t => (Real.cos (t / 2) ^ 2) • c₁ + (Real.sin (t / 2) * Real.cos (t / 2)) • c₂ +
        (Real.sin (t / 2) ^ 2) • c₃ := by
    funext t
    have hL : Real.cos (t / 2) • A t - Real.sin (t / 2) • MR (A t) =
        cliffordCoordinates (cliffordPolynomialRealize m (spinConj (spinRotor hij t) F)) x := by
      simp only [A, MR, spinConj, LinearMap.comp_apply,
        cliffordPolynomialRealize_polynomialRightMul, star_coe_spinRotor, cliffordCoordinates_apply]
      rw [cliffordCoordinateMap_apply, LinearMap.mulRight_apply, mul_sub, mul_smul_comm, mul_one,
        mul_smul_comm, map_sub, map_smul, map_smul]
    rw [hL, h t]
    simp only [c₁, c₂, c₃, map_add, map_smul, Pi.add_apply, Pi.smul_apply,
      cliffordCoordinates_apply]
  have hg : HasDerivAt (fun t => (Real.cos (t / 2) ^ 2) • c₁ +
      (Real.sin (t / 2) * Real.cos (t / 2)) • c₂ + (Real.sin (t / 2) ^ 2) • c₃)
      ((1 / 2 : ℝ) • c₂) 0 := by
    have h1 := (hc.pow 2).smul_const c₁
    have h2 := (hS.mul hc).smul_const c₂
    have h3 := (hS.pow 2).smul_const c₃
    refine ((h1.add h2).add h3).congr_deriv ?_
    simp
  have hf' : HasDerivAt (fun t => Real.cos (t / 2) • A t - Real.sin (t / 2) • MR (A t)) _ 0 := hf
  rw [hfun] at hf'
  have h0 := hf'.unique hg
  have hA0 : A 0 = cliffordCoordinates (cliffordPolynomialRealize m F) x := by
    simp only [A, spinActionLinear_apply, cliffordPolynomialRealize_clifford_smul,
      cliffordPolynomialRealize_cliffordLinearSubst, linearSubstMap_spinMatrix_spinRotor,
      planeRotation_zero, coe_spinRotor, zero_div, Real.cos_zero, Real.sin_zero, one_smul,
      zero_smul, add_zero]
  have hcomp : (⇑MR ∘ fun t => cliffordCoordinates (cliffordPolynomialRealize m
      (spinActionLinear (spinRotor hij t) F)) x) 0 = MR (A 0) := rfl
  rw [hcomp, hA0] at h0
  simp only [zero_div, Real.cos_zero, Real.sin_zero, zero_smul, one_smul, add_zero,
    zero_add] at h0
  have h1 : cliffordCoordinates (cliffordPolynomialRealize m (polynomialSpinGenerator i j F)) x =
      (1 / 2 : ℝ) • MR (cliffordCoordinates (cliffordPolynomialRealize m F) x) +
        (1 / 2 : ℝ) • c₂ := by
    rw [← h0]
    abel
  simp only [MR, c₂, cliffordCoordinates_apply, cliffordCoordinateMap_apply,
    LinearMap.mulRight_apply, ← map_smul, ← map_add] at h1
  have h2 := (euclideanCliffordCoordinateEquiv m).injective h1
  rw [polynomialSpinGenerator, map_add, map_neg, map_smul, Pi.add_apply, Pi.neg_apply,
    Pi.smul_apply, cliffordPolynomialRealize_clifford_smul, Pi.smul_apply, smul_eq_mul] at h2
  simp only [cliffordPolynomialRealize_clifford_smul, map_sub, map_smul, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, cliffordPolynomialRealize_polynomialRightMul]
  linear_combination (norm := module) -h2


/-- The rotor conjugation: `s(t) c s̄(t) = cos²(t/2) c + sin(t/2) cos(t/2) (B c − c B) −
sin²(t/2) B c B`, `B = eᵢ eⱼ`. -/
theorem spinRotor_mul_mul_star {i j : Fin m} (hij : i ≠ j) (t : ℝ)
    (c : EuclideanCliffordAlgebra m) :
    (spinRotor hij t : EuclideanCliffordAlgebra m) * c *
        star (spinRotor hij t : EuclideanCliffordAlgebra m) =
      (Real.cos (t / 2) ^ 2) • c +
        (Real.sin (t / 2) * Real.cos (t / 2)) • (𝔢 i * 𝔢 j * c - c * (𝔢 i * 𝔢 j)) +
          (Real.sin (t / 2) ^ 2) • -(𝔢 i * 𝔢 j * c * (𝔢 i * 𝔢 j)) := by
  rw [star_coe_spinRotor, coe_spinRotor]
  simp only [add_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, ← mul_assoc]
  module

/-! ## The recursion along the plane, for an equivariant family -/

/-- A coefficient of a `Cl^s_m`-valued polynomial is an `s`-vector. -/
private theorem cliffordCoeffMap_mem_euclideanGrade (φ : MvPolynomial (Fin m) ℝ →ₗ[ℝ] ℝ) {s : ℕ}
    {P : CliffordPolynomial m} (hP : P ∈ gradePolynomials m s) :
    cliffordCoeffMap φ P ∈ euclideanGrade m s := by
  have h : ∀ (L : EuclideanCliffordAlgebra m →ₗ[ℝ] EuclideanCliffordAlgebra m)
      (Q : CliffordPolynomial m),
        cliffordCoeffMap φ (polyCoeffMap L Q) = L (cliffordCoeffMap φ Q) := by
    intro L Q
    induction Q using TensorProduct.inductionOn with
    | tmul a p =>
      change cliffordCoeffMap φ (CliffordPolynomial.tmul (L a) p) =
        L (cliffordCoeffMap φ (CliffordPolynomial.tmul a p))
      rw [cliffordCoeffMap_tmul, cliffordCoeffMap_tmul, map_smul]
    | add Q Q' hQ hQ' => rw [map_add, map_add, hQ, hQ', map_add, map_add]
  rw [gradePolynomials, mem_coordFilterPolynomials] at hP
  rw [← hP, h, ← gradeProj_eq_cliffordCoordFilter]
  exact gradeProj_mem s _

/-- `⟨e_b u, e_b v⟩ = ⟨u, v⟩`. -/
private theorem cliffordScalarPair_generator_mul (b : Fin m) (u v : EuclideanCliffordAlgebra m) :
    ⟪𝔢 b * u, 𝔢 b * v⟫ = ⟪u, v⟫ := by
  rw [cliffordScalarPair_apply, cliffordScalarPair_apply, cliffordConj_mul, cliffordConj_generator,
    show cliffordConj u * -𝔢 b * (𝔢 b * v) = -(cliffordConj u * (𝔢 b * 𝔢 b) * v) by noncomm_ring,
    euclideanCliffordGenerator_sq]
  simp

/-- `⟨e_b u, e_i v⟩ = −⟨u, e_b e_i v⟩`. -/
private theorem cliffordScalarPair_generator_mul_generator (b i : Fin m)
    (u v : EuclideanCliffordAlgebra m) :
    ⟪𝔢 b * u, 𝔢 i * v⟫ = -⟪u, 𝔢 b * 𝔢 i * v⟫ := by
  rw [cliffordScalarPair_apply, cliffordScalarPair_apply, cliffordConj_mul, cliffordConj_generator,
    show cliffordConj u * -𝔢 b * (𝔢 i * v) = -(cliffordConj u * (𝔢 b * 𝔢 i * v)) by noncomm_ring,
    map_neg]

/-- `B (J y) = J² y`, `B = e_b e_j`. -/
private theorem bivector_mul_bivectorDerivation {b j : Fin m} (hbj : b ≠ j)
    (y : EuclideanCliffordAlgebra m) :

    𝔢 b * 𝔢 j * bivectorDerivation b j y = bivectorDerivation b j (bivectorDerivation b j y) := by
  have hBB := planeVar_bivector_sq hbj
  rw [bivectorDerivation_bivectorDerivation hbj, bivectorDerivation_apply]
  generalize 𝔢 b * 𝔢 j = B at hBB ⊢
  rw [mul_smul_comm, mul_sub, ← mul_assoc, hBB, ← mul_assoc, neg_one_mul]
  module

/-- **The recursion along the plane for an equivariant family**: let `T` map `Cl_{0,m}` linearly
into `H^s_k` with `L_{bj} T(c) = ½[e_b e_j, T(c)] − T(J_{bj} c)` for `j ∉ {a, b}`. If the
coefficients of `x_a^{k−r} x_b^r` in all `T(c)` vanish, so do those of `x_a^{k−r−1} x_b^{r+1}`. -/
theorem planeCoeff_succ_eq_zero_of_family {a b : Fin m} (hab : a ≠ b) {s k r : ℕ}
    (hr : r + 1 ≤ k) (T : EuclideanCliffordAlgebra m →ₗ[ℝ] CliffordPolynomial m)
    (hT : ∀ c, T c ∈ hodgeDeRhamSubmodule m s k)
    (hL : ∀ j, j ≠ a → j ≠ b → ∀ c, polynomialAngularMomentum b j (T c) =
      (1 / 2 : ℝ) • ((𝔢 b * 𝔢 j) • T c - polynomialRightMul (𝔢 b * 𝔢 j) (T c)) -
        T (bivectorDerivation b j c))
    (hG : ∀ c, planeCoeff a b k r (T c) = 0) (c : EuclideanCliffordAlgebra m) :
    planeCoeff a b k (r + 1) (T c) = 0 := by
  classical
  set ν : Fin m →₀ ℕ := Finsupp.single a (k - (r + 1)) + Finsupp.single b r with hνdef
  set G : EuclideanCliffordAlgebra m →ₗ[ℝ] EuclideanCliffordAlgebra m :=
    cliffordCoeffMap (lcoeff ℝ (planeExponent a b k (r + 1))) ∘ₗ T with hGdef
  have hGc : ∀ c, planeCoeff a b k (r + 1) (T c) = G c := fun c => rfl
  have hgrade : ∀ c, G c ∈ euclideanGrade m s := fun c =>
    cliffordCoeffMap_mem_euclideanGrade _ (hT c).2
  have hterm : ∀ c i, cliffordCoeffMap (lcoeff ℝ ν) (polynomialPartialDerivative i (T c)) =
      if i = a then 0 else if i = b then ((r + 1 : ℕ) : ℝ) • G c
        else bivectorDerivation b i (G c) - G (bivectorDerivation b i c) := by
    intro c i
    rw [cliffordCoeffMap_polynomialPartialDerivative, lcoeff_comp_pderiv,
      cliffordCoeffMap_smul_left]
    split_ifs with hia hib
    · subst hia
      have e : ν + Finsupp.single i 1 = planeExponent i b k r := by
        ext l
        simp only [ν, planeExponent, Finsupp.add_apply, Finsupp.single_apply]
        split_ifs <;> omega
      rw [e]
      change _ • planeCoeff i b k r (T c) = 0
      rw [hG, smul_zero]
    · subst hib
      have hν : ν i = r := by simp [ν, hab]
      have e : ν + Finsupp.single i 1 = planeExponent a i k (r + 1) := by
        ext l
        simp only [ν, planeExponent, Finsupp.add_apply, Finsupp.single_apply]
        split_ifs <;> omega
      rw [hν, e]
      rfl
    · have hν : ν i = 0 := by simp [ν, Ne.symm hia, Ne.symm hib]
      have hμb : planeExponent a b k (r + 1) b ≠ 0 := by
        simp [planeExponent, hab]
      have hμi : planeExponent a b k (r + 1) i = 0 := by
        simp [planeExponent, Ne.symm hia, Ne.symm hib]
      have key := congrArg (cliffordCoeffMap (lcoeff ℝ (planeExponent a b k (r + 1))))
        (hL i hia hib c)
      rw [cliffordCoeffMap_polynomialAngularMomentum, lcoeff_comp_scalarAngularMomentum hμb hμi,
        map_sub, map_smul, map_sub, cliffordCoeffMap_smul, cliffordCoeffMap_polynomialRightMul]
        at key
      have e : ν + Finsupp.single i 1 =
          planeExponent a b k (r + 1) - Finsupp.single b 1 + Finsupp.single i 1 := by
        ext l
        simp only [ν, planeExponent, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
        split_ifs <;> omega
      rw [hν, e, key, zero_add, Nat.cast_one, one_smul, bivectorDerivation_apply]
      rfl
  -- the pairing of the Dirac equation with `e_b G(c)`
  set Q : Fin m → EuclideanCliffordAlgebra m → ℝ := fun i c =>
    ⟪𝔢 b * G c, 𝔢 i * cliffordCoeffMap (lcoeff ℝ ν) (polynomialPartialDerivative i (T c))⟫
  have hsum : ∀ c, ∑ i, Q i c = 0 := fun c => by
    have hD : polynomialDirac (T c) = 0 := ((mem_homogeneousMonogenicSubmodule _).1 (hT c).1).2
    have hDc := congrArg (cliffordCoeffMap (lcoeff ℝ ν)) hD
    rw [polynomialDirac_eq_sum_generator, map_sum, map_zero] at hDc
    simp only [cliffordCoeffMap_smul] at hDc
    simp only [Q, ← map_sum, hDc, map_zero]
  have hQa : ∀ c, Q a c = 0 := fun c => by simp [Q, hterm]
  have hQb : ∀ c, Q b c = ((r + 1 : ℕ) : ℝ) * ⟪G c, G c⟫ := fun c => by
    simp only [Q, hterm, Ne.symm hab, ↓reduceIte, map_smul,

      cliffordScalarPair_generator_mul, smul_eq_mul]
  have hQi : ∀ i, i ≠ a → i ≠ b → ∀ c, Q i c =
      ⟪bivectorDerivation b i (G c), bivectorDerivation b i (G c)⟫ -
        ⟪bivectorDerivation b i (G c), G (bivectorDerivation b i c)⟫ := fun i hia hib c => by
    have hbi : b ≠ i := Ne.symm hib
    simp only [Q, hterm, hia, hib, ↓reduceIte]
    rw [cliffordScalarPair_generator_mul_generator, mul_sub, map_sub,
      bivector_mul_bivectorDerivation hbi,
      cliffordScalarPair_bivector_mul hbi (hgrade c) (hgrade _)]
    have hsk : ∀ x, ⟪G c, bivectorDerivation b i x⟫ = -⟪bivectorDerivation b i (G c), x⟫ :=
      fun x => by rw [cliffordScalarPair_bivectorDerivation hbi, neg_neg]
    rw [hsk, hsk]
    ring

  -- sum over the monomial basis
  have htot : ∑ i, ∑ S : Finset (Fin m), Q i (euclideanCliffordMonomial m S) = 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun S _ => hsum _
  have hnonneg : ∀ i, 0 ≤ ∑ S : Finset (Fin m), Q i (euclideanCliffordMonomial m S) := by
    intro i
    by_cases hia : i = a
    · subst hia; simp [hQa]
    by_cases hib : i = b
    · subst hib
      simp only [hQb]
      exact Finset.sum_nonneg fun S _ =>
        mul_nonneg (Nat.cast_nonneg _) (cliffordScalarPair_self_nonneg _)
    · simp only [hQi i hia hib, Finset.sum_sub_distrib]
      exact sub_nonneg.2 (sum_cliffordScalarPair_bivectorDerivation_le (Ne.symm hib) G)
  have hb0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hnonneg i).1 htot b (mem_univ b)
  simp only [hQb] at hb0
  have hS : ∀ S : Finset (Fin m), G (euclideanCliffordMonomial m S) = 0 := by
    intro S
    have h := (Finset.sum_eq_zero_iff_of_nonneg fun S _ => mul_nonneg (Nat.cast_nonneg _)
      (cliffordScalarPair_self_nonneg (G (euclideanCliffordMonomial m S)))).1 hb0 S (mem_univ S)
    have hpos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
    exact (cliffordScalarPair_self_eq_zero_iff _).1 ((mul_eq_zero.1 h).resolve_left hpos.ne')
  have hG0 : G = 0 := (euclideanCliffordBasis m).ext fun S => by
    rw [euclideanCliffordBasis_eq_monomial, hS, LinearMap.zero_apply]
  rw [hGc, hG0, LinearMap.zero_apply]

local notation "ιₘ" => CliffordAlgebra.ι (euclideanQuadraticForm m)

/-- **An equivariant family of Hodge–de Rham polynomials vanishing at the pole vanishes**, `m ≥ 3`:
let `T : Cl_{0,m} → H^s_k` be linear with `s T(c)(s̄ x s) s̄ = T(s c s̄)` for every `s ∈ Spin(m)`
fixing `e_a`. If every `T(c)` vanishes at `e_a`, then `T = 0`.

The coefficients `G_r(c)` of `x_a^{k−r} x_b^r` in `T(c)` satisfy, from `∂ T(c) = 0` and the
infinitesimal equivariance `L_{bj} T(c) = ½[e_b e_j, T(c)] − T(J_{bj} c)`,
`(r + 1) G_{r+1} + ∑_j (−J_j² G_{r+1} + J_j G_{r+1} J_j) = 0` once `G_r = 0`; the operator is
positive (`sum_cliffordScalarPair_bivectorDerivation_le`), so `G_{r+1} = 0`
(`planeCoeff_succ_eq_zero_of_family`). Then `T(c)` vanishes on the `(e_a, e_b)`-plane, which the
stabilizer of `e_a` carries onto `ℝ^m` (`exists_spinGroup_star_mul_ι_mul_of_fix`). -/
theorem eq_zero_of_spinConj_equivariant_of_eval_eq_zero (hm : 3 ≤ m) {a : Fin m} {s k : ℕ}
    (T : EuclideanCliffordAlgebra m →ₗ[ℝ] CliffordPolynomial m)
    (hT : ∀ c, T c ∈ hodgeDeRhamSubmodule m s k)
    (hK : ∀ t : spinGroup (euclideanQuadraticForm m),
      linearSubstMap (spinMatrix t) (standardBasisVector a) = standardBasisVector a →
        ∀ c, spinConj t (T c) =
          T ((t : EuclideanCliffordAlgebra m) * c * star (t : EuclideanCliffordAlgebra m)))
    (h0 : ∀ c, cliffordPolynomialRealize m (T c) (standardBasisVector a) = 0)
    (c : EuclideanCliffordAlgebra m) : T c = 0 := by
  classical
  obtain ⟨b, hba⟩ : ∃ b : Fin m, b ≠ a :=
    Fintype.exists_ne_of_one_lt_card (by rw [Fintype.card_fin]; omega) a
  have hab : a ≠ b := Ne.symm hba
  obtain ⟨d, hda, hdb⟩ : ∃ d : Fin m, d ≠ a ∧ d ≠ b := by
    by_contra hcon
    simp only [not_exists, not_and, not_not] at hcon
    have hsub : (Finset.univ : Finset (Fin m)) ⊆ {a, b} := fun d _ => by
      by_cases h : d = a
      · simp [h]
      · simp [hcon d h]
    have := Finset.card_le_card hsub
    rw [Finset.card_univ, Fintype.card_fin, Finset.card_pair hab] at this
    omega
  have hhom : ∀ c, T c ∈ homogeneousCliffordSubmodule m k := fun c =>
    ((mem_homogeneousMonogenicSubmodule _).1 (hT c).1).1
  have hfixrot : ∀ i j (hij : i ≠ j), i ≠ a → j ≠ a → ∀ t,
      linearSubstMap (spinMatrix (spinRotor hij t)) (standardBasisVector a) =
        standardBasisVector a := by
    intro i j hij hi hj t
    rw [linearSubstMap_spinMatrix_spinRotor]
    simp [planeRotation, standardBasisVector, Ne.symm hi, Ne.symm hj]
  have hL : ∀ j, j ≠ a → j ≠ b → ∀ c, polynomialAngularMomentum b j (T c) =
      (1 / 2 : ℝ) • ((𝔢 b * 𝔢 j) • T c - polynomialRightMul (𝔢 b * 𝔢 j) (T c)) -
        T (bivectorDerivation b j c) := by
    intro j hja hjb c
    have hbj : b ≠ j := Ne.symm hjb
    rw [polynomialAngularMomentum_eq_of_spinConj_spinRotor_eq hbj (F₁ := T c)
      (F₂ := T (𝔢 b * 𝔢 j * c - c * (𝔢 b * 𝔢 j))) (F₃ := T (-(𝔢 b * 𝔢 j * c * (𝔢 b * 𝔢 j))))
      fun t => by
        rw [hK _ (hfixrot b j hbj hba hja t), spinRotor_mul_mul_star, map_add, map_add, map_smul,
          map_smul, map_smul],
      bivectorDerivation_apply, map_smul]
  have hP : ∀ r, r ≤ k → ∀ c, planeCoeff a b k r (T c) = 0 := by
    intro r
    induction r with
    | zero =>
      intro _ c
      have h := cliffordPolynomialRealize_smul_standardBasisVector hab (hhom c) 1
      rw [one_smul, one_pow, one_smul, h0] at h
      exact h.symm
    | succ r ih =>
      intro hr c
      exact planeCoeff_succ_eq_zero_of_family hab hr T hT hL (ih (by omega)) c
  have hzero : ∀ c, ∀ x : EuclideanPoint m, (∀ j, j ≠ a → j ≠ b → x j = 0) →
      cliffordPolynomialRealize m (T c) x = 0 := fun c x hx => by
    rw [cliffordPolynomialRealize_eq_sum_planeCoeff hab (hhom c) hx]
    exact Finset.sum_eq_zero fun r hr => by
      rw [hP r (Nat.lt_succ_iff.1 (Finset.mem_range.1 hr)) c, smul_zero]
  apply cliffordPolynomialRealize_injective m
  funext x
  rw [map_zero, Pi.zero_apply]
  set x' : Fin m → ℝ := Function.update x a 0 with hx'
  set ρ := Real.sqrt (∑ k, x' k ^ 2) with hρ
  by_cases hρ0 : ρ = 0
  · have hx'0 : ∀ j, x' j = 0 := by
      have hs : ∑ k, x' k ^ 2 = 0 := by
        rw [hρ] at hρ0
        exact (Real.sqrt_eq_zero (Finset.sum_nonneg fun k _ => sq_nonneg _)).1 hρ0
      intro j
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg (x' k)).1 hs j (Finset.mem_univ j))
    exact hzero c x fun j hja _ => by
      have := hx'0 j
      rwa [hx', Function.update_of_ne hja] at this
  · set w : Fin m → ℝ := ρ⁻¹ • x' with hwdef
    have hw : ∑ k, w k ^ 2 = 1 := by
      have hρρ : ρ ^ 2 = ∑ k, x' k ^ 2 :=
        Real.sq_sqrt (Finset.sum_nonneg fun k _ => sq_nonneg _)
      simp only [hwdef, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, ← hρρ]
      field_simp
    have hwa : w a = 0 := by simp [hwdef, hx']
    obtain ⟨t, ht1, ht2⟩ := exists_spinGroup_star_mul_ι_mul_of_fix hab hda hdb hw hwa
    set y : EuclideanPoint m := x a • standardBasisVector a + ρ • standardBasisVector b with hydef
    have hxy : x = x a • standardBasisVector a + ρ • w := by
      funext l
      by_cases hl : l = a
      · subst hl; simp [hwdef, hx', standardBasisVector]
      · simp [hwdef, hx', standardBasisVector, hl, mul_inv_cancel_left₀ hρ0]
    have hy : star (t : EuclideanCliffordAlgebra m) * ιₘ y * t = ιₘ x := by
      rw [hydef, map_add, map_smul, map_smul, mul_add, add_mul, mul_smul_comm, mul_smul_comm,
        smul_mul_assoc, smul_mul_assoc, ht1, ht2, ← map_smul, ← map_smul, ← map_add, ← hxy]
    have hLy := linearSubstMap_spinMatrix_eq hy
    have hfix := linearSubstMap_spinMatrix_eq ht2
    have h := congrArg (fun P => cliffordPolynomialRealize m P y) (hK t hfix c)
    simp only [cliffordPolynomialRealize_spinConj, hLy] at h
    rw [hzero _ y fun j hja hjb => by
      simp [hydef, standardBasisVector, Ne.symm hja, Ne.symm hjb]] at h
    have htt : star (t : EuclideanCliffordAlgebra m) * t = 1 := spinGroup.coe_star_mul_self t
    calc cliffordPolynomialRealize m (T c) x
        = star (t : EuclideanCliffordAlgebra m) * ((t : EuclideanCliffordAlgebra m) *
            cliffordPolynomialRealize m (T c) x * star (t : EuclideanCliffordAlgebra m)) * t := by
          rw [show star (t : EuclideanCliffordAlgebra m) * ((t : EuclideanCliffordAlgebra m) *
            cliffordPolynomialRealize m (T c) x * star (t : EuclideanCliffordAlgebra m)) * t =
            (star (t : EuclideanCliffordAlgebra m) * t) * cliffordPolynomialRealize m (T c) x *
              (star (t : EuclideanCliffordAlgebra m) * t) by noncomm_ring, htt, one_mul, mul_one]
      _ = 0 := by rw [h, mul_zero, zero_mul]

end CliffordAnalysis
