/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Forms.Coordinate

/-!
# From the Euler operator to the Poincaré lemma, for polynomial forms

[BDS05, §6].  The polynomial forms `Φ` (`Finset (Fin n) → MvPolynomial (Fin n) ℝ`, the calculus
`polyCalculus n`) split into the spaces `Φ_k^r` of `r`-forms with coefficients homogeneous of
degree `k` (`IsPolyFormComponent`, `formComponent`, `eq_sum_formComponent`), and `Φ_k^r` is an
eigenspace of `𝓛_E = E⌋d + dE⌋` for the eigenvalue `k + r` (`lieEuler_of_component`) and of
`𝓛*_E = E⌉d* + d*E⌉` for `k + n − r` (`lieEulerStar_of_component`).  On coefficients:
`(𝓛_E φ)_A` multiplies the coefficient of `x^α` in `φ_A` by `|α| + #A`
(`coeff_lieEuler_apply`), so

* `lieEulerInv` — `𝓛_E^{−1}`, dividing that coefficient by `|α| + #A` (and `0` where it vanishes,
  the constant scalar part): `𝓛_E^{−1}𝓛_E φ = 𝓛_E𝓛_E^{−1} φ = φ` for `φ` without scalar part
  (`lieEulerInv_lieEuler`, `lieEuler_lieEulerInv`), `𝓛_E^{−1} d = d 𝓛_E^{−1}`,
  `𝓛_E^{−1} E⌋ = E⌋ 𝓛_E^{−1}` (`lieEulerInv_d`, `lieEulerInv_eulerContract`);
* `eq_lieEulerInv_add` — `φ = 𝓛_E^{−1}E⌋dφ + d𝓛_E^{−1}E⌋φ`, and `eq_d_lieEulerInv_of_closed` —
  **the Poincaré lemma for closed polynomial forms**, `φ = d(𝓛_E^{−1}E⌋φ) = d(E⌋𝓛_E^{−1}φ)`;
* the same for `𝓛*_E`, `d*` and `E⌉`, dividing by `|α| + n − #A` (`lieEulerStarInv`,
  `eq_dStar_lieEulerStarInv_of_coclosed`), the forms without constant `n`-form part, and
  `not_forall_eq_lieEulerStarInv_add_printed`: without that condition the inversion formula fails.
* `eulerContract_add_eulerInflate_ne_printed`, `inflation_ne_printed` — two entries of the
  completed table of [BDS05, §4, p. 21] as printed fail.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Finset MvPolynomial

namespace ClassicalAnalysis

variable {n : ℕ}

/-- The calculus of the polynomial forms on `ℝⁿ`. -/
abbrev polyCalculus (n : ℕ) :
    FormCalculus (Module.End ℝ (Finset (Fin n) → MvPolynomial (Fin n) ℝ)) n :=
  (polynomialWeyl n).formCalculus

/-! ### Coefficients of the Euler operator -/

private theorem coeff_add' (p q : MvPolynomial (Fin n) ℝ) (e : Fin n →₀ ℕ) :
    (p + q).coeff e = p.coeff e + q.coeff e := by simp

theorem coeff_sum_univ_X_mul_pderiv (p : MvPolynomial (Fin n) ℝ) (e : Fin n →₀ ℕ) :
    (∑ i, X i * pderiv i p).coeff e = (e.degree : ℝ) * p.coeff e := by
  induction p using MvPolynomial.induction_on' with
  | monomial d c =>
    simp only [X_mul_pderiv_monomial, ← Finset.sum_smul, coeff_smul, coeff_monomial]
    split_ifs with h
    · subst h; rw [Finsupp.degree_eq_sum, nsmul_eq_mul]
    · simp
  | add p q hp hq =>
    simp only [map_add, mul_add, Finset.sum_add_distrib, coeff_add', hp, hq]

/-- `(𝓛_E φ)_A`: the coefficient of `x^α` multiplied by `|α| + #A`. -/
theorem coeff_lieEuler_apply (φ : Finset (Fin n) → MvPolynomial (Fin n) ℝ) (A : Finset (Fin n))
    (e : Fin n →₀ ℕ) :
    ((polyCalculus n).lieEuler φ A).coeff e = ((e.degree : ℝ) + A.card) * (φ A).coeff e := by
  rw [(polyCalculus n).lieEuler_eq, LinearMap.add_apply, Pi.add_apply,
    CoordinateWeyl.euler_apply, CoordinateWeyl.degreeOp_apply, coeff_add', coeff_smul]
  simp only [polynomialWeyl, Derivation.coeFn_coe, LinearMap.mulLeft_apply]
  rw [coeff_sum_univ_X_mul_pderiv, smul_eq_mul]
  ring

/-- `(𝓛*_E φ)_A`: the coefficient of `x^α` multiplied by `|α| + n − #A`. -/
theorem coeff_lieEulerStar_apply (φ : Finset (Fin n) → MvPolynomial (Fin n) ℝ) (A : Finset (Fin n))
    (e : Fin n →₀ ℕ) :
    ((polyCalculus n).lieEulerStar φ A).coeff e =
      ((e.degree : ℝ) + ((n : ℝ) - A.card)) * (φ A).coeff e := by
  rw [(polyCalculus n).lieEulerStar_eq, LinearMap.add_apply, Pi.add_apply,
    CoordinateWeyl.euler_apply, CoordinateWeyl.codegreeOp_apply, coeff_add', coeff_smul]
  simp only [polynomialWeyl, Derivation.coeFn_coe, LinearMap.mulLeft_apply]
  rw [coeff_sum_univ_X_mul_pderiv, smul_eq_mul]
  ring

/-! ### The spaces `Φ_k^r` -/

/-- `φ ∈ Φ_k^r`: an `r`-form with coefficients homogeneous of degree `k`. -/
def IsPolyFormComponent (k r : ℕ) (φ : Finset (Fin n) → MvPolynomial (Fin n) ℝ) : Prop :=
  IsFormDegree r φ ∧ ∀ A, (φ A).IsHomogeneous k

/-- The component of `φ` in `Φ_k^r`. -/
def formComponent (k r : ℕ) (φ : Finset (Fin n) → MvPolynomial (Fin n) ℝ) :
    Finset (Fin n) → MvPolynomial (Fin n) ℝ :=
  fun A => if A.card = r then homogeneousComponent k (φ A) else 0

theorem isPolyFormComponent_formComponent (k r : ℕ) (φ : Finset (Fin n) → MvPolynomial (Fin n) ℝ) :
    IsPolyFormComponent k r (formComponent k r φ) :=
  ⟨fun A hA => by simp [formComponent, hA], fun A => by
    unfold formComponent
    split_ifs
    · exact homogeneousComponent_isHomogeneous k _
    · exact isHomogeneous_zero _ _ _⟩

/-- **`Φ = ⨁ Φ_k^r`**: every polynomial form is the sum of its components, and a component of
`ψ ∈ Φ_k^r` is `ψ` or `0`. -/
theorem eq_sum_formComponent (φ : Finset (Fin n) → MvPolynomial (Fin n) ℝ) :
    ∃ N, φ = ∑ r ∈ range (n + 1), ∑ k ∈ range (N + 1), formComponent k r φ := by
  refine ⟨Finset.univ.sup fun A => (φ A).totalDegree, ?_⟩
  funext A
  rw [Finset.sum_apply]
  simp only [Finset.sum_apply, formComponent]
  rw [Finset.sum_eq_single A.card]
  · simp only [↓reduceIte]
    rw [← Finset.sum_range_add_sum_Ico _ (show (φ A).totalDegree + 1 ≤ _ + 1 from
      Nat.succ_le_succ (Finset.le_sup (f := fun A => (φ A).totalDegree) (Finset.mem_univ A))),
      sum_homogeneousComponent]
    rw [Finset.sum_eq_zero fun k hk => homogeneousComponent_eq_zero _ _ (by
      simp only [Finset.mem_Ico] at hk; omega), add_zero]
  · intro r _ hr; simp [Ne.symm hr]
  · intro h
    exfalso; apply h
    have := A.card_le_univ
    simp only [Fintype.card_fin] at this
    exact Finset.mem_range.2 (by omega)

theorem formComponent_of_isPolyFormComponent {k r k' r' : ℕ}
    {ψ : Finset (Fin n) → MvPolynomial (Fin n) ℝ} (hψ : IsPolyFormComponent k r ψ) :
    formComponent k' r' ψ = if k' = k ∧ r' = r then ψ else 0 := by
  funext A
  rw [apply_ite (fun f : Finset (Fin n) → MvPolynomial (Fin n) ℝ => f A), Pi.zero_apply]
  unfold formComponent
  by_cases h : k' = k ∧ r' = r
  · obtain ⟨rfl, rfl⟩ := h
    simp only [and_self, ↓reduceIte]
    split_ifs with hA
    · exact homogeneousComponent_eq_self (hψ.2 A)
    · exact (hψ.1 A hA).symm
  · simp only [h, ↓reduceIte]
    split_ifs with hA
    · by_cases hr : r' = r
      · have hk : k' ≠ k := fun hk => h ⟨hk, hr⟩
        rw [homogeneousComponent_of_mem (hψ.2 A)]
        simp [hk]
      · rw [hψ.1 A (by omega), map_zero]
    · rfl

/-- **`Φ_k^r` is an eigenspace of `𝓛_E`** (Corollary 4.5 (i)): `𝓛_E φ_k^r = (k + r) φ_k^r`. -/
theorem lieEuler_of_component {k r : ℕ} {φ : Finset (Fin n) → MvPolynomial (Fin n) ℝ}
    (hφ : IsPolyFormComponent k r φ) :
    (polyCalculus n).lieEuler φ = ((k : ℝ) + r) • φ := by
  rw [(polyCalculus n).lieEuler_eq, LinearMap.add_apply, euler_polynomialWeyl_of_isHomogeneous hφ.2,
    CoordinateWeyl.degreeOp_apply_of_isFormDegree _ hφ.1, add_smul]

/-- **`Φ_k^r` is an eigenspace of `𝓛*_E`** (Remark 6.1 (i)): `𝓛*_E φ_k^r = (k + n − r) φ_k^r`. -/
theorem lieEulerStar_of_component {k r : ℕ} {φ : Finset (Fin n) → MvPolynomial (Fin n) ℝ}
    (hφ : IsPolyFormComponent k r φ) :
    (polyCalculus n).lieEulerStar φ = ((k : ℝ) + ((n : ℝ) - r)) • φ := by
  rw [(polyCalculus n).lieEulerStar_eq, LinearMap.add_apply,
    euler_polynomialWeyl_of_isHomogeneous hφ.2,
    CoordinateWeyl.codegreeOp_apply_of_isFormDegree _ hφ.1, add_smul]

/-! ### Dividing by a weight -/

/-- Divide the coefficient of `x^α` by `|α| + w` (the function). -/
def weightInvFun (w : ℝ) (p : MvPolynomial (Fin n) ℝ) : MvPolynomial (Fin n) ℝ :=
  ∑ d ∈ p.support, monomial d (((d.degree : ℝ) + w)⁻¹ * p.coeff d)

theorem coeff_weightInvFun (w : ℝ) (p : MvPolynomial (Fin n) ℝ) (e : Fin n →₀ ℕ) :
    (weightInvFun w p).coeff e = ((e.degree : ℝ) + w)⁻¹ * p.coeff e := by
  simp only [weightInvFun, coeff_sum, coeff_monomial, Finset.sum_ite_eq', mem_support_iff]
  split_ifs with h
  · rfl
  · rw [not_not.1 h, mul_zero]

/-- Divide the coefficient of `x^α` by `|α| + w`. -/
def weightInv (w : ℝ) : MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ where
  toFun := weightInvFun w
  map_add' p q := by ext e; simp only [coeff_weightInvFun, coeff_add', mul_add]
  map_smul' c p := by
    ext e; simp only [coeff_weightInvFun, coeff_smul, smul_eq_mul, RingHom.id_apply]; ring

theorem coeff_weightInv (w : ℝ) (p : MvPolynomial (Fin n) ℝ) (e : Fin n →₀ ℕ) :
    (weightInv w p).coeff e = ((e.degree : ℝ) + w)⁻¹ * p.coeff e :=
  coeff_weightInvFun w p e

/-- **`𝓛_E^{−1}`**: `(𝓛_E^{−1}φ)_A` divides the coefficient of `x^α` by `|α| + #A`; on `Φ_k^r` it
is `1/(k + r)`. -/
def lieEulerInv (n : ℕ) : Module.End ℝ (Finset (Fin n) → MvPolynomial (Fin n) ℝ) where
  toFun φ A := weightInv (A.card : ℝ) (φ A)
  map_add' φ ψ := by funext A; simp
  map_smul' c φ := by funext A; simp

/-- **`𝓛*_E^{−1}`**: divides the coefficient of `x^α` in `φ_A` by `|α| + n − #A`. -/
def lieEulerStarInv (n : ℕ) : Module.End ℝ (Finset (Fin n) → MvPolynomial (Fin n) ℝ) where
  toFun φ A := weightInv ((n : ℝ) - A.card) (φ A)
  map_add' φ ψ := by funext A; simp
  map_smul' c φ := by funext A; simp

theorem coeff_lieEulerInv_apply (φ : Finset (Fin n) → MvPolynomial (Fin n) ℝ) (A : Finset (Fin n))
    (e : Fin n →₀ ℕ) :
    (lieEulerInv n φ A).coeff e = ((e.degree : ℝ) + A.card)⁻¹ * (φ A).coeff e :=
  coeff_weightInv _ _ _

theorem coeff_lieEulerStarInv_apply (φ : Finset (Fin n) → MvPolynomial (Fin n) ℝ)
    (A : Finset (Fin n)) (e : Fin n →₀ ℕ) :
    (lieEulerStarInv n φ A).coeff e = ((e.degree : ℝ) + ((n : ℝ) - A.card))⁻¹ * (φ A).coeff e :=
  coeff_weightInv _ _ _

/-- On `Φ_k^r`, `𝓛_E^{−1} φ_k^r = (k + r)^{−1} φ_k^r`. -/
theorem lieEulerInv_of_component {k r : ℕ} {φ : Finset (Fin n) → MvPolynomial (Fin n) ℝ}
    (hφ : IsPolyFormComponent k r φ) : lieEulerInv n φ = ((k : ℝ) + r)⁻¹ • φ := by
  funext A
  ext e
  rw [coeff_lieEulerInv_apply, Pi.smul_apply, coeff_smul, smul_eq_mul]
  by_cases hA : A.card = r
  · by_cases he : (φ A).coeff e = 0
    · rw [he, mul_zero, mul_zero]
    · have hk := (hφ.2 A) he
      have hd : e.degree = k := by rw [Finsupp.degree_eq_weight_one]; exact hk
      rw [hA, hd]
  · rw [hφ.1 A hA]; simp

/-! ### The scalar part and the inverse -/

/-- The weight `|α| + #A` vanishes only at `α = 0`, `A = ∅`. -/
theorem weight_ne_zero {e : Fin n →₀ ℕ} {A : Finset (Fin n)} (h : ¬(e = 0 ∧ A = ∅)) :
    (e.degree : ℝ) + A.card ≠ 0 := by
  intro h0
  have h1 : (e.degree : ℝ) = 0 := by linarith [(Nat.cast_nonneg e.degree : (0 : ℝ) ≤ _),
    (Nat.cast_nonneg A.card : (0 : ℝ) ≤ _)]
  have h2 : (A.card : ℝ) = 0 := by linarith
  exact h ⟨by exact_mod_cast (Finsupp.degree_eq_zero_iff e).1 (by exact_mod_cast h1),
    Finset.card_eq_zero.1 (by exact_mod_cast h2)⟩

theorem weightStar_ne_zero {e : Fin n →₀ ℕ} {A : Finset (Fin n)} (h : ¬(e = 0 ∧ A = Finset.univ)) :
    (e.degree : ℝ) + ((n : ℝ) - A.card) ≠ 0 := by
  have hA := A.card_le_univ
  simp only [Fintype.card_fin] at hA
  have hA' : ((A.card : ℕ) : ℝ) ≤ n := by exact_mod_cast hA
  intro h0
  have h1 : (e.degree : ℝ) = 0 := by linarith [(Nat.cast_nonneg e.degree : (0 : ℝ) ≤ _)]
  have h2 : (A.card : ℝ) = n := by linarith [(Nat.cast_nonneg e.degree : (0 : ℝ) ≤ _)]
  refine h ⟨by exact_mod_cast (Finsupp.degree_eq_zero_iff e).1 (by exact_mod_cast h1), ?_⟩
  exact Finset.eq_univ_of_card A (by simp only [Fintype.card_fin]; exact_mod_cast h2)

/-- The constant scalar part `φ_∅(0)` of a polynomial form. -/
def scalarConstPart (φ : Finset (Fin n) → MvPolynomial (Fin n) ℝ) :
    Finset (Fin n) → MvPolynomial (Fin n) ℝ :=
  Pi.single ∅ (C ((φ ∅).coeff 0))

/-- The constant `n`-form part `φ_{univ}(0) dx^0 ∧ ⋯ ∧ dx^{n−1}`. -/
def topConstPart (φ : Finset (Fin n) → MvPolynomial (Fin n) ℝ) :
    Finset (Fin n) → MvPolynomial (Fin n) ℝ :=
  Pi.single Finset.univ (C ((φ Finset.univ).coeff 0))

theorem coeff_scalarConstPart (φ : Finset (Fin n) → MvPolynomial (Fin n) ℝ) (A : Finset (Fin n))
    (e : Fin n →₀ ℕ) :
    (scalarConstPart φ A).coeff e = if e = 0 ∧ A = ∅ then (φ ∅).coeff 0 else 0 := by
  unfold scalarConstPart
  by_cases hA : A = ∅
  · subst hA; simp [coeff_C, eq_comm]
  · simp [hA]

theorem coeff_topConstPart (φ : Finset (Fin n) → MvPolynomial (Fin n) ℝ) (A : Finset (Fin n))
    (e : Fin n →₀ ℕ) :
    (topConstPart φ A).coeff e = if e = 0 ∧ A = Finset.univ then (φ Finset.univ).coeff 0 else 0 := by
  unfold topConstPart
  by_cases hA : A = Finset.univ
  · subst hA; simp [coeff_C, eq_comm]
  · simp [hA]

/-- **`𝓛_E^{−1}𝓛_E φ = 𝓛_E𝓛_E^{−1} φ = φ`** for a polynomial form without constant scalar part. -/
theorem lieEulerInv_lieEuler (φ : Finset (Fin n) → MvPolynomial (Fin n) ℝ)
    (hφ : (φ ∅).coeff 0 = 0) :
    lieEulerInv n ((polyCalculus n).lieEuler φ) = φ ∧
      (polyCalculus n).lieEuler (lieEulerInv n φ) = φ := by
  constructor <;> (funext A; ext e)
  · rw [coeff_lieEulerInv_apply, coeff_lieEuler_apply]
    by_cases h : e = 0 ∧ A = ∅
    · obtain ⟨rfl, rfl⟩ := h; rw [hφ]; simp
    · rw [← mul_assoc, inv_mul_cancel₀ (weight_ne_zero h), one_mul]
  · rw [coeff_lieEuler_apply, coeff_lieEulerInv_apply]
    by_cases h : e = 0 ∧ A = ∅
    · obtain ⟨rfl, rfl⟩ := h; rw [hφ]; simp
    · rw [← mul_assoc, mul_inv_cancel₀ (weight_ne_zero h), one_mul]

/-- `φ = 𝓛_E𝓛_E^{−1}φ + [φ]_{∅,0}`. -/
theorem lieEuler_lieEulerInv_add (φ : Finset (Fin n) → MvPolynomial (Fin n) ℝ) :
    (polyCalculus n).lieEuler (lieEulerInv n φ) + scalarConstPart φ = φ := by
  funext A; ext e
  rw [Pi.add_apply, coeff_add', coeff_lieEuler_apply, coeff_lieEulerInv_apply, coeff_scalarConstPart]
  by_cases h : e = 0 ∧ A = ∅
  · obtain ⟨rfl, rfl⟩ := h; simp
  · simp only [h, ↓reduceIte, add_zero]
    rw [← mul_assoc, mul_inv_cancel₀ (weight_ne_zero h), one_mul]

/-- `φ = 𝓛*_E𝓛*_E^{−1}φ + [φ]_{univ,0}`. -/
theorem lieEulerStar_lieEulerStarInv_add (φ : Finset (Fin n) → MvPolynomial (Fin n) ℝ) :
    (polyCalculus n).lieEulerStar (lieEulerStarInv n φ) + topConstPart φ = φ := by
  funext A; ext e
  rw [Pi.add_apply, coeff_add', coeff_lieEulerStar_apply, coeff_lieEulerStarInv_apply,
    coeff_topConstPart]
  by_cases h : e = 0 ∧ A = Finset.univ
  · obtain ⟨rfl, rfl⟩ := h; simp
  · simp only [h, ↓reduceIte, add_zero]
    rw [← mul_assoc, mul_inv_cancel₀ (weightStar_ne_zero h), one_mul]

/-- **`𝓛*_E^{−1}𝓛*_E φ = 𝓛*_E𝓛*_E^{−1} φ = φ`** for a polynomial form without constant `n`-form part. -/
theorem lieEulerStarInv_lieEulerStar (φ : Finset (Fin n) → MvPolynomial (Fin n) ℝ)
    (hφ : (φ Finset.univ).coeff 0 = 0) :
    lieEulerStarInv n ((polyCalculus n).lieEulerStar φ) = φ ∧
      (polyCalculus n).lieEulerStar (lieEulerStarInv n φ) = φ := by
  constructor <;> (funext A; ext e)
  · rw [coeff_lieEulerStarInv_apply, coeff_lieEulerStar_apply]
    by_cases h : e = 0 ∧ A = Finset.univ
    · obtain ⟨rfl, rfl⟩ := h; rw [hφ]; simp
    · rw [← mul_assoc, inv_mul_cancel₀ (weightStar_ne_zero h), one_mul]
  · rw [coeff_lieEulerStar_apply, coeff_lieEulerStarInv_apply]
    by_cases h : e = 0 ∧ A = Finset.univ
    · obtain ⟨rfl, rfl⟩ := h; rw [hφ]; simp
    · rw [← mul_assoc, mul_inv_cancel₀ (weightStar_ne_zero h), one_mul]

/-- An operator commuting with `𝓛_E`, killing the constant scalar forms and producing no constant
scalar part, commutes with `𝓛_E^{−1}`. -/
theorem lieEulerInv_comm {T : Module.End ℝ (Finset (Fin n) → MvPolynomial (Fin n) ℝ)}
    (hT : T * (polyCalculus n).lieEuler = (polyCalculus n).lieEuler * T)
    (h0 : ∀ φ, (T φ ∅).coeff 0 = 0) (h1 : ∀ φ, T (scalarConstPart φ) = 0) :
    lieEulerInv n * T = T * lieEulerInv n := by
  refine LinearMap.ext fun φ => ?_
  simp only [Module.End.mul_apply]
  conv_lhs => rw [← lieEuler_lieEulerInv_add φ]
  rw [map_add, h1, add_zero, ← Module.End.mul_apply T, hT, Module.End.mul_apply,
    (lieEulerInv_lieEuler _ (h0 _)).1]

/-- The dual: an operator commuting with `𝓛*_E` and with no constant `n`-form part commutes with
`𝓛*_E^{−1}`. -/
theorem lieEulerStarInv_comm {T : Module.End ℝ (Finset (Fin n) → MvPolynomial (Fin n) ℝ)}
    (hT : T * (polyCalculus n).lieEulerStar = (polyCalculus n).lieEulerStar * T)
    (h0 : ∀ φ, (T φ Finset.univ).coeff 0 = 0) (h1 : ∀ φ, T (topConstPart φ) = 0) :
    lieEulerStarInv n * T = T * lieEulerStarInv n := by
  refine LinearMap.ext fun φ => ?_
  simp only [Module.End.mul_apply]
  conv_lhs => rw [← lieEulerStar_lieEulerStarInv_add φ]
  rw [map_add, h1, add_zero, ← Module.End.mul_apply T, hT, Module.End.mul_apply,
    (lieEulerStarInv_lieEulerStar _ (h0 _)).1]

/-! ### `𝓛_E^{−1}` commutes with `d` and `E⌋`, `𝓛*_E^{−1}` with `d*` and `E⌉` -/

theorem coeff_zero_X_mul (i : Fin n) (p : MvPolynomial (Fin n) ℝ) : (X i * p).coeff 0 = 0 := by
  rw [coeff_X_mul']; simp

theorem d_poly_apply (φ : Finset (Fin n) → MvPolynomial (Fin n) ℝ) (B : Finset (Fin n)) :
    (polyCalculus n).d φ B =
      ∑ i, if i ∈ B then wedgeSign i (B.erase i) • pderiv i (φ (B.erase i)) else 0 := by
  rw [CoordinateWeyl.d_apply]; rfl

theorem dStar_poly_apply (φ : Finset (Fin n) → MvPolynomial (Fin n) ℝ) (A : Finset (Fin n)) :
    (polyCalculus n).dStar φ A =
      -∑ i, if i ∈ A then 0 else wedgeSign i A • pderiv i (φ (insert i A)) := by
  rw [CoordinateWeyl.dStar_apply]; rfl

theorem eulerContract_poly_apply (φ : Finset (Fin n) → MvPolynomial (Fin n) ℝ) (A : Finset (Fin n)) :
    (polyCalculus n).eulerContract φ A =
      ∑ j, X j * (if j ∈ A then 0 else wedgeSign j A • φ (insert j A)) := by
  simp only [FormCalculus.eulerContract, CoordinateWeyl.formCalculus, LinearMap.sum_apply,
    Finset.sum_apply, Module.End.mul_apply, formCoeff_apply, formContract_apply, polynomialWeyl,
    LinearMap.mulLeft_apply]

theorem eulerInflate_poly_apply (φ : Finset (Fin n) → MvPolynomial (Fin n) ℝ) (B : Finset (Fin n)) :
    (polyCalculus n).eulerInflate φ B =
      -∑ j, X j * (if j ∈ B then wedgeSign j (B.erase j) • φ (B.erase j) else 0) := by
  simp only [FormCalculus.eulerInflate, CoordinateWeyl.formCalculus, LinearMap.neg_apply,
    LinearMap.sum_apply, Finset.sum_apply, Pi.neg_apply, Module.End.mul_apply, formCoeff_apply,
    formWedge_apply, polynomialWeyl, LinearMap.mulLeft_apply]

theorem scalarConstPart_apply_ne {φ : Finset (Fin n) → MvPolynomial (Fin n) ℝ} {A : Finset (Fin n)}
    (hA : A ≠ ∅) : scalarConstPart φ A = 0 := by
  simp [scalarConstPart, hA]

theorem topConstPart_apply_ne {φ : Finset (Fin n) → MvPolynomial (Fin n) ℝ} {A : Finset (Fin n)}
    (hA : A ≠ Finset.univ) : topConstPart φ A = 0 := by
  simp [topConstPart, hA]

/-- **`𝓛_E^{−1} d = d 𝓛_E^{−1}`**. -/
theorem lieEulerInv_d : lieEulerInv n * (polyCalculus n).d = (polyCalculus n).d * lieEulerInv n := by
  refine lieEulerInv_comm ((polyCalculus n).d_commute_lieEuler.1.trans
    (polyCalculus n).d_commute_lieEuler.2.symm) (fun φ => ?_) (fun φ => ?_)
  · rw [d_poly_apply]; simp
  · funext B
    rw [d_poly_apply, Pi.zero_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    split_ifs with hi
    · by_cases hB : B.erase i = ∅
      · rw [hB]; simp [scalarConstPart]
      · rw [scalarConstPart_apply_ne hB, map_zero, smul_zero]
    · rfl

/-- **`𝓛_E^{−1} E⌋ = E⌋ 𝓛_E^{−1}`**. -/
theorem lieEulerInv_eulerContract :
    lieEulerInv n * (polyCalculus n).eulerContract = (polyCalculus n).eulerContract * lieEulerInv n := by
  refine lieEulerInv_comm ((polyCalculus n).eulerContract_commute_lieEuler.1.trans
    (polyCalculus n).eulerContract_commute_lieEuler.2.symm) (fun φ => ?_) (fun φ => ?_)
  · rw [eulerContract_poly_apply, coeff_sum]
    exact Finset.sum_eq_zero fun j _ => coeff_zero_X_mul j _
  · funext A
    rw [eulerContract_poly_apply, Pi.zero_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    split_ifs with hj
    · rw [mul_zero]
    · rw [scalarConstPart_apply_ne (Finset.insert_ne_empty j A), smul_zero, mul_zero]

/-- **`𝓛*_E^{−1} d* = d* 𝓛*_E^{−1}`**. -/
theorem lieEulerStarInv_dStar :
    lieEulerStarInv n * (polyCalculus n).dStar = (polyCalculus n).dStar * lieEulerStarInv n := by
  refine lieEulerStarInv_comm ((polyCalculus n).dStar_commute_lieEulerStar.1.trans
    (polyCalculus n).dStar_commute_lieEulerStar.2.symm) (fun φ => ?_) (fun φ => ?_)
  · rw [dStar_poly_apply]; simp
  · funext A
    rw [dStar_poly_apply, Pi.zero_apply, neg_eq_zero]
    refine Finset.sum_eq_zero fun i _ => ?_
    split_ifs with hi
    · rfl
    · by_cases hA : insert i A = Finset.univ
      · rw [hA]; simp [topConstPart]
      · rw [topConstPart_apply_ne hA, map_zero, smul_zero]

/-- **`𝓛*_E^{−1} E⌉ = E⌉ 𝓛*_E^{−1}`**. -/
theorem lieEulerStarInv_eulerInflate :
    lieEulerStarInv n * (polyCalculus n).eulerInflate =
      (polyCalculus n).eulerInflate * lieEulerStarInv n := by
  refine lieEulerStarInv_comm ((polyCalculus n).eulerInflate_commute_lieEulerStar.1.trans
    (polyCalculus n).eulerInflate_commute_lieEulerStar.2.symm) (fun φ => ?_) (fun φ => ?_)
  · rw [eulerInflate_poly_apply]
    simp [coeff_zero_X_mul]
  · funext B
    rw [eulerInflate_poly_apply, Pi.zero_apply, neg_eq_zero]
    refine Finset.sum_eq_zero fun j _ => ?_
    split_ifs with hj
    · rw [topConstPart_apply_ne (fun h => Finset.notMem_erase j B (by rw [h]; exact Finset.mem_univ j)),
        smul_zero, mul_zero]
    · rw [mul_zero]

/-! ### The Poincaré lemma for polynomial forms -/

/-- **The inversion formula** [BDS05, §6, p. 28]: for a polynomial form without scalar part,
`φ = 𝓛_E^{−1}E⌋dφ + 𝓛_E^{−1}dE⌋φ = 𝓛_E^{−1}E⌋dφ + d𝓛_E^{−1}E⌋φ`. -/
theorem eq_lieEulerInv_add {φ : Finset (Fin n) → MvPolynomial (Fin n) ℝ} (hφ : φ ∅ = 0) :
    φ = lieEulerInv n ((polyCalculus n).eulerContract ((polyCalculus n).d φ)) +
        lieEulerInv n ((polyCalculus n).d ((polyCalculus n).eulerContract φ)) ∧
      φ = lieEulerInv n ((polyCalculus n).eulerContract ((polyCalculus n).d φ)) +
        (polyCalculus n).d (lieEulerInv n ((polyCalculus n).eulerContract φ)) := by
  have h0 : φ = lieEulerInv n ((polyCalculus n).lieEuler φ) :=
    ((lieEulerInv_lieEuler φ (by rw [hφ]; simp)).1).symm
  have h1 : φ = lieEulerInv n ((polyCalculus n).eulerContract ((polyCalculus n).d φ)) +
      lieEulerInv n ((polyCalculus n).d ((polyCalculus n).eulerContract φ)) := by
    conv_lhs => rw [h0]
    rw [FormCalculus.lieEuler, LinearMap.add_apply, map_add, Module.End.mul_apply,
      Module.End.mul_apply]
  refine ⟨h1, h1.trans ?_⟩
  rw [← Module.End.mul_apply (lieEulerInv n) (polyCalculus n).d, lieEulerInv_d, Module.End.mul_apply]

/-- **The Poincaré lemma for closed polynomial forms** [BDS05, §6, p. 28], in any open region:
a closed polynomial form `φ` without scalar part is `φ = d(𝓛_E^{−1}E⌋φ) = d(E⌋𝓛_E^{−1}φ)`. -/
theorem eq_d_lieEulerInv_of_closed {φ : Finset (Fin n) → MvPolynomial (Fin n) ℝ} (hφ : φ ∅ = 0)
    (hdφ : (polyCalculus n).d φ = 0) :
    φ = (polyCalculus n).d (lieEulerInv n ((polyCalculus n).eulerContract φ)) ∧
      φ = (polyCalculus n).d ((polyCalculus n).eulerContract (lieEulerInv n φ)) := by
  have h := (eq_lieEulerInv_add hφ).2
  rw [hdφ, map_zero, map_zero, zero_add] at h
  refine ⟨h, h.trans ?_⟩
  congr 1
  rw [← Module.End.mul_apply (lieEulerInv n) (polyCalculus n).eulerContract,
    lieEulerInv_eulerContract, Module.End.mul_apply]

/-- **Remark 6.1 (iii)**: for a polynomial form without constant `n`-form part,
`φ = 𝓛*_E^{−1}E⌉d*φ + 𝓛*_E^{−1}d*E⌉φ`. -/
theorem eq_lieEulerStarInv_add {φ : Finset (Fin n) → MvPolynomial (Fin n) ℝ}
    (hφ : (φ Finset.univ).coeff 0 = 0) :
    φ = lieEulerStarInv n ((polyCalculus n).eulerInflate ((polyCalculus n).dStar φ)) +
        lieEulerStarInv n ((polyCalculus n).dStar ((polyCalculus n).eulerInflate φ)) := by
  conv_lhs => rw [← (lieEulerStarInv_lieEulerStar φ hφ).1]
  rw [FormCalculus.lieEulerStar, LinearMap.add_apply, map_add, Module.End.mul_apply,
    Module.End.mul_apply]

/-- **Remark 6.1 (iv)**: a co-closed polynomial form without constant `n`-form part is
`φ = 𝓛*_E^{−1}d*E⌉φ = d*(𝓛*_E^{−1}E⌉φ)`. -/
theorem eq_dStar_lieEulerStarInv_of_coclosed {φ : Finset (Fin n) → MvPolynomial (Fin n) ℝ}
    (hφ : (φ Finset.univ).coeff 0 = 0) (hdφ : (polyCalculus n).dStar φ = 0) :
    φ = lieEulerStarInv n ((polyCalculus n).dStar ((polyCalculus n).eulerInflate φ)) ∧
      φ = (polyCalculus n).dStar (lieEulerStarInv n ((polyCalculus n).eulerInflate φ)) := by
  have h := eq_lieEulerStarInv_add hφ
  rw [hdφ, map_zero, map_zero, zero_add] at h
  refine ⟨h, h.trans ?_⟩
  rw [← Module.End.mul_apply (lieEulerStarInv n) (polyCalculus n).dStar, lieEulerStarInv_dStar,
    Module.End.mul_apply]

/-- **Remark 6.1 (iii) as printed**, with no condition on `φ`: false for every `𝓛*_E^{−1}`, since
`𝓛*_E` kills the constant `n`-form `dx⁰ ∧ ⋯ ∧ dx^{n−1}`. -/
theorem not_forall_eq_lieEulerStarInv_add_printed (T : Module.End ℝ (Finset (Fin n) → MvPolynomial (Fin n) ℝ)) :
    ¬ ∀ φ, φ = T ((polyCalculus n).eulerInflate ((polyCalculus n).dStar φ)) +
        T ((polyCalculus n).dStar ((polyCalculus n).eulerInflate φ)) := by
  intro h
  set φ : Finset (Fin n) → MvPolynomial (Fin n) ℝ := Pi.single Finset.univ 1 with hφdef
  have hL : (polyCalculus n).lieEulerStar φ = 0 := by
    have hc : IsPolyFormComponent 0 n φ :=
      ⟨fun A hA => by
        have : A ≠ Finset.univ := fun h' => hA (by rw [h']; simp)
        simp [hφdef, this],
        fun A => by
          by_cases hA : A = Finset.univ
          · subst hA; simp [hφdef, isHomogeneous_one]
          · simp [hφdef, hA, isHomogeneous_zero]⟩
    rw [lieEulerStar_of_component hc]; simp
  have := h φ
  rw [← map_add, show (polyCalculus n).eulerInflate ((polyCalculus n).dStar φ) +
      (polyCalculus n).dStar ((polyCalculus n).eulerInflate φ) = (polyCalculus n).lieEulerStar φ
      from rfl, hL, map_zero] at this
  have h1 := congrFun this Finset.univ
  simp [hφdef] at h1

/-! ### Two entries of the completed table of §4, as printed -/

/-- **The completed identification table of §4 as printed** [BDS05, §4, p. 21]:
`E⌋ + E⌉ = ∑ⱼ xⱼ(dxʲ ∨)`; the sign is wrong, `E⌋ + E⌉ = −∑ⱼ xⱼ(Dxʲ ∨)` (Lemma 4.1 (iii),
`FormCalculus.eulerContract_add_eulerInflate`): on `ℝ¹` the printed form fails on the `0`-form `1`. -/
theorem eulerContract_add_eulerInflate_ne_printed :
    (polyCalculus 1).eulerContract + (polyCalculus 1).eulerInflate ≠
      ∑ j, (polyCalculus 1).X j * (-(polyCalculus 1).C j + (polyCalculus 1).W j) := by
  intro h
  have h1 := congrArg (fun T : Module.End ℝ (Finset (Fin 1) → MvPolynomial (Fin 1) ℝ) =>
    T (Pi.single ∅ 1) {0}) h
  simp only [LinearMap.add_apply, Pi.add_apply, eulerContract_poly_apply,
    eulerInflate_poly_apply] at h1
  simp [CoordinateWeyl.formCalculus, polynomialWeyl, formCoeff_apply, formContract_apply,
    formWedge_apply, Pi.single_apply, wedgeSign] at h1
  have h2 := congrArg (fun p : MvPolynomial (Fin 1) ℝ => p.coeff (Finsupp.single 0 1)) h1
  simp at h2
  norm_num at h2

/-- **The completed identification table of §4 as printed** [BDS05, §4, p. 21]:
`∂_{xⱼ}⌉ = −dxʲ •`; the inflation is `∂_{xⱼ}⌉ = −dxʲ ∧` (p. 15), and `−dxʲ •` is the contraction
`∂_{xⱼ}⌋`: on `ℝ¹` the two differ on the `0`-form `1`. -/
theorem inflation_ne_printed : -(polyCalculus 1).W 0 ≠ (polyCalculus 1).C 0 := by
  intro h
  have h1 := congrArg (fun T : Module.End ℝ (Finset (Fin 1) → MvPolynomial (Fin 1) ℝ) =>
    T (Pi.single ∅ 1) {0}) h
  simp [CoordinateWeyl.formCalculus, formContract_apply, formWedge_apply, wedgeSign] at h1

end ClassicalAnalysis
