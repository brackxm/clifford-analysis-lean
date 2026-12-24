/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.DiracWeyl.SymplecticHarmonic

/-!
# The transformation `T` of the second complex structure on `ℂ[z, z̄]`, `ℝ^{4p} = ℂ^{2p}`

[BDeSELS14b, §3, p. 13]: the substitution `T` of the second complex structure `𝕁_{4p}`,
`T[F] = F(−z̄_{2k}, z̄_{2k−1}, −z_{2k}, z_{2k−1})` in place of
`(z_{2k−1}, z_{2k}, z̄_{2k−1}, z̄_{2k})`
(`sympTwist`), an algebra automorphism of `ℂ[z, z̄]` with `T⁴ = 1` (`sympTwistEquiv`,
`sympTwistLinearEquiv`).

* `T` commutes with `Δ` and `|z|²` (`sympTwist_comm_hzLapOp`, `sympTwist_comm_hzNormSqOp`) and
  maps `P_{a,b}` onto `P_{b,a}` and `H_{a,b}` onto `H_{b,a}` (`map_sympTwist_sympPoly`,
  `map_sympTwist_sympHarm`);
* **Lemma 7**: `𝓔†T = −T𝓔` and `𝓔T = −T𝓔†` (`sympEDagger_mul_sympTwist`,
  `sympE_mul_sympTwist`); the proof's `T² = −1` holds in odd degree only, `T² = (−1)^{deg}`
  (`sympTwist_sympTwist_X`, `sympTwist_sq_printed`);
* **Corollary 6**: `T` maps `ker 𝓔` to `ker 𝓔†` and conversely, and `H^S_{a,b}` onto
  `H^{S†}_{b,a}` (`map_sympTwist_sympHarm_inf_ker`);
* **Remark 4**: the substitution of `𝕂_{4p}` (`sympTwistK`) also maps `H^S_{a,b}` onto
  `H^{S†}_{b,a}` (`map_sympTwistK_sympHarm_inf_ker`); that of `𝕀_{4p}` (`sympTwistI`,
  `z ↦ iz`, `z̄ ↦ −iz̄`) maps `H^S_{a,b}` and `H^{S†}_{a,b}` onto themselves
  (`map_sympTwistI_sympHarm_inf_ker_sympE`, `map_sympTwistI_sympHarm_inf_ker_sympEDagger`).

The commutations are checked on the variables: if `D₁(φ(xᵢ)) = c φ(D₂ xᵢ)` for derivations
`D₁`, `D₂` and an algebra map `φ`, then `D₁ ∘ φ = c φ ∘ D₂` (`derivation_algHom_eq_of_X`).
The bidegree is read off the Euler operators (`mem_hzBihom_of_hzEulerDer`).

Clifford-free. See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MvPolynomial

namespace ClassicalAnalysis

/-! ## Derivations past an algebra map -/

section General

variable {σ R : Type*} [CommRing R]

/-- **A twisted derivation identity from the variables**: if `D₁(φ(xᵢ)) = c φ(D₂ xᵢ)` for every
variable, then `D₁(φ f) = c φ(D₂ f)` for every polynomial `f`. -/
theorem derivation_algHom_eq_of_X (φ : MvPolynomial σ R →ₐ[R] MvPolynomial σ R)
    (D₁ D₂ : Derivation R (MvPolynomial σ R) (MvPolynomial σ R)) (c : R)
    (h : ∀ i, D₁ (φ (X i)) = c • φ (D₂ (X i))) (f : MvPolynomial σ R) :
    D₁ (φ f) = c • φ (D₂ f) := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    rw [← algebraMap_eq, AlgHom.commutes, Derivation.map_algebraMap, Derivation.map_algebraMap,
      map_zero, smul_zero]
  | add f g hf hg => rw [map_add, map_add, hf, hg, map_add, map_add, smul_add]
  | mul_X f i hf =>
    rw [map_mul, Derivation.leibniz, Derivation.leibniz, hf, h]
    simp only [smul_eq_mul, map_add, map_mul, MvPolynomial.smul_eq_C_mul]
    ring

end General

/-! ## The bidegree from the Euler operators -/

section Euler

variable {n : ℕ}

/-- The coefficients of `E_z f`: `E_z` multiplies the coefficient of `z^μ z̄^ν` by `|μ|`. -/
private theorem coeff_hzEulerDer (μ : Fin (n + n) →₀ ℕ) (f : HZPoly n) :
    (hzEulerDer n f).coeff μ = degZ μ * f.coeff μ := by
  induction f using MvPolynomial.induction_on' with
  | monomial u c =>
    have : hzEulerDer n (monomial u c) = (degZ u : ℂ) • monomial u c := by
      simp [hzEulerDer, degZ, Finset.sum_smul]
      exact Finset.sum_congr rfl fun i _ => by
        rw [hzVecField_apply, X_mul_pderiv_monomial, nsmul_eq_mul, MvPolynomial.smul_eq_C_mul,
          map_natCast]
    rw [this]
    simp only [coeff_smul, coeff_monomial, smul_eq_mul]
    split_ifs with h <;> simp [h]
  | add f g hf hg => simp [hf, hg, mul_add]

/-- The coefficients of `E_{z̄} f`: `E_{z̄}` multiplies the coefficient of `z^μ z̄^ν` by `|ν|`. -/
private theorem coeff_hzEulerDaggerDer (μ : Fin (n + n) →₀ ℕ) (f : HZPoly n) :
    (hzEulerDaggerDer n f).coeff μ = degZc μ * f.coeff μ := by
  induction f using MvPolynomial.induction_on' with
  | monomial u c =>
    have : hzEulerDaggerDer n (monomial u c) = (degZc u : ℂ) • monomial u c := by
      simp [hzEulerDaggerDer, degZc, Finset.sum_smul]
      exact Finset.sum_congr rfl fun i _ => by
        rw [hzVecField_apply, X_mul_pderiv_monomial, nsmul_eq_mul, MvPolynomial.smul_eq_C_mul,
          map_natCast]
    rw [this]
    simp only [coeff_smul, coeff_monomial, smul_eq_mul]
    split_ifs with h <;> simp [h]
  | add f g hf hg => simp [hf, hg, mul_add]

/-- **Bidegree from the Euler operators**: `E_z f = a f` and `E_{z̄} f = b f` give
`f ∈ ℂ[z, z̄]_{a,b}`. -/
theorem mem_hzBihom_of_hzEulerDer {a b : ℕ} {f : HZPoly n} (ha : hzEulerDer n f = (a : ℂ) • f)
    (hb : hzEulerDaggerDer n f = (b : ℂ) • f) : f ∈ hzBihom n a b := by
  rw [mem_hzBihom_iff]
  intro μ hμ
  have hc : f.coeff μ ≠ 0 := mem_support_iff.1 hμ
  have h1 := congrArg (fun g : HZPoly n => g.coeff μ) ha
  have h2 := congrArg (fun g : HZPoly n => g.coeff μ) hb
  rw [coeff_hzEulerDer, coeff_smul, smul_eq_mul] at h1
  rw [coeff_hzEulerDaggerDer, coeff_smul, smul_eq_mul] at h2
  exact ⟨by exact_mod_cast mul_right_cancel₀ hc h1, by exact_mod_cast mul_right_cancel₀ hc h2⟩

end Euler

/-! ## Substitutions of the four kinds of variables -/

section Vars

variable {p : ℕ}

/-- The function on the variables taking `z_{2j−1}`, `z_{2j}`, `z̄_{2j−1}`, `z̄_{2j}` to
`f₁ j`, `f₂ j`, `f₃ j`, `f₄ j`. -/
def sympVarFun (f₁ f₂ f₃ f₄ : Fin p → HZPoly (p + p)) : Fin (p + p + (p + p)) → HZPoly (p + p) :=
  Fin.addCases (Fin.addCases f₁ f₂) (Fin.addCases f₃ f₄)

variable (f₁ f₂ f₃ f₄ : Fin p → HZPoly (p + p)) (j : Fin p)

@[simp] theorem sympVarFun_zOdd : sympVarFun f₁ f₂ f₃ f₄ (zOdd j) = f₁ j := by
  rw [sympVarFun, zOdd, Fin.addCases_left, Fin.addCases_left]
@[simp] theorem sympVarFun_zEven : sympVarFun f₁ f₂ f₃ f₄ (zEven j) = f₂ j := by
  rw [sympVarFun, zEven, Fin.addCases_left, Fin.addCases_right]
@[simp] theorem sympVarFun_zbOdd : sympVarFun f₁ f₂ f₃ f₄ (zbOdd j) = f₃ j := by
  rw [sympVarFun, zbOdd, Fin.addCases_right, Fin.addCases_left]
@[simp] theorem sympVarFun_zbEven : sympVarFun f₁ f₂ f₃ f₄ (zbEven j) = f₄ j := by
  rw [sympVarFun, zbEven, Fin.addCases_right, Fin.addCases_right]

end Vars

section Common

variable {p : ℕ}

/-- Two algebra maps agreeing on the four kinds of variables are equal. -/
private theorem symp_algHom_ext {φ ψ : HZPoly (p + p) →ₐ[ℂ] HZPoly (p + p)}
    (h1 : ∀ j, φ (X (zOdd j)) = ψ (X (zOdd j))) (h2 : ∀ j, φ (X (zEven j)) = ψ (X (zEven j)))
    (h3 : ∀ j, φ (X (zbOdd j)) = ψ (X (zbOdd j)))
    (h4 : ∀ j, φ (X (zbEven j)) = ψ (X (zbEven j))) : φ = ψ :=
  MvPolynomial.algHom_ext (symp_index_cases (P := fun i => φ (X i) = ψ (X i)) h1 h2 h3 h4)

/-- `D₁ ∘ φ = c φ ∘ D₂`, checked on the four kinds of variables. -/
private theorem symp_derivation_algHom_eq (φ : HZPoly (p + p) →ₐ[ℂ] HZPoly (p + p))
    (D₁ D₂ : Derivation ℂ (HZPoly (p + p)) (HZPoly (p + p))) (c : ℂ)
    (h1 : ∀ j, D₁ (φ (X (zOdd j))) = c • φ (D₂ (X (zOdd j))))
    (h2 : ∀ j, D₁ (φ (X (zEven j))) = c • φ (D₂ (X (zEven j))))
    (h3 : ∀ j, D₁ (φ (X (zbOdd j))) = c • φ (D₂ (X (zbOdd j))))
    (h4 : ∀ j, D₁ (φ (X (zbEven j))) = c • φ (D₂ (X (zbEven j)))) (f : HZPoly (p + p)) :
    D₁ (φ f) = c • φ (D₂ f) :=
  derivation_algHom_eq_of_X φ D₁ D₂ c
    (symp_index_cases (P := fun i => D₁ (φ (X i)) = c • φ (D₂ (X i))) h1 h2 h3 h4) f

/-- `Δ/4 = ∑ₖ ∂_{z̄_{2k−1}}∂_{z_{2k−1}} + ∂_{z̄_{2k}}∂_{z_{2k}}` in the symplectic numbering. -/
private theorem hzLapOp_symp (f : HZPoly (p + p)) :
    hzLapOp (p + p) f = ∑ k : Fin p, (pderiv (zbOdd k) (pderiv (zOdd k) f) +
      pderiv (zbEven k) (pderiv (zEven k) f)) := by
  simp only [hzLapOp, LinearMap.sum_apply, mul_apply_eq_comp, zVarDer_apply]
  rw [Fin.sum_univ_add, ← Finset.sum_add_distrib]
  rfl

/-- An algebra endomorphism with `φ⁴ = 1` mapping `U` into `V` and `V` into `U` maps `U` onto
`V`. -/
private theorem map_eq_of_four (φ : HZPoly (p + p) →ₐ[ℂ] HZPoly (p + p))
    (h4 : ∀ g, φ (φ (φ (φ g))) = g) {U V : Submodule ℂ (HZPoly (p + p))}
    (hUV : ∀ f ∈ U, φ f ∈ V) (hVU : ∀ f ∈ V, φ f ∈ U) : U.map φ.toLinearMap = V :=
  le_antisymm (Submodule.map_le_iff_le_comap.2 hUV) fun g hg =>
    ⟨φ (φ (φ g)), hVU _ (hUV _ (hVU _ hg)), h4 g⟩

/-- An algebra map moving the Euler operators to `A`, `B`, with `A = a'`, `B = b'` on
`P_{a,b}`, maps `P_{a,b}` into `P_{a',b'}`. -/
private theorem mem_sympPoly_of_euler (φ : HZPoly (p + p) →ₐ[ℂ] HZPoly (p + p))
    (A B : Module.End ℂ (HZPoly (p + p)))
    (hA : ∀ f, hzEulerDer (p + p) (φ f) = φ (A f))
    (hB : ∀ f, hzEulerDaggerDer (p + p) (φ f) = φ (B f)) {a b a' b' : ℤ}
    (hA' : ∀ f ∈ sympPoly p a b, A f = (a' : ℂ) • f)
    (hB' : ∀ f ∈ sympPoly p a b, B f = (b' : ℂ) • f)
    (hab : 0 ≤ a → 0 ≤ b → 0 ≤ a' ∧ 0 ≤ b') {f : HZPoly (p + p)} (hf : f ∈ sympPoly p a b) :
    φ f ∈ sympPoly p a' b' := by
  rcases lt_or_ge a 0 with ha | ha
  · rw [sympPoly_eq_bot_of_neg_left ha, Submodule.mem_bot] at hf
    rw [hf, map_zero]; exact zero_mem _
  rcases lt_or_ge b 0 with hb | hb
  · rw [sympPoly_eq_bot_of_neg_right hb, Submodule.mem_bot] at hf
    rw [hf, map_zero]; exact zero_mem _
  obtain ⟨ha', hb'⟩ := hab ha hb
  lift a' to ℕ using ha'
  lift b' to ℕ using hb'
  rw [sympPoly_natCast]
  refine mem_hzBihom_of_hzEulerDer ?_ ?_
  · rw [hA, hA' f hf, map_smul, Int.cast_natCast]
  · rw [hB, hB' f hf, map_smul, Int.cast_natCast]

private theorem mem_sympHarm_of (φ : HZPoly (p + p) →ₐ[ℂ] HZPoly (p + p))
    (hΔ : ∀ f, hzLapOp (p + p) (φ f) = φ (hzLapOp (p + p) f)) {a b a' b' : ℤ}
    (hP : ∀ f ∈ sympPoly p a b, φ f ∈ sympPoly p a' b') {f : HZPoly (p + p)}
    (hf : f ∈ sympHarm p a b) : φ f ∈ sympHarm p a' b' := by
  rw [mem_sympHarm] at hf ⊢
  exact ⟨hP f hf.1, by rw [hΔ, hf.2, map_zero]⟩

private theorem euler_of_mem {a b : ℤ} {f : HZPoly (p + p)} (hf : f ∈ sympPoly p a b) :
    (hzEulerDer (p + p) : Module.End ℂ (HZPoly (p + p))) f = (a : ℂ) • f := by
  rw [← hzEulerOp_eq]; exact hzEulerOp_of_mem_sympPoly hf

private theorem eulerDagger_of_mem {a b : ℤ} {f : HZPoly (p + p)} (hf : f ∈ sympPoly p a b) :
    (hzEulerDaggerDer (p + p) : Module.End ℂ (HZPoly (p + p))) f = (b : ℂ) • f := by
  rw [← hzEulerDaggerOp_eq]; exact hzEulerDaggerOp_of_mem_sympPoly hf

end Common

/-- Simplification on the variables for the substitutions below. -/
local macro "symp_var_tac" : tactic =>
  `(tactic| (intro j; simp [pderiv_X, Pi.single_apply]; try split_ifs <;> simp_all))

/-! ## The transformation `T` of `𝕁_{4p}` -/

section Twist

variable {p : ℕ}

/-- **The transformation `T` of the second complex structure `𝕁_{4p}`** [BDeSELS14b, §3, p. 13]:
`T[F]` substitutes `−z̄_{2k}`, `z̄_{2k−1}`, `−z_{2k}`, `z_{2k−1}` for `z_{2k−1}`, `z_{2k}`,
`z̄_{2k−1}`, `z̄_{2k}`. -/
def sympTwist (p : ℕ) : HZPoly (p + p) →ₐ[ℂ] HZPoly (p + p) :=
  aeval (sympVarFun (fun k => -X (zbEven k)) (fun k => X (zbOdd k)) (fun k => -X (zEven k))
    (fun k => X (zOdd k)))

@[simp] theorem sympTwist_zOdd (j : Fin p) : sympTwist p (X (zOdd j)) = -X (zbEven j) := by
  simp [sympTwist]
@[simp] theorem sympTwist_zEven (j : Fin p) : sympTwist p (X (zEven j)) = X (zbOdd j) := by
  simp [sympTwist]
@[simp] theorem sympTwist_zbOdd (j : Fin p) : sympTwist p (X (zbOdd j)) = -X (zEven j) := by
  simp [sympTwist]
@[simp] theorem sympTwist_zbEven (j : Fin p) : sympTwist p (X (zbEven j)) = X (zOdd j) := by
  simp [sympTwist]

/-- `T² = (−1)^{deg}`: `T(T xᵢ) = −xᵢ` on every variable. -/
theorem sympTwist_sympTwist_X (i : Fin (p + p + (p + p))) :
    sympTwist p (sympTwist p (X i)) = -X i := by
  induction i using symp_index_cases <;> simp

/-- The proof of [BDeSELS14b, Lemma 7] uses `T² = −1`, which fails: `T²` fixes the constants;
`T² = (−1)^{deg}` (`sympTwist_sympTwist_X`) is `−1` in odd degree only. -/
theorem sympTwist_sq_printed : ¬ ∀ f : HZPoly (p + p), sympTwist p (sympTwist p f) = -f := by
  intro h
  have := h 1
  rw [map_one, map_one, eq_neg_iff_add_eq_zero, one_add_one_eq_two] at this
  exact two_ne_zero this

/-- `T⁴ = 1`. -/
theorem sympTwist_four (f : HZPoly (p + p)) :
    sympTwist p (sympTwist p (sympTwist p (sympTwist p f))) = f := by
  have : (sympTwist p).comp ((sympTwist p).comp ((sympTwist p).comp (sympTwist p))) =
      AlgHom.id ℂ _ :=
    symp_algHom_ext (fun _ => by simp) (fun _ => by simp) (fun _ => by simp) (fun _ => by simp)
  exact congrArg (fun φ : HZPoly (p + p) →ₐ[ℂ] HZPoly (p + p) => φ f) this

/-- `T` as an algebra automorphism of `ℂ[z, z̄]`, with inverse `T³`. -/
def sympTwistEquiv (p : ℕ) : HZPoly (p + p) ≃ₐ[ℂ] HZPoly (p + p) :=
  AlgEquiv.ofAlgHom (sympTwist p) ((sympTwist p).comp ((sympTwist p).comp (sympTwist p)))
    (AlgHom.ext sympTwist_four) (AlgHom.ext sympTwist_four)

private theorem sympTwistEquiv_apply (f : HZPoly (p + p)) : sympTwistEquiv p f = sympTwist p f := rfl

/-- `T` is bijective. -/
theorem sympTwist_bijective : Function.Bijective (sympTwist p) := (sympTwistEquiv p).bijective

/-- `T` as a linear automorphism of `ℂ[z, z̄]`. -/
def sympTwistLinearEquiv (p : ℕ) : HZPoly (p + p) ≃ₗ[ℂ] HZPoly (p + p) :=
  (sympTwistEquiv p).toLinearEquiv

private theorem sympTwistLinearEquiv_apply (f : HZPoly (p + p)) :
    sympTwistLinearEquiv p f = sympTwist p f := rfl

/-! ### The chain rule, `Δ`, `|z|²` and the bidegree -/

private theorem pderiv_zOdd_sympTwist (k : Fin p) (f : HZPoly (p + p)) :
    pderiv (zOdd k) (sympTwist p f) = sympTwist p (pderiv (zbEven k) f) := by
  simpa using symp_derivation_algHom_eq (sympTwist p) (pderiv (zOdd k)) (pderiv (zbEven k)) 1
    (by symp_var_tac) (by symp_var_tac) (by symp_var_tac) (by symp_var_tac) f

private theorem pderiv_zEven_sympTwist (k : Fin p) (f : HZPoly (p + p)) :
    pderiv (zEven k) (sympTwist p f) = -sympTwist p (pderiv (zbOdd k) f) := by
  simpa using symp_derivation_algHom_eq (sympTwist p) (pderiv (zEven k)) (pderiv (zbOdd k)) (-1)
    (by symp_var_tac) (by symp_var_tac) (by symp_var_tac) (by symp_var_tac) f

private theorem pderiv_zbOdd_sympTwist (k : Fin p) (f : HZPoly (p + p)) :
    pderiv (zbOdd k) (sympTwist p f) = sympTwist p (pderiv (zEven k) f) := by
  simpa using symp_derivation_algHom_eq (sympTwist p) (pderiv (zbOdd k)) (pderiv (zEven k)) 1
    (by symp_var_tac) (by symp_var_tac) (by symp_var_tac) (by symp_var_tac) f

private theorem pderiv_zbEven_sympTwist (k : Fin p) (f : HZPoly (p + p)) :
    pderiv (zbEven k) (sympTwist p f) = -sympTwist p (pderiv (zOdd k) f) := by
  simpa using symp_derivation_algHom_eq (sympTwist p) (pderiv (zbEven k)) (pderiv (zOdd k)) (-1)
    (by symp_var_tac) (by symp_var_tac) (by symp_var_tac) (by symp_var_tac) f

private theorem hzLapOp_sympTwist (f : HZPoly (p + p)) :
    hzLapOp (p + p) (sympTwist p f) = sympTwist p (hzLapOp (p + p) f) := by
  rw [hzLapOp_symp, hzLapOp_symp, map_sum, ← Finset.sum_congr rfl fun k _ => add_comm _ _]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [pderiv_zOdd_sympTwist, pderiv_zbOdd_sympTwist, pderiv_zEven_sympTwist, map_neg,
    pderiv_zbEven_sympTwist, neg_neg, map_add, pderiv_comm (zEven k) (zbEven k),
    pderiv_comm (zOdd k) (zbOdd k)]

/-- `T` commutes with `Δ` [BDeSELS14b, §3, p. 13]. -/
theorem sympTwist_comm_hzLapOp :
    (sympTwist p).toLinearMap * hzLapOp (p + p) = hzLapOp (p + p) * (sympTwist p).toLinearMap :=
  LinearMap.ext fun f => (hzLapOp_sympTwist f).symm

private theorem sympTwist_hzNormSq : sympTwist p (hzNormSq (p + p)) = hzNormSq (p + p) := by
  simp only [hzNormSq_symp, map_sum, map_add, map_mul, sympTwist_zOdd, sympTwist_zEven,
    sympTwist_zbOdd, sympTwist_zbEven]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- `T` commutes with `|z|²`. -/
theorem sympTwist_comm_hzNormSqOp :
    (sympTwist p).toLinearMap * hzNormSqOp (p + p) =
      hzNormSqOp (p + p) * (sympTwist p).toLinearMap :=
  LinearMap.ext fun f => by
    simp [hzNormSqOp_apply, sympTwist_hzNormSq]

private theorem hzEulerDer_sympTwist (f : HZPoly (p + p)) :
    hzEulerDer (p + p) (sympTwist p f) = sympTwist p (hzEulerDaggerDer (p + p) f) := by
  simpa using symp_derivation_algHom_eq (sympTwist p) (hzEulerDer (p + p))
    (hzEulerDaggerDer (p + p)) 1 (by symp_var_tac) (by symp_var_tac) (by symp_var_tac)
    (by symp_var_tac) f

private theorem hzEulerDaggerDer_sympTwist (f : HZPoly (p + p)) :
    hzEulerDaggerDer (p + p) (sympTwist p f) = sympTwist p (hzEulerDer (p + p) f) := by
  simpa using symp_derivation_algHom_eq (sympTwist p) (hzEulerDaggerDer (p + p))
    (hzEulerDer (p + p)) 1 (by symp_var_tac) (by symp_var_tac) (by symp_var_tac)
    (by symp_var_tac) f

/-- `T : P_{a,b} → P_{b,a}`. -/
private theorem sympTwist_mem_sympPoly {a b : ℤ} {f : HZPoly (p + p)} (hf : f ∈ sympPoly p a b) :
    sympTwist p f ∈ sympPoly p b a :=
  mem_sympPoly_of_euler (sympTwist p) (hzEulerDaggerDer (p + p)) (hzEulerDer (p + p))
    hzEulerDer_sympTwist hzEulerDaggerDer_sympTwist (fun _ h => eulerDagger_of_mem h)
    (fun _ h => euler_of_mem h) (fun ha hb => ⟨hb, ha⟩) hf

/-- `T : H_{a,b} → H_{b,a}` [BDeSELS14b, §3, p. 13]. -/
private theorem sympTwist_mem_sympHarm {a b : ℤ} {f : HZPoly (p + p)} (hf : f ∈ sympHarm p a b) :
    sympTwist p f ∈ sympHarm p b a :=
  mem_sympHarm_of (sympTwist p) hzLapOp_sympTwist (fun _ h => sympTwist_mem_sympPoly h) hf

/-- **`T` maps `P_{a,b}` onto `P_{b,a}`**. -/
theorem map_sympTwist_sympPoly (a b : ℤ) :
    (sympPoly p a b).map (sympTwist p).toLinearMap = sympPoly p b a :=
  map_eq_of_four _ sympTwist_four (fun _ h => sympTwist_mem_sympPoly h)
    (fun _ h => sympTwist_mem_sympPoly h)

/-- **`T` maps `H_{a,b}` onto `H_{b,a}`** [BDeSELS14b, §3, p. 13]. -/
theorem map_sympTwist_sympHarm (a b : ℤ) :
    (sympHarm p a b).map (sympTwist p).toLinearMap = sympHarm p b a :=
  map_eq_of_four _ sympTwist_four (fun _ h => sympTwist_mem_sympHarm h)
    (fun _ h => sympTwist_mem_sympHarm h)

/-! ### Lemma 7 and Corollary 6 -/

private theorem sympEDagger_sympTwist (f : HZPoly (p + p)) :
    sympEDagger p (sympTwist p f) = -sympTwist p (sympE p f) := by
  simpa [sympEDagger_apply, sympE_apply] using symp_derivation_algHom_eq (sympTwist p)
    (sympEDaggerDer p) (sympEDer p) (-1) (by symp_var_tac) (by symp_var_tac) (by symp_var_tac)
    (by symp_var_tac) f

private theorem sympE_sympTwist (f : HZPoly (p + p)) :
    sympE p (sympTwist p f) = -sympTwist p (sympEDagger p f) := by
  simpa [sympEDagger_apply, sympE_apply] using symp_derivation_algHom_eq (sympTwist p)
    (sympEDer p) (sympEDaggerDer p) (-1) (by symp_var_tac) (by symp_var_tac) (by symp_var_tac)
    (by symp_var_tac) f

/-- **[BDeSELS14b, Lemma 7]**: `𝓔†T = −T𝓔`. -/
theorem sympEDagger_mul_sympTwist :
    sympEDagger p * (sympTwist p).toLinearMap = -((sympTwist p).toLinearMap * sympE p) :=
  LinearMap.ext sympEDagger_sympTwist

/-- **[BDeSELS14b, Lemma 7]**: `𝓔T = −T𝓔†`. -/
theorem sympE_mul_sympTwist :
    sympE p * (sympTwist p).toLinearMap = -((sympTwist p).toLinearMap * sympEDagger p) :=
  LinearMap.ext sympE_sympTwist

/-- **[BDeSELS14b, Corollary 6]**: `F ∈ ker 𝓔 ⇒ T[F] ∈ ker 𝓔†`. -/
private theorem sympEDagger_sympTwist_eq_zero {f : HZPoly (p + p)} (hf : sympE p f = 0) :
    sympEDagger p (sympTwist p f) = 0 := by
  rw [sympEDagger_sympTwist, hf, map_zero, neg_zero]

/-- **[BDeSELS14b, Corollary 6]**: `F ∈ ker 𝓔† ⇒ T[F] ∈ ker 𝓔`. -/
private theorem sympE_sympTwist_eq_zero {f : HZPoly (p + p)} (hf : sympEDagger p f = 0) :
    sympE p (sympTwist p f) = 0 := by
  rw [sympE_sympTwist, hf, map_zero, neg_zero]

/-- **[BDeSELS14b, Corollary 6]**: `T` is an isomorphism `H^S_{a,b} → H^{S†}_{b,a}`,
`H^S_{a,b} = H_{a,b} ∩ ker 𝓔`, `H^{S†}_{a,b} = H_{a,b} ∩ ker 𝓔†`. -/
theorem map_sympTwist_sympHarm_inf_ker (a b : ℤ) :
    (sympHarm p a b ⊓ LinearMap.ker (sympE p)).map (sympTwist p).toLinearMap =
      sympHarm p b a ⊓ LinearMap.ker (sympEDagger p) :=
  map_eq_of_four _ sympTwist_four
    (fun _ h => ⟨sympTwist_mem_sympHarm h.1, sympEDagger_sympTwist_eq_zero h.2⟩)
    (fun _ h => ⟨sympTwist_mem_sympHarm h.1, sympE_sympTwist_eq_zero h.2⟩)

/-- **[BDeSELS14b, Corollary 6]**, converse: `T` is an isomorphism `H^{S†}_{a,b} → H^S_{b,a}`. -/
private theorem map_sympTwist_sympHarm_inf_ker_sympEDagger (a b : ℤ) :
    (sympHarm p a b ⊓ LinearMap.ker (sympEDagger p)).map (sympTwist p).toLinearMap =
      sympHarm p b a ⊓ LinearMap.ker (sympE p) :=
  map_eq_of_four _ sympTwist_four
    (fun _ h => ⟨sympTwist_mem_sympHarm h.1, sympE_sympTwist_eq_zero h.2⟩)
    (fun _ h => ⟨sympTwist_mem_sympHarm h.1, sympEDagger_sympTwist_eq_zero h.2⟩)

end Twist

/-! ## The transformations of `𝕂_{4p}` and `𝕀_{4p}` (Remark 4) -/

section TwistK

variable {p : ℕ}

open Complex in
/-- **The transformation of the third complex structure `𝕂_{4p}`** [BDeSELS14b, Remark 4]:
`z_{2k−1} ↦ iz̄_{2k}`, `z_{2k} ↦ −iz̄_{2k−1}`, `z̄_{2k−1} ↦ −iz_{2k}`, `z̄_{2k} ↦ iz_{2k−1}`. -/
def sympTwistK (p : ℕ) : HZPoly (p + p) →ₐ[ℂ] HZPoly (p + p) :=
  aeval (sympVarFun (fun k => I • X (zbEven k)) (fun k => -I • X (zbOdd k))
    (fun k => -I • X (zEven k)) (fun k => I • X (zOdd k)))

open Complex

@[simp] theorem sympTwistK_zOdd (j : Fin p) : sympTwistK p (X (zOdd j)) = I • X (zbEven j) := by
  simp [sympTwistK]
@[simp] theorem sympTwistK_zEven (j : Fin p) :
    sympTwistK p (X (zEven j)) = -I • X (zbOdd j) := by
  simp [sympTwistK]
@[simp] theorem sympTwistK_zbOdd (j : Fin p) :
    sympTwistK p (X (zbOdd j)) = -I • X (zEven j) := by
  simp [sympTwistK]
@[simp] theorem sympTwistK_zbEven (j : Fin p) : sympTwistK p (X (zbEven j)) = I • X (zOdd j) := by
  simp [sympTwistK]

/-- `𝕂⁴ = 1`. -/
private theorem sympTwistK_four (f : HZPoly (p + p)) :
    sympTwistK p (sympTwistK p (sympTwistK p (sympTwistK p f))) = f := by
  have : (sympTwistK p).comp ((sympTwistK p).comp ((sympTwistK p).comp (sympTwistK p))) =
      AlgHom.id ℂ _ :=
    symp_algHom_ext (fun _ => by simp [smul_smul]) (fun _ => by simp [smul_smul])
      (fun _ => by simp [smul_smul]) (fun _ => by simp [smul_smul])
  exact congrArg (fun φ : HZPoly (p + p) →ₐ[ℂ] HZPoly (p + p) => φ f) this

private theorem pderiv_zOdd_sympTwistK (k : Fin p) (f : HZPoly (p + p)) :
    pderiv (zOdd k) (sympTwistK p f) = I • sympTwistK p (pderiv (zbEven k) f) :=
  symp_derivation_algHom_eq (sympTwistK p) (pderiv (zOdd k)) (pderiv (zbEven k)) I
    (by symp_var_tac) (by symp_var_tac) (by symp_var_tac) (by symp_var_tac) f

private theorem pderiv_zEven_sympTwistK (k : Fin p) (f : HZPoly (p + p)) :
    pderiv (zEven k) (sympTwistK p f) = -I • sympTwistK p (pderiv (zbOdd k) f) :=
  symp_derivation_algHom_eq (sympTwistK p) (pderiv (zEven k)) (pderiv (zbOdd k)) (-I)
    (by symp_var_tac) (by symp_var_tac) (by symp_var_tac) (by symp_var_tac) f

private theorem pderiv_zbOdd_sympTwistK (k : Fin p) (f : HZPoly (p + p)) :
    pderiv (zbOdd k) (sympTwistK p f) = -I • sympTwistK p (pderiv (zEven k) f) :=
  symp_derivation_algHom_eq (sympTwistK p) (pderiv (zbOdd k)) (pderiv (zEven k)) (-I)
    (by symp_var_tac) (by symp_var_tac) (by symp_var_tac) (by symp_var_tac) f

private theorem pderiv_zbEven_sympTwistK (k : Fin p) (f : HZPoly (p + p)) :
    pderiv (zbEven k) (sympTwistK p f) = I • sympTwistK p (pderiv (zOdd k) f) :=
  symp_derivation_algHom_eq (sympTwistK p) (pderiv (zbEven k)) (pderiv (zOdd k)) I
    (by symp_var_tac) (by symp_var_tac) (by symp_var_tac) (by symp_var_tac) f

private theorem hzLapOp_sympTwistK (f : HZPoly (p + p)) :
    hzLapOp (p + p) (sympTwistK p f) = sympTwistK p (hzLapOp (p + p) f) := by
  rw [hzLapOp_symp, hzLapOp_symp, map_sum, ← Finset.sum_congr rfl fun k _ => add_comm _ _]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [pderiv_zOdd_sympTwistK, Derivation.map_smul, pderiv_zbOdd_sympTwistK,
    pderiv_zEven_sympTwistK, Derivation.map_smul, pderiv_zbEven_sympTwistK, smul_smul,
    smul_smul, map_add,
    pderiv_comm (zEven k) (zbEven k), pderiv_comm (zOdd k) (zbOdd k)]
  simp

private theorem hzEulerDer_sympTwistK (f : HZPoly (p + p)) :
    hzEulerDer (p + p) (sympTwistK p f) = sympTwistK p (hzEulerDaggerDer (p + p) f) := by
  simpa using symp_derivation_algHom_eq (sympTwistK p) (hzEulerDer (p + p))
    (hzEulerDaggerDer (p + p)) 1 (by symp_var_tac) (by symp_var_tac) (by symp_var_tac)
    (by symp_var_tac) f

private theorem hzEulerDaggerDer_sympTwistK (f : HZPoly (p + p)) :
    hzEulerDaggerDer (p + p) (sympTwistK p f) = sympTwistK p (hzEulerDer (p + p) f) := by
  simpa using symp_derivation_algHom_eq (sympTwistK p) (hzEulerDaggerDer (p + p))
    (hzEulerDer (p + p)) 1 (by symp_var_tac) (by symp_var_tac) (by symp_var_tac)
    (by symp_var_tac) f

private theorem sympTwistK_mem_sympHarm {a b : ℤ} {f : HZPoly (p + p)} (hf : f ∈ sympHarm p a b) :
    sympTwistK p f ∈ sympHarm p b a :=
  mem_sympHarm_of (sympTwistK p) hzLapOp_sympTwistK (fun _ h =>
    mem_sympPoly_of_euler (sympTwistK p) (hzEulerDaggerDer (p + p)) (hzEulerDer (p + p))
      hzEulerDer_sympTwistK hzEulerDaggerDer_sympTwistK (fun _ h => eulerDagger_of_mem h)
      (fun _ h => euler_of_mem h) (fun ha hb => ⟨hb, ha⟩) h) hf

/-- `𝓔†𝕂 = 𝕂𝓔`: for `𝕂` the sign of [BDeSELS14b, Lemma 7] is `+`. -/
private theorem sympEDagger_sympTwistK (f : HZPoly (p + p)) :
    sympEDagger p (sympTwistK p f) = sympTwistK p (sympE p f) := by
  simpa [sympEDagger_apply, sympE_apply] using symp_derivation_algHom_eq (sympTwistK p)
    (sympEDaggerDer p) (sympEDer p) 1 (by symp_var_tac) (by symp_var_tac) (by symp_var_tac)
    (by symp_var_tac) f

/-- `𝓔𝕂 = 𝕂𝓔†`. -/
private theorem sympE_sympTwistK (f : HZPoly (p + p)) :
    sympE p (sympTwistK p f) = sympTwistK p (sympEDagger p f) := by
  simpa [sympEDagger_apply, sympE_apply] using symp_derivation_algHom_eq (sympTwistK p)
    (sympEDer p) (sympEDaggerDer p) 1 (by symp_var_tac) (by symp_var_tac) (by symp_var_tac)
    (by symp_var_tac) f

/-- **[BDeSELS14b, Remark 4]**: the transformation of `𝕂_{4p}` is an isomorphism
`H^S_{a,b} → H^{S†}_{b,a}`. -/
theorem map_sympTwistK_sympHarm_inf_ker (a b : ℤ) :
    (sympHarm p a b ⊓ LinearMap.ker (sympE p)).map (sympTwistK p).toLinearMap =
      sympHarm p b a ⊓ LinearMap.ker (sympEDagger p) :=
  map_eq_of_four _ sympTwistK_four
    (fun _ h => ⟨sympTwistK_mem_sympHarm h.1, by
      rw [SetLike.mem_coe, LinearMap.mem_ker,
        sympEDagger_sympTwistK, LinearMap.mem_ker.1 h.2, map_zero]⟩)
    (fun _ h => ⟨sympTwistK_mem_sympHarm h.1, by
      rw [SetLike.mem_coe, LinearMap.mem_ker,
        sympE_sympTwistK, LinearMap.mem_ker.1 h.2, map_zero]⟩)

end TwistK

section TwistI

variable {p : ℕ}

open Complex in
/-- **The transformation of the first complex structure `𝕀_{4p}`** (our reading of
[BDeSELS14b, Remark 4], which does not write it out): `z ↦ iz`, `z̄ ↦ −iz̄`, the action of `𝕀_{4p}`
as the rotation by `i` of `ℂ^{2p}`. -/
def sympTwistI (p : ℕ) : HZPoly (p + p) →ₐ[ℂ] HZPoly (p + p) :=
  aeval (sympVarFun (fun k => I • X (zOdd k)) (fun k => I • X (zEven k))
    (fun k => -I • X (zbOdd k)) (fun k => -I • X (zbEven k)))

open Complex

@[simp] theorem sympTwistI_zOdd (j : Fin p) : sympTwistI p (X (zOdd j)) = I • X (zOdd j) := by
  simp [sympTwistI]
@[simp] theorem sympTwistI_zEven (j : Fin p) : sympTwistI p (X (zEven j)) = I • X (zEven j) := by
  simp [sympTwistI]
@[simp] theorem sympTwistI_zbOdd (j : Fin p) :
    sympTwistI p (X (zbOdd j)) = -I • X (zbOdd j) := by
  simp [sympTwistI]
@[simp] theorem sympTwistI_zbEven (j : Fin p) :
    sympTwistI p (X (zbEven j)) = -I • X (zbEven j) := by
  simp [sympTwistI]

/-- `𝕀⁴ = 1`. -/
private theorem sympTwistI_four (f : HZPoly (p + p)) :
    sympTwistI p (sympTwistI p (sympTwistI p (sympTwistI p f))) = f := by
  have : (sympTwistI p).comp ((sympTwistI p).comp ((sympTwistI p).comp (sympTwistI p))) =
      AlgHom.id ℂ _ :=
    symp_algHom_ext (fun _ => by simp [smul_smul]) (fun _ => by simp [smul_smul])
      (fun _ => by simp [smul_smul]) (fun _ => by simp [smul_smul])
  exact congrArg (fun φ : HZPoly (p + p) →ₐ[ℂ] HZPoly (p + p) => φ f) this

private theorem pderiv_zOdd_sympTwistI (k : Fin p) (f : HZPoly (p + p)) :
    pderiv (zOdd k) (sympTwistI p f) = I • sympTwistI p (pderiv (zOdd k) f) :=
  symp_derivation_algHom_eq (sympTwistI p) (pderiv (zOdd k)) (pderiv (zOdd k)) I
    (by symp_var_tac) (by symp_var_tac) (by symp_var_tac) (by symp_var_tac) f

private theorem pderiv_zEven_sympTwistI (k : Fin p) (f : HZPoly (p + p)) :
    pderiv (zEven k) (sympTwistI p f) = I • sympTwistI p (pderiv (zEven k) f) :=
  symp_derivation_algHom_eq (sympTwistI p) (pderiv (zEven k)) (pderiv (zEven k)) I
    (by symp_var_tac) (by symp_var_tac) (by symp_var_tac) (by symp_var_tac) f

private theorem pderiv_zbOdd_sympTwistI (k : Fin p) (f : HZPoly (p + p)) :
    pderiv (zbOdd k) (sympTwistI p f) = -I • sympTwistI p (pderiv (zbOdd k) f) :=
  symp_derivation_algHom_eq (sympTwistI p) (pderiv (zbOdd k)) (pderiv (zbOdd k)) (-I)
    (by symp_var_tac) (by symp_var_tac) (by symp_var_tac) (by symp_var_tac) f

private theorem pderiv_zbEven_sympTwistI (k : Fin p) (f : HZPoly (p + p)) :
    pderiv (zbEven k) (sympTwistI p f) = -I • sympTwistI p (pderiv (zbEven k) f) :=
  symp_derivation_algHom_eq (sympTwistI p) (pderiv (zbEven k)) (pderiv (zbEven k)) (-I)
    (by symp_var_tac) (by symp_var_tac) (by symp_var_tac) (by symp_var_tac) f

private theorem hzLapOp_sympTwistI (f : HZPoly (p + p)) :
    hzLapOp (p + p) (sympTwistI p f) = sympTwistI p (hzLapOp (p + p) f) := by
  rw [hzLapOp_symp, hzLapOp_symp, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [pderiv_zOdd_sympTwistI, Derivation.map_smul, pderiv_zbOdd_sympTwistI,
    pderiv_zEven_sympTwistI, Derivation.map_smul, pderiv_zbEven_sympTwistI, smul_smul,
    smul_smul, map_add]
  simp

private theorem hzEulerDer_sympTwistI (f : HZPoly (p + p)) :
    hzEulerDer (p + p) (sympTwistI p f) = sympTwistI p (hzEulerDer (p + p) f) := by
  simpa using symp_derivation_algHom_eq (sympTwistI p) (hzEulerDer (p + p))
    (hzEulerDer (p + p)) 1 (by symp_var_tac) (by symp_var_tac) (by symp_var_tac)
    (by symp_var_tac) f

private theorem hzEulerDaggerDer_sympTwistI (f : HZPoly (p + p)) :
    hzEulerDaggerDer (p + p) (sympTwistI p f) = sympTwistI p (hzEulerDaggerDer (p + p) f) := by
  simpa using symp_derivation_algHom_eq (sympTwistI p) (hzEulerDaggerDer (p + p))
    (hzEulerDaggerDer (p + p)) 1 (by symp_var_tac) (by symp_var_tac) (by symp_var_tac)
    (by symp_var_tac) f

private theorem sympTwistI_mem_sympHarm {a b : ℤ} {f : HZPoly (p + p)} (hf : f ∈ sympHarm p a b) :
    sympTwistI p f ∈ sympHarm p a b :=
  mem_sympHarm_of (sympTwistI p) hzLapOp_sympTwistI (fun _ h =>
    mem_sympPoly_of_euler (sympTwistI p) (hzEulerDer (p + p)) (hzEulerDaggerDer (p + p))
      hzEulerDer_sympTwistI hzEulerDaggerDer_sympTwistI (fun _ h => euler_of_mem h)
      (fun _ h => eulerDagger_of_mem h) (fun ha hb => ⟨ha, hb⟩) h) hf

/-- `𝓔𝕀 = −𝕀𝓔`. -/
private theorem sympE_sympTwistI (f : HZPoly (p + p)) :
    sympE p (sympTwistI p f) = -sympTwistI p (sympE p f) := by
  simpa [sympE_apply] using symp_derivation_algHom_eq (sympTwistI p)
    (sympEDer p) (sympEDer p) (-1) (by symp_var_tac) (by symp_var_tac) (by symp_var_tac)
    (by symp_var_tac) f

/-- `𝓔†𝕀 = −𝕀𝓔†`. -/
private theorem sympEDagger_sympTwistI (f : HZPoly (p + p)) :
    sympEDagger p (sympTwistI p f) = -sympTwistI p (sympEDagger p f) := by
  simpa [sympEDagger_apply] using symp_derivation_algHom_eq (sympTwistI p)
    (sympEDaggerDer p) (sympEDaggerDer p) (-1) (by symp_var_tac) (by symp_var_tac)
    (by symp_var_tac) (by symp_var_tac) f

/-- **[BDeSELS14b, Remark 4]**: the transformation of `𝕀_{4p}` is an automorphism of
`H^S_{a,b} = H_{a,b} ∩ ker 𝓔`. -/
theorem map_sympTwistI_sympHarm_inf_ker_sympE (a b : ℤ) :
    (sympHarm p a b ⊓ LinearMap.ker (sympE p)).map (sympTwistI p).toLinearMap =
      sympHarm p a b ⊓ LinearMap.ker (sympE p) :=
  map_eq_of_four _ sympTwistI_four
    (fun _ h => ⟨sympTwistI_mem_sympHarm h.1, by
      rw [SetLike.mem_coe, LinearMap.mem_ker,
        sympE_sympTwistI, LinearMap.mem_ker.1 h.2, map_zero, neg_zero]⟩)
    (fun _ h => ⟨sympTwistI_mem_sympHarm h.1, by
      rw [SetLike.mem_coe, LinearMap.mem_ker,
        sympE_sympTwistI, LinearMap.mem_ker.1 h.2, map_zero, neg_zero]⟩)

/-- **[BDeSELS14b, Remark 4]**: the transformation of `𝕀_{4p}` is an automorphism of
`H^{S†}_{a,b} = H_{a,b} ∩ ker 𝓔†`. -/
theorem map_sympTwistI_sympHarm_inf_ker_sympEDagger (a b : ℤ) :
    (sympHarm p a b ⊓ LinearMap.ker (sympEDagger p)).map (sympTwistI p).toLinearMap =
      sympHarm p a b ⊓ LinearMap.ker (sympEDagger p) :=
  map_eq_of_four _ sympTwistI_four
    (fun _ h => ⟨sympTwistI_mem_sympHarm h.1, by
      rw [SetLike.mem_coe, LinearMap.mem_ker,
        sympEDagger_sympTwistI, LinearMap.mem_ker.1 h.2, map_zero, neg_zero]⟩)
    (fun _ h => ⟨sympTwistI_mem_sympHarm h.1, by
      rw [SetLike.mem_coe, LinearMap.mem_ker,
        sympEDagger_sympTwistI, LinearMap.mem_ker.1 h.2, map_zero, neg_zero]⟩)

end TwistI

end ClassicalAnalysis
