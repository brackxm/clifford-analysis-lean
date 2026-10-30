/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Smooth.SeparatelyMonogenic
public import Mathlib.Analysis.Calculus.Deriv.ZPow
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# Separately monogenic functions in `Spin(2) × ⋯ × Spin(2)`-invariant domains

[DSS92, II.3.4.2, pp. 249–251] treats separately monogenic functions for the decomposition
`ℝ²ⁿ = ℝ² × ⋯ × ℝ²` in polar coordinates `x_{2j−1} = r_j cos θ_j`, `x_{2j} = r_j sin θ_j`, with
`i_j = −e_{2j−1} e_{2j}` (`pairUnit`, `Smooth/SeparatelyMonogenic.lean`), and arrives at the
form (3.9), `Π_{(k)} f = (∏ z_j^{γ_j}) C'_γ`, `z_j = x_{2j−1} + i_j x_{2j}`, p. 251. This file
formalizes the algebra and the one-variable equations of that subsection, and the converse
direction of (3.9) for every family of holomorphic functions.

* The real algebra map `ψ_j : ℂ → ℂ_{2n}`, `a + bi ↦ a + b i_j` (`pairComplexHom`), so that
  `ψ_j(x_{2j−1} + i x_{2j}) = z_j` (`pairComplexHom_pairCoord`), `ψ_j(e^{iθ}) = cos θ + i_j sin θ`
  (`pairComplexHom_exp`), and in polar coordinates `ψ_j(z^γ) = r^γ e^{i_j γ θ}`
  (`pairCoord_eq_polar`, `pairComplexHom_polar_zpow`). The factors `ψ_j(c_j)` of different
  planes commute, and `ψ_1(c_1) ⋯ ψ_n(c_n)` is `pairProd` (`pairProd_mul`,
  `pairProd_ofReal_mul`).
* `ω_j = e_{2j−1} cos θ_j + e_{2j} sin θ_j = e^{−i_jθ_j} e_{2j−1}` (`pairDirection`,
  `pairDirection_eq`), `ω_j` anticommutes with `i_j` (`pairDirection_mul_pairUnit`),
  `ω_j e^{i_jθ_jk_j} = e^{−(k_j+1) i_jθ_j} e_{2j−1}` (`pairDirection_mul_pairComplexHom_exp`),
  and the product formula of p. 250,
  `ω_1^{σ_1} ⋯ ω_n^{σ_n} e^{i_1θ_1k_1} ⋯ e^{i_nθ_nk_n} =
  e^{i_1θ_1γ_1} ⋯ e^{i_nθ_nγ_n} e_1^{σ_1} e_3^{σ_2} ⋯ e_{2n−1}^{σ_n}`,
  `γ_j = (−1)^{σ_j} k_j − σ_j` (`pairDirectionProd_mul_pairProd_exp`).
* The radial equation (3.6), `(∂_r − γ/r) A = 0`, has the solutions (3.7), `A(r) = r^γ A(1)`
  (`eq_rpow_smul_of_deriv_eq`); the angular equation `i_j ∂_θ g = −k g` (`Γ_{ω_j} = i_j ∂_{θ_j}`,
  p. 250) has the solutions (3.8), `g(θ) = e^{i_jθk} g(0)`
  (`eq_pairComplexHom_exp_smul_of_deriv`).
* For functions `h_j` holomorphic in one complex variable,
  `x ↦ ψ_1(h_1(x_1 + i x_2)) ⋯ ψ_n(h_n(x_{2n−1} + i x_{2n})) C` is separately monogenic
  (`isSeparatelyMonogenicOn_pairProdFun`); in particular the functions (3.9),
  `z_1^{γ_1} ⋯ z_n^{γ_n} C'`, `γ ∈ ℤⁿ`, are separately monogenic where `z_j ≠ 0` for `γ_j < 0`
  (`isSeparatelyMonogenicOn_pairProd_zpow`), with the polar form
  `(∏ r_j^{γ_j}) e^{i_1θ_1γ_1} ⋯ e^{i_nθ_nγ_n}` of p. 251 (`pairProd_zpow_eq_polar`).
* For `m_1 = ⋯ = m_n = 2` the Fueter variable of [DSS92, II.3.3, p. 245] is
  `z_j^{(2)} = x_{2j} − e_{2j} e_{2j−1} x_{2j−1} = ψ_j(−i(x_{2j−1} + i x_{2j}))`
  (`pairComplexHom_fueter`), and the products `(z_1^{(2)})^{k_1} ⋯ (z_n^{(2)})^{k_n} C` are
  separately monogenic (`isSeparatelyMonogenicOn_pairProd_fueter`), the planar case of
  Theorem 3.3.1 (i) without the homogeneity.

Deviations from the source. The source derives (3.9) from the Laurent expansion
`f = ∑ Π_{(k)} f` of a separately monogenic `f` (Theorem 2.3.3, (2.6)–(2.7), (2.14)); here
the converse is proved, that the functions of the form (3.9) are separately monogenic, for
general holomorphic factors; the expansion and the derivation of (3.9) from it are not
formalized. The source's `e^{i_jθ_jk_j}` is `ψ_j(e^{iθ_jk_j})` (the exponential series is not
used), its `k_j ∈ ℕ` are real numbers in the algebraic identities, and its exponent
`(−1)^{σ_j} k_j − σ_j` is written `−k_j − 1` for `σ_j = 1` and `k_j` for `σ_j = 0`. The
equations (3.6) and (3.8) are solved in one variable, the other variables held fixed. The
source's `x_{2j−1}, x_{2j}` are the coordinates `2j, 2j + 1` of `Fin (2n)`, as in
`Smooth/SeparatelyMonogenic.lean`.

Not formalized: the regularity Theorem 3.2.1 (it rests on Siciak's theorem on separately analytic
functions), the Cauchy formula on product domains 3.2.2 (manifolds with boundary in each factor; for
two balls it is `Harmonic/Polyaxial/SeparatelyMonogenicCauchy.lean`), the general decompositions `ℝ^{m_1} × ⋯
× ℝ^{m_n}` of §3.3 (the Fueter basis of Theorem 3.3.1 (ii); the Taylor series 3.3.2 is
`Polyaxial/SeparatelyMonogenicTaylor.lean` for two blocks of dimension at least `2`, the biaxial
decomposition 3.3.3 is `Spherical/Polyaxial/BiaxialDecomposition.lean`), which rest on the expansion in
spherical monogenics of §2; the system (3.4) of §3.4.1 is
`Spherical/Polyaxial/SeparatelyMonogenicLaurent.lean`, in its polynomial form.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open TensorProduct

namespace CliffordAnalysis

section Algebra

variable {n : ℕ}

/-- The real algebra map `ℂ → ℂ_{2n}`, `a + bi ↦ a + b i_j`, onto the plane of `1` and
`i_j = −e_{2j−1} e_{2j}`. -/
def pairComplexHom (j : Fin n) : ℂ →ₐ[ℝ] ComplexEuclideanClifford (2 * n) :=
  Complex.liftAux (pairUnit j) (pairUnit_mul_self j)

theorem pairComplexHom_apply (j : Fin n) (c : ℂ) :
    pairComplexHom j c = algebraMap ℝ _ c.re + c.im • pairUnit j :=
  Complex.liftAux_apply _ _ c

theorem pairComplexHom_I (j : Fin n) : pairComplexHom j Complex.I = pairUnit j :=
  Complex.liftAux_apply_I _ _

theorem pairComplexHom_mem (j : Fin n) (c : ℂ) : pairComplexHom j c ∈ pairSubalgebra n := by
  have h : pairComplexHom j c ∈ (pairSubalgebra n).restrictScalars ℝ := by
    rw [pairComplexHom_apply]
    exact Subalgebra.add_mem _ (Subalgebra.algebraMap_mem _ _)
      (Subalgebra.smul_mem _ (pairUnit_mem j) _)
  exact h

/-- The factor `ψ_j(c_j)` in the commutative subalgebra. -/
def pairFactor (c : Fin n → ℂ) (j : Fin n) : pairSubalgebra n :=
  ⟨pairComplexHom j (c j), pairComplexHom_mem j (c j)⟩

/-- The product `ψ_1(c_1) ⋯ ψ_n(c_n)` of `ℂ_{2n}`, its factors commuting. -/
def pairProd (c : Fin n → ℂ) : ComplexEuclideanClifford (2 * n) :=
  ((∏ j, pairFactor c j : pairSubalgebra n) : ComplexEuclideanClifford (2 * n))

/-- The product of the factors other than the `j`-th. -/
def pairProdRest (c : Fin n → ℂ) (j : Fin n) : ComplexEuclideanClifford (2 * n) :=
  ((∏ k ∈ Finset.univ.erase j, pairFactor c k : pairSubalgebra n) :
    ComplexEuclideanClifford (2 * n))

theorem pairProd_eq_mul (c : Fin n → ℂ) (j : Fin n) :
    pairProd c = pairComplexHom j (c j) * pairProdRest c j := by
  unfold pairProd pairProdRest
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  rfl

theorem pairProdRest_congr {c d : Fin n → ℂ} {j : Fin n} (h : ∀ k, k ≠ j → c k = d k) :
    pairProdRest c j = pairProdRest d j := by
  unfold pairProdRest
  congr 1
  refine Finset.prod_congr rfl fun k hk => ?_
  simp [pairFactor, h k (Finset.ne_of_mem_erase hk)]

theorem pairProd_mul (c d : Fin n → ℂ) : pairProd (c * d) = pairProd c * pairProd d := by
  unfold pairProd
  rw [← Subalgebra.coe_mul, ← Finset.prod_mul_distrib]
  congr 2
  funext j
  exact Subtype.ext (map_mul (pairComplexHom j) (c j) (d j))

theorem pairProd_ofReal_mul (r : Fin n → ℝ) (c : Fin n → ℂ) :
    pairProd (fun j => (r j : ℂ) * c j) = (∏ j, r j) • pairProd c := by
  have h : (fun j => (r j : ℂ) * c j) = (fun j => (r j : ℂ)) * c := rfl
  rw [h, pairProd_mul]
  have hr : ∀ ρ : ℝ, algebraMap ℂ (ComplexEuclideanClifford (2 * n)) ρ =
      algebraMap ℝ (ComplexEuclideanClifford (2 * n)) ρ := fun ρ =>
    (IsScalarTower.algebraMap_apply ℝ ℂ (ComplexEuclideanClifford (2 * n)) ρ).symm
  have h1 : pairProd (fun j => (r j : ℂ)) = algebraMap ℝ _ (∏ j, r j) := by
    have e : ∀ j, pairFactor (fun j => (r j : ℂ)) j = algebraMap ℂ (pairSubalgebra n) (r j) :=
      fun j => Subtype.ext <| by
        simp only [pairFactor, Subalgebra.coe_algebraMap, hr]
        exact (pairComplexHom j).commutes (r j)
    unfold pairProd
    simp only [e, ← map_prod, Subalgebra.coe_algebraMap]
    rw [← hr]
    push_cast
    rfl
  rw [h1, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]

/-- `e^{i_j θ} = cos θ + i_j sin θ`. -/
theorem pairComplexHom_exp (j : Fin n) (t : ℝ) :
    pairComplexHom j (Complex.exp (t * Complex.I)) =
      algebraMap ℝ _ (Real.cos t) + Real.sin t • pairUnit j := by
  rw [pairComplexHom_apply, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

/-- **The polar form of the powers** [DSS92, II.3.4.2, p. 251]: for `z = r e^{iθ}`,
`ψ_j(z^γ) = r^γ e^{i_j γ θ}`, `γ ∈ ℤ`. -/
theorem pairComplexHom_polar_zpow (j : Fin n) (r t : ℝ) (γ : ℤ) :
    pairComplexHom j (((r : ℂ) * Complex.exp (t * Complex.I)) ^ γ) =
      (r ^ γ) • pairComplexHom j (Complex.exp (((γ * t : ℝ) : ℂ) * Complex.I)) := by
  rw [mul_zpow, ← Complex.exp_int_mul, ← Complex.ofReal_zpow, ← Complex.real_smul,
    map_smul]
  congr 3
  push_cast
  ring

theorem pairBivector_mul_euclideanCliffordGenerator_pairFst (j : Fin n) :
    pairBivector j * euclideanCliffordGenerator (pairFst j) =
      -euclideanCliffordGenerator (pairSnd j) := by
  have h := euclideanCliffordGenerator_mul_comm_of_ne (pairFst_ne_pairSnd j j)
  unfold pairBivector
  calc -(euclideanCliffordGenerator (pairFst j) * euclideanCliffordGenerator (pairSnd j)) *
      euclideanCliffordGenerator (pairFst j)
      = -(euclideanCliffordGenerator (pairFst j) * (euclideanCliffordGenerator (pairSnd j) *
          euclideanCliffordGenerator (pairFst j))) := by
        noncomm_ring
    _ = (euclideanCliffordGenerator (pairFst j) * euclideanCliffordGenerator (pairFst j)) *
        euclideanCliffordGenerator (pairSnd j) := by
        rw [h]; noncomm_ring
    _ = -euclideanCliffordGenerator (pairSnd j) := by
        rw [euclideanCliffordGenerator_sq]; noncomm_ring

theorem euclideanCliffordGenerator_pairSnd_mul_pairBivector (j : Fin n) :
    euclideanCliffordGenerator (pairSnd j) * pairBivector j =
      -euclideanCliffordGenerator (pairFst j) := by
  rw [← euclideanCliffordGenerator_mul_pairBivector, mul_assoc, pairBivector_mul_self]
  noncomm_ring

theorem pairBivector_mul_euclideanCliffordGenerator_pairSnd (j : Fin n) :
    pairBivector j * euclideanCliffordGenerator (pairSnd j) =
      euclideanCliffordGenerator (pairFst j) := by
  rw [← euclideanCliffordGenerator_mul_pairBivector, ← mul_assoc,
      pairBivector_mul_euclideanCliffordGenerator_pairFst,
    neg_mul, euclideanCliffordGenerator_pairSnd_mul_pairBivector, neg_neg]

theorem pairUnit_mul_complexGenerator_pairFst (j : Fin n) :
    pairUnit j * complexGenerator (pairFst j) = -complexGenerator (pairSnd j) := by
  rw [← map_mul, pairBivector_mul_euclideanCliffordGenerator_pairFst, map_neg]

theorem complexGenerator_pairSnd_mul_pairUnit (j : Fin n) :
    complexGenerator (pairSnd j) * pairUnit j = -complexGenerator (pairFst j) := by
  rw [← map_mul, euclideanCliffordGenerator_pairSnd_mul_pairBivector, map_neg]

theorem pairUnit_mul_complexGenerator_pairSnd (j : Fin n) :
    pairUnit j * complexGenerator (pairSnd j) = complexGenerator (pairFst j) := by
  rw [← map_mul, pairBivector_mul_euclideanCliffordGenerator_pairSnd]

/-- `e_{2j−1} ψ_j(c) = ψ_j(c̄) e_{2j−1}`: `e_{2j−1}` anticommutes with `i_j`. -/
theorem complexGenerator_pairFst_mul_pairComplexHom (j : Fin n) (c : ℂ) :
    complexGenerator (pairFst j) * pairComplexHom j c =
      pairComplexHom j ((starRingEnd ℂ) c) * complexGenerator (pairFst j) := by
  simp only [pairComplexHom_apply, Complex.conj_re, Complex.conj_im,
    Algebra.algebraMap_eq_smul_one, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one,
    one_mul, complexGenerator_mul_pairUnit, pairUnit_mul_complexGenerator_pairFst]
  simp only [neg_smul, smul_neg, neg_neg]

/-- The unit vector `ω_j = e_{2j−1} cos θ + e_{2j} sin θ` of the `j`-th plane
[DSS92, II.3.4.2, p. 250]. -/
def pairDirection (j : Fin n) (t : ℝ) : ComplexEuclideanClifford (2 * n) :=
  Real.cos t • complexGenerator (pairFst j) + Real.sin t • complexGenerator (pairSnd j)

/-- **`ω_j = e^{−i_j θ} e_{2j−1}`** [DSS92, II.3.4.2, p. 250]. -/
theorem pairDirection_eq (j : Fin n) (t : ℝ) :
    pairDirection j t =
      pairComplexHom j (Complex.exp (((-t : ℝ) : ℂ) * Complex.I)) *
          complexGenerator (pairFst j) := by
  simp only [pairComplexHom_exp, pairDirection, Real.cos_neg, Real.sin_neg,
    Algebra.algebraMap_eq_smul_one, add_mul, smul_mul_assoc, one_mul,
    pairUnit_mul_complexGenerator_pairFst]
  simp only [neg_smul, smul_neg, neg_neg]

/-- **`ω_j` anticommutes with `i_j`** [DSS92, II.3.4.2, p. 250]. -/
theorem pairDirection_mul_pairUnit (j : Fin n) (t : ℝ) :
    pairDirection j t * pairUnit j = -(pairUnit j * pairDirection j t) := by
  simp only [pairDirection, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
    complexGenerator_mul_pairUnit, complexGenerator_pairSnd_mul_pairUnit,
        pairUnit_mul_complexGenerator_pairFst,
    pairUnit_mul_complexGenerator_pairSnd, smul_neg, neg_add, neg_neg]

/-- **`ω_j e^{i_j θ k} = e^{−(k+1) i_j θ} e_{2j−1}`** [DSS92, II.3.4.2, p. 250]. -/
theorem pairDirection_mul_pairComplexHom_exp (j : Fin n) (t k : ℝ) :
    pairDirection j t * pairComplexHom j (Complex.exp (((k * t : ℝ) : ℂ) * Complex.I)) =
      pairComplexHom j (Complex.exp (((-((k + 1) * t) : ℝ) : ℂ) * Complex.I)) *
        complexGenerator (pairFst j) := by
  rw [pairDirection_eq, mul_assoc, complexGenerator_pairFst_mul_pairComplexHom, ← mul_assoc,
    ← map_mul, ← Complex.exp_conj, ← Complex.exp_add]
  congr 3
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

theorem complexGenerator_pairFst_commute_pairComplexHom {a k : Fin n} (h : k ≠ a) (c : ℂ) :
    Commute (complexGenerator (pairFst a)) (pairComplexHom k c) := by
  rw [pairComplexHom_apply]
  refine Commute.add_right (Algebra.commutes _ _).symm (Commute.smul_right ?_ _)
  exact complexGenerator_commute_pairUnit (pairFst_ne_pairFst h.symm) (pairFst_ne_pairSnd a k)

theorem complexGenerator_pairFst_commute_pairProdRest (c : Fin n → ℂ) (a : Fin n) :
    Commute (complexGenerator (pairFst a)) (pairProdRest c a) := by
  have key : ∀ u : Finset (Fin n), a ∉ u →
      Commute (complexGenerator (pairFst a))
        ((∏ k ∈ u, pairFactor c k : pairSubalgebra n) : ComplexEuclideanClifford (2 * n)) := by
    intro u
    induction u using Finset.induction_on with
    | empty => intro _; simp
    | insert b u hb ih =>
      intro ha
      rw [Finset.prod_insert hb, Subalgebra.coe_mul]
      exact (complexGenerator_pairFst_commute_pairComplexHom
        (fun e => ha (by subst e; exact Finset.mem_insert_self _ u)) (c b)).mul_right
        (ih fun h => ha (Finset.mem_insert_of_mem h))
  exact key _ (Finset.notMem_erase a _)

/-- Moving `ω_a` across `ψ_1(c_1) ⋯ ψ_n(c_n)`: it conjugates the `a`-th factor, multiplies it
by `e^{−iθ}`, and leaves `e_{2a−1}` on the right. -/
theorem pairDirection_mul_pairProd (a : Fin n) (t : ℝ) (c : Fin n → ℂ) :
    pairDirection a t * pairProd c =
      pairProd (Function.update c a
        (Complex.exp (((-t : ℝ) : ℂ) * Complex.I) * (starRingEnd ℂ) (c a))) *
        complexGenerator (pairFst a) := by
  have hr : pairProdRest (Function.update c a
      (Complex.exp (((-t : ℝ) : ℂ) * Complex.I) * (starRingEnd ℂ) (c a))) a =
      pairProdRest c a :=
    pairProdRest_congr fun k hk => Function.update_of_ne hk _ _
  rw [pairProd_eq_mul _ a, pairProd_eq_mul _ a, Function.update_self, hr, pairDirection_eq,
    mul_assoc, mul_assoc, ← mul_assoc (complexGenerator (pairFst a)),
    complexGenerator_pairFst_mul_pairComplexHom, mul_assoc,
    (complexGenerator_pairFst_commute_pairProdRest c a).eq, ← mul_assoc, ← mul_assoc, ← map_mul,
    mul_assoc]

/-- The ordered product `ω_1^{σ_1} ⋯ ω_n^{σ_n}` [DSS92, II.3.4.2, p. 250]. -/
def pairDirectionProd (s : Fin n → Bool) (t : Fin n → ℝ) : ComplexEuclideanClifford (2 * n) :=
  (((List.finRange n).filter s).map fun j => pairDirection j (t j)).prod

/-- The ordered product `e_1^{σ_1} e_3^{σ_2} ⋯ e_{2n−1}^{σ_n}` [DSS92, II.3.4.2, p. 250]. -/
def pairOddProd (s : Fin n → Bool) : ComplexEuclideanClifford (2 * n) :=
  (((List.finRange n).filter s).map fun j => complexGenerator (pairFst j)).prod

theorem list_prod_pairDirection_mul_pairProd (t : Fin n → ℝ) :
    ∀ (l : List (Fin n)), l.Nodup → ∀ c : Fin n → ℂ,
      (l.map fun j => pairDirection j (t j)).prod * pairProd c =
        pairProd (fun j => if j ∈ l then
            Complex.exp (((-t j : ℝ) : ℂ) * Complex.I) * (starRingEnd ℂ) (c j) else c j) *
          (l.map fun j => complexGenerator (pairFst j)).prod
  | [], _, c => by simp
  | a :: l, hl, c => by
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.prod_cons, mul_assoc, list_prod_pairDirection_mul_pairProd t l hl.2,
      ← mul_assoc, pairDirection_mul_pairProd, List.map_cons, List.prod_cons, mul_assoc]
    congr 2
    funext j
    by_cases hj : j = a
    · subst hj
      simp [hl.1]
    · simp [hj]

/-- **`ω_1^{σ_1} ⋯ ω_n^{σ_n} e^{i_1θ_1k_1} ⋯ e^{i_nθ_nk_n} =
e^{i_1θ_1γ_1} ⋯ e^{i_nθ_nγ_n} e_1^{σ_1} e_3^{σ_2} ⋯ e_{2n−1}^{σ_n}`**,
`γ_j = (−1)^{σ_j} k_j − σ_j` [DSS92, II.3.4.2, p. 250]. -/
theorem pairDirectionProd_mul_pairProd_exp (s : Fin n → Bool) (t k : Fin n → ℝ) :
    pairDirectionProd s t * pairProd (fun j => Complex.exp (((k j * t j : ℝ) : ℂ) * Complex.I)) =
      pairProd (fun j =>
        Complex.exp ((((if s j then -k j - 1 else k j) * t j : ℝ) : ℂ) * Complex.I)) *
        pairOddProd s := by
  rw [pairDirectionProd, list_prod_pairDirection_mul_pairProd t _
    (List.Nodup.filter s (List.nodup_finRange n)), pairOddProd]
  congr 2
  funext j
  by_cases hj : s j
  · simp only [List.mem_filter, List.mem_finRange, hj, and_self, ite_true, ← Complex.exp_conj,
      ← Complex.exp_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
    congr 1
    push_cast
    ring
  · simp [hj]

end Algebra

section Analysis

variable {n : ℕ}

/-- The complex coordinate `x_{2j−1} + i x_{2j}` of the `j`-th plane. -/
def pairCoord (j : Fin n) (x : EuclideanPoint (2 * n)) : ℂ :=
  ⟨x (pairFst j), x (pairSnd j)⟩

theorem pairCoord_update_pairFst (j : Fin n) (x : EuclideanPoint (2 * n)) (t : ℝ) :
    pairCoord j (Function.update x (pairFst j) t) = ⟨t, x (pairSnd j)⟩ := by
  simp [pairCoord, Function.update_of_ne (pairFst_ne_pairSnd j j).symm]

theorem pairCoord_update_pairSnd (j : Fin n) (x : EuclideanPoint (2 * n)) (t : ℝ) :
    pairCoord j (Function.update x (pairSnd j) t) = ⟨x (pairFst j), t⟩ := by
  simp [pairCoord, Function.update_of_ne (pairFst_ne_pairSnd j j)]

theorem pairCoord_update_pairFst_of_ne {j k : Fin n} (h : k ≠ j) (x : EuclideanPoint (2 * n))
    (t : ℝ) : pairCoord k (Function.update x (pairFst j) t) = pairCoord k x := by
  simp [pairCoord, Function.update_of_ne (pairFst_ne_pairFst h),
    Function.update_of_ne (pairFst_ne_pairSnd j k).symm]

theorem pairCoord_update_pairSnd_of_ne {j k : Fin n} (h : k ≠ j) (x : EuclideanPoint (2 * n))
    (t : ℝ) : pairCoord k (Function.update x (pairSnd j) t) = pairCoord k x := by
  simp [pairCoord, Function.update_of_ne (pairSnd_ne_pairSnd h),
    Function.update_of_ne (pairFst_ne_pairSnd k j)]

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [Module (ComplexEuclideanClifford (2 * n)) V]
  [IsScalarTower ℝ (ComplexEuclideanClifford (2 * n)) V]

/-- The real-linear map `c ↦ (ψ_j(c) R) C` from `ℂ` to `V`. -/
def pairSmulCLM (j : Fin n) (R : ComplexEuclideanClifford (2 * n)) (C : V) : ℂ →L[ℝ] V :=
  LinearMap.toContinuousLinearMap
    { toFun := fun c => (pairComplexHom j c * R) • C
      map_add' := fun a b => by rw [map_add, add_mul, add_smul]
      map_smul' := fun r c => by
        rw [map_smul, smul_mul_assoc, smul_assoc, RingHom.id_apply] }

theorem pairSmulCLM_apply (j : Fin n) (R : ComplexEuclideanClifford (2 * n)) (C : V) (c : ℂ) :
    pairSmulCLM j R C c = (pairComplexHom j c * R) • C :=
  rfl

/-- The function `x ↦ ψ_1(h_1(z_1)) ⋯ ψ_n(h_n(z_n)) C`, `z_j = x_{2j−1} + i x_{2j}`. -/
def pairProdFun (h : Fin n → ℂ → ℂ) (C : V) (x : EuclideanPoint (2 * n)) : V :=
  pairProd (fun k => h k (pairCoord k x)) • C

theorem pairProdFun_eq (h : Fin n → ℂ → ℂ) (C : V) (j : Fin n) {x y : EuclideanPoint (2 * n)}
    (hy : ∀ k, k ≠ j → pairCoord k y = pairCoord k x) :
    pairProdFun h C y =
      pairSmulCLM j (pairProdRest (fun k => h k (pairCoord k x)) j) C (h j (pairCoord j y)) := by
  rw [pairProdFun, pairProd_eq_mul _ j, pairSmulCLM_apply,
    pairProdRest_congr (d := fun k => h k (pairCoord k x)) fun k hk => by rw [hy k hk]]

theorem pairSlice_pairProdFun (h : Fin n → ℂ → ℂ) (C : V) (x : EuclideanPoint (2 * n))
    (j : Fin n) :
    pairSlice (pairProdFun h C) x j =
      fun p => pairSmulCLM j (pairProdRest (fun k => h k (pairCoord k x)) j) C
        (h j (Complex.equivRealProdCLM.symm p)) := by
  funext p
  rw [pairSlice, pairProdFun_eq h C j (x := x) fun k hk => by
    rw [pairCoord_update_pairSnd_of_ne hk, pairCoord_update_pairFst_of_ne hk]]
  refine congrArg _ (congrArg _ ?_)
  rw [pairCoord_update_pairSnd, Function.update_self]
  apply Complex.ext <;> simp

theorem hasDerivAt_pairProdFun_pairFst (h : Fin n → ℂ → ℂ) (C : V) (x : EuclideanPoint (2 * n))
    (j : Fin n) (hd : DifferentiableAt ℂ (h j) (pairCoord j x)) :
    HasDerivAt (fun t => pairProdFun h C (Function.update x (pairFst j) t))
      (pairSmulCLM j (pairProdRest (fun k => h k (pairCoord k x)) j) C
        (deriv (h j) (pairCoord j x))) (x (pairFst j)) := by
  have e : (fun t => pairProdFun h C (Function.update x (pairFst j) t)) =
      fun t : ℝ => pairSmulCLM j (pairProdRest (fun k => h k (pairCoord k x)) j) C
        ((fun z : ℂ => h j (z + (x (pairSnd j) : ℂ) * Complex.I)) t) := by
    funext t
    rw [pairProdFun_eq h C j fun k hk => pairCoord_update_pairFst_of_ne hk x t,
      pairCoord_update_pairFst]
    refine congrArg _ (congrArg _ ?_)
    apply Complex.ext <;> simp
  rw [e]
  refine (ContinuousLinearMap.hasFDerivAt _).comp_hasDerivAt _ ?_
  have hw : ((x (pairFst j) : ℂ) + (x (pairSnd j) : ℂ) * Complex.I) = pairCoord j x := by
    apply Complex.ext <;> simp [pairCoord]
  have : HasDerivAt (h j) (deriv (h j) (pairCoord j x))
      ((x (pairFst j) : ℂ) + (x (pairSnd j) : ℂ) * Complex.I) := by
    rw [hw]; exact hd.hasDerivAt
  have h2 : HasDerivAt (fun z : ℂ => h j (z + (x (pairSnd j) : ℂ) * Complex.I))
      (deriv (h j) (pairCoord j x)) (x (pairFst j) : ℂ) := by
    have h3 := this.comp (x (pairFst j) : ℂ)
      ((hasDerivAt_id (x (pairFst j) : ℂ)).add_const ((x (pairSnd j) : ℂ) * Complex.I))
    rw [mul_one] at h3
    exact h3
  exact HasDerivAt.comp_ofReal (e := fun z : ℂ => h j (z + (x (pairSnd j) : ℂ) * Complex.I)) h2

theorem hasDerivAt_pairProdFun_pairSnd (h : Fin n → ℂ → ℂ) (C : V) (x : EuclideanPoint (2 * n))
    (j : Fin n) (hd : DifferentiableAt ℂ (h j) (pairCoord j x)) :
    HasDerivAt (fun t => pairProdFun h C (Function.update x (pairSnd j) t))
      (pairSmulCLM j (pairProdRest (fun k => h k (pairCoord k x)) j) C
        (deriv (h j) (pairCoord j x) * Complex.I)) (x (pairSnd j)) := by
  have e : (fun t => pairProdFun h C (Function.update x (pairSnd j) t)) =
      fun t : ℝ => pairSmulCLM j (pairProdRest (fun k => h k (pairCoord k x)) j) C
        ((fun z : ℂ => h j ((x (pairFst j) : ℂ) + z * Complex.I)) t) := by
    funext t
    rw [pairProdFun_eq h C j fun k hk => pairCoord_update_pairSnd_of_ne hk x t,
      pairCoord_update_pairSnd]
    refine congrArg _ (congrArg _ ?_)
    apply Complex.ext <;> simp
  rw [e]
  refine (ContinuousLinearMap.hasFDerivAt _).comp_hasDerivAt _ ?_
  have hw : ((x (pairFst j) : ℂ) + (x (pairSnd j) : ℂ) * Complex.I) = pairCoord j x := by
    apply Complex.ext <;> simp [pairCoord]
  have : HasDerivAt (h j) (deriv (h j) (pairCoord j x))
      ((x (pairFst j) : ℂ) + (x (pairSnd j) : ℂ) * Complex.I) := by
    rw [hw]; exact hd.hasDerivAt
  have hl : HasDerivAt (fun z : ℂ => (x (pairFst j) : ℂ) + z * Complex.I) Complex.I
      (x (pairSnd j) : ℂ) := by
    simpa using ((hasDerivAt_id (x (pairSnd j) : ℂ)).mul_const Complex.I).const_add
      (x (pairFst j) : ℂ)
  exact HasDerivAt.comp_ofReal (e := fun z : ℂ => h j ((x (pairFst j) : ℂ) + z * Complex.I))
    (this.comp (x (pairSnd j) : ℂ) hl)

/-- **Products of holomorphic functions of `z_j = x_{2j−1} + i_j x_{2j}` are separately
monogenic**, the relation to holomorphic functions suggested after (3.9)
[DSS92, II.3.4.2, p. 251]: for functions `h_j` complex differentiable at `x_{2j−1} + i x_{2j}`
for every `x ∈ Ω`, `x ↦ ψ_1(h_1) ⋯ ψ_n(h_n) C` is separately monogenic in `Ω`,
`ψ_j(a + bi) = a + b i_j`. -/
theorem isSeparatelyMonogenicOn_pairProdFun (h : Fin n → ℂ → ℂ) (C : V)
    {Ω : Set (EuclideanPoint (2 * n))}
    (hh : ∀ x ∈ Ω, ∀ j, DifferentiableAt ℂ (h j) (pairCoord j x)) :
    IsSeparatelyMonogenicOn (pairProdFun h C) Ω := fun x hx j => by
  refine ⟨?_, ?_⟩
  · rw [pairSlice_pairProdFun]
    refine (ContinuousLinearMap.differentiableAt _).comp _ ?_
    refine DifferentiableAt.comp _ ?_ (Complex.equivRealProdCLM.symm.differentiableAt)
    have : Complex.equivRealProdCLM.symm (x (pairFst j), x (pairSnd j)) = pairCoord j x := by
      apply Complex.ext <;> simp [pairCoord]
    rw [this]
    exact (hh x hx j).restrictScalars ℝ
  · rw [pairDirac_eq_zero_iff, coordPartial, coordPartial,
      (hasDerivAt_pairProdFun_pairFst h C x j (hh x hx j)).deriv,
      (hasDerivAt_pairProdFun_pairSnd h C x j (hh x hx j)).deriv, pairSmulCLM_apply,
      pairSmulCLM_apply, smul_smul, ← mul_assoc, ← pairComplexHom_I, ← map_mul, ← add_smul,
      ← add_mul, ← map_add]
    have : deriv (h j) (pairCoord j x) +
        Complex.I * (deriv (h j) (pairCoord j x) * Complex.I) = 0 := by
      ring_nf
      rw [Complex.I_sq]
      ring
    rw [this, map_zero, zero_mul]
    exact zero_smul (ComplexEuclideanClifford (2 * n)) C

/-- **`ψ_j(x_{2j−1} + i x_{2j}) = x_{2j−1} + i_j x_{2j}`**, the variable `z_j` of
[DSS92, II.3.4.2, p. 251]. -/
theorem pairComplexHom_pairCoord (j : Fin n) (x : EuclideanPoint (2 * n)) :
    pairComplexHom j (pairCoord j x) =
      algebraMap ℝ _ (x (pairFst j)) + x (pairSnd j) • pairUnit j :=
  pairComplexHom_apply j _

/-- In polar coordinates `x_{2j−1} = r_j cos θ_j`, `x_{2j} = r_j sin θ_j`
[DSS92, II.3.4.2, p. 249], `x_{2j−1} + i x_{2j} = r_j e^{iθ_j}`. -/
theorem pairCoord_eq_polar {j : Fin n} {x : EuclideanPoint (2 * n)} {r t : ℝ}
    (h1 : x (pairFst j) = r * Real.cos t) (h2 : x (pairSnd j) = r * Real.sin t) :
    pairCoord j x = r * Complex.exp (t * Complex.I) := by
  apply Complex.ext <;> simp [pairCoord, h1, h2, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]

/-- **The functions (3.9) are separately monogenic** [DSS92, II.3.4.2, (3.9), p. 251]: for
`γ ∈ ℤⁿ` and `C' ∈ V`, `z_1^{γ_1} ⋯ z_n^{γ_n} C'`, `z_j = x_{2j−1} + i_j x_{2j}`, is
separately monogenic where `z_j ≠ 0` for every `j` with `γ_j < 0` (the source derives the
form (3.9) of `Π_{(k)} f`; this is the converse). -/
theorem isSeparatelyMonogenicOn_pairProd_zpow (γ : Fin n → ℤ) (C : V) :
    IsSeparatelyMonogenicOn (fun x => pairProd (fun j => pairCoord j x ^ γ j) • C)
      {x | ∀ j, pairCoord j x ≠ 0 ∨ 0 ≤ γ j} :=
  isSeparatelyMonogenicOn_pairProdFun (fun j w => w ^ γ j) C fun _ hx j =>
    differentiableAt_zpow.mpr (hx j)

/-- **The polar form of (3.9)** [DSS92, II.3.4.2, p. 251]: for
`x_{2j−1} = r_j cos θ_j`, `x_{2j} = r_j sin θ_j`,
`z_1^{γ_1} ⋯ z_n^{γ_n} = (∏ r_j^{γ_j}) e^{i_1 θ_1 γ_1} ⋯ e^{i_n θ_n γ_n}`. -/
theorem pairProd_zpow_eq_polar {x : EuclideanPoint (2 * n)} {r t : Fin n → ℝ}
    (h1 : ∀ j, x (pairFst j) = r j * Real.cos (t j))
    (h2 : ∀ j, x (pairSnd j) = r j * Real.sin (t j)) (γ : Fin n → ℤ) :
    pairProd (fun j => pairCoord j x ^ γ j) =
      (∏ j, r j ^ γ j) •
        pairProd (fun j => Complex.exp (((γ j * t j : ℝ) : ℂ) * Complex.I)) := by
  rw [← pairProd_ofReal_mul]
  congr 1
  funext j
  rw [pairCoord_eq_polar (h1 j) (h2 j), mul_zpow, ← Complex.exp_int_mul,
    Complex.ofReal_zpow]
  congr 2
  push_cast
  ring

/-- **The Fueter variable of the `j`-th plane** [DSS92, II.3.3, p. 245]: for `m_j = 2`,
`z_j^{(2)} = x_{2j} − e_{2j} e_{2j−1} x_{2j−1} = ψ_j(−i(x_{2j−1} + i x_{2j}))`. -/
theorem pairComplexHom_fueter (j : Fin n) (x : EuclideanPoint (2 * n)) :
    pairComplexHom j (-Complex.I * pairCoord j x) =
      algebraMap ℝ _ (x (pairSnd j)) -
        x (pairFst j) • (complexGenerator (pairSnd j) * complexGenerator (pairFst j)) := by
  rw [pairComplexHom_apply, complexGenerator_mul_comm_of_ne (pairFst_ne_pairSnd j j), ← pairUnit_eq]
  simp [pairCoord, sub_eq_add_neg]

/-- **Products of powers of the Fueter variables are separately monogenic**
[DSS92, II.3.3, Theorem 3.3.1 (i), p. 245], for `m_1 = ⋯ = m_n = 2`:
`(z_1^{(2)})^{k_1} ⋯ (z_n^{(2)})^{k_n} C` is separately monogenic in `ℝ²ⁿ`. -/
theorem isSeparatelyMonogenicOn_pairProd_fueter (k : Fin n → ℕ) (C : V) :
    IsSeparatelyMonogenicOn
      (fun x => pairProd (fun j => (-Complex.I * pairCoord j x) ^ k j) • C) Set.univ :=
  isSeparatelyMonogenicOn_pairProdFun (fun j w => (-Complex.I * w) ^ k j) C fun _ _ _ =>
    ((differentiableAt_id.const_mul _).pow _)

/-- **The radial equation (3.6) and its solutions (3.7)** [DSS92, II.3.4.2, (3.6)–(3.7),
p. 249], in one variable: if `(∂_r − γ/r) A = 0` on `r > 0`, then `A(r) = r^γ A(1)`. -/
theorem eq_rpow_smul_of_deriv_eq (γ : ℝ) {A : ℝ → V} (hA : DifferentiableOn ℝ A (Set.Ioi 0))
    (h : ∀ r, 0 < r → deriv A r - (γ / r) • A r = 0) {r : ℝ} (hr : 0 < r) :
    A r = r ^ γ • A 1 := by
  set F : ℝ → V := fun s => s ^ (-γ) • A s with hFdef
  have hF : ∀ s, 0 < s → HasDerivAt F 0 s := by
    intro s hs
    have hA' : HasDerivAt A (deriv A s) s :=
      (hA.differentiableAt (Ioi_mem_nhds hs)).hasDerivAt
    have hp := Real.hasDerivAt_rpow_const (p := -γ) (Or.inl hs.ne')
    convert hp.smul hA' using 1
    have e := h s hs
    rw [sub_eq_zero] at e
    rw [e, Real.rpow_sub_one hs.ne']
    simp only [smul_smul]
    rw [← add_smul]
    have : s ^ (-γ) * (γ / s) + -γ * (s ^ (-γ) / s) = 0 := by ring
    rw [this, zero_smul]
  have hc : F r = F 1 := IsOpen.is_const_of_deriv_eq_zero isOpen_Ioi
    (convex_Ioi 0).isPreconnected (fun s hs => (hF s hs).differentiableAt.differentiableWithinAt)
    (fun s hs => (hF s hs).deriv) hr (Set.mem_Ioi.mpr one_pos)
  simp only [hFdef, Real.one_rpow, one_smul] at hc
  rw [← hc, smul_smul, ← Real.rpow_add hr, add_neg_cancel, Real.rpow_zero, one_smul]

omit [NormedSpace ℝ V] in
theorem pairUnit_smul_pairUnit_smul (j : Fin n) (v : V) : pairUnit j • pairUnit j • v = -v := by
  rw [smul_smul, pairUnit_mul_self, neg_smul, one_smul]

/-- `e^{i_j θ} v = cos θ v + sin θ i_j v`. -/
theorem pairComplexHom_exp_smul (j : Fin n) (t : ℝ) (v : V) :
    pairComplexHom j (Complex.exp (t * Complex.I)) • v =
      Real.cos t • v + Real.sin t • (pairUnit j • v) := by
  rw [pairComplexHom_exp, add_smul, algebraMap_smul, smul_assoc]

/-- **The angular equation and its solutions (3.8)** [DSS92, II.3.4.2, (3.8), p. 250]: with
`Γ_{ω_j} = i_j ∂_{θ_j}` (p. 250), a solution of `Γ_{ω_j} g = −k g` is
`g(θ) = e^{i_j θ k} g(0)`. -/
theorem eq_pairComplexHom_exp_smul_of_deriv [FiniteDimensional ℝ V] (j : Fin n) (k : ℝ)
    {g : ℝ → V} (hg : Differentiable ℝ g) (h : ∀ t, pairUnit j • deriv g t = -(k • g t))
    (t : ℝ) :
    g t = pairComplexHom j (Complex.exp (((k * t : ℝ) : ℂ) * Complex.I)) • g 0 := by
  set F : ℝ → V := fun s => Real.cos (k * s) • g s - Real.sin (k * s) • (pairUnit j • g s)
    with hFdef
  have hF : ∀ s, HasDerivAt F 0 s := by
    intro s
    have hg' : HasDerivAt g (deriv g s) s := (hg s).hasDerivAt
    have hig : HasDerivAt (fun s => pairUnit j • g s) (pairUnit j • deriv g s) s :=
      (cliffordSmulCLM (pairUnit j)).hasFDerivAt.comp_hasDerivAt s hg'
    have hk : HasDerivAt (fun s => k * s) k s := by
      simpa using (hasDerivAt_id s).const_mul k
    have hcos := (Real.hasDerivAt_cos (k * s)).comp s hk
    have hsin := (Real.hasDerivAt_sin (k * s)).comp s hk
    have H := (hcos.smul hg').sub (hsin.smul hig)
    refine H.congr_deriv ?_
    have e1 := h s
    have e2 : deriv g s = k • (pairUnit j • g s) := by
      have := congrArg (pairUnit j • ·) e1
      simp only [pairUnit_smul_pairUnit_smul, smul_neg, neg_inj] at this
      rw [this, smul_comm]
    rw [e1, e2]
    set X := pairUnit j • g s
    clear_value X
    simp only [Function.comp_apply]
    module
  have hc : F t = F 0 := is_const_of_deriv_eq_zero (fun s => (hF s).differentiableAt)
    (fun s => (hF s).deriv) t 0
  simp only [hFdef, mul_zero, Real.cos_zero, Real.sin_zero, one_smul, zero_smul,
    sub_zero] at hc
  rw [← hc, pairComplexHom_exp_smul]
  simp only [smul_sub]
  rw [smul_comm (pairUnit j) (Real.cos (k * t)) (g t),
    smul_comm (pairUnit j) (Real.sin (k * t)) (pairUnit j • g t), pairUnit_smul_pairUnit_smul]
  set X := pairUnit j • g t
  clear_value X
  calc g t = (Real.cos (k * t) ^ 2 + Real.sin (k * t) ^ 2) • g t := by
        rw [Real.cos_sq_add_sin_sq, one_smul]
    _ = _ := by module

end Analysis

end CliffordAnalysis
