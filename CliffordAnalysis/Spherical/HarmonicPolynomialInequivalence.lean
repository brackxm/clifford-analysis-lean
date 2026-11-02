/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Spherical.Spin.SpinGenerator

/-!
# The `H_k` are inequivalent under `O(n)`, on polynomials

[BDS10, (4), p. 7]: for `k ≠ l`, a linear map `T` from the real harmonic polynomials of degree `k`
to those of degree `l` commuting with every `p ↦ p(Ax)`, `A ∈ O(n)`, vanishes
(`eq_zero_of_orthogonal_equivariant`).

## The argument

Along the rotation `R_t` by `t` in the `(eᵢ, eⱼ)`-plane, the coefficients of `p ∘ R_t` are
differentiable in `t`, with derivative at `0` those of `−L_{ij} p`, `L_{ij} = xᵢ∂ⱼ − xⱼ∂ᵢ`
(`hasCoeffDerivAt_scalarLinearSubst_spinRotor`, by induction on `p`). A homogeneous polynomial of
degree `k` is a combination of the finitely many monomials of degree `k`, so `T(p ∘ R_t)` has
coefficients differentiable in `t` with derivative those of `T(−L_{ij} p)`, and
`T(p ∘ R_t) = (Tp) ∘ R_t` gives `T L_{ij} = L_{ij} T` on `H_k`
(`apply_scalarAngularMomentum_of_orthogonal_equivariant`). Hence `T` commutes with
`Δ_S = ∑_{i<j} L_{ij}²` (`sum_scalarAngularMomentum_sq`), which is `−k(k + n − 2)` on `H_k` and
`−l(l + n − 2)` on `H_l`; these differ unless `k + l + n = 2`. Then `n ≤ 1`: for `n = 0`, one of
`H_k`, `H_l` is `H_2 = 0`; for `n = 1`, `{k, l} = {0, 1}` and `x ↦ −x` acts by `(−1)^k` and
`(−1)^l`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MvPolynomial

namespace CliffordAnalysis

variable {n : ℕ}

/-! ### Coefficientwise derivatives -/

/-- `f : ℝ → ℝ[x]` has the coefficientwise derivative `f'` at `t = 0`. -/
def HasCoeffDerivAt (f : ℝ → MvPolynomial (Fin n) ℝ) (f' : MvPolynomial (Fin n) ℝ) : Prop :=
  ∀ m, HasDerivAt (fun t => (f t).coeff m) (f'.coeff m) 0

theorem HasCoeffDerivAt.add {f g : ℝ → MvPolynomial (Fin n) ℝ} {f' g' : MvPolynomial (Fin n) ℝ}
    (hf : HasCoeffDerivAt f f') (hg : HasCoeffDerivAt g g') :
    HasCoeffDerivAt (fun t => f t + g t) (f' + g') := fun m => by
  convert (hf m).add (hg m) using 1
  · funext t
    simp
  · simp

theorem HasCoeffDerivAt.mul {f g : ℝ → MvPolynomial (Fin n) ℝ} {f' g' : MvPolynomial (Fin n) ℝ}
    (hf : HasCoeffDerivAt f f') (hg : HasCoeffDerivAt g g') :
    HasCoeffDerivAt (fun t => f t * g t) (f' * g 0 + f 0 * g') := fun m => by
  have h := HasDerivAt.fun_sum (u := Finset.antidiagonal m)
    fun (x : (Fin n →₀ ℕ) × (Fin n →₀ ℕ)) _ => (hf x.1).mul (hg x.2)
  convert h using 1
  · funext t
    rw [coeff_mul]
    rfl
  · simp [coeff_mul, Finset.sum_add_distrib]

theorem hasCoeffDerivAt_const (q : MvPolynomial (Fin n) ℝ) :
    HasCoeffDerivAt (fun _ => q) 0 := fun m => by
  simpa using hasDerivAt_const (0 : ℝ) (q.coeff m)

/-! ### The rotation in a coordinate plane -/

variable {i j : Fin n}

/-- The entries of the rotation matrix: `(R_t)_{ab}` is the `a`-th coordinate of `R_t e_b`. -/
theorem spinMatrix_spinRotor_apply (hij : i ≠ j) (t : ℝ) (a b : Fin n) :
    spinMatrix (spinRotor hij t) a b = planeRotation i j t (standardBasisVector b) a := by
  rw [← linearSubstMap_spinMatrix_spinRotor hij, linearSubstMap_apply,
    Fintype.sum_eq_single b fun k hk => by simp [standardBasisVector, hk]]
  simp [standardBasisVector]

theorem hasDerivAt_spinMatrix_spinRotor (hij : i ≠ j) (a b : Fin n) :
    HasDerivAt (fun t => spinMatrix (spinRotor hij t) a b)
      ((standardBasisVector b j • standardBasisVector i -
        standardBasisVector b i • standardBasisVector j) a) 0 := by
  simp only [spinMatrix_spinRotor_apply hij]
  exact hasDerivAt_pi.1 (hasDerivAt_planeRotation (i := i) (j := j) (standardBasisVector b)) a

/-- `R_0` is the identity. -/
theorem scalarLinearSubst_spinRotor_zero (hij : i ≠ j) (q : MvPolynomial (Fin n) ℝ) :
    scalarLinearSubst (spinMatrix (spinRotor hij 0)) q = q :=
  MvPolynomial.funext fun x => by
    rw [eval_scalarLinearSubst, linearSubstMap_spinMatrix_spinRotor, planeRotation_zero]

/-- `L_{ij}` on a coordinate: `L_{ij} x_m = [j = m] xᵢ − [i = m] xⱼ`. -/
theorem scalarAngularMomentum_X (m : Fin n) :
    scalarAngularMomentum i j (X m) =
      (if j = m then X i else 0) - (if i = m then X j else 0) := by
  rw [scalarAngularMomentum_apply, pderiv_X, pderiv_X]
  by_cases h1 : j = m <;> by_cases h2 : i = m <;> simp [h1, h2, eq_comm]

/-- `L_{ij}` is a derivation: `L(p xₘ) = (Lp) xₘ + p (L xₘ)`. -/
theorem scalarAngularMomentum_mul_X (p : MvPolynomial (Fin n) ℝ) (m : Fin n) :
    scalarAngularMomentum i j (p * X m) =
      scalarAngularMomentum i j p * X m + p * scalarAngularMomentum i j (X m) := by
  simp only [scalarAngularMomentum_apply, Derivation.leibniz, smul_eq_mul]
  ring

/-- **The infinitesimal rotation**: the coefficients of `p ∘ R_t` have derivative at `t = 0` those
of `−L_{ij} p`. -/
theorem hasCoeffDerivAt_scalarLinearSubst_spinRotor (hij : i ≠ j) (p : MvPolynomial (Fin n) ℝ) :
    HasCoeffDerivAt (fun t => scalarLinearSubst (spinMatrix (spinRotor hij t)) p)
      (-scalarAngularMomentum i j p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    have h := hasCoeffDerivAt_const (C a : MvPolynomial (Fin n) ℝ)
    simp only [AlgHom.commutes, ← algebraMap_eq] at h ⊢
    convert h using 1
    simp [scalarAngularMomentum_apply]
  | add p q hp hq =>
    simp only [map_add, neg_add]
    exact hp.add hq
  | mul_X p m hp =>
    have hX : HasCoeffDerivAt (fun t => scalarLinearSubst (spinMatrix (spinRotor hij t)) (X m))
        (-scalarAngularMomentum i j (X m)) := fun μ => by
      simp only [scalarLinearSubst_X, coeff_sum, coeff_C_mul]
      have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun k (_ : k ∈ Finset.univ) =>
        (hasDerivAt_spinMatrix_spinRotor hij m k).mul_const ((X k : MvPolynomial (Fin n) ℝ).coeff μ)
      convert hsum using 1
      have hsel : ∀ a : Fin n, ∑ k : Fin n, standardBasisVector k a * (X k : MvPolynomial (Fin n) ℝ).coeff μ =
          (X a : MvPolynomial (Fin n) ℝ).coeff μ := fun a => by
        rw [Fintype.sum_eq_single a fun k hk => by simp [standardBasisVector, Ne.symm hk]]
        simp [standardBasisVector]
      have hexp : ∀ k : Fin n, (standardBasisVector k j • standardBasisVector i -
          standardBasisVector k i • standardBasisVector j) m * (X k : MvPolynomial (Fin n) ℝ).coeff μ =
          standardBasisVector i m * (standardBasisVector k j * (X k : MvPolynomial (Fin n) ℝ).coeff μ) -
            standardBasisVector j m *
              (standardBasisVector k i * (X k : MvPolynomial (Fin n) ℝ).coeff μ) := fun k => by
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        ring
      rw [Finset.sum_congr rfl fun k _ => hexp k, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum, hsel, hsel, scalarAngularMomentum_X]
      by_cases h1 : j = m <;> by_cases h2 : i = m <;>
        simp [h1, h2, standardBasisVector, eq_comm]
    have h := hp.mul hX
    simp only [scalarLinearSubst_spinRotor_zero] at h
    simp only [map_mul]
    convert h using 1
    rw [scalarAngularMomentum_mul_X]
    ring

/-! ### `L_{ij}` on the harmonics -/

/-- `Δ(xₘ q) = 2∂ₘ q + xₘ Δq`. -/
theorem scalarLaplacian_X_mul_eq (m : Fin n) (q : MvPolynomial (Fin n) ℝ) :
    scalarLaplacian (X m * q) = 2 * pderiv m q + X m * scalarLaplacian q := by
  classical
  simp only [scalarLaplacian_apply, Derivation.leibniz, smul_eq_mul, map_add, pderiv_X,
    Pi.single_apply]
  simp only [Finset.mul_sum]
  rw [show 2 * pderiv m q = ∑ a : Fin n, if m = a then 2 * pderiv m q else 0 by simp,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases hma : m = a
  · subst hma; simp; ring
  · simp [hma]

/-- `Δ L_{ij} = L_{ij} Δ`. -/
theorem scalarLaplacian_scalarAngularMomentum (p : MvPolynomial (Fin n) ℝ) :
    scalarLaplacian (scalarAngularMomentum i j p) =
      scalarAngularMomentum i j (scalarLaplacian p) := by
  have hcomm : ∀ a, scalarLaplacian (pderiv a p) = pderiv a (scalarLaplacian p) := fun a => by
    simp only [scalarLaplacian_apply, map_sum]
    exact Finset.sum_congr rfl fun b _ => by
      rw [mvPolynomial_pderiv_comm b a, mvPolynomial_pderiv_comm b a (pderiv b p)]
  rw [scalarAngularMomentum_apply, scalarAngularMomentum_apply, map_sub, scalarLaplacian_X_mul_eq,
    scalarLaplacian_X_mul_eq, hcomm, hcomm, mvPolynomial_pderiv_comm i j p]
  ring

/-- **`L_{ij}` maps `H_k` to itself.** -/
theorem scalarAngularMomentum_mem_scalarHarmonicSubmodule {k : ℕ} {p : MvPolynomial (Fin n) ℝ}
    (hp : p ∈ scalarHarmonicSubmodule n k) :
    scalarAngularMomentum i j p ∈ scalarHarmonicSubmodule n k := by
  obtain ⟨hk, hΔ⟩ := (mem_scalarHarmonicSubmodule p).mp hp
  refine (mem_scalarHarmonicSubmodule _).mpr ⟨?_, ?_⟩
  · rcases Nat.eq_zero_or_pos k with rfl | hk0
    · have : p = C (p.coeff 0) := by
        rw [← totalDegree_eq_zero_iff_eq_C, totalDegree_zero_iff_isHomogeneous]; exact hk
      rw [this, scalarAngularMomentum_apply]
      simp only [pderiv_C, mul_zero, sub_zero]
      exact isHomogeneous_zero _ _ _
    · have h1 := (isHomogeneous_X ℝ i).mul (hk.pderiv (i := j))
      have h2 := (isHomogeneous_X ℝ j).mul (hk.pderiv (i := i))
      rw [show 1 + (k - 1) = k by omega] at h1 h2
      rw [scalarAngularMomentum_apply]
      exact h1.sub h2
  · change scalarLaplacian _ = 0
    rw [scalarLaplacian_scalarAngularMomentum, show scalarLaplacian p = 0 from hΔ, map_zero]

/-! ### Equivariant maps commute with `L_{ij}` -/

/-- The exponents of degree `k`, as a finite set. -/
def degreeExponents (n k : ℕ) : Finset (Fin n →₀ ℕ) :=
  letI := Fintype.ofFinite (HomogeneousExponent n k)
  (Finset.univ : Finset (HomogeneousExponent n k)).map ⟨Subtype.val, Subtype.val_injective⟩

/-- A linear map on a homogeneous polynomial of degree `k`, through its monomials. -/
theorem apply_eq_sum_degreeExponents (T : MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ)
    {k : ℕ} {q : MvPolynomial (Fin n) ℝ} (hq : q.IsHomogeneous k) :
    T q = ∑ m ∈ degreeExponents n k, q.coeff m • T (monomial m 1) := by
  conv_lhs => rw [q.as_sum]
  rw [map_sum, Finset.sum_subset (fun m hm => ?_) (fun m _ hm => ?_)]
  · refine Finset.sum_congr rfl fun m _ => ?_
    rw [← map_smul, smul_monomial, smul_eq_mul, mul_one]
  · have hdeg := hq (mem_support_iff.mp hm)
    simp only [degreeExponents, Finset.mem_map, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk]
    exact ⟨⟨m, by rw [Finsupp.degree_eq_weight_one]; exact hdeg⟩, rfl⟩
  · rw [notMem_support_iff.mp hm, monomial_zero, map_zero]

/-- **An `O(n)`-equivariant map commutes with `L_{ij}`** on `H_k`. -/
theorem apply_scalarAngularMomentum_of_orthogonal_equivariant {k : ℕ}
    (T : MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ)
    (hA : ∀ (A : Matrix.orthogonalGroup (Fin n) ℝ) p, p ∈ scalarHarmonicSubmodule n k →
      T (scalarLinearSubst (orthogonalMatrix A) p) = scalarLinearSubst (orthogonalMatrix A) (T p))
    (hij : i ≠ j) {p : MvPolynomial (Fin n) ℝ} (hp : p ∈ scalarHarmonicSubmodule n k) :
    T (scalarAngularMomentum i j p) = scalarAngularMomentum i j (T p) := by
  have hcomm : ∀ t, T (scalarLinearSubst (spinMatrix (spinRotor hij t)) p) =
      scalarLinearSubst (spinMatrix (spinRotor hij t)) (T p) := fun t => by
    have := hA (spinOrthogonal (spinRotor hij t)) p hp
    rwa [orthogonalMatrix_spinOrthogonal] at this
  have hmem : ∀ t, scalarLinearSubst (spinMatrix (spinRotor hij t)) p ∈
      scalarHarmonicSubmodule n k := fun t => by
    have := scalarOrthogonalAction_mem_scalarHarmonicSubmodule (spinOrthogonal (spinRotor hij t))⁻¹ hp
    rwa [scalarOrthogonalAction_apply, inv_inv, orthogonalMatrix_spinOrthogonal] at this
  have hL := scalarAngularMomentum_mem_scalarHarmonicSubmodule (i := i) (j := j) hp
  have hhom : ∀ {q}, q ∈ scalarHarmonicSubmodule n k → q.IsHomogeneous k := fun hq =>
    ((mem_scalarHarmonicSubmodule _).mp hq).1
  refine MvPolynomial.ext _ _ fun μ => ?_
  -- the derivative of the left side
  have hleft : HasDerivAt (fun t => (T (scalarLinearSubst (spinMatrix (spinRotor hij t)) p)).coeff μ)
      ((T (-scalarAngularMomentum i j p)).coeff μ) 0 := by
    have hrot := hasCoeffDerivAt_scalarLinearSubst_spinRotor hij p
    have hsum := HasDerivAt.fun_sum (u := degreeExponents n k) fun m (_ : m ∈ degreeExponents n k) =>
      (hrot m).mul_const ((T (monomial m 1)).coeff μ)
    rw [apply_eq_sum_degreeExponents T (hhom (Submodule.neg_mem _ hL))]
    simp only [coeff_sum, coeff_smul, smul_eq_mul]
    refine hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    simp only [apply_eq_sum_degreeExponents T (hhom (hmem t)), coeff_sum, coeff_smul, smul_eq_mul]
  have hright := hasCoeffDerivAt_scalarLinearSubst_spinRotor hij (T p) μ
  have heq := hleft.unique (hright.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t => by simp only [hcomm t]))
  simp only [map_neg] at heq
  simpa using heq

/-! ### The inequivalence -/

/-- `x ↦ −x` as an element of `O(n)`. -/
def negOrthogonal (n : ℕ) : Matrix.orthogonalGroup (Fin n) ℝ :=
  ⟨-1, by rw [Matrix.mem_orthogonalGroup_iff]; simp⟩

/-- `x ↦ −x` acts on a homogeneous polynomial of degree `d` by `(−1)^d`. -/
theorem scalarLinearSubst_negOrthogonal {d : ℕ} {q : MvPolynomial (Fin n) ℝ}
    (hq : q.IsHomogeneous d) :
    scalarLinearSubst (orthogonalMatrix (negOrthogonal n)) q = (-1 : ℝ) ^ d • q :=
  MvPolynomial.funext fun x => by
    have hx : linearSubstMap (orthogonalMatrix (negOrthogonal n)) x = (-1 : ℝ) • x := by
      ext a
      simp [linearSubstMap_apply, orthogonalMatrix, negOrthogonal, Matrix.neg_apply,
        Matrix.one_apply]
    rw [eval_scalarLinearSubst, hx, mvPolynomial_eval_smul_of_isHomogeneous hq, smul_eval]

/-- **[BDS10, (4)], the inequivalence**: for `k ≠ l`, a linear map from the real harmonics of
degree `k` to those of degree `l` commuting with every `p ↦ p(Ax)`, `A ∈ O(n)`, is zero. -/
theorem eq_zero_of_orthogonal_equivariant {k l : ℕ} (hkl : k ≠ l)
    (T : MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ)
    (hT : ∀ p ∈ scalarHarmonicSubmodule n k, T p ∈ scalarHarmonicSubmodule n l)
    (hA : ∀ (A : Matrix.orthogonalGroup (Fin n) ℝ) p, p ∈ scalarHarmonicSubmodule n k →
      T (scalarLinearSubst (orthogonalMatrix A) p) = scalarLinearSubst (orthogonalMatrix A) (T p)) :
    ∀ p ∈ scalarHarmonicSubmodule n k, T p = 0 := by
  intro p hp
  have hTp := hT p hp
  -- `T` commutes with `Δ_S`
  have hS : T (scalarLaplaceBeltrami n p) = scalarLaplaceBeltrami n (T p) := by
    rw [← sum_scalarAngularMomentum_sq, ← sum_scalarAngularMomentum_sq, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hab : a ≠ b := ne_of_lt (Finset.mem_Ioi.mp hb)
    rw [apply_scalarAngularMomentum_of_orthogonal_equivariant T hA hab
        (scalarAngularMomentum_mem_scalarHarmonicSubmodule hp),
      apply_scalarAngularMomentum_of_orthogonal_equivariant T hA hab hp]
  rw [scalarLaplaceBeltrami_of_mem_scalarHarmonicSubmodule hp, map_smul,
    scalarLaplaceBeltrami_of_mem_scalarHarmonicSubmodule hTp] at hS
  have hc : ((k : ℝ) * (k + n - 2) - l * (l + n - 2)) • T p = 0 := by
    rw [sub_smul]
    linear_combination (norm := module) -hS
  by_cases hkn : ((k : ℝ) * (k + n - 2) - l * (l + n - 2)) = 0
  · -- then `k + l + n = 2`
    have hsum : (k : ℝ) + l + n = 2 := by
      have hkl' : (k : ℝ) - l ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hkl)
      have : ((k : ℝ) - l) * (k + l + n - 2) = 0 := by linear_combination hkn
      linarith [(mul_eq_zero.mp this).resolve_left hkl']
    have hsum' : k + l + n = 2 := by exact_mod_cast hsum
    rcases Nat.lt_or_ge n 1 with hn0 | hn1
    · obtain rfl : n = 0 := by omega
      rcases Nat.lt_or_ge k 1 with hk0 | hk1
      · rw [scalarHarmonicSubmodule_zero_eq_bot (by omega), Submodule.mem_bot] at hTp
        exact hTp
      · rw [scalarHarmonicSubmodule_zero_eq_bot hk1, Submodule.mem_bot] at hp
        rw [hp, map_zero]
    · -- `n = 1` and `{k, l} = {0, 1}`
      have hpar := hA (negOrthogonal n) p hp
      rw [scalarLinearSubst_negOrthogonal ((mem_scalarHarmonicSubmodule _).mp hp).1, map_smul,
        scalarLinearSubst_negOrthogonal ((mem_scalarHarmonicSubmodule _).mp hTp).1] at hpar
      have hodd : ((-1 : ℝ) ^ k - (-1) ^ l) • T p = 0 := by
        rw [sub_smul, hpar, sub_self]
      have hne : (-1 : ℝ) ^ k - (-1) ^ l ≠ 0 := by
        rcases Nat.even_or_odd k with hke | hko
        · have : Odd l := by
            rcases Nat.even_or_odd l with hle | hlo
            · exfalso; obtain ⟨a, ha⟩ := hke; obtain ⟨b, hb⟩ := hle; omega
            · exact hlo
          rw [hke.neg_one_pow, this.neg_one_pow]; norm_num
        · have : Even l := by
            rcases Nat.even_or_odd l with hle | hlo
            · exact hle
            · exfalso; obtain ⟨a, ha⟩ := hko; obtain ⟨b, hb⟩ := hlo; omega
          rw [hko.neg_one_pow, this.neg_one_pow]; norm_num
      exact (smul_eq_zero.mp hodd).resolve_left hne
  · exact (smul_eq_zero.mp hc).resolve_left hkn

end CliffordAnalysis
