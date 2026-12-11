/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Polynomial.SpinorFischer
public import CliffordAnalysis.Spherical.PositionMonogenicIrreducibility
public import CliffordAnalysis.Transform.CliffordGegenbauerWavelet
public import CliffordAnalysis.Axial.EigenExpansion

/-!
# The Fischer exponential

The Fischer decomposition of the exponential kernel, degree by degree:

`⟨x, u⟩ⁿ/n! = ∑_{k ≤ n} xᵏ E_{n,k}(x, u) uᵏ`,   `∂ₓ E_{n,k} = E_{n,k} ∂ᵤ = 0`,

with `x = ∑ xⱼeⱼ`, `u = ∑ uⱼeⱼ`; summed over `n` this is the *Fischer-exponential*
`exp(⟨x, u⟩) = ∑ₖ xᵏ Eₖ(x, u) uᵏ` of [Som08].  Everything is read off the Clifford-valued Fischer
form `⟨f, g⟩ = ∑_α α! f̄_α g_α` of `Polynomial/FischerInner.lean`.

## The kernels

* `innerPowerKernel m d t = ⟨t, x⟩ᵈ/d!` reproduces evaluation at `t` on the homogeneous polynomials of
  degree `d` (`cliffordFischerInner_cliffordInnerPowerKernel`, from the scalar
  `fischerInner_sum_smul_X_pow`).
* Its monogenic Fischer component `fischerExpKernel m d t ∈ M_d` (the summand of
  `⟨t, x⟩ᵈ/d! = Q + x g`, `exists_monogenic_add_polynomialPosition`) reproduces evaluation on
  `M_d` (`cliffordFischerInner_fischerExpKernel`) and is conjugate symmetric:
  `Q_t(x) = conj Q_x(t)` (`cliffordPolynomialRealize_fischerExpKernel_symm`).  So
  `E_n(x, u) = Q_u(x)` is a left monogenic polynomial in `x` and, through the polynomial Clifford
  conjugation `polynomialCliffordConj` (which turns left monogenics into right monogenics,
  `polynomialRightDirac_polynomialCliffordConj`), a right monogenic polynomial in `u`
  (`fischerExpKernel_bimonogenic`).

## The decomposition

`D(x^{t+1}N) = γ_t x^t N` for `N ∈ M_j` with the explicit constants `positionDiracConstant`
(`−(2j + m + 2l)` at `t = 2l`, `−(2l + 2)` at `t = 2l + 1`), never zero for `m ≥ 1`, so
`Dᵏ(xᵏN) = Γₖ N` with `Γₖ = ∏_{t<k} γ_t ≠ 0`.  With `⟨x f, g⟩ = −⟨f, D g⟩` and the orthogonality of
the pieces `xᵏ M_{n−k}`, the polynomial `⟨u, x⟩ⁿ/n! − ∑ₖ xᵏ Q^{(n−k)}_u uᵏ/Γₖ` is orthogonal to
every homogeneous polynomial of degree `n`, hence vanishes at every `x`
(`inner_pow_div_factorial_eq_sum_fischerExpComponent`).  So
`E_{n,k} = Q^{(n−k)}_u(x)/Γₖ(n − k)`: up to a constant, the `k`-th Fischer exponential is the
`0`-th one of degree `n − k`.
-/

@[expose] public section

noncomputable section

open MvPolynomial Finset

namespace CliffordAnalysis

open ClassicalAnalysis

variable {m : ℕ}

/-! ## The plane-wave kernel `⟨t, x⟩ᵈ/d!` -/

/-- The scalar **plane-wave kernel** `⟨t, x⟩ᵈ/d!` as a polynomial in `x`. -/
def innerPowerKernel (m d : ℕ) (t : Fin m → ℝ) : MvPolynomial (Fin m) ℝ :=
  ((d.factorial : ℝ)⁻¹) • (∑ i, t i • X i : MvPolynomial (Fin m) ℝ) ^ d

private theorem innerPowerKernel_isHomogeneous (d : ℕ) (t : Fin m → ℝ) :
    (innerPowerKernel m d t).IsHomogeneous d := by
  rw [innerPowerKernel, smul_eq_C_mul]
  simpa using (isHomogeneous_C (Fin m) ((d.factorial : ℝ)⁻¹)).mul
    (isHomogeneous_sum_smul_X_pow t d)

/-- `innerPowerKernel m d t` at `x` is `⟨t, x⟩ᵈ/d!`. -/
private theorem eval_innerPowerKernel (d : ℕ) (t x : Fin m → ℝ) :
    eval x (innerPowerKernel m d t) = (∑ i, t i * x i) ^ d / d.factorial := by
  simp [innerPowerKernel, smul_eval, eval_pow, map_sum, div_eq_inv_mul]

/-- The Clifford-valued plane-wave kernel, scalar valued. -/
def cliffordInnerPowerKernel (m d : ℕ) (t : Fin m → ℝ) : CliffordPolynomial m :=
  CliffordPolynomial.ofMvPolynomial (innerPowerKernel m d t)

theorem cliffordInnerPowerKernel_mem (d : ℕ) (t : Fin m → ℝ) :
    cliffordInnerPowerKernel m d t ∈ homogeneousCliffordSubmodule m d :=
  CliffordPolynomial.ofMvPolynomial_mem_homogeneous (innerPowerKernel_isHomogeneous d t)

private theorem cliffordPolynomialRealize_cliffordInnerPowerKernel (d : ℕ) (t x : Fin m → ℝ) :
    cliffordPolynomialRealize m (cliffordInnerPowerKernel m d t) x =
      algebraMap ℝ _ ((∑ i, t i * x i) ^ d / d.factorial) := by
  rw [cliffordInnerPowerKernel, CliffordPolynomial.ofMvPolynomial, cliffordPolynomialRealize_tmul,
    eval_innerPowerKernel, Algebra.algebraMap_eq_smul_one]

/-- **`⟨t, x⟩ᵈ/d!` reproduces evaluation at `t`** for the Clifford-valued Fischer form:
`⟨⟨t, ·⟩ᵈ/d!, P⟩ = P(t)` for `P` homogeneous of degree `d`. -/
theorem cliffordFischerInner_cliffordInnerPowerKernel {d : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m d) (t : Fin m → ℝ) :
    cliffordFischerInner (cliffordInnerPowerKernel m d t) P = cliffordPolynomialRealize m P t := by
  obtain ⟨T, rfl⟩ := hP
  induction T using TensorProduct.inductionOn with
  | tmul a p =>
      rw [homogeneousCliffordInclusion_tmul, cliffordInnerPowerKernel,
        CliffordPolynomial.ofMvPolynomial, cliffordFischerInner_tmul, cliffordPolynomialRealize_tmul,
        cliffordConj_one, one_mul, innerPowerKernel, fischerInner_smul_left, fischerInner_comm,
        fischerInner_sum_smul_X_pow p.2 t, ← mul_assoc,
        inv_mul_cancel₀ (by positivity : (d.factorial : ℝ) ≠ 0), one_mul]
  | add T₁ T₂ h₁ h₂ => rw [map_add, cliffordFischerInner_add_right, h₁, h₂, map_add, Pi.add_apply]

/-! ## The monogenic component and its reproducing property -/

/-- **The two-piece Fischer decomposition** `P_d = M_d ⊕ x P_{d−1}`, read off the full one:
every homogeneous `p` of degree `d` is `Q + x g` with `Q ∈ M_d`, `g ∈ P_{d−1}` (and `g = 0` for
`d = 0`). -/
theorem exists_monogenic_add_polynomialPosition (hm : 0 < m) {d : ℕ} {p : CliffordPolynomial m}
    (hp : p ∈ homogeneousCliffordSubmodule m d) :
    ∃ Q ∈ homogeneousMonogenicSubmodule m d, ∃ g ∈ homogeneousCliffordSubmodule m (d - 1),
      p = Q + polynomialPosition g ∧ (d = 0 → g = 0) := by
  have hp' : p ∈ ⨆ s, positionMonogenicPiece m d s := by
    rw [iSup_positionMonogenicPiece hm d]
    exact hp
  refine Submodule.iSup_induction _ (motive := fun p => ∃ Q ∈ homogeneousMonogenicSubmodule m d,
      ∃ g ∈ homogeneousCliffordSubmodule m (d - 1), p = Q + polynomialPosition g ∧ (d = 0 → g = 0))
    hp' ?_ ?_ ?_
  · intro s q hq
    obtain ⟨M, hM, rfl⟩ := mem_positionMonogenicPiece.mp hq
    obtain ⟨s, hs⟩ := s
    cases s with
    | zero =>
        exact ⟨M, by simpa using hM, 0, Submodule.zero_mem _, by
          simp [show polynomialPosition (0 : CliffordPolynomial m) = 0 from
            map_zero (polynomialPositionLinearMap (n := m))], fun _ => rfl⟩
    | succ s =>
        refine ⟨0, Submodule.zero_mem _, polynomialPositionPower s M, ?_, ?_, fun hd => by omega⟩
        · have h := polynomialPositionPower_mem_homogeneous s
            ((mem_homogeneousMonogenicSubmodule M).mp hM).1
          rwa [show d - (s + 1) + s = d - 1 by omega] at h
        · simp [polynomialPositionPower_succ]
  · exact ⟨0, Submodule.zero_mem _, 0, Submodule.zero_mem _, by
      simp [show polynomialPosition (0 : CliffordPolynomial m) = 0 from
        map_zero (polynomialPositionLinearMap (n := m))], fun _ => rfl⟩
  · intro p₁ p₂ h₁ h₂
    obtain ⟨Q₁, hQ₁, g₁, hg₁, rfl, h0₁⟩ := h₁
    obtain ⟨Q₂, hQ₂, g₂, hg₂, rfl, h0₂⟩ := h₂
    refine ⟨Q₁ + Q₂, Submodule.add_mem _ hQ₁ hQ₂, g₁ + g₂, Submodule.add_mem _ hg₁ hg₂, ?_,
      fun hd => by rw [h0₁ hd, h0₂ hd, add_zero]⟩
    rw [show polynomialPosition (g₁ + g₂) = polynomialPosition g₁ + polynomialPosition g₂ from
      map_add (polynomialPositionLinearMap (n := m)) g₁ g₂]
    abel

/-- The **monogenic reproducing kernel** `Q^{(d)}_t ∈ M_d`: the monogenic Fischer component of
`⟨t, x⟩ᵈ/d!`, i.e. the degree-`d` part `E_d(x, t) = Q_t(x)` of the Fischer exponential. -/
def fischerExpKernel (m d : ℕ) (t : Fin m → ℝ) : CliffordPolynomial m :=
  if hm : 0 < m then
    (exists_monogenic_add_polynomialPosition hm (cliffordInnerPowerKernel_mem (m := m) d t)).choose
  else 0

theorem fischerExpKernel_spec (hm : 0 < m) (d : ℕ) (t : Fin m → ℝ) :
    fischerExpKernel m d t ∈ homogeneousMonogenicSubmodule m d ∧
      ∃ g ∈ homogeneousCliffordSubmodule m (d - 1),
        cliffordInnerPowerKernel m d t = fischerExpKernel m d t + polynomialPosition g ∧
          (d = 0 → g = 0) := by
  simp only [fischerExpKernel, hm, ↓reduceDIte]
  exact (exists_monogenic_add_polynomialPosition hm (cliffordInnerPowerKernel_mem d t)).choose_spec

theorem fischerExpKernel_mem (hm : 0 < m) (d : ℕ) (t : Fin m → ℝ) :
    fischerExpKernel m d t ∈ homogeneousMonogenicSubmodule m d :=
  (fischerExpKernel_spec hm d t).1

/-- **`Q_t` reproduces evaluation at `t` on `M_d`**: `⟨Q_t, φ⟩ = φ(t)`. -/
theorem cliffordFischerInner_fischerExpKernel (hm : 0 < m) {d : ℕ} {φ : CliffordPolynomial m}
    (hφ : φ ∈ homogeneousMonogenicSubmodule m d) (t : Fin m → ℝ) :
    cliffordFischerInner (fischerExpKernel m d t) φ = cliffordPolynomialRealize m φ t := by
  obtain ⟨g, -, hK, -⟩ := (fischerExpKernel_spec hm d t).2
  have hφ' := (mem_homogeneousMonogenicSubmodule φ).mp hφ
  have h := cliffordFischerInner_cliffordInnerPowerKernel hφ'.1 t
  rw [hK, cliffordFischerInner_add_left,
    cliffordFischerInner_polynomialPosition_eq_zero_of_monogenic hφ'.2, add_zero] at h
  exact h

/-- On `P_d`, pairing with `Q_t` is pairing with the plane-wave kernel, against monogenics:
`⟨⟨t, ·⟩ᵈ/d!, N⟩ = ⟨Q_t, N⟩` for `N ∈ M_d`. -/
theorem cliffordFischerInner_cliffordInnerPowerKernel_eq_fischerExpKernel (hm : 0 < m) {d : ℕ}
    {N : CliffordPolynomial m} (hN : PolynomialMonogenic N) (t : Fin m → ℝ) :
    cliffordFischerInner (cliffordInnerPowerKernel m d t) N =
      cliffordFischerInner (fischerExpKernel m d t) N := by
  obtain ⟨g, -, hK, -⟩ := (fischerExpKernel_spec hm d t).2
  rw [hK, cliffordFischerInner_add_left,
    cliffordFischerInner_polynomialPosition_eq_zero_of_monogenic hN, add_zero]

/-- **Conjugate symmetry of the monogenic kernel**: `Q_t(x) = conj Q_x(t)`. -/
theorem cliffordPolynomialRealize_fischerExpKernel_symm (hm : 0 < m) (d : ℕ) (t x : Fin m → ℝ) :
    cliffordPolynomialRealize m (fischerExpKernel m d t) x =
      cliffordConj (cliffordPolynomialRealize m (fischerExpKernel m d x) t) := by
  have ht := (mem_homogeneousMonogenicSubmodule _).mp (fischerExpKernel_mem hm d t)
  rw [← cliffordFischerInner_cliffordInnerPowerKernel ht.1 x,
    cliffordFischerInner_cliffordInnerPowerKernel_eq_fischerExpKernel hm ht.2,
    ← cliffordFischerInner_fischerExpKernel hm (fischerExpKernel_mem hm d x) t,
    cliffordFischerInner_conj]

/-! ## Clifford conjugation of polynomials -/

/-- Clifford conjugation `a ↦ ā` applied to the coefficients of a polynomial. -/
def polynomialCliffordConj : CliffordPolynomial m →ₗ[ℝ] CliffordPolynomial m :=
  LinearMap.rTensor (MvPolynomial (Fin m) ℝ) cliffordConj

@[simp]
theorem polynomialCliffordConj_tmul (a : EuclideanCliffordAlgebra m)
    (p : MvPolynomial (Fin m) ℝ) :
    polynomialCliffordConj (CliffordPolynomial.tmul a p) =
      CliffordPolynomial.tmul (cliffordConj a) p :=
  rfl

theorem polynomialCliffordConj_polynomialCliffordConj (f : CliffordPolynomial m) :
    polynomialCliffordConj (polynomialCliffordConj f) = f := by
  induction f using TensorProduct.inductionOn with
  | tmul a p =>
      change polynomialCliffordConj (CliffordPolynomial.tmul (cliffordConj a) p) = _
      rw [polynomialCliffordConj_tmul, cliffordConj_cliffordConj]
  | add f g hf hg => rw [map_add, map_add, hf, hg]

private theorem cliffordPolynomialRealize_polynomialCliffordConj (f : CliffordPolynomial m)
    (x : EuclideanPoint m) :
    cliffordPolynomialRealize m (polynomialCliffordConj f) x =
      cliffordConj (cliffordPolynomialRealize m f x) := by
  induction f using TensorProduct.inductionOn with
  | tmul a p =>
      change cliffordPolynomialRealize m (CliffordPolynomial.tmul (cliffordConj a) p) x =
        cliffordConj (cliffordPolynomialRealize m (CliffordPolynomial.tmul a p) x)
      rw [cliffordPolynomialRealize_tmul, cliffordPolynomialRealize_tmul, map_smul]
  | add f g hf hg => simp only [map_add, Pi.add_apply, hf, hg]

theorem polynomialCliffordConj_mem_homogeneous {d : ℕ} {f : CliffordPolynomial m}
    (hf : f ∈ homogeneousCliffordSubmodule m d) :
    polynomialCliffordConj f ∈ homogeneousCliffordSubmodule m d := by
  obtain ⟨T, rfl⟩ := hf
  induction T using TensorProduct.inductionOn with
  | tmul a p =>
      rw [homogeneousCliffordInclusion_tmul, polynomialCliffordConj_tmul]
      exact CliffordPolynomial.tmul_mem_homogeneous _ p.2
  | add T₁ T₂ h₁ h₂ => rw [map_add, map_add]; exact Submodule.add_mem _ h₁ h₂

/-- **Conjugation turns the left Dirac operator into minus the right one**:
`(D f)‾ = −(f̄) D_r`. -/
theorem polynomialRightDirac_polynomialCliffordConj (f : CliffordPolynomial m) :
    polynomialRightDirac (polynomialCliffordConj f) =
      -polynomialCliffordConj (polynomialDirac f) := by
  induction f using TensorProduct.inductionOn with
  | tmul a p =>
      change polynomialRightDirac (CliffordPolynomial.tmul (cliffordConj a) p) = _
      rw [polynomialRightDirac_eq_sum, polynomialDirac_eq_sum, map_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [polynomialPartialDerivative_tmul, polynomialPartialDerivative_tmul, polynomialRightMul_tmul]
      change _ = -polynomialCliffordConj (CliffordPolynomial.tmul
        (CliffordAlgebra.ι (euclideanQuadraticForm m) (standardBasisVector i) * a) _)
      rw [polynomialCliffordConj_tmul, cliffordConj_mul, cliffordConj_ι, mul_neg,
        CliffordPolynomial.tmul, CliffordPolynomial.tmul, TensorProduct.neg_tmul, neg_neg]
  | add f g hf hg =>
      rw [map_add, show polynomialRightDirac (polynomialCliffordConj f + polynomialCliffordConj g) =
          polynomialRightDirac (polynomialCliffordConj f) +
            polynomialRightDirac (polynomialCliffordConj g) from
          map_add (polynomialRightDiracLinearMap (n := m)) _ _, hf, hg,
        polynomialDirac_add, map_add, neg_add]

/-- Conjugation carries left monogenics of degree `d` to right monogenics of degree `d`. -/
theorem polynomialCliffordConj_mem_homogeneousRightMonogenic {d : ℕ} {f : CliffordPolynomial m}
    (hf : f ∈ homogeneousMonogenicSubmodule m d) :
    polynomialCliffordConj f ∈ homogeneousRightMonogenicSubmodule m d := by
  obtain ⟨hh, hmono⟩ := (mem_homogeneousMonogenicSubmodule f).mp hf
  refine (mem_homogeneousRightMonogenicSubmodule _).mpr
    ⟨polynomialCliffordConj_mem_homogeneous hh, ?_⟩
  change polynomialRightDirac _ = 0
  rw [polynomialRightDirac_polynomialCliffordConj, show polynomialDirac f = 0 from hmono,
    map_zero, neg_zero]

/-- Conjugation turns left multiplication by `x` into minus right multiplication by `x`:
`(x f)‾ = −f̄ x`. -/
theorem polynomialCliffordConj_polynomialPosition (f : CliffordPolynomial m) :
    polynomialCliffordConj (polynomialPosition f) =
      -polynomialRightPosition (polynomialCliffordConj f) := by
  induction f using TensorProduct.inductionOn with
  | tmul a p =>
      change _ = -polynomialRightPosition (CliffordPolynomial.tmul (cliffordConj a) p)
      rw [polynomialPosition_tmul, map_sum, polynomialRightPosition_eq_sum,
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [polynomialCliffordConj_tmul, cliffordConj_mul, cliffordConj_generator, mul_neg]
      change _ = -polynomialRightMul _ (polynomialCoordinateMultiplication i
        (CliffordPolynomial.tmul (cliffordConj a) p))
      rw [polynomialCoordinateMultiplication_tmul, polynomialRightMul_tmul,
        CliffordPolynomial.tmul, CliffordPolynomial.tmul, TensorProduct.neg_tmul]
  | add f g hf hg =>
      rw [show polynomialPosition (f + g) = polynomialPosition f + polynomialPosition g from
          map_add (polynomialPositionLinearMap (n := m)) f g, map_add, hf, hg, map_add,
        show polynomialRightPosition (polynomialCliffordConj f + polynomialCliffordConj g) =
          polynomialRightPosition (polynomialCliffordConj f) +
            polynomialRightPosition (polynomialCliffordConj g) from
          map_add (polynomialRightPositionLinearMap (n := m)) _ _, neg_add]

/-! ## The degree-`d` Fischer exponential is bimonogenic -/

/-- **`E_d(x, u) = Q_u(x)` is left monogenic in `x` and right monogenic in `u`**: for every `u`
it is a left monogenic polynomial of degree `d` in `x`, and for every `x` the function
`u ↦ E_d(x, u)` is the right monogenic polynomial `Q̄_x` of degree `d`. -/
theorem fischerExpKernel_bimonogenic (hm : 0 < m) (d : ℕ) (x u : Fin m → ℝ) :
    fischerExpKernel m d u ∈ homogeneousMonogenicSubmodule m d ∧
      polynomialCliffordConj (fischerExpKernel m d x) ∈ homogeneousRightMonogenicSubmodule m d ∧
      (fun u => cliffordPolynomialRealize m (fischerExpKernel m d u) x) =
        cliffordPolynomialRealize m (polynomialCliffordConj (fischerExpKernel m d x)) := by
  refine ⟨fischerExpKernel_mem hm d u,
    polynomialCliffordConj_mem_homogeneousRightMonogenic (fischerExpKernel_mem hm d x), ?_⟩
  funext u
  rw [cliffordPolynomialRealize_polynomialCliffordConj,
    cliffordPolynomialRealize_fischerExpKernel_symm hm]

/-! ## `Dˢ(xˢ N)` and the adjoint of `xˢ` -/

/-- `Γ_s = ∏_{t<s} κ(t + 1)`, with `D(x^{t+1} N) = −κ(t+1) x^t N` (`positionPowerDiracConstant`), so
that `Dˢ(xˢ N) = (−1)ˢ Γ_s N` for `N ∈ M_j`. -/
def positionDiracProduct (m j s : ℕ) : ℝ :=
  ∏ t ∈ range s, positionPowerDiracConstant m j (t + 1)

private theorem positionPowerDiracConstant_succ_ne_zero (hm : 0 < m) (j t : ℕ) :
    positionPowerDiracConstant m j (t + 1) ≠ 0 := by
  unfold positionPowerDiracConstant
  split_ifs
  · positivity
  · have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have : (0 : ℝ) ≤ j := j.cast_nonneg
    push_cast
    linarith

private theorem positionDiracProduct_ne_zero (hm : 0 < m) (j s : ℕ) : positionDiracProduct m j s ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun t _ => positionPowerDiracConstant_succ_ne_zero hm j t

private theorem polynomialDirac_neg (f : CliffordPolynomial m) :
    polynomialDirac (-f) = -polynomialDirac f := by
  have h := map_neg (polynomialDiracLinearMap (n := m)) f
  simpa only [polynomialDiracLinearMap_apply] using h

private theorem polynomialDirac_iterate_neg (s : ℕ) (f : CliffordPolynomial m) :
    polynomialDirac^[s] (-f) = -polynomialDirac^[s] f := by
  induction s generalizing f with
  | zero => rfl
  | succ s ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, polynomialDirac_neg, ih]

private theorem polynomialDirac_iterate_smul (s : ℕ) (c : ℝ) (f : CliffordPolynomial m) :
    polynomialDirac^[s] (c • f) = c • polynomialDirac^[s] f := by
  induction s generalizing f with
  | zero => rfl
  | succ s ih =>
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
        polynomialDirac_real_smul, ih]

/-- **`Dˢ(xˢ N) = (−1)ˢ Γ_s N`** for `N` homogeneous monogenic of degree `j`. -/
theorem polynomialDirac_iterate_polynomialPositionPower {j : ℕ} {N : CliffordPolynomial m}
    (hN : N ∈ homogeneousCliffordSubmodule m j) (hmono : PolynomialMonogenic N) (s : ℕ) :
    polynomialDirac^[s] (polynomialPositionPower s N) =
      ((-1 : ℝ) ^ s * positionDiracProduct m j s) • N := by
  induction s with
  | zero => simp [positionDiracProduct]
  | succ s ih =>
      rw [Function.iterate_succ_apply, polynomialDirac_polynomialPositionPower_succ hN hmono,
        polynomialDirac_iterate_neg, polynomialDirac_iterate_smul, ih, smul_smul, ← neg_smul,
        positionDiracProduct, positionDiracProduct, prod_range_succ, pow_succ]
      congr 1
      ring

/-- **`xˢ` is adjoint to `(−D)ˢ`**: `⟨xˢ f, g⟩ = (−1)ˢ ⟨f, Dˢ g⟩`. -/
private theorem cliffordFischerInner_polynomialPositionPower_left (s : ℕ) (f g : CliffordPolynomial m) :
    cliffordFischerInner (polynomialPositionPower s f) g =
      ((-1 : ℝ) ^ s) • cliffordFischerInner f (polynomialDirac^[s] g) := by
  induction s generalizing g with
  | zero => simp
  | succ s ih =>
      rw [polynomialPositionPower_succ, cliffordFischerInner_polynomialPosition, ih,
        Function.iterate_succ_apply, pow_succ, mul_neg_one, neg_smul]

/-! ## The decomposition `⟨x, u⟩ⁿ/n! = ∑ₖ xᵏ E_{n,k}(x, u) uᵏ` -/

/-- The scalar factor `(−1)ᵏ/Γₖ(n − k)` of the `k`-th Fischer exponential of degree `n`. -/
def fischerExpConstant (m n k : ℕ) : ℝ :=
  (-1 : ℝ) ^ k / positionDiracProduct m (n - k) k

/-- The **`k`-th Fischer exponential of degree `n`**,
`E_{n,k}(x, u) = (−1)ᵏ Q^{(n−k)}_u(x)/Γₖ(n − k)`. -/
def fischerExpComponent (m n k : ℕ) (x u : Fin m → ℝ) : EuclideanCliffordAlgebra m :=
  fischerExpConstant m n k • cliffordPolynomialRealize m (fischerExpKernel m (n - k) u) x

/-- The polynomial in `x` realizing `xᵏ E_{n,k}(x, u) uᵏ`. -/
private def fischerExpTerm (m n k : ℕ) (u : Fin m → ℝ) : CliffordPolynomial m :=
  polynomialPositionPower k (polynomialRightMul
    (fischerExpConstant m n k • CliffordAlgebra.ι (euclideanQuadraticForm m) u ^ k)
    (fischerExpKernel m (n - k) u))

private theorem fischerExpTerm_mem (hm : 0 < m) {n k : ℕ} (hk : k ≤ n) (u : Fin m → ℝ) :
    fischerExpTerm m n k u ∈ positionMonogenicPiece m n ⟨k, Nat.lt_succ_of_le hk⟩ :=
  mem_positionMonogenicPiece.mpr ⟨_, polynomialRightMul_mem_homogeneousMonogenicSubmodule _
    (fischerExpKernel_mem hm (n - k) u), rfl⟩

private theorem cliffordPolynomialRealize_fischerExpTerm (n k : ℕ) (x u : Fin m → ℝ) :
    cliffordPolynomialRealize m (fischerExpTerm m n k u) x =
      CliffordAlgebra.ι (euclideanQuadraticForm m) x ^ k * fischerExpComponent m n k x u *
        CliffordAlgebra.ι (euclideanQuadraticForm m) u ^ k := by
  rw [fischerExpTerm, cliffordPolynomialRealize_polynomialPositionPower,
    cliffordPolynomialRealize_polynomialRightMul, fischerExpComponent]
  simp only [mul_smul_comm, smul_mul_assoc, mul_assoc]

/-- The pairing of a summand with a piece: `⟨xᵏ E_{n,k} uᵏ, xˢ φ⟩ = δₖₛ uˢ φ(u)`. -/
private theorem cliffordFischerInner_fischerExpTerm (hm : 0 < m) {n k s : ℕ} (hk : k ≤ n) (hs : s ≤ n)
    {φ : CliffordPolynomial m} (hφ : φ ∈ homogeneousMonogenicSubmodule m (n - s))
    (u : Fin m → ℝ) :
    cliffordFischerInner (fischerExpTerm m n k u) (polynomialPositionPower s φ) =
      if k = s then CliffordAlgebra.ι (euclideanQuadraticForm m) u ^ s *
        cliffordPolynomialRealize m φ u else 0 := by
  split_ifs with hks
  · subst hks
    obtain ⟨hφh, hφm⟩ := (mem_homogeneousMonogenicSubmodule φ).mp hφ
    rw [fischerExpTerm, cliffordFischerInner_polynomialPositionPower_left,
      polynomialDirac_iterate_polynomialPositionPower hφh hφm,
      cliffordFischerInner_polynomialRightMul_left, cliffordFischerInner_real_smul_right,
      cliffordFischerInner_fischerExpKernel hm hφ, map_smul, cliffordConj_ι_pow]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
    have hΓ := positionDiracProduct_ne_zero hm (n - k) k
    have hsq : ((-1 : ℝ) ^ k) * ((-1) ^ k) = 1 := by rw [← mul_pow]; norm_num
    convert one_smul ℝ _ using 2
    rw [fischerExpConstant]
    field_simp
    rw [← pow_mul, pow_mul', show ((-1 : ℝ) ^ 4) = 1 by norm_num, one_pow]
  · exact cliffordFischerInner_positionMonogenicPiece_eq_zero_of_ne
      (s := ⟨k, Nat.lt_succ_of_le hk⟩) (t := ⟨s, Nat.lt_succ_of_le hs⟩)
      (fun h => hks (Fin.mk.inj_iff.mp h)) (fischerExpTerm_mem hm hk u)
      (mem_positionMonogenicPiece.mpr ⟨φ, hφ, rfl⟩)

/-- The degree-`n` remainder `⟨u, x⟩ⁿ/n! − ∑ₖ xᵏ E_{n,k} uᵏ` is orthogonal to `P_n`. -/
private theorem cliffordFischerInner_fischerExpRemainder (hm : 0 < m) (n : ℕ) (u : Fin m → ℝ)
    {p : CliffordPolynomial m} (hp : p ∈ homogeneousCliffordSubmodule m n) :
    cliffordFischerInner
      (cliffordInnerPowerKernel m n u - ∑ k ∈ range (n + 1), fischerExpTerm m n k u) p = 0 := by
  have hp' : p ∈ ⨆ s, positionMonogenicPiece m n s := by
    rw [iSup_positionMonogenicPiece hm n]
    exact hp
  refine Submodule.iSup_induction _ (motive := fun p => cliffordFischerInner
      (cliffordInnerPowerKernel m n u - ∑ k ∈ range (n + 1), fischerExpTerm m n k u) p = 0)
    hp' ?_ ?_ ?_
  · intro s q hq
    obtain ⟨φ, hφ, rfl⟩ := mem_positionMonogenicPiece.mp hq
    obtain ⟨s, hs⟩ := s
    have hs' : s ≤ n := Nat.lt_succ_iff.mp hs
    have hhom := polynomialPositionPower_mem_homogeneous s
      ((mem_homogeneousMonogenicSubmodule φ).mp hφ).1
    rw [show n - s + s = n by omega] at hhom
    rw [sub_eq_add_neg, cliffordFischerInner_add_left, ← Finset.sum_neg_distrib,
      cliffordFischerInner_sum_left]
    simp only [cliffordFischerInner_neg_left]
    rw [Finset.sum_congr rfl fun k hk => by
      rw [cliffordFischerInner_fischerExpTerm hm (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
        hs' hφ]]
    rw [Finset.sum_neg_distrib, Finset.sum_ite_eq' (range (n + 1)) s,
      ite_eq_left_iff.mpr fun h => absurd (Finset.mem_range.mpr hs) h,
      cliffordFischerInner_cliffordInnerPowerKernel hhom,
      cliffordPolynomialRealize_polynomialPositionPower, add_neg_cancel]
  · exact cliffordFischerInner_zero_right _
  · intro p q hp hq
    rw [cliffordFischerInner_add_right, hp, hq, add_zero]

/-- **The Fischer decomposition of the exponential kernel, degree `n`**:
`⟨u, x⟩ⁿ/n! = ∑_{k ≤ n} xᵏ E_{n,k}(x, u) uᵏ`. -/
theorem inner_pow_div_factorial_eq_sum_fischerExpComponent (hm : 0 < m) (n : ℕ)
    (x u : Fin m → ℝ) :
    algebraMap ℝ (EuclideanCliffordAlgebra m) ((∑ i, u i * x i) ^ n / n.factorial) =
      ∑ k ∈ range (n + 1), CliffordAlgebra.ι (euclideanQuadraticForm m) x ^ k *
        fischerExpComponent m n k x u * CliffordAlgebra.ι (euclideanQuadraticForm m) u ^ k := by
  have hmem : cliffordInnerPowerKernel m n u - ∑ k ∈ range (n + 1), fischerExpTerm m n k u ∈
      homogeneousCliffordSubmodule m n := by
    refine Submodule.sub_mem _ (cliffordInnerPowerKernel_mem n u) (Submodule.sum_mem _ fun k hk => ?_)
    exact positionMonogenicPiece_le m n _ (fischerExpTerm_mem hm
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) u)
  have h := cliffordFischerInner_cliffordInnerPowerKernel hmem x
  rw [← cliffordFischerInner_conj, cliffordFischerInner_fischerExpRemainder hm n u
    (cliffordInnerPowerKernel_mem n x), map_zero, map_sub, map_sum, Pi.sub_apply, Finset.sum_apply,
    cliffordPolynomialRealize_cliffordInnerPowerKernel, eq_comm, sub_eq_zero] at h
  rw [h]
  exact Finset.sum_congr rfl fun k _ => cliffordPolynomialRealize_fischerExpTerm n k x u

/-- **Each `E_{n,k}` is bimonogenic**: for every `u` it is a left monogenic polynomial of degree
`n − k` in `x`, and for every `x` it is a right monogenic polynomial of degree `n − k` in `u`. -/
theorem fischerExpComponent_bimonogenic (hm : 0 < m) (n k : ℕ) (x u : Fin m → ℝ) :
    (∃ P ∈ homogeneousMonogenicSubmodule m (n - k),
      (fun x => fischerExpComponent m n k x u) = cliffordPolynomialRealize m P) ∧
    (∃ P ∈ homogeneousRightMonogenicSubmodule m (n - k),
      (fun u => fischerExpComponent m n k x u) = cliffordPolynomialRealize m P) := by
  obtain ⟨h₁, h₂, h₃⟩ := fischerExpKernel_bimonogenic hm (n - k) x u
  refine ⟨⟨fischerExpConstant m n k • fischerExpKernel m (n - k) u, Submodule.smul_mem _ _ h₁, ?_⟩,
    ⟨fischerExpConstant m n k • polynomialCliffordConj (fischerExpKernel m (n - k) x),
      Submodule.smul_mem _ _ h₂, ?_⟩⟩
  · funext x
    rw [map_smul, Pi.smul_apply, fischerExpComponent]
  · funext u
    rw [map_smul, Pi.smul_apply, ← h₃, fischerExpComponent]

/-- `E_{n,0} = Q^{(n)}_u(x)`: the `0`-th Fischer exponential is the monogenic kernel itself. -/
theorem fischerExpComponent_zero (n : ℕ) (x u : Fin m → ℝ) :
    fischerExpComponent m n 0 x u = cliffordPolynomialRealize m (fischerExpKernel m n u) x := by
  simp [fischerExpComponent, fischerExpConstant, positionDiracProduct]

end CliffordAnalysis
