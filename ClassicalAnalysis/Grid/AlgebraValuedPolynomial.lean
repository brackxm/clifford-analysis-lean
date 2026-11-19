/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.DiracWeyl.DiracPositionInverse
public import ClassicalAnalysis.Grid.PolynomialDifference
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-!
# Polynomials with values in an algebra

Polynomials in `m` commuting variables with values in an `R`-algebra `A`, the
`A ⊗[R] MvPolynomial (Fin m) R` (`AlgPoly R A m`), the setting of [BDeSSV09b, §6] with `A` the
Clifford algebra of the forward and backward basis vectors. Scalar operators act on the second
factor (`polyLift`), left multiplications by elements of `A` on the first (`coefMul`); the two
commute (`coefMul_comp_polyLift`). Here:

* `polyComp n` — the homogeneous component of degree `n`; `IsAlgPolyDegLE Q N` — `Q` has degree at
  most `N`; `homogSubmodule k` — the homogeneous polynomials of degree `k`; `sum_polyComp` — a
  polynomial is the sum of its components; `exists_isPolyDegLE` — every polynomial has a degree;
* `algPolyEval` — the polynomial as a function on `ℤᵐ`, with `algPolyEval_polyFwd`,
  `algPolyEval_polyBwd`, `algPolyEval_coefMul`; `algPolyEval_injective` — over a field of
  characteristic zero it determines the polynomial;
* `vecDirac e`, `vecPos e` — for vectors `eⱼ ∈ A`, the Dirac operator `∂ₓ = ∑ⱼ eⱼ∂ⱼ` and the
  vector variable `x = ∑ⱼ eⱼxⱼ`; `isDiracPositionGrading` — for `eⱼeₖ + eₖeⱼ = −2δⱼₖ` they satisfy
  `x∂ₓ + ∂ₓx = −(2k + m)` on homogeneous polynomials of degree `k`, so
  (`ClassicalAnalysis/DiracWeyl/DiracPositionInverse.lean`) **`∂ₓx` is a bijection of the homogeneous
  polynomials of each degree** (`vecDirac_vecPos_injective`, `exists_vecDirac_vecPos_eq`);
* `polyComp_polyLift_eq_zero` — an operator lowering the degree of homogeneous polynomials by two
  does so on `A`-valued polynomials.

Clifford-free: `eⱼ` are any anticommuting square roots of `−1`. See the reference key in
`references.md`.
-/

@[expose] public section

noncomputable section

open MvPolynomial Finset TensorProduct

namespace ClassicalAnalysis

variable (R A : Type*) [CommRing R] [Ring A] [Algebra R A] (m : ℕ)

/-- **Polynomials in `m` variables with values in `A`**: `A ⊗[R] R[x₁, …, xₘ]`. -/
abbrev AlgPoly := A ⊗[R] MvPolynomial (Fin m) R

variable {R A m}

/-- A scalar operator acting on the polynomial factor. -/
def polyLift (L : MvPolynomial (Fin m) R →ₗ[R] MvPolynomial (Fin m) R) :
    AlgPoly R A m →ₗ[R] AlgPoly R A m :=
  L.lTensor A

/-- The left multiplication by `a ∈ A` on the coefficients. -/
def coefMul (a : A) : AlgPoly R A m →ₗ[R] AlgPoly R A m :=
  (LinearMap.mulLeft R a).rTensor _

@[simp]
theorem polyLift_tmul (L : MvPolynomial (Fin m) R →ₗ[R] MvPolynomial (Fin m) R) (a : A)
    (p : MvPolynomial (Fin m) R) : polyLift L (a ⊗ₜ[R] p) = a ⊗ₜ L p := rfl

@[simp]
theorem coefMul_tmul (b a : A) (p : MvPolynomial (Fin m) R) :
    coefMul b (a ⊗ₜ[R] p) = (b * a) ⊗ₜ p := rfl

theorem polyLift_comp (L L' : MvPolynomial (Fin m) R →ₗ[R] MvPolynomial (Fin m) R)
    (Q : AlgPoly R A m) : polyLift L (polyLift L' Q) = polyLift (L ∘ₗ L') Q := by
  rw [polyLift, polyLift, polyLift, LinearMap.lTensor_comp, LinearMap.comp_apply]

theorem polyLift_sub (L L' : MvPolynomial (Fin m) R →ₗ[R] MvPolynomial (Fin m) R)
    (Q : AlgPoly R A m) : polyLift (L - L') Q = polyLift L Q - polyLift L' Q := by
  rw [polyLift, polyLift, polyLift, LinearMap.lTensor_sub, LinearMap.sub_apply]

theorem coefMul_comp_polyLift (a : A) (L : MvPolynomial (Fin m) R →ₗ[R] MvPolynomial (Fin m) R)
    (Q : AlgPoly R A m) : coefMul a (polyLift L Q) = polyLift L (coefMul a Q) := by
  induction Q using TensorProduct.inductionOn with
  | tmul b p => simp
  | add Q Q' hQ hQ' => rw [map_add, map_add, hQ, hQ', map_add, map_add]

theorem coefMul_add (a b : A) (Q : AlgPoly R A m) :
    coefMul (a + b) Q = coefMul a Q + coefMul b Q := by
  induction Q using TensorProduct.inductionOn with
  | tmul c p => simp [add_mul, add_tmul]
  | add Q Q' hQ hQ' => rw [map_add, map_add, map_add, hQ, hQ']; abel

theorem coefMul_coefMul (a b : A) (Q : AlgPoly R A m) :
    coefMul a (coefMul b Q) = coefMul (a * b) Q := by
  induction Q using TensorProduct.inductionOn with
  | tmul c p => simp [mul_assoc]
  | add Q Q' hQ hQ' => rw [map_add, map_add, hQ, hQ', map_add]

theorem coefMul_neg_one (Q : AlgPoly R A m) : coefMul (-1) Q = -Q := by
  induction Q using TensorProduct.inductionOn with
  | tmul c p => simp [neg_tmul]
  | add Q Q' hQ hQ' => rw [map_add, hQ, hQ', neg_add]

/-! ## Homogeneous components and degrees -/

/-- **The homogeneous component of degree `n`**. -/
def polyComp (n : ℕ) : AlgPoly R A m →ₗ[R] AlgPoly R A m :=
  polyLift (homogeneousComponent n)

/-- **`Q` has degree at most `N`**: its components of degree above `N` vanish. -/
def IsAlgPolyDegLE (Q : AlgPoly R A m) (N : ℕ) : Prop :=
  ∀ n, N < n → polyComp n Q = 0

variable (R A m) in
/-- **The homogeneous polynomials of degree `k`**. -/
def homogSubmodule (k : ℕ) : Submodule R (AlgPoly R A m) where
  carrier := {Q | ∀ n, n ≠ k → polyComp n Q = 0}
  add_mem' {Q Q'} hQ hQ' n hn := by rw [map_add, hQ n hn, hQ' n hn, add_zero]
  zero_mem' n _ := map_zero _
  smul_mem' c Q hQ n hn := by rw [map_smul, hQ n hn, smul_zero]

theorem mem_homogSubmodule {k : ℕ} {Q : AlgPoly R A m} :
    Q ∈ homogSubmodule R A m k ↔ ∀ n, n ≠ k → polyComp n Q = 0 := Iff.rfl

theorem sum_homogeneousComponent_of_le (p : MvPolynomial (Fin m) R) {M : ℕ}
    (hM : p.totalDegree ≤ M) : ∑ i ∈ range (M + 1), homogeneousComponent i p = p := by
  conv_rhs => rw [← sum_homogeneousComponent p]
  refine (sum_subset (range_subset_range.2 (by omega)) fun i hi hi' => ?_).symm
  exact homogeneousComponent_eq_zero i p (by simp at hi hi'; omega)

/-- Every polynomial is the sum of finitely many of its components. -/
theorem exists_sum_polyComp (Q : AlgPoly R A m) :
    ∃ N, ∀ M, N ≤ M → (∀ n, M < n → polyComp n Q = 0) ∧
      ∑ n ∈ range (M + 1), polyComp n Q = Q := by
  induction Q using TensorProduct.inductionOn with
  | tmul a p =>
    refine ⟨p.totalDegree, fun M hM => ⟨fun n hn => ?_, ?_⟩⟩
    · simp [polyComp, homogeneousComponent_eq_zero n p (by omega)]
    · simp only [polyComp, polyLift_tmul, ← tmul_sum]
      rw [sum_homogeneousComponent_of_le p hM]
  | add Q Q' hQ hQ' =>
    obtain ⟨N, hN⟩ := hQ
    obtain ⟨N', hN'⟩ := hQ'
    refine ⟨max N N', fun M hM => ⟨fun n hn => ?_, ?_⟩⟩
    · rw [map_add, (hN M (le_of_max_le_left hM)).1 n hn, (hN' M (le_of_max_le_right hM)).1 n hn,
        add_zero]
    · simp only [map_add, sum_add_distrib]
      rw [(hN M (le_of_max_le_left hM)).2, (hN' M (le_of_max_le_right hM)).2]

/-- **Every polynomial has a degree.** -/
theorem exists_isPolyDegLE (Q : AlgPoly R A m) : ∃ N, IsAlgPolyDegLE Q N := by
  obtain ⟨N, hN⟩ := exists_sum_polyComp Q
  exact ⟨N, (hN N le_rfl).1⟩

/-- **A polynomial of degree at most `N` is the sum of its components of degree at most `N`.** -/
theorem sum_polyComp {Q : AlgPoly R A m} {N : ℕ} (hQ : IsAlgPolyDegLE Q N) :
    ∑ n ∈ range (N + 1), polyComp n Q = Q := by
  obtain ⟨M, hM⟩ := exists_sum_polyComp Q
  conv_rhs => rw [← (hM (max M N) (le_max_left _ _)).2]
  refine sum_subset (range_subset_range.2 (by omega)) fun n hn hn' => ?_
  exact hQ n (by simp at hn hn'; omega)

theorem eq_zero_of_polyComp {Q : AlgPoly R A m} (hQ : ∀ n, polyComp n Q = 0) : Q = 0 := by
  rw [← sum_polyComp (N := 0) fun n _ => hQ n]
  simp [hQ]

theorem polyComp_polyComp (n k : ℕ) (Q : AlgPoly R A m) :
    polyComp n (polyComp k Q) = if n = k then polyComp k Q else 0 := by
  rw [polyComp, polyComp, polyLift_comp]
  have : (homogeneousComponent n ∘ₗ homogeneousComponent k :
      MvPolynomial (Fin m) R →ₗ[R] MvPolynomial (Fin m) R) =
        if n = k then homogeneousComponent k else 0 := by
    refine LinearMap.ext fun p => ?_
    rw [LinearMap.comp_apply, homogeneousComponent_of_mem (homogeneousComponent_mem k p)]
    split_ifs <;> rfl
  rw [this]
  split_ifs
  · rfl
  · simp [polyLift]

theorem polyComp_mem_homogSubmodule (k : ℕ) (Q : AlgPoly R A m) :
    polyComp k Q ∈ homogSubmodule R A m k := fun n hn => by
  rw [polyComp_polyComp]; simp [hn]

theorem polyComp_of_mem {k : ℕ} {Q : AlgPoly R A m} (hQ : Q ∈ homogSubmodule R A m k) :
    polyComp k Q = Q := by
  have hle : IsAlgPolyDegLE Q k := fun n hn => hQ n (by omega)
  have := sum_polyComp hle
  rw [sum_range_succ, sum_eq_zero fun n hn => hQ n (by simp at hn; omega), zero_add] at this
  exact this

theorem isAlgPolyDegLE_of_mem {k : ℕ} {Q : AlgPoly R A m} (hQ : Q ∈ homogSubmodule R A m k) :
    IsAlgPolyDegLE Q k := fun n hn => hQ n (by omega)

theorem IsAlgPolyDegLE.mono {Q : AlgPoly R A m} {N N' : ℕ} (hQ : IsAlgPolyDegLE Q N) (h : N ≤ N') :
    IsAlgPolyDegLE Q N' := fun n hn => hQ n (by omega)

theorem IsAlgPolyDegLE.add {Q Q' : AlgPoly R A m} {N : ℕ} (hQ : IsAlgPolyDegLE Q N)
    (hQ' : IsAlgPolyDegLE Q' N) : IsAlgPolyDegLE (Q + Q') N := fun n hn => by
  rw [map_add, hQ n hn, hQ' n hn, add_zero]

theorem IsAlgPolyDegLE.sub {Q Q' : AlgPoly R A m} {N : ℕ} (hQ : IsAlgPolyDegLE Q N)
    (hQ' : IsAlgPolyDegLE Q' N) : IsAlgPolyDegLE (Q - Q') N := fun n hn => by
  rw [map_sub, hQ n hn, hQ' n hn, sub_zero]

/-- **`Q` has degree below `N`**: its components of degree `N` and above vanish (for `N = 0`,
`Q = 0`). -/
def IsAlgPolyDegLT (Q : AlgPoly R A m) (N : ℕ) : Prop :=
  ∀ n, N ≤ n → polyComp n Q = 0

theorem IsAlgPolyDegLT.add {Q Q' : AlgPoly R A m} {N : ℕ} (hQ : IsAlgPolyDegLT Q N)
    (hQ' : IsAlgPolyDegLT Q' N) : IsAlgPolyDegLT (Q + Q') N := fun n hn => by
  rw [map_add, hQ n hn, hQ' n hn, add_zero]

theorem IsAlgPolyDegLT.sub {Q Q' : AlgPoly R A m} {N : ℕ} (hQ : IsAlgPolyDegLT Q N)
    (hQ' : IsAlgPolyDegLT Q' N) : IsAlgPolyDegLT (Q - Q') N := fun n hn => by
  rw [map_sub, hQ n hn, hQ' n hn, sub_zero]

theorem IsAlgPolyDegLT.mono {Q : AlgPoly R A m} {N N' : ℕ} (hQ : IsAlgPolyDegLT Q N) (h : N ≤ N') :
    IsAlgPolyDegLT Q N' := fun n hn => hQ n (by omega)

/-- A polynomial of degree at most `N` whose component of degree `N` vanishes has degree below
`N`. -/
theorem IsAlgPolyDegLE.isAlgPolyDegLT {Q : AlgPoly R A m} {N : ℕ} (hQ : IsAlgPolyDegLE Q N)
    (h : polyComp N Q = 0) : IsAlgPolyDegLT Q N := fun n hn =>
  (eq_or_lt_of_le hn).elim (fun e => e ▸ h) (hQ n)

theorem isAlgPolyDegLT_zero_iff {Q : AlgPoly R A m} : IsAlgPolyDegLT Q 0 ↔ Q = 0 :=
  ⟨fun h => eq_zero_of_polyComp fun n => h n (Nat.zero_le n), fun h n _ => by rw [h, map_zero]⟩

theorem isAlgPolyDegLT_succ_iff {Q : AlgPoly R A m} {N : ℕ} :
    IsAlgPolyDegLT Q (N + 1) ↔ IsAlgPolyDegLE Q N :=
  ⟨fun h n hn => h n hn, fun h n hn => h n hn⟩

/-- **An operator lowering the degree of homogeneous polynomials by two** does so on `A`-valued
polynomials: the component of degree `n` of `LQ` vanishes when `Q` has degree below `n + 2`. -/
theorem polyComp_polyLift_eq_zero {L : MvPolynomial (Fin m) R →ₗ[R] MvPolynomial (Fin m) R}
    (hL : ∀ n i p, i < n + 2 → homogeneousComponent n (L (homogeneousComponent i p)) = 0)
    {Q : AlgPoly R A m} {N n : ℕ} (hQ : IsAlgPolyDegLE Q N) (hn : N < n + 2) :
    polyComp n (polyLift L Q) = 0 := by
  rw [← sum_polyComp hQ, map_sum, map_sum]
  refine sum_eq_zero fun i hi => ?_
  rw [polyComp, polyComp, polyLift_comp, polyLift_comp]
  have : ((homogeneousComponent n ∘ₗ L) ∘ₗ homogeneousComponent i :
      MvPolynomial (Fin m) R →ₗ[R] MvPolynomial (Fin m) R) = 0 := by
    refine LinearMap.ext fun p => ?_
    exact hL n i p (by simp at hi; omega)
  rw [this]
  simp [polyLift]

theorem polyComp_coefMul (n : ℕ) (a : A) (Q : AlgPoly R A m) :
    polyComp n (coefMul a Q) = coefMul a (polyComp n Q) :=
  (coefMul_comp_polyLift a _ Q).symm

/-! ## The polynomial as a function on `ℤᵐ` -/

/-- The bilinear map `(a, p) ↦ (x ↦ p(x) a)`. -/
def algPolyEvalBilin : A →ₗ[R] MvPolynomial (Fin m) R →ₗ[R] ((Fin m → ℤ) → A) :=
  LinearMap.mk₂ R (fun a p x => gridPolyFun p x • a)
    (fun a a' p => by funext x; simp [smul_add])
    (fun c a p => by funext x; simp [smul_comm c])
    (fun a p p' => by funext x; simp [gridPolyFun, add_smul])
    (fun c a p => by funext x; simp [gridPolyFun, mul_smul])

/-- **An `A`-valued polynomial as a function on `ℤᵐ`**: `(a ⊗ p)(x) = p(x) a`. -/
def algPolyEval : AlgPoly R A m →ₗ[R] ((Fin m → ℤ) → A) :=
  TensorProduct.lift algPolyEvalBilin

@[simp]
theorem algPolyEval_tmul (a : A) (p : MvPolynomial (Fin m) R) (x : Fin m → ℤ) :
    algPolyEval (a ⊗ₜ[R] p) x = gridPolyFun p x • a := rfl

theorem algPolyEval_coefMul (a : A) (Q : AlgPoly R A m) (x : Fin m → ℤ) :
    algPolyEval (coefMul a Q) x = a * algPolyEval Q x := by
  induction Q using TensorProduct.inductionOn with
  | tmul b p => simp
  | add Q Q' hQ hQ' => simp only [map_add, Pi.add_apply, hQ, hQ', mul_add]

/-- On `ℤᵐ` the forward difference of an `A`-valued polynomial is `gridFwd`. -/
theorem algPolyEval_polyFwd (j : Fin m) (Q : AlgPoly R A m) :
    algPolyEval (polyLift (polyFwd j) Q) = gridFwd j (algPolyEval Q) := by
  induction Q using TensorProduct.inductionOn with
  | tmul a p =>
    funext x
    rw [polyLift_tmul, algPolyEval_tmul, ← gridFwd_gridPolyFun, gridFwd, gridFwd, algPolyEval_tmul,
      algPolyEval_tmul, sub_smul]
  | add Q Q' hQ hQ' => rw [map_add, map_add, hQ, hQ', map_add, gridFwd_add]

/-- On `ℤᵐ` the backward difference of an `A`-valued polynomial is `gridBwd`. -/
theorem algPolyEval_polyBwd (j : Fin m) (Q : AlgPoly R A m) :
    algPolyEval (polyLift (polyBwd j) Q) = gridBwd j (algPolyEval Q) := by
  induction Q using TensorProduct.inductionOn with
  | tmul a p =>
    funext x
    rw [polyLift_tmul, algPolyEval_tmul, ← gridBwd_gridPolyFun, gridBwd, gridBwd, algPolyEval_tmul,
      algPolyEval_tmul, sub_smul]
  | add Q Q' hQ hQ' => rw [map_add, map_add, hQ, hQ', map_add, gridBwd_add]

/-- **An `A`-valued polynomial is determined by its values on `ℤᵐ`** (over a field of
characteristic zero). -/
theorem algPolyEval_injective {K : Type*} [Field K] [CharZero K] [Algebra K A] :
    Function.Injective (algPolyEval (R := K) (A := A) (m := m)) := by
  classical
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro Q hQ
  let b := Module.Free.chooseBasis K A
  obtain ⟨c, hcQ⟩ := TensorProduct.eq_repr_basis_left b Q
  rw [← hcQ] at hQ ⊢
  have hc : c = 0 := by
    refine Finsupp.ext fun i => ?_
    refine gridPolyFun_injective (R := K) (funext fun x => ?_)
    have hx := congrFun hQ x
    simp only [Finsupp.sum, map_sum, Finset.sum_apply, algPolyEval_tmul, Pi.zero_apply] at hx
    have := linearIndependent_iff'.1 b.linearIndependent c.support
      (fun i => gridPolyFun (c i) x) hx
    by_cases hi : i ∈ c.support
    · rw [this i hi]; simp [gridPolyFun]
    · simp [Finsupp.notMem_support_iff.1 hi, gridPolyFun]
  simp [hc]

/-! ## The Dirac operator and the vector variable -/

/-- **The Dirac operator** `∂ₓ = ∑ⱼ eⱼ∂ⱼ` on `A`-valued polynomials. -/
def vecDirac (e : Fin m → A) : AlgPoly R A m →ₗ[R] AlgPoly R A m :=
  ∑ j, coefMul (e j) ∘ₗ polyLift (pderiv j).toLinearMap

/-- **The vector variable** `x = ∑ⱼ eⱼxⱼ` acting by left multiplication. -/
def vecPos (e : Fin m → A) : AlgPoly R A m →ₗ[R] AlgPoly R A m :=
  ∑ j, coefMul (e j) ∘ₗ polyLift (LinearMap.mulLeft R (X j))

theorem vecDirac_tmul (e : Fin m → A) (a : A) (p : MvPolynomial (Fin m) R) :
    vecDirac e (a ⊗ₜ[R] p) = ∑ j, (e j * a) ⊗ₜ pderiv j p := by
  simp [vecDirac]

theorem vecPos_tmul (e : Fin m → A) (a : A) (p : MvPolynomial (Fin m) R) :
    vecPos e (a ⊗ₜ[R] p) = ∑ j, (e j * a) ⊗ₜ (X j * p) := by
  simp [vecPos]

theorem polyComp_vecDirac (e : Fin m → A) (n : ℕ) (Q : AlgPoly R A m) :
    polyComp n (vecDirac e Q) = vecDirac e (polyComp (n + 1) Q) := by
  induction Q using TensorProduct.inductionOn with
  | tmul a p =>
    simp only [vecDirac_tmul, polyComp, polyLift_tmul, map_sum, homogeneousComponent_pderiv]
  | add Q Q' hQ hQ' => rw [map_add, map_add, hQ, hQ', map_add, map_add]

theorem polyComp_succ_vecPos (e : Fin m → A) (n : ℕ) (Q : AlgPoly R A m) :
    polyComp (n + 1) (vecPos e Q) = vecPos e (polyComp n Q) := by
  induction Q using TensorProduct.inductionOn with
  | tmul a p =>
    simp only [vecPos_tmul, polyComp, polyLift_tmul, map_sum, homogeneousComponent_succ_X_mul]
  | add Q Q' hQ hQ' => rw [map_add, map_add, hQ, hQ', map_add, map_add]

theorem polyComp_zero_vecPos (e : Fin m → A) (Q : AlgPoly R A m) :
    polyComp 0 (vecPos e Q) = 0 := by
  induction Q using TensorProduct.inductionOn with
  | tmul a p =>
    simp only [vecPos_tmul, polyComp, polyLift_tmul, map_sum, homogeneousComponent_zero_X_mul,
      tmul_zero, sum_const_zero]
  | add Q Q' hQ hQ' => rw [map_add, map_add, hQ, hQ', add_zero]

theorem IsAlgPolyDegLE.vecPos {e : Fin m → A} {Q : AlgPoly R A m} {N : ℕ}
    (hQ : IsAlgPolyDegLE Q N) :
    IsAlgPolyDegLE (vecPos e Q) (N + 1) := fun n hn => by
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  rw [polyComp_succ_vecPos, hQ n (by omega), map_zero]

theorem IsAlgPolyDegLT.vecPos {e : Fin m → A} {Q : AlgPoly R A m} {N : ℕ}
    (hQ : IsAlgPolyDegLT Q N) :
    IsAlgPolyDegLT (vecPos e Q) (N + 1) := fun n hn => by
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  rw [polyComp_succ_vecPos, hQ n (by omega), map_zero]

theorem IsAlgPolyDegLE.vecDirac {e : Fin m → A} {Q : AlgPoly R A m} {N : ℕ}
    (hQ : IsAlgPolyDegLE Q (N + 1)) : IsAlgPolyDegLE (vecDirac e Q) N := fun n hn => by
  rw [polyComp_vecDirac, hQ (n + 1) (by omega), map_zero]

/-- The computation behind `vecPos_vecDirac_add_tmul`. -/
theorem sum_tmul_pderiv_add {e : Fin m → A} (he : ∀ j, e j * e j = -1)
    (hee : ∀ j l, j ≠ l → e j * e l + e l * e j = 0) (a : A) {p : MvPolynomial (Fin m) R}
    {k : ℕ} (hp : p.IsHomogeneous k) :
    (∑ l, ∑ j, (e j * (e l * a)) ⊗ₜ[R] (X j * pderiv l p)) +
      ∑ j, ∑ l, (e l * (e j * a)) ⊗ₜ[R] (pderiv l (X j * p)) =
      -((2 * k + m : ℕ) : R) • (a ⊗ₜ[R] p) := by
  classical
  have h1 : ∀ j l, pderiv l (X j * p) = (if l = j then p else 0) + X j * pderiv l p := by
    intro j l
    rw [pderiv_mul, pderiv_X]
    by_cases h : l = j
    · subst h; simp
    · simp [h]
  simp_rw [h1, tmul_add, sum_add_distrib]
  have hd : ∑ j, ∑ l, (e l * (e j * a)) ⊗ₜ[R] (if l = j then p else 0) =
      (m : R) • ((-a) ⊗ₜ[R] p) := by
    simp_rw [apply_ite (TensorProduct.tmul R (e _ * (e _ * a))), tmul_zero, sum_ite_eq',
      mem_univ, ite_true, ← mul_assoc, he, neg_one_mul, sum_const, card_univ, Fintype.card_fin,
      Nat.cast_smul_eq_nsmul]
  have hc : ∑ l, ∑ j, (e j * (e l * a)) ⊗ₜ[R] (X j * pderiv l p) +
      ∑ j, ∑ l, (e l * (e j * a)) ⊗ₜ[R] (X j * pderiv l p) =
        (-2 : R) • (a ⊗ₜ[R] ((k : R) • p)) := by
    rw [sum_comm (f := fun l j => (e j * (e l * a)) ⊗ₜ[R] (X j * pderiv l p)),
      ← sum_add_distrib]
    have : ∀ j l, (e j * (e l * a)) ⊗ₜ[R] (X j * pderiv l p) +
        (e l * (e j * a)) ⊗ₜ[R] (X j * pderiv l p) =
          if l = j then (-2 : R) • (a ⊗ₜ[R] (X j * pderiv j p)) else 0 := by
      intro j l
      rw [← add_tmul, ← mul_assoc, ← mul_assoc, ← add_mul]
      split_ifs with hjl
      · subst hjl
        rw [he, smul_tmul', show (-2 : R) • a = (-1 + -1) * a by
          rw [Algebra.smul_def, map_neg, map_ofNat]; noncomm_ring]
      · rw [hee j l (Ne.symm hjl), zero_mul, zero_tmul]
    simp_rw [← sum_add_distrib, this, sum_ite_eq', mem_univ, ite_true, ← smul_sum, ← tmul_sum,
      hp.sum_X_mul_pderiv, ← Nat.cast_smul_eq_nsmul R]
  rw [← add_assoc, add_right_comm, hc, hd, tmul_smul, smul_smul, neg_tmul, smul_neg, ← neg_smul,
    ← add_smul]
  congr 1
  push_cast; ring

/-- **`x∂ₓ + ∂ₓx = −(2k + m)`** on a homogeneous scalar polynomial of degree `k` times `a`. -/
theorem vecPos_vecDirac_add_tmul {e : Fin m → A} (he : ∀ j, e j * e j = -1)
    (hee : ∀ j l, j ≠ l → e j * e l + e l * e j = 0) (a : A) {p : MvPolynomial (Fin m) R}
    {k : ℕ} (hp : p.IsHomogeneous k) :
    vecPos e (vecDirac e (a ⊗ₜ[R] p)) + vecDirac e (vecPos e (a ⊗ₜ[R] p)) =
      -((2 * k + m : ℕ) : R) • (a ⊗ₜ[R] p) := by
  rw [vecDirac_tmul, map_sum, vecPos_tmul, map_sum]
  simp only [vecPos_tmul, vecDirac_tmul]
  exact sum_tmul_pderiv_add he hee a hp

/-- **`x∂ₓ + ∂ₓx = −(2k + m)`** on the homogeneous polynomials of degree `k`. -/
theorem vecPos_vecDirac_add {e : Fin m → A} (he : ∀ j, e j * e j = -1)
    (hee : ∀ j l, j ≠ l → e j * e l + e l * e j = 0) {k : ℕ} {Q : AlgPoly R A m}
    (hQ : Q ∈ homogSubmodule R A m k) :
    vecPos e (vecDirac e Q) + vecDirac e (vecPos e Q) = -((2 * k + m : ℕ) : R) • Q := by
  have key : ∀ Q' : AlgPoly R A m,
      vecPos e (vecDirac e (polyComp k Q')) + vecDirac e (vecPos e (polyComp k Q')) =
        -((2 * k + m : ℕ) : R) • polyComp k Q' := by
    intro Q'
    induction Q' using TensorProduct.inductionOn with
    | tmul a p =>
      exact vecPos_vecDirac_add_tmul he hee a (homogeneousComponent_isHomogeneous k p)
    | add Q Q' hQ hQ' =>
      rw [map_add, map_add, map_add, map_add, map_add, smul_add, ← hQ, ← hQ']
      abel
  rw [← polyComp_of_mem hQ]
  exact key Q

/-- **`∂ₓ`, `x` and the homogeneous polynomials** satisfy the relations of
`IsDiracPositionGrading`. -/
theorem isDiracPositionGrading {K : Type*} [Field K] [Algebra K A] {e : Fin m → A}
    (he : ∀ j, e j * e j = -1) (hee : ∀ j l, j ≠ l → e j * e l + e l * e j = 0) :
    IsDiracPositionGrading (vecDirac (R := K) e) (vecPos e) (homogSubmodule K A m) m where
  dirac_zero Q hQ := eq_zero_of_polyComp fun n => by
    rw [polyComp_vecDirac, hQ (n + 1) (by omega), map_zero]
  dirac_mem k Q hQ n hn := by rw [polyComp_vecDirac, hQ (n + 1) (by omega), map_zero]
  pos_mem k Q hQ n hn := by
    rcases n with _ | n
    · exact polyComp_zero_vecPos e Q
    · rw [polyComp_succ_vecPos, hQ n (by omega), map_zero]
  anticomm k Q hQ := vecPos_vecDirac_add he hee hQ

/-- **`∂ₓx` is injective on the homogeneous polynomials of each degree** (`m ≥ 1`). -/
theorem vecDirac_vecPos_injective {K : Type*} [Field K] [CharZero K] [Algebra K A]
    {e : Fin m → A} (he : ∀ j, e j * e j = -1) (hee : ∀ j l, j ≠ l → e j * e l + e l * e j = 0)
    (hm : 0 < m) {k : ℕ} {Q : AlgPoly K A m} (hQ : Q ∈ homogSubmodule K A m k)
    (h0 : vecDirac e (vecPos e Q) = 0) : Q = 0 :=
  (isDiracPositionGrading he hee).dirac_pos_injective hm hQ h0

/-- **`∂ₓx` maps the homogeneous polynomials of each degree onto themselves** (`m ≥ 1`). -/
theorem exists_vecDirac_vecPos_eq {K : Type*} [Field K] [CharZero K] [Algebra K A]
    {e : Fin m → A} (he : ∀ j, e j * e j = -1) (hee : ∀ j l, j ≠ l → e j * e l + e l * e j = 0)
    (hm : 0 < m) {k : ℕ} {F : AlgPoly K A m} (hF : F ∈ homogSubmodule K A m k) :
    ∃ Q ∈ homogSubmodule K A m k, vecDirac e (vecPos e Q) = F :=
  (isDiracPositionGrading he hee).exists_dirac_pos_eq hm hF

end ClassicalAnalysis
