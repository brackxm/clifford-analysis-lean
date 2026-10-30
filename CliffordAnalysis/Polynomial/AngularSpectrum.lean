/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Polynomial.Angular
public import CliffordAnalysis.Polynomial.HomogeneousComponent

/-!
# The spectrum of `Γ` on a homogeneous piece: the converse

`Polynomial/Angular.lean` computes `Γ(X^s M) = γ_s · X^s M` for `M` homogeneous monogenic of
degree `d − s`, with

`γ_s = −(d − s)` for `s` even,  `γ_s = (d − s) + n − 1` for `s` odd

(`angularEigenvalue n d s`).  This file proves the converse
([DSS92, II.1.12.1, Proposition 4, p. 220]): a nonzero homogeneous polynomial of degree `d` that
is an eigenvector of `Γ` is a single Fischer piece `X^s M`, and `s` is determined.

The proof is the source's.  Write `P = ∑ₛ Xˢ Mₛ` by the Fischer decomposition
(`fischerAssemblyEquiv`); then `Γ P = ∑ₛ γₛ Xˢ Mₛ`, and uniqueness of the decomposition turns
`Γ P = μ P` into `γₛ Mₛ = μ Mₛ` for every `s`.  What makes this a characterization is that the
`γₛ`, `s ≤ d`, are pairwise distinct (`angularEigenvalue_injOn`), so at most one `Mₛ` survives.

**The hypothesis is `0 < n`, not `n ≥ 2`.**  Two eigenvalues of opposite parity could agree only
if `−(d − s) = (d − t) + n − 1`, which for `n ≥ 1` forces `d − s = d − t = 0`, i.e. `s = t`.  The
coincidence at `n = 1` witnessed in `Examples/Angular.lean` (`Γ 1 = Γ(X · 1) = 0`) is between
*different degrees*, which the Euler operator already separates; within one degree it cannot
occur.  `0 < n` is what the Fischer decomposition itself needs.

The source's hypothesis is a joint eigenvector of `E` and `Γ`.  The core statement below
(`exists_eq_polynomialPositionPower_of_polynomialAngular_eq_smul`) assumes homogeneity of degree
`d` instead; the source's form (`exists_eq_polynomialPositionPower_of_eigen`) follows from it and
the first step of the source's proof, that a nonzero `E`-eigenvector is homogeneous
(`exists_mem_homogeneous_of_polynomialEuler_eq_smul`, `Polynomial/HomogeneousComponent.lean`).
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace CliffordAnalysis

/-- `Γ` as a real-linear map. -/
def polynomialAngularLinearMap {n : ℕ} : CliffordPolynomial n →ₗ[ℝ] CliffordPolynomial n :=
  -(polynomialPositionLinearMap.comp polynomialDiracLinearMap) -
    (polynomialEulerLinearMap (n := n)).restrictScalars ℝ

theorem polynomialAngularLinearMap_apply {n : ℕ} (f : CliffordPolynomial n) :
    polynomialAngularLinearMap f = polynomialAngular f := by
  simp only [polynomialAngularLinearMap, LinearMap.sub_apply, LinearMap.neg_apply,
    LinearMap.comp_apply, polynomialDiracLinearMap_apply, LinearMap.restrictScalars_apply]
  rfl

/-- The eigenvalue of `Γ` on the Fischer piece `X^s M_{d−s}`: `−(d − s)` for `s` even and
`(d − s) + n − 1` for `s` odd. -/
def angularEigenvalue (n d s : ℕ) : ℝ :=
  if Even s then -((d - s : ℕ) : ℝ) else (((d - s : ℕ) : ℝ) + n) - 1

/-- **The eigenvalues of the Fischer pieces of one degree are pairwise distinct**, for `0 < n`. -/
theorem angularEigenvalue_injOn {n d : ℕ} (hn : 0 < n) {s t : ℕ} (hs : s ≤ d) (ht : t ≤ d)
    (h : angularEigenvalue n d s = angularEigenvalue n d t) : s = t := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h0s : (0 : ℝ) ≤ ((d - s : ℕ) : ℝ) := Nat.cast_nonneg _
  have h0t : (0 : ℝ) ≤ ((d - t : ℕ) : ℝ) := Nat.cast_nonneg _
  unfold angularEigenvalue at h
  split_ifs at h
  · have : d - s = d - t := by exact_mod_cast neg_injective h
    omega
  · have hs0 : ((d - s : ℕ) : ℝ) = 0 := by linarith
    have ht0 : ((d - t : ℕ) : ℝ) = 0 := by linarith
    have : d - s = 0 := by exact_mod_cast hs0
    have : d - t = 0 := by exact_mod_cast ht0
    omega
  · have hs0 : ((d - s : ℕ) : ℝ) = 0 := by linarith
    have ht0 : ((d - t : ℕ) : ℝ) = 0 := by linarith
    have : d - s = 0 := by exact_mod_cast hs0
    have : d - t = 0 := by exact_mod_cast ht0
    omega
  · have : ((d - s : ℕ) : ℝ) = ((d - t : ℕ) : ℝ) := by linarith
    have : d - s = d - t := by exact_mod_cast this
    omega

/-- `Γ` on a Fischer expansion: `Γ(∑ₛ Xˢ Mₛ) = ∑ₛ γₛ Xˢ Mₛ`. -/
theorem polynomialAngular_fischerAssembly {n d : ℕ} (M : HomogeneousMonogenicTuple n d) :
    polynomialAngular (fischerAssembly n d M).1 =
      (fischerAssembly n d (fun s => angularEigenvalue n d s • M s)).1 := by
  rw [fischerAssembly_apply, fischerAssembly_apply, ← polynomialAngularLinearMap_apply, map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hM := (mem_homogeneousMonogenicSubmodule _).mp (M s).2
  rw [polynomialAngularLinearMap_apply,
    polynomialAngular_polynomialPositionPower hM.1 hM.2, Submodule.coe_smul,
    ← polynomialPositionPowerLinearMap_apply, ← polynomialPositionPowerLinearMap_apply, map_smul]
  rfl

/-- The Fischer assembly of a tuple with a single nonzero entry is that entry's piece. -/
theorem fischerAssembly_single {n d : ℕ} (s : Fin (d + 1))
    (M : HomogeneousMonogenicPolynomial n (d - (s : ℕ))) :
    (fischerAssembly n d (Pi.single s M)).1 = polynomialPositionPower (s : ℕ) M.1 := by
  rw [fischerAssembly_apply, Finset.sum_eq_single s]
  · simp
  · intro t _ hts
    rw [Pi.single_eq_of_ne hts, ZeroMemClass.coe_zero, ← polynomialPositionPowerLinearMap_apply,
      map_zero]
  · simp

/-- **The converse** ([DSS92, II.1.12.1, Proposition 4, p. 220]): for `0 < n`, a nonzero
homogeneous polynomial `P` of degree `d` with `Γ P = μ P` is `X^s M` for some `s ≤ d` and some
nonzero homogeneous monogenic `M` of degree `d − s`, and `μ` is the eigenvalue of that piece. -/
theorem exists_eq_polynomialPositionPower_of_polynomialAngular_eq_smul
    {n d : ℕ} (hn : 0 < n) {P : CliffordPolynomial n}
    (hP : P ∈ homogeneousCliffordSubmodule n d) (hP0 : P ≠ 0) {μ : ℝ}
    (hΓ : polynomialAngular P = μ • P) :
    ∃ s ≤ d, ∃ M ∈ homogeneousMonogenicSubmodule n (d - s),
      M ≠ 0 ∧ P = polynomialPositionPower s M ∧ μ = angularEigenvalue n d s := by
  set Q : HomogeneousCliffordPolynomial n d := ⟨P, hP⟩
  set M := (fischerAssemblyEquiv (d := d) hn).symm Q
  have hMQ : fischerAssembly n d M = Q :=
    (fischerAssemblyEquiv (d := d) hn).apply_symm_apply Q
  have hP' : (fischerAssembly n d M).1 = P := by rw [hMQ]
  -- `Γ P = μ P` coefficientwise
  have hcoef : ∀ s : Fin (d + 1), angularEigenvalue n d s • M s = μ • M s := by
    have hinj := fischerAssembly_injective (n := n) (d := d) hn
    have : fischerAssembly n d (fun s => angularEigenvalue n d s • M s) =
        fischerAssembly n d (μ • M) := by
      refine Subtype.ext ?_
      rw [← polynomialAngular_fischerAssembly, hP', hΓ, map_smul, Submodule.coe_smul_of_tower, hP']
    exact fun s => congrFun (hinj this) s
  -- some coefficient is nonzero
  obtain ⟨s, hs⟩ : ∃ s, M s ≠ 0 := by
    by_contra h
    push Not at h
    have : M = 0 := funext h
    exact hP0 (by rw [← hP', this, map_zero, ZeroMemClass.coe_zero])
  have hsub : ∀ t : Fin (d + 1), (angularEigenvalue n d t - μ) • (M t).1 = 0 := by
    intro t
    have h : angularEigenvalue n d t • (M t).1 = μ • (M t).1 := congrArg Subtype.val (hcoef t)
    have hs : (angularEigenvalue n d t - μ) • (M t).1 =
        angularEigenvalue n d t • (M t).1 - μ • (M t).1 := by module
    rw [hs, h, sub_self]
  have hne : ∀ t : Fin (d + 1), M t ≠ 0 → (M t).1 ≠ 0 :=
    fun t ht h => ht (Subtype.ext h)
  have hμ : angularEigenvalue n d s = μ :=
    sub_eq_zero.mp ((smul_eq_zero.mp (hsub s)).resolve_right (hne s hs))
  -- every other coefficient vanishes
  have hzero : ∀ t, t ≠ s → M t = 0 := by
    intro t hts
    by_contra hMt
    refine (smul_eq_zero.mp (hsub t)).elim (fun hγ => hts (Fin.ext ?_)) (hne t hMt)
    exact angularEigenvalue_injOn hn (Nat.lt_succ_iff.mp t.2) (Nat.lt_succ_iff.mp s.2)
      (by linarith [sub_eq_zero.mp hγ])
  have hMs : M = Pi.single s (M s) := by
    funext t
    by_cases hts : t = s
    · subst hts; simp
    · rw [Pi.single_eq_of_ne hts, hzero t hts]
  refine ⟨s, Nat.lt_succ_iff.mp s.2, (M s).1, (M s).2, ?_, ?_, hμ.symm⟩
  · exact fun h => hs (Subtype.ext h)
  · rw [← hP', hMs, fischerAssembly_single, Pi.single_eq_same]

/-- **The index is determined**: for `0 < n`, if `X^s M = X^t N` with `M`, `N` nonzero
homogeneous monogenic of degrees `d − s` and `d − t`, `s, t ≤ d`, then `s = t`. -/
theorem eq_of_polynomialPositionPower_eq
    {n d : ℕ} (hn : 0 < n) {s t : ℕ} (hs : s ≤ d) (ht : t ≤ d)
    {M N : CliffordPolynomial n}
    (hM : M ∈ homogeneousMonogenicSubmodule n (d - s)) (hN : N ∈ homogeneousMonogenicSubmodule n (d - t))
    (hM0 : M ≠ 0) (h : polynomialPositionPower s M = polynomialPositionPower t N) : s = t := by
  by_contra hst
  let i : Fin (d + 1) := ⟨s, Nat.lt_succ_of_le hs⟩
  let j : Fin (d + 1) := ⟨t, Nat.lt_succ_of_le ht⟩
  have hij : i ≠ j := fun h' => hst (congrArg Fin.val h')
  have heq : fischerAssembly n d (Pi.single i ⟨M, hM⟩) =
      fischerAssembly n d (Pi.single j ⟨N, hN⟩) := by
    refine Subtype.ext ?_
    rw [fischerAssembly_single, fischerAssembly_single]
    exact h
  have := congrFun (fischerAssembly_injective hn heq) i
  rw [Pi.single_eq_same, Pi.single_eq_of_ne hij] at this
  exact hM0 (congrArg Subtype.val this)

/-- **[DSS92, II.1.12.1, Proposition 4, p. 220], in the source's form**: for `0 < n`, a nonzero
polynomial with `E P = λ P` and `Γ P = μ P` has `λ = l` a natural number, and is `X^s M` for some
`s ≤ l` and some nonzero homogeneous monogenic `M` of degree `l − s`, with `μ` the eigenvalue of
that piece.  (`s` is unique: `eq_of_polynomialPositionPower_eq`.) -/
theorem exists_eq_polynomialPositionPower_of_eigen
    {n : ℕ} (hn : 0 < n) {P : CliffordPolynomial n} (hP0 : P ≠ 0) {c μ : ℝ}
    (hE : polynomialEuler P = c • P) (hΓ : polynomialAngular P = μ • P) :
    ∃ l : ℕ, (l : ℝ) = c ∧ ∃ s ≤ l, ∃ M ∈ homogeneousMonogenicSubmodule n (l - s),
      M ≠ 0 ∧ P = polynomialPositionPower s M ∧ μ = angularEigenvalue n l s := by
  obtain ⟨l, hl, hP⟩ := exists_mem_homogeneous_of_polynomialEuler_eq_smul hP0 hE
  exact ⟨l, hl, exists_eq_polynomialPositionPower_of_polynomialAngular_eq_smul hn hP hP0 hΓ⟩

end CliffordAnalysis
