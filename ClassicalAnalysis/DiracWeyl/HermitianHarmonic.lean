/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.DiracWeyl.HermitianPolynomialFischer

/-!
# Harmonic polynomials through `h`-monogenic ones

[BBDeSESS07, Theorem 4.3]: a polynomial of degree `(a, b)` killed by `∂_z ∂_z† + ∂_z† ∂_z`
(`hLap`, a quarter of the Laplacian) is
`R_{a,b} + z R_{a−1,b} + z† R_{a,b−1} + z z† A_{a−1,b−1} + z† z B_{a−1,b−1}` with all five
`h`-monogenic.

The computation is one of the Hermitean Dirac–Weyl calculus (`HermitianIntertwining.lean`): for `A`,
`B` `h`-monogenic with `E_z`-eigenvalue `p` and `E_{z†}`-eigenvalue `q`,
`(∂_z∂_z† + ∂_z†∂_z)(z z† A + z† z B) = (n + q − β) A + (β + p) B` (`hLap_hz_hzDagger_add`), while
`P`, `z P`, `z† P` are harmonic for `P` `h`-monogenic (`hLap_hz_of_hMonogenic`, …).

On polynomials, `|z|²` is adjoint to `∂_z ∂_z† + ∂_z† ∂_z` for the Fischer form
(`hPolyFischerForm_hNormSq`), so a harmonic `|z|² G` vanishes (`hNormSq_eq_zero_of_hLap`). The
proof of the theorem (`exists_harmonic_decomposition`) is then not the paper's, which inverts
`β + a − 1` and `n − β + b − 1` through spin-Euler polynomials and so needs `a, b ≥ 2`: the
corollary of the Fischer decomposition [BDeSS08b, Corollary 2] and its little form [BDeSS08b,
Theorem 3] write `F = P + z P₁ + z† P₂ + z z† C + |z|² G` with `P`, `P₁`, `P₂`, `C` `h`-monogenic,
`z z† z = |z|² z`, and the choice `B = −(n + a + b − 2)⁻¹ (n + b − 1 − β) C`, `A = C + B` makes
`H = P + z P₁ + z† P₂ + z z† A + z† z B` harmonic with `F − H = |z|² (G − B)`, which is then `0`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Finset

namespace ClassicalAnalysis

namespace DiracWeylSystem

section Ring

variable {R : Type*} [Ring R] [Algebra ℂ R] {n : ℕ} (S : DiracWeylSystem R (n + n))

/-- **The Hermitean Laplacian `∂_z ∂_z† + ∂_z† ∂_z`**, a quarter of the Laplacian (`laplacian_eq`). -/
def hLap : R := S.hDirac * S.hDiracDagger + S.hDiracDagger * S.hDirac

end Ring

variable {M : Type*} [AddCommGroup M] [Module ℂ M] {n : ℕ}
  (S : DiracWeylSystem (Module.End ℂ M) (n + n))

section Apply

variable (v : M)

theorem hDirac_hz_apply : S.hDirac (S.hz v) = -S.hz (S.hDirac v) + S.spinEuler v + S.hEuler v := by
  simpa using LinearMap.congr_fun S.nf_hDirac_hz v

theorem hDiracDagger_hzDagger_apply :
    S.hDiracDagger (S.hzDagger v) =
      -S.hzDagger (S.hDiracDagger v) + (n : ℂ) • v - S.spinEuler v + S.hEulerDagger v := by
  simpa using LinearMap.congr_fun S.nf_hDiracDagger_hzDagger v

theorem hDirac_hzDagger_apply : S.hDirac (S.hzDagger v) = -S.hzDagger (S.hDirac v) := by
  simpa using LinearMap.congr_fun S.nf_hDirac_hzDagger v

theorem hDiracDagger_hz_apply : S.hDiracDagger (S.hz v) = -S.hz (S.hDiracDagger v) := by
  simpa using LinearMap.congr_fun S.nf_hDiracDagger_hz v

theorem hDirac_spinEuler_apply : S.hDirac (S.spinEuler v) = S.spinEuler (S.hDirac v) - S.hDirac v := by
  simpa using LinearMap.congr_fun S.nf_hDirac_spinEuler v

theorem hDiracDagger_spinEuler_apply :
    S.hDiracDagger (S.spinEuler v) = S.spinEuler (S.hDiracDagger v) + S.hDiracDagger v := by
  simpa using LinearMap.congr_fun S.nf_hDiracDagger_spinEuler v

theorem spinEuler_hz_apply : S.spinEuler (S.hz v) = S.hz (S.spinEuler v) - S.hz v := by
  simpa using LinearMap.congr_fun S.spinEuler_mul_hz v

theorem spinEuler_hzDagger_apply : S.spinEuler (S.hzDagger v) = S.hzDagger (S.spinEuler v) + S.hzDagger v := by
  simpa using LinearMap.congr_fun S.spinEuler_mul_hzDagger v

theorem hEuler_hz_apply : S.hEuler (S.hz v) = S.hz (S.hEuler v) + S.hz v := by
  simpa using LinearMap.congr_fun S.hEuler_mul_hz v

theorem hEuler_hzDagger_apply : S.hEuler (S.hzDagger v) = S.hzDagger (S.hEuler v) := by
  simpa using LinearMap.congr_fun S.hEuler_mul_hzDagger v

theorem hEulerDagger_hz_apply : S.hEulerDagger (S.hz v) = S.hz (S.hEulerDagger v) := by
  simpa using LinearMap.congr_fun S.hEulerDagger_mul_hz v

theorem hEulerDagger_hzDagger_apply :
    S.hEulerDagger (S.hzDagger v) = S.hzDagger (S.hEulerDagger v) + S.hzDagger v := by
  simpa using LinearMap.congr_fun S.hEulerDagger_mul_hzDagger v

private theorem hEuler_spinEuler_apply : S.hEuler (S.spinEuler v) = S.spinEuler (S.hEuler v) := by
  simpa using (LinearMap.congr_fun S.nf_spinEuler_hEuler v).symm

private theorem hEulerDagger_spinEuler_apply : S.hEulerDagger (S.spinEuler v) = S.spinEuler (S.hEulerDagger v) := by
  simpa using (LinearMap.congr_fun S.nf_spinEuler_hEulerDagger v).symm

theorem hLap_apply : S.hLap v = S.hDirac (S.hDiracDagger v) + S.hDiracDagger (S.hDirac v) := rfl

end Apply

/-- **`h`-monogenic functions are harmonic.** -/
theorem hLap_of_hMonogenic {P : M} (h₁ : S.hDirac P = 0) (h₂ : S.hDiracDagger P = 0) :
    S.hLap P = 0 := by
  rw [hLap_apply, h₁, h₂, map_zero, map_zero, add_zero]

/-- **`z P` is harmonic** for `P` `h`-monogenic of `E_z`-eigenvalue `p`. -/
theorem hLap_hz_of_hMonogenic {P : M} {p : ℂ} (h₁ : S.hDirac P = 0) (h₂ : S.hDiracDagger P = 0)
    (h₃ : S.hEuler P = p • P) : S.hLap (S.hz P) = 0 := by
  rw [hLap_apply, hDiracDagger_hz_apply, hDirac_hz_apply, h₁, h₂, h₃]
  simp [hDiracDagger_spinEuler_apply, h₂]

/-- **`z† P` is harmonic** for `P` `h`-monogenic of `E_{z†}`-eigenvalue `q`. -/
theorem hLap_hzDagger_of_hMonogenic {P : M} {q : ℂ} (h₁ : S.hDirac P = 0)
    (h₂ : S.hDiracDagger P = 0) (h₄ : S.hEulerDagger P = q • P) : S.hLap (S.hzDagger P) = 0 := by
  rw [hLap_apply, hDirac_hzDagger_apply, hDiracDagger_hzDagger_apply, h₁, h₂, h₄]
  simp [hDirac_spinEuler_apply, h₁]

/-- **`(∂_z∂_z† + ∂_z†∂_z)(z z† A + z† z B) = (n + q − β) A + (β + p) B`** for `A`, `B`
`h`-monogenic with `E_z`-eigenvalue `p` and `E_{z†}`-eigenvalue `q` [BBDeSESS07, (4.3)–(4.4)]. -/
theorem hLap_hz_hzDagger_add {A B : M} {p q : ℂ} (hA₁ : S.hDirac A = 0)
    (hA₂ : S.hDiracDagger A = 0) (hA₃ : S.hEuler A = p • A) (hA₄ : S.hEulerDagger A = q • A)
    (hB₁ : S.hDirac B = 0) (hB₂ : S.hDiracDagger B = 0) (hB₃ : S.hEuler B = p • B)
    (hB₄ : S.hEulerDagger B = q • B) :
    S.hLap (S.hz (S.hzDagger A) + S.hzDagger (S.hz B)) =
      ((n : ℂ) + q) • A - S.spinEuler A + (S.spinEuler B + p • B) := by
  simp only [hLap_apply, map_add, hDiracDagger_hz_apply, hDiracDagger_hzDagger_apply,
    hDirac_hz_apply, hDirac_hzDagger_apply, hA₁, hA₂, hA₃, hA₄, hB₁, hB₂, hB₃, hB₄, map_neg,
    map_sub, map_smul, map_zero, neg_zero, zero_add, hDirac_spinEuler_apply,
    hDiracDagger_spinEuler_apply, hEuler_spinEuler_apply, hEulerDagger_spinEuler_apply,
    hEuler_hzDagger_apply, hEulerDagger_hz_apply, spinEuler_hz_apply, spinEuler_hzDagger_apply,
    sub_zero]
  module

end DiracWeylSystem

/-- **Eigenvectors of distinct eigenvalues with zero sum vanish.** -/
theorem eq_zero_of_sum_eigen {V : Type*} [AddCommGroup V] [Module ℂ V] (T : Module.End ℂ V)
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (μ : ι → ℂ) (hμ : Set.InjOn μ s) (v : ι → V)
    (hv : ∀ i ∈ s, T (v i) = μ i • v i) (h : ∑ i ∈ s, v i = 0) : ∀ i ∈ s, v i = 0 := by
  induction s using Finset.induction_on generalizing v with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha] at h
    have hμ' : Set.InjOn μ s := hμ.mono (by simp)
    have hrest : ∀ i ∈ s, v i = 0 := by
      have key := ih hμ' (fun i => (μ i - μ a) • v i)
        (fun i hi => by rw [map_smul, hv i (Finset.mem_insert_of_mem hi), smul_comm])
        (by
          have h2 := congrArg (T - μ a • (1 : Module.End ℂ V)) h
          simp only [map_add, map_sum, LinearMap.sub_apply, LinearMap.smul_apply,
            one_apply_eq_self, hv a (Finset.mem_insert_self a s), sub_self, map_zero,
            zero_add] at h2
          rw [← h2]
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [hv i (Finset.mem_insert_of_mem hi), sub_smul])
      intro i hi
      have hne : μ i - μ a ≠ 0 := sub_ne_zero.mpr fun he =>
        ha (hμ (Finset.mem_insert_of_mem hi) (Finset.mem_insert_self a s) he ▸ hi)
      exact (smul_eq_zero.mp (key i hi)).resolve_left hne
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · rwa [Finset.sum_eq_zero hrest, add_zero] at h
    · exact hrest i hi

/-- **Eigenvectors of distinct eigenvalues whose sum lies in an invariant subspace lie in it.** -/
theorem mem_of_sum_eigen {V : Type*} [AddCommGroup V] [Module ℂ V] (K : Submodule ℂ V)
    (T : Module.End ℂ V) (hT : ∀ x ∈ K, T x ∈ K) {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (μ : ι → ℂ) (hμ : Set.InjOn μ s) (v : ι → V) (hv : ∀ i ∈ s, T (v i) = μ i • v i)
    (h : ∑ i ∈ s, v i ∈ K) : ∀ i ∈ s, v i ∈ K := by
  have := eq_zero_of_sum_eigen (K.mapQ K T fun x hx => hT x hx) s μ hμ (fun i => K.mkQ (v i))
    (fun i hi => by simp only [Submodule.mkQ_apply, Submodule.mapQ_apply, hv i hi,
      Submodule.Quotient.mk_smul])
    (by rw [← map_sum]; exact (Submodule.Quotient.mk_eq_zero K).2 h)
  exact fun i hi => (Submodule.Quotient.mk_eq_zero K).1 (this i hi)

/-! ## Polynomials -/

section Fischer

variable {n : ℕ} {A : Type*} [Ring A] [Algebra ℂ A] {ι : Type*} [Fintype ι]
  (b : Module.Basis ι ℂ A) (𝔊 : CliffordGens A (n + n))
  (hG : ∀ a x y, basisInner b (𝔊.G a * x) y = -basisInner b x (𝔊.G a * y))

include hG

/-- **`|z|²` is adjoint to `∂_z ∂_z† + ∂_z† ∂_z`** for the Fischer form. -/
private theorem hPolyFischerForm_hNormSq (v w : HPoly A n) :
    hPolyFischerForm b ((hPolyDW 𝔊).hNormSq v) w = hPolyFischerForm b v ((hPolyDW 𝔊).hLap w) := by
  rw [← (hPolyDW 𝔊).hz_mul_hzDagger_add, LinearMap.add_apply, map_add, LinearMap.add_apply,
    mul_apply_eq_comp, mul_apply_eq_comp, hPolyFischerForm_hz b 𝔊 hG,
    hPolyFischerForm_hzDagger b 𝔊 hG, hPolyFischerForm_hzDagger b 𝔊 hG,
    hPolyFischerForm_hz b 𝔊 hG, DiracWeylSystem.hLap_apply, map_add, add_comm]

/-- **A harmonic `|z|² G` vanishes.** -/
theorem hNormSq_eq_zero_of_hLap {v : HPoly A n} (h : (hPolyDW 𝔊).hLap ((hPolyDW 𝔊).hNormSq v) = 0) :
    (hPolyDW 𝔊).hNormSq v = 0 :=
  hPolyFischerForm_self_eq_zero b (by rw [hPolyFischerForm_hNormSq b 𝔊 hG, h, map_zero])

omit hG in
theorem spinEuler_mem_hMonPoly {k l : ℤ} {v : HPoly A n} (hv : v ∈ hMonPoly 𝔊 k l) :
    (hPolyDW 𝔊).spinEuler v ∈ hMonPoly 𝔊 k l := by
  obtain ⟨⟨h₀, h₁⟩, h₂⟩ := hv
  refine ⟨⟨spinEuler_mem_hPolyHom 𝔊 h₀, ?_⟩, ?_⟩
  · change (hPolyDW 𝔊).hDirac _ = 0
    rw [DiracWeylSystem.hDirac_spinEuler_apply, show (hPolyDW 𝔊).hDirac v = 0 from h₁, map_zero,
      sub_zero]
  · change (hPolyDW 𝔊).hDiracDagger _ = 0
    rw [DiracWeylSystem.hDiracDagger_spinEuler_apply,
      show (hPolyDW 𝔊).hDiracDagger v = 0 from h₂, map_zero, add_zero]

omit hG in
private theorem hMonPoly_spec {k l : ℤ} {v : HPoly A n} (hv : v ∈ hMonPoly 𝔊 k l) :
    (hPolyDW 𝔊).hDirac v = 0 ∧ (hPolyDW 𝔊).hDiracDagger v = 0 ∧ (hPolyDW 𝔊).hEuler v = (k : ℂ) • v ∧
      (hPolyDW 𝔊).hEulerDagger v = (l : ℂ) • v :=
  ⟨hv.1.2, hv.2, hEuler_hPolyDW_of_mem 𝔊 hv.1.1, hEulerDagger_hPolyDW_of_mem 𝔊 hv.1.1⟩

/-- **[BBDeSESS07, Theorem 4.3]: the harmonic polynomials of degree `(a, b)`** are
`R_{a,b} + z R_{a−1,b} + z† R_{a,b−1} + z z† A_{a−1,b−1} + z† z B_{a−1,b−1}`, all five
`h`-monogenic of the indicated degrees. -/
theorem exists_harmonic_decomposition [FiniteDimensional ℂ A] (hn : 0 < n) {a c : ℕ}
    {F : HPoly A n} (hF : F ∈ hPolyHom A n a c) (hΔ : (hPolyDW 𝔊).hLap F = 0) :
    ∃ R₀ ∈ hMonPoly 𝔊 a c, ∃ R₁ ∈ hMonPoly 𝔊 ((a : ℤ) - 1) c, ∃ R₂ ∈ hMonPoly 𝔊 a ((c : ℤ) - 1),
      ∃ P ∈ hMonPoly 𝔊 ((a : ℤ) - 1) ((c : ℤ) - 1), ∃ Q ∈ hMonPoly 𝔊 ((a : ℤ) - 1) ((c : ℤ) - 1),
        F = R₀ + (hPolyDW 𝔊).hz R₁ + (hPolyDW 𝔊).hzDagger R₂ +
          ((hPolyDW 𝔊).hz * (hPolyDW 𝔊).hzDagger) P + ((hPolyDW 𝔊).hzDagger * (hPolyDW 𝔊).hz) Q := by
  obtain ⟨P₀, hP₀, P₁, hP₁, P₂, hP₂, R₁, hR₁, R₂, hR₂, hFeq⟩ :=
    hPolyFischer_corollary_exists b hG hF
  -- the degenerate degrees
  by_cases hac : a = 0 ∨ c = 0
  · have hbot : hPolyHom A n ((a : ℤ) - 1) ((c : ℤ) - 1) = ⊥ := by
      rcases hac with rfl | rfl
      · exact hPolyHom_eq_bot_of_neg_left (by omega)
      · exact hPolyHom_eq_bot_of_neg_right (by omega)
    rw [hbot, Submodule.mem_bot] at hR₁ hR₂
    refine ⟨P₀, hP₀, P₁, hP₁, P₂, hP₂, 0, Submodule.zero_mem _, 0, Submodule.zero_mem _, ?_⟩
    rw [hFeq, hR₁, hR₂]
  rw [not_or] at hac
  -- `R₁ − R₂ = C + z S₁ + z† S₂`
  have hR : R₁ - R₂ ∈ hPolyHom A n ((a : ℤ) - 1) ((c : ℤ) - 1) := Submodule.sub_mem _ hR₁ hR₂
  rw [← (hPolyFischer_little b 𝔊 hG _ _).1] at hR
  obtain ⟨C, hC, y, hy, hCy⟩ := Submodule.mem_sup.1 hR
  obtain ⟨_, ⟨S₁, -, rfl⟩, _, ⟨S₂, -, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hy
  -- the choice of `A` and `B`
  set S := hPolyDW 𝔊 with hS
  have hm : ((n : ℂ) + (((a : ℤ) - 1 : ℤ) : ℂ) + (((c : ℤ) - 1 : ℤ) : ℂ)) ≠ 0 := by
    have h : (((n : ℤ) + ((a : ℤ) - 1) + ((c : ℤ) - 1) : ℤ) : ℂ) ≠ 0 :=
      Int.cast_ne_zero.mpr (by omega)
    simpa using h
  obtain ⟨B, hBdef⟩ : ∃ B, B = -((n : ℂ) + (((a : ℤ) - 1 : ℤ) : ℂ) + (((c : ℤ) - 1 : ℤ) : ℂ))⁻¹ •
      (((n : ℂ) + (((c : ℤ) - 1 : ℤ) : ℂ)) • C - S.spinEuler C) := ⟨_, rfl⟩
  have hB : B ∈ hMonPoly 𝔊 ((a : ℤ) - 1) ((c : ℤ) - 1) := hBdef ▸
    Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.smul_mem _ _ hC)
      (spinEuler_mem_hMonPoly 𝔊 hC))
  have hmB : ((n : ℂ) + (((a : ℤ) - 1 : ℤ) : ℂ) + (((c : ℤ) - 1 : ℤ) : ℂ)) • B =
      -(((n : ℂ) + (((c : ℤ) - 1 : ℤ) : ℂ)) • C - S.spinEuler C) := by
    rw [hBdef, smul_smul, mul_neg, mul_inv_cancel₀ hm, neg_smul, one_smul]
  obtain ⟨A', hA'def⟩ : ∃ A', A' = C + B := ⟨_, rfl⟩
  have hA : A' ∈ hMonPoly 𝔊 ((a : ℤ) - 1) ((c : ℤ) - 1) := hA'def ▸ Submodule.add_mem _ hC hB
  refine ⟨P₀, hP₀, P₁, hP₁, P₂, hP₂, A', hA, B, hB, ?_⟩
  -- `F − H = |z|² (R₂ + z S₁ − B)`
  set H := P₀ + S.hz P₁ + S.hzDagger P₂ + (S.hz * S.hzDagger) A' + (S.hzDagger * S.hz) B
  have hzz : ∀ v, S.hz (S.hzDagger v) + S.hzDagger (S.hz v) = S.hNormSq v := fun v => by
    simpa using LinearMap.congr_fun S.hz_mul_hzDagger_add v
  have hzzz : ∀ v, S.hz (S.hzDagger (S.hz v)) = S.hNormSq (S.hz v) := fun v => by
    simpa using LinearMap.congr_fun S.hz_mul_hzDagger_mul_hz v
  have hz2 : ∀ v, S.hzDagger (S.hzDagger v) = 0 := fun v => by
    simpa using LinearMap.congr_fun S.hzDagger_mul_hzDagger v
  have hR₁' : R₁ = R₂ + C + S.hz S₁ + S.hzDagger S₂ := by
    rw [eq_sub_iff_add_eq] at hCy; rw [← hCy]; abel
  have hdiff : F - H = S.hNormSq (R₂ + S.hz S₁ - B) := by
    rw [hFeq, hR₁', show S.hNormSq (R₂ + S.hz S₁ - B) =
      S.hNormSq R₂ + S.hNormSq (S.hz S₁) - S.hNormSq B by simp only [map_add, map_sub],
      ← hzz R₂, ← hzz B, ← hzzz S₁]
    simp only [H, hA'def, mul_apply_eq_comp, map_add, hz2, map_zero, add_zero]
    abel
  -- `H` is harmonic
  obtain ⟨hP₀a, hP₀b, -, -⟩ := hMonPoly_spec 𝔊 hP₀
  obtain ⟨hP₁a, hP₁b, hP₁c, -⟩ := hMonPoly_spec 𝔊 hP₁
  obtain ⟨hP₂a, hP₂b, -, hP₂d⟩ := hMonPoly_spec 𝔊 hP₂
  obtain ⟨hAa, hAb, hAc, hAd⟩ := hMonPoly_spec 𝔊 hA
  obtain ⟨hBa, hBb, hBc, hBd⟩ := hMonPoly_spec 𝔊 hB
  have hH : S.hLap H = 0 := by
    have h4 := S.hLap_hz_hzDagger_add hAa hAb hAc hAd hBa hBb hBc hBd
    rw [show H = P₀ + S.hz P₁ + S.hzDagger P₂ + (S.hz (S.hzDagger A') + S.hzDagger (S.hz B)) by
      simp only [H, mul_apply_eq_comp]; abel, map_add, map_add, map_add, h4,
      S.hLap_of_hMonogenic hP₀a hP₀b, S.hLap_hz_of_hMonogenic hP₁a hP₁b hP₁c,
      S.hLap_hzDagger_of_hMonogenic hP₂a hP₂b hP₂d]
    simp only [hA'def, map_add, zero_add]
    push_cast at hmB ⊢
    linear_combination (norm := module) hmB
  have hzero : S.hNormSq (R₂ + S.hz S₁ - B) = 0 := by
    refine hNormSq_eq_zero_of_hLap b 𝔊 hG ?_
    rw [← hdiff, map_sub, hΔ, hH, sub_zero]
  rw [← sub_eq_zero, hdiff, hzero]

/-- **[BBDeSESS07, Corollary 4.4]: a `∂_X`-monogenic polynomial of degree `k` has an `h`-monogenic
part**: written `F = ∑ₐ F_{a,k−a}` by bidegree, `F = H + G` with `H = ∑ₐ R_{a,k−a}` `h`-monogenic,
the `R_{a,k−a}` of Theorem 4.3 for the (harmonic) `F_{a,k−a}`, and
`G = ∑ₐ (z R_{a−1,k−a} + z† R_{a,k−a−1} + z z† A + z† z B)` again `∂_X`-monogenic. -/
theorem exists_hMonogenic_part [FiniteDimensional ℂ A] (hn : 0 < n) {k : ℕ} (F : ℕ → HPoly A n)
    (hF : ∀ a ≤ k, F a ∈ hPolyHom A n a ((k - a : ℕ) : ℤ))
    (hD : (hPolyDW 𝔊).dirac (∑ a ∈ Finset.range (k + 1), F a) = 0) :
    ∃ R₀ R₁ R₂ P Q : ℕ → HPoly A n, (∀ a ≤ k, R₀ a ∈ hMonPoly 𝔊 a ((k - a : ℕ) : ℤ) ∧
        R₁ a ∈ hMonPoly 𝔊 ((a : ℤ) - 1) ((k - a : ℕ) : ℤ) ∧
        R₂ a ∈ hMonPoly 𝔊 a (((k - a : ℕ) : ℤ) - 1) ∧
        P a ∈ hMonPoly 𝔊 ((a : ℤ) - 1) (((k - a : ℕ) : ℤ) - 1) ∧
        Q a ∈ hMonPoly 𝔊 ((a : ℤ) - 1) (((k - a : ℕ) : ℤ) - 1)) ∧
      ∑ a ∈ Finset.range (k + 1), F a = ∑ a ∈ Finset.range (k + 1), R₀ a +
        ∑ a ∈ Finset.range (k + 1), ((hPolyDW 𝔊).hz (R₁ a) + (hPolyDW 𝔊).hzDagger (R₂ a) +
          ((hPolyDW 𝔊).hz * (hPolyDW 𝔊).hzDagger) (P a) + ((hPolyDW 𝔊).hzDagger * (hPolyDW 𝔊).hz) (Q a)) ∧
      (hPolyDW 𝔊).hDirac (∑ a ∈ Finset.range (k + 1), R₀ a) = 0 ∧
      (hPolyDW 𝔊).hDiracDagger (∑ a ∈ Finset.range (k + 1), R₀ a) = 0 ∧
      (hPolyDW 𝔊).dirac (∑ a ∈ Finset.range (k + 1), ((hPolyDW 𝔊).hz (R₁ a) + (hPolyDW 𝔊).hzDagger (R₂ a) +
          ((hPolyDW 𝔊).hz * (hPolyDW 𝔊).hzDagger) (P a) + ((hPolyDW 𝔊).hzDagger * (hPolyDW 𝔊).hz) (Q a))) = 0 := by
  set S := hPolyDW 𝔊 with hS
  -- `F` is harmonic, and so is each `F_{a,k−a}`
  have hΔ : S.hLap (∑ a ∈ Finset.range (k + 1), F a) = 0 := by
    have h1 := LinearMap.congr_fun S.dirac_mul_dirac (∑ a ∈ Finset.range (k + 1), F a)
    rw [mul_apply_eq_comp, hD, map_zero, LinearMap.neg_apply, eq_comm, neg_eq_zero,
      S.laplacian_eq, LinearMap.smul_apply] at h1
    exact (smul_eq_zero.mp h1).resolve_left (by norm_num)
  have hΔa : ∀ a ∈ Finset.range (k + 1), S.hLap (F a) = 0 := by
    refine eq_zero_of_sum_eigen S.hEuler _ (fun a : ℕ => (((a : ℤ) - 1 : ℤ) : ℂ)) ?_
      (fun a => S.hLap (F a)) (fun a ha => ?_) (by rw [← map_sum]; exact hΔ)
    · intro a _ b _ h
      have : (((a : ℤ) - 1 : ℤ) : ℂ) = (((b : ℤ) - 1 : ℤ) : ℂ) := h
      have := Int.cast_injective (α := ℂ) this
      omega
    · have hmem := hF a (by simpa [Nat.lt_succ_iff] using ha)
      rw [DiracWeylSystem.hLap_apply]
      have h₁ := hDirac_mem_hPolyHom 𝔊 (hDiracDagger_mem_hPolyHom 𝔊 hmem)
      have h₂ := hDiracDagger_mem_hPolyHom 𝔊 (hDirac_mem_hPolyHom 𝔊 hmem)
      rw [hEuler_hPolyDW_of_mem 𝔊 (Submodule.add_mem _ h₁ (by simpa [sub_right_comm] using h₂))]
  -- Theorem 4.3 for each part
  have hdec : ∀ a, ∃ R₀ R₁ R₂ P Q : HPoly A n, a ≤ k → (R₀ ∈ hMonPoly 𝔊 a ((k - a : ℕ) : ℤ) ∧
        R₁ ∈ hMonPoly 𝔊 ((a : ℤ) - 1) ((k - a : ℕ) : ℤ) ∧
        R₂ ∈ hMonPoly 𝔊 a (((k - a : ℕ) : ℤ) - 1) ∧
        P ∈ hMonPoly 𝔊 ((a : ℤ) - 1) (((k - a : ℕ) : ℤ) - 1) ∧
        Q ∈ hMonPoly 𝔊 ((a : ℤ) - 1) (((k - a : ℕ) : ℤ) - 1)) ∧
      F a = R₀ + S.hz R₁ + S.hzDagger R₂ + (S.hz * S.hzDagger) P + (S.hzDagger * S.hz) Q := by
    intro a
    by_cases ha : a ≤ k
    · obtain ⟨R₀, h₀, R₁, h₁, R₂, h₂, P, hP, Q, hQ, he⟩ :=
        exists_harmonic_decomposition b 𝔊 hG hn (hF a ha)
          (hΔa a (Finset.mem_range.mpr (Nat.lt_succ_of_le ha)))
      exact ⟨R₀, R₁, R₂, P, Q, fun _ => ⟨⟨h₀, h₁, h₂, hP, hQ⟩, he⟩⟩
    · exact ⟨0, 0, 0, 0, 0, fun h => absurd h ha⟩
  choose R₀ R₁ R₂ P Q hR using hdec
  have hsum : ∑ a ∈ Finset.range (k + 1), F a = ∑ a ∈ Finset.range (k + 1), R₀ a +
      ∑ a ∈ Finset.range (k + 1), (S.hz (R₁ a) + S.hzDagger (R₂ a) +
        (S.hz * S.hzDagger) (P a) + (S.hzDagger * S.hz) (Q a)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [(hR a (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha))).2]
    abel
  have hH₁ : S.hDirac (∑ a ∈ Finset.range (k + 1), R₀ a) = 0 := by
    rw [map_sum]
    exact Finset.sum_eq_zero fun a ha =>
      (hMonPoly_spec 𝔊 (hR a (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha))).1.1).1
  have hH₂ : S.hDiracDagger (∑ a ∈ Finset.range (k + 1), R₀ a) = 0 := by
    rw [map_sum]
    exact Finset.sum_eq_zero fun a ha =>
      (hMonPoly_spec 𝔊 (hR a (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha))).1.1).2.1
  refine ⟨R₀, R₁, R₂, P, Q, fun a ha => (hR a ha).1, hsum, hH₁, hH₂, ?_⟩
  have hdH : S.dirac (∑ a ∈ Finset.range (k + 1), R₀ a) = 0 := by
    rw [S.dirac_eq, LinearMap.smul_apply, LinearMap.sub_apply, hH₁, hH₂, sub_zero, smul_zero]
  rw [hsum, map_add, hdH, zero_add] at hD
  exact hD

end Fischer

end ClassicalAnalysis
