/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.DiracWeyl.HermitianKernelFischer

/-!
# The Hermitean Cauchy–Kovalevskaya extension of polynomials

[BDeSLS11]: a polynomial `M` on `ℂⁿ` of bidegree `(a, b)` is written, with the variables
`(z_n, z_nᶜ)` singled out, as `M = ∑_{i,j} z_n^i (z_nᶜ)^j/(i! j!) p_{a−i,b−j}`, the coefficients
`c_{i,j} = p_{a−i,b−j} = ∂^i_{z_n} ∂^j_{z_nᶜ} M|_{ℂ^{n−1}}` polynomials on `ℂ^{n−1}`. Here `M` is
its array of coefficients `c : ℕ → ℕ → W` in a space `W` (the polynomials on `ℂ^{n−1}`), graded
by `V k l` (bidegree `(k, l)`, `{0}` for `k < 0` or `l < 0`), carrying `∂̃_z`, `∂̃_z†` (`Dt`, `Dtd`)
and the left multiplications by `𝔣_n`, `𝔣_n†` (`F`, `Fd`) with the relations the paper uses
(`HCKSystem`): `∂̃² = ∂̃†² = 0`, `𝔣_n² = 𝔣_n†² = 0`, `𝔣_n𝔣_n† + 𝔣_n†𝔣_n = 1`, and `𝔣_n`, `𝔣_n†`
anticommute with `∂̃_z`, `∂̃_z†`. Then `∂_z = ∂̃_z + 𝔣_n†∂_{z_n}` and `∂_z† = ∂̃_z† + 𝔣_n∂_{z_nᶜ}`
act on the arrays as `(∂_z M)_{i,j} = 𝔣_n† c_{i+1,j} + ∂̃_z c_{i,j}` (`arrDz`, `arrDzD`).

* `HCKSystem.diag`: **(7)**, `p_{a−i−1,b−j−1} = −¼Δ̃ p_{a−i,b−j}` with `Δ̃ = 4(∂̃∂̃† + ∂̃†∂̃)`;
* `HCKSystem.split`: **the compatibility conditions and calculation rules (i)–(iv), (8), (9)**,
  for `p = p⁰ + 𝔣_n† p¹`, `p⁰ = 𝔣_n𝔣_n† p`, `p¹ = 𝔣_n p`;
* `HCKSystem.existsUnique_ck`: **Theorem 3**, the Hermitean CK extension, through the array
  `ckArr` built from the data by the calculation rules;
* `HCKSystem.existsUnique_ck_zero`, `HCKSystem.existsUnique_ck_one`: **Corollaries 1 and 2**, with
  the explicit forms `ckArr_slot0_eq`, `ckArr_slot1_eq` and the sum `ckArr_eq_sum`;
* `HCKSystem.remark_1`, `HCKSystem.remark_2`: values without (only with) an `𝔣_n†`-part;
* `hckSystem_hPoly`: **the polynomial model**: `W = ℂ[z₁, …, z_{n−1}, zᶜ] ⊗ A`, `A ⊇ ℂ_{2n}`
  through `𝔊`, graded by the bidegree, with `∂̃_z`, `∂̃_z†` the Hermitean Dirac operators of the
  first `n − 1` Witt pairs (`hckRestrictGens`) and `F`, `Fd` the multiplications by `𝔣_n`, `𝔣_n†`.

The section *Dimensions* has the counting identities of §5 (`hckX`, `hckY`, `hckDimForm`), with
`finrank_hMonSpinS_eq_hckDimForm` identifying (12) with `dim M^{(n−r)}_{a,b}(S)`; the section
*Fischer* has the proofs of Propositions 2 and 3 (`hDirac_smul_hz_of_kerDz`, …).

Clifford-free. See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

namespace ClassicalAnalysis

section CK

variable {W : Type*} [AddCommGroup W] [Module ℂ W]

/-- The data of the Hermitean CK extension: a grading `V k l` of `W` and the operators
`∂̃_z`, `∂̃_z†`, `𝔣_n`, `𝔣_n†` with the relations used by [BDeSLS11, §3]. -/
structure HCKSystem (V : ℤ → ℤ → Submodule ℂ W) (Dt Dtd F Fd : W →ₗ[ℂ] W) : Prop where
  Dt_Dt : ∀ x, Dt (Dt x) = 0
  Dtd_Dtd : ∀ x, Dtd (Dtd x) = 0
  F_F : ∀ x, F (F x) = 0
  Fd_Fd : ∀ x, Fd (Fd x) = 0
  F_Fd : ∀ x, F (Fd x) + Fd (F x) = x
  F_Dt : ∀ x, F (Dt x) = -Dt (F x)
  Fd_Dt : ∀ x, Fd (Dt x) = -Dt (Fd x)
  F_Dtd : ∀ x, F (Dtd x) = -Dtd (F x)
  Fd_Dtd : ∀ x, Fd (Dtd x) = -Dtd (Fd x)
  Dt_mem : ∀ {k l : ℤ} {x : W}, x ∈ V k l → Dt x ∈ V (k - 1) l
  Dtd_mem : ∀ {k l : ℤ} {x : W}, x ∈ V k l → Dtd x ∈ V k (l - 1)
  F_mem : ∀ {k l : ℤ} {x : W}, x ∈ V k l → F x ∈ V k l
  Fd_mem : ∀ {k l : ℤ} {x : W}, x ∈ V k l → Fd x ∈ V k l
  eq_bot : ∀ k l : ℤ, k < 0 ∨ l < 0 → V k l = ⊥

/-- `∂_z = ∂̃_z + 𝔣_n†∂_{z_n}` on the coefficient arrays. -/
def arrDz (Dt Fd : W →ₗ[ℂ] W) (c : ℕ → ℕ → W) : ℕ → ℕ → W :=
  fun i j => Fd (c (i + 1) j) + Dt (c i j)

/-- `∂_z† = ∂̃_z† + 𝔣_n∂_{z_nᶜ}` on the coefficient arrays. -/
def arrDzD (Dtd F : W →ₗ[ℂ] W) (c : ℕ → ℕ → W) : ℕ → ℕ → W :=
  fun i j => F (c i (j + 1)) + Dtd (c i j)

/-- `M` is Hermitean monogenic: `∂_z M = 0 = ∂_z† M`. -/
def IsHMonArr (Dt Dtd F Fd : W →ₗ[ℂ] W) (c : ℕ → ℕ → W) : Prop :=
  arrDz Dt Fd c = 0 ∧ arrDzD Dtd F c = 0

/-- `M` is homogeneous of bidegree `(a, b)`: `c_{i,j} = p_{a−i,b−j}` of bidegree
`(a − i, b − j)`. -/
def IsHomArr (V : ℤ → ℤ → Submodule ℂ W) (a b : ℕ) (c : ℕ → ℕ → W) : Prop :=
  ∀ i j : ℕ, c i j ∈ V ((a : ℤ) - i) ((b : ℤ) - j)

/-- `−¼Δ̃ = −(∂̃∂̃† + ∂̃†∂̃)`. -/
def hckLap (Dt Dtd : W →ₗ[ℂ] W) : W →ₗ[ℂ] W := -(Dt ∘ₗ Dtd + Dtd ∘ₗ Dt)

private theorem hckLap_apply (Dt Dtd : W →ₗ[ℂ] W) (x : W) :
    hckLap Dt Dtd x = -(Dt (Dtd x) + Dtd (Dt x)) := rfl

theorem hckLap_eq (Dt Dtd : W →ₗ[ℂ] W) :
    -(1 / 4 : ℂ) • ((4 : ℂ) • (Dt * Dtd + Dtd * Dt)) = hckLap Dt Dtd := by
  rw [smul_smul, show -(1 / 4 : ℂ) * 4 = -1 by norm_num, neg_one_smul]
  rfl

/-- The array of the CK extension, row by row: `(p⁰, p¹)` at `(i, j)`. -/
def ckCol (Dtd : W →ₗ[ℂ] W) (s : W × W) (top : ℕ → W) : ℕ → W × W
  | 0 => s
  | j + 1 => (top (j + 1), -Dtd (ckCol Dtd s top j).1)

/-- `(p⁰_{a−i,b−j}, p¹_{a−i,b−j})` computed from the data by the calculation rules (8), (9). -/
def ckRow (Dt Dtd : W →ₗ[ℂ] W) (g0 g1 : ℕ → W) : ℕ → ℕ → W × W
  | 0 => ckCol Dtd (g0 0, g1 0) g0
  | i + 1 => ckCol Dtd (Dt (ckRow Dt Dtd g0 g1 i 0).2, g1 (i + 1))
      (fun j => Dt (ckRow Dt Dtd g0 g1 i j).2)

/-- The CK extension `p⁰ + 𝔣_n† p¹`. -/
def ckArr (Dt Dtd Fd : W →ₗ[ℂ] W) (g0 g1 : ℕ → W) : ℕ → ℕ → W :=
  fun i j => (ckRow Dt Dtd g0 g1 i j).1 + Fd (ckRow Dt Dtd g0 g1 i j).2

section Row

variable (Dt Dtd : W →ₗ[ℂ] W) (g0 g1 : ℕ → W)

private theorem ckRow_zero_fst (j : ℕ) : (ckRow Dt Dtd g0 g1 0 j).1 = g0 j := by
  cases j <;> rfl

private theorem ckRow_snd_zero (i : ℕ) : (ckRow Dt Dtd g0 g1 i 0).2 = g1 i := by
  cases i <;> rfl

private theorem ckRow_succ_fst (i j : ℕ) :
    (ckRow Dt Dtd g0 g1 (i + 1) j).1 = Dt (ckRow Dt Dtd g0 g1 i j).2 := by
  cases j <;> rfl

private theorem ckRow_snd_succ (i j : ℕ) :
    (ckRow Dt Dtd g0 g1 i (j + 1)).2 = -Dtd (ckRow Dt Dtd g0 g1 i j).1 := by
  cases i <;> rfl

private theorem ckRow_add (g0' g1' : ℕ → W) (i j : ℕ) :
    ckRow Dt Dtd (g0 + g0') (g1 + g1') i j = ckRow Dt Dtd g0 g1 i j + ckRow Dt Dtd g0' g1' i j := by
  induction i generalizing j with
  | zero =>
    induction j with
    | zero => rfl
    | succ j ih =>
      refine Prod.ext ?_ ?_
      · simp [ckRow_zero_fst]
      · simp only [ckRow_snd_succ, Prod.fst_add, Prod.snd_add, ih, map_add, neg_add]
  | succ i ih =>
    induction j with
    | zero =>
      refine Prod.ext ?_ ?_
      · simp only [ckRow_succ_fst, ih, Prod.fst_add, Prod.snd_add, map_add]
      · simp [ckRow_snd_zero]
    | succ j ihj =>
      refine Prod.ext ?_ ?_
      · simp only [ckRow_succ_fst, ih, Prod.fst_add, Prod.snd_add, map_add]
      · simp only [ckRow_snd_succ, Prod.fst_add, Prod.snd_add, ihj, map_add, neg_add]

private theorem ckRow_zero (i j : ℕ) : ckRow Dt Dtd (0 : ℕ → W) 0 i j = 0 := by
  have := ckRow_add Dt Dtd 0 0 0 0 i j
  simp only [add_zero] at this
  simpa using this

end Row

private theorem ckArr_add (Dt Dtd Fd : W →ₗ[ℂ] W) (g0 g1 g0' g1' : ℕ → W) :
    ckArr Dt Dtd Fd (g0 + g0') (g1 + g1') = ckArr Dt Dtd Fd g0 g1 + ckArr Dt Dtd Fd g0' g1' := by
  funext i j
  simp only [ckArr, ckRow_add, Prod.fst_add, Prod.snd_add, map_add, Pi.add_apply]
  abel

private theorem ckArr_zero (Dt Dtd Fd : W →ₗ[ℂ] W) : ckArr Dt Dtd Fd (0 : ℕ → W) 0 = 0 := by
  funext i j
  simp [ckArr, ckRow_zero]

private theorem ckArr_sum (Dt Dtd Fd : W →ₗ[ℂ] W) {ι : Type*} (s : Finset ι) (g0 g1 : ι → ℕ → W) :
    ckArr Dt Dtd Fd (∑ k ∈ s, g0 k) (∑ k ∈ s, g1 k) = ∑ k ∈ s, ckArr Dt Dtd Fd (g0 k) (g1 k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ckArr_zero Dt Dtd Fd
  | insert k s hk ih => rw [Finset.sum_insert hk, Finset.sum_insert hk, Finset.sum_insert hk,
      ckArr_add, ih]

variable {V : ℤ → ℤ → Submodule ℂ W} {Dt Dtd F Fd : W →ₗ[ℂ] W}

namespace HCKSystem

variable (hS : HCKSystem V Dt Dtd F Fd)
include hS

private theorem eq_zero_of_mem {k l : ℤ} {x : W} (hx : x ∈ V k l) (h : k < 0 ∨ l < 0) : x = 0 := by
  rw [hS.eq_bot k l h] at hx
  exact (Submodule.mem_bot ℂ).1 hx

private theorem eq_zero_left_of_isHom {a b : ℕ} {c : ℕ → ℕ → W} (hc : IsHomArr V a b c) {i : ℕ}
    (hi : a < i) (j : ℕ) : c i j = 0 :=
  hS.eq_zero_of_mem (hc i j) (Or.inl (by omega))

private theorem eq_zero_right_of_isHom {a b : ℕ} {c : ℕ → ℕ → W} (hc : IsHomArr V a b c) (i : ℕ) {j : ℕ}
    (hj : b < j) : c i j = 0 :=
  hS.eq_zero_of_mem (hc i j) (Or.inr (by omega))

/-- **(7)**: `p_{a−i−1,b−j−1} = −¼Δ̃ p_{a−i,b−j}`, from `∂̃†∂̃ p_{a−i,b−j} =
−𝔣_n†𝔣_n p_{a−i−1,b−j−1}` and `∂̃∂̃† p_{a−i,b−j} = −𝔣_n𝔣_n† p_{a−i−1,b−j−1}`. -/
theorem diag {c : ℕ → ℕ → W} (hc : IsHMonArr Dt Dtd F Fd c) (i j : ℕ) :
    c (i + 1) (j + 1) = hckLap Dt Dtd (c i j) := by
  have A := fun i j => congrFun (congrFun hc.1 i) j
  have B := fun i j => congrFun (congrFun hc.2 i) j
  simp only [arrDz, arrDzD, Pi.zero_apply] at A B
  have e1 : Fd (c (i + 1) (j + 1)) = -Dt (c i (j + 1)) := eq_neg_of_add_eq_zero_left (A i (j + 1))
  have e2 : F (c i (j + 1)) = -Dtd (c i j) := eq_neg_of_add_eq_zero_left (B i j)
  have e3 : F (c (i + 1) (j + 1)) = -Dtd (c (i + 1) j) := eq_neg_of_add_eq_zero_left (B (i + 1) j)
  have e4 : Fd (c (i + 1) j) = -Dt (c i j) := eq_neg_of_add_eq_zero_left (A i j)
  rw [← hS.F_Fd (c (i + 1) (j + 1)), e1, e3, map_neg, map_neg, hS.F_Dt, hS.Fd_Dtd, e2, e4,
    hckLap_apply]
  simp only [map_neg, neg_neg]
  abel

theorem diag_pow {c : ℕ → ℕ → W} (hc : IsHMonArr Dt Dtd F Fd c) (i j m : ℕ) :
    c (i + m) (j + m) = (hckLap Dt Dtd ^ m) (c i j) := by
  induction m with
  | zero => simp
  | succ m ih => rw [← add_assoc, ← add_assoc, hS.diag hc, ih, pow_succ', mul_apply_eq_comp]

/-- **The compatibility conditions and calculation rules (i)–(iv), (8), (9)**: for an
`h`-monogenic `M`, with `p⁰ = 𝔣_n𝔣_n† p` and `p¹ = 𝔣_n p` (so `p = p⁰ + 𝔣_n† p¹`):
`∂̃ p⁰ = 0`, `p⁰_{a−i−1,b−j} = ∂̃ p¹_{a−i,b−j}`, `∂̃† p¹ = 0`,
`p¹_{a−i,b−j−1} = −∂̃† p⁰_{a−i,b−j}`. -/
theorem split {c : ℕ → ℕ → W} (hc : IsHMonArr Dt Dtd F Fd c) (i j : ℕ) :
    Dt (F (Fd (c i j))) = 0 ∧ F (Fd (c (i + 1) j)) = Dt (F (c i j)) ∧
      Dtd (F (c i j)) = 0 ∧ F (c i (j + 1)) = -Dtd (F (Fd (c i j))) := by
  have A := congrFun (congrFun hc.1 i) j
  have B := congrFun (congrFun hc.2 i) j
  simp only [arrDz, arrDzD, Pi.zero_apply] at A B
  have e1 : Fd (c (i + 1) j) = -Dt (c i j) := eq_neg_of_add_eq_zero_left A
  have e2 : F (c i (j + 1)) = -Dtd (c i j) := eq_neg_of_add_eq_zero_left B
  have hDtd : Dtd (F (c i j)) = 0 := by
    have := congrArg F e2
    rw [hS.F_F, map_neg, hS.F_Dtd, neg_neg] at this
    exact this.symm
  refine ⟨?_, ?_, hDtd, ?_⟩
  · have h1 : Dt (F (Fd (c i j))) = F (Fd (Dt (c i j))) := by
      rw [hS.Fd_Dt, map_neg, hS.F_Dt, neg_neg]
    rw [h1, show Dt (c i j) = -Fd (c (i + 1) j) by rw [e1, neg_neg], map_neg, hS.Fd_Fd, neg_zero,
      map_zero]
  · rw [e1, map_neg, hS.F_Dt, neg_neg]
  · have h0 : Dtd (Fd (F (c i j))) = 0 := by rw [← neg_eq_zero, ← hS.Fd_Dtd, hDtd, map_zero]
    rw [e2]
    conv_lhs => rw [← hS.F_Fd (c i j)]
    rw [map_add, h0, add_zero]

/-! ### The CK array is a homogeneous `h`-monogenic extension -/

section Exist

variable {a b : ℕ} {g0 g1 : ℕ → W} (hg0 : ∀ j : ℕ, g0 j ∈ V a ((b : ℤ) - j))
  (hg1 : ∀ i : ℕ, g1 i ∈ V ((a : ℤ) - i) b) (hF0 : ∀ j, F (g0 j) = 0) (hF1 : ∀ i, F (g1 i) = 0)
  (hD0 : ∀ j, Dt (g0 j) = 0) (hD1 : ∀ i, Dtd (g1 i) = 0)

include hF0 hF1 in
theorem ckRow_F (i j : ℕ) :
    F (ckRow Dt Dtd g0 g1 i j).1 = 0 ∧ F (ckRow Dt Dtd g0 g1 i j).2 = 0 := by
  induction i generalizing j with
  | zero =>
    induction j with
    | zero => exact ⟨hF0 0, hF1 0⟩
    | succ j ih =>
      refine ⟨by rw [ckRow_zero_fst]; exact hF0 _, ?_⟩
      rw [ckRow_snd_succ Dt Dtd g0 g1 0 j, map_neg, hS.F_Dtd, ih.1]; simp
  | succ i ih =>
    induction j with
    | zero =>
      refine ⟨?_, by rw [ckRow_snd_zero]; exact hF1 _⟩
      rw [ckRow_succ_fst Dt Dtd g0 g1 i 0, hS.F_Dt, (ih 0).2]; simp
    | succ j ihj =>
      refine ⟨?_, ?_⟩
      · rw [ckRow_succ_fst Dt Dtd g0 g1 i (j + 1), hS.F_Dt, (ih (j + 1)).2]; simp
      · rw [ckRow_snd_succ Dt Dtd g0 g1 (i + 1) j, map_neg, hS.F_Dtd, ihj.1]; simp

include hD0 in
private theorem ckRow_Dt (i j : ℕ) : Dt (ckRow Dt Dtd g0 g1 i j).1 = 0 := by
  cases i with
  | zero => rw [ckRow_zero_fst]; exact hD0 j
  | succ i => rw [ckRow_succ_fst, hS.Dt_Dt]

include hD1 in
private theorem ckRow_Dtd (i j : ℕ) : Dtd (ckRow Dt Dtd g0 g1 i j).2 = 0 := by
  cases j with
  | zero => rw [ckRow_snd_zero]; exact hD1 i
  | succ j => rw [ckRow_snd_succ, map_neg, hS.Dtd_Dtd, neg_zero]

include hg0 hg1 in
theorem ckRow_mem (i j : ℕ) :
    (ckRow Dt Dtd g0 g1 i j).1 ∈ V ((a : ℤ) - i) ((b : ℤ) - j) ∧
      (ckRow Dt Dtd g0 g1 i j).2 ∈ V ((a : ℤ) - i) ((b : ℤ) - j) := by
  have hb : ∀ j : ℕ, (b : ℤ) - j - 1 = b - ((j + 1 : ℕ) : ℤ) := fun j => by push_cast; ring
  have ha : ∀ i : ℕ, (a : ℤ) - i - 1 = a - ((i + 1 : ℕ) : ℤ) := fun i => by push_cast; ring
  induction i generalizing j with
  | zero =>
    induction j with
    | zero =>
      exact ⟨by rw [ckRow_zero_fst]; simpa using hg0 0, by rw [ckRow_snd_zero]; simpa using hg1 0⟩
    | succ j ih =>
      refine ⟨by rw [ckRow_zero_fst]; exact hg0 _, ?_⟩
      rw [ckRow_snd_succ Dt Dtd g0 g1 0 j]
      exact Submodule.neg_mem _ (by simpa [hb] using hS.Dtd_mem ih.1)
  | succ i ih =>
    induction j with
    | zero =>
      refine ⟨?_, by rw [ckRow_snd_zero]; exact hg1 _⟩
      rw [ckRow_succ_fst Dt Dtd g0 g1 i 0]
      simpa [ha] using hS.Dt_mem (ih 0).2
    | succ j ihj =>
      refine ⟨?_, ?_⟩
      · rw [ckRow_succ_fst Dt Dtd g0 g1 i (j + 1)]
        simpa [ha] using hS.Dt_mem (ih (j + 1)).2
      · rw [ckRow_snd_succ Dt Dtd g0 g1 (i + 1) j]
        exact Submodule.neg_mem _ (by simpa [hb] using hS.Dtd_mem ihj.1)

include hg0 hg1 in
theorem ckArr_isHom : IsHomArr V a b (ckArr Dt Dtd Fd g0 g1) := fun i j =>
  Submodule.add_mem _ (hS.ckRow_mem hg0 hg1 i j).1 (hS.Fd_mem (hS.ckRow_mem hg0 hg1 i j).2)

include hF0 hF1 hD0 hD1 in
theorem ckArr_isHMon : IsHMonArr Dt Dtd F Fd (ckArr Dt Dtd Fd g0 g1) := by
  refine ⟨funext fun i => funext fun j => ?_, funext fun i => funext fun j => ?_⟩
  · simp only [arrDz, ckArr, Pi.zero_apply, map_add, ckRow_succ_fst, hS.Fd_Fd, add_zero,
      hS.ckRow_Dt hD0, zero_add, hS.Fd_Dt]
    exact neg_add_cancel _
  · simp only [arrDzD, ckArr, Pi.zero_apply, map_add, (hS.ckRow_F hF0 hF1 i (j + 1)).1, zero_add]
    have h1 : F (Fd (ckRow Dt Dtd g0 g1 i (j + 1)).2) = (ckRow Dt Dtd g0 g1 i (j + 1)).2 := by
      have := hS.F_Fd (ckRow Dt Dtd g0 g1 i (j + 1)).2
      rwa [(hS.ckRow_F hF0 hF1 i (j + 1)).2, map_zero, add_zero] at this
    have h2 : Dtd (Fd (ckRow Dt Dtd g0 g1 i j).2) = 0 := by
      rw [← neg_eq_zero, ← hS.Fd_Dtd, hS.ckRow_Dtd hD1, map_zero]
    rw [h1, ckRow_snd_succ, h2, add_zero]
    exact neg_add_cancel _

end Exist

/-- Two `h`-monogenic arrays with the same restrictions `∂^j_{z_nᶜ} M|`, `∂^i_{z_n} M|` agree. -/
theorem eq_of_boundary {c c' : ℕ → ℕ → W} (hc : IsHMonArr Dt Dtd F Fd c)
    (hc' : IsHMonArr Dt Dtd F Fd c') (h0 : ∀ j, c 0 j = c' 0 j) (h1 : ∀ i, c i 0 = c' i 0) :
    c = c' := by
  funext i j
  induction i generalizing j with
  | zero => exact h0 j
  | succ i ih =>
    cases j with
    | zero => exact h1 _
    | succ j => rw [hS.diag hc, hS.diag hc', ih]

end HCKSystem

section Boundary

variable (Dt Dtd Fd) (g0 g1 : ℕ → W)

private theorem ckArr_zero_zero : ckArr Dt Dtd Fd g0 g1 0 0 = g0 0 + Fd (g1 0) := rfl

private theorem ckArr_zero_succ (j : ℕ) :
    ckArr Dt Dtd Fd g0 g1 0 (j + 1) = g0 (j + 1) - Fd (Dtd (g0 j)) := by
  simp only [ckArr, ckRow_zero_fst, ckRow_snd_succ, map_neg, sub_eq_add_neg]

private theorem ckArr_succ_zero (i : ℕ) :
    ckArr Dt Dtd Fd g0 g1 (i + 1) 0 = Dt (g1 i) + Fd (g1 (i + 1)) := by
  simp only [ckArr, ckRow_succ_fst, ckRow_snd_zero]

end Boundary

namespace HCKSystem

variable (hS : HCKSystem V Dt Dtd F Fd)
include hS

omit hS in
private theorem trunc_mem {a b : ℕ} {g0 : ℕ → W} (hg0 : ∀ j ≤ b, g0 j ∈ V a ((b : ℤ) - j)) (j : ℕ) :
    (if j ≤ b then g0 j else 0) ∈ V a ((b : ℤ) - j) := by
  split_ifs with h
  · exact hg0 j h
  · exact Submodule.zero_mem _

omit hS in
private theorem trunc_mem' {a b : ℕ} {g1 : ℕ → W} (hg1 : ∀ i ≤ a, g1 i ∈ V ((a : ℤ) - i) b) (i : ℕ) :
    (if i ≤ a then g1 i else 0) ∈ V ((a : ℤ) - i) b := by
  split_ifs with h
  · exact hg1 i h
  · exact Submodule.zero_mem _

private theorem ckArr_trunc_spec {a b : ℕ} {g0 g1 : ℕ → W} (hg0 : ∀ j ≤ b, g0 j ∈ V a ((b : ℤ) - j))
    (hg1 : ∀ i ≤ a, g1 i ∈ V ((a : ℤ) - i) b) (hF0 : ∀ j ≤ b, F (g0 j) = 0)
    (hF1 : ∀ i ≤ a, F (g1 i) = 0) (hD0 : ∀ j ≤ b, Dt (g0 j) = 0) (hD1 : ∀ i ≤ a, Dtd (g1 i) = 0) :
    let c := ckArr Dt Dtd Fd (fun j => if j ≤ b then g0 j else 0)
      (fun i => if i ≤ a then g1 i else 0)
    IsHomArr V a b c ∧ IsHMonArr Dt Dtd F Fd c ∧
      c 0 0 = g0 0 + Fd (g1 0) ∧
      (∀ j, 1 ≤ j → j ≤ b → c 0 j = g0 j - Fd (Dtd (g0 (j - 1)))) ∧
      ∀ i, 1 ≤ i → i ≤ a → c i 0 = Dt (g1 (i - 1)) + Fd (g1 i) := by
  intro c
  refine ⟨hS.ckArr_isHom (trunc_mem hg0) (trunc_mem' hg1),
    hS.ckArr_isHMon (fun j => by split_ifs with h <;> simp [hF0 j, h])
      (fun i => by split_ifs with h <;> simp [hF1 i, h])
      (fun j => by split_ifs with h <;> simp [hD0 j, h])
      (fun i => by split_ifs with h <;> simp [hD1 i, h]), ?_, fun j hj hjb => ?_,
    fun i hi hia => ?_⟩
  · simp [c, ckArr_zero_zero]
  · obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    simp only [c, ckArr_zero_succ, ite_eq_left hjb, ite_eq_left (show k ≤ b by omega),
      show k + 1 - 1 = k by omega]
  · obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    simp only [c, ckArr_succ_zero, ite_eq_left hia, ite_eq_left (show k ≤ a by omega),
      show k + 1 - 1 = k by omega]

/-- **Theorem 3, the Hermitean CK extension**: for `p⁰_{a,b−j}` (`g0 j`, `j ≤ b`) and
`p¹_{a−i,b}` (`g1 i`, `i ≤ a`) of the right bidegrees, without `𝔣_n†`-part (`𝔣_n p = 0`), with
`∂̃ p⁰_{a,b−j} = 0` and `∂̃† p¹_{a−i,b} = 0`, there is a unique homogeneous `h`-monogenic `M_{a,b}`
with `M| = p⁰_{a,b} + 𝔣_n† p¹_{a,b}`, `∂^j_{z_nᶜ} M| = p⁰_{a,b−j} − 𝔣_n† ∂̃† p⁰_{a,b−j+1}` and
`∂^i_{z_n} M| = ∂̃ p¹_{a−i+1,b} + 𝔣_n† p¹_{a−i,b}`. -/
theorem existsUnique_ck {a b : ℕ} {g0 g1 : ℕ → W} (hg0 : ∀ j ≤ b, g0 j ∈ V a ((b : ℤ) - j))
    (hg1 : ∀ i ≤ a, g1 i ∈ V ((a : ℤ) - i) b) (hF0 : ∀ j ≤ b, F (g0 j) = 0)
    (hF1 : ∀ i ≤ a, F (g1 i) = 0) (hD0 : ∀ j ≤ b, Dt (g0 j) = 0) (hD1 : ∀ i ≤ a, Dtd (g1 i) = 0) :
    ∃! c : ℕ → ℕ → W, IsHomArr V a b c ∧ IsHMonArr Dt Dtd F Fd c ∧
      c 0 0 = g0 0 + Fd (g1 0) ∧
      (∀ j, 1 ≤ j → j ≤ b → c 0 j = g0 j - Fd (Dtd (g0 (j - 1)))) ∧
      ∀ i, 1 ≤ i → i ≤ a → c i 0 = Dt (g1 (i - 1)) + Fd (g1 i) := by
  obtain ⟨hH, hM, h00, h0j, hi0⟩ := hS.ckArr_trunc_spec hg0 hg1 hF0 hF1 hD0 hD1
  refine ⟨_, ⟨hH, hM, h00, h0j, hi0⟩, ?_⟩
  rintro y ⟨yH, yM, y0, yj, yi⟩
  refine hS.eq_of_boundary yM hM (fun j => ?_) (fun i => ?_)
  · rcases j with _ | k
    · rw [y0, h00]
    · by_cases hk : k + 1 ≤ b
      · rw [yj (k + 1) (by omega) hk, h0j (k + 1) (by omega) hk]
      · rw [hS.eq_zero_right_of_isHom yH 0 (by omega : b < k + 1),
          hS.eq_zero_right_of_isHom hH 0 (by omega : b < k + 1)]
  · rcases i with _ | k
    · rw [y0, h00]
    · by_cases hk : k + 1 ≤ a
      · rw [yi (k + 1) (by omega) hk, hi0 (k + 1) (by omega) hk]
      · rw [hS.eq_zero_left_of_isHom yH (by omega : a < k + 1),
          hS.eq_zero_left_of_isHom hH (by omega : a < k + 1)]

/-! ### One datum: Corollaries 1 and 2 and the explicit forms -/

end HCKSystem

/-- The CK extension of `p` placed at `∂^j_{z_nᶜ} M| = p` (`p⁰_{a,b−j}`): coefficients
`c_{m, j+m} = (−¼Δ̃)^m p`, `c_{m, j+m+1} = (−¼Δ̃)^m ∂̃†[𝔣_n† p]`, all others `0`. -/
def ckSlot0 (Dt Dtd Fd : W →ₗ[ℂ] W) (j : ℕ) (p : W) : ℕ → ℕ → W := fun i l =>
  if l = j + i then (hckLap Dt Dtd ^ i) p
  else if l = j + i + 1 then (hckLap Dt Dtd ^ i) (Dtd (Fd p)) else 0

/-- The CK extension of `𝔣_n† p` placed at `∂^i_{z_n} M| = 𝔣_n† p` (`p¹_{a−i,b}`):
`c_{i+m, m} = (−¼Δ̃)^m [𝔣_n† p]`, `c_{i+m+1, m} = (−¼Δ̃)^m ∂̃[p]`, all others `0`. -/
def ckSlot1 (Dt Dtd Fd : W →ₗ[ℂ] W) (i : ℕ) (p : W) : ℕ → ℕ → W := fun k l =>
  if k = i + l then (hckLap Dt Dtd ^ l) (Fd p)
  else if k = i + l + 1 then (hckLap Dt Dtd ^ l) (Dt p) else 0

namespace HCKSystem

variable (hS : HCKSystem V Dt Dtd F Fd)
include hS

theorem ckArr_slot0_eq {p : W} (hF : F p = 0) (hD : Dt p = 0) (j : ℕ) :
    ckArr Dt Dtd Fd (fun l => if l = j then p else 0) 0 = ckSlot0 Dt Dtd Fd j p := by
  have hM := hS.ckArr_isHMon (Fd := Fd) (g0 := fun l => if l = j then p else 0) (g1 := 0)
    (fun l => by split_ifs <;> simp [hF]) (fun _ => by simp)
    (fun l => by split_ifs <;> simp [hD]) (fun _ => by simp)
  have b0 : ∀ k, ckArr Dt Dtd Fd (fun l => if l = j then p else 0) 0 0 k =
      if k = j then p else if k = j + 1 then Dtd (Fd p) else 0 := by
    intro k
    rcases k with _ | k
    · simp only [ckArr_zero_zero, Pi.zero_apply, map_zero, add_zero]
      split_ifs <;> first | rfl | omega | simp_all
    · rw [ckArr_zero_succ, hS.Fd_Dtd]
      split_ifs <;> first | omega | simp_all
  have b1 : ∀ k, ckArr Dt Dtd Fd (fun l => if l = j then p else 0) 0 (k + 1) 0 = 0 := fun k => by
    simp [ckArr_succ_zero]
  funext i l
  simp only [ckSlot0]
  by_cases h : i ≤ l
  · obtain ⟨k, rfl⟩ : ∃ k, l = k + i := ⟨l - i, by omega⟩
    have := hS.diag_pow hM 0 k i
    rw [zero_add] at this
    rw [this, b0]
    split_ifs <;> first | omega | simp_all
  · obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 + l := ⟨i - l - 1, by omega⟩
    have := hS.diag_pow hM (k + 1) 0 l
    rw [zero_add] at this
    rw [this, b1, map_zero, ite_eq_right (by omega), ite_eq_right (by omega)]

theorem ckArr_slot1_eq {p : W} (hF : F p = 0) (hD : Dtd p = 0) (i : ℕ) :
    ckArr Dt Dtd Fd 0 (fun k => if k = i then p else 0) = ckSlot1 Dt Dtd Fd i p := by
  have hM := hS.ckArr_isHMon (Fd := Fd) (g0 := 0) (g1 := fun k => if k = i then p else 0)
    (fun _ => by simp) (fun l => by split_ifs <;> simp [hF]) (fun _ => by simp)
    (fun l => by split_ifs <;> simp [hD])
  have b1 : ∀ k, ckArr Dt Dtd Fd 0 (fun k => if k = i then p else 0) k 0 =
      if k = i then Fd p else if k = i + 1 then Dt p else 0 := by
    intro k
    rcases k with _ | k
    · simp only [ckArr_zero_zero, Pi.zero_apply, zero_add]
      split_ifs <;> first | omega | simp_all
    · rw [ckArr_succ_zero]
      split_ifs <;> first | omega | simp_all
  have b0 : ∀ k, ckArr Dt Dtd Fd 0 (fun k => if k = i then p else 0) 0 (k + 1) = 0 := fun k => by
    simp [ckArr_zero_succ]
  funext k l
  simp only [ckSlot1]
  by_cases h : l ≤ k
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + l := ⟨k - l, by omega⟩
    have := hS.diag_pow hM m 0 l
    rw [zero_add] at this
    rw [this, b1]
    split_ifs <;> first | omega | simp_all
  · obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 + k := ⟨l - k - 1, by omega⟩
    have := hS.diag_pow hM 0 (m + 1) k
    rw [zero_add] at this
    rw [this, b0, map_zero, ite_eq_right (by omega), ite_eq_right (by omega)]

/-- **Corollary 1**: for `p⁰_{a,b}` of bidegree `(a, b)` without `𝔣_n†`-part and
`∂̃ p⁰_{a,b} = 0`, there is a unique homogeneous `h`-monogenic `M⁰_{a,b}` with `M⁰| = p⁰_{a,b}`,
`∂_{z_nᶜ} M⁰| = −𝔣_n† ∂̃† p⁰_{a,b}`, `∂^j_{z_nᶜ} M⁰| = 0` (`2 ≤ j ≤ b`), `∂^i_{z_n} M⁰| = 0`
(`1 ≤ i ≤ a`), and it is `ckSlot0 0 p⁰_{a,b}`:
`M⁰ = ∑_m z_n^m(z_nᶜ)^m/(m!)² (−¼Δ̃)^m[p]
+ ∑_m z_n^m(z_nᶜ)^{m+1}/(m!(m+1)!) (−¼Δ̃)^m ∂̃†[𝔣_n† p]`. -/
theorem existsUnique_ck_zero {a b : ℕ} {p : W} (hp : p ∈ V a b) (hF : F p = 0) (hD : Dt p = 0) :
    ∃! c : ℕ → ℕ → W, IsHomArr V a b c ∧ IsHMonArr Dt Dtd F Fd c ∧ c 0 0 = p ∧
      c 0 1 = -Fd (Dtd p) ∧ (∀ j, 2 ≤ j → j ≤ b → c 0 j = 0) ∧
      (∀ i, 1 ≤ i → i ≤ a → c i 0 = 0) ∧ c = ckSlot0 Dt Dtd Fd 0 p := by
  have hM := hS.ckArr_isHMon (Fd := Fd) (g0 := fun l => if l = 0 then p else 0) (g1 := 0)
    (fun l => by split_ifs <;> simp [hF]) (fun _ => by simp)
    (fun l => by split_ifs <;> simp [hD]) (fun _ => by simp)
  have hH := hS.ckArr_isHom (Fd := Fd) (a := a) (b := b) (g0 := fun l => if l = 0 then p else 0)
    (g1 := 0) (fun l => by
      split_ifs with h
      · subst h; simpa using hp
      · exact Submodule.zero_mem _) (fun _ => Submodule.zero_mem _)
  have b0 : ∀ k, 2 ≤ k → ckArr Dt Dtd Fd (fun l => if l = 0 then p else 0) 0 0 k = 0 :=
    fun k hk => by
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      rw [ckArr_zero_succ, ite_eq_right (by omega), ite_eq_right (by omega), map_zero, map_zero,
        sub_zero]
  have b1 : ∀ k, 1 ≤ k → ckArr Dt Dtd Fd (fun l => if l = 0 then p else 0) 0 k 0 = 0 :=
    fun k hk => by
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      simp [ckArr_succ_zero]
  have e01 : ckArr Dt Dtd Fd (fun l => if l = 0 then p else 0) 0 0 1 = -Fd (Dtd p) := by
    rw [ckArr_zero_succ]; simp
  have hP : ∀ y : ℕ → ℕ → W, IsHomArr V a b y → IsHMonArr Dt Dtd F Fd y → y 0 0 = p →
      y 0 1 = -Fd (Dtd p) → (∀ j, 2 ≤ j → j ≤ b → y 0 j = 0) →
      (∀ i, 1 ≤ i → i ≤ a → y i 0 = 0) →
      y = ckArr Dt Dtd Fd (fun l => if l = 0 then p else 0) 0 := by
    intro y yH yM y0 y1 yj yi
    refine hS.eq_of_boundary yM hM (fun j => ?_) (fun i => ?_)
    · rcases j with _ | _ | k
      · simp [y0, ckArr_zero_zero]
      · rw [y1, e01]
      · rw [b0 _ (by omega)]
        by_cases hk : k + 2 ≤ b
        · exact yj _ (by omega) hk
        · exact hS.eq_zero_right_of_isHom yH 0 (by omega)
    · rcases i with _ | k
      · simp [y0, ckArr_zero_zero]
      · rw [b1 _ (by omega)]
        by_cases hk : k + 1 ≤ a
        · exact yi _ (by omega) hk
        · exact hS.eq_zero_left_of_isHom yH (by omega) 0
  have hslot := hS.ckArr_slot0_eq (Fd := Fd) hF hD 0
  refine ⟨ckArr Dt Dtd Fd (fun l => if l = 0 then p else 0) 0, ⟨hH, hM, by simp [ckArr_zero_zero],
    e01, fun j hj _ => b0 j hj, fun i hi _ => b1 i hi, hslot⟩, ?_⟩
  rintro y ⟨yH, yM, y0, y1, yj, yi, -⟩
  exact hP y yH yM y0 y1 yj yi

/-- **Corollary 2**: for `𝔣_n† p¹_{a,b}`, `p¹_{a,b}` of bidegree `(a, b)` without `𝔣_n†`-part and
`∂̃† p¹_{a,b} = 0`, there is a unique homogeneous `h`-monogenic `M¹_{a,b}` with
`M¹| = 𝔣_n† p¹_{a,b}`, `∂^j_{z_nᶜ} M¹| = 0` (`1 ≤ j ≤ b`), `∂_{z_n} M¹| = ∂̃ p¹_{a,b}`,
`∂^i_{z_n} M¹| = 0` (`2 ≤ i ≤ a`), and it is `ckSlot1 0 p¹_{a,b}`:
`M¹ = ∑_m z_n^m(z_nᶜ)^m/(m!)² (−¼Δ̃)^m[𝔣_n† p]
+ ∑_m z_n^{m+1}(z_nᶜ)^m/((m+1)! m!) (−¼Δ̃)^m ∂̃[p]`. -/
theorem existsUnique_ck_one {a b : ℕ} {p : W} (hp : p ∈ V a b) (hF : F p = 0) (hD : Dtd p = 0) :
    ∃! c : ℕ → ℕ → W, IsHomArr V a b c ∧ IsHMonArr Dt Dtd F Fd c ∧ c 0 0 = Fd p ∧
      (∀ j, 1 ≤ j → j ≤ b → c 0 j = 0) ∧ c 1 0 = Dt p ∧
      (∀ i, 2 ≤ i → i ≤ a → c i 0 = 0) ∧ c = ckSlot1 Dt Dtd Fd 0 p := by
  have hM := hS.ckArr_isHMon (Fd := Fd) (g0 := 0) (g1 := fun l => if l = 0 then p else 0)
    (fun _ => by simp) (fun l => by split_ifs <;> simp [hF]) (fun _ => by simp)
    (fun l => by split_ifs <;> simp [hD])
  have hH := hS.ckArr_isHom (Fd := Fd) (a := a) (b := b) (g0 := 0)
    (g1 := fun l => if l = 0 then p else 0) (fun _ => Submodule.zero_mem _) (fun l => by
      split_ifs with h
      · subst h; simpa using hp
      · exact Submodule.zero_mem _)
  have b0 : ∀ k, 1 ≤ k → ckArr Dt Dtd Fd 0 (fun l => if l = 0 then p else 0) 0 k = 0 :=
    fun k hk => by
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      simp [ckArr_zero_succ]
  have b1 : ∀ k, 2 ≤ k → ckArr Dt Dtd Fd 0 (fun l => if l = 0 then p else 0) k 0 = 0 :=
    fun k hk => by
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      rw [ckArr_succ_zero, ite_eq_right (by omega), ite_eq_right (by omega), map_zero, map_zero,
        add_zero]
  have e10 : ckArr Dt Dtd Fd 0 (fun l => if l = 0 then p else 0) 1 0 = Dt p := by
    rw [ckArr_succ_zero]; simp
  have hslot := hS.ckArr_slot1_eq (Fd := Fd) hF hD 0
  refine ⟨ckArr Dt Dtd Fd 0 (fun l => if l = 0 then p else 0), ⟨hH, hM, by simp [ckArr_zero_zero],
    fun j hj _ => b0 j hj, e10, fun i hi _ => b1 i hi, hslot⟩, ?_⟩
  rintro y ⟨yH, yM, y0, yj, y1, yi, -⟩
  refine hS.eq_of_boundary yM hM (fun j => ?_) (fun i => ?_)
  · rcases j with _ | k
    · simp [y0, ckArr_zero_zero]
    · rw [b0 _ (by omega)]
      by_cases hk : k + 1 ≤ b
      · exact yj _ (by omega) hk
      · exact hS.eq_zero_right_of_isHom yH 0 (by omega)
  · rcases i with _ | _ | k
    · simp [y0, ckArr_zero_zero]
    · rw [y1, e10]
    · rw [b1 _ (by omega)]
      by_cases hk : k + 2 ≤ a
      · exact yi _ (by omega) hk
      · exact hS.eq_zero_left_of_isHom yH (by omega) 0

/-- **Theorem 3's extension as the sum `M_{a,b} = ∑_j M⁰_{a,b−j} + ∑_i M¹_{a−i,b}`** of the
one-datum extensions `ckSlot0 j p⁰_{a,b−j}`, `ckSlot1 i p¹_{a−i,b}`. -/
theorem ck_eq_sum {a b : ℕ} {g0 g1 : ℕ → W} (hg0 : ∀ j ≤ b, g0 j ∈ V a ((b : ℤ) - j))
    (hg1 : ∀ i ≤ a, g1 i ∈ V ((a : ℤ) - i) b) (hF0 : ∀ j ≤ b, F (g0 j) = 0)
    (hF1 : ∀ i ≤ a, F (g1 i) = 0) (hD0 : ∀ j ≤ b, Dt (g0 j) = 0) (hD1 : ∀ i ≤ a, Dtd (g1 i) = 0)
    {c : ℕ → ℕ → W} (hc : IsHomArr V a b c ∧ IsHMonArr Dt Dtd F Fd c ∧
      c 0 0 = g0 0 + Fd (g1 0) ∧
      (∀ j, 1 ≤ j → j ≤ b → c 0 j = g0 j - Fd (Dtd (g0 (j - 1)))) ∧
      ∀ i, 1 ≤ i → i ≤ a → c i 0 = Dt (g1 (i - 1)) + Fd (g1 i)) :
    c = ∑ j ∈ Finset.range (b + 1), ckSlot0 Dt Dtd Fd j (g0 j) +
      ∑ i ∈ Finset.range (a + 1), ckSlot1 Dt Dtd Fd i (g1 i) := by
  obtain ⟨c', -, huniq⟩ := hS.existsUnique_ck hg0 hg1 hF0 hF1 hD0 hD1
  have hspec := hS.ckArr_trunc_spec hg0 hg1 hF0 hF1 hD0 hD1
  rw [huniq c hc, ← huniq _ hspec]
  have e0 : (fun j => if j ≤ b then g0 j else 0) =
      ∑ j ∈ Finset.range (b + 1), fun l => if l = j then g0 j else 0 := by
    funext l
    simp only [Finset.sum_apply]
    simp
  have e1 : (fun i => if i ≤ a then g1 i else 0) =
      ∑ i ∈ Finset.range (a + 1), fun k => if k = i then g1 i else 0 := by
    funext k
    simp only [Finset.sum_apply]
    simp
  have := ckArr_add Dt Dtd Fd (fun j => if j ≤ b then g0 j else 0) 0 0
    (fun i => if i ≤ a then g1 i else 0)
  rw [add_zero, zero_add] at this
  have s0 := ckArr_sum Dt Dtd Fd (Finset.range (b + 1))
    (fun j l => if l = j then g0 j else 0) (fun _ => 0)
  have s1 := ckArr_sum Dt Dtd Fd (Finset.range (a + 1)) (fun _ => 0)
    (fun i k => if k = i then g1 i else 0)
  simp only [Finset.sum_const_zero] at s0 s1
  rw [this, e0, e1, s0, s1]
  congr 1
  · refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j ≤ b := by simpa [Nat.lt_succ_iff] using hj
    exact hS.ckArr_slot0_eq (hF0 j hj') (hD0 j hj') j
  · refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ a := by simpa [Nat.lt_succ_iff] using hi
    exact hS.ckArr_slot1_eq (hF1 i hi') (hD1 i hi') i

/-! ### The exceptional spinor degrees: Remarks 1 and 2 -/

/-- **Remark 1** (`r = 0`, no `𝔣_n†`-part: `𝔣_n c = 0`): `M` is `h`-monogenic iff
`p_{a−i,b−j} = 0` for `i ≥ 1` and `∂̃ p_{a,b−j} = 0 = ∂̃† p_{a,b−j}`, i.e.
`M = ∑_j (z_nᶜ)^j/j! p_{a,b−j}`. -/
theorem remark_1 {c : ℕ → ℕ → W} (hF : ∀ i j, F (c i j) = 0) :
    IsHMonArr Dt Dtd F Fd c ↔
      (∀ i j, c (i + 1) j = 0) ∧ ∀ j, Dt (c 0 j) = 0 ∧ Dtd (c 0 j) = 0 := by
  constructor
  · intro hc
    have A := fun i j => congrFun (congrFun hc.1 i) j
    have B := fun i j => congrFun (congrFun hc.2 i) j
    simp only [arrDz, arrDzD, Pi.zero_apply] at A B
    have z : ∀ i j, c (i + 1) j = 0 := fun i j => by
      have h1 := congrArg F (A i j)
      rw [map_add, hS.F_Dt, hF, map_zero, neg_zero, add_zero, map_zero] at h1
      have e := hS.F_Fd (c (i + 1) j)
      rwa [h1, hF, map_zero, add_zero, eq_comm] at e
    refine ⟨z, fun j => ⟨?_, ?_⟩⟩
    · simpa [z] using A 0 j
    · simpa [hF] using B 0 j
  · rintro ⟨z, h⟩
    refine ⟨funext fun i => funext fun j => ?_, funext fun i => funext fun j => ?_⟩
    · rcases i with _ | i
      · simp [arrDz, z, (h j).1]
      · simp [arrDz, z]
    · rcases i with _ | i
      · simp [arrDzD, hF, (h j).2]
      · simp [arrDzD, z]

/-- **Remark 2** (`r = n`, values `𝔣_n† ⋯`: `𝔣_n† c = 0`): `M` is `h`-monogenic iff
`p_{a−i,b−j} = 0` for `j ≥ 1` and `∂̃ p_{a−i,b} = 0 = ∂̃† p_{a−i,b}`, i.e.
`M = ∑_i z_n^i/i! p_{a−i,b}`. -/
theorem remark_2 {c : ℕ → ℕ → W} (hF : ∀ i j, Fd (c i j) = 0) :
    IsHMonArr Dt Dtd F Fd c ↔
      (∀ i j, c i (j + 1) = 0) ∧ ∀ i, Dt (c i 0) = 0 ∧ Dtd (c i 0) = 0 := by
  constructor
  · intro hc
    have A := fun i j => congrFun (congrFun hc.1 i) j
    have B := fun i j => congrFun (congrFun hc.2 i) j
    simp only [arrDz, arrDzD, Pi.zero_apply] at A B
    have z : ∀ i j, c i (j + 1) = 0 := fun i j => by
      have h1 := congrArg Fd (B i j)
      rw [map_add, hS.Fd_Dtd, hF, map_zero, neg_zero, add_zero, map_zero] at h1
      have e := hS.F_Fd (c i (j + 1))
      rwa [h1, hF, map_zero, zero_add, eq_comm] at e
    refine ⟨z, fun i => ⟨?_, ?_⟩⟩
    · simpa [hF] using A i 0
    · simpa [z] using B i 0
  · rintro ⟨z, h⟩
    refine ⟨funext fun i => funext fun j => ?_, funext fun i => funext fun j => ?_⟩
    · rcases j with _ | j
      · simp [arrDz, hF, (h i).1]
      · simp [arrDz, z]
    · rcases j with _ | j
      · simp [arrDzD, z, (h i).2]
      · simp [arrDzD, z]

end HCKSystem

end CK

/-! ## Dimensions (§5) -/

section Dimensions

open Finset

/-- `p_{a,b,r} = C(n − 1, r) C(a + n − 2, a) C(b + n − 2, b)`. -/
def hckP (n a b r : ℕ) : ℚ :=
  ((n - 1).choose r : ℚ) * ((a + n - 2).choose a : ℚ) * ((b + n - 2).choose b : ℚ)

/-- `q_{a,b,r} = C(n − 1, r − 1) C(a + n − 2, a) C(b + n − 2, b)`. -/
def hckQ (n a b r : ℕ) : ℚ :=
  ((n - 1).choose (r - 1) : ℚ) * ((a + n - 2).choose a : ℚ) * ((b + n - 2).choose b : ℚ)

/-- `x_{a,b,r} = r/(a + r) C(n − 1, r) C(a + n − 1, a) C(b + n − 2, b)`. -/
def hckX (n a b r : ℕ) : ℚ :=
  (r : ℚ) / ((a : ℚ) + r) * ((n - 1).choose r : ℚ) * ((a + n - 1).choose a : ℚ) *
    ((b + n - 2).choose b : ℚ)

/-- `y_{a,b,r} = r/(b + n − r) C(n − 1, r) C(a + n − 2, a) C(b + n − 1, b)`. -/
def hckY (n a b r : ℕ) : ℚ :=
  (r : ℚ) / ((b : ℚ) + n - r) * ((n - 1).choose r : ℚ) * ((a + n - 2).choose a : ℚ) *
    ((b + n - 1).choose b : ℚ)

/-- **(12)**: `m^{(r)}_{a,b} = (a + b + n) r/((a + r)(b + n − r)) C(n − 1, r) C(a + n − 1, a)
C(b + n − 1, b)`. -/
def hckDimForm (n a b r : ℕ) : ℚ :=
  ((a : ℚ) + b + n) * r / (((a : ℚ) + r) * ((b : ℚ) + n - r)) * ((n - 1).choose r : ℚ) *
    ((a + n - 1).choose a : ℚ) * ((b + n - 1).choose b : ℚ)

private theorem hck_choose_succ_right {n k : ℕ} (h : k ≤ n) :
    ((n.choose (k + 1) : ℕ) : ℚ) = n.choose k * ((n : ℚ) - k) / (k + 1) := by
  rw [eq_div_iff (by positivity)]
  have h2 := congrArg (fun x : ℕ => (x : ℚ)) (Nat.choose_succ_right_eq n k)
  push_cast [Nat.cast_sub h] at h2
  linarith

private theorem hck_choose_succ_succ (n k : ℕ) :
    (((n + 1).choose (k + 1) : ℕ) : ℚ) = n.choose k * ((n : ℚ) + 1) / (k + 1) := by
  rw [eq_div_iff (by positivity)]
  have h2 := congrArg (fun x : ℕ => (x : ℚ)) (Nat.add_one_mul_choose_eq n k)
  push_cast at h2
  linarith

/-- `∑_{j ≤ b} C(j + N, j) = C(b + N + 1, b)`. -/
theorem hck_sum_choose (N b : ℕ) :
    ∑ j ∈ range (b + 1), (((j + N).choose j : ℕ) : ℚ) = ((b + N + 1).choose b : ℕ) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [sum_range_succ, ih, show b + 1 + N + 1 = b + N + 1 + 1 by omega,
      Nat.choose_succ_succ' (b + N + 1) b, show b + 1 + N = b + N + 1 by omega]
    push_cast; ring

/-- The recurrence `p_{a,b,r} = x_{a,b,r} + x_{a−1,b,r+1}` of the Fischer decomposition (10). -/
theorem hckP_eq_add {n a b r : ℕ} (hr : 1 ≤ r) (hrn : r < n) :
    hckP n (a + 1) b r = hckX n (a + 1) b r + hckX n a b (r + 1) := by
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 2 := ⟨n - 2, by omega⟩
  simp only [hckP, hckX, show N + 2 - 1 = N + 1 by omega, show a + 1 + (N + 2) - 2 = a + N + 1 by
    omega, show b + (N + 2) - 2 = b + N by omega, show a + 1 + (N + 2) - 1 = a + N + 1 + 1 by omega,
    show a + (N + 2) - 1 = a + N + 1 by omega]
  rw [hck_choose_succ_right (n := N + 1) (k := s + 1) (by omega),
    hck_choose_succ_succ (a + N + 1) a, hck_choose_succ_right (n := a + N + 1) (k := a) (by omega)]
  push_cast
  field_simp
  ring

theorem hckP_zero {n b r : ℕ} (hr : 1 ≤ r) : hckP n 0 b r = hckX n 0 b r := by
  have : (r : ℚ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
  simp [hckP, hckX, div_self this]

/-- The recurrence `q_{a,b,r} = y_{a,b,r} + y_{a,b−1,r−1}` of the Fischer decomposition (11). -/
theorem hckQ_eq_add {n a b r : ℕ} (hr : 1 ≤ r) (hrn : r < n) :
    hckQ n a (b + 1) r = hckY n a (b + 1) r + hckY n a b (r - 1) := by
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 2 := ⟨n - 2, by omega⟩
  simp only [hckQ, hckY, show N + 2 - 1 = N + 1 by omega, show b + 1 + (N + 2) - 2 = b + N + 1 by
    omega, show a + (N + 2) - 2 = a + N by omega, show b + 1 + (N + 2) - 1 = b + N + 1 + 1 by omega,
    show b + (N + 2) - 1 = b + N + 1 by omega, show s + 1 - 1 = s by omega]
  rw [hck_choose_succ_right (n := N + 1) (k := s) (by omega),
    hck_choose_succ_succ (b + N + 1) b, hck_choose_succ_right (n := b + N + 1) (k := b) (by omega)]
  have h1 : ((b : ℚ) + 1 + (N + 2) - (s + 1)) ≠ 0 := by
    have : (s : ℚ) ≤ N := by exact_mod_cast (show s ≤ N by omega)
    linarith
  have h2 : ((b : ℚ) + (N + 2) - s) ≠ 0 := by
    have : (s : ℚ) ≤ N := by exact_mod_cast (show s ≤ N by omega)
    linarith
  push_cast
  field_simp
  ring

theorem hckQ_zero {n a r : ℕ} (hr : 1 ≤ r) (hrn : r < n) : hckQ n a 0 r = hckY n a 0 r := by
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 2 := ⟨n - 2, by omega⟩
  simp only [hckQ, hckY, show N + 2 - 1 = N + 1 by omega, show s + 1 - 1 = s by omega,
    show 0 + (N + 2) - 2 = N by omega, show 0 + (N + 2) - 1 = N + 1 by omega, Nat.choose_zero_right]
  rw [hck_choose_succ_right (n := N + 1) (k := s) (by omega)]
  have h1 : ((0 : ℕ) : ℚ) + (N + 2) - (s + 1) ≠ 0 := by
    have : (s : ℚ) ≤ N := by exact_mod_cast (show s ≤ N by omega)
    push_cast; linarith
  push_cast at h1 ⊢
  field_simp
  ring

/-- **(12)** from the counts: `∑_{j ≤ b} x_{a,j,r} + ∑_{i ≤ a} y_{i,b,r} = m^{(r)}_{a,b}`, through
`∑_j C(j + n − 2, j) = C(b + n − 1, b)`. -/
theorem hck_sum_eq_dimForm {n a b r : ℕ} (hr : 1 ≤ r) (hrn : r < n) :
    ∑ j ∈ range (b + 1), hckX n a j r + ∑ i ∈ range (a + 1), hckY n i b r = hckDimForm n a b r := by
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 2 := ⟨n - 2, by omega⟩
  have hx : ∀ j, hckX (N + 2) a j r = (r : ℚ) / ((a : ℚ) + r) * ((N + 2 - 1).choose r : ℚ) *
      ((a + (N + 2) - 1).choose a : ℚ) * (((j + N).choose j : ℕ) : ℚ) := fun j => by
    simp only [hckX, show j + (N + 2) - 2 = j + N by omega]
  have hy : ∀ i, hckY (N + 2) i b r = (r : ℚ) / ((b : ℚ) + (N + 2 : ℕ) - r) *
      ((N + 2 - 1).choose r : ℚ) * ((b + (N + 2) - 1).choose b : ℚ) *
      (((i + N).choose i : ℕ) : ℚ) := fun i => by
    simp only [hckY, show i + (N + 2) - 2 = i + N by omega]; ring
  simp only [hx, hy, ← mul_sum, hck_sum_choose, hckDimForm]
  rw [show b + N + 1 = b + (N + 2) - 1 by omega, show a + N + 1 = a + (N + 2) - 1 by omega]
  have ha : (a : ℚ) + r ≠ 0 := by positivity
  have hb : (b : ℚ) + ((N + 2 : ℕ) : ℚ) - r ≠ 0 := by
    have : (r : ℚ) < N + 2 := by exact_mod_cast hrn
    push_cast; linarith
  push_cast at hb ⊢
  field_simp
  ring

/-- **(12) agrees with the dimension of [BDS10]**:
`m^{(r)}_{a,b} = (a + b + n)/(a + r) C(b + n − r − 1, b)
C(b + n − 1, r − 1) C(a + n − 1, a)`, which is `hMonDimForm n a b (n − r)`. -/
theorem hckDimForm_eq {n a b r : ℕ} (hr : 1 ≤ r) (hrn : r < n) :
    hckDimForm n a b r = ((a : ℚ) + b + n) / ((a : ℚ) + r) * ((b + n - r - 1).choose b : ℚ) *
      ((b + n - 1).choose (r - 1) : ℚ) * ((a + n - 1).choose a : ℚ) ∧
    hckDimForm n a b r = hMonDimForm n a b (n - r) := by
  have e : hMonDimForm n a b (n - r) = ((a : ℚ) + b + n) / ((a : ℚ) + r) *
      ((b + n - r - 1).choose b : ℚ) * ((b + n - 1).choose (r - 1) : ℚ) *
      ((a + n - 1).choose a : ℚ) := by
    rw [hMonDimForm, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
      show b + (n - r) - 1 = b + n - r - 1 by omega, show n - (n - r) - 1 = r - 1 by omega]
    congr 3
    push_cast [Nat.cast_sub hrn.le]
    ring
  suffices h : hckDimForm n a b r = ((a : ℚ) + b + n) / ((a : ℚ) + r) *
      ((b + n - r - 1).choose b : ℚ) * ((b + n - 1).choose (r - 1) : ℚ) *
        ((a + n - 1).choose a : ℚ) from
    ⟨h, h.trans e.symm⟩
  · obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
    obtain ⟨u, rfl⟩ : ∃ u, n = s + u + 2 := ⟨n - s - 2, by omega⟩
    simp only [hckDimForm, show s + u + 2 - 1 = s + u + 1 by omega,
      show b + (s + u + 2) - (s + 1) - 1 = b + u by omega,
      show b + (s + u + 2) - 1 = b + s + u + 1 by omega, show s + 1 - 1 = s by omega,
      show a + (s + u + 2) - 1 = a + s + u + 1 by omega]
    have hbu : (1 : ℚ) + b + u ≠ 0 := by positivity
    rw [Nat.cast_choose ℚ (show s + 1 ≤ s + u + 1 by omega),
      Nat.cast_choose ℚ (show b ≤ b + u by omega),
      Nat.cast_choose ℚ (show s ≤ b + s + u + 1 by omega),
      Nat.cast_choose ℚ (show b ≤ b + s + u + 1 by omega)]
    simp only [show s + u + 1 - (s + 1) = u by omega, show b + u - b = u by omega,
      show b + s + u + 1 - s = b + u + 1 by omega, show b + s + u + 1 - b = s + u + 1 by omega]
    rw [Nat.factorial_succ (b + u), Nat.factorial_succ (s + u), Nat.factorial_succ s]
    push_cast
    field_simp
    ring_nf
    field_simp
    ring

end Dimensions

/-! ## The proof of Propositions 2 and 3 -/

section Fischer

variable {A : Type*} [Ring A] [Algebra ℂ A] {n : ℕ} {𝔊 : CliffordGens A (n + n)}

/-- **[BDeSLS11, proof of Proposition 2]**: for `ψ ∈ X_{a−1,b,r+1}` (`r = n − v`, `a + r ≠ 0`),
`φ = z ψ/(a + r) ∈ P_{a,b,r}` and `∂_z φ = ψ`, so `Im ∂_z ⊇ X_{a−1,b,r+1}`. -/
theorem hDirac_smul_hz_of_kerDz {a b v : ℤ} (hc : (a : ℂ) + n - v ≠ 0) {ψ : HPoly A n}
    (hψ : ψ ∈ kerDz 𝔊 (a - 1) b (v - 1)) :
    ((a : ℂ) + n - v)⁻¹ • (hPolyDW 𝔊).hz ψ ∈ hPolySpin 𝔊 a b v ∧
      (hPolyDW 𝔊).hDirac (((a : ℂ) + n - v)⁻¹ • (hPolyDW 𝔊).hz ψ) = ψ := by
  refine ⟨Submodule.smul_mem _ _ (by simpa using hz_mem_hPolySpin 𝔊 hψ.1), ?_⟩
  have e := LinearMap.congr_fun (hPolyDW 𝔊).kerRel.anti_Z ψ
  rw [LinearMap.add_apply, mul_apply_eq_comp, mul_apply_eq_comp, LinearMap.mem_ker.1 hψ.2,
    map_zero, add_zero, kerA_apply hψ.1] at e
  rw [map_smul, e, smul_smul, show ((↑(a - 1) : ℂ) + n - ↑(v - 1)) = (a : ℂ) + n - v by
    push_cast; ring, inv_mul_cancel₀ hc, one_smul]

/-- **[BDeSLS11, Proposition 3], the same way**: for `ψ ∈ Y_{a,b−1,r−1}` (`b + n − r ≠ 0`),
`φ = z† ψ/(b + n − r) ∈ Q_{a,b,r}` and `∂_z† φ = ψ`. -/
theorem hDiracDagger_smul_hzDagger_of_kerDzD {a b v : ℤ} (hc : (b : ℂ) + v ≠ 0)
    {ψ : HPoly A n} (hψ : ψ ∈ kerDzD 𝔊 a (b - 1) (v + 1)) :
    ((b : ℂ) + v)⁻¹ • (hPolyDW 𝔊).hzDagger ψ ∈ hPolySpin 𝔊 a b v ∧
      (hPolyDW 𝔊).hDiracDagger (((b : ℂ) + v)⁻¹ • (hPolyDW 𝔊).hzDagger ψ) = ψ := by
  refine ⟨Submodule.smul_mem _ _ (by simpa using hzDagger_mem_hPolySpin 𝔊 hψ.1), ?_⟩
  have e := LinearMap.congr_fun (hPolyDW 𝔊).kerRelDagger.anti_Z ψ
  rw [LinearMap.add_apply, mul_apply_eq_comp, mul_apply_eq_comp, LinearMap.mem_ker.1 hψ.2,
    map_zero, add_zero, kerB_apply hψ.1] at e
  rw [map_smul, e, smul_smul, show ((↑(b - 1) : ℂ) + ↑(v + 1)) = (b : ℂ) + v by
    push_cast; ring, inv_mul_cancel₀ hc, one_smul]

/-- **(12) is the dimension of `HM^{(r)}_{a,b}`**: for `0 < r < n`, with `dim S^{(v)} = C(n, v)`,
`dim M^{(n−r)}_{a,b}(S) = (a + b + n) r/((a + r)(b + n − r)) C(n − 1, r) C(a + n − 1, a)
C(b + n − 1, b)` (the library's `v = n − r`). -/
theorem finrank_hMonSpinS_eq_hckDimForm [FiniteDimensional ℂ A] {I : A} {ι : Type*} [Fintype ι]
    (bA : Module.Basis ι ℂ A) (hI : I * I = I)
    (hs : ∀ v : ℕ, v ≤ n → Module.finrank ℂ (spinorPart 𝔊 I v) = n.choose v) {a b r : ℕ}
    (hr : 1 ≤ r) (hrn : r < n) :
    (Module.finrank ℂ ↥(hMonSpin 𝔊 a b (n - r : ℕ) ⊓ hSpinorVal I) : ℚ) = hckDimForm n a b r := by
  rw [finrank_hMonSpinS_eq_form bA (by omega) hI hs a b (n - r) (by omega),
    (hckDimForm_eq hr hrn).2]

end Fischer

namespace HCKSystem

variable {W : Type*} [AddCommGroup W] [Module ℂ W] {V : ℤ → ℤ → Submodule ℂ W}
  {Dt Dtd F Fd : W →ₗ[ℂ] W}

/-- `M` is `h`-monogenic iff **(5)** and **(6)** hold for all `i`, `j`. -/
theorem isHMonArr_iff {c : ℕ → ℕ → W} :
    IsHMonArr Dt Dtd F Fd c ↔ (∀ i j, Fd (c (i + 1) j) + Dt (c i j) = 0) ∧
      ∀ i j, F (c i (j + 1)) + Dtd (c i j) = 0 := by
  simp only [IsHMonArr, funext_iff, arrDz, arrDzD, Pi.zero_apply]

/-- **(8) and (9) together**: `p¹_{a−i,b−j} = −∂̃†∂̃ p¹_{a−i+1,b−j+1}` and
`p⁰_{a−i,b−j} = −∂̃∂̃† p⁰_{a−i+1,b−j+1}`. -/
theorem split_diag (hS : HCKSystem V Dt Dtd F Fd) {c : ℕ → ℕ → W}
    (hc : IsHMonArr Dt Dtd F Fd c) (i j : ℕ) :
    F (c (i + 1) (j + 1)) = -Dtd (Dt (F (c i j))) ∧
      F (Fd (c (i + 1) (j + 1))) = -Dt (Dtd (F (Fd (c i j)))) := by
  refine ⟨?_, ?_⟩
  · rw [(hS.split hc (i + 1) j).2.2.2, (hS.split hc i j).2.1]
  · rw [(hS.split hc i (j + 1)).2.1, (hS.split hc i j).2.2.2, map_neg]

end HCKSystem

/-! ## The polynomial model: `HCKSystem` on `ℂ[z, zᶜ] ⊗ A` -/

section Model

variable {A : Type*} [Ring A] [Algebra ℂ A] {m : ℕ}

/-- The index of `e_j`, `e_{n+j}` (`j < m`) among the generators of `ℂ_{2(m+1)}`. -/
def hckRestrictIdx (m : ℕ) : Fin (m + m) → Fin (m + 1 + (m + 1)) :=
  Fin.addCases (fun j => Fin.castAdd (m + 1) j.castSucc) (fun j => Fin.natAdd (m + 1) j.castSucc)

theorem hckRestrictIdx_injective (m : ℕ) : Function.Injective (hckRestrictIdx m) := by
  intro i j h
  induction i using Fin.addCases <;> induction j using Fin.addCases <;>
    simp only [hckRestrictIdx, Fin.addCases_left, Fin.addCases_right, Fin.ext_iff,
      Fin.val_castAdd, Fin.val_natAdd, Fin.val_castSucc] at h ⊢ <;> omega

/-- The generators `e_j`, `e_{n+j}`, `j < n`, of `ℂ_{2(n−1)} ⊆ ℂ_{2n}` (the paper's `n = m + 1`):
the Clifford algebra of the variables `(z₁, …, z_{n−1})`. -/
def hckRestrictGens (𝔊 : CliffordGens A (m + 1 + (m + 1))) : CliffordGens A (m + m) where
  G := 𝔊.G ∘ hckRestrictIdx m
  G_sq _ := 𝔊.G_sq _
  G_anticomm _ _ h := 𝔊.G_anticomm _ _ ((hckRestrictIdx_injective m).ne h)

theorem hckRestrictGens_witt (𝔊 : CliffordGens A (m + 1 + (m + 1))) (j : Fin m) :
    (hckRestrictGens 𝔊).witt j = 𝔊.witt j.castSucc := by
  rw [CliffordGens.witt_eq, CliffordGens.witt_eq]
  simp only [hckRestrictGens, hckRestrictIdx, Function.comp_apply, Fin.addCases_left,
    Fin.addCases_right]

theorem hckRestrictGens_wittDagger (𝔊 : CliffordGens A (m + 1 + (m + 1))) (j : Fin m) :
    (hckRestrictGens 𝔊).wittDagger j = 𝔊.wittDagger j.castSucc := by
  rw [CliffordGens.wittDagger_eq, CliffordGens.wittDagger_eq]
  simp only [hckRestrictGens, hckRestrictIdx, Function.comp_apply, Fin.addCases_left,
    Fin.addCases_right]

theorem hck_anticomm_sum {R : Type*} [Ring R] {ι : Type*} (s : Finset ι) (a : R) (w T : ι → R)
    (hw : ∀ j, a * w j = -(w j * a)) (hT : ∀ j, a * T j = T j * a) :
    a * ∑ j ∈ s, w j * T j = -((∑ j ∈ s, w j * T j) * a) := by
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_assoc, hw j, neg_mul, mul_assoc, hT j, ← mul_assoc]

private theorem coefOp_mul_hDirac_of_anticomm (𝔊' : CliffordGens A (m + m)) {a : A}
    (ha : ∀ j, a * 𝔊'.wittDagger j = -(𝔊'.wittDagger j * a)) :
    coefOp a * (hPolyDW 𝔊').hDirac = -((hPolyDW 𝔊').hDirac * coefOp a) := by
  rw [DiracWeylSystem.hDirac]
  exact hck_anticomm_sum _ _ _ _ (fun j => by
      rw [hPolyDW_wittDagger, ← coefOp_mul, ha j, coefOp_neg, coefOp_mul])
    (fun j => by rw [dz_hPolyDW]; exact coefOp_commute_polyOp _ _)

private theorem coefOp_mul_hDiracDagger_of_anticomm (𝔊' : CliffordGens A (m + m)) {a : A}
    (ha : ∀ j, a * 𝔊'.witt j = -(𝔊'.witt j * a)) :
    coefOp a * (hPolyDW 𝔊').hDiracDagger = -((hPolyDW 𝔊').hDiracDagger * coefOp a) := by
  rw [DiracWeylSystem.hDiracDagger]
  exact hck_anticomm_sum _ _ _ _ (fun j => by
      rw [hPolyDW_witt, ← coefOp_mul, ha j, coefOp_neg, coefOp_mul])
    (fun j => by rw [dzc_hPolyDW]; exact coefOp_commute_polyOp _ _)

/-- **The polynomial model of §3**: on the `A`-valued polynomials in `(z₁, …, z_{n−1})`
(`HPoly A m`, `n = m + 1`, `A ⊇ ℂ_{2n}` through `𝔊`), graded by the bidegree, `∂̃_z`, `∂̃_z†`
(the Hermitean Dirac operators of the first `n − 1` Witt pairs) and the left multiplications by
`𝔣_n`, `𝔣_n†` satisfy the relations of `HCKSystem`. -/
theorem hckSystem_hPoly (𝔊 : CliffordGens A (m + 1 + (m + 1))) :
    HCKSystem (hPolyHom A m) (hPolyDW (hckRestrictGens 𝔊)).hDirac
      (hPolyDW (hckRestrictGens 𝔊)).hDiracDagger (coefOp (𝔊.witt (Fin.last m)))
      (coefOp (𝔊.wittDagger (Fin.last m))) := by
  set S := hPolyDW (hckRestrictGens 𝔊)
  have hne : ∀ j : Fin m, Fin.last m ≠ j.castSucc := fun j => (Fin.castSucc_lt_last j).ne'
  have aw : ∀ j, 𝔊.witt (Fin.last m) * (hckRestrictGens 𝔊).witt j =
      -((hckRestrictGens 𝔊).witt j * 𝔊.witt (Fin.last m)) := fun j => by
    rw [hckRestrictGens_witt]; exact eq_neg_of_add_eq_zero_left (𝔊.witt_anticomm _ _)
  have awd : ∀ j, 𝔊.witt (Fin.last m) * (hckRestrictGens 𝔊).wittDagger j =
      -((hckRestrictGens 𝔊).wittDagger j * 𝔊.witt (Fin.last m)) := fun j => by
    rw [hckRestrictGens_wittDagger]
    refine eq_neg_of_add_eq_zero_left ?_
    rw [𝔊.witt_mul_wittDagger_add, ite_eq_right (hne j)]
  have dw : ∀ j, 𝔊.wittDagger (Fin.last m) * (hckRestrictGens 𝔊).witt j =
      -((hckRestrictGens 𝔊).witt j * 𝔊.wittDagger (Fin.last m)) := fun j => by
    rw [hckRestrictGens_witt]
    refine eq_neg_of_add_eq_zero_left ?_
    rw [add_comm, 𝔊.witt_mul_wittDagger_add, ite_eq_right (hne j).symm]
  have dwd : ∀ j, 𝔊.wittDagger (Fin.last m) * (hckRestrictGens 𝔊).wittDagger j =
      -((hckRestrictGens 𝔊).wittDagger j * 𝔊.wittDagger (Fin.last m)) := fun j => by
    rw [hckRestrictGens_wittDagger]; exact eq_neg_of_add_eq_zero_left (𝔊.wittDagger_anticomm _ _)
  have op : ∀ {T U : Module.End ℂ (HPoly A m)}, T * U = -(U * T) → ∀ x, T (U x) = -U (T x) :=
    fun h x => by simpa [mul_apply_eq_comp] using LinearMap.congr_fun h x
  have z1 : ∀ {T : Module.End ℂ (HPoly A m)}, T * T = 0 → ∀ x, T (T x) = 0 :=
    fun h x => by simpa [mul_apply_eq_comp] using LinearMap.congr_fun h x
  have cz : ∀ {a : A}, a * a = 0 → ∀ x : HPoly A m, coefOp a (coefOp a x) = 0 := fun h x => by
    rw [← mul_apply_eq_comp, ← coefOp_mul, h, show (0 : A) = (0 : ℂ) • 1 by simp, coefOp_smul,
      zero_smul, LinearMap.zero_apply]
  refine
    { Dt_Dt := z1 S.hDirac_mul_hDirac
      Dtd_Dtd := z1 S.hDiracDagger_mul_hDiracDagger
      F_F := cz (𝔊.witt_mul_self _)
      Fd_Fd := cz (𝔊.wittDagger_mul_self _)
      F_Fd := fun x => ?_
      F_Dt := op (coefOp_mul_hDirac_of_anticomm _ awd)
      Fd_Dt := op (coefOp_mul_hDirac_of_anticomm _ dwd)
      F_Dtd := op (coefOp_mul_hDiracDagger_of_anticomm _ aw)
      Fd_Dtd := op (coefOp_mul_hDiracDagger_of_anticomm _ dw)
      Dt_mem := fun hx => hDirac_mem_hPolyHom _ hx
      Dtd_mem := fun hx => hDiracDagger_mem_hPolyHom _ hx
      F_mem := fun hx => coefOp_mem_hPolyHom _ hx
      Fd_mem := fun hx => coefOp_mem_hPolyHom _ hx
      eq_bot := fun k l h => h.elim hPolyHom_eq_bot_of_neg_left hPolyHom_eq_bot_of_neg_right }
  have h := 𝔊.witt_mul_wittDagger_add (Fin.last m) (Fin.last m)
  rw [ite_eq_left rfl] at h
  rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← LinearMap.add_apply, ← coefOp_mul, ← coefOp_mul,
    ← coefOp_add, h, coefOp_one, one_apply_eq_self]

end Model

end ClassicalAnalysis
