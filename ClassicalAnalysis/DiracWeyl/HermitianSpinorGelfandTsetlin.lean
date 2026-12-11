/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.DiracWeyl.HermitianSpinorLift
public import ClassicalAnalysis.DiracWeyl.HermitianSplitting

/-!
# The Gel'fand–Tsetlin bases `g^ν_μ` of the spherical `h`-monogenics

[BDeSL15, §4, Proposition 7]: recursive use of the branching (13) (Proposition 5) through
`U(n) ⊃ U(n − 1) ⊃ ⋯ ⊃ U(1)` gives a basis of `M^{n,r}_{a,b}`, the `h`-monogenic polynomials of
bidegree `(a, b)` with values in the part `S^r` of spinor degree `r` of a spinor space:
`g^ν_μ = X^{n,r_n,r_{n−1}}_{a_n,b_n,a_{n−1},b_{n−1}} ⋯ X^{2,r_2,r_1}_{a_2,b_2,a_1,b_1} g^{r_1}_{a_1,b_1}`,
`g^0_{0,b} = z₁ᶜ^b I`, `g^1_{a,0} = z₁^a 𝔣₁† I`.

* `SGTP k r a b` — the patterns `(ν, μ)` with top `(r, a, b)` on `ℂⁿ`, `n = k + 1`, built by the
  branching: a step `(c, d, e)` (`c ≤ a`, `d ≤ b`, `r_{n−1} = r − e`, `e ∈ {0, 1}`) and a pattern
  below it, with `r = 0 ⇒ a = 0`, `r = n ⇒ b = 0`; at the bottom `(r, a, b) = (0, 0, b)` or
  `(1, a, 0)`;
* `spB 𝔊 I p` — **`g^ν_μ`**, with the embedding factors `brX`, `brXd` and the lift `hLift`;
* `spB_mem`, `spB_linearIndependent`, `spB_span` — **Proposition 7**: for a vacuum `I` with a
  projection `ρ` onto the spinors (`SpinVacuum`), the `g^ν_μ` lie in `M^{n,r}_{a,b}` with values in
  the range of `ρ`, are linearly independent and span; by induction on `n` through Proposition 5,
  `brSub` being the lift of `M^{n−1,s}_{c,d}` (`exists_hLift_eq_of_mem_brSub`).

Clifford-free. See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MvPolynomial TensorProduct

namespace ClassicalAnalysis

/-! ## Linear independence through a direct sum -/

/-- A family `T_i u_{i,j}` indexed by a sigma type is linearly independent when each `u_i` is, with
values in `P_i`, and `∑ T_i M_i = 0`, `M_i ∈ P_i`, `M_i = 0` where `κ i` is empty, forces all
`M_i = 0`. -/
theorem linearIndependent_sigma_of_map {V : Type*} [AddCommGroup V] [Module ℂ V] {ι : Type*}
    [Fintype ι] {κ : ι → Type*} (T : ι → V →ₗ[ℂ] V) (P : ι → Submodule ℂ V) (u : ∀ i, κ i → V)
    (hu : ∀ i j, u i j ∈ P i) (hli : ∀ i, LinearIndependent ℂ (u i))
    (hS : ∀ M : ι → V, (∀ i, M i ∈ P i) → (∀ i, IsEmpty (κ i) → M i = 0) →
      ∑ i, T i (M i) = 0 → ∀ i, M i = 0) :
    LinearIndependent ℂ (fun x : Σ i, κ i => T x.1 (u x.1 x.2)) := by
  classical
  rw [linearIndependent_iff']
  intro s g hs x hx
  let M : ι → V := fun i =>
    ∑ j ∈ s.preimage (Sigma.mk i) sigma_mk_injective.injOn, g ⟨i, j⟩ • u i j
  have e : ∑ y ∈ s, g y • T y.1 (u y.1 y.2) = ∑ i, T i (M i) := by
    conv_lhs => rw [← Finset.sigma_image_fst_preimage_mk s]
    rw [Finset.sum_sigma]
    refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_).trans ?_
    · exact Finset.sum_eq_zero fun j hj =>
        absurd (Finset.mem_image.2 ⟨_, Finset.mem_preimage.1 hj, rfl⟩) hi
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp only [M, map_sum, map_smul]
  have hM := hS M (fun i => Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hu i j))
    (fun i hi => Finset.sum_eq_zero fun j _ => (hi.false j).elim) (e ▸ hs)
  exact linearIndependent_iff'.1 (hli x.1) _ (fun j => g ⟨x.1, j⟩) (hM x.1) x.2
    (by rw [Finset.mem_preimage]; exact hx)

/-- `q ⊗ v = 0` with `v ≠ 0` forces `q = 0`. -/
theorem eq_zero_of_tmul_eq_zero {A : Type*} [Ring A] [Algebra ℂ A] {n : ℕ} {q : HZPoly n} {v : A}
    (hv : v ≠ 0) (h : q ⊗ₜ[ℂ] v = 0) : q = 0 := by
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : Module.Dual ℂ A, ℓ v ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hv ((Module.forall_dual_apply_eq_zero_iff ℂ v).1 hc)
  have e := congrArg (fun y => TensorProduct.rid ℂ (HZPoly n) (ℓ.lTensor _ y)) h
  simp only [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, map_zero] at e
  exact (smul_eq_zero.1 e).resolve_left hℓ

/-! ## The projection `ρ` on `A`-valued polynomials -/

section Proj

variable {A : Type*} [Ring A] [Algebra ℂ A] {n : ℕ}

private theorem commute_lTensor_coefOp {ρ : A →ₗ[ℂ] A} {a : A} (h : ∀ x, ρ (a * x) = a * ρ x) :
    Commute (ρ.lTensor (HZPoly n)) (coefOp a) := by
  rw [Commute, SemiconjBy, coefOp, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
    ← LinearMap.lTensor_comp, ← LinearMap.lTensor_comp]
  congr 1
  exact LinearMap.ext fun x => h x

end Proj

/-! ## The embedding factors commute with `ρ` -/

section Commute

variable {A : Type*} [Ring A] [Algebra ℂ A] {k : ℕ} {𝔊 : CliffordGens A (k + 1 + 1 + (k + 1 + 1))}
  {ρ : A →ₗ[ℂ] A}

open DiracWeylSystem

local notation "T𝔊" => DiracWeylSystem.restrictLast (hPolyDW 𝔊)

private theorem commute_lTensor_restrict_hz (hw : ∀ j x, ρ (𝔊.witt j * x) = 𝔊.witt j * ρ x) : Commute (ρ.lTensor (HZPoly (k + 1 + 1))) (T𝔊).hz :=
  Commute.sum_right _ _ _ fun j _ => by
    rw [restrictLast_witt_hPolyDW, restrictLast_zCoord_hPolyDW]
    exact (commute_lTensor_coefOp (hw _)).mul_right (commute_lTensor_hzPolyOp ρ _)

private theorem commute_lTensor_restrict_hzDagger
    (hwd : ∀ j x, ρ (𝔊.wittDagger j * x) = 𝔊.wittDagger j * ρ x) :
    Commute (ρ.lTensor (HZPoly (k + 1 + 1))) (T𝔊).hzDagger :=
  Commute.sum_right _ _ _ fun j _ => by
    rw [restrictLast_wittDagger_hPolyDW, restrictLast_zcCoord_hPolyDW]
    exact (commute_lTensor_coefOp (hwd _)).mul_right (commute_lTensor_hzPolyOp ρ _)

variable (hw : ∀ j x, ρ (𝔊.witt j * x) = 𝔊.witt j * ρ x)
  (hwd : ∀ j x, ρ (𝔊.wittDagger j * x) = 𝔊.wittDagger j * ρ x)
include hw hwd

theorem lTensor_brX (r a b c d : ℕ) (M : HPoly A (k + 1 + 1)) :
    ρ.lTensor (HZPoly (k + 1 + 1)) (brX 𝔊 r a b c d M) =
      brX 𝔊 r a b c d (ρ.lTensor (HZPoly (k + 1 + 1)) M) := by
  have hz := fun y => LinearMap.congr_fun (commute_lTensor_restrict_hz (𝔊 := 𝔊) hw).eq y
  have hzd := fun y => LinearMap.congr_fun (commute_lTensor_restrict_hzDagger (𝔊 := 𝔊) hwd).eq y
  have hf := fun y => LinearMap.congr_fun (commute_lTensor_coefOp (n := k + 1 + 1)
    (hwd (Fin.last (k + 1)))).eq y
  have hm := fun F y => LinearMap.congr_fun (commute_lTensor_hzPolyOp (n := k + 1 + 1) ρ
    (LinearMap.mulLeft ℂ F)).eq y
  simp only [mul_apply_eq_comp] at hz hzd hf hm
  simp only [brX_apply, map_add, map_sub, map_smul, ← hPolyDW_wittDagger] at hf ⊢
  simp only [hzMulOp, hz, hzd, hf, hm]

theorem lTensor_brXd (r a b c d : ℕ) (M : HPoly A (k + 1 + 1)) :
    ρ.lTensor (HZPoly (k + 1 + 1)) (brXd 𝔊 r a b c d M) =
      brXd 𝔊 r a b c d (ρ.lTensor (HZPoly (k + 1 + 1)) M) := by
  have hz := fun y => LinearMap.congr_fun (commute_lTensor_restrict_hz (𝔊 := 𝔊) hw).eq y
  have hzd := fun y => LinearMap.congr_fun (commute_lTensor_restrict_hzDagger (𝔊 := 𝔊) hwd).eq y
  have hf := fun y => LinearMap.congr_fun (commute_lTensor_coefOp (n := k + 1 + 1)
    (hwd (Fin.last (k + 1)))).eq y
  have hm := fun F y => LinearMap.congr_fun (commute_lTensor_hzPolyOp (n := k + 1 + 1) ρ
    (LinearMap.mulLeft ℂ F)).eq y
  simp only [mul_apply_eq_comp] at hz hzd hf hm
  simp only [brXd_apply, map_add, map_sub, map_smul, ← hPolyDW_wittDagger] at hf ⊢
  simp only [hzMulOp, hz, hzd, hf, hm]

end Commute

/-! ## The patterns -/

/-- **The Gel'fand–Tsetlin patterns `(ν, μ)`** of `M^{n,r}_{a,b}`, `n = k + 1`, by the branching:
a step `(c, d, e)`, `c ≤ a`, `d ≤ b`, `r_{n−1} = r − e`, and a pattern with top `(r − e, c, d)`,
subject to `e ≤ r`, `r = 0 ⇒ a = 0`, `r = n ⇒ b = 0`; at the bottom `r = 0, a = 0` or
`r = 1, b = 0`. -/
def SGTP : ℕ → ℕ → ℕ → ℕ → Type
  | 0, r, a, b => {_u : Unit // (r = 0 ∧ a = 0) ∨ (r = 1 ∧ b = 0)}
  | k + 1, r, a, b => Σ x : Fin (a + 1) × Fin (b + 1) × Fin 2,
      {_p : SGTP k (r - x.2.2) x.1 x.2.1 // (x.2.2 : ℕ) ≤ r ∧ (r = 0 → a = 0) ∧ (r = k + 2 → b = 0)}

/-- The patterns are finitely many. -/
@[instance_reducible]
def SGTP.fintype : ∀ k r a b, Fintype (SGTP k r a b)
  | 0, r, a, b => (inferInstance : Fintype {_u : Unit // (r = 0 ∧ a = 0) ∨ (r = 1 ∧ b = 0)})
  | k + 1, r, a, b => by
    letI := fun x : Fin (a + 1) × Fin (b + 1) × Fin 2 => SGTP.fintype k (r - x.2.2) x.1 x.2.1
    exact (inferInstance : Fintype (Σ x : Fin (a + 1) × Fin (b + 1) × Fin 2,
      {_p : SGTP k (r - x.2.2) x.1 x.2.1 // (x.2.2 : ℕ) ≤ r ∧ (r = 0 → a = 0) ∧ (r = k + 2 → b = 0)}))

instance (k r a b : ℕ) : Fintype (SGTP k r a b) := SGTP.fintype k r a b

/-- The spinor degree of a pattern is at most `n`. -/
theorem SGTP.r_le : ∀ {k r a b : ℕ}, SGTP k r a b → r ≤ k + 1
  | 0, _, _, _, ⟨_, h⟩ => by omega
  | _ + 1, _, _, _, ⟨x, p⟩ => by have := SGTP.r_le p.1; have := p.2.1; omega

/-- The rows `r_n, …, r_1` of a pattern. -/
def SGTP.rowR : ∀ {k r a b : ℕ}, SGTP k r a b → Fin (k + 1) → ℕ
  | 0, r, _, _, _ => fun _ => r
  | _ + 1, r, _, _, ⟨_, p⟩ => Fin.snoc (SGTP.rowR p.1) r

/-- The rows `a_n, …, a_1` of a pattern. -/
def SGTP.rowA : ∀ {k r a b : ℕ}, SGTP k r a b → Fin (k + 1) → ℕ
  | 0, _, a, _, _ => fun _ => a
  | _ + 1, _, a, _, ⟨_, p⟩ => Fin.snoc (SGTP.rowA p.1) a

/-- The rows `b_n, …, b_1` of a pattern. -/
def SGTP.rowB : ∀ {k r a b : ℕ}, SGTP k r a b → Fin (k + 1) → ℕ
  | 0, _, _, b, _ => fun _ => b
  | _ + 1, _, _, b, ⟨_, p⟩ => Fin.snoc (SGTP.rowB p.1) b

/-- The top step `(c, d, e)` of a pattern. -/
def SGTP.step {k r a b : ℕ} (y : SGTP (k + 1) r a b) : Fin (a + 1) × Fin (b + 1) × Fin 2 :=
  Sigma.fst (β := fun x : Fin (a + 1) × Fin (b + 1) × Fin 2 => {_p : SGTP k (r - x.2.2) x.1 x.2.1 //
    (x.2.2 : ℕ) ≤ r ∧ (r = 0 → a = 0) ∧ (r = k + 2 → b = 0)}) y

/-- The pattern below the top step. -/
def SGTP.tail {k r a b : ℕ} (y : SGTP (k + 1) r a b) :
    SGTP k (r - y.step.2.2) y.step.1 y.step.2.1 :=
  (Sigma.snd (β := fun x : Fin (a + 1) × Fin (b + 1) × Fin 2 => {_p : SGTP k (r - x.2.2) x.1 x.2.1 //
    (x.2.2 : ℕ) ≤ r ∧ (r = 0 → a = 0) ∧ (r = k + 2 → b = 0)}) y).1

/-! ## The basis `g^ν_μ` -/

section Basis

variable {A : Type*} [Ring A] [Algebra ℂ A]

/-- The embedding factor of a step: `X^{n,r,r}_{a,b,c,d}` for `e = 0`, `X^{n,r,r−1}_{a,b,c,d}` for
`e = 1`. -/
def brOp {k : ℕ} (𝔊 : CliffordGens A (k + 1 + 1 + (k + 1 + 1))) (r a b : ℕ)
    (x : Fin (a + 1) × Fin (b + 1) × Fin 2) : Module.End ℂ (HPoly A (k + 1 + 1)) :=
  if (x.2.2 : ℕ) = 0 then brX 𝔊 r a b x.1 x.2.1 else brXd 𝔊 r a b x.1 x.2.1

/-- **The basis polynomial `g^ν_μ`** of a pattern, for a vacuum `I`. -/
def spB : ∀ {k r a b : ℕ}, CliffordGens A (k + 1 + (k + 1)) → A → SGTP k r a b → HPoly A (k + 1)
  | 0, r, a, b, 𝔊, I, _ =>
    if r = 0 then (X (Fin.natAdd 1 0) ^ b : HZPoly 1) ⊗ₜ I
    else (X (Fin.castAdd 1 0) ^ a : HZPoly 1) ⊗ₜ (𝔊.wittDagger 0 * I)
  | k + 1, r, a, b, 𝔊, I, ⟨x, p⟩ => brOp 𝔊 r a b x (hLift A (k + 1) (spB (hckRestrictGens 𝔊) I p.1))

theorem spB_succ {k r a b : ℕ} (𝔊 : CliffordGens A (k + 1 + 1 + (k + 1 + 1))) (I : A)
    (x : Fin (a + 1) × Fin (b + 1) × Fin 2) (p : SGTP k (r - x.2.2) x.1 x.2.1)
    (h : (x.2.2 : ℕ) ≤ r ∧ (r = 0 → a = 0) ∧ (r = k + 2 → b = 0)) :
    spB 𝔊 I (⟨x, ⟨p, h⟩⟩ : SGTP (k + 1) r a b) =
      brOp 𝔊 r a b x (hLift A (k + 1) (spB (hckRestrictGens 𝔊) I p)) := rfl

theorem spB_eq {k r a b : ℕ} (𝔊 : CliffordGens A (k + 1 + 1 + (k + 1 + 1))) (I : A)
    (y : SGTP (k + 1) r a b) :
    spB 𝔊 I y = brOp 𝔊 r a b y.step (hLift A (k + 1) (spB (hckRestrictGens 𝔊) I y.tail)) := by
  obtain ⟨x, ⟨p, h⟩⟩ := y
  rfl

/-! ### The operators on `p ⊗ v` -/

section Tmul

variable {n : ℕ} (𝔊 : CliffordGens A (n + n))

theorem hDirac_tmul (p : HZPoly n) (v : A) :
    (hPolyDW 𝔊).hDirac (p ⊗ₜ v) = ∑ j, pderiv (Fin.castAdd n j) p ⊗ₜ (𝔊.wittDagger j * v) := by
  simp only [DiracWeylSystem.hDirac, LinearMap.sum_apply, mul_apply_eq_comp, dz_hPolyDW,
    hPolyDW_wittDagger, hzPolyOp_tmul, coefOp_tmul]
  rfl

theorem hDiracDagger_tmul (p : HZPoly n) (v : A) :
    (hPolyDW 𝔊).hDiracDagger (p ⊗ₜ v) = ∑ j, pderiv (Fin.natAdd n j) p ⊗ₜ (𝔊.witt j * v) := by
  simp only [DiracWeylSystem.hDiracDagger, LinearMap.sum_apply, mul_apply_eq_comp, dzc_hPolyDW,
    hPolyDW_witt, hzPolyOp_tmul, coefOp_tmul]
  rfl

theorem spinEuler_tmul (p : HZPoly n) (v : A) :
    (hPolyDW 𝔊).spinEuler (p ⊗ₜ v) = p ⊗ₜ (𝔊.spinElt * v) := by
  rw [spinEuler_hPolyDW, coefOp_tmul]

variable {𝔊}

theorem mem_hMonSpin_iff_r' {a b r : ℕ} {G : HPoly A n} :
    G ∈ hMonSpin 𝔊 a b ((n : ℤ) - r) ↔ G ∈ hPolyHom A n a b ∧
      (hPolyDW 𝔊).spinEuler G = (r : ℂ) • G ∧ (hPolyDW 𝔊).hDirac G = 0 ∧
        (hPolyDW 𝔊).hDiracDagger G = 0 := by
  rw [mem_hMonSpin, mem_hPolySpin]
  push_cast
  rw [sub_sub_cancel, and_assoc]

end Tmul

/-! ### `g^ν_μ ∈ M^{n,r}_{a,b}` -/

private theorem coefOp_lTensor (a : A) (f : A →ₗ[ℂ] A) {n : ℕ} (y : HPoly A n) :
    coefOp a (f.lTensor (HZPoly n) y) = (LinearMap.mulLeft ℂ a ∘ₗ f).lTensor (HZPoly n) y := by
  rw [coefOp, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp]

private theorem lTensor_lTensor (f g : A →ₗ[ℂ] A) {n : ℕ} (y : HPoly A n) :
    f.lTensor (HZPoly n) (g.lTensor (HZPoly n) y) = (f ∘ₗ g).lTensor (HZPoly n) y := by
  rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp]

/-- The base `n = 1`: `z₁ᶜ^b I ∈ M^{1,0}_{0,b}` and `z₁^a 𝔣₁† I ∈ M^{1,1}_{a,0}`. -/
theorem spB_zero_mem {r a b : ℕ} {𝔊 : CliffordGens A (0 + 1 + (0 + 1))} {I : A} {ρ : A →ₗ[ℂ] A}
    (hV : SpinVacuum 𝔊 I ρ) (p : SGTP 0 r a b) :
    spB 𝔊 I p ∈ hMonSpin 𝔊 a b (((0 + 1 : ℕ) : ℤ) - r) ∧
      ρ.lTensor _ (spB 𝔊 I p) = spB 𝔊 I p := by
  obtain ⟨_, h⟩ := p
  have hI := hV.witt_I 0
  have hff : 𝔊.witt 0 * 𝔊.wittDagger 0 = 1 - 𝔊.wittDagger 0 * 𝔊.witt 0 := by
    have := 𝔊.witt_mul_wittDagger_add 0 0
    rw [ite_eq_left rfl] at this
    exact eq_sub_of_add_eq this
  have hspin : 𝔊.spinElt = 𝔊.wittDagger 0 * 𝔊.witt 0 := by
    simp [CliffordGens.spinElt]
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp only [spB, ite_true]
    refine ⟨mem_hMonSpin_iff_r'.2 ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · rw [X_pow_eq_monomial]
      exact monomial_tmul_mem_hPolyHom (by rw [degZ_single_natAdd])
        (by rw [degZc_single_natAdd]) 1 I
    · rw [spinEuler_tmul, hspin, mul_assoc, hI, mul_zero, tmul_zero, Nat.cast_zero, zero_smul]
    · rw [hDirac_tmul, Fin.sum_univ_one, Derivation.leibniz_pow, pderiv_X_of_ne (by decide),
        smul_zero, smul_zero, zero_tmul]
    · rw [hDiracDagger_tmul, Fin.sum_univ_one, hI, tmul_zero]
    · rw [LinearMap.lTensor_tmul, hV.ρ_I]
  · simp only [spB, one_ne_zero, ite_false]
    refine ⟨mem_hMonSpin_iff_r'.2 ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · rw [X_pow_eq_monomial]
      exact monomial_tmul_mem_hPolyHom (by rw [degZ_single_castAdd])
        (by rw [degZc_single_castAdd]) 1 _
    · rw [spinEuler_tmul, hspin, mul_assoc, ← mul_assoc (𝔊.witt 0), hff, sub_mul, one_mul,
        mul_assoc, hI, mul_zero, sub_zero, Nat.cast_one, one_smul]
    · rw [hDirac_tmul, Fin.sum_univ_one, ← mul_assoc, 𝔊.wittDagger_mul_self, zero_mul, tmul_zero]
    · rw [hDiracDagger_tmul, Fin.sum_univ_one, Derivation.leibniz_pow, pderiv_X_of_ne (by decide),
        smul_zero, smul_zero, zero_tmul]
    · rw [LinearMap.lTensor_tmul, hV.ρ_wittDagger, hV.ρ_I]

/-- The values of a `ρ'`-fixed polynomial, `ρ' = 𝔣_n𝔣_n† ρ`, are killed by `𝔣_n` and fixed by `ρ`. -/
theorem restrictProj_fixed {m : ℕ} {𝔊 : CliffordGens A (m + 1 + (m + 1))} {I : A} {ρ : A →ₗ[ℂ] A}
    (hV : SpinVacuum 𝔊 I ρ) {n : ℕ} {y : HPoly A n}
    (hy : (restrictProj 𝔊 ρ).lTensor (HZPoly n) y = y) :
    coefOp (𝔊.witt (Fin.last m)) y = 0 ∧ ρ.lTensor (HZPoly n) y = y := by
  constructor
  · rw [← hy, coefOp_lTensor]
    have : LinearMap.mulLeft ℂ (𝔊.witt (Fin.last m)) ∘ₗ restrictProj 𝔊 ρ = 0 := by
      ext x
      simp [restrictProj, ← mul_assoc, witt_last_mul_lastKer]
    rw [this, LinearMap.lTensor_zero, LinearMap.zero_apply]
  · rw [← hy, lTensor_lTensor]
    congr 2
    ext x
    simp only [restrictProj, LinearMap.comp_apply, LinearMap.mulLeft_apply, lastKer, mul_assoc,
      hV.ρ_witt, hV.ρ_wittDagger, hV.ρ_idem]

private theorem brOp_lTensor {k : ℕ} {𝔊 : CliffordGens A (k + 1 + 1 + (k + 1 + 1))} {I : A}
    {ρ : A →ₗ[ℂ] A} (hV : SpinVacuum 𝔊 I ρ) (r a b : ℕ) (x : Fin (a + 1) × Fin (b + 1) × Fin 2)
    (M : HPoly A (k + 1 + 1)) :
    ρ.lTensor _ (brOp 𝔊 r a b x M) = brOp 𝔊 r a b x (ρ.lTensor _ M) := by
  unfold brOp
  split_ifs
  · exact lTensor_brX hV.ρ_witt hV.ρ_wittDagger _ _ _ _ _ M
  · exact lTensor_brXd hV.ρ_witt hV.ρ_wittDagger _ _ _ _ _ M

/-- **`g^ν_μ ∈ M^{n,r}_{a,b}`**, with values in the range of `ρ`. -/
theorem spB_mem : ∀ {k r a b : ℕ} {𝔊 : CliffordGens A (k + 1 + (k + 1))} {I : A}
    {ρ : A →ₗ[ℂ] A} (_ : SpinVacuum 𝔊 I ρ) (p : SGTP k r a b),
    spB 𝔊 I p ∈ hMonSpin 𝔊 a b (((k + 1 : ℕ) : ℤ) - r) ∧
      ρ.lTensor _ (spB 𝔊 I p) = spB 𝔊 I p
  | 0, _, _, _, _, _, _, hV, p => spB_zero_mem hV p
  | k + 1, r, a, b, 𝔊, I, ρ, hV, ⟨x, ⟨p, h⟩⟩ => by
    obtain ⟨hmem, hfix⟩ := spB_mem hV.restrict p
    obtain ⟨hw, hρ⟩ := restrictProj_fixed hV hfix
    have hM := hLift_mem_brSub hmem hw
    have hrle : r ≤ k + 2 := by
      have := SGTP.r_le p; have := x.2.2.2; have := h.1; omega
    have hc : (x.1 : ℕ) ≤ a := Nat.lt_succ_iff.1 x.1.2
    have hd : (x.2.1 : ℕ) ≤ b := Nat.lt_succ_iff.1 x.2.1.2
    rw [spB_succ]
    refine ⟨?_, by rw [brOp_lTensor hV, ← hLift_lTensor, hρ]⟩
    generalize hLift A (k + 1) (spB (hckRestrictGens 𝔊) I p) = M at hM ⊢
    unfold brOp
    split_ifs with he
    · rw [he, Nat.sub_zero] at hM
      rcases Nat.eq_zero_or_pos r with rfl | hr
      · obtain rfl := h.2.1 rfl
        have hc0 : (x.1 : ℕ) = 0 := by omega
        rw [hc0] at hM ⊢
        exact brX_zero_mem hM
      · exact brX_mem (natCast_add_ne_zero' ((x.1 : ℕ) + (r - 1)) (by push_cast [hr]; ring) rfl) hM
    · have he1 : (x.2.2 : ℕ) = 1 := by have := x.2.2.2; omega
      rw [he1] at hM h
      obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
      rw [Nat.add_sub_cancel] at hM
      rcases eq_or_lt_of_le hrle with hr | hr
      · obtain rfl : s = k + 1 := by omega
        obtain rfl := h.2.2 rfl
        have hd0 : (x.2.1 : ℕ) = 0 := by omega
        rw [hd0] at hM ⊢
        exact brXd_top_mem hM
      · exact brXd_mem (natCast_add_ne_zero' ((x.2.1 : ℕ) + (k - s)) (by
          push_cast [Nat.cast_sub (show s ≤ k by omega)]; ring) rfl) hM

/-! ### The `g^ν_μ` are linearly independent -/

/-- A function on the steps `(c, d, e)`, extended by `0` to `ℕ × ℕ`. -/
def extN {V : Type*} [Zero V] {a b : ℕ} (M : Fin (a + 1) × Fin (b + 1) × Fin 2 → V) (e : Fin 2)
    (c d : ℕ) : V :=
  if h : c < a + 1 ∧ d < b + 1 then M (⟨c, h.1⟩, ⟨d, h.2⟩, e) else 0

private theorem extN_apply {V : Type*} [Zero V] {a b : ℕ} (M : Fin (a + 1) × Fin (b + 1) × Fin 2 → V)
    (x : Fin (a + 1) × Fin (b + 1) × Fin 2) : extN M x.2.2 x.1 x.2.1 = M x := by
  rw [extN, dite_eq_left ⟨x.1.2, x.2.1.2⟩]

theorem sum_brOp {k : ℕ} (𝔊 : CliffordGens A (k + 1 + 1 + (k + 1 + 1))) (r a b : ℕ)
    (M : Fin (a + 1) × Fin (b + 1) × Fin 2 → HPoly A (k + 1 + 1)) :
    ∑ x, brOp 𝔊 r a b x (M x) = ∑ c ∈ Finset.range (a + 1), ∑ d ∈ Finset.range (b + 1),
      (brX 𝔊 r a b c d (extN M 0 c d) + brXd 𝔊 r a b c d (extN M 1 c d)) := by
  rw [Fintype.sum_prod_type, Finset.sum_range]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Fintype.sum_prod_type, Finset.sum_range]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Fin.sum_univ_two, extN, extN, dite_eq_left ⟨c.2, d.2⟩, dite_eq_left ⟨c.2, d.2⟩]
  simp [brOp]

theorem spB_zero_ne_zero {r a b : ℕ} {𝔊 : CliffordGens A (0 + 1 + (0 + 1))} {I : A}
    {ρ : A →ₗ[ℂ] A} (hV : SpinVacuum 𝔊 I ρ) (p : SGTP 0 r a b) : spB 𝔊 I p ≠ 0 := by
  obtain ⟨_, h⟩ := p
  have hff : 𝔊.witt 0 * 𝔊.wittDagger 0 = 1 - 𝔊.wittDagger 0 * 𝔊.witt 0 := by
    have := 𝔊.witt_mul_wittDagger_add 0 0
    rw [ite_eq_left rfl] at this
    exact eq_sub_of_add_eq this
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp only [spB, ite_true]
    exact fun h0 => pow_ne_zero _ (X_ne_zero _) (eq_zero_of_tmul_eq_zero hV.I_ne h0)
  · simp only [spB, one_ne_zero, ite_false]
    refine fun h0 => pow_ne_zero _ (X_ne_zero _) (eq_zero_of_tmul_eq_zero (fun h1 => hV.I_ne ?_) h0)
    have := congrArg (𝔊.witt 0 * ·) h1
    simp only [mul_zero] at this
    rwa [← mul_assoc, hff, sub_mul, one_mul, mul_assoc, hV.witt_I, mul_zero, sub_zero] at this

/-- **The `g^ν_μ` are linearly independent**, by Proposition 5's directness. -/
theorem spB_linearIndependent : ∀ {k r a b : ℕ} {𝔊 : CliffordGens A (k + 1 + (k + 1))} {I : A}
    {ρ : A →ₗ[ℂ] A} (_ : SpinVacuum 𝔊 I ρ),
    LinearIndependent ℂ (fun p : SGTP k r a b => spB 𝔊 I p)
  | 0, r, a, b, _, _, _, hV => by
    have : Subsingleton (SGTP 0 r a b) :=
      inferInstanceAs (Subsingleton {_u : Unit // (r = 0 ∧ a = 0) ∨ (r = 1 ∧ b = 0)})
    exact (linearIndependent_subsingleton_index_iff _).2 (spB_zero_ne_zero hV)
  | k + 1, r, a, b, 𝔊, I, ρ, hV => by
    have hu : ∀ (x : Fin (a + 1) × Fin (b + 1) × Fin 2)
        (q : {_p : SGTP k (r - x.2.2) x.1 x.2.1 //
          (x.2.2 : ℕ) ≤ r ∧ (r = 0 → a = 0) ∧ (r = k + 2 → b = 0)}),
        hLift A (k + 1) (spB (hckRestrictGens 𝔊) I q.1) ∈ brSub 𝔊 x.1 x.2.1 (r - x.2.2) :=
      fun x q => by
        obtain ⟨hmem, hfix⟩ := spB_mem hV.restrict q.1
        exact hLift_mem_brSub hmem (restrictProj_fixed hV hfix).1
    have hli : ∀ x : Fin (a + 1) × Fin (b + 1) × Fin 2, LinearIndependent ℂ
        (fun q : {_p : SGTP k (r - x.2.2) x.1 x.2.1 //
          (x.2.2 : ℕ) ≤ r ∧ (r = 0 → a = 0) ∧ (r = k + 2 → b = 0)} =>
          hLift A (k + 1) (spB (hckRestrictGens 𝔊) I q.1)) := fun x =>
      ((spB_linearIndependent hV.restrict).comp _ Subtype.val_injective).map'
        (hLift A (k + 1)) (LinearMap.ker_eq_bot.2 hLift_injective)
    have key : LinearIndependent ℂ (fun y : SGTP (k + 1) r a b =>
        brOp 𝔊 r a b y.step (hLift A (k + 1) (spB (hckRestrictGens 𝔊) I y.tail))) := by
      refine linearIndependent_sigma_of_map (κ := fun x : Fin (a + 1) × Fin (b + 1) × Fin 2 =>
          {_p : SGTP k (r - x.2.2) x.1 x.2.1 //
            (x.2.2 : ℕ) ≤ r ∧ (r = 0 → a = 0) ∧ (r = k + 2 → b = 0)})
        (brOp 𝔊 r a b) (fun x => brSub 𝔊 x.1 x.2.1 (r - x.2.2))
        (fun x q => hLift A (k + 1) (spB (hckRestrictGens 𝔊) I q.1)) hu hli fun M hM hE hsum => ?_
      have hE2 : ∀ x : Fin (a + 1) × Fin (b + 1) × Fin 2,
          ¬ ((x.2.2 : ℕ) ≤ r ∧ (r = 0 → a = 0) ∧ (r = k + 2 → b = 0)) → M x = 0 :=
        fun x hx => hE x ⟨fun q => hx q.2⟩
      have hE3 : ∀ x : Fin (a + 1) × Fin (b + 1) × Fin 2, k + 1 < r - x.2.2 → M x = 0 :=
        fun x hx => hE x ⟨fun q => absurd (SGTP.r_le q.1) (by omega)⟩
      have he : ∀ x : Fin (a + 1) × Fin (b + 1) × Fin 2, (x.2.2 : ℕ) = 0 ∨ (x.2.2 : ℕ) = 1 :=
        fun x => by have := x.2.2.2; omega
      rw [sum_brOp] at hsum
      intro x
      rcases Nat.eq_zero_or_pos r with rfl | hr0
      · -- `r = 0`
        rcases (he x) with hx | hx
        · by_cases ha : a = 0
          · subst ha
            have hz := brX_zero_independent (fun d => extN M 0 0 d)
              (fun d => by
                unfold extN; split_ifs with h
                · simpa using hM (⟨0, h.1⟩, ⟨d, h.2⟩, 0)
                · exact zero_mem _) b
              (by
                rw [Finset.sum_range_one] at hsum
                rw [← hsum]
                refine Finset.sum_congr rfl fun d _ => ?_
                have h1 : extN M 1 0 d = 0 := by
                  unfold extN; split_ifs with h
                  · exact hE2 _ (by simp)
                  · rfl
                rw [h1, map_zero, add_zero])
            have hx0 : (x.1 : ℕ) = 0 := by have := x.1.2; omega
            rw [← extN_apply M x, show x.2.2 = 0 from Fin.ext hx, hx0]
            exact hz x.2.1 (Nat.lt_succ_iff.1 x.2.1.2)
          · exact hE2 x (by simp [ha])
        · exact hE2 x (by simp [hx])
      rcases lt_trichotomy r (k + 2) with hr | rfl | hr
      · -- `0 < r < n`
        obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
        have hz := brX_independent (k := k) (s := s) (fun c d => extN M 0 c d) (fun c d => extN M 1 c d)
          (fun c d => by
            unfold extN; split_ifs with h
            · simpa using hM (⟨c, h.1⟩, ⟨d, h.2⟩, 0)
            · exact zero_mem _)
          (fun c d => by
            unfold extN; split_ifs with h
            · simpa using hM (⟨c, h.1⟩, ⟨d, h.2⟩, 1)
            · exact zero_mem _) a b hsum x.1 (Nat.lt_succ_iff.1 x.1.2) x.2.1 (Nat.lt_succ_iff.1 x.2.1.2)
        rcases he x with hx | hx
        · have := hz.1
          rwa [show (0 : Fin 2) = x.2.2 from Fin.ext hx.symm, extN_apply] at this
        · have := hz.2
          rwa [show (1 : Fin 2) = x.2.2 from Fin.ext hx.symm, extN_apply] at this
      · -- `r = n`
        rcases he x with hx | hx
        · exact hE3 x (by omega)
        by_cases hb : b = 0
        · subst hb
          have hz := brXd_top_independent (fun c => extN M 1 c 0)
            (fun c => by
              unfold extN; split_ifs with h
              · simpa using hM (⟨c, h.1⟩, ⟨0, h.2⟩, 1)
              · exact zero_mem _) a
            (by
              rw [← hsum]
              refine Finset.sum_congr rfl fun c _ => ?_
              rw [Finset.sum_range_one]
              have h0 : extN M 0 c 0 = 0 := by
                unfold extN; split_ifs with h
                · exact hE3 _ (by simp)
                · rfl
              rw [h0, map_zero, zero_add])
          have hx0 : (x.2.1 : ℕ) = 0 := by have := x.2.1.2; omega
          rw [← extN_apply M x, show x.2.2 = 1 from Fin.ext hx, hx0]
          exact hz x.1 (Nat.lt_succ_iff.1 x.1.2)
        · exact hE2 x (by simp [hb])
      · -- `r > n`
        exact hE3 x (by have := x.2.2.2; omega)
    rw [show (fun p : SGTP (k + 1) r a b => spB 𝔊 I p) = _ from funext (spB_eq 𝔊 I)]
    exact key

/-! ### The `g^ν_μ` span -/

/-- **`M^{n,0}_{a,b} = 0` for `a ≠ 0`**: spinor degree `0` kills the values by every `𝔣ⱼ`, and then
`∂_z G = 0` forces `∂_{zⱼ} G = 0`. -/
theorem eq_zero_of_mem_hMonSpin_zero {n a b : ℕ} {𝔊 : CliffordGens A (n + n)} {G : HPoly A n}
    (hG : G ∈ hMonSpin 𝔊 a b ((n : ℤ) - (0 : ℕ))) (ha : a ≠ 0) : G = 0 := by
  set S := hPolyDW 𝔊
  obtain ⟨hH, hβ, hD, -⟩ := mem_hMonSpin_iff_r'.1 hG
  rw [Nat.cast_zero, zero_smul] at hβ
  have hw : ∀ l, S.witt l G = 0 := fun l => S.eq_zero_of_spinEuler_eq_smul (c := -1)
    (by rw [S.spinEuler_witt_apply_of_eigen l (c := 0) (by rw [hβ, zero_smul])]; simp)
    fun i _ h => by
      have : ((i : ℕ) : ℝ) = -1 := by exact_mod_cast congrArg Complex.re h.symm
      linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
  have hdz : ∀ l, S.dz l G = 0 := fun l => by
    have e : S.hDirac G = ∑ j, S.wittDagger j (S.dz j G) := by
      simp [DiracWeylSystem.hDirac, LinearMap.sum_apply, mul_apply_eq_comp]
    have := S.witt_sum_wittDagger_apply l (G := fun j => S.dz j G)
      (fun j l' => by rw [S.witt_dz_apply, hw, map_zero])
    rw [← e, hD, map_zero] at this
    exact this.symm
  have hE := hEuler_hPolyDW_of_mem 𝔊 hH
  have hE0 : S.hEuler G = 0 := by
    simp [DiracWeylSystem.hEuler, LinearMap.sum_apply, mul_apply_eq_comp, hdz]
  rw [hE0] at hE
  exact (smul_eq_zero.1 hE.symm).resolve_left (by exact_mod_cast ha)

/-- **`M^{n,n}_{a,b} = 0` for `b ≠ 0`**. -/
theorem eq_zero_of_mem_hMonSpin_top {n a b : ℕ} {𝔊 : CliffordGens A (n + n)} {G : HPoly A n}
    (hG : G ∈ hMonSpin 𝔊 a b ((n : ℤ) - (n : ℕ))) (hb : b ≠ 0) : G = 0 := by
  set S := hPolyDW 𝔊
  obtain ⟨hH, hβ, -, hDd⟩ := mem_hMonSpin_iff_r'.1 hG
  have hw : ∀ l, S.wittDagger l G = 0 := fun l => S.eq_zero_of_spinEuler_eq_smul
    (S.spinEuler_wittDagger_apply_of_eigen l hβ) fun i hi h => by
      have hi' := Finset.mem_range.1 hi
      have : ((n + 1 : ℕ) : ℂ) = (i : ℂ) := by push_cast; exact h
      have := Nat.cast_injective this
      omega
  have hdzc : ∀ l, S.dzc l G = 0 := fun l => by
    have e : S.hDiracDagger G = ∑ j, S.witt j (S.dzc j G) := by
      simp [DiracWeylSystem.hDiracDagger, LinearMap.sum_apply, mul_apply_eq_comp]
    have := S.wittDagger_sum_witt_apply l (G := fun j => S.dzc j G)
      (fun j l' => by
        have := LinearMap.congr_fun (S.wittDagger_commute_dzc l' j) G
        simp only [mul_apply_eq_comp] at this
        rw [this, hw, map_zero])
    rw [← e, hDd, map_zero] at this
    exact this.symm
  have hE := hEulerDagger_hPolyDW_of_mem 𝔊 hH
  have hE0 : S.hEulerDagger G = 0 := by
    simp [DiracWeylSystem.hEulerDagger, LinearMap.sum_apply, mul_apply_eq_comp, hdzc]
  rw [hE0] at hE
  exact (smul_eq_zero.1 hE.symm).resolve_left (by exact_mod_cast hb)

/-- `ρ` keeps `M^{n−1,s}_{c,d}` inside `ℂ[z, zᶜ] ⊗ A`. -/
theorem lTensor_mem_brSub {k : ℕ} {𝔊 : CliffordGens A (k + 1 + 1 + (k + 1 + 1))} {I : A}
    {ρ : A →ₗ[ℂ] A} (hV : SpinVacuum 𝔊 I ρ) {c d s : ℕ} {M : HPoly A (k + 1 + 1)}
    (hM : M ∈ brSub 𝔊 c d s) : ρ.lTensor _ M ∈ brSub 𝔊 c d s := by
  obtain ⟨hH, hdz, hdzc, hf, hD, hDd, hβ⟩ := mem_brSub.1 hM
  have cw : ∀ j y, ρ.lTensor _ ((hPolyDW 𝔊).witt j y) = (hPolyDW 𝔊).witt j (ρ.lTensor _ y) :=
    fun j y => by
      rw [hPolyDW_witt]
      exact LinearMap.congr_fun (commute_lTensor_coefOp (n := k + 1 + 1) (hV.ρ_witt j)).eq y
  have cwd : ∀ j y, ρ.lTensor _ ((hPolyDW 𝔊).wittDagger j y) =
      (hPolyDW 𝔊).wittDagger j (ρ.lTensor _ y) := fun j y => by
    rw [hPolyDW_wittDagger]
    exact LinearMap.congr_fun (commute_lTensor_coefOp (n := k + 1 + 1) (hV.ρ_wittDagger j)).eq y
  have cz : ∀ j y, ρ.lTensor _ ((hPolyDW 𝔊).dz j y) = (hPolyDW 𝔊).dz j (ρ.lTensor _ y) :=
    fun j y => by
      rw [dz_hPolyDW]; exact LinearMap.congr_fun (commute_lTensor_hzPolyOp ρ _).eq y
  have czc : ∀ j y, ρ.lTensor _ ((hPolyDW 𝔊).dzc j y) = (hPolyDW 𝔊).dzc j (ρ.lTensor _ y) :=
    fun j y => by
      rw [dzc_hPolyDW]; exact LinearMap.congr_fun (commute_lTensor_hzPolyOp ρ _).eq y
  refine mem_brSub.2 ⟨lTensor_mem_hPolyHom ρ hH, by rw [← cz, hdz, map_zero],
    by rw [← czc, hdzc, map_zero], by rw [← cw, hf, map_zero], ?_, ?_, ?_⟩
  · have e : ∀ y, ρ.lTensor _ ((DiracWeylSystem.restrictLast (hPolyDW 𝔊)).hDirac y) =
        (DiracWeylSystem.restrictLast (hPolyDW 𝔊)).hDirac (ρ.lTensor _ y) := fun y => by
      simp only [DiracWeylSystem.hDirac, LinearMap.sum_apply, mul_apply_eq_comp, map_sum,
        DiracWeylSystem.restrictLast_wittDagger, DiracWeylSystem.restrictLast_dz, cz, cwd]
    rw [← e, hD, map_zero]
  · have e : ∀ y, ρ.lTensor _ ((DiracWeylSystem.restrictLast (hPolyDW 𝔊)).hDiracDagger y) =
        (DiracWeylSystem.restrictLast (hPolyDW 𝔊)).hDiracDagger (ρ.lTensor _ y) := fun y => by
      simp only [DiracWeylSystem.hDiracDagger, LinearMap.sum_apply, mul_apply_eq_comp, map_sum,
        DiracWeylSystem.restrictLast_witt, DiracWeylSystem.restrictLast_dzc, czc, cw]
    rw [← e, hDd, map_zero]
  · have e : ∀ y, ρ.lTensor _ ((DiracWeylSystem.restrictLast (hPolyDW 𝔊)).spinEuler y) =
        (DiracWeylSystem.restrictLast (hPolyDW 𝔊)).spinEuler (ρ.lTensor _ y) := fun y => by
      simp only [DiracWeylSystem.spinEuler, LinearMap.sum_apply, mul_apply_eq_comp, map_sum,
        DiracWeylSystem.restrictLast_witt, DiracWeylSystem.restrictLast_wittDagger, cw, cwd]
    rw [← e, hβ, map_smul]

/-- A polynomial with values in the range of `ρ` killed by every `𝔣ⱼ`, one Witt pair: `G = p ⊗ I`. -/
theorem exists_eq_tmul_vacuum {𝔊 : CliffordGens A (0 + 1 + (0 + 1))} {I : A} {ρ : A →ₗ[ℂ] A}
    (hV : SpinVacuum 𝔊 I ρ) {G : HPoly A 1} (hw : coefOp (𝔊.witt 0) G = 0)
    (hρ : ρ.lTensor _ G = G) : ∃ p : HZPoly 1, G = p ⊗ₜ I := by
  set f : A →ₗ[ℂ] A × A := (LinearMap.mulLeft ℂ (𝔊.witt 0)).prod (ρ - LinearMap.id)
  have hex := Module.Flat.lTensor_exact (HZPoly 1) (LinearMap.exact_subtype_ker_map f)
  obtain ⟨y, rfl⟩ : G ∈ Set.range ((LinearMap.ker f).subtype.lTensor (HZPoly 1)) := by
    refine (hex G).1 ?_
    apply (TensorProduct.prodRight ℂ ℂ (HZPoly 1) A A).injective
    rw [map_zero]
    have e : ∀ z : HPoly A 1, TensorProduct.prodRight ℂ ℂ (HZPoly 1) A A (f.lTensor _ z) =
        (coefOp (𝔊.witt 0) z, ρ.lTensor _ z - z) := by
      intro z
      induction z using TensorProduct.inductionOn with
      | tmul p a => simp [f, coefOp_tmul, tmul_sub]
      | add u v hu hv => rw [map_add, map_add, hu, hv, map_add, map_add, Prod.mk_add_mk]; abel_nf
    rw [e, hw, hρ, sub_self, Prod.mk_zero_zero]
  clear hw hρ
  induction y using TensorProduct.inductionOn with
  | tmul p v =>
    obtain ⟨v, hv⟩ := v
    have h0 := LinearMap.mem_ker.1 hv
    have h1 : 𝔊.witt 0 * v = 0 := congrArg Prod.fst h0
    have h2 : ρ v = v := sub_eq_zero.1 (congrArg Prod.snd h0)
    obtain ⟨c, hc⟩ := hV.vac v fun j => by
      rw [Fin.fin_one_eq_zero j, h2]; exact h1
    refine ⟨c • p, ?_⟩
    change p ⊗ₜ v = _
    rw [← h2, hc, tmul_smul, smul_tmul']
  | add u v hu hv =>
    obtain ⟨p, hp⟩ := hu
    obtain ⟨q, hq⟩ := hv
    exact ⟨p + q, by rw [map_add, hp, hq, add_tmul]⟩

/-- A scalar polynomial of bidegree `(a, b)` on `ℂ` is a multiple of `z₁^a z₁ᶜ^b`. -/
theorem eq_smul_of_mem_hzBihom_one {a b : ℕ} {p : HZPoly 1} (hp : p ∈ hzBihom 1 a b) :
    ∃ c : ℂ, p = c • (X (Fin.castAdd 1 0) ^ a * X (Fin.natAdd 1 0) ^ b) := by
  classical
  set μ0 : Fin (1 + 1) →₀ ℕ := Finsupp.single (Fin.castAdd 1 0) a + Finsupp.single (Fin.natAdd 1 0) b
  have hsupp : ∀ μ ∈ p.support, μ = μ0 := fun μ hμ => by
    obtain ⟨h1, h2⟩ := mem_hzBihom_iff.1 hp μ hμ
    simp only [degZ, degZc, Fin.sum_univ_one] at h1 h2
    ext v
    fin_cases v
    · simp [μ0, ← h1]
    · simp [μ0, ← h2]
  refine ⟨p.coeff μ0, ?_⟩
  rw [p.as_sum, Finset.sum_subset (s₂ := {μ0}) (fun μ hμ => Finset.mem_singleton.2 (hsupp μ hμ))
    (fun μ hμ hμ' => by
      rw [Finset.mem_singleton.1 hμ] at hμ' ⊢
      rw [notMem_support_iff.1 hμ', monomial_zero]), Finset.sum_singleton]
  simp only [μ0, X_pow_eq_monomial, monomial_mul_monomial, smul_monomial, smul_eq_mul, mul_one]
  congr 1
  simp

theorem mem_hzBihom_of_tmul {n a b : ℕ} {p : HZPoly n} {v : A} (hv : v ≠ 0)
    (h : p ⊗ₜ[ℂ] v ∈ hPolyHom A n a b) : p ∈ hzBihom n a b := by
  have e := rTensor_hzBihomProj_of_mem h
  rw [LinearMap.rTensor_tmul, ← sub_eq_zero, ← sub_tmul] at e
  rw [← sub_eq_zero.1 (eq_zero_of_tmul_eq_zero hv e)]
  exact hzBihomProj_mem a b p

/-- **The base `n = 1`**: `M^{1,0}_{0,b}` is spanned by `z₁ᶜ^b I`, `M^{1,1}_{a,0}` by
`z₁^a 𝔣₁† I`, the others vanish. -/
theorem spB_zero_span {r a b : ℕ} {𝔊 : CliffordGens A (0 + 1 + (0 + 1))} {I : A}
    {ρ : A →ₗ[ℂ] A} (hV : SpinVacuum 𝔊 I ρ) {G : HPoly A (0 + 1)}
    (hG : G ∈ hMonSpin 𝔊 a b (((0 + 1 : ℕ) : ℤ) - r)) (hρ : ρ.lTensor _ G = G) :
    G ∈ Submodule.span ℂ (Set.range fun p : SGTP 0 r a b => spB 𝔊 I p) := by
  obtain ⟨hH, hβ, hD, hDd⟩ := mem_hMonSpin_iff_r'.1 hG
  have hff : 𝔊.witt 0 * 𝔊.wittDagger 0 = 1 - 𝔊.wittDagger 0 * 𝔊.witt 0 := by
    have := 𝔊.witt_mul_wittDagger_add 0 0
    rw [ite_eq_left rfl] at this
    exact eq_sub_of_add_eq this
  have hspin : (hPolyDW 𝔊).spinEuler = coefOp (𝔊.wittDagger 0 * 𝔊.witt 0) := by
    rw [spinEuler_hPolyDW]; congr 1; simp [CliffordGens.spinElt]
  have hfI : 𝔊.witt 0 * (𝔊.wittDagger 0 * I) = I := by
    rw [← mul_assoc, hff, sub_mul, one_mul, mul_assoc, hV.witt_I, mul_zero, sub_zero]
  have hfdI : 𝔊.wittDagger 0 * I ≠ 0 := fun h => hV.I_ne (by rw [← hfI, h, mul_zero])
  have hE := hEuler_hPolyDW_of_mem 𝔊 hH
  have hEd := hEulerDagger_hPolyDW_of_mem 𝔊 hH
  have hρc : ∀ x : A, ∀ y : HPoly A 1, (∀ z, ρ (x * z) = x * ρ z) →
      ρ.lTensor _ (coefOp x y) = coefOp x (ρ.lTensor _ y) := fun x y h =>
    LinearMap.congr_fun (commute_lTensor_coefOp (n := 1) h).eq y
  rcases Nat.lt_or_ge r 2 with hr | hr
  · interval_cases r
    · -- `r = 0`
      rw [Nat.cast_zero, zero_smul, hspin, coefOp_mul] at hβ
      have hw : coefOp (𝔊.witt 0) G = 0 := by
        have e : 𝔊.witt 0 = 𝔊.witt 0 * (𝔊.wittDagger 0 * 𝔊.witt 0) := by
          rw [← mul_assoc, hff, sub_mul, one_mul, mul_assoc, 𝔊.witt_mul_self, mul_zero, sub_zero]
        have e' : coefOp (n := 0 + 1) (𝔊.witt 0) G =
            coefOp (𝔊.witt 0 * (𝔊.wittDagger 0 * 𝔊.witt 0)) G := by rw [← e]
        rw [e', coefOp_mul, mul_apply_eq_comp, coefOp_mul, hβ, map_zero]
      obtain ⟨p, rfl⟩ := exists_eq_tmul_vacuum hV hw hρ
      have hdz : pderiv (Fin.castAdd 1 0) p = 0 := by
        rw [hDirac_tmul, Fin.sum_univ_one] at hD
        exact eq_zero_of_tmul_eq_zero hfdI hD
      have hE0 : (hPolyDW 𝔊).hEuler (p ⊗ₜ I) = 0 := by
        simp [DiracWeylSystem.hEuler, mul_apply_eq_comp, dz_hPolyDW,
          hzPolyOp_tmul, zVarDer, show pderiv (0 : Fin (1 + 1)) p = 0 from hdz]
      rw [hE0] at hE
      by_cases ha : a = 0
      · subst ha
        obtain ⟨c, rfl⟩ := eq_smul_of_mem_hzBihom_one (mem_hzBihom_of_tmul hV.I_ne hH)
        rw [pow_zero, one_mul, ← smul_tmul']
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨(), Or.inl ⟨rfl, rfl⟩⟩, rfl⟩)
      · rw [(smul_eq_zero.1 hE.symm).resolve_left (by exact_mod_cast ha)]
        exact zero_mem _
    · -- `r = 1`
      rw [Nat.cast_one, one_smul, hspin, coefOp_mul, mul_apply_eq_comp] at hβ
      set H := coefOp (𝔊.witt 0) G
      have hw : coefOp (𝔊.witt 0) H = 0 := by
        rw [← mul_apply_eq_comp, ← coefOp_mul, 𝔊.witt_mul_self, show (0 : A) = (0 : ℂ) • 1 by simp,
          coefOp_smul, zero_smul, LinearMap.zero_apply]
      have hρH : ρ.lTensor _ H = H := by rw [hρc _ _ (hV.ρ_witt 0), hρ]
      obtain ⟨p, hp⟩ := exists_eq_tmul_vacuum hV hw hρH
      have hG' : G = p ⊗ₜ (𝔊.wittDagger 0 * I) := by rw [← hβ, hp, coefOp_tmul]
      rw [hG'] at hH hDd hEd ⊢
      have hdzc : pderiv (Fin.natAdd 1 0) p = 0 := by
        rw [hDiracDagger_tmul, Fin.sum_univ_one, hfI] at hDd
        exact eq_zero_of_tmul_eq_zero hV.I_ne hDd
      have hE0 : (hPolyDW 𝔊).hEulerDagger (p ⊗ₜ (𝔊.wittDagger 0 * I)) = 0 := by
        simp [DiracWeylSystem.hEulerDagger, mul_apply_eq_comp, dzc_hPolyDW,
          hzPolyOp_tmul, zVarDer, show pderiv (1 : Fin (1 + 1)) p = 0 from hdzc]
      rw [hE0] at hEd
      by_cases hb : b = 0
      · subst hb
        obtain ⟨c, rfl⟩ := eq_smul_of_mem_hzBihom_one (mem_hzBihom_of_tmul hfdI hH)
        rw [pow_zero, mul_one, ← smul_tmul']
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨(), Or.inr ⟨rfl, rfl⟩⟩, rfl⟩)
      · rw [(smul_eq_zero.1 hEd.symm).resolve_left (by exact_mod_cast hb)]
        exact zero_mem _
  · rw [(hPolyDW 𝔊).eq_zero_of_spinEuler_eq_smul hβ fun i hi h => by
      have hi' := Finset.mem_range.1 hi
      have := Nat.cast_injective h
      omega]
    exact zero_mem _

/-- **The `g^ν_μ` span `M^{n,r}_{a,b}`** (values in the range of `ρ`), by Proposition 5 and
Remark 1, `brSub` being the lift of `M^{n−1,s}_{c,d}`. -/
theorem spB_span : ∀ {k r a b : ℕ} {𝔊 : CliffordGens A (k + 1 + (k + 1))} {I : A}
    {ρ : A →ₗ[ℂ] A} (_ : SpinVacuum 𝔊 I ρ) {G : HPoly A (k + 1)},
    G ∈ hMonSpin 𝔊 a b (((k + 1 : ℕ) : ℤ) - r) → ρ.lTensor _ G = G →
      G ∈ Submodule.span ℂ (Set.range fun p : SGTP k r a b => spB 𝔊 I p)
  | 0, _, _, _, _, _, _, hV, _, hG, hρ => spB_zero_span hV hG hρ
  | k + 1, r, a, b, 𝔊, I, ρ, hV, G, hG, hρ => by
    set T := Submodule.span ℂ (Set.range fun p : SGTP (k + 1) r a b => spB 𝔊 I p)
    -- a summand `X M`, `M ∈ M^{n−1,s}_{c,d}` with values in the range of `ρ`, lies in the span
    have key : ∀ x : Fin (a + 1) × Fin (b + 1) × Fin 2,
        (x.2.2 : ℕ) ≤ r ∧ (r = 0 → a = 0) ∧ (r = k + 2 → b = 0) →
        ∀ M ∈ brSub 𝔊 x.1 x.2.1 (r - x.2.2), ρ.lTensor _ M = M → brOp 𝔊 r a b x M ∈ T := by
      intro x hx M hM hρM
      obtain ⟨m, hm, hw, rfl⟩ := exists_hLift_eq_of_mem_brSub hM
      have hρm : ρ.lTensor _ m = m := hLift_injective (by rw [hLift_lTensor, hρM])
      have hρ'm : (restrictProj 𝔊 ρ).lTensor _ m = m := by
        rw [show restrictProj 𝔊 ρ = LinearMap.mulLeft ℂ (lastKer 𝔊) ∘ₗ ρ from rfl,
          ← coefOp_lTensor, hρm, lastKer, witt_last_mul_wittDagger_last, sub_eq_add_neg,
          coefOp_add, coefOp_one, coefOp_neg, coefOp_mul, LinearMap.add_apply, LinearMap.neg_apply,
          mul_apply_eq_comp, hw, map_zero, neg_zero, add_zero]
        rfl
      have hspan := spB_span hV.restrict hm hρ'm
      clear hM hρM hm hw hρm hρ'm
      induction hspan using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨q, rfl⟩ := hy
        exact Submodule.subset_span ⟨⟨x, ⟨q, hx⟩⟩, rfl⟩
      | zero => rw [map_zero, map_zero]; exact zero_mem _
      | add y z _ _ hy hz => rw [map_add, map_add]; exact add_mem hy hz
      | smul c y _ hy => rw [map_smul, map_smul]; exact Submodule.smul_mem _ c hy
    -- the pieces of the decompositions are carried into `T` by `ρ`
    have hpiece : ∀ (c d e : ℕ) (hc : c < a + 1) (hd : d < b + 1) (he : e < 2),
        e ≤ r ∧ (r = 0 → a = 0) ∧ (r = k + 2 → b = 0) →
        (brSub 𝔊 c d (r - e)).map (brOp 𝔊 r a b (⟨c, hc⟩, ⟨d, hd⟩, ⟨e, he⟩)) ≤
          T.comap (ρ.lTensor _) := by
      rintro c d e hc hd he hx _ ⟨M, hM, rfl⟩
      change ρ.lTensor _ (brOp 𝔊 r a b _ M) ∈ T
      rw [brOp_lTensor hV]
      exact key _ hx _ (lTensor_mem_brSub hV hM) (by rw [lTensor_lTensor,
        show ρ ∘ₗ ρ = ρ from LinearMap.ext hV.ρ_idem])
    rw [← hρ]
    rcases Nat.eq_zero_or_pos r with rfl | hr0
    · -- `r = 0`
      by_cases ha : a = 0
      · subst ha
        refine (iSup₂_le fun d hd => ?_ : _ ≤ T.comap (ρ.lTensor _)) (hMonSpin_zero_le b hG)
        have := hpiece 0 d 0 (by omega) (Finset.mem_range.1 hd) (by omega) (by simp)
        simpa [brOp] using this
      · rw [eq_zero_of_mem_hMonSpin_zero hG ha, map_zero]; exact zero_mem _
    rcases lt_trichotomy r (k + 2) with hr | rfl | hr
    · -- `0 < r < n`
      obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
      have hG' : G ∈ brSpan 𝔊 s a b := hMonSpin_le_brSpan (by omega) hG
      refine (iSup₂_le fun c hc => iSup₂_le fun d hd => sup_le ?_ ?_ : brSpan 𝔊 s a b ≤
        T.comap (ρ.lTensor _)) hG'
      · have := hpiece c d 0 (Finset.mem_range.1 hc) (Finset.mem_range.1 hd) (by omega)
          (by omega)
        simpa [brOp] using this
      · have := hpiece c d 1 (Finset.mem_range.1 hc) (Finset.mem_range.1 hd) (by omega)
          (by omega)
        simpa [brOp] using this
    · -- `r = n`
      by_cases hb : b = 0
      · subst hb
        refine (iSup₂_le fun c hc => ?_ : _ ≤ T.comap (ρ.lTensor _)) (hMonSpin_top_le a hG)
        have := hpiece c 0 1 (Finset.mem_range.1 hc) (by omega) (by omega) (by simp)
        simpa [brOp] using this
      · rw [eq_zero_of_mem_hMonSpin_top hG hb, map_zero]; exact zero_mem _
    · -- `r > n`
      rw [(hPolyDW 𝔊).eq_zero_of_spinEuler_eq_smul (mem_hMonSpin_iff_r'.1 hG).2.1 fun i hi h => by
        have hi' := Finset.mem_range.1 hi
        have := Nat.cast_injective h
        omega, map_zero]
      exact zero_mem _

end Basis

end ClassicalAnalysis
