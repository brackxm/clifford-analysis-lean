/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.DiracWeyl.HermitianSpinorBranching
public import Mathlib.LinearAlgebra.TensorProduct.Prod

/-!
# The lift `ℂ[z₁, …, z_{n−1}] ⊗ A → ℂ[z, zᶜ] ⊗ A` and `M^{n−1,s}_{c,d}`

[BDeSL15, §4]: the space `M^{n−1,s}_{c,d}` of the branching is read inside `ℂ[z, zᶜ] ⊗ A`
(`brSub`); the recursion of Proposition 7 needs it as the image of the `h`-monogenics of the first
`n − 1` Witt pairs (`hckRestrictGens 𝔊`) on `ℂ[z₁, …, z_{n−1}, zᶜ] ⊗ A`. The lift `hLift` renames the
variables (`liftZ`), and:

* `hLift_injective`, `hRestr_hLift` — it is injective, the restriction `z_n = z_nᶜ = 0` undoing it;
* `eq_liftZ_restrZ`, `hLift_hRestr_of_dz_dzc` — a polynomial free of `z_n`, `z_nᶜ` is a lift, for
  scalars by the variables and for `A`-valued polynomials by the flatness of `A` over `ℂ`;
* `hLift_mem_brSub`, `exists_hLift_eq_of_mem_brSub` — **`brSub 𝔊 c d s` is the lift of
  `M^{n−1,s}_{c,d} ⊓ ker 𝔣_n`**, the `h`-monogenics of `hckRestrictGens 𝔊` of bidegree `(c, d)` and
  spinor degree `s` killed by `𝔣_n`;
* `SpinVacuum`, `SpinVacuum.restrict` — a vacuum `I` with a projection `ρ` of `A` onto a space of
  spinors, commuting with the Witt basis, in which the vectors killed by every `𝔣ⱼ` are the multiples
  of `I`; restricting to the first `n − 1` pairs replaces `ρ` by `𝔣_n𝔣_n† ρ`.

Clifford-free. See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MvPolynomial TensorProduct

namespace ClassicalAnalysis

/-! ## Polynomials free of a variable -/

section Vars

variable {σ : Type*}

/-- **A polynomial whose derivative in `i` vanishes does not contain `i`**, over `ℂ`. -/
theorem notMem_vars_of_pderiv_eq_zero {i : σ} {p : MvPolynomial σ ℂ} (h : pderiv i p = 0) :
    i ∉ p.vars := by
  classical
  intro hi
  obtain ⟨μ, hμ, hiμ⟩ := (mem_vars_iff_mem_support i).1 hi
  have hle : Finsupp.single i 1 ≤ μ := by
    rw [Finsupp.single_le_iff]
    exact Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hiμ)
  have e := coeff_pderiv (i := i) p (μ - Finsupp.single i 1)
  rw [h, tsub_add_cancel_of_le hle] at e
  have e' : p.coeff μ * ((((μ - Finsupp.single i 1 : σ →₀ ℕ) i : ℕ) : ℂ) + 1) = 0 := by rw [← e]; simp
  exact mul_ne_zero (mem_support_iff.1 hμ) (Nat.cast_add_one_ne_zero _) e'

end Vars

variable {m : ℕ}

private theorem eq_zLast_or_zcLast_or_mem_range (v : Fin (m + 1 + (m + 1))) :
    v = zLastVar m ∨ v = zcLastVar m ∨ v ∈ Set.range (hckRestrictIdx m) := by
  induction v using Fin.addCases with
  | left j =>
    induction j using Fin.lastCases with
    | last => exact Or.inl rfl
    | cast j => exact Or.inr (Or.inr ⟨Fin.castAdd m j, hckRestrictIdx_castAdd j⟩)
  | right j =>
    induction j using Fin.lastCases with
    | last => exact Or.inr (Or.inl rfl)
    | cast j => exact Or.inr (Or.inr ⟨Fin.natAdd m j, hckRestrictIdx_natAdd j⟩)

/-- **A polynomial on `ℂⁿ` free of `z_n`, `z_nᶜ` is the lift of its restriction.** -/
theorem eq_liftZ_restrZ {p : HZPoly (m + 1)} (h1 : pderiv (zLastVar m) p = 0)
    (h2 : pderiv (zcLastVar m) p = 0) : liftZ m (restrZ m p) = p := by
  obtain ⟨q, rfl⟩ := exists_rename_eq_of_vars_subset_range p (hckRestrictIdx m)
    (hckRestrictIdx_injective m) fun v hv => by
      rcases eq_zLast_or_zcLast_or_mem_range v with rfl | rfl | h
      · exact absurd hv (notMem_vars_of_pderiv_eq_zero h1)
      · exact absurd hv (notMem_vars_of_pderiv_eq_zero h2)
      · exact h
  change liftZ m (restrZ m (liftZ m q)) = liftZ m q
  rw [restrZ_liftZ]

/-- The exactness of `0 → ℂ[z₁, …, z_{n−1}] → ℂ[z] → ℂ[z] × ℂ[z]`, `p ↦ (∂_{z_n} p, ∂_{z_nᶜ} p)`. -/
theorem exact_liftZ_pderiv :
    Function.Exact (liftZ m).toLinearMap
      ((pderiv (zLastVar m)).toLinearMap.prod (pderiv (zcLastVar m)).toLinearMap :
        HZPoly (m + 1) →ₗ[ℂ] HZPoly (m + 1) × HZPoly (m + 1)) := by
  intro p
  constructor
  · intro h
    have h1 : pderiv (zLastVar m) p = 0 := congrArg Prod.fst h
    have h2 : pderiv (zcLastVar m) p = 0 := congrArg Prod.snd h
    exact ⟨_, eq_liftZ_restrZ h1 h2⟩
  · rintro ⟨q, rfl⟩
    exact Prod.ext (pderiv_zLast_liftZ q) (pderiv_zcLast_liftZ q)

/-! ## The lift of `A`-valued polynomials -/

section Lift

variable (A : Type*) [Ring A] [Algebra ℂ A]

/-- **The lift** `ℂ[z₁, …, z_{n−1}, zᶜ] ⊗ A → ℂ[z, zᶜ] ⊗ A`, `n = m + 1`. -/
def hLift (m : ℕ) : HPoly A m →ₗ[ℂ] HPoly A (m + 1) := (liftZ m).toLinearMap.rTensor A

/-- **The restriction** `z_n = z_nᶜ = 0` of `A`-valued polynomials. -/
def hRestr (m : ℕ) : HPoly A (m + 1) →ₗ[ℂ] HPoly A m := (restrZ m).toLinearMap.rTensor A

variable {A}

theorem hLift_tmul (p : HZPoly m) (a : A) : hLift A m (p ⊗ₜ a) = liftZ m p ⊗ₜ a := rfl

theorem hRestr_hLift (x : HPoly A m) : hRestr A m (hLift A m x) = x := by
  rw [hRestr, hLift, ← LinearMap.comp_apply, ← LinearMap.rTensor_comp]
  have : (restrZ m).toLinearMap ∘ₗ (liftZ m).toLinearMap = LinearMap.id :=
    LinearMap.ext fun p => restrZ_liftZ p
  rw [this, LinearMap.rTensor_id, LinearMap.id_apply]

theorem hLift_injective : Function.Injective (hLift A m) :=
  Function.LeftInverse.injective (g := hRestr A m) hRestr_hLift

theorem hLift_coefOp (a : A) (x : HPoly A m) : hLift A m (coefOp a x) = coefOp a (hLift A m x) := by
  rw [hLift, coefOp, coefOp, ← LinearMap.comp_apply, ← LinearMap.comp_apply,
    LinearMap.rTensor_comp_lTensor, LinearMap.lTensor_comp_rTensor]

private theorem hRestr_coefOp (a : A) (x : HPoly A (m + 1)) :
    hRestr A m (coefOp a x) = coefOp a (hRestr A m x) := by
  rw [hRestr, coefOp, coefOp, ← LinearMap.comp_apply, ← LinearMap.comp_apply,
    LinearMap.rTensor_comp_lTensor, LinearMap.lTensor_comp_rTensor]

theorem hLift_lTensor (f : A →ₗ[ℂ] A) (x : HPoly A m) :
    hLift A m (f.lTensor _ x) = f.lTensor _ (hLift A m x) := by
  rw [hLift, ← LinearMap.comp_apply, ← LinearMap.comp_apply,
    LinearMap.rTensor_comp_lTensor, LinearMap.lTensor_comp_rTensor]

private theorem hRestr_lTensor (f : A →ₗ[ℂ] A) (x : HPoly A (m + 1)) :
    hRestr A m (f.lTensor _ x) = f.lTensor _ (hRestr A m x) := by
  rw [hRestr, ← LinearMap.comp_apply, ← LinearMap.comp_apply,
    LinearMap.rTensor_comp_lTensor, LinearMap.lTensor_comp_rTensor]

theorem hLift_hzPolyOp {T : Module.End ℂ (HZPoly m)} {T' : Module.End ℂ (HZPoly (m + 1))}
    (h : ∀ p, liftZ m (T p) = T' (liftZ m p)) (x : HPoly A m) :
    hLift A m (hzPolyOp A T x) = hzPolyOp A T' (hLift A m x) := by
  have e : (liftZ m).toLinearMap ∘ₗ T = T' ∘ₗ (liftZ m).toLinearMap := LinearMap.ext h
  rw [hLift, hzPolyOp, hzPolyOp, ← LinearMap.comp_apply, ← LinearMap.comp_apply,
    ← LinearMap.rTensor_comp, ← LinearMap.rTensor_comp, e]

theorem hLift_mem_hPolyHom {k l : ℤ} {x : HPoly A m} (hx : x ∈ hPolyHom A m k l) :
    hLift A m x ∈ hPolyHom A (m + 1) k l := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨μ, a, h1, h2, rfl⟩ := hy
    rw [hLift_tmul, liftZ, rename_monomial]
    exact monomial_tmul_mem_hPolyHom (by rw [degZ_mapDomain_hckRestrictIdx]; exact h1)
      (by rw [degZc_mapDomain_hckRestrictIdx]; exact h2) 1 a
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx

private theorem liftZ_hzBihomProj (a b : ℕ) (p : HZPoly m) :
    liftZ m (hzBihomProj m a b p) = hzBihomProj (m + 1) a b (liftZ m p) := by
  induction p using MvPolynomial.induction_on' with
  | monomial μ c =>
    rw [show (monomial μ c : HZPoly m) = c • monomial μ 1 by rw [smul_monomial, smul_eq_mul, mul_one],
      map_smul, map_smul, map_smul, map_smul, hzBihomProj_monomial, liftZ, rename_monomial,
      hzBihomProj_monomial, degZ_mapDomain_hckRestrictIdx, degZc_mapDomain_hckRestrictIdx]
    split_ifs <;> simp [rename_monomial]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]

theorem mem_hPolyHom_of_hLift {a b : ℕ} {x : HPoly A m}
    (hx : hLift A m x ∈ hPolyHom A (m + 1) a b) : x ∈ hPolyHom A m a b := by
  have e : hLift A m ((hzBihomProj m a b).rTensor A x) = hLift A m x := by
    have : (liftZ m).toLinearMap ∘ₗ hzBihomProj m a b =
        hzBihomProj (m + 1) a b ∘ₗ (liftZ m).toLinearMap := LinearMap.ext (liftZ_hzBihomProj a b)
    rw [hLift, ← LinearMap.comp_apply, ← LinearMap.rTensor_comp, this, LinearMap.rTensor_comp,
      LinearMap.comp_apply]
    exact rTensor_hzBihomProj_of_mem hx
  rw [← hLift_injective e]
  exact rTensor_hzBihomProj_mem a b x

/-- **An `A`-valued polynomial free of `z_n`, `z_nᶜ` is a lift**, by the flatness of `A`. -/
theorem hLift_hRestr_of_dz_dzc {x : HPoly A (m + 1)}
    (h1 : hzPolyOp A (zVarDer (zLastVar m)) x = 0) (h2 : hzPolyOp A (zVarDer (zcLastVar m)) x = 0) :
    hLift A m (hRestr A m x) = x := by
  have hex := Module.Flat.rTensor_exact A (exact_liftZ_pderiv (m := m))
  obtain ⟨y, hy⟩ : x ∈ Set.range ((liftZ m).toLinearMap.rTensor A) := by
    refine (hex x).1 ?_
    apply (TensorProduct.prodLeft ℂ ℂ (HZPoly (m + 1)) (HZPoly (m + 1)) A).injective
    rw [map_zero]
    have e : ∀ z : HPoly A (m + 1), TensorProduct.prodLeft ℂ ℂ _ _ A
        (((pderiv (zLastVar m)).toLinearMap.prod (pderiv (zcLastVar m)).toLinearMap).rTensor A z) =
        (hzPolyOp A (zVarDer (zLastVar m)) z, hzPolyOp A (zVarDer (zcLastVar m)) z) := by
      intro z
      induction z using TensorProduct.inductionOn with
      | tmul p a => simp [hzPolyOp, zVarDer]
      | add u v hu hv => rw [map_add, map_add, hu, hv, map_add, map_add, Prod.mk_add_mk]
    rw [e, h1, h2, Prod.mk_zero_zero]
  rw [← hy]
  change hLift A m (hRestr A m (hLift A m y)) = hLift A m y
  rw [hRestr_hLift]

end Lift

/-! ## `M^{n−1,s}_{c,d}` as a lift -/

section Branch

variable {A : Type*} [Ring A] [Algebra ℂ A] {k : ℕ} {𝔊 : CliffordGens A (k + 1 + 1 + (k + 1 + 1))}

open DiracWeylSystem

local notation "T𝔊" => DiracWeylSystem.restrictLast (hPolyDW 𝔊)

local notation "R𝔊" => hPolyDW (hckRestrictGens 𝔊)

private theorem hLift_dz (j : Fin (k + 1)) (x : HPoly A (k + 1)) :
    hLift A (k + 1) ((R𝔊).dz j x) = (T𝔊).dz j (hLift A (k + 1) x) := by
  rw [dz_hPolyDW, restrictLast_dz_hPolyDW]
  exact hLift_hzPolyOp (fun p => (pderiv_zlVar_liftZ j p).symm) x

private theorem hLift_dzc (j : Fin (k + 1)) (x : HPoly A (k + 1)) :
    hLift A (k + 1) ((R𝔊).dzc j x) = (T𝔊).dzc j (hLift A (k + 1) x) := by
  rw [dzc_hPolyDW, restrictLast_dzc_hPolyDW]
  exact hLift_hzPolyOp (fun p => (pderiv_zlcVar_liftZ j p).symm) x

theorem hLift_witt (j : Fin (k + 1)) (x : HPoly A (k + 1)) :
    hLift A (k + 1) ((R𝔊).witt j x) = (T𝔊).witt j (hLift A (k + 1) x) := by
  rw [hPolyDW_witt, restrictLast_witt_hPolyDW, hckRestrictGens_witt, hLift_coefOp]

theorem hLift_wittDagger (j : Fin (k + 1)) (x : HPoly A (k + 1)) :
    hLift A (k + 1) ((R𝔊).wittDagger j x) = (T𝔊).wittDagger j (hLift A (k + 1) x) := by
  rw [hPolyDW_wittDagger, restrictLast_wittDagger_hPolyDW, hckRestrictGens_wittDagger, hLift_coefOp]

theorem hLift_hDirac (x : HPoly A (k + 1)) :
    hLift A (k + 1) ((R𝔊).hDirac x) = (T𝔊).hDirac (hLift A (k + 1) x) := by
  simp only [DiracWeylSystem.hDirac, LinearMap.sum_apply, map_sum, mul_apply_eq_comp, hLift_dz,
    hLift_wittDagger]

theorem hLift_hDiracDagger (x : HPoly A (k + 1)) :
    hLift A (k + 1) ((R𝔊).hDiracDagger x) = (T𝔊).hDiracDagger (hLift A (k + 1) x) := by
  simp only [DiracWeylSystem.hDiracDagger, LinearMap.sum_apply, map_sum, mul_apply_eq_comp,
    hLift_dzc, hLift_witt]

theorem hLift_spinEuler (x : HPoly A (k + 1)) :
    hLift A (k + 1) ((R𝔊).spinEuler x) = (T𝔊).spinEuler (hLift A (k + 1) x) := by
  simp only [DiracWeylSystem.spinEuler, LinearMap.sum_apply, map_sum, mul_apply_eq_comp,
    hLift_witt, hLift_wittDagger]

private theorem dz_last_hLift (x : HPoly A (k + 1)) :
    (hPolyDW 𝔊).dz (Fin.last (k + 1)) (hLift A (k + 1) x) = 0 := by
  rw [dz_hPolyDW]
  induction x using TensorProduct.inductionOn with
  | tmul p a =>
    rw [hLift_tmul, hzPolyOp_tmul]
    exact (congrArg (· ⊗ₜ[ℂ] a) (pderiv_zLast_liftZ p)).trans (zero_tmul _ _)
  | add u v hu hv => rw [map_add, map_add, hu, hv, add_zero]

private theorem dzc_last_hLift (x : HPoly A (k + 1)) :
    (hPolyDW 𝔊).dzc (Fin.last (k + 1)) (hLift A (k + 1) x) = 0 := by
  rw [dzc_hPolyDW]
  induction x using TensorProduct.inductionOn with
  | tmul p a =>
    rw [hLift_tmul, hzPolyOp_tmul]
    exact (congrArg (· ⊗ₜ[ℂ] a) (pderiv_zcLast_liftZ p)).trans (zero_tmul _ _)
  | add u v hu hv => rw [map_add, map_add, hu, hv, add_zero]

theorem mem_hMonSpin_restrict_iff {c d s : ℕ} {x : HPoly A (k + 1)} :
    x ∈ hMonSpin (hckRestrictGens 𝔊) c d (((k + 1 : ℕ) : ℤ) - s) ↔ x ∈ hPolyHom A (k + 1) c d ∧
      (R𝔊).spinEuler x = (s : ℂ) • x ∧ (R𝔊).hDirac x = 0 ∧ (R𝔊).hDiracDagger x = 0 := by
  rw [mem_hMonSpin, mem_hPolySpin]
  push_cast
  rw [sub_sub_cancel, and_assoc]

/-- **The lift of `M^{n−1,s}_{c,d} ⊓ ker 𝔣_n` lies in `brSub 𝔊 c d s`.** -/
theorem hLift_mem_brSub {c d s : ℕ} {x : HPoly A (k + 1)}
    (hx : x ∈ hMonSpin (hckRestrictGens 𝔊) c d (((k + 1 : ℕ) : ℤ) - s))
    (hw : coefOp (𝔊.witt (Fin.last (k + 1))) x = 0) : hLift A (k + 1) x ∈ brSub 𝔊 c d s := by
  obtain ⟨hH, hβ, hD, hDd⟩ := mem_hMonSpin_restrict_iff.1 hx
  refine mem_brSub.2 ⟨hLift_mem_hPolyHom hH, dz_last_hLift x, dzc_last_hLift x, ?_, ?_, ?_, ?_⟩
  · rw [hPolyDW_witt, ← hLift_coefOp, hw, map_zero]
  · rw [← hLift_hDirac, hD, map_zero]
  · rw [← hLift_hDiracDagger, hDd, map_zero]
  · rw [← hLift_spinEuler, hβ, map_smul]

/-- **`brSub 𝔊 c d s` is the lift of `M^{n−1,s}_{c,d} ⊓ ker 𝔣_n`.** -/
theorem exists_hLift_eq_of_mem_brSub {c d s : ℕ} {M : HPoly A (k + 1 + 1)} (hM : M ∈ brSub 𝔊 c d s) :
    ∃ x ∈ hMonSpin (hckRestrictGens 𝔊) c d (((k + 1 : ℕ) : ℤ) - s),
      coefOp (𝔊.witt (Fin.last (k + 1))) x = 0 ∧ hLift A (k + 1) x = M := by
  obtain ⟨hH, hdz, hdzc, hf, hD, hDd, hβ⟩ := mem_brSub.1 hM
  rw [dz_hPolyDW] at hdz
  rw [dzc_hPolyDW] at hdzc
  have e : hLift A (k + 1) (hRestr A (k + 1) M) = M := hLift_hRestr_of_dz_dzc hdz hdzc
  set x := hRestr A (k + 1) M
  refine ⟨x, mem_hMonSpin_restrict_iff.2 ⟨mem_hPolyHom_of_hLift (e ▸ hH), ?_, ?_, ?_⟩, ?_, e⟩
  · refine hLift_injective ?_
    rw [hLift_spinEuler, e, hβ, map_smul, e]
  · refine hLift_injective ?_
    rw [hLift_hDirac, e, hD, map_zero]
  · refine hLift_injective ?_
    rw [hLift_hDiracDagger, e, hDd, map_zero]
  · refine hLift_injective ?_
    rw [hLift_coefOp, e, ← hPolyDW_witt, hf, map_zero]

end Branch

/-! ## A vacuum with a projection onto the spinors -/

section Vacuum

variable {A : Type*} [Ring A] [Algebra ℂ A]

/-- **A vacuum `I` with a projection `ρ` onto a space of spinors**, for Hermitean Clifford generators
`𝔊` of `n` Witt pairs: `𝔣ⱼ I = 0`, `I ≠ 0`, `ρ` idempotent, fixing `I`, commuting with the left
multiplications by `𝔣ⱼ`, `𝔣ⱼ†`, and the vectors of the range of `ρ` killed by every `𝔣ⱼ` are the
multiples of `I`. The model: `ρ x = x I` in `ℂ_{2n}` with `I` the primitive idempotent. -/
structure SpinVacuum {n : ℕ} (𝔊 : CliffordGens A (n + n)) (I : A) (ρ : A →ₗ[ℂ] A) : Prop where
  witt_I : ∀ j, 𝔊.witt j * I = 0
  I_ne : I ≠ 0
  ρ_I : ρ I = I
  ρ_idem : ∀ x, ρ (ρ x) = ρ x
  ρ_witt : ∀ j x, ρ (𝔊.witt j * x) = 𝔊.witt j * ρ x
  ρ_wittDagger : ∀ j x, ρ (𝔊.wittDagger j * x) = 𝔊.wittDagger j * ρ x
  vac : ∀ x, (∀ j, 𝔊.witt j * ρ x = 0) → ∃ c : ℂ, ρ x = c • I

variable {m : ℕ} (𝔊 : CliffordGens A (m + 1 + (m + 1)))

/-- `𝔣_n 𝔣_n†`, the projection onto the kernel of `𝔣_n`. -/
def lastKer : A := 𝔊.witt (Fin.last m) * 𝔊.wittDagger (Fin.last m)

/-- The projection of the first `n − 1` Witt pairs: `x ↦ 𝔣_n𝔣_n† ρ x`. -/
def restrictProj (ρ : A →ₗ[ℂ] A) : A →ₗ[ℂ] A := LinearMap.mulLeft ℂ (lastKer 𝔊) ∘ₗ ρ

variable {𝔊}

theorem witt_last_mul_wittDagger_last :
    𝔊.witt (Fin.last m) * 𝔊.wittDagger (Fin.last m) =
      1 - 𝔊.wittDagger (Fin.last m) * 𝔊.witt (Fin.last m) := by
  have h := 𝔊.witt_mul_wittDagger_add (Fin.last m) (Fin.last m)
  rw [ite_eq_left rfl] at h
  exact eq_sub_of_add_eq h

theorem lastKer_mul_lastKer : lastKer 𝔊 * lastKer 𝔊 = lastKer 𝔊 := by
  rw [lastKer]
  calc 𝔊.witt (Fin.last m) * 𝔊.wittDagger (Fin.last m) *
        (𝔊.witt (Fin.last m) * 𝔊.wittDagger (Fin.last m))
      = 𝔊.witt (Fin.last m) * (𝔊.wittDagger (Fin.last m) * 𝔊.witt (Fin.last m)) *
          𝔊.wittDagger (Fin.last m) := by simp only [mul_assoc]
    _ = 𝔊.witt (Fin.last m) * (1 - 𝔊.witt (Fin.last m) * 𝔊.wittDagger (Fin.last m)) *
          𝔊.wittDagger (Fin.last m) := by
        rw [witt_last_mul_wittDagger_last, sub_sub_cancel]
    _ = _ := by
        rw [mul_sub, mul_one, ← mul_assoc, 𝔊.witt_mul_self, zero_mul, sub_zero]

theorem witt_last_mul_lastKer : 𝔊.witt (Fin.last m) * lastKer 𝔊 = 0 := by
  rw [lastKer, ← mul_assoc, 𝔊.witt_mul_self, zero_mul]

private theorem commute_lastKer_witt (j : Fin m) : Commute (lastKer 𝔊) (𝔊.witt j.castSucc) := by
  have hne : Fin.last m ≠ j.castSucc := (Fin.castSucc_lt_last j).ne'
  have a1 : 𝔊.witt (Fin.last m) * 𝔊.witt j.castSucc = -(𝔊.witt j.castSucc * 𝔊.witt (Fin.last m)) :=
    eq_neg_of_add_eq_zero_left (𝔊.witt_anticomm _ _)
  have a2 : 𝔊.wittDagger (Fin.last m) * 𝔊.witt j.castSucc =
      -(𝔊.witt j.castSucc * 𝔊.wittDagger (Fin.last m)) := by
    refine eq_neg_of_add_eq_zero_left ?_
    rw [add_comm, 𝔊.witt_mul_wittDagger_add, ite_eq_right hne.symm]
  rw [Commute, SemiconjBy, lastKer, mul_assoc, a2, mul_neg, ← mul_assoc, a1, neg_mul, neg_neg,
    mul_assoc]

private theorem commute_lastKer_wittDagger (j : Fin m) : Commute (lastKer 𝔊) (𝔊.wittDagger j.castSucc) := by
  have hne : Fin.last m ≠ j.castSucc := (Fin.castSucc_lt_last j).ne'
  have a1 : 𝔊.witt (Fin.last m) * 𝔊.wittDagger j.castSucc =
      -(𝔊.wittDagger j.castSucc * 𝔊.witt (Fin.last m)) := by
    refine eq_neg_of_add_eq_zero_left ?_
    rw [𝔊.witt_mul_wittDagger_add, ite_eq_right hne]
  have a2 : 𝔊.wittDagger (Fin.last m) * 𝔊.wittDagger j.castSucc =
      -(𝔊.wittDagger j.castSucc * 𝔊.wittDagger (Fin.last m)) :=
    eq_neg_of_add_eq_zero_left (𝔊.wittDagger_anticomm _ _)
  rw [Commute, SemiconjBy, lastKer, mul_assoc, a2, mul_neg, ← mul_assoc, a1, neg_mul, neg_neg,
    mul_assoc]

/-- **The vacuum of the first `n − 1` Witt pairs**: `I` with `ρ' = 𝔣_n𝔣_n† ρ`. -/
theorem SpinVacuum.restrict {I : A} {ρ : A →ₗ[ℂ] A} (h : SpinVacuum 𝔊 I ρ) :
    SpinVacuum (hckRestrictGens 𝔊) I (restrictProj 𝔊 ρ) := by
  have hρk : ∀ x, ρ (lastKer 𝔊 * x) = lastKer 𝔊 * ρ x := fun x => by
    rw [lastKer, mul_assoc, h.ρ_witt, h.ρ_wittDagger, mul_assoc]
  refine ⟨fun j => ?_, h.I_ne, ?_, fun x => ?_, fun j x => ?_, fun j x => ?_, fun x hx => ?_⟩
  · rw [hckRestrictGens_witt]; exact h.witt_I _
  · simp only [restrictProj, LinearMap.comp_apply, LinearMap.mulLeft_apply, h.ρ_I, lastKer,
      mul_assoc, h.witt_I, mul_zero, witt_last_mul_wittDagger_last, sub_mul, one_mul, sub_zero]
  · simp only [restrictProj, LinearMap.comp_apply, LinearMap.mulLeft_apply, hρk, h.ρ_idem,
      ← mul_assoc, lastKer_mul_lastKer]
  · simp only [restrictProj, LinearMap.comp_apply, LinearMap.mulLeft_apply, hckRestrictGens_witt,
      h.ρ_witt, ← mul_assoc, (commute_lastKer_witt j).eq]
  · simp only [restrictProj, LinearMap.comp_apply, LinearMap.mulLeft_apply,
      hckRestrictGens_wittDagger, h.ρ_wittDagger, ← mul_assoc, (commute_lastKer_wittDagger j).eq]
  · have e : restrictProj 𝔊 ρ x = ρ (lastKer 𝔊 * x) := by
      simp only [restrictProj, LinearMap.comp_apply, LinearMap.mulLeft_apply, hρk]
    rw [e]
    refine h.vac _ fun j => ?_
    induction j using Fin.lastCases with
    | last => rw [hρk, ← mul_assoc, witt_last_mul_lastKer, zero_mul]
    | cast j => have := hx j; rwa [hckRestrictGens_witt, e] at this

end Vacuum

end ClassicalAnalysis
