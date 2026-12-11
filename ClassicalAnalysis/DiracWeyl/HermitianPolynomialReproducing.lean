/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.DiracWeyl.HermitianPolynomial

/-!
# The reproducing property of `{z, ∂_u}ᵏ {z†, ∂_u†}ˡ/(k! l!)`

[BDeSS05c, §6, p. 10]: for a homogeneous polynomial of degree `(k, l)`,
`R_{k,l}(z, z†) = (1/(k! l!)) {z, ∂_u}ᵏ {z†, ∂_u†}ˡ R_{k,l}(u, u†)`; the anticommutators are the
scalar operators `{z, ∂_u} = ∑ⱼ zⱼ ∂_{uⱼ}` and `{z†, ∂_u†} = ∑ⱼ z̄ⱼ ∂_{ūⱼ}` (`{𝔣ⱼ, 𝔣ₖ†} = δⱼₖ`).

* `mvDirDeriv t = ∑ᵢ tᵢ ∂ᵢ` on `MvPolynomial σ ℂ`, and `dirDeriv_pow_monomial`: for `t` supported in
  `s` and a monomial of degree `d` in the variables of `s`, `D_tᵈ (c X^μ) = c d! ∏_{i ∈ s} tᵢ^{μᵢ}
  X^{μ off s}`;
* `dirDeriv_pow_mul_pow_monomial` — with `t` split into its parts on `s` and off `s`, a monomial of
  degree `k` on `s` and `l` off `s` is reproduced: `D_{t|s}ᵏ D_{t|sᶜ}ˡ (c X^μ) = k! l! c t^μ`;
* `hPolyHom_reproducing` — on `ℂ[z, zᶜ] ⊗ A` (`HPoly A n`), for `R` of bidegree `(k, l)`
  (`hPolyHom`), `(∑ⱼ ζⱼ ∂_{zⱼ})ᵏ (∑ⱼ ωⱼ ∂_{zⱼᶜ})ˡ R = k! l! R(ζ, ω)`.

Clifford-free. See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MvPolynomial Finset TensorProduct

namespace ClassicalAnalysis

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- **`D_t = ∑ᵢ tᵢ ∂ᵢ`**. -/
def mvDirDeriv (t : σ → ℂ) : Module.End ℂ (MvPolynomial σ ℂ) := ∑ i, t i • (pderiv i).toLinearMap

omit [DecidableEq σ] in
private theorem dirDeriv_monomial (t : σ → ℂ) (μ : σ →₀ ℕ) (c : ℂ) :
    mvDirDeriv t (monomial μ c) = ∑ i, monomial (μ - Finsupp.single i 1) (t i * (c * μ i)) := by
  simp [mvDirDeriv, pderiv_monomial, smul_monomial]

/-- **`D_tᵈ (c X^μ) = c d! ∏_{i ∈ s} tᵢ^{μᵢ} X^{μ off s}`** for `t` supported in `s` and
`∑_{i ∈ s} μᵢ = d`. -/
theorem dirDeriv_pow_monomial (s : Finset σ) (t : σ → ℂ) (ht : ∀ i ∉ s, t i = 0) (d : ℕ) :
    ∀ (μ : σ →₀ ℕ) (c : ℂ), ∑ i ∈ s, μ i = d →
      (mvDirDeriv t ^ d) (monomial μ c) =
        monomial (μ.filter (· ∉ s)) (c * d.factorial * ∏ i ∈ s, t i ^ μ i) := by
  induction d with
  | zero =>
    intro μ c h
    have hz : ∀ i ∈ s, μ i = 0 := fun i hi => (Finset.sum_eq_zero_iff.1 h) i hi
    have hf : μ.filter (· ∉ s) = μ := by
      ext j; by_cases hj : j ∈ s <;> simp [hj, hz]
    rw [pow_zero, Module.End.one_eq_id, LinearMap.id_apply, hf, Finset.prod_eq_one fun i hi => by rw [hz i hi, pow_zero]]
    simp
  | succ d ih =>
    intro μ c h
    rw [pow_succ, mul_apply_eq_comp, dirDeriv_monomial, map_sum]
    have term : ∀ i, (mvDirDeriv t ^ d) (monomial (μ - Finsupp.single i 1) (t i * (c * μ i))) =
        if i ∈ s then monomial (μ.filter (· ∉ s)) (c * d.factorial * μ i * ∏ j ∈ s, t j ^ μ j)
        else 0 := by
      intro i
      by_cases hi : i ∈ s
      · simp only [hi, ↓reduceIte]
        rcases Nat.eq_zero_or_pos (μ i) with h0 | h0
        · simp [h0]
        have hsum : ∑ j ∈ s, (μ - Finsupp.single i 1 : σ →₀ ℕ) j = d := by
          have e : ∑ j ∈ s, (μ - Finsupp.single i 1 : σ →₀ ℕ) j + 1 = ∑ j ∈ s, μ j := by
            have : ∀ j ∈ s.erase i, (μ - Finsupp.single i 1 : σ →₀ ℕ) j = μ j := fun j hj => by
              simp [Ne.symm (Finset.ne_of_mem_erase hj)]
            rw [← Finset.add_sum_erase s _ hi, ← Finset.add_sum_erase s (fun j => μ j) hi,
              Finset.sum_congr rfl this]
            simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_eq_same]
            rw [add_right_comm, Nat.sub_add_cancel h0]
          omega
        rw [ih _ _ hsum]
        have hf : (μ - Finsupp.single i 1).filter (· ∉ s) = μ.filter (· ∉ s) := by
          ext j
          by_cases hj : j ∈ s
          · simp [hj]
          · have hji : j ≠ i := fun e => hj (e ▸ hi)
            simp [hj, Ne.symm hji]
        have hp : t i * ∏ j ∈ s, t j ^ (μ - Finsupp.single i 1 : σ →₀ ℕ) j = ∏ j ∈ s, t j ^ μ j := by
          rw [← Finset.mul_prod_erase s _ hi, ← Finset.mul_prod_erase s (fun j => t j ^ μ j) hi]
          have : ∀ j ∈ s.erase i, t j ^ (μ - Finsupp.single i 1 : σ →₀ ℕ) j = t j ^ μ j := fun j hj => by
            simp [Ne.symm (Finset.ne_of_mem_erase hj)]
          rw [Finset.prod_congr rfl this, ← mul_assoc]
          congr 1
          simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_eq_same]
          rw [← pow_succ', Nat.sub_add_cancel h0]
        rw [hf, ← hp]
        congr 1
        ring
      · simp only [hi, ↓reduceIte]
        rw [ht i hi, zero_mul, monomial_zero, map_zero]
    rw [Finset.sum_congr rfl fun i _ => term i, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.univ_inter, ← map_sum, ← Finset.sum_mul, ← Finset.mul_sum]
    have hcast : (∑ i ∈ s, (μ i : ℂ)) = (d : ℂ) + 1 := by exact_mod_cast h
    congr 1
    rw [hcast, Nat.factorial_succ]
    push_cast
    ring

/-- `t` restricted to `s`. -/
def restrictTo (s : Finset σ) (t : σ → ℂ) : σ → ℂ := fun i => if i ∈ s then t i else 0

/-- **The two-block reproducing property**: for `μ` of degree `k` on `s` and `l` off `s`,
`D_{t|s}ᵏ D_{t|sᶜ}ˡ (c X^μ) = k! l! c t^μ`. -/
theorem dirDeriv_pow_mul_pow_monomial (s : Finset σ) (t : σ → ℂ) {k l : ℕ} (μ : σ →₀ ℕ) (c : ℂ)
    (hk : ∑ i ∈ s, μ i = k) (hl : ∑ i ∈ sᶜ, μ i = l) :
    (mvDirDeriv (restrictTo s t) ^ k * mvDirDeriv (restrictTo sᶜ t) ^ l) (monomial μ c) =
      C ((k.factorial * l.factorial : ℂ) * eval t (monomial μ c)) := by
  rw [mul_apply_eq_comp, dirDeriv_pow_monomial sᶜ _ (fun i hi => by simp [restrictTo, hi]) l μ c hl]
  have hk' : ∑ i ∈ s, (μ.filter (· ∉ sᶜ)) i = k := by
    rw [← hk]; exact Finset.sum_congr rfl fun i hi => by simp [hi]
  rw [dirDeriv_pow_monomial s _ (fun i hi => by simp [restrictTo, hi]) k _ _ hk']
  have h0 : (μ.filter (· ∉ sᶜ)).filter (· ∉ s) = 0 := by
    ext j; by_cases hj : j ∈ s <;> simp [hj]
  rw [h0, monomial_zero', eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    ← Finset.prod_mul_prod_compl s]
  congr 1
  rw [Finset.prod_congr rfl (fun i hi => by simp [restrictTo, hi] :
      ∀ i ∈ s, restrictTo s t i ^ (μ.filter (· ∉ sᶜ)) i = t i ^ μ i),
    Finset.prod_congr rfl (fun i hi => by simp [restrictTo, hi] :
      ∀ i ∈ sᶜ, restrictTo sᶜ t i ^ μ i = t i ^ μ i)]
  ring

section Hermitean

variable {n : ℕ} {A : Type*} [Ring A] [Algebra ℂ A]

variable (n) in
/-- The variables `z₁, …, zₙ` of `ℂ[z, zᶜ]`. -/
def zVars : Finset (Fin (n + n)) := univ.image (Fin.castAdd n)

private theorem sum_zVars (μ : Fin (n + n) →₀ ℕ) : ∑ i ∈ zVars n, μ i = degZ μ := by
  rw [zVars, Finset.sum_image fun a _ b _ h => Fin.castAdd_injective _ _ h]; rfl

private theorem sum_compl_zVars (μ : Fin (n + n) →₀ ℕ) : ∑ i ∈ (zVars n)ᶜ, μ i = degZc μ := by
  have h := Finset.sum_add_sum_compl (zVars n) (fun i => μ i)
  rw [Fin.sum_univ_add, sum_zVars] at h
  simp only [degZ, degZc] at h ⊢
  omega

/-- `p ↦ p(T)`, as a constant polynomial. -/
def evalConst (T : Fin (n + n) → ℂ) : Module.End ℂ (HZPoly n) :=
  (Algebra.linearMap ℂ (HZPoly n)).comp (aeval T).toLinearMap

private theorem evalConst_apply (T : Fin (n + n) → ℂ) (p : HZPoly n) : evalConst T p = C (eval T p) := by
  simp [evalConst, MvPolynomial.algebraMap_eq]

/-- **The reproducing property** [BDeSS05c, §6, p. 10]: for `R` of bidegree `(k, l)` on
`ℂ[z, zᶜ] ⊗ A`, `(∑ⱼ ζⱼ ∂_{zⱼ})ᵏ (∑ⱼ ωⱼ ∂_{zⱼᶜ})ˡ R = k! l! R(ζ, ω)`, with `T = (ζ, ω)`. -/
theorem hPolyHom_reproducing {k l : ℕ} {R : HPoly A n} (hR : R ∈ hPolyHom A n k l)
    (T : Fin (n + n) → ℂ) :
    hzPolyOp A (mvDirDeriv (restrictTo (zVars n) T) ^ k * mvDirDeriv (restrictTo (zVars n)ᶜ T) ^ l) R =
      ((k.factorial * l.factorial : ℕ) : ℂ) • hzPolyOp A (evalConst T) R := by
  induction hR using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨μ, a, hk, hl, rfl⟩ := hx
    rw [hzPolyOp_tmul, hzPolyOp_tmul, dirDeriv_pow_mul_pow_monomial _ _ _ _
      (by rw [sum_zVars]; exact_mod_cast hk) (by rw [sum_compl_zVars]; exact_mod_cast hl),
      evalConst_apply, smul_tmul', smul_eq_C_mul, ← C_mul]
    congr 2
    push_cast
    ring
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy, smul_add]
  | smul c x _ hx => rw [map_smul, map_smul, hx, smul_comm]

end Hermitean

end ClassicalAnalysis
