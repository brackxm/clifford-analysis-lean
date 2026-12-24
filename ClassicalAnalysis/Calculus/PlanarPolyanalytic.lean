/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Calculus.PlanarVekua

/-!
# Holomorphic functions times polynomials of `(t₁, it₂)`

[PS10, Theorem 5, proof]: if `f = u + iv` is holomorphic on `Ξ` and
`g(t₁, t₂) = ∑_{j ≤ s} cⱼ t₁ʲ (it₂)ˢ⁻ʲ` (`planePolyFactor c s`), real `cⱼ`, then `∂_z̄^{s+1} g = 0`,
hence `∂_z̄^{s+1}(fg) = 0`, hence `∂_z̄ Δ_zˢ (fg) = 0`: the real and imaginary parts `u'`, `v'` of
`fg` (`planeMulRe`, `planeMulIm`) are smooth on `Ξ` and `Δ_zˢ u'`, `Δ_zˢ v'` satisfy the
Cauchy–Riemann equations (`cauchyRiemann_planarLaplacian_iterate_planeMul`).  This is the hypothesis
of [PS10, Theorem 2] with `p = s`.

## The argument

On pairs `(a, b)` of elements of `C^∞(Ξ)` (`a + ib`), `2∂_z̄`, `2∂_z`, `Δ_z` and the
multiplications by `t₁` and `it₂` are endomorphisms (`planePairDbar`, `planePairDel`,
`planePairLap`, `planePairT`, `planePairY`) with `2∂_z 2∂_z̄ = 2∂_z̄ 2∂_z = Δ_z`, `[2∂_z̄, t₁] = 1`,
`[2∂_z̄, it₂] = −1`.  So `(2∂_z̄)^{k+1}` kills `t₁ G` and `it₂ G` when `(2∂_z̄)ᵏ` kills `G`, and by
induction `(2∂_z̄)^{s+1}` kills `g F` for `2∂_z̄ F = 0`; then `2∂_z̄ Δ_zˢ = (2∂_z)ˢ (2∂_z̄)^{s+1}`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Complex
open scoped ContDiff

namespace ClassicalAnalysis

/-! ## The ring lemma -/

section Ring

variable {R : Type*} [Ring R]

/-- For `DY = YD + e`, `e ∈ ℤ`: `D^{k+1} Y = Y D^{k+1} + (k + 1)e Dᵏ`. -/
private theorem pow_succ_mul_eq_of_mul_eq {D Y : R} {e : ℤ} (h : D * Y = Y * D + e) (k : ℕ) :
    D ^ (k + 1) * Y = Y * D ^ (k + 1) + ((k + 1 : ℕ) * e : ℤ) • D ^ k := by
  induction k with
  | zero => simp [h]
  | succ k ih =>
    calc D ^ (k + 1 + 1) * Y = D * (D ^ (k + 1) * Y) := by rw [pow_succ', mul_assoc]
      _ = D * Y * D ^ (k + 1) + ((k + 1 : ℕ) * e : ℤ) • (D * D ^ k) := by
          rw [ih, mul_add, mul_smul_comm, mul_assoc]
      _ = Y * D ^ (k + 1 + 1) + ((k + 1 + 1 : ℕ) * e : ℤ) • D ^ (k + 1) := by
          rw [h, add_mul, mul_assoc, ← pow_succ', ← pow_succ', ← zsmul_eq_mul, add_assoc,
            ← add_smul]
          congr 2
          push_cast
          ring

end Ring

/-! ## Pairs -/

variable {Ξ : Set (Fin 2 → ℝ)} (hΞ : IsOpen Ξ)

local notation "𝔐" => smoothOnZero Ξ

local notation "Q0" => smoothOnZeroPartial Ξ hΞ 0
local notation "Q1" => smoothOnZeroPartial Ξ hΞ 1
local notation "X0" => smoothCoordMul Ξ 0
local notation "X1" => smoothCoordMul Ξ 1

/-- `2∂_z̄ (a + ib) = (∂ₜ₁a − ∂ₜ₂b) + i(∂ₜ₂a + ∂ₜ₁b)`. -/
def planePairDbar : Module.End ℝ (𝔐 × 𝔐) :=
  (Q0 ∘ₗ LinearMap.fst ℝ 𝔐 𝔐 - Q1 ∘ₗ LinearMap.snd ℝ 𝔐 𝔐).prod
    (Q1 ∘ₗ LinearMap.fst ℝ 𝔐 𝔐 + Q0 ∘ₗ LinearMap.snd ℝ 𝔐 𝔐)

/-- `2∂_z (a + ib) = (∂ₜ₁a + ∂ₜ₂b) + i(∂ₜ₁b − ∂ₜ₂a)`. -/
def planePairDel : Module.End ℝ (𝔐 × 𝔐) :=
  (Q0 ∘ₗ LinearMap.fst ℝ 𝔐 𝔐 + Q1 ∘ₗ LinearMap.snd ℝ 𝔐 𝔐).prod
    (Q0 ∘ₗ LinearMap.snd ℝ 𝔐 𝔐 - Q1 ∘ₗ LinearMap.fst ℝ 𝔐 𝔐)

/-- `Δ_z` on both components. -/
def planePairLap : Module.End ℝ (𝔐 × 𝔐) :=
  ((Q0 * Q0 + Q1 * Q1) ∘ₗ LinearMap.fst ℝ 𝔐 𝔐).prod
    ((Q0 * Q0 + Q1 * Q1) ∘ₗ LinearMap.snd ℝ 𝔐 𝔐)

variable (Ξ) in
/-- The multiplication by `t₁`. -/
def planePairT : Module.End ℝ (𝔐 × 𝔐) :=
  (X0 ∘ₗ LinearMap.fst ℝ 𝔐 𝔐).prod (X0 ∘ₗ LinearMap.snd ℝ 𝔐 𝔐)

variable (Ξ) in
/-- The multiplication by `it₂`: `it₂(a + ib) = −t₂b + it₂a`. -/
def planePairY : Module.End ℝ (𝔐 × 𝔐) :=
  (-(X1 ∘ₗ LinearMap.snd ℝ 𝔐 𝔐)).prod (X1 ∘ₗ LinearMap.fst ℝ 𝔐 𝔐)

theorem planePairDbar_apply (G : 𝔐 × 𝔐) : planePairDbar hΞ G = (Q0 G.1 - Q1 G.2, Q1 G.1 + Q0 G.2) := rfl

theorem planePairDel_apply (G : 𝔐 × 𝔐) : planePairDel hΞ G = (Q0 G.1 + Q1 G.2, Q0 G.2 - Q1 G.1) := rfl

theorem planePairLap_apply (G : 𝔐 × 𝔐) :
    planePairLap hΞ G = ((Q0 * Q0 + Q1 * Q1) G.1, (Q0 * Q0 + Q1 * Q1) G.2) := rfl

theorem planePairT_apply (G : 𝔐 × 𝔐) : planePairT Ξ G = (X0 G.1, X0 G.2) := rfl

theorem planePairY_apply (G : 𝔐 × 𝔐) : planePairY Ξ G = (-X1 G.2, X1 G.1) := rfl

private theorem q01 (a : 𝔐) : Q0 (Q1 a) = Q1 (Q0 a) :=
  LinearMap.congr_fun (smoothOnZeroPartial_comm hΞ 0 1) a

private theorem qx (i j : Fin 2) (a : 𝔐) :
    smoothOnZeroPartial Ξ hΞ i (smoothCoordMul Ξ j a) =
      smoothCoordMul Ξ j (smoothOnZeroPartial Ξ hΞ i a) + if i = j then a else 0 := by
  have h := LinearMap.congr_fun (smoothOnZeroPartial_coordMul hΞ i j) a
  simp only [mul_apply_eq_comp, LinearMap.add_apply] at h
  rw [h]
  split_ifs <;> simp

private theorem planePairDel_mul_planePairDbar : planePairDel hΞ * planePairDbar hΞ = planePairLap hΞ := by
  refine LinearMap.ext fun G => Prod.ext ?_ ?_ <;>
    simp only [mul_apply_eq_comp, planePairDbar_apply, planePairDel_apply, planePairLap_apply,
      LinearMap.add_apply, map_add, map_sub, q01] <;> abel

private theorem planePairDbar_mul_planePairDel : planePairDbar hΞ * planePairDel hΞ = planePairLap hΞ := by
  refine LinearMap.ext fun G => Prod.ext ?_ ?_ <;>
    simp only [mul_apply_eq_comp, planePairDbar_apply, planePairDel_apply, planePairLap_apply,
      LinearMap.add_apply, map_add, map_sub, q01] <;> abel

/-- `[2∂_z̄, t₁] = 1`. -/
private theorem planePairDbar_mul_planePairT : planePairDbar hΞ * planePairT Ξ = planePairT Ξ * planePairDbar hΞ + ((1 : ℤ) : _) := by
  refine LinearMap.ext fun G => Prod.ext ?_ ?_ <;>
    simp [planePairDbar_apply, planePairT_apply, qx, map_sub, map_add] <;> abel

/-- `[2∂_z̄, it₂] = −1`. -/
private theorem planePairDbar_mul_planePairY : planePairDbar hΞ * planePairY Ξ = planePairY Ξ * planePairDbar hΞ + ((-1 : ℤ) : _) := by
  refine LinearMap.ext fun G => Prod.ext ?_ ?_ <;>
    simp [planePairDbar_apply, planePairY_apply, qx, map_sub, map_add, map_neg] <;> abel

/-- If `(2∂_z̄)ᵏ G = 0` and `[2∂_z̄, Y] = e`, then `(2∂_z̄)^{k+1} (Y G) = 0`. -/
private theorem pow_succ_apply_eq_zero {Y : Module.End ℝ (𝔐 × 𝔐)} {e : ℤ}
    (h : planePairDbar hΞ * Y = Y * planePairDbar hΞ + e) {k : ℕ} {G : 𝔐 × 𝔐}
    (hG : (planePairDbar hΞ ^ k) G = 0) : (planePairDbar hΞ ^ (k + 1)) (Y G) = 0 := by
  have := LinearMap.congr_fun (pow_succ_mul_eq_of_mul_eq (R := Module.End ℝ (𝔐 × 𝔐)) h k) G
  rw [mul_apply_eq_comp] at this
  rw [this, LinearMap.add_apply, LinearMap.smul_apply, hG, smul_zero, add_zero, mul_apply_eq_comp,
    pow_succ', mul_apply_eq_comp, hG, map_zero, map_zero]

/-- `(2∂_z̄)^{a+b+1}` kills `t₁ᵃ (it₂)ᵇ F` for `2∂_z̄ F = 0`. -/
private theorem planePairDbar_pow_monomial {F : 𝔐 × 𝔐} (hF : planePairDbar hΞ F = 0) (a b : ℕ) :
    (planePairDbar hΞ ^ (a + b + 1)) ((planePairT Ξ ^ a * planePairY Ξ ^ b) F) = 0 := by
  have hY : ∀ b, (planePairDbar hΞ ^ (b + 1)) ((planePairY Ξ ^ b) F) = 0 := by
    intro b
    induction b with
    | zero => simpa using hF
    | succ b ih =>
      rw [pow_succ' (planePairY Ξ), mul_apply_eq_comp]
      exact pow_succ_apply_eq_zero hΞ (planePairDbar_mul_planePairY hΞ) ih
  induction a with
  | zero => simpa using hY b
  | succ a ih =>
    rw [pow_succ' (planePairT Ξ), mul_assoc, mul_apply_eq_comp,
      show a + 1 + b + 1 = (a + b + 1) + 1 by omega]
    exact pow_succ_apply_eq_zero hΞ (planePairDbar_mul_planePairT hΞ) (by rw [mul_apply_eq_comp] at ih ⊢; exact ih)

/-- `Δ_zˢ` on pairs. -/
private theorem planePairLap_pow_apply (s : ℕ) (G : 𝔐 × 𝔐) :
    (planePairLap hΞ ^ s) G = (((Q0 * Q0 + Q1 * Q1) ^ s) G.1,
      ((Q0 * Q0 + Q1 * Q1) ^ s) G.2) := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
    rfl

/-! ## The complex value of a pair -/

/-- The value `a(t) + i b(t)` of a pair. -/
private def cval (G : 𝔐 × 𝔐) (t : Fin 2 → ℝ) : ℂ :=
  ((G.1 : (Fin 2 → ℝ) → ℝ) t : ℂ) + ((G.2 : (Fin 2 → ℝ) → ℝ) t : ℂ) * I

private theorem cval_pairT (G : 𝔐 × 𝔐) (t : Fin 2 → ℝ) :
    cval (planePairT Ξ G) t = (t 0 : ℂ) * cval G t := by
  simp only [cval, planePairT_apply, smoothCoordMul, smoothMul_apply]
  push_cast
  ring

private theorem cval_pairY (G : 𝔐 × 𝔐) (t : Fin 2 → ℝ) :
    cval (planePairY Ξ G) t = I * (t 1 : ℂ) * cval G t := by
  simp only [cval, planePairY_apply, smoothCoordMul, smoothMul_apply, Submodule.coe_neg,
    Pi.neg_apply]
  push_cast
  ring_nf
  rw [I_sq]
  ring

private theorem cval_monomial (G : 𝔐 × 𝔐) (a b : ℕ) (t : Fin 2 → ℝ) :
    cval ((planePairT Ξ ^ a * planePairY Ξ ^ b) G) t = (t 0 : ℂ) ^ a * (I * (t 1 : ℂ)) ^ b * cval G t := by
  have hY : ∀ b, cval ((planePairY Ξ ^ b) G) t = (I * (t 1 : ℂ)) ^ b * cval G t := by
    intro b
    induction b with
    | zero => simp
    | succ b ih => rw [pow_succ', mul_apply_eq_comp, cval_pairY, ih]; ring
  induction a with
  | zero => simp [hY]
  | succ a ih =>
    rw [pow_succ', mul_assoc, mul_apply_eq_comp, cval_pairT, ih]
    ring

private theorem cval_sum {ι : Type*} (S : Finset ι) (r : ι → ℝ) (G : ι → 𝔐 × 𝔐)
    (t : Fin 2 → ℝ) : cval (∑ i ∈ S, r i • G i) t = ∑ i ∈ S, (r i : ℂ) * cval (G i) t := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [cval]
  | insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih]
    simp only [cval, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Submodule.coe_add,
      Submodule.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    ring

/-! ## The theorem -/

/-- The polynomial `g(t) = ∑_{j ≤ s} cⱼ t₁ʲ (it₂)ˢ⁻ʲ`. -/
def planePolyFactor (c : ℕ → ℝ) (s : ℕ) (t : Fin 2 → ℝ) : ℂ :=
  ∑ j ∈ Finset.range (s + 1), (c j : ℂ) * (t 0 : ℂ) ^ j * (I * (t 1 : ℂ)) ^ (s - j)

/-- `g` is homogeneous of degree `s`: `g(a t) = aˢ g(t)`. -/
theorem planePolyFactor_smul (c : ℕ → ℝ) (s : ℕ) (a : ℝ) (t : Fin 2 → ℝ) :
    planePolyFactor c s (a • t) = (a : ℂ) ^ s * planePolyFactor c s t := by
  rw [planePolyFactor, planePolyFactor, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj : j ≤ s := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  simp only [Pi.smul_apply, smul_eq_mul, ofReal_mul]
  rw [← Nat.add_sub_of_le hj, pow_add, Nat.add_sub_cancel_left]
  ring

/-- The real part of `q (u + iv)`. -/
def planeMulRe (q : (Fin 2 → ℝ) → ℂ) (u v : (Fin 2 → ℝ) → ℝ) (t : Fin 2 → ℝ) : ℝ :=
  (q t * ((u t : ℂ) + (v t : ℂ) * I)).re

/-- The imaginary part of `q (u + iv)`. -/
def planeMulIm (q : (Fin 2 → ℝ) → ℂ) (u v : (Fin 2 → ℝ) → ℝ) (t : Fin 2 → ℝ) : ℝ :=
  (q t * ((u t : ℂ) + (v t : ℂ) * I)).im

variable {u v : (Fin 2 → ℝ) → ℝ} (hu : ContDiffOn ℝ ∞ u Ξ) (hv : ContDiffOn ℝ ∞ v Ξ)
  (h₁ : ∀ t ∈ Ξ, coordDeriv 0 u t - coordDeriv 1 v t = 0)
  (h₂ : ∀ t ∈ Ξ, coordDeriv 0 v t + coordDeriv 1 u t = 0)
include hΞ hu hv h₁ h₂

/-- **[PS10, Theorem 5, proof]**: for `f = u + iv` holomorphic on `Ξ` and
`g = ∑_{j ≤ s} cⱼ t₁ʲ (it₂)ˢ⁻ʲ`, the real and imaginary parts `u'`, `v'` of `gf` are smooth on `Ξ`
and `Δ_zˢ u'`, `Δ_zˢ v'` satisfy the Cauchy–Riemann equations there: `∂_z̄ Δ_zˢ (fg) = 0`. -/
theorem cauchyRiemann_planarLaplacian_iterate_planeMul (c : ℕ → ℝ) (s : ℕ) :
    ContDiffOn ℝ ∞ (planeMulRe (planePolyFactor c s) u v) Ξ ∧
      ContDiffOn ℝ ∞ (planeMulIm (planePolyFactor c s) u v) Ξ ∧
      (∀ t ∈ Ξ, coordDeriv 0 (planarLaplacian^[s] (planeMulRe (planePolyFactor c s) u v)) t -
        coordDeriv 1 (planarLaplacian^[s] (planeMulIm (planePolyFactor c s) u v)) t = 0) ∧
      (∀ t ∈ Ξ, coordDeriv 0 (planarLaplacian^[s] (planeMulIm (planePolyFactor c s) u v)) t +
        coordDeriv 1 (planarLaplacian^[s] (planeMulRe (planePolyFactor c s) u v)) t = 0) := by
  set F : 𝔐 × 𝔐 := (smoothOnZeroOf u hu, smoothOnZeroOf v hv) with hFdef
  -- `2∂_z̄ F = 0`
  have hF : planePairDbar hΞ F = 0 := by
    have r0 := fun (w : (Fin 2 → ℝ) → ℝ) (hw : ContDiffOn ℝ ∞ w Ξ) (j : Fin 2) {t} (ht : t ∈ Ξ) =>
      (realizesOn_coordDeriv hΞ j).apply hw ht
    rw [planePairDbar_apply]
    refine Prod.ext ?_ ?_ <;> ext t <;> by_cases ht : t ∈ Ξ
    · simp only [hFdef, Submodule.coe_sub, Pi.sub_apply, Prod.fst_zero, Submodule.coe_zero,
        Pi.zero_apply]
      rw [← r0 u hu 0 ht, ← r0 v hv 1 ht]
      exact h₁ t ht
    · simp [smoothOnZeroPartial_apply_of_notMem hΞ _ _ ht]
    · simp only [hFdef, Submodule.coe_add, Pi.add_apply, Prod.snd_zero, Submodule.coe_zero,
        Pi.zero_apply]
      rw [← r0 u hu 1 ht, ← r0 v hv 0 ht, add_comm]
      exact h₂ t ht
    · simp [smoothOnZeroPartial_apply_of_notMem hΞ _ _ ht]
  set G : 𝔐 × 𝔐 := ∑ j ∈ Finset.range (s + 1), c j • (planePairT Ξ ^ j * planePairY Ξ ^ (s - j)) F
    with hGdef
  -- the components of `G` are `u'`, `v'` on `Ξ`
  have hval : ∀ t ∈ Ξ, cval G t = planePolyFactor c s t * ((u t : ℂ) + (v t : ℂ) * I) := by
    intro t ht
    rw [hGdef, cval_sum, planePolyFactor, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [cval_monomial]
    simp only [cval, hFdef, ← eqOn_smoothOnZeroOf u hu ht, ← eqOn_smoothOnZeroOf v hv ht]
    ring
  have hre : EqOn (planeMulRe (planePolyFactor c s) u v) G.1 Ξ := fun t ht => by
    simp only [planeMulRe, ← hval t ht, cval, add_re, ofReal_re, mul_re, I_re, mul_zero,
      ofReal_im, I_im, mul_one, sub_self, add_zero]
  have him : EqOn (planeMulIm (planePolyFactor c s) u v) G.2 Ξ := fun t ht => by
    simp only [planeMulIm, ← hval t ht, cval, add_im, ofReal_im, mul_im, I_re, mul_zero,
      ofReal_re, I_im, mul_one, zero_add, add_zero]
  -- `(2∂_z̄)^{s+1} G = 0`, hence `2∂_z̄ Δ_zˢ G = 0`
  have hG : (planePairDbar hΞ ^ (s + 1)) G = 0 := by
    rw [hGdef, map_sum]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [map_smul, show s + 1 = j + (s - j) + 1 by have := Finset.mem_range.1 hj; omega,
      planePairDbar_pow_monomial hΞ hF, smul_zero]
  have hcomm : Commute (planePairDel hΞ) (planePairDbar hΞ) :=
    (planePairDel_mul_planePairDbar hΞ).trans (planePairDbar_mul_planePairDel hΞ).symm
  have hzero : planePairDbar hΞ ((planePairLap hΞ ^ s) G) = 0 := by
    rw [← planePairDel_mul_planePairDbar, hcomm.mul_pow, ← mul_apply_eq_comp, ← mul_assoc,
      ← (hcomm.pow_left s).eq, mul_assoc, ← pow_succ', mul_apply_eq_comp, hG, map_zero]
  rw [planePairLap_pow_apply] at hzero
  have hz1 := congrArg Prod.fst hzero
  have hz2 := congrArg Prod.snd hzero
  simp only [planePairDbar_apply, Prod.fst_zero, Prod.snd_zero] at hz1 hz2
  have hL := (realizesOn_coordDeriv hΞ 0).comp ((realizesOn_planarLaplacian hΞ).iterate s)
  have hL' := (realizesOn_coordDeriv hΞ 1).comp ((realizesOn_planarLaplacian hΞ).iterate s)
  refine ⟨contDiffOn_of_eqOn hre, contDiffOn_of_eqOn him, fun t ht => ?_, fun t ht => ?_⟩
  · have e1 := hL hre ht
    have e2 := hL' him ht
    beta_reduce at e1 e2
    rw [e1, e2]
    simpa using congrArg (fun H : 𝔐 => (H : (Fin 2 → ℝ) → ℝ) t) hz1
  · have e1 := hL him ht
    have e2 := hL' hre ht
    beta_reduce at e1 e2
    rw [e1, e2, add_comm]
    simpa using congrArg (fun H : 𝔐 => (H : (Fin 2 → ℝ) → ℝ) t) hz2

end ClassicalAnalysis
