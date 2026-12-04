/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Sphere.SphereIntegralRadialTaylor
public import ClassicalAnalysis.Sphere.Moments

/-!
# The residue of `ρ^α` at `−m − 2` is `A_m Δδ/(2m)`

[DSS92, III.5.2, (5.8), p. 350], the case `j = 1`:
`Res(ρ^α, −m − 2) = A_m Γ(m/2)/(2² Γ(m/2 + 1)) Δδ = (A_m/(2m)) Δδ`. With
`M''(0) = ∫_{S^{m−1}} D²φ(0)(ω, ω) dσ(ω)` (`iteratedDeriv_sphereIntegralRadial_zero`), the
second moments of the sphere `∫ ω_a ω_b dσ = δ_{ab} σ(S^{m−1})/m` (`integral_unitSphere_prod_pow`)
give `∫ D²φ(0)(ω, ω) dσ = (σ(S^{m−1})/m) ∑_k ∂_k²φ(0)`.

* `integral_unitSphere_mul_coord` — `∫ ω_a ω_b dσ = δ_{ab} σ(S^{m−1})/m`.
* `sphereDirIntegral_two` — `∫ D²φ(0)(ω, ω) dσ = (σ(S^{m−1})/m) ∑_k ∂_k²φ(0)`, the Laplacian
  written as the trace of the Hessian `∑_k D²φ(0)(e_k, e_k)`.
* `tendsto_mul_radialPowerCont_two` — **(5.8) for `j = 1`**:
  `(α + m + 2) ⟨ρ^α, φ⟩ → (σ(S^{m−1})/(2m)) Δφ(0)` as `α → −m − 2`.

## Deviations from the source

Only `j = 1` of (5.8) here; the general `j` is `ClassicalAnalysis/RadialDistribution/RadialPowerResidueLaplacianIterate.lean`.
The Laplacian of the real test function is the trace of its Hessian.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace ClassicalAnalysis

variable {m : ℕ}

/-- **The second moments of the sphere**: `∫ ω_a ω_b dσ = δ_{ab} σ(S^{m−1})/m`. -/
theorem integral_unitSphere_mul_coord (a b : Fin m) :
    ∫ w, euclideanSpaceEquiv m w a * euclideanSpaceEquiv m w b ∂sphereMeasure m =
      if a = b then (sphereMeasure m).real univ / m else 0 := by
  classical
  have hm : 0 < m := Fin.pos a
  by_cases hab : a = b
  · subst hab
    have h := integral_unitSphere_prod_pow (n := m) (Pi.single a 2)
    have hprod : ∀ w : unitSphere m,
        ∏ i, euclideanSpaceEquiv m w i ^ (Pi.single a 2 : Fin m → ℕ) i =
        euclideanSpaceEquiv m w a * euclideanSpaceEquiv m w a := fun w => by
      rw [Fintype.prod_eq_single a (fun i hi => by simp [hi]), Pi.single_eq_same,
        sq]
    simp only [hprod] at h
    have hev : ∀ i, Even ((Pi.single a 2 : Fin m → ℕ) i) := fun i => by
      by_cases hi : i = a
      · subst hi; simp
      · simp [hi]
    rw [h]
    simp only [hev, implies_true, ↓reduceIte]
    have hsum : (∑ i, (Pi.single a 2 : Fin m → ℕ) i) = 2 := by simp
    have hG : ∏ i, Real.Gamma ((((Pi.single a 2 : Fin m → ℕ) i : ℝ) + 1) / 2) =
        Real.Gamma (3 / 2) * Real.Gamma (1 / 2) ^ (m - 1) := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a), Pi.single_eq_same]
      congr 1
      · norm_num
      · rw [Finset.prod_congr rfl fun i hi => by
          rw [Pi.single_eq_of_ne (Finset.ne_of_mem_erase hi)]]
        simp [Finset.card_erase_of_mem]
    rw [hsum, hG, sphereMeasure_real_univ, show (3 : ℝ) / 2 = 1 / 2 + 1 by norm_num,
      Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq,
      show ((2 : ℕ) : ℝ) + m = 2 * ((m : ℝ) / 2 + 1) by ring,
      show 2 * ((m : ℝ) / 2 + 1) / 2 = (m : ℝ) / 2 + 1 by ring]
    have hpow : √Real.pi ^ m = √Real.pi * √Real.pi ^ (m - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hm]
    have hmr : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    rw [hpow]
    field_simp
  · simp only [hab, ↓reduceIte]
    have h := integral_unitSphere_prod_pow (n := m) (Pi.single a 1 + Pi.single b 1)
    have hprod : ∀ w : unitSphere m, ∏ i, euclideanSpaceEquiv m w i ^
        (Pi.single a 1 + Pi.single b 1 : Fin m → ℕ) i =
        euclideanSpaceEquiv m w a * euclideanSpaceEquiv m w b := fun w => by
      simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib]
      rw [Fintype.prod_eq_single a (fun i hi => by simp [hi]),
        Fintype.prod_eq_single b (fun i hi => by simp [hi])]
      simp
    simp only [hprod] at h
    have hnev : ¬ ∀ i, Even ((Pi.single a 1 + Pi.single b 1 : Fin m → ℕ) i) := fun hev => by
      have := hev a
      simp [Ne.symm hab] at this
    rw [h]
    simp only [hnev, ↓reduceIte]

variable {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ)
include hφ

omit hφ in
/-- **`∫ D²φ(0)(ω, ω) dσ = (σ(S^{m−1})/m) ∑_k ∂_k²φ(0)`**, for every `φ`. -/
theorem sphereDirIntegral_two :
    sphereDirIntegral m φ 2 = (sphereMeasure m).real univ / m *
      ∑ k, iteratedFDeriv ℝ 2 φ 0 (fun _ => Pi.single k (1 : ℝ)) := by
  classical
  set D := iteratedFDeriv ℝ 2 φ 0 with hD
  have hexp : ∀ v : EuclideanPoint m, D (fun _ => v) = ∑ r : Fin 2 → Fin m,
      (v (r 0) * v (r 1)) * D (fun l => Pi.single (r l) (1 : ℝ)) := fun v => by
    conv_lhs => rw [pi_eq_sum_univ' v]
    rw [ContinuousMultilinearMap.map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [ContinuousMultilinearMap.map_smul_univ, Fin.prod_univ_two, smul_eq_mul]
  have hint : ∀ r : Fin 2 → Fin m, Integrable (fun w : unitSphere m =>
      euclideanSpaceEquiv m w (r 0) * euclideanSpaceEquiv m w (r 1) *
        D (fun l => Pi.single (r l) (1 : ℝ))) (sphereMeasure m) := fun r =>
    integrable_sphereMeasure_of_continuous (by fun_prop)
  have hL : ∫ w, D (fun _ => euclideanSpaceEquiv m w) ∂sphereMeasure m =
      ∑ r : Fin 2 → Fin m, (if r 0 = r 1 then (sphereMeasure m).real univ / m else 0) *
        D (fun l => Pi.single (r l) (1 : ℝ)) := by
    simp only [hexp]
    rw [integral_finsetSum _ fun r _ => hint r]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [integral_mul_const, integral_unitSphere_mul_coord]
  rw [sphereDirIntegral, ← hD, hL, ← (piFinTwoEquiv fun _ => Fin m).symm.sum_comp,
    Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_eq_single k]
  · have hfun : (fun l : Fin 2 => (Pi.single ((piFinTwoEquiv fun _ => Fin m).symm (k, k) l)
        (1 : ℝ) : EuclideanPoint m)) = fun _ => (Pi.single k (1 : ℝ) : EuclideanPoint m) := by
      funext l
      fin_cases l <;> rfl
    simp only [piFinTwoEquiv_symm_apply, Fin.cons_zero, Fin.cons_one, ↓reduceIte]
    rw [← hfun]
    rfl
  · intro b _ hb
    simp only [piFinTwoEquiv_symm_apply, Fin.cons_zero, Fin.cons_one]
    simp only [Ne.symm hb, ↓reduceIte, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ k) h

/-- **(5.8) for `j = 1`** ([DSS92, III.5.2, (5.8), p. 350]): for `φ` smooth with compact support
and `2 < N`, `(α + m + 2) ⟨ρ^α, φ⟩ → (σ(S^{m−1})/(2m)) Δφ(0)` as `α → −m − 2`, with
`Δφ(0) = ∑_k ∂_k²φ(0)`; the source's `A_m Γ(m/2)/(2² Γ(m/2 + 1)) Δδ`. -/
theorem tendsto_mul_radialPowerCont_two (hcs : HasCompactSupport φ) {N : ℕ} (hN : 2 < N) :
    Tendsto (fun α : ℂ => (α + m + 2) * radialPowerCont m φ N α) (𝓝[≠] (-((m : ℂ) + 2)))
      (𝓝 (((sphereMeasure m).real univ / (2 * m) *
        ∑ k, iteratedFDeriv ℝ 2 φ 0 (fun _ => Pi.single k (1 : ℝ)) : ℝ) : ℂ)) := by
  have h := tendsto_mul_radialPowerCont_eq_integral hφ hcs (d := 2) hN
  rw [sphereDirIntegral_two] at h
  push_cast at h ⊢
  convert h using 2
  simp [Nat.factorial]
  ring

end ClassicalAnalysis
