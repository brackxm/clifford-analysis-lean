/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.SpecialFunctions.AxialLaguerre

/-!
# The radial pairs of the general Clifford–Jacobi polynomials

Clifford-free.  [BDeSS06d, §3]: with the Clifford–Heaviside functions `P^± = ½(1 ± iω)` the weight
`(1 + x)^α (1 − x)^β` of Clifford analysis is the function of axial type
`F = (1 − ir)^α (1 + ir)^β P⁺ + (1 + ir)^α (1 − ir)^β P⁻`, `r = |x|`, the two terms complex conjugates.
On functions `u(r) P⁺ + v(r) P⁻` the negated Dirac operator is
`(u, v) ↦ (i(u′ + c(u − v)/r), −i(v′ − c(u − v)/r))`, `c = (m − 1)/2`
(`Transform/CliffordHeavisideAxial.lean`), and with the weights
`w_σ(γ, δ; r) = (1 − σir)^γ (1 + σir)^δ`, `σ = ±1` (`jacobiAxialWeight`), whose derivative is
`w_σ(γ − 1, δ − 1; r)(σi(δ − γ) + (γ + δ) r)` (`hasDerivAt_jacobiAxialWeight`), the `ℓ`-th power of this
operator maps `(w_σ(α, β) A₀, w_σ(α, β) B₀)` to `r^{−ℓ} w_σ(α − ℓ, β − ℓ)(A_ℓ, B_ℓ)` with complex polynomials

`A_{ℓ+1} = i(−ℓ(1 + r²)A_ℓ + r(σi(β − α) + (α + β − 2ℓ)r)A_ℓ + r(1 + r²)A_ℓ′ + c(1 + r²)(A_ℓ − B_ℓ))`,
`B_{ℓ+1} = −i(−ℓ(1 + r²)B_ℓ + r(σi(β − α) + (α + β − 2ℓ)r)B_ℓ + r(1 + r²)B_ℓ′ − c(1 + r²)(A_ℓ − B_ℓ))`

(`jacobiAxialStep`, `jacobiAxialPair`; the derivative step `jacobiAxialU_step`, `jacobiAxialV_step`).  The
general Clifford–Jacobi polynomials of [BDeSS06d] are the pair of `(1 − ir)^α(1 + ir)^β P⁺` read in the vector
variable: `J⁺_ℓ(x) = A_ℓ(ix)`, `J⁻_ℓ(x) = B_ℓ(−ix)` (`jacobiCliffordPlus`, `jacobiCliffordMinus`); the pair of the
conjugate term is the swapped complex conjugate (`jacobiAxialPair_swap`).

## Main results

* `jacobiAxialU_step`, `jacobiAxialV_step` — the derivative step, for `r > 0`;
* `jacobiCliffordPlus_one`, …, `jacobiCliffordMinus_two` — `J^±_1`, `J^±_2` as in the preprint of [BDeSS06d];
* `natDegree_jacobiCliffordPlus_le`, `natDegree_jacobiCliffordMinus_le` — degree at most `2ℓ`;
* `conj_jacobiAxialWeight` — the two weights are complex conjugates.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Polynomial Complex Set Filter Topology

namespace ClassicalAnalysis

/-! ## The weights -/

/-- **The axial Jacobi weight** `w_σ(γ, δ; r) = (1 − σir)^γ (1 + σir)^δ`. -/
def jacobiAxialWeight (σ γ δ r : ℝ) : ℂ :=
  (1 - (σ : ℂ) * I * r) ^ (γ : ℂ) * (1 + (σ : ℂ) * I * r) ^ (δ : ℂ)

theorem one_sub_mul_I_mem_slitPlane (s r : ℝ) : (1 - (s : ℂ) * I * r) ∈ slitPlane := by
  refine Or.inl ?_
  simp

theorem one_add_mul_I_mem_slitPlane (s r : ℝ) : (1 + (s : ℂ) * I * r) ∈ slitPlane := by
  refine Or.inl ?_
  simp

theorem one_sub_mul_I_ne_zero (s r : ℝ) : (1 - (s : ℂ) * I * r) ≠ 0 :=
  slitPlane_ne_zero (one_sub_mul_I_mem_slitPlane s r)

theorem one_add_mul_I_ne_zero (s r : ℝ) : (1 + (s : ℂ) * I * r) ≠ 0 :=
  slitPlane_ne_zero (one_add_mul_I_mem_slitPlane s r)

/-- `z^γ = z^{γ−1} z` for `z ≠ 0`. -/
theorem cpow_ofReal_eq_cpow_sub_one_mul {z : ℂ} (hz : z ≠ 0) (γ : ℝ) :
    z ^ (γ : ℂ) = z ^ ((γ - 1 : ℝ) : ℂ) * z := by
  conv_lhs => rw [show (γ : ℂ) = ((γ - 1 : ℝ) : ℂ) + 1 by push_cast; ring]
  rw [cpow_add _ _ hz, cpow_one]

/-- `w_σ(γ, δ; r) = w_σ(γ − 1, δ − 1; r)(1 + r²)` for `σ² = 1`. -/
theorem jacobiAxialWeight_eq_mul {σ : ℝ} (hσ : σ * σ = 1) (γ δ r : ℝ) :
    jacobiAxialWeight σ γ δ r = jacobiAxialWeight σ (γ - 1) (δ - 1) r * (1 + (r : ℂ) ^ 2) := by
  rw [jacobiAxialWeight, jacobiAxialWeight, cpow_ofReal_eq_cpow_sub_one_mul (one_sub_mul_I_ne_zero σ r) γ,
    cpow_ofReal_eq_cpow_sub_one_mul (one_add_mul_I_ne_zero σ r) δ]
  have hσ' : (σ : ℂ) * σ = 1 := by exact_mod_cast hσ
  have : (1 - (σ : ℂ) * I * r) * (1 + (σ : ℂ) * I * r) = 1 + (r : ℂ) ^ 2 := by
    linear_combination (-(I ^ 2) * (r : ℂ) ^ 2) * hσ' + (-(r : ℂ) ^ 2) * I_sq
  rw [← this]; ring

/-- **The derivative of the weight**: `w_σ(γ, δ)′ = w_σ(γ − 1, δ − 1)(σi(δ − γ) + (γ + δ)r)`, `σ² = 1`. -/
theorem hasDerivAt_jacobiAxialWeight {σ : ℝ} (hσ : σ * σ = 1) (γ δ r : ℝ) :
    HasDerivAt (fun t : ℝ => jacobiAxialWeight σ γ δ t)
      (jacobiAxialWeight σ (γ - 1) (δ - 1) r * ((σ : ℂ) * I * (δ - γ) + (γ + δ) * r)) r := by
  have h1 : HasDerivAt (fun z : ℂ => (1 - (σ : ℂ) * I * z) ^ (γ : ℂ))
      ((γ : ℂ) * (1 - (σ : ℂ) * I * r) ^ ((γ : ℂ) - 1) * (-((σ : ℂ) * I))) (r : ℂ) := by
    have := ((hasDerivAt_id (r : ℂ)).const_mul ((σ : ℂ) * I)).const_sub 1
    simpa using this.cpow_const (c := (γ : ℂ)) (one_sub_mul_I_mem_slitPlane σ r)
  have h2 : HasDerivAt (fun z : ℂ => (1 + (σ : ℂ) * I * z) ^ (δ : ℂ))
      ((δ : ℂ) * (1 + (σ : ℂ) * I * r) ^ ((δ : ℂ) - 1) * ((σ : ℂ) * I)) (r : ℂ) := by
    have := ((hasDerivAt_id (r : ℂ)).const_mul ((σ : ℂ) * I)).const_add 1
    simpa using this.cpow_const (c := (δ : ℂ)) (one_add_mul_I_mem_slitPlane σ r)
  have h := (h1.mul h2).comp_ofReal
  refine h.congr_deriv ?_
  have hσ' : (σ : ℂ) * σ = 1 := by exact_mod_cast hσ
  rw [jacobiAxialWeight, cpow_ofReal_eq_cpow_sub_one_mul (one_sub_mul_I_ne_zero σ r) γ,
    cpow_ofReal_eq_cpow_sub_one_mul (one_add_mul_I_ne_zero σ r) δ]
  push_cast
  linear_combination (-((1 - (σ : ℂ) * I * r) ^ ((γ : ℂ) - 1) * (1 + (σ : ℂ) * I * r) ^ ((δ : ℂ) - 1)) *
    r * (γ + δ) * I ^ 2) * hσ' +
    (-((1 - (σ : ℂ) * I * r) ^ ((γ : ℂ) - 1) * (1 + (σ : ℂ) * I * r) ^ ((δ : ℂ) - 1)) * r * (γ + δ)) * I_sq

/-- **The two weights are complex conjugates**: `conj w_σ(γ, δ; r) = w_{−σ}(γ, δ; r)`. -/
theorem conj_jacobiAxialWeight (σ γ δ r : ℝ) :
    starRingEnd ℂ (jacobiAxialWeight σ γ δ r) = jacobiAxialWeight (-σ) γ δ r := by
  have hne : ∀ s : ℝ, (1 - (s : ℂ) * I * r).arg ≠ Real.pi := fun s h => by
    have := (mem_slitPlane_iff_arg.1 (one_sub_mul_I_mem_slitPlane s r)).1; exact this h
  have hne' : ∀ s : ℝ, (1 + (s : ℂ) * I * r).arg ≠ Real.pi := fun s h => by
    have := (mem_slitPlane_iff_arg.1 (one_add_mul_I_mem_slitPlane s r)).1; exact this h
  rw [jacobiAxialWeight, jacobiAxialWeight, map_mul]
  have c1 : starRingEnd ℂ ((1 - (σ : ℂ) * I * r) ^ (γ : ℂ)) = (1 - ((-σ : ℝ) : ℂ) * I * r) ^ (γ : ℂ) := by
    have h := cpow_conj (1 - ((-σ : ℝ) : ℂ) * I * r) (γ : ℂ) (hne (-σ))
    rw [conj_ofReal] at h
    rw [h]
    congr 2
    simp only [map_sub, map_one, map_mul, map_neg, conj_ofReal, conj_I, ofReal_neg]
    ring
  have c2 : starRingEnd ℂ ((1 + (σ : ℂ) * I * r) ^ (δ : ℂ)) = (1 + ((-σ : ℝ) : ℂ) * I * r) ^ (δ : ℂ) := by
    have h := cpow_conj (1 + ((-σ : ℝ) : ℂ) * I * r) (δ : ℂ) (hne' (-σ))
    rw [conj_ofReal] at h
    rw [h]
    congr 2
    simp only [map_add, map_one, map_mul, map_neg, conj_ofReal, conj_I, ofReal_neg]
    ring
  rw [c1, c2]

/-- `w_σ(γ, 0) w_σ(0, δ) = w_σ(γ, δ)`: `(1 + x)^γ (1 − x)^δ` in the axial components. -/
theorem jacobiAxialWeight_mul_zero (σ γ δ r : ℝ) :
    jacobiAxialWeight σ γ 0 r * jacobiAxialWeight σ 0 δ r = jacobiAxialWeight σ γ δ r := by
  simp [jacobiAxialWeight]

/-- **`w_σ(β, β; r) = (1 + r²)^β`** for `σ² = 1`: `(1 − σir)^β (1 + σir)^β = (1 + r²)^β`. -/
theorem jacobiAxialWeight_self {σ : ℝ} (hσ : σ * σ = 1) (β r : ℝ) :
    jacobiAxialWeight σ β β r = (((1 + r ^ 2) ^ β : ℝ) : ℂ) := by
  set z : ℂ := 1 - (σ : ℂ) * I * r with hz
  have hconj : (1 + (σ : ℂ) * I * r) = starRingEnd ℂ z := by
    simp only [hz, map_sub, map_one, map_mul, conj_ofReal, conj_I]; ring
  have harg : z.arg ≠ Real.pi := (mem_slitPlane_iff_arg.1 (one_sub_mul_I_mem_slitPlane σ r)).1
  have hcp : (starRingEnd ℂ z) ^ (β : ℂ) = starRingEnd ℂ (z ^ (β : ℂ)) := by
    rw [conj_cpow z _ harg, conj_ofReal]
  have hn : ‖z‖ ^ 2 = 1 + r ^ 2 := by
    rw [← normSq_eq_norm_sq, hz, normSq_apply]
    simp only [sub_re, one_re, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, zero_mul,
      sub_im, one_im, mul_im, zero_add, zero_sub]
    nlinarith [hσ]
  rw [jacobiAxialWeight, ← hz, hconj, hcp, mul_conj, normSq_eq_norm_sq, norm_cpow_real]
  congr 1
  rw [← hn, sq, sq, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]

/-- **`w_σ(β + 1, β; r) = (1 − σir)(1 + r²)^β`** for `σ² = 1`: `(1 + x)^{β+1}(1 − x)^β = (1 + x)(1 + |x|²)^β`
in the axial components. -/
theorem jacobiAxialWeight_succ_self {σ : ℝ} (hσ : σ * σ = 1) (β r : ℝ) :
    jacobiAxialWeight σ (β + 1) β r = (1 - (σ : ℂ) * I * r) * (((1 + r ^ 2) ^ β : ℝ) : ℂ) := by
  rw [← jacobiAxialWeight_self hσ β r, jacobiAxialWeight, jacobiAxialWeight,
    show ((β + 1 : ℝ) : ℂ) = (β : ℂ) + 1 by push_cast; ring, cpow_add _ _ (one_sub_mul_I_ne_zero σ r), cpow_one]
  ring

/-! ## The radial pairs -/

/-- One step of the recurrence of the radial pairs at step `ℓ`, sign `σ`:
`A ↦ i(−ℓ(1 + r²)A + r(σi(β − α) + (α + β − 2ℓ)r)A + r(1 + r²)A′ + c(1 + r²)(A − B))`,
`B ↦ −i(−ℓ(1 + r²)B + r(σi(β − α) + (α + β − 2ℓ)r)B + r(1 + r²)B′ − c(1 + r²)(A − B))`, `c = (m − 1)/2`. -/
def jacobiAxialStep (m : ℕ) (σ α β : ℝ) (ℓ : ℕ) (p : ℂ[X] × ℂ[X]) : ℂ[X] × ℂ[X] :=
  (C I * (-(C (ℓ : ℂ) * (1 + X ^ 2) * p.1) +
      X * (C ((σ : ℂ) * I * (β - α)) + C ((α + β - 2 * ℓ : ℝ) : ℂ) * X) * p.1 +
      X * (1 + X ^ 2) * derivative p.1 + C (((m : ℂ) - 1) / 2) * (1 + X ^ 2) * (p.1 - p.2)),
    C (-I) * (-(C (ℓ : ℂ) * (1 + X ^ 2) * p.2) +
      X * (C ((σ : ℂ) * I * (β - α)) + C ((α + β - 2 * ℓ : ℝ) : ℂ) * X) * p.2 +
      X * (1 + X ^ 2) * derivative p.2 - C (((m : ℂ) - 1) / 2) * (1 + X ^ 2) * (p.1 - p.2)))

/-- **The radial pairs** `(A_ℓ, B_ℓ)` of the weight `w_σ(α, β)` from the initial pair `p₀`. -/
def jacobiAxialPair (m : ℕ) (σ α β : ℝ) (p₀ : ℂ[X] × ℂ[X]) : ℕ → ℂ[X] × ℂ[X]
  | 0 => p₀
  | ℓ + 1 => jacobiAxialStep m σ α β ℓ (jacobiAxialPair m σ α β p₀ ℓ)

/-- The first component `r^{−ℓ} w_σ(α − ℓ, β − ℓ; r) A_ℓ(r)`. -/
def jacobiAxialU (m : ℕ) (σ α β : ℝ) (p₀ : ℂ[X] × ℂ[X]) (ℓ : ℕ) (r : ℝ) : ℂ :=
  ((r ^ (-(ℓ : ℝ)) : ℝ) : ℂ) * jacobiAxialWeight σ (α - ℓ) (β - ℓ) r *
    (jacobiAxialPair m σ α β p₀ ℓ).1.eval (r : ℂ)

/-- The second component `r^{−ℓ} w_σ(α − ℓ, β − ℓ; r) B_ℓ(r)`. -/
def jacobiAxialV (m : ℕ) (σ α β : ℝ) (p₀ : ℂ[X] × ℂ[X]) (ℓ : ℕ) (r : ℝ) : ℂ :=
  ((r ^ (-(ℓ : ℝ)) : ℝ) : ℂ) * jacobiAxialWeight σ (α - ℓ) (β - ℓ) r *
    (jacobiAxialPair m σ α β p₀ ℓ).2.eval (r : ℂ)

theorem jacobiAxialPair_zero (m : ℕ) (σ α β : ℝ) (p₀ : ℂ[X] × ℂ[X]) : jacobiAxialPair m σ α β p₀ 0 = p₀ := rfl

theorem jacobiAxialPair_succ (m : ℕ) (σ α β : ℝ) (p₀ : ℂ[X] × ℂ[X]) (ℓ : ℕ) :
    jacobiAxialPair m σ α β p₀ (ℓ + 1) = jacobiAxialStep m σ α β ℓ (jacobiAxialPair m σ α β p₀ ℓ) := rfl

/-- The derivative of `r^{−ℓ} w_σ(γ, δ; r) q(r)`, `r > 0`:
`r^{−ℓ−1} w_σ(γ − 1, δ − 1; r)(−ℓ(1 + r²)q + r(σi(δ − γ) + (γ + δ)r)q + r(1 + r²)q′)`. -/
theorem hasDerivAt_rpow_mul_jacobiAxialWeight_mul_eval {σ : ℝ} (hσ : σ * σ = 1) (ℓ : ℕ) (γ δ : ℝ)
    (q : ℂ[X]) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun t : ℝ => ((t ^ (-(ℓ : ℝ)) : ℝ) : ℂ) * jacobiAxialWeight σ γ δ t * q.eval (t : ℂ))
      (((r ^ (-((ℓ + 1 : ℕ) : ℝ)) : ℝ) : ℂ) * jacobiAxialWeight σ (γ - 1) (δ - 1) r *
        (-(ℓ : ℂ) * (1 + (r : ℂ) ^ 2) * q.eval (r : ℂ) +
          r * ((σ : ℂ) * I * (δ - γ) + (γ + δ) * r) * q.eval (r : ℂ) +
          r * (1 + (r : ℂ) ^ 2) * (derivative q).eval (r : ℂ))) r := by
  have h1 : HasDerivAt (fun t : ℝ => t ^ (-(ℓ : ℝ))) (-(ℓ : ℝ) * r ^ (-(ℓ : ℝ) - 1)) r :=
    Real.hasDerivAt_rpow_const (Or.inl hr.ne')
  have h := ((h1.ofReal_comp).mul (hasDerivAt_jacobiAxialWeight hσ γ δ r)).mul (hasDerivAt_eval_ofReal q r)
  refine h.congr_deriv ?_
  simp only [Pi.mul_apply]
  have e1 : r ^ (-(ℓ : ℝ) - 1) = r ^ (-((ℓ + 1 : ℕ) : ℝ)) := by push_cast; ring_nf
  have e2 : r ^ (-(ℓ : ℝ)) = r ^ (-((ℓ + 1 : ℕ) : ℝ)) * r := by
    rw [← Real.rpow_add_one hr.ne']; push_cast; ring_nf
  rw [e1, e2, jacobiAxialWeight_eq_mul hσ γ δ r]
  push_cast
  ring

/-- **The derivative step of the first component**: for `r > 0`,
`i(U_ℓ′(r) + c(U_ℓ(r) − V_ℓ(r))/r) = U_{ℓ+1}(r)`, `c = (m − 1)/2`. -/
theorem jacobiAxialU_step (m : ℕ) {σ : ℝ} (hσ : σ * σ = 1) (α β : ℝ) (p₀ : ℂ[X] × ℂ[X]) (ℓ : ℕ) {r : ℝ}
    (hr : 0 < r) :
    I * (deriv (jacobiAxialU m σ α β p₀ ℓ) r +
        (((m : ℂ) - 1) / 2) * (jacobiAxialU m σ α β p₀ ℓ r - jacobiAxialV m σ α β p₀ ℓ r) / r) =
      jacobiAxialU m σ α β p₀ (ℓ + 1) r := by
  have hd := hasDerivAt_rpow_mul_jacobiAxialWeight_mul_eval hσ ℓ (α - ℓ) (β - ℓ)
    (jacobiAxialPair m σ α β p₀ ℓ).1 hr
  have hfun : jacobiAxialU m σ α β p₀ ℓ = fun t : ℝ => ((t ^ (-(ℓ : ℝ)) : ℝ) : ℂ) *
      jacobiAxialWeight σ (α - ℓ) (β - ℓ) t * (jacobiAxialPair m σ α β p₀ ℓ).1.eval (t : ℂ) := rfl
  rw [hfun, hd.deriv]
  simp only [jacobiAxialU, jacobiAxialV, jacobiAxialPair_succ, jacobiAxialStep, eval_mul, eval_add, eval_sub,
    eval_neg, eval_pow, eval_X, eval_C, eval_one]
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have e0 : α - ((ℓ + 1 : ℕ) : ℝ) = α - ℓ - 1 := by push_cast; ring
  have e0' : β - ((ℓ + 1 : ℕ) : ℝ) = β - ℓ - 1 := by push_cast; ring
  have e2 : r ^ (-(ℓ : ℝ)) = r ^ (-((ℓ + 1 : ℕ) : ℝ)) * r := by
    rw [← Real.rpow_add_one hr.ne']; push_cast; ring_nf
  rw [e0, e0', e2, jacobiAxialWeight_eq_mul hσ (α - ℓ) (β - ℓ) r]
  push_cast
  field_simp
  ring

/-- **The derivative step of the second component**: for `r > 0`,
`−i(V_ℓ′(r) − c(U_ℓ(r) − V_ℓ(r))/r) = V_{ℓ+1}(r)`, `c = (m − 1)/2`. -/
theorem jacobiAxialV_step (m : ℕ) {σ : ℝ} (hσ : σ * σ = 1) (α β : ℝ) (p₀ : ℂ[X] × ℂ[X]) (ℓ : ℕ) {r : ℝ}
    (hr : 0 < r) :
    -I * (deriv (jacobiAxialV m σ α β p₀ ℓ) r -
        (((m : ℂ) - 1) / 2) * (jacobiAxialU m σ α β p₀ ℓ r - jacobiAxialV m σ α β p₀ ℓ r) / r) =
      jacobiAxialV m σ α β p₀ (ℓ + 1) r := by
  have hd := hasDerivAt_rpow_mul_jacobiAxialWeight_mul_eval hσ ℓ (α - ℓ) (β - ℓ)
    (jacobiAxialPair m σ α β p₀ ℓ).2 hr
  have hfun : jacobiAxialV m σ α β p₀ ℓ = fun t : ℝ => ((t ^ (-(ℓ : ℝ)) : ℝ) : ℂ) *
      jacobiAxialWeight σ (α - ℓ) (β - ℓ) t * (jacobiAxialPair m σ α β p₀ ℓ).2.eval (t : ℂ) := rfl
  rw [hfun, hd.deriv]
  simp only [jacobiAxialU, jacobiAxialV, jacobiAxialPair_succ, jacobiAxialStep, eval_mul, eval_add, eval_sub,
    eval_neg, eval_pow, eval_X, eval_C, eval_one]
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have e0 : α - ((ℓ + 1 : ℕ) : ℝ) = α - ℓ - 1 := by push_cast; ring
  have e0' : β - ((ℓ + 1 : ℕ) : ℝ) = β - ℓ - 1 := by push_cast; ring
  have e2 : r ^ (-(ℓ : ℝ)) = r ^ (-((ℓ + 1 : ℕ) : ℝ)) * r := by
    rw [← Real.rpow_add_one hr.ne']; push_cast; ring_nf
  rw [e0, e0', e2, jacobiAxialWeight_eq_mul hσ (α - ℓ) (β - ℓ) r]
  push_cast
  field_simp
  ring

/-! ## The pairs of the conjugate term -/

/-- The step with `−σ` on the swapped conjugate pair is the swapped conjugate of the step with `σ`. -/
theorem jacobiAxialStep_swap (m : ℕ) (σ α β : ℝ) (ℓ : ℕ) (p : ℂ[X] × ℂ[X]) :
    jacobiAxialStep m (-σ) α β ℓ (p.2.map (starRingEnd ℂ), p.1.map (starRingEnd ℂ)) =
      ((jacobiAxialStep m σ α β ℓ p).2.map (starRingEnd ℂ), (jacobiAxialStep m σ α β ℓ p).1.map (starRingEnd ℂ)) := by
  have hc : (starRingEnd ℂ) (((m : ℂ) - 1) / 2) = ((m : ℂ) - 1) / 2 := by
    rw [map_div₀, map_sub, map_natCast, map_one, map_ofNat]
  simp only [jacobiAxialStep, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_sub,
    Polynomial.map_neg, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, Polynomial.map_one, conj_I,
    conj_ofReal, hc, Polynomial.derivative_map, Prod.mk.injEq, map_mul, map_sub, map_natCast, map_neg]
  push_cast
  simp only [map_add, map_sub, map_mul, map_neg, map_natCast, map_ofNat, Polynomial.map_natCast]
  constructor <;> ring

/-- **The pairs of the conjugate weight are the swapped conjugates**:
`(A^{(−1)}_ℓ, B^{(−1)}_ℓ)` from `(0, 1)` is `(B̄_ℓ, Ā_ℓ)` of `(A^{(1)}_ℓ, B^{(1)}_ℓ)` from `(1, 0)`. -/
theorem jacobiAxialPair_swap (m : ℕ) (α β : ℝ) (ℓ : ℕ) :
    jacobiAxialPair m (-1) α β (0, 1) ℓ =
      ((jacobiAxialPair m 1 α β (1, 0) ℓ).2.map (starRingEnd ℂ),
        (jacobiAxialPair m 1 α β (1, 0) ℓ).1.map (starRingEnd ℂ)) := by
  induction ℓ with
  | zero => simp [jacobiAxialPair_zero]
  | succ ℓ ih => rw [jacobiAxialPair_succ, jacobiAxialPair_succ, ih, jacobiAxialStep_swap]

/-! ## The general Clifford–Jacobi polynomials in the vector variable -/

/-- **`J⁺_{ℓ,α,β}`** [BDeSS06d, §3]: the `P⁺`-polynomial of `(1 − ir)^α(1 + ir)^β P⁺`, `J⁺_ℓ(x) = A_ℓ(ix)`. -/
def jacobiCliffordPlus (m : ℕ) (α β : ℝ) (ℓ : ℕ) : ℂ[X] :=
  (jacobiAxialPair m 1 α β (1, 0) ℓ).1.comp (C I * X)

/-- **`J⁻_{ℓ,α,β}`** [BDeSS06d, §3]: the `P⁻`-polynomial of `(1 − ir)^α(1 + ir)^β P⁺`, `J⁻_ℓ(x) = B_ℓ(−ix)`. -/
def jacobiCliffordMinus (m : ℕ) (α β : ℝ) (ℓ : ℕ) : ℂ[X] :=
  (jacobiAxialPair m 1 α β (1, 0) ℓ).2.comp (C (-I) * X)

theorem eval_jacobiCliffordPlus (m : ℕ) (α β : ℝ) (ℓ : ℕ) (z : ℂ) :
    (jacobiCliffordPlus m α β ℓ).eval z = (jacobiAxialPair m 1 α β (1, 0) ℓ).1.eval (I * z) := by
  simp [jacobiCliffordPlus, eval_comp]

theorem eval_jacobiCliffordMinus (m : ℕ) (α β : ℝ) (ℓ : ℕ) (z : ℂ) :
    (jacobiCliffordMinus m α β ℓ).eval z = (jacobiAxialPair m 1 α β (1, 0) ℓ).2.eval (-I * z) := by
  simp [jacobiCliffordMinus, eval_comp]

/-- `J⁺_0 = 1`, `J⁻_0 = 0` [BDeSS06d, §3]. -/
theorem jacobiCliffordPlus_zero (m : ℕ) (α β : ℝ) : jacobiCliffordPlus m α β 0 = 1 := by
  simp [jacobiCliffordPlus, jacobiAxialPair_zero]

theorem jacobiCliffordMinus_zero (m : ℕ) (α β : ℝ) : jacobiCliffordMinus m α β 0 = 0 := by
  simp [jacobiCliffordMinus, jacobiAxialPair_zero]

/-- **`J⁺_1`** [BDeSS06d, preprint, p. 15]: `−(i/2)(1 − m) + i(α − β)x + (−i(α + β) + (i/2)(1 − m))x²`. -/
theorem jacobiCliffordPlus_one (m : ℕ) (α β : ℝ) :
    jacobiCliffordPlus m α β 1 = C (-(I / 2) * (1 - m)) + C (I * (α - β)) * X +
      C (-I * (α + β) + I / 2 * (1 - m)) * X ^ 2 := by
  refine Polynomial.funext fun z => ?_
  rw [eval_jacobiCliffordPlus]
  simp [jacobiAxialPair_succ, jacobiAxialPair_zero, jacobiAxialStep]
  ring_nf
  simp only [I_pow_reduce]
  ring_nf

/-- **`J⁻_1`** [BDeSS06d, preprint, p. 15]: `−(i/2)(1 − m) + (i/2)(1 − m)x²`. -/
theorem jacobiCliffordMinus_one (m : ℕ) (α β : ℝ) :
    jacobiCliffordMinus m α β 1 = C (-(I / 2) * (1 - m)) + C (I / 2 * (1 - m)) * X ^ 2 := by
  refine Polynomial.funext fun z => ?_
  rw [eval_jacobiCliffordMinus]
  simp [jacobiAxialPair_succ, jacobiAxialPair_zero, jacobiAxialStep]
  ring_nf
  simp only [I_pow_reduce]
  ring_nf

/-- **`J⁺_2`** [BDeSS06d, preprint, p. 16], as printed. -/
theorem jacobiCliffordPlus_two (m : ℕ) (α β : ℝ) :
    jacobiCliffordPlus m α β 2 = C (-(1 / 2) * (1 - m : ℂ)) + C ((1 - m) * (α - β) : ℂ) * X +
      C ((-α * (α - 1) - β * (β - 1) + 2 * α * β - (1 - m) * (α + β - 1) : ℝ) : ℂ) * X ^ 2 +
      C ((2 * α * (α - 1) - 2 * β * (β - 1) + (1 - m) * (β - α) : ℝ) : ℂ) * X ^ 3 +
      C ((-α * (α - 1) - β * (β - 1) - 2 * α * β + (1 - m) * (α + β - 1 / 2) : ℝ) : ℂ) * X ^ 4 := by
  refine Polynomial.funext fun z => ?_
  rw [eval_jacobiCliffordPlus]
  simp [jacobiAxialPair_succ, jacobiAxialPair_zero, jacobiAxialStep]
  ring_nf
  simp only [I_pow_reduce]
  ring_nf

/-- **`J⁻_2`** [BDeSS06d, preprint, p. 16]: `½(1 − m) + (m − 1)x² + ((1 − m)/2)x⁴`. -/
theorem jacobiCliffordMinus_two (m : ℕ) (α β : ℝ) :
    jacobiCliffordMinus m α β 2 = C ((1 / 2) * (1 - m : ℂ)) + C ((m - 1 : ℂ)) * X ^ 2 +
      C (((1 - m) / 2 : ℂ)) * X ^ 4 := by
  refine Polynomial.funext fun z => ?_
  rw [eval_jacobiCliffordMinus]
  simp [jacobiAxialPair_succ, jacobiAxialPair_zero, jacobiAxialStep]
  ring_nf
  simp only [I_pow_reduce]
  ring_nf

/-! ## Degrees -/

theorem natDegree_jacobiAxialStep_le (m : ℕ) (σ α β : ℝ) (ℓ : ℕ) {p : ℂ[X] × ℂ[X]} {n : ℕ}
    (h1 : p.1.natDegree ≤ n) (h2 : p.2.natDegree ≤ n) :
    (jacobiAxialStep m σ α β ℓ p).1.natDegree ≤ n + 2 ∧ (jacobiAxialStep m σ α β ℓ p).2.natDegree ≤ n + 2 := by
  have hX2 : (1 + X ^ 2 : ℂ[X]).natDegree ≤ 2 := by
    refine (natDegree_add_le _ _).trans (max_le (by simp) ?_); exact natDegree_pow_le.trans (by simp)
  have hS : (X * (C ((σ : ℂ) * I * (β - α)) + C ((α + β - 2 * ℓ : ℝ) : ℂ) * X) : ℂ[X]).natDegree ≤ 2 := by
    refine natDegree_mul_le.trans ?_
    have : (C ((σ : ℂ) * I * (β - α)) + C ((α + β - 2 * ℓ : ℝ) : ℂ) * X : ℂ[X]).natDegree ≤ 1 :=
      (natDegree_add_le _ _).trans (max_le (by rw [natDegree_C]; exact zero_le_one)
        ((natDegree_C_mul_le _ _).trans natDegree_X_le))
    linarith [natDegree_X_le (R := ℂ)]
  have hd : ∀ q : ℂ[X], q.natDegree ≤ n → (X * (1 + X ^ 2) * derivative q).natDegree ≤ n + 2 := by
    intro q hq
    rcases Nat.eq_zero_or_pos q.natDegree with h0 | hpos
    · rw [eq_C_of_natDegree_eq_zero h0, derivative_C, mul_zero, natDegree_zero]; omega
    refine natDegree_mul_le.trans ?_
    have h3 : (X * (1 + X ^ 2) : ℂ[X]).natDegree ≤ 3 := natDegree_mul_le.trans (by linarith [natDegree_X_le (R := ℂ)])
    have h4 := natDegree_derivative_le q
    omega
  have hsub : (p.1 - p.2).natDegree ≤ n := (natDegree_sub_le _ _).trans (max_le h1 h2)
  constructor
  · refine natDegree_C_mul_le _ _ |>.trans ?_
    refine (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le
      ((natDegree_add_le _ _).trans (max_le ?_ ?_)) (hd _ h1))) ?_)
    · rw [natDegree_neg]; refine natDegree_mul_le.trans ?_
      have := (natDegree_C_mul_le (ℓ : ℂ) (1 + X ^ 2)).trans hX2
      linarith
    · exact natDegree_mul_le.trans (by linarith)
    · refine natDegree_mul_le.trans ?_
      have := (natDegree_C_mul_le (((m : ℂ) - 1) / 2) (1 + X ^ 2)).trans hX2
      linarith
  · refine natDegree_C_mul_le _ _ |>.trans ?_
    refine (natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le
      ((natDegree_add_le _ _).trans (max_le ?_ ?_)) (hd _ h2))) ?_)
    · rw [natDegree_neg]; refine natDegree_mul_le.trans ?_
      have := (natDegree_C_mul_le (ℓ : ℂ) (1 + X ^ 2)).trans hX2
      linarith
    · exact natDegree_mul_le.trans (by linarith)
    · refine natDegree_mul_le.trans ?_
      have := (natDegree_C_mul_le (((m : ℂ) - 1) / 2) (1 + X ^ 2)).trans hX2
      linarith

/-- The radial pairs from `(1, 0)` have degree at most `2ℓ`. -/
theorem natDegree_jacobiAxialPair_le (m : ℕ) (σ α β : ℝ) (ℓ : ℕ) :
    (jacobiAxialPair m σ α β (1, 0) ℓ).1.natDegree ≤ 2 * ℓ ∧
      (jacobiAxialPair m σ α β (1, 0) ℓ).2.natDegree ≤ 2 * ℓ := by
  induction ℓ with
  | zero => simp [jacobiAxialPair_zero]
  | succ ℓ ih =>
    rw [jacobiAxialPair_succ, show 2 * (ℓ + 1) = 2 * ℓ + 2 by ring]
    exact natDegree_jacobiAxialStep_le m σ α β ℓ ih.1 ih.2

/-- **`J⁺_ℓ` has degree at most `2ℓ`** [BDeSS06d, §3]. -/
theorem natDegree_jacobiCliffordPlus_le (m : ℕ) (α β : ℝ) (ℓ : ℕ) :
    (jacobiCliffordPlus m α β ℓ).natDegree ≤ 2 * ℓ :=
  (natDegree_comp_le).trans ((Nat.mul_le_mul (natDegree_jacobiAxialPair_le m 1 α β ℓ).1
    ((natDegree_C_mul_le I X).trans natDegree_X_le)).trans (mul_one _).le)

/-- **`J⁻_ℓ` has degree at most `2ℓ`** [BDeSS06d, §3]. -/
theorem natDegree_jacobiCliffordMinus_le (m : ℕ) (α β : ℝ) (ℓ : ℕ) :
    (jacobiCliffordMinus m α β ℓ).natDegree ≤ 2 * ℓ :=
  (natDegree_comp_le).trans ((Nat.mul_le_mul (natDegree_jacobiAxialPair_le m 1 α β ℓ).2
    ((natDegree_C_mul_le (-I) X).trans natDegree_X_le)).trans (mul_one _).le)

/-- **The degree can drop**: for `α + β = (1 − m)/2` the coefficient of `x²` in `J⁺_1` vanishes, so `J⁺_1` has degree
`< 2`. -/
theorem jacobiCliffordPlus_one_natDegree_lt (m : ℕ) {α β : ℝ} (h : α + β = (1 - m) / 2) :
    (jacobiCliffordPlus m α β 1).natDegree < 2 := by
  have hc : -I * ((α : ℂ) + β) + I / 2 * (1 - m) = 0 := by
    have : ((α : ℂ) + β) = (1 - m) / 2 := by exact_mod_cast h
    rw [this]; ring
  rw [jacobiCliffordPlus_one, hc, C_0, zero_mul, add_zero]
  exact lt_of_le_of_lt (natDegree_add_le _ _) (max_lt (by rw [natDegree_C]; norm_num)
    (lt_of_le_of_lt ((natDegree_C_mul_le _ _).trans natDegree_X_le) (by norm_num)))

/-- `w_σ(γ, δ) = w_{−σ}(δ, γ)`. -/
theorem jacobiAxialWeight_swap (σ γ δ r : ℝ) : jacobiAxialWeight σ γ δ r = jacobiAxialWeight (-σ) δ γ r := by
  simp only [jacobiAxialWeight]
  push_cast
  rw [mul_comm]
  congr 2 <;> ring

end ClassicalAnalysis
