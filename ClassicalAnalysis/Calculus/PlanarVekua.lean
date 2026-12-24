/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Calculus.InverseCoordinateDerivative
public import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# The radial Laplacians of the plane and the Vekua system

On an open set `Ξ` of the plane `(t₁, t₂)` off the line `t₂ = 0`, with `Δ_z = ∂²ₜ₁ + ∂²ₜ₂`
(`planarLaplacian`) and `D = Dₜ₂(1)`, `D̄ = D̄ₜ₂(1)` of `Calculus/InverseCoordinateDerivative.lean`,
the operators

`Δ_z + c D`,  `Δ_z + c D̄`   (`planeRadialLaplacian c`, `planeRadialLaplacian' c`)

are the Laplacian of `ℝ^{m+1}` on `g(x₀, r) Pₖ(x)` and on `g(x₀, r) ω Pₖ(x)` for `c = 2k + m − 1`
([PS10, (1)–(2)]; `Axial/RadialVariable.lean`).  This file proves their algebra, Clifford-free:

* `planeRadialLaplacian_iterate_eqOn`, `planeRadialLaplacian'_iterate_eqOn` — the expansion of
  [PS10, Lemma 2]: `(Δ_z + cD)ⁿ g = ∑ⱼ d(j) C(n, j) Dʲ Δ_zⁿ⁻ʲ g`, `d(j) = c(c − 2)⋯(c − 2j + 2)`,
  and the same with `D̄`;
* `planeRadialLaplacian_iterate_eqOn_zero` — [PS10, Proposition 1] in the plane: for
  `c = 2K`, `(Δ_z + cD)^{p+K} g = 0` when `Δ_zᵖ g = 0`, and the same with `D̄`;
* `planeRadialLaplacian_iterate_eqOn_of_cauchyRiemann`,
  `planeRadialLaplacian'_iterate_eqOn_of_cauchyRiemann`, `vekua_of_cauchyRiemann` — the proof
  of [PS10, Theorem 2] in the plane: if `Δ_zᵖ u`, `Δ_zᵖ v` satisfy the Cauchy–Riemann equations,
  then `(Δ_z + 2K D)^{p+K} u = (2K)!! C(p + K, K) A` and
  `(Δ_z + 2K D̄)^{p+K} v = (2K)!! C(p + K, K) B`, with `A = Dᴷ Δ_zᵖ u`, `B = D̄ᴷ Δ_zᵖ v` solving the
  Vekua-type system `∂ₜ₁A − ∂ₜ₂B = (2K/t₂) B`, `∂ₜ₁B + ∂ₜ₂A = 0`;
* `contDiffOn_holRe`, `holRe_holIm_cauchyRiemann` — the real and imaginary parts
  `u(t₁, t₂) = Re f(t₁ + it₂)`, `v = Im f(t₁ + it₂)` of a holomorphic `f` are smooth and satisfy the
  Cauchy–Riemann equations.

The algebra runs in `Module.End ℝ (smoothOnZero Ξ)`: `∂ₜ₁` commutes with `∂ₜ₂` and `1/t₂`, and
`A E = E A − 2E²` for `A = Δ_z` and `E = D` or `D̄` (Lemma 1 (i)–(ii) at `n = 1`), so
`add_smul_pow_eq_sum` expands the powers.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Complex
open scoped ContDiff

namespace ClassicalAnalysis

variable {Ξ : Set (Fin 2 → ℝ)}

/-! ## The operators -/

/-- **The Laplacian of the plane** `Δ_z g = ∂²ₜ₁ g + ∂²ₜ₂ g`. -/
def planarLaplacian (g : (Fin 2 → ℝ) → ℝ) : (Fin 2 → ℝ) → ℝ :=
  fun t => coordDeriv 0 (coordDeriv 0 g) t + coordDeriv 1 (coordDeriv 1 g) t

/-- `Δ_z + c D`, `D = (1/t₂) ∂ₜ₂`: the Laplacian of `ℝ^{m+1}` on `g(x₀, r) Pₖ(x)`, `c = 2k + m − 1`.
-/
def planeRadialLaplacian (c : ℝ) (g : (Fin 2 → ℝ) → ℝ) : (Fin 2 → ℝ) → ℝ :=
  planarLaplacian g + c • invCoordDeriv 1 g

/-- `Δ_z + c D̄`, `D̄ g = ∂ₜ₂ (g/t₂)`: the Laplacian of `ℝ^{m+1}` on `g(x₀, r) ω Pₖ(x)`. -/
def planeRadialLaplacian' (c : ℝ) (g : (Fin 2 → ℝ) → ℝ) : (Fin 2 → ℝ) → ℝ :=
  planarLaplacian g + c • derivInvCoord 1 g

/-- The coefficient `d(j) = c(c − 2)⋯(c − 2j + 2)` of [PS10, Lemma 2] (`c = 2k + m − 1`). -/
def lemmaTwoCoeff (c : ℝ) (j : ℕ) : ℝ := ∏ i ∈ Finset.range j, (c - 2 * i)

/-- `d(j) = 0` for `c = 2K` and `j > K`. -/
theorem lemmaTwoCoeff_two_mul_eq_zero {K j : ℕ}
    (hj : K < j) : lemmaTwoCoeff (2 * K) j = 0 :=
  Finset.prod_eq_zero (Finset.mem_range.2 hj) (by ring)

/-- `d(K) = (2K)!! = 2ᴷ K!` for `c = 2K`. -/
theorem lemmaTwoCoeff_two_mul_self (K : ℕ) :
    lemmaTwoCoeff (2 * K) K = 2 ^ K * K.factorial := by
  rw [lemmaTwoCoeff, Nat.factorial_eq_prod_range_add_one, Nat.cast_prod,
    show (2 : ℝ) ^ K = ∏ _i ∈ Finset.range K, (2 : ℝ) by simp, ← Finset.prod_mul_distrib,
    ← Finset.prod_range_reflect]
  refine Finset.prod_congr rfl fun i hi => ?_
  obtain ⟨k, rfl⟩ : ∃ k, K = i + 1 + k := ⟨K - i - 1, by have := Finset.mem_range.1 hi; omega⟩
  rw [show i + 1 + k - 1 - i = k by omega]
  push_cast
  ring

/-! ## Locality -/

section Congr

variable (hΞ : IsOpen Ξ) {f g : (Fin 2 → ℝ) → ℝ} (h : EqOn f g Ξ)
include hΞ h

private theorem planarLaplacian_congr : EqOn (planarLaplacian f) (planarLaplacian g) Ξ := fun t ht => by
  simp only [planarLaplacian, coordDeriv_congr hΞ 0 (coordDeriv_congr hΞ 0 h) ht,
    coordDeriv_congr hΞ 1 (coordDeriv_congr hΞ 1 h) ht]

private theorem invCoordDeriv_congr : EqOn (invCoordDeriv 1 f) (invCoordDeriv 1 g) Ξ := fun t ht => by
  simp only [invCoordDeriv, coordDeriv_congr hΞ 1 h ht]

private theorem derivInvCoord_congr : EqOn (derivInvCoord 1 f) (derivInvCoord 1 g) Ξ :=
  coordDeriv_congr hΞ 1 fun t ht => by simp only [h ht]

theorem planeRadialLaplacian_congr (c : ℝ) :
    EqOn (planeRadialLaplacian c f) (planeRadialLaplacian c g) Ξ := fun t ht => by
  simp only [planeRadialLaplacian, Pi.add_apply, Pi.smul_apply, planarLaplacian_congr hΞ h ht,
    invCoordDeriv_congr hΞ h ht]

theorem planeRadialLaplacian'_congr (c : ℝ) :
    EqOn (planeRadialLaplacian' c f) (planeRadialLaplacian' c g) Ξ := fun t ht => by
  simp only [planeRadialLaplacian', Pi.add_apply, Pi.smul_apply, planarLaplacian_congr hΞ h ht,
    derivInvCoord_congr hΞ h ht]

end Congr

@[simp]
theorem planarLaplacian_zero : planarLaplacian (0 : (Fin 2 → ℝ) → ℝ) = 0 := by
  funext t; simp [planarLaplacian]

/-- `(Δ_z + cD̄)ⁿ 0 = 0`. -/
theorem planeRadialLaplacian'_iterate_zero (c : ℝ) (n : ℕ) :
    (planeRadialLaplacian' c)^[n] (0 : (Fin 2 → ℝ) → ℝ) = 0 :=
  Function.iterate_fixed (by simp [planeRadialLaplacian']) n

/-- `(Δ_z + cD)ⁿ 0 = 0`. -/
theorem planeRadialLaplacian_iterate_zero (c : ℝ) (n : ℕ) :
    (planeRadialLaplacian c)^[n] (0 : (Fin 2 → ℝ) → ℝ) = 0 :=
  Function.iterate_fixed (by simp [planeRadialLaplacian]) n

/-! ## The endomorphisms of `C^∞(Ξ)` -/

section Endo

variable (hΞ : IsOpen Ξ) (hpos : ∀ t ∈ Ξ, t 1 ≠ 0)

/-- `∂ₜ₁`, `∂ₜ₂`, `1/t₂` and `Δ_z` on `C^∞(Ξ)`. -/
private abbrev P0 := smoothOnZeroPartial Ξ hΞ 0
private abbrev P1 := smoothOnZeroPartial Ξ hΞ 1
private abbrev Minv := invCoordMul Ξ hpos
private abbrev Lap := P0 hΞ * P0 hΞ + P1 hΞ * P1 hΞ

include hΞ hpos

private theorem p0_minv : P0 hΞ * Minv hpos = Minv hpos * P0 hΞ :=
  smoothOnZeroPartial_mul_invCoordMul_of_ne hΞ hpos (by decide)

private theorem p1_minv : P1 hΞ * Minv hpos = Minv hpos * P1 hΞ - Minv hpos * Minv hpos :=
  smoothOnZeroPartial_mul_invCoordMul hΞ hpos

omit hpos in
private theorem p0_p1 : P0 hΞ * P1 hΞ = P1 hΞ * P0 hΞ := smoothOnZeroPartial_comm hΞ 0 1

/-- `∂ₜ₁` commutes with `D = M∂ₜ₂`. -/
private theorem p0_E : P0 hΞ * (Minv hpos * P1 hΞ) = Minv hpos * P1 hΞ * P0 hΞ := by
  rw [← mul_assoc, p0_minv hΞ hpos, mul_assoc, p0_p1 hΞ, mul_assoc]

/-- `∂ₜ₁` commutes with `D̄ = ∂ₜ₂M`. -/
private theorem p0_E' : P0 hΞ * (P1 hΞ * Minv hpos) = P1 hΞ * Minv hpos * P0 hΞ := by
  rw [← mul_assoc, p0_p1 hΞ, mul_assoc, p0_minv hΞ hpos, ← mul_assoc]

private theorem lap_E : Lap hΞ * (Minv hpos * P1 hΞ) =
    Minv hpos * P1 hΞ * Lap hΞ - 2 • (Minv hpos * P1 hΞ * (Minv hpos * P1 hΞ)) := by
  have h1 := mul_mul_pow_mul_eq (R := Module.End ℝ (smoothOnZero Ξ)) (p1_minv hΞ hpos) 1
  simp only [pow_one, mul_one] at h1
  rw [add_mul, h1, mul_assoc, p0_E hΞ hpos, ← mul_assoc, p0_E hΞ hpos, mul_add, mul_assoc,
    mul_assoc]
  abel

private theorem lap_E' : Lap hΞ * (P1 hΞ * Minv hpos) =
    P1 hΞ * Minv hpos * Lap hΞ - 2 • (P1 hΞ * Minv hpos * (P1 hΞ * Minv hpos)) := by
  have h1 := mul_mul_pow_mul_eq' (R := Module.End ℝ (smoothOnZero Ξ)) (p1_minv hΞ hpos) 1
  simp only [pow_one, mul_one] at h1
  rw [add_mul, h1, mul_assoc, p0_E' hΞ hpos, ← mul_assoc, p0_E' hΞ hpos, mul_add, mul_assoc,
    mul_assoc]
  abel

omit hpos in
/-- `Δ_z` realizes `∂ₜ₁² + ∂ₜ₂²` on `C^∞(Ξ)`. -/
theorem realizesOn_planarLaplacian : RealizesOn Ξ planarLaplacian
    (smoothOnZeroPartial Ξ hΞ 0 * smoothOnZeroPartial Ξ hΞ 0 +
      smoothOnZeroPartial Ξ hΞ 1 * smoothOnZeroPartial Ξ hΞ 1) :=
  ((realizesOn_coordDeriv hΞ 0).comp (realizesOn_coordDeriv hΞ 0)).add
    ((realizesOn_coordDeriv hΞ 1).comp (realizesOn_coordDeriv hΞ 1))

private theorem realizesOn_planeRadialLaplacian (c : ℝ) :
    RealizesOn Ξ (planeRadialLaplacian c) (Lap hΞ + c • (Minv hpos * P1 hΞ)) :=
  (realizesOn_planarLaplacian hΞ).add ((realizesOn_invCoordDeriv hΞ hpos).smul c)

private theorem realizesOn_planeRadialLaplacian' (c : ℝ) :
    RealizesOn Ξ (planeRadialLaplacian' c) (Lap hΞ + c • (P1 hΞ * Minv hpos)) :=
  (realizesOn_planarLaplacian hΞ).add ((realizesOn_derivInvCoord hΞ hpos).smul c)

omit hΞ hpos in
/-- The value at a point of `(∑ⱼ aⱼ Eʲ Aⁿ⁻ʲ) F`. -/
private theorem sum_apply_eq {E A : Module.End ℝ (smoothOnZero Ξ)} (n : ℕ) (a : ℕ → ℝ)
    (F : smoothOnZero Ξ) (t : Fin 2 → ℝ) :
    ((∑ j ∈ Finset.range (n + 1), a j • (E ^ j * A ^ (n - j))) F : (Fin 2 → ℝ) → ℝ) t =
      ∑ j ∈ Finset.range (n + 1), a j * ((E ^ j * A ^ (n - j)) F : (Fin 2 → ℝ) → ℝ) t := by
  rw [LinearMap.sum_apply, Submodule.coe_sum, Finset.sum_apply]
  rfl

variable {g : (Fin 2 → ℝ) → ℝ} (hg : ContDiffOn ℝ ∞ g Ξ)
include hg

/-- **[PS10, Lemma 2 (i)], in the plane**: `(Δ_z + cD)ⁿ g = ∑ⱼ d(j) C(n, j) Dʲ Δ_zⁿ⁻ʲ g` on `Ξ`. -/
theorem planeRadialLaplacian_iterate_eqOn (c : ℝ) (n : ℕ) :
    EqOn ((planeRadialLaplacian c)^[n] g) (fun t => ∑ j ∈ Finset.range (n + 1),
      lemmaTwoCoeff c j * n.choose j * (invCoordDeriv 1)^[j] (planarLaplacian^[n - j] g) t) Ξ := by
  intro t ht
  rw [((realizesOn_planeRadialLaplacian hΞ hpos c).iterate n).apply hg ht,
    add_smul_pow_eq_sum (R := Module.End ℝ (smoothOnZero Ξ)) c (lap_E hΞ hpos) n, sum_apply_eq]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [(((realizesOn_invCoordDeriv hΞ hpos).iterate j).comp
    ((realizesOn_planarLaplacian hΞ).iterate (n - j))).apply hg ht, lemmaTwoCoeff, mul_comm
    (∏ i ∈ Finset.range j, (c - 2 * i))]

/-- **[PS10, Lemma 2 (ii)], in the plane**: `(Δ_z + cD̄)ⁿ g = ∑ⱼ d(j) C(n, j) D̄ʲ Δ_zⁿ⁻ʲ g` on `Ξ`.
-/
theorem planeRadialLaplacian'_iterate_eqOn (c : ℝ) (n : ℕ) :
    EqOn ((planeRadialLaplacian' c)^[n] g) (fun t => ∑ j ∈ Finset.range (n + 1),
      lemmaTwoCoeff c j * n.choose j * (derivInvCoord 1)^[j] (planarLaplacian^[n - j] g) t) Ξ := by
  intro t ht
  rw [((realizesOn_planeRadialLaplacian' hΞ hpos c).iterate n).apply hg ht,
    add_smul_pow_eq_sum (R := Module.End ℝ (smoothOnZero Ξ)) c (lap_E' hΞ hpos) n, sum_apply_eq]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [(((realizesOn_derivInvCoord hΞ hpos).iterate j).comp
    ((realizesOn_planarLaplacian hΞ).iterate (n - j))).apply hg ht, lemmaTwoCoeff, mul_comm
    (∏ i ∈ Finset.range j, (c - 2 * i))]

omit hpos in
/-- The terms of the expansion of `(Δ_z + 2K D)^{p+K} g` with `j ≠ K` vanish when
`Δ_z^{p+1} g = 0`: for `j < K` the power of `Δ_z` exceeds `p`, for `j > K` the coefficient is `0`.
-/
private theorem sum_eq_single_K {E : Module.End ℝ (smoothOnZero Ξ)} (p K : ℕ)
    (hL : (Lap hΞ ^ (p + 1)) (smoothOnZeroOf g hg) = 0) :
    (∑ j ∈ Finset.range (p + K + 1), ((p + K).choose j * ∏ i ∈ Finset.range j,
      ((2 * K : ℝ) - 2 * i)) • (E ^ j * Lap hΞ ^ (p + K - j))) (smoothOnZeroOf g hg) =
      (((p + K).choose K * lemmaTwoCoeff (2 * K) K : ℝ) • (E ^ K * Lap hΞ ^ p))
        (smoothOnZeroOf g hg) := by
  rw [LinearMap.sum_apply, Finset.sum_eq_single K]
  · rw [show p + K - K = p by omega, lemmaTwoCoeff]
  · intro j _ hjK
    rcases lt_or_gt_of_ne hjK with hlt | hgt
    · rw [LinearMap.smul_apply, mul_apply_eq_comp,
        show p + K - j = (K - j - 1) + (p + 1) by omega, pow_add, mul_apply_eq_comp, hL,
        map_zero, map_zero, smul_zero]
    · rw [show ∏ i ∈ Finset.range j, ((2 * K : ℝ) - 2 * i) = 0 from
        lemmaTwoCoeff_two_mul_eq_zero hgt, mul_zero, zero_smul, LinearMap.zero_apply]
  · intro h
    exact absurd (Finset.mem_range.2 (by omega)) h

omit hg in
/-- `(Δ_z + cD)ⁿ` and `(Δ_z + cD̄)ⁿ` keep functions smooth on `Ξ`. -/
theorem contDiffOn_planeRadialLaplacian_iterate {g : (Fin 2 → ℝ) → ℝ} (hg : ContDiffOn ℝ ∞ g Ξ)
    (c : ℝ) (n : ℕ) : ContDiffOn ℝ ∞ ((planeRadialLaplacian c)^[n] g) Ξ ∧
      ContDiffOn ℝ ∞ ((planeRadialLaplacian' c)^[n] g) Ξ :=
  ⟨contDiffOn_of_eqOn (((realizesOn_planeRadialLaplacian hΞ hpos c).iterate n)
      (eqOn_smoothOnZeroOf g hg)),
    contDiffOn_of_eqOn (((realizesOn_planeRadialLaplacian' hΞ hpos c).iterate n)
      (eqOn_smoothOnZeroOf g hg))⟩

omit hg in
/-- `Dᴷ Δ_zᵖ g` and `D̄ᴷ Δ_zᵖ g` are smooth on `Ξ`. -/
theorem contDiffOn_invCoordDeriv_iterate_planarLaplacian_iterate {g : (Fin 2 → ℝ) → ℝ}
    (hg : ContDiffOn ℝ ∞ g Ξ) (K p : ℕ) :
    ContDiffOn ℝ ∞ ((invCoordDeriv 1)^[K] (planarLaplacian^[p] g)) Ξ ∧
      ContDiffOn ℝ ∞ ((derivInvCoord 1)^[K] (planarLaplacian^[p] g)) Ξ :=
  ⟨contDiffOn_of_eqOn ((((realizesOn_invCoordDeriv hΞ hpos).iterate K).comp
      ((realizesOn_planarLaplacian hΞ).iterate p)) (eqOn_smoothOnZeroOf g hg)),
    contDiffOn_of_eqOn ((((realizesOn_derivInvCoord hΞ hpos).iterate K).comp
      ((realizesOn_planarLaplacian hΞ).iterate p)) (eqOn_smoothOnZeroOf g hg))⟩

end Endo

/-! ## [PS10, Proposition 1] and the proof of [PS10, Theorem 2] in the plane -/

section Collapse

variable (hΞ : IsOpen Ξ) (hpos : ∀ t ∈ Ξ, t 1 ≠ 0)

/-- `Δ_zᵖ g = 0` on `Ξ` as an identity in `C^∞(Ξ)`. -/
private theorem lap_pow_eq_zero {g : (Fin 2 → ℝ) → ℝ} (hg : ContDiffOn ℝ ∞ g Ξ) (p : ℕ)
    (h : ∀ t ∈ Ξ, planarLaplacian^[p] g t = 0) :
    (Lap hΞ ^ p) (smoothOnZeroOf g hg) = 0 := by
  ext t
  by_cases ht : t ∈ Ξ
  · rw [← ((realizesOn_planarLaplacian hΞ).iterate p).apply hg ht, h t ht]
    rfl
  · exact ((Lap hΞ ^ p) (smoothOnZeroOf g hg)).2.2 t ht

include hΞ hpos in
/-- **[PS11, Lemma 2], in the plane**: for `g` harmonic on `Ξ`, `(Δ_z + cD)ⁿ g = d(n) Dⁿ g` and
`(Δ_z + cD̄)ⁿ g = d(n) D̄ⁿ g` on `Ξ`, `d(n) = c(c − 2)⋯(c − 2n + 2)`. -/
theorem planeRadialLaplacian_iterate_eqOn_of_harmonic {g : (Fin 2 → ℝ) → ℝ}
    (hg : ContDiffOn ℝ ∞ g Ξ) (h : ∀ t ∈ Ξ, planarLaplacian g t = 0) (c : ℝ) (n : ℕ) :
    EqOn ((planeRadialLaplacian c)^[n] g)
      (fun t => lemmaTwoCoeff c n * (invCoordDeriv 1)^[n] g t) Ξ ∧
    EqOn ((planeRadialLaplacian' c)^[n] g)
      (fun t => lemmaTwoCoeff c n * (derivInvCoord 1)^[n] g t) Ξ := by
  have hL : Lap hΞ (smoothOnZeroOf g hg) = 0 := by
    simpa using lap_pow_eq_zero hΞ hg 1 (by simpa using h)
  have key : ∀ E : Module.End ℝ (smoothOnZero Ξ),
      (∑ j ∈ Finset.range (n + 1), ((n.choose j : ℝ) * ∏ i ∈ Finset.range j, (c - 2 * i)) •
        (E ^ j * Lap hΞ ^ (n - j))) (smoothOnZeroOf g hg) =
      lemmaTwoCoeff c n • (E ^ n) (smoothOnZeroOf g hg) := by
    intro E
    rw [LinearMap.sum_apply, Finset.sum_eq_single n]
    · simp [lemmaTwoCoeff]
    · intro j hj hjn
      have hj' : n - j = (n - j - 1) + 1 := by have := Finset.mem_range.1 hj; omega
      rw [LinearMap.smul_apply, mul_apply_eq_comp, hj', pow_succ, mul_apply_eq_comp, hL,
        map_zero, map_zero, smul_zero]
    · intro hn
      exact absurd (Finset.mem_range.2 (Nat.lt_succ_self n)) hn
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩
  · rw [((realizesOn_planeRadialLaplacian hΞ hpos c).iterate n).apply hg ht,
      add_smul_pow_eq_sum (R := Module.End ℝ (smoothOnZero Ξ)) c (lap_E hΞ hpos) n, key]
    beta_reduce
    rw [((realizesOn_invCoordDeriv hΞ hpos).iterate n).apply hg ht]
    rfl
  · rw [((realizesOn_planeRadialLaplacian' hΞ hpos c).iterate n).apply hg ht,
      add_smul_pow_eq_sum (R := Module.End ℝ (smoothOnZero Ξ)) c (lap_E' hΞ hpos) n, key]
    beta_reduce
    rw [((realizesOn_derivInvCoord hΞ hpos).iterate n).apply hg ht]
    rfl

include hΞ hpos in
/-- **[PS10, Proposition 1], in the plane**: for `c = 2K` and `Δ_zᵖ g = 0` on `Ξ`,
`(Δ_z + cD)^{p+K} g = 0` and `(Δ_z + cD̄)^{p+K} g = 0` on `Ξ`. -/
theorem planeRadialLaplacian_iterate_eqOn_zero {g : (Fin 2 → ℝ) → ℝ} (hg : ContDiffOn ℝ ∞ g Ξ)
    (p K : ℕ) (h : ∀ t ∈ Ξ, planarLaplacian^[p] g t = 0) :
    EqOn ((planeRadialLaplacian (2 * K))^[p + K] g) 0 Ξ ∧
      EqOn ((planeRadialLaplacian' (2 * K))^[p + K] g) 0 Ξ := by
  have hL := lap_pow_eq_zero hΞ hg p h
  have hzero : ∀ (E : Module.End ℝ (smoothOnZero Ξ)),
      (∑ j ∈ Finset.range (p + K + 1), ((p + K).choose j * ∏ i ∈ Finset.range j,
        ((2 * K : ℝ) - 2 * i)) • (E ^ j * Lap hΞ ^ (p + K - j))) (smoothOnZeroOf g hg) = 0 := by
    intro E
    rw [LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun j hj => ?_
    rcases le_or_gt j K with hle | hgt
    · rw [LinearMap.smul_apply, mul_apply_eq_comp, show p + K - j = (K - j) + p by omega,
        pow_add, mul_apply_eq_comp, hL, map_zero, map_zero, smul_zero]
    · rw [show ∏ i ∈ Finset.range j, ((2 * K : ℝ) - 2 * i) = 0 from
        lemmaTwoCoeff_two_mul_eq_zero hgt, mul_zero, zero_smul, LinearMap.zero_apply]
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩
  · rw [((realizesOn_planeRadialLaplacian hΞ hpos _).iterate _).apply hg ht,
      add_smul_pow_eq_sum (R := Module.End ℝ (smoothOnZero Ξ)) _ (lap_E hΞ hpos)]
    rw [hzero]
    rfl
  · rw [((realizesOn_planeRadialLaplacian' hΞ hpos _).iterate _).apply hg ht,
      add_smul_pow_eq_sum (R := Module.End ℝ (smoothOnZero Ξ)) _ (lap_E' hΞ hpos)]
    rw [hzero]
    rfl

variable {u v : (Fin 2 → ℝ) → ℝ} (hu : ContDiffOn ℝ ∞ u Ξ) (hv : ContDiffOn ℝ ∞ v Ξ) {p : ℕ}
  (h₁ : ∀ t ∈ Ξ, coordDeriv 0 (planarLaplacian^[p] u) t - coordDeriv 1 (planarLaplacian^[p] v) t = 0)
  (h₂ : ∀ t ∈ Ξ, coordDeriv 0 (planarLaplacian^[p] v) t + coordDeriv 1 (planarLaplacian^[p] u) t = 0)

/-- The Cauchy–Riemann equations for `U = Δ_zᵖ u`, `V = Δ_zᵖ v` in `C^∞(Ξ)`. -/
private theorem cauchyRiemann_endo (hu : ContDiffOn ℝ ∞ u Ξ) (hv : ContDiffOn ℝ ∞ v Ξ)
    (h₁ : ∀ t ∈ Ξ, coordDeriv 0 (planarLaplacian^[p] u) t - coordDeriv 1 (planarLaplacian^[p] v) t = 0)
    (h₂ : ∀ t ∈ Ξ, coordDeriv 0 (planarLaplacian^[p] v) t + coordDeriv 1 (planarLaplacian^[p] u) t = 0) :
    P0 hΞ ((Lap hΞ ^ p) (smoothOnZeroOf u hu)) = P1 hΞ ((Lap hΞ ^ p) (smoothOnZeroOf v hv)) ∧
      P0 hΞ ((Lap hΞ ^ p) (smoothOnZeroOf v hv)) = -P1 hΞ ((Lap hΞ ^ p) (smoothOnZeroOf u hu)) := by
  have hr := fun (j : Fin 2) (w : (Fin 2 → ℝ) → ℝ) (hw : ContDiffOn ℝ ∞ w Ξ) {t} (ht : t ∈ Ξ) =>
    ((realizesOn_coordDeriv hΞ j).comp ((realizesOn_planarLaplacian hΞ).iterate p)).apply hw ht
  constructor
  · ext t
    by_cases ht : t ∈ Ξ
    · have := h₁ t ht
      rw [hr 0 u hu ht, hr 1 v hv ht] at this
      exact sub_eq_zero.1 this
    · rw [smoothOnZeroPartial_apply_of_notMem hΞ _ _ ht,
        smoothOnZeroPartial_apply_of_notMem hΞ _ _ ht]
  · ext t
    by_cases ht : t ∈ Ξ
    · have := h₂ t ht
      rw [hr 0 v hv ht, hr 1 u hu ht] at this
      rw [Submodule.coe_neg, Pi.neg_apply]
      exact eq_neg_of_add_eq_zero_left this
    · rw [Submodule.coe_neg, Pi.neg_apply, smoothOnZeroPartial_apply_of_notMem hΞ _ _ ht,
        smoothOnZeroPartial_apply_of_notMem hΞ _ _ ht, neg_zero]

/-- A pair satisfying the Cauchy–Riemann equations is harmonic. -/
private theorem lap_eq_zero_of_cauchyRiemann {U V : smoothOnZero Ξ}
    (h₁ : P0 hΞ U = P1 hΞ V) (h₂ : P0 hΞ V = -P1 hΞ U) : Lap hΞ U = 0 ∧ Lap hΞ V = 0 := by
  have c := LinearMap.congr_fun (p0_p1 hΞ)
  simp only [mul_apply_eq_comp] at c
  constructor
  · rw [LinearMap.add_apply, mul_apply_eq_comp, mul_apply_eq_comp, h₁, c,
      show P1 hΞ U = -P0 hΞ V by rw [h₂, neg_neg], map_neg, add_neg_cancel]
  · rw [LinearMap.add_apply, mul_apply_eq_comp, mul_apply_eq_comp, h₂, map_neg, ← h₁, c,
      neg_add_cancel]

include hΞ hpos hu hv h₁ h₂

/-- **The proof of [PS10, Theorem 2], first coefficient**: if `Δ_zᵖ u`, `Δ_zᵖ v` satisfy the
Cauchy–Riemann equations on `Ξ`, then `(Δ_z + 2K D)^{p+K} u = d(K) C(p + K, K) Dᴷ Δ_zᵖ u` on `Ξ`. -/
theorem planeRadialLaplacian_iterate_eqOn_of_cauchyRiemann (K : ℕ) :
    EqOn ((planeRadialLaplacian (2 * K))^[p + K] u) (fun t => lemmaTwoCoeff (2 * K) K *
      (p + K).choose K * (invCoordDeriv 1)^[K] (planarLaplacian^[p] u) t) Ξ := by
  intro t ht
  obtain ⟨c₁, c₂⟩ := cauchyRiemann_endo hΞ hu hv h₁ h₂
  have hL : (Lap hΞ ^ (p + 1)) (smoothOnZeroOf u hu) = 0 := by
    rw [pow_succ', mul_apply_eq_comp, (lap_eq_zero_of_cauchyRiemann hΞ c₁ c₂).1]
  rw [((realizesOn_planeRadialLaplacian hΞ hpos _).iterate _).apply hu ht,
    add_smul_pow_eq_sum (R := Module.End ℝ (smoothOnZero Ξ)) _ (lap_E hΞ hpos),
    sum_eq_single_K hΞ hu p K hL]
  beta_reduce
  rw [
    (((realizesOn_invCoordDeriv hΞ hpos).iterate K).comp
      ((realizesOn_planarLaplacian hΞ).iterate p)).apply hu ht]
  simp only [LinearMap.smul_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
  ring

/-- **The proof of [PS10, Theorem 2], second coefficient**:
`(Δ_z + 2K D̄)^{p+K} v = d(K) C(p + K, K) D̄ᴷ Δ_zᵖ v` on `Ξ`. -/
theorem planeRadialLaplacian'_iterate_eqOn_of_cauchyRiemann (K : ℕ) :
    EqOn ((planeRadialLaplacian' (2 * K))^[p + K] v) (fun t => lemmaTwoCoeff (2 * K) K *
      (p + K).choose K * (derivInvCoord 1)^[K] (planarLaplacian^[p] v) t) Ξ := by
  intro t ht
  obtain ⟨c₁, c₂⟩ := cauchyRiemann_endo hΞ hu hv h₁ h₂
  have hL : (Lap hΞ ^ (p + 1)) (smoothOnZeroOf v hv) = 0 := by
    rw [pow_succ', mul_apply_eq_comp, (lap_eq_zero_of_cauchyRiemann hΞ c₁ c₂).2]
  rw [((realizesOn_planeRadialLaplacian' hΞ hpos _).iterate _).apply hv ht,
    add_smul_pow_eq_sum (R := Module.End ℝ (smoothOnZero Ξ)) _ (lap_E' hΞ hpos),
    sum_eq_single_K hΞ hv p K hL]
  beta_reduce
  rw [
    (((realizesOn_derivInvCoord hΞ hpos).iterate K).comp
      ((realizesOn_planarLaplacian hΞ).iterate p)).apply hv ht]
  simp only [LinearMap.smul_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
  ring

/-- **The Vekua-type system of [PS10, Theorem 2]**: `A = Dᴷ Δ_zᵖ u` and `B = D̄ᴷ Δ_zᵖ v` satisfy
`∂ₜ₁A − ∂ₜ₂B = (2K/t₂) B` and `∂ₜ₁B + ∂ₜ₂A = 0` on `Ξ`. -/
theorem vekua_of_cauchyRiemann (K : ℕ) :
    (∀ t ∈ Ξ, coordDeriv 0 ((invCoordDeriv 1)^[K] (planarLaplacian^[p] u)) t -
        coordDeriv 1 ((derivInvCoord 1)^[K] (planarLaplacian^[p] v)) t =
      2 * K / t 1 * (derivInvCoord 1)^[K] (planarLaplacian^[p] v) t) ∧
    (∀ t ∈ Ξ, coordDeriv 0 ((derivInvCoord 1)^[K] (planarLaplacian^[p] v)) t +
        coordDeriv 1 ((invCoordDeriv 1)^[K] (planarLaplacian^[p] u)) t = 0) :=
  vekua_of_cauchyRiemann_coord hΞ
    (contDiffOn_of_eqOn (((realizesOn_planarLaplacian hΞ).iterate p) (eqOn_smoothOnZeroOf u hu)))
    (contDiffOn_of_eqOn (((realizesOn_planarLaplacian hΞ).iterate p) (eqOn_smoothOnZeroOf v hv)))
    (by decide) hpos (fun t ht => sub_eq_zero.1 (h₁ t ht))
    (fun t ht => eq_neg_of_add_eq_zero_right (h₂ t ht)) K

end Collapse

/-! ## Holomorphic functions -/

section Holomorphic

/-- The point `t₁ + i t₂` of `ℂ`. -/
def planeToC (t : Fin 2 → ℝ) : ℂ := (t 0 : ℂ) + (t 1 : ℂ) * I

/-- `t ↦ t₁ + i t₂` as a continuous real-linear map. -/
def planeToCLM : (Fin 2 → ℝ) →L[ℝ] ℂ :=
  ofRealCLM.comp (ContinuousLinearMap.proj 0) + (ofRealCLM.smulRight I).comp
    (ContinuousLinearMap.proj 1)

theorem planeToCLM_apply (t : Fin 2 → ℝ) : planeToCLM t = planeToC t := by
  simp [planeToCLM, planeToC, mul_comm]

private theorem planeToCLM_single_zero : planeToCLM (Pi.single 0 1) = 1 := by
  simp [planeToCLM_apply, planeToC]

private theorem planeToCLM_single_one : planeToCLM (Pi.single 1 1) = I := by
  simp [planeToCLM_apply, planeToC]

variable {Ξc : Set ℂ} {f : ℂ → ℂ}

/-- The real part `u(t₁, t₂) = Re f(t₁ + it₂)`. -/
def holPlaneRe (f : ℂ → ℂ) (t : Fin 2 → ℝ) : ℝ := (f (planeToC t)).re

/-- The imaginary part `v(t₁, t₂) = Im f(t₁ + it₂)`. -/
def holPlaneIm (f : ℂ → ℂ) (t : Fin 2 → ℝ) : ℝ := (f (planeToC t)).im

theorem isOpen_preimage_planeToC (hΞ : IsOpen Ξc) : IsOpen (planeToC ⁻¹' Ξc) := by
  rw [show planeToC = planeToCLM by funext t; rw [planeToCLM_apply]]
  exact hΞ.preimage planeToCLM.continuous

private theorem contDiffOn_comp_planeToC (hΞ : IsOpen Ξc) (hf : DifferentiableOn ℂ f Ξc) :
    ContDiffOn ℝ ∞ (fun t => f (planeToC t)) (planeToC ⁻¹' Ξc) := by
  have h : ContDiffOn ℝ ∞ f Ξc := (DifferentiableOn.contDiffOn hf hΞ).restrict_scalars ℝ
  have he : (fun t => f (planeToC t)) = f ∘ planeToCLM := by
    funext t; simp [planeToCLM_apply]
  rw [he]
  exact h.comp planeToCLM.contDiff.contDiffOn (fun t ht => by rw [planeToCLM_apply]; exact ht)

theorem contDiffOn_holPlaneRe (hΞ : IsOpen Ξc) (hf : DifferentiableOn ℂ f Ξc) :
    ContDiffOn ℝ ∞ (holPlaneRe f) (planeToC ⁻¹' Ξc) :=
  reCLM.contDiff.comp_contDiffOn (contDiffOn_comp_planeToC hΞ hf)

theorem contDiffOn_holPlaneIm (hΞ : IsOpen Ξc) (hf : DifferentiableOn ℂ f Ξc) :
    ContDiffOn ℝ ∞ (holPlaneIm f) (planeToC ⁻¹' Ξc) :=
  imCLM.contDiff.comp_contDiffOn (contDiffOn_comp_planeToC hΞ hf)

private theorem coordDeriv_comp_planeToC (hΞ : IsOpen Ξc) (hf : DifferentiableOn ℂ f Ξc)
    {t : Fin 2 → ℝ} (ht : planeToC t ∈ Ξc) (j : Fin 2) (L : ℂ →L[ℝ] ℝ) :
    coordDeriv j (fun s => L (f (planeToC s))) t =
      L (planeToCLM (Pi.single j 1) * deriv f (planeToC t)) := by
  have hd : HasDerivAt f (deriv f (planeToC t)) (planeToCLM t) := by
    rw [planeToCLM_apply]
    exact ((hf.differentiableAt (hΞ.mem_nhds ht))).hasDerivAt
  have h3 := L.hasFDerivAt.comp t ((hd.hasFDerivAt.restrictScalars ℝ).comp t
    planeToCLM.hasFDerivAt)
  have he : (fun s => L (f (planeToC s))) = L ∘ (f ∘ planeToCLM) := by
    funext s; simp [planeToCLM_apply]
  rw [coordDeriv, he, h3.fderiv]
  simp

/-- **The Cauchy–Riemann equations** for `u = Re f(t₁ + it₂)`, `v = Im f(t₁ + it₂)`, `f`
holomorphic: `∂ₜ₁u − ∂ₜ₂v = 0`, `∂ₜ₁v + ∂ₜ₂u = 0`. -/
theorem holPlane_cauchyRiemann (hΞ : IsOpen Ξc) (hf : DifferentiableOn ℂ f Ξc)
    {t : Fin 2 → ℝ} (ht : planeToC t ∈ Ξc) :
    coordDeriv 0 (holPlaneRe f) t - coordDeriv 1 (holPlaneIm f) t = 0 ∧
      coordDeriv 0 (holPlaneIm f) t + coordDeriv 1 (holPlaneRe f) t = 0 := by
  have e := fun j L => coordDeriv_comp_planeToC hΞ hf ht j L
  change coordDeriv 0 (fun s => reCLM (f (planeToC s))) t -
      coordDeriv 1 (fun s => imCLM (f (planeToC s))) t = 0 ∧
    coordDeriv 0 (fun s => imCLM (f (planeToC s))) t +
      coordDeriv 1 (fun s => reCLM (f (planeToC s))) t = 0
  rw [e, e, e, e, planeToCLM_single_zero, planeToCLM_single_one]
  simp

end Holomorphic

end ClassicalAnalysis
