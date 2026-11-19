/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Discrete.Dirac
public import ClassicalAnalysis.Grid.GridFourier

/-!
# The fundamental solution of `∂̌` in frequency space

[BDeSSV09, §4, pp. 12–15], for forward and backward vectors in a complex algebra `A`. Here:

* `frequencySymbol` — **the symbol** `G(ξ) = ∑ⱼ (1 − e^{−iξⱼ})eⱼ⁺ + (e^{iξⱼ} − 1)eⱼ⁻` of (4.5);
  `gridFourier_discreteDiracCheckRight` — `𝓕[f∂̌] = 𝓕[f]G` (Lemma 4.8 (iii));
  `frequencySymbol_eq_curvature` — `G = ∑ⱼ (1 − cos ξⱼ)Bⱼ + i sin ξⱼ eⱼ`;
  `frequencySymbol_mul_self` — `G(ξ)² = 4D_g(ξ)`, `D_g` the denominator of (4.7);
* `symbolInverse` — `Ê(ξ) = G(ξ)/G(ξ)² = (4D_g(ξ))⁻¹G(ξ)`, `symbolInverse_mul_frequencySymbol`,
  `eq_symbolInverse_of_mul_eq_one` — the unique solution of `ÊG = 1` where `D_g(ξ) ≠ 0` (4.6);
  `not_exists_mul_eq_one_of_denom_eq_zero` — none where `D_g(ξ) = 0`;
* `frequencySymbol_zero`, `not_finite_support_of_isFundamental` — `G(0) = 0`, so no
  finitely supported `E` has `E∂̌ = δ`;
* `discreteFundamentalSolution` — **the fundamental solution** `E(x) = (2π)^{−m} ∫_{[−π,π]ᵐ} Ê(ξ)
  e^{i⟨ξ,x⟩} dξ`, coefficientwise; `discreteFundamentalSolution_isFundamental` — `E∂̌ = δ` for
  `m ≥ 2` and `4(m − 1)g < 1` (for `m = 1` the integral diverges,
  `not_integrableOn_symbolFwdCoeff_one`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open ClassicalAnalysis Function Set MeasureTheory Complex
open scoped Real

namespace CliffordAnalysis

variable {m : ℕ} {A : Type*} [Ring A] [Algebra ℂ A]

/-! ## The symbol -/

/-- **The symbol of `∂̌`** [BDeSSV09, (4.5), p. 12]:
`G(ξ) = ∑ⱼ (1 − exp(−iξⱼ))eⱼ⁺ + (exp(iξⱼ) − 1)eⱼ⁻`. -/
def frequencySymbol (ep em : Fin m → A) (ξ : Fin m → ℝ) : A :=
  ∑ j, ((1 - Complex.exp (-(I * ξ j))) • ep j + (Complex.exp (I * ξ j) - 1) • em j)

/-- **[BDeSSV09, Lemma 4.8 (iii), p. 12]**: `𝓕[f∂̌](ξ) = 𝓕[f](ξ)G(ξ)`. -/
theorem gridFourier_discreteDiracCheckRight (ep em : Fin m → A) {f : (Fin m → ℤ) → A}
    (hf : (support f).Finite) (ξ : Fin m → ℝ) :
    gridFourier (discreteDiracCheckRight ep em f) ξ =
      gridFourier f ξ * frequencySymbol ep em ξ := by
  have hb : ∀ j, (support fun x => gridBwd j f x * ep j).Finite := fun j =>
    (support_gridBwd_finite hf j).subset fun x hx h0 => hx (by simp [h0])
  have hw : ∀ j, (support fun x => gridFwd j f x * em j).Finite := fun j =>
    (support_gridFwd_finite hf j).subset fun x hx h0 => hx (by simp [h0])
  rw [show discreteDiracCheckRight ep em f = fun x => ∑ j,
    (gridBwd j f x * ep j + gridFwd j f x * em j) from rfl,
    gridFourier_sum _ fun j _ => ((hb j).union (hw j)).subset (support_add _ _),
    frequencySymbol, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show (fun x => gridBwd j f x * ep j + gridFwd j f x * em j) =
    (fun x => gridBwd j f x * ep j) + fun x => gridFwd j f x * em j from rfl,
    gridFourier_add (hb j) (hw j), gridFourier_mul_const (support_gridBwd_finite hf j),
    gridFourier_mul_const (support_gridFwd_finite hf j), gridFourier_gridBwd hf,
    gridFourier_gridFwd hf, mul_add, mul_smul_comm, mul_smul_comm, smul_mul_assoc,
    smul_mul_assoc]
  congr 1
  rw [neg_sub]

/-- `G(0) = 0`. -/
theorem frequencySymbol_zero (ep em : Fin m → A) : frequencySymbol ep em 0 = 0 := by
  simp [frequencySymbol]

/-- **No finitely supported fundamental solution**: `G(0) = 0` while `𝓕[δ] = 1`. -/
theorem not_finite_support_of_isFundamental [Nontrivial A] (ep em : Fin m → A)
    {E : (Fin m → ℤ) → A} (hfin : (support E).Finite)
    (hE : ∀ x, discreteDiracCheckRight ep em E x = (Pi.single 0 1 : (Fin m → ℤ) → A) x) :
    False := by
  have h := gridFourier_discreteDiracCheckRight ep em hfin 0
  rw [show discreteDiracCheckRight ep em E = Pi.single 0 1 from funext hE, gridFourier_single,
    frequencySymbol_zero, mul_zero] at h
  exact one_ne_zero h

/-! ## The square of the symbol -/

/-- **[BDeSSV09, §4, p. 14]**: `G(ξ)² = 4∑ⱼ sin²(ξⱼ/2) − 32g ∑_{j<k} sin²(ξⱼ/2) sin²(ξₖ/2)
= 4D_g(ξ)`. -/
theorem frequencySymbol_mul_self {g : ℝ} {ep em : Fin m → A}
    (h : IsForwardBackwardBasis (g : ℂ) ep em) (ξ : Fin m → ℝ) :
    frequencySymbol ep em ξ * frequencySymbol ep em ξ =
      algebraMap ℂ A ((4 * gridSymbolDenom g ξ : ℝ) : ℂ) := by
  rw [frequencySymbol, h.vec_mul_self]
  congr 1
  simp only [one_sub_exp_mul, one_sub_exp_sub, gridSymbolDenom]
  set s : Fin m → ℂ := fun j => ((Real.sin (ξ j / 2) ^ 2 : ℝ) : ℂ) with hs
  have e1 : ∑ j, -(4 * s j) = -(4 * ∑ j, s j) := by
    rw [Finset.mul_sum, Finset.sum_neg_distrib]
  have e2 : ∑ j, ∑ k ∈ Finset.Ioi j, 4 * s j * (4 * s k) =
      16 * ∑ j, ∑ k ∈ Finset.Ioi j, s j * s k := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
  rw [e1, e2]
  simp only [s]
  push_cast
  ring

/-- **The symbol in the curvature model** [BDeSSV09, §4, pp. 13–14]: with `eⱼ = eⱼ⁺ + eⱼ⁻`,
`Bⱼ = eⱼ⁺ − eⱼ⁻`, `G(ξ) = ∑ⱼ (1 − cos ξⱼ)Bⱼ + i sin ξⱼ eⱼ`. -/
theorem frequencySymbol_eq_curvature (ep em : Fin m → A) (ξ : Fin m → ℝ) :
    frequencySymbol ep em ξ = ∑ j, (((1 - Real.cos (ξ j) : ℝ) : ℂ) • (ep j - em j) +
      (I * Real.sin (ξ j)) • (ep j + em j)) := by
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [exp_I_mul_ofReal, exp_neg_I_mul_ofReal]
  push_cast
  module

/-- `½(eⱼ + Bⱼ) = eⱼ⁺` and `½(eⱼ − Bⱼ) = eⱼ⁻` [BDeSSV09, §2, p. 4]. -/
theorem half_sum_add_curv (ep em : Fin m → A) (j : Fin m) :
    (2⁻¹ : ℂ) • ((ep j + em j) + (ep j - em j)) = ep j ∧
      (2⁻¹ : ℂ) • ((ep j + em j) - (ep j - em j)) = em j := by
  constructor <;> module

/-! ## The inverse of the symbol -/

/-- **The symbol of the fundamental solution** [BDeSSV09, (4.6)–(4.7), pp. 13–14]:
`Ê(ξ) = G(ξ)/G(ξ)² = (4D_g(ξ))⁻¹G(ξ)`. -/
def symbolInverse (ep em : Fin m → A) (g : ℝ) (ξ : Fin m → ℝ) : A :=
  (((4 * gridSymbolDenom g ξ : ℝ) : ℂ))⁻¹ • frequencySymbol ep em ξ

/-- **(4.6)** [BDeSSV09, p. 13]: where `D_g(ξ) ≠ 0`, `Ê(ξ)G(ξ) = G(ξ)Ê(ξ) = 1`. -/
theorem symbolInverse_mul_frequencySymbol {g : ℝ} {ep em : Fin m → A}
    (h : IsForwardBackwardBasis (g : ℂ) ep em) {ξ : Fin m → ℝ} (hD : gridSymbolDenom g ξ ≠ 0) :
    symbolInverse ep em g ξ * frequencySymbol ep em ξ = 1 ∧
      frequencySymbol ep em ξ * symbolInverse ep em g ξ = 1 := by
  have h4 : (((4 * gridSymbolDenom g ξ : ℝ) : ℂ)) ≠ 0 := by
    exact_mod_cast mul_ne_zero four_ne_zero hD
  constructor
  · rw [symbolInverse, smul_mul_assoc, frequencySymbol_mul_self h, Algebra.smul_def, ← map_mul,
      inv_mul_cancel₀ h4, map_one]
  · rw [symbolInverse, mul_smul_comm, frequencySymbol_mul_self h, Algebra.smul_def, ← map_mul,
      inv_mul_cancel₀ h4, map_one]

/-- **(4.6) has only this solution** [BDeSSV09, p. 13]: `ÊG = 1` forces `Ê = G/G²`. -/
theorem eq_symbolInverse_of_mul_eq_one {g : ℝ} {ep em : Fin m → A}
    (h : IsForwardBackwardBasis (g : ℂ) ep em) {ξ : Fin m → ℝ} (hD : gridSymbolDenom g ξ ≠ 0)
    {X : A} (hX : X * frequencySymbol ep em ξ = 1) : X = symbolInverse ep em g ξ := by
  calc X = X * (frequencySymbol ep em ξ * symbolInverse ep em g ξ) := by
        rw [(symbolInverse_mul_frequencySymbol h hD).2, mul_one]
    _ = _ := by rw [← mul_assoc, hX, one_mul]

/-- **Where `D_g(ξ) = 0`, `ÊG = 1` has no solution** (a nontrivial algebra). -/
theorem not_exists_mul_eq_one_of_denom_eq_zero [Nontrivial A] {g : ℝ} {ep em : Fin m → A}
    (h : IsForwardBackwardBasis (g : ℂ) ep em) {ξ : Fin m → ℝ} (hD : gridSymbolDenom g ξ = 0) :
    ¬ ∃ X, X * frequencySymbol ep em ξ = 1 := by
  rintro ⟨X, hX⟩
  have hG : frequencySymbol ep em ξ * frequencySymbol ep em ξ = 0 := by
    rw [frequencySymbol_mul_self h, hD]; simp
  have hG0 : frequencySymbol ep em ξ = 0 := by
    calc frequencySymbol ep em ξ = X * frequencySymbol ep em ξ * frequencySymbol ep em ξ := by
          rw [hX, one_mul]
      _ = 0 := by rw [mul_assoc, hG, mul_zero]
  rw [hG0, mul_zero] at hX
  exact zero_ne_one hX

/-- **The explicit symbol (4.7)** [BDeSSV09, p. 14]:
`Ê(ξ) = ¼ ∑ⱼ ((1 − cos ξⱼ)Bⱼ + i sin ξⱼ eⱼ) / (∑ⱼ sin²(ξⱼ/2) − 8g ∑_{j<k} sin²(ξⱼ/2) sin²(ξₖ/2))`.
-/
theorem symbolInverse_eq (ep em : Fin m → A) (g : ℝ) (ξ : Fin m → ℝ) :
    symbolInverse ep em g ξ = ((1 / 4 : ℂ) * ((gridSymbolDenom g ξ : ℝ) : ℂ)⁻¹) •
      ∑ j, (((1 - Real.cos (ξ j) : ℝ) : ℂ) • (ep j - em j) +
        (I * Real.sin (ξ j)) • (ep j + em j)) := by
  rw [symbolInverse, frequencySymbol_eq_curvature]
  congr 1
  push_cast
  rw [mul_inv]; ring

/-! ## The fundamental solution -/

/-- The coefficients of `Ê`: `s = 0` that of `eⱼ⁺`, `s = 1` that of `eⱼ⁻`. -/
def inverseCoeff (g : ℝ) (s : Fin 2) (j : Fin m) : (Fin m → ℝ) → ℂ :=
  ![symbolFwdCoeff g j, symbolBwdCoeff g j] s

/-- The coefficients of `G`: `t = 0` that of `eₖ⁺`, `t = 1` that of `eₖ⁻`. -/
def symbolCoeff (t : Fin 2) (k : Fin m) (ξ : Fin m → ℝ) : ℂ :=
  ![1 - Complex.exp (-(I * ξ k)), Complex.exp (I * ξ k) - 1] t

/-- The vectors `e⁺`, `e⁻` indexed by `Fin 2`. -/
def fbVec (ep em : Fin m → A) (s : Fin 2) (j : Fin m) : A := ![ep j, em j] s

/-- **The fundamental solution** [BDeSSV09, §4, pp. 12–14]:
`E(x) = (2π)^{−m} ∫_{[−π,π]ᵐ} Ê(ξ) e^{i⟨ξ,x⟩} dξ`, taken coefficientwise in `eⱼ⁺`, `eⱼ⁻`. -/
def discreteFundamentalSolution (ep em : Fin m → A) (g : ℝ) (x : Fin m → ℤ) : A :=
  ∑ j, (torusCoeff (symbolFwdCoeff g j) x • ep j + torusCoeff (symbolBwdCoeff g j) x • em j)

/-- The fundamental solution indexed by `Fin 2`. -/
theorem discreteFundamentalSolution_eq (ep em : Fin m → A) (g : ℝ) (x : Fin m → ℤ) :
    discreteFundamentalSolution ep em g x =
      ∑ j, ∑ s, torusCoeff (inverseCoeff g s j) x • fbVec ep em s j := by
  simp [discreteFundamentalSolution, Fin.sum_univ_two, inverseCoeff, fbVec]

/-- The symbol `G` indexed by `Fin 2`. -/
theorem frequencySymbol_eq_sum (ep em : Fin m → A) (ξ : Fin m → ℝ) :
    frequencySymbol ep em ξ = ∑ k, ∑ t, symbolCoeff t k ξ • fbVec ep em t k := by
  simp [frequencySymbol, Fin.sum_univ_two, symbolCoeff, fbVec]

/-- The symbol `Ê` indexed by `Fin 2`. -/
theorem symbolInverse_eq_sum (ep em : Fin m → A) (g : ℝ) (ξ : Fin m → ℝ) :
    symbolInverse ep em g ξ = ∑ j, ∑ s, inverseCoeff g s j ξ • fbVec ep em s j := by
  simp [symbolInverse, frequencySymbol, Finset.smul_sum, Fin.sum_univ_two, inverseCoeff,
    fbVec, symbolFwdCoeff, symbolBwdCoeff, smul_smul, div_eq_inv_mul]

/-- `Δₖ⁻` of a combination with scalar coefficient functions. -/
theorem gridBwd_sum_smul {ι : Type*} (s : Finset ι) (c : ι → (Fin m → ℤ) → ℂ) (v : ι → A)
    (k : Fin m) (x : Fin m → ℤ) :
    gridBwd k (fun y => ∑ i ∈ s, c i y • v i) x = ∑ i ∈ s, gridBwd k (c i) x • v i := by
  simp only [gridBwd, sub_smul, Finset.sum_sub_distrib]

/-- `Δₖ⁺` of a combination with scalar coefficient functions. -/
theorem gridFwd_sum_smul {ι : Type*} (s : Finset ι) (c : ι → (Fin m → ℤ) → ℂ) (v : ι → A)
    (k : Fin m) (x : Fin m → ℤ) :
    gridFwd k (fun y => ∑ i ∈ s, c i y • v i) x = ∑ i ∈ s, gridFwd k (c i) x • v i := by
  simp only [gridFwd, sub_smul, Finset.sum_sub_distrib]

/-- The differences of the coefficients `torusCoeff a` multiply the symbol by those of `G`. -/
theorem gridDiff_torusCoeff {a : (Fin m → ℝ) → ℂ} (ha : IntegrableOn a (gridTorus m))
    (t : Fin 2) (k : Fin m) (x : Fin m → ℤ) :
    ![gridBwd k (torusCoeff a) x, gridFwd k (torusCoeff a) x] t =
      torusCoeff (fun ξ => a ξ * symbolCoeff t k ξ) x := by
  fin_cases t
  · simp [gridBwd_torusCoeff ha, symbolCoeff]
  · simp [gridFwd_torusCoeff ha, symbolCoeff]

/-- The coefficients of `G` are continuous. -/
theorem continuous_symbolCoeff (t : Fin 2) (k : Fin m) : Continuous (symbolCoeff t k) := by
  unfold symbolCoeff
  fin_cases t <;> simp <;> fun_prop

/-- `Δₖ⁻` for `t = 0`, `Δₖ⁺` for `t = 1`. -/
def gridDiff (t : Fin 2) (k : Fin m) (F : (Fin m → ℤ) → A) (x : Fin m → ℤ) : A :=
  ![gridBwd k F x, gridFwd k F x] t

/-- `gridDiff` of a combination with scalar coefficient functions. -/
theorem gridDiff_sum_smul {ι : Type*} (s : Finset ι) (c : ι → (Fin m → ℤ) → ℂ) (v : ι → A)
    (t : Fin 2) (k : Fin m) (x : Fin m → ℤ) :
    gridDiff t k (fun y => ∑ i ∈ s, c i y • v i) x =
      ∑ i ∈ s, ![gridBwd k (c i) x, gridFwd k (c i) x] t • v i := by
  fin_cases t
  · simp [gridDiff, gridBwd_sum_smul]
  · simp [gridDiff, gridFwd_sum_smul]

/-- **The fundamental solution of `∂̌`** [BDeSSV09, (4.1)–(4.2), (4.6)–(4.7)]: for `m ≥ 2` and
`4(m − 1)g < 1`, `E = (2π)^{−m} ∫_{[−π,π]ᵐ} Ê(ξ) e^{i⟨ξ,·⟩} dξ` satisfies `E∂̌ = δ`. -/
theorem discreteFundamentalSolution_isFundamental (hm : 2 ≤ m) {g : ℝ}
    (hg : 4 * ((m : ℝ) - 1) * g < 1) {ep em : Fin m → A}
    (h : IsForwardBackwardBasis (g : ℂ) ep em) (x : Fin m → ℤ) :
    discreteDiracCheckRight ep em (discreteFundamentalSolution ep em g) x =
      (Pi.single 0 1 : (Fin m → ℤ) → A) x := by
  have hint : ∀ s j, IntegrableOn (inverseCoeff g s j) (gridTorus m) := fun s j => by
    fin_cases s
    · exact integrableOn_symbolFwdCoeff hm hg j
    · exact integrableOn_symbolBwdCoeff hm hg j
  -- the coefficients of `E∂̌`
  set c : ((Fin m × Fin 2) × (Fin m × Fin 2)) → (Fin m → ℝ) → ℂ :=
    fun p ξ => inverseCoeff g p.1.2 p.1.1 ξ * symbolCoeff p.2.2 p.2.1 ξ
  set v : ((Fin m × Fin 2) × (Fin m × Fin 2)) → A :=
    fun p => fbVec ep em p.1.2 p.1.1 * fbVec ep em p.2.2 p.2.1
  have hc : ∀ p ∈ Finset.univ, IntegrableOn (c p) (gridTorus m) := fun p _ =>
    (hint _ _).mul_continuousOn (continuous_symbolCoeff _ _).continuousOn isCompact_gridTorus
  have hE : discreteFundamentalSolution ep em g = fun y => ∑ q : Fin m × Fin 2,
      torusCoeff (inverseCoeff g q.2 q.1) y • fbVec ep em q.2 q.1 := by
    funext y; rw [discreteFundamentalSolution_eq, Fintype.sum_prod_type]
  have hcheck : discreteDiracCheckRight ep em (discreteFundamentalSolution ep em g) x =
      ∑ p, torusCoeff (c p) x • v p := by
    have e1 : discreteDiracCheckRight ep em (discreteFundamentalSolution ep em g) x =
        ∑ r : Fin m × Fin 2, gridDiff r.2 r.1 (discreteFundamentalSolution ep em g) x *
          fbVec ep em r.2 r.1 := by
      rw [Fintype.sum_prod_type]
      simp [discreteDiracCheckRight, Fin.sum_univ_two, fbVec, gridDiff]
    rw [e1, hE, Fintype.sum_prod_type (f := fun p : (Fin m × Fin 2) × (Fin m × Fin 2) =>
      torusCoeff (c p) x • v p), Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [gridDiff_sum_smul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [gridDiff_torusCoeff (hint _ _), smul_mul_assoc]
  have hae : ∀ᵐ ξ ∂(volume.restrict (gridTorus m)), ∑ p, c p ξ • v p = 1 := by
    filter_upwards [ae_gridSymbolDenom_ne_zero (by omega) hg] with ξ hD
    rw [← (symbolInverse_mul_frequencySymbol h hD).1, symbolInverse_eq_sum,
      frequencySymbol_eq_sum]
    simp only [Fintype.sum_prod_type, c, v]
    simp_rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum, smul_mul_smul_comm]
  rw [hcheck, sum_torusCoeff_smul Finset.univ v 1 hc hae x, Pi.single_apply]
  split_ifs <;> simp

/-! ## `G(ξ) ≠ 0` does not suffice for (4.6) -/

/-- For linearly independent `eⱼ^±`, `G(ξ) ≠ 0` as soon as one coefficient `1 − e^{−iξⱼ}` is
nonzero. -/
theorem frequencySymbol_ne_zero {ep em : Fin m → A}
    (hli : LinearIndependent ℂ (Sum.elim ep em)) {ξ : Fin m → ℝ} {j : Fin m}
    (hj : 1 - Complex.exp (-(I * ξ j)) ≠ 0) : frequencySymbol ep em ξ ≠ 0 := by
  intro h0
  have hsum : frequencySymbol ep em ξ = ∑ i, Sum.elim (fun k => 1 - Complex.exp (-(I * ξ k)))
      (fun k => Complex.exp (I * ξ k) - 1) i • Sum.elim ep em i := by
    rw [Fintype.sum_sum_type, frequencySymbol, Finset.sum_add_distrib]; rfl
  rw [hsum] at h0
  exact hj (Fintype.linearIndependent_iff.1 hli _ h0 (Sum.inl j))

/-- The point `ξ* = (π/2, π/2)`. -/
theorem gridSymbolDenom_half_pi_div_two :
    gridSymbolDenom (1 / 2) (fun _ : Fin 2 => π / 2) = 0 := by
  have hs : Real.sin (π / 2 / 2) ^ 2 = 1 / 2 := by
    rw [show π / 2 / 2 = π / 4 by ring, Real.sin_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  simp only [gridSymbolDenom, Fin.sum_univ_two, hs]
  rw [show (Finset.Ioi (0 : Fin 2)) = {1} by decide, show (Finset.Ioi (1 : Fin 2)) = ∅ by decide]
  simp only [Finset.sum_singleton, Finset.sum_empty]
  norm_num

/-- **Refutation of "(4.6) wherever `G(ξ) ≠ 0`"** [BDeSSV09, (4.6), p. 13]: in the model with
`m = 2`, `g = 1/2`, at `ξ* = (π/2, π/2)` the symbol `G(ξ*)` is nonzero, yet `ÊG(ξ*) = 1` has
no solution; (4.6) needs `G(ξ)² ≠ 0`. -/
theorem not_forall_exists_mul_eq_one_printed :
    ¬ ∀ ξ : Fin 2 → ℝ,
      frequencySymbol (fbPlus (((1 / 2 : ℝ)) : ℂ)) (fbMinus ((1 / 2 : ℝ) : ℂ)) ξ ≠ 0 →
        ∃ X, X * frequencySymbol (fbPlus (((1 / 2 : ℝ)) : ℂ)) (fbMinus ((1 / 2 : ℝ) : ℂ)) ξ =
          1 := by
  intro H
  have hc : 1 - Complex.exp (-(I * ((fun _ : Fin 2 => π / 2) 0 : ℝ))) ≠ 0 := by
    rw [exp_neg_I_mul_ofReal, Real.cos_pi_div_two, Real.sin_pi_div_two]
    intro h
    have := congrArg Complex.re h
    simp at this
  exact not_exists_mul_eq_one_of_denom_eq_zero (isForwardBackwardBasis_fb _)
    gridSymbolDenom_half_pi_div_two
    (H _ (frequencySymbol_ne_zero (j := 0) (linearIndependent_fb _) hc))

end CliffordAnalysis
