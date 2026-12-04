/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Transform.ExponentialExpansion

/-!
# The generalized Fourier transform of distributions with compact support

[BDS82, 30.16–30.18, pp. 251–252]. For a left `A`-distribution `T` with compact support the
source puts `T̃(x) = ⟨T_t, E(t, x)⟩` and defines the generalized Fourier transform of `T` as the
function

`FT(x) = ⟨T_t, E(t, x)⟩`, `x ∈ ℝ^{n+1}`   (`cliffordFourierDist`),

`E(t, x)` the exponential function of [BDS82, 15.4] (`CKSmooth/Exponential.lean`); Theorem 30.18
states that if `supp T ⊂ B̊(0, R)` then `|FT(x)| ≤ C (1 + |x|²)ᵏ e^{R |x₀|}` on `ℝ^{n+1}` for some
`C > 0` and `k ∈ ℕ`, the easy half of the Paley–Wiener–Schwartz theorem 30.19. Here:

* `norm_iteratedFDeriv_comp_mul_coord_le`, `norm_iteratedFDeriv_cliffordExpCoeff_le` — the
  derivatives in `t` of `t ↦ h(tⱼ xⱼ)`, `h = sin, cos`, are bounded by `‖x‖ⁱ`, and those of the
  products `H_{s₁}(t₁x₁)⋯H_{sₙ}(tₙxₙ)` (`cliffordExpCoeff`) by `M (1 + ‖x‖)^{i n}`, `M`
  independent of `t` and `x`;
* `exists_norm_iteratedFDeriv_cliffordExp_le` — **the derivatives of the exponential function in
  `t`**: for every `N` and `R` there is `C` with
  `‖D_t^i E(t, x)‖ ≤ C (1 + ‖x‖)^{N n + 2(N + 1)} e^{|t| |x₀|}` for `i ≤ N`, `‖t‖ ≤ R`, all
  `x ∈ ℝ^{n+1}`; through the expansion `E = ∑_S H_S L_S` of [BDS82, 15.4]
  (`cliffordExp_eq_sum`) and the estimates on `L_S` (`norm_iteratedFDeriv_cliffordExpL_le`);
* `cliffordFourierDist` — the generalized Fourier transform `FT(x) = ⟨T_t, E(t, x)⟩`
  [BDS82, 30.17, p. 252], `T` acting on functions in coordinates;
* `exists_norm_cliffordFourierDist_le` — **Theorem 30.18**: if
  `‖T φ‖ ≤ C max_{i ≤ k} sup_{|t| ≤ R} ‖D^i φ(t)‖` for smooth `φ` (the estimate of a `T` of
  order `k` with support in the open ball `B̊(0, R)`), then
  `‖FT(x)‖ ≤ C' (1 + ‖x‖)^{k'} e^{R |x₀|}` on `ℝ^{n+1}`;
* `cliffordFourierDist_integral`, `norm_integral_cliffordCoordMul_le` — for the distribution
  `T_u φ = ∫ φ(t) u(t) dt` of a function `u` [BDS82, 30.16, p. 251], `F T_u = Fu`
  (`cliffordFourier`, 30.8), and for `u` continuous with compact support in `|t| ≤ R`, `T_u`
  satisfies the hypothesis of 30.18 with `k = 0`;
* `exists_norm_cliffordFourierDist_le_of_forall_pos` — 30.18 when the estimate is known only on
  every neighbourhood `|t| ≤ R + ε` of the ball: `‖FT(x)‖ ≤ C' (1 + ‖x‖)^{k'} e^{(R + ε)|x₀|}`;
* `iteratedFDeriv_prodMk_right_eq`, `continuous_iteratedFDeriv_prodMk_right` — for `G` smooth on
  `P × Q`, `D_t^i G(p, ·)(t)` is `D^i G(p, t)` along `0 × Q`, jointly continuous in `(p, t)`;
* `continuous_cliffordFourierDist` — **`FT` is continuous** on `ℝ^{n+1}` [BDS82, 30.17, p. 252]
  for `T` with the estimate of 30.18 and `T(w₁ − w₂) = T w₁ − T w₂` on smooth functions.

## Deviations from the source

* The source's `T ∈ E*_(l)(ℝᵐ; A)` with `supp T ⊂ B̊(0, R)` is replaced by the estimate it is used
  through: `‖T φ‖ ≤ C M` whenever `‖D^i φ(t)‖ ≤ M` for `i ≤ k` and `|t| ≤ R`, for all smooth `φ`.
  A continuous `T` on `E` with compact support has such an estimate, for some `k` and `C`, on
  every neighbourhood of its support, and `|t| ≤ R` is one when the support lies in the open
  ball; this passage from the topology of `E` is not formalized. For a support in the closed ball
  the estimate on every `|t| ≤ R + ε` gives `e^{(R + ε)|x₀|}`
  (`exists_norm_cliffordFourierDist_le_of_forall_pos`). `T` is any map on the functions
  `ℝⁿ → ℝ^{2ⁿ}` (Clifford coordinates) with that estimate; 30.18 uses neither its linearity nor
  its continuity on `E`, the continuity of `FT` only `T(w₁ − w₂) = T w₁ − T w₂` for smooth `wᵢ`.
  The source's left `A`-linearity plays no role.
* The source's `|x|` is the Euclidean norm on `ℝ^{m+1}`; here `‖x‖` is the sup norm of
  `ℝ × ℝⁿ`, which changes only `C`. The support condition and the exponent use the Euclidean
  `|t| = √(∑ tᵢ²)`; derivatives are Fréchet derivatives, bounding every `∂^α` of order `|α|`.
* The weight is `(1 + ‖x‖)^{k'}` for the source's `(1 + |x|²)ᵏ`; the two are equivalent,
  `(1 + a)^{k'} ≤ 2^{k'} (1 + a²)^{k'}` and `(1 + a²)ᵏ ≤ (1 + a)^{2k}`. The exponent is not
  optimized (the source's proof is "immediate from the definition"): `k' = k n + 2(k + 1)`.
* Of the source's further claims of 30.17, that `FT` is left entire and the unique left monogenic
  extension of `T̃`, only the continuity of `FT` is proved here; both claims are
  `smoothCKMonogenicOnNhd_cliffordFourierDist` and `eq_cliffordFourierDist`
  (`Transform/FourierDistributionMonogenic.lean`), for `T = T_u` already
  `smoothCKMonogenicOnNhd_cliffordFourier` and `eq_cliffordFourier`
  (`Transform/Fourier.lean`). The converse 30.19 (Paley–Wiener–Schwartz, proof omitted in
  the source) is not formalized here.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped Nat ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv n

/-! ## The derivatives of the coefficients `H_S` -/

/-- For `h` smooth with every derivative bounded by `1` (`sin`, `cos`), the derivatives of
`t ↦ h(tⱼ xⱼ)` satisfy `‖Dⁱ‖ ≤ ‖x‖ⁱ`. -/
theorem norm_iteratedFDeriv_comp_mul_coord_le {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h)
    (hb : ∀ i y, |iteratedDeriv i h y| ≤ 1) (j : Fin n) (x t : EuclideanPoint n) (i : ℕ) :
    ‖iteratedFDeriv ℝ i (fun t : EuclideanPoint n => h (t j * x j)) t‖ ≤ ‖x‖ ^ i := by
  set ℓ : EuclideanPoint n →L[ℝ] ℝ := x j • ContinuousLinearMap.proj j
  have hfun : (fun t : EuclideanPoint n => h (t j * x j)) = h ∘ ℓ := by
    funext s
    simp [ℓ, mul_comm]
  have hℓ : ‖ℓ‖ ≤ ‖x‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun s => ?_
    have hs : ℓ s = x j * s j := rfl
    rw [hs, norm_mul]
    exact mul_le_mul (norm_le_pi_norm x j) (norm_le_pi_norm s j) (norm_nonneg _) (norm_nonneg _)
  rw [hfun, ℓ.iteratedFDeriv_comp_right hh t (mod_cast le_top)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  calc |iteratedDeriv i h (ℓ t)| * ‖ℓ‖ ^ i ≤ 1 * ‖x‖ ^ i := by
        gcongr
        exact hb i _
    _ = ‖x‖ ^ i := one_mul _

/-- The factors of `H_{s₁}(t₁x₁)⋯H_{sₙ}(tₙxₙ)` are smooth in `t`. -/
theorem contDiff_cliffordExpCoeff_factor (x : EuclideanPoint n) (S : Finset (Fin n)) (j : Fin n) :
    ContDiff ℝ ∞ fun t : EuclideanPoint n =>
      if j ∈ S then Real.sin (t j * x j) else Real.cos (t j * x j) := by
  by_cases hj : j ∈ S
  · simp only [hj, ↓reduceIte]
    exact Real.contDiff_sin.comp (by fun_prop)
  · simp only [hj, ↓reduceIte]
    exact Real.contDiff_cos.comp (by fun_prop)

/-- `H_{s₁}(t₁x₁)⋯H_{sₙ}(tₙxₙ)` is smooth in `t`. -/
theorem contDiff_cliffordExpCoeff (x : EuclideanPoint n) (S : Finset (Fin n)) :
    ContDiff ℝ ∞ fun t : EuclideanPoint n => cliffordExpCoeff t x S := by
  unfold cliffordExpCoeff
  exact contDiff_prod fun j _ => contDiff_cliffordExpCoeff_factor x S j

/-- **The derivatives of `H_{s₁}(t₁x₁)⋯H_{sₙ}(tₙxₙ)` in `t`**:
`‖Dⁱ_t H_S(t, x)‖ ≤ M_i (1 + ‖x‖)^{i n}`, `M_i = ∑_{p ∈ Sym^i(Fin n)} (number of permutations of
p)` independent of `t`, `x` and `S`; by the Leibniz rule for products. -/
theorem norm_iteratedFDeriv_cliffordExpCoeff_le (x : EuclideanPoint n) (S : Finset (Fin n))
    (i : ℕ) (t : EuclideanPoint n) :
    ‖iteratedFDeriv ℝ i (fun t => cliffordExpCoeff t x S) t‖ ≤
      (∑ p ∈ (Finset.univ : Finset (Fin n)).sym i, ((p : Multiset (Fin n)).countPerms : ℝ)) *
        (1 + ‖x‖) ^ (i * n) := by
  have hprod := norm_iteratedFDeriv_prod_le (u := Finset.univ)
    (fun j _ => contDiff_cliffordExpCoeff_factor x S j) (x := t) (n := i) (mod_cast le_top)
  unfold cliffordExpCoeff
  refine hprod.trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun p _ => ?_
  gcongr
  have hx : 0 ≤ ‖x‖ := norm_nonneg x
  calc ∏ j, ‖iteratedFDeriv ℝ ((p : Multiset (Fin n)).count j) (fun t : EuclideanPoint n =>
          if j ∈ S then Real.sin (t j * x j) else Real.cos (t j * x j)) t‖
      ≤ ∏ _j : Fin n, (1 + ‖x‖) ^ i := by
        refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => ?_
        have hc : (p : Multiset (Fin n)).count j ≤ i := by
          have := Multiset.count_le_card j (p : Multiset (Fin n))
          rwa [Sym.card_coe] at this
        have hle : ‖iteratedFDeriv ℝ ((p : Multiset (Fin n)).count j)
            (fun t : EuclideanPoint n =>
              if j ∈ S then Real.sin (t j * x j) else Real.cos (t j * x j)) t‖ ≤
            ‖x‖ ^ (p : Multiset (Fin n)).count j := by
          by_cases hj : j ∈ S
          · simp only [hj, ↓reduceIte]
            exact norm_iteratedFDeriv_comp_mul_coord_le Real.contDiff_sin
              Real.abs_iteratedDeriv_sin_le_one j x t _
          · simp only [hj, ↓reduceIte]
            exact norm_iteratedFDeriv_comp_mul_coord_le Real.contDiff_cos
              Real.abs_iteratedDeriv_cos_le_one j x t _
        calc _ ≤ ‖x‖ ^ (p : Multiset (Fin n)).count j := hle
          _ ≤ (1 + ‖x‖) ^ (p : Multiset (Fin n)).count j := by gcongr; linarith
          _ ≤ (1 + ‖x‖) ^ i := pow_le_pow_right₀ (by linarith) hc
    _ = (1 + ‖x‖) ^ (i * n) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]

/-! ## The derivatives of `E(t, x)` in `t` -/

/-- `t ↦ L_{s₁…sₙ}(t, x₀)` is smooth, in coordinates. -/
theorem contDiff_cliffordExpL_left (S : Finset (Fin n)) (x₀ : ℝ) :
    ContDiff ℝ ∞ fun t : EuclideanPoint n => 𝔈 (cliffordExpL t S x₀) := by
  have h := (contDiff_cliffordExpL S).comp (f := fun t : EuclideanPoint n => (t, x₀))
    (contDiff_prodMk_left x₀)
  exact h

/-- **The derivatives of the exponential function in `t`** [BDS82, 15.4, p. 122; 30.18, p. 252]:
for every order `N` and radius `R` there is `C ≥ 0` with
`‖D_t^i E(t, x)‖ ≤ C (1 + ‖x‖)^{N n + 2(N + 1)} e^{|t| |x₀|}` for all `i ≤ N`, `‖t‖ ≤ R` and
`x ∈ ℝ^{n+1}`. -/
theorem exists_norm_iteratedFDeriv_cliffordExp_le (N : ℕ) (R : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ i ≤ N, ∀ (p : ℝ × EuclideanPoint n) (t : EuclideanPoint n), ‖t‖ ≤ R →
      ‖iteratedFDeriv ℝ i (fun t => 𝔈 (cliffordExp t p)) t‖ ≤
        C * (1 + ‖p‖) ^ (N * n + 2 * (N + 1)) * Real.exp (√(∑ j, t j ^ 2) * |p.1|) := by
  -- bounds of the constants of the estimates on `L_S` over the ball
  have hK : ∀ (S : Finset (Fin n)) (i : ℕ), ∃ K, ∀ t ∈ Metric.closedBall (0 : EuclideanPoint n) R,
      ‖cliffordExpLBound S i t‖ ≤ K := fun S i =>
    (isCompact_closedBall _ _).exists_bound_of_continuousOn
      (continuous_cliffordExpLBound S i).continuousOn
  choose K hK using hK
  set Kt : ℝ := ∑ S, ∑ i ∈ Finset.range (N + 1), max (K S i) 0 with hKt
  set M : ℝ := ∑ i ∈ Finset.range (N + 1),
    ∑ p ∈ (Finset.univ : Finset (Fin n)).sym i, ((p : Multiset (Fin n)).countPerms : ℝ) with hM
  have hKt0 : 0 ≤ Kt := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => le_max_right _ _
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  refine ⟨Fintype.card (Finset (Fin n)) * (2 ^ N * M * Kt), by positivity, ?_⟩
  intro i hi p t ht
  obtain ⟨x₀, x⟩ := p
  have htb : t ∈ Metric.closedBall (0 : EuclideanPoint n) R := by
    rwa [mem_closedBall_zero_iff]
  set e := Real.exp (√(∑ j, t j ^ 2) * |x₀|)
  have he : 0 ≤ e := (Real.exp_pos _).le
  have hx : 0 ≤ ‖x‖ := norm_nonneg x
  -- the coefficients
  have hA : ∀ (S : Finset (Fin n)), ∀ j ≤ i,
      ‖iteratedFDeriv ℝ j (fun t => cliffordExpCoeff t x S) t‖ ≤ M * (1 + ‖x‖) ^ (N * n) :=
    fun S j hj => by
      refine (norm_iteratedFDeriv_cliffordExpCoeff_le x S j t).trans ?_
      gcongr
      · exact Finset.single_le_sum (f := fun j => ∑ p ∈ (Finset.univ : Finset (Fin n)).sym j,
          ((p : Multiset (Fin n)).countPerms : ℝ)) (fun _ _ => by positivity)
          (Finset.mem_range.2 (by omega))
      · linarith
      · exact hj.trans hi
  -- the functions `L_S`
  have hB : ∀ (S : Finset (Fin n)), ∀ j ≤ i,
      ‖iteratedFDeriv ℝ j (fun t => 𝔈 (cliffordExpL t S x₀)) t‖ ≤
        Kt * e * (1 + x₀ ^ 2) ^ (N + 1) := fun S j hj => by
    refine (norm_iteratedFDeriv_cliffordExpL_le S j x₀ t).trans ?_
    have hKS : cliffordExpLBound S j t ≤ Kt := by
      calc cliffordExpLBound S j t ≤ max (K S j) 0 :=
            (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hK S j t htb).trans (le_max_left _ _))
        _ ≤ ∑ i ∈ Finset.range (N + 1), max (K S i) 0 :=
            Finset.single_le_sum (f := fun i => max (K S i) 0) (fun _ _ => le_max_right _ _)
              (Finset.mem_range.2 (by omega))
        _ ≤ Kt := Finset.single_le_sum (f := fun S => ∑ i ∈ Finset.range (N + 1),
            max (K S i) 0) (fun _ _ => Finset.sum_nonneg fun _ _ => le_max_right _ _)
            (Finset.mem_univ S)
    have h1 : (1 + x₀ ^ 2) ^ (j + 1) ≤ (1 + x₀ ^ 2) ^ (N + 1) :=
      pow_le_pow_right₀ (by nlinarith) (by omega)
    have h0 := cliffordExpLBound_nonneg S j t
    gcongr
  -- the expansion `E = ∑_S H_S L_S`
  have hfun : (fun t => 𝔈 (cliffordExp t (x₀, x))) =
      fun t => ∑ S, cliffordExpCoeff t x S • 𝔈 (cliffordExpL t S x₀) := by
    funext t
    rw [cliffordExp_eq_sum, map_sum]
    simp only [map_smul]
  have hsm : ∀ S ∈ (Finset.univ : Finset (Finset (Fin n))), ContDiff ℝ i
      (fun t => cliffordExpCoeff t x S • 𝔈 (cliffordExpL t S x₀)) := fun S _ =>
    ((contDiff_cliffordExpCoeff x S).smul (contDiff_cliffordExpL_left S x₀)).of_le
      (mod_cast le_top)
  rw [hfun, iteratedFDeriv_sum hsm, Finset.sum_apply]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ S : Finset (Fin n),
      ‖iteratedFDeriv ℝ i (fun t => cliffordExpCoeff t x S • 𝔈 (cliffordExpL t S x₀)) t‖ ≤
        2 ^ N * (M * (1 + ‖x‖) ^ (N * n)) * (Kt * e * (1 + x₀ ^ 2) ^ (N + 1)) := fun S => by
    refine (norm_iteratedFDeriv_smul_le_of_le (contDiff_cliffordExpCoeff x S)
      (contDiff_cliffordExpL_left S x₀) t i (hA S) (hB S)).trans ?_
    gcongr
    exact one_le_two
  refine (Finset.sum_le_sum fun S _ => hterm S).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  -- `1 + ‖x‖ ≤ 1 + ‖p‖` and `1 + x₀² ≤ (1 + ‖p‖)²`
  have hp1 : ‖x‖ ≤ ‖(x₀, x)‖ := norm_snd_le (x₀, x)
  have hp0 : |x₀| ≤ ‖(x₀, x)‖ := by simp
  set P := ‖(x₀, x)‖
  have hP : 0 ≤ P := norm_nonneg _
  have hq1 : (1 + ‖x‖) ^ (N * n) ≤ (1 + P) ^ (N * n) := by gcongr
  have hq2 : (1 + x₀ ^ 2) ^ (N + 1) ≤ (1 + P) ^ (2 * (N + 1)) := by
    rw [pow_mul]
    gcongr
    nlinarith [sq_abs x₀, abs_nonneg x₀]
  rw [pow_add (1 + P) (N * n)]
  calc (Fintype.card (Finset (Fin n)) : ℝ) *
        (2 ^ N * (M * (1 + ‖x‖) ^ (N * n)) * (Kt * e * (1 + x₀ ^ 2) ^ (N + 1)))
      = (Fintype.card (Finset (Fin n)) * (2 ^ N * M * Kt)) *
          ((1 + ‖x‖) ^ (N * n) * (1 + x₀ ^ 2) ^ (N + 1)) * e := by ring
    _ ≤ (Fintype.card (Finset (Fin n)) * (2 ^ N * M * Kt)) *
          ((1 + P) ^ (N * n) * (1 + P) ^ (2 * (N + 1))) * e := by gcongr

/-! ## The generalized Fourier transform of a distribution and Theorem 30.18 -/

/-- **The generalized Fourier transform of a distribution** [BDS82, 30.17, p. 252]:
`FT(x) = ⟨T_t, E(t, x)⟩`, `T` acting on functions `ℝⁿ → ℝ^{2ⁿ}` in Clifford coordinates. -/
def cliffordFourierDist
    (T : (EuclideanPoint n → EuclideanCliffordCoordinates n) → EuclideanCliffordCoordinates n)
    (p : ℝ × EuclideanPoint n) : EuclideanCliffordAlgebra n :=
  (𝔈).symm (T fun t => 𝔈 (cliffordExp t p))

/-- **Theorem 30.18** [BDS82, 30.18, p. 252]: if `T` has order `k` on `|t| ≤ R`, a neighbourhood
of its support `supp T ⊂ B̊(0, R)`, in the sense that `‖T φ‖ ≤ C M` for every smooth `φ` with
`‖D^i φ(t)‖ ≤ M` for `i ≤ k` and `|t| ≤ R`, then `‖FT(x)‖ ≤ C' (1 + ‖x‖)^{k'} e^{R |x₀|}` on
`ℝ^{n+1}`. -/
theorem exists_norm_cliffordFourierDist_le
    {T : (EuclideanPoint n → EuclideanCliffordCoordinates n) → EuclideanCliffordCoordinates n}
    {k : ℕ} {R C : ℝ}
    (hT : ∀ w : EuclideanPoint n → EuclideanCliffordCoordinates n, ContDiff ℝ ∞ w → ∀ M : ℝ,
      (∀ i ≤ k, ∀ t : EuclideanPoint n, √(∑ j, t j ^ 2) ≤ R →
        ‖iteratedFDeriv ℝ i w t‖ ≤ M) → ‖T w‖ ≤ C * M) :
    ∃ C' : ℝ, ∃ k' : ℕ, ∀ p : ℝ × EuclideanPoint n,
      ‖𝔈 (cliffordFourierDist T p)‖ ≤ C' * (1 + ‖p‖) ^ k' * Real.exp (R * |p.1|) := by
  obtain ⟨C₀, hC₀0, hC₀⟩ := exists_norm_iteratedFDeriv_cliffordExp_le (n := n) k R
  refine ⟨C * C₀, k * n + 2 * (k + 1), fun p => ?_⟩
  have hsm : ContDiff ℝ ∞ fun t : EuclideanPoint n => 𝔈 (cliffordExp t p) :=
    (contDiff_cliffordExp (n := n)).comp (f := fun t : EuclideanPoint n => (p, t))
      (contDiff_prodMk_right p)
  rw [cliffordFourierDist, LinearEquiv.apply_symm_apply]
  have := hT _ hsm (C₀ * (1 + ‖p‖) ^ (k * n + 2 * (k + 1)) * Real.exp (R * |p.1|))
    fun i hi t ht => by
      have hsup : ‖t‖ ≤ √(∑ j, t j ^ 2) :=
        (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun s => by
          rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
          exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun s => t s ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ s))
      refine (hC₀ i hi p t (hsup.trans ht)).trans ?_
      gcongr
  calc ‖T fun t => 𝔈 (cliffordExp t p)‖
      ≤ C * (C₀ * (1 + ‖p‖) ^ (k * n + 2 * (k + 1)) * Real.exp (R * |p.1|)) := this
    _ = C * C₀ * (1 + ‖p‖) ^ (k * n + 2 * (k + 1)) * Real.exp (R * |p.1|) := by ring

/-! ## Functions as distributions -/

/-- **The transform of the distribution of a function** [BDS82, 30.16, p. 251]: for
`T_u φ = ∫ φ(t) u(t) dt`, `F T_u = Fu`, the transform of 30.8 (`cliffordFourier`). -/
theorem cliffordFourierDist_integral (u : EuclideanPoint n → EuclideanCliffordCoordinates n) :
    cliffordFourierDist (fun w => ∫ t, cliffordMulCoord n (w t) (u t)) = cliffordFourier u := by
  funext p
  rw [cliffordFourierDist, cliffordFourier]

/-- **The distribution of a function satisfies the hypothesis of 30.18 with `k = 0`**: for `u`
continuous with compact support in `|t| ≤ R`, `‖∫ φ(t) u(t) dt‖ ≤ C M` whenever `‖φ(t)‖ ≤ M` on
`|t| ≤ R`, `C = ‖·‖ ∫ ‖u‖`. -/
theorem norm_integral_cliffordCoordMul_le
    {u : EuclideanPoint n → EuclideanCliffordCoordinates n} (hu : Continuous u)
    (huc : HasCompactSupport u) {R : ℝ} (hR : ∀ t, u t ≠ 0 → √(∑ i, t i ^ 2) ≤ R)
    (w : EuclideanPoint n → EuclideanCliffordCoordinates n) (M : ℝ)
    (hw : ∀ i ≤ 0, ∀ t : EuclideanPoint n, √(∑ j, t j ^ 2) ≤ R →
      ‖iteratedFDeriv ℝ i w t‖ ≤ M) :
    ‖∫ t, cliffordMulCoord n (w t) (u t)‖ ≤
      (‖cliffordMulCoord n‖ * ∫ t, ‖u t‖) * M := by
  have hint : Integrable (fun t => ‖u t‖) := hu.norm.integrable_of_hasCompactSupport huc.norm
  have hpt : ∀ t, ‖cliffordMulCoord n (w t) (u t)‖ ≤ ‖cliffordMulCoord n‖ * M * ‖u t‖ :=
    fun t => by
      by_cases h0 : u t = 0
      · rw [h0, map_zero, norm_zero, mul_zero]
      · have hwt : ‖w t‖ ≤ M := by
          simpa [norm_iteratedFDeriv_zero] using hw 0 le_rfl t (hR t h0)
        calc ‖cliffordMulCoord n (w t) (u t)‖
            ≤ ‖cliffordMulCoord n‖ * ‖w t‖ * ‖u t‖ :=
              ((cliffordMulCoord n) (w t)).le_opNorm _ |>.trans
                (mul_le_mul_of_nonneg_right ((cliffordMulCoord n).le_opNorm _)
                  (norm_nonneg _))
          _ ≤ ‖cliffordMulCoord n‖ * M * ‖u t‖ := by gcongr
  calc ‖∫ t, cliffordMulCoord n (w t) (u t)‖
      ≤ ∫ t, ‖cliffordMulCoord n‖ * M * ‖u t‖ :=
        norm_integral_le_of_norm_le (hint.const_mul _) (.of_forall hpt)
    _ = (‖cliffordMulCoord n‖ * ∫ t, ‖u t‖) * M := by
        rw [integral_const_mul]
        ring

/-! ## Support in a neighbourhood of the ball -/

/-- **Theorem 30.18 for every neighbourhood of the support**: if for every `ε > 0` the estimate
holds on `|t| ≤ R + ε` with some order `k_ε` and constant `C_ε` (true for every `T ∈ E*` with
support in `B̄(0, R)`), then for every `ε > 0`, `‖FT(x)‖ ≤ C' (1 + ‖x‖)^{k'} e^{(R + ε)|x₀|}`. -/
theorem exists_norm_cliffordFourierDist_le_of_forall_pos
    {T : (EuclideanPoint n → EuclideanCliffordCoordinates n) → EuclideanCliffordCoordinates n}
    {R : ℝ}
    (hT : ∀ ε > 0, ∃ k : ℕ, ∃ C : ℝ, ∀ w : EuclideanPoint n → EuclideanCliffordCoordinates n,
      ContDiff ℝ ∞ w → ∀ M : ℝ, (∀ i ≤ k, ∀ t : EuclideanPoint n, √(∑ j, t j ^ 2) ≤ R + ε →
        ‖iteratedFDeriv ℝ i w t‖ ≤ M) → ‖T w‖ ≤ C * M)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C' : ℝ, ∃ k' : ℕ, ∀ p : ℝ × EuclideanPoint n,
      ‖𝔈 (cliffordFourierDist T p)‖ ≤ C' * (1 + ‖p‖) ^ k' * Real.exp ((R + ε) * |p.1|) := by
  obtain ⟨k, C, hkC⟩ := hT ε hε
  exact exists_norm_cliffordFourierDist_le hkC

/-! ## Continuity of `FT` -/

section Slice

variable {P Q V : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Q]
  [NormedSpace ℝ Q] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The derivatives of `t ↦ G(p, t)` are those of `G` at `(p, t)` along `0 × Q`. -/
theorem iteratedFDeriv_prodMk_right_eq {G : P × Q → V} (hG : ContDiff ℝ ∞ G) (i : ℕ) (p : P)
    (t : Q) :
    iteratedFDeriv ℝ i (fun t => G (p, t)) t =
      (iteratedFDeriv ℝ i G (p, t)).compContinuousLinearMap
        fun _ => ContinuousLinearMap.inr ℝ P Q := by
  have h1 : (fun t => G (p, t)) =
      (fun z => G ((p, 0) + z)) ∘ ContinuousLinearMap.inr ℝ P Q := by
    funext s
    simp
  have hG' : ContDiff ℝ ∞ fun z => G ((p, 0) + z) := hG.comp (contDiff_const.add contDiff_id)
  rw [h1, (ContinuousLinearMap.inr ℝ P Q).iteratedFDeriv_comp_right hG' t (mod_cast le_top),
    iteratedFDeriv_comp_add_left]
  simp

/-- The derivatives of `t ↦ G(p, t)` at `t` are jointly continuous in `(p, t)`. -/
theorem continuous_iteratedFDeriv_prodMk_right {G : P × Q → V} (hG : ContDiff ℝ ∞ G) (i : ℕ) :
    Continuous fun q : P × Q => iteratedFDeriv ℝ i (fun t => G (q.1, t)) q.2 := by
  have h : (fun q : P × Q => iteratedFDeriv ℝ i (fun t => G (q.1, t)) q.2) =
      fun q => ContinuousMultilinearMap.compContinuousLinearMapL
        (fun _ : Fin i => ContinuousLinearMap.inr ℝ P Q) (iteratedFDeriv ℝ i G q) := by
    funext q
    rw [iteratedFDeriv_prodMk_right_eq hG]
    rfl
  rw [h]
  exact (ContinuousMultilinearMap.compContinuousLinearMapL _).continuous.comp
    (hG.continuous_iteratedFDeriv (mod_cast le_top))

end Slice

/-- **`FT` is continuous** [BDS82, 30.17, p. 252, part of "left entire"]: for `T` subtractive on
smooth functions with the estimate of 30.18, `x ↦ FT(x)` is continuous on `ℝ^{n+1}`; the
derivatives `D_t^i E(t, x)`, `i ≤ k`, are uniformly continuous on compact sets of `(x, t)`. -/
theorem continuous_cliffordFourierDist
    {T : (EuclideanPoint n → EuclideanCliffordCoordinates n) → EuclideanCliffordCoordinates n}
    {k : ℕ} {R C : ℝ}
    (hsub : ∀ w₁ w₂ : EuclideanPoint n → EuclideanCliffordCoordinates n, ContDiff ℝ ∞ w₁ →
      ContDiff ℝ ∞ w₂ → T (w₁ - w₂) = T w₁ - T w₂)
    (hT : ∀ w : EuclideanPoint n → EuclideanCliffordCoordinates n, ContDiff ℝ ∞ w → ∀ M : ℝ,
      (∀ i ≤ k, ∀ t : EuclideanPoint n, √(∑ j, t j ^ 2) ≤ R →
        ‖iteratedFDeriv ℝ i w t‖ ≤ M) → ‖T w‖ ≤ C * M) :
    Continuous fun p => 𝔈 (cliffordFourierDist T p) := by
  obtain ⟨G, hG⟩ : ∃ G : (ℝ × EuclideanPoint n) × EuclideanPoint n →
      EuclideanCliffordCoordinates n, G = fun q => 𝔈 (cliffordExp q.2 q.1) := ⟨_, rfl⟩
  have hGs : ContDiff ℝ ∞ G := hG ▸ contDiff_cliffordExp
  have hGp : ∀ p, (fun t => G (p, t)) = fun t => 𝔈 (cliffordExp t p) := fun p => by
    rw [hG]
  have hw : ∀ p, ContDiff ℝ ∞ fun t => G (p, t) := fun p =>
    hGs.comp (contDiff_prodMk_right p)
  set K := Metric.closedBall (0 : EuclideanPoint n) |R|
  have : CompactSpace K := isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  -- uniform convergence of the derivatives on the ball
  have hunif : ∀ i : ℕ, ∀ p : ℝ × EuclideanPoint n, TendstoUniformly
      (fun (p' : ℝ × EuclideanPoint n) (t : K) => iteratedFDeriv ℝ i (fun t => G (p', t)) t.1)
      (fun t : K => iteratedFDeriv ℝ i (fun t => G (p, t)) t.1) (nhds p) := fun i p => by
    obtain ⟨Φ, hΦ⟩ : ∃ Φ : (ℝ × EuclideanPoint n) × EuclideanPoint n → _,
        Φ = fun q => iteratedFDeriv ℝ i (fun t => G (q.1, t)) q.2 := ⟨_, rfl⟩
    have hc : Continuous Φ := hΦ ▸ continuous_iteratedFDeriv_prodMk_right hGs i
    have hc' : Continuous fun q : (ℝ × EuclideanPoint n) × K => Φ (q.1, q.2.1) :=
      hc.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
    have := Continuous.tendstoUniformly (fun (p' : ℝ × EuclideanPoint n) (t : K) => Φ (p', t.1))
      hc' p
    simpa only [hΦ] using this
  refine continuous_iff_continuousAt.2 fun p => Metric.tendsto_nhds.2 fun ε hε => ?_
  set η := ε / (|C| + 1)
  have hη : 0 < η := div_pos hε (by positivity)
  have hall : ∀ᶠ p' in nhds p, ∀ i ∈ Finset.range (k + 1), ∀ t : K,
      dist (iteratedFDeriv ℝ i (fun t => G (p, t)) t.1)
        (iteratedFDeriv ℝ i (fun t => G (p', t)) t.1) < η :=
    (Filter.eventually_all_finset _).2 fun i _ => Metric.tendstoUniformly_iff.1 (hunif i p) η hη
  filter_upwards [hall] with p' hp'
  have hmem : ∀ t : EuclideanPoint n, √(∑ j, t j ^ 2) ≤ R → t ∈ K := fun t ht => by
    have hsup : ‖t‖ ≤ √(∑ j, t j ^ 2) :=
      (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun s => by
        rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun s => t s ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ s))
    rw [mem_closedBall_zero_iff]
    exact (hsup.trans ht).trans (le_abs_self R)
  have hbound := hT ((fun t => G (p', t)) - fun t => G (p, t)) ((hw p').sub (hw p)) η
    fun i hi t ht => by
      rw [iteratedFDeriv_sub_apply ((hw p').contDiffAt.of_le (mod_cast le_top))
        ((hw p).contDiffAt.of_le (mod_cast le_top)), ← dist_eq_norm, dist_comm]
      exact (hp' i (Finset.mem_range.2 (by omega)) ⟨t, hmem t ht⟩).le
  rw [hsub _ _ (hw p') (hw p)] at hbound
  rw [dist_eq_norm]
  simp only [cliffordFourierDist, LinearEquiv.apply_symm_apply]
  rw [← hGp p', ← hGp p]
  calc ‖T (fun t => G (p', t)) - T (fun t => G (p, t))‖ ≤ C * η := hbound
    _ ≤ |C| * η := by gcongr; exact le_abs_self C
    _ < (|C| + 1) * η := by nlinarith
    _ = ε := by rw [mul_div_cancel₀ _ (by positivity)]

end CliffordAnalysis
