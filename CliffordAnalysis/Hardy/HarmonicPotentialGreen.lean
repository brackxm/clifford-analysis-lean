/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hardy.HarmonicPotentialOperators
public import CliffordAnalysis.Hardy.HarmonicPotentialLower
public import ClassicalAnalysis.HalfSpace.PotentialGreen

/-!
# The chain of potentials in the normalization `D = ∂_{x₀} + ē₀∂`

[BDeBDeS11] announces the chain of [BDeBDeS14] with the generalized Cauchy–Riemann operator
`D = ∂_{x₀} + ē₀∂` and its conjugate `D̄ = ∂_{x₀} − ē₀∂`, twice the library's
`cauchyRiemannHS`, `cauchyRiemannConjHS`, and starts from Green's function `K = ½A₀`. Its potentials
are then members `C(k, X)` of the chain (`Hardy/HarmonicPotentialChain.lean`) with scaled
coefficients: `K = C(0, ½a)`, `C₀ = C(0, ½c)`, `C_{−k−1} = C(−k − 1, 2ᵏc)`, `C₁ = C(1, ¼c)`.

* `ChainCoeff.inv_four_smul_eq`, `ChainCoeff.half_smul_mul_half_smul` — the coefficients under
  scaling, in the `ℂ`-algebra `ChainCoeff`;
* `two_smul_cauchyRiemannConjHS_chainKernel_eq`, `two_smul_fderiv_chainKernel_time_eq`,
  `two_smul_neg_spatialDiracHS_chainKernel_eq`,
  `two_smul_neg_conjGenZero_spatialDiracHS_chainKernel_eq`
  — `D̄`, `2∂_{x₀}`, `−2∂`, `−2ē₀∂` on the chain; `isMonogenicHS_chainKernel_smul_c` — `C(k, rc)` is
  monogenic;
* `iterate_chainKernel_eq_of_local` — an operator acting locally steps along the chain, and so do
  its iterates; `iterate_two_smul_cauchyRiemannConjHS_chainKernel`,
  `iterate_two_smul_fderiv_chainKernel_time`,
  `iterate_two_smul_neg_conjGenZero_spatialDiracHS_chainKernel`
  — `D̄ᵏC = (2∂_{x₀})ᵏC = (−2ē₀∂)ᵏC = C(−k − 1, 2ᵏc)`;
* `isFunctionDist_chainDistA_zero_zero`, `isFunctionDist_chainDistA_one_zero`,
  `isFunctionDist_chainDistB_one_zero` — `a₀`, `a₁`, `b₁` are the functions
  `−(2/(m − 1))(1/σ_{m+1})|x̲|^{1−m}`, `(1/σ_m)(1/(m − 2))|x̲|^{2−m}`,
  `−(2/(m − 1))(1/σ_{m+1})x̲/|x̲|^{m−1}`; `radialNormalizer_neg_sub_one`,
  `chainDistA_neg_two_zero_eq_finitePart` — `a_{−2} = (2/σ_{m+1})Fp|x̲|^{−m−1}`, `Fp|x̲|^λ` read as
  `T*_λ/N(λ)` [BDeS04b];
* `chainKernel_ne_of_hil_ne` — coefficients with distinct `h`-parts give distinct potentials;
* the printed forms of [BDeBDeS11] refuted: `not_half_chainKernelA_zero_printed` (`K` with `σ_m`,
  `|x|^m`), `not_chainKernelA_neg_one_printed`, `not_chainKernelB_neg_one_printed`,
  `not_chainDistB_neg_one_printed` (`P`, `Q`, `H` with `σ_m`), `not_chainKernel_neg_one_c_printed`
  (`C = ½P + ½Q`), `chainDist_neg_two_a_ne_laplaceHalf` (`½a_{−2} = (−Δ)^{1/2}δ`),
  `not_quarter_chainKernelB_one_printed` (`B₁` with `|x̲|^{m−1}`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Real Module Set ClassicalAnalysis
open scoped SchwartzMap FourierTransform InnerProductSpace

namespace CliffordAnalysis

variable {m : ℕ}

set_option hygiene false in
local notation "Cl" => EuclideanCliffordAlgebra (m + 1)
set_option hygiene false in
local notation "ι" => CliffordAlgebra.ι (euclideanQuadraticForm (m + 1))
set_option hygiene false in
local notation "𝔼" => EuclideanSpace ℝ (Fin m)

namespace ChainCoeff

theorem inv_four_smul_eq (X : ChainCoeff) : (4⁻¹ : ℂ) • X = (2⁻¹ : ℂ) • (2⁻¹ : ℂ) • X := by
  rw [smul_smul]; norm_num

theorem half_smul_mul_half_smul (X Y : ChainCoeff) :
    (2⁻¹ : ℂ) • X * (2⁻¹ : ℂ) • Y = (4⁻¹ : ℂ) • (X * Y) := by
  rw [smul_mul_assoc, mul_smul_comm, smul_smul]; norm_num

end ChainCoeff

/-! ## `D̄ = ∂_{x₀} − ē₀∂`, `2∂_{x₀}`, `−2∂` and `−2ē₀∂` on the chain -/

/-- **`D̄C(k, X) = C(k − 1, 2cX)`** for `D̄ = ∂_{x₀} − ē₀∂`, twice `cauchyRiemannConjHS`. -/
theorem two_smul_cauchyRiemannConjHS_chainKernel_eq (hm : 0 < m) {k K : ℤ} (hk : k + 1 < m)
    (hK : k - 1 = K) {X Z : ChainCoeff} (hZ : (2 : ℂ) • (ChainCoeff.c * X) = Z) {q : 𝔼 × ℝ}
    (hq : 0 < q.2) :
    (2 : ℂ) • cauchyRiemannConjHS (chainKernel m k X) q = chainKernel m K Z q := by
  subst hZ
  rw [cauchyRiemannConjHS_chainKernel_eq hm hk hK rfl hq, chainKernel_smul]

/-- **`2∂_{x₀}C(k, X) = C(k − 1, 2X)`**. -/
theorem two_smul_fderiv_chainKernel_time_eq (hm : 0 < m) {k K : ℤ} (hk : k + 1 < m)
    (hK : k - 1 = K) {X Z : ChainCoeff} (hZ : (2 : ℂ) • X = Z) {q : 𝔼 × ℝ} (hq : 0 < q.2) :
    (2 : ℂ) • fderiv ℝ (chainKernel m k X) q (0, 1) = chainKernel m K Z q := by
  subst hZ
  rw [fderiv_chainKernel_time_eq hm hk hK X hq, chainKernel_smul]

/-- **`−2∂C(k, X) = C(k − 1, 2hX)`**. -/
theorem two_smul_neg_spatialDiracHS_chainKernel_eq (hm : 0 < m) {k K : ℤ} (hk : k + 1 < m)
    (hK : k - 1 = K) {X Z : ChainCoeff} (hZ : (2 : ℂ) • (ChainCoeff.b * X) = Z) {q : 𝔼 × ℝ}
    (hq : 0 < q.2) :
    (2 : ℂ) • -spatialDiracHS (chainKernel m k X) q = chainKernel m K Z q := by
  subst hZ
  rw [neg_spatialDiracHS_chainKernel_eq hm hk hK rfl hq, chainKernel_smul]

/-- **`−2ē₀∂C(k, X) = C(k − 1, 2ē₀hX)`**. -/
theorem two_smul_neg_conjGenZero_spatialDiracHS_chainKernel_eq (hm : 0 < m) {k K : ℤ}
    (hk : k + 1 < m) (hK : k - 1 = K) {X Z : ChainCoeff}
    (hZ : (2 : ℂ) • (ChainCoeff.e0 * (ChainCoeff.b * X)) = Z) {q : 𝔼 × ℝ} (hq : 0 < q.2) :
    (2 : ℂ) • cliffordLift m (conjGenZeroOp m) (-spatialDiracHS (chainKernel m k X) q) =
      chainKernel m K Z q := by
  subst hZ
  rw [neg_conjGenZero_spatialDiracHS_chainKernel_eq hm hk hK rfl hq, chainKernel_smul]

/-- **`C(k, rc)` is monogenic** in `ℝ₊^{m+1}`, `k + 1 < m`. -/
theorem isMonogenicHS_chainKernel_smul_c (hm : 0 < m) {k : ℤ} (hk : k + 1 < m) (r : ℂ) :
    IsMonogenicHS (chainKernel m k (r • ChainCoeff.c)) {q | 0 < q.2} :=
  ⟨contDiffOn_halfSpaceExt (halfSpaceSymbol_chainKernel hk _), fun q hq => by
    rw [diracHS_eq_cauchyRiemannHS, cauchyRiemannHS_chainKernel hm hk _ hq,
      mul_smul_comm, ChainCoeff.e0b_mul_c, sub_self, smul_zero, map_zero, smul_zero]⟩

/-- **`C_{−k−1} = C(−k − 1, 2ᵏc)` steps down the chain**: `D̄C_{−k−1} = 2∂_{x₀}C_{−k−1} =
−2ē₀∂C_{−k−1} = C_{−k−2}`, `k = 0, 1, …`. -/
theorem potential_chainKernel_pow_two_smul_c (hm : 0 < m) (n : ℕ) {q : 𝔼 × ℝ} (hq : 0 < q.2) :
    (2 : ℂ) • cauchyRiemannConjHS (chainKernel m (-1 - n) ((2 : ℂ) ^ n • ChainCoeff.c)) q =
        chainKernel m (-1 - (n + 1 : ℕ)) ((2 : ℂ) ^ (n + 1) • ChainCoeff.c) q ∧
      (2 : ℂ) • fderiv ℝ (chainKernel m (-1 - n) ((2 : ℂ) ^ n • ChainCoeff.c)) q (0, 1) =
        chainKernel m (-1 - (n + 1 : ℕ)) ((2 : ℂ) ^ (n + 1) • ChainCoeff.c) q ∧
      (2 : ℂ) • cliffordLift m (conjGenZeroOp m)
          (-spatialDiracHS (chainKernel m (-1 - n) ((2 : ℂ) ^ n • ChainCoeff.c)) q) =
        chainKernel m (-1 - (n + 1 : ℕ)) ((2 : ℂ) ^ (n + 1) • ChainCoeff.c) q := by
  have hk : -1 - (n : ℤ) + 1 < m := by omega
  have hK : -1 - (n : ℤ) - 1 = -1 - (n + 1 : ℕ) := by push_cast; ring
  have hs : (2 : ℂ) • (2 : ℂ) ^ n • ChainCoeff.c = (2 : ℂ) ^ (n + 1) • ChainCoeff.c := by
    rw [smul_smul, pow_succ, mul_comm]
  refine ⟨two_smul_cauchyRiemannConjHS_chainKernel_eq hm hk hK ?_ hq,
    two_smul_fderiv_chainKernel_time_eq hm hk hK hs hq,
    two_smul_neg_conjGenZero_spatialDiracHS_chainKernel_eq hm hk hK ?_ hq⟩
  · rw [mul_smul_comm, ChainCoeff.c_mul_c, hs]
  · rw [mul_smul_comm, mul_smul_comm, ChainCoeff.e0_mul_b_mul,
      ChainCoeff.e0b_mul_c, hs]

/-- **`C(k, rc) = ½C(k, ra) + ½C(k, rē₀h)`**: the real part `½A` and imaginary part `½B` of
`C = ½A + ½ē₀B` with `A = C(k, ra)`, `ē₀B = C(k, rē₀h)`. -/
theorem chainKernel_smul_c_eq {k : ℤ} (hk : k + 1 < m) (r : ℂ) {q : 𝔼 × ℝ} (hq : 0 < q.2) :
    chainKernel m k (r • ChainCoeff.c) q = (2⁻¹ : ℂ) • chainKernel m k (r • ChainCoeff.a) q +
      (2⁻¹ : ℂ) • chainKernel m k (r • ChainCoeff.e0b) q := by
  rw [chainKernel_smul, chainKernel_smul, chainKernel_smul, chainKernel_c_eq hk hq, smul_add,
    smul_comm r (2⁻¹ : ℂ), smul_comm r (2⁻¹ : ℂ)]

/-! ## Iterating along the chain -/

/-- **An operator acting locally steps along the chain, and so do its iterates**: if
`Op(C(kₙ, Xₙ)) = C(kₙ₊₁, Xₙ₊₁)` in `ℝ₊^{m+1}` for every `n`, and `Op F` at `q` depends only on `F`
near `q`, then `Opⁿ C(k₀, X₀) = C(kₙ, Xₙ)` in `ℝ₊^{m+1}`. -/
theorem iterate_chainKernel_eq_of_local {Op : (𝔼 × ℝ → CliffordC m) → 𝔼 × ℝ → CliffordC m}
    (hloc : ∀ (F G : 𝔼 × ℝ → CliffordC m) (q : 𝔼 × ℝ), 0 < q.2 → F =ᶠ[𝓝 q] G → Op F q = Op G q)
    (k : ℕ → ℤ) (X : ℕ → ChainCoeff)
    (hstep : ∀ (n : ℕ) (q : 𝔼 × ℝ), 0 < q.2 →
      Op (chainKernel m (k n) (X n)) q = chainKernel m (k (n + 1)) (X (n + 1)) q)
    (n : ℕ) {q : 𝔼 × ℝ} (hq : 0 < q.2) :
    Op^[n] (chainKernel m (k 0) (X 0)) q = chainKernel m (k n) (X n) q := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ← hstep n q hq]
    refine hloc _ _ q hq ?_
    filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds hq] with p hp
    exact ih hp

theorem spatialDiracHS_congr {F G : 𝔼 × ℝ → CliffordC m} {q : 𝔼 × ℝ} (h : F =ᶠ[𝓝 q] G) :
    spatialDiracHS F q = spatialDiracHS G q := by
  simp only [spatialDiracHS, h.fderiv_eq]

/-- **`D̄ᵏC = C(−k − 1, 2ᵏc)`** for `D̄ = ∂_{x₀} − ē₀∂`: `C_{−k−1} = D̄ᵏC`. -/
theorem iterate_two_smul_cauchyRiemannConjHS_chainKernel (hm : 0 < m) (n : ℕ) {q : 𝔼 × ℝ}
    (hq : 0 < q.2) :
    (fun F q => (2 : ℂ) • cauchyRiemannConjHS F q)^[n] (chainKernel m (-1) ChainCoeff.c) q =
      chainKernel m (-1 - n) ((2 : ℂ) ^ n • ChainCoeff.c) q := by
  have h := iterate_chainKernel_eq_of_local (m := m) (Op := fun F q => (2 : ℂ) •
      cauchyRiemannConjHS F q)
    (fun F G q _ h => by simp only [cauchyRiemannConjHS, h.fderiv_eq, spatialDiracHS_congr h])
    (fun n => -1 - n) (fun n => (2 : ℂ) ^ n • ChainCoeff.c)
    (fun n q hq => (potential_chainKernel_pow_two_smul_c hm n hq).1) n hq
  simpa [one_smul] using h

/-- **`(2∂_{x₀})ᵏC = C(−k − 1, 2ᵏc)`**. -/
theorem iterate_two_smul_fderiv_chainKernel_time (hm : 0 < m) (n : ℕ) {q : 𝔼 × ℝ}
    (hq : 0 < q.2) :
    (fun F q => (2 : ℂ) • fderiv ℝ F q (0, 1))^[n] (chainKernel m (-1) ChainCoeff.c) q =
      chainKernel m (-1 - n) ((2 : ℂ) ^ n • ChainCoeff.c) q := by
  have h := iterate_chainKernel_eq_of_local (m := m) (Op := fun F q => (2 : ℂ) • fderiv ℝ F q (0,
      1))
    (fun F G q _ h => by simp only [h.fderiv_eq])
    (fun n => -1 - n) (fun n => (2 : ℂ) ^ n • ChainCoeff.c)
    (fun n q hq => (potential_chainKernel_pow_two_smul_c hm n hq).2.1) n hq
  simpa [one_smul] using h

/-- **`(−2ē₀∂)ᵏC = C(−k − 1, 2ᵏc)`**. -/
theorem iterate_two_smul_neg_conjGenZero_spatialDiracHS_chainKernel (hm : 0 < m) (n : ℕ)
    {q : 𝔼 × ℝ} (hq : 0 < q.2) :
    (fun F q => (2 : ℂ) • cliffordLift m (conjGenZeroOp m) (-spatialDiracHS F q))^[n]
        (chainKernel m (-1) ChainCoeff.c) q =
      chainKernel m (-1 - n) ((2 : ℂ) ^ n • ChainCoeff.c) q := by
  have h := iterate_chainKernel_eq_of_local (m := m)
    (Op := fun F q => (2 : ℂ) • cliffordLift m (conjGenZeroOp m) (-spatialDiracHS F q))
    (fun F G q _ h => by simp only [spatialDiracHS_congr h])
    (fun n => -1 - n) (fun n => (2 : ℂ) ^ n • ChainCoeff.c)
    (fun n q hq => (potential_chainKernel_pow_two_smul_c hm n hq).2.2) n hq
  simpa [one_smul] using h

/-! ## The boundary values that are functions, and `a_{−2}` as a finite part -/

/-- **`a₀ = −(2/(m − 1))(1/σ_{m+1})|x̲|^{1−m}`**, `m ≥ 2`. -/
theorem isFunctionDist_chainDistA_zero_zero (hm : 2 ≤ m) :
    IsFunctionDist (chainDistA (m := m) 0 0) fun x =>
      ((-(2 / ((m : ℝ) - 1)) * (1 / sphereAreaHS m) * ‖x‖ ^ (1 - (m : ℝ)) : ℝ) : ℂ) := by
  rw [chainDistA_zero_zero hm, show -(m : ℂ) + 1 = ((1 - (m : ℝ) : ℝ) : ℂ) by push_cast; ring]
  refine isFunctionDist_smul_tStar (by omega) (by linarith) fun x _ => ?_
  rw [show (((1 - (m : ℝ) : ℝ) : ℂ)) = 1 - (m : ℂ) by push_cast; ring, radialNormalizer_one_sub,
    show (1 : ℂ) - m = ((1 - (m : ℝ) : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_cpow (norm_nonneg x)]
  push_cast
  ring

/-- **`a₁ = (1/σ_m)(1/(m − 2))|x̲|^{2−m}`**, `σ_m = 2π^{m/2}/Γ(m/2)`, `m ≥ 3`. -/
theorem isFunctionDist_chainDistA_one_zero (hm : 3 ≤ m) :
    IsFunctionDist (chainDistA (m := m) 1 0) fun x =>
      ((1 / (2 * π ^ ((m : ℝ) / 2) / Real.Gamma ((m : ℝ) / 2)) * (1 / ((m : ℝ) - 2)) *
        ‖x‖ ^ (2 - (m : ℝ)) : ℝ) : ℂ) := by
  rw [chainDistA_one_zero hm, show -(m : ℂ) + 2 = ((2 - (m : ℝ) : ℝ) : ℂ) by push_cast; ring]
  refine isFunctionDist_smul_tStar (by omega) (by linarith) fun x _ => ?_
  rw [radialNormalizer_ofReal, finrank_euclideanSpace_fin, show (2 - (m : ℝ) + m) / 2 = 1 by ring,
    Real.rpow_one, Real.Gamma_one, div_one, ← Complex.ofReal_cpow (norm_nonneg x)]
  have := pi_pos
  push_cast
  field_simp

/-- **`b₁ = −(2/(m − 1))(1/σ_{m+1})x̲/|x̲|^{m−1}`**, in each coordinate, `m ≥ 3`. -/
theorem isFunctionDist_chainDistB_one_zero (hm : 3 ≤ m) (j : Fin m) :
    IsFunctionDist (chainDistB (m := m) 1 0 j) fun x =>
      ((-(2 / ((m : ℝ) - 1)) * (1 / sphereAreaHS m) * (x j / ‖x‖ ^ (m - 1)) : ℝ) : ℂ) := by
  rw [chainDistB_one_zero hm j, show -(m : ℂ) + 2 = ((2 - (m : ℝ) : ℝ) : ℂ) by push_cast; ring]
  refine isFunctionDist_smul_uStar (by omega) (by linarith) j fun x hx => ?_
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hs : √π * √π = π := Real.mul_self_sqrt pi_pos.le
  have : 0 < √π := Real.sqrt_pos.2 pi_pos
  have hP : π ^ ((3 : ℝ) / 2) = π * √π := by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add pi_pos, Real.rpow_one,
      Real.sqrt_eq_rpow]
  have hG : Real.Gamma (3 / 2) = √π / 2 := by
    rw [show (3 : ℝ) / 2 = (1 : ℕ) + 1 / 2 by norm_num, Real.Gamma_nat_add_half]; norm_num
  have hN : radialNormalizer 𝔼 (((2 - (m : ℝ) : ℝ) : ℂ) + 1) = ((2 * π : ℝ) : ℂ) := by
    rw [show (((2 - (m : ℝ) : ℝ) : ℂ) + 1) = ((3 - (m : ℝ) : ℝ) : ℂ) by push_cast; ring,
      radialNormalizer_ofReal, finrank_euclideanSpace_fin, show (3 - (m : ℝ) + m) / 2 = 3 / 2 by
        ring, hP, hG]
    congr 1
    field_simp
  have hpow : ‖x‖ ^ (2 - (m : ℝ)) * (x j / ‖x‖) = x j / ‖x‖ ^ (m - 1) := by
    rw [Real.rpow_sub hn, Real.rpow_two, Real.rpow_natCast]
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 3 := ⟨m - 3, by omega⟩
    rw [show n + 3 - 1 = n + 2 by omega]
    field_simp
    ring
  rw [hN, ← Complex.ofReal_cpow (norm_nonneg x)]
  have hσ := (sphereAreaHS_pos (m := m)).ne'
  have hm1 : (m : ℝ) - 1 ≠ 0 := by have : (3 : ℝ) ≤ m := by exact_mod_cast hm
                                   linarith
  rw [← hpow]
  push_cast
  field_simp

/-- **`N(−m − 1) = π^{−1/2}/Γ(−1/2) = −1/(2π)`**, the normalizer of `T*_{−m−1}`. -/
theorem radialNormalizer_neg_sub_one :
    radialNormalizer 𝔼 (-(m : ℂ) - 1) = ((-(1 / (2 * π)) : ℝ) : ℂ) := by
  rw [show -(m : ℂ) - 1 = ((-(m : ℝ) - 1 : ℝ) : ℂ) by push_cast; ring, radialNormalizer_ofReal,
    finrank_euclideanSpace_fin, show (-(m : ℝ) - 1 + m) / 2 = -(1 / 2) by ring]
  have hG : Real.Gamma (-(1 / 2)) = -2 * √π := by
    have h := Real.Gamma_add_one (s := -(1 / 2)) (by norm_num)
    rw [show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, Real.Gamma_one_half_eq] at h
    linarith
  have hs : √π * √π = π := Real.mul_self_sqrt pi_pos.le
  have : 0 < √π := Real.sqrt_pos.2 pi_pos
  rw [hG, Real.rpow_neg pi_pos.le, ← Real.sqrt_eq_rpow]
  congr 1
  field_simp
  linear_combination hs

/-- **`a_{−2} = (2/σ_{m+1})Fp|x̲|^{−m−1}`**, `Fp|x̲|^{−m−1} = T*_{−m−1}/N(−m − 1)` [BDeS04b]
(`tStar_testSchwartz_eq_finitePartCont`). -/
theorem chainDistA_neg_two_zero_eq_finitePart (hm : 0 < m) :
    chainDistA (m := m) (-2) 0 = ((2 / sphereAreaHS m : ℝ) : ℂ) •
      (radialNormalizer 𝔼 (-(m : ℂ) - 1))⁻¹ • tStar 𝔼 (-(m : ℂ) - 1) := by
  rw [chainDistA_neg_two_zero hm, radialNormalizer_neg_sub_one, smul_smul]
  congr 1
  have := pi_pos
  have hσ := (sphereAreaHS_pos (m := m)).ne'
  push_cast
  field_simp
  ring

/-! ## Green's function `K = C(0, ½a)` and its conjugate `L = C(0, ½h)` -/

/-- **[BDeBDeS11, §4]**: `P = 2∂_{x₀}K = −2∂L`, `Q = 2∂_{x₀}L = −2∂K`, `m ≥ 2`. -/
theorem poisson_half_chainKernel (hm : 1 < m) {q : 𝔼 × ℝ} (hq : 0 < q.2) :
    ((2 : ℂ) • fderiv ℝ (chainKernel m 0 ((2⁻¹ : ℂ) • ChainCoeff.a)) q (0, 1) =
        chainKernel m (-1) ChainCoeff.a q ∧
      (2 : ℂ) • -spatialDiracHS (chainKernel m 0 ((2⁻¹ : ℂ) • ChainCoeff.b)) q =
        chainKernel m (-1) ChainCoeff.a q) ∧
    ((2 : ℂ) • fderiv ℝ (chainKernel m 0 ((2⁻¹ : ℂ) • ChainCoeff.b)) q (0, 1) =
        chainKernel m (-1) ChainCoeff.b q ∧
      (2 : ℂ) • -spatialDiracHS (chainKernel m 0 ((2⁻¹ : ℂ) • ChainCoeff.a)) q =
        chainKernel m (-1) ChainCoeff.b q) := by
  have hm0 : 0 < m := by omega
  refine ⟨⟨two_smul_fderiv_chainKernel_time_eq hm0 (by omega) (by norm_num)
      (smul_inv_smul₀ (two_ne_zero : (2 : ℂ) ≠ 0) _) hq,
    two_smul_neg_spatialDiracHS_chainKernel_eq hm0 (by omega) (by norm_num) ?_ hq⟩,
    ⟨two_smul_fderiv_chainKernel_time_eq hm0 (by omega) (by norm_num)
      (smul_inv_smul₀ (two_ne_zero : (2 : ℂ) ≠ 0) _) hq,
    two_smul_neg_spatialDiracHS_chainKernel_eq hm0 (by omega) (by norm_num) ?_ hq⟩⟩
  · rw [mul_smul_comm, ChainCoeff.b_mul_b, smul_inv_smul₀ (two_ne_zero : (2 : ℂ) ≠ 0)]
  · rw [mul_smul_comm, ChainCoeff.mul_a, smul_inv_smul₀ (two_ne_zero : (2 : ℂ) ≠ 0)]

/-- **[BDeBDeS11, §5]**: `D̄K = D̄(ē₀L) = C`, and `C₀ = C(0, ½c)` is a monogenic potential of `C`:
`D̄C₀ = 2∂_{x₀}C₀ = −2ē₀∂C₀ = C`, `m ≥ 2`. -/
theorem upstream_C_zero (hm : 1 < m) {q : 𝔼 × ℝ} (hq : 0 < q.2) :
    ((2 : ℂ) • cauchyRiemannConjHS (chainKernel m 0 ((2⁻¹ : ℂ) • ChainCoeff.a)) q =
        chainKernel m (-1) ChainCoeff.c q ∧
      (2 : ℂ) • cauchyRiemannConjHS (chainKernel m 0 ((2⁻¹ : ℂ) • ChainCoeff.e0b)) q =
        chainKernel m (-1) ChainCoeff.c q) ∧
    ((2 : ℂ) • cauchyRiemannConjHS (chainKernel m 0 ((2⁻¹ : ℂ) • ChainCoeff.c)) q =
        chainKernel m (-1) ChainCoeff.c q ∧
      (2 : ℂ) • fderiv ℝ (chainKernel m 0 ((2⁻¹ : ℂ) • ChainCoeff.c)) q (0, 1) =
        chainKernel m (-1) ChainCoeff.c q ∧
      (2 : ℂ) • cliffordLift m (conjGenZeroOp m)
          (-spatialDiracHS (chainKernel m 0 ((2⁻¹ : ℂ) • ChainCoeff.c)) q) =
        chainKernel m (-1) ChainCoeff.c q) := by
  have hm0 : 0 < m := by omega
  refine ⟨⟨two_smul_cauchyRiemannConjHS_chainKernel_eq hm0 (by omega) (by norm_num) ?_ hq,
    two_smul_cauchyRiemannConjHS_chainKernel_eq hm0 (by omega) (by norm_num) ?_ hq⟩,
    two_smul_cauchyRiemannConjHS_chainKernel_eq hm0 (by omega) (by norm_num) ?_ hq,
    two_smul_fderiv_chainKernel_time_eq hm0 (by omega) (by norm_num)
      (smul_inv_smul₀ (two_ne_zero : (2 : ℂ) ≠ 0) _) hq,
    two_smul_neg_conjGenZero_spatialDiracHS_chainKernel_eq hm0 (by omega) (by norm_num) ?_ hq⟩
  · rw [mul_smul_comm, ChainCoeff.mul_a, smul_inv_smul₀ (two_ne_zero : (2 : ℂ) ≠ 0)]
  · rw [mul_smul_comm, ChainCoeff.c_mul_e0b, smul_inv_smul₀ (two_ne_zero : (2 : ℂ) ≠ 0)]
  · rw [mul_smul_comm, ChainCoeff.c_mul_c, smul_inv_smul₀ (two_ne_zero : (2 : ℂ) ≠ 0)]
  · rw [mul_smul_comm, mul_smul_comm, ChainCoeff.e0_mul_b_mul,
      ChainCoeff.e0b_mul_c, smul_inv_smul₀ (two_ne_zero : (2 : ℂ) ≠ 0)]

/-! ## The upstream potentials `A₁ = K ∗ k`, `B₁ = K ∗ l` -/

/-- **`A₁ = K ∗ k = L ∗ l`, `B₁ = K ∗ l = L ∗ k`** with `K = C(0, ½a)`, `L = C(0, ½h)`,
`k = D(0, 0, ½a)`, `l = D(0, 0, ½h)`, `A₁ = C(1, ¼a)`, `B₁ = C(1, ¼h)`, at every `x₀ ≥ 0`
(`x₀ = 0`: `k ∗ k = l ∗ l = a₁`, `k ∗ l = l ∗ k = b₁`), `m ≥ 3`. -/
theorem isBasisConvolution_chainDist_zero_half (hm : 2 < m) {t : ℝ} (ht : 0 ≤ t) :
    (IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m 0 t ((2⁻¹ : ℂ) •
        ChainCoeff.a))
        (chainDist m 0 0 ((2⁻¹ : ℂ) • ChainCoeff.a)) (chainDist m 1 t ((4⁻¹ : ℂ) • ChainCoeff.a)) ∧
      IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m 0 t ((2⁻¹ : ℂ) •
          ChainCoeff.b))
        (chainDist m 0 0 ((2⁻¹ : ℂ) • ChainCoeff.b)) (chainDist m 1 t ((4⁻¹ : ℂ) • ChainCoeff.a))) ∧
    (IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m 0 t ((2⁻¹ : ℂ) •
        ChainCoeff.a))
        (chainDist m 0 0 ((2⁻¹ : ℂ) • ChainCoeff.b)) (chainDist m 1 t ((4⁻¹ : ℂ) • ChainCoeff.b)) ∧
      IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m 0 t ((2⁻¹ : ℂ) •
          ChainCoeff.b))
        (chainDist m 0 0 ((2⁻¹ : ℂ) • ChainCoeff.a)) (chainDist m 1 t ((4⁻¹ : ℂ) • ChainCoeff.b)))
            :=
  ⟨⟨isBasisConvolution_chainDist_eq (by omega) (by omega) (by omega) (by norm_num) (by omega) ht
      le_rfl (add_zero t) (by rw [ChainCoeff.half_smul_mul_half_smul, ChainCoeff.a_mul]),
    isBasisConvolution_chainDist_eq (by omega) (by omega) (by omega) (by norm_num) (by omega) ht
      le_rfl (add_zero t) (by rw [ChainCoeff.half_smul_mul_half_smul, ChainCoeff.b_mul_b])⟩,
    ⟨isBasisConvolution_chainDist_eq (by omega) (by omega) (by omega) (by norm_num) (by omega) ht
      le_rfl (add_zero t) (by rw [ChainCoeff.half_smul_mul_half_smul, ChainCoeff.a_mul]),
    isBasisConvolution_chainDist_eq (by omega) (by omega) (by omega) (by norm_num) (by omega) ht
      le_rfl (add_zero t) (by rw [ChainCoeff.half_smul_mul_half_smul, ChainCoeff.mul_a])⟩⟩

/-- **[BDeBDeS11, §5 (i)–(iv)]**: (i) `∂_{x₀}A₁ = ½K`, `∂_{x₀}K = ½P`, `½P ∗ k = ½K`;
(ii) `−∂A₁ = ½L`, `−∂K = ½Q`, `½Q ∗ k = ½L`; (iii) `∂_{x₀}B₁ = ½L`, `½P ∗ l = ½L`;
(iv) `−∂B₁ = ½K`, `½Q ∗ l = ½K`, at `x₀ > 0`, `m ≥ 3`. -/
theorem upstream_half_chainKernel (hm : 2 < m) {q : 𝔼 × ℝ} (hq : 0 < q.2) :
    (fderiv ℝ (chainKernel m 1 ((4⁻¹ : ℂ) • ChainCoeff.a)) q (0, 1) =
        (2⁻¹ : ℂ) • chainKernel m 0 ((2⁻¹ : ℂ) • ChainCoeff.a) q ∧
      fderiv ℝ (chainKernel m 0 ((2⁻¹ : ℂ) • ChainCoeff.a)) q (0, 1) =
        (2⁻¹ : ℂ) • chainKernel m (-1) ChainCoeff.a q ∧
      IsBasisConvolution (euclideanCliffordBasis (m + 1))
        (chainDist m (-1) q.2 ((2⁻¹ : ℂ) • ChainCoeff.a))
        (chainDist m 0 0 ((2⁻¹ : ℂ) • ChainCoeff.a)) (chainDist m 0 q.2 ((4⁻¹ : ℂ) •
            ChainCoeff.a))) ∧
    (-spatialDiracHS (chainKernel m 1 ((4⁻¹ : ℂ) • ChainCoeff.a)) q =
        (2⁻¹ : ℂ) • chainKernel m 0 ((2⁻¹ : ℂ) • ChainCoeff.b) q ∧
      -spatialDiracHS (chainKernel m 0 ((2⁻¹ : ℂ) • ChainCoeff.a)) q =
        (2⁻¹ : ℂ) • chainKernel m (-1) ChainCoeff.b q ∧
      IsBasisConvolution (euclideanCliffordBasis (m + 1))
        (chainDist m (-1) q.2 ((2⁻¹ : ℂ) • ChainCoeff.b))
        (chainDist m 0 0 ((2⁻¹ : ℂ) • ChainCoeff.a)) (chainDist m 0 q.2 ((4⁻¹ : ℂ) •
            ChainCoeff.b))) ∧
    (fderiv ℝ (chainKernel m 1 ((4⁻¹ : ℂ) • ChainCoeff.b)) q (0, 1) =
        (2⁻¹ : ℂ) • chainKernel m 0 ((2⁻¹ : ℂ) • ChainCoeff.b) q ∧
      IsBasisConvolution (euclideanCliffordBasis (m + 1))
        (chainDist m (-1) q.2 ((2⁻¹ : ℂ) • ChainCoeff.a))
        (chainDist m 0 0 ((2⁻¹ : ℂ) • ChainCoeff.b)) (chainDist m 0 q.2 ((4⁻¹ : ℂ) •
            ChainCoeff.b))) ∧
    (-spatialDiracHS (chainKernel m 1 ((4⁻¹ : ℂ) • ChainCoeff.b)) q =
        (2⁻¹ : ℂ) • chainKernel m 0 ((2⁻¹ : ℂ) • ChainCoeff.a) q ∧
      IsBasisConvolution (euclideanCliffordBasis (m + 1))
        (chainDist m (-1) q.2 ((2⁻¹ : ℂ) • ChainCoeff.b))
        (chainDist m 0 0 ((2⁻¹ : ℂ) • ChainCoeff.b)) (chainDist m 0 q.2 ((4⁻¹ : ℂ) •
            ChainCoeff.a))) := by
  have hm0 : 0 < m := by omega
  have conv : ∀ X Y Z : ChainCoeff, X * Y = Z → IsBasisConvolution (euclideanCliffordBasis (m + 1))
      (chainDist m (-1) q.2 ((2⁻¹ : ℂ) • X)) (chainDist m 0 0 ((2⁻¹ : ℂ) • Y))
      (chainDist m 0 q.2 ((4⁻¹ : ℂ) • Z)) := fun X Y Z h =>
    isBasisConvolution_chainDist_eq hm0 (by omega) (by omega) (by norm_num) (by omega) hq.le le_rfl
      (add_zero _) (by rw [ChainCoeff.half_smul_mul_half_smul, h])
  have t1 := fun X => fderiv_chainKernel_time_eq (m := m) hm0 (k := 1) (K := 0) (by omega)
    (by norm_num) X hq
  have t0 := fun X => fderiv_chainKernel_time_eq (m := m) hm0 (k := 0) (K := -1) (by omega)
    (by norm_num) X hq
  have d1 := fun X => neg_spatialDiracHS_chainKernel_eq (m := m) hm0 (k := 1) (K := 0) (by omega)
    (by norm_num) (X := X) rfl hq
  have d0 := fun X => neg_spatialDiracHS_chainKernel_eq (m := m) hm0 (k := 0) (K := -1) (by omega)
    (by norm_num) (X := X) rfl hq
  refine ⟨⟨?_, ?_, conv _ _ _ (ChainCoeff.a_mul _)⟩, ⟨?_, ?_, conv _ _ _ (ChainCoeff.mul_a _)⟩,
    ⟨?_, conv _ _ _ (ChainCoeff.a_mul _)⟩, ⟨?_, conv _ _ _ ChainCoeff.b_mul_b⟩⟩
  · rw [t1, ChainCoeff.inv_four_smul_eq, chainKernel_smul]
  · rw [t0, chainKernel_smul]
  · rw [d1, mul_smul_comm, ChainCoeff.mul_a, ChainCoeff.inv_four_smul_eq, chainKernel_smul]
  · rw [d0, mul_smul_comm, ChainCoeff.mul_a, chainKernel_smul]
  · rw [t1, ChainCoeff.inv_four_smul_eq, chainKernel_smul]
  · rw [d1, mul_smul_comm, ChainCoeff.b_mul_b, ChainCoeff.inv_four_smul_eq,
      chainKernel_smul]

/-- **[BDeBDeS11, §5]**: `C₁ = C(1, ¼c)` is a monogenic potential of `C₀ = C(0, ½c)`:
`D̄C₁ = 2∂_{x₀}C₁ = −2ē₀∂C₁ = C₀`, `m ≥ 3`. -/
theorem upstream_C_one (hm : 2 < m) {q : 𝔼 × ℝ} (hq : 0 < q.2) :
    (2 : ℂ) • cauchyRiemannConjHS (chainKernel m 1 ((4⁻¹ : ℂ) • ChainCoeff.c)) q =
        chainKernel m 0 ((2⁻¹ : ℂ) • ChainCoeff.c) q ∧
      (2 : ℂ) • fderiv ℝ (chainKernel m 1 ((4⁻¹ : ℂ) • ChainCoeff.c)) q (0, 1) =
        chainKernel m 0 ((2⁻¹ : ℂ) • ChainCoeff.c) q ∧
      (2 : ℂ) • cliffordLift m (conjGenZeroOp m)
          (-spatialDiracHS (chainKernel m 1 ((4⁻¹ : ℂ) • ChainCoeff.c)) q) =
        chainKernel m 0 ((2⁻¹ : ℂ) • ChainCoeff.c) q := by
  have hm0 : 0 < m := by omega
  have hs : (2 : ℂ) • (4⁻¹ : ℂ) • ChainCoeff.c = (2⁻¹ : ℂ) • ChainCoeff.c := by
    rw [smul_smul]; norm_num
  refine ⟨two_smul_cauchyRiemannConjHS_chainKernel_eq hm0 (by omega) (by norm_num) ?_ hq,
    two_smul_fderiv_chainKernel_time_eq hm0 (by omega) (by norm_num) hs hq,
    two_smul_neg_conjGenZero_spatialDiracHS_chainKernel_eq hm0 (by omega) (by norm_num) ?_ hq⟩
  · rw [mul_smul_comm, ChainCoeff.c_mul_c, hs]
  · rw [mul_smul_comm, mul_smul_comm, ChainCoeff.e0_mul_b_mul,
      ChainCoeff.e0b_mul_c, hs]

/-! ## The boundary values of the downstream potentials -/

/-- **[BDeBDeS11, §4 (i)–(iv)]**: with `A_{−k−1} = C(−k − 1, 2ᵏa)`, `B_{−k−1} = C(−k − 1, 2ᵏh)`,
`½a_{−2l} = 2^{2l−2}(−∂)^{2l−1}H`, `½b_{−2l} = 2^{2l−2}(−∂)^{2l−1}δ`,
`½a_{−2l−1} = 2^{2l−1}∂^{2l}δ`,
`½b_{−2l−1} = 2^{2l−1}∂^{2l}H`, `l ≥ 1`; `(−∂)^{2l−1} = −∂^{2l−1}`. -/
theorem half_smul_chainDist_pow_eq_iterate (hm : 0 < m) (l : ℕ) (hl : 1 ≤ l) :
    (chainDist m (-(2 * (l : ℤ))) 0 ((2⁻¹ : ℂ) • (2 : ℂ) ^ (2 * l - 1) • ChainCoeff.a) =
        (fun ℓ => (2 : ℂ) ^ (2 * l - 2) •
          (fun D (ℓ : Module.Dual ℝ Cl) => -chainDiracDist D ℓ)^[2 * l - 1]
            (chainDist m (-1) 0 ChainCoeff.b) ℓ) ∧
      chainDist m (-(2 * (l : ℤ))) 0 ((2⁻¹ : ℂ) • (2 : ℂ) ^ (2 * l - 1) • ChainCoeff.b) =
        (fun ℓ => (2 : ℂ) ^ (2 * l - 2) •
          (fun D (ℓ : Module.Dual ℝ Cl) => -chainDiracDist D ℓ)^[2 * l - 1]
            (chainDist m (-1) 0 ChainCoeff.a) ℓ)) ∧
    (chainDist m (-(2 * (l : ℤ)) - 1) 0 ((2⁻¹ : ℂ) • (2 : ℂ) ^ (2 * l) • ChainCoeff.a) =
        (fun ℓ => (2 : ℂ) ^ (2 * l - 1) •
          (fun D (ℓ : Module.Dual ℝ Cl) => -chainDiracDist D ℓ)^[2 * l]
            (chainDist m (-1) 0 ChainCoeff.a) ℓ) ∧
      chainDist m (-(2 * (l : ℤ)) - 1) 0 ((2⁻¹ : ℂ) • (2 : ℂ) ^ (2 * l) • ChainCoeff.b) =
        (fun ℓ => (2 : ℂ) ^ (2 * l - 1) •
          (fun D (ℓ : Module.Dual ℝ Cl) => -chainDiracDist D ℓ)^[2 * l]
            (chainDist m (-1) 0 ChainCoeff.b) ℓ)) := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := chainDist_neg_eq_iterate hm l hl
  obtain ⟨n, rfl⟩ : ∃ n, l = n + 1 := ⟨l - 1, by omega⟩
  have e1 : (2⁻¹ : ℂ) * 2 ^ (2 * (n + 1) - 1) = 2 ^ (2 * (n + 1) - 2) := by
    rw [show 2 * (n + 1) - 1 = (2 * (n + 1) - 2) + 1 by omega, pow_succ]; field_simp
  have e2 : (2⁻¹ : ℂ) * 2 ^ (2 * (n + 1)) = 2 ^ (2 * (n + 1) - 1) := by
    rw [show 2 * (n + 1) = (2 * (n + 1) - 1) + 1 by omega, pow_succ]
    field_simp
    rw [show 2 * (n + 1) - 1 + 1 - 1 = 2 * (n + 1) - 1 by omega]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> funext ℓ <;>
    simp only [smul_smul, chainDist_smul, e1, e2, h1, h2, h3, h4]

/-- **`a_{−2l−1} = (−Δ)ˡδ`, `b_{−2l−1} = (−Δ)ˡH`** (`chainDist_two_mul_sub_one_a`,
`chainDist_two_mul_sub_one_b` at `k = −l`). -/
theorem chainDist_neg_two_mul_sub_one_eq_powKernel (hm : 0 < m) (l : ℕ) :
    chainDist m (-(2 * (l : ℤ)) - 1) 0 ChainCoeff.a = powKernel m (2 * l) 1 0 ∧
      chainDist m (-(2 * (l : ℤ)) - 1) 0 ChainCoeff.b = powKernel m (2 * l) 0 1 := by
  have ha := (chainDist_two_mul_sub_one_a hm (-(l : ℤ)) (by omega)).2
  have hb := (chainDist_two_mul_sub_one_b hm (-(l : ℤ)) (by omega)).2
  rw [show 2 * (-(l : ℤ)) - 1 = -(2 * (l : ℤ)) - 1 by ring,
    show -(2 * (((-(l : ℤ)) : ℤ) : ℂ)) = 2 * l by push_cast; ring] at ha hb
  exact ⟨ha, hb⟩

/-- **The Hilbert pairs of the scaled chain**: `H ∗ D(k, t, ra) = D(k, t, rh)`,
`H ∗ D(k, t, rh) = D(k, t, ra)`. -/
theorem hilbert_chainDist_smul (hm : 0 < m) {k : ℤ} (hk : k + 1 < m) (r : ℂ) {t : ℝ}
    (ht : 0 ≤ t) :
    IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m (-1) 0 ChainCoeff.b)
        (chainDist m k t (r • ChainCoeff.a)) (chainDist m k t (r • ChainCoeff.b)) ∧
      IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m (-1) 0 ChainCoeff.b)
        (chainDist m k t (r • ChainCoeff.b)) (chainDist m k t (r • ChainCoeff.a)) :=
  ⟨isBasisConvolution_chainDist_eq hm (by omega) hk (by ring) hk le_rfl ht (zero_add t)
    (by rw [mul_smul_comm, ChainCoeff.mul_a]),
    isBasisConvolution_chainDist_eq hm (by omega) hk (by ring) hk le_rfl ht (zero_add t)
    (by rw [mul_smul_comm, ChainCoeff.b_mul_b])⟩

/-- **[BDeBDeS11, §4]: the Hilbert–Dirac operator** `a_{−2} = −∂H = H ∗ (−∂δ) = −(−Δ)^{1/2}δ`. -/
theorem chainDist_neg_two_a_eq_hilbertDirac (hm : 0 < m) :
    (fun ℓ => -chainDiracDist (chainDist m (-1) 0 ChainCoeff.b) ℓ) =
        chainDist m (-2) 0 ChainCoeff.a ∧
      IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m (-1) 0 ChainCoeff.b)
        (chainDist m (-2) 0 ChainCoeff.b) (chainDist m (-2) 0 ChainCoeff.a) ∧
      chainDist m (-2) 0 ChainCoeff.a = fun ℓ => -powKernel m 1 1 0 ℓ := by
  refine ⟨(neg_chainDiracDist_chainDist_abc hm (k := -1) (by omega) (by norm_num) le_rfl).2.1,
    (hilbert_chainDist hm (k := -2) (by omega) (by norm_num) (by omega) le_rfl).2.1, ?_⟩
  have h := (chainDist_two_mul_a hm (-1) (by omega)).2
  rwa [show (2 * (-1) : ℤ) = -2 by norm_num, show -(2 * (((-1 : ℤ)) : ℂ) + 1) = 1 by
    push_cast; ring] at h

/-! ## Distinct coefficients of `h` -/

/-- **Coefficients with distinct `h`-parts give distinct potentials** in `ℝ₊^{m+1}`. -/
theorem chainKernel_ne_of_hil_ne (hm : 0 < m) {k : ℤ} (hk : k + 1 < m) {X Y : ChainCoeff}
    (h : X.hil ≠ Y.hil) :
    ¬ ∀ q : 𝔼 × ℝ, 0 < q.2 → chainKernel m k X q = chainKernel m k Y q := by
  intro H
  have he : chainDist m k 0 X = chainDist m k 0 Y := funext fun ℓ => by
    ext φ
    refine tendsto_nhds_unique (tendsto_integral_chainKernel hk X ℓ φ)
      ((tendsto_integral_chainKernel hk Y ℓ φ).congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with t ht
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [H (x, t) ht]
  have hμ : -(m : ℝ) < (((-(k + 1) : ℤ) : ℂ)).re := by
    have : ((k : ℝ) + 1) < m := by exact_mod_cast hk
    simp only [Complex.intCast_re]; push_cast; linarith
  rw [chainDist_zero_eq_powerDist hk, chainDist_zero_eq_powerDist hk] at he
  have h2 := hil_eq_of_powerDist_eq hm hμ he
  simp only [ChainCoeff.smul_def] at h2
  exact h (mul_left_cancel₀ (zpow_ne_zero _ (by norm_num)) h2)

/-! ## The printed forms of [BDeBDeS11] -/

/-- **The printed `K = −(1/(m − 1))(1/σ_m)|x|^{−m}` fails** for the Green's function `K = ½A₀`
already at `m = 2`, `x = e₀`: `½A₀ = −1/(4π)`, the printed value `−1/(2π)`. -/
theorem not_half_chainKernelA_zero_printed : ¬ ∀ m : ℕ, 2 ≤ m → ∀ t : ℝ, 0 < t →
    ∀ x : EuclideanSpace ℝ (Fin m), (2⁻¹ : ℂ) * chainKernelA 0 (x, t) =
      ((-(1 / ((m : ℝ) - 1)) * (1 / (2 * π ^ ((m : ℝ) / 2) / Real.Gamma ((m : ℝ) / 2))) *
        (t ^ 2 + ‖x‖ ^ 2) ^ (-(m : ℝ) / 2) : ℝ) : ℂ) := by
  intro H
  have h := H 2 le_rfl 1 one_pos 0
  rw [chainKernelA_zero_eq le_rfl one_pos, poissonConst_two,
    show (2⁻¹ : ℂ) = ((2⁻¹ : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_mul,
    Complex.ofReal_inj] at h
  norm_num [Real.Gamma_one] at h

/-- **The printed `P = (2/σ_m)x₀/|x|^{m+1}` fails** at `m = 2`, `x = e₀`: `A_{−1} = P = 2/σ₃ =
1/(2π)`, the printed value `1/π`. -/
theorem not_chainKernelA_neg_one_printed : ¬ ∀ m : ℕ, 1 ≤ m → ∀ t : ℝ, 0 < t →
    ∀ x : EuclideanSpace ℝ (Fin m), chainKernelA (-1) (x, t) =
      ((2 / (2 * π ^ ((m : ℝ) / 2) / Real.Gamma ((m : ℝ) / 2)) * t /
        (t ^ 2 + ‖x‖ ^ 2) ^ (((m : ℝ) + 1) / 2) : ℝ) : ℂ) := by
  intro H
  have h := H 2 (by norm_num) 1 one_pos 0
  rw [(chainKernel_neg_one_eq one_pos (0 : Fin 2) 0).1, sphereAreaHS_two] at h
  have h' := Complex.ofReal_injective h
  norm_num [Real.Gamma_one] at h'
  have := pi_pos
  field_simp at h'
  linarith

/-- **The printed `Q = −(2/σ_m)x̲/|x|^{m+1}` fails** at `m = 2`, `x = (e₁, 1)`. -/
theorem not_chainKernelB_neg_one_printed : ¬ ∀ m : ℕ, 1 ≤ m → ∀ t : ℝ, 0 < t → ∀ j : Fin m,
    ∀ x : EuclideanSpace ℝ (Fin m), chainKernelB (-1) j (x, t) =
      ((-(2 / (2 * π ^ ((m : ℝ) / 2) / Real.Gamma ((m : ℝ) / 2)) * x j /
        (t ^ 2 + ‖x‖ ^ 2) ^ (((m : ℝ) + 1) / 2)) : ℝ) : ℂ) := by
  intro H
  have h := H 2 (by norm_num) 1 one_pos 0 (EuclideanSpace.single 0 1)
  rw [(chainKernel_neg_one_eq one_pos (0 : Fin 2) _).2, sphereAreaHS_two] at h
  have h' := Complex.ofReal_injective h
  simp only [norm_single_one, single_one_apply_self] at h'
  norm_num [Real.Gamma_one] at h'
  have := pi_pos
  have hp : (0 : ℝ) < 2 ^ ((3 : ℝ) / 2) := by positivity
  field_simp at h'
  nlinarith

/-- **The printed Hilbert kernel `H = −(2/σ_m)U*_{−m}` fails** at `m = 2`: `H = −(2/σ₃)U*_{−2}` and
`U*_{−2} ≠ 0`, since `H ∗ H = δ` reads `H` as `−b₀U*_{−m}` with `b₀ ≠ 0`. -/
theorem not_chainDistB_neg_one_printed : ¬ ∀ m : ℕ, 1 ≤ m → ∀ j : Fin m,
    chainDistB (m := m) (-1) 0 j = ((-(2 / (2 * π ^ ((m : ℝ) / 2) / Real.Gamma ((m : ℝ) / 2))) :
      ℝ) : ℂ) • uStar (EuclideanSpace ℝ (Fin m)) (EuclideanSpace.single j 1) (-(m : ℂ)) := by
  intro H
  have hB : ∀ j : Fin 2, chainDistB (m := 2) (-1) 0 j = 0 := fun j => by
    have h1 := H 2 (by norm_num) j
    have h2 := chainDistB_neg_one_zero (m := 2) (by norm_num) j
    rw [sphereAreaHS_two] at h2
    have hne : ((-(2 / (2 * π ^ (((2 : ℕ) : ℝ) / 2) / Real.Gamma (((2 : ℕ) : ℝ) / 2))) : ℝ) : ℂ) -
        ((-(2 / (4 * π)) : ℝ) : ℂ) ≠ 0 := by
      rw [← Complex.ofReal_sub, Complex.ofReal_ne_zero]
      norm_num [Real.Gamma_one]
      have := pi_pos
      field_simp
      norm_num
    have key : ∀ (A B : ℂ) (U : 𝓢'(EuclideanSpace ℝ (Fin 2), ℂ)), A - B ≠ 0 → A • U = B • U →
        U = 0 := fun A B U hAB h => by
      ext φ
      have h3 : A * U φ = B * U φ := congrArg (fun T => T φ) h
      have h4 : (A - B) * U φ = 0 := by rw [sub_mul, h3, sub_self]
      simpa [hAB] using h4
    rw [h1, key _ _ _ hne (h1.symm.trans h2)]
    ext φ
    simp
  have h0 : chainDist 2 (-1) 0 ChainCoeff.b = powKernel 2 0 0 0 := by
    rw [chainDist_b]
    funext ℓ; ext φ
    simp [vectorCl, powKernel, hB]
  rw [chainDist_neg_one_b_eq_powKernel (by norm_num)] at h0
  exact one_ne_zero (eq_of_powKernel_eq (by norm_num) (by simp) h0).2

/-- **The printed `C = ½P + ½Q` fails**: `C = ½P + ½ē₀Q` and the coefficients of `h` differ. -/
theorem not_chainKernel_neg_one_c_printed (hm : 0 < m) :
    ¬ ∀ q : 𝔼 × ℝ, 0 < q.2 → chainKernel m (-1) ChainCoeff.c q =
      (2⁻¹ : ℂ) • chainKernel m (-1) ChainCoeff.a q + (2⁻¹ : ℂ) • chainKernel m (-1) ChainCoeff.b q
          :=
  fun H => chainKernel_ne_of_hil_ne hm (k := -1) (by omega) (X := ChainCoeff.c)
    (Y := (2⁻¹ : ℂ) • ChainCoeff.a + (2⁻¹ : ℂ) • ChainCoeff.b)
    (by simp [ChainCoeff.c, ChainCoeff.a, ChainCoeff.b, ChainCoeff.add_def, ChainCoeff.smul_def])
    fun q hq => by rw [H q hq, chainKernel_add (by omega) _ _ hq, chainKernel_smul,
        chainKernel_smul]

/-- **The printed `½a_{−2} = (−Δ)^{1/2}δ` fails**: `a_{−2} = −(−Δ)^{1/2}δ = −K_{−1/2}`
(`chainDist_two_mul_a`). -/
theorem chainDist_neg_two_a_ne_laplaceHalf (hm : 0 < m) :
    chainDist m (-2) 0 ChainCoeff.a ≠ powKernel m 1 1 0 := fun h => by
  have e := (chainDist_two_mul_a hm (-1) (by omega)).2
  rw [show (2 * (-1 : ℤ) : ℤ) = -2 by norm_num, h, powKernel_neg] at e
  have h₁ : -(m : ℝ) < (1 : ℂ).re := by simp; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  rw [show -(2 * (((-1 : ℤ)) : ℂ) + 1) = 1 by push_cast; ring] at e
  have := (eq_of_powKernel_eq hm h₁ e).1
  norm_num at this

/-- **The printed
`B₁ = ½(1/σ_{m+1})x₀(x̲/|x̲|^m)F_m(|x̲|/x₀) − ½(1/σ_{m+1})(1/(m − 1))x̲/|x̲|^{m−1}`
fails** for `B₁ = ¼B₁` of the chain: the last term is `x̲/|x|^{m−1}`, `|x|² = x₀² + |x̲|²`
(`formula_B_one_printed_ne`). -/
theorem not_quarter_chainKernelB_one_printed (hm : 3 ≤ m) (j : Fin m) :
    ¬ ∀ q : 𝔼 × ℝ, q.1 ≠ 0 → 0 < q.2 → (4⁻¹ : ℂ) * chainKernelB 1 j q =
      ((1 / 2 * (1 / sphereAreaHS m) * (q.2 * q.1 j / ‖q.1‖ ^ m) * upPotF m (‖q.1‖ / q.2) -
        1 / 2 * (1 / sphereAreaHS m) * (1 / ((m : ℝ) - 1)) * (q.1 j / ‖q.1‖ ^ (m - 1)) : ℝ) : ℂ) :=
  fun H => formula_B_one_printed_ne hm j fun q hx ht => by
    have h := H q hx ht
    rw [← two_div_sphereAreaHS]
    push_cast at h ⊢
    linear_combination (4 : ℂ) * h

end CliffordAnalysis
