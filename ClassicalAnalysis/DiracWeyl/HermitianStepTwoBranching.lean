/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.DiracWeyl.HermitianJacobiEmbedding

/-!
# The Euclidean step-two branching of the spherical monogenics in Hermitean variables

[BDeSLS15, Theorem 2]: on the `A`-valued polynomials `ℂ[z, zᶜ] ⊗ A` in `n = k + 2` variables, the
monogenics `M_N(n)` of degree `N` (`hMonDeg`, `∂ = 2(∂_z† − ∂_z)`) split along
`ℝ^{2n} = ℝ^{2n−2} × ℝ²` as `⨁_{i+j≤N} S_{N−j−i,j,i} z_nᶜ^j M_i(n − 1) ⊕
S_{N−j−i,j,i} z_n^j 𝔣_n† M_i(n − 1)`, with the factors `S_{2ℓ,j,i}`, `S_{2ℓ+1,j,i}` of (4)–(5)
(`sEven`, `sOdd`) and `M_i(n − 1)` read inside the same space (`eucSub`): the polynomials of degree
`i`, independent of `z_n`, `z_nᶜ`, killed by `𝔣_n` (values in `S_{n−1}`) and by the Dirac operator
of the first `n − 1` Witt pairs.

* `eucA_mem`, `eucC_mem` — **membership**, the port of [DSS92, Lemma 4.4] to two blocks
  `x̲ = z̲ − z̲†`, `x_n = 𝔣_n z_n − 𝔣_n† z_nᶜ`: on `f` killed by both block Dirac operators, with
  block Euler eigenvalues `i`, `j`, the factors give monogenics; the Dirac operator passes the
  Jacobi polynomials `Q^{α,β}_ℓ` by Proposition 1 (i)–(iv), and the remaining coefficients vanish by
  Proposition 1 (v)–(vi);
* `dd_eucA`, `dd_eucC` — the top terms: the derivatives `∂_{z_n}^α ∂_{z_nᶜ}^β`, `α + β ≥ N − i`,
  of a summand built on `M ∈ M_i(n − 1)` are `0` but for one pair `(α, β)` with `α + β = N − i`,
  where they give a nonzero multiple of `M` or of `𝔣_n† M`;
* `hMonDeg_eq_eucSpan`, `eucSpan_independent` — **Theorem 2**, spanning and directness, from the
  top terms: a monogenic killed by all `∂_{z_n}^α ∂_{z_nᶜ}^β` with `α + β = q + 1` is corrected by
  summands with top terms at `α + β = q` (`mem_of_kill`), and a vanishing sum is read off from
  the lowest `i` upwards;
* `sFac_zero`, `sFac_one`, `sFac_two`, `eucA_eucC_zero`, `eucA_eucC_one`, `eucA_eucC_two` — the
  lists for `N = 0, 1, 2`;
* `eucSub_eq_fischer`, `hMonDeg_eq_seven` — **(7)**: each `M_i(n − 1)` split by the Fischer
  decomposition (2) for `n − 1` (`hMonDeg_eq_r` for the first `n − 1` Witt pairs, transported by
  the lift `hLift` and the projection `𝔣_n 𝔣_n†`), and with it (3).

Clifford-free. See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MvPolynomial TensorProduct Finset

namespace ClassicalAnalysis

section Operators

variable {A : Type*} [Ring A] [Algebra ℂ A] {k : ℕ} {𝔊 : CliffordGens A (k + 1 + 1 + (k + 1 + 1))}

local notation "W𝔊" => hPolyDW 𝔊
local notation "T𝔊" => DiracWeylSystem.restrictLast (hPolyDW 𝔊)
local notation "L" => Fin.last (k + 1)
local notation "zOp" => hzMulOp A (X (zLastVar (k + 1)))
local notation "zcOp" => hzMulOp A (X (zcLastVar (k + 1)))

/-! ## The two blocks -/

variable (𝔊) in
/-- The Dirac operator of the last Witt pair, `2(𝔣_n ∂_{z_nᶜ} − 𝔣_n† ∂_{z_n})`. -/
private def dTwo : Module.End ℂ (HPoly A (k + 1 + 1)) :=
  (2 : ℂ) • ((W𝔊).witt L * (W𝔊).dzc L - (W𝔊).wittDagger L * (W𝔊).dz L)

variable (𝔊) in
/-- The Euler operator of the first `n − 1` Witt pairs, `Ẽ_z + Ẽ_{z†}`. -/
private def eOne : Module.End ℂ (HPoly A (k + 1 + 1)) := (T𝔊).hEuler + (T𝔊).hEulerDagger

variable (𝔊) in
/-- The Euler operator of the last Witt pair, `z_n ∂_{z_n} + z_nᶜ ∂_{z_nᶜ}`. -/
private def eTwo : Module.End ℂ (HPoly A (k + 1 + 1)) :=
  zOp * (W𝔊).dz L + zcOp * (W𝔊).dzc L

private theorem mulApply {M : Type*} [AddCommGroup M] [Module ℂ M] (a b : Module.End ℂ M) (x : M) :
    (a * b) x = a (b x) := rfl

/-- `∂ = ∂̲ + ∂_n`. -/
private theorem dirac_split (x : HPoly A (k + 1 + 1)) :
    (W𝔊).dirac x = (T𝔊).dirac x + dTwo 𝔊 x := by
  rw [DiracWeylSystem.dirac_eq, DiracWeylSystem.dirac_eq, DiracWeylSystem.hDirac_eq_restrictLast,
    DiracWeylSystem.hDiracDagger_eq_restrictLast, dTwo]
  simp only [LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.add_apply, mulApply]
  module

/-! ### The elementary relations -/

private theorem mul_hz (F G : HZPoly (k + 1 + 1)) (y : HPoly A (k + 1 + 1)) :
    hzMulOp A F (hzMulOp A G y) = hzMulOp A G (hzMulOp A F y) := by
  rw [hzMulOp_apply_apply, hzMulOp_apply_apply, mul_comm]

private theorem dz_hz (F : HZPoly (k + 1 + 1)) (y : HPoly A (k + 1 + 1)) :
    (W𝔊).dz L (hzMulOp A F y) = hzMulOp A (pderiv (zLastVar (k + 1)) F) y + hzMulOp A F ((W𝔊).dz L y) := by
  rw [dz_hPolyDW]; exact hzPolyOp_zVarDer_hzMulOp _ F y

private theorem dzc_hz (F : HZPoly (k + 1 + 1)) (y : HPoly A (k + 1 + 1)) :
    (W𝔊).dzc L (hzMulOp A F y) =
      hzMulOp A (pderiv (zcLastVar (k + 1)) F) y + hzMulOp A F ((W𝔊).dzc L y) := by
  rw [dzc_hPolyDW]; exact hzPolyOp_zVarDer_hzMulOp _ F y

/-- `Ẽ_z (F y) = F Ẽ_z y + ∑ⱼ zⱼ (∂_{zⱼ} F) y`. -/
private theorem tHEuler_hz (F : HZPoly (k + 1 + 1)) (y : HPoly A (k + 1 + 1)) :
    (T𝔊).hEuler (hzMulOp A F y) = hzMulOp A F ((T𝔊).hEuler y) +
      ∑ j, hzMulOp A (X (zlVar (k + 1) j) * pderiv (zlVar (k + 1) j) F) y := by
  simp only [DiracWeylSystem.hEuler, LinearMap.sum_apply, map_sum, mulApply, restrictLast_dz_hPolyDW,
    hzPolyOp_zVarDer_hzMulOp, map_add, ← Finset.sum_add_distrib, restrictLast_zCoord_hPolyDW,
    hzMulOp_apply_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm F]; exact add_comm _ _

private theorem tHEulerD_hz (F : HZPoly (k + 1 + 1)) (y : HPoly A (k + 1 + 1)) :
    (T𝔊).hEulerDagger (hzMulOp A F y) = hzMulOp A F ((T𝔊).hEulerDagger y) +
      ∑ j, hzMulOp A (X (zlcVar (k + 1) j) * pderiv (zlcVar (k + 1) j) F) y := by
  simp only [DiracWeylSystem.hEulerDagger, LinearMap.sum_apply, map_sum, mulApply,
    restrictLast_dzc_hPolyDW, hzPolyOp_zVarDer_hzMulOp, map_add, ← Finset.sum_add_distrib,
    restrictLast_zcCoord_hPolyDW, hzMulOp_apply_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm F]; exact add_comm _ _

/-- **The first block past a radial factor**: if `∂_{zⱼ} F = c zⱼᶜ G` and `∂_{zⱼᶜ} F = c zⱼ G`
(`j < n`), then `∂̲ (F y) = F ∂̲ y + 2c x̲ (G y)` and `Ẽ (F y) = F Ẽ y + 2c |z̲|² G y`. -/
private theorem tDirac_hz {F G : HZPoly (k + 1 + 1)} {c : ℂ}
    (h1 : ∀ j, pderiv (zlVar (k + 1) j) F = c • (X (zlcVar (k + 1) j) * G))
    (h2 : ∀ j, pderiv (zlcVar (k + 1) j) F = c • (X (zlVar (k + 1) j) * G)) (y : HPoly A (k + 1 + 1)) :
    (T𝔊).dirac (hzMulOp A F y) = hzMulOp A F ((T𝔊).dirac y) + (2 * c) • (T𝔊).pos (hzMulOp A G y) := by
  have e1 : (T𝔊).hDirac (hzMulOp A F y) = hzMulOp A F ((T𝔊).hDirac y) +
      c • (T𝔊).hzDagger (hzMulOp A G y) := by
    rw [restrictLast_hDirac_hzMulOp, DiracWeylSystem.hzDagger]
    simp only [h1, hzMulOp_smul, LinearMap.smul_apply, map_smul, LinearMap.sum_apply,
      Finset.smul_sum, mulApply, restrictLast_zcCoord_hPolyDW, hzMulOp_apply_apply]
  have e2 : (T𝔊).hDiracDagger (hzMulOp A F y) = hzMulOp A F ((T𝔊).hDiracDagger y) +
      c • (T𝔊).hz (hzMulOp A G y) := by
    rw [restrictLast_hDiracDagger_hzMulOp, DiracWeylSystem.hz]
    simp only [h2, hzMulOp_smul, LinearMap.smul_apply, map_smul, LinearMap.sum_apply,
      Finset.smul_sum, mulApply, restrictLast_zCoord_hPolyDW, hzMulOp_apply_apply]
  rw [DiracWeylSystem.dirac_eq, DiracWeylSystem.pos_eq]
  simp only [LinearMap.smul_apply, LinearMap.sub_apply, e1, e2, map_sub, map_smul]
  module

private theorem eOne_hz {F G : HZPoly (k + 1 + 1)} {c : ℂ}
    (h1 : ∀ j, pderiv (zlVar (k + 1) j) F = c • (X (zlcVar (k + 1) j) * G))
    (h2 : ∀ j, pderiv (zlcVar (k + 1) j) F = c • (X (zlVar (k + 1) j) * G)) (y : HPoly A (k + 1 + 1)) :
    eOne 𝔊 (hzMulOp A F y) = hzMulOp A F (eOne 𝔊 y) + (2 * c) • hzMulOp A (zlNormSq (k + 1) * G) y := by
  have hs : ∀ Fs : Fin (k + 1) → HZPoly (k + 1 + 1),
      ∑ j, hzMulOp A (Fs j) y = hzMulOp A (∑ j, Fs j) y := fun _ => by
    rw [hzMulOp_sum, LinearMap.sum_apply]
  rw [eOne, LinearMap.add_apply, LinearMap.add_apply, tHEuler_hz, tHEulerD_hz]
  simp only [h1, h2, mul_smul_comm, hzMulOp_smul, LinearMap.smul_apply, ← Finset.smul_sum, hs, map_add]
  have : ∑ j, X (zlVar (k + 1) j) * (X (zlcVar (k + 1) j) * G) = zlNormSq (k + 1) * G := by
    rw [zlNormSq, Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
  have h' : ∑ j, X (zlcVar (k + 1) j) * (X (zlVar (k + 1) j) * G) = zlNormSq (k + 1) * G := by
    rw [zlNormSq, Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [this, h']
  module

/-- **The second block past a radial factor**: if `∂_{z_n} F = c z_nᶜ G` and `∂_{z_nᶜ} F = c z_n G`,
then `∂_n (F y) = F ∂_n y + 2c x_n (G y)` and `E_n (F y) = F E_n y + 2c |z_n|² G y`. -/
private theorem dTwo_hz {F G : HZPoly (k + 1 + 1)} {c : ℂ}
    (h1 : pderiv (zLastVar (k + 1)) F = c • (X (zcLastVar (k + 1)) * G))
    (h2 : pderiv (zcLastVar (k + 1)) F = c • (X (zLastVar (k + 1)) * G)) (y : HPoly A (k + 1 + 1)) :
    dTwo 𝔊 (hzMulOp A F y) = hzMulOp A F (dTwo 𝔊 y) + (2 * c) • fzOp 𝔊 (hzMulOp A G y) := by
  simp only [dTwo, fzOp, LinearMap.smul_apply, LinearMap.sub_apply, mulApply, dz_hz, dzc_hz, h1, h2,
    hzMulOp_smul, LinearMap.smul_apply, map_add, map_sub, map_smul, witt_hzMulOp_apply,
    wittDagger_hzMulOp_apply, ← hzMulOp_apply_apply]
  module

/-- **`∂̲ x̲ + x̲ ∂̲ = −2Ẽ − (2n − 2)`**. -/
private theorem tDirac_pos (y : HPoly A (k + 1 + 1)) :
    (T𝔊).dirac ((T𝔊).pos y) =
      -(T𝔊).pos ((T𝔊).dirac y) - (2 : ℂ) • eOne 𝔊 y - ((k + 1 + (k + 1) : ℕ) : ℂ) • y := by
  have h1 := LinearMap.congr_fun (T𝔊).dirac_mul_pos y
  have h2 := LinearMap.congr_fun (T𝔊).pos_mul_dirac y
  rw [DiracWeylSystem.euler_eq_hEuler_add] at h1 h2
  simp only [mulApply, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.neg_apply,
    natCast_apply_eq_smul] at h1 h2
  rw [h1, eOne, LinearMap.add_apply, ← Nat.cast_smul_eq_nsmul ℂ]
  have : (T𝔊).pos ((T𝔊).dirac y) = -(T𝔊).hEuler y - (T𝔊).hEulerDagger y - (T𝔊).gamma y := by
    rw [h2]; abel
  rw [this]
  module

private theorem f_hz (F : HZPoly (k + 1 + 1)) (y : HPoly A (k + 1 + 1)) :
    (W𝔊).witt L (hzMulOp A F y) = hzMulOp A F ((W𝔊).witt L y) := witt_hzMulOp_apply _ F y

private theorem fd_hz (F : HZPoly (k + 1 + 1)) (y : HPoly A (k + 1 + 1)) :
    (W𝔊).wittDagger L (hzMulOp A F y) = hzMulOp A F ((W𝔊).wittDagger L y) :=
  wittDagger_hzMulOp_apply _ F y

private theorem fz_apply (y : HPoly A (k + 1 + 1)) :
    fzOp 𝔊 y = (W𝔊).witt L (zOp y) - (W𝔊).wittDagger L (zcOp y) := rfl

private theorem pos_apply (y : HPoly A (k + 1 + 1)) :
    (T𝔊).pos y = (T𝔊).hz y - (T𝔊).hzDagger y := by
  rw [DiracWeylSystem.pos_eq, LinearMap.sub_apply]

/-- `x̲ (F y) = F x̲ y`. -/
private theorem pos_hz (F : HZPoly (k + 1 + 1)) (y : HPoly A (k + 1 + 1)) :
    (T𝔊).pos (hzMulOp A F y) = hzMulOp A F ((T𝔊).pos y) := by
  rw [pos_apply, pos_apply, restrictLast_hz_hzMulOp, restrictLast_hzDagger_hzMulOp, map_sub]

/-- `x_n (F y) = F x_n y`. -/
private theorem fz_hz (F : HZPoly (k + 1 + 1)) (y : HPoly A (k + 1 + 1)) :
    fzOp 𝔊 (hzMulOp A F y) = hzMulOp A F (fzOp 𝔊 y) := by
  rw [fz_apply, fz_apply, mul_hz, mul_hz _ F, f_hz, fd_hz, map_sub]

private theorem hz_f (y : HPoly A (k + 1 + 1)) :
    (T𝔊).hz ((W𝔊).witt L y) = -(W𝔊).witt L ((T𝔊).hz y) := by
  rw [DiracWeylSystem.witt_last_restrictLast_hz_apply, neg_neg]

private theorem hzd_f (y : HPoly A (k + 1 + 1)) :
    (T𝔊).hzDagger ((W𝔊).witt L y) = -(W𝔊).witt L ((T𝔊).hzDagger y) := by
  rw [DiracWeylSystem.witt_last_restrictLast_hzDagger_apply, neg_neg]

/-- `x̲ x_n = −x_n x̲`. -/
private theorem pos_fz (y : HPoly A (k + 1 + 1)) :
    (T𝔊).pos (fzOp 𝔊 y) = -fzOp 𝔊 ((T𝔊).pos y) := by
  rw [pos_apply, pos_apply, fz_apply, fz_apply]
  simp only [map_sub, restrictLast_hz_hzMulOp, restrictLast_hzDagger_hzMulOp, hz_f, restrictLast_hz_wittDagger_last_apply, hzd_f, restrictLast_hzDagger_wittDagger_last_apply]
  abel

/-- `x̲² = −|z̲|²`. -/
private theorem pos_pos (y : HPoly A (k + 1 + 1)) :
    (T𝔊).pos ((T𝔊).pos y) = -hzMulOp A (zlNormSq (k + 1)) y := by
  have h1 : (T𝔊).hz ((T𝔊).hz y) = 0 := by
    simpa [mul_apply_eq_comp] using LinearMap.congr_fun (T𝔊).hz_mul_hz y
  have h2 : (T𝔊).hzDagger ((T𝔊).hzDagger y) = 0 := by
    simpa [mul_apply_eq_comp] using LinearMap.congr_fun (T𝔊).hzDagger_mul_hzDagger y
  have h3 := LinearMap.congr_fun (T𝔊).hz_mul_hzDagger_add y
  have hN : (T𝔊).hNormSq = hzMulOp A (zlNormSq (k + 1)) := by
    simp only [DiracWeylSystem.hNormSq, restrictLast_zCoord_hPolyDW,
      restrictLast_zcCoord_hPolyDW, ← hzMulOp_mul, zlNormSq, hzMulOp_sum]
  rw [hN, LinearMap.add_apply, mulApply, mulApply] at h3
  rw [pos_apply, pos_apply, map_sub, map_sub, h1, h2, ← h3]
  abel

/-- `x_n² = −|z_n|²`. -/
private theorem fz_fz (y : HPoly A (k + 1 + 1)) :
    fzOp 𝔊 (fzOp 𝔊 y) = -hzMulOp A (X (zLastVar (k + 1)) * X (zcLastVar (k + 1))) y := by
  rw [fz_apply, fz_apply, ← hzMulOp_apply_apply]
  simp only [map_sub, f_hz, fd_hz, witt_last_witt_last_apply, wittDagger_last_wittDagger_last_apply, (W𝔊).witt_last_wittDagger_last_apply', map_zero, zero_sub, sub_zero]
  rw [mul_hz (X (zcLastVar (k + 1))) (X (zLastVar (k + 1)))]
  abel

/-- `∂̲ x_n = −x_n ∂̲`. -/
private theorem tDirac_fz (y : HPoly A (k + 1 + 1)) :
    (T𝔊).dirac (fzOp 𝔊 y) = -fzOp 𝔊 ((T𝔊).dirac y) := by
  have hz1 : ∀ w : HPoly A (k + 1 + 1), (T𝔊).dirac (zOp w) = zOp ((T𝔊).dirac w) := fun w => by
    simpa using tDirac_hz (𝔊 := 𝔊) (F := X (zLastVar (k + 1))) (G := 0) (c := 0)
      (fun j => by rw [pderiv_zlVar_zLast]; simp) (fun j => by rw [pderiv_zlcVar_zLast]; simp) w
  have hz2 : ∀ w : HPoly A (k + 1 + 1), (T𝔊).dirac (zcOp w) = zcOp ((T𝔊).dirac w) := fun w => by
    simpa using tDirac_hz (𝔊 := 𝔊) (F := X (zcLastVar (k + 1))) (G := 0) (c := 0)
      (fun j => by rw [pderiv_zlVar_zcLast]; simp) (fun j => by rw [pderiv_zlcVar_zcLast]; simp) w
  have hf : ∀ w : HPoly A (k + 1 + 1), (T𝔊).dirac ((W𝔊).witt L w) = -(W𝔊).witt L ((T𝔊).dirac w) := by
    intro w
    rw [DiracWeylSystem.dirac_eq, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.sub_apply, DiracWeylSystem.restrictLast_hDirac_witt_last_apply,
      DiracWeylSystem.restrictLast_hDiracDagger_witt_last_apply, map_smul, map_sub]
    module
  have hfd : ∀ w : HPoly A (k + 1 + 1),
      (T𝔊).dirac ((W𝔊).wittDagger L w) = -(W𝔊).wittDagger L ((T𝔊).dirac w) := by
    intro w
    rw [DiracWeylSystem.dirac_eq, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.sub_apply, DiracWeylSystem.restrictLast_hDirac_wittDagger_last_apply,
      DiracWeylSystem.restrictLast_hDiracDagger_wittDagger_last_apply, map_smul, map_sub]
    module
  rw [fz_apply, fz_apply, map_sub, hf, hfd, hz1, hz2]
  abel

/-- `∂_n x̲ = −x̲ ∂_n`. -/
private theorem dTwo_pos (y : HPoly A (k + 1 + 1)) :
    dTwo 𝔊 ((T𝔊).pos y) = -(T𝔊).pos (dTwo 𝔊 y) := by
  simp only [dTwo, pos_apply, LinearMap.smul_apply, LinearMap.sub_apply, mulApply, map_sub,
    map_smul, DiracWeylSystem.dz_last_restrictLast_hz_apply,
    DiracWeylSystem.dz_last_restrictLast_hzDagger_apply,
    DiracWeylSystem.dzc_last_restrictLast_hz_apply,
    DiracWeylSystem.dzc_last_restrictLast_hzDagger_apply,
    DiracWeylSystem.witt_last_restrictLast_hz_apply,
    DiracWeylSystem.wittDagger_last_restrictLast_hz_apply,
    DiracWeylSystem.witt_last_restrictLast_hzDagger_apply,
    DiracWeylSystem.wittDagger_last_restrictLast_hzDagger_apply]
  module

/-- **`∂_n x_n + x_n ∂_n = −2E_n − 2`**. -/
private theorem dTwo_fz (y : HPoly A (k + 1 + 1)) :
    dTwo 𝔊 (fzOp 𝔊 y) = -fzOp 𝔊 (dTwo 𝔊 y) - (2 : ℂ) • eTwo 𝔊 y - (2 : ℂ) • y := by
  have hdz : ∀ w : HPoly A (k + 1 + 1), (W𝔊).dz L (zOp w) = w + zOp ((W𝔊).dz L w) := fun w => by
    rw [dz_hz, pderiv_X_self, hzMulOp_one, one_apply_eq_self]
  have hdzc : ∀ w : HPoly A (k + 1 + 1), (W𝔊).dzc L (zcOp w) = w + zcOp ((W𝔊).dzc L w) := fun w => by
    rw [dzc_hz, pderiv_X_self, hzMulOp_one, one_apply_eq_self]
  have hdz' : ∀ w : HPoly A (k + 1 + 1), (W𝔊).dz L (zcOp w) = zcOp ((W𝔊).dz L w) := fun w => by
    rw [dz_hz, pderiv_zLast_zcLast, hzMulOp_zero, LinearMap.zero_apply, zero_add]
  have hdzc' : ∀ w : HPoly A (k + 1 + 1), (W𝔊).dzc L (zOp w) = zOp ((W𝔊).dzc L w) := fun w => by
    rw [dzc_hz, pderiv_zcLast_zLast, hzMulOp_zero, LinearMap.zero_apply, zero_add]
  rw [fz_apply, fz_apply]
  simp only [dTwo, eTwo, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.add_apply,
    mulApply, map_sub, map_smul, map_add, DiracWeylSystem.dz_last_witt_last_apply,
    DiracWeylSystem.dzc_last_witt_last_apply, DiracWeylSystem.dz_last_wittDagger_last_apply,
    DiracWeylSystem.dzc_last_wittDagger_last_apply, hdz, hdzc, hdz', hdzc', f_hz, fd_hz, witt_last_witt_last_apply, wittDagger_last_wittDagger_last_apply,
    map_zero, (W𝔊).witt_last_wittDagger_last_apply']
  module

/-- `E_n x̲ = x̲ E_n`. -/
private theorem eTwo_pos (y : HPoly A (k + 1 + 1)) : eTwo 𝔊 ((T𝔊).pos y) = (T𝔊).pos (eTwo 𝔊 y) := by
  simp only [eTwo, LinearMap.add_apply, mulApply, pos_apply, map_sub, map_add,
    DiracWeylSystem.dz_last_restrictLast_hz_apply, DiracWeylSystem.dz_last_restrictLast_hzDagger_apply,
    DiracWeylSystem.dzc_last_restrictLast_hz_apply,
    DiracWeylSystem.dzc_last_restrictLast_hzDagger_apply, restrictLast_hz_hzMulOp, restrictLast_hzDagger_hzMulOp]
  abel

/-! ### The Jacobi factors past the operators -/

private theorem hzMulOp_neg' (F : HZPoly (k + 1 + 1)) (y : HPoly A (k + 1 + 1)) :
    hzMulOp A (-F) y = -hzMulOp A F y := by
  rw [neg_eq_zero_sub, hzMulOp_sub, hzMulOp_zero, LinearMap.sub_apply, LinearMap.zero_apply, zero_sub]

private theorem hjqPred_succ (l : ℕ) (α β : ℝ) : hjqPred (k + 1) (l + 1) α β = hjq (k + 1) l α β := rfl

private theorem hjq_zero' (α β : ℝ) : hjq (k + 1) 0 α β = 1 := jacQ_zero α β _ _

private theorem hzMulOp_rsmul (r : ℝ) (F : HZPoly (k + 1 + 1)) (y : HPoly A (k + 1 + 1)) :
    hzMulOp A (r • F) y = (r : ℂ) • hzMulOp A F y := by
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ), hzMulOp_smul, LinearMap.smul_apply]; rfl

/-- `∂̲ (Q^{α,β}_l y) = Q^{α,β}_l ∂̲ y − 2(l + β) x̲ Q^{α+1,β}_{l−1} y`. -/
private theorem tDirac_hjq (l : ℕ) (α β : ℝ) (y : HPoly A (k + 1 + 1)) :
    (T𝔊).dirac (hzMulOp A (hjq (k + 1) l α β) y) = hzMulOp A (hjq (k + 1) l α β) ((T𝔊).dirac y) -
      ((2 : ℂ) * (((l : ℝ) + β : ℝ) : ℂ)) • (T𝔊).pos (hzMulOp A (hjqPred (k + 1) l (α + 1) β) y) := by
  cases l with
  | zero => simp [hjqPred, hjq_zero', hzMulOp_one, hzMulOp_zero]
  | succ q =>
    rw [tDirac_hz (pderiv_zlVar_hjq (k + 1) q α β) (pderiv_zlcVar_hjq (k + 1) q α β), hjqPred]
    push_cast
    module

private theorem dTwo_hjq (l : ℕ) (α β : ℝ) (y : HPoly A (k + 1 + 1)) :
    dTwo 𝔊 (hzMulOp A (hjq (k + 1) l α β) y) = hzMulOp A (hjq (k + 1) l α β) (dTwo 𝔊 y) +
      ((2 : ℂ) * (((l : ℝ) + α : ℝ) : ℂ)) • fzOp 𝔊 (hzMulOp A (hjqPred (k + 1) l α (β + 1)) y) := by
  cases l with
  | zero => simp [hjqPred, hjq_zero', hzMulOp_one, hzMulOp_zero]
  | succ q =>
    rw [dTwo_hz (pderiv_zLast_hjq (k + 1) q α β) (pderiv_zcLast_hjq (k + 1) q α β), hjqPred]
    push_cast
    module

/-- **Proposition 1 (v)** with `Q_{−1} = 0`: `β Q^{α,β}_l + (l + α) |z_n|² Q^{α,β+1}_{l−1} =
(l + β) Q^{α,β−1}_l`, applied to `y`. -/
private theorem hjq_rec_beta (l : ℕ) (α β : ℝ) (y : HPoly A (k + 1 + 1)) :
    (β : ℂ) • hzMulOp A (hjq (k + 1) l α β) y + (((l : ℝ) + α : ℝ) : ℂ) •
      hzMulOp A (X (zLastVar (k + 1)) * X (zcLastVar (k + 1)))
        (hzMulOp A (hjqPred (k + 1) l α (β + 1)) y) =
      (((l : ℝ) + β : ℝ) : ℂ) • hzMulOp A (hjq (k + 1) l α (β - 1)) y := by
  cases l with
  | zero => simp [hjqPred, hjq_zero', hzMulOp_one, hzMulOp_zero]
  | succ q =>
    have h := congrArg (fun F => hzMulOp A F y) (jacQ_rec_beta q α β (-zlNormSq (k + 1))
      (X (zLastVar (k + 1)) * X (zcLastVar (k + 1))))
    simp only [hzMulOp_add, LinearMap.add_apply, hzMulOp_rsmul] at h
    rw [hjqPred, hzMulOp_apply_apply]
    push_cast at h ⊢
    exact h

/-- **Proposition 1 (vi)** with `Q_{−1} = 0`: `α Q^{α,β}_l − (l + β) |z̲|² Q^{α+1,β}_{l−1} =
(l + α) Q^{α−1,β}_l`, applied to `y`. -/
private theorem hjq_rec_alpha (l : ℕ) (α β : ℝ) (y : HPoly A (k + 1 + 1)) :
    (α : ℂ) • hzMulOp A (hjq (k + 1) l α β) y - (((l : ℝ) + β : ℝ) : ℂ) •
      hzMulOp A (zlNormSq (k + 1)) (hzMulOp A (hjqPred (k + 1) l (α + 1) β) y) =
      (((l : ℝ) + α : ℝ) : ℂ) • hzMulOp A (hjq (k + 1) l (α - 1) β) y := by
  cases l with
  | zero => simp [hjqPred, hjq_zero', hzMulOp_one, hzMulOp_zero]
  | succ q =>
    have h := congrArg (fun F => hzMulOp A F y) (jacQ_rec_alpha q α β (-zlNormSq (k + 1))
      (X (zLastVar (k + 1)) * X (zcLastVar (k + 1))))
    simp only [hzMulOp_add, LinearMap.add_apply, hzMulOp_rsmul, neg_mul, hzMulOp_neg'] at h
    rw [hjqPred, hzMulOp_apply_apply]
    push_cast at h ⊢
    simp only [hjq]
    linear_combination (norm := module) h

/-! ### Membership: [DSS92, Lemma 4.4] for the two blocks -/

/-- **The even factor**: for `g` killed by `∂̲` and `∂_n`, with `Ẽ g = (α − k) g` and `E_n g = β g`,
`(Q^{α,β}_l − x_n x̲ Q^{α+1,β+1}_{l−1}) g` is monogenic. -/
private theorem dirac_even (l : ℕ) (α β : ℝ) {g : HPoly A (k + 1 + 1)} (h1 : (T𝔊).dirac g = 0)
    (h2 : dTwo 𝔊 g = 0) (h3 : eOne 𝔊 g = ((α : ℂ) - k) • g) (h4 : eTwo 𝔊 g = (β : ℂ) • g) :
    (W𝔊).dirac (hzMulOp A (hjq (k + 1) l α β) g -
      fzOp 𝔊 ((T𝔊).pos (hzMulOp A (hjqPred (k + 1) l (α + 1) (β + 1)) g))) = 0 := by
  cases l with
  | zero => simp [hjq_zero', hjqPred, hzMulOp_one, hzMulOp_zero, dirac_split, h1, h2]
  | succ q =>
    simp only [hjqPred]
    rw [dirac_split, map_sub, map_sub]
    simp only [tDirac_hjq, dTwo_hjq, tDirac_fz, tDirac_pos, dTwo_fz, dTwo_pos, eTwo_pos, h1, h2, h3, h4,
      hjqPred_succ, map_zero, map_smul, map_sub, map_neg, pos_pos, pos_fz, fz_fz, pos_hz, fz_hz,
      zero_sub, neg_neg, smul_neg]
    have e1 := congrArg (T𝔊).pos (hjq_rec_beta q (α + 1) (β + 1) g)
    have e2 := congrArg (fzOp 𝔊) (hjq_rec_alpha q (α + 1) (β + 1) g)
    simp only [add_sub_cancel_right, map_add, map_sub, map_smul, pos_hz, fz_hz] at e1 e2
    rw [mul_hz (X _ * X _)] at e1
    rw [mul_hz (zlNormSq _)] at e2
    push_cast at e1 e2 ⊢
    linear_combination (norm := module) (2 : ℂ) • e1 - (2 : ℂ) • e2

/-- **The odd factor**: for `g` as in `dirac_even`, `((l + β + 1) x̲ Q^{α+1,β}_l −
(l + α + 1) x_n Q^{α,β+1}_l) g` is monogenic. -/
private theorem dirac_odd (l : ℕ) (α β : ℝ) {g : HPoly A (k + 1 + 1)} (h1 : (T𝔊).dirac g = 0)
    (h2 : dTwo 𝔊 g = 0) (h3 : eOne 𝔊 g = ((α : ℂ) - k) • g) (h4 : eTwo 𝔊 g = (β : ℂ) • g) :
    (W𝔊).dirac (((l : ℂ) + β + 1) • (T𝔊).pos (hzMulOp A (hjq (k + 1) l (α + 1) β) g) -
      ((l : ℂ) + α + 1) • fzOp 𝔊 (hzMulOp A (hjq (k + 1) l α (β + 1)) g)) = 0 := by
  rw [dirac_split, map_sub, map_sub, map_smul, map_smul, map_smul, map_smul]
  simp only [tDirac_hjq, dTwo_hjq, tDirac_fz, tDirac_pos, dTwo_fz, dTwo_pos, h1, h2, h3, h4,
    map_zero, map_smul, map_sub, map_neg, pos_pos, pos_fz, fz_fz, pos_hz, fz_hz, smul_neg]
  have ea := hjq_rec_alpha l (α + 1) β g
  have eb := hjq_rec_beta l α (β + 1) g
  simp only [add_sub_cancel_right] at ea eb
  rw [mul_hz (zlNormSq _)] at ea
  rw [mul_hz (X _ * X _)] at eb
  push_cast at ea eb ⊢
  linear_combination (norm := module) (-2 * ((l : ℂ) + β + 1)) • ea + (2 * ((l : ℂ) + α + 1)) • eb

/-! ### Degrees -/

private theorem hom_le_deg {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    hPolyHom A (k + 1 + 1) a b ≤ hPolyDeg A (k + 1 + 1) (a + b) := by
  have e : hPolyHom A (k + 1 + 1) a b = hPolyHom A (k + 1 + 1) a (a + b - a) := by
    rw [add_sub_cancel_left]
  rw [e]
  exact le_iSup₂_of_le (f := fun c _ => hPolyHom A (k + 1 + 1) c (a + b - c)) a
    (Finset.mem_Icc.2 ⟨ha, by omega⟩) le_rfl

/-- An operator raising each bidegree `(a, b)` to total degree `a + b + e` raises degrees by `e`. -/
private theorem deg_map {T : Module.End ℂ (HPoly A (k + 1 + 1))} (e : ℕ)
    (hT : ∀ a b : ℤ, 0 ≤ a → 0 ≤ b → ∀ x ∈ hPolyHom A (k + 1 + 1) a b,
      T x ∈ hPolyDeg A (k + 1 + 1) (a + b + e)) {d : ℤ} {x : HPoly A (k + 1 + 1)}
    (hx : x ∈ hPolyDeg A (k + 1 + 1) d) : T x ∈ hPolyDeg A (k + 1 + 1) (d + e) := by
  refine (iSup₂_le fun a ha => ?_ : hPolyDeg A (k + 1 + 1) d ≤
    (hPolyDeg A (k + 1 + 1) (d + e)).comap T) hx
  intro y hy
  have := hT a (d - a) (Finset.mem_Icc.1 ha).1 (by have := (Finset.mem_Icc.1 ha).2; omega) y hy
  rwa [add_sub_cancel] at this

private theorem hz_deg {F : HZPoly (k + 1 + 1)} {u v : ℕ} (hF : F ∈ hzBihom (k + 1 + 1) u v) {d : ℤ}
    {x : HPoly A (k + 1 + 1)} (hx : x ∈ hPolyDeg A (k + 1 + 1) d) :
    hzMulOp A F x ∈ hPolyDeg A (k + 1 + 1) (d + (u + v : ℕ)) :=
  deg_map (u + v) (fun a b ha hb y hy => by
    have := hom_le_deg (A := A) (k := k) (by omega : (0 : ℤ) ≤ u + a) (by omega : (0 : ℤ) ≤ v + b)
      (hzMulOp_mem_hPolyHom hF hy)
    rwa [show (u : ℤ) + a + (v + b) = a + b + ((u + v : ℕ) : ℤ) by push_cast; ring] at this) hx

private theorem fd_deg {d : ℤ} {x : HPoly A (k + 1 + 1)} (hx : x ∈ hPolyDeg A (k + 1 + 1) d) :
    (W𝔊).wittDagger L x ∈ hPolyDeg A (k + 1 + 1) d := by
  simpa using deg_map (T := (W𝔊).wittDagger L) 0 (fun a b ha hb y hy => by
    simpa using hom_le_deg ha hb (by rw [hPolyDW_wittDagger]; exact coefOp_mem_hPolyHom _ hy)) hx

private theorem pos_deg {d : ℤ} {x : HPoly A (k + 1 + 1)} (hx : x ∈ hPolyDeg A (k + 1 + 1) d) :
    (T𝔊).pos x ∈ hPolyDeg A (k + 1 + 1) (d + (1 : ℕ)) := by
  refine deg_map 1 (fun a b ha hb y hy => ?_) hx
  rw [pos_apply, DiracWeylSystem.hz, DiracWeylSystem.hzDagger, LinearMap.sum_apply,
    LinearMap.sum_apply]
  refine sub_mem (Submodule.sum_mem _ fun j _ => ?_) (Submodule.sum_mem _ fun j _ => ?_)
  · rw [mulApply, restrictLast_zCoord_hPolyDW, DiracWeylSystem.restrictLast_witt, hPolyDW_witt]
    have h := hzMulOp_mem_hPolyHom (A := A) (X_castAdd_mem_hzBihom j.castSucc) hy
    simp only [Nat.cast_one, Nat.cast_zero, zero_add] at h
    have := hom_le_deg (A := A) (k := k) (by omega : (0 : ℤ) ≤ 1 + a) hb
      (coefOp_mem_hPolyHom (𝔊.witt j.castSucc) h)
    rwa [show (1 : ℤ) + a + b = a + b + ((1 : ℕ) : ℤ) by push_cast; ring] at this
  · rw [mulApply, restrictLast_zcCoord_hPolyDW, DiracWeylSystem.restrictLast_wittDagger,
      hPolyDW_wittDagger]
    have h := hzMulOp_mem_hPolyHom (A := A) (X_natAdd_mem_hzBihom j.castSucc) hy
    simp only [Nat.cast_one, Nat.cast_zero, zero_add] at h
    have := hom_le_deg (A := A) (k := k) ha (by omega : (0 : ℤ) ≤ 1 + b)
      (coefOp_mem_hPolyHom (𝔊.wittDagger j.castSucc) h)
    rwa [show a + (1 + b) = a + b + ((1 : ℕ) : ℤ) by push_cast; ring] at this

private theorem fz_deg {d : ℤ} {x : HPoly A (k + 1 + 1)} (hx : x ∈ hPolyDeg A (k + 1 + 1) d) :
    fzOp 𝔊 x ∈ hPolyDeg A (k + 1 + 1) (d + (1 : ℕ)) := by
  rw [fz_apply]
  refine sub_mem ?_ (fd_deg (hz_deg (u := 0) (v := 1) (X_natAdd_mem_hzBihom _) hx))
  refine deg_map (T := (W𝔊).witt L * zOp) 1 (fun a b ha hb y hy => ?_) hx
  rw [mulApply, hPolyDW_witt]
  have h := hzMulOp_mem_hPolyHom (A := A) (X_castAdd_mem_hzBihom (Fin.last (k + 1))) hy
  simp only [Nat.cast_one, Nat.cast_zero, zero_add] at h
  have := hom_le_deg (A := A) (k := k) (by omega : (0 : ℤ) ≤ 1 + a) hb (coefOp_mem_hPolyHom (𝔊.witt L) h)
  rwa [show (1 : ℤ) + a + b = a + b + ((1 : ℕ) : ℤ) by push_cast; ring] at this

private theorem zlNormSq_mem : zlNormSq (k + 1) ∈ hzBihom (k + 1 + 1) 1 1 :=
  Submodule.sum_mem _ fun _ _ => mul_mem_hzBihom (X_castAdd_mem_hzBihom _) (X_natAdd_mem_hzBihom _)

private theorem hjq_mem (l : ℕ) (α β : ℝ) : hjq (k + 1) l α β ∈ hzBihom (k + 1 + 1) l l := by
  unfold hjq jacQ
  refine Submodule.sum_mem _ fun q hq => ?_
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
  refine Submodule.smul_mem _ _ ?_
  have h := mul_mem_hzBihom (pow_mem_hzBihom (mul_mem_hzBihom (X_castAdd_mem_hzBihom (n := k + 1 + 1)
    (Fin.last (k + 1))) (X_natAdd_mem_hzBihom (Fin.last (k + 1)))) q.1)
    (pow_mem_hzBihom (neg_mem zlNormSq_mem) q.2)
  have := Finset.mem_antidiagonal.1 hq
  convert h using 2 <;> omega

private theorem hjqPred_mem (l : ℕ) (α β : ℝ) : hjqPred (k + 1) l α β ∈ hzBihom (k + 1 + 1) (l - 1) (l - 1) := by
  cases l with
  | zero => exact zero_mem _
  | succ q => exact hjq_mem q α β

/-! ## `M_i(n − 1)`, the factors `S_{s,j,i}` and the summands of (3) -/

variable (𝔊) in
/-- **`M_i(n − 1)` inside `ℂ[z, zᶜ] ⊗ A`**: the polynomials of degree `i`, independent of `z_n`,
`z_nᶜ`, killed by `𝔣_n` (values in `S_{n−1}`) and by the Dirac operator `∂̲` of the first `n − 1`
Witt pairs. -/
def eucSub (i : ℕ) : Submodule ℂ (HPoly A (k + 1 + 1)) :=
  hPolyDeg A (k + 1 + 1) i ⊓ LinearMap.ker ((W𝔊).dz L) ⊓ LinearMap.ker ((W𝔊).dzc L) ⊓
    LinearMap.ker ((W𝔊).witt L) ⊓ LinearMap.ker (T𝔊).dirac

private theorem mem_eucSub {i : ℕ} {M : HPoly A (k + 1 + 1)} :
    M ∈ eucSub 𝔊 i ↔ M ∈ hPolyDeg A (k + 1 + 1) i ∧ (W𝔊).dz L M = 0 ∧ (W𝔊).dzc L M = 0 ∧
      (W𝔊).witt L M = 0 ∧ (T𝔊).dirac M = 0 := by
  simp only [eucSub, Submodule.mem_inf, LinearMap.mem_ker, and_assoc]

variable (𝔊) in
/-- **`S_{s,j,i}`** of (4)–(5): `S_{2ℓ,j,i}` (`sEven`) for even `s = 2ℓ`, `S_{2ℓ+1,j,i}` (`sOdd`) for
odd `s`. -/
def sFac (s j i : ℕ) : Module.End ℂ (HPoly A (k + 1 + 1)) :=
  if s % 2 = 0 then sEven 𝔊 (s / 2) j i else sOdd 𝔊 (s / 2) j i

variable (𝔊) in
/-- **The summand `S_{N−j−i,j,i} z_nᶜ^j`** of (3) on `M_i(n − 1)`. -/
def eucA (N i j : ℕ) : Module.End ℂ (HPoly A (k + 1 + 1)) :=
  sFac 𝔊 (N - j - i) j i * hzMulOp A (X (zcLastVar (k + 1)) ^ j)

variable (𝔊) in
/-- **The summand `S_{N−j−i,j,i} z_n^j 𝔣_n†`** of (3) on `M_i(n − 1)`. -/
def eucC (N i j : ℕ) : Module.End ℂ (HPoly A (k + 1 + 1)) :=
  sFac 𝔊 (N - j - i) j i * hzMulOp A (X (zLastVar (k + 1)) ^ j) * (W𝔊).wittDagger L

/-! ### The vectors `z_nᶜ^j M` and `z_n^j 𝔣_n† M` -/

private theorem hEuler_add_of_mem {N : ℤ} {x : HPoly A (k + 1 + 1)} (hx : x ∈ hPolyDeg A (k + 1 + 1) N) :
    (W𝔊).hEuler x + (W𝔊).hEulerDagger x = (N : ℂ) • x := by
  have h : hPolyDeg A (k + 1 + 1) N ≤
      LinearMap.ker ((W𝔊).hEuler + (W𝔊).hEulerDagger - (N : ℂ) • (1 : Module.End ℂ _)) := by
    refine iSup₂_le fun a _ y hy => ?_
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.add_apply, hEuler_hPolyDW_of_mem _ hy,
      hEulerDagger_hPolyDW_of_mem _ hy, LinearMap.smul_apply, one_apply_eq_self]
    push_cast
    module
  have := h hx
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
    one_apply_eq_self, sub_eq_zero] at this
  exact this

private theorem eOne_of_mem {i : ℕ} {M : HPoly A (k + 1 + 1)} (hM : M ∈ eucSub 𝔊 i) :
    eOne 𝔊 M = (i : ℂ) • M := by
  obtain ⟨hD, hz, hzc, -, -⟩ := mem_eucSub.1 hM
  have h := hEuler_add_of_mem (𝔊 := 𝔊) hD
  rw [DiracWeylSystem.hEuler_eq_restrictLast, DiracWeylSystem.hEulerDagger_eq_restrictLast] at h
  simp only [LinearMap.add_apply, mulApply, hz, hzc, map_zero, add_zero] at h
  rw [eOne, LinearMap.add_apply, h]
  push_cast; rfl

private theorem tDirac_fd (w : HPoly A (k + 1 + 1)) :
    (T𝔊).dirac ((W𝔊).wittDagger L w) = -(W𝔊).wittDagger L ((T𝔊).dirac w) := by
  rw [DiracWeylSystem.dirac_eq, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.sub_apply, DiracWeylSystem.restrictLast_hDirac_wittDagger_last_apply,
    DiracWeylSystem.restrictLast_hDiracDagger_wittDagger_last_apply, map_smul, map_sub]
  module

private theorem eOne_fd (w : HPoly A (k + 1 + 1)) :
    eOne 𝔊 ((W𝔊).wittDagger L w) = (W𝔊).wittDagger L (eOne 𝔊 w) := by
  rw [eOne, LinearMap.add_apply, LinearMap.add_apply,
    DiracWeylSystem.restrictLast_hEuler_wittDagger_last_apply,
    DiracWeylSystem.restrictLast_hEulerDagger_wittDagger_last_apply, map_add]

private theorem pderiv_zl_pow (v : Fin (k + 1 + 1 + (k + 1 + 1))) (j : ℕ)
    (h : pderiv v (X (zLastVar (k + 1)) : HZPoly (k + 1 + 1)) = 0) :
    pderiv v (X (zLastVar (k + 1)) ^ j : HZPoly (k + 1 + 1)) = 0 := by
  rw [Derivation.leibniz_pow, h, smul_zero, smul_zero]

private theorem pderiv_zcl_pow (v : Fin (k + 1 + 1 + (k + 1 + 1))) (j : ℕ)
    (h : pderiv v (X (zcLastVar (k + 1)) : HZPoly (k + 1 + 1)) = 0) :
    pderiv v (X (zcLastVar (k + 1)) ^ j : HZPoly (k + 1 + 1)) = 0 := by
  rw [Derivation.leibniz_pow, h, smul_zero, smul_zero]

private theorem X_mul_pderiv_pow (v : Fin (k + 1 + 1 + (k + 1 + 1))) (j : ℕ) :
    X v * pderiv v (X v ^ j : HZPoly (k + 1 + 1)) = (j : ℂ) • X v ^ j := by
  rw [Derivation.leibniz_pow, pderiv_X_self, smul_eq_mul, mul_one]
  cases j with
  | zero => simp
  | succ j => rw [Nat.add_sub_cancel, mul_smul_comm, ← pow_succ', Nat.cast_smul_eq_nsmul]

/-- The block conditions of `z_nᶜ^j M`, `M ∈ M_i(n − 1)`. -/
private theorem props_zc {i : ℕ} (j : ℕ) {M : HPoly A (k + 1 + 1)} (hM : M ∈ eucSub 𝔊 i) :
    (T𝔊).dirac (hzMulOp A (X (zcLastVar (k + 1)) ^ j) M) = 0 ∧
      dTwo 𝔊 (hzMulOp A (X (zcLastVar (k + 1)) ^ j) M) = 0 ∧
      eOne 𝔊 (hzMulOp A (X (zcLastVar (k + 1)) ^ j) M) =
        (i : ℂ) • hzMulOp A (X (zcLastVar (k + 1)) ^ j) M ∧
      eTwo 𝔊 (hzMulOp A (X (zcLastVar (k + 1)) ^ j) M) =
        (j : ℂ) • hzMulOp A (X (zcLastVar (k + 1)) ^ j) M := by
  obtain ⟨-, hz, hzc, hf, hD⟩ := mem_eucSub.1 hM
  have h1 : ∀ j', pderiv (zlVar (k + 1) j') (X (zcLastVar (k + 1)) ^ j : HZPoly (k + 1 + 1)) =
      (0 : ℂ) • (X (zlcVar (k + 1) j') * 0) := fun j' => by
    rw [pderiv_zcl_pow _ _ (pderiv_zlVar_zcLast j'), zero_smul]
  have h2 : ∀ j', pderiv (zlcVar (k + 1) j') (X (zcLastVar (k + 1)) ^ j : HZPoly (k + 1 + 1)) =
      (0 : ℂ) • (X (zlVar (k + 1) j') * 0) := fun j' => by
    rw [pderiv_zcl_pow _ _ (pderiv_zlcVar_zcLast j'), zero_smul]
  have hdz : (W𝔊).dz L (hzMulOp A (X (zcLastVar (k + 1)) ^ j) M) = 0 := by
    rw [dz_hz, pderiv_zcl_pow _ _ pderiv_zLast_zcLast, hz, hzMulOp_zero, map_zero,
      LinearMap.zero_apply, zero_add]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [tDirac_hz h1 h2, hD, map_zero, mul_zero, zero_smul, zero_add]
  · rw [dTwo, LinearMap.smul_apply, LinearMap.sub_apply, mulApply, mulApply, hdz, map_zero, sub_zero,
      dzc_hz, hzc, map_zero, add_zero, f_hz, hf, map_zero, smul_zero]
  · rw [eOne_hz h1 h2, eOne_of_mem hM, map_smul, mul_zero, zero_smul, add_zero]
  · rw [eTwo, LinearMap.add_apply, mulApply, mulApply, hdz, map_zero, zero_add, dzc_hz, hzc, map_zero,
      add_zero, hzMulOp_apply_apply, X_mul_pderiv_pow, hzMulOp_smul, LinearMap.smul_apply]

/-- The block conditions of `z_n^j 𝔣_n† M`, `M ∈ M_i(n − 1)`. -/
private theorem props_z {i : ℕ} (j : ℕ) {M : HPoly A (k + 1 + 1)} (hM : M ∈ eucSub 𝔊 i) :
    (T𝔊).dirac (hzMulOp A (X (zLastVar (k + 1)) ^ j) ((W𝔊).wittDagger L M)) = 0 ∧
      dTwo 𝔊 (hzMulOp A (X (zLastVar (k + 1)) ^ j) ((W𝔊).wittDagger L M)) = 0 ∧
      eOne 𝔊 (hzMulOp A (X (zLastVar (k + 1)) ^ j) ((W𝔊).wittDagger L M)) =
        (i : ℂ) • hzMulOp A (X (zLastVar (k + 1)) ^ j) ((W𝔊).wittDagger L M) ∧
      eTwo 𝔊 (hzMulOp A (X (zLastVar (k + 1)) ^ j) ((W𝔊).wittDagger L M)) =
        (j : ℂ) • hzMulOp A (X (zLastVar (k + 1)) ^ j) ((W𝔊).wittDagger L M) := by
  obtain ⟨-, hz, hzc, hf, hD⟩ := mem_eucSub.1 hM
  have h1 : ∀ j', pderiv (zlVar (k + 1) j') (X (zLastVar (k + 1)) ^ j : HZPoly (k + 1 + 1)) =
      (0 : ℂ) • (X (zlcVar (k + 1) j') * 0) := fun j' => by
    rw [pderiv_zl_pow _ _ (pderiv_zlVar_zLast j'), zero_smul]
  have h2 : ∀ j', pderiv (zlcVar (k + 1) j') (X (zLastVar (k + 1)) ^ j : HZPoly (k + 1 + 1)) =
      (0 : ℂ) • (X (zlVar (k + 1) j') * 0) := fun j' => by
    rw [pderiv_zl_pow _ _ (pderiv_zlcVar_zLast j'), zero_smul]
  have hdzc : (W𝔊).dzc L (hzMulOp A (X (zLastVar (k + 1)) ^ j) ((W𝔊).wittDagger L M)) = 0 := by
    rw [dzc_hz, pderiv_zl_pow _ _ pderiv_zcLast_zLast, DiracWeylSystem.dzc_last_wittDagger_last_apply,
      hzc, hzMulOp_zero, map_zero, map_zero, LinearMap.zero_apply, zero_add]
  have hdz : (W𝔊).dz L (hzMulOp A (X (zLastVar (k + 1)) ^ j) ((W𝔊).wittDagger L M)) =
      hzMulOp A (pderiv (zLastVar (k + 1)) (X (zLastVar (k + 1)) ^ j)) ((W𝔊).wittDagger L M) := by
    rw [dz_hz, DiracWeylSystem.dz_last_wittDagger_last_apply, hz, map_zero, map_zero, add_zero]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [tDirac_hz h1 h2, tDirac_fd, hD, map_zero, neg_zero, map_zero, mul_zero, zero_smul, zero_add]
  · rw [dTwo, LinearMap.smul_apply, LinearMap.sub_apply, mulApply, mulApply, hdzc, hdz, map_zero,
      zero_sub, fd_hz, wittDagger_last_wittDagger_last_apply, map_zero, neg_zero, smul_zero]
  · rw [eOne_hz h1 h2, eOne_fd, eOne_of_mem hM, map_smul, map_smul, mul_zero, zero_smul, add_zero]
  · rw [eTwo, LinearMap.add_apply, mulApply, mulApply, hdzc, map_zero, add_zero, hdz,
      hzMulOp_apply_apply, X_mul_pderiv_pow, hzMulOp_smul, LinearMap.smul_apply]

/-! ### Membership -/

private theorem sEven_apply (l j i : ℕ) (g : HPoly A (k + 1 + 1)) :
    sEven 𝔊 l j i g = hzMulOp A (hjq (k + 1) l ((i + k : ℕ) : ℝ) (j : ℝ)) g -
      fzOp 𝔊 ((T𝔊).pos (hzMulOp A (hjqPred (k + 1) l (((i + k : ℕ) : ℝ) + 1) ((j : ℝ) + 1)) g)) := by
  simp only [sEven, LinearMap.sub_apply, mulApply, ← Nat.cast_succ]
  rw [pos_apply]; rfl

private theorem sOdd_apply (l j i : ℕ) (g : HPoly A (k + 1 + 1)) :
    sOdd 𝔊 l j i g = ((l : ℂ) + ((j : ℝ) : ℂ) + 1) •
        (T𝔊).pos (hzMulOp A (hjq (k + 1) l (((i + k : ℕ) : ℝ) + 1) (j : ℝ)) g) -
      ((l : ℂ) + (((i + k : ℕ) : ℝ) : ℂ) + 1) •
        fzOp 𝔊 (hzMulOp A (hjq (k + 1) l ((i + k : ℕ) : ℝ) ((j : ℝ) + 1)) g) := by
  simp only [sOdd, LinearMap.sub_apply, LinearMap.smul_apply, mulApply, ← Nat.cast_succ]
  rw [pos_apply]
  push_cast
  congr 1
  congr 1
  ring

/-- **The factors give monogenics**: for `g` of degree `i + j` killed by `∂̲` and `∂_n` with
`Ẽ g = i g`, `E_n g = j g`, `S_{s,j,i} g ∈ M_{i+j+s}(n)`. -/
private theorem sFac_mem (s : ℕ) {i j : ℕ} {g : HPoly A (k + 1 + 1)}
    (hg : g ∈ hPolyDeg A (k + 1 + 1) ((i + j : ℕ) : ℤ)) (h1 : (T𝔊).dirac g = 0) (h2 : dTwo 𝔊 g = 0)
    (h3 : eOne 𝔊 g = (i : ℂ) • g) (h4 : eTwo 𝔊 g = (j : ℂ) • g) :
    sFac 𝔊 s j i g ∈ hMonDeg 𝔊 ((i + j + s : ℕ) : ℤ) := by
  have h3' : eOne 𝔊 g = (((((i + k : ℕ) : ℝ)) : ℂ) - k) • g := by rw [h3]; push_cast; ring_nf
  have h4' : eTwo 𝔊 g = ((((j : ℕ) : ℝ)) : ℂ) • g := by rw [h4]; push_cast; rfl
  refine Submodule.mem_inf.2 ⟨?_, LinearMap.mem_ker.2 ?_⟩
  · unfold sFac
    split_ifs with hs
    · rw [sEven_apply]
      obtain ⟨l, rfl⟩ : ∃ l, s = l + l := ⟨s / 2, by omega⟩
      rw [show (l + l) / 2 = l by omega]
      refine sub_mem ?_ ?_
      · convert hz_deg (hjq_mem (k := k) l _ _) hg using 2; push_cast; ring
      · cases l with
        | zero => simp [hjqPred, hzMulOp_zero]
        | succ q =>
          convert fz_deg (𝔊 := 𝔊) (pos_deg (𝔊 := 𝔊) (hz_deg (hjqPred_mem (k := k) (q + 1) _ _) hg))
            using 2
          push_cast; ring
    · rw [sOdd_apply]
      obtain ⟨l, rfl⟩ : ∃ l, s = l + l + 1 := ⟨s / 2, by omega⟩
      rw [show (l + l + 1) / 2 = l by omega]
      refine sub_mem (Submodule.smul_mem _ _ ?_) (Submodule.smul_mem _ _ ?_)
      · convert pos_deg (𝔊 := 𝔊) (hz_deg (hjq_mem (k := k) l _ _) hg) using 2; push_cast; ring
      · convert fz_deg (𝔊 := 𝔊) (hz_deg (hjq_mem (k := k) l _ _) hg) using 2; push_cast; ring
  · unfold sFac
    split_ifs with hs
    · rw [sEven_apply]; exact dirac_even _ _ _ h1 h2 h3' h4'
    · rw [sOdd_apply]; exact dirac_odd _ _ _ h1 h2 h3' h4'

/-- **The summands of (3) lie in `M_N(n)`**: `S_{N−j−i,j,i} z_nᶜ^j M ∈ M_N(n)` for
`M ∈ M_i(n − 1)`, `i + j ≤ N`. -/
theorem eucA_mem {N i j : ℕ} (hij : i + j ≤ N) {M : HPoly A (k + 1 + 1)} (hM : M ∈ eucSub 𝔊 i) :
    eucA 𝔊 N i j M ∈ hMonDeg 𝔊 (N : ℤ) := by
  obtain ⟨h1, h2, h3, h4⟩ := props_zc j hM
  have hg : hzMulOp A (X (zcLastVar (k + 1)) ^ j) M ∈ hPolyDeg A (k + 1 + 1) ((i + j : ℕ) : ℤ) := by
    have := hz_deg (A := A) (pow_mem_hzBihom (X_natAdd_mem_hzBihom (Fin.last (k + 1))) j)
      (mem_eucSub.1 hM).1
    convert this using 2; push_cast; ring
  have := sFac_mem (N - j - i) hg h1 h2 h3 h4
  rw [show i + j + (N - j - i) = N by omega] at this
  exact this

/-- `S_{N−j−i,j,i} z_n^j 𝔣_n† M ∈ M_N(n)` for `M ∈ M_i(n − 1)`, `i + j ≤ N`. -/
theorem eucC_mem {N i j : ℕ} (hij : i + j ≤ N) {M : HPoly A (k + 1 + 1)} (hM : M ∈ eucSub 𝔊 i) :
    eucC 𝔊 N i j M ∈ hMonDeg 𝔊 (N : ℤ) := by
  obtain ⟨h1, h2, h3, h4⟩ := props_z j hM
  have hg : hzMulOp A (X (zLastVar (k + 1)) ^ j) ((W𝔊).wittDagger L M) ∈
      hPolyDeg A (k + 1 + 1) ((i + j : ℕ) : ℤ) := by
    have := hz_deg (A := A) (pow_mem_hzBihom (X_castAdd_mem_hzBihom (Fin.last (k + 1))) j)
      (fd_deg (𝔊 := 𝔊) (mem_eucSub.1 hM).1)
    convert this using 2; push_cast; ring
  have := sFac_mem (N - j - i) hg h1 h2 h3 h4
  rw [show i + j + (N - j - i) = N by omega] at this
  exact this

/-! ## The top terms: `∂_{z_n}^α ∂_{z_nᶜ}^β` -/

/-- `∂ᵥⁿ (G xᵥ^p) = p(p − 1)⋯(p − n + 1) G xᵥ^{p−n}` for `G` free of `xᵥ`. -/
private theorem pow_pderiv_mul_pow (v : Fin (k + 1 + 1 + (k + 1 + 1))) {G : HZPoly (k + 1 + 1)}
    (hG : pderiv v G = 0) (p n : ℕ) :
    ((pderiv v).toLinearMap ^ n) (G * X v ^ p) =
      if n ≤ p then ((p.descFactorial n : ℕ) : ℂ) • (G * X v ^ (p - n)) else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mulApply, ih]
    by_cases hn : n + 1 ≤ p
    · rw [ite_eq_left (by omega), ite_eq_left hn, map_smul]
      simp only [Derivation.coeFn_coe, Derivation.leibniz, hG, add_zero, mul_zero,
        Derivation.leibniz_pow, pderiv_X_self, smul_eq_mul, mul_one, Nat.descFactorial_succ]
      rw [show p - n - 1 = p - (n + 1) by omega, mul_smul_comm, ← Nat.cast_smul_eq_nsmul ℂ (p - n),
        smul_smul]
      congr 1
      push_cast; ring
    · rw [ite_eq_right hn]
      by_cases hn' : n ≤ p
      · rw [ite_eq_left hn', show p - n = 0 by omega, map_smul]
        simp [Derivation.coeFn_coe, hG]
      · rw [ite_eq_right hn', map_zero]

/-- **`∂_{z_n}^α ∂_{z_nᶜ}^β (G z_n^p z_nᶜ^q)`** for `G` free of `z_n`, `z_nᶜ`. -/
private theorem pow_pderiv_last {G : HZPoly (k + 1 + 1)} (h1 : pderiv (zLastVar (k + 1)) G = 0)
    (h2 : pderiv (zcLastVar (k + 1)) G = 0) (p q α β : ℕ) :
    ((pderiv (zLastVar (k + 1))).toLinearMap ^ α) (((pderiv (zcLastVar (k + 1))).toLinearMap ^ β)
      (G * X (zLastVar (k + 1)) ^ p * X (zcLastVar (k + 1)) ^ q)) =
      if α ≤ p ∧ β ≤ q then ((p.descFactorial α * q.descFactorial β : ℕ) : ℂ) •
        (G * X (zLastVar (k + 1)) ^ (p - α) * X (zcLastVar (k + 1)) ^ (q - β)) else 0 := by
  have hG1 : pderiv (zcLastVar (k + 1)) (G * X (zLastVar (k + 1)) ^ p) = 0 := by
    rw [Derivation.leibniz, h2, Derivation.leibniz_pow, pderiv_zcLast_zLast]; simp
  rw [pow_pderiv_mul_pow _ hG1]
  by_cases hβ : β ≤ q
  · rw [ite_eq_left hβ, map_smul, show G * X (zLastVar (k + 1)) ^ p * X (zcLastVar (k + 1)) ^ (q - β) =
      G * X (zcLastVar (k + 1)) ^ (q - β) * X (zLastVar (k + 1)) ^ p by ring]
    have hG2 : pderiv (zLastVar (k + 1)) (G * X (zcLastVar (k + 1)) ^ (q - β)) = 0 := by
      rw [Derivation.leibniz, h1, Derivation.leibniz_pow, pderiv_zLast_zcLast]; simp
    rw [pow_pderiv_mul_pow _ hG2]
    by_cases hα : α ≤ p
    · rw [ite_eq_left hα, ite_eq_left ⟨hα, hβ⟩, smul_smul]
      congr 1
      · push_cast; ring
      · ring
    · rw [ite_eq_right hα, ite_eq_right (fun h => hα h.1), smul_zero]
  · rw [ite_eq_right hβ, ite_eq_right (fun h => hβ h.2), map_zero]

/-- **The top term of `Q^{a,b}_ℓ z_n^u z_nᶜ^v`**: for `α + β ≥ 2ℓ + u + v`,
`∂_{z_n}^α ∂_{z_nᶜ}^β (Q^{a,b}_ℓ z_n^u z_nᶜ^v)` is `(ℓ + u)! (ℓ + v)! C(ℓ + a, ℓ)` for
`(α, β) = (ℓ + u, ℓ + v)` and `0` otherwise. -/
private theorem pow_pderiv_hjq (l a b u v α β : ℕ) (h : 2 * l + u + v ≤ α + β) :
    ((pderiv (zLastVar (k + 1))).toLinearMap ^ α) (((pderiv (zcLastVar (k + 1))).toLinearMap ^ β)
      (hjq (k + 1) l a b * X (zLastVar (k + 1)) ^ u * X (zcLastVar (k + 1)) ^ v)) =
      if α = l + u ∧ β = l + v then
        ((((l + u).factorial * (l + v).factorial * (l + a).choose l : ℕ) : ℂ)) • 1 else 0 := by
  rw [hjq_eq_sum, Finset.sum_mul, Finset.sum_mul, map_sum, map_sum]
  have hterm : ∀ t ∈ Finset.range (l + 1),
      ((pderiv (zLastVar (k + 1))).toLinearMap ^ α) (((pderiv (zcLastVar (k + 1))).toLinearMap ^ β)
        (C ((-1) ^ t * (((l + a).choose (l - t) * (l + b).choose t : ℕ) : ℂ)) *
          (zlNormSq (k + 1) ^ t * (X (zLastVar (k + 1)) * X (zcLastVar (k + 1))) ^ (l - t)) *
          X (zLastVar (k + 1)) ^ u * X (zcLastVar (k + 1)) ^ v)) =
        if t = 0 ∧ α = l + u ∧ β = l + v then
          ((((l + u).factorial * (l + v).factorial * (l + a).choose l : ℕ) : ℂ)) • 1 else 0 := by
    intro t ht
    have e : C ((-1) ^ t * (((l + a).choose (l - t) * (l + b).choose t : ℕ) : ℂ)) *
        (zlNormSq (k + 1) ^ t * (X (zLastVar (k + 1)) * X (zcLastVar (k + 1))) ^ (l - t)) *
        X (zLastVar (k + 1)) ^ u * X (zcLastVar (k + 1)) ^ v =
        C ((-1) ^ t * (((l + a).choose (l - t) * (l + b).choose t : ℕ) : ℂ)) * zlNormSq (k + 1) ^ t *
          X (zLastVar (k + 1)) ^ (l - t + u) * X (zcLastVar (k + 1)) ^ (l - t + v) := by ring
    have hG1 : pderiv (zLastVar (k + 1)) (C ((-1) ^ t * (((l + a).choose (l - t) *
        (l + b).choose t : ℕ) : ℂ)) * zlNormSq (k + 1) ^ t) = 0 := by
      rw [Derivation.leibniz, Derivation.leibniz_pow, pderiv_zLast_zlNormSq, pderiv_C]; simp
    have hG2 : pderiv (zcLastVar (k + 1)) (C ((-1) ^ t * (((l + a).choose (l - t) *
        (l + b).choose t : ℕ) : ℂ)) * zlNormSq (k + 1) ^ t) = 0 := by
      rw [Derivation.leibniz, Derivation.leibniz_pow, pderiv_zcLast_zlNormSq, pderiv_C]; simp
    rw [e, pow_pderiv_last hG1 hG2]
    have ht' := Finset.mem_range.1 ht
    by_cases hc : α ≤ l - t + u ∧ β ≤ l - t + v
    · have ht0 : t = 0 := by omega
      subst ht0
      rw [ite_eq_left hc, ite_eq_left ⟨rfl, by omega, by omega⟩]
      obtain ⟨rfl, rfl⟩ : α = l + u ∧ β = l + v := by omega
      simp only [Nat.sub_zero, Nat.sub_self, pow_zero, mul_one, Nat.descFactorial_self,
        Nat.choose_zero_right, one_mul]
      rw [show (C ((((l + a).choose l : ℕ) : ℂ)) : HZPoly (k + 1 + 1)) =
        (((l + a).choose l : ℕ) : ℂ) • 1 by rw [smul_eq_C_mul, mul_one], smul_smul]
      congr 1
      push_cast; ring
    · rw [ite_eq_right hc, ite_eq_right (by omega)]
  rw [Finset.sum_congr rfl hterm, Finset.sum_eq_single 0 (fun t _ ht => by rw [ite_eq_right (by omega)])
    (fun h => absurd (Finset.mem_range.2 (Nat.succ_pos l)) h)]
  simp

private theorem pow_pderiv_hjqPred (l a b u v α β : ℕ) (h : 2 * l + u + v < α + β + 2) :
    ((pderiv (zLastVar (k + 1))).toLinearMap ^ α) (((pderiv (zcLastVar (k + 1))).toLinearMap ^ β)
      (hjqPred (k + 1) l a b * X (zLastVar (k + 1)) ^ u * X (zcLastVar (k + 1)) ^ v)) = 0 := by
  cases l with
  | zero => simp [hjqPred]
  | succ q =>
    rw [hjqPred_succ, pow_pderiv_hjq q a b u v α β (by omega), ite_eq_right (by omega)]

variable (𝔊) in
/-- `∂_{z_n}^α ∂_{z_nᶜ}^β`. -/
private def dd (α β : ℕ) : Module.End ℂ (HPoly A (k + 1 + 1)) := (W𝔊).dz L ^ α * (W𝔊).dzc L ^ β

private theorem dd_hz {x : HPoly A (k + 1 + 1)} (h1 : (W𝔊).dz L x = 0) (h2 : (W𝔊).dzc L x = 0)
    (F : HZPoly (k + 1 + 1)) (α β : ℕ) :
    dd 𝔊 α β (hzMulOp A F x) = hzMulOp A (((pderiv (zLastVar (k + 1))).toLinearMap ^ α)
      (((pderiv (zcLastVar (k + 1))).toLinearMap ^ β) F)) x := by
  have hc : ∀ (β : ℕ) (F : HZPoly (k + 1 + 1)), ((W𝔊).dzc L ^ β) (hzMulOp A F x) =
      hzMulOp A (((pderiv (zcLastVar (k + 1))).toLinearMap ^ β) F) x := by
    intro β
    induction β with
    | zero => intro F; rfl
    | succ β ih =>
      intro F
      rw [pow_succ, mulApply, dzc_hz, h2, map_zero, add_zero, ih, pow_succ, mulApply]
      rfl
  have hz : ∀ (α : ℕ) (F : HZPoly (k + 1 + 1)), ((W𝔊).dz L ^ α) (hzMulOp A F x) =
      hzMulOp A (((pderiv (zLastVar (k + 1))).toLinearMap ^ α) F) x := by
    intro α
    induction α with
    | zero => intro F; rfl
    | succ α ih =>
      intro F
      rw [pow_succ, mulApply, dz_hz, h1, map_zero, add_zero, ih, pow_succ, mulApply]
      rfl
  rw [dd, mulApply, hc, hz]

private theorem dd_pos (α β : ℕ) (y : HPoly A (k + 1 + 1)) :
    dd 𝔊 α β ((T𝔊).pos y) = (T𝔊).pos (dd 𝔊 α β y) := by
  have h1 : Commute ((W𝔊).dz L) (T𝔊).pos := LinearMap.ext fun y => by
    simp only [mulApply, pos_apply, map_sub, DiracWeylSystem.dz_last_restrictLast_hz_apply,
      DiracWeylSystem.dz_last_restrictLast_hzDagger_apply]
  have h2 : Commute ((W𝔊).dzc L) (T𝔊).pos := LinearMap.ext fun y => by
    simp only [mulApply, pos_apply, map_sub, DiracWeylSystem.dzc_last_restrictLast_hz_apply,
      DiracWeylSystem.dzc_last_restrictLast_hzDagger_apply]
  rw [dd, ← mulApply, ← mulApply, mul_assoc, (h2.pow_left β).eq, ← mul_assoc, (h1.pow_left α).eq,
    mul_assoc]

private theorem dd_fd (α β : ℕ) (y : HPoly A (k + 1 + 1)) :
    dd 𝔊 α β ((W𝔊).wittDagger L y) = (W𝔊).wittDagger L (dd 𝔊 α β y) := by
  have h1 : Commute ((W𝔊).dz L) ((W𝔊).wittDagger L) := ((W𝔊).wittDagger_commute_dz _ _).symm
  have h2 : Commute ((W𝔊).dzc L) ((W𝔊).wittDagger L) := ((W𝔊).wittDagger_commute_dzc _ _).symm
  rw [dd, ← mulApply, ← mulApply, mul_assoc, (h2.pow_left β).eq, ← mul_assoc, (h1.pow_left α).eq,
    mul_assoc]

variable (k) in
/-- The constants of the top terms. -/
private def cA0 (α j i : ℕ) : ℂ := ((α.factorial * (α + j).factorial * (α + (i + k)).choose α : ℕ) : ℂ)

variable (k) in
private def cA1 (α j i : ℕ) : ℂ :=
  ((α + (i + k) + 1 : ℕ) : ℂ) * ((α.factorial * (α + (j + 1)).factorial * (α + (i + k)).choose α : ℕ) : ℂ)

variable (k) in
private def cC0 (β j i : ℕ) : ℂ := (((β + j).factorial * β.factorial * (β + (i + k)).choose β : ℕ) : ℂ)

variable (k) in
private def cC1 (β j i : ℕ) : ℂ :=
  -(((β + (i + k) + 1 : ℕ) : ℂ) * (((β + (j + 1)).factorial * β.factorial * (β + (i + k)).choose β : ℕ) : ℂ))

private theorem cA0_ne (α j i : ℕ) : cA0 k α j i ≠ 0 := by
  unfold cA0; exact_mod_cast (Nat.mul_pos (by positivity) (Nat.choose_pos (by omega))).ne'

private theorem cA1_ne (α j i : ℕ) : cA1 k α j i ≠ 0 := by
  unfold cA1
  exact mul_ne_zero (Nat.cast_ne_zero.2 (Nat.succ_ne_zero _))
    (by exact_mod_cast (Nat.mul_pos (by positivity) (Nat.choose_pos (by omega))).ne')

private theorem cC0_ne (β j i : ℕ) : cC0 k β j i ≠ 0 := by
  unfold cC0; exact_mod_cast (Nat.mul_pos (by positivity) (Nat.choose_pos (by omega))).ne'

private theorem cC1_ne (β j i : ℕ) : cC1 k β j i ≠ 0 := by
  unfold cC1
  exact neg_ne_zero.2 (mul_ne_zero (Nat.cast_ne_zero.2 (Nat.succ_ne_zero _))
    (by exact_mod_cast (Nat.mul_pos (by positivity) (Nat.choose_pos (by omega))).ne'))

private theorem f_pos (y : HPoly A (k + 1 + 1)) : (W𝔊).witt L ((T𝔊).pos y) = -(T𝔊).pos ((W𝔊).witt L y) := by
  rw [pos_apply, pos_apply, map_sub, DiracWeylSystem.witt_last_restrictLast_hz_apply,
    DiracWeylSystem.witt_last_restrictLast_hzDagger_apply]; abel

private theorem fz_of_f {y : HPoly A (k + 1 + 1)} (hy : (W𝔊).witt L y = 0) :
    fzOp 𝔊 y = -(W𝔊).wittDagger L (zcOp y) := by
  rw [fz_apply, f_hz, hy, map_zero, zero_sub]

private theorem fz_pos_of_f {y : HPoly A (k + 1 + 1)} (hy : (W𝔊).witt L y = 0) :
    fzOp 𝔊 ((T𝔊).pos y) = -(W𝔊).wittDagger L ((T𝔊).pos (zcOp y)) := by
  rw [fz_apply, ← pos_hz, ← pos_hz, f_pos, f_hz, hy, map_zero, map_zero, neg_zero, zero_sub]

private theorem fz_fd {w : HPoly A (k + 1 + 1)} (hw : (W𝔊).witt L w = 0) :
    fzOp 𝔊 ((W𝔊).wittDagger L w) = zOp w := by
  rw [fz_apply, ← fd_hz, ← fd_hz, (W𝔊).witt_last_wittDagger_last_apply', wittDagger_last_wittDagger_last_apply, f_hz, hw, map_zero, map_zero, sub_zero, sub_zero]

private theorem fz_pos_fd {w : HPoly A (k + 1 + 1)} (hw : (W𝔊).witt L w = 0) :
    fzOp 𝔊 ((T𝔊).pos ((W𝔊).wittDagger L w)) = -(T𝔊).pos (zOp w) := by
  have := pos_fz (𝔊 := 𝔊) ((W𝔊).wittDagger L w)
  rw [fz_fd hw] at this
  rw [this, neg_neg]

/-- **The top terms of `S_{N−j−i,j,i} z_nᶜ^j M`**: for `α + β ≥ N − i`, `∂_{z_n}^α ∂_{z_nᶜ}^β` of it
is `c M` at `β = α + j`, `c' 𝔣_n† M` at `β = α + j + 1` (both with `α + β = N − i`), and `0`
otherwise, `c, c' ≠ 0`. -/
private theorem dd_eucA {N i j : ℕ} (hij : i + j ≤ N) {M : HPoly A (k + 1 + 1)} (hM : M ∈ eucSub 𝔊 i)
    {α β : ℕ} (h : N - i ≤ α + β) :
    dd 𝔊 α β (eucA 𝔊 N i j M) =
      (if α + β = N - i ∧ α + j = β then cA0 k α j i • M else 0) +
        (if α + β = N - i ∧ α + j + 1 = β then cA1 k α j i • (W𝔊).wittDagger L M else 0) := by
  obtain ⟨-, hz, hzc, hf, -⟩ := mem_eucSub.1 hM
  have hfj : ∀ F G : HZPoly (k + 1 + 1), (W𝔊).witt L (hzMulOp A F (hzMulOp A G M)) = 0 := fun F G => by
    rw [f_hz, f_hz, hf, map_zero, map_zero]
  have e : ∀ (F : HZPoly (k + 1 + 1)) (u v : ℕ), hzMulOp A F (hzMulOp A (X (zcLastVar (k + 1)) ^ j) M) =
      hzMulOp A (F * X (zLastVar (k + 1)) ^ 0 * X (zcLastVar (k + 1)) ^ j) M := fun F _ _ => by
    rw [hzMulOp_apply_apply, pow_zero, mul_one]
  have e' : ∀ F : HZPoly (k + 1 + 1),
      zcOp (hzMulOp A F (hzMulOp A (X (zcLastVar (k + 1)) ^ j) M)) =
        hzMulOp A (F * X (zLastVar (k + 1)) ^ 0 * X (zcLastVar (k + 1)) ^ (j + 1)) M := fun F => by
    rw [hzMulOp_apply_apply, hzMulOp_apply_apply]; congr 1; ring_nf
  rw [eucA, mulApply, sFac]
  by_cases hs : (N - j - i) % 2 = 0
  · rw [ite_eq_left hs]
    obtain ⟨l, hl⟩ : ∃ l, N - j - i = l + l := ⟨(N - j - i) / 2, by omega⟩
    rw [hl, show (l + l) / 2 = l by omega, sEven_apply, ← Nat.cast_succ, ← Nat.cast_succ,
      fz_pos_of_f (hfj _ _), sub_neg_eq_add, e' , e _ 0 0, map_add, dd_fd, dd_pos, dd_hz hz hzc,
      dd_hz hz hzc, pow_pderiv_hjqPred _ _ _ _ _ _ _ (by omega), hzMulOp_zero, LinearMap.zero_apply,
      map_zero, map_zero, add_zero, pow_pderiv_hjq _ _ _ _ _ _ _ (by omega),
      ite_eq_right (show ¬(α + β = N - i ∧ α + j + 1 = β) by omega), add_zero]
    by_cases hc : α = l ∧ β = l + j
    · rw [ite_eq_left hc, ite_eq_left (by omega), hzMulOp_smul, hzMulOp_one, LinearMap.smul_apply,
        one_apply_eq_self, cA0]
      obtain ⟨rfl, rfl⟩ := hc
      simp only [add_zero]
    · rw [ite_eq_right hc, ite_eq_right (by omega), hzMulOp_zero, LinearMap.zero_apply, add_zero]
  · rw [ite_eq_right hs]
    obtain ⟨l, hl⟩ : ∃ l, N - j - i = l + l + 1 := ⟨(N - j - i) / 2, by omega⟩
    rw [hl, show (l + l + 1) / 2 = l by omega, sOdd_apply, ← Nat.cast_succ, ← Nat.cast_succ,
      fz_of_f (hfj _ _), smul_neg, sub_neg_eq_add, e', e _ 0 0, map_add, map_smul, map_smul, dd_fd,
      dd_pos, dd_hz hz hzc, dd_hz hz hzc, pow_pderiv_hjq _ _ _ _ _ _ _ (by omega),
      pow_pderiv_hjq _ _ _ _ _ _ _ (by omega)]
    rw [ite_eq_right (show ¬(α = l + 0 ∧ β = l + j) by omega), hzMulOp_zero, LinearMap.zero_apply,
      map_zero, smul_zero, zero_add, ite_eq_right (show ¬(α + β = N - i ∧ α + j = β) by omega),
      zero_add]
    by_cases hc : α = l + 0 ∧ β = l + (j + 1)
    · rw [ite_eq_left hc, ite_eq_left (by omega), hzMulOp_smul, hzMulOp_one, LinearMap.smul_apply,
        one_apply_eq_self, map_smul, smul_smul, cA1]
      obtain ⟨rfl, rfl⟩ := hc
      congr 1
      push_cast; ring_nf
    · rw [ite_eq_right hc, ite_eq_right (by omega), hzMulOp_zero, LinearMap.zero_apply, map_zero,
        smul_zero]

/-- **The top terms of `S_{N−j−i,j,i} z_n^j 𝔣_n† M`**: `c M` at `α = β + j + 1`, `c' 𝔣_n† M` at
`α = β + j` (both with `α + β = N − i`), `0` otherwise. -/
private theorem dd_eucC {N i j : ℕ} (hij : i + j ≤ N) {M : HPoly A (k + 1 + 1)} (hM : M ∈ eucSub 𝔊 i)
    {α β : ℕ} (h : N - i ≤ α + β) :
    dd 𝔊 α β (eucC 𝔊 N i j M) =
      (if α + β = N - i ∧ β + j + 1 = α then cC1 k β j i • M else 0) +
        (if α + β = N - i ∧ β + j = α then cC0 k β j i • (W𝔊).wittDagger L M else 0) := by
  obtain ⟨-, hz, hzc, hf, -⟩ := mem_eucSub.1 hM
  have hfj : ∀ F : HZPoly (k + 1 + 1), (W𝔊).witt L (hzMulOp A F M) = 0 := fun F => by
    rw [f_hz, hf, map_zero]
  have e : ∀ F : HZPoly (k + 1 + 1), hzMulOp A F (hzMulOp A (X (zLastVar (k + 1)) ^ j)
      ((W𝔊).wittDagger L M)) = (W𝔊).wittDagger L
        (hzMulOp A (F * X (zLastVar (k + 1)) ^ j * X (zcLastVar (k + 1)) ^ 0) M) := fun F => by
    rw [← fd_hz, ← fd_hz, hzMulOp_apply_apply, pow_zero, mul_one]
  have e' : ∀ F : HZPoly (k + 1 + 1),
      zOp (hzMulOp A (F * X (zLastVar (k + 1)) ^ j * X (zcLastVar (k + 1)) ^ 0) M) =
        hzMulOp A (F * X (zLastVar (k + 1)) ^ (j + 1) * X (zcLastVar (k + 1)) ^ 0) M := fun F => by
    rw [hzMulOp_apply_apply]; congr 1; ring_nf
  rw [eucC, mulApply, mulApply, sFac]
  by_cases hs : (N - j - i) % 2 = 0
  · rw [ite_eq_left hs]
    obtain ⟨l, hl⟩ : ∃ l, N - j - i = l + l := ⟨(N - j - i) / 2, by omega⟩
    rw [hl, show (l + l) / 2 = l by omega, sEven_apply, ← Nat.cast_succ, ← Nat.cast_succ, e, e,
      fz_pos_fd (hfj _), sub_neg_eq_add, e', map_add, dd_fd, dd_pos, dd_hz hz hzc, dd_hz hz hzc,
      pow_pderiv_hjqPred _ _ _ _ _ _ _ (by omega), hzMulOp_zero, LinearMap.zero_apply, map_zero,
      add_zero, pow_pderiv_hjq _ _ _ _ _ _ _ (by omega),
      ite_eq_right (show ¬(α + β = N - i ∧ β + j + 1 = α) by omega), zero_add]
    by_cases hc : α = l + j ∧ β = l + 0
    · rw [ite_eq_left hc, ite_eq_left (by omega), hzMulOp_smul, hzMulOp_one, LinearMap.smul_apply,
        one_apply_eq_self, map_smul, cC0]
      obtain ⟨rfl, rfl⟩ := hc
      simp only [add_zero]
    · rw [ite_eq_right hc, ite_eq_right (by omega), hzMulOp_zero, LinearMap.zero_apply, map_zero]
  · rw [ite_eq_right hs]
    obtain ⟨l, hl⟩ : ∃ l, N - j - i = l + l + 1 := ⟨(N - j - i) / 2, by omega⟩
    rw [hl, show (l + l + 1) / 2 = l by omega, sOdd_apply, ← Nat.cast_succ, ← Nat.cast_succ, e, e,
      fz_fd (hfj _), e', map_sub, map_smul, map_smul, dd_pos, dd_fd, dd_hz hz hzc, dd_hz hz hzc,
      pow_pderiv_hjq _ _ _ _ _ _ _ (by omega), pow_pderiv_hjq _ _ _ _ _ _ _ (by omega),
      ite_eq_right (show ¬(α = l + j ∧ β = l + 0) by omega), hzMulOp_zero, LinearMap.zero_apply,
      map_zero, map_zero, smul_zero, zero_sub, ite_eq_right (show ¬(α + β = N - i ∧ β + j = α) by omega),
      add_zero]
    by_cases hc : α = l + (j + 1) ∧ β = l
    · rw [ite_eq_left hc, ite_eq_left (by omega), add_zero, hzMulOp_smul, hzMulOp_one,
        LinearMap.smul_apply, one_apply_eq_self, smul_smul, cC1]
      obtain ⟨rfl, rfl⟩ := hc
      rw [← neg_smul]
      congr 1
      push_cast; ring
    · rw [ite_eq_right hc, ite_eq_right (by omega), add_zero, hzMulOp_zero, LinearMap.zero_apply,
        smul_zero, neg_zero]

/-! ### Degrees, monogenicity and the vectors free of `z_n`, `z_nᶜ` -/

private theorem hPolyDeg_neg {d : ℤ} (hd : d < 0) : hPolyDeg A (k + 1 + 1) d = ⊥ := by
  rw [hPolyDeg, Finset.Icc_eq_empty (by omega)]
  simp

private theorem dz_deg {d : ℤ} {x : HPoly A (k + 1 + 1)} (hx : x ∈ hPolyDeg A (k + 1 + 1) d) :
    (W𝔊).dz L x ∈ hPolyDeg A (k + 1 + 1) (d - 1) := by
  refine (iSup₂_le fun a ha => ?_ : hPolyDeg A (k + 1 + 1) d ≤
    (hPolyDeg A (k + 1 + 1) (d - 1)).comap ((W𝔊).dz L)) hx
  intro y hy
  have h := zVarDer_castAdd_mem (Fin.last (k + 1)) hy
  rw [← dz_hPolyDW 𝔊] at h
  rcases lt_or_ge (a - 1) 0 with h0 | h0
  · rw [hPolyHom_eq_bot_of_neg_left h0, Submodule.mem_bot] at h
    rw [Submodule.mem_comap, h]; exact zero_mem _
  · have := hom_le_deg h0 (by have := (Finset.mem_Icc.1 ha).2; omega) h
    rwa [show a - 1 + (d - a) = d - 1 by ring] at this

private theorem dzc_deg {d : ℤ} {x : HPoly A (k + 1 + 1)} (hx : x ∈ hPolyDeg A (k + 1 + 1) d) :
    (W𝔊).dzc L x ∈ hPolyDeg A (k + 1 + 1) (d - 1) := by
  refine (iSup₂_le fun a ha => ?_ : hPolyDeg A (k + 1 + 1) d ≤
    (hPolyDeg A (k + 1 + 1) (d - 1)).comap ((W𝔊).dzc L)) hx
  intro y hy
  have h := zVarDer_natAdd_mem (Fin.last (k + 1)) hy
  rw [← dzc_hPolyDW 𝔊] at h
  rcases lt_or_ge (d - a - 1) 0 with h0 | h0
  · rw [hPolyHom_eq_bot_of_neg_right h0, Submodule.mem_bot] at h
    rw [Submodule.mem_comap, h]; exact zero_mem _
  · have := hom_le_deg (Finset.mem_Icc.1 ha).1 h0 h
    rwa [show a + (d - a - 1) = d - 1 by ring] at this

private theorem dd_deg (α β : ℕ) {d : ℤ} {x : HPoly A (k + 1 + 1)} (hx : x ∈ hPolyDeg A (k + 1 + 1) d) :
    dd 𝔊 α β x ∈ hPolyDeg A (k + 1 + 1) (d - α - β) := by
  have hc : ∀ (β : ℕ) {d : ℤ} {x : HPoly A (k + 1 + 1)}, x ∈ hPolyDeg A (k + 1 + 1) d →
      ((W𝔊).dzc L ^ β) x ∈ hPolyDeg A (k + 1 + 1) (d - β) := by
    intro β
    induction β with
    | zero => intro d x hx; simpa using hx
    | succ β ih =>
      intro d x hx
      rw [pow_succ', mulApply]
      have := dzc_deg (𝔊 := 𝔊) (ih hx)
      rwa [show d - β - 1 = d - ((β + 1 : ℕ) : ℤ) by push_cast; ring] at this
  have hz : ∀ (α : ℕ) {d : ℤ} {x : HPoly A (k + 1 + 1)}, x ∈ hPolyDeg A (k + 1 + 1) d →
      ((W𝔊).dz L ^ α) x ∈ hPolyDeg A (k + 1 + 1) (d - α) := by
    intro α
    induction α with
    | zero => intro d x hx; simpa using hx
    | succ α ih =>
      intro d x hx
      rw [pow_succ', mulApply]
      have := dz_deg (𝔊 := 𝔊) (ih hx)
      rwa [show d - α - 1 = d - ((α + 1 : ℕ) : ℤ) by push_cast; ring] at this
  have := hz α (hc β hx)
  rw [dd, mulApply]
  rwa [show d - β - α = d - α - β by ring] at this

private theorem commute_dz_dirac : Commute ((W𝔊).dz L) (W𝔊).dirac := by
  rw [DiracWeylSystem.dirac_eq]
  exact Commute.smul_right (Commute.sub_right (a := (W𝔊).dz L)
    ((W𝔊).dz_mul_hDiracDagger (j := L)) ((W𝔊).dz_mul_hDirac (j := L))) _

private theorem commute_dzc_dirac : Commute ((W𝔊).dzc L) (W𝔊).dirac := by
  rw [DiracWeylSystem.dirac_eq]
  exact Commute.smul_right (Commute.sub_right (a := (W𝔊).dzc L)
    ((W𝔊).dzc_mul_hDiracDagger (j := L)) ((W𝔊).dzc_mul_hDirac (j := L))) _

private theorem dirac_dd (α β : ℕ) (x : HPoly A (k + 1 + 1)) :
    (W𝔊).dirac (dd 𝔊 α β x) = dd 𝔊 α β ((W𝔊).dirac x) := by
  have h : Commute (dd 𝔊 α β) (W𝔊).dirac :=
    ((commute_dz_dirac (𝔊 := 𝔊)).pow_left α).mul_left ((commute_dzc_dirac (𝔊 := 𝔊)).pow_left β)
  exact (LinearMap.congr_fun h.eq x).symm

/-- `∂_{z_n}^α ∂_{z_nᶜ}^β` maps `M_N(n)` into `M_{N−α−β}(n)`. -/
private theorem dd_mem_hMonDeg {N : ℤ} (α β : ℕ) {x : HPoly A (k + 1 + 1)} (hx : x ∈ hMonDeg 𝔊 N) :
    dd 𝔊 α β x ∈ hMonDeg 𝔊 (N - α - β) :=
  Submodule.mem_inf.2 ⟨dd_deg α β (Submodule.mem_inf.1 hx).1, LinearMap.mem_ker.2 (by
    rw [dirac_dd, LinearMap.mem_ker.1 (Submodule.mem_inf.1 hx).2, map_zero])⟩

private theorem dd_succ_left (α β : ℕ) (x : HPoly A (k + 1 + 1)) :
    dd 𝔊 (α + 1) β x = (W𝔊).dz L (dd 𝔊 α β x) := by
  rw [dd, dd, pow_succ', mul_assoc]; rfl

private theorem dd_succ_right (α β : ℕ) (x : HPoly A (k + 1 + 1)) :
    dd 𝔊 α (β + 1) x = (W𝔊).dzc L (dd 𝔊 α β x) := by
  have h : Commute ((W𝔊).dzc L) ((W𝔊).dz L ^ α) :=
    (show Commute ((W𝔊).dzc L) ((W𝔊).dz L) from ((W𝔊).dz_mul_dzc L L).symm).pow_right α
  rw [dd, dd, pow_succ', ← mul_assoc, ← h.eq, mul_assoc]; rfl

private theorem dd_zero (x : HPoly A (k + 1 + 1)) : dd 𝔊 0 0 x = x := by
  simp [dd]

private theorem tDirac_f (w : HPoly A (k + 1 + 1)) :
    (T𝔊).dirac ((W𝔊).witt L w) = -(W𝔊).witt L ((T𝔊).dirac w) := by
  rw [DiracWeylSystem.dirac_eq, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.sub_apply, DiracWeylSystem.restrictLast_hDirac_witt_last_apply,
    DiracWeylSystem.restrictLast_hDiracDagger_witt_last_apply, map_smul, map_sub]
  module

private theorem f_deg {d : ℤ} {x : HPoly A (k + 1 + 1)} (hx : x ∈ hPolyDeg A (k + 1 + 1) d) :
    (W𝔊).witt L x ∈ hPolyDeg A (k + 1 + 1) d := by
  simpa using deg_map (T := (W𝔊).witt L) 0 (fun a b ha hb y hy => by
    simpa using hom_le_deg ha hb (by rw [hPolyDW_witt]; exact coefOp_mem_hPolyHom _ hy)) hx

/-- **A monogenic free of `z_n`, `z_nᶜ`** is `M + 𝔣_n† M'` with `M = 𝔣_n 𝔣_n† Y`, `M' = 𝔣_n Y` in
`M_i(n − 1)`. -/
private theorem split_of_dz {i : ℕ} {Y : HPoly A (k + 1 + 1)} (hY : Y ∈ hMonDeg 𝔊 (i : ℤ))
    (hz : (W𝔊).dz L Y = 0) (hzc : (W𝔊).dzc L Y = 0) :
    (W𝔊).witt L ((W𝔊).wittDagger L Y) ∈ eucSub 𝔊 i ∧ (W𝔊).witt L Y ∈ eucSub 𝔊 i ∧
      Y = (W𝔊).witt L ((W𝔊).wittDagger L Y) + (W𝔊).wittDagger L ((W𝔊).witt L Y) := by
  obtain ⟨hD, hK⟩ := Submodule.mem_inf.1 hY
  have hT : (T𝔊).dirac Y = 0 := by
    have h := LinearMap.mem_ker.1 hK
    rw [dirac_split, dTwo, LinearMap.smul_apply, LinearMap.sub_apply, mulApply, mulApply, hz, hzc,
      map_zero, map_zero, sub_zero, smul_zero, add_zero] at h
    exact h
  refine ⟨mem_eucSub.2 ⟨f_deg (fd_deg hD), ?_, ?_, witt_last_witt_last_apply _, ?_⟩, mem_eucSub.2 ⟨f_deg hD, ?_, ?_, witt_last_witt_last_apply _, ?_⟩,
    ?_⟩
  · rw [DiracWeylSystem.dz_last_witt_last_apply, DiracWeylSystem.dz_last_wittDagger_last_apply, hz,
      map_zero, map_zero]
  · rw [DiracWeylSystem.dzc_last_witt_last_apply, DiracWeylSystem.dzc_last_wittDagger_last_apply, hzc,
      map_zero, map_zero]
  · rw [tDirac_f, tDirac_fd, hT, map_zero, neg_zero, map_zero, neg_zero]
  · rw [DiracWeylSystem.dz_last_witt_last_apply, hz, map_zero]
  · rw [DiracWeylSystem.dzc_last_witt_last_apply, hzc, map_zero]
  · rw [tDirac_f, hT, map_zero, neg_zero]
  · rw [(W𝔊).witt_last_wittDagger_last_apply', sub_add_cancel]

/-! ### Spanning -/

private theorem dd_A0 {N i α β α' β' : ℕ} (hi : i ≤ N) (hab : α + β = N - i) (hab' : α' + β' = N - i)
    (hle : α ≤ β) {m : HPoly A (k + 1 + 1)} (hm : m ∈ eucSub 𝔊 i) :
    dd 𝔊 α' β' ((cA0 k α (β - α) i)⁻¹ • eucA 𝔊 N i (β - α) m) = if α' = α then m else 0 := by
  rw [map_smul, dd_eucA (by omega) hm (by omega)]
  by_cases h : α' = α
  · subst h
    rw [ite_eq_left ⟨hab', by omega⟩, ite_eq_right (by omega), add_zero, smul_smul,
      inv_mul_cancel₀ (cA0_ne _ _ _), one_smul, ite_eq_left rfl]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), add_zero, smul_zero, ite_eq_right h]

private theorem dd_A1 {N i α β α' β' : ℕ} (hi : i ≤ N) (hab : α + β = N - i) (hab' : α' + β' = N - i)
    (hlt : α < β) {m : HPoly A (k + 1 + 1)} (hm : m ∈ eucSub 𝔊 i) :
    dd 𝔊 α' β' ((cA1 k α (β - α - 1) i)⁻¹ • eucA 𝔊 N i (β - α - 1) m) =
      if α' = α then (W𝔊).wittDagger L m else 0 := by
  rw [map_smul, dd_eucA (by omega) hm (by omega)]
  by_cases h : α' = α
  · subst h
    rw [ite_eq_right (by omega), ite_eq_left ⟨hab', by omega⟩, zero_add, smul_smul,
      inv_mul_cancel₀ (cA1_ne _ _ _), one_smul, ite_eq_left rfl]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), add_zero, smul_zero, ite_eq_right h]

private theorem dd_C1 {N i α β α' β' : ℕ} (hi : i ≤ N) (hab : α + β = N - i) (hab' : α' + β' = N - i)
    (hlt : β < α) {m : HPoly A (k + 1 + 1)} (hm : m ∈ eucSub 𝔊 i) :
    dd 𝔊 α' β' ((cC1 k β (α - β - 1) i)⁻¹ • eucC 𝔊 N i (α - β - 1) m) = if α' = α then m else 0 := by
  rw [map_smul, dd_eucC (by omega) hm (by omega)]
  by_cases h : α' = α
  · subst h
    rw [show β' = β by omega, ite_eq_left ⟨by omega, by omega⟩, ite_eq_right (by omega), add_zero,
      smul_smul, inv_mul_cancel₀ (cC1_ne _ _ _), one_smul, ite_eq_left rfl]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), add_zero, smul_zero, ite_eq_right h]

private theorem dd_C0 {N i α β α' β' : ℕ} (hi : i ≤ N) (hab : α + β = N - i) (hab' : α' + β' = N - i)
    (hle : β ≤ α) {m : HPoly A (k + 1 + 1)} (hm : m ∈ eucSub 𝔊 i) :
    dd 𝔊 α' β' ((cC0 k β (α - β) i)⁻¹ • eucC 𝔊 N i (α - β) m) =
      if α' = α then (W𝔊).wittDagger L m else 0 := by
  rw [map_smul, dd_eucC (by omega) hm (by omega)]
  by_cases h : α' = α
  · subst h
    rw [show β' = β by omega, ite_eq_right (by omega), ite_eq_left ⟨by omega, by omega⟩, zero_add,
      smul_smul, inv_mul_cancel₀ (cC0_ne _ _ _), one_smul, ite_eq_left rfl]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), add_zero, smul_zero, ite_eq_right h]

variable (𝔊) in
/-- The correction at `(α, β)`: the two summands whose top terms sit at `(α, β)`, on `m₀`, `m₁`. -/
private def cor (N i α β : ℕ) (m₀ m₁ : HPoly A (k + 1 + 1)) : HPoly A (k + 1 + 1) :=
  (if α ≤ β then (cA0 k α (β - α) i)⁻¹ • eucA 𝔊 N i (β - α) m₀
    else (cC1 k β (α - β - 1) i)⁻¹ • eucC 𝔊 N i (α - β - 1) m₀) +
  (if α < β then (cA1 k α (β - α - 1) i)⁻¹ • eucA 𝔊 N i (β - α - 1) m₁
    else (cC0 k β (α - β) i)⁻¹ • eucC 𝔊 N i (α - β) m₁)

private theorem dd_cor {N i α β α' β' : ℕ} (hi : i ≤ N) (hab : α + β = N - i)
    (hab' : α' + β' = N - i) {m₀ m₁ : HPoly A (k + 1 + 1)} (h₀ : m₀ ∈ eucSub 𝔊 i)
    (h₁ : m₁ ∈ eucSub 𝔊 i) :
    dd 𝔊 α' β' (cor 𝔊 N i α β m₀ m₁) = if α' = α then m₀ + (W𝔊).wittDagger L m₁ else 0 := by
  rw [cor, map_add]
  have e1 : dd 𝔊 α' β' (if α ≤ β then (cA0 k α (β - α) i)⁻¹ • eucA 𝔊 N i (β - α) m₀
      else (cC1 k β (α - β - 1) i)⁻¹ • eucC 𝔊 N i (α - β - 1) m₀) = if α' = α then m₀ else 0 := by
    by_cases h : α ≤ β
    · rw [ite_eq_left h]; exact dd_A0 hi hab hab' h h₀
    · rw [ite_eq_right h]; exact dd_C1 hi hab hab' (by omega) h₀
  have e2 : dd 𝔊 α' β' (if α < β then (cA1 k α (β - α - 1) i)⁻¹ • eucA 𝔊 N i (β - α - 1) m₁
      else (cC0 k β (α - β) i)⁻¹ • eucC 𝔊 N i (α - β) m₁) =
        if α' = α then (W𝔊).wittDagger L m₁ else 0 := by
    by_cases h : α < β
    · rw [ite_eq_left h]; exact dd_A1 hi hab hab' h h₁
    · rw [ite_eq_right h]; exact dd_C0 hi hab hab' (by omega) h₁
  rw [e1, e2]
  split_ifs <;> simp

private theorem cor_mem {N i α β : ℕ} (hi : i ≤ N) (hab : α + β = N - i) {m₀ m₁ : HPoly A (k + 1 + 1)}
    (h₀ : m₀ ∈ eucSub 𝔊 i) (h₁ : m₁ ∈ eucSub 𝔊 i) (U : Submodule ℂ (HPoly A (k + 1 + 1)))
    (hA : ∀ j, i + j ≤ N → ∀ m ∈ eucSub 𝔊 i, eucA 𝔊 N i j m ∈ U)
    (hC : ∀ j, i + j ≤ N → ∀ m ∈ eucSub 𝔊 i, eucC 𝔊 N i j m ∈ U) :
    cor 𝔊 N i α β m₀ m₁ ∈ U := by
  rw [cor]
  refine add_mem ?_ ?_ <;> split_ifs <;> refine Submodule.smul_mem _ _ ?_
  · exact hA _ (by omega) _ h₀
  · exact hC _ (by omega) _ h₀
  · exact hA _ (by omega) _ h₁
  · exact hC _ (by omega) _ h₁

/-- **Spanning, by the top terms**: a monogenic of degree `N` killed by every
`∂_{z_n}^α ∂_{z_nᶜ}^β` with `α + β = q` lies in any submodule containing the summands of (3). -/
private theorem mem_of_kill (N : ℕ) (U : Submodule ℂ (HPoly A (k + 1 + 1)))
    (hA : ∀ i j, i + j ≤ N → ∀ m ∈ eucSub 𝔊 i, eucA 𝔊 N i j m ∈ U)
    (hC : ∀ i j, i + j ≤ N → ∀ m ∈ eucSub 𝔊 i, eucC 𝔊 N i j m ∈ U) :
    ∀ q : ℕ, ∀ P ∈ hMonDeg 𝔊 (N : ℤ), (∀ α β, α + β = q → dd 𝔊 α β P = 0) → P ∈ U := by
  intro q
  induction q with
  | zero =>
    intro P _ hP
    rw [← dd_zero (𝔊 := 𝔊) P, hP 0 0 rfl]; exact zero_mem _
  | succ q ih =>
    intro P hP hK
    by_cases hq : N < q
    · refine ih P hP fun α β hab => ?_
      have := dd_deg (𝔊 := 𝔊) α β (Submodule.mem_inf.1 hP).1
      rwa [hPolyDeg_neg (by omega), Submodule.mem_bot] at this
    set i := N - q with hi
    have hY : ∀ α β, α + β = q → dd 𝔊 α β P ∈ hMonDeg 𝔊 (i : ℤ) := fun α β hab => by
      have := dd_mem_hMonDeg (𝔊 := 𝔊) α β hP
      rwa [show (N : ℤ) - α - β = (i : ℤ) by omega] at this
    have hs : ∀ α β, α + β = q → (W𝔊).witt L ((W𝔊).wittDagger L (dd 𝔊 α β P)) ∈ eucSub 𝔊 i ∧
        (W𝔊).witt L (dd 𝔊 α β P) ∈ eucSub 𝔊 i ∧
        dd 𝔊 α β P = (W𝔊).witt L ((W𝔊).wittDagger L (dd 𝔊 α β P)) +
          (W𝔊).wittDagger L ((W𝔊).witt L (dd 𝔊 α β P)) := fun α β hab =>
      split_of_dz (hY α β hab) (by rw [← dd_succ_left]; exact hK _ _ (by omega))
        (by rw [← dd_succ_right]; exact hK _ _ (by omega))
    set C := ∑ x ∈ Finset.antidiagonal q, cor 𝔊 N i x.1 x.2
      ((W𝔊).witt L ((W𝔊).wittDagger L (dd 𝔊 x.1 x.2 P))) ((W𝔊).witt L (dd 𝔊 x.1 x.2 P)) with hCdef
    have hCU : C ∈ U := Submodule.sum_mem _ fun x hx => cor_mem (by omega)
      (by rw [Finset.mem_antidiagonal.1 hx]; omega) (hs _ _ (Finset.mem_antidiagonal.1 hx)).1
      (hs _ _ (Finset.mem_antidiagonal.1 hx)).2.1 U (hA i) (hC i)
    have hCM : C ∈ hMonDeg 𝔊 (N : ℤ) := Submodule.sum_mem _ fun x hx => cor_mem (by omega)
      (by rw [Finset.mem_antidiagonal.1 hx]; omega) (hs _ _ (Finset.mem_antidiagonal.1 hx)).1
      (hs _ _ (Finset.mem_antidiagonal.1 hx)).2.1 _ (fun j hj m hm => eucA_mem hj hm)
      (fun j hj m hm => eucC_mem hj hm)
    have key := ih (P - C) (sub_mem hP hCM) fun α' β' hab' => by
      rw [map_sub, hCdef, map_sum, Finset.sum_congr rfl fun x hx => dd_cor (by omega)
        (by rw [Finset.mem_antidiagonal.1 hx]; omega) (by omega) (hs _ _ (Finset.mem_antidiagonal.1 hx)).1
        (hs _ _ (Finset.mem_antidiagonal.1 hx)).2.1]
      rw [Finset.sum_eq_single (α', β') (fun x hx hne => by
          rw [ite_eq_right]; intro h; apply hne
          have := Finset.mem_antidiagonal.1 hx
          ext <;> simp <;> omega)
        (fun h => absurd (Finset.mem_antidiagonal.2 hab') h), ite_eq_left rfl]
      exact sub_eq_zero.2 (hs α' β' hab').2.2
    simpa using add_mem key hCU

/-- **[BDeSLS15, Theorem 2], (3)**: `M_N(n) = ⨁_{i+j≤N} S_{N−j−i,j,i} z_nᶜ^j M_i(n − 1) ⊕
S_{N−j−i,j,i} z_n^j 𝔣_n† M_i(n − 1)`, the spanning. -/
theorem hMonDeg_eq_eucSpan (N : ℕ) :
    hMonDeg 𝔊 (N : ℤ) = ⨆ i ∈ Finset.range (N + 1), ⨆ j ∈ Finset.range (N + 1 - i),
      ((eucSub 𝔊 i).map (eucA 𝔊 N i j) ⊔ (eucSub 𝔊 i).map (eucC 𝔊 N i j)) := by
  set U := ⨆ i ∈ Finset.range (N + 1), ⨆ j ∈ Finset.range (N + 1 - i),
    ((eucSub 𝔊 i).map (eucA 𝔊 N i j) ⊔ (eucSub 𝔊 i).map (eucC 𝔊 N i j)) with hU
  have hle : ∀ i j, i + j ≤ N →
      (eucSub 𝔊 i).map (eucA 𝔊 N i j) ⊔ (eucSub 𝔊 i).map (eucC 𝔊 N i j) ≤ U := fun i j hij =>
    le_iSup₂_of_le i (Finset.mem_range.2 (by omega)) (le_iSup₂_of_le
      (f := fun j _ => (eucSub 𝔊 i).map (eucA 𝔊 N i j) ⊔ (eucSub 𝔊 i).map (eucC 𝔊 N i j)) j
        (Finset.mem_range.2 (by omega)) le_rfl)
  refine le_antisymm (fun P hP => mem_of_kill N _ (fun i j hij m hm => ?_) (fun i j hij m hm => ?_)
    (N + 1) P hP fun α β hab => ?_) (iSup₂_le fun i hi => iSup₂_le fun j hj => sup_le ?_ ?_)
  · exact hle i j hij (Submodule.mem_sup_left ⟨m, hm, rfl⟩)
  · exact hle i j hij (Submodule.mem_sup_right ⟨m, hm, rfl⟩)
  · have := dd_deg (𝔊 := 𝔊) α β (Submodule.mem_inf.1 hP).1
    rwa [hPolyDeg_neg (by omega), Submodule.mem_bot] at this
  · rintro _ ⟨m, hm, rfl⟩
    exact eucA_mem (by simp only [Finset.mem_range] at hi hj; omega) hm
  · rintro _ ⟨m, hm, rfl⟩
    exact eucC_mem (by simp only [Finset.mem_range] at hi hj; omega) hm

/-! ### Directness -/

private theorem sum_ite_single {V : Type*} [AddCommGroup V] (R j₀ : ℕ) (c : Prop) [Decidable c]
    (p : ℕ → Prop) [DecidablePred p] (f : ℕ → V) (hp : ∀ j, p j ↔ c ∧ j = j₀) (h : c → j₀ < R) :
    ∑ j ∈ Finset.range R, (if p j then f j else 0) = if c then f j₀ else 0 := by
  by_cases hc : c
  · rw [Finset.sum_eq_single j₀ (fun j _ hj => by rw [ite_eq_right]; intro h'; exact hj ((hp j).1 h').2)
      (fun h' => absurd (Finset.mem_range.2 (h hc)) h'), ite_eq_left ((hp j₀).2 ⟨hc, rfl⟩),
      ite_eq_left hc]
  · rw [ite_eq_right hc]
    exact Finset.sum_eq_zero fun j _ => by rw [ite_eq_right]; intro h'; exact hc ((hp j).1 h').1

private theorem dd_sum_A {N i : ℕ} (hi : i ≤ N) {α β : ℕ} (hab : α + β = N - i)
    (M : ℕ → HPoly A (k + 1 + 1)) (hM : ∀ j, M j ∈ eucSub 𝔊 i) :
    dd 𝔊 α β (∑ j ∈ Finset.range (N + 1 - i), eucA 𝔊 N i j (M j)) =
      (if α ≤ β then cA0 k α (β - α) i • M (β - α) else 0) +
        (if α < β then cA1 k α (β - α - 1) i • (W𝔊).wittDagger L (M (β - α - 1)) else 0) := by
  rw [map_sum, Finset.sum_congr rfl fun j hj => dd_eucA (by simp only [Finset.mem_range] at hj; omega)
    (hM j) (by omega), Finset.sum_add_distrib]
  congr 1
  · exact sum_ite_single _ _ _ _ (fun j => cA0 k α j i • M j) (fun j => by omega) (fun _ => by omega)
  · exact sum_ite_single _ _ _ _ (fun j => cA1 k α j i • (W𝔊).wittDagger L (M j)) (fun j => by omega)
      (fun _ => by omega)

private theorem dd_sum_C {N i : ℕ} (hi : i ≤ N) {α β : ℕ} (hab : α + β = N - i)
    (M : ℕ → HPoly A (k + 1 + 1)) (hM : ∀ j, M j ∈ eucSub 𝔊 i) :
    dd 𝔊 α β (∑ j ∈ Finset.range (N + 1 - i), eucC 𝔊 N i j (M j)) =
      (if β < α then cC1 k β (α - β - 1) i • M (α - β - 1) else 0) +
        (if β ≤ α then cC0 k β (α - β) i • (W𝔊).wittDagger L (M (α - β)) else 0) := by
  rw [map_sum, Finset.sum_congr rfl fun j hj => dd_eucC (by simp only [Finset.mem_range] at hj; omega)
    (hM j) (by omega), Finset.sum_add_distrib]
  congr 1
  · exact sum_ite_single _ _ _ _ (fun j => cC1 k β j i • M j) (fun j => by omega) (fun _ => by omega)
  · exact sum_ite_single _ _ _ _ (fun j => cC0 k β j i • (W𝔊).wittDagger L (M j)) (fun j => by omega)
      (fun _ => by omega)

private theorem f_ite_smul (c : Prop) [Decidable c] (a : ℂ) {m : HPoly A (k + 1 + 1)}
    (hm : m ∈ eucSub 𝔊 i) : (W𝔊).witt L (if c then a • m else 0) = 0 := by
  split_ifs
  · rw [map_smul, (mem_eucSub.1 hm).2.2.2.1, smul_zero]
  · exact map_zero _

/-- **[BDeSLS15, Theorem 2], (3)**, the directness: `∑_{i+j≤N} (S_{N−j−i,j,i} z_nᶜ^j M_{i,j} +
S_{N−j−i,j,i} z_n^j 𝔣_n† M'_{i,j}) = 0` with `M_{i,j}, M'_{i,j} ∈ M_i(n − 1)` forces all of them to
vanish. -/
theorem eucSpan_independent (N : ℕ) (M M' : ℕ → ℕ → HPoly A (k + 1 + 1))
    (hM : ∀ i j, M i j ∈ eucSub 𝔊 i) (hM' : ∀ i j, M' i j ∈ eucSub 𝔊 i)
    (h0 : ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1 - i),
      (eucA 𝔊 N i j (M i j) + eucC 𝔊 N i j (M' i j)) = 0) :
    ∀ i j, i + j ≤ N → M i j = 0 ∧ M' i j = 0 := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro j hij
  have key : ∀ α β, α + β = N - i →
      ((if α ≤ β then cA0 k α (β - α) i • M i (β - α) else 0) +
        (if β < α then cC1 k β (α - β - 1) i • M' i (α - β - 1) else 0)) +
      (W𝔊).wittDagger L ((if α < β then cA1 k α (β - α - 1) i • M i (β - α - 1) else 0) +
        (if β ≤ α then cC0 k β (α - β) i • M' i (α - β) else 0)) = 0 := by
    intro α β hab
    have h := congrArg (dd 𝔊 α β) h0
    rw [map_zero, map_sum, Finset.sum_eq_single i] at h
    · simp only [map_add, Finset.sum_add_distrib] at h
      rw [dd_sum_A (by omega) hab _ (hM i),
        dd_sum_C (by omega) hab _ (hM' i)] at h
      refine Eq.trans ?_ h
      rw [map_add, apply_ite ((W𝔊).wittDagger L), apply_ite ((W𝔊).wittDagger L), map_smul,
        map_smul, map_zero]
      abel
    · intro i' hi' hne
      rw [Finset.mem_range] at hi'
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · refine (map_sum _ _ _).trans (Finset.sum_eq_zero fun j hj => ?_)
        rw [Finset.mem_range] at hj
        obtain ⟨e1, e2⟩ := ih i' hlt j (by omega)
        rw [e1, e2, map_zero, map_zero, add_zero, map_zero]
      · refine (map_sum _ _ _).trans (Finset.sum_eq_zero fun j hj => ?_)
        rw [Finset.mem_range] at hj
        rw [map_add, dd_eucA (by omega) (hM i' j) (by omega), dd_eucC (by omega) (hM' i' j) (by omega),
          ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega)]
        simp
    · intro h'; exact absurd (Finset.mem_range.2 (by omega)) h'
  have split : ∀ α β, α + β = N - i →
      ((if α ≤ β then cA0 k α (β - α) i • M i (β - α) else 0) +
        (if β < α then cC1 k β (α - β - 1) i • M' i (α - β - 1) else 0)) = 0 ∧
      ((if α < β then cA1 k α (β - α - 1) i • M i (β - α - 1) else 0) +
        (if β ≤ α then cC0 k β (α - β) i • M' i (α - β) else 0)) = 0 := fun α β hab =>
    ((W𝔊).eq_zero_of_add_wittDagger_last
      (by rw [map_add, f_ite_smul _ _ (hM i _), f_ite_smul _ _ (hM' i _), add_zero])
      (by rw [map_add, f_ite_smul _ _ (hM i _), f_ite_smul _ _ (hM' i _), add_zero])).1 (key α β hab)
  obtain ⟨l, hl | hl⟩ := Nat.even_or_odd' (N - i - j)
  · have h1 := (split l (l + j) (by omega)).1
    have h2 := (split (l + j) l (by omega)).2
    rw [ite_eq_left (by omega), ite_eq_right (by omega), add_zero, show l + j - l = j by omega] at h1
    rw [ite_eq_right (by omega), ite_eq_left (by omega), zero_add, show l + j - l = j by omega] at h2
    exact ⟨(smul_eq_zero.1 h1).resolve_left (cA0_ne _ _ _), (smul_eq_zero.1 h2).resolve_left (cC0_ne _ _ _)⟩
  · have h1 := (split l (l + j + 1) (by omega)).2
    have h2 := (split (l + j + 1) l (by omega)).1
    rw [ite_eq_left (by omega), ite_eq_right (by omega), add_zero, show l + j + 1 - l - 1 = j by omega] at h1
    rw [ite_eq_right (by omega), ite_eq_left (by omega), zero_add, show l + j + 1 - l - 1 = j by omega] at h2
    exact ⟨(smul_eq_zero.1 h1).resolve_left (cA1_ne _ _ _), (smul_eq_zero.1 h2).resolve_left (cC1_ne _ _ _)⟩

/-! ## The lists for `N = 0, 1, 2` (p. 6) -/

/-- `S_{0,j,i} = 1`. -/
theorem sFac_zero (j i : ℕ) : sFac 𝔊 0 j i = 1 := by
  simp only [sFac, Nat.zero_mod, ite_true, Nat.zero_div, sEven, hjqPred, hjq_zero', hzMulOp_one,
    hzMulOp_zero, mul_zero]
  exact LinearMap.ext fun x => by simp

/-- `S_{1,j,i} = (j + 1) x̲ − (i + n − 1) x_n`. -/
theorem sFac_one (j i : ℕ) :
    sFac 𝔊 1 j i = ((j : ℂ) + 1) • xlOp 𝔊 - ((i : ℂ) + k + 1) • fzOp 𝔊 := by
  simp only [sFac, show 1 % 2 ≠ 0 by decide, ite_false, show 1 / 2 = 0 by decide, sOdd, hjq_zero',
    hzMulOp_one, mul_one, Nat.cast_zero, zero_add]

/-- `S_{2,0,i} = (i + n − 1)|z_n|² − |z̲|² − x_n x̲`. -/
theorem sFac_two (i : ℕ) :
    sFac 𝔊 2 0 i = hzMulOp A (((i : ℂ) + k + 1) • (X (zLastVar (k + 1)) * X (zcLastVar (k + 1))) -
      zlNormSq (k + 1)) - fzOp 𝔊 * xlOp 𝔊 := by
  have h : hjq (k + 1) 1 ((i + k : ℕ) : ℝ) ((0 : ℕ) : ℝ) = ((i : ℂ) + k + 1) •
      (X (zLastVar (k + 1)) * X (zcLastVar (k + 1))) - zlNormSq (k + 1) := by
    simp only [hjq, jacQ, Finset.Nat.antidiagonal_succ, Finset.Nat.antidiagonal_zero]
    simp [RCLike.real_smul_eq_coe_smul (K := ℂ)]
    module
  simp only [sFac, show 2 % 2 = 0 by decide, ite_true, show 2 / 2 = 1 by decide, sEven, h, hjqPred,
    hjq_zero', hzMulOp_one, mul_one]

/-- **The list for `N = 0`**: `M_0(n) = M_0(n − 1) ⊕ 𝔣_n† M_0(n − 1)`. -/
theorem eucA_eucC_zero : eucA 𝔊 0 0 0 = 1 ∧ eucC 𝔊 0 0 0 = (W𝔊).wittDagger L := by
  simp [eucA, eucC, sFac_zero, hzMulOp_one]

/-- **The list for `N = 1`**: the summands `(x̲ − (n − 1) x_n) M_0`, `(x̲ − (n − 1) x_n) 𝔣_n† M_0`,
`M_1`, `𝔣_n† M_1`, `z_nᶜ M_0`, `z_n 𝔣_n† M_0`. -/
theorem eucA_eucC_one :
    (eucA 𝔊 1 0 0 = xlOp 𝔊 - ((k : ℂ) + 1) • fzOp 𝔊 ∧
      eucC 𝔊 1 0 0 = (xlOp 𝔊 - ((k : ℂ) + 1) • fzOp 𝔊) * (W𝔊).wittDagger L) ∧
    (eucA 𝔊 1 1 0 = 1 ∧ eucC 𝔊 1 1 0 = (W𝔊).wittDagger L) ∧
    (eucA 𝔊 1 0 1 = zcOp ∧ eucC 𝔊 1 0 1 = zOp * (W𝔊).wittDagger L) := by
  simp [eucA, eucC, sFac_zero, sFac_one, hzMulOp_one]

/-- **The list for `N = 2`**, twelve summands: the factors `S_{2,0,0} = (n − 1)|z_n|² − |z̲|² −
x_n x̲`, `S_{1,0,1} = x̲ − n x_n`, `S_{1,1,0} z_nᶜ = (2x̲ − (n − 1) x_n) z_nᶜ`, `z_nᶜ²`, `z_nᶜ`, `1`,
on `M_0`, `M_1`, `M_0`, `M_0`, `M_1`, `M_2`, and the same with `z_n^j 𝔣_n†` for `z_nᶜ^j`. -/
theorem eucA_eucC_two :
    (eucA 𝔊 2 0 0 = hzMulOp A (((k : ℂ) + 1) • (X (zLastVar (k + 1)) * X (zcLastVar (k + 1))) -
        zlNormSq (k + 1)) - fzOp 𝔊 * xlOp 𝔊 ∧
      eucC 𝔊 2 0 0 = (hzMulOp A (((k : ℂ) + 1) • (X (zLastVar (k + 1)) * X (zcLastVar (k + 1))) -
        zlNormSq (k + 1)) - fzOp 𝔊 * xlOp 𝔊) * (W𝔊).wittDagger L) ∧
    (eucA 𝔊 2 1 0 = xlOp 𝔊 - ((k : ℂ) + 2) • fzOp 𝔊 ∧
      eucC 𝔊 2 1 0 = (xlOp 𝔊 - ((k : ℂ) + 2) • fzOp 𝔊) * (W𝔊).wittDagger L) ∧
    (eucA 𝔊 2 0 1 = ((2 : ℂ) • xlOp 𝔊 - ((k : ℂ) + 1) • fzOp 𝔊) * zcOp ∧
      eucC 𝔊 2 0 1 = ((2 : ℂ) • xlOp 𝔊 - ((k : ℂ) + 1) • fzOp 𝔊) * zOp * (W𝔊).wittDagger L) ∧
    (eucA 𝔊 2 2 0 = 1 ∧ eucC 𝔊 2 2 0 = (W𝔊).wittDagger L) ∧
    (eucA 𝔊 2 1 1 = zcOp ∧ eucC 𝔊 2 1 1 = zOp * (W𝔊).wittDagger L) ∧
    (eucA 𝔊 2 0 2 = hzMulOp A (X (zcLastVar (k + 1)) ^ 2) ∧
      eucC 𝔊 2 0 2 = hzMulOp A (X (zLastVar (k + 1)) ^ 2) * (W𝔊).wittDagger L) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    simp [eucA, eucC, sFac_zero, sFac_one, sFac_two, hzMulOp_one, mul_assoc] <;> ring_nf

/-! ## (7): the Fischer decomposition (2) of `M_i(n − 1)` -/

/-- A polynomial with `(E_z + E_{z†}) x = N x` has degree `N`. -/
private theorem mem_hPolyDeg_of_eigen {n : ℕ} (𝔊₀ : CliffordGens A (n + n)) {x : HPoly A n} (N : ℕ)
    (h : (hPolyDW 𝔊₀).hEuler x + (hPolyDW 𝔊₀).hEulerDagger x = (N : ℂ) • x) :
    x ∈ hPolyDeg A n N := by
  set E := (hPolyDW 𝔊₀).hEuler + (hPolyDW 𝔊₀).hEulerDagger
  have hdeg : ∀ d : ℕ, hPolyDeg A n d ≤ Module.End.eigenspace E (d : ℂ) := fun d =>
    iSup₂_le fun a _ y hy => Module.End.mem_eigenspace_iff.2 (by
      rw [LinearMap.add_apply, hEuler_hPolyDW_of_mem _ hy, hEulerDagger_hPolyDW_of_mem _ hy]
      push_cast; module)
  have hx : x ∈ ⨆ d : ℕ, hPolyDeg A n d := by
    have : x ∈ ⨆ y : ℕ × ℕ, hPolyHom A n y.1 y.2 := by rw [iSup_hPolyHom]; trivial
    refine (iSup_le fun y => ?_ : ⨆ y : ℕ × ℕ, hPolyHom A n y.1 y.2 ≤ _) this
    refine le_iSup_of_le (y.1 + y.2) ?_
    have e : hPolyHom A n y.1 y.2 = hPolyHom A n y.1 (((y.1 + y.2 : ℕ) : ℤ) - y.1) := by
      push_cast; rw [add_sub_cancel_left]
    rw [e]
    exact le_iSup₂_of_le (f := fun c _ => hPolyHom A n c (((y.1 + y.2 : ℕ) : ℤ) - c)) (y.1 : ℤ)
      (Finset.mem_Icc.2 ⟨by omega, by push_cast; omega⟩) le_rfl
  rw [iSup_split_single (fun d : ℕ => hPolyDeg A n d) N] at hx
  obtain ⟨v, hv, w, hw, rfl⟩ := Submodule.mem_sup.1 hx
  have hind : iSupIndep fun d : ℕ => Module.End.eigenspace E (d : ℂ) :=
    (Module.End.eigenspaces_iSupIndep E).comp Nat.cast_injective
  have hwE : w ∈ Module.End.eigenspace E (N : ℂ) := by
    have h1 : v + w ∈ Module.End.eigenspace E (N : ℂ) :=
      Module.End.mem_eigenspace_iff.2 (by rw [LinearMap.add_apply]; exact h)
    simpa using sub_mem h1 (hdeg N hv)
  have hw' : w ∈ ⨆ d, ⨆ (_ : d ≠ N), Module.End.eigenspace E (d : ℂ) :=
    (iSup₂_mono fun d _ => hdeg d) hw
  have := Submodule.disjoint_def.1 (hind N) w hwE hw'
  rw [this, add_zero]; exact hv

variable (𝔊) in
/-- `(d + n − 1 − r) z̲ + (c + r) z̲†`, the embedding operator of (2) for `n − 1`. -/
def psiOp (c d r : ℕ) : Module.End ℂ (HPoly A (k + 1 + 1)) :=
  ((d : ℂ) + (k + 2) - 1 - r) • (T𝔊).hz + ((c : ℂ) + r) • (T𝔊).hzDagger

local notation "R𝔊" => hPolyDW (hckRestrictGens 𝔊)

private theorem hLift_hzPolyOp_mul (v : Fin (k + 1)) (y : HPoly A (k + 1)) :
    hLift A (k + 1) (hzPolyOp A (zVarMul (Fin.castAdd (k + 1) v)) y) =
      hzMulOp A (X (zlVar (k + 1) v)) (hLift A (k + 1) y) :=
  hLift_hzPolyOp (fun p => by
    rw [zVarMul_apply, map_mul, liftZ_X_castAdd, LinearMap.mulLeft_apply]) y

private theorem hLift_hzPolyOp_mulc (v : Fin (k + 1)) (y : HPoly A (k + 1)) :
    hLift A (k + 1) (hzPolyOp A (zVarMul (Fin.natAdd (k + 1) v)) y) =
      hzMulOp A (X (zlcVar (k + 1) v)) (hLift A (k + 1) y) :=
  hLift_hzPolyOp (fun p => by
    rw [zVarMul_apply, map_mul, liftZ_X_natAdd, LinearMap.mulLeft_apply]) y

private theorem hLift_hz' (y : HPoly A (k + 1)) :
    hLift A (k + 1) ((R𝔊).hz y) = (T𝔊).hz (hLift A (k + 1) y) := by
  simp only [DiracWeylSystem.hz, LinearMap.sum_apply, map_sum, mulApply, zCoord_hPolyDW,
    hLift_hzPolyOp_mul, hPolyDW_witt, hLift_coefOp, restrictLast_zCoord_hPolyDW,
    restrictLast_witt_hPolyDW, hckRestrictGens_witt]

private theorem hLift_hzDagger' (y : HPoly A (k + 1)) :
    hLift A (k + 1) ((R𝔊).hzDagger y) = (T𝔊).hzDagger (hLift A (k + 1) y) := by
  simp only [DiracWeylSystem.hzDagger, LinearMap.sum_apply, map_sum, mulApply, zcCoord_hPolyDW,
    hLift_hzPolyOp_mulc, hPolyDW_wittDagger, hLift_coefOp, restrictLast_zcCoord_hPolyDW,
    restrictLast_wittDagger_hPolyDW, hckRestrictGens_wittDagger]

private theorem hLift_hEuler' (y : HPoly A (k + 1)) :
    hLift A (k + 1) ((R𝔊).hEuler y) = (T𝔊).hEuler (hLift A (k + 1) y) := by
  simp only [DiracWeylSystem.hEuler, LinearMap.sum_apply, map_sum, mulApply, zCoord_hPolyDW,
    hLift_hzPolyOp_mul, dz_hPolyDW, restrictLast_zCoord_hPolyDW, restrictLast_dz_hPolyDW]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hLift_hzPolyOp (T := zVarDer (Fin.castAdd (k + 1) j)) (T' := zVarDer (zlVar (k + 1) j))
    (fun p => by rw [zVarDer_apply, zVarDer_apply, pderiv_zlVar_liftZ])]

private theorem hLift_hEulerDagger' (y : HPoly A (k + 1)) :
    hLift A (k + 1) ((R𝔊).hEulerDagger y) = (T𝔊).hEulerDagger (hLift A (k + 1) y) := by
  simp only [DiracWeylSystem.hEulerDagger, LinearMap.sum_apply, map_sum, mulApply, zcCoord_hPolyDW,
    hLift_hzPolyOp_mulc, dzc_hPolyDW, restrictLast_zcCoord_hPolyDW, restrictLast_dzc_hPolyDW]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hLift_hzPolyOp (T := zVarDer (Fin.natAdd (k + 1) j)) (T' := zVarDer (zlcVar (k + 1) j))
    (fun p => by rw [zVarDer_apply, zVarDer_apply, pderiv_zlcVar_liftZ])]

private theorem hLift_dirac' (y : HPoly A (k + 1)) :
    hLift A (k + 1) ((R𝔊).dirac y) = (T𝔊).dirac (hLift A (k + 1) y) := by
  rw [DiracWeylSystem.dirac_eq, DiracWeylSystem.dirac_eq, LinearMap.smul_apply, LinearMap.sub_apply,
    map_smul, map_sub, hLift_hDirac, hLift_hDiracDagger, LinearMap.smul_apply, LinearMap.sub_apply]

private theorem f_hLift (y : HPoly A (k + 1)) :
    (W𝔊).witt L (hLift A (k + 1) y) = hLift A (k + 1) (coefOp (𝔊.witt L) y) := by
  rw [hPolyDW_witt, hLift_coefOp]

/-- The lift of a monogenic of degree `i` of the first `n − 1` pairs, killed by `𝔣_n`, lies in
`M_i(n − 1)`. -/
private theorem hLift_mem_eucSub {i : ℕ} {y : HPoly A (k + 1)}
    (hy : y ∈ hMonDeg (hckRestrictGens 𝔊) (i : ℤ)) (hf : coefOp (𝔊.witt L) y = 0) :
    hLift A (k + 1) y ∈ eucSub 𝔊 i := by
  obtain ⟨hD, hK⟩ := Submodule.mem_inf.1 hy
  refine mem_eucSub.2 ⟨?_, dz_last_hLift y, dzc_last_hLift y, by rw [f_hLift, hf, map_zero], ?_⟩
  · refine (iSup₂_le fun a _ z hz => ?_ : hPolyDeg A (k + 1) i ≤
      (hPolyDeg A (k + 1 + 1) i).comap (hLift A (k + 1))) hD
    exact le_iSup₂_of_le (f := fun c _ => hPolyHom A (k + 1 + 1) c (i - c)) a ‹_›
      le_rfl (hLift_mem_hPolyHom hz)
  · rw [← hLift_dirac', LinearMap.mem_ker.1 hK, map_zero]

/-- `M_i(n − 1)` consists of lifts. -/
private theorem exists_of_mem_eucSub {i : ℕ} {M : HPoly A (k + 1 + 1)} (hM : M ∈ eucSub 𝔊 i) :
    ∃ y ∈ hMonDeg (hckRestrictGens 𝔊) (i : ℤ), coefOp (𝔊.witt L) y = 0 ∧ hLift A (k + 1) y = M := by
  obtain ⟨hD, hz, hzc, hf, hT⟩ := mem_eucSub.1 hM
  have e : hLift A (k + 1) (hRestr A (k + 1) M) = M :=
    hLift_hRestr_of_dz_dzc (by rw [← dz_hPolyDW]; exact hz) (by rw [← dzc_hPolyDW]; exact hzc)
  refine ⟨hRestr A (k + 1) M, Submodule.mem_inf.2 ⟨mem_hPolyDeg_of_eigen (hckRestrictGens 𝔊) i ?_,
    ?_⟩, ?_, e⟩
  · refine hLift_injective ?_
    rw [map_add, hLift_hEuler', hLift_hEulerDagger', e, map_smul, e]
    have := eOne_of_mem hM
    rwa [eOne, LinearMap.add_apply] at this
  · refine LinearMap.mem_ker.2 (hLift_injective ?_)
    rw [hLift_dirac', e, hT, map_zero]
  · refine hLift_injective ?_
    rw [← f_hLift, e, hf, map_zero]

private theorem commute_lastKer_witt' (j : Fin (k + 1)) : Commute (lastKer 𝔊) (𝔊.witt j.castSucc) := by
  have hne : Fin.last (k + 1) ≠ j.castSucc := (Fin.castSucc_lt_last j).ne'
  have a1 : 𝔊.witt L * 𝔊.witt j.castSucc = -(𝔊.witt j.castSucc * 𝔊.witt L) :=
    eq_neg_of_add_eq_zero_left (𝔊.witt_anticomm _ _)
  have a2 : 𝔊.wittDagger L * 𝔊.witt j.castSucc = -(𝔊.witt j.castSucc * 𝔊.wittDagger L) := by
    refine eq_neg_of_add_eq_zero_left ?_
    rw [add_comm, 𝔊.witt_mul_wittDagger_add, ite_eq_right hne.symm]
  rw [Commute, SemiconjBy, lastKer, mul_assoc, a2, mul_neg, ← mul_assoc, a1, neg_mul, neg_neg,
    mul_assoc]

private theorem commute_lastKer_wittDagger' (j : Fin (k + 1)) :
    Commute (lastKer 𝔊) (𝔊.wittDagger j.castSucc) := by
  have hne : Fin.last (k + 1) ≠ j.castSucc := (Fin.castSucc_lt_last j).ne'
  have a1 : 𝔊.witt L * 𝔊.wittDagger j.castSucc = -(𝔊.wittDagger j.castSucc * 𝔊.witt L) := by
    refine eq_neg_of_add_eq_zero_left ?_
    rw [𝔊.witt_mul_wittDagger_add, ite_eq_right hne]
  have a2 : 𝔊.wittDagger L * 𝔊.wittDagger j.castSucc =
      -(𝔊.wittDagger j.castSucc * 𝔊.wittDagger L) :=
    eq_neg_of_add_eq_zero_left (𝔊.wittDagger_anticomm _ _)
  rw [Commute, SemiconjBy, lastKer, mul_assoc, a2, mul_neg, ← mul_assoc, a1, neg_mul, neg_neg,
    mul_assoc]

/-- `P = 𝔣_n 𝔣_n†` on the polynomials of the first `n − 1` pairs. -/
private abbrev Pk : Module.End ℂ (HPoly A (k + 1)) := coefOp (lastKer 𝔊)

private theorem P_commute_witt (j : Fin (k + 1)) : Commute (Pk (𝔊 := 𝔊)) ((R𝔊).witt j) := by
  rw [hPolyDW_witt, hckRestrictGens_witt, Commute, SemiconjBy, ← coefOp_mul, ← coefOp_mul,
    (commute_lastKer_witt' j).eq]

private theorem P_commute_wittDagger (j : Fin (k + 1)) :
    Commute (Pk (𝔊 := 𝔊)) ((R𝔊).wittDagger j) := by
  rw [hPolyDW_wittDagger, hckRestrictGens_wittDagger, Commute, SemiconjBy, ← coefOp_mul,
    ← coefOp_mul, (commute_lastKer_wittDagger' j).eq]

private theorem P_commute_poly (T : Module.End ℂ (HZPoly (k + 1))) :
    Commute (Pk (𝔊 := 𝔊)) (hzPolyOp A T) := coefOp_commute_polyOp _ _

private theorem P_commute_sum {ι : Type*} [Fintype ι] (a b : ι → Module.End ℂ (HPoly A (k + 1)))
    (ha : ∀ j, Commute (Pk (𝔊 := 𝔊)) (a j)) (hb : ∀ j, Commute (Pk (𝔊 := 𝔊)) (b j)) :
    Commute (Pk (𝔊 := 𝔊)) (∑ j, a j * b j) :=
  Commute.sum_right _ _ _ fun j _ => (ha j).mul_right (hb j)

private theorem P_commute_hz : Commute (Pk (𝔊 := 𝔊)) (R𝔊).hz :=
  P_commute_sum _ _ P_commute_witt fun j => by rw [zCoord_hPolyDW]; exact P_commute_poly _

private theorem P_commute_hzDagger : Commute (Pk (𝔊 := 𝔊)) (R𝔊).hzDagger :=
  P_commute_sum _ _ P_commute_wittDagger fun j => by rw [zcCoord_hPolyDW]; exact P_commute_poly _

private theorem P_commute_hDirac : Commute (Pk (𝔊 := 𝔊)) (R𝔊).hDirac :=
  P_commute_sum _ _ P_commute_wittDagger fun j => by rw [dz_hPolyDW]; exact P_commute_poly _

private theorem P_commute_hDiracDagger : Commute (Pk (𝔊 := 𝔊)) (R𝔊).hDiracDagger :=
  P_commute_sum _ _ P_commute_witt fun j => by rw [dzc_hPolyDW]; exact P_commute_poly _

private theorem P_commute_spinEuler : Commute (Pk (𝔊 := 𝔊)) (R𝔊).spinEuler :=
  P_commute_sum _ _ P_commute_wittDagger P_commute_witt

private theorem P_mem_hMonSpin {a b v : ℤ} {y : HPoly A (k + 1)}
    (hy : y ∈ hMonSpin (hckRestrictGens 𝔊) a b v) : Pk (𝔊 := 𝔊) y ∈ hMonSpin (hckRestrictGens 𝔊) a b v := by
  obtain ⟨hS, hD, hDd⟩ := (mem_hMonSpin _).1 hy
  obtain ⟨hH, hβ⟩ := (mem_hPolySpin _).1 hS
  refine (mem_hMonSpin _).2 ⟨(mem_hPolySpin _).2 ⟨coefOp_mem_hPolyHom _ hH, ?_⟩, ?_, ?_⟩
  · rw [← mulApply, ← P_commute_spinEuler.eq, mulApply, hβ, map_smul]
  · rw [← mulApply, ← P_commute_hDirac.eq, mulApply, hD, map_zero]
  · rw [← mulApply, ← P_commute_hDiracDagger.eq, mulApply, hDd, map_zero]

private theorem f_P (y : HPoly A (k + 1)) : coefOp (𝔊.witt L) (Pk (𝔊 := 𝔊) y) = 0 := by
  rw [← mulApply, ← coefOp_mul, witt_last_mul_lastKer, show (0 : A) = (0 : ℂ) • (1 : A) by simp,
    coefOp_smul, zero_smul, LinearMap.zero_apply]

private theorem P_of_f {y : HPoly A (k + 1)} (hy : coefOp (𝔊.witt L) y = 0) : Pk (𝔊 := 𝔊) y = y := by
  rw [Pk, lastKer, witt_last_mul_wittDagger_last, sub_eq_add_neg, coefOp_add, coefOp_neg, coefOp_one,
    LinearMap.add_apply, LinearMap.neg_apply, one_apply_eq_self, coefOp_mul, mulApply, hy, map_zero,
    neg_zero, add_zero]

private theorem f_hz' (y : HPoly A (k + 1)) :
    coefOp (𝔊.witt L) ((R𝔊).hz y) = -(R𝔊).hz (coefOp (𝔊.witt L) y) := by
  rw [← hLift_injective.eq_iff, hLift_coefOp, hLift_hz', map_neg, hLift_hz', hLift_coefOp,
    ← hPolyDW_witt]
  exact DiracWeylSystem.witt_last_restrictLast_hz_apply _ _

private theorem f_hzDagger' (y : HPoly A (k + 1)) :
    coefOp (𝔊.witt L) ((R𝔊).hzDagger y) = -(R𝔊).hzDagger (coefOp (𝔊.witt L) y) := by
  rw [← hLift_injective.eq_iff, hLift_coefOp, hLift_hzDagger', map_neg, hLift_hzDagger',
    hLift_coefOp, ← hPolyDW_witt]
  exact DiracWeylSystem.witt_last_restrictLast_hzDagger_apply _ _

private theorem hLift_psi (a b r : ℕ) (y : HPoly A (k + 1)) :
    hLift A (k + 1) (hPsiR (hckRestrictGens 𝔊) (a : ℤ) (b : ℤ) (r : ℤ) y) =
      psiOp 𝔊 a b r (hLift A (k + 1) y) := by
  rw [hPsiR, psiOp, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, map_add,
    map_smul, map_smul, hLift_hz', hLift_hzDagger', LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.smul_apply]
  push_cast
  module

private theorem P_hPsiR (a b r : ℤ) (y : HPoly A (k + 1)) :
    Pk (𝔊 := 𝔊) (hPsiR (hckRestrictGens 𝔊) a b r y) = hPsiR (hckRestrictGens 𝔊) a b r (Pk (𝔊 := 𝔊) y) := by
  rw [hPsiR, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, map_add, map_smul,
    map_smul, ← mulApply, P_commute_hz.eq, ← mulApply (Pk (𝔊 := 𝔊)), P_commute_hzDagger.eq]
  rfl

private theorem f_hPsiR (a b r : ℤ) {y : HPoly A (k + 1)} (hy : coefOp (𝔊.witt L) y = 0) :
    coefOp (𝔊.witt L) (hPsiR (hckRestrictGens 𝔊) a b r y) = 0 := by
  rw [hPsiR, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, map_add, map_smul,
    map_smul, f_hz', f_hzDagger', hy]
  simp

/-- **(7) for `M_i(n − 1)`**: the Fischer decomposition (2) for `n − 1`,
`M_i(n − 1) = ⨁_{c+d=i} ⨁_{r=0}^{n−1} M^r_{c,d}(n − 1) ⊕
⨁_{c+d=i−1} ⨁_{r=1}^{n−2} ((d + n − 1 − r) z̲ + (c + r) z̲†) M^r_{c,d}(n − 1)`, transported from
`hMonDeg_eq_r` for the first `n − 1` Witt pairs through the lift. -/
theorem eucSub_eq_fischer (i : ℕ) :
    eucSub 𝔊 i = (⨆ c ∈ Finset.range (i + 1), ⨆ r ∈ Finset.range (k + 2), brSub 𝔊 c (i - c) r) ⊔
      (⨆ c ∈ Finset.range i, ⨆ r ∈ Finset.Icc 1 k,
        (brSub 𝔊 c (i - 1 - c) r).map (psiOp 𝔊 c (i - 1 - c) r)) := by
  have h1 := (hMonDeg_eq_r (hckRestrictGens 𝔊) (i : ℤ)).1
  refine le_antisymm (fun M hM => ?_) (sup_le (iSup₂_le fun c hc => iSup₂_le fun r hr => ?_)
    (iSup₂_le fun c hc => iSup₂_le fun r hr => ?_))
  · obtain ⟨y, hy, hf, rfl⟩ := exists_of_mem_eucSub hM
    rw [← P_of_f hf]
    rw [h1] at hy
    refine Submodule.mem_comap.1
      ((sup_le ?_ ?_ : _ ≤ Submodule.comap ((hLift A (k + 1)).comp (Pk (𝔊 := 𝔊))) _) hy)
    · refine iSup₂_le fun a ha => iSup₂_le fun r hr => fun z hz => ?_
      obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le (Finset.mem_Icc.1 ha).1
      obtain ⟨r, rfl⟩ := Int.eq_ofNat_of_zero_le (Finset.mem_Icc.1 hr).1
      have ha' := (Finset.mem_Icc.1 ha).2
      have hr' := (Finset.mem_Icc.1 hr).2
      rw [show (i : ℤ) - (a : ℤ) = ((i - a : ℕ) : ℤ) by omega] at hz
      have hb := hLift_mem_brSub (P_mem_hMonSpin hz) (f_P z)
      exact Submodule.mem_sup_left (le_iSup₂_of_le (f := fun c _ =>
        ⨆ r ∈ Finset.range (k + 2), brSub 𝔊 c (i - c) r) a (Finset.mem_range.2 (by omega))
          (le_iSup₂_of_le (f := fun r _ => brSub 𝔊 a (i - a) r) r (Finset.mem_range.2 (by omega))
            le_rfl) hb)
    · refine iSup₂_le fun a ha => iSup₂_le fun r hr => ?_
      rintro _ ⟨w, hw, rfl⟩
      obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le (Finset.mem_Icc.1 ha).1
      obtain ⟨r, rfl⟩ := Int.eq_ofNat_of_zero_le (a := r) (by have := (Finset.mem_Icc.1 hr).1; omega)
      have ha' := (Finset.mem_Icc.1 ha).2
      have hr' := Finset.mem_Icc.1 hr
      rw [show (i : ℤ) - (a : ℤ) - 1 = ((i - 1 - a : ℕ) : ℤ) by omega] at hw ⊢
      rw [Submodule.mem_comap, LinearMap.comp_apply, P_hPsiR, hLift_psi]
      have hb := hLift_mem_brSub (P_mem_hMonSpin hw) (f_P w)
      exact Submodule.mem_sup_right (le_iSup₂_of_le (f := fun c _ => ⨆ r ∈ Finset.Icc 1 k,
        (brSub 𝔊 c (i - 1 - c) r).map (psiOp 𝔊 c (i - 1 - c) r)) a (Finset.mem_range.2 (by omega))
          (le_iSup₂_of_le (f := fun r _ => (brSub 𝔊 a (i - 1 - a) r).map (psiOp 𝔊 a (i - 1 - a) r))
            r (Finset.mem_Icc.2 ⟨by omega, by omega⟩) le_rfl) ⟨_, hb, rfl⟩)
  · intro M hM
    obtain ⟨x, hx, hf, rfl⟩ := exists_hLift_eq_of_mem_brSub hM
    refine hLift_mem_eucSub ?_ hf
    rw [h1]
    have hc' := Finset.mem_range.1 hc
    have hr' := Finset.mem_range.1 hr
    rw [show ((i - c : ℕ) : ℤ) = (i : ℤ) - (c : ℤ) by omega] at hx
    exact Submodule.mem_sup_left (le_iSup₂_of_le (f := fun a _ => ⨆ r ∈ Finset.Icc 0
      ((k + 1 : ℕ) : ℤ), hMonSpin (hckRestrictGens 𝔊) a ((i : ℤ) - a) (((k + 1 : ℕ) : ℤ) - r))
      (c : ℤ) (Finset.mem_Icc.2 ⟨by omega, by omega⟩) (le_iSup₂_of_le
        (f := fun r _ => hMonSpin (hckRestrictGens 𝔊) (c : ℤ) ((i : ℤ) - c) (((k + 1 : ℕ) : ℤ) - r))
        (r : ℤ) (Finset.mem_Icc.2 ⟨by omega, by omega⟩) le_rfl) hx)
  · rintro _ ⟨M, hM, rfl⟩
    obtain ⟨x, hx, hf, rfl⟩ := exists_hLift_eq_of_mem_brSub hM
    rw [← hLift_psi]
    refine hLift_mem_eucSub ?_ (f_hPsiR _ _ _ hf)
    rw [h1]
    have hc' := Finset.mem_range.1 hc
    have hr' := Finset.mem_Icc.1 hr
    rw [show ((i - 1 - c : ℕ) : ℤ) = (i : ℤ) - (c : ℤ) - 1 by omega] at hx ⊢
    exact Submodule.mem_sup_right (le_iSup₂_of_le (f := fun a _ => ⨆ r ∈ Finset.Icc 1
      (((k + 1 : ℕ) : ℤ) - 1), (hMonSpin (hckRestrictGens 𝔊) a ((i : ℤ) - a - 1)
        (((k + 1 : ℕ) : ℤ) - r)).map (hPsiR (hckRestrictGens 𝔊) a ((i : ℤ) - a - 1) r))
      (c : ℤ) (Finset.mem_Icc.2 ⟨by omega, by omega⟩) (le_iSup₂_of_le
        (f := fun r _ => (hMonSpin (hckRestrictGens 𝔊) (c : ℤ) ((i : ℤ) - c - 1)
          (((k + 1 : ℕ) : ℤ) - r)).map (hPsiR (hckRestrictGens 𝔊) (c : ℤ) ((i : ℤ) - c - 1) r))
        (r : ℤ) (Finset.mem_Icc.2 ⟨by omega, by omega⟩) le_rfl) ⟨x, hx, rfl⟩)

/-- **[BDeSLS15, (7)]**: (3) with each `M_i(n − 1)` split by the Fischer decomposition (2) for
`n − 1`. -/
theorem hMonDeg_eq_seven (N : ℕ) :
    hMonDeg 𝔊 (N : ℤ) = ⨆ i ∈ Finset.range (N + 1), ⨆ j ∈ Finset.range (N + 1 - i),
      (((⨆ c ∈ Finset.range (i + 1), ⨆ r ∈ Finset.range (k + 2), brSub 𝔊 c (i - c) r) ⊔
        (⨆ c ∈ Finset.range i, ⨆ r ∈ Finset.Icc 1 k,
          (brSub 𝔊 c (i - 1 - c) r).map (psiOp 𝔊 c (i - 1 - c) r))).map (eucA 𝔊 N i j) ⊔
      ((⨆ c ∈ Finset.range (i + 1), ⨆ r ∈ Finset.range (k + 2), brSub 𝔊 c (i - c) r) ⊔
        (⨆ c ∈ Finset.range i, ⨆ r ∈ Finset.Icc 1 k,
          (brSub 𝔊 c (i - 1 - c) r).map (psiOp 𝔊 c (i - 1 - c) r))).map (eucC 𝔊 N i j)) := by
  rw [hMonDeg_eq_eucSpan]
  simp only [eucSub_eq_fischer]

end Operators

end ClassicalAnalysis
