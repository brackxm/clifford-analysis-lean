/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Spherical.BallDirichletSobolev
public import CliffordAnalysis.Hermitian.MatrixHilbertTransform

/-!
# The matrix Sobolev scales of [ABBDeSMS14] on the unit ball, inside the matrix distributions

The ambient space of the operator calculus of [ABBDeSMS14] on the unit ball `B` of `ℝ^{2n}`
(dimension `n + 1 + n + 1`). `ClassicalAnalysis.DirichletCalculus` asks for `𝒟`, `Δ`, `σ` on the
whole space with `4𝒟² = σΔ` for every element, and the paper applies `𝒟` to `L²` functions
(`𝒟²z = 𝒟u` for `u ∈ W₂⁰`, proof of Theorem 6), so the ambient space is the space of circulant
matrix distributions on `B`, with the Sobolev scales cut out of it by the real coordinates:

* `BallDist n` — the `ℂ_{2n}`-valued distributions on the open ball, real-linear functionals on
  the test functions `𝓓(B)` with values in `ℂ ⊗ ℝ_{0,2n}` (without topology, as `CliffordDist`);
  `ballDistDeriv i` (`⟨∂ᵢT, φ⟩ = −⟨T, ∂ᵢφ⟩`), the action `valMap A` of a `ℂ`-linear map of the
  values, the left multiplications `ballDistLmul a`;
* `ballDistDiracX` (`∂_X = ∑ᵢ eᵢ∂ᵢ`), `ballDistDiracJ` (`∂_{X|} = s_J ∂_X[s̄_J · s_J] s̄_J`, the
  Dirac operator rotated by the spin element of the complex structure, as `cDiracJ`),
  `ballDistLap` (`Δ = ∑ᵢ ∂ᵢ²`) with `∂_X² = ∂_{X|}² = −Δ` (`ballDistDiracX_sq`,
  `ballDistDiracJ_sq`), and the Hermitean `∂_Z = −¼(∂_X − i∂_{X|})`, `∂_{Z†} = ¼(∂_X + i∂_{X|})`;
* `BallMatDist n` — first rows `(T₁, T₂)` of the circulant matrix distributions, with
  `𝒟 = 𝒟_{(Z,Z†)}` (`ballMatD`), `Δ = diag(Δ, Δ)` (`ballMatLap`), the swap `σ` (`ballMatSwap`)
  and **`4𝒟² = σΔ` for every matrix distribution** (`four_ballMatD_ballMatD`);
* `ballDistSobolev k` — **the scale `W₂ᵏ(B)` of `ℂ_{2n}`-valued functions**: the distributions
  every real coordinate `ℓ ∘ T` of which (`ℓ` a real-linear functional of `ℂ ⊗ ℝ_{0,2n}`) is the
  distribution of an element of `ballSobolev k` (`Spherical/BallSobolevWeak.lean`); a complex
  subspace, decreasing in `k`, stable under every `ℂ`-linear map of the values, mapped into
  `W₂^{k−1}` by every `∂ᵢ` (the weak derivatives); `ballDistSobolev_zero` — **`W₂⁰ = L²`**: every
  distribution with square-integrable coordinates (the polynomials are dense in `L²(B)`);
* `ballMatSobolev k` — **the matrix scale** `W₂ᵏ(B)` of the circulant matrix functions, pairs of
  entries in `ballDistSobolev k`; `ballMatD_mem` — **`𝒟` maps `W₂^{k+1}` into `W₂ᵏ`**,
  `ballMatLap_mem` — `Δ` maps `W₂^{k+2}` into `W₂ᵏ`;
* `SphereDist n`, `sphereDistSobolev k`, `sphereMatSobolev k` — **the trace scales
  `W₂^{k−½}(S)`** of `ℂ_{2n}`-valued and of circulant matrix functions on the sphere, as real-linear
  maps `L²(S) → ℂ ⊗ ℝ_{0,2n}` (`h ↦ ∫_S h G`) whose real coordinates are pairings with elements of
  `sphereSobolev k`;
* `ballDistTrace`, `ballMatTr` — **the trace**, coordinatewise through a real basis of
  `ℂ ⊗ ℝ_{0,2n}` (`comp_ballDistTraceFun`: every real coordinate of the trace is the trace
  `ballTrace` of the coordinate), on `W₂¹(B)` and extended to all matrix distributions along a
  complement; `ballMatTr_mem` — **it maps `W₂^{k+1}(B)` into `W₂^{k+½}(S)`**;
  `exists_ballMatTr_eq` — **onto**, with a right inverse whose coordinates are harmonic extensions
  (`exists_ballTrace_eq`);
* `exists_ballDistLap_eq`, `exists_ballMatLap_eq` — **the Dirichlet problem `ΔZ = T`, `tr Z = 0`
  in `W₂^{k+2}(B)` for `T ∈ W₂ᵏ(B)`**, coordinatewise from `exists_ballDirichlet`
  (`Spherical/BallDirichletSobolev.lean`); `ballMatLaplace_exists` — the field `laplace_exists`
  for `k ≥ 1`.

These are the ambient spaces `V`, `B` and the fields `W`, `Wb`, `D`, `Δ`, `σ`, `tr`, `W_succ_le`,
`σ_σ`, `four_D_D`, `D_mem`, `tr_mem`, `exists_tr` and, for `k ≥ 1`, `laplace_exists` of a
`DirichletCalculus` on the completed scales; the remaining operators `T`, `C`, `H` are extended
from the polynomial core of `Hermitian/BallDirichletCalculus.lean` by density
(`Hermitian/BallCompletedCalculus.lean`), and the pairing and the Dirichlet problem at `k = 0` are
in `Hermitian/BallSobolevCalculus.lean`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric MeasureTheory TopologicalSpace ClassicalAnalysis

open scoped TensorProduct Distributions

namespace CliffordAnalysis

variable {n : ℕ}

local notation "ℛ" => EuclideanCliffordAlgebra (n + 1 + n + 1)
local notation "𝔸" => ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + 1 + n + 1)
local notation "Ω" => ballOpens (n + 1 + n + 1)
local notation "𝔇" => 𝓓(ballOpens (n + 1 + n + 1), ℝ)

/-! ## `ℂ_{2n}`-valued distributions on the ball -/

variable (n) in
/-- **The `ℂ_{2n}`-valued distributions on the unit ball** of `ℝ^{2n}`: real-linear functionals on
the test functions of the ball with values in `ℂ ⊗ ℝ_{0,2n}`. -/
abbrev BallDist :=
  𝓓(ballOpens (n + 1 + n + 1), ℝ) →ₗ[ℝ] ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + 1 + n + 1)

/-- The action of a `ℂ`-linear map `A` of the values, `⟨A T, φ⟩ = A⟨T, φ⟩`. -/
def valMap (A : 𝔸 →ₗ[ℂ] 𝔸) : BallDist n →ₗ[ℂ] BallDist n where
  toFun T := A.restrictScalars ℝ ∘ₗ T
  map_add' T S := LinearMap.comp_add _ _ _
  map_smul' c T := LinearMap.ext fun φ => by simp

@[simp] theorem valMap_apply (A : 𝔸 →ₗ[ℂ] 𝔸) (T : BallDist n) (φ : 𝔇) :
    valMap A T φ = A (T φ) := rfl

private theorem valMap_comp (A B : 𝔸 →ₗ[ℂ] 𝔸) (T : BallDist n) :
    valMap A (valMap B T) = valMap (A ∘ₗ B) T := rfl

variable (n) in
/-- **The partial derivative** `⟨∂ᵢT, φ⟩ = −⟨T, ∂ᵢφ⟩`. -/
def ballDistDeriv (i : Fin (n + 1 + n + 1)) : BallDist n →ₗ[ℂ] BallDist n where
  toFun T := -(T ∘ₗ testDeriv _ i)
  map_add' T S := by rw [LinearMap.add_comp, neg_add]
  map_smul' c T := by rw [LinearMap.smul_comp, smul_neg]; rfl

@[simp] theorem ballDistDeriv_apply (i : Fin (n + 1 + n + 1)) (T : BallDist n) (φ : 𝔇) :
    ballDistDeriv n i T φ = -T (testDeriv _ i φ) := rfl

private theorem valMap_ballDistDeriv (A : 𝔸 →ₗ[ℂ] 𝔸) (i : Fin (n + 1 + n + 1)) (T : BallDist n) :
    valMap A (ballDistDeriv n i T) = ballDistDeriv n i (valMap A T) :=
  LinearMap.ext fun φ => by simp

private theorem ballDistDeriv_lmul (i : Fin (n + 1 + n + 1)) (a : 𝔸) (T : BallDist n) :
    ballDistDeriv n i (valMap (LinearMap.mulLeft ℂ a) T) =
      valMap (LinearMap.mulLeft ℂ a) (ballDistDeriv n i T) :=
  (valMap_ballDistDeriv _ _ _).symm

private theorem ballDistDeriv_comm (i j : Fin (n + 1 + n + 1)) (T : BallDist n) :
    ballDistDeriv n i (ballDistDeriv n j T) = ballDistDeriv n j (ballDistDeriv n i T) :=
  LinearMap.ext fun φ => by
    simp only [ballDistDeriv_apply, neg_neg]
    exact congrArg T (testFunction_lineDerivCLM_comm _ _ φ)

/-- The left multiplication by `a ∈ ℂ ⊗ ℝ_{0,2n}`. -/
def ballDistLmul (a : 𝔸) : BallDist n →ₗ[ℂ] BallDist n := valMap (LinearMap.mulLeft ℂ a)

private theorem ballDistLmul_mul (a b : 𝔸) (T : BallDist n) :
    ballDistLmul a (ballDistLmul b T) = ballDistLmul (a * b) T :=
  LinearMap.ext fun φ => by simp [ballDistLmul]

private theorem ballDistLmul_add (a b : 𝔸) (T : BallDist n) :
    ballDistLmul (a + b) T = ballDistLmul a T + ballDistLmul b T :=
  LinearMap.ext fun φ => by simp [ballDistLmul, add_mul]

private theorem ballDistLmul_neg_two (T : BallDist n) :
    ballDistLmul ((-2 : ℝ) • (1 : 𝔸)) T = (-2 : ℝ) • T :=
  LinearMap.ext fun φ => by
    simp only [ballDistLmul, valMap_apply, LinearMap.mulLeft_apply, LinearMap.smul_apply]
    rw [smul_mul_assoc, one_mul]

private theorem ballDistLmul_zero (T : BallDist n) : ballDistLmul (0 : 𝔸) T = 0 :=
  LinearMap.ext fun φ => by simp [ballDistLmul]

/-- The generator `eᵢ` in `ℂ ⊗ ℝ_{0,2n}`. -/
def ballGen (i : Fin (n + 1 + n + 1)) : 𝔸 :=
  (1 : ℂ) ⊗ₜ CliffordAlgebra.ι (euclideanQuadraticForm _) (standardBasisVector i)

private theorem ballGen_anticomm (i j : Fin (n + 1 + n + 1)) :
    ballGen i * ballGen j + ballGen j * ballGen i = if i = j then (-2 : ℝ) • (1 : 𝔸) else 0 := by
  simp only [ballGen, Algebra.TensorProduct.tmul_mul_tmul, mul_one, ← TensorProduct.tmul_add]
  split_ifs with h
  · subst h
    have h : CliffordAlgebra.ι (euclideanQuadraticForm (n + 1 + n + 1)) (standardBasisVector i) *
        CliffordAlgebra.ι (euclideanQuadraticForm (n + 1 + n + 1)) (standardBasisVector i) = -1 :=
      euclideanCliffordGenerator_sq i
    rw [h, show (-1 + -1 : ℛ) = (-2 : ℝ) • 1 by rw [neg_smul, two_smul, neg_add],
      TensorProduct.tmul_smul, ← Algebra.TensorProduct.one_def]
  · rw [ι_standardBasisVector_mul_comm h, neg_add_cancel, TensorProduct.tmul_zero]

/-- **The symmetric sums**: `∑ᵢⱼ eᵢeⱼ Aᵢⱼ = −∑ᵢ Aᵢᵢ` for `Aᵢⱼ = Aⱼᵢ`. -/
private theorem sum_ballDistLmul_symm (A : Fin (n + 1 + n + 1) → Fin (n + 1 + n + 1) → BallDist n)
    (hA : ∀ i j, A i j = A j i) :
    ∑ i, ∑ j, ballDistLmul (ballGen i * ballGen j) (A i j) = -∑ i, A i i := by
  set S := ∑ i, ∑ j, ballDistLmul (ballGen i * ballGen j) (A i j)
  have hS : S = ∑ i, ∑ j, ballDistLmul (ballGen j * ballGen i) (A i j) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hA]
  have h2 : S + S = (-2 : ℝ) • ∑ i, A i i := by
    conv_lhs => arg 2; rw [hS]
    rw [← Finset.sum_add_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    simp_rw [← ballDistLmul_add, ballGen_anticomm]
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [Ne.symm hj, ballDistLmul_zero]) (by simp)]
    simp only [↓reduceIte, ballDistLmul_neg_two]
  have h2' : (2 : ℝ) • S = (2 : ℝ) • -∑ i, A i i := by
    linear_combination (norm := module) h2
  exact smul_right_injective _ (by norm_num : (2 : ℝ) ≠ 0) h2'

/-! ## The Dirac operators and the Laplacian -/

variable (n) in
/-- **`∂_X = ∑ᵢ eᵢ∂ᵢ`** on `ℂ_{2n}`-valued distributions on the ball. -/
def ballDistDiracX : BallDist n →ₗ[ℂ] BallDist n :=
  ∑ i, ballDistLmul (ballGen i) ∘ₗ ballDistDeriv n i

variable (n) in
/-- **The Laplacian** `Δ = ∑ᵢ ∂ᵢ²`. -/
def ballDistLap : BallDist n →ₗ[ℂ] BallDist n := ∑ i, ballDistDeriv n i ∘ₗ ballDistDeriv n i

/-- **`∂_X² = −Δ`.** -/
theorem ballDistDiracX_sq (T : BallDist n) :
    ballDistDiracX n (ballDistDiracX n T) = -ballDistLap n T := by
  simp only [ballDistDiracX, ballDistLap, LinearMap.sum_apply,
    LinearMap.comp_apply, map_sum]
  have e : ∀ i j, ballDistLmul (ballGen i) (ballDistDeriv n i (ballDistLmul (ballGen j)
      (ballDistDeriv n j T))) = ballDistLmul (ballGen i * ballGen j)
        (ballDistDeriv n i (ballDistDeriv n j T)) := fun i j => by
    rw [ballDistLmul, ballDistLmul, ballDistDeriv_lmul, ← ballDistLmul, ← ballDistLmul,
      ballDistLmul_mul]
  simp_rw [e]
  rw [Finset.sum_comm]
  exact sum_ballDistLmul_symm _ fun i j => ballDistDeriv_comm i j T

/-- The rotation `a ↦ s a s̄` of the values by a spin element, complexified. -/
def ballDistAd (s : spinGroup (euclideanQuadraticForm (n + 1 + n + 1))) :
    BallDist n →ₗ[ℂ] BallDist n :=
  valMap ((spinAd s).baseChange ℂ)

private theorem ballDistAd_ballDistAd_star (s : spinGroup (euclideanQuadraticForm (n + 1 + n + 1)))
    (T : BallDist n) : ballDistAd s (ballDistAd (star s) T) = T := by
  rw [ballDistAd, ballDistAd, valMap_comp, ← LinearMap.baseChange_comp]
  have : spinAd s ∘ₗ spinAd (star s) = LinearMap.id := LinearMap.ext (spinAd_spinAd_star s)
  rw [this, LinearMap.baseChange_id]
  rfl

private theorem ballDistAd_ballDistLap (s : spinGroup (euclideanQuadraticForm (n + 1 + n + 1)))
    (T : BallDist n) : ballDistAd s (ballDistLap n T) = ballDistLap n (ballDistAd s T) := by
  simp only [ballDistLap, ballDistAd, LinearMap.sum_apply, LinearMap.comp_apply,
    map_sum, valMap_ballDistDeriv]

variable (n) in
/-- **`∂_{X|}`**, the Dirac operator rotated by the spin element `s_J` of the complex structure:
`∂_{X|} T = s_J ∂_X[s̄_J T s_J] s̄_J` (as `cDiracJ` on functions). -/
def ballDistDiracJ : BallDist n →ₗ[ℂ] BallDist n :=
  ballDistAd (sJSpin n) ∘ₗ ballDistDiracX n ∘ₗ ballDistAd (star (sJSpin n))

/-- **`∂_{X|}² = −Δ`.** -/
theorem ballDistDiracJ_sq (T : BallDist n) :
    ballDistDiracJ n (ballDistDiracJ n T) = -ballDistLap n T := by
  simp only [ballDistDiracJ, LinearMap.comp_apply]
  have h := ballDistAd_ballDistAd_star (star (sJSpin n))
    (ballDistDiracX n (ballDistAd (star (sJSpin n)) T))
  rw [star_star] at h
  rw [h, ballDistDiracX_sq, map_neg, ballDistAd_ballDistLap, ballDistAd_ballDistAd_star]

variable (n) in
/-- **`∂_Z = −¼(∂_X − i∂_{X|})`**. -/
def ballDistDZ : BallDist n →ₗ[ℂ] BallDist n :=
  (-(1 / 4 : ℂ)) • (ballDistDiracX n - Complex.I • ballDistDiracJ n)

variable (n) in
/-- **`∂_{Z†} = ¼(∂_X + i∂_{X|})`**. -/
def ballDistDZd : BallDist n →ₗ[ℂ] BallDist n :=
  (1 / 4 : ℂ) • (ballDistDiracX n + Complex.I • ballDistDiracJ n)

private theorem four_dZ_dZ (T : BallDist n) :
    (4 : ℂ) • (ballDistDZ n (ballDistDZ n T) + ballDistDZd n (ballDistDZd n T)) = 0 := by
  simp only [ballDistDZ, ballDistDZd, LinearMap.smul_apply, LinearMap.sub_apply,
    LinearMap.add_apply, map_smul, map_sub, map_add, ballDistDiracX_sq, ballDistDiracJ_sq]
  match_scalars <;> ring_nf
  simp only [Complex.I_sq]
  ring

private theorem four_dZ_dZd (T : BallDist n) :
    (4 : ℂ) • (ballDistDZ n (ballDistDZd n T) + ballDistDZd n (ballDistDZ n T)) =
      ballDistLap n T := by
  simp only [ballDistDZ, ballDistDZd, LinearMap.smul_apply, LinearMap.sub_apply,
    LinearMap.add_apply, map_smul, map_sub, map_add, ballDistDiracX_sq, ballDistDiracJ_sq]
  match_scalars <;> ring_nf
  simp only [Complex.I_sq]
  ring

/-! ## Circulant matrix distributions -/

variable (n) in
/-- **The circulant matrix distributions on the ball**, by their first rows. -/
abbrev BallMatDist := BallDist n × BallDist n

variable (n) in
/-- **`𝒟_{(Z,Z†)}`** on first rows: `(T₁, T₂) ↦ (∂_Z T₁ + ∂_{Z†} T₂, ∂_{Z†} T₁ + ∂_Z T₂)`. -/
def ballMatD : BallMatDist n →ₗ[ℂ] BallMatDist n :=
  LinearMap.prod (ballDistDZ n ∘ₗ LinearMap.fst ℂ _ _ + ballDistDZd n ∘ₗ LinearMap.snd ℂ _ _)
    (ballDistDZd n ∘ₗ LinearMap.fst ℂ _ _ + ballDistDZ n ∘ₗ LinearMap.snd ℂ _ _)

variable (n) in
/-- **`Δ = diag(Δ₂ₙ, Δ₂ₙ)`**. -/
def ballMatLap : BallMatDist n →ₗ[ℂ] BallMatDist n :=
  LinearMap.prodMap (ballDistLap n) (ballDistLap n)

variable (n) in
/-- **The swap** `[[T₁, T₂], [T₂, T₁]] ↦ [[T₂, T₁], [T₁, T₂]]`. -/
def ballMatSwap : BallMatDist n →ₗ[ℂ] BallMatDist n :=
  LinearMap.prod (LinearMap.snd ℂ _ _) (LinearMap.fst ℂ _ _)

theorem ballMatSwap_ballMatSwap (T : BallMatDist n) : ballMatSwap n (ballMatSwap n T) = T := rfl

/-- **`4𝒟² = σΔ`** for every circulant matrix distribution on the ball. -/
theorem four_ballMatD_ballMatD (T : BallMatDist n) :
    (4 : ℂ) • ballMatD n (ballMatD n T) = ballMatSwap n (ballMatLap n T) := by
  have h₁ := four_dZ_dZ T.1
  have h₂ := four_dZ_dZd T.2
  have h₃ := four_dZ_dZ T.2
  have h₄ := four_dZ_dZd T.1
  refine Prod.ext ?_ ?_
  · change (4 : ℂ) • (ballDistDZ n (ballDistDZ n T.1 + ballDistDZd n T.2) +
      ballDistDZd n (ballDistDZd n T.1 + ballDistDZ n T.2)) = ballDistLap n T.2
    rw [map_add, map_add]
    linear_combination (norm := module) h₁ + h₂
  · change (4 : ℂ) • (ballDistDZd n (ballDistDZ n T.1 + ballDistDZd n T.2) +
      ballDistDZ n (ballDistDZd n T.1 + ballDistDZ n T.2)) = ballDistLap n T.1
    rw [map_add, map_add]
    linear_combination (norm := module) h₃ + h₄

/-! ## The scales -/

variable (n) in
/-- **`W₂ᵏ(B)` for `ℂ_{2n}`-valued functions**: the distributions on the ball every real coordinate
`ℓ ∘ T` of which is the distribution of an element of `W₂ᵏ(B)`. -/
def ballDistSobolev (k : ℕ) : Submodule ℂ (BallDist n) where
  carrier := {T | ∀ ℓ : 𝔸 →ₗ[ℝ] ℝ, ∃ f ∈ ballSobolev (N := n + 1 + n + 1) k, ℓ ∘ₗ T = ballDist f}
  zero_mem' ℓ := ⟨0, zero_mem _, by rw [LinearMap.comp_zero, map_zero]⟩
  add_mem' {T S} hT hS ℓ := by
    obtain ⟨f, hf, e⟩ := hT ℓ
    obtain ⟨g, hg, e'⟩ := hS ℓ
    exact ⟨f + g, add_mem hf hg, by rw [LinearMap.comp_add, e, e', map_add]⟩
  smul_mem' c T hT ℓ := by
    obtain ⟨f, hf, e⟩ := hT (ℓ ∘ₗ (c • (LinearMap.id : 𝔸 →ₗ[ℂ] 𝔸)).restrictScalars ℝ)
    exact ⟨f, hf, by rw [← e]; rfl⟩

private theorem mem_ballDistSobolev {k : ℕ} {T : BallDist n} :
    T ∈ ballDistSobolev n k ↔
      ∀ ℓ : 𝔸 →ₗ[ℝ] ℝ, ∃ f ∈ ballSobolev (N := n + 1 + n + 1) k, ℓ ∘ₗ T = ballDist f :=
  Iff.rfl

/-- **The scale decreases.** -/
private theorem ballDistSobolev_succ_le (k : ℕ) : ballDistSobolev n (k + 1) ≤ ballDistSobolev n k :=
  fun _ hT ℓ => by
    obtain ⟨f, hf, e⟩ := hT ℓ
    exact ⟨f, ballSobolev_succ_le k hf, e⟩

/-- **`W₂⁰(B) = L²(B)`**: the distributions with square-integrable coordinates. -/
private theorem mem_ballDistSobolev_zero {T : BallDist n} :
    T ∈ ballDistSobolev n 0 ↔
      ∀ ℓ : 𝔸 →ₗ[ℝ] ℝ, ∃ f : BallL2 (n + 1 + n + 1), ℓ ∘ₗ T = ballDist f := by
  simp only [mem_ballDistSobolev, ballSobolev_zero_eq_top, Submodule.mem_top, true_and]

/-- The scale is stable under every `ℂ`-linear map of the values. -/
private theorem valMap_mem {k : ℕ} (A : 𝔸 →ₗ[ℂ] 𝔸) {T : BallDist n} (hT : T ∈ ballDistSobolev n k) :
    valMap A T ∈ ballDistSobolev n k := fun ℓ => by
  obtain ⟨f, hf, e⟩ := hT (ℓ ∘ₗ A.restrictScalars ℝ)
  exact ⟨f, hf, by rw [← e]; rfl⟩

/-- **The weak derivatives**: `∂ᵢ` maps `W₂^{k+1}` into `W₂ᵏ`. -/
private theorem ballDistDeriv_mem {k : ℕ} (i : Fin (n + 1 + n + 1)) {T : BallDist n}
    (hT : T ∈ ballDistSobolev n (k + 1)) : ballDistDeriv n i T ∈ ballDistSobolev n k := fun ℓ => by
  obtain ⟨f, hf, e⟩ := hT ℓ
  obtain ⟨g, hg, hfg⟩ := exists_isBallWeakDeriv hf i
  refine ⟨g, hg, ?_⟩
  rw [hfg, ← e]
  exact LinearMap.ext fun φ => by simp

private theorem ballDistDiracX_mem {k : ℕ} {T : BallDist n} (hT : T ∈ ballDistSobolev n (k + 1)) :
    ballDistDiracX n T ∈ ballDistSobolev n k := by
  simp only [ballDistDiracX, LinearMap.sum_apply, LinearMap.comp_apply]
  exact Submodule.sum_mem _ fun i _ => valMap_mem _ (ballDistDeriv_mem i hT)

private theorem ballDistDiracJ_mem {k : ℕ} {T : BallDist n} (hT : T ∈ ballDistSobolev n (k + 1)) :
    ballDistDiracJ n T ∈ ballDistSobolev n k :=
  valMap_mem _ (ballDistDiracX_mem (valMap_mem _ hT))

private theorem ballDistDZ_mem {k : ℕ} {T : BallDist n} (hT : T ∈ ballDistSobolev n (k + 1)) :
    ballDistDZ n T ∈ ballDistSobolev n k :=
  Submodule.smul_mem _ _ (Submodule.sub_mem _ (ballDistDiracX_mem hT)
    (Submodule.smul_mem _ _ (ballDistDiracJ_mem hT)))

private theorem ballDistDZd_mem {k : ℕ} {T : BallDist n} (hT : T ∈ ballDistSobolev n (k + 1)) :
    ballDistDZd n T ∈ ballDistSobolev n k :=
  Submodule.smul_mem _ _ (Submodule.add_mem _ (ballDistDiracX_mem hT)
    (Submodule.smul_mem _ _ (ballDistDiracJ_mem hT)))

/-- `Δ` maps `W₂^{k+2}` into `W₂ᵏ`. -/
private theorem ballDistLap_mem {k : ℕ} {T : BallDist n} (hT : T ∈ ballDistSobolev n (k + 2)) :
    ballDistLap n T ∈ ballDistSobolev n k := by
  simp only [ballDistLap, LinearMap.sum_apply, LinearMap.comp_apply]
  exact Submodule.sum_mem _ fun i _ => ballDistDeriv_mem i (ballDistDeriv_mem i hT)

variable (n) in
/-- **The matrix scale `W₂ᵏ(B)`** of the circulant matrix functions: both entries in `W₂ᵏ(B)`. -/
def ballMatSobolev (k : ℕ) : Submodule ℂ (BallMatDist n) :=
  (ballDistSobolev n k).prod (ballDistSobolev n k)

theorem ballMatSobolev_succ_le (k : ℕ) : ballMatSobolev n (k + 1) ≤ ballMatSobolev n k :=
  fun _ hT => ⟨ballDistSobolev_succ_le k hT.1, ballDistSobolev_succ_le k hT.2⟩

/-- **`𝒟` maps `W₂^{k+1}(B)` into `W₂ᵏ(B)`.** -/
theorem ballMatD_mem {k : ℕ} {T : BallMatDist n} (hT : T ∈ ballMatSobolev n (k + 1)) :
    ballMatD n T ∈ ballMatSobolev n k :=
  ⟨Submodule.add_mem _ (ballDistDZ_mem hT.1) (ballDistDZd_mem hT.2),
    Submodule.add_mem _ (ballDistDZd_mem hT.1) (ballDistDZ_mem hT.2)⟩

/-- `Δ` maps `W₂^{k+2}(B)` into `W₂ᵏ(B)`. -/
theorem ballMatLap_mem {k : ℕ} {T : BallMatDist n} (hT : T ∈ ballMatSobolev n (k + 2)) :
    ballMatLap n T ∈ ballMatSobolev n k :=
  ⟨ballDistLap_mem hT.1, ballDistLap_mem hT.2⟩

private theorem ballSobolev_mono {N k l : ℕ} (h : k ≤ l) :
    ballSobolev (N := N) l ≤ ballSobolev k := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact (ballSobolev_succ_le _).trans ih

theorem ballDistSobolev_mono {k l : ℕ} (h : k ≤ l) : ballDistSobolev n l ≤ ballDistSobolev n k := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact (ballDistSobolev_succ_le _).trans ih

/-! ## Real coordinates -/

local notation "𝔟" => Module.finBasis ℝ (ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + 1 + n + 1))
local notation "L2S" => Lp ℝ 2 (sphereMeasure (n + 1 + n + 1))

/-- A functional of the values in the real coordinates: `ℓ ∘ G = ∑ⱼ ℓ(bⱼ) (bⱼ* ∘ G)`. -/
private theorem comp_eq_sum_coord {M : Type*} [AddCommMonoid M] [Module ℝ M] (ℓ : 𝔸 →ₗ[ℝ] ℝ)
    (G : M →ₗ[ℝ] 𝔸) : ℓ ∘ₗ G = ∑ j, ℓ (𝔟 j) • ((𝔟).coord j ∘ₗ G) := by
  ext φ
  have h := congrArg ℓ ((𝔟).sum_repr (G φ))
  rw [map_sum] at h
  simp only [map_smul, smul_eq_mul] at h
  rw [LinearMap.comp_apply, ← h, LinearMap.sum_apply]
  simp [mul_comm]

/-- The real coordinates separate the values. -/
private theorem ext_finBasis_coord {M : Type*} [AddCommMonoid M] [Module ℝ M] {G G' : M →ₗ[ℝ] 𝔸}
    (h : ∀ j, (𝔟).coord j ∘ₗ G = (𝔟).coord j ∘ₗ G') : G = G' :=
  LinearMap.ext fun φ => (𝔟).ext_elem fun j => LinearMap.congr_fun (h j) φ

/-- The `ℂ_{2n}`-valued object with given real coordinates. -/
def coordAssemble {M : Type*} [AddCommMonoid M] [Module ℝ M]
    (g : Fin (Module.finrank ℝ 𝔸) → M →ₗ[ℝ] ℝ) : M →ₗ[ℝ] 𝔸 :=
  ∑ j, (g j).smulRight (𝔟 j)

private theorem comp_assemble {M : Type*} [AddCommMonoid M] [Module ℝ M] (ℓ : 𝔸 →ₗ[ℝ] ℝ)
    (g : Fin (Module.finrank ℝ 𝔸) → M →ₗ[ℝ] ℝ) : ℓ ∘ₗ coordAssemble g = ∑ j, ℓ (𝔟 j) • g j := by
  ext φ
  simp [coordAssemble, map_sum, mul_comm]

/-! ## The trace -/

private theorem ballSobolevSq_one_le (k : ℕ) (p : MvPolynomial (Fin (n + 1 + n + 1)) ℝ) :
    ballSobolevSq 1 p ≤ ballSobolevSq (k + 1) p := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact ih.trans (ballSobolevSq_le_succ _ p)

private theorem isBallSobolevCauchy_one {k : ℕ} {u : ℕ → MvPolynomial (Fin (n + 1 + n + 1)) ℝ}
    (hu : IsBallSobolevCauchy (k + 1) u) : IsBallSobolevCauchy 1 u := by
  intro ε hε
  obtain ⟨M, hM⟩ := hu ε hε
  exact ⟨M, fun a ha b hb => (ballSobolevSq_one_le k _).trans_lt (hM a ha b hb)⟩

/-- The traces of `W₂^{k+1}(B)` and of `W₂¹(B)` agree. -/
private theorem ballTrace_eq_zero {k : ℕ} {f : BallL2 (n + 1 + n + 1)}
    (hf : f ∈ ballSobolev (k + 1)) (hf1 : f ∈ ballSobolev 1) :
    ballTrace (by omega) k ⟨f, hf⟩ = ballTrace (by omega) 0 ⟨f, hf1⟩ := by
  obtain ⟨u, hu, hcu⟩ := id hf
  exact tendsto_nhds_unique (tendsto_ballTrace (by omega) ⟨f, hf⟩ hu hcu)
    (tendsto_ballTrace (by omega) ⟨f, hf1⟩ hu (isBallSobolevCauchy_one hcu))

/-- The real coordinates of an element of `W₂¹(B)`. -/
theorem exists_ballDistSobolev_coord {T : BallDist n} (hT : T ∈ ballDistSobolev n 1)
    (j : Fin (Module.finrank ℝ 𝔸)) :
    ∃ f ∈ ballSobolev (N := n + 1 + n + 1) 1, (𝔟).coord j ∘ₗ T = ballDist f :=
  hT _

/-- The trace of a `ℂ_{2n}`-valued element of `W₂¹(B)`, coordinatewise. -/
def ballDistTraceFun (T : ballDistSobolev n 1) : L2S →ₗ[ℝ] 𝔸 :=
  coordAssemble fun j => innerₗ L2S (ballTrace (by omega) 0
    ⟨(exists_ballDistSobolev_coord T.2 j).choose,
      (exists_ballDistSobolev_coord T.2 j).choose_spec.1⟩)

/-- **Every real coordinate of the trace is the trace of the coordinate.** -/
theorem comp_ballDistTraceFun (T : ballDistSobolev n 1) (ℓ : 𝔸 →ₗ[ℝ] ℝ)
    {f : BallL2 (n + 1 + n + 1)} (hf : f ∈ ballSobolev 1)
    (e : ℓ ∘ₗ (T : BallDist n) = ballDist f) :
    ℓ ∘ₗ ballDistTraceFun T = innerₗ L2S (ballTrace (by omega) 0 ⟨f, hf⟩) := by
  have hc := fun j => (exists_ballDistSobolev_coord T.2 j).choose_spec
  have hsum : f = ∑ j, ℓ (𝔟 j) • (exists_ballDistSobolev_coord T.2 j).choose := by
    refine ballDist_injective ?_
    rw [← e, comp_eq_sum_coord ℓ (T : BallDist n), map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul]; exact congrArg (ℓ (𝔟 j) • ·) (hc j).2
  have htr : (⟨f, hf⟩ : ballSobolev (N := n + 1 + n + 1) 1) =
      ∑ j, ℓ (𝔟 j) • ⟨(exists_ballDistSobolev_coord T.2 j).choose, (hc j).1⟩ :=
    Subtype.ext (by simpa using hsum)
  have h1 := congrArg (fun x => innerₗ L2S (ballTrace (N := n + 1 + n + 1) (by omega) 0 x)) htr
  simp only [map_sum, LinearMap.map_smul] at h1
  rw [ballDistTraceFun, comp_assemble]
  exact h1.symm

variable (n) in
/-- **`ℂ_{2n}`-valued functions on the sphere**, as real-linear maps `L²(S) → ℂ ⊗ ℝ_{0,2n}`
(`h ↦ ∫_S h G`). -/
abbrev SphereDist :=
  Lp ℝ 2 (sphereMeasure (n + 1 + n + 1)) →ₗ[ℝ] ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + 1 + n + 1)

variable (n) in
/-- **`W₂^{k−½}(S)` for `ℂ_{2n}`-valued functions on the sphere**: every real coordinate is the
pairing with an element of `sphereSobolev k`. -/
def sphereDistSobolev (k : ℕ) : Submodule ℂ (SphereDist n) where
  carrier := {G | ∀ ℓ : 𝔸 →ₗ[ℝ] ℝ, ∃ g ∈ sphereSobolev (n + 1 + n + 1) k, ℓ ∘ₗ G = innerₗ L2S g}
  zero_mem' ℓ := ⟨0, zero_mem _, by rw [LinearMap.comp_zero, map_zero]⟩
  add_mem' {G G'} hG hG' ℓ := by
    obtain ⟨g, hg, e⟩ := hG ℓ
    obtain ⟨g', hg', e'⟩ := hG' ℓ
    exact ⟨g + g', add_mem hg hg', by rw [LinearMap.comp_add, e, e', map_add]⟩
  smul_mem' c G hG ℓ := by
    obtain ⟨g, hg, e⟩ := hG (ℓ ∘ₗ (c • (LinearMap.id : 𝔸 →ₗ[ℂ] 𝔸)).restrictScalars ℝ)
    exact ⟨g, hg, by rw [← e]; rfl⟩

/-- The coordinatewise trace is additive. -/
theorem ballDistTraceFun_add (T S : ballDistSobolev n 1) :
    ballDistTraceFun (T + S) = ballDistTraceFun T + ballDistTraceFun S := by
  refine ext_finBasis_coord fun j => ?_
  obtain ⟨f, hf, e⟩ := T.2 ((𝔟).coord j)
  obtain ⟨g, hg, e'⟩ := S.2 ((𝔟).coord j)
  have eTS : (𝔟).coord j ∘ₗ ((T + S : ballDistSobolev n 1) : BallDist n) = ballDist (f + g) := by
    rw [Submodule.coe_add, LinearMap.comp_add, e, e', map_add]
  have hx : (⟨f + g, add_mem hf hg⟩ : ballSobolev (N := n + 1 + n + 1) 1) = ⟨f, hf⟩ + ⟨g, hg⟩ :=
    Subtype.ext (by simp)
  have h0 : (0 : ℕ) < n + 1 + n + 1 := by omega
  have key : innerₗ L2S (ballTrace h0 0 ⟨f + g, add_mem hf hg⟩) =
      innerₗ L2S (ballTrace h0 0 ⟨f, hf⟩) + innerₗ L2S (ballTrace h0 0 ⟨g, hg⟩) :=
    (congrArg (fun x => innerₗ L2S (ballTrace h0 0 x)) hx).trans (by
      rw [(ballTrace h0 0).map_add, (innerₗ L2S).map_add])
  have h1 := comp_ballDistTraceFun T _ hf e
  have h2 := comp_ballDistTraceFun S _ hg e'
  have h3 := comp_ballDistTraceFun (T + S) _ (add_mem hf hg) eTS
  calc (𝔟).coord j ∘ₗ ballDistTraceFun (T + S)
      = innerₗ L2S (ballTrace h0 0 ⟨f + g, add_mem hf hg⟩) := h3
    _ = innerₗ L2S (ballTrace h0 0 ⟨f, hf⟩) + innerₗ L2S (ballTrace h0 0 ⟨g, hg⟩) := key
    _ = (𝔟).coord j ∘ₗ ballDistTraceFun T + (𝔟).coord j ∘ₗ ballDistTraceFun S :=
      congrArg₂ (· + ·) h1.symm h2.symm
    _ = (𝔟).coord j ∘ₗ (ballDistTraceFun T + ballDistTraceFun S) := (LinearMap.comp_add _ _ _).symm

/-- The coordinatewise trace is complex-homogeneous. -/
theorem ballDistTraceFun_smul (c : ℂ) (T : ballDistSobolev n 1) :
    ballDistTraceFun (c • T) = c • ballDistTraceFun T := by
  refine ext_finBasis_coord fun j => ?_
  obtain ⟨f, hf, e⟩ := T.2 ((𝔟).coord j ∘ₗ (c • (LinearMap.id : 𝔸 →ₗ[ℂ] 𝔸)).restrictScalars ℝ)
  rw [comp_ballDistTraceFun (c • T) _ hf (by rw [← e]; rfl)]
  exact (comp_ballDistTraceFun T _ hf e).symm

variable (n) in
/-- **The trace `W₂¹(B) → L²(S)`** of `ℂ_{2n}`-valued functions, coordinatewise. -/
def ballDistTrace : ballDistSobolev n 1 →ₗ[ℂ] SphereDist n where
  toFun := ballDistTraceFun
  map_add' := ballDistTraceFun_add
  map_smul' := ballDistTraceFun_smul

theorem ballDistTrace_apply (T : ballDistSobolev n 1) : ballDistTrace n T = ballDistTraceFun T :=
  rfl

/-- **The trace of `W₂^{k+1}(B)` lies in `W₂^{k+½}(S)`.** -/
private theorem ballDistTrace_mem {k : ℕ} {T : BallDist n} (hT : T ∈ ballDistSobolev n (k + 1)) :
    ballDistTrace n ⟨T, ballDistSobolev_mono (Nat.le_add_left 1 k) hT⟩ ∈
      sphereDistSobolev n (k + 1) := fun ℓ => by
  obtain ⟨f, hf, e⟩ := hT ℓ
  have hf1 : f ∈ ballSobolev 1 := ballSobolev_mono (Nat.le_add_left 1 k) hf
  exact ⟨_, ballTrace_mem_sphereSobolev (by omega) k ⟨f, hf⟩, by
    rw [ballTrace_eq_zero hf hf1, ballDistTrace_apply]; exact comp_ballDistTraceFun ⟨T, _⟩ ℓ hf1 e⟩

/-- **The trace of `W₂^{k+1}(B)` is onto `W₂^{k+½}(S)`**, with a right inverse whose coordinates
are harmonic extensions. -/
private theorem exists_ballDistTrace_eq {k : ℕ} {G : SphereDist n} (hG : G ∈ sphereDistSobolev n (k + 1)) :
    ∃ (T : BallDist n) (hT : T ∈ ballDistSobolev n (k + 1)),
      ballDistTrace n ⟨T, ballDistSobolev_mono (Nat.le_add_left 1 k) hT⟩ = G := by
  choose g hg e using fun j => hG ((𝔟).coord j)
  choose F hF using fun j => exists_ballTrace_eq (by omega) k (hg j)
  have hcomp : ∀ ℓ : 𝔸 →ₗ[ℝ] ℝ,
      ℓ ∘ₗ coordAssemble (fun j => ballDist (F j : BallL2 (n + 1 + n + 1))) =
      ballDist (∑ j, ℓ (𝔟 j) • (F j : BallL2 (n + 1 + n + 1))) := fun ℓ => by
    rw [comp_assemble, map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul]
  have hmem : ∀ ℓ : 𝔸 →ₗ[ℝ] ℝ,
      ∑ j, ℓ (𝔟 j) • (F j : BallL2 (n + 1 + n + 1)) ∈ ballSobolev (k + 1) := fun ℓ =>
    Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (F j).2
  refine ⟨coordAssemble fun j => ballDist (F j : BallL2 (n + 1 + n + 1)),
    fun ℓ => ⟨_, hmem ℓ, hcomp ℓ⟩, ext_finBasis_coord fun j => ?_⟩
  have hmem1 := ballSobolev_mono (Nat.le_add_left 1 k) (hmem ((𝔟).coord j))
  rw [ballDistTrace_apply]
  rw [comp_ballDistTraceFun _ _ hmem1 (hcomp _), ← ballTrace_eq_zero (hmem _) hmem1,
    comp_eq_sum_coord ((𝔟).coord j) G]
  have : (⟨_, hmem ((𝔟).coord j)⟩ : ballSobolev (N := n + 1 + n + 1) (k + 1)) =
      ∑ i, (𝔟).coord j (𝔟 i) • F i := Subtype.ext (by simp [Finsupp.single_apply])
  rw [this, map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, map_smul, hF i, e i]

/-! ## The matrix trace -/

variable (n) in
/-- First rows of the circulant matrix functions on the sphere. -/
abbrev SphereMatDist := SphereDist n × SphereDist n

variable (n) in
/-- **The matrix trace scale** `W₂^{k−½}(S)`: both entries in `sphereDistSobolev k`. -/
def sphereMatSobolev (k : ℕ) : Submodule ℂ (SphereMatDist n) :=
  (sphereDistSobolev n k).prod (sphereDistSobolev n k)

/-- The trace on `W₂¹(B)`, entrywise. -/
def ballMatTrOn : ballMatSobolev n 1 →ₗ[ℂ] SphereMatDist n :=
  LinearMap.prod
    (ballDistTrace n ∘ₗ LinearMap.codRestrict _ (LinearMap.fst ℂ _ _ ∘ₗ Submodule.subtype _)
      fun x => x.2.1)
    (ballDistTrace n ∘ₗ LinearMap.codRestrict _ (LinearMap.snd ℂ _ _ ∘ₗ Submodule.subtype _)
      fun x => x.2.2)

variable (n) in
/-- **The trace `tr_{∂B}` of circulant matrix functions**: entrywise on `W₂¹(B)`, extended to all
matrix distributions along a complement of `W₂¹(B)` (only its values on `W₂¹(B)` enter the
calculus). -/
def ballMatTr : BallMatDist n →ₗ[ℂ] SphereMatDist n :=
  ballMatTrOn ∘ₗ (ballMatSobolev n 1).projectionOnto _
    (Submodule.exists_isCompl (ballMatSobolev n 1)).choose_spec

theorem ballMatTr_of_mem {T : BallMatDist n} (hT : T ∈ ballMatSobolev n 1) :
    ballMatTr n T = (ballDistTrace n ⟨T.1, hT.1⟩, ballDistTrace n ⟨T.2, hT.2⟩) := by
  rw [ballMatTr, LinearMap.comp_apply, Submodule.projectionOnto_apply_of_mem_left _ hT]
  rfl

/-- **The trace maps `W₂^{k+1}(B)` into `W₂^{k+½}(S)`.** -/
theorem ballMatTr_mem {k : ℕ} {T : BallMatDist n} (hT : T ∈ ballMatSobolev n (k + 1)) :
    ballMatTr n T ∈ sphereMatSobolev n (k + 1) := by
  rw [ballMatTr_of_mem ⟨ballDistSobolev_mono (Nat.le_add_left 1 k) hT.1,
    ballDistSobolev_mono (Nat.le_add_left 1 k) hT.2⟩]
  exact ⟨ballDistTrace_mem hT.1, ballDistTrace_mem hT.2⟩

/-- **The trace is onto `W₂^{k+½}(S)`**, `k ≥ 0`. -/
theorem exists_ballMatTr_eq {k : ℕ} {G : SphereMatDist n} (hG : G ∈ sphereMatSobolev n (k + 1)) :
    ∃ T ∈ ballMatSobolev n (k + 1), ballMatTr n T = G := by
  obtain ⟨T₁, h₁, e₁⟩ := exists_ballDistTrace_eq hG.1
  obtain ⟨T₂, h₂, e₂⟩ := exists_ballDistTrace_eq hG.2
  refine ⟨(T₁, T₂), ⟨h₁, h₂⟩, ?_⟩
  rw [ballMatTr_of_mem ⟨ballDistSobolev_mono (Nat.le_add_left 1 k) h₁,
    ballDistSobolev_mono (Nat.le_add_left 1 k) h₂⟩]
  exact Prod.ext e₁ e₂

/-! ## The Dirichlet problem for `Δ` -/

theorem ballDistLap_apply_eq (T : BallDist n) (φ : 𝔇) :
    ballDistLap n T φ = T (testLap _ φ) := by
  simp [ballDistLap, testLap, LinearMap.sum_apply, map_sum]

/-- **The Dirichlet problem for `Δ` on `ℂ_{2n}`-valued distributions**: for `T ∈ W₂ᵏ(B)` there is
`Z ∈ W₂^{k+2}(B)` with trace `0` and `ΔZ = T`, coordinatewise (`exists_ballDirichlet`). -/
theorem exists_ballDistLap_eq {k : ℕ} {T : BallDist n} (hT : T ∈ ballDistSobolev n k) :
    ∃ (Z : BallDist n) (hZ : Z ∈ ballDistSobolev n (k + 2)),
      ballDistTrace n ⟨Z, ballDistSobolev_mono (by omega) hZ⟩ = 0 ∧ ballDistLap n Z = T := by
  choose f hf e using fun j => hT ((𝔟).coord j)
  choose z hz htr hΔ using fun j => exists_ballDirichlet (N := n + 1 + n + 1) (by omega) (hf j)
  have hcomp : ∀ ℓ : 𝔸 →ₗ[ℝ] ℝ,
      ℓ ∘ₗ coordAssemble (fun j => ballDist (z j)) = ballDist (∑ j, ℓ (𝔟 j) • z j) := fun ℓ => by
    rw [comp_assemble, map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul]
  have hmem : ∀ ℓ : 𝔸 →ₗ[ℝ] ℝ, ∑ j, ℓ (𝔟 j) • z j ∈ ballSobolev (k + 2) := fun ℓ =>
    Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hz j)
  have hcoord : ∀ j, (𝔟).coord j ∘ₗ coordAssemble (fun j => ballDist (z j)) = ballDist (z j) :=
    fun j => by rw [hcomp]; congr 1; simp [Finsupp.single_apply]
  refine ⟨coordAssemble fun j => ballDist (z j), fun ℓ => ⟨_, hmem ℓ, hcomp ℓ⟩, ?_, ?_⟩
  · refine ext_finBasis_coord fun j => ?_
    have hz1 : z j ∈ ballSobolev 1 := ballSobolev_mono (by omega) (hz j)
    rw [ballDistTrace_apply, comp_ballDistTraceFun _ _ hz1 (hcoord j), htr j hz1, map_zero,
      LinearMap.comp_zero]
  · refine ext_finBasis_coord fun j => LinearMap.ext fun φ => ?_
    rw [LinearMap.comp_apply, ballDistLap_apply_eq, ← LinearMap.comp_apply ((𝔟).coord j), hcoord j,
      LinearMap.comp_apply, ← LinearMap.comp_apply (ballDist (z j)), ← hΔ j, ← e j]
    rfl

/-- **The Dirichlet problem for `Δ` on circulant matrix distributions**, both entries. -/
theorem exists_ballMatLap_eq {k : ℕ} {T : BallMatDist n} (hT : T ∈ ballMatSobolev n k) :
    ∃ Z ∈ ballMatSobolev n (k + 2), ballMatTr n Z = 0 ∧ ballMatLap n Z = T := by
  obtain ⟨Z₁, h₁, t₁, l₁⟩ := exists_ballDistLap_eq hT.1
  obtain ⟨Z₂, h₂, t₂, l₂⟩ := exists_ballDistLap_eq hT.2
  refine ⟨(Z₁, Z₂), ⟨h₁, h₂⟩, ?_, Prod.ext l₁ l₂⟩
  rw [ballMatTr_of_mem ⟨ballDistSobolev_mono (by omega) h₁, ballDistSobolev_mono (by omega) h₂⟩]
  exact Prod.ext t₁ t₂

/-- **The field `laplace_exists` of `DirichletCalculus` for `k ≥ 1`**: for `u ∈ W₂^{k+1}(B)` there
is `z ∈ W₂^{k+2}(B)` with `tr z = 0` and `Δz = 4σ𝒟u`. -/
theorem ballMatLaplace_exists {k : ℕ} {u : BallMatDist n} (hu : u ∈ ballMatSobolev n (k + 1)) :
    ∃ z ∈ ballMatSobolev n (k + 1 + 1), ballMatTr n z = 0 ∧
      ballMatLap n z = (4 : ℂ) • ballMatSwap n (ballMatD n u) := by
  have hD := ballMatD_mem hu
  exact exists_ballMatLap_eq (Submodule.smul_mem _ _
    ⟨hD.2, hD.1⟩)

end CliffordAnalysis
