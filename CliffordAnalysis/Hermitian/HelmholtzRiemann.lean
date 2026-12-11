/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hermitian.DirichletTypeProblems
public import ClassicalAnalysis.Operator.RiemannOperatorCalculus

/-!
# The Hermitean Helmholtz equation: the perturbed Hermitean Dirac matrix operator

The concrete operators of R. Abreu Blaya, J. Bory Reyes, F. Brackx, H. De Schepper and F. Sommen,
*Boundary value problems associated to a Hermitian Helmholtz equation* [ABBDeSS12b], §§3–4, whose
boundary value calculus is `ClassicalAnalysis/Operator/RiemannOperatorCalculus.lean`. On
`ℂ_{2n}`-valued distributions on `ℝ^{2n}` (dimension `n + n`), for real `k` with
`K = −¼(k − ik)`, `K† = −¼(k + ik)`:

* `helmholtzD` — `Δ + k²`, and its factorizations
  `Δ + k² = 4[(∂_Z + K)(∂_{Z†} + K†) + (∂_{Z†} − K†)(∂_Z − K)] = −(∂_X + k)(∂_X − k)
  = −(∂_{X|} + k)(∂_{X|} − k)` (`helmholtzD_eq_hermitean`, `helmholtzD_eq_dirac`,
  `helmholtzD_eq_twisted`);
* `hermMatKD`, `hermMatKDaggerD` — the constant circulant matrices `𝒦 = [[K, −K†], [−K†, K]]` and
  `𝒦†`, `𝒦` injective for `k ≠ 0`; `hermMatDiracKD` — the perturbed Hermitean Dirac matrix operator
  `𝒟^𝒦 = 𝒟 + 𝒦`, with `4𝒟^𝒦(𝒟^𝒦)† = 4(𝒟^𝒦)†𝒟^𝒦 = Δ + k²` (`four_hermMatDiracKD_dagger`);
* for any fundamental solution `θ` of `Δ + k²`: `E_k = −(∂_X − k)θ`, `E|_k = −(∂_{X|} − k)θ`
  (`helmE`, `helmEJ`) solve `(∂_X + k)E_k = δ`, `(∂_{X|} + k)E|_k = δ`; `𝓔_K = −(E_k + iE|_k)
  = 4(∂_{Z†} + K†)θ`, `𝓔*_K = E_k − iE|_k = 4(∂_Z − K)θ` (`helmKernelD`, `helmKernelStarD`) and
  `𝒟^𝒦 𝓔_K = δ` (`hermMatDiracKD_helmKernelD`); at `k = 0` the kernels of the Hermitean case;
* the component systems of Definitions 3–4, on distributions and on smooth functions
  (`hermMatDiracKD_eq_zero_iff`, `isHelmholtzHMonogenicAt_iff`);
* Proposition 4 from Rellich's lemma (`hermMatDiracKD_liouville`);
* the printed form of `𝓔_K − 𝓔` refuted (`helmKernelD_sub_printed`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set ClassicalAnalysis

open scoped TensorProduct

namespace CliffordAnalysis

/-- `‖(−1)^{n(n+1)/2}(2i)ⁿ‖ = 2ⁿ ≥ 1`, the bound Theorem 9 of [ABBDeSS12b] uses. -/
theorem one_le_norm_hermConst (n : ℕ) : 1 ≤ ‖hermConst n‖ := by
  rw [norm_hermConst]; exact one_le_pow₀ one_le_two

/-! ## Distributions -/

section Distributions

variable (n : ℕ)

local notation "𝒟'" => CliffordDist (n + n)

/-- **The Helmholtz operator** `Δ + k²` on distributions. -/
def helmholtzD (k : ℝ) : 𝒟' →ₗ[ℂ] 𝒟' := lapD + ((k : ℂ) ^ 2) • LinearMap.id

/-- **`𝒦 = [[K, −K†], [−K†, K]]`** [ABBDeSS12b, (6)], acting on first rows. -/
def hermMatKD (k : ℝ) : (𝒟' × 𝒟') →ₗ[ℂ] (𝒟' × 𝒟') :=
  LinearMap.prod (helmholtzK k • LinearMap.fst ℂ _ _ - helmholtzKDagger k • LinearMap.snd ℂ _ _)
    (-(helmholtzKDagger k • LinearMap.fst ℂ _ _) + helmholtzK k • LinearMap.snd ℂ _ _)

/-- **`𝒦† = [[K†, −K], [−K, K†]]`** [ABBDeSS12b, (6)]. -/
def hermMatKDaggerD (k : ℝ) : (𝒟' × 𝒟') →ₗ[ℂ] (𝒟' × 𝒟') :=
  LinearMap.prod (helmholtzKDagger k • LinearMap.fst ℂ _ _ - helmholtzK k • LinearMap.snd ℂ _ _)
    (-(helmholtzK k • LinearMap.fst ℂ _ _) + helmholtzKDagger k • LinearMap.snd ℂ _ _)

/-- **The perturbed Hermitean Dirac matrix operator** `𝒟^𝒦 = 𝒟_{(Z,Z†)} + 𝒦` [ABBDeSS12b, §3]. -/
def hermMatDiracKD (k : ℝ) : (𝒟' × 𝒟') →ₗ[ℂ] (𝒟' × 𝒟') := hermMatDiracD n + hermMatKD n k

/-- **Its conjugate** `(𝒟^𝒦)† = (𝒟_{(Z,Z†)})† + 𝒦†`. -/
def hermMatDiracKDaggerD (k : ℝ) : (𝒟' × 𝒟') →ₗ[ℂ] (𝒟' × 𝒟') :=
  hermMatDiracDaggerD n + hermMatKDaggerD n k

/-- **The matricial Helmholtz operator** `Δ + k² 𝟏₀ = diag(Δ₂ₙ + k², Δ₂ₙ + k²)`. -/
def hermMatHelmholtzD (k : ℝ) : (𝒟' × 𝒟') →ₗ[ℂ] (𝒟' × 𝒟') :=
  LinearMap.prodMap (helmholtzD n k) (helmholtzD n k)

variable {n}

theorem helmholtzD_apply (k : ℝ) (T : 𝒟') : helmholtzD n k T = lapD T + ((k : ℂ) ^ 2) • T := rfl

@[simp] theorem hermMatKD_apply (k : ℝ) (T : 𝒟' × 𝒟') :
    hermMatKD n k T = (helmholtzK k • T.1 - helmholtzKDagger k • T.2,
      -(helmholtzKDagger k • T.1) + helmholtzK k • T.2) := rfl

@[simp] theorem hermMatKDaggerD_apply (k : ℝ) (T : 𝒟' × 𝒟') :
    hermMatKDaggerD n k T = (helmholtzKDagger k • T.1 - helmholtzK k • T.2,
      -(helmholtzK k • T.1) + helmholtzKDagger k • T.2) := rfl

private theorem hermMatDiracKD_apply (k : ℝ) (T : 𝒟' × 𝒟') :
    hermMatDiracKD n k T =
      ((hDiracZD n T.1 + helmholtzK k • T.1) + (hDiracZDaggerD n T.2 - helmholtzKDagger k • T.2),
        (hDiracZDaggerD n T.1 - helmholtzKDagger k • T.1) + (hDiracZD n T.2 + helmholtzK k • T.2)) := by
  simp only [hermMatDiracKD, LinearMap.add_apply, hermMatDiracD_apply, hermMatKD_apply,
    Prod.mk_add_mk, Prod.mk.injEq]
  constructor <;> abel

private theorem hermMatDiracKDaggerD_apply (k : ℝ) (T : 𝒟' × 𝒟') :
    hermMatDiracKDaggerD n k T =
      ((hDiracZDaggerD n T.1 + helmholtzKDagger k • T.1) + (hDiracZD n T.2 - helmholtzK k • T.2),
        (hDiracZD n T.1 - helmholtzK k • T.1) + (hDiracZDaggerD n T.2 + helmholtzKDagger k • T.2)) := by
  simp only [hermMatDiracKDaggerD, LinearMap.add_apply, hermMatDiracDaggerD_apply,
    hermMatKDaggerD_apply, Prod.mk_add_mk, Prod.mk.injEq]
  constructor <;> abel

@[simp] theorem hermMatHelmholtzD_apply (k : ℝ) (T : 𝒟' × 𝒟') :
    hermMatHelmholtzD n k T = (helmholtzD n k T.1, helmholtzD n k T.2) := rfl

/-- `𝒦†` is the componentwise complex conjugate of `𝒦`. -/
theorem hermMatKDaggerD_eq_conj (k : ℝ) (T : 𝒟' × 𝒟') :
    hermMatKDaggerD n k T = ((starRingEnd ℂ) (helmholtzK k) • T.1 -
        (starRingEnd ℂ) (helmholtzKDagger k) • T.2,
      -((starRingEnd ℂ) (helmholtzKDagger k) • T.1) + (starRingEnd ℂ) (helmholtzK k) • T.2) := by
  have e : (starRingEnd ℂ) (helmholtzKDagger k) = helmholtzK k := by
    rw [helmholtzKDagger_eq_conj, Complex.conj_conj]
  rw [← helmholtzKDagger_eq_conj, e]
  exact hermMatKDaggerD_apply k T

/-- `𝒦` is injective for `k ≠ 0` (`det 𝒦 = K² − K†² ≠ 0`). -/
theorem hermMatKD_eq_zero {k : ℝ} (hk : k ≠ 0) {T : 𝒟' × 𝒟'} (h : hermMatKD n k T = 0) :
    T = 0 := by
  rw [hermMatKD_apply, Prod.mk_eq_zero] at h
  obtain ⟨h1, h2⟩ := h
  have hd := helmholtzK_sq_sub_ne_zero hk
  have e1 : (helmholtzK k ^ 2 - helmholtzKDagger k ^ 2) • T.1 = 0 := by
    linear_combination (norm := module) helmholtzK k • h1 + helmholtzKDagger k • h2
  have e2 : (helmholtzK k ^ 2 - helmholtzKDagger k ^ 2) • T.2 = 0 := by
    linear_combination (norm := module) helmholtzKDagger k • h1 + helmholtzK k • h2
  exact Prod.ext ((smul_eq_zero_iff_right hd).1 e1) ((smul_eq_zero_iff_right hd).1 e2)

/-! ### The factorizations ([ABBDeSS12b, §3]) -/

/-- **[ABBDeSS12b, §3, p. 8]**:
`Δ + k² = 4[(∂_Z + K)(∂_{Z†} + K†) + (∂_{Z†} − K†)(∂_Z − K)]`. -/
theorem helmholtzD_eq_hermitean (k : ℝ) (T : 𝒟') :
    helmholtzD n k T = (4 : ℂ) • ((hDiracZD n (hDiracZDaggerD n T + helmholtzKDagger k • T) +
        helmholtzK k • (hDiracZDaggerD n T + helmholtzKDagger k • T)) +
      (hDiracZDaggerD n (hDiracZD n T - helmholtzK k • T) -
        helmholtzKDagger k • (hDiracZD n T - helmholtzK k • T))) := by
  have h := four_hDiracZD_hDiracZDaggerD (n := n) T
  rw [helmholtzD_apply, ← h]
  simp only [map_add, map_sub, map_smul]
  simp only [helmholtzK, helmholtzKDagger]
  match_scalars <;> i_close

/-- **[ABBDeSS12b, §3, p. 8]**: `Δ + k² = −(∂_X + k)(∂_X − k)`. -/
theorem helmholtzD_eq_dirac (k : ℝ) (T : 𝒟') :
    helmholtzD n k T = -(diracD (diracD T - (k : ℂ) • T) + (k : ℂ) • (diracD T - (k : ℂ) • T)) := by
  rw [helmholtzD_apply, map_sub, map_smul, diracD_diracD]
  module

/-- **[ABBDeSS12b, §3, p. 8]**: `Δ + k² = −(∂_{X|} + k)(∂_{X|} − k)`. -/
theorem helmholtzD_eq_twisted (k : ℝ) (T : 𝒟') :
    helmholtzD n k T = -(twistedDiracD n (twistedDiracD n T - (k : ℂ) • T) +
      (k : ℂ) • (twistedDiracD n T - (k : ℂ) • T)) := by
  rw [helmholtzD_apply, map_sub, map_smul, twistedDiracD_twistedDiracD]
  module

/-- **[ABBDeSS12b, (4)–(5)]**: `Δ + k²𝟏₀ = 4(𝒟 + 𝒦)(𝒟† + 𝒦†) = 4(𝒟† + 𝒦†)(𝒟 + 𝒦)`. -/
theorem four_hermMatDiracKD_dagger (k : ℝ) (T : 𝒟' × 𝒟') :
    (4 : ℂ) • hermMatDiracKD n k (hermMatDiracKDaggerD n k T) = hermMatHelmholtzD n k T ∧
      (4 : ℂ) • hermMatDiracKDaggerD n k (hermMatDiracKD n k T) = hermMatHelmholtzD n k T := by
  obtain ⟨T₁, T₂⟩ := T
  have h1 := four_hDiracZD_hDiracZDaggerD (n := n) T₁
  have h2 := four_hDiracZD_hDiracZDaggerD (n := n) T₂
  have k1 : hDiracZDaggerD n (hDiracZDaggerD n T₁) = -hDiracZD n (hDiracZD n T₁) :=
    eq_neg_of_add_eq_zero_right (hDiracZD_sq_add T₁)
  have k2 : hDiracZDaggerD n (hDiracZDaggerD n T₂) = -hDiracZD n (hDiracZD n T₂) :=
    eq_neg_of_add_eq_zero_right (hDiracZD_sq_add T₂)
  simp only [hermMatDiracKD_apply, hermMatDiracKDaggerD_apply, hermMatHelmholtzD_apply,
    helmholtzD_apply, map_add, map_sub, map_smul, k1, k2, Prod.smul_mk, Prod.mk.injEq]
  rw [← h1, ← h2]
  simp only [helmholtzK, helmholtzKDagger]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> match_scalars <;> i_close

/-- **[ABBDeSS12b, §3]**: a null solution of `𝒟^𝒦` solves the matricial Helmholtz equation. -/
theorem hermMatHelmholtzD_eq_zero {k : ℝ} {T : 𝒟' × 𝒟'} (h : hermMatDiracKD n k T = 0) :
    hermMatHelmholtzD n k T = 0 := by
  rw [← (four_hermMatDiracKD_dagger k T).2, h, map_zero, smul_zero]

/-! ### The fundamental solution ([ABBDeSS12b, §4]) -/

/-- `E_k = −(∂_X − k)θ`. -/
def helmE (k : ℝ) (θ : 𝒟') : 𝒟' := -(diracD θ - (k : ℂ) • θ)

variable (n) in
/-- `E|_k = −(∂_{X|} − k)θ`. -/
def helmEJ (k : ℝ) (θ : 𝒟') : 𝒟' := -(twistedDiracD n θ - (k : ℂ) • θ)

variable (n) in
/-- **`𝓔_K = −(E_k + iE|_k)`**. -/
def helmKernelD (k : ℝ) (θ : 𝒟') : 𝒟' := -(helmE k θ + Complex.I • helmEJ n k θ)

variable (n) in
/-- **`𝓔*_K = E_k − iE|_k`**. -/
def helmKernelStarD (k : ℝ) (θ : 𝒟') : 𝒟' := helmE k θ - Complex.I • helmEJ n k θ

/-- **[ABBDeSS12b, §4, p. 9]**: `(∂_X + k)E_k = (Δ + k²)θ`, so `E_k` is a fundamental solution of
`∂_X + k` when `θ` is one of `Δ + k²`. -/
theorem diracD_helmE (k : ℝ) (θ : 𝒟') :
    diracD (helmE k θ) + (k : ℂ) • helmE k θ = helmholtzD n k θ := by
  rw [helmholtzD_eq_dirac, helmE]
  simp only [map_neg]
  module

/-- **[ABBDeSS12b, §4, p. 9]**: `(∂_{X|} + k)E|_k = (Δ + k²)θ`. -/
theorem twistedDiracD_helmEJ (k : ℝ) (θ : 𝒟') :
    twistedDiracD n (helmEJ n k θ) + (k : ℂ) • helmEJ n k θ = helmholtzD n k θ := by
  rw [helmholtzD_eq_twisted, helmEJ]
  simp only [map_neg]
  module

/-- **[ABBDeSS12b, §4, p. 10]**: `𝓔_K = 4(∂_{Z†} + K†)θ`. -/
theorem helmKernelD_eq (k : ℝ) (θ : 𝒟') :
    helmKernelD n k θ = (4 : ℂ) • (hDiracZDaggerD n θ + helmholtzKDagger k • θ) := by
  simp only [helmKernelD, helmE, helmEJ, hDiracZDaggerD, helmholtzKDagger, LinearMap.smul_apply,
    LinearMap.add_apply]
  match_scalars <;> i_close

/-- **[ABBDeSS12b, §4, p. 10]**: `𝓔*_K = 4(∂_Z − K)θ`. -/
theorem helmKernelStarD_eq (k : ℝ) (θ : 𝒟') :
    helmKernelStarD n k θ = (4 : ℂ) • (hDiracZD n θ - helmholtzK k • θ) := by
  simp only [helmKernelStarD, helmE, helmEJ, hDiracZD, helmholtzK, LinearMap.smul_apply,
    LinearMap.sub_apply]
  match_scalars <;> i_close

/-- **[ABBDeSS12b, §4, p. 10]**: for `k = 0`, `𝓔_0 = 𝓔` and `𝓔*_0 = 𝓔†` when `−∂_Xθ = E` and
`−∂_{X|}θ = E|` (`θ` a fundamental solution of the Laplacian). -/
theorem helmKernelD_zero {θ : 𝒟'} (hE : -diracD θ = fundamentalSolutionD (n + n))
    (hEJ : -twistedDiracD n θ = twistedFundamentalSolutionD n) :
    helmKernelD n 0 θ = hermKernelD n ∧ helmKernelStarD n 0 θ = hermKernelDaggerD n := by
  simp only [helmKernelD, helmKernelStarD, helmE, helmEJ, Complex.ofReal_zero, zero_smul,
    sub_zero, hE, hEJ, hermKernelD, hermKernelDaggerD, and_self]

/-- **[ABBDeSS12b, (9)]**: `𝒟^𝒦 𝓔_K = (Δ + k²)θ` on the diagonal and `0` off it; so
`𝒟^𝒦 𝓔_K = δ` for a fundamental solution `θ` of `Δ + k²`. -/
theorem hermMatDiracKD_helmKernelD (k : ℝ) (θ : 𝒟') :
    hermMatDiracKD n k (helmKernelD n k θ, helmKernelStarD n k θ) = (helmholtzD n k θ, 0) := by
  have h := (four_hermMatDiracKD_dagger (n := n) k (θ, 0)).1
  have e : hermMatDiracKDaggerD n k (θ, 0) =
      ((1 / 4 : ℂ) • helmKernelD n k θ, (1 / 4 : ℂ) • helmKernelStarD n k θ) := by
    rw [hermMatDiracKDaggerD_apply, helmKernelD_eq, helmKernelStarD_eq]
    simp only [map_zero, smul_zero, sub_zero, add_zero, smul_smul]
    norm_num
  rw [e, hermMatHelmholtzD_apply, map_zero] at h
  rw [← h, ← map_smul, Prod.smul_mk, smul_smul, smul_smul]
  norm_num

/-- **`𝒟^𝒦 𝓔_K = δ`** for `(Δ + k²)θ = δ`. -/
theorem hermMatDiracKD_helmKernelD_delta {k : ℝ} {θ : 𝒟'} (hθ : helmholtzD n k θ = deltaD _) :
    hermMatDiracKD n k (helmKernelD n k θ, helmKernelStarD n k θ) = (deltaD _, 0) := by
  rw [hermMatDiracKD_helmKernelD, hθ]

/-- **[ABBDeSS12b, proof of Proposition 5], p. 12, the difference of the kernels**:
`𝓔_K − 𝓔 = −(E_k − E) − i(E|_k − E|)` and `𝓔*_K − 𝓔† = (E_k − E) − i(E|_k − E|)`. -/
theorem helmKernelD_sub (k : ℝ) (θ : 𝒟') :
    helmKernelD n k θ - hermKernelD n = -(helmE k θ - fundamentalSolutionD _) -
        Complex.I • (helmEJ n k θ - twistedFundamentalSolutionD n) ∧
      helmKernelStarD n k θ - hermKernelDaggerD n = (helmE k θ - fundamentalSolutionD _) -
        Complex.I • (helmEJ n k θ - twistedFundamentalSolutionD n) := by
  simp only [helmKernelD, helmKernelStarD, hermKernelD, hermKernelDaggerD]
  constructor <;> module

/-- **[ABBDeSS12b, proof of Proposition 5], p. 12, as printed fails**: for `k ≠ 0` no fundamental
solution `θ` of `Δ + k²` has `𝓔_K − 𝓔 = (E_k − E) + i(E|_k − E|)` and
`𝓔*_K − 𝓔† = −(E_k − E) + i(E|_k − E|)` (the printed matrix is `−(𝓔_K − 𝓔)`,
`helmKernelD_sub`): it would give `𝓔_K = 𝓔`, so `𝒦𝓔 = 0`, `𝓔 = 0` and `δ = 0`. -/
theorem helmKernelD_sub_printed (hn : 0 < n) {k : ℝ} (hk : k ≠ 0) {θ : 𝒟'}
    (hθ : helmholtzD n k θ = deltaD _)
    (h1 : helmKernelD n k θ - hermKernelD n = (helmE k θ - fundamentalSolutionD _) +
      Complex.I • (helmEJ n k θ - twistedFundamentalSolutionD n))
    (h2 : helmKernelStarD n k θ - hermKernelDaggerD n = -(helmE k θ - fundamentalSolutionD _) +
      Complex.I • (helmEJ n k θ - twistedFundamentalSolutionD n)) : False := by
  obtain ⟨e1, e2⟩ := helmKernelD_sub (n := n) k θ
  have f1 : helmKernelD n k θ = hermKernelD n := by
    have : (2 : ℂ) • (helmKernelD n k θ - hermKernelD n) = 0 := by
      linear_combination (norm := module) h1 + e1
    exact sub_eq_zero.1 ((smul_eq_zero_iff_right (two_ne_zero : (2 : ℂ) ≠ 0)).1 this)
  have f2 : helmKernelStarD n k θ = hermKernelDaggerD n := by
    have : (2 : ℂ) • (helmKernelStarD n k θ - hermKernelDaggerD n) = 0 := by
      linear_combination (norm := module) h2 + e2
    exact sub_eq_zero.1 ((smul_eq_zero_iff_right (two_ne_zero : (2 : ℂ) ≠ 0)).1 this)
  have hK := hermMatDiracKD_helmKernelD_delta hθ
  rw [f1, f2, hermMatDiracKD, LinearMap.add_apply, hermMatDiracD_hermKernelD hn,
    add_eq_left] at hK
  have h0 := hermMatKD_eq_zero hk hK
  have := hermMatDiracD_hermKernelD (n := n) hn
  rw [h0, map_zero, eq_comm, Prod.mk_eq_zero] at this
  exact deltaD_ne_zero this.1

/-! ### The component systems ([ABBDeSS12b, Definitions 3–4]) -/

private theorem hDiracZD_eq (T : 𝒟') :
    hDiracZD n T = (-(1 / 4 : ℂ)) • (diracD T - Complex.I • twistedDiracD n T) := rfl

private theorem hDiracZDaggerD_eq (T : 𝒟') :
    hDiracZDaggerD n T = (1 / 4 : ℂ) • (diracD T + Complex.I • twistedDiracD n T) := rfl

/-- **[ABBDeSS12b, §4, p. 10]**: `𝒟^𝒦 G = 0` iff `(∂_Z + K)g₁ + (∂_{Z†} − K†)g₂ = 0 =
(∂_{Z†} − K†)g₁ + (∂_Z + K)g₂` iff `(∂_X + k)g₁ − (∂_X + k)g₂ = 0 =
(∂_{X|} + k)g₁ + (∂_{X|} + k)g₂`, on matrix distributions. -/
theorem hermMatDiracKD_eq_zero_iff (k : ℝ) (T : 𝒟' × 𝒟') :
    (hermMatDiracKD n k T = 0 ↔
      (hDiracZD n T.1 + helmholtzK k • T.1) + (hDiracZDaggerD n T.2 - helmholtzKDagger k • T.2) = 0 ∧
        (hDiracZDaggerD n T.1 - helmholtzKDagger k • T.1) +
          (hDiracZD n T.2 + helmholtzK k • T.2) = 0) ∧
    (hermMatDiracKD n k T = 0 ↔
      (diracD T.1 + (k : ℂ) • T.1) - (diracD T.2 + (k : ℂ) • T.2) = 0 ∧
        (twistedDiracD n T.1 + (k : ℂ) • T.1) + (twistedDiracD n T.2 + (k : ℂ) • T.2) = 0) := by
  have h0 : hermMatDiracKD n k T = 0 ↔
      (hDiracZD n T.1 + helmholtzK k • T.1) + (hDiracZDaggerD n T.2 - helmholtzKDagger k • T.2) = 0 ∧
        (hDiracZDaggerD n T.1 - helmholtzKDagger k • T.1) +
          (hDiracZD n T.2 + helmholtzK k • T.2) = 0 := by
    rw [hermMatDiracKD_apply, Prod.mk_eq_zero]
  refine ⟨h0, h0.trans ?_⟩
  simp only [hDiracZD_eq, hDiracZDaggerD_eq]
  exact helmholtz_system_iff (M := CliffordDist (n + n)) k _ _ _ _ _ _

/-- **[ABBDeSS12b, §4, p. 11]**: for `G₀ = diag(g)`, `𝒟^𝒦 G₀ = 0` iff `(∂_Z + K)g = 0 =
(∂_{Z†} − K†)g` iff `(∂_X + k)g = 0 = (∂_{X|} + k)g`. -/
theorem hermMatDiracKD_diag_eq_zero_iff (k : ℝ) (T : 𝒟') :
    (hermMatDiracKD n k (T, 0) = 0 ↔
      hDiracZD n T + helmholtzK k • T = 0 ∧ hDiracZDaggerD n T - helmholtzKDagger k • T = 0) ∧
    (hermMatDiracKD n k (T, 0) = 0 ↔
      diracD T + (k : ℂ) • T = 0 ∧ twistedDiracD n T + (k : ℂ) • T = 0) := by
  have h0 : hermMatDiracKD n k (T, 0) = 0 ↔
      hDiracZD n T + helmholtzK k • T = 0 ∧ hDiracZDaggerD n T - helmholtzKDagger k • T = 0 := by
    rw [hermMatDiracKD_apply]
    simp only [map_zero, smul_zero, sub_zero, add_zero, Prod.mk_eq_zero]
  refine ⟨h0, h0.trans ?_⟩
  simp only [hDiracZD_eq, hDiracZDaggerD_eq]
  exact helmholtz_system_single_iff (M := CliffordDist (n + n)) k _ _ _

/-- **[ABBDeSS12b, Proposition 4]** (Liouville), from **Rellich's lemma** (Remark 2): if every
solution of `(Δ + k²)g = 0` on `ℝ^{2n}` in a class `Dec` of distributions (the decaying ones)
vanishes, then a null solution `G` of `𝒟^𝒦` on `ℝ^{2n}` with entries in `Dec` is `0`: its entries
solve the Helmholtz equation by the factorization (4)–(5). -/
theorem hermMatDiracKD_liouville {k : ℝ} (Dec : 𝒟' → Prop)
    (rellich : ∀ T, Dec T → helmholtzD n k T = 0 → T = 0) {T : 𝒟' × 𝒟'} (h1 : Dec T.1)
    (h2 : Dec T.2) (h : hermMatDiracKD n k T = 0) : T = 0 := by
  have hH := hermMatHelmholtzD_eq_zero h
  rw [hermMatHelmholtzD_apply, Prod.mk_eq_zero] at hH
  exact Prod.ext (rellich _ h1 hH.1) (rellich _ h2 hH.2)

end Distributions

/-! ## Smooth functions -/

section Smooth

variable {n : ℕ}

local notation "𝔸" => ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + 1 + n + 1)
local notation "𝔼" => EuclideanPoint (n + 1 + n + 1)

/-- **Helmholtz H-monogenicity at a point** [ABBDeSS12b, Definition 3]: `𝒟^𝒦 G₁₂ = 0` for
`G₁₂ = [[g₁, g₂], [g₂, g₁]]`, i.e. `(∂_Z + K)g₁ + (∂_{Z†} − K†)g₂ = 0` and
`(∂_{Z†} − K†)g₁ + (∂_Z + K)g₂ = 0`. -/
def IsHelmholtzHMonogenicAt (k : ℝ) (g₁ g₂ : 𝔼 → 𝔸) (x : 𝔼) : Prop :=
  (hDiracZ g₁ x + helmholtzK k • g₁ x) + (hDiracZDagger g₂ x - helmholtzKDagger k • g₂ x) = 0 ∧
    (hDiracZDagger g₁ x - helmholtzKDagger k • g₁ x) + (hDiracZ g₂ x + helmholtzK k • g₂ x) = 0

/-- **Helmholtz h-monogenicity at a point** [ABBDeSS12b, Definition 4]:
`(∂_Z + K)g = 0 = (∂_{Z†} − K†)g`. -/
def IsHelmholtzHermitianMonogenicAt (k : ℝ) (g : 𝔼 → 𝔸) (x : 𝔼) : Prop :=
  hDiracZ g x + helmholtzK k • g x = 0 ∧ hDiracZDagger g x - helmholtzKDagger k • g x = 0

/-- **[ABBDeSS12b, Definition 3 and §4, p. 10]**: Helmholtz H-monogenicity is the system
`(∂_X + k)g₁ − (∂_X + k)g₂ = 0 = (∂_{X|} + k)g₁ + (∂_{X|} + k)g₂`. -/
theorem isHelmholtzHMonogenicAt_iff (k : ℝ) (g₁ g₂ : 𝔼 → 𝔸) (x : 𝔼) :
    IsHelmholtzHMonogenicAt k g₁ g₂ x ↔
      (cDirac g₁ x + (k : ℂ) • g₁ x) - (cDirac g₂ x + (k : ℂ) • g₂ x) = 0 ∧
        (cDiracJ g₁ x + (k : ℂ) • g₁ x) + (cDiracJ g₂ x + (k : ℂ) • g₂ x) = 0 := by
  simp only [IsHelmholtzHMonogenicAt, hDiracZ, hDiracZDagger]
  exact helmholtz_system_iff (M := 𝔸) k _ _ _ _ _ _

/-- **[ABBDeSS12b, Definition 4]**: Helmholtz h-monogenicity is the system
`(∂_X + k)g = 0 = (∂_{X|} + k)g`. -/
theorem isHelmholtzHermitianMonogenicAt_iff (k : ℝ) (g : 𝔼 → 𝔸) (x : 𝔼) :
    IsHelmholtzHermitianMonogenicAt k g x ↔
      cDirac g x + (k : ℂ) • g x = 0 ∧ cDiracJ g x + (k : ℂ) • g x = 0 := by
  simp only [IsHelmholtzHermitianMonogenicAt, hDiracZ, hDiracZDagger]
  exact helmholtz_system_single_iff (M := 𝔸) k _ _ _

/-- **[ABBDeSS12b, §4, p. 11]**: `G₀ = diag(g)` is Helmholtz H-monogenic iff `g` is Helmholtz
h-monogenic. -/
theorem isHelmholtzHMonogenicAt_diag_iff (k : ℝ) (g : 𝔼 → 𝔸) (x : 𝔼) :
    IsHelmholtzHMonogenicAt k g 0 x ↔ IsHelmholtzHermitianMonogenicAt k g x := by
  simp [IsHelmholtzHMonogenicAt, IsHelmholtzHermitianMonogenicAt, hDiracZ, hDiracZDagger, cDirac_zero,
    cDiracJ_zero]

end Smooth

end CliffordAnalysis
