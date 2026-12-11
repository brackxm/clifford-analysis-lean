/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Algebra.CliffordGenerators
public import CliffordAnalysis.Distribution.FundamentalSolutionComponents

/-!
# The Hermitean Cauchy kernels at the blade level

[BDeSLES09, §3, p. 6]. On `ℝ^{2n}` (dimension `n + n`), `𝓔 = −(E + iE|) = Σⱼ 𝔣ⱼ 𝓔ⱼ` and
`𝓔† = E − iE| = Σⱼ 𝔣ⱼ† 𝓔†ⱼ` with the scalar distributions `𝓔ⱼ = −2(E_{xⱼ} + iE_{yⱼ})` and
`𝓔†ⱼ = −2(E_{xⱼ} − iE_{yⱼ})` (`hermKernelCompD`, `hermKernelDaggerCompD`; `E_α` the components of
the fundamental solution `E`, `fundamentalSolutionCompD`). The dot products act on the vector
parts, `∂_Z · 𝓔 = Σₖⱼ (𝔣ₖ† · 𝔣ⱼ) ∂_{zₖ}𝓔ⱼ = ½ Σⱼ ∂_{zⱼ}𝓔ⱼ`, and

* `sum_dzD_hermKernelCompD` — `∂_Z · 𝓔 = ½ δ`;
* `sum_dzbarD_hermKernelDaggerCompD` — `∂_{Z†} · 𝓔† = ½ δ`,

from `∂ₖE_α` ([BDeSLES12, Lemma 2], `coordDerivD_fundamentalSolutionCompD`) and
`r² T_{−m−2} = T_{−m}` (`normSqMulD_distT`).
-/

@[expose] public section

noncomputable section

open scoped Distributions

namespace CliffordAnalysis

open ClassicalAnalysis

variable {n : ℕ}

variable (n) in
/-- **`𝓔ⱼ = −2(E_{xⱼ} + iE_{yⱼ})`**, the coefficient of `𝔣ⱼ` in `𝓔`. -/
def hermKernelCompD (j : Fin n) : CliffordDist (n + n) :=
  (-2 : ℂ) • (fundamentalSolutionCompD (n + n) (Fin.castAdd n j) +
    Complex.I • fundamentalSolutionCompD (n + n) (Fin.natAdd n j))

variable (n) in
/-- **`𝓔†ⱼ = −2(E_{xⱼ} − iE_{yⱼ})`**, the coefficient of `𝔣ⱼ†` in `𝓔†`. -/
def hermKernelDaggerCompD (j : Fin n) : CliffordDist (n + n) :=
  (-2 : ℂ) • (fundamentalSolutionCompD (n + n) (Fin.castAdd n j) -
    Complex.I • fundamentalSolutionCompD (n + n) (Fin.natAdd n j))

variable (n) in
/-- `∂_{zₖ} = ½(∂_{xₖ} − i∂_{yₖ})` on distributions. -/
def dzD (k : Fin n) (T : CliffordDist (n + n)) : CliffordDist (n + n) :=
  (1 / 2 : ℂ) • (coordDerivD (Fin.castAdd n k) T - Complex.I • coordDerivD (Fin.natAdd n k) T)

variable (n) in
/-- `∂_{z̄ₖ} = ½(∂_{xₖ} + i∂_{yₖ})` on distributions. -/
def dzbarD (k : Fin n) (T : CliffordDist (n + n)) : CliffordDist (n + n) :=
  (1 / 2 : ℂ) • (coordDerivD (Fin.castAdd n k) T + Complex.I • coordDerivD (Fin.natAdd n k) T)

/-- `Σ_α ∂_αE_α = −δ`. -/
theorem sum_coordDerivD_fundamentalSolutionCompD_self (hn : 0 < n) :
    ∑ j : Fin n, (coordDerivD (Fin.castAdd n j) (fundamentalSolutionCompD (n + n) (Fin.castAdd n j)) +
      coordDerivD (Fin.natAdd n j) (fundamentalSolutionCompD (n + n) (Fin.natAdd n j))) =
      -deltaD (n + n) := by
  have hm : 0 < n + n := by omega
  have hN := normSqMulD_distT (m := n + n) (-((n + n : ℕ) : ℂ) - 2)
  rw [show -((n + n : ℕ) : ℂ) - 2 + 2 = -((n + n : ℕ) : ℂ) by ring] at hN
  simp only [normSqMulD, Fin.sum_univ_add, LinearMap.add_apply, LinearMap.sum_apply,
    LinearMap.comp_apply] at hN
  simp only [coordDerivD_fundamentalSolutionCompD_self hm, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.smul_sum]
  have ha : (sphereArea (n + n) : ℂ) ≠ 0 := by exact_mod_cast (sphereMeasure_real_univ_pos hm).ne'
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hc : ∀ T : CliffordDist (n + n), ∑ _j : Fin n, T = (n : ℂ) • T := fun T => by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ]
  rw [hc, hc, eq_sub_of_add_eq' hN]
  match_scalars <;> field_simp <;> ring

/-- **[BDeSLES09, §3, p. 6]**: `∂_Z · 𝓔 = ½ δ`, i.e. `½ Σⱼ ∂_{zⱼ}𝓔ⱼ = ½ δ`; `2𝓔` is a fundamental
solution of `∂_Z ·`. -/
theorem sum_dzD_hermKernelCompD (hn : 0 < n) :
    ∑ j, (1 / 2 : ℂ) • dzD n j (hermKernelCompD n j) = (1 / 2 : ℂ) • deltaD (n + n) := by
  have hm : 0 < n + n := by omega
  have e : ∀ j, (1 / 2 : ℂ) • dzD n j (hermKernelCompD n j) = (-(1 / 2 : ℂ)) •
      (coordDerivD (Fin.castAdd n j) (fundamentalSolutionCompD (n + n) (Fin.castAdd n j)) +
        coordDerivD (Fin.natAdd n j) (fundamentalSolutionCompD (n + n) (Fin.natAdd n j))) := by
    intro j
    simp only [dzD, hermKernelCompD, map_smul, map_add]
    rw [coordDerivD_fundamentalSolutionCompD_of_ne hm (CliffordGens.castAdd_ne_natAdd j j),
      coordDerivD_fundamentalSolutionCompD_of_ne hm (CliffordGens.castAdd_ne_natAdd j j).symm,
      coordMulD_comm (Fin.natAdd n j) (Fin.castAdd n j)]
    match_scalars <;> first | ring1 | (ring_nf; simp only [Complex.I_sq]; ring1)
  rw [Finset.sum_congr rfl fun j _ => e j, ← Finset.smul_sum,
    sum_coordDerivD_fundamentalSolutionCompD_self hn]
  module

/-- **[BDeSLES09, §3, p. 6]**: `∂_{Z†} · 𝓔† = ½ δ`. -/
theorem sum_dzbarD_hermKernelDaggerCompD (hn : 0 < n) :
    ∑ j, (1 / 2 : ℂ) • dzbarD n j (hermKernelDaggerCompD n j) = (1 / 2 : ℂ) • deltaD (n + n) := by
  have hm : 0 < n + n := by omega
  have e : ∀ j, (1 / 2 : ℂ) • dzbarD n j (hermKernelDaggerCompD n j) = (-(1 / 2 : ℂ)) •
      (coordDerivD (Fin.castAdd n j) (fundamentalSolutionCompD (n + n) (Fin.castAdd n j)) +
        coordDerivD (Fin.natAdd n j) (fundamentalSolutionCompD (n + n) (Fin.natAdd n j))) := by
    intro j
    simp only [dzbarD, hermKernelDaggerCompD, map_smul, map_sub]
    rw [coordDerivD_fundamentalSolutionCompD_of_ne hm (CliffordGens.castAdd_ne_natAdd j j),
      coordDerivD_fundamentalSolutionCompD_of_ne hm (CliffordGens.castAdd_ne_natAdd j j).symm,
      coordMulD_comm (Fin.natAdd n j) (Fin.castAdd n j)]
    match_scalars <;> first | ring1 | (ring_nf; simp only [Complex.I_sq]; ring1)
  rw [Finset.sum_congr rfl fun j _ => e j, ← Finset.smul_sum,
    sum_coordDerivD_fundamentalSolutionCompD_self hn]
  module

end CliffordAnalysis
