/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Distribution.RadialDeltaRelations

/-!
# [BSV17], the open results

The results of [BSV17] that `CliffordAnalysis/Literature/BSV17.lean` does not yet state, stated as
the preprint states them and proved by `sorry`: the specification of what is left.  The setting is
that file's: real distributions `𝓓(euclideanOpens m, ℝ) →ₗ[ℝ] ℝ` on `EuclideanPoint m`, `δ` is
`deltaLinear m`, and `xⱼT`, `r²T`, `∂ⱼT`, `ΔT` are `distCoordMul m j T`, `distNormSqMul m T`,
`distCoordDeriv m j T`, `distLaplacian m T`; `∂ⱼφ` is `coordDeriv j φ`.  The Clifford-valued
distributions of the identities before Proposition 3 are stated through their components: with
`x = ∑ⱼ eⱼxⱼ`, `∂ = ∑ⱼ eⱼ∂ⱼ`, `x² = −r²` and `∂² = −Δ`, `x^{2l} = (−1)ˡr^{2l}`,
`x^{2l+1} = (−1)ˡr^{2l}x`, `∂^{2k}δ = (−1)ᵏΔᵏδ` and `∂^{2k+1}δ = ∑ⱼ eⱼ(−1)ᵏΔᵏ∂ⱼδ`; the product of
the vectors `x` and `∑ⱼ eⱼSⱼ` has the scalar part `−∑ⱼ xⱼSⱼ` and the bivector parts
`xⱼSₖ − xₖSⱼ`.  When a result here is proved, it moves to the `Literature` file (decision D24).

This module is not part of the library: it lives in the `Open` library, outside the default build
target, and nothing imports it.

Not stated here, because the library cannot yet express them in the preprint's terms: the
invariances `δ(Ax) = δ(x)`, `A ∈ SO(m)`, `δ(−x) = δ(x)` and `δ(ax) = |a|^{−m}δ(x)` of §1, which need
the composition of a distribution with a linear map; `∂_ωδ = 0` and `Δ*δ = 0` of §3, which need the
angular operators on distributions; Corollary 1 apart from its scalar formula,
`(ω∂_r)^{2k}δ`, `(ω∂_r)^{2k+1}δ = (−1)ᵏω∂_r^{2k+1}δ`, `(ω∂_r)∂^{2k}δ` and `(ω∂_r)∂^{2k+1}δ`, and
Proposition 3 (ii)–(iv), `ωr^{2l+1}∂_r^{2k}δ`, `ωr^{2l}∂_r^{2k+1}δ`, `r^{2l+1}∂_r^{2k+1}δ`, with odd
powers of `r` or `∂_r` and multiplication by `ω`: the signumdistributions of
`Distribution/Signum.lean` are functionals on `ωD(ℝ^m)` with `T^∨`, `U^∧`, and do not give `rT`,
`ωT` or `∂_r` of a (signum)distribution.
-/

@[expose] public section

noncomputable section

open scoped Distributions

namespace CliffordAnalysis.BSV17.Open

/-! ### §2: the delta distribution in cartesian coordinates -/

/-- **[BSV17, §2], p. 2**: the cartesian derivatives of `δ`,
`⟨∂ˢ_{xⱼ}δ, φ⟩ = (−1)ˢ⟨δ, ∂ˢ_{xⱼ}φ⟩ = (−1)ˢ{∂ˢ_{xⱼ}φ(x)}|_{x=0}`. -/
theorem section_2_derivatives {m : ℕ} (j : Fin m) (s : ℕ) (φ : 𝓓(euclideanOpens m, ℝ)) :
    (distCoordDeriv m j)^[s] (deltaLinear m) φ = (-1) ^ s * (coordDeriv j)^[s] ⇑φ 0 :=
  sorry

/-! ### §3: the delta distribution in spherical coordinates -/

/-- **[BSV17, proof of Proposition 1], p. 4**: `r²δ = 0` and `r²∂ⱼδ = 0`. -/
theorem proposition_1_proof {m : ℕ} :
    distNormSqMul m (deltaLinear m) = 0 ∧
      ∀ j : Fin m, distNormSqMul m (distCoordDeriv m j (deltaLinear m)) = 0 :=
  sorry

/-- **[BSV17, §3, the identity (ii) before Proposition 3], p. 6**: with `k ≥ l`,
`x^{2l+1} ∂^{2k}δ(x) = (2k)(2k − 2)⋯(2k − 2l)(m + 2k − 2)(m + 2k − 4)⋯(m + 2k − 2l)
∂^{2k−2l−1}δ(x)`, in the components `j`; for `k = l` both sides vanish. -/
theorem identity_ii {m k l : ℕ} (hl : l ≤ k) (j : Fin m) :
    ((-1 : ℝ) ^ l) • (distNormSqMul m)^[l]
        (distCoordMul m j (((-1 : ℝ) ^ k) • (distLaplacian m)^[k] (deltaLinear m))) =
      ((∏ i ∈ Finset.range (l + 1), (2 * (k : ℝ) - 2 * i)) *
          ∏ i ∈ Finset.range l, ((m : ℝ) + 2 * k - 2 - 2 * i)) •
        ((-1 : ℝ) ^ (k - l - 1)) •
          (distLaplacian m)^[k - l - 1] (distCoordDeriv m j (deltaLinear m)) :=
  sorry

/-- **[BSV17, §3, the identity (iii) before Proposition 3], p. 6**: with `k ≥ l`,
`x^{2l} ∂^{2k+1}δ(x) = (2k)(2k − 2)⋯(2k − 2l + 2)(m + 2k)(m + 2k − 2)⋯(m + 2k − 2l + 2)
∂^{2k−2l+1}δ(x)`, in the components `j`. -/
theorem identity_iii {m k l : ℕ} (hl : l ≤ k) (j : Fin m) :
    ((-1 : ℝ) ^ l) • (distNormSqMul m)^[l]
        (((-1 : ℝ) ^ k) • (distLaplacian m)^[k] (distCoordDeriv m j (deltaLinear m))) =
      ((∏ i ∈ Finset.range l, (2 * (k : ℝ) - 2 * i)) *
          ∏ i ∈ Finset.range l, ((m : ℝ) + 2 * k - 2 * i)) •
        ((-1 : ℝ) ^ (k - l)) • (distLaplacian m)^[k - l] (distCoordDeriv m j (deltaLinear m)) :=
  sorry

/-- **[BSV17, §3, the identity (iv) before Proposition 3], p. 6**: with `k ≥ l`,
`x^{2l+1} ∂^{2k+1}δ(x) = (2k)(2k − 2)⋯(2k − 2l + 2)(m + 2k)(m + 2k − 2)⋯(m + 2k − 2l)
∂^{2k−2l}δ(x)`: the scalar part, and the bivector parts vanish. -/
theorem identity_iv {m k l : ℕ} (hl : l ≤ k) :
    ((-1 : ℝ) ^ l) • (distNormSqMul m)^[l] (-∑ j, distCoordMul m j
        (((-1 : ℝ) ^ k) • (distLaplacian m)^[k] (distCoordDeriv m j (deltaLinear m)))) =
      ((∏ i ∈ Finset.range l, (2 * (k : ℝ) - 2 * i)) *
          ∏ i ∈ Finset.range (l + 1), ((m : ℝ) + 2 * k - 2 * i)) •
        ((-1 : ℝ) ^ (k - l)) • (distLaplacian m)^[k - l] (deltaLinear m) ∧
    ∀ i j : Fin m, i ≠ j →
      (distNormSqMul m)^[l] (distCoordMul m i ((distLaplacian m)^[k] (distCoordDeriv m j (deltaLinear m))) -
        distCoordMul m j ((distLaplacian m)^[k] (distCoordDeriv m i (deltaLinear m)))) = 0 :=
  sorry

end CliffordAnalysis.BSV17.Open
