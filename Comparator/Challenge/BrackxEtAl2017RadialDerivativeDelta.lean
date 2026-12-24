/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import ClassicalAnalysis.RadialDistribution.RadialDeltaRelations
public import CliffordAnalysis.Distribution.Basic
public import CliffordAnalysis.Spherical.Spin.Rotation

/-!
# The comparator challenge: [BSV17]

Generated from `CliffordAnalysis/Literature/BrackxEtAl2017RadialDerivativeDelta.lean`, not written by hand:
its statements, word for word, with `sorry`, importing what it imports.
-/

public section

open scoped Distributions

open ClassicalAnalysis

namespace CliffordAnalysis.Comparator.BSV17

/-! ### §2: the delta distribution in cartesian coordinates -/

/-- **[BSV17, §2], p. 3**: the action of the angular momentum operator
`Γ = −∑_{j<k} eⱼeₖ(xⱼ∂ₖ − xₖ∂ⱼ)` on the delta distribution, `Γδ(x) = 0`: its components
`(xⱼ∂ₖ − xₖ∂ⱼ)δ`, `j < k`, vanish. -/
theorem section_2_gamma_delta {m : ℕ} (j k : Fin m) (hjk : j < k) :
    distCoordMul m j (distCoordDeriv m k (deltaLinear m)) -
      distCoordMul m k (distCoordDeriv m j (deltaLinear m)) = 0 := sorry

/-- **[BSV17, §2], p. 2**: the cartesian derivatives of `δ`,
`⟨∂ˢ_{xⱼ}δ, φ⟩ = (−1)ˢ⟨δ, ∂ˢ_{xⱼ}φ⟩ = (−1)ˢ{∂ˢ_{xⱼ}φ(x)}|_{x=0}`. -/
theorem section_2_derivatives {m : ℕ} (j : Fin m) (s : ℕ) (φ : 𝓓(euclideanOpens m, ℝ)) :
    (distCoordDeriv m j)^[s] (deltaLinear m) φ = (-1) ^ s * (coordDeriv j)^[s] ⇑φ 0 := sorry

/-! ### §3: the delta distribution in spherical coordinates -/

/-- **[BSV17, §3], p. 3**: the basic formula `Eδ(x) = (r∂_r)δ(x) = (−m)δ(x)`. -/
theorem section_3_euler_delta {m : ℕ} :
    distEuler m (deltaLinear m) = (-(m : ℝ)) • deltaLinear m := sorry

/-- **[BSV17, proof of Proposition 1], p. 4**: `r²δ = 0` and `r²∂ⱼδ = 0`. -/
theorem proposition_1_proof {m : ℕ} :
    distNormSqMul m (deltaLinear m) = 0 ∧
      ∀ j : Fin m, distNormSqMul m (distCoordDeriv m j (deltaLinear m)) = 0 := sorry

/-- **[BSV17, proof of Proposition 1], p. 4**:
`r²Δδ = (x₁² + ⋯ + x_m²)(∂²_{x₁} + ⋯ + ∂²_{x_m})δ = 2mδ`. -/
theorem proposition_1_proof_normSq_laplacian {m : ℕ} :
    distNormSqMul m (distLaplacian m (deltaLinear m)) = (2 * (m : ℝ)) • deltaLinear m := sorry

/-- **[BSV17, Proposition 1], p. 4**: the actions of `∂_r²` and `r⁻¹∂_r` on `δ` are well-defined:
distributions `A = (∂_r²)δ` and `B = (r⁻¹∂_r)δ` with `r⁻¹∂_rδ + (∂_r²)δ = (−m)(r⁻¹∂_r)δ` and
`Δδ = (∂_r²)δ + (m − 1)(r⁻¹∂_r)δ` are `(∂_r²)δ = ½(m + 1)Δδ` and `(r⁻¹∂_r)δ = −½Δδ`. -/
theorem proposition_1 {m : ℕ} {A B : 𝓓(euclideanOpens m, ℝ) →ₗ[ℝ] ℝ}
    (h₁ : B + A = (-(m : ℝ)) • B)
    (h₂ : distLaplacian m (deltaLinear m) = A + ((m : ℝ) - 1) • B) :
    A = (1 / 2 * ((m : ℝ) + 1)) • distLaplacian m (deltaLinear m) ∧
      B = (-(1 / 2 : ℝ)) • distLaplacian m (deltaLinear m) := sorry

/-- **[BSV17, Proposition 1] and its proof, p. 4**: `(∂_r²)δ = ½(m + 1)Δδ` and
`(r⁻¹∂_r)δ = −½Δδ` satisfy the relations of the proof, `r⁻¹∂_rδ + (∂_r²)δ = (−m)(r⁻¹∂_r)δ`,
`Δδ = (∂_r²)δ + (m − 1)(r⁻¹∂_r)δ`, `r²(∂_r²)δ = m(m + 1)δ`, and `r²(r⁻¹∂_r)δ = (−m)δ = Eδ`. -/
theorem proposition_1_relations {m : ℕ} :
    (-(1 / 2 : ℝ)) • distLaplacian m (deltaLinear m) +
        (1 / 2 * ((m : ℝ) + 1)) • distLaplacian m (deltaLinear m) =
      (-(m : ℝ)) • (-(1 / 2 : ℝ)) • distLaplacian m (deltaLinear m) ∧
    distLaplacian m (deltaLinear m) =
      (1 / 2 * ((m : ℝ) + 1)) • distLaplacian m (deltaLinear m) +
        ((m : ℝ) - 1) • (-(1 / 2 : ℝ)) • distLaplacian m (deltaLinear m) ∧
    distNormSqMul m ((1 / 2 * ((m : ℝ) + 1)) • distLaplacian m (deltaLinear m)) =
      ((m : ℝ) * (m + 1)) • deltaLinear m ∧
    distNormSqMul m ((-(1 / 2 : ℝ)) • distLaplacian m (deltaLinear m)) =
      (-(m : ℝ)) • deltaLinear m := sorry

/-- **[BSV17, Remark 1], p. 5**: the results of Proposition 1 are consistent with the Laplace
operator in spherical coordinates: `(∂_r²)δ + (m − 1)(r⁻¹∂_r)δ = ½(m + 1)Δδ + (m − 1)(−½)Δδ = Δδ`. -/
theorem remark_1 {m : ℕ} :
    (1 / 2 * ((m : ℝ) + 1)) • distLaplacian m (deltaLinear m) +
        ((m : ℝ) - 1) • (-(1 / 2 : ℝ)) • distLaplacian m (deltaLinear m) =
      distLaplacian m (deltaLinear m) := sorry

/-- **[BSV17, Proposition 2], p. 5**: the action of `ω∂_r` on `δ` is well-defined and
`(ω∂_r)δ = ∂δ = ∑ⱼ eⱼ∂ⱼδ`: `∂δ` solves the division problem `x S = −Eδ`, the scalar part of
`x ∂δ` being `−∑ⱼ xⱼ∂ⱼδ = −Eδ` and its bivector parts `xⱼ∂ₖδ − xₖ∂ⱼδ`, `j ≠ k`, vanishing. -/
theorem proposition_2 {m : ℕ} :
    -∑ j, distCoordMul m j (distCoordDeriv m j (deltaLinear m)) = -distEuler m (deltaLinear m) ∧
      ∀ j k : Fin m, j ≠ k → distCoordMul m j (distCoordDeriv m k (deltaLinear m)) -
        distCoordMul m k (distCoordDeriv m j (deltaLinear m)) = 0 := sorry

/-- **[BSV17, Remark 2], p. 5**: Proposition 2 componentwise, `(ωⱼ∂_r)δ = ∂ⱼδ`: the components
`∂ₖδ` satisfy `xⱼ∂ₖδ = −δⱼₖδ`. -/
theorem remark_2 {m : ℕ} (j k : Fin m) :
    distCoordMul m j (distCoordDeriv m k (deltaLinear m)) =
      (-(if j = k then 1 else 0 : ℝ)) • deltaLinear m := sorry

/-- **[BSV17, Corollary 1], p. 5**, the scalar formula: for all `k ∈ ℕ`,
`(−1)ᵏ ∂_r^{2k}δ(x) = (1/(2ᵏ k!)) (m + 1)(m + 3)⋯(m + 2k − 1) ∂^{2k}δ(x)`, `∂^{2k}δ = (−1)ᵏΔᵏδ`,
where `Pₖ = ∂_r^{2k}δ`, `P₀ = δ`, and `Pₖ₊₁ = ∂_r²Pₖ`, `Bₖ = r⁻¹∂_rPₖ` satisfy the relations of
Proposition 1 on `Pₖ`. -/
theorem corollary_1 {m : ℕ} {P B : ℕ → 𝓓(euclideanOpens m, ℝ) →ₗ[ℝ] ℝ}
    (h₀ : P 0 = deltaLinear m) (h₁ : ∀ k, B k + P (k + 1) = (-((m : ℝ) + 2 * k)) • B k)
    (h₂ : ∀ k, distLaplacian m (P k) = P (k + 1) + ((m : ℝ) - 1) • B k) (k : ℕ) :
    ((-1 : ℝ) ^ k) • P k =
      (1 / (2 ^ k * (k.factorial : ℝ)) * ∏ j ∈ Finset.range k, ((m : ℝ) + 2 * j + 1)) •
        ((-1 : ℝ) ^ k) • (distLaplacian m)^[k] (deltaLinear m) := sorry

/-- **[BSV17, Corollary 1], p. 5**, the values satisfy the iterated relations:
`Pₖ = ∂_r^{2k}δ = (m + 1)(m + 3)⋯(m + 2k − 1)/(2ᵏ k!) Δᵏδ` satisfies `EPₖ = −(m + 2k)Pₖ`,
`r²Pₖ₊₁ = E(EPₖ) − EPₖ`, and `ΔPₖ = Pₖ₊₁ + (m − 1)Bₖ` with `Bₖ = −Pₖ₊₁/(m + 2k + 1)`. -/
theorem corollary_1_relations {m : ℕ} (k : ℕ) :
    distEuler m ((1 / (2 ^ k * (k.factorial : ℝ)) *
        ∏ j ∈ Finset.range k, ((m : ℝ) + 2 * j + 1)) • (distLaplacian m)^[k] (deltaLinear m)) =
      (-((m : ℝ) + 2 * k)) • (1 / (2 ^ k * (k.factorial : ℝ)) *
        ∏ j ∈ Finset.range k, ((m : ℝ) + 2 * j + 1)) • (distLaplacian m)^[k] (deltaLinear m) ∧
    distNormSqMul m ((1 / (2 ^ (k + 1) * ((k + 1).factorial : ℝ)) *
        ∏ j ∈ Finset.range (k + 1), ((m : ℝ) + 2 * j + 1)) •
          (distLaplacian m)^[k + 1] (deltaLinear m)) =
      distEuler m (distEuler m ((1 / (2 ^ k * (k.factorial : ℝ)) *
          ∏ j ∈ Finset.range k, ((m : ℝ) + 2 * j + 1)) • (distLaplacian m)^[k] (deltaLinear m))) -
        distEuler m ((1 / (2 ^ k * (k.factorial : ℝ)) *
          ∏ j ∈ Finset.range k, ((m : ℝ) + 2 * j + 1)) • (distLaplacian m)^[k] (deltaLinear m)) ∧
    distLaplacian m ((1 / (2 ^ k * (k.factorial : ℝ)) *
        ∏ j ∈ Finset.range k, ((m : ℝ) + 2 * j + 1)) • (distLaplacian m)^[k] (deltaLinear m)) =
      (1 / (2 ^ (k + 1) * ((k + 1).factorial : ℝ)) *
          ∏ j ∈ Finset.range (k + 1), ((m : ℝ) + 2 * j + 1)) •
          (distLaplacian m)^[k + 1] (deltaLinear m) +
        ((m : ℝ) - 1) • (-(1 / ((m : ℝ) + 2 * k + 1))) •
          (1 / (2 ^ (k + 1) * ((k + 1).factorial : ℝ)) *
            ∏ j ∈ Finset.range (k + 1), ((m : ℝ) + 2 * j + 1)) •
            (distLaplacian m)^[k + 1] (deltaLinear m) := sorry

/-- **[BSV17, Corollary 2], p. 5**: for all `k ∈ ℕ`, `(r⁻¹∂_r)ᵏδ(x) = (−1)ᵏ Δᵏδ(x)/(2ᵏ k!)`,
where `Sₖ = (r⁻¹∂_r)ᵏδ`, `S₀ = δ`, and `Sₖ₊₁ = r⁻¹∂_rSₖ`, `Aₖ = ∂_r²Sₖ` satisfy the relations of
Proposition 1 on `Sₖ`. -/
theorem corollary_2 {m : ℕ} {S A : ℕ → 𝓓(euclideanOpens m, ℝ) →ₗ[ℝ] ℝ}
    (h₀ : S 0 = deltaLinear m) (h₁ : ∀ k, S (k + 1) + A k = (-((m : ℝ) + 2 * k)) • S (k + 1))
    (h₂ : ∀ k, distLaplacian m (S k) = A k + ((m : ℝ) - 1) • S (k + 1)) (k : ℕ) :
    S k = ((-1) ^ k / (2 ^ k * (k.factorial : ℝ))) • (distLaplacian m)^[k] (deltaLinear m) := sorry

/-- **[BSV17, Corollary 2], p. 5**, the values satisfy the iterated relations:
`Sₖ = (r⁻¹∂_r)ᵏδ = (−1)ᵏ Δᵏδ/(2ᵏ k!)` satisfies `ESₖ = −(m + 2k)Sₖ`, `r²Sₖ₊₁ = ESₖ`, and
`ΔSₖ = Aₖ + (m − 1)Sₖ₊₁` with `Aₖ = −(m + 2k + 1)Sₖ₊₁`. -/
theorem corollary_2_relations {m : ℕ} (k : ℕ) :
    distEuler m (((-1) ^ k / (2 ^ k * (k.factorial : ℝ))) • (distLaplacian m)^[k] (deltaLinear m)) =
      (-((m : ℝ) + 2 * k)) •
        ((-1) ^ k / (2 ^ k * (k.factorial : ℝ))) • (distLaplacian m)^[k] (deltaLinear m) ∧
    distNormSqMul m (((-1) ^ (k + 1) / (2 ^ (k + 1) * ((k + 1).factorial : ℝ))) •
        (distLaplacian m)^[k + 1] (deltaLinear m)) =
      distEuler m (((-1) ^ k / (2 ^ k * (k.factorial : ℝ))) • (distLaplacian m)^[k] (deltaLinear m)) ∧
    distLaplacian m (((-1) ^ k / (2 ^ k * (k.factorial : ℝ))) • (distLaplacian m)^[k] (deltaLinear m)) =
      (-((m : ℝ) + 2 * k + 1)) • ((-1) ^ (k + 1) / (2 ^ (k + 1) * ((k + 1).factorial : ℝ))) •
          (distLaplacian m)^[k + 1] (deltaLinear m) +
        ((m : ℝ) - 1) • ((-1) ^ (k + 1) / (2 ^ (k + 1) * ((k + 1).factorial : ℝ))) •
          (distLaplacian m)^[k + 1] (deltaLinear m) := sorry

/-- **[BSV17, §3, the identity (i) before Proposition 3], p. 6**: with `k ≥ l`,
`x^{2l} ∂^{2k}δ(x) = (2k)(2k − 2)⋯(2k − 2l + 2)(m + 2k − 2)(m + 2k − 4)⋯(m + 2k − 2l) ∂^{2k−2l}δ(x)`,
with `x^{2l} = (−1)ˡr^{2l}` and `∂^{2k} = (−1)ᵏΔᵏ`. -/
theorem identity_i {m k l : ℕ} (hl : l ≤ k) :
    ((-1 : ℝ) ^ l) • (distNormSqMul m)^[l] (((-1 : ℝ) ^ k) • (distLaplacian m)^[k] (deltaLinear m)) =
      ((∏ i ∈ Finset.range l, (2 * (k : ℝ) - 2 * i)) *
          ∏ i ∈ Finset.range l, ((m : ℝ) + 2 * k - 2 - 2 * i)) •
        ((-1 : ℝ) ^ (k - l)) • (distLaplacian m)^[k - l] (deltaLinear m) := sorry

/-- **[BSV17, §3, the identity (ii) before Proposition 3], p. 6**: with `k ≥ l`,
`x^{2l+1} ∂^{2k}δ(x) = (2k)(2k − 2)⋯(2k − 2l)(m + 2k − 2)(m + 2k − 4)⋯(m + 2k − 2l)
∂^{2k−2l−1}δ(x)`, in the components `j`; for `k = l` both sides vanish. -/
theorem identity_ii {m k l : ℕ} (hl : l ≤ k) (j : Fin m) :
    ((-1 : ℝ) ^ l) • (distNormSqMul m)^[l]
        (distCoordMul m j (((-1 : ℝ) ^ k) • (distLaplacian m)^[k] (deltaLinear m))) =
      ((∏ i ∈ Finset.range (l + 1), (2 * (k : ℝ) - 2 * i)) *
          ∏ i ∈ Finset.range l, ((m : ℝ) + 2 * k - 2 - 2 * i)) •
        ((-1 : ℝ) ^ (k - l - 1)) •
          (distLaplacian m)^[k - l - 1] (distCoordDeriv m j (deltaLinear m)) := sorry

/-- **[BSV17, §3, the identity (iii) before Proposition 3], p. 6**: with `k ≥ l`,
`x^{2l} ∂^{2k+1}δ(x) = (2k)(2k − 2)⋯(2k − 2l + 2)(m + 2k)(m + 2k − 2)⋯(m + 2k − 2l + 2)
∂^{2k−2l+1}δ(x)`, in the components `j`. -/
theorem identity_iii {m k l : ℕ} (hl : l ≤ k) (j : Fin m) :
    ((-1 : ℝ) ^ l) • (distNormSqMul m)^[l]
        (((-1 : ℝ) ^ k) • (distLaplacian m)^[k] (distCoordDeriv m j (deltaLinear m))) =
      ((∏ i ∈ Finset.range l, (2 * (k : ℝ) - 2 * i)) *
          ∏ i ∈ Finset.range l, ((m : ℝ) + 2 * k - 2 * i)) •
        ((-1 : ℝ) ^ (k - l)) • (distLaplacian m)^[k - l] (distCoordDeriv m j (deltaLinear m)) := sorry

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
        distCoordMul m j ((distLaplacian m)^[k] (distCoordDeriv m i (deltaLinear m)))) = 0 := sorry

/-- **[BSV17, Proposition 3 (i)], p. 6**: with `k ≥ l`,
`r^{2l} ∂_r^{2k}δ(x) = (−1)^{k+l} (1/(2^{k−l}(k − l)!)) (m + 1)(m + 3)⋯(m + 2k − 1)
(m + 2k − 2)(m + 2k − 4)⋯(m + 2k − 2l) ∂^{2k−2l}δ(x)`, `∂^{2k−2l}δ = (−1)^{k−l}Δ^{k−l}δ`, where
`∂_r^{2k}δ = Pₖ` is determined by the iterated relations of Corollary 1. -/
theorem proposition_3_i {m : ℕ} {P B : ℕ → 𝓓(euclideanOpens m, ℝ) →ₗ[ℝ] ℝ}
    (h₀ : P 0 = deltaLinear m) (h₁ : ∀ k, B k + P (k + 1) = (-((m : ℝ) + 2 * k)) • B k)
    (h₂ : ∀ k, distLaplacian m (P k) = P (k + 1) + ((m : ℝ) - 1) • B k) {k l : ℕ} (hl : l ≤ k) :
    (distNormSqMul m)^[l] (P k) =
      ((-1 : ℝ) ^ (k + l) * (1 / (2 ^ (k - l) * ((k - l).factorial : ℝ))) *
          (∏ j ∈ Finset.range k, ((m : ℝ) + 2 * j + 1)) *
          ∏ i ∈ Finset.range l, ((m : ℝ) + 2 * k - 2 - 2 * i)) •
        ((-1 : ℝ) ^ (k - l)) • (distLaplacian m)^[k - l] (deltaLinear m) := sorry

end CliffordAnalysis.Comparator.BSV17
