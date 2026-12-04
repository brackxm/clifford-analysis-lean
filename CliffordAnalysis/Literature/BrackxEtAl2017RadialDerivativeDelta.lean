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
# [BSV17]: On the radial derivative of the delta distribution

F. Brackx, F. Sommen and J. Vindas, "On the radial derivative of the delta distribution,"
*Complex Analysis and Operator Theory* 11(5) (2017), 1035–1057; read in the authors' preprint of
2018-03-01 (21 pages), whose pagination does not match the 23 printed pages, so that no fixed
offset carries one to the other; the pages cited are the preprint's, the printed pages not being
at hand.

The paper's results of §§2–3 the library proves, each stated as the paper states it and proved by
one declaration of the library.  The paper's setting is `ℝ^m` with `x = rω`, `r = |x|`,
`ω ∈ S^{m−1}`, the Clifford algebra `ℝ_{0,m}`, `x = ∑ⱼ eⱼxⱼ`, the Dirac operator
`∂ = ∑ⱼ eⱼ∂ⱼ = ω∂_r + r⁻¹∂_ω`, the Euler operator `E = ∑ⱼ xⱼ∂ⱼ = r∂_r`, the Laplacian
`Δ = −∂² = ∂_r² + (m − 1)r⁻¹∂_r + r⁻²Δ*`, the angular momentum operator
`Γ = −x ∧ ∂ = −∑_{j<k} eⱼeₖ(xⱼ∂ₖ − xₖ∂ⱼ)`, and `⟨δ, φ⟩ = φ(0)`.  The library's: real distributions
are linear functionals `𝓓(euclideanOpens m, ℝ) →ₗ[ℝ] ℝ` on the test functions on
`EuclideanPoint m`, `δ` is `deltaLinear m`, and `xⱼT`, `r²T`, `∂ₖT`, `ΔT`, `ET` are
`distCoordMul m j T`, `distNormSqMul m T`, `distCoordDeriv m k T`, `distLaplacian m T`,
`distEuler m T` (`⟨xⱼT, φ⟩ = ⟨T, xⱼφ⟩`, `⟨∂ₖT, φ⟩ = −⟨T, ∂ₖφ⟩`, `⟨ΔT, φ⟩ = ⟨T, Δφ⟩`); `Δᵏδ` is the
iterate `(distLaplacian m)^[k] (deltaLinear m)`, and `r^{2l}T` the iterate of `distNormSqMul m`.

The paper defines no `∂_r` on distributions.  Its §3 derives the "legal" actions of `∂_r²`,
`r⁻¹∂_r` and `ω∂_r` on `δ` by formal rules, from `Eδ = (r∂_r)δ = −mδ`, `∂_ωδ = 0` and the forms of
`Δ` and `∂` in spherical coordinates, and calls them well-defined.  Following the author's choice
(2026-10-28), "well-defined" is formalized relationally: distributions `A`, `B` standing for
`(∂_r²)δ` and `(r⁻¹∂_r)δ` that satisfy the relations the paper's proof uses are the values it finds
(uniqueness), and these values satisfy all the relations the paper uses, including `r²A = m(m + 1)δ`
and `r²B = −mδ = Eδ` as identities of distributions (existence).  The iterates of Corollaries 1–2
and Proposition 3 (i) are read the same way: the values solve the recurrences the paper iterates,
and the recurrences determine them.

Where the formal statement departs from the paper:

* the relations are stated with the formal rules already applied: the paper's
  `r⁻¹∂_r(r∂_r)δ = (−m) r⁻¹∂_rδ`, expanded to `r⁻¹∂_rδ + (∂_r²)δ = (−m)(r⁻¹∂_r)δ`, is the
  hypothesis `B + A = (−m)B`, and `Δδ = (∂_r²)δ + (m − 1)(r⁻¹∂_r)δ` is `Δδ = A + (m − 1)B`; the
  uniqueness is read off these two linear relations, not through the paper's general solution
  `½(m + 1)Δδ + S₁` of `r²(∂_r²)δ = m(m + 1)δ` with `S₁ = c₀δ + ∑ⱼ cⱼ∂ⱼδ`, which needs the
  structure of distributions supported at the origin, and the paper's `S₁ = 0` is the uniqueness;
* the iterations of Corollaries 1–2 and Proposition 3 (i) are read as the relations of
  Proposition 1 on `Δᵏδ`, homogeneous of degree `−m − 2k`, with `(−m)` replaced by `−(m + 2k)`:
  `Sₖ₊₁ = r⁻¹∂_r Sₖ`, `Pₖ₊₁ = ∂_r² Pₖ`, the auxiliary `Aₖ = ∂_r² Sₖ`, `Bₖ = r⁻¹∂_r Pₖ`;
  the paper says only "by iterated application";
* distributions are real linear functionals without topology; Proposition 2, which has no
  formula to verify beyond `∂ = ω∂_r + r⁻¹∂_ω` and `∂_ωδ = 0`, is stated as the property that
  defines `(ω∂_r)δ` in [Bra18, Definition 1]: `∂δ` solves the division problem `x S = −Eδ`, in the
  scalar part `−∑ⱼ xⱼ∂ⱼδ = −Eδ` and the bivector parts `xⱼ∂ₖδ − xₖ∂ⱼδ = 0` of the Clifford
  product; the division problem alone does not determine `S`, since `xⱼδ = 0`
  (`distCoordMul_delta`);
* Remark 2 is stated through its components: the paper's `(ωⱼ∂_r)δ = ∂ⱼδ` is read through
  `xⱼ∂ₖδ = −δⱼₖδ`, which the components of `∂δ` satisfy; its consistency check with
  `∂_ω(ω) = 1 − m` is not restated;
* `Γδ = 0` is stated through its components: `(xⱼ∂ₖ − xₖ∂ⱼ)δ = 0` for `j < k`;
* `∂^{2k}δ` is written `(−1)ᵏΔᵏδ` (`∂² = −Δ`) and `x^{2l}` as `(−1)ˡ r^{2l}` (`x² = −r²`); the
  Clifford-valued distributions of the identities (ii)–(iv) before Proposition 3 are stated through
  their components, with `x^{2l+1} = (−1)ˡr^{2l}x`, `∂^{2k+1}δ = ∑ⱼ eⱼ(−1)ᵏΔᵏ∂ⱼδ`, the product of the
  vectors `x` and `∑ⱼ eⱼSⱼ` having the scalar part `−∑ⱼ xⱼSⱼ` and the bivector parts `xⱼSₖ − xₖSⱼ`;
* not restated: Corollary 1 apart from its scalar formula `(−1)ᵏ∂_r^{2k}δ = …∂^{2k}δ`, that is
  `(ω∂_r)^{2k}δ`, `(ω∂_r)^{2k+1}δ` and the formulas for `(ω∂_r)∂^{2k}δ`, `(ω∂_r)∂^{2k+1}δ`, which
  involve multiplication by `ω`; Proposition 3 (ii)–(iv), with odd powers of `r` or `∂_r`, which
  are signumdistributions (§7) — the signumdistributions of `ClassicalAnalysis/RadialDistribution/Signum.lean` are
  functionals on `ωD(ℝ^m)` and do not give `rT`, `ωT` or `∂_r` of a (signum)distribution; the
  invariances `δ(Ax) = δ(x)`, `A ∈ SO(m)`, `δ(−x) = δ(x)` and `δ(ax) = |a|^{−m}δ(x)` of §1, which need
  the composition of a distribution with a linear map; `∂_ωδ = 0` and `Δ*δ = 0` of §3, which need
  the angular operators on distributions; the rest of §1, and §2 apart from `Eδ = −mδ`, `Γδ = 0` and the cartesian derivatives of `δ`;
  and §§4–9: the Hilbert transform
  approach to `∂_rδ`, the physics approach of §5, the spherical representation of a distribution,
  the signumdistributions and their calculus, none of which the library builds for [BSV17].

This file is [BSV17]'s reference key: `references.md` points here and records how the paper was
read.
-/

@[expose] public section

noncomputable section

open scoped Distributions

open ClassicalAnalysis

namespace CliffordAnalysis.BSV17

/-! ### §2: the delta distribution in cartesian coordinates -/

/-- **[BSV17, §2], p. 3**: the action of the angular momentum operator
`Γ = −∑_{j<k} eⱼeₖ(xⱼ∂ₖ − xₖ∂ⱼ)` on the delta distribution, `Γδ(x) = 0`: its components
`(xⱼ∂ₖ − xₖ∂ⱼ)δ`, `j < k`, vanish. -/
theorem section_2_gamma_delta {m : ℕ} (j k : Fin m) (hjk : j < k) :
    distCoordMul m j (distCoordDeriv m k (deltaLinear m)) -
      distCoordMul m k (distCoordDeriv m j (deltaLinear m)) = 0 :=
  coordMul_coordDeriv_delta_division.2 j k hjk.ne

/-- **[BSV17, §2], p. 2**: the cartesian derivatives of `δ`,
`⟨∂ˢ_{xⱼ}δ, φ⟩ = (−1)ˢ⟨δ, ∂ˢ_{xⱼ}φ⟩ = (−1)ˢ{∂ˢ_{xⱼ}φ(x)}|_{x=0}`. -/
theorem section_2_derivatives {m : ℕ} (j : Fin m) (s : ℕ) (φ : 𝓓(euclideanOpens m, ℝ)) :
    (distCoordDeriv m j)^[s] (deltaLinear m) φ = (-1) ^ s * (coordDeriv j)^[s] ⇑φ 0 :=
  distCoordDeriv_iterate_delta_apply j s φ

/-! ### §3: the delta distribution in spherical coordinates -/

/-- **[BSV17, §3], p. 3**: the basic formula `Eδ(x) = (r∂_r)δ(x) = (−m)δ(x)`. -/
theorem section_3_euler_delta {m : ℕ} :
    distEuler m (deltaLinear m) = (-(m : ℝ)) • deltaLinear m :=
  distEuler_delta

/-- **[BSV17, proof of Proposition 1], p. 4**: `r²δ = 0` and `r²∂ⱼδ = 0`. -/
theorem proposition_1_proof {m : ℕ} :
    distNormSqMul m (deltaLinear m) = 0 ∧
      ∀ j : Fin m, distNormSqMul m (distCoordDeriv m j (deltaLinear m)) = 0 :=
  ⟨distNormSqMul_delta, distNormSqMul_coordDeriv_delta⟩

/-- **[BSV17, proof of Proposition 1], p. 4**:
`r²Δδ = (x₁² + ⋯ + x_m²)(∂²_{x₁} + ⋯ + ∂²_{x_m})δ = 2mδ`. -/
theorem proposition_1_proof_normSq_laplacian {m : ℕ} :
    distNormSqMul m (distLaplacian m (deltaLinear m)) = (2 * (m : ℝ)) • deltaLinear m := by
  simpa using distNormSqMul_laplacian_iterate_succ_delta (m := m) 0

/-- **[BSV17, Proposition 1], p. 4**: the actions of `∂_r²` and `r⁻¹∂_r` on `δ` are well-defined:
distributions `A = (∂_r²)δ` and `B = (r⁻¹∂_r)δ` with `r⁻¹∂_rδ + (∂_r²)δ = (−m)(r⁻¹∂_r)δ` and
`Δδ = (∂_r²)δ + (m − 1)(r⁻¹∂_r)δ` are `(∂_r²)δ = ½(m + 1)Δδ` and `(r⁻¹∂_r)δ = −½Δδ`. -/
theorem proposition_1 {m : ℕ} {A B : 𝓓(euclideanOpens m, ℝ) →ₗ[ℝ] ℝ}
    (h₁ : B + A = (-(m : ℝ)) • B)
    (h₂ : distLaplacian m (deltaLinear m) = A + ((m : ℝ) - 1) • B) :
    A = (1 / 2 * ((m : ℝ) + 1)) • distLaplacian m (deltaLinear m) ∧
      B = (-(1 / 2 : ℝ)) • distLaplacian m (deltaLinear m) :=
  radialSecond_radialFirstOverR_delta_unique h₁ h₂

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
      (-(m : ℝ)) • deltaLinear m :=
  radialSecond_radialFirstOverR_delta_relations

/-- **[BSV17, Remark 1], p. 5**: the results of Proposition 1 are consistent with the Laplace
operator in spherical coordinates: `(∂_r²)δ + (m − 1)(r⁻¹∂_r)δ = ½(m + 1)Δδ + (m − 1)(−½)Δδ = Δδ`. -/
theorem remark_1 {m : ℕ} :
    (1 / 2 * ((m : ℝ) + 1)) • distLaplacian m (deltaLinear m) +
        ((m : ℝ) - 1) • (-(1 / 2 : ℝ)) • distLaplacian m (deltaLinear m) =
      distLaplacian m (deltaLinear m) :=
  radialSecond_add_radialFirstOverR_delta_dist

/-- **[BSV17, Proposition 2], p. 5**: the action of `ω∂_r` on `δ` is well-defined and
`(ω∂_r)δ = ∂δ = ∑ⱼ eⱼ∂ⱼδ`: `∂δ` solves the division problem `x S = −Eδ`, the scalar part of
`x ∂δ` being `−∑ⱼ xⱼ∂ⱼδ = −Eδ` and its bivector parts `xⱼ∂ₖδ − xₖ∂ⱼδ`, `j ≠ k`, vanishing. -/
theorem proposition_2 {m : ℕ} :
    -∑ j, distCoordMul m j (distCoordDeriv m j (deltaLinear m)) = -distEuler m (deltaLinear m) ∧
      ∀ j k : Fin m, j ≠ k → distCoordMul m j (distCoordDeriv m k (deltaLinear m)) -
        distCoordMul m k (distCoordDeriv m j (deltaLinear m)) = 0 :=
  coordMul_coordDeriv_delta_division

/-- **[BSV17, Remark 2], p. 5**: Proposition 2 componentwise, `(ωⱼ∂_r)δ = ∂ⱼδ`: the components
`∂ₖδ` satisfy `xⱼ∂ₖδ = −δⱼₖδ`. -/
theorem remark_2 {m : ℕ} (j k : Fin m) :
    distCoordMul m j (distCoordDeriv m k (deltaLinear m)) =
      (-(if j = k then 1 else 0 : ℝ)) • deltaLinear m :=
  distCoordMul_distCoordDeriv_delta j k

/-- **[BSV17, Corollary 1], p. 5**, the scalar formula: for all `k ∈ ℕ`,
`(−1)ᵏ ∂_r^{2k}δ(x) = (1/(2ᵏ k!)) (m + 1)(m + 3)⋯(m + 2k − 1) ∂^{2k}δ(x)`, `∂^{2k}δ = (−1)ᵏΔᵏδ`,
where `Pₖ = ∂_r^{2k}δ`, `P₀ = δ`, and `Pₖ₊₁ = ∂_r²Pₖ`, `Bₖ = r⁻¹∂_rPₖ` satisfy the relations of
Proposition 1 on `Pₖ`. -/
theorem corollary_1 {m : ℕ} {P B : ℕ → 𝓓(euclideanOpens m, ℝ) →ₗ[ℝ] ℝ}
    (h₀ : P 0 = deltaLinear m) (h₁ : ∀ k, B k + P (k + 1) = (-((m : ℝ) + 2 * k)) • B k)
    (h₂ : ∀ k, distLaplacian m (P k) = P (k + 1) + ((m : ℝ) - 1) • B k) (k : ℕ) :
    ((-1 : ℝ) ^ k) • P k =
      (1 / (2 ^ k * (k.factorial : ℝ)) * ∏ j ∈ Finset.range k, ((m : ℝ) + 2 * j + 1)) •
        ((-1 : ℝ) ^ k) • (distLaplacian m)^[k] (deltaLinear m) :=
  radialSecond_pow_delta_unique h₀ h₁ h₂ k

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
            (distLaplacian m)^[k + 1] (deltaLinear m) :=
  radialSecond_pow_delta_relations k

/-- **[BSV17, Corollary 2], p. 5**: for all `k ∈ ℕ`, `(r⁻¹∂_r)ᵏδ(x) = (−1)ᵏ Δᵏδ(x)/(2ᵏ k!)`,
where `Sₖ = (r⁻¹∂_r)ᵏδ`, `S₀ = δ`, and `Sₖ₊₁ = r⁻¹∂_rSₖ`, `Aₖ = ∂_r²Sₖ` satisfy the relations of
Proposition 1 on `Sₖ`. -/
theorem corollary_2 {m : ℕ} {S A : ℕ → 𝓓(euclideanOpens m, ℝ) →ₗ[ℝ] ℝ}
    (h₀ : S 0 = deltaLinear m) (h₁ : ∀ k, S (k + 1) + A k = (-((m : ℝ) + 2 * k)) • S (k + 1))
    (h₂ : ∀ k, distLaplacian m (S k) = A k + ((m : ℝ) - 1) • S (k + 1)) (k : ℕ) :
    S k = ((-1) ^ k / (2 ^ k * (k.factorial : ℝ))) • (distLaplacian m)^[k] (deltaLinear m) :=
  radialFirstOverR_pow_delta_unique h₀ h₁ h₂ k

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
          (distLaplacian m)^[k + 1] (deltaLinear m) :=
  radialFirstOverR_pow_delta_relations k

/-- **[BSV17, §3, the identity (i) before Proposition 3], p. 6**: with `k ≥ l`,
`x^{2l} ∂^{2k}δ(x) = (2k)(2k − 2)⋯(2k − 2l + 2)(m + 2k − 2)(m + 2k − 4)⋯(m + 2k − 2l) ∂^{2k−2l}δ(x)`,
with `x^{2l} = (−1)ˡr^{2l}` and `∂^{2k} = (−1)ᵏΔᵏ`. -/
theorem identity_i {m k l : ℕ} (hl : l ≤ k) :
    ((-1 : ℝ) ^ l) • (distNormSqMul m)^[l] (((-1 : ℝ) ^ k) • (distLaplacian m)^[k] (deltaLinear m)) =
      ((∏ i ∈ Finset.range l, (2 * (k : ℝ) - 2 * i)) *
          ∏ i ∈ Finset.range l, ((m : ℝ) + 2 * k - 2 - 2 * i)) •
        ((-1 : ℝ) ^ (k - l)) • (distLaplacian m)^[k - l] (deltaLinear m) :=
  coordSq_pow_dirac_pow_delta hl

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
  coordSq_pow_coordMul_dirac_pow_delta hl j

/-- **[BSV17, §3, the identity (iii) before Proposition 3], p. 6**: with `k ≥ l`,
`x^{2l} ∂^{2k+1}δ(x) = (2k)(2k − 2)⋯(2k − 2l + 2)(m + 2k)(m + 2k − 2)⋯(m + 2k − 2l + 2)
∂^{2k−2l+1}δ(x)`, in the components `j`. -/
theorem identity_iii {m k l : ℕ} (hl : l ≤ k) (j : Fin m) :
    ((-1 : ℝ) ^ l) • (distNormSqMul m)^[l]
        (((-1 : ℝ) ^ k) • (distLaplacian m)^[k] (distCoordDeriv m j (deltaLinear m))) =
      ((∏ i ∈ Finset.range l, (2 * (k : ℝ) - 2 * i)) *
          ∏ i ∈ Finset.range l, ((m : ℝ) + 2 * k - 2 * i)) •
        ((-1 : ℝ) ^ (k - l)) • (distLaplacian m)^[k - l] (distCoordDeriv m j (deltaLinear m)) :=
  coordSq_pow_dirac_pow_coordDeriv_delta hl j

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
  coordSq_pow_coordMul_dirac_pow_coordDeriv_delta hl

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
        ((-1 : ℝ) ^ (k - l)) • (distLaplacian m)^[k - l] (deltaLinear m) :=
  normSq_pow_radialSecond_pow_delta h₀ h₁ h₂ hl

end CliffordAnalysis.BSV17
