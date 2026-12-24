/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Hermitian.HolderHilbertTransform
public import Mathlib.MeasureTheory.Measure.Hausdorff

/-!
# The comparator challenge: [ABBDeSS12]

Generated from `CliffordAnalysis/Literature/AbreuBlayaEtAl2012HolderNormEstimate.lean`, not written by hand:
its statements, word for word, with `sorry`, importing what it imports.
-/

public section

open MeasureTheory Set Filter Topology Metric ClassicalAnalysis

open scoped ENNReal TensorProduct

namespace CliffordAnalysis.Comparator.ABBDeSS12

variable {n : ℕ}

local notation "𝔸" => ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + 1 + n + 1)
local notation "𝔼" => EuclideanPoint (n + 1 + n + 1)
local notation "𝔼₂" => EuclideanSpace ℝ (Fin (n + 1 + n + 1))

/-! ## §2: the Hermitean setting, norms, box dimension and Whitney cubes -/

/-- **[ABBDeSS12, Definition 1], p. 3**: `g` is (left) h-monogenic, `∂_Z g = 0 = ∂_{Z†} g`, iff
`∂_X g = 0 = ∂_{X|} g`. -/
theorem definition_1 (g : 𝔼 → 𝔸) (x : 𝔼) :
    (hDiracZ g x = 0 ∧ hDiracZDagger g x = 0) ↔ (cDirac g x = 0 ∧ cDiracJ g x = 0) := sorry

/-- **[ABBDeSS12, Definition 2], p. 3**: `G₁₂ = [[g₁, g₂], [g₂, g₁]]` is (left) H-monogenic iff
`𝒟_{(Z,Z†)} G₁₂ = O`, i.e. `∂_Z g₁ + ∂_{Z†} g₂ = 0 = ∂_{Z†} g₁ + ∂_Z g₂`. -/
theorem definition_2 (g₁ g₂ : 𝔼 → 𝔸) (x : 𝔼) :
    IsHMonogenicAt g₁ g₂ x ↔
      hDiracZ g₁ x + hDiracZDagger g₂ x = 0 ∧ hDiracZDagger g₁ x + hDiracZ g₂ x = 0 := sorry

/-- **[ABBDeSS12, §2.2], p. 3**: `‖G₁₂‖ = max{|g₁|, |g₂|}`, `|λ| = (∑_A |λ_A|²)^{1/2}`; the Hölder
norm is `‖G₁₂‖_{α,E} = max_E ‖G₁₂‖ + |G₁₂|_{α,E}`. -/
theorem section_2_2 (G : 𝔸 × 𝔸) (α : ℝ) (E : Set 𝔼₂) (F : 𝔼₂ → 𝔸 × 𝔸) :
    hMatNorm n G = max (hAbs G.1) (hAbs G.2) ∧
      holderNorm (hMatNorm n) α E F = supNormOn (hMatNorm n) E F + holderSemi (hMatNorm n) α E F := sorry

/-- **[ABBDeSS12, Definition 3], p. 4**: `E` is `d`-summable iff `∫₀¹ N_E(τ) τ^{d−1} dτ < ∞`. -/
theorem definition_3 {X : Type*} [PseudoMetricSpace X] (E : Set X) (d : ℝ) :
    IsDSummable E d ↔
      ∫⁻ τ in Ioc (0 : ℝ) 1, coverNumber E τ * ENNReal.ofReal (τ ^ (d - 1)) < ∞ := sorry

/-- **[ABBDeSS12, Lemma 1], p. 4**: (i) a `d`-summable set has box dimension `α(E) ≤ d` (`d ≥ 0`);
(ii) a compact set with `α(E) < d` is `d`-summable; (iii) a `d`-summable set is
`(d + ε)`-summable for every `ε > 0`. -/
theorem lemma_1 {X : Type*} [PseudoMetricSpace X] (E : Set X) (d : ℝ) :
    (0 ≤ d → IsDSummable E d → upperBoxDim E ≤ d) ∧
      (IsCompact E → upperBoxDim E < d → IsDSummable E d) ∧
      (IsDSummable E d → ∀ ε > 0, IsDSummable E (d + ε)) := sorry

/-- **[ABBDeSS12, §2.3], p. 4**: the Whitney cubes cover `Ω`, `Ω = ⋃_{Q ∈ 𝒲} Q`. -/
theorem section_2_3_whitney {Ω : Set 𝔼₂} (hΩ : IsOpen Ω) {y : 𝔼₂} (hy : y ∈ Ω) :
    ∃ j l, IsWhitneyCube Ω j l ∧ y ∈ dyadicCube j l := sorry

/-- **[ABBDeSS12, Lemma 2], p. 4** (after Harrison–Norton): for `Ω` bounded with `d`-summable
boundary `Γ`, the `d`-sum `s(d) = ∑_{Q ∈ 𝒲} |Q|^d` of its Whitney decomposition is finite. -/
theorem lemma_2 {Ω : Set 𝔼₂} (hΩ : Bornology.IsBounded Ω) {d : ℝ}
    (hd : IsDSummable (frontier Ω) d) : whitneySum Ω d < ∞ := sorry

/-- **[ABBDeSS12, proof of Lemma 3], p. 5**: for `Γ` (ℓ) Ahlfors–David regular,
`c_Γ τ^{2n−1} P_Γ(τ/2)/2^{2n−1} ≤ ℋ^{2n−1}(Γ)` bounds the covering number:
`N_Γ(τ) ≤ 2^{2n−1} ℋ^{2n−1}(Γ) τ^{1−2n}/c_Γ` for `0 < τ ≤ 2|Γ|`. -/
theorem lemma_3_proof {Γ : Set 𝔼₂} (hΓ : IsClosed Γ) {cΓ : ℝ}
    (hAD : IsLowerADRegular μH[((n + 1 + n + 1 : ℕ) : ℝ) - 1] (((n + 1 + n + 1 : ℕ) : ℝ) - 1) cΓ Γ)
    (hc : 0 < cΓ) (hμ : μH[((n + 1 + n + 1 : ℕ) : ℝ) - 1] Γ ≠ ∞) {τ : ℝ} (hτ : 0 < τ)
    (hτd : τ / 2 ≤ diam Γ) :
    coverNumber Γ τ ≤ ENNReal.ofReal (2 ^ (((n + 1 + n + 1 : ℕ) : ℝ) - 1) *
      (μH[((n + 1 + n + 1 : ℕ) : ℝ) - 1] Γ).toReal / cΓ * τ ^ (-(((n + 1 + n + 1 : ℕ) : ℝ) - 1))) := sorry

/-- **[ABBDeSS12, Lemma 3], p. 5**: a compact `Γ`, (ℓ) Ahlfors–David regular (`ℋ^{2n−1}(Γ) < ∞`,
(1) with `c_Γ > 0`), is `(2n − 1 + ε)`-summable for all `ε > 0`; moreover there is `c`, depending
only on `n`, `c_Γ` and a bound `R ≥ |Γ|`, with `s(2n − 1 + ε) ≤ c ℋ^{2n−1}(Γ)/ε` for `0 < ε ≤ 1`
(departure: `R`, `ε ≤ 1`). -/
theorem lemma_3 {cΓ : ℝ} (hc : 0 < cΓ) (R : ℝ) :
    (∀ Γ : Set 𝔼₂, IsCompact Γ →
      IsLowerADRegular μH[((n + 1 + n + 1 : ℕ) : ℝ) - 1] (((n + 1 + n + 1 : ℕ) : ℝ) - 1) cΓ Γ →
      μH[((n + 1 + n + 1 : ℕ) : ℝ) - 1] Γ ≠ ∞ → ∀ ε > 0,
        IsDSummable Γ ((((n + 1 + n + 1 : ℕ) : ℝ) - 1) + ε)) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Ω : Set 𝔼₂, Bornology.IsBounded Ω →
      IsLowerADRegular μH[((n + 1 + n + 1 : ℕ) : ℝ) - 1] (((n + 1 + n + 1 : ℕ) : ℝ) - 1) cΓ
        (frontier Ω) → μH[((n + 1 + n + 1 : ℕ) : ℝ) - 1] (frontier Ω) ≠ ∞ →
      diam (frontier Ω) ≤ R → ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        whitneySum Ω (((n + 1 + n + 1 : ℕ) : ℝ) - 1 + ε) ≤
          ENNReal.ofReal (C * (μH[((n + 1 + n + 1 : ℕ) : ℝ) - 1] (frontier Ω)).toReal / ε) := sorry

/-! ## §3: the Hermitean Cauchy integral and Hilbert transform on a `d`-summable surface -/

/-- **[ABBDeSS12, Definition 4, (2)], p. 5**: the Hermitean Cauchy integral
`(C*_Γ G₁₂)(Y) = (−1)^{n(n+1)/2}(2i)ⁿ χ_Ω(Y) G̃₁₂(Y) − T_Ω 𝒟_{(Z,Z†)} G̃₁₂(Y)`, with the matrix
Teodorescu transform `T_Ω` and the Dirac matrix `𝒟_{(Z,Z†)}`. -/
theorem definition_4 (S : HermitianHolderCalculus n) (Ω : Set 𝔼₂) (G : 𝔼₂ → 𝔸 × 𝔸) (y : 𝔼₂) :
    S.cauchyStar Ω G y = hermConst n • Ω.indicator (S.ext (frontier Ω) G) y -
      matTeod n Ω (matDirac n (S.ext (frontier Ω) G)) y := sorry

/-- **[ABBDeSS12, (3) and Remark 1], p. 6**: `𝓗*_Γ G₁₂ = 2 (−1)^{n(n+1)/2}(2i)^{−n} (C*_Γ G₁₂)⁺ − G₁₂`
is `G₁₂ − 2 (−1)^{n(n+1)/2}(2i)^{−n} T_Ω 𝒟_{(Z,Z†)} G̃₁₂`. -/
theorem remark_1 (S : HermitianHolderCalculus n) (Ω : Set 𝔼₂) (G : 𝔼₂ → 𝔸 × 𝔸) (u : 𝔼₂) :
    S.hilbertStar Ω G u =
      G u - (2 * (hermConst n)⁻¹ : ℂ) • matTeod n Ω (matDirac n (S.ext (frontier Ω) G)) u := sorry

/-- **[ABBDeSS12, Theorem 1], p. 6** (from [ABBScS], with the paper's proof): `Ω` bounded open with
`d`-summable boundary, `0 ≤ d < 2n`, `α > d/2n` (4), `α ≤ 1`, `G₁₂ ∈ C^{0,α}(Γ)`: `C*_Γ G₁₂`
extends continuously to `closure Ω`, its trace being `(−1)^{n(n+1)/2}(2i)ⁿ G₁₂ − T_Ω 𝒟 G̃₁₂`; and
`𝓗*_Γ G₁₂ ∈ C^{0,β}(Γ)` whenever `β < (2nα − d)/(2n − d)`. -/
theorem theorem_1 (S : HermitianHolderCalculus n) {α d : ℝ} (hd : 0 ≤ d)
    (hdm : d < (n + 1 + n + 1 : ℕ)) (hαd : d / (n + 1 + n + 1 : ℕ) < α) (hα1 : α ≤ 1)
    {Ω : Set 𝔼₂} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hne : Ω.Nonempty)
    (hsum : IsDSummable (frontier Ω) d) {G : 𝔼₂ → 𝔸 × 𝔸}
    (hG : holderNorm S.ν α (frontier Ω) G < ∞) :
    (∀ u ∈ frontier Ω, Tendsto (fun y => S.ν (S.cauchyStar Ω G y - S.cauchyTrace Ω G u))
      (𝓝[Ω] u) (𝓝 0)) ∧
    ∀ β, 0 < β → β < ((n + 1 + n + 1 : ℕ) * α - d) / ((n + 1 + n + 1 : ℕ) - d) →
      holderNorm S.ν β (frontier Ω) (S.hilbertStar Ω G) < ∞ := sorry

/-- **[ABBDeSS12, proof of Theorem 1], p. 6**: for `2n < p < (2n − d)/(1 − α)` (one such `p`),
`𝒟G̃₁₂ ∈ L_p(Ω)` and `T_Ω 𝒟 G̃₁₂ ∈ C^{0,(p−2n)/p}(ℝ^{2n})`. -/
theorem theorem_1_proof (S : HermitianHolderCalculus n) {α d : ℝ} (hd : 0 ≤ d)
    (hdm : d < (n + 1 + n + 1 : ℕ)) (hαd : d / (n + 1 + n + 1 : ℕ) < α) (hα1 : α ≤ 1)
    {Ω : Set 𝔼₂} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hne : Ω.Nonempty)
    (hsum : IsDSummable (frontier Ω) d) {G : 𝔼₂ → 𝔸 × 𝔸}
    (hG : holderNorm S.ν α (frontier Ω) G < ∞) :
    ∃ p : ℝ, ((n + 1 + n + 1 : ℕ) : ℝ) < p ∧ ∃ M : ℝ, 0 ≤ M ∧
      ∫⁻ y in Ω, ENNReal.ofReal (S.ν (S.D (S.ext (frontier Ω) G) y)) ^ p ≤ ENNReal.ofReal M ^ p ∧
      ∀ x y, S.ν (S.T Ω (S.D (S.ext (frontier Ω) G)) x - S.T Ω (S.D (S.ext (frontier Ω) G)) y) ≤
        S.cT p * M * dist x y ^ ((p - (n + 1 + n + 1 : ℕ)) / p) := sorry

/-! ## §4: Hölder norm estimates for `𝓗*_Γ` -/

/-- **[ABBDeSS12, proof of Theorem 2], p. 7**: with `p = 2n/(1 − β)`, `2n − p(1 − α) = 𝐝 =
2n(α − β)/(1 − β)`, and
`∫_Ω ‖𝒟G̃₁₂‖^p ≤ c |G₁₂|^p_{α,Γ} ∑_{Q ∈ 𝒲} |Q|^{2n−p(1−α)}` (`|G₁₂|_{α,Γ} ≤ A`). -/
theorem theorem_2_proof (S : HermitianHolderCalculus n) {Ω : Set 𝔼₂} (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (hne : Ω.Nonempty) {α β p A : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    (hβ : β < 1) (hp : 0 < p) (hA : 0 ≤ A) {G : 𝔼₂ → 𝔸 × 𝔸}
    (hG : holderSemi S.ν α (frontier Ω) G ≤ ENNReal.ofReal A) :
    ((n + 1 + n + 1 : ℕ) : ℝ) + (n + 1 + n + 1 : ℕ) / (1 - β) * (α - 1) =
      (n + 1 + n + 1 : ℕ) * (α - β) / (1 - β) ∧
    ∫⁻ y in Ω, ENNReal.ofReal (S.ν (S.D (S.ext (frontier Ω) G) y)) ^ p ≤
      ENNReal.ofReal ((S.cD α * A) ^ p * √((n + 1 + n + 1 : ℕ) : ℝ) ^
        (-(((n + 1 + n + 1 : ℕ) : ℝ) + p * (α - 1)))) *
        whitneySum Ω (((n + 1 + n + 1 : ℕ) : ℝ) + p * (α - 1)) := sorry

/-- **[ABBDeSS12, Theorem 2, (5)–(6)], p. 7**: for `Γ` `d`-summable, `0 ≤ d < 2n`, and
`0 < β < (2nα − d)/(2n − d) < 1`, `s(𝐝)` is finite, `𝐝 = 2n(α − β)/(1 − β)`, and
`‖𝓗*_Γ‖ ≤ 1 + |Γ|^{α−β} + c₁ s(𝐝)^{(1−β)/2n} + c₂ s(𝐝)^{(1−β)/2n} |Γ|^β`, `c₁`, `c₂` depending only
on `α`, `β`, `n` (and the quoted constants). -/
theorem theorem_2 (S : HermitianHolderCalculus n) {α β d : ℝ} (hd : 0 ≤ d)
    (hdm : d < (n + 1 + n + 1 : ℕ)) (hβ : 0 < β)
    (hβd : β < ((n + 1 + n + 1 : ℕ) * α - d) / ((n + 1 + n + 1 : ℕ) - d))
    (h1 : ((n + 1 + n + 1 : ℕ) * α - d) / ((n + 1 + n + 1 : ℕ) - d) < 1) :
    ∃ c₁ c₂ : ℝ, 0 ≤ c₁ ∧ 0 ≤ c₂ ∧ ∀ Ω : Set 𝔼₂, IsOpen Ω → Bornology.IsBounded Ω → Ω.Nonempty →
      IsDSummable (frontier Ω) d →
        whitneySum Ω ((n + 1 + n + 1 : ℕ) * (α - β) / (1 - β)) < ∞ ∧ ∀ G : 𝔼₂ → 𝔸 × 𝔸,
        holderNorm S.ν β (frontier Ω) (S.hilbertStar Ω G) ≤
          ENNReal.ofReal (1 + diam (frontier Ω) ^ (α - β) +
            c₁ * (whitneySum Ω ((n + 1 + n + 1 : ℕ) * (α - β) / (1 - β))).toReal ^
              ((1 - β) / (n + 1 + n + 1 : ℕ)) +
            c₂ * (whitneySum Ω ((n + 1 + n + 1 : ℕ) * (α - β) / (1 - β))).toReal ^
              ((1 - β) / (n + 1 + n + 1 : ℕ)) * diam (frontier Ω) ^ β) *
          holderNorm S.ν α (frontier Ω) G := sorry

/-- **[ABBDeSS12, Remark 2], p. 7**: the proof of Theorem 2 uses `d`-summability only for the
finiteness of `s(𝐝)`: for any bounded open `Ω` with `s(𝐝) < ∞`, `0 < β < α ≤ 1`, (6) holds. -/
theorem remark_2 (S : HermitianHolderCalculus n) {α β : ℝ} (hβ : 0 < β) (hβα : β < α)
    (hα1 : α ≤ 1) :
    ∃ c₁ c₂ : ℝ, 0 ≤ c₁ ∧ 0 ≤ c₂ ∧ ∀ Ω : Set 𝔼₂, IsOpen Ω → Bornology.IsBounded Ω → Ω.Nonempty →
      whitneySum Ω ((n + 1 + n + 1 : ℕ) * (α - β) / (1 - β)) < ∞ → ∀ G : 𝔼₂ → 𝔸 × 𝔸,
        holderNorm S.ν β (frontier Ω) (S.hilbertStar Ω G) ≤
          ENNReal.ofReal (1 + diam (frontier Ω) ^ (α - β) +
            c₁ * (whitneySum Ω ((n + 1 + n + 1 : ℕ) * (α - β) / (1 - β))).toReal ^
              ((1 - β) / (n + 1 + n + 1 : ℕ)) +
            c₂ * (whitneySum Ω ((n + 1 + n + 1 : ℕ) * (α - β) / (1 - β))).toReal ^
              ((1 - β) / (n + 1 + n + 1 : ℕ)) * diam (frontier Ω) ^ β) *
          holderNorm S.ν α (frontier Ω) G := sorry

/-- **[ABBDeSS12, proof of Theorem 3, (i)], p. 7**: from (1), `|Γ| ≤ c_Γ^{−1/(2n−1)}
[ℋ^{2n−1}(Γ)]^{1/(2n−1)}`. -/
theorem theorem_3_proof {Γ : Set 𝔼₂} {cΓ : ℝ}
    (hAD : IsLowerADRegular μH[((n + 1 + n + 1 : ℕ) : ℝ) - 1] (((n + 1 + n + 1 : ℕ) : ℝ) - 1) cΓ Γ)
    (hc : 0 < cΓ) (hμ : μH[((n + 1 + n + 1 : ℕ) : ℝ) - 1] Γ ≠ ∞) :
    diam Γ ≤ (1 / cΓ * (μH[((n + 1 + n + 1 : ℕ) : ℝ) - 1] Γ).toReal) ^
      (1 / (((n + 1 + n + 1 : ℕ) : ℝ) - 1)) := sorry

/-- **[ABBDeSS12, Theorem 3], p. 7**, for `𝓗*_Γ` (departure): for `0 < β < 2nα + 1 − 2n < 1`,
`c_Γ > 0` and `R`, there are `c₁`, `c₂`, `c₃`, depending only on `α`, `β`, `n`, `c_Γ` and `R`, such
that for `Γ` (ℓ) Ahlfors–David regular with constant `c_Γ` (`ℋ^{2n−1}(Γ) < ∞`, `|Γ| ≤ R`):
`‖𝓗*_Γ‖ ≤ 1 + c₁ [ℋ^{2n−1}(Γ)]^{(α−β)/(2n−1)} + c₂ [ℋ^{2n−1}(Γ)]^{(1−β)/2n}
+ c₃ [ℋ^{2n−1}(Γ)]^{(2n−1+β)/(2n(2n−1))}`. -/
theorem theorem_3 (S : HermitianHolderCalculus n) {α β cΓ : ℝ} (hcΓ : 0 < cΓ) (R : ℝ)
    (hβ : 0 < β) (hβα : β < (n + 1 + n + 1 : ℕ) * α + 1 - (n + 1 + n + 1 : ℕ))
    (h1 : (n + 1 + n + 1 : ℕ) * α + 1 - (n + 1 + n + 1 : ℕ) < 1) :
    ∃ c₁ c₂ c₃ : ℝ, 0 ≤ c₁ ∧ 0 ≤ c₂ ∧ 0 ≤ c₃ ∧ ∀ Ω : Set 𝔼₂, IsOpen Ω →
      Bornology.IsBounded Ω → Ω.Nonempty →
      IsLowerADRegular μH[((n + 1 + n + 1 : ℕ) : ℝ) - 1] (((n + 1 + n + 1 : ℕ) : ℝ) - 1) cΓ
        (frontier Ω) → μH[((n + 1 + n + 1 : ℕ) : ℝ) - 1] (frontier Ω) ≠ ∞ →
      diam (frontier Ω) ≤ R → ∀ G : 𝔼₂ → 𝔸 × 𝔸,
        holderNorm S.ν β (frontier Ω) (S.hilbertStar Ω G) ≤
          ENNReal.ofReal (1 +
            c₁ * (μH[((n + 1 + n + 1 : ℕ) : ℝ) - 1] (frontier Ω)).toReal ^
              ((α - β) / ((n + 1 + n + 1 : ℕ) - 1)) +
            c₂ * (μH[((n + 1 + n + 1 : ℕ) : ℝ) - 1] (frontier Ω)).toReal ^
              ((1 - β) / (n + 1 + n + 1 : ℕ)) +
            c₃ * (μH[((n + 1 + n + 1 : ℕ) : ℝ) - 1] (frontier Ω)).toReal ^
              (((n + 1 + n + 1 : ℕ) - 1 + β) / ((n + 1 + n + 1 : ℕ) * ((n + 1 + n + 1 : ℕ) - 1)))) *
          holderNorm S.ν α (frontier Ω) G := sorry

end CliffordAnalysis.Comparator.ABBDeSS12
