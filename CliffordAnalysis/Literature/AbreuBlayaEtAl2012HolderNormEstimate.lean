/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hermitian.HolderHilbertTransform
public import Mathlib.MeasureTheory.Measure.Hausdorff

/-!
# [ABBDeSS12]: Hölder norm estimate for a Hilbert transform in Hermitean Clifford analysis

R. Abreu Blaya, J. Bory Reyes, F. Brackx, H. De Schepper and F. Sommen, "Hölder norm estimate for a
Hilbert transform in Hermitean Clifford analysis," *Acta Mathematica Sinica, English Series*
**28**(11) (2012), 2289–2300, doi:10.1007/s10114-012-0377-8 (bibliographic data from Crossref).
Read on the authors' version in the corpus (TeX source and its PDF, 10 pp., whose page numbers
the docstrings cite; the submitted version of 2011, 11 pp., has the same statements). §2.1, p. 3:
Definition 1. §2.2, p. 3: Definition 2, the norms of circulant matrix functions. §2.3, pp. 4–5: the
box dimension, Definition 3, Lemma 1, the Whitney decomposition, Lemma 2, (1), Lemma 3 with its
proof. §3, pp. 5–6: the Hermitean Cauchy integral, Definition 4 with (2), (3), Theorem 1 with (4)
and its proof, Remark 1. §4, p. 7: (5), Theorem 2 with (6) and its proof, Remark 2, Theorem 3 with
its proof.

The setting: `ℝ^{2n}` with the paper's `n ≥ 1` written `n + 1`, points of
`EuclideanSpace ℝ (Fin (n + 1 + n + 1))` (the Euclidean `|X − Y|`), read in the library's
coordinates through `euclideanSpaceEquiv`; a circulant matrix function `[[g₁, g₂], [g₂, g₁]]` is its
first row `(g₁, g₂) : ℝ^{2n} → ℂ_{2n} × ℂ_{2n}`, `‖G₁₂‖ = max{|g₁|, |g₂|}` is `hMatNorm n`; the
Hölder seminorm and norm are `holderSemi`, `holderNorm` (in `ℝ≥0∞`, `max_E` read as `sup_E`);
`N_E(τ)` is `coverNumber` (mathlib's external covering number), the box dimension `upperBoxDim`;
`Ω` is a bounded open set with `Γ = frontier Ω`; the Whitney cubes of the paper's mesh `𝓜_k` are
`dyadicCube (k − 1) l` and `s(d)` is `whitneySum Ω d`; `𝒟_{(Z,Z†)}`, `T_Ω`, `C*_Γ`, `𝓗*_Γ` are
`matDirac n`, `matTeod n`, `cauchyStar`, `hilbertStar` of a `HermitianHolderCalculus n`.

Where the formal statement departs from the paper:

* **the quoted analysis is a hypothesis**: the Whitney type extension `G̃₁₂` of Definition 4 with
  Stein's estimates (`|G̃₁₂|_{α,ℝ^{2n}} ≤ c |G₁₂|_{α,Γ}` and
  `‖𝒟_{(Z,Z†)}G̃₁₂(Y)‖ ≤ c |G₁₂|_{α,Γ} dist(Y, Γ)^{α−1}`, the constant proportional to the Hölder
  seminorm) and the `L_p`–Hölder estimates of the Teodorescu transform the paper quotes from
  Gürlebeck–Habetha–Sprössig, Proposition 8.1, are the fields of a `HermitianHolderCalculus`
  (`ClassicalAnalysis.HolderTeodorescuCalculus`, whose `D`, `T`, seminorm and constant are fixed to
  the Hermitean ones); from them the paper's own proofs are carried out: the `L_p` estimate of
  `𝒟G̃₁₂` over the Whitney cubes, Theorems 1–3. The independence of `C*_Γ` from the extension, its
  h-monogenicity and decay ([ABBSS], quoted after Definition 4) are not stated;
* **Whitney cubes**: "`∄ Q* ∈ 𝒲^{k−1}`: `Q ⊂ Q*`" is read as "no cube of an earlier `𝒲ʲ`" (as
  printed, the descendants of a `𝒲^{k−2}` cube would enter `𝒲^k`, against the disjoint interiors
  the paper states), the neighbours of `Q` include `Q`, "belong to `Ω`" is `⊆ Ω`; the disjointness
  of the interiors is not stated;
* **Lemma 2** for any bounded `Ω` with `d`-summable frontier (no Jordan condition);
* **Lemma 3, "Moreover"**: proved for `0 < ε ≤ 1` (the range of the proof of Theorem 3) with `c`
  depending on `n`, `c_Γ` and a bound `R ≥ |Γ|`; with `c` depending on `n` and `c_Γ` alone the
  bound cannot hold for large domains, as `s(d)` counts the unit Whitney cubes, about `|Ω|`, while
  `ℋ^{2n−1}(Γ)/ε` grows like `|Γ|^{2n−1}`; Theorem 3 accordingly with `c₁, c₂, c₃` depending also
  on `R`; its observation (ii) cites "Remark 1" for Lemma 3;
* **Theorem 3 is stated for `𝓗*_Γ`**: the identification of the conventional `𝓗_Γ` with `𝓗*_Γ` on
  Ahlfors–David regular surfaces (quoted after Definition 4 from [RBBKSPS]) is not built;
* Theorem 1 states the continuous extension as the limit of `C*_Γ G₁₂(Y)` as `Y → U` within `Ω`,
  and the Hölder continuity of `T_Ω 𝒟 G̃₁₂` for one `p ∈ (2n, (2n − d)/(1 − α))`;
* Lemma 1 (i) for `d ≥ 0`, (ii) for compact `E`; in Theorem 2 the bound (6) is the operator norm
  inequality `‖𝓗*_Γ G₁₂‖_{β,Γ} ≤ (⋯) ‖G₁₂‖_{α,Γ}` for all `G₁₂`, the constants `c₁`, `c₂` chosen
  before `Ω`.

No printed statement is refuted.

This file is [ABBDeSS12]'s reference key: `references.md` points here and records how the paper
was read.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology Metric ClassicalAnalysis
open scoped ENNReal TensorProduct

namespace CliffordAnalysis.ABBDeSS12

variable {n : ℕ}

local notation "𝔸" => ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + 1 + n + 1)
local notation "𝔼" => EuclideanPoint (n + 1 + n + 1)
local notation "𝔼₂" => EuclideanSpace ℝ (Fin (n + 1 + n + 1))

/-! ## §2: the Hermitean setting, norms, box dimension and Whitney cubes -/

/-- **[ABBDeSS12, Definition 1], p. 3**: `g` is (left) h-monogenic, `∂_Z g = 0 = ∂_{Z†} g`, iff
`∂_X g = 0 = ∂_{X|} g`. -/
theorem definition_1 (g : 𝔼 → 𝔸) (x : 𝔼) :
    (hDiracZ g x = 0 ∧ hDiracZDagger g x = 0) ↔ (cDirac g x = 0 ∧ cDiracJ g x = 0) :=
  (cDirac_eq_zero_and_iff g x).symm

/-- **[ABBDeSS12, Definition 2], p. 3**: `G₁₂ = [[g₁, g₂], [g₂, g₁]]` is (left) H-monogenic iff
`𝒟_{(Z,Z†)} G₁₂ = O`, i.e. `∂_Z g₁ + ∂_{Z†} g₂ = 0 = ∂_{Z†} g₁ + ∂_Z g₂`. -/
theorem definition_2 (g₁ g₂ : 𝔼 → 𝔸) (x : 𝔼) :
    IsHMonogenicAt g₁ g₂ x ↔
      hDiracZ g₁ x + hDiracZDagger g₂ x = 0 ∧ hDiracZDagger g₁ x + hDiracZ g₂ x = 0 :=
  Iff.rfl

/-- **[ABBDeSS12, §2.2], p. 3**: `‖G₁₂‖ = max{|g₁|, |g₂|}`, `|λ| = (∑_A |λ_A|²)^{1/2}`; the Hölder
norm is `‖G₁₂‖_{α,E} = max_E ‖G₁₂‖ + |G₁₂|_{α,E}`. -/
theorem section_2_2 (G : 𝔸 × 𝔸) (α : ℝ) (E : Set 𝔼₂) (F : 𝔼₂ → 𝔸 × 𝔸) :
    hMatNorm n G = max (hAbs G.1) (hAbs G.2) ∧
      holderNorm (hMatNorm n) α E F = supNormOn (hMatNorm n) E F + holderSemi (hMatNorm n) α E F :=
  ⟨hMatNorm_apply G, rfl⟩

/-- **[ABBDeSS12, Definition 3], p. 4**: `E` is `d`-summable iff `∫₀¹ N_E(τ) τ^{d−1} dτ < ∞`. -/
theorem definition_3 {X : Type*} [PseudoMetricSpace X] (E : Set X) (d : ℝ) :
    IsDSummable E d ↔
      ∫⁻ τ in Ioc (0 : ℝ) 1, coverNumber E τ * ENNReal.ofReal (τ ^ (d - 1)) < ∞ :=
  Iff.rfl

/-- **[ABBDeSS12, Lemma 1], p. 4**: (i) a `d`-summable set has box dimension `α(E) ≤ d` (`d ≥ 0`);
(ii) a compact set with `α(E) < d` is `d`-summable; (iii) a `d`-summable set is
`(d + ε)`-summable for every `ε > 0`. -/
theorem lemma_1 {X : Type*} [PseudoMetricSpace X] (E : Set X) (d : ℝ) :
    (0 ≤ d → IsDSummable E d → upperBoxDim E ≤ d) ∧
      (IsCompact E → upperBoxDim E < d → IsDSummable E d) ∧
      (IsDSummable E d → ∀ ε > 0, IsDSummable E (d + ε)) :=
  ⟨upperBoxDim_le_of_isDSummable, fun hE hd => isDSummable_of_upperBoxDim_lt hE hd,
    fun h _ hε => h.add hε.le⟩

/-- **[ABBDeSS12, §2.3], p. 4**: the Whitney cubes cover `Ω`, `Ω = ⋃_{Q ∈ 𝒲} Q`. -/
theorem section_2_3_whitney {Ω : Set 𝔼₂} (hΩ : IsOpen Ω) {y : 𝔼₂} (hy : y ∈ Ω) :
    ∃ j l, IsWhitneyCube Ω j l ∧ y ∈ dyadicCube j l :=
  exists_isWhitneyCube_mem hΩ hy

/-- **[ABBDeSS12, Lemma 2], p. 4** (after Harrison–Norton): for `Ω` bounded with `d`-summable
boundary `Γ`, the `d`-sum `s(d) = ∑_{Q ∈ 𝒲} |Q|^d` of its Whitney decomposition is finite. -/
theorem lemma_2 {Ω : Set 𝔼₂} (hΩ : Bornology.IsBounded Ω) {d : ℝ}
    (hd : IsDSummable (frontier Ω) d) : whitneySum Ω d < ∞ :=
  whitneySum_lt_top (by omega) hΩ hd

/-- **[ABBDeSS12, proof of Lemma 3], p. 5**: for `Γ` (ℓ) Ahlfors–David regular,
`c_Γ τ^{2n−1} P_Γ(τ/2)/2^{2n−1} ≤ ℋ^{2n−1}(Γ)` bounds the covering number:
`N_Γ(τ) ≤ 2^{2n−1} ℋ^{2n−1}(Γ) τ^{1−2n}/c_Γ` for `0 < τ ≤ 2|Γ|`. -/
theorem lemma_3_proof {Γ : Set 𝔼₂} (hΓ : IsClosed Γ) {cΓ : ℝ}
    (hAD : IsLowerADRegular μH[((n + 1 + n + 1 : ℕ) : ℝ) - 1] (((n + 1 + n + 1 : ℕ) : ℝ) - 1) cΓ Γ)
    (hc : 0 < cΓ) (hμ : μH[((n + 1 + n + 1 : ℕ) : ℝ) - 1] Γ ≠ ∞) {τ : ℝ} (hτ : 0 < τ)
    (hτd : τ / 2 ≤ diam Γ) :
    coverNumber Γ τ ≤ ENNReal.ofReal (2 ^ (((n + 1 + n + 1 : ℕ) : ℝ) - 1) *
      (μH[((n + 1 + n + 1 : ℕ) : ℝ) - 1] Γ).toReal / cΓ * τ ^ (-(((n + 1 + n + 1 : ℕ) : ℝ) - 1))) :=
  coverNumber_le_of_isLowerADRegular hΓ.measurableSet hAD hc hμ hτ hτd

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
          ENNReal.ofReal (C * (μH[((n + 1 + n + 1 : ℕ) : ℝ) - 1] (frontier Ω)).toReal / ε) :=
  ⟨fun Γ hΓ hAD hμ ε hε => isDSummable_of_isLowerADRegular hΓ hΓ.isClosed.measurableSet hAD hc hμ
    (by push_cast; linarith) hε, (exists_whitneySum_le_of_isLowerADRegular (by omega) hc R).imp
      fun C ⟨hC, h⟩ => ⟨hC, fun Ω hΩ hAD hμ hR => h _ Ω hΩ hAD hμ hR⟩⟩

/-! ## §3: the Hermitean Cauchy integral and Hilbert transform on a `d`-summable surface -/

/-- **[ABBDeSS12, Definition 4, (2)], p. 5**: the Hermitean Cauchy integral
`(C*_Γ G₁₂)(Y) = (−1)^{n(n+1)/2}(2i)ⁿ χ_Ω(Y) G̃₁₂(Y) − T_Ω 𝒟_{(Z,Z†)} G̃₁₂(Y)`, with the matrix
Teodorescu transform `T_Ω` and the Dirac matrix `𝒟_{(Z,Z†)}`. -/
theorem definition_4 (S : HermitianHolderCalculus n) (Ω : Set 𝔼₂) (G : 𝔼₂ → 𝔸 × 𝔸) (y : 𝔼₂) :
    S.cauchyStar Ω G y = hermConst n • Ω.indicator (S.ext (frontier Ω) G) y -
      matTeod n Ω (matDirac n (S.ext (frontier Ω) G)) y := by
  rw [HermitianHolderCalculus.cauchyStar, S.T_eq, S.D_eq]

/-- **[ABBDeSS12, (3) and Remark 1], p. 6**: `𝓗*_Γ G₁₂ = 2 (−1)^{n(n+1)/2}(2i)^{−n} (C*_Γ G₁₂)⁺ − G₁₂`
is `G₁₂ − 2 (−1)^{n(n+1)/2}(2i)^{−n} T_Ω 𝒟_{(Z,Z†)} G̃₁₂`. -/
theorem remark_1 (S : HermitianHolderCalculus n) (Ω : Set 𝔼₂) (G : 𝔼₂ → 𝔸 × 𝔸) (u : 𝔼₂) :
    S.hilbertStar Ω G u =
      G u - (2 * (hermConst n)⁻¹ : ℂ) • matTeod n Ω (matDirac n (S.ext (frontier Ω) G)) u := by
  rw [S.hilbertStar_eq, HolderTeodorescuCalculus.hilbert, S.κ_eq, S.T_eq, S.D_eq]; rfl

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
      holderNorm S.ν β (frontier Ω) (S.hilbertStar Ω G) < ∞ :=
  S.tendsto_cauchyStar hd hdm hαd hα1 hΩ hΩb hne hsum hG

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
        S.cT p * M * dist x y ^ ((p - (n + 1 + n + 1 : ℕ)) / p) :=
  (S.toHolderTeodorescuCalculus.holder_of_isDSummable (by omega) hd hdm hαd hα1 hΩ hΩb hne hsum hG).1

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
        whitneySum Ω (((n + 1 + n + 1 : ℕ) : ℝ) + p * (α - 1)) :=
  ⟨HolderTeodorescuCalculus.exponent_eq hβ,
    S.toHolderTeodorescuCalculus.lintegral_dirac_ext_le (by omega) hΩ hΩb hne hα hα1 hp hA hG⟩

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
          holderNorm S.ν α (frontier Ω) G :=
  S.holderNorm_hilbertStar_le_of_isDSummable hd hdm hβ hβd h1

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
          holderNorm S.ν α (frontier Ω) G :=
  S.holderNorm_hilbertStar_le hβ hβα hα1

/-- **[ABBDeSS12, proof of Theorem 3, (i)], p. 7**: from (1), `|Γ| ≤ c_Γ^{−1/(2n−1)}
[ℋ^{2n−1}(Γ)]^{1/(2n−1)}`. -/
theorem theorem_3_proof {Γ : Set 𝔼₂} {cΓ : ℝ}
    (hAD : IsLowerADRegular μH[((n + 1 + n + 1 : ℕ) : ℝ) - 1] (((n + 1 + n + 1 : ℕ) : ℝ) - 1) cΓ Γ)
    (hc : 0 < cΓ) (hμ : μH[((n + 1 + n + 1 : ℕ) : ℝ) - 1] Γ ≠ ∞) :
    diam Γ ≤ (1 / cΓ * (μH[((n + 1 + n + 1 : ℕ) : ℝ) - 1] Γ).toReal) ^
      (1 / (((n + 1 + n + 1 : ℕ) : ℝ) - 1)) :=
  diam_le_of_isLowerADRegular hAD hc hμ (by simp; linarith)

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
          holderNorm S.ν α (frontier Ω) G :=
  (S.holderNorm_hilbertStar_le_of_isLowerADRegular hcΓ R hβ hβα h1).imp fun _ =>
    Exists.imp fun _ => Exists.imp fun _ ⟨h₁, h₂, h₃, h⟩ => ⟨h₁, h₂, h₃, h _⟩

end CliffordAnalysis.ABBDeSS12
