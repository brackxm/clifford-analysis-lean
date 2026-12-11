/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hermitian.DirichletTypeProblems
public import ClassicalAnalysis.Fractal.HolderHilbertCalculus

/-!
# The Hermitean Hilbert transform on a fractal boundary and its Hölder norm

The Hermitean operators of R. Abreu Blaya, J. Bory Reyes, F. Brackx, H. De Schepper, F. Sommen,
*Hölder norm estimate for a Hilbert transform in Hermitean Clifford analysis* [ABBDeSS12], whose
estimates are `ClassicalAnalysis/Fractal/HolderHilbertCalculus.lean`. On `ℝ^{2n}` (the paper's
`n ≥ 1` written `n + 1`, points of `EuclideanSpace ℝ (Fin (n + 1 + n + 1))`, read in the library's
coordinates `EuclideanPoint` through `euclideanSpaceEquiv`), for circulant matrix functions
`G₁₂ = [[g₁, g₂], [g₂, g₁]]` stored as their first rows `(g₁, g₂)`:

* the norm `|λ| = (∑_A |λ_A|²)^{1/2}` of `ℂ_{2n}` (`hAbs`), with `|zλ| = |z| |λ|` for `z ∈ ℂ`
  (`hAbs_smul`), and `‖G₁₂‖ = max{|g₁|, |g₂|}` as an additive group seminorm (`hMatNorm`);
* the Dirac matrix `𝒟_{(Z,Z†)}` on first rows, `(∂_Z g₁ + ∂_{Z†} g₂, ∂_{Z†} g₁ + ∂_Z g₂)`
  (`matDirac`), and the matrix Teodorescu transform `T_Ω` of [ABBDeSMS14] (`matTeod`);
* `HermitianHolderCalculus`: a `HolderTeodorescuCalculus` whose seminorm, Dirac matrix, Teodorescu
  transform and constant are these, only the extension `G̃` and the analytic estimates being
  hypotheses;
* **Definition 4**: the Hermitean Cauchy integral
  `C*_Γ G₁₂ = (−1)^{n(n+1)/2}(2i)ⁿ χ_Ω G̃₁₂ − T_Ω 𝒟 G̃₁₂` (`cauchyStar`);
* **Theorem 1**: `C*_Γ G₁₂` extends continuously from `Ω` to `closure Ω`, with trace
  `(−1)^{n(n+1)/2}(2i)ⁿ G₁₂ − T_Ω 𝒟 G̃₁₂` on `Γ` (`tendsto_cauchyStar`);
* **(3) and Remark 1**: `𝓗*_Γ G₁₂ = 2(−1)^{n(n+1)/2}(2i)^{−n} (C*_Γ G₁₂)⁺ − G₁₂` (`hilbertStar`)
  is `G₁₂ − 2(−1)^{n(n+1)/2}(2i)^{−n} T_Ω 𝒟 G̃₁₂` (`hilbertStar_eq`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology Metric ClassicalAnalysis
open scoped ENNReal NNReal TensorProduct

namespace CliffordAnalysis

variable {n : ℕ}

local notation "ℛ" => EuclideanCliffordAlgebra (n + 1 + n + 1)
local notation "𝔸" => ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + 1 + n + 1)
local notation "𝔼" => EuclideanPoint (n + 1 + n + 1)
local notation "𝔼₂" => EuclideanSpace ℝ (Fin (n + 1 + n + 1))
local notation "𝔈" => euclideanCliffordCoordinateEquiv (n + 1 + n + 1)
local notation "𝔢" => euclideanSpaceEquiv (n + 1 + n + 1)
local notation "𝕎" => EuclideanSpace ℝ (Finset (Fin (n + 1 + n + 1)))

/-! ## The norm of `ℂ_{2n}` and of circulant matrices -/

variable (n) in
/-- The coordinates `(Re λ_A, Im λ_A)_A` of `λ ∈ ℂ_{2n}`, in `ℓ²`. -/
def hCoord : 𝔸 →+ WithLp 2 (𝕎 × 𝕎) where
  toFun a := WithLp.toLp 2 (WithLp.toLp 2 (𝔈 (complexifyRe a)), WithLp.toLp 2 (𝔈 (complexifyIm a)))
  map_zero' := by simp
  map_add' a b := by simp only [map_add, WithLp.toLp_add]; rfl

/-- **The norm of `ℂ_{2n}`**: `|λ| = (∑_A |λ_A|²)^{1/2}`, `λ = ∑_A λ_A e_A`. -/
def hAbs (a : 𝔸) : ℝ := ‖hCoord n a‖

private theorem hAbs_sq (a : 𝔸) :
    hAbs a ^ 2 = ‖(WithLp.toLp 2 (𝔈 (complexifyRe a)) : 𝕎)‖ ^ 2 +
      ‖(WithLp.toLp 2 (𝔈 (complexifyIm a)) : 𝕎)‖ ^ 2 := by
  rw [hAbs, WithLp.prod_norm_sq_eq_of_L2]; rfl

/-- **`|zλ| = |z| |λ|`** for `z ∈ ℂ`. -/
theorem hAbs_smul (z : ℂ) (a : 𝔸) : hAbs (z • a) = ‖z‖ * hAbs a := by
  have key : ∀ x y : 𝕎, ‖z.re • x - z.im • y‖ ^ 2 + ‖z.re • y + z.im • x‖ ^ 2 =
      ‖z‖ ^ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
    intro x y
    rw [norm_sub_sq_real, norm_add_sq_real, norm_smul, norm_smul, norm_smul, norm_smul,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm x y, Complex.sq_norm, Complex.normSq_apply, Real.norm_eq_abs,
      Real.norm_eq_abs]
    ring_nf; rw [sq_abs, sq_abs]; ring
  rw [← sq_eq_sq₀ (by unfold hAbs; positivity) (by unfold hAbs; positivity), mul_pow, hAbs_sq,
    hAbs_sq, complexifyRe_smul, complexifyIm_smul, map_sub, map_smul, map_smul, map_add,
    map_smul, map_smul, WithLp.toLp_sub, WithLp.toLp_add, WithLp.toLp_smul, WithLp.toLp_smul,
    WithLp.toLp_smul, WithLp.toLp_smul]
  exact key _ _

variable (n) in
/-- **`‖G₁₂‖ = max{|g₁|, |g₂|}`** ([ABBDeSS12, §2.2]) on first rows `(g₁, g₂)`. -/
def hMatNorm : AddGroupSeminorm (𝔸 × 𝔸) :=
  (normAddGroupSeminorm (WithLp 2 (𝕎 × 𝕎) × WithLp 2 (𝕎 × 𝕎))).comp
    ((hCoord n).prodMap (hCoord n))

theorem hMatNorm_apply (G : 𝔸 × 𝔸) : hMatNorm n G = max (hAbs G.1) (hAbs G.2) := rfl

private theorem hMatNorm_smul (z : ℂ) (G : 𝔸 × 𝔸) : hMatNorm n (z • G) = ‖z‖ * hMatNorm n G := by
  rw [hMatNorm_apply, hMatNorm_apply, Prod.smul_fst, Prod.smul_snd, hAbs_smul, hAbs_smul,
    mul_max_of_nonneg _ _ (norm_nonneg z)]

/-! ## The Dirac matrix and the Teodorescu transform on `ℝ^{2n}` -/

variable (n) in
/-- **The Dirac matrix** `𝒟_{(Z,Z†)} G₁₂` on first rows: `(∂_Z g₁ + ∂_{Z†} g₂, ∂_{Z†} g₁ + ∂_Z g₂)`
([ABBDeSS12, §2.2]), for functions on `EuclideanSpace`. -/
def matDirac (G : 𝔼₂ → 𝔸 × 𝔸) (x : 𝔼₂) : 𝔸 × 𝔸 :=
  (hDiracZ (fun y => (G ((𝔢).symm y)).1) (𝔢 x) + hDiracZDagger (fun y => (G ((𝔢).symm y)).2) (𝔢 x),
    hDiracZDagger (fun y => (G ((𝔢).symm y)).1) (𝔢 x) + hDiracZ (fun y => (G ((𝔢).symm y)).2) (𝔢 x))

variable (n) in
/-- **The matrix Teodorescu transform** `T_Ω F₁₂ = −∫_Ω 𝓔(Z − V) F₁₂ dW(Z, Z†)` on first rows
([ABBDeSS12, Definition 4], `hermMatTeod` of [ABBDeSMS14]), for functions on `EuclideanSpace`. -/
def matTeod (Ω : Set 𝔼₂) (F : 𝔼₂ → 𝔸 × 𝔸) (x : 𝔼₂) : 𝔸 × 𝔸 :=
  ((hermMatTeod ((𝔢).symm ⁻¹' Ω) (fun y => (F ((𝔢).symm y)).1) (fun y => (F ((𝔢).symm y)).2)).1 (𝔢 x),
    (hermMatTeod ((𝔢).symm ⁻¹' Ω) (fun y => (F ((𝔢).symm y)).1)
      (fun y => (F ((𝔢).symm y)).2)).2 (𝔢 x))

variable (n) in
/-- Multiplication by `2(−1)^{n(n+1)/2}(2i)^{−n}`, the constant of (3). -/
def hermHilbertConst : 𝔸 × 𝔸 →+ 𝔸 × 𝔸 where
  toFun G := (2 * (hermConst n)⁻¹ : ℂ) • G
  map_zero' := smul_zero _
  map_add' := smul_add _

/-- **The Hermitean calculus of [ABBDeSS12]**: a `HolderTeodorescuCalculus` on `ℝ^{2n}` whose
seminorm is `‖G₁₂‖ = max{|g₁|, |g₂|}`, whose operators are the Dirac matrix `𝒟_{(Z,Z†)}` and the
Teodorescu transform `T_Ω`, and whose constant is `2(−1)^{n(n+1)/2}(2i)^{−n}`: only the Whitney
type extension and the quoted estimates are hypotheses. -/
structure HermitianHolderCalculus (n : ℕ) extends
    HolderTeodorescuCalculus (n + 1 + n + 1) ((ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + 1 + n + 1)) ×
      (ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + 1 + n + 1))) where
  ν_eq : ν = hMatNorm n
  D_eq : D = matDirac n
  T_eq : T = matTeod n
  κ_eq : κ = hermHilbertConst n

/-- The bound `‖2(−1)^{n(n+1)/2}(2i)^{−n}‖` of the constant. -/
private theorem hMatNorm_hermHilbertConst (G : 𝔸 × 𝔸) :
    hMatNorm n (hermHilbertConst n G) = ‖(2 * (hermConst n)⁻¹ : ℂ)‖ * hMatNorm n G :=
  hMatNorm_smul _ G

namespace HermitianHolderCalculus

variable (S : HermitianHolderCalculus n)

/-! ## Definition 4, Theorem 1, (3) and Remark 1 -/

/-- **[ABBDeSS12, Definition 4], (2)**: the Hermitean Cauchy integral
`C*_Γ G₁₂(Y) = (−1)^{n(n+1)/2}(2i)ⁿ χ_Ω(Y) G̃₁₂(Y) − T_Ω 𝒟 G̃₁₂(Y)`, `Γ = frontier Ω`. -/
def cauchyStar (Ω : Set 𝔼₂) (G : 𝔼₂ → 𝔸 × 𝔸) (y : 𝔼₂) : 𝔸 × 𝔸 :=
  hermConst n • Ω.indicator (S.ext (frontier Ω) G) y -
    S.T Ω (S.D (S.ext (frontier Ω) G)) y

/-- The trace `(C*_Γ G₁₂)⁺ = (−1)^{n(n+1)/2}(2i)ⁿ G₁₂ − T_Ω 𝒟 G̃₁₂` on `Γ`. -/
def cauchyTrace (Ω : Set 𝔼₂) (G : 𝔼₂ → 𝔸 × 𝔸) (u : 𝔼₂) : 𝔸 × 𝔸 :=
  hermConst n • G u - S.T Ω (S.D (S.ext (frontier Ω) G)) u

/-- **[ABBDeSS12, (3)]**: `𝓗*_Γ G₁₂ = 2(−1)^{n(n+1)/2}(2i)^{−n} (C*_Γ G₁₂)⁺ − G₁₂`. -/
def hilbertStar (Ω : Set 𝔼₂) (G : 𝔼₂ → 𝔸 × 𝔸) (u : 𝔼₂) : 𝔸 × 𝔸 :=
  (2 * (hermConst n)⁻¹ : ℂ) • S.cauchyTrace Ω G u - G u

/-- **[ABBDeSS12, Remark 1]**: `𝓗*_Γ G₁₂ = G₁₂ − 2(−1)^{n(n+1)/2}(2i)^{−n} T_Ω 𝒟 G̃₁₂`, the
`hilbert` of the calculus. -/
theorem hilbertStar_eq (Ω : Set 𝔼₂) (G : 𝔼₂ → 𝔸 × 𝔸) :
    S.hilbertStar Ω G = S.hilbert Ω G := by
  funext u
  have hc : hermConst n ≠ 0 := hermConst_ne_zero
  simp only [hilbertStar, cauchyTrace, HolderTeodorescuCalculus.hilbert, S.κ_eq, hermHilbertConst,
    AddMonoidHom.coe_mk, ZeroHom.coe_mk, smul_sub, smul_smul]
  rw [show (2 * (hermConst n)⁻¹ * hermConst n : ℂ) = 2 by field_simp, two_smul]
  abel

/-- **[ABBDeSS12, Theorem 1], the continuous extension**: for `Ω` open, bounded and nonempty with
`d`-summable frontier `Γ`, `0 ≤ d < 2n`, `d/2n < α ≤ 1` (condition (4)), and `G₁₂ ∈ C^{0,α}(Γ)`,
`C*_Γ G₁₂(Y) → (−1)^{n(n+1)/2}(2i)ⁿ G₁₂(U) − T_Ω 𝒟 G̃₁₂(U)` as `Y → U ∈ Γ` within `Ω`; and
`𝓗*_Γ G₁₂ ∈ C^{0,β}(Γ)` for `0 < β < (2nα − d)/(2n − d)`. -/
theorem tendsto_cauchyStar {α d : ℝ} (hd : 0 ≤ d) (hdm : d < (n + 1 + n + 1 : ℕ))
    (hαd : d / (n + 1 + n + 1 : ℕ) < α) (hα1 : α ≤ 1) {Ω : Set 𝔼₂} (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (hne : Ω.Nonempty) (hsum : IsDSummable (frontier Ω) d)
    {G : 𝔼₂ → 𝔸 × 𝔸} (hG : holderNorm S.ν α (frontier Ω) G < ∞) :
    (∀ u ∈ frontier Ω, Tendsto (fun y => S.ν (S.cauchyStar Ω G y - S.cauchyTrace Ω G u))
      (𝓝[Ω] u) (𝓝 0)) ∧
    ∀ β, 0 < β → β < ((n + 1 + n + 1 : ℕ) * α - d) / ((n + 1 + n + 1 : ℕ) - d) →
      holderNorm S.ν β (frontier Ω) (S.hilbertStar Ω G) < ∞ := by
  have hm : 0 < n + 1 + n + 1 := by omega
  obtain ⟨⟨p, hp, M, hM, -, hT⟩, hH⟩ :=
    S.toHolderTeodorescuCalculus.holder_of_isDSummable hm hd hdm hαd hα1 hΩ hΩb hne hsum hG
  refine ⟨fun u hu => ?_, fun β hβ hβd => by rw [hilbertStar_eq]; exact hH β hβ hβd⟩
  have hm' : (0 : ℝ) < (n + 1 + n + 1 : ℕ) := by exact_mod_cast hm
  have hα : 0 < α := lt_of_le_of_lt (div_nonneg hd hm'.le) hαd
  have hsemi : holderSemi S.ν α (frontier Ω) G ≠ ∞ := fun h => by simp [holderNorm, h] at hG
  -- `G̃` is Hölder on `ℝ^{2n}`
  have hext := S.ext_holder (frontier Ω) α hα hα1 G
  have hextfin : holderSemi S.ν α univ (S.ext (frontier Ω) G) ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hsemi) hext
  have hE := holderSemi_apply_le hα hextfin
  set E := (holderSemi S.ν α univ (S.ext (frontier Ω) G)).toReal
  set c := ‖hermConst n‖
  have hpq : 0 < (p - (n + 1 + n + 1 : ℕ)) / p := div_pos (by linarith) (by linarith)
  -- the bound `ν(C* G(y) − trace) ≤ c E |y − u|^α + c_T M |y − u|^{(p−2n)/p}` on `Ω`
  have hbound : ∀ y ∈ Ω, S.ν (S.cauchyStar Ω G y - S.cauchyTrace Ω G u) ≤
      c * (E * dist y u ^ α) + S.cT p * M * dist y u ^ ((p - (n + 1 + n + 1 : ℕ)) / p) := by
    intro y hy
    have e : S.cauchyStar Ω G y - S.cauchyTrace Ω G u =
        hermConst n • (S.ext (frontier Ω) G y - S.ext (frontier Ω) G u) -
          (S.T Ω (S.D (S.ext (frontier Ω) G)) y - S.T Ω (S.D (S.ext (frontier Ω) G)) u) := by
      simp only [cauchyStar, cauchyTrace, indicator_of_mem hy, S.ext_eq (frontier Ω) G u hu,
        smul_sub]
      abel
    rw [e]
    refine (map_sub_le_add _ _ _).trans (add_le_add ?_ (hT y u))
    rw [S.ν_eq, hMatNorm_smul, ← S.ν_eq]
    exact mul_le_mul_of_nonneg_left (hE y trivial u trivial) (norm_nonneg _)
  have hlim : Tendsto (fun y => c * (E * dist y u ^ α) +
      S.cT p * M * dist y u ^ ((p - (n + 1 + n + 1 : ℕ)) / p)) (𝓝[Ω] u) (𝓝 0) := by
    have h0 : Tendsto (fun y => dist y u) (𝓝[Ω] u) (𝓝 0) := by
      have := (continuous_id.dist (continuous_const (y := u))).tendsto u
      simp only [id, dist_self] at this
      exact tendsto_nhdsWithin_of_tendsto_nhds this
    have h1 : Tendsto (fun y => dist y u ^ α) (𝓝[Ω] u) (𝓝 0) := by
      have := h0.rpow_const (p := α) (Or.inr hα.le); rwa [Real.zero_rpow hα.ne'] at this
    have h2 : Tendsto (fun y => dist y u ^ ((p - (n + 1 + n + 1 : ℕ)) / p)) (𝓝[Ω] u) (𝓝 0) := by
      have := h0.rpow_const (Or.inr hpq.le); rwa [Real.zero_rpow hpq.ne'] at this
    simpa using ((h1.const_mul E).const_mul c).add (h2.const_mul (S.cT p * M))
  exact squeeze_zero' (Eventually.of_forall fun y => apply_nonneg _ _)
    (eventually_nhdsWithin_of_forall hbound) hlim

/-! ## Theorems 2 and 3 for `𝓗*_Γ` -/

/-- **[ABBDeSS12, Remark 2]**: the estimate of Theorem 2 uses of `Γ` only the finiteness of
`s(𝐝)`, `𝐝 = 2n(α − β)/(1 − β)`; for `0 < β < α ≤ 1`:
`‖𝓗*_Γ G₁₂‖_{β,Γ} ≤ (1 + |Γ|^{α−β} + c₁ s(𝐝)^{(1−β)/2n} + c₂ s(𝐝)^{(1−β)/2n} |Γ|^β) ‖G₁₂‖_{α,Γ}`. -/
theorem holderNorm_hilbertStar_le {α β : ℝ} (hβ : 0 < β) (hβα : β < α) (hα1 : α ≤ 1) :
    ∃ c₁ c₂ : ℝ, 0 ≤ c₁ ∧ 0 ≤ c₂ ∧ ∀ Ω : Set 𝔼₂, IsOpen Ω → Bornology.IsBounded Ω → Ω.Nonempty →
      whitneySum Ω ((n + 1 + n + 1 : ℕ) * (α - β) / (1 - β)) < ∞ → ∀ G : 𝔼₂ → 𝔸 × 𝔸,
        holderNorm S.ν β (frontier Ω) (S.hilbertStar Ω G) ≤
          ENNReal.ofReal (1 + diam (frontier Ω) ^ (α - β) +
            c₁ * (whitneySum Ω ((n + 1 + n + 1 : ℕ) * (α - β) / (1 - β))).toReal ^
              ((1 - β) / (n + 1 + n + 1 : ℕ)) +
            c₂ * (whitneySum Ω ((n + 1 + n + 1 : ℕ) * (α - β) / (1 - β))).toReal ^
              ((1 - β) / (n + 1 + n + 1 : ℕ)) * diam (frontier Ω) ^ β) *
          holderNorm S.ν α (frontier Ω) G := by
  obtain ⟨c₁, c₂, h₁, h₂, h⟩ := S.toHolderTeodorescuCalculus.holderNorm_hilbert_le (by omega) hβ hβα hα1
  refine ⟨c₁, c₂, h₁, h₂, fun Ω hΩ hb hne hs G => ?_⟩
  rw [S.hilbertStar_eq]; exact h Ω hΩ hb hne hs G

/-- **[ABBDeSS12, Theorem 2]** for `𝓗*_Γ`: `Γ` `d`-summable, `0 ≤ d < 2n`, condition (5)
`0 < β < (2nα − d)/(2n − d) < 1`; then `s(𝐝) < ∞` and (6) holds. -/
theorem holderNorm_hilbertStar_le_of_isDSummable {α β d : ℝ} (hd : 0 ≤ d)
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
          holderNorm S.ν α (frontier Ω) G := by
  obtain ⟨c₁, c₂, h₁, h₂, h⟩ :=
    S.toHolderTeodorescuCalculus.holderNorm_hilbert_le_of_isDSummable (by omega) hd hdm hβ hβd h1
  refine ⟨c₁, c₂, h₁, h₂, fun Ω hΩ hb hne hs => ⟨(h Ω hΩ hb hne hs).1, fun G => ?_⟩⟩
  rw [S.hilbertStar_eq]; exact (h Ω hΩ hb hne hs).2 G

/-- **[ABBDeSS12, Theorem 3]** for `𝓗*_Γ`: for `0 < β < 2nα + 1 − 2n < 1`, `c_Γ > 0` and `R`,
there are `c₁`, `c₂`, `c₃` depending only on `α`, `β`, `c_Γ`, `R` (and the calculus) such that for
`Γ` lower Ahlfors–David regular of dimension `2n − 1` with constant `c_Γ` for `μ`, `μ(Γ) < ∞`,
`|Γ| ≤ R`: `‖𝓗*_Γ‖ ≤ 1 + c₁ μ(Γ)^{(α−β)/(2n−1)} + c₂ μ(Γ)^{(1−β)/2n} +
c₃ μ(Γ)^{(2n−1+β)/(2n(2n−1))}`. -/
theorem holderNorm_hilbertStar_le_of_isLowerADRegular {α β cΓ : ℝ} (hcΓ : 0 < cΓ) (R : ℝ)
    (hβ : 0 < β) (hβα : β < (n + 1 + n + 1 : ℕ) * α + 1 - (n + 1 + n + 1 : ℕ))
    (h1 : (n + 1 + n + 1 : ℕ) * α + 1 - (n + 1 + n + 1 : ℕ) < 1) :
    ∃ c₁ c₂ c₃ : ℝ, 0 ≤ c₁ ∧ 0 ≤ c₂ ∧ 0 ≤ c₃ ∧ ∀ (μ : Measure 𝔼₂) (Ω : Set 𝔼₂), IsOpen Ω →
      Bornology.IsBounded Ω → Ω.Nonempty →
      IsLowerADRegular μ (((n + 1 + n + 1 : ℕ) : ℝ) - 1) cΓ (frontier Ω) → μ (frontier Ω) ≠ ∞ →
      diam (frontier Ω) ≤ R → ∀ G : 𝔼₂ → 𝔸 × 𝔸,
        holderNorm S.ν β (frontier Ω) (S.hilbertStar Ω G) ≤
          ENNReal.ofReal (1 + c₁ * (μ (frontier Ω)).toReal ^ ((α - β) / ((n + 1 + n + 1 : ℕ) - 1)) +
            c₂ * (μ (frontier Ω)).toReal ^ ((1 - β) / (n + 1 + n + 1 : ℕ)) +
            c₃ * (μ (frontier Ω)).toReal ^ (((n + 1 + n + 1 : ℕ) - 1 + β) /
              ((n + 1 + n + 1 : ℕ) * ((n + 1 + n + 1 : ℕ) - 1)))) *
          holderNorm S.ν α (frontier Ω) G := by
  obtain ⟨c₁, c₂, c₃, h₁, h₂, h₃, h⟩ := S.toHolderTeodorescuCalculus.holderNorm_hilbert_le_of_isLowerADRegular
    (by omega) hcΓ R hβ hβα h1
  refine ⟨c₁, c₂, c₃, h₁, h₂, h₃, fun μ Ω hΩ hb hne hAD hμ hR G => ?_⟩
  rw [S.hilbertStar_eq]; exact h μ Ω hΩ hb hne hAD hμ hR G

end HermitianHolderCalculus

end CliffordAnalysis
