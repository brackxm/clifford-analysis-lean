/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Fractal.WhitneyDecomposition

/-!
# The Hölder norm of a fractal Hilbert transform

The Clifford-free skeleton of R. Abreu Blaya, J. Bory Reyes, F. Brackx, H. De Schepper,
F. Sommen, *Hölder norm estimate for a Hilbert transform in Hermitean Clifford analysis*
[ABBDeSS12], §§3–4. For functions with values in an additive group `V` measured by a seminorm `ν`
(the paper's `‖G₁₂‖ = max{|g₁|, |g₂|}`):

* the Hölder seminorm `|G|_{α,E}`, the supremum `max_E ‖G‖` and the Hölder norm
  `‖G‖_{α,E} = max_E ‖G‖ + |G|_{α,E}`, in `ℝ≥0∞` (`holderSemi`, `supNormOn`, `holderNorm`);
* `HolderTeodorescuCalculus`: a Whitney type extension `G ↦ G̃` of functions on `Γ`, an operator
  `𝒟` (the Dirac matrix applied to `G̃`), the Teodorescu transform `T_Ω` and an additive map `κ`
  (multiplication by `2/c`), with the properties the paper quotes: the extension agrees with `G`
  on `Γ`, is Hölder on `ℝᵐ` with `|G̃|_α ≤ c_E |G|_{α,Γ}` and
  `ν(𝒟G̃(y)) ≤ c_D |G|_{α,Γ} dist(y, Γ)^{α−1}` (Stein's Whitney extension, Definition 4), and
  for `p > m` and `‖f‖_{L_p(Ω)} ≤ M`: `ν(T_Ω f(u)) ≤ c_T M |Ω|^{1−m/p}` on `closure Ω` and
  `ν(T_Ω f(x) − T_Ω f(y)) ≤ c_T M |x − y|^{1−m/p}` ([GHS, Proposition 8.1]);
* the Hilbert transform `𝓗*_Γ G = G − κ T_Ω 𝒟 G̃` (Remark 1, `hilbert`).

From these this file proves:

* **the `L_p` estimate of the proof of Theorem 2** (`lintegral_dirac_ext_le`):
  `∫_Ω ν(𝒟G̃)^p ≤ c |G|^p_{α,Γ} ∑_{Q ∈ 𝒲} |Q|^{m−p(1−α)}`, through the Whitney cubes
  (`lintegral_le_whitneySum`);
* **Theorem 1, second part** (`holder_of_isDSummable`): `T_Ω 𝒟 G̃` is `(1 − m/p)`-Hölder on `ℝᵐ` for
  `m < p < (m − d)/(1 − α)`, and `𝓗*_Γ G ∈ C^{0,β}(Γ)` for `β < (mα − d)/(m − d)`;
* **Theorem 2** (`holderNorm_hilbert_le`, `holderNorm_hilbert_le_of_isDSummable`):
  `‖𝓗*_Γ‖ ≤ 1 + |Γ|^{α−β} + c₁ s(𝐝)^{(1−β)/m} + c₂ s(𝐝)^{(1−β)/m} |Γ|^β`,
  `𝐝 = m(α − β)/(1 − β)`, `c₁`, `c₂` depending only on `α`, `β` (and the calculus);
* **Theorem 3** (`holderNorm_hilbert_le_of_isLowerADRegular`): for `Γ` lower Ahlfors–David
  regular of dimension `m − 1` (constant `c_Γ`, `|Γ| ≤ R`), `0 < β < mα + 1 − m < 1`:
  `‖𝓗*_Γ‖ ≤ 1 + c₁ H^{(α−β)/(m−1)} + c₂ H^{(1−β)/m} + c₃ H^{(m−1+β)/(m(m−1))}`, `H = μ(Γ)`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal

namespace ClassicalAnalysis

/-! ## Hölder seminorms and norms -/

section Holder

variable {X V : Type*} [MetricSpace X] [AddCommGroup V]

/-- **The Hölder seminorm** `|G|_{α,E} = sup_{x ≠ y ∈ E} ν(G(x) − G(y))/|x − y|^α`
([ABBDeSS12, §2.2]), in `ℝ≥0∞`. -/
def holderSemi (ν : AddGroupSeminorm V) (α : ℝ) (E : Set X) (G : X → V) : ℝ≥0∞ :=
  ⨆ x ∈ E, ⨆ y ∈ E, ⨆ (_ : x ≠ y), ENNReal.ofReal (ν (G x - G y) / dist x y ^ α)

/-- `max_{x ∈ E} ν(G(x))`, in `ℝ≥0∞`. -/
def supNormOn (ν : AddGroupSeminorm V) (E : Set X) (G : X → V) : ℝ≥0∞ :=
  ⨆ x ∈ E, ENNReal.ofReal (ν (G x))

/-- **The Hölder norm** `‖G‖_{α,E} = max_E ν(G) + |G|_{α,E}` ([ABBDeSS12, §2.2]). -/
def holderNorm (ν : AddGroupSeminorm V) (α : ℝ) (E : Set X) (G : X → V) : ℝ≥0∞ :=
  supNormOn ν E G + holderSemi ν α E G

variable {ν : AddGroupSeminorm V} {α C : ℝ} {E : Set X} {G : X → V}

private theorem holderSemi_le_ofReal_iff (hC : 0 ≤ C) (hα : 0 < α) :
    holderSemi ν α E G ≤ ENNReal.ofReal C ↔
      ∀ x ∈ E, ∀ y ∈ E, ν (G x - G y) ≤ C * dist x y ^ α := by
  simp only [holderSemi, iSup_le_iff]
  refine forall₂_congr fun x _ => forall₂_congr fun y _ => ?_
  rcases eq_or_ne x y with rfl | hxy
  · simp [Real.zero_rpow hα.ne']
  · have hd : 0 < dist x y ^ α := Real.rpow_pos_of_pos (dist_pos.2 hxy) α
    rw [ENNReal.ofReal_le_ofReal_iff hC, div_le_iff₀ hd]
    exact ⟨fun h => h hxy, fun h _ => h⟩

omit [MetricSpace X] in
private theorem supNormOn_le_ofReal_iff (hC : 0 ≤ C) :
    supNormOn ν E G ≤ ENNReal.ofReal C ↔ ∀ x ∈ E, ν (G x) ≤ C := by
  simp only [supNormOn, iSup_le_iff]
  exact forall₂_congr fun x _ => ENNReal.ofReal_le_ofReal_iff hC

/-- A finite Hölder seminorm is attained as a constant. -/
theorem holderSemi_apply_le (hα : 0 < α) (h : holderSemi ν α E G ≠ ∞) :
    ∀ x ∈ E, ∀ y ∈ E, ν (G x - G y) ≤ (holderSemi ν α E G).toReal * dist x y ^ α :=
  (holderSemi_le_ofReal_iff ENNReal.toReal_nonneg hα).1 (ENNReal.ofReal_toReal h).ge

omit [MetricSpace X] in
private theorem supNormOn_apply_le (h : supNormOn ν E G ≠ ∞) :
    ∀ x ∈ E, ν (G x) ≤ (supNormOn ν E G).toReal :=
  (supNormOn_le_ofReal_iff ENNReal.toReal_nonneg).1 (ENNReal.ofReal_toReal h).ge

/-- `|x − y|^α ≤ |E|^{α−β} |x − y|^β` on a bounded `E`, `0 < β ≤ α`. -/
private theorem rpow_dist_le {E : Set X} (hE : Bornology.IsBounded E) {β : ℝ} (hβ : 0 < β) (hβα : β ≤ α)
    {x y : X} (hx : x ∈ E) (hy : y ∈ E) :
    dist x y ^ α ≤ diam E ^ (α - β) * dist x y ^ β := by
  rcases eq_or_ne x y with rfl | hxy
  · simp [Real.zero_rpow (show α ≠ 0 by linarith), Real.zero_rpow hβ.ne']
  have hd := dist_pos.2 hxy
  rw [show α = (α - β) + β by ring, Real.rpow_add hd, show α - β + β - β = α - β by ring]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hd.le (dist_le_diam_of_mem hE hx hy)
    (by linarith)) (by positivity)

end Holder

/-! ## The quoted calculus -/

variable {m : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin m)

/-- **The analytic background of [ABBDeSS12]**, recorded as hypotheses in the style of
`DirichletCalculus`: a seminorm `ν` on the values, a Whitney type extension `ext Γ G = G̃` of
functions on `Γ` (Definition 4: `G̃|_Γ = G`, and Stein's estimates
`|G̃|_{α,ℝᵐ} ≤ c_E |G|_{α,Γ}`, `ν(𝒟G̃(y)) ≤ c_D |G|_{α,Γ} dist(y, Γ)^{α−1}` off a closed `Γ`),
the operator `D` (the Dirac matrix `𝒟_{(Z,Z†)}`), the Teodorescu transform `T Ω` with the estimates of
[GHS, Proposition 8.1] for `p > m`: `‖f‖_{L_p(Ω)} ≤ M` gives `ν(T_Ω f(u)) ≤ c_T M |Ω|^{1−m/p}` on
`closure Ω` and `ν(T_Ω f(x) − T_Ω f(y)) ≤ c_T M |x − y|^{1−m/p}` on `ℝᵐ`, and the additive map
`κ` (multiplication by `2(−1)^{n(n+1)/2}/(2i)ⁿ`) with `ν(κ v) ≤ k ν(v)`. -/
structure HolderTeodorescuCalculus (m : ℕ) (V : Type*) [AddCommGroup V] where
  /-- The norm `‖G₁₂‖ = max{|g₁|, |g₂|}`. -/
  ν : AddGroupSeminorm V
  /-- The Whitney type extension `G̃` of `G` from `Γ`. -/
  ext : Set (EuclideanSpace ℝ (Fin m)) → (EuclideanSpace ℝ (Fin m) → V) →
    EuclideanSpace ℝ (Fin m) → V
  /-- The Dirac matrix `𝒟_{(Z,Z†)}`. -/
  D : (EuclideanSpace ℝ (Fin m) → V) → EuclideanSpace ℝ (Fin m) → V
  /-- The Teodorescu transform `T_Ω`. -/
  T : Set (EuclideanSpace ℝ (Fin m)) → (EuclideanSpace ℝ (Fin m) → V) →
    EuclideanSpace ℝ (Fin m) → V
  /-- Multiplication by the constant of the Hilbert transform. -/
  κ : V →+ V
  /-- A bound for `κ`. -/
  k : ℝ
  /-- The constant of the extension's Hölder estimate. -/
  cE : ℝ → ℝ
  /-- The constant of the extension's derivative estimate. -/
  cD : ℝ → ℝ
  /-- The constant of [GHS, Proposition 8.1]. -/
  cT : ℝ → ℝ
  k_nonneg : 0 ≤ k
  cE_nonneg : ∀ α, 0 ≤ cE α
  cD_nonneg : ∀ α, 0 ≤ cD α
  cT_nonneg : ∀ p, 0 ≤ cT p
  ν_κ : ∀ v, ν (κ v) ≤ k * ν v
  ext_eq : ∀ Γ G, ∀ u ∈ Γ, ext Γ G u = G u
  ext_holder : ∀ Γ α, 0 < α → α ≤ 1 → ∀ G,
    holderSemi ν α univ (ext Γ G) ≤ ENNReal.ofReal (cE α) * holderSemi ν α Γ G
  ext_dirac : ∀ Γ, IsClosed Γ → ∀ α, 0 < α → α ≤ 1 → ∀ G (A : ℝ), 0 ≤ A →
    holderSemi ν α Γ G ≤ ENNReal.ofReal A →
    ∀ y ∉ Γ, ν (D (ext Γ G) y) ≤ cD α * A * infDist y Γ ^ (α - 1)
  teod_sup : ∀ Ω : Set (EuclideanSpace ℝ (Fin m)), Bornology.IsBounded Ω → ∀ p : ℝ, (m : ℝ) < p →
    ∀ f (M : ℝ), 0 ≤ M → ∫⁻ y in Ω, ENNReal.ofReal (ν (f y)) ^ p ≤ ENNReal.ofReal M ^ p →
      ∀ u ∈ closure Ω, ν (T Ω f u) ≤ cT p * M * diam Ω ^ (1 - m / p)
  teod_holder : ∀ Ω : Set (EuclideanSpace ℝ (Fin m)), Bornology.IsBounded Ω → ∀ p : ℝ,
    (m : ℝ) < p → ∀ f (M : ℝ), 0 ≤ M →
      ∫⁻ y in Ω, ENNReal.ofReal (ν (f y)) ^ p ≤ ENNReal.ofReal M ^ p →
      ∀ x y, ν (T Ω f x - T Ω f y) ≤ cT p * M * dist x y ^ (1 - m / p)

namespace HolderTeodorescuCalculus

variable {V : Type*} [AddCommGroup V] (S : HolderTeodorescuCalculus m V)

/-- **The fractal Hermitean Hilbert transform** in the form of [ABBDeSS12, Remark 1]:
`𝓗*_Γ G = G − κ T_Ω 𝒟 G̃`, `Γ = frontier Ω`. -/
def hilbert (Ω : Set 𝔼) (G : 𝔼 → V) : 𝔼 → V :=
  fun u => G u - S.κ (S.T Ω (S.D (S.ext (frontier Ω) G)) u)

/-- **The `L_p` estimate of [ABBDeSS12, proof of Theorem 2]** (from the proof of Theorem 1):
`∫_Ω ν(𝒟G̃)^p ≤ c_D^p |G|^p_{α,Γ} (√m)^{−(m − p(1−α))} ∑_{Q ∈ 𝒲} |Q|^{m − p(1−α)}`, for `Ω` open,
bounded and nonempty, `0 < α ≤ 1`, `p ≥ 1`, `|G|_{α,Γ} ≤ A`. -/
theorem lintegral_dirac_ext_le (hm : 0 < m) {Ω : Set 𝔼} (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (hne : Ω.Nonempty) {α p A : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    (hp : 0 < p) (hA : 0 ≤ A) {G : 𝔼 → V} (hG : holderSemi S.ν α (frontier Ω) G ≤ ENNReal.ofReal A) :
    ∫⁻ y in Ω, ENNReal.ofReal (S.ν (S.D (S.ext (frontier Ω) G) y)) ^ p ≤
      ENNReal.ofReal ((S.cD α * A) ^ p * √(m : ℝ) ^ (-((m : ℝ) + p * (α - 1)))) *
        whitneySum Ω ((m : ℝ) + p * (α - 1)) := by
  have hcD := S.cD_nonneg α
  refine lintegral_le_whitneySum hm hΩ hΩb hne (by positivity)
    (mul_nonpos_of_nonneg_of_nonpos hp.le (by linarith)) fun y hy => ?_
  have hyΓ : y ∉ frontier Ω := by rw [hΩ.frontier_eq]; exact fun h => h.2 hy
  have h := S.ext_dirac (frontier Ω) isClosed_frontier α hα hα1 G A hA hG y hyΓ
  have hd := infDist_nonneg (x := y) (s := frontier Ω)
  rw [ENNReal.ofReal_rpow_of_nonneg (apply_nonneg _ _) hp.le]
  refine ENNReal.ofReal_le_ofReal ?_
  calc S.ν (S.D (S.ext (frontier Ω) G) y) ^ p
      ≤ (S.cD α * A * infDist y (frontier Ω) ^ (α - 1)) ^ p :=
        Real.rpow_le_rpow (apply_nonneg _ _) h hp.le
    _ = (S.cD α * A) ^ p * infDist y (frontier Ω) ^ (p * (α - 1)) := by
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hd, mul_comm (α - 1)]

/-- The constant of the `L_p` norm: `(c_D^p (√m)^{−(m − p(1−α))})^{1/p}`. -/
def lpConst (α p : ℝ) : ℝ := (S.cD α ^ p * √(m : ℝ) ^ (-((m : ℝ) + p * (α - 1)))) ^ (1 / p)

private theorem lpConst_nonneg (α p : ℝ) : 0 ≤ S.lpConst α p := by
  unfold lpConst; have := S.cD_nonneg α; positivity

/-- **`‖𝒟G̃‖_{L_p(Ω)} ≤ c |G|_{α,Γ} s(m − p(1−α))^{1/p}`** ([ABBDeSS12, proof of Theorem 2]), as
the bound `ofReal M ^ p` the Teodorescu estimates take. -/
theorem lintegral_dirac_ext_le_rpow (hm : 0 < m) {Ω : Set 𝔼} (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (hne : Ω.Nonempty) {α p A : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    (hp : 0 < p) (hA : 0 ≤ A) {G : 𝔼 → V} (hG : holderSemi S.ν α (frontier Ω) G ≤ ENNReal.ofReal A)
    (hs : whitneySum Ω ((m : ℝ) + p * (α - 1)) ≠ ∞) :
    ∫⁻ y in Ω, ENNReal.ofReal (S.ν (S.D (S.ext (frontier Ω) G) y)) ^ p ≤
      ENNReal.ofReal (S.lpConst α p * A * (whitneySum Ω ((m : ℝ) + p * (α - 1))).toReal ^ (1 / p))
        ^ p := by
  refine (S.lintegral_dirac_ext_le hm hΩ hΩb hne hα hα1 hp hA hG).trans_eq ?_
  set s := (whitneySum Ω ((m : ℝ) + p * (α - 1))).toReal
  have hs0 : 0 ≤ s := ENNReal.toReal_nonneg
  have hcD := S.cD_nonneg α
  rw [← ENNReal.ofReal_toReal hs, ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_rpow_of_nonneg (by have := S.lpConst_nonneg α p; positivity) hp.le]
  congr 1
  have hk : 0 ≤ S.cD α ^ p * √(m : ℝ) ^ (-((m : ℝ) + p * (α - 1))) := by positivity
  have e1 : ((S.cD α ^ p * √(m : ℝ) ^ (-((m : ℝ) + p * (α - 1)))) ^ (1 / p)) ^ p =
      S.cD α ^ p * √(m : ℝ) ^ (-((m : ℝ) + p * (α - 1))) := by
    rw [← Real.rpow_mul hk, one_div_mul_cancel hp.ne', Real.rpow_one]
  have e2 : (s ^ (1 / p)) ^ p = s := by
    rw [← Real.rpow_mul hs0, one_div_mul_cancel hp.ne', Real.rpow_one]
  simp only [lpConst]
  rw [Real.mul_rpow hcD hA]
  conv_rhs => rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) hA,
    e1, e2]
  ring

/-! ## Theorem 2 -/

/-- The exponent identity `m − p(1 − α) = m(α − β)/(1 − β)` for `p = m/(1 − β)`. -/
theorem exponent_eq {α β : ℝ} (hβ : β < 1) :
    (m : ℝ) + m / (1 - β) * (α - 1) = m * (α - β) / (1 - β) := by
  field_simp [show (1 - β) ≠ 0 by linarith]; ring

/-- **[ABBDeSS12, Theorem 2], the estimate** for any bounded open `Ω` with
`s(𝐝) < ∞`, `𝐝 = m(α − β)/(1 − β)`, `0 < β < α ≤ 1`: there are `c₁`, `c₂`, depending only on `α`,
`β` (and the calculus), with
`‖𝓗*_Γ G‖_{β,Γ} ≤ (1 + |Γ|^{α−β} + c₁ s(𝐝)^{(1−β)/m} + c₂ s(𝐝)^{(1−β)/m} |Γ|^β) ‖G‖_{α,Γ}`. -/
theorem holderNorm_hilbert_le (hm : 0 < m) {α β : ℝ} (hβ : 0 < β) (hβα : β < α) (hα1 : α ≤ 1) :
    ∃ c₁ c₂ : ℝ, 0 ≤ c₁ ∧ 0 ≤ c₂ ∧ ∀ Ω : Set 𝔼, IsOpen Ω → Bornology.IsBounded Ω → Ω.Nonempty →
      whitneySum Ω (m * (α - β) / (1 - β)) < ∞ → ∀ G : 𝔼 → V,
        holderNorm S.ν β (frontier Ω) (S.hilbert Ω G) ≤
          ENNReal.ofReal (1 + diam (frontier Ω) ^ (α - β) +
            c₁ * (whitneySum Ω (m * (α - β) / (1 - β))).toReal ^ ((1 - β) / m) +
            c₂ * (whitneySum Ω (m * (α - β) / (1 - β))).toReal ^ ((1 - β) / m) *
              diam (frontier Ω) ^ β) * holderNorm S.ν α (frontier Ω) G := by
  have hβ1 : β < 1 := hβα.trans_le hα1
  have hα : 0 < α := hβ.trans hβα
  set p : ℝ := m / (1 - β) with hp
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hp0 : 0 < p := div_pos hm' (by linarith)
  have hmp : (m : ℝ) < p := by
    rw [hp, lt_div_iff₀ (by linarith)]; nlinarith
  have h1p : 1 / p = (1 - β) / m := by rw [hp]; field_simp
  have hβp : 1 - m / p = β := by rw [hp]; field_simp; ring
  set c : ℝ := S.k * S.cT p * S.lpConst α p with hc
  have hc0 : 0 ≤ c := by
    have := S.k_nonneg; have := S.cT_nonneg p; have := S.lpConst_nonneg α p; positivity
  refine ⟨c, c, hc0, hc0, fun Ω hΩ hΩb hne hs G => ?_⟩
  set Γ := frontier Ω
  have hΓb : Bornology.IsBounded Γ := hΩb.closure.subset frontier_subset_closure
  set D := diam Γ
  have hD := diam_nonneg (s := Γ)
  set s := (whitneySum Ω (m * (α - β) / (1 - β))).toReal
  have hs0 : 0 ≤ s := ENNReal.toReal_nonneg
  set K := 1 + D ^ (α - β) + c * s ^ ((1 - β) / m) + c * s ^ ((1 - β) / m) * D ^ β
  have hK : 1 ≤ K := by
    have : 0 ≤ D ^ (α - β) := by positivity
    have : 0 ≤ c * s ^ ((1 - β) / m) := by positivity
    have : 0 ≤ c * s ^ ((1 - β) / m) * D ^ β := by positivity
    linarith
  -- an infinite norm of `G` is trivial
  by_cases hfin : holderNorm S.ν α Γ G = ∞
  · rw [hfin, ENNReal.mul_top (ENNReal.ofReal_pos.2 (by linarith)).ne']; exact le_top
  have hsup : supNormOn S.ν Γ G ≠ ∞ := fun h => hfin (by simp [holderNorm, h])
  have hsemi : holderSemi S.ν α Γ G ≠ ∞ := fun h => hfin (by simp [holderNorm, h])
  set Sg := (supNormOn S.ν Γ G).toReal
  set A := (holderSemi S.ν α Γ G).toReal
  have hSg : 0 ≤ Sg := ENNReal.toReal_nonneg
  have hA : 0 ≤ A := ENNReal.toReal_nonneg
  -- the `L_p` bound
  set f := S.D (S.ext Γ G)
  set M := S.lpConst α p * A * s ^ ((1 - β) / m)
  have hM : 0 ≤ M := by have := S.lpConst_nonneg α p; positivity
  have hLp : ∫⁻ y in Ω, ENNReal.ofReal (S.ν (f y)) ^ p ≤ ENNReal.ofReal M ^ p := by
    have he : (m : ℝ) + p * (α - 1) = m * (α - β) / (1 - β) := by rw [hp]; exact exponent_eq hβ1
    have := S.lintegral_dirac_ext_le_rpow hm hΩ hΩb hne hα hα1 hp0 hA
      (ENNReal.ofReal_toReal hsemi).ge (by rw [he]; exact hs.ne)
    rwa [he, h1p] at this
  -- the Teodorescu estimates
  have hTsup : ∀ u ∈ Γ, S.ν (S.T Ω f u) ≤ S.cT p * M * D ^ β := by
    intro u hu
    have h := S.teod_sup Ω hΩb p hmp f M hM hLp u (frontier_subset_closure hu)
    rw [hβp] at h
    refine h.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow diam_nonneg
      (diam_le_diam_frontier hΩb) hβ.le) (by have := S.cT_nonneg p; positivity))
  have hThol : ∀ x y, S.ν (S.T Ω f x - S.T Ω f y) ≤ S.cT p * M * dist x y ^ β := by
    intro x y; have := S.teod_holder Ω hΩb p hmp f M hM hLp x y; rwa [hβp] at this
  have hGsup := supNormOn_apply_le hsup
  have hGhol := holderSemi_apply_le hα hsemi
  have hk := S.k_nonneg
  have hcT := S.cT_nonneg p
  -- the two parts of the norm of `𝓗*_Γ G`
  have hHsup : supNormOn S.ν Γ (S.hilbert Ω G) ≤ ENNReal.ofReal (Sg + c * A * s ^ ((1 - β) / m) * D ^ β) := by
    refine (supNormOn_le_ofReal_iff (by positivity)).2 fun u hu => ?_
    calc S.ν (S.hilbert Ω G u) ≤ S.ν (G u) + S.ν (S.κ (S.T Ω f u)) := map_sub_le_add _ _ _
      _ ≤ Sg + S.k * (S.cT p * M * D ^ β) := by
          gcongr
          · exact hGsup u hu
          · exact (S.ν_κ _).trans (mul_le_mul_of_nonneg_left (hTsup u hu) hk)
      _ = Sg + c * A * s ^ ((1 - β) / m) * D ^ β := by simp only [hc, M]; ring
  have hHsemi : holderSemi S.ν β Γ (S.hilbert Ω G) ≤
      ENNReal.ofReal (A * D ^ (α - β) + c * A * s ^ ((1 - β) / m)) := by
    refine (holderSemi_le_ofReal_iff (by positivity) hβ).2 fun x hx y hy => ?_
    have hdist := rpow_dist_le hΓb hβ hβα.le hx hy
    have e : S.hilbert Ω G x - S.hilbert Ω G y = (G x - G y) - S.κ (S.T Ω f x - S.T Ω f y) := by
      simp only [hilbert, map_sub]; abel
    rw [e]
    calc S.ν ((G x - G y) - S.κ (S.T Ω f x - S.T Ω f y))
        ≤ S.ν (G x - G y) + S.ν (S.κ (S.T Ω f x - S.T Ω f y)) := map_sub_le_add _ _ _
      _ ≤ A * (D ^ (α - β) * dist x y ^ β) + S.k * (S.cT p * M * dist x y ^ β) := by
          gcongr
          · exact (hGhol x hx y hy).trans (mul_le_mul_of_nonneg_left hdist hA)
          · exact (S.ν_κ _).trans (mul_le_mul_of_nonneg_left (hThol x y) hk)
      _ = (A * D ^ (α - β) + c * A * s ^ ((1 - β) / m)) * dist x y ^ β := by
          simp only [hc, M]; ring
  calc holderNorm S.ν β Γ (S.hilbert Ω G)
      ≤ ENNReal.ofReal (Sg + c * A * s ^ ((1 - β) / m) * D ^ β) +
          ENNReal.ofReal (A * D ^ (α - β) + c * A * s ^ ((1 - β) / m)) := add_le_add hHsup hHsemi
    _ ≤ ENNReal.ofReal (K * (Sg + A)) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have : 0 ≤ D ^ (α - β) := by positivity
        have : 0 ≤ c * s ^ ((1 - β) / m) := by positivity
        have : 0 ≤ c * s ^ ((1 - β) / m) * D ^ β := by positivity
        simp only [K]; nlinarith
    _ = ENNReal.ofReal K * holderNorm S.ν α Γ G := by
        rw [ENNReal.ofReal_mul (by linarith), holderNorm, ENNReal.ofReal_add hSg hA,
          ENNReal.ofReal_toReal hsup, ENNReal.ofReal_toReal hsemi]

/-- **[ABBDeSS12, Theorem 2]**: for `Γ = frontier Ω` `d`-summable, `0 ≤ d < m`, and
`0 < β < (mα − d)/(m − d) < 1` (condition (5)), `𝓗*_Γ` is bounded from `C^{0,α}(Γ)` into
`C^{0,β}(Γ)` with
`‖𝓗*_Γ‖ ≤ 1 + |Γ|^{α−β} + c₁ s(𝐝)^{(1−β)/m} + c₂ s(𝐝)^{(1−β)/m} |Γ|^β`, `𝐝 = m(α − β)/(1 − β)`,
`c₁`, `c₂` depending only on `α`, `β` (and the calculus); `s(𝐝)` is finite. -/
theorem holderNorm_hilbert_le_of_isDSummable (hm : 0 < m) {α β d : ℝ} (hd : 0 ≤ d)
    (hdm : d < m) (hβ : 0 < β) (hβd : β < (m * α - d) / (m - d))
    (h1 : (m * α - d) / (m - d) < 1) :
    ∃ c₁ c₂ : ℝ, 0 ≤ c₁ ∧ 0 ≤ c₂ ∧ ∀ Ω : Set 𝔼, IsOpen Ω → Bornology.IsBounded Ω → Ω.Nonempty →
      IsDSummable (frontier Ω) d →
        whitneySum Ω (m * (α - β) / (1 - β)) < ∞ ∧ ∀ G : 𝔼 → V,
        holderNorm S.ν β (frontier Ω) (S.hilbert Ω G) ≤
          ENNReal.ofReal (1 + diam (frontier Ω) ^ (α - β) +
            c₁ * (whitneySum Ω (m * (α - β) / (1 - β))).toReal ^ ((1 - β) / m) +
            c₂ * (whitneySum Ω (m * (α - β) / (1 - β))).toReal ^ ((1 - β) / m) *
              diam (frontier Ω) ^ β) * holderNorm S.ν α (frontier Ω) G := by
  have hmd : 0 < (m : ℝ) - d := by linarith
  have hα1 : α < 1 := by
    rw [div_lt_one hmd] at h1; have : (m : ℝ) * α < m := by linarith
    have hm' : (0 : ℝ) < m := by linarith
    nlinarith
  have hβα : β < α := by
    refine hβd.trans_le ?_
    rw [div_le_iff₀ hmd]; nlinarith
  have hβ1 : β < 1 := hβα.trans hα1
  -- `𝐝 > d`
  have hdd : d ≤ m * (α - β) / (1 - β) := by
    rw [le_div_iff₀ (by linarith)]
    rw [lt_div_iff₀ hmd] at hβd
    nlinarith
  obtain ⟨c₁, c₂, h₁, h₂, h⟩ := S.holderNorm_hilbert_le hm hβ hβα hα1.le
  refine ⟨c₁, c₂, h₁, h₂, fun Ω hΩ hΩb hne hsum => ?_⟩
  have hs := whitneySum_lt_top hm hΩb (hsum.mono hdd)
  exact ⟨hs, h Ω hΩ hΩb hne hs⟩

/-! ## Theorem 1 -/

/-- **[ABBDeSS12, Theorem 1]**, its Hölder statements: for `Γ = frontier Ω` `d`-summable,
`0 ≤ d < m`, `d/m < α ≤ 1` (condition (4)), `G ∈ C^{0,α}(Γ)`: there is `p > m` with
`𝒟G̃ ∈ L_p(Ω)` and `T_Ω 𝒟 G̃ ∈ C^{0,(p−m)/p}(ℝᵐ)` (so it is continuous on `ℝᵐ`), and
`𝓗*_Γ G ∈ C^{0,β}(Γ)` for every `0 < β < (mα − d)/(m − d)`. -/
theorem holder_of_isDSummable (hm : 0 < m) {α d : ℝ} (hd : 0 ≤ d) (hdm : d < m) (hαd : d / m < α)
    (hα1 : α ≤ 1) {Ω : Set 𝔼} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hne : Ω.Nonempty)
    (hsum : IsDSummable (frontier Ω) d) {G : 𝔼 → V}
    (hG : holderNorm S.ν α (frontier Ω) G < ∞) :
    (∃ p : ℝ, (m : ℝ) < p ∧ ∃ M : ℝ, 0 ≤ M ∧
      ∫⁻ y in Ω, ENNReal.ofReal (S.ν (S.D (S.ext (frontier Ω) G) y)) ^ p ≤ ENNReal.ofReal M ^ p ∧
      ∀ x y, S.ν (S.T Ω (S.D (S.ext (frontier Ω) G)) x - S.T Ω (S.D (S.ext (frontier Ω) G)) y) ≤
        S.cT p * M * dist x y ^ ((p - m) / p)) ∧
    ∀ β, 0 < β → β < (m * α - d) / (m - d) →
      holderNorm S.ν β (frontier Ω) (S.hilbert Ω G) < ∞ := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hmd : 0 < (m : ℝ) - d := by linarith
  have hα : 0 < α := lt_of_le_of_lt (div_nonneg hd hm'.le) hαd
  have hsemi : holderSemi S.ν α (frontier Ω) G ≠ ∞ := fun h => by
    simp [holderNorm, h] at hG
  have hdα : d < m * α := by rwa [div_lt_iff₀ hm', mul_comm] at hαd
  constructor
  · -- choose `m < p` with `m − p(1 − α) > d`
    -- `p = m + (mα − d)/2` keeps `p(1 − α) ≤ m − d`
    set q : ℝ := m + (m * α - d) / 2
    have hq : (m : ℝ) < q := by simp only [q]; linarith
    have hqe : d ≤ (m : ℝ) + q * (α - 1) := by
      simp only [q]
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (m * α - d) / 2) (by linarith : (0 : ℝ) ≤ 1 - α)]
    have hs := whitneySum_lt_top hm hΩb (hsum.mono hqe)
    have hq0 : 0 < q := by linarith
    set A := (holderSemi S.ν α (frontier Ω) G).toReal
    set M := S.lpConst α q * A * (whitneySum Ω ((m : ℝ) + q * (α - 1))).toReal ^ (1 / q)
    have hM : 0 ≤ M := by
      have := S.lpConst_nonneg α q; positivity
    have hLp := S.lintegral_dirac_ext_le_rpow hm hΩ hΩb hne hα hα1 hq0 ENNReal.toReal_nonneg
      (ENNReal.ofReal_toReal hsemi).ge hs.ne
    refine ⟨q, hq, M, hM, hLp, fun x y => ?_⟩
    have := S.teod_holder Ω hΩb q hq _ M hM hLp x y
    rwa [show 1 - (m : ℝ) / q = (q - m) / q by field_simp] at this
  · intro β hβ hβd
    have h1 : (m * α - d) / (m - d) ≤ 1 := by
      rw [div_le_one hmd]; nlinarith
    have hβα : β < α := by
      refine hβd.trans_le ?_
      rw [div_le_iff₀ hmd]; nlinarith
    obtain ⟨c₁, c₂, -, -, h⟩ := S.holderNorm_hilbert_le hm hβ hβα hα1
    have hdd : d ≤ m * (α - β) / (1 - β) := by
      rw [le_div_iff₀ (by linarith [hβα.trans_le hα1])]
      rw [lt_div_iff₀ hmd] at hβd
      nlinarith
    have hs := whitneySum_lt_top hm hΩb (hsum.mono hdd)
    exact lt_of_le_of_lt (h Ω hΩ hΩb hne hs G) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hG)

/-! ## Theorem 3 -/

/-- **[ABBDeSS12, Theorem 3]** for `𝓗*_Γ`: for `m ≥ 2`, `0 < β < mα + 1 − m < 1`, and constants
`c_Γ > 0`, `R`: there are `c₁`, `c₂`, `c₃`, depending only on `α`, `β`, `c_Γ`, `R` (and the
calculus), such that for every bounded open `Ω` whose frontier `Γ` is lower Ahlfors–David regular
of dimension `m − 1` with constant `c_Γ` for a measure `μ` (in the paper `ℋ^{m−1}`), `μ(Γ) < ∞`,
`|Γ| ≤ R`: `‖𝓗*_Γ‖ ≤ 1 + c₁ μ(Γ)^{(α−β)/(m−1)} + c₂ μ(Γ)^{(1−β)/m} + c₃ μ(Γ)^{(m−1+β)/(m(m−1))}`. -/
theorem holderNorm_hilbert_le_of_isLowerADRegular (hm : 2 ≤ m) {α β cΓ : ℝ} (hcΓ : 0 < cΓ) (R : ℝ)
    (hβ : 0 < β) (hβα : β < m * α + 1 - m) (h1 : m * α + 1 - m < 1) :
    ∃ c₁ c₂ c₃ : ℝ, 0 ≤ c₁ ∧ 0 ≤ c₂ ∧ 0 ≤ c₃ ∧ ∀ (μ : Measure 𝔼) (Ω : Set 𝔼), IsOpen Ω →
      Bornology.IsBounded Ω → Ω.Nonempty →
      IsLowerADRegular μ ((m : ℝ) - 1) cΓ (frontier Ω) → μ (frontier Ω) ≠ ∞ →
      diam (frontier Ω) ≤ R → ∀ G : 𝔼 → V,
        holderNorm S.ν β (frontier Ω) (S.hilbert Ω G) ≤
          ENNReal.ofReal (1 + c₁ * (μ (frontier Ω)).toReal ^ ((α - β) / (m - 1)) +
            c₂ * (μ (frontier Ω)).toReal ^ ((1 - β) / m) +
            c₃ * (μ (frontier Ω)).toReal ^ ((m - 1 + β) / (m * (m - 1)))) *
          holderNorm S.ν α (frontier Ω) G := by
  have hm0 : 0 < m := by omega
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm1 : (0 : ℝ) < m - 1 := by linarith
  have hα1 : α < 1 := by nlinarith
  have hβα' : β < α := by nlinarith
  have hβ1 : β < 1 := by linarith
  set p : ℝ := m / (1 - β) with hp
  set ε : ℝ := 1 - p * (1 - α) with hε
  have hpos : 0 < 1 - β := by linarith
  have hε0 : 0 < ε := by
    simp only [hε, hp]; rw [sub_pos, div_mul_eq_mul_div, div_lt_one hpos]; nlinarith
  have hε1 : ε ≤ 1 := by
    simp only [hε, hp]
    have : 0 ≤ (m : ℝ) / (1 - β) * (1 - α) := by
      have : (0 : ℝ) ≤ m / (1 - β) := by positivity
      nlinarith
    linarith
  have hdd : (m : ℝ) * (α - β) / (1 - β) = (m : ℝ) - 1 + ε := by
    simp only [hε, hp]; field_simp; ring
  obtain ⟨c, c', hc, hc', hcore⟩ := S.holderNorm_hilbert_le hm0 hβ hβα' hα1.le
  obtain ⟨C, hC, hW⟩ := exists_whitneySum_le_of_isLowerADRegular hm0 hcΓ R
  set q : ℝ := (1 - β) / m with hqdef
  have hq : 0 < q := by positivity
  set a : ℝ := (C / ε) ^ q
  have ha : 0 ≤ a := by positivity
  refine ⟨(1 / cΓ) ^ ((α - β) / (m - 1)), c * a, c' * a * (1 / cΓ) ^ (β / (m - 1)),
    by positivity, by positivity, by positivity, fun μ Ω hΩ hΩb hne hAD hμ hR G => ?_⟩
  set Γ := frontier Ω
  set H := (μ Γ).toReal
  have hH : 0 ≤ H := ENNReal.toReal_nonneg
  -- `s(𝐝) ≤ C μ(Γ)/ε` (Lemma 3)
  have hsW := hW μ Ω hΩb hAD hμ hR ε hε0 hε1
  rw [← hdd] at hsW
  have hs : whitneySum Ω (m * (α - β) / (1 - β)) < ∞ := lt_of_le_of_lt hsW ENNReal.ofReal_lt_top
  set sR := (whitneySum Ω (m * (α - β) / (1 - β))).toReal
  have hsR0 : 0 ≤ sR := ENNReal.toReal_nonneg
  have hsR : sR ≤ C / ε * H :=
    (ENNReal.toReal_le_of_le_ofReal (by positivity) hsW).trans_eq (by ring)
  -- `|Γ| ≤ (μ(Γ)/c_Γ)^{1/(m−1)}` (observation (i))
  set D := diam Γ
  have hD0 : 0 ≤ D := diam_nonneg
  set X := 1 / cΓ * H
  have hX : 0 ≤ X := by positivity
  have hdiam : D ≤ X ^ (1 / ((m : ℝ) - 1)) := diam_le_of_isLowerADRegular hAD hcΓ hμ hm1
  have hXpow : ∀ r : ℝ, 0 ≤ r → D ^ r ≤ (1 / cΓ) ^ (r / (m - 1)) * H ^ (r / (m - 1)) := by
    intro r hr
    calc D ^ r ≤ (X ^ (1 / ((m : ℝ) - 1))) ^ r := Real.rpow_le_rpow hD0 hdiam hr
      _ = (1 / cΓ) ^ (r / (m - 1)) * H ^ (r / (m - 1)) := by
          rw [← Real.rpow_mul hX, Real.mul_rpow (by positivity) hH]; congr 2 <;> ring
  have hsq : sR ^ q ≤ a * H ^ q := by
    calc sR ^ q ≤ (C / ε * H) ^ q := Real.rpow_le_rpow hsR0 hsR hq.le
      _ = a * H ^ q := Real.mul_rpow (by positivity) hH
  refine (hcore Ω hΩ hΩb hne hs G).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
  have t1 := hXpow (α - β) (by linarith)
  have t2 : c * sR ^ q ≤ c * a * H ^ q := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hsq hc
  have t3 : c' * sR ^ q * D ^ β ≤
      c' * a * (1 / cΓ) ^ (β / (m - 1)) * H ^ (((m : ℝ) - 1 + β) / (m * (m - 1))) := by
    have hexp : ((m : ℝ) - 1 + β) / (m * (m - 1)) = q + β / (m - 1) := by
      simp only [hqdef]; field_simp; ring
    rw [hexp, Real.rpow_add' hH (by positivity)]
    have := hXpow β hβ.le
    calc c' * sR ^ q * D ^ β ≤ c' * (a * H ^ q) * ((1 / cΓ) ^ (β / (m - 1)) * H ^ (β / (m - 1))) := by
          gcongr
      _ = _ := by ring
  linarith

end HolderTeodorescuCalculus

end ClassicalAnalysis
