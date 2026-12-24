/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import ClassicalAnalysis.PolynomialFischer.FischerProjection
public import ClassicalAnalysis.PolynomialFischer.FischerBijection
public import ClassicalAnalysis.PolynomialFischer.FischerPolar

/-!
# The comparator challenge: [Fis18]

Generated from `CliffordAnalysis/Literature/Fischer1918Differentiationsprozesse.lean`, not written by hand:
its statements, word for word, with `sorry`, importing what it imports.
-/

public section

open MvPolynomial

open ClassicalAnalysis

namespace CliffordAnalysis.Comparator.Fis18

open ClassicalAnalysis

/-! ### Einleitung I: the normalized representation -/

/-- **[Fis18, Einleitung I], p. 3**: the operator `R = f₁ f̄₁(∂) + ⋯ + f_k f̄_k(∂)`, so that
`R F = f₁ N₁ + ⋯ + f_k N_k` with `Nᵢ = f̄ᵢ(∂) F`. -/
theorem operator_R {n k : ℕ} (f : Fin k → MvPolynomial (Fin n) ℝ) (F : MvPolynomial (Fin n) ℝ) :
    fischerNormalOperator f F = ∑ i, f i * fischerOperator n (f i) F := sorry

/-- **[Fis18, Einleitung I, Satz], p. 3**: for forms `f₁, …, f_k`, if `M ≡ 0 mod f₁, …, f_k` one can
set `M = f₁ N₁ + ⋯ + f_k N_k` with `Nᵢ = f̄ᵢ(∂) F` for one and the same `F`, that is `M = R F`. -/
theorem normal_representation {n k : ℕ} {f : Fin k → MvPolynomial (Fin n) ℝ} {deg : Fin k → ℕ}
    (hf : ∀ i, (f i).IsHomogeneous (deg i)) {M : MvPolynomial (Fin n) ℝ}
    (hM : M ∈ Ideal.span (Set.range f)) : ∃ F, fischerNormalOperator f F = M := sorry

/-- **[Fis18, Einleitung I, Satz], p. 3**: the forms `N₁, …, N_k` are completely determined by this
requirement: `R F = R G` gives `f̄ᵢ(∂) F = f̄ᵢ(∂) G` for every `i`. -/
theorem normal_representation_unique {n k : ℕ} {f : Fin k → MvPolynomial (Fin n) ℝ}
    {F G : MvPolynomial (Fin n) ℝ} (h : fischerNormalOperator f F = fischerNormalOperator f G)
    (i : Fin k) : fischerOperator n (f i) F = fischerOperator n (f i) G := sorry

/-- **[Fis18, Einleitung I], p. 3**: `F` in `M = R F` can be chosen with `F ≡ 0 mod f₁, …, f_k`,
and is then completely determined; here for `M` of degree `d`, with `F` of degree `d`. -/
theorem normal_representation_ideal {n k d : ℕ} {f : Fin k → MvPolynomial (Fin n) ℝ}
    {deg : Fin k → ℕ} (hf : ∀ i, (f i).IsHomogeneous (deg i)) {M : MvPolynomial (Fin n) ℝ}
    (hM : M ∈ Ideal.span (Set.range f)) (hMd : M.IsHomogeneous d) :
    ∃! F, F ∈ Ideal.span (Set.range f) ∧ F.IsHomogeneous d ∧ fischerNormalOperator f F = M := sorry

/-- **[Fis18, Einleitung I, (1.)], p. 3; p. 4**: there are constants `a₁, …, a_r`, depending only
on the forms `f₁, …, f_k` and the degree `d`, with `M = (a₁ R + ⋯ + a_r Rʳ) M` for every form
`M ≡ 0 mod f₁, …, f_k` of degree `d`. -/
theorem equation_1 {n k : ℕ} {f : Fin k → MvPolynomial (Fin n) ℝ} {deg : Fin k → ℕ}
    (hf : ∀ i, (f i).IsHomogeneous (deg i)) (d : ℕ) :
    ∃ p : Polynomial ℝ, p.coeff 0 = 0 ∧ ∀ M : MvPolynomial (Fin n) ℝ, M.IsHomogeneous d →
      M ∈ Ideal.span (Set.range f) → Polynomial.aeval (fischerNormalOperator f) p M = M := sorry

/-! ### Einleitung II: the Spaltungssatz -/

/-- **[Fis18, Einleitung II, Satz], p. 4**: given forms `f₁, …, f_k`, every `F` splits as
`F = M + Φ` with `M ≡ 0 mod f₁, …, f_k` and `f̄₁(∂) Φ = ⋯ = f̄_k(∂) Φ = 0`. -/
theorem spaltungssatz {n k : ℕ} {f : Fin k → MvPolynomial (Fin n) ℝ} {deg : Fin k → ℕ}
    (hf : ∀ i, (f i).IsHomogeneous (deg i)) (F : MvPolynomial (Fin n) ℝ) :
    ∃ M Φ, M ∈ Ideal.span (Set.range f) ∧ (∀ i, fischerOperator n (f i) Φ = 0) ∧ F = M + Φ := sorry

/-- **[Fis18, Einleitung II, Satz], p. 4**: `M` and `Φ` are completely determined by these
requirements. -/
theorem spaltungssatz_unique {n k : ℕ} {f : Fin k → MvPolynomial (Fin n) ℝ}
    {M M' Φ Φ' : MvPolynomial (Fin n) ℝ}
    (hM : M ∈ Ideal.span (Set.range f)) (hM' : M' ∈ Ideal.span (Set.range f))
    (hΦ : ∀ i, fischerOperator n (f i) Φ = 0) (hΦ' : ∀ i, fischerOperator n (f i) Φ' = 0)
    (heq : M + Φ = M' + Φ') : M = M' ∧ Φ = Φ' := sorry

/-- **[Fis18, Einleitung II], pp. 4–5**: the splitting by an explicit formula: from `F = M + Φ`,
(1) and `R Φ = 0`, `M = (a₁ R + ⋯ + a_r Rʳ) F`. -/
theorem splitting_formula {n k : ℕ} {f : Fin k → MvPolynomial (Fin n) ℝ} {p : Polynomial ℝ}
    (hp0 : p.coeff 0 = 0) {M Φ : MvPolynomial (Fin n) ℝ}
    (hM : Polynomial.aeval (fischerNormalOperator f) p M = M)
    (hΦ : ∀ i, fischerOperator n (f i) Φ = 0) :
    Polynomial.aeval (fischerNormalOperator f) p (M + Φ) = M := sorry

/-! ### §4: special polar processes and the Hauptfaltung -/

/-- **[Fis18, §4 II, (33.)], p. 28**: with `K(x) = f(∂/∂x) F(x)` and `M(x) = f(x) G(x)` (32),
`M(∂/∂x) F(x) = G(∂/∂x) K(x)`. -/
theorem equation_33 {n : ℕ} (f F G : MvPolynomial (Fin n) ℝ) :
    fischerOperator n (f * G) F = fischerOperator n G (fischerOperator n f F) := sorry

/-- **[Fis18, §4 III, (34.)], p. 29**: for `F(x) = ∑ a_α x^α` and `F₁(x) = ∑ a′_α x^α`,
`[F̄(∂/∂x) F₁(x)]₀ = ∑ α₁! ⋯ αₙ! ā_α a′_α`. -/
theorem equation_34 {n : ℕ} (F F₁ : MvPolynomial (Fin n) ℝ) :
    (fischerOperator n F F₁).coeff 0 = ∑ α ∈ F.support, fischerWeight α * F.coeff α * F₁.coeff α := sorry

/-- **[Fis18, §4 III, (35.)], p. 29**: always `[F̄(∂/∂x) F₁(x)]₀ = [F₁(∂/∂x) F̄(x)]₀`. -/
theorem equation_35 {n : ℕ} (F F₁ : MvPolynomial (Fin n) ℝ) :
    (fischerOperator n F F₁).coeff 0 = (fischerOperator n F₁ F).coeff 0 := sorry

/-- **[Fis18, §4 III, (36.)], p. 29**: `[F̄(∂/∂x) F(x)]₀ = ∑ α₁! ⋯ αₙ! |a_α|²` is real and `> 0`
when `F(x) ≠ 0`. -/
theorem equation_36 {n : ℕ} {F : MvPolynomial (Fin n) ℝ} (hF : F ≠ 0) :
    0 < (fischerOperator n F F).coeff 0 := sorry

/-- **[Fis18, §4 III], p. 29**: hence `F̄(∂/∂x) F(x) ≠ 0` when `F(x) ≠ 0`. -/
theorem section_4_III_ne_zero {n : ℕ} {F : MvPolynomial (Fin n) ℝ} (hF : F ≠ 0) :
    fischerOperator n F F ≠ 0 := sorry

/-- **[Fis18, §4 III], p. 29**: a special polar process of the first kind can be put in the form
`f(∂/∂x)` in only one way: if `f(x) ≠ 0`, then `f(∂/∂x) ≠ {0}`. -/
theorem section_4_III_operator_ne_zero {n : ℕ} {f : MvPolynomial (Fin n) ℝ} (hf : f ≠ 0) :
    fischerOperator n f ≠ 0 := sorry

/-- **[Fis18, §4 III], p. 30**: the Hauptfaltung of `(Ω)`, `F̄(·) F₁(·) = [F̄(∂/∂x) F₁(x)]₀`. -/
theorem hauptfaltung {n : ℕ} (F F₁ : MvPolynomial (Fin n) ℝ) :
    fischerInner F F₁ = (fischerOperator n F F₁).coeff 0 := sorry

/-- **[Fis18, §4 IV, Satz 19, (38.)], p. 30**: with `N(x) = f̄(∂/∂x) F(x)` and `M(x) = f(x) G(x)`
(37), `M̄(∂/∂x) F(x) = Ḡ(∂/∂x) N(x)`. -/
theorem equation_38 {n : ℕ} (f F G : MvPolynomial (Fin n) ℝ) :
    fischerOperator n (f * G) F = fischerOperator n G (fischerOperator n f F) := sorry

/-- **[Fis18, §4 IV, Satz 19], p. 30**: all the more `M̄(·) F(·) = Ḡ(·) N(·)`, so that
`A = f̄(∂/∂x)` and `B = f(x)` are a reciprocal pair for the Hauptfaltungen. -/
theorem satz_19 {n : ℕ} (f F G : MvPolynomial (Fin n) ℝ) :
    fischerInner (f * G) F = fischerInner G (fischerOperator n f F) := sorry

/-- **[Fis18, §4 IV, Satz 19, s₂], p. 30**: if `F(x) ≡ 0 mod f(x)` and `f̄(∂/∂x) F(x) = 0`, then
`F(x) = 0`. -/
theorem satz_19_s2 {n : ℕ} {f F : MvPolynomial (Fin n) ℝ} (hF : F ∈ Ideal.span {f})
    (h : fischerOperator n f F = 0) : F = 0 := sorry

/-- **[Fis18, §4 IV, (40.)], pp. 30–31**: if `f(x) ≠ 0` and `G(x) ≠ 0`, then always
`f̄(∂/∂x) f(x) G(x) ≠ 0`. -/
theorem equation_40 {n : ℕ} {f G : MvPolynomial (Fin n) ℝ} (hf : f ≠ 0) (hG : G ≠ 0) :
    fischerOperator n f (f * G) ≠ 0 := sorry

/-- **[Fis18, §4 IV, (25*.)], p. 31, footnote**: with `N(x) = f̄(∂/∂x) F(x)` (37),
`[F̄(∂/∂x) f(x) f̄(∂/∂x) F(x)]₀ = [N̄(∂/∂x) N(x)]₀`. -/
theorem equation_25_star {n : ℕ} (f F : MvPolynomial (Fin n) ℝ) :
    (fischerOperator n F (f * fischerOperator n f F)).coeff 0 =
      (fischerOperator n (fischerOperator n f F) (fischerOperator n f F)).coeff 0 := sorry

/-- **[Fis18, §4 IV], p. 31, footnote**: the second equation of (25*) holds in the Verschärfung
`Ḡ(∂/∂x) f̄(∂/∂x) f(x) G(x) = M̄(∂/∂x) M(x)`, `M(x) = f(x) G(x)` (37), whose constant terms it
equates. -/
theorem equation_25_star_verschaerfung {n : ℕ} (f G : MvPolynomial (Fin n) ℝ) :
    fischerOperator n G (fischerOperator n f (f * G)) = fischerOperator n (f * G) (f * G) := sorry

/-- **[Fis18, §4 V, Satz 20, s₂], p. 32**: if a function `F(x)` satisfies the `1 + k` conditions
`F(x) ≡ 0 modd. f₁(x), …, f_k(x)` and `f̄₁(∂/∂x) F(x) = 0, …, f̄_k(∂/∂x) F(x) = 0`, then
`F(x) = 0`. -/
theorem satz_20_s2 {n k : ℕ} {f : Fin k → MvPolynomial (Fin n) ℝ} {F : MvPolynomial (Fin n) ℝ}
    (hF : F ∈ Ideal.span (Set.range f)) (h : ∀ i, fischerOperator n (f i) F = 0) : F = 0 := sorry

/-- **[Fis18, §4 V, Satz 20, r₂], p. 32**: if `k` functions `Gᵢ(x) = f̄ᵢ(∂/∂x) F(x)` derive from one
and the same `F(x)` and satisfy `0 = f₁(x) G₁(x) + ⋯ + f_k(x) G_k(x)`, then `Gᵢ(x) = 0`. -/
theorem satz_20_r2 {n k : ℕ} {f : Fin k → MvPolynomial (Fin n) ℝ} {F : MvPolynomial (Fin n) ℝ}
    (h : ∑ i, f i * fischerOperator n (f i) F = 0) (i : Fin k) : fischerOperator n (f i) F = 0 := sorry

/-- **[Fis18, §4 V, (42.)], pp. 32–33**: from the one equation `R F(x) = 0` follow the `k`
equations `f̄₁(∂/∂x) F(x) = 0, …, f̄_k(∂/∂x) F(x) = 0`. -/
theorem equation_42 {n k : ℕ} {f : Fin k → MvPolynomial (Fin n) ℝ} {F : MvPolynomial (Fin n) ℝ}
    (h : fischerNormalOperator f F = 0) (i : Fin k) : fischerOperator n (f i) F = 0 := sorry

/-- **[Fis18, §4 V, (25.)], p. 32, footnote**: with `Nⱼ(x) = f̄ⱼ(∂/∂x) F(x)`,
`[F̄(∂/∂x) R F(x)]₀ = ∑ⱼ [N̄ⱼ(∂/∂x) Nⱼ(x)]₀`, a sum of `k` equations (25*). -/
theorem section_4_V_equation_25 {n k : ℕ} (f : Fin k → MvPolynomial (Fin n) ℝ)
    (F : MvPolynomial (Fin n) ℝ) :
    (fischerOperator n F (fischerNormalOperator f F)).coeff 0 =
      ∑ j, (fischerOperator n (fischerOperator n (f j) F) (fischerOperator n (f j) F)).coeff 0 := sorry

/-- **[Fis18, §4 V], p. 33, footnote**: the equation for `s₂` holds in the Verschärfung
`∑ⱼ Ḡⱼ(∂/∂x) f̄ⱼ(∂/∂x) ∑_β f_β(x) G_β(x) = M̄(∂/∂x) M(x)`, `M(x) = ∑_β f_β(x) G_β(x)`. -/
theorem section_4_V_verschaerfung {n k : ℕ} (f G : Fin k → MvPolynomial (Fin n) ℝ) :
    ∑ j, fischerOperator n (G j) (fischerOperator n (f j) (∑ β, f β * G β)) =
      fischerOperator n (∑ β, f β * G β) (∑ β, f β * G β) := sorry

/-! ### §5: isobaric functions -/

/-- **[Fis18, §5 I], p. 34**: if `f(x)` and `F(x)` are isobaric of weights `l` and `s`, then
`f(∂/∂x) F(x)` is isobaric of weight `s − l`. -/
theorem section_5_I_fischerOperator {n : ℕ} {w : Fin n → ℝ} {l s : ℝ}
    {f F : MvPolynomial (Fin n) ℝ} (hf : f.IsWeightedHomogeneous w l)
    (hF : F.IsWeightedHomogeneous w s) : (fischerOperator n f F).IsWeightedHomogeneous w (s - l) := sorry

/-- **[Fis18, §5 I], p. 34**: if `f(x)` and `F(x)` are isobaric of weights `l` and `s`, then
`f(x) F(x)` is isobaric of weight `s + l`. -/
theorem section_5_I_mul {n : ℕ} {w : Fin n → ℝ} {l s : ℝ} {f F : MvPolynomial (Fin n) ℝ}
    (hf : f.IsWeightedHomogeneous w l) (hF : F.IsWeightedHomogeneous w s) :
    (f * F).IsWeightedHomogeneous w (s + l) := sorry

/-- **[Fis18, §5 II], p. 34**: for positive weights (43), every isobaric Schar is finite; here the
Schar of all isobaric functions of weight `s`. -/
theorem section_5_II_finite {n : ℕ} {w : Fin n → ℝ} (hw : ∀ i, 0 < w i) (s : ℝ) :
    FiniteDimensional ℝ (weightedHomogeneousSubmodule ℝ w s) := sorry

/-- **[Fis18, §5 II], p. 34**: for positive weights the only isobaric functions of weight `0` are
the constants. -/
theorem section_5_II_weight_zero {n : ℕ} {w : Fin n → ℝ} (hw : ∀ i, 0 < w i)
    {F : MvPolynomial (Fin n) ℝ} (hF : F.IsWeightedHomogeneous w 0) : F = C (F.coeff 0) := sorry

/-- **[Fis18, §5 II], p. 34**: for positive weights the only isobaric function of a weight `< 0` is
the function `0`. -/
theorem section_5_II_negative {n : ℕ} {w : Fin n → ℝ} (hw : ∀ i, 0 < w i) {s : ℝ}
    {F : MvPolynomial (Fin n) ℝ} (hF : F.IsWeightedHomogeneous w s) (hs : s < 0) : F = 0 := sorry

/-- **[Fis18, §5 II], p. 34**: for positive weights, if `F(x)`, `F₁(x)` are isobaric and the
weight of `F(x)` is greater than that of `F₁(x)`, then `F(∂/∂x) F₁(x) = 0`. -/
theorem section_5_II_greater {n : ℕ} {w : Fin n → ℝ} (hw : ∀ i, 0 < w i) {l s : ℝ}
    {F F₁ : MvPolynomial (Fin n) ℝ} (hF : F.IsWeightedHomogeneous w l)
    (hF₁ : F₁.IsWeightedHomogeneous w s) (hsl : s < l) : fischerOperator n F F₁ = 0 := sorry

/-- **[Fis18, §5 II], p. 34**: for positive weights, if `F(x)`, `F₁(x)` are isobaric of equal
weight, `F(∂/∂x) F₁(x)` reduces to a constant: `F(∂/∂x) F₁(x) = [F(∂/∂x) F₁(x)]₀`. -/
theorem section_5_II_equal {n : ℕ} {w : Fin n → ℝ} (hw : ∀ i, 0 < w i) {l : ℝ}
    {F F₁ : MvPolynomial (Fin n) ℝ} (hF : F.IsWeightedHomogeneous w l)
    (hF₁ : F₁.IsWeightedHomogeneous w l) :
    fischerOperator n F F₁ = C ((fischerOperator n F F₁).coeff 0) := sorry

/-- **[Fis18, §5 II], p. 34**: hence, by (35), `F(∂/∂x) F₁(x) = F₁(∂/∂x) F(x)` for `F(x)`, `F₁(x)`
isobaric of equal weight. -/
theorem section_5_II_symm {n : ℕ} {w : Fin n → ℝ} (hw : ∀ i, 0 < w i) {l : ℝ}
    {F F₁ : MvPolynomial (Fin n) ℝ} (hF : F.IsWeightedHomogeneous w l)
    (hF₁ : F₁.IsWeightedHomogeneous w l) : fischerOperator n F F₁ = fischerOperator n F₁ F := sorry

/-- **[Fis18, §5 III], p. 35**: for any real weights, the special polar process `f(∂/∂x)` is
isobaric, sending isobaric functions to isobaric functions, if and only if the function `f(x)` is
isobaric. -/
theorem section_5_III {n : ℕ} {w : Fin n → ℝ} (f : MvPolynomial (Fin n) ℝ) :
    (∀ (F : MvPolynomial (Fin n) ℝ) (s : ℝ), F.IsWeightedHomogeneous w s →
        ∃ t, (fischerOperator n f F).IsWeightedHomogeneous w t) ↔
      ∃ l, f.IsWeightedHomogeneous w l := sorry

/-- **[Fis18, §5 III], p. 35**: of the two transposed special polar processes `f(∂/∂x)` and `f(x)`,
if one is isobaric, so is the other. -/
theorem section_5_III_transposed {n : ℕ} {w : Fin n → ℝ} (f : MvPolynomial (Fin n) ℝ) :
    (∀ (F : MvPolynomial (Fin n) ℝ) (s : ℝ), F.IsWeightedHomogeneous w s →
        ∃ t, (fischerOperator n f F).IsWeightedHomogeneous w t) ↔
      ∀ (F : MvPolynomial (Fin n) ℝ) (s : ℝ), F.IsWeightedHomogeneous w s →
        ∃ t, (f * F).IsWeightedHomogeneous w t := sorry

/-! ### §6: Modulsysteme of isobaric functions -/

/-- **[Fis18, §6 I, (44.)], p. 37**: for positive weights and `f(x) ≠ 0` isobaric of weight `l`,
every `F(x)` of weight `s` has a decomposition `F(x) = M(x) + Φ(x)`, `M(x)` of weight `s` with
`M(x) ≡ 0 mod f(x)` and `Φ(x)` of weight `s` with `f̄(∂/∂x) Φ(x) = 0`. -/
theorem equation_44 {n : ℕ} {w : Fin n → ℝ} (hw : ∀ i, 0 < w i) {l s : ℝ}
    {f F : MvPolynomial (Fin n) ℝ} (hf : f.IsWeightedHomogeneous w l) (hf0 : f ≠ 0)
    (hF : F.IsWeightedHomogeneous w s) :
    ∃ M Φ, M.IsWeightedHomogeneous w s ∧ M ∈ Ideal.span {f} ∧ Φ.IsWeightedHomogeneous w s ∧
      fischerOperator n f Φ = 0 ∧ F = M + Φ := sorry

/-- **[Fis18, §6 I, (44.)], p. 37**: the decomposition (44) is unique. -/
theorem equation_44_unique {n : ℕ} {f : MvPolynomial (Fin n) ℝ} (hf0 : f ≠ 0)
    {M M' Φ Φ' : MvPolynomial (Fin n) ℝ} (hM : M ∈ Ideal.span {f}) (hM' : M' ∈ Ideal.span {f})
    (hΦ : fischerOperator n f Φ = 0) (hΦ' : fischerOperator n f Φ' = 0) (heq : M + Φ = M' + Φ') :
    M = M' ∧ Φ = Φ' := sorry

/-- **[Fis18, §6 I], p. 37**: for positive weights and `f(x) ≠ 0` isobaric of weight `l`, every
`G(x)` of weight `s − l` can be put in at least one way in the form `G(x) = f̄(∂/∂x) F(x)` with
`F(x)` of weight `s`. -/
theorem section_6_I_onto {n : ℕ} {w : Fin n → ℝ} (hw : ∀ i, 0 < w i) {l s : ℝ}
    {f G : MvPolynomial (Fin n) ℝ} (hf : f.IsWeightedHomogeneous w l) (hf0 : f ≠ 0)
    (hG : G.IsWeightedHomogeneous w (s - l)) :
    ∃ F, F.IsWeightedHomogeneous w s ∧ fischerOperator n f F = G := sorry

/-- **[Fis18, §6 I, (45.)], p. 37**: for positive weights and `f(x) ≠ 0` isobaric of weight `l`,
the equation `G(x) = f̄(∂/∂x) f(x) G′(x)` defines a one-to-one map of the functions of weight
`s − l` onto themselves (`isobaricFischerGram`, `G′ ↦ f(∂)(f G′)`). -/
theorem equation_45 {n : ℕ} {w : Fin n → ℝ} (hw : ∀ i, 0 < w i) {l : ℝ}
    {f : MvPolynomial (Fin n) ℝ} (hf : f.IsWeightedHomogeneous w l) (hf0 : f ≠ 0) (s : ℝ) :
    Function.Bijective (isobaricFischerGram hf (s - l)) := sorry

/-- **[Fis18, §6 I], p. 37**: for positive weights and `f(x) ≠ 0` isobaric of weight `l`, the
equation `G(x) = f̄(∂/∂x) M(x)` is a one-to-one map between the functions `M(x)` of weight `s` with
`M(x) ≡ 0 mod f(x)` and the functions `G(x)` of weight `s − l`. -/
theorem section_6_I_bijection {n : ℕ} {w : Fin n → ℝ} (hw : ∀ i, 0 < w i) {l s : ℝ}
    {f : MvPolynomial (Fin n) ℝ} (hf : f.IsWeightedHomogeneous w l) (hf0 : f ≠ 0)
    {G : MvPolynomial (Fin n) ℝ} (hG : G.IsWeightedHomogeneous w (s - l)) :
    ∃! M : MvPolynomial (Fin n) ℝ, M.IsWeightedHomogeneous w s ∧ M ∈ Ideal.span {f} ∧
      fischerOperator n f M = G := sorry

/-- **[Fis18, §6 I], p. 37**: there are constants `a₁, …, a_r` with
`G(x) = (a₁ S + ⋯ + a_r Sʳ) G(x)` for every `G(x)` of weight `s − l` and
`M(x) = (a₁ R + ⋯ + a_r Rʳ) M(x)` for every `M(x)` of weight `s` with `M(x) ≡ 0 mod f(x)`, where
`A = f̄(∂/∂x)`, `B = f(x)`, `R = BA`, `S = AB`. -/
theorem section_6_I_constants {n : ℕ} {w : Fin n → ℝ} (hw : ∀ i, 0 < w i) {l : ℝ}
    {f : MvPolynomial (Fin n) ℝ} (hf : f.IsWeightedHomogeneous w l) (hf0 : f ≠ 0) (s : ℝ) :
    ∃ p : Polynomial ℝ, p.coeff 0 = 0 ∧
      (∀ G : MvPolynomial (Fin n) ℝ, G.IsWeightedHomogeneous w (s - l) →
        Polynomial.aeval (fischerOperator n f * LinearMap.mulLeft ℝ f) p G = G) ∧
      ∀ M : MvPolynomial (Fin n) ℝ, M.IsWeightedHomogeneous w s → M ∈ Ideal.span {f} →
        Polynomial.aeval (LinearMap.mulLeft ℝ f * fischerOperator n f) p M = M := sorry

/-- **[Fis18, §6 I], p. 37**: with such constants, the solution of (45),
`G(x) = f̄(∂/∂x) f(x) G′(x)`, is `G′(x) = (a₁ S⁰ + ⋯ + a_r S^{r−1}) G(x)`, a function of weight
`s − l`. -/
theorem section_6_I_resolution {n : ℕ} {w : Fin n → ℝ} {l s : ℝ} {f : MvPolynomial (Fin n) ℝ}
    (hf : f.IsWeightedHomogeneous w l) {p : Polynomial ℝ} (hp0 : p.coeff 0 = 0)
    {G : MvPolynomial (Fin n) ℝ} (hG : G.IsWeightedHomogeneous w (s - l))
    (hpG : Polynomial.aeval (fischerOperator n f * LinearMap.mulLeft ℝ f) p G = G) :
    (Polynomial.aeval (fischerOperator n f * LinearMap.mulLeft ℝ f) p.divX G).IsWeightedHomogeneous
        w (s - l) ∧
      fischerOperator n f
          (f * Polynomial.aeval (fischerOperator n f * LinearMap.mulLeft ℝ f) p.divX G) = G := sorry

/-- **[Fis18, §6 II, (46.)], p. 39**: for positive weights and `f₁(x), …, f_k(x)` isobaric of
weights `l₁, …, l_k`, every `M(x)` of weight `s` with `M(x) ≡ 0 mod f₁(x), …, f_k(x)` can be put in
one and only one way in the form `M(x) = f₁(x) N₁(x) + ⋯ + f_k(x) N_k(x)` with `N₁, …, N_k` a
system of `((N))`: `Nᵢ(x) = f̄ᵢ(∂/∂x) F(x)` for one `F(x)` of weight `s`. -/
theorem equation_46 {n k : ℕ} {w : Fin n → ℝ} (hw : ∀ i, 0 < w i)
    {f : Fin k → MvPolynomial (Fin n) ℝ} {l : Fin k → ℝ}
    (hf : ∀ i, (f i).IsWeightedHomogeneous w (l i)) {s : ℝ}
    {M : MvPolynomial (Fin n) ℝ} (hM : M.IsWeightedHomogeneous w s)
    (hMI : M ∈ Ideal.span (Set.range f)) :
    ∃! N : Fin k → MvPolynomial (Fin n) ℝ,
      (∃ F : MvPolynomial (Fin n) ℝ, F.IsWeightedHomogeneous w s ∧
        ∀ i, N i = fischerOperator n (f i) F) ∧
      M = ∑ i, f i * N i := sorry

/-- **[Fis18, §6 II, (47.)], p. 40**: every system `N₁, …, N_k` of `((N))` can be put in one and
only one way in the form `Nᵢ(x) = f̄ᵢ(∂/∂x) M(x)` with `M(x)` of weight `s`,
`M(x) ≡ 0 mod f₁(x), …, f_k(x)`; here for the system `Nᵢ(x) = f̄ᵢ(∂/∂x) F(x)`. -/
theorem equation_47 {n k : ℕ} {w : Fin n → ℝ} (hw : ∀ i, 0 < w i)
    {f : Fin k → MvPolynomial (Fin n) ℝ} {l : Fin k → ℝ}
    (hf : ∀ i, (f i).IsWeightedHomogeneous w (l i)) {s : ℝ}
    {F : MvPolynomial (Fin n) ℝ} (hF : F.IsWeightedHomogeneous w s) :
    ∃! M : MvPolynomial (Fin n) ℝ, M.IsWeightedHomogeneous w s ∧
      M ∈ Ideal.span (Set.range f) ∧ ∀ i, fischerOperator n (f i) F = fischerOperator n (f i) M := sorry

/-- **[Fis18, §6 II], p. 40**: `M(x) = R M′(x)`, `R = f₁ f̄₁(∂/∂x) + ⋯ + f_k f̄_k(∂/∂x)`, is a
one-to-one map of the functions of weight `s` with `M(x) ≡ 0 mod f₁(x), …, f_k(x)` onto
themselves. -/
theorem section_6_II_normal_bijective {n k : ℕ} {w : Fin n → ℝ} (hw : ∀ i, 0 < w i)
    {f : Fin k → MvPolynomial (Fin n) ℝ} {l : Fin k → ℝ}
    (hf : ∀ i, (f i).IsWeightedHomogeneous w (l i)) {s : ℝ} {M : MvPolynomial (Fin n) ℝ}
    (hM : M.IsWeightedHomogeneous w s) (hMI : M ∈ Ideal.span (Set.range f)) :
    ∃! M' : MvPolynomial (Fin n) ℝ, M'.IsWeightedHomogeneous w s ∧
      M' ∈ Ideal.span (Set.range f) ∧ fischerNormalOperator f M' = M := sorry

/-- **[Fis18, §6 II], p. 40**: `Nᵢ = f̄ᵢ(∂/∂x) f₁ N′₁ + ⋯ + f̄ᵢ(∂/∂x) f_k N′_k`, `i = 1, …, k`,
is a one-to-one map of `((N))` onto itself; here for the system `Nᵢ(x) = f̄ᵢ(∂/∂x) F(x)`. -/
theorem section_6_II_system_bijective {n k : ℕ} {w : Fin n → ℝ} (hw : ∀ i, 0 < w i)
    {f : Fin k → MvPolynomial (Fin n) ℝ} {l : Fin k → ℝ}
    (hf : ∀ i, (f i).IsWeightedHomogeneous w (l i)) {s : ℝ} {F : MvPolynomial (Fin n) ℝ}
    (hF : F.IsWeightedHomogeneous w s) :
    ∃! N' : Fin k → MvPolynomial (Fin n) ℝ,
      (∃ F' : MvPolynomial (Fin n) ℝ, F'.IsWeightedHomogeneous w s ∧
        ∀ i, N' i = fischerOperator n (f i) F') ∧
      ∀ i, fischerOperator n (f i) F = ∑ j, fischerOperator n (f i) (f j * N' j) := sorry

/-- **[Fis18, §6 II, (48.)], p. 40**: there are constants `a₁, …, a_r` with
`M(x) = (a₁ R + ⋯ + a_r Rʳ) M(x)` for every `M(x)` of weight `s` with
`M(x) ≡ 0 mod f₁(x), …, f_k(x)`. -/
theorem equation_48 {n k : ℕ} {w : Fin n → ℝ} (hw : ∀ i, 0 < w i)
    {f : Fin k → MvPolynomial (Fin n) ℝ} {l : Fin k → ℝ}
    (hf : ∀ i, (f i).IsWeightedHomogeneous w (l i)) (s : ℝ) :
    ∃ p : Polynomial ℝ, p.coeff 0 = 0 ∧ ∀ M : MvPolynomial (Fin n) ℝ,
      M.IsWeightedHomogeneous w s → M ∈ Ideal.span (Set.range f) →
        Polynomial.aeval (fischerNormalOperator f) p M = M := sorry

/-- **[Fis18, §6 II, (49.)], p. 40**: with constants as in (48) and
`Π_{jβ} = f̄ⱼ(∂/∂x)(a₁ R⁰ + ⋯ + a_r R^{r−1}) f_β(x)`, every system of `((N))` satisfies
`Nⱼ = Π_{j1} N₁ + ⋯ + Π_{jk} N_k`. -/
theorem equation_49 {n k : ℕ} {w : Fin n → ℝ} (hw : ∀ i, 0 < w i)
    {f : Fin k → MvPolynomial (Fin n) ℝ} {l : Fin k → ℝ}
    (hf : ∀ i, (f i).IsWeightedHomogeneous w (l i)) {s : ℝ} {p : Polynomial ℝ}
    (hp0 : p.coeff 0 = 0)
    (hp : ∀ M : MvPolynomial (Fin n) ℝ, M.IsWeightedHomogeneous w s →
      M ∈ Ideal.span (Set.range f) → Polynomial.aeval (fischerNormalOperator f) p M = M)
    {F : MvPolynomial (Fin n) ℝ} (hF : F.IsWeightedHomogeneous w s) (j : Fin k) :
    fischerOperator n (f j) F = ∑ β, fischerOperator n (f j)
      (Polynomial.aeval (fischerNormalOperator f) p.divX (f β * fischerOperator n (f β) F)) := sorry

/-- **[Fis18, §6 II], p. 40**: with constants as in (48), the functions of the representation
(46) are `Nⱼ(x) = f̄ⱼ(∂/∂x)(a₁ R⁰ + ⋯ + a_r R^{r−1}) M(x)`, a system of `((N))`. -/
theorem equation_46_formula {n k : ℕ} {w : Fin n → ℝ} {f : Fin k → MvPolynomial (Fin n) ℝ}
    {l : Fin k → ℝ} (hf : ∀ i, (f i).IsWeightedHomogeneous w (l i)) {s : ℝ} {p : Polynomial ℝ}
    (hp0 : p.coeff 0 = 0)
    (hp : ∀ M : MvPolynomial (Fin n) ℝ, M.IsWeightedHomogeneous w s →
      M ∈ Ideal.span (Set.range f) → Polynomial.aeval (fischerNormalOperator f) p M = M)
    {M : MvPolynomial (Fin n) ℝ} (hM : M.IsWeightedHomogeneous w s)
    (hMI : M ∈ Ideal.span (Set.range f)) :
    (Polynomial.aeval (fischerNormalOperator f) p.divX M).IsWeightedHomogeneous w s ∧
      M = ∑ j, f j * fischerOperator n (f j) (Polynomial.aeval (fischerNormalOperator f) p.divX M) := sorry

/-- **[Fis18, §6 II], p. 40**: with constants as in (48), the function of the representation (47)
of the system `Nᵢ(x) = f̄ᵢ(∂/∂x) F(x)` is
`M(x) = (a₁ R⁰ + ⋯ + a_r R^{r−1})(f₁ N₁ + ⋯ + f_k N_k)`. -/
theorem equation_47_formula {n k : ℕ} {w : Fin n → ℝ} (hw : ∀ i, 0 < w i)
    {f : Fin k → MvPolynomial (Fin n) ℝ} {l : Fin k → ℝ}
    (hf : ∀ i, (f i).IsWeightedHomogeneous w (l i)) {s : ℝ} {p : Polynomial ℝ}
    (hp0 : p.coeff 0 = 0)
    (hp : ∀ M : MvPolynomial (Fin n) ℝ, M.IsWeightedHomogeneous w s →
      M ∈ Ideal.span (Set.range f) → Polynomial.aeval (fischerNormalOperator f) p M = M)
    {F : MvPolynomial (Fin n) ℝ} (hF : F.IsWeightedHomogeneous w s) :
    (Polynomial.aeval (fischerNormalOperator f) p.divX
        (∑ i, f i * fischerOperator n (f i) F)).IsWeightedHomogeneous w s ∧
      Polynomial.aeval (fischerNormalOperator f) p.divX (∑ i, f i * fischerOperator n (f i) F) ∈
        Ideal.span (Set.range f) ∧
      ∀ j, fischerOperator n (f j) (Polynomial.aeval (fischerNormalOperator f) p.divX
        (∑ i, f i * fischerOperator n (f i) F)) = fischerOperator n (f j) F := sorry

/-- **[Fis18, §6 II], p. 41**: for positive weights every `F(x)` of weight `s` splits in one and
only one way as `F(x) = M(x) + Φ(x)`, `M(x)` of weight `s` with `M(x) ≡ 0 mod f₁(x), …, f_k(x)` and
`Φ(x)` of weight `s` with `f̄₁(∂/∂x) Φ(x) = ⋯ = f̄_k(∂/∂x) Φ(x) = 0`. -/
theorem section_6_II_spaltung {n k : ℕ} {w : Fin n → ℝ} (hw : ∀ i, 0 < w i)
    {f : Fin k → MvPolynomial (Fin n) ℝ} {l : Fin k → ℝ}
    (hf : ∀ i, (f i).IsWeightedHomogeneous w (l i)) {s : ℝ} {F : MvPolynomial (Fin n) ℝ}
    (hF : F.IsWeightedHomogeneous w s) :
    ∃! x : MvPolynomial (Fin n) ℝ × MvPolynomial (Fin n) ℝ,
      x.1.IsWeightedHomogeneous w s ∧ x.1 ∈ Ideal.span (Set.range f) ∧
      x.2.IsWeightedHomogeneous w s ∧ (∀ i, fischerOperator n (f i) x.2 = 0) ∧
      F = x.1 + x.2 := sorry

/-- **[Fis18, §6 II], p. 41**: with constants as in (48), a function `M(x)` of weight `s` satisfies
`M(x) ≡ 0 mod f₁(x), …, f_k(x)` if and only if it satisfies (48). -/
theorem section_6_II_criterion {n k : ℕ} {w : Fin n → ℝ} {f : Fin k → MvPolynomial (Fin n) ℝ}
    {s : ℝ} {p : Polynomial ℝ} (hp0 : p.coeff 0 = 0)
    (hp : ∀ M : MvPolynomial (Fin n) ℝ, M.IsWeightedHomogeneous w s →
      M ∈ Ideal.span (Set.range f) → Polynomial.aeval (fischerNormalOperator f) p M = M)
    {M : MvPolynomial (Fin n) ℝ} (hM : M.IsWeightedHomogeneous w s) :
    M ∈ Ideal.span (Set.range f) ↔ Polynomial.aeval (fischerNormalOperator f) p M = M := sorry

/-- **[Fis18, §6 II], p. 41**: every system `G₁, …, G_k`, `Gᵢ(x)` of weight `s − lᵢ`, splits in one
and only one way as `Gᵢ = Nᵢ + Ψᵢ` with `N₁, …, N_k` in `((N))` and `Ψ₁, …, Ψ_k` in `((Ψ))`:
`Ψᵢ(x)` of weight `s − lᵢ` and `f₁ Ψ₁ + ⋯ + f_k Ψ_k = 0`. -/
theorem section_6_II_system_spaltung {n k : ℕ} {w : Fin n → ℝ} (hw : ∀ i, 0 < w i)
    {f : Fin k → MvPolynomial (Fin n) ℝ} {l : Fin k → ℝ}
    (hf : ∀ i, (f i).IsWeightedHomogeneous w (l i)) {s : ℝ} {G : Fin k → MvPolynomial (Fin n) ℝ}
    (hG : ∀ i, (G i).IsWeightedHomogeneous w (s - l i)) :
    ∃! x : (Fin k → MvPolynomial (Fin n) ℝ) × (Fin k → MvPolynomial (Fin n) ℝ),
      (∃ F : MvPolynomial (Fin n) ℝ, F.IsWeightedHomogeneous w s ∧
        ∀ i, x.1 i = fischerOperator n (f i) F) ∧
      (∀ i, (x.2 i).IsWeightedHomogeneous w (s - l i)) ∧ ∑ i, f i * x.2 i = 0 ∧
      ∀ i, G i = x.1 i + x.2 i := sorry

/-- **[Fis18, §6 II], p. 41**: with constants as in (48), in this splitting
`Nⱼ = Π_{j1} G₁ + ⋯ + Π_{jk} G_k`. -/
theorem section_6_II_system_formula {n k : ℕ} {w : Fin n → ℝ} (hw : ∀ i, 0 < w i)
    {f : Fin k → MvPolynomial (Fin n) ℝ} {l : Fin k → ℝ}
    (hf : ∀ i, (f i).IsWeightedHomogeneous w (l i)) {s : ℝ} {p : Polynomial ℝ}
    (hp0 : p.coeff 0 = 0)
    (hp : ∀ M : MvPolynomial (Fin n) ℝ, M.IsWeightedHomogeneous w s →
      M ∈ Ideal.span (Set.range f) → Polynomial.aeval (fischerNormalOperator f) p M = M)
    {G N Ψ : Fin k → MvPolynomial (Fin n) ℝ}
    (hN : ∃ F : MvPolynomial (Fin n) ℝ, F.IsWeightedHomogeneous w s ∧
      ∀ i, N i = fischerOperator n (f i) F)
    (hΨ : ∑ i, f i * Ψ i = 0) (hGNΨ : ∀ i, G i = N i + Ψ i) (j : Fin k) :
    N j = ∑ β, fischerOperator n (f j)
      (Polynomial.aeval (fischerNormalOperator f) p.divX (f β * G β)) := sorry

/-- **[Fis18, §6 II], p. 41**, from Satz 16: if a function `M(x)` of weight `s` has
`M̄(∂/∂x) Φ(x) = 0` for every `Φ(x)` of weight `s` with
`f̄₁(∂/∂x) Φ(x) = ⋯ = f̄_k(∂/∂x) Φ(x) = 0`, then `M(x) ≡ 0 mod f₁(x), …, f_k(x)`. -/
theorem section_6_II_satz_16_ideal {n k : ℕ} {w : Fin n → ℝ} (hw : ∀ i, 0 < w i)
    {f : Fin k → MvPolynomial (Fin n) ℝ} {l : Fin k → ℝ}
    (hf : ∀ i, (f i).IsWeightedHomogeneous w (l i)) {s : ℝ} {M : MvPolynomial (Fin n) ℝ}
    (hM : M.IsWeightedHomogeneous w s)
    (h : ∀ Φ : MvPolynomial (Fin n) ℝ, Φ.IsWeightedHomogeneous w s →
      (∀ i, fischerOperator n (f i) Φ = 0) → fischerOperator n M Φ = 0) :
    M ∈ Ideal.span (Set.range f) := sorry

/-- **[Fis18, §6 II], p. 41**, from Satz 16: if a system `N₁, …, N_k`, `Nᵢ(x)` of weight `s − lᵢ`,
has `Ψ̄₁(∂/∂x) N₁ + ⋯ + Ψ̄_k(∂/∂x) N_k = 0` for every system `Ψᵢ(x)` of weight `s − lᵢ` with
`Ψ̄₁(∂/∂x) f̄₁(∂/∂x) + ⋯ + Ψ̄_k(∂/∂x) f̄_k(∂/∂x) = {0}`, then there is a function `F(x)` with
`Nᵢ(x) = f̄ᵢ(∂/∂x) F(x)` for every `i`. -/
theorem section_6_II_satz_16_system {n k : ℕ} {w : Fin n → ℝ} (hw : ∀ i, 0 < w i)
    {f : Fin k → MvPolynomial (Fin n) ℝ} {l : Fin k → ℝ}
    (hf : ∀ i, (f i).IsWeightedHomogeneous w (l i)) {s : ℝ} {N : Fin k → MvPolynomial (Fin n) ℝ}
    (hN : ∀ i, (N i).IsWeightedHomogeneous w (s - l i))
    (h : ∀ Ψ : Fin k → MvPolynomial (Fin n) ℝ, (∀ i, (Ψ i).IsWeightedHomogeneous w (s - l i)) →
      ∑ i, fischerOperator n (Ψ i) * fischerOperator n (f i) = 0 →
      ∑ i, fischerOperator n (Ψ i) (N i) = 0) :
    ∃ F : MvPolynomial (Fin n) ℝ, ∀ i, N i = fischerOperator n (f i) F := sorry

/-- **[Fis18, §6 II], p. 41**: with constants `a₁, …, a_r` as in (48) for the weight `s`, in the
decomposition `F(x) = M(x) + Φ(x)` of `F(x)` of weight `s`, `M(x) = (a₁ R + ⋯ + a_r Rʳ) F(x)`. -/
theorem section_6_II_formula {n k : ℕ} {w : Fin n → ℝ} {f : Fin k → MvPolynomial (Fin n) ℝ}
    {s : ℝ} {p : Polynomial ℝ} (hp0 : p.coeff 0 = 0)
    (hp : ∀ M : MvPolynomial (Fin n) ℝ, M.IsWeightedHomogeneous w s →
      M ∈ Ideal.span (Set.range f) → Polynomial.aeval (fischerNormalOperator f) p M = M)
    {F M Φ : MvPolynomial (Fin n) ℝ} (hM : M.IsWeightedHomogeneous w s)
    (hMI : M ∈ Ideal.span (Set.range f)) (hΦ : ∀ i, fischerOperator n (f i) Φ = 0)
    (hF : F = M + Φ) : Polynomial.aeval (fischerNormalOperator f) p F = M := sorry

/-- **[Fis18, §6 III], p. 42; §4 IV, p. 31**: for `f(x) ≠ 0`, every function `G(x)` can be put in
at least one way in the form `G(x) = f̄(∂/∂x) F(x)`. -/
theorem section_6_III {n : ℕ} {f : MvPolynomial (Fin n) ℝ} (hf : f ≠ 0)
    (G : MvPolynomial (Fin n) ℝ) : ∃ F, fischerOperator n f F = G := sorry

/-- **[Fis18, §6 III, (50.)], p. 42**: for positive weights and `f(x) ≠ 0`, with `f_min(x)` its
isobaric component of least weight (`lowestComponent`), the equation
`G(x) = f̄(∂/∂x) f_min(x) G′(x)` defines a one-to-one map of `(Ω)` onto itself. -/
theorem equation_50 {n : ℕ} {w : Fin n → ℝ} (hw : ∀ i, 0 < w i) {f : MvPolynomial (Fin n) ℝ}
    (hf : f ≠ 0) : Function.Bijective (fischerBijectionMap w f hf) := sorry

/-! ### §7: polar processes -/

/-- **[Fis18, §7 II, Satz 23, (58.)], p. 47**: for transposed polar processes `f(x; ∂/∂x)`,
`f(∂/∂x; x)` and any functions `F(x)`, `G(x)`,
`[G(∂/∂x) f(x; ∂/∂x) F(x)]₀ = [F(∂/∂x) f(∂/∂x; x) G(x)]₀`. -/
theorem satz_23 {n : ℕ} (f : MvPolynomial (Fin n ⊕ Fin n) ℝ) (F G : MvPolynomial (Fin n) ℝ) :
    (fischerOperator n G (polarOperator f F)).coeff 0 =
      (fischerOperator n F (polarOperator (rename (Equiv.sumComm _ _) f) G)).coeff 0 := sorry

end CliffordAnalysis.Comparator.Fis18
