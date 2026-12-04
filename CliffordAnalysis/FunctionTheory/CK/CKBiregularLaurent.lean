/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.CK.CKBiregularSeries
public import CliffordAnalysis.Polyaxial.SeparatelyMonogenicLaurent

/-!
# The Laurent series of locally bounded biregular functions

# The Laurent series of locally bounded biregular functions

[BP86, Theorem 3.1, p. 50]: a biregular function `f : ℝ^{n+1} × ℝ^{n+1} → Cl_{0,n}`, `n ≥ 1`, bounded on
the compact subsets of the bi-annulus `G = (B(0, R₁) ∖ B̄(0, r₁)) × (B(0, R₂) ∖ B̄(0, r₂))`, `0 < rⱼ`, is
`f = ∑ P_{r,s} f + ∑ Q_{r,s} f + ∑ R_{r,s} f + ∑ S_{r,s} f`, the four series normally convergent on
the compact subsets of `G`, the terms biregular in `ℝ^{n+1} × ℝ^{n+1}`, off `{x = 0} ∪ {y = 0}`, off
`{y = 0}` and off `{x = 0}` and homogeneous of degrees `(r, s)`, `(−(n+r), −(n+s))`, `(r, −(n+s))` and
`(−(n+r), s)`; the expansion is unique (`exists_biLaurent_biAnnulus`).

The argument is the Taylor case's (`FunctionTheory/CK/CKBiregularSeries.lean`): `f` biregular is
`(f, 0)` separately monogenic for the two actions `biLeftAction`, `biRightAction` of `Cl_{0,n+1}` on
`Cl_{0,n}²` (`isSeparatelyMonogenicPairOn_biSep`), the local bound gives the continuity
(`continuousOn_of_isCKBiregular_of_locallyBounded`), and the two-block Laurent theorem
(`sepLaurentShellTerm_spec`) gives the terms, whose first components are biregular on any open set
where the pair is separately monogenic (`isCKBiregular_of_isSeparatelyMonogenicPairOn`). The terms are
put `0` where they are not defined (`biLaurentTerm`), which makes them homogeneous for every
`t > 0` everywhere (`biLaurentTerm_smul_fst`, `biLaurentTerm_smul_snd`). Uniqueness is the coefficient
argument of `eq_of_shell_expansions` for the four families as one (`laurentFamily`,
`laurentFamily_smul`).
-/

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory

open ClassicalAnalysis

namespace CliffordAnalysis

local notation "𝔈" => euclideanCliffordCoordinateEquiv

section Congr

variable {a b : ℕ} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Separate monogenicity on an open set depends only on the values there. -/
theorem IsSeparatelyMonogenicPairOn.congr {ρ₁ : EuclideanCliffordAlgebra a →ₐ[ℝ] Module.End ℝ W}
    {ρ₂ : EuclideanCliffordAlgebra b →ₐ[ℝ] Module.End ℝ W}
    {F G : EuclideanPoint a × EuclideanPoint b → W} {Ω : Set (EuclideanPoint a × EuclideanPoint b)}
    (hΩ : IsOpen Ω) (hF : IsSeparatelyMonogenicPairOn ρ₁ ρ₂ F Ω) (h : EqOn G F Ω) :
    IsSeparatelyMonogenicPairOn ρ₁ ρ₂ G Ω := by
  refine ⟨fun y₂ => (hF.1 y₂).congr fun y₁ hy₁ => h hy₁,
    fun y₁ => (hF.2.1 y₁).congr fun y₂ hy₂ => h hy₂, fun y hy => ?_, fun y hy => ?_⟩
  · have hU : IsOpen {y₁ | (y₁, y.2) ∈ Ω} := hΩ.preimage (continuous_id.prodMk continuous_const)
    have hev : (fun y₁ => G (y₁, y.2)) =ᶠ[𝓝 y.1] fun y₁ => F (y₁, y.2) := by
      filter_upwards [hU.mem_nhds (show y.1 ∈ {y₁ | (y₁, y.2) ∈ Ω} from hy)] with y₁ hy₁
      exact h hy₁
    rw [actDirac_congr_of_eventuallyEq ρ₁ hev]
    exact hF.2.2.1 y hy
  · have hU : IsOpen {y₂ | (y.1, y₂) ∈ Ω} := hΩ.preimage (continuous_const.prodMk continuous_id)
    have hev : (fun y₂ => G (y.1, y₂)) =ᶠ[𝓝 y.2] fun y₂ => F (y.1, y₂) := by
      filter_upwards [hU.mem_nhds (show y.2 ∈ {y₂ | (y.1, y₂) ∈ Ω} from hy)] with y₂ hy₂
      exact h hy₂
    rw [actDirac_congr_of_eventuallyEq ρ₂ hev]
    exact hF.2.2.2 y hy

end Congr

variable {n : ℕ}

/-- **The first component of a separately monogenic pair is biregular**, on any open set. -/
theorem isCKBiregular_of_isSeparatelyMonogenicPairOn
    {Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))} (hΩ : IsOpen Ω)
    {F : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → BiCoord n}
    (hF : IsSeparatelyMonogenicPairOn (biLeftAction n) (biRightAction n) F Ω) :
    IsCKBiregular Ω fun z => (𝔈 n).symm (F z).1 := by
  have hF' : ∀ z, F z = (𝔈 n ((𝔈 n).symm (F z).1), 𝔈 n ((𝔈 n).symm (F z).2)) :=
    fun z => biCoord_eq _
  refine ⟨fun y => ?_, fun x => ?_, fun z hz => ?_, fun z hz => ?_⟩
  · simpa [Function.comp_def] using contDiff_fst.comp_contDiffOn (hF.1 y)
  · simpa [Function.comp_def] using contDiff_fst.comp_contDiffOn (hF.2.1 x)
  · have hd : DifferentiableAt ℝ (fun x => F (x, z.2)) z.1 :=
      ((hF.1 z.2).differentiableOn one_ne_zero).differentiableAt
        ((isOpen_slice_left hΩ z.2).mem_nhds (by simpa using hz))
    have h1 : DifferentiableAt ℝ (fun x => 𝔈 n ((𝔈 n).symm (F (x, z.2)).1)) z.1 := by
      simpa using hd.fst
    have h2 : DifferentiableAt ℝ (fun x => 𝔈 n ((𝔈 n).symm (F (x, z.2)).2)) z.1 := by
      simpa using hd.snd
    have h := actDirac_biLeftAction h1 h2
    rw [← funext fun x => hF' (x, z.2), hF.2.2.1 z hz] at h
    have h0 := congrArg Prod.fst (biTwist_injective (h.symm.trans (map_zero _).symm))
    simpa using h0
  · have hd : DifferentiableAt ℝ (fun y => F (z.1, y)) z.2 :=
      ((hF.2.1 z.1).differentiableOn one_ne_zero).differentiableAt
        ((isOpen_slice_right hΩ z.1).mem_nhds (by simpa using hz))
    have h1 : DifferentiableAt ℝ (fun y => 𝔈 n ((𝔈 n).symm (F (z.1, y)).1)) z.2 := by
      simpa using hd.fst
    have h2 : DifferentiableAt ℝ (fun y => 𝔈 n ((𝔈 n).symm (F (z.1, y)).2)) z.2 := by
      simpa using hd.snd
    have h := actDirac_biRightAction h1 h2
    rw [← funext fun y => hF' (z.1, y), hF.2.2.2 z hz] at h
    have h0 := congrArg Prod.fst (biTwist_injective (h.symm.trans (map_zero _).symm))
    simpa using h0

/-! ## The terms -/

/-- **The terms of the Laurent series** of `f` on the bi-annulus `r₁ < |x| < R₁`, `r₂ < |y| < R₂`
[BP86, (3.1), (3.3)–(3.5)]: the first component of the separately monogenic Laurent terms of
`(𝔈 f, 0)` (`sepLaurentShellTerm`), put `0` off `shellDom ε₁ × shellDom ε₂`. `(true, true)` gives
`P_{r,s} f`, `(false, false)` gives `Q_{r,s} f`, `(true, false)` gives `R_{r,s} f` and `(false, true)`
gives `S_{r,s} f`. -/
def biLaurentTerm (r₁ R₁ r₂ R₂ : ℝ)
    (f : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n)
    (ε₁ ε₂ : Bool) (p : ℕ × ℕ) (z : EuclideanPoint (n + 1) × EuclideanPoint (n + 1)) :
    EuclideanCliffordAlgebra n :=
  (𝔈 n).symm (((shellDom (n + 1) ε₁ ×ˢ shellDom (n + 1) ε₂).indicator
    (sepLaurentShellTerm (biLeftAction n) (biRightAction n) r₁ R₁ r₂ R₂ (biSep f) ε₁ ε₂ p.1 p.2)
      z).1)

theorem biLaurentTerm_smul_fst (hn : 1 ≤ n) (r₁ R₁ r₂ R₂ : ℝ)
    (f : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n)
    (ε₁ ε₂ : Bool) (p : ℕ × ℕ) {t : ℝ} (ht : 0 < t) (x y : EuclideanPoint (n + 1)) :
    biLaurentTerm r₁ R₁ r₂ R₂ f ε₁ ε₂ p (t • x, y) =
      t ^ shellDeg n ε₁ p.1 • biLaurentTerm r₁ R₁ r₂ R₂ f ε₁ ε₂ p (x, y) := by
  unfold biLaurentTerm
  by_cases hm : (x, y) ∈ shellDom (n + 1) ε₁ ×ˢ shellDom (n + 1) ε₂
  · have hm' : (t • x, y) ∈ shellDom (n + 1) ε₁ ×ˢ shellDom (n + 1) ε₂ :=
      ⟨mem_shellDom.2 fun h => smul_ne_zero ht.ne' (mem_shellDom.1 hm.1 h), hm.2⟩
    rw [indicator_of_mem hm', indicator_of_mem hm]
    have h := sepLaurentTerm_smul_fst (by omega) (biLeftAction n) (biRightAction n) ε₁ ε₂
      (shellRad ε₁ ((2 * r₁ + R₁) / 3) ((r₁ + 2 * R₁) / 3))
      (shellRad ε₂ ((2 * r₂ + R₂) / 3) ((r₂ + 2 * R₂) / 3)) (biSep f) p.1 p.2 (t := t) (x := (x, y)) fun h => ⟨ht, mem_shellDom.1 hm.1 h⟩
    simp only at h
    simp only [sepLaurentShellTerm, h, Prod.smul_fst, map_smul]
  · have hm' : (t • x, y) ∉ shellDom (n + 1) ε₁ ×ˢ shellDom (n + 1) ε₂ := fun h =>
      hm ⟨mem_shellDom.2 fun he hx => (mem_shellDom.1 h.1 he) (by
        simp only at hx ⊢; rw [hx, smul_zero]), h.2⟩
    rw [indicator_of_notMem hm', indicator_of_notMem hm]
    simp

theorem biLaurentTerm_smul_snd (hn : 1 ≤ n) (r₁ R₁ r₂ R₂ : ℝ)
    (f : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n)
    (ε₁ ε₂ : Bool) (p : ℕ × ℕ) {t : ℝ} (ht : 0 < t) (x y : EuclideanPoint (n + 1)) :
    biLaurentTerm r₁ R₁ r₂ R₂ f ε₁ ε₂ p (x, t • y) =
      t ^ shellDeg n ε₂ p.2 • biLaurentTerm r₁ R₁ r₂ R₂ f ε₁ ε₂ p (x, y) := by
  unfold biLaurentTerm
  by_cases hm : (x, y) ∈ shellDom (n + 1) ε₁ ×ˢ shellDom (n + 1) ε₂
  · have hm' : (x, t • y) ∈ shellDom (n + 1) ε₁ ×ˢ shellDom (n + 1) ε₂ :=
      ⟨hm.1, mem_shellDom.2 fun h => smul_ne_zero ht.ne' (mem_shellDom.1 hm.2 h)⟩
    rw [indicator_of_mem hm', indicator_of_mem hm]
    have h := sepLaurentTerm_smul_snd (by omega) (biLeftAction n) (biRightAction n) ε₁ ε₂
      (shellRad ε₁ ((2 * r₁ + R₁) / 3) ((r₁ + 2 * R₁) / 3))
      (shellRad ε₂ ((2 * r₂ + R₂) / 3) ((r₂ + 2 * R₂) / 3)) (biSep f) p.1 p.2 (t := t) (x := (x, y)) fun h => ⟨ht, mem_shellDom.1 hm.2 h⟩
    simp only at h
    simp only [sepLaurentShellTerm, h, Prod.smul_fst, map_smul]
  · have hm' : (x, t • y) ∉ shellDom (n + 1) ε₁ ×ˢ shellDom (n + 1) ε₂ := fun h =>
      hm ⟨h.1, mem_shellDom.2 fun he hy => (mem_shellDom.1 h.2 he) (by
        simp only at hy ⊢; rw [hy, smul_zero])⟩
    rw [indicator_of_notMem hm', indicator_of_notMem hm]
    simp

/-! ## Four families as one -/

/-- The four families `P`, `Q`, `R`, `S` of a Laurent series as one family indexed by
`(ε₁, ε₂)`: `P` for `(true, true)`, `Q` for `(false, false)`, `R` for `(true, false)`, `S` for
`(false, true)`. -/
def laurentFamily {X V : Type*} (P Q R S : ℕ × ℕ → X → V) (ε₁ ε₂ : Bool) (k l : ℕ) (z : X) : V :=
  if ε₁ then (if ε₂ then P (k, l) z else R (k, l) z) else (if ε₂ then S (k, l) z else Q (k, l) z)

theorem sum_laurentFamily {X V : Type*} [AddCommMonoid V] (P Q R S : ℕ × ℕ → X → V)
    (g : (ℕ × ℕ → V) → V) (z : X) :
    ∑ ε₁, ∑ ε₂, g (fun p : ℕ × ℕ => laurentFamily P Q R S ε₁ ε₂ p.1 p.2 z) =
      g (fun p => P p z) + g (fun p => Q p z) + g (fun p => R p z) + g (fun p => S p z) := by
  simp only [Fintype.sum_bool, laurentFamily, ↓reduceIte, Bool.false_eq_true, Prod.mk.eta]
  abel

/-- **Homogeneity of the four families**, from the homogeneity of [BP86, Theorem 3.1] in each
variable. -/
theorem laurentFamily_smul
    {P Q R S : ℕ × ℕ → EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (h : ∀ p x y, ∀ t : ℝ, 0 < t →
        P p (t • x, y) = t ^ p.1 • P p (x, y) ∧ P p (x, t • y) = t ^ p.2 • P p (x, y) ∧
        Q p (t • x, y) = t ^ (-(n + p.1 : ℤ)) • Q p (x, y) ∧
        Q p (x, t • y) = t ^ (-(n + p.2 : ℤ)) • Q p (x, y) ∧
        R p (t • x, y) = t ^ p.1 • R p (x, y) ∧
        R p (x, t • y) = t ^ (-(n + p.2 : ℤ)) • R p (x, y) ∧
        S p (t • x, y) = t ^ (-(n + p.1 : ℤ)) • S p (x, y) ∧
        S p (x, t • y) = t ^ p.2 • S p (x, y))
    (ε₁ ε₂ : Bool) (k l : ℕ) (t₁ t₂ : ℝ) (x : EuclideanPoint (n + 1) × EuclideanPoint (n + 1))
    (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) :
    laurentFamily (fun p z => 𝔈 n (P p z)) (fun p z => 𝔈 n (Q p z)) (fun p z => 𝔈 n (R p z))
        (fun p z => 𝔈 n (S p z)) ε₁ ε₂ k l (t₁ • x.1, t₂ • x.2) =
      (t₁ ^ shellDeg n ε₁ k * t₂ ^ shellDeg n ε₂ l) •
        laurentFamily (fun p z => 𝔈 n (P p z)) (fun p z => 𝔈 n (Q p z)) (fun p z => 𝔈 n (R p z))
          (fun p z => 𝔈 n (S p z)) ε₁ ε₂ k l x := by
  obtain ⟨hP1, -, hQ1, -, hR1, -, hS1, -⟩ := h (k, l) x.1 (t₂ • x.2) t₁ ht₁
  obtain ⟨-, hP2, -, hQ2, -, hR2, -, hS2⟩ := h (k, l) x.1 x.2 t₂ ht₂
  cases ε₁ <;> cases ε₂ <;>
    simp only [laurentFamily, shellDeg, ↓reduceIte, Bool.false_eq_true, zpow_natCast, hP1, hP2,
      hQ1, hQ2, hR1, hR2, hS1, hS2, smul_smul, map_smul, Prod.mk.eta]

/-! ## The Laurent series -/

theorem setOf_biAnnulus_eq {r₁ R₁ r₂ R₂ : ℝ} (h₁ : 0 < r₁) (h₁' : r₁ < R₁) (h₂ : 0 < r₂)
    (h₂' : r₂ < R₂) :
    {z : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) | r₁ ^ 2 < euclideanNormSq z.1 ∧
        euclideanNormSq z.1 < R₁ ^ 2 ∧ r₂ ^ 2 < euclideanNormSq z.2 ∧
        euclideanNormSq z.2 < R₂ ^ 2} =
      euclideanAnnulus 0 r₁ R₁ ×ˢ euclideanAnnulus 0 r₂ R₂ := by
  have hlow : ∀ {r : ℝ} (x : EuclideanPoint (n + 1)), 0 < r →
      (r ^ 2 < euclideanNormSq x ↔ r < euclideanNorm x) := fun x hr => by
    rw [euclideanNorm, Real.lt_sqrt hr.le]
  ext z
  simp only [mem_ofPred_eq, mem_prod, mem_euclideanAnnulus_zero, euclideanNormSq_lt_sq_iff,
    hlow z.1 h₁, hlow z.2 h₂, abs_of_pos (h₁.trans h₁'), abs_of_pos (h₂.trans h₂'), and_assoc]

/-- **The Laurent series of a locally bounded biregular function in a bi-annulus** [BP86, Theorem 3.1,
p. 50], `n ≥ 1`: for `f` biregular in `G = (B(0, R₁) ∖ B̄(0, r₁)) × (B(0, R₂) ∖ B̄(0, r₂))` and bounded on
its compact subsets there are terms `P_{r,s} f`, `Q_{r,s} f`, `R_{r,s} f`, `S_{r,s} f`, biregular in
`ℝ^{n+1} × ℝ^{n+1}`, off `{x = 0} ∪ {y = 0}`, off `{y = 0}` and off `{x = 0}`, homogeneous of degrees
`(r, s)`, `(−(n+r), −(n+s))`, `(r, −(n+s))` and `(−(n+r), s)`, whose four series converge normally on
the compact subsets of `G` and sum to `f` there; any four such families agree with these on `G`. -/
theorem exists_biLaurent_biAnnulus (hn : 1 ≤ n) {r₁ R₁ r₂ R₂ : ℝ} (h₁ : 0 < r₁) (h₁' : r₁ < R₁)
    (h₂ : 0 < r₂) (h₂' : r₂ < R₂) {G : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))}
    (hG : G = {z | r₁ ^ 2 < euclideanNormSq z.1 ∧ euclideanNormSq z.1 < R₁ ^ 2 ∧
      r₂ ^ 2 < euclideanNormSq z.2 ∧ euclideanNormSq z.2 < R₂ ^ 2})
    {f : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : IsCKBiregular G f) (hb : ∀ K ⊆ G, IsCompact K → ∃ C : ℝ, ∀ p ∈ K, ‖𝔈 n (f p)‖ ≤ C) :
    ∃ P Q R S : ℕ × ℕ → EuclideanPoint (n + 1) × EuclideanPoint (n + 1) →
        EuclideanCliffordAlgebra n,
      (∀ p, IsCKBiregular univ (P p) ∧ IsCKBiregular {z | z.1 ≠ 0 ∧ z.2 ≠ 0} (Q p) ∧
        IsCKBiregular {z | z.2 ≠ 0} (R p) ∧ IsCKBiregular {z | z.1 ≠ 0} (S p)) ∧
      (∀ p x y, ∀ t : ℝ, 0 < t →
        P p (t • x, y) = t ^ p.1 • P p (x, y) ∧ P p (x, t • y) = t ^ p.2 • P p (x, y) ∧
        Q p (t • x, y) = t ^ (-(n + p.1 : ℤ)) • Q p (x, y) ∧
        Q p (x, t • y) = t ^ (-(n + p.2 : ℤ)) • Q p (x, y) ∧
        R p (t • x, y) = t ^ p.1 • R p (x, y) ∧
        R p (x, t • y) = t ^ (-(n + p.2 : ℤ)) • R p (x, y) ∧
        S p (t • x, y) = t ^ (-(n + p.1 : ℤ)) • S p (x, y) ∧
        S p (x, t • y) = t ^ p.2 • S p (x, y)) ∧
      (∀ K ⊆ G, IsCompact K → ∃ M : ℕ × ℕ → ℝ, Summable M ∧ ∀ p, ∀ z ∈ K,
        ‖𝔈 n (P p z)‖ + ‖𝔈 n (Q p z)‖ + ‖𝔈 n (R p z)‖ + ‖𝔈 n (S p z)‖ ≤ M p) ∧
      (∀ z ∈ G, 𝔈 n (f z) = ∑' p, 𝔈 n (P p z) + ∑' p, 𝔈 n (Q p z) + ∑' p, 𝔈 n (R p z) +
        ∑' p, 𝔈 n (S p z)) ∧
      ∀ P' Q' R' S' : ℕ × ℕ → EuclideanPoint (n + 1) × EuclideanPoint (n + 1) →
          EuclideanCliffordAlgebra n,
        (∀ p x y, ∀ t : ℝ, 0 < t →
        P' p (t • x, y) = t ^ p.1 • P' p (x, y) ∧ P' p (x, t • y) = t ^ p.2 • P' p (x, y) ∧
        Q' p (t • x, y) = t ^ (-(n + p.1 : ℤ)) • Q' p (x, y) ∧
        Q' p (x, t • y) = t ^ (-(n + p.2 : ℤ)) • Q' p (x, y) ∧
        R' p (t • x, y) = t ^ p.1 • R' p (x, y) ∧
        R' p (x, t • y) = t ^ (-(n + p.2 : ℤ)) • R' p (x, y) ∧
        S' p (t • x, y) = t ^ (-(n + p.1 : ℤ)) • S' p (x, y) ∧
        S' p (x, t • y) = t ^ p.2 • S' p (x, y)) →
        (∀ K ⊆ G, IsCompact K → ∃ M : ℕ × ℕ → ℝ, Summable M ∧ ∀ p, ∀ z ∈ K,
          ‖𝔈 n (P' p z)‖ + ‖𝔈 n (Q' p z)‖ + ‖𝔈 n (R' p z)‖ + ‖𝔈 n (S' p z)‖ ≤ M p) →
        (∀ z ∈ G, 𝔈 n (f z) = ∑' p, 𝔈 n (P' p z) + ∑' p, 𝔈 n (Q' p z) + ∑' p, 𝔈 n (R' p z) +
          ∑' p, 𝔈 n (S' p z)) →
        ∀ p, EqOn (P' p) (P p) G ∧ EqOn (Q' p) (Q p) G ∧ EqOn (R' p) (R p) G ∧
          EqOn (S' p) (S p) G := by
  subst hG
  rw [setOf_biAnnulus_eq h₁ h₁' h₂ h₂'] at hf hb ⊢
  have hΩ := (isOpen_euclideanAnnulus (0 : EuclideanPoint (n + 1)) r₁ R₁).prod
    (isOpen_euclideanAnnulus (0 : EuclideanPoint (n + 1)) r₂ R₂)
  have hc := continuousOn_of_isCKBiregular_of_locallyBounded hΩ hf hb
  obtain ⟨hmono, hnorm, hsum⟩ := sepLaurentShellTerm_spec (a := n) (b := n) (by omega) (by omega)
    (biLeftAction n) (biRightAction n) h₁ h₁' h₂ h₂' (isSeparatelyMonogenicPairOn_biSep hΩ hf)
    (continuousOn_biSep hc)
  have hcone : ∀ z ∈ euclideanAnnulus (0 : EuclideanPoint (n + 1)) r₁ R₁ ×ˢ
      euclideanAnnulus (0 : EuclideanPoint (n + 1)) r₂ R₂, ∀ ε₁ ε₂,
      z ∈ shellDom (n + 1) ε₁ ×ˢ shellDom (n + 1) ε₂ := by
    rintro z ⟨hz₁, hz₂⟩ ε₁ ε₂
    have h1 := (mem_euclideanAnnulus_zero.1 hz₁).1
    have h2 := (mem_euclideanAnnulus_zero.1 hz₂).1
    refine ⟨mem_shellDom.2 fun _ h => ?_, mem_shellDom.2 fun _ h => ?_⟩
    · rw [h] at h1; simp [euclideanNorm, euclideanNormSq] at h1; linarith
    · rw [h] at h2; simp [euclideanNorm, euclideanNormSq] at h2; linarith
  have hval : ∀ ε₁ ε₂ (p : ℕ × ℕ), ∀ z ∈ euclideanAnnulus (0 : EuclideanPoint (n + 1)) r₁ R₁ ×ˢ
      euclideanAnnulus (0 : EuclideanPoint (n + 1)) r₂ R₂,
      𝔈 n (biLaurentTerm r₁ R₁ r₂ R₂ f ε₁ ε₂ p z) = (sepLaurentShellTerm (biLeftAction n)
        (biRightAction n) r₁ R₁ r₂ R₂ (biSep f) ε₁ ε₂ p.1 p.2 z).1 := fun ε₁ ε₂ p z hz => by
    rw [biLaurentTerm, indicator_of_mem (hcone z hz ε₁ ε₂), LinearEquiv.apply_symm_apply]
  have hreg : ∀ ε₁ ε₂ (p : ℕ × ℕ),
      IsCKBiregular (shellDom (n + 1) ε₁ ×ˢ shellDom (n + 1) ε₂) (biLaurentTerm r₁ R₁ r₂ R₂ f ε₁ ε₂ p) :=
    fun ε₁ ε₂ p => isCKBiregular_of_isSeparatelyMonogenicPairOn
      ((isOpen_shellDom _ ε₁).prod (isOpen_shellDom _ ε₂))
      ((hmono ε₁ ε₂ p.1 p.2).congr ((isOpen_shellDom _ ε₁).prod (isOpen_shellDom _ ε₂))
        fun z hz => indicator_of_mem hz _)
  have hhom : (∀ (p : ℕ × ℕ) (x y : EuclideanPoint (n + 1)), ∀ t : ℝ, 0 < t →
        biLaurentTerm r₁ R₁ r₂ R₂ f true true p (t • x, y) = t ^ p.1 • biLaurentTerm r₁ R₁ r₂ R₂ f true true p (x, y) ∧ biLaurentTerm r₁ R₁ r₂ R₂ f true true p (x, t • y) = t ^ p.2 • biLaurentTerm r₁ R₁ r₂ R₂ f true true p (x, y) ∧
        biLaurentTerm r₁ R₁ r₂ R₂ f false false p (t • x, y) = t ^ (-(n + p.1 : ℤ)) • biLaurentTerm r₁ R₁ r₂ R₂ f false false p (x, y) ∧
        biLaurentTerm r₁ R₁ r₂ R₂ f false false p (x, t • y) = t ^ (-(n + p.2 : ℤ)) • biLaurentTerm r₁ R₁ r₂ R₂ f false false p (x, y) ∧
        biLaurentTerm r₁ R₁ r₂ R₂ f true false p (t • x, y) = t ^ p.1 • biLaurentTerm r₁ R₁ r₂ R₂ f true false p (x, y) ∧
        biLaurentTerm r₁ R₁ r₂ R₂ f true false p (x, t • y) = t ^ (-(n + p.2 : ℤ)) • biLaurentTerm r₁ R₁ r₂ R₂ f true false p (x, y) ∧
        biLaurentTerm r₁ R₁ r₂ R₂ f false true p (t • x, y) = t ^ (-(n + p.1 : ℤ)) • biLaurentTerm r₁ R₁ r₂ R₂ f false true p (x, y) ∧
        biLaurentTerm r₁ R₁ r₂ R₂ f false true p (x, t • y) = t ^ p.2 • biLaurentTerm r₁ R₁ r₂ R₂ f false true p (x, y)) := fun p x y t ht => by
    have hT : ∀ k : ℕ, shellDeg n true k = (k : ℤ) := fun k => rfl
    have hF : ∀ k : ℕ, shellDeg n false k = -((n : ℤ) + k) := fun k => rfl
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa only [hT, zpow_natCast] using biLaurentTerm_smul_fst hn r₁ R₁ r₂ R₂ f true true p ht x y
    · simpa only [hT, zpow_natCast] using biLaurentTerm_smul_snd hn r₁ R₁ r₂ R₂ f true true p ht x y
    · simpa only [hF] using biLaurentTerm_smul_fst hn r₁ R₁ r₂ R₂ f false false p ht x y
    · simpa only [hF] using biLaurentTerm_smul_snd hn r₁ R₁ r₂ R₂ f false false p ht x y
    · simpa only [hT, zpow_natCast] using biLaurentTerm_smul_fst hn r₁ R₁ r₂ R₂ f true false p ht x y
    · simpa only [hF] using biLaurentTerm_smul_snd hn r₁ R₁ r₂ R₂ f true false p ht x y
    · simpa only [hF] using biLaurentTerm_smul_fst hn r₁ R₁ r₂ R₂ f false true p ht x y
    · simpa only [hT, zpow_natCast] using biLaurentTerm_smul_snd hn r₁ R₁ r₂ R₂ f false true p ht x y
  -- normal convergence
  have hnormal : ∀ K ⊆ euclideanAnnulus (0 : EuclideanPoint (n + 1)) r₁ R₁ ×ˢ
      euclideanAnnulus (0 : EuclideanPoint (n + 1)) r₂ R₂, IsCompact K →
      ∃ M : ℕ × ℕ → ℝ, Summable M ∧ ∀ p, ∀ z ∈ K,
        ‖𝔈 n (biLaurentTerm r₁ R₁ r₂ R₂ f true true p z)‖ +
          ‖𝔈 n (biLaurentTerm r₁ R₁ r₂ R₂ f false false p z)‖ +
          ‖𝔈 n (biLaurentTerm r₁ R₁ r₂ R₂ f true false p z)‖ +
          ‖𝔈 n (biLaurentTerm r₁ R₁ r₂ R₂ f false true p z)‖ ≤ M p := by
    intro K hK hKc
    obtain ⟨M, hM, hMb⟩ := hnorm K hK hKc
    refine ⟨fun p => 4 * M p, hM.mul_left 4, fun p z hz => ?_⟩
    have hb' : ∀ ε₁ ε₂, ‖𝔈 n (biLaurentTerm r₁ R₁ r₂ R₂ f ε₁ ε₂ p z)‖ ≤ M p := fun ε₁ ε₂ => by
      rw [hval ε₁ ε₂ p z (hK hz)]
      exact (norm_fst_le _).trans (hMb ε₁ ε₂ p z hz)
    linarith [hb' true true, hb' false false, hb' true false, hb' false true]
  -- the expansion
  have hident : ∀ z ∈ euclideanAnnulus (0 : EuclideanPoint (n + 1)) r₁ R₁ ×ˢ
      euclideanAnnulus (0 : EuclideanPoint (n + 1)) r₂ R₂,
      𝔈 n (f z) = ∑' p, 𝔈 n (biLaurentTerm r₁ R₁ r₂ R₂ f true true p z) +
        ∑' p, 𝔈 n (biLaurentTerm r₁ R₁ r₂ R₂ f false false p z) +
        ∑' p, 𝔈 n (biLaurentTerm r₁ R₁ r₂ R₂ f true false p z) +
        ∑' p, 𝔈 n (biLaurentTerm r₁ R₁ r₂ R₂ f false true p z) := by
    intro z hz
    obtain ⟨hs, he⟩ := hsum z hz
    have hfst : ∀ ε₁ ε₂, (∑' p : ℕ × ℕ, sepLaurentShellTerm (biLeftAction n) (biRightAction n)
        r₁ R₁ r₂ R₂ (biSep f) ε₁ ε₂ p.1 p.2 z).1 =
          ∑' p, 𝔈 n (biLaurentTerm r₁ R₁ r₂ R₂ f ε₁ ε₂ p z) := fun ε₁ ε₂ => by
      rw [tsum_congr fun p => hval ε₁ ε₂ p z hz]
      exact (ContinuousLinearMap.fst ℝ (EuclideanCliffordCoordinates n)
        (EuclideanCliffordCoordinates n)).map_tsum (hs ε₁ ε₂)
    have e := congrArg Prod.fst he
    simp only [biSep, Fintype.sum_bool, Prod.fst_add] at e
    rw [e, hfst, hfst, hfst, hfst]
    abel
  refine ⟨biLaurentTerm r₁ R₁ r₂ R₂ f true true, biLaurentTerm r₁ R₁ r₂ R₂ f false false,
    biLaurentTerm r₁ R₁ r₂ R₂ f true false, biLaurentTerm r₁ R₁ r₂ R₂ f false true,
    fun p => ⟨?_, ?_, ?_, ?_⟩, hhom, hnormal, hident, ?_⟩
  · simpa [shellDom] using hreg true true p
  · convert hreg false false p using 1; ext z; simp [shellDom]
  · convert hreg true false p using 1; ext z; simp [shellDom]
  · convert hreg false true p using 1; ext z; simp [shellDom]
  -- uniqueness
  intro P' Q' R' S' hhom' hnormal' hident' p
  set s₁ := (2 * r₁ + R₁) / 3
  set S₁ := (r₁ + 2 * R₁) / 3
  set s₂ := (2 * r₂ + R₂) / 3
  set S₂ := (r₂ + 2 * R₂) / 3
  have hs₁ : r₁ < s₁ := by simp only [s₁]; linarith
  have hsS₁ : s₁ < S₁ := by simp only [s₁, S₁]; linarith
  have hS₁ : S₁ < R₁ := by simp only [S₁]; linarith
  have hs₂ : r₂ < s₂ := by simp only [s₂]; linarith
  have hsS₂ : s₂ < S₂ := by simp only [s₂, S₂]; linarith
  have hS₂ : S₂ < R₂ := by simp only [S₂]; linarith
  have hKA : euclideanClosedAnnulus 0 s₁ S₁ ×ˢ euclideanClosedAnnulus 0 s₂ S₂ ⊆
      euclideanAnnulus (0 : EuclideanPoint (n + 1)) r₁ R₁ ×ˢ
        euclideanAnnulus (0 : EuclideanPoint (n + 1)) r₂ R₂ :=
    prod_mono (euclideanClosedAnnulus_subset_euclideanAnnulus hs₁ hS₁)
      (euclideanClosedAnnulus_subset_euclideanAnnulus hs₂ hS₂)
  have hKc := (isCompact_euclideanClosedAnnulus (0 : EuclideanPoint (n + 1)) s₁ S₁).prod
    (isCompact_euclideanClosedAnnulus (0 : EuclideanPoint (n + 1)) s₂ S₂)
  obtain ⟨M', hM', hM'b⟩ := hnormal' _ hKA hKc
  obtain ⟨M, hM, hMb⟩ := hnormal _ hKA hKc
  have hmemK : ∀ x : EuclideanPoint (n + 1) × EuclideanPoint (n + 1), s₁ < euclideanNorm x.1 →
      euclideanNorm x.1 < S₁ → s₂ < euclideanNorm x.2 → euclideanNorm x.2 < S₂ →
      x ∈ euclideanClosedAnnulus 0 s₁ S₁ ×ˢ euclideanClosedAnnulus 0 s₂ S₂ :=
    fun x h1 h2 h3 h4 => ⟨⟨by simpa using h1.le, by simpa using h2.le⟩,
      ⟨by simpa using h3.le, by simpa using h4.le⟩⟩
  have key := eq_of_shell_expansions (a := n) (b := n) (W := EuclideanCliffordCoordinates n) hn hn
    (T := laurentFamily (fun p z => 𝔈 n (P' p z)) (fun p z => 𝔈 n (Q' p z))
      (fun p z => 𝔈 n (R' p z)) (fun p z => 𝔈 n (S' p z)))
    (T' := laurentFamily (fun p z => 𝔈 n (biLaurentTerm r₁ R₁ r₂ R₂ f true true p z))
      (fun p z => 𝔈 n (biLaurentTerm r₁ R₁ r₂ R₂ f false false p z))
      (fun p z => 𝔈 n (biLaurentTerm r₁ R₁ r₂ R₂ f true false p z))
      (fun p z => 𝔈 n (biLaurentTerm r₁ R₁ r₂ R₂ f false true p z)))
    (h₁.trans hs₁) hsS₁ (h₂.trans hs₂) hsS₂
    (fun ε₁ ε₂ k l t₁ t₂ x ht₁ ht₂ _ _ => laurentFamily_smul hhom' ε₁ ε₂ k l t₁ t₂ x ht₁ ht₂)
    (fun ε₁ ε₂ k l t₁ t₂ x ht₁ ht₂ _ _ => laurentFamily_smul hhom ε₁ ε₂ k l t₁ t₂ x ht₁ ht₂)
    hM' hM
    (fun ε₁ ε₂ p x h1 h2 h3 h4 => by
      have h := hM'b p x (hmemK x h1 h2 h3 h4)
      have := norm_nonneg (𝔈 n (P' p x)); have := norm_nonneg (𝔈 n (Q' p x))
      have := norm_nonneg (𝔈 n (R' p x)); have := norm_nonneg (𝔈 n (S' p x))
      cases ε₁ <;> cases ε₂ <;> simp only [laurentFamily, ↓reduceIte, Bool.false_eq_true,
        Prod.mk.eta] <;> linarith)
    (fun ε₁ ε₂ p x h1 h2 h3 h4 => by
      have h := hMb p x (hmemK x h1 h2 h3 h4)
      have := norm_nonneg (𝔈 n (biLaurentTerm r₁ R₁ r₂ R₂ f true true p x))
      have := norm_nonneg (𝔈 n (biLaurentTerm r₁ R₁ r₂ R₂ f false false p x))
      have := norm_nonneg (𝔈 n (biLaurentTerm r₁ R₁ r₂ R₂ f true false p x))
      have := norm_nonneg (𝔈 n (biLaurentTerm r₁ R₁ r₂ R₂ f false true p x))
      cases ε₁ <;> cases ε₂ <;> simp only [laurentFamily, ↓reduceIte, Bool.false_eq_true,
        Prod.mk.eta] <;> linarith)
    (fun x h1 h2 h3 h4 => by
      rw [sum_laurentFamily (g := fun g => ∑' p, g p), sum_laurentFamily (g := fun g => ∑' p, g p),
        ← hident' x (hKA (hmemK x h1 h2 h3 h4)), ← hident x (hKA (hmemK x h1 h2 h3 h4))])
  have hz : ∀ z ∈ euclideanAnnulus (0 : EuclideanPoint (n + 1)) r₁ R₁ ×ˢ
      euclideanAnnulus (0 : EuclideanPoint (n + 1)) r₂ R₂, z.1 ≠ 0 ∧ z.2 ≠ 0 := fun z hz =>
    ⟨fun h => mem_shellDom.1 (hcone z hz false false).1 rfl h,
      fun h => mem_shellDom.1 (hcone z hz false false).2 rfl h⟩
  refine ⟨fun z hz' => ?_, fun z hz' => ?_, fun z hz' => ?_, fun z hz' => ?_⟩ <;>
    refine (𝔈 n).injective ?_
  · simpa [laurentFamily] using key true true p.1 p.2 z (hz z hz').1 (hz z hz').2
  · simpa [laurentFamily] using key false false p.1 p.2 z (hz z hz').1 (hz z hz').2
  · simpa [laurentFamily] using key true false p.1 p.2 z (hz z hz').1 (hz z hz').2
  · simpa [laurentFamily] using key false true p.1 p.2 z (hz z hz').1 (hz z hz').2

end CliffordAnalysis
