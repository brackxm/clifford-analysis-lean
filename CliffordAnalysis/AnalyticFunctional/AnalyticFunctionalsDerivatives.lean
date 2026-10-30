/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.AnalyticFunctional.AnalyticFunctionalsCauchy
public import CliffordAnalysis.Harmonic.SphericalTransformIntegral
public import CliffordAnalysis.Spherical.HomogeneousMonogenic

/-!
# Analytic functionals: the derivatives `∂^β T` and the indicatrix of `f ↦ ∂^β f(a)`

The derivatives of an analytic functional through its indicatrix of Fantappiè, for a general
multi-index `β` [BDS82, 22.6, pp. 172–173], and the indicatrix of the functional
`f ↦ ∂^β f(a)` [BDS82, 22.7, p. 173], in the model `ℝ^{n+1}` with `Cl_{0,n+1}`, for the pairing
`fantappiePairing u φ f = ∫ u(t) D(φ f)(t) dt` of `AnalyticFunctional/AnalyticFunctionals.lean`. The case
`|β| = 1` of 22.6 is `fantappiePairing_smoothPartial_left` of
`AnalyticFunctional/AnalyticFunctionalsCauchy.lean`, the case `β = 0` of 22.7 is
`cliffordCoordinates_eq_fantappiePairing_fundamentalSolution`; here they are iterated.

## Main results

* `smoothPartialWord`, `smoothPartialMulti` — the iterated coordinate derivative
  `∂_{i₁} ⋯ ∂_{i_k}` along a word `[i₁, …, i_k]` of coordinates, and the source's `∂^β` for a
  multi-index `β ∈ ℕ^{n+1}`, the word `0^{β₀} 1^{β₁} ⋯ n^{βₙ}`, of length `|β|`
  (`length_multiIndexWord`).
* `smoothRightDirac_smoothPartialWord_eq_zero` — **`∂^β u` is again right monogenic** off `K`
  [BDS82, 22.6, p. 172, first line of the proof]; `smoothDirac_smoothPartialWord_eq_zero`, the
  same for `∂^β f` monogenic in `Ω`.
* `smoothPartial_smoothPartialWord_eqOn` — coordinate derivatives commute with `∂^β` on an open
  set where the function is smooth.
* `fantappiePairing_smoothPartialWord_left`, `fantappiePairing_smoothPartialMulti_left` —
  **the derivatives of an indicatrix** [BDS82, 22.6, pp. 172–173]: for `u` smooth and right
  monogenic off `K`, `f` smooth and monogenic in `Ω`, `φ ∈ Φ(K)` and every `β`,
  `∫ (∂^β u) D(φ f) = (−1)^{|β|} ∫ u D(φ ∂^β f)`, i.e. `⟨T_{∂^β u}, f⟩ = (−1)^{|β|} ⟨T_u, ∂^β f⟩`:
  `∂^β u` is the indicatrix of `∂^β T`.
* `cliffordCoordinates_smoothPartialMulti_eq_fantappiePairing` — **the indicatrix of
  `f ↦ ∂^β f(a)`** [BDS82, 22.7, p. 173]: for `a ∈ K`,
  `∂^β f(a) = ∫ F₁(t) D(φ f)(t) dt` with `F₁(x) = (−1)^{|β|} ∂_x^β E(a − x)`.
* `cliffordCoordinates_smoothPartialMulti_eq_neg_one_pow_fantappiePairing_sub` — the same with
  the kernel `E(x − a)`: `∂^β f(a) = (−1)^{|β|+1} ∫ ∂_x^β E(t − a) D(φ f)(t) dt`, so that
  `F₁(x) = ∂_x^β E(x − a)` exactly when `|β|` is odd
  (`cliffordCoordinates_smoothPartialMulti_eq_fantappiePairing_sub_of_odd`).

Deviations: the derivatives are taken along words of coordinates, the multi-index `∂^β` being
the word `0^{β₀} ⋯ n^{βₙ}`; the identities are proved for every word, which includes every
order of differentiation. As in `AnalyticFunctionalsCauchy.lean`, `u` is smooth and right
monogenic off `K` with no regularity at infinity (the source's `F_j ∈ M̃_(l)(ℝ^{m+1} ∖ K_j)`),
`f` is smooth and monogenic in `Ω`, and the functional is the pairing through one cutoff
`φ ∈ Φ(K)` (by 22.4 it does not depend on it). The source's proof expands `∂^β (f φ)` by
Leibniz's rule and discards the terms with `γ ≠ 0`; here the one-coordinate identity is iterated
instead, which discards one such term at each step. In 22.7 the point `a` lies in the compact
`K` off which the indicatrix lives (the source's `K_j ∋ a`).

Source note: the last line of 22.7, `F₁(x) = ∂_x^β E(x − a)`, holds for `|β|` odd only, as
recorded in `AnalyticFunctional/AnalyticFunctionals.lean`: `E` is odd, so
`(−1)^{|β|} ∂_x^β E(a − x) = (−1)^{|β|+1} ∂_x^β E(x − a)`; for `|β|` even the printed `F₁` is the
indicatrix of `f ↦ −∂^β f(a)`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Metric Set
open scoped ContDiff

namespace CliffordAnalysis

variable {n : ℕ}

/-! ### Iterated coordinate derivatives -/

/-- The iterated coordinate derivative `∂_{i₁} ∂_{i₂} ⋯ ∂_{i_k} f` along the word
`[i₁, …, i_k]`, the innermost derivative being the last letter. -/
def smoothPartialWord {m : ℕ} (L : List (Fin m))
    (f : EuclideanPoint m → EuclideanCliffordAlgebra m) :
    EuclideanPoint m → EuclideanCliffordAlgebra m :=
  L.foldr (fun i g => smoothPartial i g) f

@[simp]
theorem smoothPartialWord_nil {m : ℕ} (f : EuclideanPoint m → EuclideanCliffordAlgebra m) :
    smoothPartialWord [] f = f := rfl

@[simp]
theorem smoothPartialWord_cons {m : ℕ} (i : Fin m) (L : List (Fin m))
    (f : EuclideanPoint m → EuclideanCliffordAlgebra m) :
    smoothPartialWord (i :: L) f = smoothPartial i (smoothPartialWord L f) := rfl

/-- The word `0^{β₀} 1^{β₁} ⋯ (m−1)^{β_{m−1}}` of a multi-index `β ∈ ℕ^m`. -/
def multiIndexWord {m : ℕ} (β : Fin m → ℕ) : List (Fin m) :=
  (List.finRange m).flatMap fun i => List.replicate (β i) i

/-- The word of `β` has length `|β| = ∑ᵢ βᵢ`. -/
theorem length_multiIndexWord {m : ℕ} (β : Fin m → ℕ) :
    (multiIndexWord β).length = ∑ i, β i := by
  rw [multiIndexWord, List.length_flatMap, Fin.sum_univ_def]
  simp only [List.length_replicate]

/-- **The derivative `∂^β f = ∂₀^{β₀} ∂₁^{β₁} ⋯ f`** of a multi-index `β`
[BDS82, 22.6, p. 172]. -/
def smoothPartialMulti {m : ℕ} (β : Fin m → ℕ)
    (f : EuclideanPoint m → EuclideanCliffordAlgebra m) :
    EuclideanPoint m → EuclideanCliffordAlgebra m :=
  smoothPartialWord (multiIndexWord β) f

/-- Coordinate derivatives commute with negation, for any function. -/
theorem smoothPartial_neg {m : ℕ} (i : Fin m)
    (g : EuclideanPoint m → EuclideanCliffordAlgebra m) :
    smoothPartial i (fun x => -g x) = fun x => -smoothPartial i g x := by
  funext x
  simp only [smoothPartial, map_neg, Pi.neg_apply]
  rw [← map_neg]
  congr 1
  funext s
  exact deriv.neg

/-- Iterated coordinate derivatives commute with negation. -/
theorem smoothPartialWord_neg {m : ℕ} (g : EuclideanPoint m → EuclideanCliffordAlgebra m) :
    ∀ L : List (Fin m), smoothPartialWord L (fun x => -g x) =
      fun x => -smoothPartialWord L g x
  | [] => rfl
  | i :: L => by rw [smoothPartialWord_cons, smoothPartialWord_neg g L, smoothPartial_neg]; rfl

/-- Iterated coordinate derivatives only see the germ. -/
theorem smoothPartialWord_congr_of_eventuallyEq {m : ℕ}
    {f g : EuclideanPoint m → EuclideanCliffordAlgebra m} {x : EuclideanPoint m}
    (h : f =ᶠ[𝓝 x] g) :
    ∀ L : List (Fin m), smoothPartialWord L f =ᶠ[𝓝 x] smoothPartialWord L g
  | [] => h
  | i :: L => by
    filter_upwards [(smoothPartialWord_congr_of_eventuallyEq h L).eventuallyEq_nhds] with y hy
    exact smoothPartial_congr_of_eventuallyEq i hy

/-- Iterated coordinate derivatives of a smooth function are smooth. -/
theorem CliffordSmooth.smoothPartialWord {m : ℕ}
    {g : EuclideanPoint m → EuclideanCliffordAlgebra m} (hg : CliffordSmooth g) :
    ∀ L : List (Fin m), CliffordSmooth (CliffordAnalysis.smoothPartialWord L g)
  | [] => hg
  | i :: L => (hg.smoothPartialWord L).smoothPartial i

/-- Iterated coordinate derivatives preserve smoothness on an open set. -/
theorem CliffordSmoothOn.smoothPartialWord {m : ℕ}
    {f : EuclideanPoint m → EuclideanCliffordAlgebra m} {U : Set (EuclideanPoint m)}
    (hf : CliffordSmoothOn f U) (hU : IsOpen U) :
    ∀ L : List (Fin m), CliffordSmoothOn (CliffordAnalysis.smoothPartialWord L f) U
  | [] => hf
  | i :: L => (hf.smoothPartialWord hU L).smoothPartial hU i

/-- On smooth functions, `∂ᵢ` commutes with an iterated coordinate derivative. -/
theorem smoothPartial_smoothPartialWord_of_cliffordSmooth {m : ℕ} (i : Fin m)
    {g : EuclideanPoint m → EuclideanCliffordAlgebra m} (hg : CliffordSmooth g) :
    ∀ L : List (Fin m),
      smoothPartial i (smoothPartialWord L g) = smoothPartialWord L (smoothPartial i g)
  | [] => rfl
  | j :: L => by
    rw [smoothPartialWord_cons, smoothPartialWord_cons,
      smoothPartial_comm i j (hg.smoothPartialWord L),
      smoothPartial_smoothPartialWord_of_cliffordSmooth i hg L]

/-- **`∂ᵢ ∂^β f = ∂^β ∂ᵢ f`** on an open set where `f` is smooth: through a globally smooth
function agreeing with `f` near each point. -/
theorem smoothPartial_smoothPartialWord_eqOn {m : ℕ} (i : Fin m)
    {f : EuclideanPoint m → EuclideanCliffordAlgebra m} {U : Set (EuclideanPoint m)}
    (hf : CliffordSmoothOn f U) (hU : IsOpen U) (L : List (Fin m)) :
    EqOn (smoothPartial i (smoothPartialWord L f)) (smoothPartialWord L (smoothPartial i f)) U := by
  intro x hx
  obtain ⟨g, hg, hfg⟩ := hf.exists_cliffordSmooth_eventuallyEq hU hx
  have h1 := smoothPartial_congr_of_eventuallyEq i (smoothPartialWord_congr_of_eventuallyEq hfg L)
  have h2 : smoothPartial i f =ᶠ[𝓝 x] smoothPartial i g := by
    filter_upwards [hfg.eventuallyEq_nhds] with y hy using smoothPartial_congr_of_eventuallyEq i hy
  rw [h1, (smoothPartialWord_congr_of_eventuallyEq h2 L).self_of_nhds,
    smoothPartial_smoothPartialWord_of_cliffordSmooth i hg L]

/-! ### Derivatives of (right) monogenic functions -/

/-- **`∂^β f` is monogenic** in an open `U` where `f` is smooth and monogenic. -/
theorem smoothDirac_smoothPartialWord_eq_zero {m : ℕ}
    {f : EuclideanPoint m → EuclideanCliffordAlgebra m} {U : Set (EuclideanPoint m)}
    (hU : IsOpen U) (hf : CliffordSmoothOn f U) (hD : ∀ t ∈ U, smoothDirac f t = 0)
    (L : List (Fin m)) : ∀ t ∈ U, smoothDirac (smoothPartialWord L f) t = 0 := by
  have hmon : SmoothMonogenicOnNhd f U :=
    (smoothMonogenicOnNhd_iff_of_isOpen hU).2 ⟨hf, fun t ht => hD t ht⟩
  have key : ∀ L : List (Fin m), SmoothMonogenicOnNhd (smoothPartialWord L f) U := by
    intro L
    induction L with
    | nil => exact hmon
    | cons i L ih => exact smoothMonogenicOnNhd_smoothPartial ih hU i
  exact fun t ht => (key L t ht).2

/-- `∂ᵢ u` is right monogenic in an open `U` where `u` is smooth and right monogenic: by
reversion, from the left case. -/
theorem smoothRightDirac_smoothPartial_eq_zero {m : ℕ}
    {u : EuclideanPoint m → EuclideanCliffordAlgebra m} {U : Set (EuclideanPoint m)}
    (hU : IsOpen U) (hu : CliffordSmoothOn u U) (hD : ∀ t ∈ U, smoothRightDirac u t = 0)
    (i : Fin m) : ∀ t ∈ U, smoothRightDirac (smoothPartial i u) t = 0 := by
  have hat := (cliffordSmoothOn_iff_forall_cliffordSmoothAt hU).1 hu
  have hrev : SmoothMonogenicOnNhd (smoothReverse u) U :=
    smoothRightMonogenicOnNhd_iff_smoothMonogenicOnNhd_smoothReverse.1
      fun x hx => ⟨hat x hx, hD x hx⟩
  have h2 := smoothMonogenicOnNhd_smoothPartial hrev hU i
  have heq : ∀ y ∈ U,
      smoothPartial i (smoothReverse u) y = smoothReverse (smoothPartial i u) y := fun y hy =>
    smoothPartial_comp_linearMap_apply i (CliffordAlgebra.reverse (Q := euclideanQuadraticForm m))
      ((hat y hy).differentiableAt (by simp))
  intro t ht
  have hd : DifferentiableAt ℝ (cliffordCoordinates (smoothPartial i u)) t :=
    ((cliffordSmoothOn_iff_forall_cliffordSmoothAt hU).1 (hu.smoothPartial hU i) t
      ht).differentiableAt (by simp)
  have hev : smoothPartial i (smoothReverse u) =ᶠ[𝓝 t] smoothReverse (smoothPartial i u) := by
    filter_upwards [hU.mem_nhds ht] with y hy using heq y hy
  rw [smoothRightDirac_apply_eq_reverse hd, ← smoothDirac_congr_of_eventuallyEq hev,
    (h2 t ht).2, map_zero]

/-- **`∂^β u` is right monogenic** [BDS82, 22.6, p. 172, first line of the proof] in an open
`U` where `u` is smooth and right monogenic. -/
theorem smoothRightDirac_smoothPartialWord_eq_zero {m : ℕ}
    {u : EuclideanPoint m → EuclideanCliffordAlgebra m} {U : Set (EuclideanPoint m)}
    (hU : IsOpen U) (hu : CliffordSmoothOn u U) (hD : ∀ t ∈ U, smoothRightDirac u t = 0) :
    ∀ L : List (Fin m), ∀ t ∈ U, smoothRightDirac (smoothPartialWord L u) t = 0
  | [] => hD
  | i :: L => smoothRightDirac_smoothPartial_eq_zero hU (hu.smoothPartialWord hU L)
      (smoothRightDirac_smoothPartialWord_eq_zero hU hu hD L) i

/-! ### The pairing -/

/-- The pairing only sees `f` on `Ω`, for `φ` supported in `Ω` open. -/
theorem fantappiePairing_congr_right_of_eqOn {Ω : Set (EuclideanPoint (n + 1))} (hΩ : IsOpen Ω)
    {φ : EuclideanPoint (n + 1) → ℝ} (hφΩ : tsupport φ ⊆ Ω)
    (u : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1))
    {f g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} (hfg : EqOn f g Ω) :
    fantappiePairing u φ f = fantappiePairing u φ g := by
  rw [fantappiePairing, fantappiePairing]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [cliffordCoordinates_apply]
  congr 2
  refine smoothDirac_congr_of_eventuallyEq ?_
  by_cases ht : t ∈ Ω
  · filter_upwards [hΩ.mem_nhds ht] with z hz
    rw [hfg hz]
  · filter_upwards [notMem_tsupport_iff_eventuallyEq.1 fun h => ht (hφΩ h)] with z hz
    simp [hz]

/-- `T_{c u} = c T_u` for a real constant `c`. -/
theorem fantappiePairing_smul_left (c : ℝ)
    (u : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1))
    (φ : EuclideanPoint (n + 1) → ℝ)
    (f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)) :
    fantappiePairing (fun y => c • u y) φ f = c • fantappiePairing u φ f := by
  rw [fantappiePairing, fantappiePairing, ← integral_smul]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [cliffordCoordinates_apply]
  rw [smul_mul_assoc, map_smul]

/-! ### The derivatives of 22.6 -/

/-- **The derivatives of an indicatrix** [BDS82, 22.6, pp. 172–173], along any word of
coordinates: for `K` compact, `u` smooth and right monogenic off `K`, `f` smooth and monogenic in
`Ω` open, and `φ ∈ Φ(K)`, `∫ (∂^L u)(t) D(φ f)(t) dt = (−1)^{|L|} ∫ u(t) D(φ ∂^L f)(t) dt`.
By induction on `L`, from the one-coordinate case `fantappiePairing_smoothPartial_left`, with
`∂^L u` again right monogenic off `K`, `∂ᵢ f` monogenic in `Ω`, and `∂^L ∂ᵢ f = ∂ᵢ ∂^L f`. -/
theorem fantappiePairing_smoothPartialWord_left {K Ω : Set (EuclideanPoint (n + 1))}
    (hK : IsCompact K) (hΩ : IsOpen Ω)
    {u : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hu : CliffordSmoothOn u Kᶜ) (huD : ∀ t ∉ K, smoothRightDirac u t = 0)
    {φ : EuclideanPoint (n + 1) → ℝ} (hφ : φ ∈ fantappieCutoffs K Ω) (L : List (Fin (n + 1))) :
    ∀ f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      CliffordSmoothOn f Ω → (∀ t ∈ Ω, smoothDirac f t = 0) →
        fantappiePairing (smoothPartialWord L u) φ f =
          (-1 : ℝ) ^ L.length • fantappiePairing u φ (smoothPartialWord L f) := by
  have hKo : IsOpen Kᶜ := hK.isClosed.isOpen_compl
  induction L with
  | nil => intro f _ _; simp
  | cons i L ih =>
    intro f hf hDf
    have huL := hu.smoothPartialWord hKo L
    have huLD : ∀ t ∉ K, smoothRightDirac (smoothPartialWord L u) t = 0 := fun t ht =>
      smoothRightDirac_smoothPartialWord_eq_zero hKo hu (fun s hs => huD s hs) L t ht
    have hfi := hf.smoothPartial hΩ i
    have hDfi : ∀ t ∈ Ω, smoothDirac (smoothPartial i f) t = 0 :=
      smoothDirac_smoothPartialWord_eq_zero hΩ hf hDf [i]
    rw [smoothPartialWord_cons, fantappiePairing_smoothPartial_left hK hΩ huL huLD hf hDf hφ i,
      ih (smoothPartial i f) hfi hDfi,
      fantappiePairing_congr_right_of_eqOn hΩ hφ.2.2.1 u
        (smoothPartial_smoothPartialWord_eqOn i hf hΩ L).symm,
      List.length_cons, pow_succ, mul_neg_one, neg_smul, smoothPartialWord_cons]

/-- **`∂^β u` is the indicatrix of `∂^β T`** [BDS82, 22.6, pp. 172–173]: for `K` compact, `u`
smooth and right monogenic off `K`, `f` smooth and monogenic in `Ω` open, `φ ∈ Φ(K)` and every
multi-index `β ∈ ℕ^{n+1}`, `∫ (∂^β u)(t) D(φ f)(t) dt = (−1)^{|β|} ∫ u(t) D(φ ∂^β f)(t) dt`, that
is `⟨T_{∂^β u}, f⟩ = (−1)^{|β|} ⟨T_u, ∂^β f⟩ = ⟨∂^β T_u, f⟩`. -/
theorem fantappiePairing_smoothPartialMulti_left {K Ω : Set (EuclideanPoint (n + 1))}
    (hK : IsCompact K) (hΩ : IsOpen Ω)
    {u f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hu : CliffordSmoothOn u Kᶜ) (huD : ∀ t ∉ K, smoothRightDirac u t = 0)
    (hf : CliffordSmoothOn f Ω) (hDf : ∀ t ∈ Ω, smoothDirac f t = 0)
    {φ : EuclideanPoint (n + 1) → ℝ} (hφ : φ ∈ fantappieCutoffs K Ω) (β : Fin (n + 1) → ℕ) :
    fantappiePairing (smoothPartialMulti β u) φ f =
      (-1 : ℝ) ^ (∑ i, β i) • fantappiePairing u φ (smoothPartialMulti β f) := by
  rw [← length_multiIndexWord]
  exact fantappiePairing_smoothPartialWord_left hK hΩ hu huD hφ _ f hf hDf

/-! ### The indicatrix of `f ↦ ∂^β f(a)`, 22.7 -/

/-- `E(a − ·)` is smooth off a compact `K ∋ a`. -/
theorem cliffordSmoothOn_fundamentalSolution_sub {K : Set (EuclideanPoint (n + 1))}
    (hK : IsCompact K) {a : EuclideanPoint (n + 1)} (ha : a ∈ K) :
    CliffordSmoothOn (fun t => fundamentalSolution (n + 1) (a - t)) Kᶜ :=
  (cliffordSmoothOn_iff_forall_cliffordSmoothAt hK.isClosed.isOpen_compl).2 fun _ hx =>
    cliffordSmoothAt_fundamentalSolution_sub fun h => hx (h ▸ ha)

/-- **The indicatrix of `f ↦ ∂^L f(a)`** [BDS82, 22.7, p. 173], along any word: for `a ∈ K`
compact, `φ ∈ Φ(K)` and `f` smooth and monogenic in `Ω` open,
`∂^L f(a) = ∫ F₁(t) D(φ f)(t) dt` with `F₁(x) = (−1)^{|L|} ∂_x^L E(a − x)`. -/
theorem cliffordCoordinates_smoothPartialWord_eq_fantappiePairing
    {K Ω : Set (EuclideanPoint (n + 1))} (hK : IsCompact K) (hΩ : IsOpen Ω)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf : CliffordSmoothOn f Ω) (hDf : ∀ t ∈ Ω, smoothDirac f t = 0)
    {φ : EuclideanPoint (n + 1) → ℝ} (hφ : φ ∈ fantappieCutoffs K Ω) {a : EuclideanPoint (n + 1)}
    (ha : a ∈ K) (L : List (Fin (n + 1))) :
    cliffordCoordinates (smoothPartialWord L f) a =
      fantappiePairing (fun x => (-1 : ℝ) ^ L.length •
        smoothPartialWord L (fun t => fundamentalSolution (n + 1) (a - t)) x) φ f := by
  have hE := cliffordSmoothOn_fundamentalSolution_sub hK ha
  have hED : ∀ t ∉ K, smoothRightDirac (fun t => fundamentalSolution (n + 1) (a - t)) t = 0 :=
    fun t ht => smoothRightDirac_fundamentalSolution_sub fun h => ht (h ▸ ha)
  rw [fantappiePairing_smul_left,
    fantappiePairing_smoothPartialWord_left hK hΩ hE hED hφ L f hf hDf, smul_smul, ← mul_pow,
    neg_one_mul, neg_neg, one_pow, one_smul]
  exact cliffordCoordinates_eq_fantappiePairing_fundamentalSolution hΩ
    ((hf.smoothPartialWord hΩ L).cliffordContDiffOn 1) hφ ha

/-- **The indicatrix of `f ↦ ∂^β f(a)`** [BDS82, 22.7, p. 173]: for `a ∈ K` compact,
`φ ∈ Φ(K)`, `f` smooth and monogenic in `Ω` open and every multi-index `β ∈ ℕ^{n+1}`,
`∂^β f(a) = ∫ F₁(t) D(φ f)(t) dt` with `F₁(x) = (−1)^{|β|} ∂_x^β E(a − x)`. -/
theorem cliffordCoordinates_smoothPartialMulti_eq_fantappiePairing
    {K Ω : Set (EuclideanPoint (n + 1))} (hK : IsCompact K) (hΩ : IsOpen Ω)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf : CliffordSmoothOn f Ω) (hDf : ∀ t ∈ Ω, smoothDirac f t = 0)
    {φ : EuclideanPoint (n + 1) → ℝ} (hφ : φ ∈ fantappieCutoffs K Ω) {a : EuclideanPoint (n + 1)}
    (ha : a ∈ K) (β : Fin (n + 1) → ℕ) :
    cliffordCoordinates (smoothPartialMulti β f) a =
      fantappiePairing (fun x => (-1 : ℝ) ^ (∑ i, β i) •
        smoothPartialMulti β (fun t => fundamentalSolution (n + 1) (a - t)) x) φ f := by
  rw [← length_multiIndexWord]
  exact cliffordCoordinates_smoothPartialWord_eq_fantappiePairing hK hΩ hf hDf hφ ha _

/-- `E(a − x) = −E(x − a)`: `E` is odd. -/
theorem fundamentalSolution_sub_comm (a x : EuclideanPoint (n + 1)) :
    fundamentalSolution (n + 1) (a - x) = -fundamentalSolution (n + 1) (x - a) := by
  apply (euclideanCliffordCoordinateEquiv (n + 1)).injective
  have h := cliffordCoordinates_fundamentalSolution_neg (n := n + 1) (x - a)
  rw [neg_sub, cliffordCoordinates_apply, cliffordCoordinates_apply] at h
  rw [h, map_neg]

/-- **The printed last line of [BDS82, 22.7, p. 173] fails**: `(−1)^{|β|} ∂_x^β E(a − x) =
∂_x^β E(x − a)` fails at `β = 0`, `a = 0` and `x = u` the first unit vector, where it reads
`E(−u) = E(u)`: `E` is odd and `E(u) ≠ 0`. -/
theorem exists_smoothPartialMulti_fundamentalSolution_sub_ne :
    ∃ (β : Fin (n + 1) → ℕ) (a x : EuclideanPoint (n + 1)),
      (-1 : ℝ) ^ (∑ i, β i) •
          smoothPartialMulti β (fun t => fundamentalSolution (n + 1) (a - t)) x ≠
        smoothPartialMulti β (fun t => fundamentalSolution (n + 1) (t - a)) x := by
  refine ⟨0, 0, standardBasisVector 0, ?_⟩
  have hw : multiIndexWord (0 : Fin (n + 1) → ℕ) = [] := by simp [multiIndexWord]
  simp only [smoothPartialMulti, hw, smoothPartialWord, List.foldr_nil, Pi.zero_apply,
    Finset.sum_const_zero, pow_zero, one_smul, fundamentalSolution_sub_comm 0, sub_zero, ne_eq]
  rw [neg_eq_iff_add_eq_zero, ← two_smul ℝ, smul_eq_zero, not_or, fundamentalSolution]
  exact ⟨two_ne_zero, smul_ne_zero (neg_ne_zero.mpr (inv_ne_zero (sphereMeasure_real_univ_pos
    (Nat.succ_pos n)).ne')) (cauchyKernel_ne_zero (0 : Fin (n + 1)))⟩

/-- **22.7 with the kernel `E(x − a)`** [BDS82, 22.7, p. 173]: for `a ∈ K` compact, `φ ∈ Φ(K)`,
`f` smooth and monogenic in `Ω` open and every `β`,
`∂^β f(a) = (−1)^{|β|+1} ∫ ∂_t^β E(t − a) D(φ f)(t) dt`. So the printed last line of 22.7,
`F₁(x) = ∂_x^β E(x − a)`, is the indicatrix of `f ↦ ∂^β f(a)` for `|β|` odd, and of
`f ↦ −∂^β f(a)` for `|β|` even. -/
theorem cliffordCoordinates_smoothPartialMulti_eq_neg_one_pow_fantappiePairing_sub
    {K Ω : Set (EuclideanPoint (n + 1))} (hK : IsCompact K) (hΩ : IsOpen Ω)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf : CliffordSmoothOn f Ω) (hDf : ∀ t ∈ Ω, smoothDirac f t = 0)
    {φ : EuclideanPoint (n + 1) → ℝ} (hφ : φ ∈ fantappieCutoffs K Ω) {a : EuclideanPoint (n + 1)}
    (ha : a ∈ K) (β : Fin (n + 1) → ℕ) :
    cliffordCoordinates (smoothPartialMulti β f) a =
      (-1 : ℝ) ^ (∑ i, β i + 1) • fantappiePairing
        (smoothPartialMulti β fun t => fundamentalSolution (n + 1) (t - a)) φ f := by
  rw [cliffordCoordinates_smoothPartialMulti_eq_fantappiePairing hK hΩ hf hDf hφ ha β,
    fantappiePairing_smul_left]
  have hneg : (fun t => fundamentalSolution (n + 1) (a - t)) =
      fun t => -fundamentalSolution (n + 1) (t - a) :=
    funext fun t => fundamentalSolution_sub_comm a t
  rw [smoothPartialMulti, hneg, smoothPartialWord_neg,
    show (fun x => -smoothPartialWord (multiIndexWord β)
        (fun t => fundamentalSolution (n + 1) (t - a)) x) =
      fun x => (-1 : ℝ) • smoothPartialWord (multiIndexWord β)
        (fun t => fundamentalSolution (n + 1) (t - a)) x from funext fun x => by rw [neg_one_smul],
    fantappiePairing_smul_left, smul_smul, ← pow_succ, smoothPartialMulti]

/-- **The printed last line of 22.7, for `|β|` odd** [BDS82, 22.7, p. 173]: then
`∂^β f(a) = ∫ ∂_t^β E(t − a) D(φ f)(t) dt`, i.e. `F₁(x) = ∂_x^β E(x − a)`. -/
theorem cliffordCoordinates_smoothPartialMulti_eq_fantappiePairing_sub_of_odd
    {K Ω : Set (EuclideanPoint (n + 1))} (hK : IsCompact K) (hΩ : IsOpen Ω)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf : CliffordSmoothOn f Ω) (hDf : ∀ t ∈ Ω, smoothDirac f t = 0)
    {φ : EuclideanPoint (n + 1) → ℝ} (hφ : φ ∈ fantappieCutoffs K Ω) {a : EuclideanPoint (n + 1)}
    (ha : a ∈ K) {β : Fin (n + 1) → ℕ} (hβ : Odd (∑ i, β i)) :
    cliffordCoordinates (smoothPartialMulti β f) a =
      fantappiePairing (smoothPartialMulti β fun t => fundamentalSolution (n + 1) (t - a)) φ f := by
  rw [cliffordCoordinates_smoothPartialMulti_eq_neg_one_pow_fantappiePairing_sub hK hΩ hf hDf hφ
    ha β, (hβ.add_one).neg_one_pow, one_smul]

end CliffordAnalysis
