/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Transform.FourierSchwartzContinuity
public import CliffordAnalysis.Polynomial.CliffordMeasures

/-!
# The space `E(Ω;A)` and its seminorms; the inclusions `D ⊂ S ⊂ E`

[BDS82, 6.1–6.3, p. 34], §6 "The space `E(Ω;A)`; `A`-distributions with compact support".

## `E(Ω;A)` [BDS82, 6.1, p. 34]

`E(Ω;A)` is the unitary bi-`A`-module of the `A`-valued `C^∞`-functions in an open `Ω ⊂ ℝⁿ`, and
`E(Ω;A) = ∏_A E(Ω;ℝ)`: a function is smooth in `Ω` exactly when each component `φ_A` is
(`contDiffOn_iff_forall_coord`). It is a bi-module: left and right multiplication by a constant
Clifford number keep it (`ContDiffOn.cliffordCoordMul_left`, `ContDiffOn.cliffordCoordMul_right`).

## The seminorms `p_{s,k}` [BDS82, 6.2, p. 34]

`p_{s,k}(φ) = sup_{|α| ≤ k} sup_{x ∈ K_s} |∂^α φ(x)|₀` (`smoothSeminorm`), `(K_s)` the compact
exhaustion of `Ω` of [BDS82, 3.4, p. 25] (`exhaustionSet`); it is the seminorm `p_{K,k}` of the
compact set `K = K_s` (`compactSmoothSeminorm`). The sup is taken in `ℝ≥0∞`; it is finite on
`E(Ω;A)` (`smoothSeminorm_lt_top`). The system is "proper" in the sense the source needs: each
`p_{K,k}` with `K ⊂ Ω` compact is dominated by some `p_{s,k}`
(`exists_compactSmoothSeminorm_le_smoothSeminorm`), the `p_{s,k}` increase in `s` and in `k`
(`smoothSeminorm_mono`), they are subadditive on `E(Ω;A)` (`smoothSeminorm_add_le`), and the left
and right multiplications are continuous, `p_{s,k}(T ∘ φ) ≤ ‖T‖ p_{s,k}(φ)` for every real-linear
`T` of `A` (`smoothSeminorm_clm_comp_le`, `smoothSeminorm_cliffordCoordMul_left_le`,
`smoothSeminorm_cliffordCoordMul_right_le`). The derivatives in `Ω` are computed by
`coordPartialWord`, the iterated coordinate derivative on all of `ℝⁿ`, which in `Ω` depends only on
`φ` near the point (`coordPartialWord_eventuallyEq`); on `E(Ω;A)` it is smooth in `Ω`
(`contDiffOn_coordPartialWord_of_isOpen`) and additive and `T`-linear in `Ω`
(`coordPartialWord_add_of_isOpen`, `coordPartialWord_clm_comp_of_isOpen`).

The dual `E*_(1)(Ω;A)` consists of the "left `A`-distributions with compact support in `Ω`". The
name is justified by the seminorms: `p_{s,k}(φ) = 0` whenever `φ` vanishes on a neighbourhood of
`K_s` (`compactSmoothSeminorm_eq_zero_of_eqOn_zero`), so a functional bounded by `C p_{s,k}` kills
every such `φ` (`eq_zero_of_smoothSeminorm_bound`): its support lies in the compact `K_s`.

## The inclusions [BDS82, 6.3, p. 34]

`D_(1)(ℝⁿ;A) ⊂ S_(1)(ℝⁿ;A) ⊂ E_(1)(ℝⁿ;A)` and `E*_(1)(ℝⁿ;A) ⊂ S*_(1)(ℝⁿ;A) ⊂ D*_(1)(ℝⁿ;A)`.
A smooth function with compact support is rapidly decreasing
(`isRapidlyDecreasing_of_hasCompactSupport`) and a rapidly decreasing function is smooth; both
inclusions are continuous: `p_k(φ) ≤ (1 + nR²)ᵏ sup_{|α| ≤ k} sup_{|x| ≤ R} |∂^α φ(x)|` when the
support of `φ` lies in the ball `|x| ≤ R` (`rapidlyDecreasingSeminorm_le_of_tsupport_subset`), and
`p_{K,k}(φ) ≤ p_k(φ)` for every `K` (`IsRapidlyDecreasing.compactSmoothSeminorm_le`), `p_k` the
seminorms of [BDS82, 5.2, p. 32] (`rapidlyDecreasingSeminorm`). Restriction therefore maps a
functional bounded by `C p_{s,k}` on `E` to one bounded by `C p_k` on `S`
(`rapidlyDecreasingSeminorm_bound_of_smoothSeminorm_bound`), and one bounded by `C p_k` on `S` to
one bounded on each `D_K` by `C (1 + nR²)ᵏ` times the sup of the derivatives of order `≤ k`
(`testFunction_bound_of_rapidlyDecreasingSeminorm_bound`). That the restriction maps are
injective, which makes the dual maps inclusions, rests on the density of `D` in `S` and of `S` in
`E`; the density of `D` in `S`, through the cut-offs `χ(·/m) v → v`, is
`rapidlyDecreasingSeminorm_smul_le` (`Transform/LaplaceDistributionUniqueness.lean`); that of `S` in
`E` is not formalized.

Conventions, as in `Transform/FourierSchwartzContinuity.lean`: functions take values in the
coordinates `EuclideanCliffordCoordinates n` of `A = Cl_{0,n}` with the supremum norm, equivalent
to `|·|₀`, so the seminorm systems define the same topology; multi-indices are lists of
directions, `|α| ≤ k` is `α ∈ listsUpTo n k`; `ℝⁿ` is `EuclideanPoint n` with the supremum norm,
so `K_s` is cut by `max |xᵢ| ≤ s`; as with the source's `K_s`, every compact subset of `Ω` lies
in some `K_s`, so the two systems are equivalent. No `TopologicalSpace` structures are
built: continuity is stated through the seminorms. The functionals are arbitrary maps into `A`;
the bounds are what the source's continuity means.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric
open scoped ENNReal ContDiff

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝕄" => cliffordMulCoord n
local notation "𝔽" => EuclideanPoint n → EuclideanCliffordCoordinates n

/-! ## `E(Ω;A)` [BDS82, 6.1] -/

/-- **`E(Ω;A) = ∏_A E(Ω;ℝ)`** [BDS82, 6.1, p. 34]: `φ = ∑_A φ_A e_A` is smooth in `Ω` exactly
when every component `φ_A` is. -/
theorem contDiffOn_iff_forall_coord {Ω : Set (EuclideanPoint n)} {w : 𝔽} :
    ContDiffOn ℝ ∞ w Ω ↔ ∀ s : Finset (Fin n), ContDiffOn ℝ ∞ (fun x => w x s) Ω :=
  contDiffOn_pi

/-- **`E(Ω;A)` is a left `A`-module** [BDS82, 6.1, p. 34]: `x ↦ c φ(x)` is smooth with `φ`. -/
theorem ContDiffOn.cliffordCoordMul_left {Ω : Set (EuclideanPoint n)} {w : 𝔽}
    (hw : ContDiffOn ℝ ∞ w Ω) (c : EuclideanCliffordCoordinates n) :
    ContDiffOn ℝ ∞ (fun x => 𝕄 c (w x)) Ω :=
  (𝕄 c).contDiff.comp_contDiffOn hw

/-- **`E(Ω;A)` is a right `A`-module** [BDS82, 6.1, p. 34]: `x ↦ φ(x) c` is smooth with `φ`. -/
theorem ContDiffOn.cliffordCoordMul_right {Ω : Set (EuclideanPoint n)} {w : 𝔽}
    (hw : ContDiffOn ℝ ∞ w Ω) (c : EuclideanCliffordCoordinates n) :
    ContDiffOn ℝ ∞ (fun x => 𝕄 (w x) c) Ω :=
  ((𝕄).flip c).contDiff.comp_contDiffOn hw

/-! ## Derivatives in an open set -/

/-- `∂^α φ` near `x` depends only on `φ` near `x`. -/
theorem coordPartialWord_eventuallyEq {f g : 𝔽} {x : EuclideanPoint n} (h : f =ᶠ[𝓝 x] g) :
    ∀ A : List (Fin n), coordPartialWord A f =ᶠ[𝓝 x] coordPartialWord A g
  | [] => h
  | i :: A => by
    filter_upwards [(coordPartialWord_eventuallyEq h A).eventuallyEq_nhds] with y hy
    exact hy.lineDeriv_eq

@[deprecated (since := "2026-11-18")]
alias iterLineDeriv_eventuallyEq := coordPartialWord_eventuallyEq

/-- The derivatives of `φ ∈ E(Ω;A)` are smooth in `Ω`. -/
theorem contDiffOn_coordPartialWord_of_isOpen {Ω : Set (EuclideanPoint n)} (hΩ : IsOpen Ω)
    {w : 𝔽} (hw : ContDiffOn ℝ ∞ w Ω) :
    ∀ A : List (Fin n), ContDiffOn ℝ ∞ (coordPartialWord A w) Ω
  | [] => hw
  | i :: A => by
    have ih := contDiffOn_coordPartialWord_of_isOpen hΩ hw A
    have h : ContDiffOn ℝ ∞
        (fun x => fderiv ℝ (coordPartialWord A w) x (standardBasisVector i)) Ω :=
      (ih.fderiv_of_isOpen hΩ le_rfl).clm_apply contDiffOn_const
    refine h.congr fun x hx => ?_
    show lineDeriv ℝ (coordPartialWord A w) x (standardBasisVector i) = _
    exact ((ih.differentiableOn (by simp)).differentiableAt
      (hΩ.mem_nhds hx)).lineDeriv_eq_fderiv

@[deprecated (since := "2026-11-18")]
alias contDiffOn_iterLineDeriv_of_isOpen := contDiffOn_coordPartialWord_of_isOpen

/-- `∂^α (φ + ψ) = ∂^α φ + ∂^α ψ` in `Ω` for `φ, ψ ∈ E(Ω;A)`. -/
theorem coordPartialWord_add_of_isOpen {Ω : Set (EuclideanPoint n)} (hΩ : IsOpen Ω) {u v : 𝔽}
    (hu : ContDiffOn ℝ ∞ u Ω) (hv : ContDiffOn ℝ ∞ v Ω) :
    ∀ A : List (Fin n), ∀ x ∈ Ω,
      coordPartialWord A (u + v) x = coordPartialWord A u x + coordPartialWord A v x
  | [] => fun _ _ => rfl
  | i :: A => fun x hx => by
    have hev : coordPartialWord A (u + v) =ᶠ[𝓝 x] coordPartialWord A u + coordPartialWord A v :=
      Filter.eventuallyEq_of_mem (hΩ.mem_nhds hx) fun y hy =>
        coordPartialWord_add_of_isOpen hΩ hu hv A y hy
    have hF := ((contDiffOn_coordPartialWord_of_isOpen hΩ hu A).differentiableOn
      (by simp)).differentiableAt (hΩ.mem_nhds hx)
    have hG := ((contDiffOn_coordPartialWord_of_isOpen hΩ hv A).differentiableOn
      (by simp)).differentiableAt (hΩ.mem_nhds hx)
    show lineDeriv ℝ (coordPartialWord A (u + v)) x (standardBasisVector i) =
      lineDeriv ℝ (coordPartialWord A u) x (standardBasisVector i) +
        lineDeriv ℝ (coordPartialWord A v) x (standardBasisVector i)
    rw [hev.lineDeriv_eq, (hF.add hG).lineDeriv_eq_fderiv, hF.lineDeriv_eq_fderiv,
      hG.lineDeriv_eq_fderiv, fderiv_add hF hG]
    rfl

@[deprecated (since := "2026-11-18")]
alias iterLineDeriv_add_of_isOpen := coordPartialWord_add_of_isOpen

/-- `∂^α (T ∘ φ) = T ∘ ∂^α φ` in `Ω` for `φ ∈ E(Ω;A)` and `T` real-linear. -/
theorem coordPartialWord_clm_comp_of_isOpen {Ω : Set (EuclideanPoint n)} (hΩ : IsOpen Ω) {w : 𝔽}
    (hw : ContDiffOn ℝ ∞ w Ω)
    (T : EuclideanCliffordCoordinates n →L[ℝ] EuclideanCliffordCoordinates n) :
    ∀ A : List (Fin n), ∀ x ∈ Ω,
      coordPartialWord A (fun y => T (w y)) x = T (coordPartialWord A w x)
  | [] => fun _ _ => rfl
  | i :: A => fun x hx => by
    have hev : coordPartialWord A (fun y => T (w y)) =ᶠ[𝓝 x]
        fun y => T (coordPartialWord A w y) :=
      Filter.eventuallyEq_of_mem (hΩ.mem_nhds hx) fun y hy =>
        coordPartialWord_clm_comp_of_isOpen hΩ hw T A y hy
    have hF := ((contDiffOn_coordPartialWord_of_isOpen hΩ hw A).differentiableOn
      (by simp)).differentiableAt (hΩ.mem_nhds hx)
    have h3 : HasLineDerivAt ℝ (fun y => T (coordPartialWord A w y))
        (T (fderiv ℝ (coordPartialWord A w) x (standardBasisVector i))) x
        (standardBasisVector i) :=
      (T.hasFDerivAt.comp x hF.hasFDerivAt).hasLineDerivAt _
    show lineDeriv ℝ (coordPartialWord A (fun y => T (w y))) x (standardBasisVector i) =
      T (lineDeriv ℝ (coordPartialWord A w) x (standardBasisVector i))
    rw [hev.lineDeriv_eq, h3.lineDeriv, hF.lineDeriv_eq_fderiv]

@[deprecated (since := "2026-11-18")]
alias iterLineDeriv_clm_comp_of_isOpen := coordPartialWord_clm_comp_of_isOpen

/-- The derivatives of a function vanishing in an open `U` vanish in `U`. -/
theorem coordPartialWord_eq_zero_of_eqOn_zero {U : Set (EuclideanPoint n)} (hU : IsOpen U)
    {w : 𝔽} (hw : EqOn w 0 U) (A : List (Fin n)) {x : EuclideanPoint n} (hx : x ∈ U) :
    coordPartialWord A w x = 0 := by
  rw [(coordPartialWord_eventuallyEq (Filter.eventuallyEq_of_mem (hU.mem_nhds hx) hw) A).eq_of_nhds,
    coordPartialWord_zero]
  rfl

@[deprecated (since := "2026-11-18")]
alias iterLineDeriv_eq_zero_of_eqOn_zero := coordPartialWord_eq_zero_of_eqOn_zero

/-! ## The seminorms `p_{s,k}` [BDS82, 6.2] -/

/-- **The seminorm `p_{K,k}`**: `sup_{|α| ≤ k} sup_{x ∈ K} ‖∂^α φ(x)‖`, in `ℝ≥0∞`. -/
def compactSmoothSeminorm (K : Set (EuclideanPoint n)) (k : ℕ) (w : 𝔽) : ℝ≥0∞ :=
  ⨆ A ∈ listsUpTo n k, ⨆ x ∈ K, ENNReal.ofReal ‖coordPartialWord A w x‖

/-- **The seminorms `p_{s,k}` of `E_(1)(Ω;A)`** [BDS82, 6.2, p. 34]:
`p_{s,k}(φ) = sup_{|α| ≤ k} sup_{x ∈ K_s} |∂^α φ(x)|₀`, `(K_s)` the compact exhaustion of `Ω` of
[BDS82, 3.4, p. 25]. -/
def smoothSeminorm (Ω : Set (EuclideanPoint n)) (s k : ℕ) (w : 𝔽) : ℝ≥0∞ :=
  compactSmoothSeminorm (exhaustionSet Ω s) k w

theorem le_compactSmoothSeminorm {K : Set (EuclideanPoint n)} {k : ℕ} {w : 𝔽}
    {A : List (Fin n)} (hA : A ∈ listsUpTo n k) {x : EuclideanPoint n} (hx : x ∈ K) :
    ENNReal.ofReal ‖coordPartialWord A w x‖ ≤ compactSmoothSeminorm K k w :=
  le_iSup₂_of_le A hA (le_iSup₂_of_le (f := fun x (_ : x ∈ K) =>
    ENNReal.ofReal ‖coordPartialWord A w x‖) x hx le_rfl)

theorem compactSmoothSeminorm_mono {K L : Set (EuclideanPoint n)} (hKL : K ⊆ L) {k l : ℕ}
    (hkl : k ≤ l) (w : 𝔽) : compactSmoothSeminorm K k w ≤ compactSmoothSeminorm L l w :=
  iSup₂_le fun _ hA => iSup₂_le fun _ hx =>
    le_compactSmoothSeminorm (mem_listsUpTo.2 ((mem_listsUpTo.1 hA).trans hkl)) (hKL hx)

/-- **`p_{s,k}` increases in `s` and in `k`** [BDS82, 6.2, p. 34]. -/
theorem smoothSeminorm_mono (Ω : Set (EuclideanPoint n)) {s t k l : ℕ} (hst : s ≤ t)
    (hkl : k ≤ l) (w : 𝔽) : smoothSeminorm Ω s k w ≤ smoothSeminorm Ω t l w :=
  compactSmoothSeminorm_mono (exhaustionSet_mono Ω hst) hkl w

/-- **`p_{K,k}` is finite on `E(Ω;A)`** for `K ⊂ Ω` compact. -/
theorem compactSmoothSeminorm_lt_top {Ω K : Set (EuclideanPoint n)} (hΩ : IsOpen Ω)
    (hK : IsCompact K) (hKΩ : K ⊆ Ω) {w : 𝔽} (hw : ContDiffOn ℝ ∞ w Ω) (k : ℕ) :
    compactSmoothSeminorm K k w < ⊤ := by
  choose C hC using fun A => hK.exists_bound_of_continuousOn
    ((contDiffOn_coordPartialWord_of_isOpen hΩ hw A).continuousOn.mono hKΩ)
  refine lt_of_le_of_lt (b := ∑ A ∈ listsUpTo n k, ENNReal.ofReal (C A))
    (iSup₂_le fun A hA => iSup₂_le fun x hx => ?_)
    (lt_top_iff_ne_top.2 (ENNReal.sum_ne_top.2 fun A _ => ENNReal.ofReal_ne_top))
  exact (ENNReal.ofReal_le_ofReal (hC A x hx)).trans
    (Finset.single_le_sum (f := fun A => ENNReal.ofReal (C A)) (fun _ _ => bot_le) hA)

/-- **`p_{s,k}` is finite on `E(Ω;A)`** [BDS82, 6.2, p. 34]. -/
theorem smoothSeminorm_lt_top {Ω : Set (EuclideanPoint n)} (hΩ : IsOpen Ω) {w : 𝔽}
    (hw : ContDiffOn ℝ ∞ w Ω) (s k : ℕ) : smoothSeminorm Ω s k w < ⊤ :=
  compactSmoothSeminorm_lt_top hΩ (isCompact_exhaustionSet Ω s) (exhaustionSet_subset Ω s) hw k

/-- **The system `(p_{s,k})` is equivalent to `(p_{K,k})`, `K ⊂ Ω` compact** [BDS82, 6.2, p. 34;
3.4, p. 25]: every `p_{K,k}` is dominated by some `p_{s,k}`, and each `p_{s,k}` is the `p_{K,k}` of
the compact `K_s ⊂ Ω`. -/
theorem exists_compactSmoothSeminorm_le_smoothSeminorm {Ω K : Set (EuclideanPoint n)}
    (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ s : ℕ, 1 ≤ s ∧ ∀ (k : ℕ) (w : 𝔽),
      compactSmoothSeminorm K k w ≤ smoothSeminorm Ω s k w := by
  obtain ⟨s, hs, hKs⟩ := exists_subset_exhaustionSet hΩ hK hKΩ
  exact ⟨s, hs, fun k w => compactSmoothSeminorm_mono hKs le_rfl w⟩

/-- `p_{K,k}` is subadditive on `E(Ω;A)`, `K ⊂ Ω`. -/
theorem compactSmoothSeminorm_add_le {Ω K : Set (EuclideanPoint n)} (hΩ : IsOpen Ω)
    (hKΩ : K ⊆ Ω) {u v : 𝔽} (hu : ContDiffOn ℝ ∞ u Ω) (hv : ContDiffOn ℝ ∞ v Ω) (k : ℕ) :
    compactSmoothSeminorm K k (u + v) ≤
      compactSmoothSeminorm K k u + compactSmoothSeminorm K k v := by
  refine iSup₂_le fun A hA => iSup₂_le fun x hx => ?_
  rw [coordPartialWord_add_of_isOpen hΩ hu hv A x (hKΩ hx)]
  refine (ENNReal.ofReal_le_ofReal (norm_add_le _ _)).trans ?_
  rw [ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
  exact add_le_add (le_compactSmoothSeminorm hA hx) (le_compactSmoothSeminorm hA hx)

/-- **`p_{s,k}` is subadditive on `E(Ω;A)`** [BDS82, 6.2, p. 34]. -/
theorem smoothSeminorm_add_le {Ω : Set (EuclideanPoint n)} (hΩ : IsOpen Ω) {u v : 𝔽}
    (hu : ContDiffOn ℝ ∞ u Ω) (hv : ContDiffOn ℝ ∞ v Ω) (s k : ℕ) :
    smoothSeminorm Ω s k (u + v) ≤ smoothSeminorm Ω s k u + smoothSeminorm Ω s k v :=
  compactSmoothSeminorm_add_le hΩ (exhaustionSet_subset Ω s) hu hv k

/-- `p_{K,k}(T ∘ φ) ≤ ‖T‖ p_{K,k}(φ)` on `E(Ω;A)`, `K ⊂ Ω`, `T` real-linear. -/
theorem compactSmoothSeminorm_clm_comp_le {Ω K : Set (EuclideanPoint n)} (hΩ : IsOpen Ω)
    (hKΩ : K ⊆ Ω) {w : 𝔽} (hw : ContDiffOn ℝ ∞ w Ω)
    (T : EuclideanCliffordCoordinates n →L[ℝ] EuclideanCliffordCoordinates n) (k : ℕ) :
    compactSmoothSeminorm K k (fun x => T (w x)) ≤
      ENNReal.ofReal ‖T‖ * compactSmoothSeminorm K k w := by
  refine iSup₂_le fun A hA => iSup₂_le fun x hx => ?_
  rw [coordPartialWord_clm_comp_of_isOpen hΩ hw T A x (hKΩ hx)]
  calc ENNReal.ofReal ‖T (coordPartialWord A w x)‖
      ≤ ENNReal.ofReal (‖T‖ * ‖coordPartialWord A w x‖) := ENNReal.ofReal_le_ofReal (T.le_opNorm _)
    _ = ENNReal.ofReal ‖T‖ * ENNReal.ofReal ‖coordPartialWord A w x‖ :=
        ENNReal.ofReal_mul (norm_nonneg _)
    _ ≤ _ := by gcongr; exact le_compactSmoothSeminorm hA hx

/-- **Real-linear maps of `A` act continuously on `E_(1)(Ω;A)`** [BDS82, 6.2, p. 34]:
`p_{s,k}(T ∘ φ) ≤ ‖T‖ p_{s,k}(φ)`. -/
theorem smoothSeminorm_clm_comp_le {Ω : Set (EuclideanPoint n)} (hΩ : IsOpen Ω) {w : 𝔽}
    (hw : ContDiffOn ℝ ∞ w Ω)
    (T : EuclideanCliffordCoordinates n →L[ℝ] EuclideanCliffordCoordinates n) (s k : ℕ) :
    smoothSeminorm Ω s k (fun x => T (w x)) ≤ ENNReal.ofReal ‖T‖ * smoothSeminorm Ω s k w :=
  compactSmoothSeminorm_clm_comp_le hΩ (exhaustionSet_subset Ω s) hw T k

/-- **Left multiplication is continuous on `E_(1)(Ω;A)`** [BDS82, 6.1–6.2, p. 34]:
`p_{s,k}(cφ) ≤ ‖c·‖ p_{s,k}(φ)`. -/
theorem smoothSeminorm_cliffordCoordMul_left_le {Ω : Set (EuclideanPoint n)} (hΩ : IsOpen Ω)
    {w : 𝔽} (hw : ContDiffOn ℝ ∞ w Ω) (c : EuclideanCliffordCoordinates n) (s k : ℕ) :
    smoothSeminorm Ω s k (fun x => 𝕄 c (w x)) ≤
      ENNReal.ofReal ‖𝕄 c‖ * smoothSeminorm Ω s k w :=
  smoothSeminorm_clm_comp_le hΩ hw (𝕄 c) s k

/-- **Right multiplication is continuous on `E_(1)(Ω;A)`** [BDS82, 6.1–6.2, p. 34]:
`p_{s,k}(φc) ≤ ‖·c‖ p_{s,k}(φ)`. -/
theorem smoothSeminorm_cliffordCoordMul_right_le {Ω : Set (EuclideanPoint n)} (hΩ : IsOpen Ω)
    {w : 𝔽} (hw : ContDiffOn ℝ ∞ w Ω) (c : EuclideanCliffordCoordinates n) (s k : ℕ) :
    smoothSeminorm Ω s k (fun x => 𝕄 (w x) c) ≤
      ENNReal.ofReal ‖(𝕄).flip c‖ * smoothSeminorm Ω s k w :=
  smoothSeminorm_clm_comp_le hΩ hw ((𝕄).flip c) s k

/-- `p_{K,k}(φ) = 0` when `φ` vanishes in an open `U ⊃ K`. -/
theorem compactSmoothSeminorm_eq_zero_of_eqOn_zero {K U : Set (EuclideanPoint n)}
    (hU : IsOpen U) (hKU : K ⊆ U) {w : 𝔽} (hw : EqOn w 0 U) (k : ℕ) :
    compactSmoothSeminorm K k w = 0 := by
  refine le_antisymm (iSup₂_le fun A _ => iSup₂_le fun x hx => ?_) bot_le
  rw [coordPartialWord_eq_zero_of_eqOn_zero hU hw A (hKU hx), norm_zero, ENNReal.ofReal_zero]

/-- **A functional bounded by `C p_{s,k}` has its support in `K_s`** [BDS82, 6.2, p. 34], which
is why the elements of `E*_(1)(Ω;A)` are called `A`-distributions with compact support: if
`|⟨T, φ⟩| ≤ C p_{s,k}(φ)` on `E(Ω;A)`, then `⟨T, φ⟩ = 0` for every `φ ∈ E(Ω;A)` vanishing in an
open `U ⊃ K_s`. -/
theorem eq_zero_of_smoothSeminorm_bound {Ω : Set (EuclideanPoint n)} {s k : ℕ} {C : ℝ≥0∞}
    (T : 𝔽 → EuclideanCliffordCoordinates n)
    (hT : ∀ w : 𝔽, ContDiffOn ℝ ∞ w Ω →
      ENNReal.ofReal ‖T w‖ ≤ C * smoothSeminorm Ω s k w)
    {U : Set (EuclideanPoint n)} (hU : IsOpen U) (hKU : exhaustionSet Ω s ⊆ U) {w : 𝔽}
    (hw : ContDiffOn ℝ ∞ w Ω) (hwU : EqOn w 0 U) : T w = 0 := by
  have h := hT w hw
  rw [smoothSeminorm, compactSmoothSeminorm_eq_zero_of_eqOn_zero hU hKU hwU, mul_zero,
    nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at h
  exact norm_le_zero_iff.1 h

/-! ## The inclusions `D ⊂ S ⊂ E` [BDS82, 6.3] -/

theorem hasCompactSupport_coordPartialWord {w : 𝔽} (hw : ContDiff ℝ ∞ w)
    (hs : HasCompactSupport w) : ∀ A : List (Fin n), HasCompactSupport (coordPartialWord A w)
  | [] => hs
  | i :: A => by
    have h : coordPartialWord (i :: A) w =
        fun x => fderiv ℝ (coordPartialWord A w) x (standardBasisVector i) := by
      funext x
      exact (((contDiff_coordPartialWord hw A).differentiable (by simp)) x).lineDeriv_eq_fderiv
    rw [h]
    exact (hasCompactSupport_coordPartialWord hw hs A).fderiv_apply (𝕜 := ℝ) _

@[deprecated (since := "2026-11-18")]
alias hasCompactSupport_iterLineDeriv := hasCompactSupport_coordPartialWord

theorem tsupport_coordPartialWord_subset {w : 𝔽} (hw : ContDiff ℝ ∞ w) :
    ∀ A : List (Fin n), tsupport (coordPartialWord A w) ⊆ tsupport w
  | [] => subset_rfl
  | i :: A => by
    have h : coordPartialWord (i :: A) w =
        fun x => fderiv ℝ (coordPartialWord A w) x (standardBasisVector i) := by
      funext x
      exact (((contDiff_coordPartialWord hw A).differentiable (by simp)) x).lineDeriv_eq_fderiv
    rw [h]
    exact (tsupport_fderiv_apply_subset ℝ _).trans (tsupport_coordPartialWord_subset hw A)

@[deprecated (since := "2026-11-18")]
alias tsupport_iterLineDeriv_subset := tsupport_coordPartialWord_subset

/-- **`D(ℝⁿ;A) ⊂ S(ℝⁿ;A)`** [BDS82, 6.3, p. 34]: a smooth function with compact support is
rapidly decreasing. -/
theorem isRapidlyDecreasing_of_hasCompactSupport {w : 𝔽} (hw : ContDiff ℝ ∞ w)
    (hs : HasCompactSupport w) : IsRapidlyDecreasing w := by
  refine ⟨hw, fun A L => ?_⟩
  have hc : Continuous fun x : EuclideanPoint n =>
      (L.map fun j => |x j|).prod * ‖coordPartialWord A w x‖ :=
    (continuous_list_prod L fun j _ => (continuous_apply j).abs).mul
      (contDiff_coordPartialWord hw A).continuous.norm
  have hcs : HasCompactSupport fun x : EuclideanPoint n =>
      (L.map fun j => |x j|).prod * ‖coordPartialWord A w x‖ :=
    (hasCompactSupport_coordPartialWord hw hs A).norm.mul_left
  obtain ⟨C, hC⟩ := hc.bounded_above_of_compact_support hcs
  exact ⟨C, fun x => (le_abs_self _).trans (hC x)⟩

/-- **`D_K(ℝⁿ;A) → S(ℝⁿ;A)` is continuous** [BDS82, 6.3, p. 34; 5.2, p. 32]: if the support of
`φ` lies in `|x| ≤ R` and `|∂^α φ| ≤ M` there for `|α| ≤ k`, then `p_k(φ) ≤ (1 + nR²)ᵏ M`. -/
theorem rapidlyDecreasingSeminorm_le_of_tsupport_subset {w : 𝔽} (hw : ContDiff ℝ ∞ w)
    {R M : ℝ} (hR : tsupport w ⊆ closedBall 0 R) (hM : 0 ≤ M) {k : ℕ}
    (hbound : ∀ A ∈ listsUpTo n k, ∀ x ∈ closedBall (0 : EuclideanPoint n) R,
      ‖coordPartialWord A w x‖ ≤ M) :
    rapidlyDecreasingSeminorm k w ≤ (1 + n * R ^ 2) ^ k * M := by
  refine Real.iSup_le (fun x => Finset.sup'_le _ _ fun A hA => ?_) (by positivity)
  by_cases hx : x ∈ closedBall (0 : EuclideanPoint n) R
  · have hxR : ‖x‖ ≤ R := by rwa [mem_closedBall, dist_zero_right] at hx
    have hsum : 1 + ∑ i, x i ^ 2 ≤ 1 + n * R ^ 2 := by
      have h : ∀ i, x i ^ 2 ≤ R ^ 2 := fun i => by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) ((norm_le_pi_norm x i).trans hxR) 2
      have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h i
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
      linarith
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) hsum k) (hbound A hA x hx)
      (norm_nonneg _) (by positivity)
  · rw [image_eq_zero_of_notMem_tsupport fun h => hx (hR (tsupport_coordPartialWord_subset hw A h)),
      norm_zero, mul_zero]
    positivity

/-- **`S(ℝⁿ;A) ⊂ E(Ω;A)`, continuously** [BDS82, 6.3, p. 34]: a rapidly decreasing function is
smooth, and `p_{K,k}(φ) ≤ p_k(φ)` for every `K`, `p_k` the seminorm of [BDS82, 5.2, p. 32]. -/
theorem IsRapidlyDecreasing.compactSmoothSeminorm_le {w : 𝔽} (hw : IsRapidlyDecreasing w)
    (K : Set (EuclideanPoint n)) (k : ℕ) :
    compactSmoothSeminorm K k w ≤ ENNReal.ofReal (rapidlyDecreasingSeminorm k w) := by
  refine iSup₂_le fun A hA => iSup₂_le fun x _ => ENNReal.ofReal_le_ofReal ?_
  have hbdd : BddAbove (Set.range fun x : EuclideanPoint n =>
      (listsUpTo n k).sup' ⟨[], nil_mem_listsUpTo k⟩
        fun A => (1 + ∑ i, x i ^ 2) ^ k * ‖CliffordAnalysis.coordPartialWord A w x‖) :=
    ⟨_, by
      rintro _ ⟨y, rfl⟩
      exact Finset.sup'_le _ _ fun _ hA => hw.weight_mul_norm_le hA y⟩
  have h1 : (1 : ℝ) ≤ 1 + ∑ i, x i ^ 2 :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => sq_nonneg _)
  refine le_trans ?_ (le_ciSup hbdd x)
  refine le_trans ?_ (Finset.le_sup'
    (fun A => (1 + ∑ i, x i ^ 2) ^ k * ‖CliffordAnalysis.coordPartialWord A w x‖) hA)
  exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ h1)

/-- **`S(ℝⁿ;A) ⊂ E(Ω;A)`**: a rapidly decreasing function is smooth in every `Ω`. -/
theorem IsRapidlyDecreasing.contDiffOn {w : 𝔽} (hw : IsRapidlyDecreasing w)
    (Ω : Set (EuclideanPoint n)) : ContDiffOn ℝ ∞ w Ω :=
  hw.1.contDiffOn

/-- **`E* → S*`** [BDS82, 6.3, p. 34]: a functional with `|⟨T, φ⟩| ≤ C p_{s,k}(φ)` on `E(Ω;A)`
satisfies `|⟨T, φ⟩| ≤ C p_k(φ)` on `S(ℝⁿ;A)`, `p_k` the seminorm of [BDS82, 5.2, p. 32]. -/
theorem rapidlyDecreasingSeminorm_bound_of_smoothSeminorm_bound {Ω : Set (EuclideanPoint n)}
    {s k : ℕ} {C : ℝ≥0∞} (T : 𝔽 → EuclideanCliffordCoordinates n)
    (hT : ∀ w : 𝔽, ContDiffOn ℝ ∞ w Ω →
      ENNReal.ofReal ‖T w‖ ≤ C * smoothSeminorm Ω s k w)
    {w : 𝔽} (hw : IsRapidlyDecreasing w) :
    ENNReal.ofReal ‖T w‖ ≤ C * ENNReal.ofReal (rapidlyDecreasingSeminorm k w) :=
  (hT w (hw.contDiffOn Ω)).trans (by gcongr; exact hw.compactSmoothSeminorm_le _ k)

/-- **`S* → D*`** [BDS82, 6.3, p. 34]: a functional with `|⟨T, φ⟩| ≤ C p_k(φ)` on `S(ℝⁿ;A)`
satisfies `|⟨T, φ⟩| ≤ C (1 + nR²)ᵏ M` for every test function `φ` with support in `|x| ≤ R` and
`|∂^α φ| ≤ M` there for `|α| ≤ k`. -/
theorem testFunction_bound_of_rapidlyDecreasingSeminorm_bound {k : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (T : 𝔽 → EuclideanCliffordCoordinates n)
    (hT : ∀ w : 𝔽, IsRapidlyDecreasing w → ‖T w‖ ≤ C * rapidlyDecreasingSeminorm k w)
    {w : 𝔽} (hw : ContDiff ℝ ∞ w) {R M : ℝ} (hR : tsupport w ⊆ closedBall 0 R) (hM : 0 ≤ M)
    (hbound : ∀ A ∈ listsUpTo n k, ∀ x ∈ closedBall (0 : EuclideanPoint n) R,
      ‖coordPartialWord A w x‖ ≤ M) :
    ‖T w‖ ≤ C * ((1 + n * R ^ 2) ^ k * M) := by
  have hs : HasCompactSupport w :=
    (isCompact_closedBall (0 : EuclideanPoint n) R).of_isClosed_subset (isClosed_tsupport w) hR
  exact (hT w (isRapidlyDecreasing_of_hasCompactSupport hw hs)).trans
    (mul_le_mul_of_nonneg_left
      (rapidlyDecreasingSeminorm_le_of_tsupport_subset hw hR hM hbound) hC)

end CliffordAnalysis
