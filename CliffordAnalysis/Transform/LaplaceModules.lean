/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Transform.LaplaceSplitConverse
public import CliffordAnalysis.CKSmooth.GeneralizedCKExtension

/-!
# The cut-off kernels of 31.7–31.8 and the modules of 31.14: `ker BV = Ψ`

[BDS82, 31.6–31.8, pp. 256–257; 31.14–31.15, pp. 262–263; 30.20, p. 252], read for functions
as in `Transform/LaplaceBoundaryValues.lean`: a function `u` stands for the distribution
`⟨T_u, ψ⟩ = ∫ ψ u`, and the boundary value of a function monogenic off `x₀ = 0` is the jump of
its one-sided limits.

**31.7–31.8, the cut-off.** For `0 < ε < R` there is a smooth real `α_ε`, `0` on
`B̄(0, R − ε)` and `1` on `|t| ≥ R − ε/2`, with values in `[0, 1]` (`exists_laplaceCutoff`);
for every smooth `α` vanishing on a ball `B̄(0, r)`, `r > 0`, the cut-off kernels
`t ↦ α(t) E₂(t, x)` and `t ↦ α(t) E₁(t, x)` are smooth on all of `ℝⁿ` for every `x`
(`contDiff_cutoff_smul_cliffordExpUpper`, `contDiff_cutoff_smul_cliffordExpLower`), the
smoothness half of "`A_ε`, `B_ε` are `C_∞`-functions". For `u = 0` in `B̊(0, R)` and any such
cut-off, `⟨T_t, E_{2,ε}(t, x)⟩ = L₊u(x)` and `⟨T_t, E_{1,ε}(t, x)⟩ = L₋u(x)`
(`integral_cutoff_cliffordExpUpper_eq`, `integral_cutoff_cliffordExpLower_eq`): the definition
31.8 of `LT` is independent of `ε` and is the transform of `Transform/Laplace.lean`.

**31.14, the modules.** For `R : ℝ`, `k, s ∈ ℕ`, `M_(r),R,k,s` is the right `A`-module
(`A = Cl_{0,n}`, a `Submodule Aᵐᵒᵖ`) of the functions left monogenic in `ℝ^{n+1}_≠` with

`|h(x)|₀ ≤ C (1 + 1/|x₀|^s) (1 + |x|²)^k e^{R |x₀|}`   on `x₀ ≠ 0`   (31.2)
(`laplaceMonogenicModule`),

and `Ψ_(r),k,R` (30.20) the right `A`-module of the left entire functions with

`|g(x)|₀ ≤ C (1 + |x|²)^k e^{R |x₀|}`   on `ℝ^{n+1}`   (31.3)
(`laplaceEntireModule`); both are instances of `monogenicGrowthSubmodule`. Then
`Ψ_(r),k,R ⊆ M_(r),R,k,s` (`laplaceEntireModule_le`), the functions of `Ψ` have equal one-sided
boundary values (`hasLaplaceBoundaryValues_of_entire`), and conversely, `n ≥ 1`, `R > 0`:

for `h ∈ M_(r),R,k,0` with one-sided boundary values `bp`, `bm`,
`bp − bm = 0 ⟺ h` agrees off `x₀ = 0` with some `g ∈ Ψ_(r),k,R`
(`boundaryValues_sub_eq_zero_iff`),

the source's `ker BV = Ψ_(r),R(m; A)` at the level `s = 0`; and the algebraic content of
31.15 (ii), the injectivity of the induced map on `M/Ψ`: two functions of `M_(r),R,k,0` have the
same boundary value iff their difference agrees off `x₀ = 0` with a function of `Ψ_(r),k,R`
(`boundaryValues_sub_eq_iff`). The surjectivity of `BV` onto the Fourier transforms of test
functions, from 31.13: for a test function `u` and `0 < ε < R` some `h ∈ M_(r),R,0,s` has jump
`Fu` (`exists_mem_laplaceMonogenicModule_jump`).

## The argument

The modules: sums by the triangle inequality, right multiples by the bound of the coordinate
right multiplication (`cliffordCoordinateMulRight`) and `SmoothCKMonogenicAt.mul_const`.
`ker BV ⊆ Ψ` is the converse of 31.13 for `u₁ = u₂ = 0`
(`exists_entire_eq_sub_cliffordLaplaceSplit_of_norm_le`: the Painlevé theorem across `x₀ = 0`
and the bound passed to `x₀ = 0` by continuity), in place of the source's appeal to 31.13
("it is easily shown"); `Ψ ⊆ ker BV` is continuity of an entire function. The cut-off is
`α_ε(t) = s((|t|² − (R − ε)²)/((R − ε/2)² − (R − ε)²))`, `s` the smooth transition, as in
`exists_cliffordLaplace_splitting`; the kernels are smooth off `t = 0` and `α` vanishes near
`t = 0`.

Not formalized here: distributions, so `BV` is the jump of pointwise one-sided limits, which
are hypotheses, not the boundary value in `S*_(1)(ℝᵐ; A)` that the source attaches to every
`h ∈ M_(r),R`; the levels `s > 0` in the kernel statement (the extension across `x₀ = 0` then
needs the boundary values as hypotheses as well, and the bound (31.3) of the extension a
Phragmén–Lindelöf type argument the source does not give); the slow growth of `A_ε`, `B_ε` and
the membership `E_{2,ε}(·, x) ∈ S_(1)(ℝᵐ; A)` of 31.7; the norms `‖h‖_{R,k,s}`, the Banach
structure, the inductive limits `M_(r),R`, `Ψ_(r),R` and the topological statements of 31.15
(`BV` bounded and open, the topological isomorphism `S*_(1) ≅ M/Ψ`). 31.6 is an announcement
without a statement of its own.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ContDiff

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv n
local notation "𝕄" => cliffordMulCoord n

/-! ## The cut-off of 31.7 -/

/-- **The cut-off `α_ε`** [BDS82, 31.7, p. 256]: for `0 < ε < R` there is a smooth real
function, `0` on `B̄(0, R − ε)` and `1` on `ℝⁿ ∖ B̊(0, R − ε/2)`; here with values in
`[0, 1]`. -/
theorem exists_laplaceCutoff {R ε : ℝ} (hε : 0 < ε) (hεR : ε < R) :
    ∃ a : EuclideanPoint n → ℝ, ContDiff ℝ ∞ a ∧
      (∀ t, euclideanAbs t ≤ R - ε → a t = 0) ∧
      (∀ t, R - ε / 2 ≤ euclideanAbs t → a t = 1) ∧ ∀ t, 0 ≤ a t ∧ a t ≤ 1 := by
  obtain ⟨d, hd_def⟩ : ∃ d, d = (R - ε / 2) ^ 2 - (R - ε) ^ 2 := ⟨_, rfl⟩
  have hd : 0 < d := by
    rw [hd_def]
    nlinarith [mul_pos hε (show 0 < 4 * R - 3 * ε by linarith)]
  refine ⟨fun t => Real.smoothTransition (((∑ i, t i ^ 2) - (R - ε) ^ 2) / d),
    Real.smoothTransition.contDiff.comp (by fun_prop), fun t ht => ?_, fun t ht => ?_,
    fun t => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩⟩
  · have h2 : ∑ i, t i ^ 2 ≤ (R - ε) ^ 2 := by
      rw [← euclideanAbs_sq]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) ht 2
    exact Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le)
  · have h2 : (R - ε / 2) ^ 2 ≤ ∑ i, t i ^ 2 := by
      rw [← euclideanAbs_sq]
      exact pow_le_pow_left₀ (by linarith) ht 2
    exact Real.smoothTransition.one_of_one_le ((one_le_div hd).2 (by rw [hd_def]; linarith))

/-- A smooth function vanishing on `B̄(0, r)` times a kernel smooth off `t = 0` is smooth. -/
theorem contDiff_cutoff_smul_of_contDiffAt {a : EuclideanPoint n → ℝ} (ha : ContDiff ℝ ∞ a)
    {r : ℝ} (hr : 0 < r) (ha0 : ∀ t, euclideanAbs t ≤ r → a t = 0)
    {K : EuclideanPoint n → EuclideanCliffordCoordinates n}
    (hK : ∀ t, t ≠ 0 → ContDiffAt ℝ ∞ K t) : ContDiff ℝ ∞ (fun t => a t • K t) := by
  rw [contDiff_iff_contDiffAt]
  intro t
  by_cases ht : t = 0
  · subst ht
    have hz : (0 : EuclideanPoint n) ∉ tsupport a := zero_notMem_tsupport_of_le hr ha0
    refine (contDiffAt_const (c := (0 : EuclideanCliffordCoordinates n))).congr_of_eventuallyEq ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hz] with s hs
    simp [hs]
  · exact ha.contDiffAt.smul (hK t ht)

/-- **The cut-off kernel `E_{2,ε}(·, x)` is smooth** [BDS82, 31.7, pp. 256–257]: for `α` smooth
and `0` on `B̄(0, r)`, `r > 0` (the `α_ε` of `exists_laplaceCutoff`), `t ↦ α(t) E₂(t, x)` is
smooth on `ℝⁿ` for every `x ∈ ℝ^{n+1}`. -/
theorem contDiff_cutoff_smul_cliffordExpUpper {a : EuclideanPoint n → ℝ} (ha : ContDiff ℝ ∞ a)
    {r : ℝ} (hr : 0 < r) (ha0 : ∀ t, euclideanAbs t ≤ r → a t = 0) (p : ℝ × EuclideanPoint n) :
    ContDiff ℝ ∞ (fun t => a t • 𝔈 (cliffordExpUpper t p)) :=
  contDiff_cutoff_smul_of_contDiffAt ha hr ha0 fun t ht =>
    ((contDiffOn_cliffordExpUpper (n := n)).contDiffAt
      (isOpen_univ_prod_ne_zero.mem_nhds (show (p, t) ∈ _ from ⟨mem_univ _, ht⟩))).comp t
      ((contDiff_const (c := p)).prodMk contDiff_id).contDiffAt

/-- **The cut-off kernel `E_{1,ε}(·, x)` is smooth** [BDS82, 31.7, p. 256]: for `α` smooth and
`0` on `B̄(0, r)`, `r > 0`, `t ↦ α(t) E₁(t, x)` is smooth on `ℝⁿ` for every `x ∈ ℝ^{n+1}`. -/
theorem contDiff_cutoff_smul_cliffordExpLower {a : EuclideanPoint n → ℝ} (ha : ContDiff ℝ ∞ a)
    {r : ℝ} (hr : 0 < r) (ha0 : ∀ t, euclideanAbs t ≤ r → a t = 0) (p : ℝ × EuclideanPoint n) :
    ContDiff ℝ ∞ (fun t => a t • 𝔈 (cliffordExpLower t p)) :=
  contDiff_cutoff_smul_of_contDiffAt ha hr ha0 fun t ht =>
    ((contDiffOn_cliffordExpLower (n := n)).contDiffAt
      (isOpen_univ_prod_ne_zero.mem_nhds (show (p, t) ∈ _ from ⟨mem_univ _, ht⟩))).comp t
      ((contDiff_const (c := p)).prodMk contDiff_id).contDiffAt

/-- **Definition 31.8 is independent of `ε`, upper half** [BDS82, 31.8, p. 257]: for `u = 0` in
`B̊(0, R)` and `α = 1` on `|t| ≥ R − ε/2`, `ε > 0`,
`⟨T_t, E_{2,ε}(t, x)⟩ = ∫ α(t) E₂(t, x) u(t) dt = L₊u(x)`. -/
theorem integral_cutoff_cliffordExpUpper_eq
    {u : EuclideanPoint n → EuclideanCliffordCoordinates n} {a : EuclideanPoint n → ℝ}
    {R ε : ℝ} (hε : 0 < ε) (hu : ∀ t, euclideanAbs t < R → u t = 0)
    (ha : ∀ t, R - ε / 2 ≤ euclideanAbs t → a t = 1) (p : ℝ × EuclideanPoint n) :
    (𝔈).symm (∫ t, 𝕄 (a t • 𝔈 (cliffordExpUpper t p)) (u t)) = cliffordLaplaceUpper u p := by
  rw [cliffordLaplaceUpper]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  by_cases ht : euclideanAbs t < R
  · simp [hu t ht]
  · simp only [ha t (by linarith [not_lt.1 ht]), one_smul]

/-- **Definition 31.8 is independent of `ε`, lower half** [BDS82, 31.8, p. 257]: for `u = 0` in
`B̊(0, R)` and `α = 1` on `|t| ≥ R − ε/2`, `ε > 0`,
`⟨T_t, E_{1,ε}(t, x)⟩ = ∫ α(t) E₁(t, x) u(t) dt = L₋u(x)`. -/
theorem integral_cutoff_cliffordExpLower_eq
    {u : EuclideanPoint n → EuclideanCliffordCoordinates n} {a : EuclideanPoint n → ℝ}
    {R ε : ℝ} (hε : 0 < ε) (hu : ∀ t, euclideanAbs t < R → u t = 0)
    (ha : ∀ t, R - ε / 2 ≤ euclideanAbs t → a t = 1) (p : ℝ × EuclideanPoint n) :
    (𝔈).symm (∫ t, 𝕄 (a t • 𝔈 (cliffordExpLower t p)) (u t)) = cliffordLaplaceLower u p := by
  rw [cliffordLaplaceLower]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  by_cases ht : euclideanAbs t < R
  · simp [hu t ht]
  · simp only [ha t (by linarith [not_lt.1 ht]), one_smul]

/-! ## The modules of 31.14 -/

/-- **The right `A`-module of monogenic functions of growth `W`**: the functions left monogenic
on the open set `Ω` with `|h(x)|₀ ≤ C W(x)` on `Ω` for some `C`, as a `Submodule` over `Aᵐᵒᵖ`,
`A = Cl_{0,n}` acting by right multiplication. -/
def monogenicGrowthSubmodule (Ω : Set (ℝ × EuclideanPoint n)) (hΩ : IsOpen Ω)
    (W : ℝ × EuclideanPoint n → ℝ) :
    Submodule (EuclideanCliffordAlgebra n)ᵐᵒᵖ
      (ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n) where
  carrier := {h | SmoothCKMonogenicOnNhd h Ω ∧ ∃ C : ℝ, ∀ p ∈ Ω, ‖𝔈 (h p)‖ ≤ C * W p}
  zero_mem' := ⟨smoothCKMonogenicOnNhd_zero, 0, fun p _ => by simp⟩
  add_mem' := by
    rintro f g ⟨hf, Cf, hCf⟩ ⟨hg, Cg, hCg⟩
    refine ⟨hf.add hΩ hg, Cf + Cg, fun p hp => ?_⟩
    rw [Pi.add_apply, map_add, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (hCf p hp) (hCg p hp))
  smul_mem' := by
    rintro c f ⟨hf, C, hC⟩
    have he : ∀ q, (c • f) q = f q * MulOpposite.unop c := fun q => by
      rw [Pi.smul_apply, MulOpposite.smul_eq_mul_unop]
    refine ⟨fun p hp => ?_, ‖cliffordCoordinateMulRight (MulOpposite.unop c)‖ * C,
      fun p hp => ?_⟩
    · rw [show c • f = fun q => f q * MulOpposite.unop c from funext he]
      exact (hf p hp).mul_const _
    · have h1 : 𝔈 ((c • f) p) =
          cliffordCoordinateMulRight (MulOpposite.unop c) (𝔈 (f p)) := by
        rw [cliffordCoordinateMulRight_apply, LinearEquiv.symm_apply_apply, he]
      rw [h1, mul_assoc]
      exact ((cliffordCoordinateMulRight _).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (hC p hp) (norm_nonneg _))

theorem mem_monogenicGrowthSubmodule {Ω : Set (ℝ × EuclideanPoint n)} {hΩ : IsOpen Ω}
    {W : ℝ × EuclideanPoint n → ℝ} {h : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} :
    h ∈ monogenicGrowthSubmodule Ω hΩ W ↔
      SmoothCKMonogenicOnNhd h Ω ∧ ∃ C : ℝ, ∀ p ∈ Ω, ‖𝔈 (h p)‖ ≤ C * W p :=
  Iff.rfl

/-- **The weight of (31.2)** [BDS82, 31.14, p. 262]:
`(1 + 1/|x₀|^s) (1 + |x|²)^k e^{R |x₀|}`, `|x|² = x₀² + |x⃗|²`. -/
def laplaceWeight (R : ℝ) (k s : ℕ) (p : ℝ × EuclideanPoint n) : ℝ :=
  (1 + 1 / |p.1| ^ s) * (1 + p.1 ^ 2 + ∑ i, p.2 i ^ 2) ^ k * Real.exp (R * |p.1|)

/-- **The weight of (31.3)** [BDS82, 30.20, p. 252; 31.13, p. 262]:
`(1 + |x|²)^k e^{R |x₀|}`. -/
def entireWeight (R : ℝ) (k : ℕ) (p : ℝ × EuclideanPoint n) : ℝ :=
  (1 + p.1 ^ 2 + ∑ i, p.2 i ^ 2) ^ k * Real.exp (R * |p.1|)

theorem entireWeight_nonneg (R : ℝ) (k : ℕ) (p : ℝ × EuclideanPoint n) :
    0 ≤ entireWeight R k p := by
  unfold entireWeight
  have : 0 ≤ ∑ i, p.2 i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  positivity

theorem laplaceWeight_eq (R : ℝ) (k s : ℕ) (p : ℝ × EuclideanPoint n) :
    laplaceWeight R k s p = (1 + 1 / |p.1| ^ s) * entireWeight R k p := by
  rw [laplaceWeight, entireWeight, mul_assoc]

theorem entireWeight_le_laplaceWeight (R : ℝ) (k s : ℕ) (p : ℝ × EuclideanPoint n) :
    entireWeight R k p ≤ laplaceWeight R k s p := by
  rw [laplaceWeight_eq]
  exact le_mul_of_one_le_left (entireWeight_nonneg R k p)
    (le_add_of_nonneg_right (by positivity))

theorem isOpen_fst_ne_zero : IsOpen {p : ℝ × EuclideanPoint n | p.1 ≠ 0} :=
  isOpen_ne_fun continuous_fst continuous_const

/-- **The module `M_(r),R,k,s(ℝ^{m+1}_≠; A)`** [BDS82, 31.14, p. 262]: the right `A`-module of
the functions left monogenic in `ℝ^{n+1}_≠ = {x₀ ≠ 0}` with the estimate (31.2),
`|h(x)|₀ ≤ C (1 + 1/|x₀|^s) (1 + |x|²)^k e^{R |x₀|}` on `x₀ ≠ 0`; the values on `x₀ = 0` are
free. -/
def laplaceMonogenicModule (n : ℕ) (R : ℝ) (k s : ℕ) :
    Submodule (EuclideanCliffordAlgebra n)ᵐᵒᵖ
      (ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n) :=
  monogenicGrowthSubmodule {p | p.1 ≠ 0} isOpen_fst_ne_zero (laplaceWeight R k s)

/-- **The module `Ψ_(r),k,R`** [BDS82, 30.20, p. 252; 31.14, p. 262]: the right `A`-module of
the left entire functions with the estimate (31.3), `|g(x)|₀ ≤ C (1 + |x|²)^k e^{R |x₀|}`. -/
def laplaceEntireModule (n : ℕ) (R : ℝ) (k : ℕ) :
    Submodule (EuclideanCliffordAlgebra n)ᵐᵒᵖ
      (ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n) :=
  monogenicGrowthSubmodule univ isOpen_univ (entireWeight R k)

/-- **`Ψ_(r),k,R ⊆ M_(r),R,k,s`** [BDS82, 31.14, p. 262]: an entire function with (31.3)
restricts to `ℝ^{n+1}_≠` with (31.2). -/
theorem laplaceEntireModule_le (R : ℝ) (k s : ℕ) :
    laplaceEntireModule n R k ≤ laplaceMonogenicModule n R k s := by
  rintro g ⟨hg, C, hC⟩
  refine ⟨hg.mono (subset_univ _), max C 0, fun p _ => ?_⟩
  exact (hC p (mem_univ p)).trans ((mul_le_mul_of_nonneg_right (le_max_left C 0)
    (entireWeight_nonneg R k p)).trans (mul_le_mul_of_nonneg_left
      (entireWeight_le_laplaceWeight R k s p) (le_max_right C 0)))

/-! ## The boundary value mapping and its kernel -/

/-- **One-sided boundary values** [BDS82, 31.14, p. 262, for functions]: `h(q) → bp(x)` as
`q → (0, x)` within `x₀ > 0` and `h(q) → bm(x)` within `x₀ < 0`; the boundary value of the
source is the jump `BV h = bp − bm`. -/
def HasLaplaceBoundaryValues (h : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n)
    (bp bm : EuclideanPoint n → EuclideanCliffordCoordinates n) : Prop :=
  (∀ x, Tendsto (ckCoordinates h) (𝓝[{p | 0 < p.1}] (0, x)) (𝓝 (bp x))) ∧
    ∀ x, Tendsto (ckCoordinates h) (𝓝[{p | p.1 < 0}] (0, x)) (𝓝 (bm x))

/-- **The functions of `Ψ` have no jump** [BDS82, 31.14, p. 262]: an entire function has both
one-sided boundary values equal to its values on `x₀ = 0`. -/
theorem hasLaplaceBoundaryValues_of_entire
    {g : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hg : SmoothCKMonogenicOnNhd g univ) :
    HasLaplaceBoundaryValues g (fun x => ckCoordinates g (0, x))
      (fun x => ckCoordinates g (0, x)) :=
  ⟨fun _ => ((continuous_ckCoordinates_of_entire hg).tendsto _).mono_left nhdsWithin_le_nhds,
    fun _ => ((continuous_ckCoordinates_of_entire hg).tendsto _).mono_left nhdsWithin_le_nhds⟩

/-- A function agreeing off `x₀ = 0` with an entire `g` has both one-sided boundary values equal
to `g` on `x₀ = 0`. -/
theorem HasLaplaceBoundaryValues.eq_of_eq_entire
    {h g : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    {bp bm : EuclideanPoint n → EuclideanCliffordCoordinates n}
    (hbv : HasLaplaceBoundaryValues h bp bm) (hg : SmoothCKMonogenicOnNhd g univ)
    (hhg : ∀ p : ℝ × EuclideanPoint n, p.1 ≠ 0 → h p = g p) :
    bp = (fun x => ckCoordinates g (0, x)) ∧ bm = (fun x => ckCoordinates g (0, x)) := by
  have hc := continuous_ckCoordinates_of_entire hg
  refine ⟨funext fun x => ?_, funext fun x => ?_⟩
  · have := nhdsWithin_fst_pos_neBot x
    refine tendsto_nhds_unique (hbv.1 x) (((hc.tendsto (0, x)).mono_left
      nhdsWithin_le_nhds).congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with q (hq : 0 < q.1)
    simp only [ckCoordinates, hhg q hq.ne']
  · have := nhdsWithin_fst_neg_neBot x
    refine tendsto_nhds_unique (hbv.2 x) (((hc.tendsto (0, x)).mono_left
      nhdsWithin_le_nhds).congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with q (hq : q.1 < 0)
    simp only [ckCoordinates, hhg q hq.ne]

theorem cliffordLaplaceSplit_zero_zero (p : ℝ × EuclideanPoint n) :
    cliffordLaplaceSplit (0 : EuclideanPoint n → EuclideanCliffordCoordinates n) 0 p = 0 := by
  rw [cliffordLaplaceSplit_zero]
  split_ifs <;> simp [cliffordLaplaceUpper, cliffordLaplaceLower]

/-- **`ker BV = Ψ_(r),R`** [BDS82, 31.14, p. 262], at the level `s = 0`, `n ≥ 1`, `R > 0`: for
`h ∈ M_(r),R,k,0` with one-sided boundary values `bp`, `bm`, the boundary value `bp − bm`
vanishes iff `h` agrees on `ℝ^{n+1}_≠` with a function of `Ψ_(r),k,R`, a left entire function
with the estimate (31.3). -/
theorem boundaryValues_sub_eq_zero_iff (hn : 1 ≤ n) {R : ℝ} (hR : 0 < R) {k : ℕ}
    {h : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hh : h ∈ laplaceMonogenicModule n R k 0)
    {bp bm : EuclideanPoint n → EuclideanCliffordCoordinates n}
    (hbv : HasLaplaceBoundaryValues h bp bm) :
    bp - bm = 0 ↔ ∃ g ∈ laplaceEntireModule n R k,
      ∀ p : ℝ × EuclideanPoint n, p.1 ≠ 0 → h p = g p := by
  constructor
  · intro h0
    obtain ⟨hm, C, hC⟩ := hh
    obtain ⟨g, hg, hgeq, C', hC'⟩ := exists_entire_eq_sub_cliffordLaplaceSplit_of_norm_le hn
      (u₁ := 0) (u₂ := 0) (half_pos hR) (half_lt_self hR) continuous_const
      HasCompactSupport.zero (fun _ _ => rfl) continuous_const HasCompactSupport.zero
      (fun _ _ => rfl) hm hbv.1 hbv.2 (fun x => by
        rw [show bp x - bm x = (bp - bm) x from rfl, h0]
        simp [boundaryFourier]) (C := 2 * C) (k := k) (fun p hp => by
        have := hC p hp
        simp only [laplaceWeight, pow_zero, div_one] at this
        exact this.trans_eq (by ring))
    refine ⟨g, ⟨hg, C', fun p _ => by rw [entireWeight, ← mul_assoc]; exact hC' p⟩, fun p hp => ?_⟩
    rw [← hgeq p hp, cliffordLaplaceSplit_zero_zero, sub_zero]
  · rintro ⟨g, ⟨hg, -⟩, hhg⟩
    obtain ⟨h1, h2⟩ := hbv.eq_of_eq_entire hg hhg
    rw [h1, h2, sub_self]

/-- **The boundary value mapping is injective on `M/Ψ`** [BDS82, 31.15 (ii), p. 263, the
algebraic part], at the level `s = 0`, `n ≥ 1`, `R > 0`: two functions of `M_(r),R,k,0` with
one-sided boundary values have the same boundary value iff their difference agrees on
`ℝ^{n+1}_≠` with a function of `Ψ_(r),k,R`. -/
theorem boundaryValues_sub_eq_iff (hn : 1 ≤ n) {R : ℝ} (hR : 0 < R) {k : ℕ}
    {h₁ h₂ : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hh₁ : h₁ ∈ laplaceMonogenicModule n R k 0) (hh₂ : h₂ ∈ laplaceMonogenicModule n R k 0)
    {bp₁ bm₁ bp₂ bm₂ : EuclideanPoint n → EuclideanCliffordCoordinates n}
    (hbv₁ : HasLaplaceBoundaryValues h₁ bp₁ bm₁) (hbv₂ : HasLaplaceBoundaryValues h₂ bp₂ bm₂) :
    bp₁ - bm₁ = bp₂ - bm₂ ↔ ∃ g ∈ laplaceEntireModule n R k,
      ∀ p : ℝ × EuclideanPoint n, p.1 ≠ 0 → h₁ p - h₂ p = g p := by
  have hc : ckCoordinates (h₁ - h₂) = ckCoordinates h₁ - ckCoordinates h₂ := by
    funext p
    simp [ckCoordinates]
  have hbv : HasLaplaceBoundaryValues (h₁ - h₂) (bp₁ - bp₂) (bm₁ - bm₂) := by
    refine ⟨fun x => ?_, fun x => ?_⟩ <;> rw [hc]
    · exact (hbv₁.1 x).sub (hbv₂.1 x)
    · exact (hbv₁.2 x).sub (hbv₂.2 x)
  rw [← sub_eq_zero, ← sub_sub_sub_comm]
  exact boundaryValues_sub_eq_zero_iff hn hR (sub_mem hh₁ hh₂) hbv

/-- **`BV` reaches the Fourier transform of every test function** [BDS82, 31.14, p. 262, from
31.13, pp. 260–261]: for `u` smooth with compact support, `0 < ε < R` and every `s`, there is
`h ∈ M_(r),R,0,s` whose vertical jump `h(y, x) − h(−y, x)` tends to `Fu(x)` as `y → 0+`. -/
theorem exists_mem_laplaceMonogenicModule_jump
    {u : EuclideanPoint n → EuclideanCliffordCoordinates n} (hu : ContDiff ℝ ∞ u)
    (huc : HasCompactSupport u) {R ε : ℝ} (hε : 0 < ε) (hεR : ε < R) (s : ℕ) :
    ∃ h ∈ laplaceMonogenicModule n R 0 s, ∀ x, Tendsto (fun y => 𝔈 (h (y, x)) - 𝔈 (h (-y, x)))
      (𝓝[>] 0) (𝓝 (boundaryFourier u x)) := by
  obtain ⟨u₁, u₂, -, hm, hj, C, hC⟩ := exists_cliffordLaplaceSplit_of_contDiff hu huc hε hεR
  refine ⟨cliffordLaplaceSplit u₁ u₂, ⟨hm, max C 0, fun p _ => ?_⟩, hj⟩
  have he : Real.exp (R * |p.1|) = entireWeight R 0 p := by simp [entireWeight]
  have hCp := hC p
  rw [he] at hCp
  exact hCp.trans ((mul_le_mul_of_nonneg_right (le_max_left C 0)
    (entireWeight_nonneg R 0 p)).trans (mul_le_mul_of_nonneg_left
      (entireWeight_le_laplaceWeight R 0 s p) (le_max_right C 0)))

end CliffordAnalysis
