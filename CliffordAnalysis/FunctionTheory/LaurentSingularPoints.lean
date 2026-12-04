/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.LaurentAnnulus

/-!
# Poles and essential singular points

[BDS82, 12.3.1–12.3.2, p. 94], `n + 1 ≥ 3`: the left monogenic and left singular points of a
function, the isolated left singular points, and, through the Laurent series about an isolated
singular point `a`, `f(x) = ∑ₖ Pₖf^{(a)}(x) + ∑ₖ Qₖf^{(a)}(x)`, the **left poles of order `p`**
(the second series breaks off from `k ≥ p`) and the **left essential singular points** (it does
not break off).

* `IsLeftMonogenicPoint`, `IsLeftSingularPoint`, `IsIsolatedLeftSingularPoint` — 12.3.1 (i)–(iii);
  a point is singular iff it is not monogenic (`isLeftSingularPoint_iff_not_isLeftMonogenicPoint`).
* `IsLaurentExpansionAt` — the Laurent series of 12.3.2 about `a` on `0 < |x − a| < R`, in the
  variable `x − a`, normally convergent on every sphere inside; it exists for an isolated
  singular point (`exists_isLaurentExpansionAt`) and its coefficients do not depend on the radius
  (`IsLaurentExpansionAt.coeff_eq`).
* `IsLeftPoleOfOrder`, `IsLeftEssentialSingularPoint` — 12.3.2, Definitions (i)–(ii); read off
  any one Laurent series (`isLeftPoleOfOrder_iff`, `isLeftEssentialSingularPoint_iff`,
  `isLeftEssentialSingularPoint_iff_infinite`: infinitely many nonzero outer coefficients), and an
  isolated singular point is either a pole or an essential singular point
  (`isLeftEssentialSingularPoint_iff_forall_not_isLeftPoleOfOrder`).
* Poles by growth: a pole of order `p + 1` iff `|f(x)| ≤ C |x − a|^{−(n+p)}` near `a`, a pole of
  order `0` iff `f` is bounded near `a` (`isLeftPoleOfOrder_succ_iff`,
  `isLeftPoleOfOrder_zero_iff`).
* `ballFluxMul_eq_of_exterior` — [BDS82, 12.1.4 (i), pp. 86–87]: the constants
  `∫_{∂B(0,R')} V(y) dσ_y f(y)` of the expansion outside a ball do not depend on `R' > R`, `V`
  right monogenic in `ℝ^{n+1}`, `f` left monogenic in `|x| > R`.

## Indexing of the order

The source's `Qₖf^{(a)}` is homogeneous of degree `−(m + k)` in `x − a`, here the term
`(x − a) Bₖ(x − a)/|x − a|^{n+1+2k}`; "breaks off from `k ≥ p`" is `Bₖ = 0` for `k ≥ p`. A pole
of order `p` in the source's sense therefore has the singular part `∑_{k < p} Qₖf`, and the growth
`|x − a|^{−(n+p−1)}` for `p ≥ 1`. This is the source's indexing; it is one more than the indexing
"a pole of order at most `s`" for `Bₖ = 0`, `k > s`, used in the docstring of
`laurent_outer_eq_zero_of_norm_le`. The source's definition reads "breaks off from `k ≥ p`" and
does not require `Q_{p−1}f ≠ 0`; it is formalized literally, so a pole of order `p` is one of
every order `q ≥ p` (`IsLeftPoleOfOrder.mono`).

## Deviations

"Left monogenic" is `C¹` with `D f = 0`, as in `FunctionTheory/LaurentAnnulus.lean`, for the
source's `M_(r)`. The point `a` is in the centre of the Euclidean balls `|x − a| < R`. The Laurent
series carries its normal convergence on the spheres inside, as produced by
`exists_hasSum_laurent_punctured_ball`; the uniqueness of the coefficients rests on it. The Cauchy
estimate (12.6) for the coefficients is `laurent_coeff_norm_le` (in `L²` norms on the sphere).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Set

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv (n + 1)
local notation "𝔢" => euclideanSpaceEquiv (n + 1)
local notation "ι" => CliffordAlgebra.ι (euclideanQuadraticForm (n + 1))

/-! ## Monogenic and singular points -/

/-- **A left monogenic point** [BDS82, 12.3.1 (i), p. 94]: `f` is left monogenic (`C¹` with
`D f = 0`) in an open neighbourhood of `a`. -/
def IsLeftMonogenicPoint (f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1))
    (a : EuclideanPoint (n + 1)) : Prop :=
  ∃ U : Set (EuclideanPoint (n + 1)), IsOpen U ∧ a ∈ U ∧ CliffordContDiffOn 1 f U ∧
    EqOn (smoothDirac f) 0 U

/-- **A left singular point** [BDS82, 12.3.1 (ii), p. 94]: for no `R > 0` is `f` left monogenic in
the ball `|x − a| < R`. -/
def IsLeftSingularPoint (f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1))
    (a : EuclideanPoint (n + 1)) : Prop :=
  ∀ R : ℝ, 0 < R → ¬(CliffordContDiffOn 1 f (euclideanBall a R) ∧
    EqOn (smoothDirac f) 0 (euclideanBall a R))

/-- **An isolated left singular point** [BDS82, 12.3.1 (iii), p. 94]: a left singular point `a`
of `f` with `f` left monogenic in some punctured ball `0 < |x − a| < R`. -/
def IsIsolatedLeftSingularPoint (f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1))
    (a : EuclideanPoint (n + 1)) : Prop :=
  IsLeftSingularPoint f a ∧ ∃ R : ℝ, 0 < R ∧ CliffordContDiffOn 1 f (euclideanAnnulus a 0 R) ∧
    EqOn (smoothDirac f) 0 (euclideanAnnulus a 0 R)

/-- An open neighbourhood of `a` contains a Euclidean ball about `a`. -/
theorem exists_euclideanBall_subset {U : Set (EuclideanPoint (n + 1))} {a : EuclideanPoint (n + 1)}
    (hU : IsOpen U) (ha : a ∈ U) : ∃ R : ℝ, 0 < R ∧ euclideanBall a R ⊆ U := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU a ha
  refine ⟨ε / 2, by positivity, (euclideanBall_subset_closedBall a (ε / 2)).trans ?_⟩
  rw [abs_of_pos (by positivity)]
  exact (Metric.closedBall_subset_ball (by linarith)).trans hball

/-- **Singular means not monogenic** [BDS82, 12.3.1 (i)–(ii), p. 94]: `a` is a left singular point
of `f` iff it is not a left monogenic point. -/
theorem isLeftSingularPoint_iff_not_isLeftMonogenicPoint
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} {a : EuclideanPoint (n + 1)} :
    IsLeftSingularPoint f a ↔ ¬IsLeftMonogenicPoint f a := by
  constructor
  · rintro hs ⟨U, hU, haU, hf, hD⟩
    obtain ⟨R, hR, hsub⟩ := exists_euclideanBall_subset hU haU
    exact hs R hR ⟨ContDiffOn.mono hf hsub, hD.mono hsub⟩
  · intro hm R hR ⟨hf, hD⟩
    refine hm ⟨euclideanBall a R, isOpen_euclideanBall a R, ?_, hf, hD⟩
    show euclideanNorm (a - a) < R
    rw [sub_self, show euclideanNorm (0 : EuclideanPoint (n + 1)) = 0 by
      simp [euclideanNorm, euclideanNormSq]]
    exact hR

/-! ## The Laurent series about a point -/

/-- **The Laurent series of `f` about `a`** [BDS82, 12.3.2, p. 94] on `0 < |x − a| < R`:
`A_k`, `B_k` homogeneous monogenic of degree `k`, and in the variable `x − a`,
`f(x) = ∑ₖ A_k(x − a) + ∑ₖ (x − a) B_k(x − a)/|x − a|^{n+1+2k}`, the source's
`∑ₖ Pₖf^{(a)}(x) + ∑ₖ Qₖf^{(a)}(x)`, both series converging normally on every sphere
`|x − a| = ρ < R`. -/
def IsLaurentExpansionAt (f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1))
    (a : EuclideanPoint (n + 1)) (R : ℝ) (A B : ℕ → CliffordPolynomial (n + 1)) : Prop :=
  (∀ k, A k ∈ homogeneousMonogenicSubmodule (n + 1) k ∧
      B k ∈ homogeneousMonogenicSubmodule (n + 1) k) ∧
    (∀ ρ ∈ Ioo 0 R, ∃ C : ℕ → ℝ, Summable C ∧ ∀ k (ω : unitSphere (n + 1)),
      ‖𝔈 (cliffordPolynomialRealize (n + 1) (A k) (ρ • 𝔢 ω))‖ ≤ C k ∧
      ‖𝔈 ((euclideanNorm (ρ • 𝔢 ω) ^ (n + 1 + 2 * k))⁻¹ •
        (ι (ρ • 𝔢 ω) * cliffordPolynomialRealize (n + 1) (B k) (ρ • 𝔢 ω)))‖ ≤ C k) ∧
    ∀ x ∈ euclideanAnnulus 0 0 R, ∃ α β,
      HasSum (fun k => 𝔈 (cliffordPolynomialRealize (n + 1) (A k) x)) α ∧
      HasSum (fun k => 𝔈 ((euclideanNorm x ^ (n + 1 + 2 * k))⁻¹ •
        (ι x * cliffordPolynomialRealize (n + 1) (B k) x))) β ∧
      α + β = cliffordCoordinates (fun y => f (y + a)) x

/-- Translating a function monogenic on `0 < |x − a| < R` to the punctured ball about `0`. -/
theorem translate_monogenic_annulus
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} {a : EuclideanPoint (n + 1)}
    {R : ℝ} (hf : CliffordContDiffOn 1 f (euclideanAnnulus a 0 R))
    (hD : EqOn (smoothDirac f) 0 (euclideanAnnulus a 0 R)) :
    CliffordContDiffOn 1 (fun y => f (y + a)) (euclideanAnnulus 0 0 R) ∧
      EqOn (smoothDirac fun y => f (y + a)) 0 (euclideanAnnulus 0 0 R) := by
  have hmaps : MapsTo (fun y : EuclideanPoint (n + 1) => y + a) (euclideanAnnulus 0 0 R)
      (euclideanAnnulus a 0 R) := fun y hy => by
    show 0 < euclideanNorm (y + a - a) ∧ euclideanNorm (y + a - a) < R
    rw [add_sub_cancel_right]
    simpa [euclideanAnnulus] using hy
  refine ⟨?_, fun y hy => ?_⟩
  · unfold CliffordContDiffOn
    have : cliffordCoordinates (fun y => f (y + a)) = cliffordCoordinates f ∘ fun y => y + a := rfl
    rw [this]
    exact (show ContDiffOn ℝ 1 (cliffordCoordinates f) (euclideanAnnulus a 0 R) from hf).comp
      (contDiff_id.add contDiff_const).contDiffOn hmaps
  · rw [smoothDirac_comp_add]; exact hD (hmaps hy)

/-- **The Laurent series about an isolated singular point exists** [BDS82, 12.3.2, p. 94],
`n + 1 ≥ 3`: for `f` monogenic of class `C¹` on `0 < |x − a| < R`. -/
theorem exists_isLaurentExpansionAt (hn : 2 ≤ n)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} {a : EuclideanPoint (n + 1)}
    {R : ℝ} (hR : 0 < R) (hf : CliffordContDiffOn 1 f (euclideanAnnulus a 0 R))
    (hD : EqOn (smoothDirac f) 0 (euclideanAnnulus a 0 R)) :
    ∃ A B : ℕ → CliffordPolynomial (n + 1), IsLaurentExpansionAt f a R A B := by
  obtain ⟨hg, hDg⟩ := translate_monogenic_annulus hf hD
  exact exists_hasSum_laurent_punctured_ball hn hR hg hDg

/-- **The Laurent coefficients do not depend on the radius** [BDS82, 12.3.2, p. 94]: two
Laurent series of `f` about `a`, on `0 < |x − a| < R` and on `0 < |x − a| < R'`, have the same
coefficients. -/
theorem IsLaurentExpansionAt.coeff_eq
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} {a : EuclideanPoint (n + 1)}
    {R R' : ℝ} {A B A' B' : ℕ → CliffordPolynomial (n + 1)} (h : IsLaurentExpansionAt f a R A B)
    (h' : IsLaurentExpansionAt f a R' A' B') (hR : 0 < R) (hR' : 0 < R') :
    ∀ k, A k = A' k ∧ B k = B' k := by
  set ρ := min R R' / 2
  have hm : 0 < min R R' := lt_min hR hR'
  have hρ0 : 0 < ρ := half_pos hm
  have hρR : ρ < R := by have := min_le_left R R'; simp only [ρ]; linarith
  have hρR' : ρ < R' := by have := min_le_right R R'; simp only [ρ]; linarith
  obtain ⟨C, hCs, hC⟩ := h.2.1 ρ ⟨hρ0, hρR⟩
  obtain ⟨C', hCs', hC'⟩ := h'.2.1 ρ ⟨hρ0, hρR'⟩
  have hmem : ∀ {S : ℝ}, ρ < S → ∀ ω : unitSphere (n + 1),
      ρ • 𝔢 ω ∈ euclideanAnnulus (0 : EuclideanPoint (n + 1)) 0 S := fun hS ω => by
    show 0 < euclideanNorm (ρ • 𝔢 ω - 0) ∧ euclideanNorm (ρ • 𝔢 ω - 0) < _
    rw [sub_zero, euclideanNorm_smul_euclideanSpaceEquiv hρ0.le]
    exact ⟨hρ0, hS⟩
  refine laurent_coeff_unique (fun k => (h.1 k).1) (fun k => (h.1 k).2) (fun k => (h'.1 k).1)
    (fun k => (h'.1 k).2) hρ0 hCs hCs' hC hC'
    (F := fun ω => cliffordCoordinates (fun y => f (y + a)) (ρ • 𝔢 ω)) (fun ω => ?_) (fun ω => ?_)
  · obtain ⟨α, β, hα, hβ, hαβ⟩ := h.2.2 _ (hmem hρR ω)
    show HasSum _ (cliffordCoordinates (fun y => f (y + a)) (ρ • 𝔢 ω))
    rw [← hαβ]; exact hα.add hβ
  · obtain ⟨α, β, hα, hβ, hαβ⟩ := h'.2.2 _ (hmem hρR' ω)
    show HasSum _ (cliffordCoordinates (fun y => f (y + a)) (ρ • 𝔢 ω))
    rw [← hαβ]; exact hα.add hβ

/-! ## Poles and essential singular points -/

/-- **A left pole of order `p`** [BDS82, 12.3.2, Definitions (i), p. 94]: an isolated left
singular point `a` of `f` at which the second series of the Laurent expansion breaks off from
`k ≥ p`, `B_k = 0` (the source's `Qₖf^{(a)} = 0`) for `k ≥ p`. The breaking off series
`∑_{k < p} Qₖf^{(a)}` is the singular part of `f` at `a`. -/
def IsLeftPoleOfOrder (f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1))
    (a : EuclideanPoint (n + 1)) (p : ℕ) : Prop :=
  IsIsolatedLeftSingularPoint f a ∧ ∃ R : ℝ, 0 < R ∧ ∃ A B : ℕ → CliffordPolynomial (n + 1),
    IsLaurentExpansionAt f a R A B ∧ ∀ k, p ≤ k → B k = 0

/-- **A left essential singular point** [BDS82, 12.3.2, Definitions (ii), p. 94]: an isolated left
singular point `a` of `f` at which the second series of the Laurent expansion does not break off:
for every `p` some `B_k`, `k ≥ p`, is nonzero. -/
def IsLeftEssentialSingularPoint (f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1))
    (a : EuclideanPoint (n + 1)) : Prop :=
  IsIsolatedLeftSingularPoint f a ∧ ∃ R : ℝ, 0 < R ∧ ∃ A B : ℕ → CliffordPolynomial (n + 1),
    IsLaurentExpansionAt f a R A B ∧ ∀ p, ∃ k, p ≤ k ∧ B k ≠ 0

/-- **Poles are read off any Laurent series** [BDS82, 12.3.2, p. 94]: given one Laurent series of
`f` about `a`, `a` is a left pole of order `p` iff it is an isolated left singular point and
`B_k = 0` for `k ≥ p`. -/
theorem isLeftPoleOfOrder_iff
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} {a : EuclideanPoint (n + 1)}
    {R : ℝ} {A B : ℕ → CliffordPolynomial (n + 1)} (h : IsLaurentExpansionAt f a R A B)
    (hR : 0 < R) (p : ℕ) :
    IsLeftPoleOfOrder f a p ↔ IsIsolatedLeftSingularPoint f a ∧ ∀ k, p ≤ k → B k = 0 := by
  constructor
  · rintro ⟨hs, R', hR', A', B', h', hB'⟩
    exact ⟨hs, fun k hk => ((h.coeff_eq h' hR hR' k).2).trans (hB' k hk)⟩
  · rintro ⟨hs, hB⟩
    exact ⟨hs, R, hR, A, B, h, hB⟩

/-- **Essential singular points are read off any Laurent series** [BDS82, 12.3.2, p. 94]. -/
theorem isLeftEssentialSingularPoint_iff
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} {a : EuclideanPoint (n + 1)}
    {R : ℝ} {A B : ℕ → CliffordPolynomial (n + 1)} (h : IsLaurentExpansionAt f a R A B)
    (hR : 0 < R) :
    IsLeftEssentialSingularPoint f a ↔
      IsIsolatedLeftSingularPoint f a ∧ ∀ p, ∃ k, p ≤ k ∧ B k ≠ 0 := by
  constructor
  · rintro ⟨hs, R', hR', A', B', h', hB'⟩
    refine ⟨hs, fun p => ?_⟩
    obtain ⟨k, hk, hne⟩ := hB' p
    exact ⟨k, hk, by rwa [(h.coeff_eq h' hR hR' k).2]⟩
  · rintro ⟨hs, hB⟩
    exact ⟨hs, R, hR, A, B, h, hB⟩

/-- **An essential singular point has infinitely many nonzero outer coefficients**
[BDS82, 12.3.2, Definitions (ii), p. 94]: the second series does not break off iff infinitely
many `B_k` are nonzero. -/
theorem isLeftEssentialSingularPoint_iff_infinite
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} {a : EuclideanPoint (n + 1)}
    {R : ℝ} {A B : ℕ → CliffordPolynomial (n + 1)} (h : IsLaurentExpansionAt f a R A B)
    (hR : 0 < R) :
    IsLeftEssentialSingularPoint f a ↔
      IsIsolatedLeftSingularPoint f a ∧ {k | B k ≠ 0}.Infinite := by
  rw [isLeftEssentialSingularPoint_iff h hR]
  refine and_congr Iff.rfl ?_
  rw [← Nat.frequently_atTop_iff_infinite (p := fun k => B k ≠ 0), frequently_atTop]

/-- A left pole of order `p` is one of every order `q ≥ p`: the source's definition asks only that
the second series break off from `k ≥ p`. -/
theorem IsLeftPoleOfOrder.mono
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} {a : EuclideanPoint (n + 1)}
    {p q : ℕ} (h : IsLeftPoleOfOrder f a p) (hpq : p ≤ q) : IsLeftPoleOfOrder f a q := by
  obtain ⟨hs, R, hR, A, B, hL, hB⟩ := h
  exact ⟨hs, R, hR, A, B, hL, fun k hk => hB k (hpq.trans hk)⟩

/-- **Pole or essential singular point** [BDS82, 12.3.2, Definitions, p. 94], `n + 1 ≥ 3`: an
isolated left singular point is a left essential singular point iff it is a left pole of no
order. -/
theorem isLeftEssentialSingularPoint_iff_forall_not_isLeftPoleOfOrder (hn : 2 ≤ n)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} {a : EuclideanPoint (n + 1)}
    (hs : IsIsolatedLeftSingularPoint f a) :
    IsLeftEssentialSingularPoint f a ↔ ∀ p, ¬IsLeftPoleOfOrder f a p := by
  obtain ⟨R, hR, hf, hD⟩ := hs.2
  obtain ⟨A, B, h⟩ := exists_isLaurentExpansionAt hn hR hf hD
  simp only [isLeftEssentialSingularPoint_iff h hR, isLeftPoleOfOrder_iff h hR, hs, true_and]
  refine forall_congr' fun p => ?_
  simp only [not_forall, exists_prop, ne_eq]

/-! ## Poles by growth -/

/-- **A bound from the Laurent series**: if `A`, `B` expand `f` about `a` on `0 < |x − a| < R` and
`n + k ≤ e` whenever `B_k ≠ 0`, then `|f(x)| ≤ C |x − a|^{−e}` on `0 < |x − a| < R/2`. The inner
terms at `x = tω` are `(t/ρ)ᵏ` times those at `ρω`, the outer ones `(ρ/t)^{n+k}` times. -/
theorem IsLaurentExpansionAt.exists_norm_le
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} {a : EuclideanPoint (n + 1)}
    {R : ℝ} {A B : ℕ → CliffordPolynomial (n + 1)} (h : IsLaurentExpansionAt f a R A B)
    (hR : 0 < R) {e : ℕ} (he : ∀ k, B k ≠ 0 → n + k ≤ e) :
    ∃ C : ℝ, ∀ x ∈ euclideanAnnulus a 0 (R / 2),
      ‖cliffordCoordinates f x‖ ≤ C * (euclideanNorm (x - a) ^ e)⁻¹ := by
  have hρ0 : 0 < R / 2 := half_pos hR
  obtain ⟨C, hCs, hC⟩ := h.2.1 (R / 2) ⟨hρ0, by linarith⟩
  refine ⟨2 * (∑' k, C k) * (R / 2) ^ e, fun x hx => ?_⟩
  have h1 : 0 < euclideanNorm (x - a) := hx.1
  have h2 : euclideanNorm (x - a) < R / 2 := hx.2
  have hx' : x - a ∈ euclideanAnnulus (0 : EuclideanPoint (n + 1)) 0 R := by
    show 0 < euclideanNorm (x - a - 0) ∧ euclideanNorm (x - a - 0) < R
    rw [sub_zero]; exact ⟨h1, by linarith⟩
  have hxa0 : x - a ≠ 0 := fun h0 => by
    rw [h0, show euclideanNorm (0 : EuclideanPoint (n + 1)) = 0 by
      simp [euclideanNorm, euclideanNormSq]] at h1
    exact lt_irrefl _ h1
  obtain ⟨ω, hω⟩ := exists_eq_euclideanNorm_smul (x - a) hxa0
  obtain ⟨α, β, hα, hβ, hαβ⟩ := h.2.2 _ hx'
  have hαβ' : α + β = cliffordCoordinates f x := by
    rw [hαβ, cliffordCoordinates_apply, cliffordCoordinates_apply, sub_add_cancel]
  set ρ := R / 2 with hρ
  set t := euclideanNorm (x - a) with ht
  set S := ∑' k, C k with hS
  have hC0 : ∀ k, 0 ≤ C k := fun k => (norm_nonneg _).trans (hC k ω).1
  have hq1 : 1 ≤ ρ / t := (one_le_div h1).2 h2.le
  have hq0 : 0 ≤ ρ / t := zero_le_one.trans hq1
  -- the inner terms
  have hin : ∀ k, ‖𝔈 (cliffordPolynomialRealize (n + 1) (A k) (x - a))‖ ≤ C k := fun k => by
    have hAh := ((mem_homogeneousMonogenicSubmodule _).1 (h.1 k).1).1
    have e1 := realize_smul_eq_smul_sphereRestrict hAh t ω
    have e2 := realize_smul_eq_smul_sphereRestrict hAh ρ ω
    have hq : cliffordPolynomialRealize (n + 1) (A k) (x - a) =
        (t / ρ) ^ k • cliffordPolynomialRealize (n + 1) (A k) (ρ • 𝔢 ω) := by
      rw [hω, e1, e2, smul_smul, div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hρ0.ne')]
    have htρ0 : 0 ≤ t / ρ := div_nonneg h1.le hρ0.le
    rw [hq, map_smul, norm_smul, Real.norm_of_nonneg (pow_nonneg htρ0 k)]
    calc (t / ρ) ^ k * ‖𝔈 (cliffordPolynomialRealize (n + 1) (A k) (ρ • 𝔢 ω))‖
        ≤ 1 * C k := mul_le_mul (pow_le_one₀ htρ0 ((div_le_one hρ0).2 h2.le))
          (hC k ω).1 (norm_nonneg _) zero_le_one
      _ = C k := one_mul _
  -- the outer terms
  have hout : ∀ k, ‖𝔈 ((euclideanNorm (x - a) ^ (n + 1 + 2 * k))⁻¹ •
      (ι (x - a) * cliffordPolynomialRealize (n + 1) (B k) (x - a)))‖ ≤ (ρ / t) ^ e * C k := by
    intro k
    by_cases hBk : B k = 0
    · rw [hBk]
      simp only [map_zero, Pi.zero_apply, mul_zero, smul_zero, norm_zero]
      exact mul_nonneg (pow_nonneg hq0 e) (hC0 k)
    have hBh := ((mem_homogeneousMonogenicSubmodule _).1 (h.1 k).2).1
    have e1 := outerTerm_eq hBh h1 ω
    have e2 := outerTerm_eq hBh hρ0 ω
    rw [euclideanNorm_smul_euclideanSpaceEquiv h1.le] at e1
    have hq : (t ^ (n + 1 + 2 * k))⁻¹ •
        (ι (x - a) * cliffordPolynomialRealize (n + 1) (B k) (x - a)) =
        (ρ / t) ^ (n + k) • ((euclideanNorm (ρ • 𝔢 ω) ^ (n + 1 + 2 * k))⁻¹ •
          (ι (ρ • 𝔢 ω) * cliffordPolynomialRealize (n + 1) (B k) (ρ • 𝔢 ω))) := by
      rw [e2, smul_smul]
      conv_lhs => rw [hω]
      rw [e1]
      congr 1
      rw [div_pow, div_mul_eq_mul_div, mul_inv_cancel₀ (pow_ne_zero _ hρ0.ne'), one_div]
    rw [hq, map_smul, norm_smul, Real.norm_of_nonneg (pow_nonneg hq0 _)]
    exact (mul_le_mul_of_nonneg_left (hC k ω).2 (pow_nonneg hq0 _)).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hq1 (he k hBk)) (hC0 k))
  have hαle : ‖α‖ ≤ S := hα.norm_le_of_bounded hCs.hasSum hin
  have hβle : ‖β‖ ≤ (ρ / t) ^ e * S := hβ.norm_le_of_bounded (hCs.hasSum.mul_left _) hout
  have hS0 : 0 ≤ S := tsum_nonneg hC0
  have hqe1 : 1 ≤ (ρ / t) ^ e := one_le_pow₀ hq1
  rw [← hαβ']
  calc ‖α + β‖ ≤ ‖α‖ + ‖β‖ := norm_add_le _ _
    _ ≤ S + (ρ / t) ^ e * S := add_le_add hαle hβle
    _ ≤ 2 * S * (ρ / t) ^ e := by nlinarith
    _ = 2 * S * ρ ^ e * (t ^ e)⁻¹ := by rw [div_pow]; ring

/-- From a bound `|f(x)| ≤ C |x − a|^{−e}` near an isolated singular point to a Laurent series
whose outer coefficients `B_k` vanish for `n + k > e`, `n + 1 ≥ 3`. -/
theorem exists_isLaurentExpansionAt_of_norm_le (hn : 2 ≤ n)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} {a : EuclideanPoint (n + 1)}
    (hs : IsIsolatedLeftSingularPoint f a) {e : ℕ} {R₁ C : ℝ} (hR₁ : 0 < R₁)
    (hbd : ∀ x ∈ euclideanAnnulus a 0 R₁,
      ‖cliffordCoordinates f x‖ ≤ C * (euclideanNorm (x - a) ^ e)⁻¹) :
    ∃ R : ℝ, 0 < R ∧ ∃ A B : ℕ → CliffordPolynomial (n + 1), IsLaurentExpansionAt f a R A B ∧
      ∀ k, e < n + k → B k = 0 := by
  obtain ⟨R₀, hR₀, hf, hD⟩ := hs.2
  set R := min R₀ R₁ with hRdef
  have hR : 0 < R := lt_min hR₀ hR₁
  have hRR₀ : R ≤ R₀ := min_le_left R₀ R₁
  have hRR₁ : R ≤ R₁ := min_le_right R₀ R₁
  have hsub : euclideanAnnulus a 0 R ⊆ euclideanAnnulus a 0 R₀ :=
    fun x hx => ⟨hx.1, hx.2.trans_le hRR₀⟩
  obtain ⟨hg, hDg⟩ := translate_monogenic_annulus (R := R) (ContDiffOn.mono hf hsub)
    (hD.mono hsub)
  have hR2 : 0 < R / 2 := half_pos hR
  have hC0 : 0 ≤ C := by
    obtain ⟨ω⟩ : Nonempty (unitSphere (n + 1)) := by
      refine ⟨⟨EuclideanSpace.single 0 1, mem_unitSphere_iff.2 ?_⟩⟩
      simp
    have hx : a + (R / 2) • 𝔢 ω ∈ euclideanAnnulus a 0 R₁ := by
      show 0 < euclideanNorm (a + (R / 2) • 𝔢 ω - a) ∧
        euclideanNorm (a + (R / 2) • 𝔢 ω - a) < R₁
      rw [add_sub_cancel_left, euclideanNorm_smul_euclideanSpaceEquiv hR2.le]
      exact ⟨hR2, by linarith⟩
    have h1 := (norm_nonneg _).trans (hbd _ hx)
    rw [add_sub_cancel_left, euclideanNorm_smul_euclideanSpaceEquiv hR2.le] at h1
    have h2 : 0 < ((R / 2) ^ e)⁻¹ := inv_pos.2 (pow_pos hR2 _)
    by_contra hneg
    have := mul_neg_of_neg_of_pos (not_le.1 hneg) h2
    linarith
  obtain ⟨A, B, hAB, hCb, hB0, hsum⟩ := laurent_outer_eq_zero_of_norm_le hn hR hg hDg hC0
    (e := e) fun x hx => by
      have h1 : 0 < euclideanNorm (x - 0) := hx.1
      have h2 : euclideanNorm (x - 0) < R := hx.2
      rw [sub_zero] at h1 h2
      have hxa : x + a ∈ euclideanAnnulus a 0 R₁ := by
        show 0 < euclideanNorm (x + a - a) ∧ euclideanNorm (x + a - a) < R₁
        rw [add_sub_cancel_right]
        exact ⟨h1, h2.trans_le hRR₁⟩
      have := hbd _ hxa
      rwa [add_sub_cancel_right] at this
  exact ⟨R, hR, A, B, ⟨hAB, hCb, hsum⟩, hB0⟩

/-- **Poles of order `p + 1` by growth** [BDS82, 12.3.2, p. 94], `n + 1 ≥ 3`: an
isolated left singular point `a` of `f` is a left pole of order `p + 1` — `B_k = 0` for `k > p` —
iff `|f(x)| ≤ C |x − a|^{−(n+p)}` on some punctured ball `0 < |x − a| < R`. -/
theorem isLeftPoleOfOrder_succ_iff (hn : 2 ≤ n)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} {a : EuclideanPoint (n + 1)}
    (hs : IsIsolatedLeftSingularPoint f a) (p : ℕ) :
    IsLeftPoleOfOrder f a (p + 1) ↔ ∃ R C : ℝ, 0 < R ∧ ∀ x ∈ euclideanAnnulus a 0 R,
      ‖cliffordCoordinates f x‖ ≤ C * (euclideanNorm (x - a) ^ (n + p))⁻¹ := by
  constructor
  · rintro ⟨-, R, hR, A, B, h, hB⟩
    obtain ⟨C, hC⟩ := h.exists_norm_le hR (e := n + p) fun k hk => by
      by_contra hlt
      exact hk (hB k (by omega))
    exact ⟨R / 2, C, half_pos hR, hC⟩
  · rintro ⟨R₁, C, hR₁, hbd⟩
    obtain ⟨R, hR, A, B, h, hB0⟩ := exists_isLaurentExpansionAt_of_norm_le hn hs hR₁ hbd
    exact ⟨hs, R, hR, A, B, h, fun k hk => hB0 k (by omega)⟩

/-- **Poles of order `0` by boundedness** [BDS82, 12.3.2, p. 94], `n + 1 ≥ 3`: an
isolated left singular point `a` of `f` is a left pole of order `0` — no singular part — iff `f`
is bounded on some punctured ball `0 < |x − a| < R`. -/
theorem isLeftPoleOfOrder_zero_iff (hn : 2 ≤ n)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} {a : EuclideanPoint (n + 1)}
    (hs : IsIsolatedLeftSingularPoint f a) :
    IsLeftPoleOfOrder f a 0 ↔ ∃ R C : ℝ, 0 < R ∧ ∀ x ∈ euclideanAnnulus a 0 R,
      ‖cliffordCoordinates f x‖ ≤ C := by
  constructor
  · rintro ⟨-, R, hR, A, B, h, hB⟩
    obtain ⟨C, hC⟩ := h.exists_norm_le hR (e := 0) fun k hk => absurd (hB k (Nat.zero_le k)) hk
    exact ⟨R / 2, C, half_pos hR, fun x hx => by simpa using hC x hx⟩
  · rintro ⟨R₁, C, hR₁, hbd⟩
    obtain ⟨R, hR, A, B, h, hB0⟩ := exists_isLaurentExpansionAt_of_norm_le hn hs (e := 0) hR₁
      fun x hx => by simpa using hbd x hx
    exact ⟨hs, R, hR, A, B, h, fun k _ => hB0 k (by omega)⟩

/-! ## The constants of the expansion outside a ball -/

/-- **The constants do not depend on the sphere** [BDS82, 12.1.4 (i), pp. 86–87]: for `V` right
monogenic in `ℝ^{n+1}` and `f` left monogenic in `|x| > R`, both of class `C¹`, the flux
`μ(R') = ∫_{∂B(0,R')} V(y) dσ_y f(y)` is the same for all `R' > R`. The source's `V` are the
polynomials `V_{l₁…l_k}` and `μ(R')` the constants `μ_{l₁…l_k}` of (12.4). -/
theorem ballFluxMul_eq_of_exterior
    {V f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} {R R₁ R₂ : ℝ}
    (hR : 0 ≤ R) (h1 : R < R₁) (h2 : R < R₂) (hV : CliffordContDiffOn 1 V univ)
    (hDV : EqOn (smoothRightDirac V) 0 univ)
    (hf : CliffordContDiffOn 1 f {x | R < euclideanNorm x})
    (hD : EqOn (smoothDirac f) 0 {x | R < euclideanNorm x}) :
    ballFluxMul 0 R₁ V f = ballFluxMul 0 R₂ V f := by
  have hU : IsOpen {x : EuclideanPoint (n + 1) | R < euclideanNorm x} :=
    isOpen_lt continuous_const continuous_euclideanNorm
  have hV' : CliffordContDiffOn 1 V {x | R < euclideanNorm x} := ContDiffOn.mono hV (subset_univ _)
  have hDV' := hDV.mono (subset_univ {x : EuclideanPoint (n + 1) | R < euclideanNorm x})
  have key : ∀ {r₁ r₂ : ℝ}, R < r₁ → r₁ < r₂ → ballFluxMul 0 r₂ V f = ballFluxMul 0 r₁ V f :=
    fun hr₁ hr₁₂ => ballFluxMul_eq_ballFluxMul_of_annulus (hR.trans_lt hr₁) hr₁₂ hU
      (fun x hx => by
        have e1 : _ ≤ euclideanNorm (x - 0) := hx.1
        rw [sub_zero] at e1
        exact hr₁.trans_le e1) hV' hf hDV' hD
  rcases lt_trichotomy R₁ R₂ with h12 | h12 | h12
  · exact (key h1 h12).symm
  · rw [h12]
  · exact key h2 h12

end CliffordAnalysis
