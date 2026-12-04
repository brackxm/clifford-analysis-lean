/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.CK.CKBiregularRepresentation
public import CliffordAnalysis.FunctionTheory.CK.CKBiregularLaurent
public import CliffordAnalysis.FunctionTheory.CK.CKBiregularHartogs

/-!
# [BP86]: Series expansions for the biregular functions of Clifford analysis

F. Brackx and W. Pincket, "Series expansions for the biregular functions of Clifford analysis,"
*Simon Stevin* 60(1), 41–55, 1986.

The paper's numbered results the library proves, each stated as the paper states it and proved by
one declaration of the library.  The setting is [BP84]'s (`Literature/BrackxPincket1985HartogsTheorems.lean`): `A = Cl_{0,n}`,
`D_x`, `D_y` the CK operators acting on the left (`ckPointDirac`) and on the right
(`ckPointRightDirac`), `E(x) = x̄/(ω_{m+1} |x|^{m+1})` (`ckFundamentalSolution`), biregular
functions `IsCKBiregular`.

Where the formal statement departs from the paper:

* `m = k = n`, as in `Literature/BrackxPincket1985HartogsTheorems.lean`;
* the manifolds-with-boundary `S_x`, `S_y` of Proposition 2.1 and Corollary 2.2 are closed balls,
  and the integrals over `∂S_x × ∂S_y`, `∂S_x × S_y`, `S_x × ∂S_y` and `S_x × S_y` are iterated:
  first in `x`, then in `y`, the four terms of Proposition 2.1 grouped as the paper's proof
  obtains them; Proposition 2.1 is stated for `(x, y)` in the open product only;
* Corollary 2.3 is stated with the iterated mean over `B(a, R) × B(b, R)`;
* Theorem 3.1, Theorem 4.1, Remark (ii) of §4 and Proposition 4.2 use the joint continuity of a
  biregular function, which [BP84, Theorem 2.4], the Hartogs theorem, gives
  (`FunctionTheory/CK/CKBiregularHartogs.lean`, `locallyBounded_of_isCKBiregular`); they ask `1 ≤ n`,
  which the paper's standing bounds on `m`, `k` (p. 42) imply;
* the terms of Theorem 3.1 are given by their properties, not by the paper's formulas (3.1) and
  (3.3)–(3.5): biregular in `ℝ^{m+1} × ℝ^{k+1}`, off `{x = 0} ∪ {y = 0}`, off `{y = 0}` and off
  `{x = 0}`, homogeneous of the stated degrees in `x` and in `y` (for `t > 0`, everywhere, so the
  terms other than `P_{r,s} f` vanish where they are not defined); the four series converge normally
  on the compact subsets of `G` when on each compact `K ⊆ G` the sum of the norms of the four terms
  of index `(r, s)` has a summable bound; the bi-annular domain is read with `|x|² = euclideanNormSq x`,
  `|y|² = euclideanNormSq y`; the uniqueness the paper asserts (p. 50, "may be expanded uniquely") is
  among the families with the same degrees whose four series converge normally to `f` in `G`;
* the terms of §4 are given by their properties, not by the paper's formula (3.1) in the
  polynomials `V_{(l)}`, `W_{(h)}`: biregular in `ℝ^{m+1} × ℝ^{k+1}`, homogeneous of degree `r` in
  `x` and `s` in `y` (for `t > 0`); a series converges normally on the compact subsets of `G` when
  on each compact `K ⊆ G` its terms have a summable bound; the bi-ball `B(0, R₁) × B(0, R₂)` and the
  ball `B(0, R)` of `ℝ^{m+k+2}` are read with `|x|² + |y|² = euclideanNormSq x + euclideanNormSq y`;
  the uniqueness of Remark (ii) is among the families `T_t` homogeneous of degree `t` (for `c > 0`);
  in Proposition 4.2, `T_t f = ∑_{r+s=t} P_{r,s} f`;
* not stated: Remark (i) of §4, which needs the coefficients (3.2), and Remark (iii) and the Remark
  after Proposition 4.2, multiple power series in the real variables on `B(0, (√2 − 1)R)`.

Each declaration's docstring gives the page. This file is [BP86]'s reference key: `references.md`
points here and records how the paper was read.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis.BP86

local notation "𝔈" => euclideanCliffordCoordinateEquiv

variable {n : ℕ}

/-- **[BP86, §1], p. 43**: considered as `A`-distributions, `D_x E_x = E_x D_x = δ`. -/
theorem section_1 :
    ckDistributionalDirac n (ckOfFun (ckFundamentalSolution n)) = ckDelta n ∧
      ckDistributionalRightDirac n (ckOfFun (ckFundamentalSolution n)) = ckDelta n :=
  ⟨ckDistributionalDirac_ckFundamentalSolution, ckDistributionalRightDirac_ckFundamentalSolution⟩

/-- **[BP86, Definition 1.1], p. 43**: `f` is biregular in `Ω` iff for `y` fixed `f ∈ C¹(U_y; A)`
and `D_x f = 0` in `U_y`, while for `x` fixed `f ∈ C¹(V_x; A)` and `f D_y = 0` in `V_x`. -/
theorem definition_1_1 (Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1)))
    (f : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n) :
    IsCKBiregular Ω f ↔
      (∀ y, ContDiffOn ℝ 1 (fun x => 𝔈 n (f (x, y))) {x | (x, y) ∈ Ω}) ∧
      (∀ x, ContDiffOn ℝ 1 (fun y => 𝔈 n (f (x, y))) {y | (x, y) ∈ Ω}) ∧
      (∀ p ∈ Ω, ckPointDirac (fun x => f (x, p.2)) p.1 = 0) ∧
      (∀ p ∈ Ω, ckPointRightDirac (fun y => f (p.1, y)) p.2 = 0) :=
  Iff.rfl

/-- **[BP86, Proposition 2.1], p. 45**: for `f ∈ C²(Ω; A)` and `S_x × S_y ⊆ Ω`, for
`(x, y) ∈ S̊_x × S̊_y`, `f(x, y)` is the sum of the integrals of `E_x(u − x) dσ_u f dσ_v E_y(v − y)`
over `∂S_x × ∂S_y`, of `−E_x(u − x) dσ_u (f D_y) E_y(v − y)` over `∂S_x × S_y`, of
`−E_x(u − x) (D_x f) dσ_v E_y(v − y)` over `S_x × ∂S_y` and of `E_x(u − x) (D_x f D_y) E_y(v − y)`
over `S_x × S_y`. -/
theorem proposition_2_1 {Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))}
    (hΩ : IsOpen Ω)
    {f : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : ContDiffOn ℝ 2 (fun p => 𝔈 n (f p)) Ω) {a b x y : EuclideanPoint (n + 1)}
    {R₁ R₂ : ℝ} (hsub : euclideanClosedBall a R₁ ×ˢ euclideanClosedBall b R₂ ⊆ Ω)
    (hx : x ∈ euclideanBall a R₁) (hy : y ∈ euclideanBall b R₂) :
    𝔈 n (f (x, y)) =
      ckBallFlux b R₂ (fun v => (𝔈 n).symm
          (ckBallFlux a R₁ (fun u => ckFundamentalSolution n (u - x)) (fun u => f (u, v)) -
            ∫ u in euclideanBall a R₁, 𝔈 n (ckFundamentalSolution n (u - x) *
              ckPointDirac (fun u' => f (u', v)) u)))
        (fun v => ckFundamentalSolution n (v - y)) -
      ∫ v in euclideanBall b R₂, 𝔈 n ((𝔈 n).symm
          (ckBallFlux a R₁ (fun u => ckFundamentalSolution n (u - x))
              (fun u => ckPointRightDirac (fun v' => f (u, v')) v) -
            ∫ u in euclideanBall a R₁, 𝔈 n (ckFundamentalSolution n (u - x) *
              ckPointDirac (fun u' => ckPointRightDirac (fun v' => f (u', v')) v) u)) *
          ckFundamentalSolution n (v - y)) :=
  ckCoords_eq_biregular_representation hΩ hf hsub hx hy

/-- **[BP86, Corollary 2.2], p. 45** (Cauchy integral formula): if `f` is biregular in `Ω`, then
for each `(x, y) ∈ S̊_x × S̊_y`,
`f(x, y) = ∫_{∂S_x × ∂S_y} E_x(u − x) dσ_u f(u, v) dσ_v E_y(v − y)`. -/
theorem corollary_2_2 {Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))}
    (hΩ : IsOpen Ω)
    {f : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : IsCKBiregular Ω f) {a b x y : EuclideanPoint (n + 1)} {R₁ R₂ : ℝ}
    (hsub : euclideanClosedBall a R₁ ×ˢ euclideanClosedBall b R₂ ⊆ Ω)
    (hx : x ∈ euclideanBall a R₁) (hy : y ∈ euclideanBall b R₂) :
    𝔈 n (f (x, y)) = ckBallFlux b R₂
      (fun v => (𝔈 n).symm (ckBallFlux a R₁ (fun u => ckFundamentalSolution n (u - x))
        (fun u => f (u, v))))
      (fun v => ckFundamentalSolution n (v - y)) :=
  ckCoords_eq_ckBallFlux_ckBallFlux hΩ hf hsub hx hy

/-- **[BP86, Corollary 2.3], p. 46** (mean value theorem): if `f` is biregular in `Ω` and the
closed bi-ball `B̄(a, R) × B̄(b, R)` is contained in `Ω`, then
`f(a, b) = ((m+1)(k+1)/(ω_{m+1} ω_{k+1} R^{m+k+2})) ∫_{B_a × B_b} f(u, v) du dv`. -/
theorem corollary_2_3 {Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))}
    (hΩ : IsOpen Ω)
    {f : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : IsCKBiregular Ω f) {a b : EuclideanPoint (n + 1)} {R : ℝ} (hR : 0 < R)
    (hsub : euclideanClosedBall a R ×ˢ euclideanClosedBall b R ⊆ Ω) :
    𝔈 n (f (a, b)) = (volume.real (euclideanBall b R))⁻¹ • ∫ v in euclideanBall b R,
      (volume.real (euclideanBall a R))⁻¹ • ∫ u in euclideanBall a R, 𝔈 n (f (u, v)) :=
  ckCoords_eq_volume_inv_smul_integral_integral hΩ hf hR hsub

/-- **[BP86, Theorem 3.1], p. 50** (Laurent series): if `f` is biregular in the bi-annular domain
`G = (B(0, R₁) ∖ B̄(0, r₁)) × (B(0, R₂) ∖ B̄(0, r₂))`, then in `G` `f` may be expanded uniquely into the
normally convergent Laurent series `f = ∑ P_{r,s} f + ∑ Q_{r,s} f + ∑ R_{r,s} f + ∑ S_{r,s} f`, the
terms biregular and homogeneous of degree `(r, s)` in `ℝ^{m+1} × ℝ^{k+1}`, of degree
`(−(m+r), −(k+s))` off `{x = 0} ∪ {y = 0}`, of degree `(r, −(k+s))` off `{y = 0}` and of degree
`(−(m+r), s)` off `{x = 0}`. -/
theorem theorem_3_1 (hn : 1 ≤ n) {r₁ R₁ r₂ R₂ : ℝ} (h₁ : 0 < r₁) (h₁' : r₁ < R₁) (h₂ : 0 < r₂)
    (h₂' : r₂ < R₂) {G : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))}
    (hG : G = {z | r₁ ^ 2 < euclideanNormSq z.1 ∧ euclideanNormSq z.1 < R₁ ^ 2 ∧
      r₂ ^ 2 < euclideanNormSq z.2 ∧ euclideanNormSq z.2 < R₂ ^ 2})
    {f : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : IsCKBiregular G f) :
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
          EqOn (S' p) (S p) G :=
  exists_biLaurent_biAnnulus hn h₁ h₁' h₂ h₂' hG hf
    (locallyBounded_of_isCKBiregular hn (hG ▸ isOpen_biAnnulus_setOf r₁ R₁ r₂ R₂) hf)

/-- **[BP86, Theorem 4.1], p. 51** (Taylor series): if `f` is biregular in `B(0, R₁) × B(0, R₂)`,
then in this bi-ball `f` may be expanded uniquely into the normally convergent Taylor series
`f = ∑_{r,s} P_{r,s} f`, the terms biregular in `ℝ^{m+1} × ℝ^{k+1}` and homogeneous of degree `r` in
`x` and `s` in `y`. -/
theorem theorem_4_1 (hn : 1 ≤ n) {R₁ R₂ : ℝ}
    {f : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : IsCKBiregular {z | euclideanNormSq z.1 < R₁ ^ 2 ∧ euclideanNormSq z.2 < R₂ ^ 2} f) :
    ∃ P : ℕ × ℕ → EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n,
      (∀ p, IsCKBiregular univ (P p)) ∧
      (∀ p x y, ∀ t : ℝ, 0 < t →
        P p (t • x, y) = t ^ p.1 • P p (x, y) ∧ P p (x, t • y) = t ^ p.2 • P p (x, y)) ∧
      (∀ K ⊆ {z : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) |
          euclideanNormSq z.1 < R₁ ^ 2 ∧ euclideanNormSq z.2 < R₂ ^ 2}, IsCompact K →
        ∃ M : ℕ × ℕ → ℝ, Summable M ∧ ∀ p, ∀ z ∈ K, ‖𝔈 n (P p z)‖ ≤ M p) ∧
      (∀ z ∈ {z : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) |
          euclideanNormSq z.1 < R₁ ^ 2 ∧ euclideanNormSq z.2 < R₂ ^ 2},
        HasSum (fun p => 𝔈 n (P p z)) (𝔈 n (f z))) ∧
      ∀ P' : ℕ × ℕ → EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n,
        (∀ p x y, ∀ t : ℝ, 0 < t →
          P' p (t • x, y) = t ^ p.1 • P' p (x, y) ∧ P' p (x, t • y) = t ^ p.2 • P' p (x, y)) →
        (∀ z ∈ {z : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) |
            euclideanNormSq z.1 < R₁ ^ 2 ∧ euclideanNormSq z.2 < R₂ ^ 2},
          HasSum (fun p => 𝔈 n (P' p z)) (𝔈 n (f z))) →
        ∀ p, EqOn (P' p) (P p)
          {z | euclideanNormSq z.1 < R₁ ^ 2 ∧ euclideanNormSq z.2 < R₂ ^ 2} :=
  exists_biTaylor_biBall hn hf
    (locallyBounded_of_isCKBiregular hn (isOpen_biBall_setOf R₁ R₂) hf)

/-- **[BP86, §4, Remark (ii)], p. 52**: with `T_t f = ∑_{r+s=t} P_{r,s} f`, homogeneous of degree
`t` in `(x, y)`, the biregular `f` in `B(0, R₁) × B(0, R₂)` is `f = ∑_t T_t f`, normally convergent
there, and this expansion is unique. -/
theorem remark_4_ii (hn : 1 ≤ n) {R₁ R₂ : ℝ}
    {f : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : IsCKBiregular {z | euclideanNormSq z.1 < R₁ ^ 2 ∧ euclideanNormSq z.2 < R₂ ^ 2} f) :
    ∃ T : ℕ → EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n,
      (∀ t, IsCKBiregular univ (T t)) ∧
      (∀ t z, ∀ c : ℝ, 0 < c → T t (c • z) = c ^ t • T t z) ∧
      (∀ K ⊆ {z : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) |
          euclideanNormSq z.1 < R₁ ^ 2 ∧ euclideanNormSq z.2 < R₂ ^ 2}, IsCompact K →
        ∃ M : ℕ → ℝ, Summable M ∧ ∀ t, ∀ z ∈ K, ‖𝔈 n (T t z)‖ ≤ M t) ∧
      (∀ z ∈ {z : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) |
          euclideanNormSq z.1 < R₁ ^ 2 ∧ euclideanNormSq z.2 < R₂ ^ 2},
        HasSum (fun t => 𝔈 n (T t z)) (𝔈 n (f z))) ∧
      ∀ T' : ℕ → EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n,
        (∀ t z, ∀ c : ℝ, 0 < c → T' t (c • z) = c ^ t • T' t z) →
        (∀ z ∈ {z : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) |
            euclideanNormSq z.1 < R₁ ^ 2 ∧ euclideanNormSq z.2 < R₂ ^ 2},
          HasSum (fun t => 𝔈 n (T' t z)) (𝔈 n (f z))) →
        ∀ t, EqOn (T' t) (T t)
          {z | euclideanNormSq z.1 < R₁ ^ 2 ∧ euclideanNormSq z.2 < R₂ ^ 2} :=
  exists_biTaylor_total_biBall hn hf
    (locallyBounded_of_isCKBiregular hn (isOpen_biBall_setOf R₁ R₂) hf)

/-- **[BP86, Proposition 4.2], p. 53**: if `f` is biregular in the ball `B(0, R)` of
`ℝ^{m+k+2}`, then both Taylor expansions `f = ∑_{r,s} P_{r,s} f = ∑_t T_t f` converge normally in
`B(0, R)`. -/
theorem proposition_4_2 (hn : 1 ≤ n) {R : ℝ}
    {f : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : IsCKBiregular {z | euclideanNormSq z.1 + euclideanNormSq z.2 < R ^ 2} f) :
    ∃ P : ℕ × ℕ → EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n,
      (∀ p, IsCKBiregular univ (P p)) ∧
      (∀ p x y, ∀ t : ℝ, 0 < t →
        P p (t • x, y) = t ^ p.1 • P p (x, y) ∧ P p (x, t • y) = t ^ p.2 • P p (x, y)) ∧
      (∀ K ⊆ {z : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) |
          euclideanNormSq z.1 + euclideanNormSq z.2 < R ^ 2}, IsCompact K →
        ∃ M : ℕ × ℕ → ℝ, Summable M ∧ ∀ p, ∀ z ∈ K, ‖𝔈 n (P p z)‖ ≤ M p) ∧
      (∀ z ∈ {z : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) |
          euclideanNormSq z.1 + euclideanNormSq z.2 < R ^ 2},
        HasSum (fun p => 𝔈 n (P p z)) (𝔈 n (f z))) ∧
      (∀ K ⊆ {z : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) |
          euclideanNormSq z.1 + euclideanNormSq z.2 < R ^ 2}, IsCompact K →
        ∃ M : ℕ → ℝ, Summable M ∧
          ∀ t, ∀ z ∈ K, ‖𝔈 n (∑ p ∈ Finset.antidiagonal t, P p z)‖ ≤ M t) ∧
      ∀ z ∈ {z : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) |
          euclideanNormSq z.1 + euclideanNormSq z.2 < R ^ 2},
        HasSum (fun t => 𝔈 n (∑ p ∈ Finset.antidiagonal t, P p z)) (𝔈 n (f z)) :=
  exists_biTaylor_ball_total hn hf
    (locallyBounded_of_isCKBiregular hn (isOpen_ball_setOf R) hf)

end CliffordAnalysis.BP86
