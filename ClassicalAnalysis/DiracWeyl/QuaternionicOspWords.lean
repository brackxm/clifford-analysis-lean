/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.DiracWeyl.QuaternionicOspRelations

/-!
# The word components of the `osp(4|2)` Fischer decomposition

[BDeSELS16, §7, pp. 18–21]. In a Dirac–Weyl system `S` on `ℝ^{4p}` (complex dimension `p + p`),
for a vector `F` of a module of the system in `S^r_{a,b}` (`IsOspCellVec`: `osp(4|2)`-monogenic,
of bidegree `(a, b)` and spinor degree `r`):

* the projections `π_{ker Δ}`, `π_{ker P}`, `π_{ker 𝓔}` of p. 20 and
  `π = π_{ker 𝓔} ∘ π_{ker P} ∘ π_{ker Δ}` (`ospPiLap`, `ospPiP`, `ospPiE`, `ospPi`), and the
  first-order `π_{ker P}`, `π_{ker 𝓔}` of p. 19 (`ospPiPFirst`, `ospPiEFirst`);
* the fifteen components `S^{r,α}_{a,b} = π[w_α S^{r'}_{a',b'}]` of the one-, two-, three- and
  four-letter words `w_α` in `z, z†, z^J, z^{†J}`, with their embedding factors `ospWordExpr α`
  (`ospWord_one`, …, `ospWord_fifteen`; `𝒯_{1,1}` and `ω` of `α = 15` are `ospT11`, `ospOmega`),
  each in `ker Δ ∩ ker P ∩ ker 𝓔` (`ospWordExpr_one_mem_ker`, …); for the one-letter words also
  with the first-order projections, as printed (`ospPiPFirst_hz`, …, `ospWord_one_first`, …);
* **errata**: `S^{r,8}_{a,b}` has no term `𝓔†Q²z^Jz/((p−r+3)(p−r+2)(a−b+2))`, since `𝓔` already
  kills `π_{ker P}[z^Jz†F]` (`ospWord_eight_printed_iff`); the numerator of `ω` has `+2r`, not
  `−2r` (`ospWord_fifteen_printed_iff`);
* **the example `(9)–(10)`**, `p = 2` with a vacuum `I`: the identity `(10)` (`example_ten`), its
  components in `S¹_{1,0}`, `S²_{0,0}`, `S⁰_{0,0}` (`example_ten_isOspCellVec_one`, `_two`,
  `_zero`); the printed reason for `A = −½` fails, `P((z^J + AzQ)I) = 0` for every `A` as `zI = 0`
  (`example_nine_sympP`), and `A = −½` is the value putting the `z`-component in `ker P`
  (`example_nine`).

The proofs push the annihilators `∂_z, ∂_z†, ∂_z^J, ∂_z^{†J}, 𝓔, P, Δ` and the Cartan elements
`E_z, E_z†, β` through the creators `𝓔†, Q, |z|², z, z†, z^J, z^{†J}` onto `F` with the relations
of `QuaternionicOspRelations.lean`, sort the creators, and compare coefficients.

**Signs.** The library's Witt basis is the negative of the paper's, so `z, z†, z^J, z^{†J}` and the
`𝔣ⱼ` are the negatives of the paper's; every component, and every term of `(10)`, has one parity,
so all formulas read as printed.

Clifford-free. See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

namespace ClassicalAnalysis

namespace DiracWeylSystem

variable {R : Type*} [Ring R] [Algebra ℝ R] [Algebra ℂ R] {p : ℕ}
  (S : DiracWeylSystem R (p + p + (p + p)))

/-! ## The projections -/

/-- **[BDeSELS16, p. 20]: `π_{ker Δ}`** on bidegree `(a, b)`,
`1 − r²Δ/(4(2p+a+b−2)) + r⁴Δ²/(32(2p+a+b−2)(2p+a+b−3))` with `r² = |z|²`. -/
def ospPiLap (a b : ℂ) : R :=
  1 - (4 * (2 * p + a + b - 2))⁻¹ • (S.hNormSq * S.laplacian) +
    (32 * (2 * p + a + b - 2) * (2 * p + a + b - 3))⁻¹ •
      (S.hNormSq ^ 2 * S.laplacian ^ 2)

/-- **[BDeSELS16, p. 20]: `π_{ker P}`** on the spin degree `r`,
`1 − QP/(p−r+2) + Q²P²/(2(p−r+3)(p−r+2))`. -/
def ospPiP (r : ℂ) : R :=
  1 - (p - r + 2 : ℂ)⁻¹ • (S.wittPair.sympQ * S.wittPair.sympP) +
    (2 * (p - r + 3) * (p - r + 2) : ℂ)⁻¹ • (S.wittPair.sympQ ^ 2 * S.wittPair.sympP ^ 2)

/-- **[BDeSELS16, p. 20]: `π_{ker 𝓔}`** on bidegree `(a, b)`,
`1 − 𝓔†𝓔/(a−b+2) + 𝓔†²𝓔²/(2(a−b+3)(a−b+2))`. -/
def ospPiE (a b : ℂ) : R :=
  1 - (a - b + 2)⁻¹ • (S.sympEDagger * S.sympE) +
    (2 * (a - b + 3) * (a - b + 2))⁻¹ • (S.sympEDagger ^ 2 * S.sympE ^ 2)

/-- **[BDeSELS16, p. 20]: `π = π_{ker 𝓔} ∘ π_{ker P} ∘ π_{ker Δ}`**. -/
def ospPi (a b r : ℂ) : R := S.ospPiE a b * S.ospPiP r * S.ospPiLap a b

/-- **[BDeSELS16, p. 19]: the first-order `π_{ker P} = 1 − QP/(p−r+2)`**, used on the one-letter
words (where `P²` vanishes). -/
def ospPiPFirst (r : ℂ) : R := 1 - (p - r + 2 : ℂ)⁻¹ • (S.wittPair.sympQ * S.wittPair.sympP)

/-- **[BDeSELS16, p. 19]: the first-order `π_{ker 𝓔} = 1 − 𝓔†𝓔/(a−b+2)`**, used on the one-letter
words (where `𝓔²` vanishes). -/
def ospPiEFirst (a b : ℂ) : R := 1 - (a - b + 2)⁻¹ • (S.sympEDagger * S.sympE)

/-! ## The printed components -/

/-- **[BDeSELS16, p. 21]: `𝒯_{1,1} = 4(b+r−4)zz† + 4(2p+b−r)z^J z^{†J} − 4𝓔†zz^J − 8Qzz^{†J}`**. -/
def ospT11 (b r : ℂ) : R :=
  (4 * (b + r - 4) : ℂ) • (S.hz * S.hzDagger) +
    (4 * (2 * p + b - r) : ℂ) • (S.twistHz (twistJ p) * S.twistHzDagger (twistJ p)) -
    (4 : ℂ) • (S.sympEDagger * S.hz * S.twistHz (twistJ p)) -
    (8 : ℂ) • (S.wittPair.sympQ * S.hz * S.twistHzDagger (twistJ p))

/-- **`ω` of [BDeSELS16, p. 21], corrected**:
`(2pb + b² − 5b − a + 2pr + 2r − r² − 8p + 6)/((2p+a+b−2)(2p+a+b−3))`; the printed numerator has
`−2r` (`ospOmegaPrinted`, `ospWord_fifteen_printed_iff`). -/
def ospOmega (p : ℕ) (a b r : ℂ) : ℂ :=
  (2 * p * b + b ^ 2 - 5 * b - a + 2 * p * r + 2 * r - r ^ 2 - 8 * p + 6) /
    ((2 * p + a + b - 2) * (2 * p + a + b - 3))

/-- **`ω` of [BDeSELS16, p. 21] as printed**:
`(2pb + b² − 5b − a + 2pr − 2r − r² − 8p + 6)/((2p+a+b−2)(2p+a+b−3))`. -/
def ospOmegaPrinted (p : ℕ) (a b r : ℂ) : ℂ :=
  (2 * p * b + b ^ 2 - 5 * b - a + 2 * p * r - 2 * r - r ^ 2 - 8 * p + 6) /
    ((2 * p + a + b - 2) * (2 * p + a + b - 3))

/-- **[BDeSELS16, pp. 19–21]: the components `S^{r,α}_{a,b} = (ospWordExpr α a b r) S`**,
`α = 1, …, 15`, the embedding factors of the one-, two-, three- and four-letter words as printed,
except `α = 8` (without the printed last term `𝓔†Q²z^Jz/((p−r+3)(p−r+2)(a−b+2))`,
`ospWordExprEightPrinted`) and `α = 15` (the corrected `ω`, `ospOmega`). With `p − r + 2` for the
printed `p + 2 − r` of `α = 11`. -/
def ospWordExpr (α : ℕ) (a b r : ℂ) : R :=
  match α with
  | 1 =>
    S.hz
  | 2 =>
    S.twistHzDagger (twistJ p) -
      (a - b + 2)⁻¹ • (S.sympEDagger * S.hz)
  | 3 =>
    S.hzDagger +
      (a - b + 2)⁻¹ • (S.sympEDagger * S.twistHz (twistJ p)) +
      (p - r + 2 : ℂ)⁻¹ • (S.wittPair.sympQ * S.twistHzDagger (twistJ p)) -
      ((p - r + 2) * (a - b + 2) : ℂ)⁻¹ • (S.wittPair.sympQ * S.sympEDagger * S.hz)
  | 4 =>
    S.twistHz (twistJ p) -
      (p - r + 2 : ℂ)⁻¹ • (S.wittPair.sympQ * S.hz)
  | 5 =>
    S.hz * S.hzDagger +
      (a - b + 2)⁻¹ • (S.sympEDagger * S.hz * S.twistHz (twistJ p)) +
      (p - r + 2 : ℂ)⁻¹ • (S.wittPair.sympQ * S.hz * S.twistHzDagger (twistJ p)) -
      ((2 * p + b - r - 1) / (2 * p + a + b - 2) : ℂ) • S.hNormSq
  | 6 =>
    S.twistHz (twistJ p) * S.twistHzDagger (twistJ p) -
      (a - b + 2)⁻¹ • (S.sympEDagger * S.twistHz (twistJ p) * S.hz) -
      (p - r + 2 : ℂ)⁻¹ • (S.wittPair.sympQ * S.hz * S.twistHzDagger (twistJ p)) -
      ((b + r - 1) / (2 * p + a + b - 2) : ℂ) • S.hNormSq
  | 7 =>
    S.hz * S.twistHzDagger (twistJ p)
  | 8 =>
    S.twistHz (twistJ p) * S.hzDagger -
      (p - r + 2 : ℂ)⁻¹ • (S.wittPair.sympQ * S.hz * S.hzDagger) +
      (p - r + 2 : ℂ)⁻¹ • (S.wittPair.sympQ * S.twistHz (twistJ p) * S.twistHzDagger (twistJ p)) -
      ((p - r + 3) * (p - r + 2) : ℂ)⁻¹ • (S.wittPair.sympQ ^ 2 * S.hz * S.twistHzDagger (twistJ p))
  | 9 =>
    S.hz * S.twistHz (twistJ p)
  | 10 =>
    S.hzDagger * S.twistHzDagger (twistJ p) -
      (a - b + 2)⁻¹ • (S.sympEDagger * S.hzDagger * S.hz) +
      (a - b + 2)⁻¹ • (S.sympEDagger * S.twistHz (twistJ p) * S.twistHzDagger (twistJ p)) -
      ((a - b + 3) * (a - b + 2))⁻¹ • (S.sympEDagger ^ 2 * S.twistHz (twistJ p) * S.hz)
  | 11 =>
    S.hz * S.hzDagger * S.twistHz (twistJ p) -
      ((2 * p + b + 1 - r) / (2 * p + a + b - 2) : ℂ) • (S.hNormSq * S.twistHz (twistJ p)) -
      (p - r + 2 : ℂ)⁻¹ •
        (S.wittPair.sympQ * S.hz * S.twistHz (twistJ p) * S.twistHzDagger (twistJ p)) +
      ((2 * p + b + 1 - r) / ((p - r + 2) * (2 * p + a + b - 2)) : ℂ) •
        (S.wittPair.sympQ * S.hNormSq * S.hz)
  | 12 =>
    S.hz * S.hzDagger * S.twistHzDagger (twistJ p) -
      ((2 * p + b - 2 - r) / (2 * p + a + b - 2) : ℂ) • (S.hNormSq * S.twistHzDagger (twistJ p)) -
      (a - b + 2)⁻¹ • (S.sympEDagger * S.hz * S.twistHzDagger (twistJ p) * S.twistHz (twistJ p)) +
      ((2 * p + b - 2 - r) / ((a - b + 2) * (2 * p + a + b - 2)) : ℂ) •
        (S.sympEDagger * S.hNormSq * S.hz)
  | 13 =>
    S.hz * S.twistHz (twistJ p) * S.twistHzDagger (twistJ p) -
      ((b + r - 1) / (2 * p + a + b - 2) : ℂ) • (S.hNormSq * S.hz)
  | 14 =>
    S.hzDagger * S.twistHz (twistJ p) * S.twistHzDagger (twistJ p) -
      ((b + r - 4) / (2 * p + a + b - 2) : ℂ) • (S.hNormSq * S.hzDagger) -
      (a - b + 2)⁻¹ • (S.sympEDagger * S.hzDagger * S.twistHz (twistJ p) * S.hz) +
      (p - r + 2 : ℂ)⁻¹ • (S.wittPair.sympQ * S.hz * S.hzDagger * S.twistHzDagger (twistJ p)) -
      ((b + r - 4) / ((2 * p + a + b - 2) * (a - b + 2)) : ℂ) •
        (S.sympEDagger * S.hNormSq * S.twistHz (twistJ p)) -
      ((b + r - 4) / ((2 * p + a + b - 2) * (p - r + 2)) : ℂ) •
        (S.wittPair.sympQ * S.hNormSq * S.twistHzDagger (twistJ p)) -
      ((p - r + 2) * (a - b + 2) : ℂ)⁻¹ •
        (S.sympEDagger * S.wittPair.sympQ * S.hz * S.twistHzDagger (twistJ p) *
          S.twistHz (twistJ p)) +
      ((b + r - 4) / ((2 * p + a + b - 2) * (p - r + 2) * (a - b + 2)) : ℂ) •
        (S.sympEDagger * S.wittPair.sympQ * S.hNormSq * S.hz)
  | 15 =>
    S.hz * S.hzDagger * S.twistHz (twistJ p) * S.twistHzDagger (twistJ p) -
      (4 * (2 * p + a + b - 2))⁻¹ • (S.hNormSq * S.ospT11 b r) +
      ospOmega p a b r • (S.hNormSq ^ 2)
  | _ => 0

/-- **[BDeSELS16, p. 21]: `S^{r,8}_{a,b}` as printed**, with the last term
`𝓔†Q²z^Jz/((p−r+3)(p−r+2)(a−b+2))`. -/
def ospWordExprEightPrinted (a b r : ℂ) : R :=
  S.ospWordExpr 8 a b r +
    ((p - r + 3) * (p - r + 2) * (a - b + 2) : ℂ)⁻¹ •
      (S.sympEDagger * S.wittPair.sympQ ^ 2 * S.twistHz (twistJ p) * S.hz)

/-- **[BDeSELS16, p. 21]: `S^{r,15}_{a,b}` as printed**, with the printed `ω`. -/
def ospWordExprFifteenPrinted (a b r : ℂ) : R :=
  S.hz * S.hzDagger * S.twistHz (twistJ p) * S.twistHzDagger (twistJ p) -
    (4 * (2 * p + a + b - 2))⁻¹ • (S.hNormSq * S.ospT11 b r) +
    ospOmegaPrinted p a b r • (S.hNormSq ^ 2)

section Module

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [Module R V] [IsScalarTower ℂ R V]

/-- **`F ∈ S^r_{a,b}`** [BDeSELS16, §7]: `F` is `osp(4|2)`-monogenic (`∂_z F = ∂_z† F = ∂_z^J F =
∂_z^{†J} F = 0`, `𝓔F = 0 = PF`), bihomogeneous of bidegree `(a, b)` and takes its values in the
spinor degree `r` (`βF = rF`). -/
structure IsOspCellVec (r a b : ℂ) (F : V) : Prop where
  hDirac : S.hDirac • F = 0
  hDiracDagger : S.hDiracDagger • F = 0
  twistHDirac : S.twistHDirac (twistJ p) • F = 0
  twistHDiracDagger : S.twistHDiracDagger (twistJ p) • F = 0
  sympE : S.sympE • F = 0
  sympP : S.wittPair.sympP • F = 0
  spinEuler : S.spinEuler • F = r • F
  hEuler : S.hEuler • F = a • F
  hEulerDagger : S.hEulerDagger • F = b • F

/-- `ΔF = 0` for `F ∈ S^r_{a,b}`: `Δ = 4{∂_z, ∂_z†}`. -/
theorem IsOspCellVec.laplacian {r a b : ℂ} {F : V} (hF : S.IsOspCellVec r a b F) :
    S.laplacian • F = 0 := by
  rw [laplacian_eq, smul_assoc, add_smul, mul_smul, mul_smul, hF.hDirac, hF.hDiracDagger,
    smul_zero, smul_zero, add_zero, smul_zero]

/-- `F ∈ S^r_{a,b}` is `osp(4|2)`-monogenic (Definition 2 of [BDeSELS15]). -/
theorem IsOspCellVec.isOspMonogenic {r a b : ℂ} {F : V} (hF : S.IsOspCellVec r a b F) :
    S.IsOspMonogenic F :=
  (S.isOspMonogenic_iff F).mpr ⟨hF.hDirac, hF.hDiracDagger, hF.twistHDirac, hF.twistHDiracDagger,
    hF.sympE, hF.sympP⟩

/-! ## Normal ordering -/

omit [Module ℂ V] [IsScalarTower ℂ R V] [Algebra ℝ R] [Algebra ℂ R] in
private theorem act_comm {X Y C : R} (h : X * Y - Y * X = C) (v : V) :
    X • Y • v = Y • X • v + C • v := by
  rw [← h, sub_smul, mul_smul, mul_smul]; abel

omit [Module ℂ V] [IsScalarTower ℂ R V] [Algebra ℝ R] [Algebra ℂ R] in
private theorem act_comm' {X Y C : R} (h : Y * X - X * Y = C) (v : V) :
    X • Y • v = Y • X • v - C • v := by
  rw [← h, sub_smul, mul_smul, mul_smul]; abel

omit [Module ℂ V] [IsScalarTower ℂ R V] [Algebra ℝ R] [Algebra ℂ R] in
private theorem act_anti {X Y C : R} (h : X * Y + Y * X = C) (v : V) :
    X • Y • v = C • v - Y • X • v := by
  rw [← h, add_smul, mul_smul, mul_smul]; abel

omit [Module ℂ V] [IsScalarTower ℂ R V] [Algebra ℝ R] [Algebra ℂ R] in
private theorem act_anti' {X Y C : R} (h : Y * X + X * Y = C) (v : V) :
    X • Y • v = C • v - Y • X • v := by
  rw [← h, add_smul, mul_smul, mul_smul]; abel

omit [Module ℂ V] [IsScalarTower ℂ R V] [Algebra ℝ R] [Algebra ℂ R] in
private theorem act_commute {X Y : R} (h : Commute X Y) (v : V) : X • Y • v = Y • X • v := by
  rw [← mul_smul, h.eq, mul_smul]

omit [Module ℂ V] [IsScalarTower ℂ R V] [Algebra ℝ R] [Algebra ℂ R] in
private theorem act_sq {X : R} (h : X * X = 0) (v : V) : X • X • v = 0 := by
  rw [← mul_smul, h, zero_smul]

omit [Module ℂ V] [Module R V] [IsScalarTower ℂ R V] [Algebra ℝ R] in
private theorem hzDagger_mul_hDiracDagger_add' :
    S.hzDagger * S.hDiracDagger + S.hDiracDagger * S.hzDagger =
      (2 * p : ℂ) • (1 : R) - S.spinEuler + S.hEulerDagger := by
  rw [hzDagger_mul_hDiracDagger_add, natCast_add_self]

omit [Module ℂ V] [Module R V] [IsScalarTower ℂ R V] in
private theorem twistHDirac_mul_twistHz_add' :
    S.twistHDirac (twistJ p) * S.twistHz (twistJ p) +
        S.twistHz (twistJ p) * S.twistHDirac (twistJ p) =
      S.hEuler + (2 * p : ℂ) • (1 : R) - S.spinEuler := by
  rw [twistHDirac_mul_twistHz_add, natCast_add_self]

omit [Algebra ℝ R] [Algebra ℂ R] [Module ℂ V] [IsScalarTower ℂ R V] in
/-- The action of `R` hidden from `module`, which otherwise takes `R` for the scalars. -/
private def ract (x : R) (v : V) : V := x • v

omit [Algebra ℝ R] [Algebra ℂ R] [Module ℂ V] [IsScalarTower ℂ R V] in
private theorem smul_eq_ract (x : R) (v : V) : x • v = ract x v := rfl

omit [Algebra ℝ R] in
private theorem smul_cs (x : R) (c : ℂ) (w : V) : x • c • w = c • x • w := smul_comm x c w

omit [Module ℂ V] [IsScalarTower ℂ R V] [Algebra ℝ R] [Algebra ℂ R] in
private theorem mul_smul_R (x y : R) (w : V) : (x * y) • w = x • y • w := mul_smul x y w

omit [Module ℂ V] [IsScalarTower ℂ R V] [Algebra ℝ R] [Algebra ℂ R] in
private theorem add_smul_R (x y : R) (w : V) : (x + y) • w = x • w + y • w := add_smul x y w

omit [Module ℂ V] [IsScalarTower ℂ R V] [Algebra ℝ R] [Algebra ℂ R] in
private theorem sub_smul_R (x y : R) (w : V) : (x - y) • w = x • w - y • w := sub_smul x y w

omit [Module ℂ V] [IsScalarTower ℂ R V] [Algebra ℝ R] [Algebra ℂ R] in
private theorem neg_smul_R (x : R) (w : V) : (-x) • w = -(x • w) := neg_smul x w

omit [Algebra ℝ R] in
private theorem smul_assoc_R (c : ℂ) (x : R) (w : V) : (c • x) • w = c • x • w := smul_assoc c x w

omit [Module ℂ V] [IsScalarTower ℂ R V] [Algebra ℝ R] [Algebra ℂ R] in
private theorem one_smul_R (w : V) : (1 : R) • w = w := one_smul R w

omit [Module ℂ V] [IsScalarTower ℂ R V] [Algebra ℝ R] [Algebra ℂ R] in
private theorem zero_smul_R (w : V) : (0 : R) • w = 0 := zero_smul R w

/-- Push the annihilators `∂_z, ∂_z†, ∂_z^J, ∂_z^{†J}, 𝓔, P, Δ` and the Cartan elements
`E_z, E_z†, β` to the right through the creators `𝓔†, Q, |z|², z, z†, z^J, z^{†J}`, and sort the
creators in this order. -/
local macro "osp_nf" " [" hs:term,* "]" : tactic => do
  let S := Lean.mkIdent `S
  let R := Lean.mkIdent `R
  `(tactic| simp only [mul_smul_R (R := $R), add_smul_R (R := $R), sub_smul_R (R := $R),
    neg_smul_R (R := $R), smul_assoc_R (R := $R), one_smul_R (R := $R), zero_smul_R (R := $R),
    smul_add, smul_sub, smul_neg, smul_zero, smul_cs (R := $R), pow_two, sub_zero,
    add_zero, neg_zero, zero_add, zero_sub, neg_neg, sub_neg_eq_add,
    -- `∂_z`
    act_comm' ($S).sympQ_comm_hDirac, act_comm' ($S).sympEDagger_comm_hDirac,
    act_comm ($S).hDirac_comm_hNormSq, act_anti' ($S).hz_mul_hDirac_add,
    act_anti' ($S).hzDagger_mul_hDirac_add, act_anti ($S).hDirac_mul_twistHz_add,
    act_anti ($S).hDirac_mul_twistHzDagger_add,
    -- `∂_z†`
    act_comm' ($S).sympQ_comm_hDiracDagger, act_comm' ($S).sympEDagger_comm_hDiracDagger,
    act_comm ($S).hDiracDagger_comm_hNormSq, act_anti' ($S).hz_mul_hDiracDagger_add,
    act_anti' ($S).hzDagger_mul_hDiracDagger_add', act_anti ($S).hDiracDagger_mul_twistHz_add,
    act_anti ($S).hDiracDagger_mul_twistHzDagger_add,
    -- `∂_z^J`
    act_comm' ($S).sympQ_comm_twistHDirac, act_comm' ($S).sympEDagger_comm_twistHDirac,
    act_comm ($S).twistHDirac_comm_hNormSq, act_anti' ($S).hz_mul_twistHDirac_add,
    act_anti ($S).twistHDirac_mul_hzDagger_add, act_anti ($S).twistHDirac_mul_twistHz_add',
    act_anti ($S).twistHDirac_mul_twistHzDagger_add,
    -- `∂_z^{†J}`
    act_comm' ($S).sympQ_comm_twistHDiracDagger,
    act_comm' ($S).sympEDagger_comm_twistHDiracDagger,
    act_comm ($S).twistHDiracDagger_comm_hNormSq, act_anti ($S).twistHDiracDagger_mul_hz_add,
    act_anti' ($S).hzDagger_mul_twistHDiracDagger_add,
    act_anti ($S).twistHDiracDagger_mul_twistHz_add,
    act_anti ($S).twistHDiracDagger_mul_twistHzDagger_add,
    -- `𝓔`
    act_commute (($S).commute_sympQ ($S).wittDagger_commute_sympE).symm,
    act_comm ($S).sympE_comm_sympEDagger, act_comm ($S).sympE_comm_hNormSq,
    act_comm ($S).sympE_comm_hz, act_comm ($S).sympE_comm_hzDagger,
    act_comm ($S).sympE_comm_twistHz, act_comm ($S).sympE_comm_twistHzDagger,
    -- `P`
    act_comm ($S).wittPair_sympP_comm_sympQ,
    act_commute (($S).commute_sympP ($S).witt_commute_sympEDagger),
    act_comm' ($S).hNormSq_comm_sympP, act_comm ($S).sympP_comm_hz,
    act_comm ($S).sympP_comm_hzDagger, act_comm ($S).sympP_comm_twistHz,
    act_comm ($S).sympP_comm_twistHzDagger,
    -- `Δ`
    act_comm' ($S).sympQ_comm_laplacian, act_comm' ($S).sympEDagger_comm_laplacian,
    act_comm ($S).laplacian_comm_hNormSq, act_comm' ($S).hz_comm_laplacian,
    act_comm' ($S).hzDagger_comm_laplacian, act_comm' ($S).twistHz_comm_laplacian,
    act_comm' ($S).twistHzDagger_comm_laplacian,
    -- `E_z`
    act_comm ($S).hEuler_comm_sympQ, act_comm ($S).hEuler_comm_sympEDagger,
    act_comm ($S).hEuler_comm_hNormSq, act_comm ($S).hEuler_comm_hz,
    act_comm ($S).hEuler_comm_hzDagger, act_comm ($S).hEuler_comm_twistHz,
    act_comm ($S).hEuler_comm_twistHzDagger,
    -- `E_z†`
    act_comm ($S).hEulerDagger_comm_sympQ, act_comm ($S).hEulerDagger_comm_sympEDagger,
    act_comm ($S).hEulerDagger_comm_hNormSq, act_comm ($S).hEulerDagger_comm_hz,
    act_comm ($S).hEulerDagger_comm_hzDagger, act_comm ($S).hEulerDagger_comm_twistHz,
    act_comm ($S).hEulerDagger_comm_twistHzDagger,
    -- `β`
    act_comm ($S).spinEuler_comm_sympQ,
    act_commute (($S).commute_spinEuler ($S).witt_commute_sympEDagger
      ($S).wittDagger_commute_sympEDagger),
    act_commute (($S).commute_spinEuler ($S).witt_commute_hNormSq
      ($S).wittDagger_commute_hNormSq),
    act_comm ($S).spinEuler_comm_hz, act_comm ($S).spinEuler_comm_hzDagger,
    act_comm ($S).spinEuler_comm_twistHz, act_comm ($S).spinEuler_comm_twistHzDagger,
    -- the creators
    act_commute (($S).commute_sympQ ($S).wittDagger_commute_sympEDagger),
    act_comm' ($S).sympEDagger_comm_hNormSq, act_comm ($S).hNormSq_comm_sympQ,
    act_comm' ($S).sympEDagger_comm_hz, act_comm' ($S).sympQ_comm_hz,
    act_comm ($S).hz_comm_hNormSq,
    act_comm' ($S).sympEDagger_comm_hzDagger, act_comm' ($S).sympQ_comm_hzDagger,
    act_comm ($S).hzDagger_comm_hNormSq, act_anti' ($S).hz_mul_hzDagger_add,
    act_comm' ($S).sympEDagger_comm_twistHz, act_comm' ($S).sympQ_comm_twistHz,
    act_comm ($S).twistHz_comm_hNormSq, act_anti' ($S).hz_mul_twistHz_add,
    act_anti' ($S).hzDagger_mul_twistHz_add,
    act_comm' ($S).sympEDagger_comm_twistHzDagger, act_comm' ($S).sympQ_comm_twistHzDagger,
    act_comm ($S).twistHzDagger_comm_hNormSq, act_anti' ($S).hz_mul_twistHzDagger_add,
    act_anti' ($S).hzDagger_mul_twistHzDagger_add, act_anti' ($S).twistHz_mul_twistHzDagger_add,
    act_sq ($S).hz_mul_hz, act_sq ($S).hzDagger_mul_hzDagger, act_sq ($S).twistHz_mul_self,
    act_sq ($S).twistHzDagger_mul_self, $[$hs:term],*])

/-- Normal-order with the cell vector `F`. -/
local macro "osp_close" hF:term : tactic =>
  `(tactic| (osp_nf [($hF).hDirac, ($hF).hDiracDagger, ($hF).twistHDirac, ($hF).twistHDiracDagger,
      ($hF).sympE, ($hF).sympP, ($hF).spinEuler, ($hF).hEuler, ($hF).hEulerDagger,
      ($hF).laplacian]))

/-- Normal-order with the cell vector `F`, then compare the coefficients. -/
local macro "osp_solve" hF:term : tactic => do
  let R := Lean.mkIdent `R
  `(tactic| ((osp_close $hF) <;> (try simp only [smul_eq_ract (R := $R)]) <;> match_scalars <;>
    (try field_simp) <;> ring))

/-- **[BDeSELS16, p. 20]: `S^{r,1}_{a,b} := π[zS^{r+1}_{a−1,b}]`**:
for `F ∈ S^{r+1}_{a−1,b}`, `π[zF] = (ospWordExpr 1) F`. -/
theorem ospWord_one {a b r : ℂ} {F : V} (hF : S.IsOspCellVec (r + 1) (a - 1) b F) :
    S.ospPi a b r • (S.hz • F) = S.ospWordExpr 1 a b r • F := by
  simp only [ospPi, ospPiE, ospPiP, ospPiLap, ospWordExpr]
  osp_solve hF

/-- `S^{r,1}_{a,b}` lies in `ker Δ ∩ ker P ∩ ker 𝓔`. -/
theorem ospWordExpr_one_mem_ker {a b r : ℂ} {F : V}
    (hF : S.IsOspCellVec (r + 1) (a - 1) b F) :
    S.laplacian • (S.ospWordExpr 1 a b r • F) = 0 ∧
      S.wittPair.sympP • (S.ospWordExpr 1 a b r • F) = 0 ∧
      S.sympE • (S.ospWordExpr 1 a b r • F) = 0 := by
  simp only [ospWordExpr]
  refine ⟨?_, ?_, ?_⟩ <;> osp_solve hF

/-- **[BDeSELS16, p. 20]: `S^{r,2}_{a,b} := π[z^{†J}S^{r+1}_{a,b−1}]`**:
for `F ∈ S^{r+1}_{a,b−1}`, `π[z^{†J}F] = (ospWordExpr 2) F`. -/
theorem ospWord_two {a b r : ℂ} {F : V} (hF : S.IsOspCellVec (r + 1) a (b - 1) F) :
    S.ospPi a b r • (S.twistHzDagger (twistJ p) • F) = S.ospWordExpr 2 a b r • F := by
  simp only [ospPi, ospPiE, ospPiP, ospPiLap, ospWordExpr]
  osp_solve hF

/-- `S^{r,2}_{a,b}` lies in `ker Δ ∩ ker P ∩ ker 𝓔`. -/
theorem ospWordExpr_two_mem_ker {a b r : ℂ} {F : V}
    (hF : S.IsOspCellVec (r + 1) a (b - 1) F)
    (hA : a - b + 2 ≠ 0) :
    S.laplacian • (S.ospWordExpr 2 a b r • F) = 0 ∧
      S.wittPair.sympP • (S.ospWordExpr 2 a b r • F) = 0 ∧
      S.sympE • (S.ospWordExpr 2 a b r • F) = 0 := by
  simp only [ospWordExpr]
  refine ⟨?_, ?_, ?_⟩ <;> osp_solve hF

/-- **[BDeSELS16, p. 20]: `S^{r,3}_{a,b} := π[z†S^{r−1}_{a,b−1}]`**:
for `F ∈ S^{r−1}_{a,b−1}`, `π[z†F] = (ospWordExpr 3) F`. -/
theorem ospWord_three {a b r : ℂ} {F : V} (hF : S.IsOspCellVec (r - 1) a (b - 1) F)
    (hA : a - b + 2 ≠ 0) (hP : (p : ℂ) - r + 2 ≠ 0) :
    S.ospPi a b r • (S.hzDagger • F) = S.ospWordExpr 3 a b r • F := by
  simp only [ospPi, ospPiE, ospPiP, ospPiLap, ospWordExpr]
  osp_solve hF

/-- `S^{r,3}_{a,b}` lies in `ker Δ ∩ ker P ∩ ker 𝓔`. -/
theorem ospWordExpr_three_mem_ker {a b r : ℂ} {F : V}
    (hF : S.IsOspCellVec (r - 1) a (b - 1) F)
    (hA : a - b + 2 ≠ 0) (hP : (p : ℂ) - r + 2 ≠ 0) :
    S.laplacian • (S.ospWordExpr 3 a b r • F) = 0 ∧
      S.wittPair.sympP • (S.ospWordExpr 3 a b r • F) = 0 ∧
      S.sympE • (S.ospWordExpr 3 a b r • F) = 0 := by
  simp only [ospWordExpr]
  refine ⟨?_, ?_, ?_⟩ <;> osp_solve hF

/-- **[BDeSELS16, p. 20]: `S^{r,4}_{a,b} := π[z^JS^{r−1}_{a−1,b}]`**:
for `F ∈ S^{r−1}_{a−1,b}`, `π[z^JF] = (ospWordExpr 4) F`. -/
theorem ospWord_four {a b r : ℂ} {F : V} (hF : S.IsOspCellVec (r - 1) (a - 1) b F) :
    S.ospPi a b r • (S.twistHz (twistJ p) • F) = S.ospWordExpr 4 a b r • F := by
  simp only [ospPi, ospPiE, ospPiP, ospPiLap, ospWordExpr]
  osp_solve hF

/-- `S^{r,4}_{a,b}` lies in `ker Δ ∩ ker P ∩ ker 𝓔`. -/
theorem ospWordExpr_four_mem_ker {a b r : ℂ} {F : V}
    (hF : S.IsOspCellVec (r - 1) (a - 1) b F)
    (hP : (p : ℂ) - r + 2 ≠ 0) :
    S.laplacian • (S.ospWordExpr 4 a b r • F) = 0 ∧
      S.wittPair.sympP • (S.ospWordExpr 4 a b r • F) = 0 ∧
      S.sympE • (S.ospWordExpr 4 a b r • F) = 0 := by
  simp only [ospWordExpr]
  refine ⟨?_, ?_, ?_⟩ <;> osp_solve hF

/-- **[BDeSELS16, p. 20]: `S^{r,5}_{a,b} := π[zz†S^{r}_{a−1,b−1}]`**:
for `F ∈ S^{r}_{a−1,b−1}`, `π[zz†F] = (ospWordExpr 5) F`. -/
theorem ospWord_five {a b r : ℂ} {F : V} (hF : S.IsOspCellVec r (a - 1) (b - 1) F)
    (hA : a - b + 2 ≠ 0) (hP : (p : ℂ) - r + 2 ≠ 0) (hL : 2 * (p : ℂ) + a + b - 2 ≠ 0) :
    S.ospPi a b r • ((S.hz * S.hzDagger) • F) = S.ospWordExpr 5 a b r • F := by
  simp only [ospPi, ospPiE, ospPiP, ospPiLap, ospWordExpr]
  osp_solve hF

/-- `S^{r,5}_{a,b}` lies in `ker Δ ∩ ker P ∩ ker 𝓔`. -/
theorem ospWordExpr_five_mem_ker {a b r : ℂ} {F : V}
    (hF : S.IsOspCellVec r (a - 1) (b - 1) F)
    (hA : a - b + 2 ≠ 0) (hP : (p : ℂ) - r + 2 ≠ 0) (hL : 2 * (p : ℂ) + a + b - 2 ≠ 0) :
    S.laplacian • (S.ospWordExpr 5 a b r • F) = 0 ∧
      S.wittPair.sympP • (S.ospWordExpr 5 a b r • F) = 0 ∧
      S.sympE • (S.ospWordExpr 5 a b r • F) = 0 := by
  simp only [ospWordExpr]
  refine ⟨?_, ?_, ?_⟩ <;> osp_solve hF

/-- **[BDeSELS16, p. 20]: `S^{r,6}_{a,b} := π[z^Jz^{†J}S^{r}_{a−1,b−1}]`**:
for `F ∈ S^{r}_{a−1,b−1}`, `π[z^Jz^{†J}F] = (ospWordExpr 6) F`. -/
theorem ospWord_six {a b r : ℂ} {F : V} (hF : S.IsOspCellVec r (a - 1) (b - 1) F)
    (hA : a - b + 2 ≠ 0) (hP : (p : ℂ) - r + 2 ≠ 0) (hL : 2 * (p : ℂ) + a + b - 2 ≠ 0) :
    S.ospPi a b r • ((S.twistHz (twistJ p) * S.twistHzDagger (twistJ p)) • F) =
      S.ospWordExpr 6 a b r • F := by
  simp only [ospPi, ospPiE, ospPiP, ospPiLap, ospWordExpr]
  osp_solve hF

/-- `S^{r,6}_{a,b}` lies in `ker Δ ∩ ker P ∩ ker 𝓔`. -/
theorem ospWordExpr_six_mem_ker {a b r : ℂ} {F : V}
    (hF : S.IsOspCellVec r (a - 1) (b - 1) F)
    (hA : a - b + 2 ≠ 0) (hP : (p : ℂ) - r + 2 ≠ 0) (hL : 2 * (p : ℂ) + a + b - 2 ≠ 0) :
    S.laplacian • (S.ospWordExpr 6 a b r • F) = 0 ∧
      S.wittPair.sympP • (S.ospWordExpr 6 a b r • F) = 0 ∧
      S.sympE • (S.ospWordExpr 6 a b r • F) = 0 := by
  simp only [ospWordExpr]
  refine ⟨?_, ?_, ?_⟩ <;> osp_solve hF

/-- **[BDeSELS16, p. 20]: `S^{r,7}_{a,b} := π[zz^{†J}S^{r+2}_{a−1,b−1}]`**:
for `F ∈ S^{r+2}_{a−1,b−1}`, `π[zz^{†J}F] = (ospWordExpr 7) F`. -/
theorem ospWord_seven {a b r : ℂ} {F : V} (hF : S.IsOspCellVec (r + 2) (a - 1) (b - 1) F) :
    S.ospPi a b r • ((S.hz * S.twistHzDagger (twistJ p)) • F) = S.ospWordExpr 7 a b r • F := by
  simp only [ospPi, ospPiE, ospPiP, ospPiLap, ospWordExpr]
  osp_solve hF

/-- `S^{r,7}_{a,b}` lies in `ker Δ ∩ ker P ∩ ker 𝓔`. -/
theorem ospWordExpr_seven_mem_ker {a b r : ℂ} {F : V}
    (hF : S.IsOspCellVec (r + 2) (a - 1) (b - 1) F) :
    S.laplacian • (S.ospWordExpr 7 a b r • F) = 0 ∧
      S.wittPair.sympP • (S.ospWordExpr 7 a b r • F) = 0 ∧
      S.sympE • (S.ospWordExpr 7 a b r • F) = 0 := by
  simp only [ospWordExpr]
  refine ⟨?_, ?_, ?_⟩ <;> osp_solve hF

/-- **[BDeSELS16, p. 21]: `S^{r,8}_{a,b} := π[z^Jz†S^{r−2}_{a−1,b−1}]`**:
for `F ∈ S^{r−2}_{a−1,b−1}`, `π[z^Jz†F] = (ospWordExpr 8) F`. -/
theorem ospWord_eight {a b r : ℂ} {F : V} (hF : S.IsOspCellVec (r - 2) (a - 1) (b - 1) F)
    (hP : (p : ℂ) - r + 2 ≠ 0) (hP3 : (p : ℂ) - r + 3 ≠ 0) :
    S.ospPi a b r • ((S.twistHz (twistJ p) * S.hzDagger) • F) = S.ospWordExpr 8 a b r • F := by
  simp only [ospPi, ospPiE, ospPiP, ospPiLap, ospWordExpr]
  osp_solve hF

/-- `S^{r,8}_{a,b}` lies in `ker Δ ∩ ker P ∩ ker 𝓔`. -/
theorem ospWordExpr_eight_mem_ker {a b r : ℂ} {F : V}
    (hF : S.IsOspCellVec (r - 2) (a - 1) (b - 1) F)
    (hP : (p : ℂ) - r + 2 ≠ 0) (hP3 : (p : ℂ) - r + 3 ≠ 0) :
    S.laplacian • (S.ospWordExpr 8 a b r • F) = 0 ∧
      S.wittPair.sympP • (S.ospWordExpr 8 a b r • F) = 0 ∧
      S.sympE • (S.ospWordExpr 8 a b r • F) = 0 := by
  simp only [ospWordExpr]
  refine ⟨?_, ?_, ?_⟩ <;> osp_solve hF

/-- **[BDeSELS16, p. 21]: `S^{r,9}_{a,b} := π[zz^JS^{r}_{a−2,b}]`**:
for `F ∈ S^{r}_{a−2,b}`, `π[zz^JF] = (ospWordExpr 9) F`. -/
theorem ospWord_nine {a b r : ℂ} {F : V} (hF : S.IsOspCellVec r (a - 2) b F) :
    S.ospPi a b r • ((S.hz * S.twistHz (twistJ p)) • F) = S.ospWordExpr 9 a b r • F := by
  simp only [ospPi, ospPiE, ospPiP, ospPiLap, ospWordExpr]
  osp_solve hF

/-- `S^{r,9}_{a,b}` lies in `ker Δ ∩ ker P ∩ ker 𝓔`. -/
theorem ospWordExpr_nine_mem_ker {a b r : ℂ} {F : V}
    (hF : S.IsOspCellVec r (a - 2) b F) :
    S.laplacian • (S.ospWordExpr 9 a b r • F) = 0 ∧
      S.wittPair.sympP • (S.ospWordExpr 9 a b r • F) = 0 ∧
      S.sympE • (S.ospWordExpr 9 a b r • F) = 0 := by
  simp only [ospWordExpr]
  refine ⟨?_, ?_, ?_⟩ <;> osp_solve hF

/-- **[BDeSELS16, p. 21]: `S^{r,10}_{a,b} := π[z†z^{†J}S^{r}_{a,b−2}]`**:
for `F ∈ S^{r}_{a,b−2}`, `π[z†z^{†J}F] = (ospWordExpr 10) F`. -/
theorem ospWord_ten {a b r : ℂ} {F : V} (hF : S.IsOspCellVec r a (b - 2) F)
    (hA : a - b + 2 ≠ 0) (hA3 : a - b + 3 ≠ 0) :
    S.ospPi a b r • ((S.hzDagger * S.twistHzDagger (twistJ p)) • F) =
      S.ospWordExpr 10 a b r • F := by
  simp only [ospPi, ospPiE, ospPiP, ospPiLap, ospWordExpr]
  osp_solve hF

/-- `S^{r,10}_{a,b}` lies in `ker Δ ∩ ker P ∩ ker 𝓔`. -/
theorem ospWordExpr_ten_mem_ker {a b r : ℂ} {F : V}
    (hF : S.IsOspCellVec r a (b - 2) F)
    (hA : a - b + 2 ≠ 0) (hA3 : a - b + 3 ≠ 0) :
    S.laplacian • (S.ospWordExpr 10 a b r • F) = 0 ∧
      S.wittPair.sympP • (S.ospWordExpr 10 a b r • F) = 0 ∧
      S.sympE • (S.ospWordExpr 10 a b r • F) = 0 := by
  simp only [ospWordExpr]
  refine ⟨?_, ?_, ?_⟩ <;> osp_solve hF

/-- **[BDeSELS16, p. 21]: `S^{r,11}_{a,b} := π[zz†z^JS^{r−1}_{a−2,b−1}]`**:
for `F ∈ S^{r−1}_{a−2,b−1}`, `π[zz†z^JF] = (ospWordExpr 11) F`. -/
theorem ospWord_eleven {a b r : ℂ} {F : V} (hF : S.IsOspCellVec (r - 1) (a - 2) (b - 1) F)
    (hP : (p : ℂ) - r + 2 ≠ 0) (hL : 2 * (p : ℂ) + a + b - 2 ≠ 0) :
    S.ospPi a b r • ((S.hz * S.hzDagger * S.twistHz (twistJ p)) • F) =
      S.ospWordExpr 11 a b r • F := by
  simp only [ospPi, ospPiE, ospPiP, ospPiLap, ospWordExpr]
  osp_solve hF

/-- `S^{r,11}_{a,b}` lies in `ker Δ ∩ ker P ∩ ker 𝓔`. -/
theorem ospWordExpr_eleven_mem_ker {a b r : ℂ} {F : V}
    (hF : S.IsOspCellVec (r - 1) (a - 2) (b - 1) F)
    (hP : (p : ℂ) - r + 2 ≠ 0) (hL : 2 * (p : ℂ) + a + b - 2 ≠ 0) :
    S.laplacian • (S.ospWordExpr 11 a b r • F) = 0 ∧
      S.wittPair.sympP • (S.ospWordExpr 11 a b r • F) = 0 ∧
      S.sympE • (S.ospWordExpr 11 a b r • F) = 0 := by
  simp only [ospWordExpr]
  refine ⟨?_, ?_, ?_⟩ <;> osp_solve hF

/-- **[BDeSELS16, p. 21]: `S^{r,12}_{a,b} := π[zz†z^{†J}S^{r+1}_{a−1,b−2}]`**:
for `F ∈ S^{r+1}_{a−1,b−2}`, `π[zz†z^{†J}F] = (ospWordExpr 12) F`. -/
theorem ospWord_twelve {a b r : ℂ} {F : V} (hF : S.IsOspCellVec (r + 1) (a - 1) (b - 2) F)
    (hA : a - b + 2 ≠ 0) (hL : 2 * (p : ℂ) + a + b - 2 ≠ 0) :
    S.ospPi a b r • ((S.hz * S.hzDagger * S.twistHzDagger (twistJ p)) • F) =
      S.ospWordExpr 12 a b r • F := by
  simp only [ospPi, ospPiE, ospPiP, ospPiLap, ospWordExpr]
  osp_solve hF

/-- `S^{r,12}_{a,b}` lies in `ker Δ ∩ ker P ∩ ker 𝓔`. -/
theorem ospWordExpr_twelve_mem_ker {a b r : ℂ} {F : V}
    (hF : S.IsOspCellVec (r + 1) (a - 1) (b - 2) F)
    (hA : a - b + 2 ≠ 0) (hL : 2 * (p : ℂ) + a + b - 2 ≠ 0) :
    S.laplacian • (S.ospWordExpr 12 a b r • F) = 0 ∧
      S.wittPair.sympP • (S.ospWordExpr 12 a b r • F) = 0 ∧
      S.sympE • (S.ospWordExpr 12 a b r • F) = 0 := by
  simp only [ospWordExpr]
  refine ⟨?_, ?_, ?_⟩ <;> osp_solve hF

/-- **[BDeSELS16, p. 21]: `S^{r,13}_{a,b} := π[zz^Jz^{†J}S^{r+1}_{a−2,b−1}]`**:
for `F ∈ S^{r+1}_{a−2,b−1}`, `π[zz^Jz^{†J}F] = (ospWordExpr 13) F`. -/
theorem ospWord_thirteen {a b r : ℂ} {F : V} (hF : S.IsOspCellVec (r + 1) (a - 2) (b - 1) F)
    (hL : 2 * (p : ℂ) + a + b - 2 ≠ 0) :
    S.ospPi a b r • ((S.hz * S.twistHz (twistJ p) * S.twistHzDagger (twistJ p)) • F) =
      S.ospWordExpr 13 a b r • F := by
  simp only [ospPi, ospPiE, ospPiP, ospPiLap, ospWordExpr]
  osp_solve hF

/-- `S^{r,13}_{a,b}` lies in `ker Δ ∩ ker P ∩ ker 𝓔`. -/
theorem ospWordExpr_thirteen_mem_ker {a b r : ℂ} {F : V}
    (hF : S.IsOspCellVec (r + 1) (a - 2) (b - 1) F)
    (hL : 2 * (p : ℂ) + a + b - 2 ≠ 0) :
    S.laplacian • (S.ospWordExpr 13 a b r • F) = 0 ∧
      S.wittPair.sympP • (S.ospWordExpr 13 a b r • F) = 0 ∧
      S.sympE • (S.ospWordExpr 13 a b r • F) = 0 := by
  simp only [ospWordExpr]
  refine ⟨?_, ?_, ?_⟩ <;> osp_solve hF

set_option maxHeartbeats 400000 in
/-- **[BDeSELS16, p. 21]: `S^{r,14}_{a,b} := π[z†z^Jz^{†J}S^{r−1}_{a−1,b−2}]`**:
for `F ∈ S^{r−1}_{a−1,b−2}`, `π[z†z^Jz^{†J}F] = (ospWordExpr 14) F`. -/
theorem ospWord_fourteen {a b r : ℂ} {F : V} (hF : S.IsOspCellVec (r - 1) (a - 1) (b - 2) F)
    (hA : a - b + 2 ≠ 0) (hP : (p : ℂ) - r + 2 ≠ 0) (hL : 2 * (p : ℂ) + a + b - 2 ≠ 0) :
    S.ospPi a b r • ((S.hzDagger * S.twistHz (twistJ p) * S.twistHzDagger (twistJ p)) • F) =
      S.ospWordExpr 14 a b r • F := by
  simp only [ospPi, ospPiE, ospPiP, ospPiLap, ospWordExpr]
  osp_solve hF

set_option maxHeartbeats 400000 in
/-- `S^{r,14}_{a,b}` lies in `ker Δ ∩ ker P ∩ ker 𝓔`. -/
theorem ospWordExpr_fourteen_mem_ker {a b r : ℂ} {F : V}
    (hF : S.IsOspCellVec (r - 1) (a - 1) (b - 2) F)
    (hA : a - b + 2 ≠ 0) (hP : (p : ℂ) - r + 2 ≠ 0) (hL : 2 * (p : ℂ) + a + b - 2 ≠ 0) :
    S.laplacian • (S.ospWordExpr 14 a b r • F) = 0 ∧
      S.wittPair.sympP • (S.ospWordExpr 14 a b r • F) = 0 ∧
      S.sympE • (S.ospWordExpr 14 a b r • F) = 0 := by
  simp only [ospWordExpr]
  refine ⟨?_, ?_, ?_⟩ <;> osp_solve hF

set_option maxHeartbeats 1000000 in
/-- **[BDeSELS16, p. 21]: `S^{r,15}_{a,b} := π[zz†z^Jz^{†J}S^{r}_{a−2,b−2}]`**:
for `F ∈ S^{r}_{a−2,b−2}`, `π[zz†z^Jz^{†J}F] = (ospWordExpr 15) F`. -/
theorem ospWord_fifteen {a b r : ℂ} {F : V} (hF : S.IsOspCellVec r (a - 2) (b - 2) F)
    (hL : 2 * (p : ℂ) + a + b - 2 ≠ 0) (hL3 : 2 * (p : ℂ) + a + b - 3 ≠ 0) :
    S.ospPi a b r • ((S.hz * S.hzDagger * S.twistHz (twistJ p) * S.twistHzDagger (twistJ p)) • F) =
      S.ospWordExpr 15 a b r • F := by
  simp only [ospPi, ospPiE, ospPiP, ospPiLap, ospWordExpr, ospT11, ospOmega]
  osp_solve hF

set_option maxHeartbeats 400000 in
/-- `S^{r,15}_{a,b}` lies in `ker Δ ∩ ker P ∩ ker 𝓔`. -/
theorem ospWordExpr_fifteen_mem_ker {a b r : ℂ} {F : V}
    (hF : S.IsOspCellVec r (a - 2) (b - 2) F)
    (hL : 2 * (p : ℂ) + a + b - 2 ≠ 0) (hL3 : 2 * (p : ℂ) + a + b - 3 ≠ 0) :
    S.laplacian • (S.ospWordExpr 15 a b r • F) = 0 ∧
      S.wittPair.sympP • (S.ospWordExpr 15 a b r • F) = 0 ∧
      S.sympE • (S.ospWordExpr 15 a b r • F) = 0 := by
  simp only [ospWordExpr, ospT11, ospOmega]
  refine ⟨?_, ?_, ?_⟩ <;> osp_solve hF

/-! ## The one-letter words with the first-order projections -/

/-- **[BDeSELS16, p. 19]**: `π_{ker P}[z S^{r+1}_{a−1,b}] = z S^{r+1}_{a−1,b}`. -/
theorem ospPiPFirst_hz {a b r : ℂ} {F : V} (hF : S.IsOspCellVec (r + 1) (a - 1) b F) :
    S.ospPiPFirst r • (S.hz • F) = S.hz • F := by
  simp only [ospPiPFirst]
  osp_solve hF

/-- **[BDeSELS16, p. 19]**: `π_{ker P}[z^{†J} S^{r+1}_{a,b−1}] = z^{†J} S^{r+1}_{a,b−1}`. -/
theorem ospPiPFirst_twistHzDagger {a b r : ℂ} {F : V} (hF : S.IsOspCellVec (r + 1) a (b - 1) F) :
    S.ospPiPFirst r • (S.twistHzDagger (twistJ p) • F) = S.twistHzDagger (twistJ p) • F := by
  simp only [ospPiPFirst]
  osp_solve hF

/-- **[BDeSELS16, p. 19]**:
`π_{ker P}[z† S^{r−1}_{a,b−1}] = (z† + Qz^{†J}/(p−r+2)) S^{r−1}_{a,b−1}`. -/
theorem ospPiPFirst_hzDagger {a b r : ℂ} {F : V} (hF : S.IsOspCellVec (r - 1) a (b - 1) F) :
    S.ospPiPFirst r • (S.hzDagger • F) =
      (S.hzDagger + (p - r + 2 : ℂ)⁻¹ • (S.wittPair.sympQ * S.twistHzDagger (twistJ p))) • F := by
  simp only [ospPiPFirst]
  osp_solve hF

/-- **[BDeSELS16, p. 19]**:
`π_{ker P}[z^J S^{r−1}_{a−1,b}] = (z^J − Qz/(p−r+2)) S^{r−1}_{a−1,b}`. -/
theorem ospPiPFirst_twistHz {a b r : ℂ} {F : V} (hF : S.IsOspCellVec (r - 1) (a - 1) b F) :
    S.ospPiPFirst r • (S.twistHz (twistJ p) • F) =
      (S.twistHz (twistJ p) - (p - r + 2 : ℂ)⁻¹ • (S.wittPair.sympQ * S.hz)) • F := by
  simp only [ospPiPFirst]
  osp_solve hF

/-- **[BDeSELS16, p. 20]**: `π_{ker 𝓔}[z S^{r+1}_{a−1,b}] = z S^{r+1}_{a−1,b}`. -/
theorem ospPiEFirst_hz {a b r : ℂ} {F : V} (hF : S.IsOspCellVec (r + 1) (a - 1) b F) :
    S.ospPiEFirst a b • (S.hz • F) = S.hz • F := by
  simp only [ospPiEFirst]
  osp_solve hF

/-- **[BDeSELS16, p. 20]**:
`π_{ker 𝓔}[z^{†J} S^{r+1}_{a,b−1}] = (z^{†J} − 𝓔†z/(a−b+2)) S^{r+1}_{a,b−1}`. -/
theorem ospPiEFirst_twistHzDagger {a b r : ℂ} {F : V} (hF : S.IsOspCellVec (r + 1) a (b - 1) F) :
    S.ospPiEFirst a b • (S.twistHzDagger (twistJ p) • F) =
      (S.twistHzDagger (twistJ p) - (a - b + 2)⁻¹ • (S.sympEDagger * S.hz)) • F := by
  simp only [ospPiEFirst]
  osp_solve hF

/-- **[BDeSELS16, p. 20]**:
`π_{ker 𝓔}[z† S^{r−1}_{a,b−1}] = (z† + 𝓔†z^J/(a−b+2)) S^{r−1}_{a,b−1}`. -/
theorem ospPiEFirst_hzDagger {a b r : ℂ} {F : V} (hF : S.IsOspCellVec (r - 1) a (b - 1) F) :
    S.ospPiEFirst a b • (S.hzDagger • F) =
      (S.hzDagger + (a - b + 2)⁻¹ • (S.sympEDagger * S.twistHz (twistJ p))) • F := by
  simp only [ospPiEFirst]
  osp_solve hF

/-- **[BDeSELS16, p. 20]**: `π_{ker 𝓔}[z^J S^{r−1}_{a−1,b}] = z^J S^{r−1}_{a−1,b}`. -/
theorem ospPiEFirst_twistHz {a b r : ℂ} {F : V} (hF : S.IsOspCellVec (r - 1) (a - 1) b F) :
    S.ospPiEFirst a b • (S.twistHz (twistJ p) • F) = S.twistHz (twistJ p) • F := by
  simp only [ospPiEFirst]
  osp_solve hF

/-- **[BDeSELS16, p. 20]: `S^{r,1}_{a,b} = π_{ker 𝓔}π_{ker P}[z S^{r+1}_{a−1,b}]`** with the
first-order projections. -/
theorem ospWord_one_first {a b r : ℂ} {F : V} (hF : S.IsOspCellVec (r + 1) (a - 1) b F) :
    (S.ospPiEFirst a b * S.ospPiPFirst r) • (S.hz • F) = S.ospWordExpr 1 a b r • F := by
  simp only [ospPiEFirst, ospPiPFirst, ospWordExpr]
  osp_solve hF

/-- **[BDeSELS16, p. 20]: `S^{r,2}_{a,b} = π_{ker 𝓔}π_{ker P}[z^{†J} S^{r+1}_{a,b−1}]`** with the
first-order projections. -/
theorem ospWord_two_first {a b r : ℂ} {F : V} (hF : S.IsOspCellVec (r + 1) a (b - 1) F) :
    (S.ospPiEFirst a b * S.ospPiPFirst r) • (S.twistHzDagger (twistJ p) • F) =
      S.ospWordExpr 2 a b r • F := by
  simp only [ospPiEFirst, ospPiPFirst, ospWordExpr]
  osp_solve hF

/-- **[BDeSELS16, p. 20]: `S^{r,3}_{a,b} = π_{ker 𝓔}π_{ker P}[z† S^{r−1}_{a,b−1}]`** with the
first-order projections. -/
theorem ospWord_three_first {a b r : ℂ} {F : V} (hF : S.IsOspCellVec (r - 1) a (b - 1) F) :
    (S.ospPiEFirst a b * S.ospPiPFirst r) • (S.hzDagger • F) = S.ospWordExpr 3 a b r • F := by
  simp only [ospPiEFirst, ospPiPFirst, ospWordExpr]
  osp_solve hF

/-- **[BDeSELS16, p. 20]: `S^{r,4}_{a,b} = π_{ker 𝓔}π_{ker P}[z^J S^{r−1}_{a−1,b}]`** with the
first-order projections. -/
theorem ospWord_four_first {a b r : ℂ} {F : V} (hF : S.IsOspCellVec (r - 1) (a - 1) b F) :
    (S.ospPiEFirst a b * S.ospPiPFirst r) • (S.twistHz (twistJ p) • F) =
      S.ospWordExpr 4 a b r • F := by
  simp only [ospPiEFirst, ospPiPFirst, ospWordExpr]
  osp_solve hF

/-! ## The printed `S^{r,8}_{a,b}` and `S^{r,15}_{a,b}` -/

/-- **[BDeSELS16, p. 21] as printed**: the printed `S^{r,8}_{a,b}`, with the last term
`𝓔†Q²z^Jz/((p−r+3)(p−r+2)(a−b+2))`, equals `π[z^Jz†S^{r−2}_{a−1,b−1}]` iff `𝓔†Q²z^Jz F = 0`:
`𝓔` already kills `π_{ker P}[z^Jz†F]`, so `π_{ker 𝓔}` adds nothing. -/
theorem ospWord_eight_printed_iff {a b r : ℂ} {F : V}
    (hF : S.IsOspCellVec (r - 2) (a - 1) (b - 1) F) (hA : a - b + 2 ≠ 0)
    (hP : (p : ℂ) - r + 2 ≠ 0) (hP3 : (p : ℂ) - r + 3 ≠ 0) :
    S.ospPi a b r • ((S.twistHz (twistJ p) * S.hzDagger) • F) =
        S.ospWordExprEightPrinted a b r • F ↔
      (S.sympEDagger * S.wittPair.sympQ ^ 2 * S.twistHz (twistJ p) * S.hz) • F = 0 := by
  rw [S.ospWord_eight hF hP hP3, ospWordExprEightPrinted, add_smul, left_eq_add, smul_assoc,
    smul_eq_zero_iff_right (inv_ne_zero (mul_ne_zero (mul_ne_zero hP3 hP) hA))]

/-- **[BDeSELS16, p. 21] as printed**: the printed `S^{r,15}_{a,b}`, with the printed `ω`, equals
`π[zz†z^Jz^{†J}S^r_{a−2,b−2}]` iff `r = 0` or `|z|⁴F = 0`: the printed `ω` is short by
`4r/((2p+a+b−2)(2p+a+b−3))`. -/
theorem ospWord_fifteen_printed_iff {a b r : ℂ} {F : V}
    (hF : S.IsOspCellVec r (a - 2) (b - 2) F)
    (hL : 2 * (p : ℂ) + a + b - 2 ≠ 0) (hL3 : 2 * (p : ℂ) + a + b - 3 ≠ 0) :
    S.ospPi a b r • ((S.hz * S.hzDagger * S.twistHz (twistJ p) * S.twistHzDagger (twistJ p)) • F) =
        S.ospWordExprFifteenPrinted a b r • F ↔
      r = 0 ∨ (S.hNormSq ^ 2) • F = 0 := by
  have hω : ospOmegaPrinted p a b r - ospOmega p a b r =
      -4 * r / ((2 * p + a + b - 2) * (2 * p + a + b - 3)) := by
    simp only [ospOmegaPrinted, ospOmega]
    field_simp
    ring
  have key : S.ospWordExprFifteenPrinted a b r =
      S.ospWordExpr 15 a b r + (ospOmegaPrinted p a b r - ospOmega p a b r) • S.hNormSq ^ 2 := by
    simp only [ospWordExprFifteenPrinted, ospWordExpr, sub_smul]
    abel
  rw [S.ospWord_fifteen hF hL hL3, key, add_smul, left_eq_add, smul_assoc, smul_eq_zero, hω,
    div_eq_zero_iff, mul_eq_zero, mul_eq_zero, neg_eq_zero]
  simp only [OfNat.ofNat_ne_zero, false_or, hL, hL3, or_false]

/-! ## The weights of the components

Each component `(ospWordExpr α) F` of `F ∈ S^{r'}_{a',b'}` has the bidegree `(a, b)` and the spin
degree `r` of its target. -/

/-- `(ospWordExpr 1) F` has bidegree `(a, b)` and spin degree `r`. -/
theorem ospWordExpr_one_cartan {a b r : ℂ} {F : V}
    (hF : S.IsOspCellVec (r + 1) (a - 1) b F) :
    S.hEuler • (S.ospWordExpr 1 a b r • F) = a • (S.ospWordExpr 1 a b r • F) ∧
      S.hEulerDagger • (S.ospWordExpr 1 a b r • F) = b • (S.ospWordExpr 1 a b r • F) ∧
      S.spinEuler • (S.ospWordExpr 1 a b r • F) = r • (S.ospWordExpr 1 a b r • F) := by
  simp only [ospWordExpr]
  refine ⟨?_, ?_, ?_⟩ <;> osp_solve hF

/-- `(ospWordExpr 2) F` has bidegree `(a, b)` and spin degree `r`. -/
theorem ospWordExpr_two_cartan {a b r : ℂ} {F : V}
    (hF : S.IsOspCellVec (r + 1) a (b - 1) F) :
    S.hEuler • (S.ospWordExpr 2 a b r • F) = a • (S.ospWordExpr 2 a b r • F) ∧
      S.hEulerDagger • (S.ospWordExpr 2 a b r • F) = b • (S.ospWordExpr 2 a b r • F) ∧
      S.spinEuler • (S.ospWordExpr 2 a b r • F) = r • (S.ospWordExpr 2 a b r • F) := by
  simp only [ospWordExpr]
  refine ⟨?_, ?_, ?_⟩ <;> osp_solve hF

/-- `(ospWordExpr 3) F` has bidegree `(a, b)` and spin degree `r`. -/
theorem ospWordExpr_three_cartan {a b r : ℂ} {F : V}
    (hF : S.IsOspCellVec (r - 1) a (b - 1) F) :
    S.hEuler • (S.ospWordExpr 3 a b r • F) = a • (S.ospWordExpr 3 a b r • F) ∧
      S.hEulerDagger • (S.ospWordExpr 3 a b r • F) = b • (S.ospWordExpr 3 a b r • F) ∧
      S.spinEuler • (S.ospWordExpr 3 a b r • F) = r • (S.ospWordExpr 3 a b r • F) := by
  simp only [ospWordExpr]
  refine ⟨?_, ?_, ?_⟩ <;> osp_solve hF

/-- `(ospWordExpr 4) F` has bidegree `(a, b)` and spin degree `r`. -/
theorem ospWordExpr_four_cartan {a b r : ℂ} {F : V}
    (hF : S.IsOspCellVec (r - 1) (a - 1) b F) :
    S.hEuler • (S.ospWordExpr 4 a b r • F) = a • (S.ospWordExpr 4 a b r • F) ∧
      S.hEulerDagger • (S.ospWordExpr 4 a b r • F) = b • (S.ospWordExpr 4 a b r • F) ∧
      S.spinEuler • (S.ospWordExpr 4 a b r • F) = r • (S.ospWordExpr 4 a b r • F) := by
  simp only [ospWordExpr]
  refine ⟨?_, ?_, ?_⟩ <;> osp_solve hF

/-- `(ospWordExpr 5) F` has bidegree `(a, b)` and spin degree `r`. -/
theorem ospWordExpr_five_cartan {a b r : ℂ} {F : V}
    (hF : S.IsOspCellVec r (a - 1) (b - 1) F) :
    S.hEuler • (S.ospWordExpr 5 a b r • F) = a • (S.ospWordExpr 5 a b r • F) ∧
      S.hEulerDagger • (S.ospWordExpr 5 a b r • F) = b • (S.ospWordExpr 5 a b r • F) ∧
      S.spinEuler • (S.ospWordExpr 5 a b r • F) = r • (S.ospWordExpr 5 a b r • F) := by
  simp only [ospWordExpr]
  refine ⟨?_, ?_, ?_⟩ <;> osp_solve hF

/-- `(ospWordExpr 6) F` has bidegree `(a, b)` and spin degree `r`. -/
theorem ospWordExpr_six_cartan {a b r : ℂ} {F : V}
    (hF : S.IsOspCellVec r (a - 1) (b - 1) F) :
    S.hEuler • (S.ospWordExpr 6 a b r • F) = a • (S.ospWordExpr 6 a b r • F) ∧
      S.hEulerDagger • (S.ospWordExpr 6 a b r • F) = b • (S.ospWordExpr 6 a b r • F) ∧
      S.spinEuler • (S.ospWordExpr 6 a b r • F) = r • (S.ospWordExpr 6 a b r • F) := by
  simp only [ospWordExpr]
  refine ⟨?_, ?_, ?_⟩ <;> osp_solve hF

/-- `(ospWordExpr 7) F` has bidegree `(a, b)` and spin degree `r`. -/
theorem ospWordExpr_seven_cartan {a b r : ℂ} {F : V}
    (hF : S.IsOspCellVec (r + 2) (a - 1) (b - 1) F) :
    S.hEuler • (S.ospWordExpr 7 a b r • F) = a • (S.ospWordExpr 7 a b r • F) ∧
      S.hEulerDagger • (S.ospWordExpr 7 a b r • F) = b • (S.ospWordExpr 7 a b r • F) ∧
      S.spinEuler • (S.ospWordExpr 7 a b r • F) = r • (S.ospWordExpr 7 a b r • F) := by
  simp only [ospWordExpr]
  refine ⟨?_, ?_, ?_⟩ <;> osp_solve hF

/-- `(ospWordExpr 8) F` has bidegree `(a, b)` and spin degree `r`. -/
theorem ospWordExpr_eight_cartan {a b r : ℂ} {F : V}
    (hF : S.IsOspCellVec (r - 2) (a - 1) (b - 1) F) :
    S.hEuler • (S.ospWordExpr 8 a b r • F) = a • (S.ospWordExpr 8 a b r • F) ∧
      S.hEulerDagger • (S.ospWordExpr 8 a b r • F) = b • (S.ospWordExpr 8 a b r • F) ∧
      S.spinEuler • (S.ospWordExpr 8 a b r • F) = r • (S.ospWordExpr 8 a b r • F) := by
  simp only [ospWordExpr]
  refine ⟨?_, ?_, ?_⟩ <;> osp_solve hF

/-- `(ospWordExpr 9) F` has bidegree `(a, b)` and spin degree `r`. -/
theorem ospWordExpr_nine_cartan {a b r : ℂ} {F : V}
    (hF : S.IsOspCellVec r (a - 2) b F) :
    S.hEuler • (S.ospWordExpr 9 a b r • F) = a • (S.ospWordExpr 9 a b r • F) ∧
      S.hEulerDagger • (S.ospWordExpr 9 a b r • F) = b • (S.ospWordExpr 9 a b r • F) ∧
      S.spinEuler • (S.ospWordExpr 9 a b r • F) = r • (S.ospWordExpr 9 a b r • F) := by
  simp only [ospWordExpr]
  refine ⟨?_, ?_, ?_⟩ <;> osp_solve hF

/-- `(ospWordExpr 10) F` has bidegree `(a, b)` and spin degree `r`. -/
theorem ospWordExpr_ten_cartan {a b r : ℂ} {F : V}
    (hF : S.IsOspCellVec r a (b - 2) F) :
    S.hEuler • (S.ospWordExpr 10 a b r • F) = a • (S.ospWordExpr 10 a b r • F) ∧
      S.hEulerDagger • (S.ospWordExpr 10 a b r • F) = b • (S.ospWordExpr 10 a b r • F) ∧
      S.spinEuler • (S.ospWordExpr 10 a b r • F) = r • (S.ospWordExpr 10 a b r • F) := by
  simp only [ospWordExpr]
  refine ⟨?_, ?_, ?_⟩ <;> osp_solve hF

/-- `(ospWordExpr 11) F` has bidegree `(a, b)` and spin degree `r`. -/
theorem ospWordExpr_eleven_cartan {a b r : ℂ} {F : V}
    (hF : S.IsOspCellVec (r - 1) (a - 2) (b - 1) F) :
    S.hEuler • (S.ospWordExpr 11 a b r • F) = a • (S.ospWordExpr 11 a b r • F) ∧
      S.hEulerDagger • (S.ospWordExpr 11 a b r • F) = b • (S.ospWordExpr 11 a b r • F) ∧
      S.spinEuler • (S.ospWordExpr 11 a b r • F) = r • (S.ospWordExpr 11 a b r • F) := by
  simp only [ospWordExpr]
  refine ⟨?_, ?_, ?_⟩ <;> osp_solve hF

/-- `(ospWordExpr 12) F` has bidegree `(a, b)` and spin degree `r`. -/
theorem ospWordExpr_twelve_cartan {a b r : ℂ} {F : V}
    (hF : S.IsOspCellVec (r + 1) (a - 1) (b - 2) F) :
    S.hEuler • (S.ospWordExpr 12 a b r • F) = a • (S.ospWordExpr 12 a b r • F) ∧
      S.hEulerDagger • (S.ospWordExpr 12 a b r • F) = b • (S.ospWordExpr 12 a b r • F) ∧
      S.spinEuler • (S.ospWordExpr 12 a b r • F) = r • (S.ospWordExpr 12 a b r • F) := by
  simp only [ospWordExpr]
  refine ⟨?_, ?_, ?_⟩ <;> osp_solve hF

/-- `(ospWordExpr 13) F` has bidegree `(a, b)` and spin degree `r`. -/
theorem ospWordExpr_thirteen_cartan {a b r : ℂ} {F : V}
    (hF : S.IsOspCellVec (r + 1) (a - 2) (b - 1) F) :
    S.hEuler • (S.ospWordExpr 13 a b r • F) = a • (S.ospWordExpr 13 a b r • F) ∧
      S.hEulerDagger • (S.ospWordExpr 13 a b r • F) = b • (S.ospWordExpr 13 a b r • F) ∧
      S.spinEuler • (S.ospWordExpr 13 a b r • F) = r • (S.ospWordExpr 13 a b r • F) := by
  simp only [ospWordExpr]
  refine ⟨?_, ?_, ?_⟩ <;> osp_solve hF

set_option maxHeartbeats 1000000 in
/-- `(ospWordExpr 14) F` has bidegree `(a, b)` and spin degree `r`. -/
theorem ospWordExpr_fourteen_cartan {a b r : ℂ} {F : V}
    (hF : S.IsOspCellVec (r - 1) (a - 1) (b - 2) F) :
    S.hEuler • (S.ospWordExpr 14 a b r • F) = a • (S.ospWordExpr 14 a b r • F) ∧
      S.hEulerDagger • (S.ospWordExpr 14 a b r • F) = b • (S.ospWordExpr 14 a b r • F) ∧
      S.spinEuler • (S.ospWordExpr 14 a b r • F) = r • (S.ospWordExpr 14 a b r • F) := by
  simp only [ospWordExpr]
  refine ⟨?_, ?_, ?_⟩ <;> osp_solve hF

/-- `(ospWordExpr 15) F` has bidegree `(a, b)` and spin degree `r`. -/
theorem ospWordExpr_fifteen_cartan {a b r : ℂ} {F : V}
    (hF : S.IsOspCellVec r (a - 2) (b - 2) F) :
    S.hEuler • (S.ospWordExpr 15 a b r • F) = a • (S.ospWordExpr 15 a b r • F) ∧
      S.hEulerDagger • (S.ospWordExpr 15 a b r • F) = b • (S.ospWordExpr 15 a b r • F) ∧
      S.spinEuler • (S.ospWordExpr 15 a b r • F) = r • (S.ospWordExpr 15 a b r • F) := by
  simp only [ospWordExpr, ospT11]
  refine ⟨?_, ?_, ?_⟩ <;> osp_solve hF

/-! ## The two components with the same source

The words `zz†` and `z^J z^{†J}` of `S^{r,5}_{a,b}`, `S^{r,6}_{a,b}` both start from
`S^r_{a−1,b−1}`. Their adjoints `∂_z†∂_z`, `∂_z^{†J}∂_z^J` bring the components back to the source
as multiples of it ([BDeSELS18, §5]): a `2 × 2` matrix, symmetric, with determinant
`(a − b)(p − r)(a + b + 2p)(a + r − 1)(b + 2p − r)(b + r − 2)(a + 2p − r + 1)` over
`(a − b + 2)(p − r + 2)(a + b + 2p − 2)`. -/

/-- The denominator `(a − b + 2)(p − r + 2)(2p + a + b − 2)` of the matrix. -/
def ospGramDen (p : ℕ) (a b r : ℂ) : ℂ := (a - b + 2) * (p - r + 2) * (2 * p + a + b - 2)

/-- `∂_z†∂_z S^{r,5}_{a,b} = ospGram55 · S`. -/
def ospGram55 (p : ℕ) (a b r : ℂ) : ℂ :=
  (a + r - 1) * (
    a^2*b*(p : ℂ) - a^2*b*r + a^2*b + 2*a^2*(p : ℂ)^2 - 3*a^2*(p : ℂ)*r + 2*a^2*(p : ℂ) +
    a^2*r^2 - a^2*r - 2*a^2 + 2*a*b*(p : ℂ)^2 - 2*a*b*(p : ℂ)*r + 2*a*b*(p : ℂ) + 4*a*(p : ℂ)^3
    - 6*a*(p : ℂ)^2*r + 4*a*(p : ℂ)^2 + 2*a*(p : ℂ)*r^2 - 2*a*(p : ℂ)*r - 4*a*(p : ℂ) - b^3*(p :
    ℂ) + b^3*r - b^3 - 4*b^2*(p : ℂ)^2 + 5*b^2*(p : ℂ)*r - 2*b^2*(p : ℂ) - b^2*r^2 - b^2*r +
    2*b^2 - 4*b*(p : ℂ)^3 + 6*b*(p : ℂ)^2*r + 2*b*(p : ℂ)^2 - 2*b*(p : ℂ)*r^2 - 6*b*(p : ℂ)*r +
    6*b*(p : ℂ) + 2*b*r^2 - 2*b*r + 4*(p : ℂ)^3 - 6*(p : ℂ)^2*r + 2*(p : ℂ)^2 + 2*(p : ℂ)*r^2 -
    2*(p : ℂ)*r) / ospGramDen p a b r

/-- `∂_z†∂_z S^{r,6}_{a,b} = ospGram56 · S = ∂_z^{†J}∂_z^J S^{r,5}_{a,b}`. -/
def ospGram56 (p : ℕ) (a b r : ℂ) : ℂ :=
  -((a + r - 1) * (
    -a^2*b - a^2*r + 2*a^2 - 2*a*b*(p : ℂ) + 2*a*(p : ℂ)^2 - 6*a*(p : ℂ)*r + 8*a*(p : ℂ) +
    2*a*r^2 - 4*a*r + b^3 + 4*b^2*(p : ℂ) - b^2*r - 2*b^2 + 4*b*(p : ℂ)^2 - 2*b*(p : ℂ)*r -
    6*b*(p : ℂ) + 2*b*r + 4*(p : ℂ)^3 - 6*(p : ℂ)^2*r + 2*(p : ℂ)^2 + 2*(p : ℂ)*r^2 - 2*(p :
    ℂ)*r)) / ospGramDen p a b r

/-- `∂_z^{†J}∂_z^J S^{r,6}_{a,b} = ospGram66 · S`. -/
def ospGram66 (p : ℕ) (a b r : ℂ) : ℂ :=
  (a^3*b*(p : ℂ) - a^3*b*r + a^3*b + a^3*(p : ℂ)*r - 2*a^3*(p : ℂ) - a^3*r^2 + 3*a^3*r - 2*a^3
    + 4*a^2*b*(p : ℂ)^2 - 5*a^2*b*(p : ℂ)*r + 5*a^2*b*(p : ℂ) + a^2*b*r^2 - 2*a^2*b*r - a^2*b +
    4*a^2*(p : ℂ)^2*r - 8*a^2*(p : ℂ)^2 - 5*a^2*(p : ℂ)*r^2 + 15*a^2*(p : ℂ)*r - 10*a^2*(p : ℂ)
    + a^2*r^3 - 4*a^2*r^2 + 3*a^2*r + 2*a^2 - a*b^3*(p : ℂ) + a*b^3*r - a*b^3 - 2*a*b^2*(p :
    ℂ)^2 + a*b^2*(p : ℂ)*r + 2*a*b^2*(p : ℂ) + a*b^2*r^2 - 5*a*b^2*r + 2*a*b^2 + 4*a*b*(p : ℂ)^3
    - 8*a*b*(p : ℂ)^2*r + 12*a*b*(p : ℂ)^2 + 4*a*b*(p : ℂ)*r^2 - 10*a*b*(p : ℂ)*r - 4*a*b*(p :
    ℂ) - 2*a*b*r^2 + 6*a*b*r + 4*a*(p : ℂ)^3*r - 8*a*(p : ℂ)^3 - 6*a*(p : ℂ)^2*r^2 + 20*a*(p :
    ℂ)^2*r - 14*a*(p : ℂ)^2 + 2*a*(p : ℂ)*r^3 - 10*a*(p : ℂ)*r^2 + 4*a*(p : ℂ)*r + 12*a*(p : ℂ)
    + 4*a*r^2 - 8*a*r - 2*b^3*(p : ℂ)^2 + 3*b^3*(p : ℂ)*r - 3*b^3*(p : ℂ) - b^3*r^2 + 2*b^3*r +
    b^3 - 4*b^2*(p : ℂ)^3 + 4*b^2*(p : ℂ)^2*r + 2*b^2*(p : ℂ)^2 + b^2*(p : ℂ)*r^2 - 11*b^2*(p :
    ℂ)*r + 14*b^2*(p : ℂ) - b^2*r^3 + 6*b^2*r^2 - 9*b^2*r - 2*b^2 - 4*b*(p : ℂ)^3*r + 12*b*(p :
    ℂ)^3 + 6*b*(p : ℂ)^2*r^2 - 20*b*(p : ℂ)^2*r + 10*b*(p : ℂ)^2 - 2*b*(p : ℂ)*r^3 + 4*b*(p :
    ℂ)*r^2 + 4*b*(p : ℂ)*r - 14*b*(p : ℂ) + 2*b*r^3 - 8*b*r^2 + 10*b*r + 4*(p : ℂ)^3*r - 4*(p :
    ℂ)^3 - 6*(p : ℂ)^2*r^2 + 8*(p : ℂ)^2*r - 2*(p : ℂ)^2 + 2*(p : ℂ)*r^3 - 4*(p : ℂ)*r^2 + 2*(p
    : ℂ)*r) / ospGramDen p a b r

/-- `∂_z†∂_z (ospWordExpr 5) F = ospGram55 · F` for `F ∈ S^r_{a−1,b−1}`. -/
theorem hDiracDagger_hDirac_ospWordExpr_five {a b r : ℂ} {F : V}
    (hF : S.IsOspCellVec r (a - 1) (b - 1) F) (hA : a - b + 2 ≠ 0) (hP : (p : ℂ) - r + 2 ≠ 0)
    (hL : 2 * (p : ℂ) + a + b - 2 ≠ 0) :
    (S.hDiracDagger * S.hDirac) • (S.ospWordExpr 5 a b r • F) = ospGram55 p a b r • F := by
  simp only [ospWordExpr, ospGram55, ospGramDen]
  osp_solve hF

/-- `∂_z†∂_z (ospWordExpr 6) F = ospGram56 · F` for `F ∈ S^r_{a−1,b−1}`. -/
theorem hDiracDagger_hDirac_ospWordExpr_six {a b r : ℂ} {F : V}
    (hF : S.IsOspCellVec r (a - 1) (b - 1) F) (hA : a - b + 2 ≠ 0) (hP : (p : ℂ) - r + 2 ≠ 0)
    (hL : 2 * (p : ℂ) + a + b - 2 ≠ 0) :
    (S.hDiracDagger * S.hDirac) • (S.ospWordExpr 6 a b r • F) = ospGram56 p a b r • F := by
  simp only [ospWordExpr, ospGram56, ospGramDen]
  osp_solve hF

/-- `∂_z^{†J}∂_z^J (ospWordExpr 5) F = ospGram56 · F` for `F ∈ S^r_{a−1,b−1}`. -/
theorem twistHDiracDagger_twistHDirac_ospWordExpr_five {a b r : ℂ} {F : V}
    (hF : S.IsOspCellVec r (a - 1) (b - 1) F) (hA : a - b + 2 ≠ 0) (hP : (p : ℂ) - r + 2 ≠ 0)
    (hL : 2 * (p : ℂ) + a + b - 2 ≠ 0) :
    (S.twistHDiracDagger (twistJ p) * S.twistHDirac (twistJ p)) • (S.ospWordExpr 5 a b r • F) =
      ospGram56 p a b r • F := by
  simp only [ospWordExpr, ospGram56, ospGramDen]
  osp_solve hF

/-- `∂_z^{†J}∂_z^J (ospWordExpr 6) F = ospGram66 · F` for `F ∈ S^r_{a−1,b−1}`. -/
theorem twistHDiracDagger_twistHDirac_ospWordExpr_six {a b r : ℂ} {F : V}
    (hF : S.IsOspCellVec r (a - 1) (b - 1) F) (hA : a - b + 2 ≠ 0) (hP : (p : ℂ) - r + 2 ≠ 0)
    (hL : 2 * (p : ℂ) + a + b - 2 ≠ 0) :
    (S.twistHDiracDagger (twistJ p) * S.twistHDirac (twistJ p)) • (S.ospWordExpr 6 a b r • F) =
      ospGram66 p a b r • F := by
  simp only [ospWordExpr, ospGram66, ospGramDen]
  osp_solve hF

/-- **The determinant of the matrix of the two components with the same source**. -/
theorem ospGram_det {a b r : ℂ} (hA : a - b + 2 ≠ 0) (hP : (p : ℂ) - r + 2 ≠ 0)
    (hL : 2 * (p : ℂ) + a + b - 2 ≠ 0) :
    ospGram55 p a b r * ospGram66 p a b r - ospGram56 p a b r ^ 2 =
      (a - b) * (p - r) * (a + b + 2 * p) * (a + r - 1) * (b + 2 * p - r) * (b + r - 2) *
        (a + 2 * p - r + 1) / ospGramDen p a b r := by
  have hD : ospGramDen p a b r ≠ 0 := mul_ne_zero (mul_ne_zero hA hP) hL
  have key : ∀ x y z D : ℂ, D ≠ 0 → x / D * (y / D) - (z / D) ^ 2 = (x * y - z ^ 2) / D ^ 2 :=
    fun x y z D hD => by field_simp
  simp only [ospGram55, ospGram56, ospGram66]
  rw [key _ _ _ _ hD, div_eq_div_iff (pow_ne_zero 2 hD) hD]
  simp only [ospGramDen]
  ring

end Module

/-! ## The example `(9)–(10)` -/

section Vacuum

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [Module R V] [IsScalarTower ℂ R V] {n : ℕ}
  (T : DiracWeylSystem R (n + n))

omit [Module ℂ V] [IsScalarTower ℂ R V] [Algebra ℝ R] in
private theorem witt_wittDagger_act (j k : Fin n) (v : V) :
    T.witt j • T.wittDagger k • v = (if j = k then v else 0) - T.wittDagger k • T.witt j • v := by
  rw [act_anti (T.witt_mul_wittDagger_add j k)]
  split_ifs <;> simp

omit [Module ℂ V] [IsScalarTower ℂ R V] [Algebra ℝ R] in
private theorem witt_zCoord_act (j k : Fin n) (v : V) :
    T.witt j • T.zCoord k • v = T.zCoord k • T.witt j • v := by
  rw [← mul_smul, T.witt_commute_zCoord, mul_smul]

omit [Module ℂ V] [IsScalarTower ℂ R V] [Algebra ℝ R] in
private theorem wittDagger_zCoord_act (j k : Fin n) (v : V) :
    T.wittDagger j • T.zCoord k • v = T.zCoord k • T.wittDagger j • v := by
  rw [← mul_smul, T.wittDagger_commute_zCoord, mul_smul]

omit [Module ℂ V] [IsScalarTower ℂ R V] [Algebra ℝ R] in
private theorem dz_wittDagger_act (j k : Fin n) (v : V) :
    T.dz j • T.wittDagger k • v = T.wittDagger k • T.dz j • v := by
  rw [← mul_smul, ← T.wittDagger_commute_dz, mul_smul]

omit [Module ℂ V] [IsScalarTower ℂ R V] [Algebra ℝ R] in
private theorem dzc_wittDagger_act (j k : Fin n) (v : V) :
    T.dzc j • T.wittDagger k • v = T.wittDagger k • T.dzc j • v := by
  rw [← mul_smul, ← T.wittDagger_commute_dzc, mul_smul]

omit [Module ℂ V] [IsScalarTower ℂ R V] [Algebra ℝ R] in
private theorem dz_zCoord_act (j k : Fin n) (v : V) :
    T.dz j • T.zCoord k • v = T.zCoord k • T.dz j • v + (if j = k then v else 0) := by
  rw [← mul_smul, T.dz_mul_zCoord, add_smul, mul_smul]
  split_ifs <;> simp

omit [Module ℂ V] [IsScalarTower ℂ R V] [Algebra ℝ R] in
private theorem dzc_zCoord_act (j k : Fin n) (v : V) :
    T.dzc j • T.zCoord k • v = T.zCoord k • T.dzc j • v := by
  rw [← mul_smul, T.dzc_mul_zCoord, mul_smul]

omit [Module ℂ V] [IsScalarTower ℂ R V] [Algebra ℝ R] in
private theorem wittDagger_wittDagger_act {j k : Fin n} (_h : k < j) (v : V) :
    T.wittDagger j • T.wittDagger k • v = -(T.wittDagger k • T.wittDagger j • v) := by
  rw [act_anti (T.wittDagger_anticomm j k), zero_smul, zero_sub]

omit [Module ℂ V] [IsScalarTower ℂ R V] [Algebra ℝ R] in
private theorem wittDagger_self_act (j : Fin n) (v : V) :
    T.wittDagger j • T.wittDagger j • v = 0 := by
  rw [← mul_smul, self_add_self_eq_zero (T.wittDagger_anticomm j j), zero_smul]

omit [Algebra ℝ R] in
private theorem dz_vac {I : V} (hD : ∀ i, T.D i • I = 0) (j : Fin n) : T.dz j • I = 0 := by
  rw [dz, smul_assoc, sub_smul, smul_assoc, hD, hD, smul_zero, sub_zero, smul_zero]

omit [Algebra ℝ R] in
private theorem dzc_vac {I : V} (hD : ∀ i, T.D i • I = 0) (j : Fin n) : T.dzc j • I = 0 := by
  rw [dzc, smul_assoc, add_smul, smul_assoc, hD, hD, smul_zero, add_zero, smul_zero]

end Vacuum

/-- Expand the operators over the Witt basis of `ℝ⁸`, push `𝔣ⱼ`, `∂_{zⱼ}`, `∂_{z̄ⱼ}` to the
vacuum and order the `𝔣ⱼ†`. -/
local macro "vac_nf" " [" hs:term,* "]" : tactic => do
  let R := Lean.mkIdent `R
  let T := Lean.mkIdent `T
  `(tactic| simp (config := { decide := true }) only [Fin.sum_univ_add, Fin.sum_univ_two,
    Finset.sum_smul, mul_smul_R (R := $R), add_smul_R (R := $R), sub_smul_R (R := $R),
    neg_smul_R (R := $R), smul_assoc_R (R := $R), one_smul_R (R := $R), zero_smul_R (R := $R),
    smul_add, smul_sub, smul_neg, smul_zero, smul_cs (R := $R), sub_zero, add_zero, neg_zero,
    zero_add, zero_sub, neg_neg, sub_neg_eq_add, ite_true, ite_false,
    witt_wittDagger_act ($T), witt_zCoord_act ($T), wittDagger_zCoord_act ($T),
    dz_wittDagger_act ($T), dzc_wittDagger_act ($T), dz_zCoord_act ($T), dzc_zCoord_act ($T),
    wittDagger_wittDagger_act ($T), wittDagger_self_act ($T), $[$hs:term],*])

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [Module R V] [IsScalarTower ℂ R V]
  (T : DiracWeylSystem R (2 + 2 + (2 + 2)))

/-- The paper's index `1` (`ℝ⁸`, complex indices `1, …, 4`). -/
local notation "ι₁" => Fin.castAdd 2 (0 : Fin 2)
/-- The paper's index `2`. -/
local notation "ι₂" => Fin.natAdd 2 (0 : Fin 2)
/-- The paper's index `3`. -/
local notation "ι₃" => Fin.castAdd 2 (1 : Fin 2)
/-- The paper's index `4`. -/
local notation "ι₄" => Fin.natAdd 2 (1 : Fin 2)

/-- **[BDeSELS16, p. 19, (10)]**: for `p = 2` and a vacuum `I` (`𝔣ⱼI = 0`),
`z₂𝔣₁†I = ½(z₁𝔣₂† + z₂𝔣₁†)I + z·¼(−𝔣₁†𝔣₂† + 𝔣₃†𝔣₄†)I + (z^J − ½zQ)(⅙I)`. Every term is odd in the
Witt basis, so the identity reads the same in the library's basis (the negative of the paper's). The
printed `(10)` drops the `I` after `½(z₁𝔣₂† + z₂𝔣₁†)`. -/
theorem example_ten {I : V} (hI : ∀ j, T.witt j • I = 0) :
    (T.zCoord ι₂ * T.wittDagger ι₁) • I =
      (1 / 2 : ℂ) • ((T.zCoord ι₁ * T.wittDagger ι₂ + T.zCoord ι₂ * T.wittDagger ι₁) • I) +
        T.hz • ((1 / 4 : ℂ) •
          ((-(T.wittDagger ι₁ * T.wittDagger ι₂) + T.wittDagger ι₃ * T.wittDagger ι₄) • I)) +
        (T.twistHz (twistJ 2) - (1 / 2 : ℂ) • (T.hz * T.wittPair.sympQ)) • ((1 / 6 : ℂ) • I) := by
  rw [twistHz_twistJ, sympQ_eq, hz]
  vac_nf [hI]
  simp only [smul_eq_ract (R := R)]
  module

/-- **[BDeSELS16, p. 19]**: `S¹_{1,0} = ½(z₁𝔣₂† + z₂𝔣₁†)I` is `osp(4|2)`-monogenic, of bidegree
`(1, 0)` and spinor degree `1`, for a constant vacuum `I`. -/
theorem example_ten_isOspCellVec_one {I : V} (hI : ∀ j, T.witt j • I = 0)
    (hD : ∀ i, T.D i • I = 0) :
    T.IsOspCellVec 1 1 0
      ((1 / 2 : ℂ) • ((T.zCoord ι₁ * T.wittDagger ι₂ + T.zCoord ι₂ * T.wittDagger ι₁) • I)) := by
  constructor <;>
    simp only [hDirac, hDiracDagger, twistHDirac_twistJ, twistHDiracDagger_twistJ, sympE, sympP_eq,
      spinEuler, hEuler, hEulerDagger] <;>
    vac_nf [hI, dz_vac T hD, dzc_vac T hD] <;>
    (try simp only [smul_eq_ract (R := R)]) <;>
    module

/-- **[BDeSELS16, p. 19]**: `S²_{0,0} ∋ (−𝔣₁†𝔣₂† + 𝔣₃†𝔣₄†)I`: it is `osp(4|2)`-monogenic (in
particular in `ker P`), of bidegree `(0, 0)` and spinor degree `2`. -/
theorem example_ten_isOspCellVec_two {I : V} (hI : ∀ j, T.witt j • I = 0)
    (hD : ∀ i, T.D i • I = 0) :
    T.IsOspCellVec 2 0 0
      ((-(T.wittDagger ι₁ * T.wittDagger ι₂) + T.wittDagger ι₃ * T.wittDagger ι₄) • I) := by
  constructor <;>
    simp only [hDirac, hDiracDagger, twistHDirac_twistJ, twistHDiracDagger_twistJ, sympE, sympP_eq,
      spinEuler, hEuler, hEulerDagger] <;>
    vac_nf [hI, dz_vac T hD, dzc_vac T hD] <;>
    (try simp only [smul_eq_ract (R := R)]) <;>
    module

/-- **[BDeSELS16, p. 19]**: the constant vacuum spans `S⁰_{0,0}`. -/
theorem example_ten_isOspCellVec_zero {I : V} (hI : ∀ j, T.witt j • I = 0)
    (hD : ∀ i, T.D i • I = 0) :
    T.IsOspCellVec 0 0 0 I := by
  constructor <;>
    simp only [hDirac, hDiracDagger, twistHDirac_twistJ, twistHDiracDagger_twistJ, sympE, sympP_eq,
      spinEuler, hEuler, hEulerDagger] <;>
    vac_nf [hI, dz_vac T hD, dzc_vac T hD] <;>
    simp only [zero_smul]

/-- **[BDeSELS16, p. 19], the claim "`P_{1,0} ∈ ker P` determines `A = −½`"**: in the model
`P((z^J + AzQ)I) = 0` for every `A`, since `zI = 0`. -/
theorem example_nine_sympP {I : V} (hI : ∀ j, T.witt j • I = 0) (A : ℂ) :
    T.wittPair.sympP • ((T.twistHz (twistJ 2) + A • (T.hz * T.wittPair.sympQ)) • I) = 0 := by
  rw [twistHz_twistJ, sympQ_eq, hz, sympP_eq]
  vac_nf [hI]

/-- **[BDeSELS16, p. 19, (9)]: what determines `A = −½`**: for every `A`,
`z₂𝔣₁†I = S¹_{1,0} + zS²_A + (z^J + AzQ)(⅙I)` with `S²_A = ¼(−𝔣₁†𝔣₂† + 𝔣₃†𝔣₄†)I − (2A+1)/12·QI`,
and `S²_A ∈ ker P` iff `A = −½` (for `I ≠ 0`). -/
theorem example_nine {I : V} (hI : ∀ j, T.witt j • I = 0) (hI0 : I ≠ 0) (A : ℂ) :
    (T.zCoord ι₂ * T.wittDagger ι₁) • I =
        (1 / 2 : ℂ) • ((T.zCoord ι₁ * T.wittDagger ι₂ + T.zCoord ι₂ * T.wittDagger ι₁) • I) +
          T.hz • ((1 / 4 : ℂ) •
              ((-(T.wittDagger ι₁ * T.wittDagger ι₂) + T.wittDagger ι₃ * T.wittDagger ι₄) • I) -
            ((2 * A + 1) / 12) • (T.wittPair.sympQ • I)) +
          (T.twistHz (twistJ 2) + A • (T.hz * T.wittPair.sympQ)) • ((1 / 6 : ℂ) • I) ∧
      (T.wittPair.sympP • ((1 / 4 : ℂ) •
          ((-(T.wittDagger ι₁ * T.wittDagger ι₂) + T.wittDagger ι₃ * T.wittDagger ι₄) • I) -
        ((2 * A + 1) / 12) • (T.wittPair.sympQ • I)) = 0 ↔ A = -1 / 2) := by
  refine ⟨?_, ?_⟩
  · rw [twistHz_twistJ, sympQ_eq, hz]
    vac_nf [hI]
    simp only [smul_eq_ract (R := R)]
    module
  · have h : T.wittPair.sympP • ((1 / 4 : ℂ) •
          ((-(T.wittDagger ι₁ * T.wittDagger ι₂) + T.wittDagger ι₃ * T.wittDagger ι₄) • I) -
        ((2 * A + 1) / 12) • (T.wittPair.sympQ • I)) = (-((2 * A + 1) / 6)) • I := by
      rw [sympQ_eq, sympP_eq]
      vac_nf [hI]
      module
    rw [h, smul_eq_zero, or_iff_left hI0, neg_eq_zero, div_eq_zero_iff, or_iff_left (by norm_num)]
    constructor
    · intro h
      linear_combination h / 2
    · intro h
      linear_combination 2 * h

end DiracWeylSystem

end ClassicalAnalysis
