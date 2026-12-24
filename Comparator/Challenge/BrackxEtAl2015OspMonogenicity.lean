/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Quaternionic.SymplecticSpinorCells
public import ClassicalAnalysis.Algebra.QuaternionicLinear
public import ClassicalAnalysis.DiracWeyl.DiracWeylCasimir
public import ClassicalAnalysis.DiracWeyl.QuaternionicOsp

/-!
# The comparator challenge: [BDeSELS15]

Generated from `CliffordAnalysis/Literature/BrackxEtAl2015OspMonogenicity.lean`, not written by hand:
its statements, word for word, with `sorry`, importing what it imports.
-/

public section

open Finset Module Matrix

open ClassicalAnalysis ClassicalAnalysis.DiracWeylSystem

namespace CliffordAnalysis.Comparator.BDeSELS15

/-! ## §2: Hermitean and quaternionic monogenicity -/

/-- **[BDeSELS15, p. 2]**: the Dirac operator factorizes the Laplacian, `Δ = −∂²`. -/
theorem display_p2_laplacian {R : Type*} [Ring R] {m : ℕ} (S : DiracWeylSystem R m) :
    S.laplacian = -(S.dirac * S.dirac) := sorry

/-- **[BDeSELS15, p. 2]**: `𝕀_{2n}² = −E_{2n}` and `𝕀_{2n} ∈ SO(2n)`. -/
theorem display_p2_I {n : ℕ} :
    standardComplexStructure n * standardComplexStructure n = -1 ∧
      standardComplexStructure n ∈ specialOrthogonalGroup (Fin 2 × Fin n) ℝ := sorry

/-- **[BDeSELS15, p. 2]**: `X_𝕀 = ∑ₖ (−yₖ e_{2k−1} + xₖ e_{2k})` and
`∂_𝕀 = ∑ₖ (−∂_{yₖ} e_{2k−1} + ∂_{xₖ} e_{2k})`. -/
theorem display_p2_rotated {R : Type*} [Ring R] [Algebra ℝ R] {n : ℕ}
    (S : DiracWeylSystem R (n + n)) :
    S.twistPos (twistI n) = ∑ k, (-(S.G (Fin.castAdd n k) * S.X (Fin.natAdd n k)) +
        S.G (Fin.natAdd n k) * S.X (Fin.castAdd n k)) ∧
      S.twistDirac (twistI n) = ∑ k, (-(S.G (Fin.castAdd n k) * S.D (Fin.natAdd n k)) +
        S.G (Fin.natAdd n k) * S.D (Fin.castAdd n k)) := sorry

/-- **[BDeSELS15, (1)], p. 2**, with the alternative approach through the projections
`½(1 ± i𝕀_{2n})`: `F` is Hermitean monogenic, `∂F = 0 = ∂_𝕀 F`, iff `∂_z F = 0 = ∂_z† F`. -/
theorem display_1 {R : Type*} [Ring R] [Algebra ℝ R] [Algebra ℂ R] {n : ℕ}
    (S : DiracWeylSystem R (n + n)) {V : Type*} [AddCommGroup V] [Module ℂ V] [Module R V]
    [IsScalarTower ℂ R V] (F : V) :
    S.dirac • F = 0 ∧ S.twistDirac (twistI n) • F = 0 ↔ S.IsHermitianMonogenic F := sorry

/-- **[BDeSELS15, p. 2]**: the Witt basis `𝔣ₖ = −½(1 − i𝕀)[e_{2k−1}]`, `𝔣ₖ† = ½(1 + i𝕀)[e_{2k−1}]`
and the vector variables `z = ∑ₖ zₖ𝔣ₖ`, `z† = ∑ₖ z̄ₖ𝔣ₖ†` (the library's Witt basis is the
negative of the paper's), with `X = z − z†`. -/
theorem display_p2_witt {R : Type*} [Ring R] [Algebra ℂ R] {n : ℕ}
    (S : DiracWeylSystem R (n + n)) (k : Fin n) :
    S.witt k = (1 / 2 : ℂ) • (S.G (Fin.castAdd n k) - Complex.I • S.G (Fin.natAdd n k)) ∧
      S.wittDagger k =
        -((1 / 2 : ℂ) • (S.G (Fin.castAdd n k) + Complex.I • S.G (Fin.natAdd n k))) ∧
      S.hz = ∑ j, S.witt j * S.zCoord j ∧ S.hzDagger = ∑ j, S.wittDagger j * S.zcCoord j ∧
      S.pos = S.hz - S.hzDagger := sorry

section Quaternionic

variable {p : ℕ}

/-- **[BDeSELS15, p. 3]**: `𝕁_{4p} ∈ SO(4p)`, `𝕁_{4p}² = −E_{4p}`, and `𝕁_{4p}` anticommutes with
`𝕀_{4p}`. -/
theorem display_p3_J :
    ClassicalAnalysis.quaternionicJ p ∈ specialOrthogonalGroup (Fin 2 × Fin (p + p)) ℝ ∧
      ClassicalAnalysis.quaternionicJ p * ClassicalAnalysis.quaternionicJ p = -1 ∧
      standardComplexStructure (p + p) * ClassicalAnalysis.quaternionicJ p =
        -(ClassicalAnalysis.quaternionicJ p * standardComplexStructure (p + p)) := sorry

/-- **[BDeSELS15, p. 3]**: `𝕂_{4p} = 𝕀_{4p}𝕁_{4p} = −𝕁_{4p}𝕀_{4p}`, `𝕂_{4p}² = −E_{4p}`, `𝕂_{4p}`
anticommutes with `𝕀_{4p}` and `𝕁_{4p}` and lies in `SO(4p)`. -/
theorem display_p3_K :
    (ClassicalAnalysis.quaternionicK p =
        standardComplexStructure (p + p) * ClassicalAnalysis.quaternionicJ p ∧
      ClassicalAnalysis.quaternionicK p =
        -(ClassicalAnalysis.quaternionicJ p * standardComplexStructure (p + p))) ∧
    ClassicalAnalysis.quaternionicK p * ClassicalAnalysis.quaternionicK p = -1 ∧
    (ClassicalAnalysis.quaternionicK p * standardComplexStructure (p + p) =
        -(standardComplexStructure (p + p) * ClassicalAnalysis.quaternionicK p) ∧
      ClassicalAnalysis.quaternionicK p * ClassicalAnalysis.quaternionicJ p =
        -(ClassicalAnalysis.quaternionicJ p * ClassicalAnalysis.quaternionicK p)) ∧
    ClassicalAnalysis.quaternionicK p ∈ specialOrthogonalGroup (Fin 2 × Fin (p + p)) ℝ := sorry

/-- **[BDeSELS15, Definition 1 and (3)], p. 3**: `F` is quaternionic monogenic iff
`∂F = 0`, `∂_𝕀 F = 0`, `∂_𝕁 F = 0`, `∂_𝕂 F = 0`. -/
theorem definition_1 {R : Type*} [Ring R] [Algebra ℝ R] (S : DiracWeylSystem R (p + p + (p + p)))
    {V : Type*} [AddCommGroup V] [Module R V] (F : V) :
    S.IsQuaternionicMonogenic F ↔ S.dirac • F = 0 ∧ S.twistDirac (twistI (p + p)) • F = 0 ∧
      S.twistDirac (twistJ p) • F = 0 ∧ S.twistDirac (twistK p) • F = 0 := sorry

/-- **[BDeSELS15, p. 3]**: in the dimension `4p`,
`∂_z = ∑ⱼ ∂_{z_{2j−1}}𝔣†_{2j−1} + ∂_{z_{2j}}𝔣†_{2j}`
and `∂_z† = ∑ⱼ ∂_{z̄_{2j−1}}𝔣_{2j−1} + ∂_{z̄_{2j}}𝔣_{2j}`. -/
theorem display_p3_hermitian {R : Type*} [Ring R] [Algebra ℂ R]
    (S : DiracWeylSystem R (p + p + (p + p))) :
    S.hDirac = ∑ j : Fin p, (S.wittDagger (Fin.castAdd p j) * S.dz (Fin.castAdd p j) +
        S.wittDagger (Fin.natAdd p j) * S.dz (Fin.natAdd p j)) ∧
      S.hDiracDagger = ∑ j : Fin p, (S.witt (Fin.castAdd p j) * S.dzc (Fin.castAdd p j) +
        S.witt (Fin.natAdd p j) * S.dzc (Fin.natAdd p j)) := sorry

/-- **[BDeSELS15, p. 3]**: the images under `𝕁_{4p}`,
`∂_z^J = ∑ⱼ (∂_{z_{2j}}𝔣_{2j−1} − ∂_{z_{2j−1}}𝔣_{2j})`,
`∂_z^{†J} = ∑ⱼ (∂_{z̄_{2j}}𝔣†_{2j−1} − ∂_{z̄_{2j−1}}𝔣†_{2j})`. -/
theorem display_p3_J_images {R : Type*} [Ring R] [Algebra ℝ R] [Algebra ℂ R]
    (S : DiracWeylSystem R (p + p + (p + p))) :
    S.twistHDirac (twistJ p) = ∑ j, (S.witt (Fin.castAdd p j) * S.dz (Fin.natAdd p j) -
        S.witt (Fin.natAdd p j) * S.dz (Fin.castAdd p j)) ∧
      S.twistHDiracDagger (twistJ p) = ∑ j, (S.wittDagger (Fin.castAdd p j) *
        S.dzc (Fin.natAdd p j) - S.wittDagger (Fin.natAdd p j) * S.dzc (Fin.castAdd p j)) := sorry

/-- **[BDeSELS15, p. 3]**: `∂`, `∂_𝕀`, `∂_𝕁`, `∂_𝕂` expressed through `∂_z`, `∂_z†`, `∂_z^J`,
`∂_z^{†J}`, and conversely, in the library's signs (the four Hermitean operators negated). -/
theorem display_p3_expressed {R : Type*} [Ring R] [Algebra ℝ R] [Algebra ℂ R]
    (S : DiracWeylSystem R (p + p + (p + p))) :
    (S.hDirac = (-(1 / 4 : ℂ)) • (S.dirac + Complex.I • S.twistDirac (twistI (p + p))) ∧
      S.hDiracDagger = (1 / 4 : ℂ) • (S.dirac - Complex.I • S.twistDirac (twistI (p + p))) ∧
      S.twistHDirac (twistJ p) =
        (-(1 / 4 : ℂ)) • (S.twistDirac (twistJ p) + Complex.I • S.twistDirac (twistK p)) ∧
      S.twistHDiracDagger (twistJ p) =
        (1 / 4 : ℂ) • (S.twistDirac (twistJ p) - Complex.I • S.twistDirac (twistK p))) ∧
    (S.dirac = (2 : ℂ) • (S.hDiracDagger - S.hDirac) ∧
      Complex.I • S.twistDirac (twistI (p + p)) = (-2 : ℂ) • (S.hDirac + S.hDiracDagger) ∧
      S.twistDirac (twistJ p) =
        (2 : ℂ) • (S.twistHDiracDagger (twistJ p) - S.twistHDirac (twistJ p)) ∧
      Complex.I • S.twistDirac (twistK p) =
        (-2 : ℂ) • (S.twistHDirac (twistJ p) + S.twistHDiracDagger (twistJ p))) := sorry

end Quaternionic

/-! ## §3: `osp(4|2)`-monogenicity -/

section Cells

variable {p : ℕ}

local notation "𝔚" => fockWitt (p + p)
local notation "𝕊" => symplecticSpinor p

/-- **[BDeSELS15, p. 4]**: the symplectic cells, `𝕊^r_r = ker P|_{𝕊^r}`,
`𝕊^{2p−r}_r = ker Q|_{𝕊^{2p−r}}`, `𝕊^{r+2k}_r = Qᵏ𝕊^r_r`, `𝕊^{2p−r−2k}_r = Pᵏ𝕊^{2p−r}_r`, for
`r ≤ p`, `k ≤ p − r`; the second family is the first, `𝕊^{2p−r−2k}_r = 𝕊^{r+2(p−r−k)}_r`. -/
theorem display_p4_cells {r k : ℕ} (hr : r ≤ p) (hk : k ≤ p - r) :
    (𝕊).cell r 0 = LinearMap.ker (𝕊).P ⊓ (𝕊).S r ∧
      (𝕊).swap.cell r 0 = LinearMap.ker (𝕊).Q ⊓ (𝕊).S (2 * p - r) ∧
      (𝕊).cell r k = ((𝕊).cell r 0).map ((𝕊).Q ^ k) ∧
      (𝕊).swap.cell r k = ((𝕊).swap.cell r 0).map ((𝕊).P ^ k) ∧
      (𝕊).swap.cell r k = (𝕊).cell r (p - r - k) := sorry

/-- **[BDeSELS15, p. 4]**: `P = 𝔣₂𝔣₁ + ⋯ + 𝔣_{2p}𝔣_{2p−1}` and `Q = 𝔣₁†𝔣₂† + ⋯ = P†` are
`Sp(p)`-invariant (they commute with `𝔰𝔭_{2p}(ℂ)`), and their compositions `PQ`, `QP` act by a
constant on each symplectic cell. -/
theorem display_p4_P_Q :
    fockAdjoint (𝔚).sympP = (𝔚).sympQ ∧
      (∀ x ∈ (𝔚).spGens, (𝔚).sympP * x = x * (𝔚).sympP ∧ (𝔚).sympQ * x = x * (𝔚).sympQ) ∧
      ∀ s k : ℕ, ((∃ c : ℂ, ∀ x ∈ (𝕊).cell s k, (𝕊).P ((𝕊).Q x) = c • x) ∧
          ∃ c : ℂ, ∀ x ∈ (𝕊).cell s k, (𝕊).Q ((𝕊).P x) = c • x) ∧
        ((∃ c : ℂ, ∀ x ∈ (𝕊).swap.cell s k, (𝕊).Q ((𝕊).P x) = c • x) ∧
          ∃ c : ℂ, ∀ x ∈ (𝕊).swap.cell s k, (𝕊).P ((𝕊).Q x) = c • x) := sorry

/-- **[BDeSELS15, p. 4]**, given the theorem of the highest weight and Weyl's dimension formula for
`𝔰𝔭_{2p}(ℂ)` (the hypothesis of [BDeSELS14]): the symplectic cells are `Sp(p)`-irreducible. -/
theorem display_p4_irreducible (H : SpHighestWeightTheory p) {s k : ℕ} (h : s + k ≤ p) :
    IsSpIrreducible p ((𝕊).cell s k) := sorry

end Cells

section System

variable {R : Type*} [Ring R] [Algebra ℝ R] [Algebra ℂ R] {p : ℕ}
  (S : DiracWeylSystem R (p + p + (p + p)))

omit [Algebra ℝ R] in
/-- **[BDeSELS15, p. 4]**: `P`, `Q` in the system's ring, `P = ∑ⱼ 𝔣_{2j}𝔣_{2j−1}`,
`Q = ∑ⱼ 𝔣_{2j−1}†𝔣_{2j}†`, commute with `𝔰𝔭_{2p}(ℂ)`, and `[P, Q] = p − β`. -/
theorem display_p4_P_Q_system :
    (S.wittPair.sympP = ∑ j, S.witt (Fin.natAdd p j) * S.witt (Fin.castAdd p j) ∧
      S.wittPair.sympQ = ∑ j, S.wittDagger (Fin.castAdd p j) * S.wittDagger (Fin.natAdd p j)) ∧
    (∀ x ∈ S.wittPair.spGens, S.wittPair.sympP * x = x * S.wittPair.sympP ∧
      S.wittPair.sympQ * x = x * S.wittPair.sympQ) ∧
    S.wittPair.sympP * S.wittPair.sympQ - S.wittPair.sympQ * S.wittPair.sympP =
      (p : ℂ) • (1 : R) - S.spinEuler := sorry

/-- **[BDeSELS15, p. 4]**:
`Q^{r,s}_{a,b} = P_{a,b}(ℝ^{4p}; 𝕊^r_s) ∩ ker(∂_z, ∂_z†, ∂_z^J, ∂_z^{†J})`,
`r = s + 2k`. -/
theorem display_p4_Q {V : Type*} [AddCommGroup V] [Module ℂ V] [Module R V] [IsScalarTower ℂ R V]
    (a b : ℂ) (s k : ℕ) (F : V) :
    S.IsQuatCellMonogenic a b s k F ↔ S.hEuler • F = a • F ∧ S.hEulerDagger • F = b • F ∧
      (∃ G : V, S.wittPair.sympP • G = 0 ∧ S.spinEuler • G = (s : ℂ) • G ∧
        F = (S.wittPair.sympQ ^ k) • G) ∧
      S.hDirac • F = 0 ∧ S.hDiracDagger • F = 0 ∧ S.twistHDirac (twistJ p) • F = 0 ∧
        S.twistHDiracDagger (twistJ p) • F = 0 := sorry

/-- **[BDeSELS15, p. 4]: the anticommutators of the odd operators** `z, z†, z^J, z^{†J}, ∂_z, ∂_z†,
∂_z^J, ∂_z^{†J}` not in [BDeSELS14b]: next to `𝓔`, `𝓔†` they produce `P` and `Q`,
`{z, ∂_z^J} = −2P`, `{z†, ∂_z^{†J}} = 2Q`, `{∂_z, z^J} = −2Q`, `{∂_z†, z^{†J}} = 2P`; the others
vanish. -/
theorem display_p4_anticomm :
    (S.hz * S.twistHDirac (twistJ p) + S.twistHDirac (twistJ p) * S.hz =
        (-2 : ℂ) • S.wittPair.sympP ∧
      S.hzDagger * S.twistHDiracDagger (twistJ p) + S.twistHDiracDagger (twistJ p) * S.hzDagger =
        (2 : ℂ) • S.wittPair.sympQ ∧
      S.hDirac * S.twistHz (twistJ p) + S.twistHz (twistJ p) * S.hDirac =
        (-2 : ℂ) • S.wittPair.sympQ ∧
      S.hDiracDagger * S.twistHzDagger (twistJ p) + S.twistHzDagger (twistJ p) * S.hDiracDagger =
        (2 : ℂ) • S.wittPair.sympP) ∧
    (S.hz * S.twistHz (twistJ p) + S.twistHz (twistJ p) * S.hz = 0 ∧
      S.hzDagger * S.twistHzDagger (twistJ p) + S.twistHzDagger (twistJ p) * S.hzDagger = 0 ∧
      S.hz * S.twistHzDagger (twistJ p) + S.twistHzDagger (twistJ p) * S.hz = 0 ∧
      S.hzDagger * S.twistHz (twistJ p) + S.twistHz (twistJ p) * S.hzDagger = 0 ∧
      S.hDirac * S.twistHDirac (twistJ p) + S.twistHDirac (twistJ p) * S.hDirac = 0 ∧
      S.hDiracDagger * S.twistHDiracDagger (twistJ p) +
        S.twistHDiracDagger (twistJ p) * S.hDiracDagger = 0 ∧
      S.hDirac * S.twistHDiracDagger (twistJ p) + S.twistHDiracDagger (twistJ p) * S.hDirac = 0 ∧
      S.hDiracDagger * S.twistHDirac (twistJ p) + S.twistHDirac (twistJ p) * S.hDiracDagger = 0) ∧
    (S.twistHz (twistJ p) * S.twistHz (twistJ p) = 0 ∧
      S.twistHzDagger (twistJ p) * S.twistHzDagger (twistJ p) = 0 ∧
      S.twistHDirac (twistJ p) * S.twistHDirac (twistJ p) = 0 ∧
      S.twistHDiracDagger (twistJ p) * S.twistHDiracDagger (twistJ p) = 0) := sorry

/-- **[BDeSELS15, p. 4]**: `𝓔 = ∑ₖ z_{2k−1}∂_{z̄_{2k}} − z_{2k}∂_{z̄_{2k−1}}`,
`𝓔† = ∑ₖ z̄_{2k}∂_{z_{2k−1}} − z̄_{2k−1}∂_{z_{2k}}`, found as the anticommutators
`𝓔 = {∂_z^{†J}, z}`, `𝓔† = −{∂_z^J, z†}`. -/
theorem display_p4_E :
    S.sympE = ∑ k, (S.zCoord (Fin.castAdd p k) * S.dzc (Fin.natAdd p k) -
        S.zCoord (Fin.natAdd p k) * S.dzc (Fin.castAdd p k)) ∧
      S.sympEDagger = ∑ k, (S.zcCoord (Fin.natAdd p k) * S.dz (Fin.castAdd p k) -
        S.zcCoord (Fin.castAdd p k) * S.dz (Fin.natAdd p k)) ∧
      S.twistHDiracDagger (twistJ p) * S.hz + S.hz * S.twistHDiracDagger (twistJ p) = S.sympE ∧
      -(S.twistHDirac (twistJ p) * S.hzDagger + S.hzDagger * S.twistHDirac (twistJ p)) =
        S.sympEDagger := sorry

omit [Algebra ℝ R] in
/-- **[BDeSELS15, p. 4] as printed** fails: the printed
`𝓔† = ∑ₖ z̄_{2k−1}∂_{z_{2k}} − z̄_{2k}∂_{z_{2k−1}}` is `−𝓔†`,
which is not the Fischer adjoint of `𝓔` on `ℂ[z, z̄]` (for `p ≥ 1`). -/
theorem display_p4_EDagger_printed (hp : 0 < p) :
    ∑ k : Fin p, (S.zcCoord (Fin.castAdd p k) * S.dz (Fin.natAdd p k) -
        S.zcCoord (Fin.natAdd p k) * S.dz (Fin.castAdd p k)) = -S.sympEDagger ∧
      ¬ ∀ f g : HZPoly (p + p), hermFischer (sympE p f) g = hermFischer f ((-sympEDagger p) g) := sorry

/-- **[BDeSELS15, Definition 2], p. 4**: `F` is `osp(4|2)`-monogenic iff it is quaternionic
monogenic and a null solution of `𝓔` and `P`; equivalently
`∂_z F = ∂_z† F = ∂_z^J F = ∂_z^{†J} F = 𝓔F = PF = 0`. -/
theorem definition_2 {V : Type*} [AddCommGroup V] [Module ℂ V] [Module R V] [IsScalarTower ℂ R V]
    (F : V) :
    (S.IsOspMonogenic F ↔
      S.IsQuaternionicMonogenic F ∧ S.sympE • F = 0 ∧ S.wittPair.sympP • F = 0) ∧
    (S.IsOspMonogenic F ↔
      S.hDirac • F = 0 ∧ S.hDiracDagger • F = 0 ∧ S.twistHDirac (twistJ p) • F = 0 ∧
        S.twistHDiracDagger (twistJ p) • F = 0 ∧ S.sympE • F = 0 ∧ S.wittPair.sympP • F = 0) := sorry

end System

/-- **[BDeSELS15, p. 4]**: `𝓔` and `𝓔†` are `Sp(p)`-invariant: they commute with `𝔰𝔭_{2p}(ℂ)` on
`ℂ[z, z̄]` ([BDeSELS14b, Lemma 3]). -/
theorem display_p4_E_invariant {p : ℕ} {g : Module.End ℂ (HZPoly (p + p))} (hg : g ∈ sympSpGens p) :
    sympE p * g = g * sympE p ∧ sympEDagger p * g = g * sympEDagger p := sorry

end CliffordAnalysis.Comparator.BDeSELS15
