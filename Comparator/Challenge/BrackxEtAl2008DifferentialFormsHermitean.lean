/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import ClassicalAnalysis.DiracWeyl.HermitianSqueeze
public import ClassicalAnalysis.DiracWeyl.HermitianFormsVacuum
public import CliffordAnalysis.Hermitian.WittBasis

/-!
# The comparator challenge: [BDeSES08c]

Generated from `CliffordAnalysis/Literature/BrackxEtAl2008DifferentialFormsHermitean.lean`, not written by hand:
its statements, word for word, with `sorry`, importing what it imports.
-/

public section

open ClassicalAnalysis

namespace CliffordAnalysis.Comparator.BDeSES08c

section Forms

variable {n : ℕ}

/-! ## Introduction (pp. 1–2) -/

/-- **[BDeSES08c], p. 1**: the Witt basis `𝔣ⱼ𝔣ₖ + 𝔣ₖ𝔣ⱼ = 0 = 𝔣ⱼ†𝔣ₖ† + 𝔣ₖ†𝔣ⱼ†`,
`𝔣ⱼ𝔣ₖ† + 𝔣ₖ†𝔣ⱼ = δⱼₖ`. -/
theorem introduction_witt {A : Type*} [Ring A] [Algebra ℂ A] (𝔊 : CliffordGens A (n + n))
    (j k : Fin n) :
    𝔊.witt j * 𝔊.witt k + 𝔊.witt k * 𝔊.witt j = 0 ∧
      𝔊.wittDagger j * 𝔊.wittDagger k + 𝔊.wittDagger k * 𝔊.wittDagger j = 0 ∧
      𝔊.witt j * 𝔊.wittDagger k + 𝔊.wittDagger k * 𝔊.witt j = if j = k then 1 else 0 := sorry

section

variable {R : Type*} [Ring R] [Algebra ℂ R] (T : FormCalculus R (n + n))

/-- **[BDeSES08c], p. 1**: with `eⱼ ↔ dxⱼ`, `e_{n+j} ↔ dyⱼ`, `𝔣ⱼ ↔ ½dz̄ⱼ` and `𝔣ⱼ† ↔ −½dzⱼ`, in their
wedge and dot parts (`dz̄ⱼ • = −2∂_{zⱼ}⌋`, `dzⱼ • = −2∂_{z̄ⱼ}⌋`), and `𝔣ⱼ = 𝔣ⱼ • + 𝔣ⱼ ∧`. -/
theorem introduction_identification (j : Fin n) :
    T.fW j = (1 / 2 : ℂ) • T.dzcW j ∧ T.fdW j = (-(1 / 2) : ℂ) • T.dzW j ∧
      T.fC j = (1 / 2 : ℂ) • ((-2 : ℂ) • T.czC j) ∧ T.fdC j = (-(1 / 2) : ℂ) • ((-2 : ℂ) • T.czcC j) ∧
      T.cliffordSystem.witt j = T.fW j + T.fC j ∧
      T.cliffordSystem.wittDagger j = T.fdW j + T.fdC j := sorry

omit [Algebra ℂ R] in
/-- **[BDeSES08c], p. 1**: `∂ ∧ ↔ d`, `∂ · ↔ d*`, so `∂_X = d + d*`. -/
theorem introduction_dirac : T.cliffordSystem.dirac = T.d + T.dStar := sorry

/-- **[BDeSES08c], p. 2**: `∂_z ∧ ↔ −½∂`, `∂_z · ↔ −½∂*ᶜ`, `∂_z† ∧ ↔ ½∂ᶜ`, `∂_z† · ↔ ½∂*`. -/
theorem introduction_operators :
    T.hWedge = (-(1 / 2) : ℂ) • T.del ∧ T.hDot = (-(1 / 2) : ℂ) • T.delBarStar ∧
      T.hWedgeDagger = (1 / 2 : ℂ) • T.delBar ∧ T.hDotDagger = (1 / 2 : ℂ) • T.delStar := sorry

/-! ## The flat Kähler metric (p. 2) -/

/-- **[BDeSES08c], p. 2**: `Ω = (i/2) ∑ dzⱼ ∧ dz̄ⱼ = ∑ dxⱼ ∧ dyⱼ`. -/
theorem kaehler_fundamental_form :
    T.lefschetz = (Complex.I / 2) • ∑ j, T.dzW j * T.dzcW j := sorry

end

/-- **[BDeSES08c], p. 2**, corrected (`kaehler_potential_printed`): `Ω = (i/2)∂∂ᶜ|z|²`, on a
constant `ψ`. -/
theorem kaehler_potential {M : Type*} [AddCommGroup M] [Module ℂ M]
    (T : FormCalculus (Module.End ℂ M) (n + n)) {ψ : M} (hψ : ∀ i, T.D i ψ = 0) :
    ((Complex.I / 2) • (T.del * T.delBar * T.cliffordSystem.hNormSq)) ψ = T.lefschetz ψ := sorry

section

variable {R : Type*} [Ring R] [Algebra ℂ R] (T : FormCalculus R (n + n))

/-- **[BDeSES08c], p. 2**: `|z|² = zz† + z†z` (`U = ½|z|² = ½(zz† + z†z)`). -/
theorem kaehler_U :
    T.cliffordSystem.hz * T.cliffordSystem.hzDagger + T.cliffordSystem.hzDagger * T.cliffordSystem.hz =
      T.cliffordSystem.hNormSq := sorry

end

/-- **[BDeSES08c], p. 2**: `Ω̃ ∧ = (i/2)(−2∂_z ∧)(2∂_z† ∧)|z|²`, on a constant `ψ`. -/
theorem kaehler_multivector {M : Type*} [AddCommGroup M] [Module ℂ M]
    (T : FormCalculus (Module.End ℂ M) (n + n)) {ψ : M} (hψ : ∀ i, T.D i ψ = 0) :
    T.lefschetz ψ = ((Complex.I / 2) • (((-2 : ℂ) • T.hWedge) * ((2 : ℂ) • T.hWedgeDagger) *
      T.cliffordSystem.hNormSq)) ψ := sorry

section

variable {R : Type*} [Ring R] [Algebra ℂ R] (T : FormCalculus R (n + n))

/-- **[BDeSES08c], p. 2**: `Ω̃ ∧ = (2/i) ∑ 𝔣ⱼ† ∧ 𝔣ⱼ ∧ = ∑ eⱼ ∧ e_{n+j} ∧`, `2/i = −2i`. -/
theorem kaehler_witt : T.lefschetz = (-2 * Complex.I) • ∑ j, T.fdW j * T.fW j := sorry

end

/-- **[BDeSES08c], p. 2**: `ω̃ = Ω̃/(2i) = n/2 − β = βᶜ − n/2`, `β = ∑ 𝔣ⱼ†𝔣ⱼ`, `βᶜ = ∑ 𝔣ⱼ𝔣ⱼ†`. -/
theorem kaehler_omega {A : Type*} [Ring A] [Algebra ℂ A] (𝔊 : CliffordGens A (n + n)) :
    (1 / (2 * Complex.I)) • 𝔊.fundForm = (n / 2 : ℂ) • (1 : A) - 𝔊.spinElt ∧
      (1 / (2 * Complex.I)) • 𝔊.fundForm = 𝔊.spinEltC - (n / 2 : ℂ) • (1 : A) := sorry

/-! ## Multivector functions in the Hermitean setting (p. 3) -/

section Bidegree

variable {M : Type*} [AddCommGroup M] [Module ℂ M] (T : FormCalculus (Module.End ℂ M) (n + n))

/-- **[BDeSES08c], p. 3**: `∂_z† ∧ : 𝓔^{p,q} → 𝓔^{p,q+1}`, `∂_z† · : 𝓔^{p,q} → 𝓔^{p−1,q}`,
`∂_z ∧ : 𝓔^{p,q} → 𝓔^{p+1,q}`, `∂_z · : 𝓔^{p,q} → 𝓔^{p,q−1}`. -/
theorem multivector_actions {p q : ℤ} {F : M} (hF : T.IsBidegree p q F) :
    T.IsBidegree p (q + 1) (T.hWedgeDagger F) ∧ T.IsBidegree (p - 1) q (T.hDotDagger F) ∧
      T.IsBidegree (p + 1) q (T.hWedge F) ∧ T.IsBidegree p (q - 1) (T.hDot F) := sorry

/-- **[BDeSES08c, Proposition 1 (i)], p. 3**: a `(p, q)`-multivector function is Hermitean
monogenic iff `∂_z† ∧ F = ∂_z† · F = ∂_z ∧ F = ∂_z · F = 0`. -/
theorem proposition_1_i {p q : ℤ} {F : M} (hF : T.IsBidegree p q F) :
    T.cliffordSystem.hDirac F = 0 ∧ T.cliffordSystem.hDiracDagger F = 0 ↔
      T.hWedgeDagger F = 0 ∧ T.hWedge F = 0 ∧ T.hDotDagger F = 0 ∧ T.hDot F = 0 := sorry

/-- **[BDeSES08c, Proposition 1 (ii)], p. 3**: for a `(p, q)`-multivector function, Euclidean left
and right `∂`-monogenicity and Hermitean left and right `(∂_z, ∂_z†)`-monogenicity coincide. -/
theorem proposition_1_ii {p q : ℤ} {F : M} (hF : T.IsBidegree p q F) {γ : Module.End ℂ M}
    (hγ : ∀ i, γ * T.D i = T.D i * γ) {ε : ℂ} (hε : ε ≠ 0) (hγF : γ F = ε • F) :
    (T.cliffordSystem.dirac F = 0 ↔ T.rightDirac γ F = 0) ∧
      (T.cliffordSystem.dirac F = 0 ↔
        T.cliffordSystem.hDirac F = 0 ∧ T.cliffordSystem.hDiracDagger F = 0) ∧
      (T.cliffordSystem.dirac F = 0 ↔ T.rightHDirac γ F = 0 ∧ T.rightHDiracDagger γ F = 0) := sorry

end Bidegree

end Forms

/-! ## A fundamental operator (p. 3) -/

section Clifford

variable {A : Type*} [Ring A] [Algebra ℂ A] {n : ℕ} (𝔊 : CliffordGens A (n + n))

/-- **[BDeSES08c], p. 3**: `𝒥` is a derivation with `𝒥[𝔣ⱼ] = 𝔣ⱼ`, `𝒥[𝔣ⱼ†] = −𝔣ⱼ†`. -/
theorem section_3_derivation (x y : A) (j : Fin n) :
    𝔊.derivJ (x * y) = 𝔊.derivJ x * y + x * 𝔊.derivJ y ∧ 𝔊.derivJ (𝔊.witt j) = 𝔊.witt j ∧
      𝔊.derivJ (𝔊.wittDagger j) = -𝔊.wittDagger j := sorry

/-- **[BDeSES08c], p. 3**: `𝒥[F^{p,q}] = (q − p)F^{p,q}` on a product of `p` of the `𝔣†`'s and `q`
of the `𝔣`'s. -/
theorem section_3_eigen (l : List (Bool × Fin n)) :
    𝔊.derivJ (l.map fun x => 𝔊.wittOf x.1 x.2).prod =
      (((l.countP fun x => !x.1 : ℕ) : ℂ) - ((l.countP fun x => x.1 : ℕ) : ℂ)) •
        (l.map fun x => 𝔊.wittOf x.1 x.2).prod := sorry

/-- **[BDeSES08c, Lemma 1], p. 3**: `𝒥[λ] = [ω, λ] = [βᶜ, λ] = [λ, β]`, `ω = n/2 − β`. -/
theorem lemma_1 (x : A) :
    𝔊.derivJ x = ((n / 2 : ℂ) • (1 : A) - 𝔊.spinElt) * x - x * ((n / 2 : ℂ) • (1 : A) - 𝔊.spinElt) ∧
      𝔊.derivJ x = 𝔊.spinEltC * x - x * 𝔊.spinEltC ∧ 𝔊.derivJ x = x * 𝔊.spinElt - 𝔊.spinElt * x := sorry

/-! ## A representation of `𝔰𝔩(2, ℂ)` on `ℂ_{2n}` (pp. 3–4) -/

/-- **[BDeSES08c, Lemma 2], p. 3**: `𝒦[λ] = {ω̃, λ} = nλ − {β, λ} = {βᶜ, λ} − nλ = βᶜλ − λβ`. -/
theorem lemma_2 (x : A) :
    𝔊.squeezeK x = ((n / 2 : ℂ) • (1 : A) - 𝔊.spinElt) * x + x * ((n / 2 : ℂ) • (1 : A) - 𝔊.spinElt) ∧
      𝔊.squeezeK x = (n : A) * x - (𝔊.spinElt * x + x * 𝔊.spinElt) ∧
      𝔊.squeezeK x = 𝔊.spinEltC * x + x * 𝔊.spinEltC - (n : A) * x ∧
      𝔊.squeezeK x = 𝔊.spinEltC * x - x * 𝔊.spinElt := sorry

/-- **[BDeSES08c], p. 4**: `[𝒦, ℒ] = 2ℒ` and `[𝒦, ℒᶜ] = −2ℒᶜ`. -/
theorem section_4_sl2 (x : A) :
    𝔊.squeezeK (𝔊.squeezeL x) - 𝔊.squeezeL (𝔊.squeezeK x) = (2 : ℂ) • 𝔊.squeezeL x ∧
      𝔊.squeezeK (𝔊.squeezeLC x) - 𝔊.squeezeLC (𝔊.squeezeK x) = (-2 : ℂ) • 𝔊.squeezeLC x := sorry

/-! ## (Anti-)diagonal spinor spaces (p. 4) -/

/-- **[BDeSES08c], p. 4**: `∂_z : ℂ_{2n}^{(j,k)} → ℂ_{2n}^{(j−1,k−1)}` and
`∂_z† : ℂ_{2n}^{(j,k)} → ℂ_{2n}^{(j+1,k+1)}`, on `A`-valued polynomials. -/
theorem section_4_dirac {F : HPoly A n} {j k : ℂ} (hj : valueOp 𝔊.derivJ F = j • F)
    (hk : valueOp 𝔊.squeezeK F = k • F) :
    (valueOp 𝔊.derivJ ((hPolyDW 𝔊).hDirac F) = (j - 1) • (hPolyDW 𝔊).hDirac F ∧
      valueOp 𝔊.squeezeK ((hPolyDW 𝔊).hDirac F) = (k - 1) • (hPolyDW 𝔊).hDirac F) ∧
    (valueOp 𝔊.derivJ ((hPolyDW 𝔊).hDiracDagger F) = (j + 1) • (hPolyDW 𝔊).hDiracDagger F ∧
      valueOp 𝔊.squeezeK ((hPolyDW 𝔊).hDiracDagger F) = (k + 1) • (hPolyDW 𝔊).hDiracDagger F) := sorry

/-- **[BDeSES08c], p. 4**, corrected (`section_4_diagonal_printed`): with `s` the eigenvalue of `β`
from the right and `t` that of `βᶜ` from the left, the diagonal is `j − k = 2s − n` and the
anti-diagonal `j + k = 2t − n`. -/
theorem section_4_diagonal {x : A} (hx : x ≠ 0) {s t j k : ℂ} (hs : x * 𝔊.spinElt = s • x)
    (ht : 𝔊.spinEltC * x = t • x) (hj : 𝔊.derivJ x = j • x) (hk : 𝔊.squeezeK x = k • x) :
    j - k = 2 * s - n ∧ j + k = 2 * t - n := sorry

/-- **[BDeSES08c], p. 4**: the spinor space `ℂ_{2n} I` is an eigenspace of `β` from the right. -/
theorem section_4_spinor (x : A) : x * 𝔊.hermIdem * 𝔊.spinElt = (0 : ℂ) • (x * 𝔊.hermIdem) := sorry

end Clifford

/-! ## Errata -/

section Errata

/-- **[BDeSES08c], p. 2**, as printed: `Ω = (i/2)∂∂ᶜU` with `U = ½|z|²`. It fails on the constant
form `1` for `n ≥ 1`: `(i/2)∂∂ᶜU = ½Ω` (`kaehler_potential`). -/
theorem kaehler_potential_printed (n : ℕ) :
    (polyFormCalculus (n + 1)).lefschetz (formsVacuum (n + 1)) ≠
      ((Complex.I / 2) • ((polyFormCalculus (n + 1)).del * (polyFormCalculus (n + 1)).delBar *
        ((1 / 2 : ℂ) • (polyFormCalculus (n + 1)).cliffordSystem.hNormSq))) (formsVacuum (n + 1)) := sorry

/-- **[BDeSES08c], p. 4**, as printed: the diagonal `j − k = 2t − n` and the anti-diagonal
`j + k = 2s − n`, `s` the eigenvalue of `β` from the right and `t` that of `βᶜ` from the left. Both
fail in `ℂ_{2n}`, `n ≥ 1`, at `λ = I` (`s = 0`, `t = n`, `j = 0`, `k = n`). -/
theorem section_4_diagonal_printed (n : ℕ) :
    ¬ (complexEucGens (n + 1 + (n + 1))).DiagonalPrinted := sorry

end Errata

end CliffordAnalysis.Comparator.BDeSES08c
