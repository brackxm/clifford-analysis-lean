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
# [BDeSES08c]: Differential forms in Hermitean Clifford analysis

F. Brackx, H. De Schepper, D. Eelbode and V. Souček, "Differential forms in Hermitean Clifford
analysis," in *Numerical Analysis and Applied Mathematics* (ICNAAM 2008, Psalidi, Kos), AIP
Conference Proceedings **1048**, American Institute of Physics, 2008, pp. 642–646,
doi:10.1063/1.2991008 (bibliographic data from Crossref, which records no volume). Read on the
authors' version, the PDF of 4 pp. (unnumbered; the PDF's pages are cited). p. 1: the Witt basis
and the identification `𝔣ⱼ ↔ ½dz̄ⱼ`, `𝔣ⱼ† ↔ −½dzⱼ`, `∂∧ ↔ d`, `∂· ↔ d*`. p. 2: the four operators
`∂_z ∧ ↔ −½∂`, …, the flat Kähler metric, `Ω`, `U`, `Ω̃ ∧`, `ω̃ ∧`, `β`, `βᶜ`. p. 3: the
`(p, q)`-multivector functions, the actions of the four operators, Proposition 1, the derivation
`𝒥` and Lemma 1, the squeeze operators and Lemma 2. p. 4: `[𝒦, ℒ] = 2ℒ`, `[𝒦, ℒᶜ] = −2ℒᶜ`, the
spaces `ℂ_{2n}^{(j,k)}`, the actions of `∂_z`, `∂_z†`, the diagonal and anti-diagonal schemes.

The setting: the differential forms and the multi-vector functions on `ℝ^{2n}` are one ring with
the relations `FormCalculus` of `∂ᵢ`, `xᵢ`, `dxⁱ ∧`, `∂_{xᵢ}⌋` (complex coefficients), `eᵢ ∧ = dxⁱ ∧`,
`eᵢ • = dxⁱ • = −∂_{xᵢ}⌋`, the left Clifford multiplication `eᵢ = eᵢ • + eᵢ ∧` (`cliffordSystem`); the
Witt dot and wedge operators are `fW`, `fdW`, `fC`, `fdC`, the Hermitean ones `hWedge` (`∂_z ∧`),
`hDot`, `hWedgeDagger`, `hDotDagger`; `∂`, `∂̄ = ∂ᶜ`, `∂*`, `∂̄* = ∂*ᶜ` are `del`, `delBar`, `delStar`,
`delBarStar` (`ClassicalAnalysis/DiracWeyl/HermitianComplexForms.lean`). The Clifford numbers are a
ring with anticommuting square roots of `−1` (`CliffordGens`, `ℂ_{2n}` = `complexEucGens`).

Where the formal statement departs from the paper:

* `𝓔^{p,q}` is the joint eigenspace of the number operators `P = 2∑ 𝔣ⱼ† ∧ 𝔣ⱼ •`,
  `Q = 2∑ 𝔣ⱼ ∧ 𝔣ⱼ† •` with eigenvalues `p`, `q` (`IsBidegree`, integer labels); in the Grassmann
  model it is the span of the `𝔣†_A ∧ 𝔣_B` with function coefficients;
* the right multiplication by `eᵢ` is `(dxⁱ ∧ + ∂_{xᵢ}⌋) ∘ γ`, `γ` the main involution, taken as an
  operator commuting with the derivatives with `γF = (−1)^{p+q}F` (any `ε ≠ 0`);
* `Ω = (i/2)∂∂ᶜU` and `Ω̃ ∧ = (i/2)(−2∂_z ∧)(2∂_z† ∧)|z|²` are stated as operators applied to a
  constant `ψ`; `ω̃ ∧ = n/2 − β = βᶜ − n/2` as the identity of the bivector `Ω/(2i)` (`fundForm`)
  in the Clifford algebra, the multiplication operators `β`, `βᶜ` having it as bivector part;
* `𝒥`, `𝒦` act on the values; the eigenvalue property of `𝒥` on the Grassmann basis is stated
  for the Clifford products `𝔣_{a₁}† ⋯ 𝔣_{bq}` in any order (whose combinations are the wedge
  products), `∂_z : ℂ_{2n}^{(j,k)} → ℂ_{2n}^{(j−1,k−1)}` on `A`-valued polynomials (`HPoly`);
  the ranges `−n ≤ j, k ≤ n` and the direct sums `ℂ_{2n}^{(j)} = ⨁ₖ ℂ_{2n}^{(j,k)}`,
  `ℂ_{2n} = ⨁ ⋀^{p,q}` are not formalized;
* the complex structure `J₀`, the projections `½(1 ± iJ₀)` and the holomorphy of the `h`-monogenic
  functions with values in the extreme homogeneous parts of spinor space are recalled from
  [BBDeSESS07] and [BBDeSESS07b] (`Literature/BrackxEtAl2007HermiteanComplexStructure.lean`,
  `Literature/BrackxEtAl2007HermiteanSplitting.lean`), not restated.

The section *Errata* states the printed forms the library refutes (`decisions.md` D25): the
potential `U = ½|z|²` of `Ω = (i/2)∂∂ᶜU` (p. 2; the potential is `|z|²`, as the paper's own
`Ω̃ ∧` uses), and the diagonal `j − k = 2t − n`, anti-diagonal `j + k = 2s − n` (p. 4; with `s` the
eigenvalue of `β` from the right and `t` that of `βᶜ` from the left, as the paper says, they are
`j − k = 2s − n` and `j + k = 2t − n`).

This file is [BDeSES08c]'s reference key: `references.md` points here and records how the paper
was read.
-/

@[expose] public section

noncomputable section

open ClassicalAnalysis

namespace CliffordAnalysis.BDeSES08c

section Forms

variable {n : ℕ}

/-! ## Introduction (pp. 1–2) -/

/-- **[BDeSES08c], p. 1**: the Witt basis `𝔣ⱼ𝔣ₖ + 𝔣ₖ𝔣ⱼ = 0 = 𝔣ⱼ†𝔣ₖ† + 𝔣ₖ†𝔣ⱼ†`,
`𝔣ⱼ𝔣ₖ† + 𝔣ₖ†𝔣ⱼ = δⱼₖ`. -/
theorem introduction_witt {A : Type*} [Ring A] [Algebra ℂ A] (𝔊 : CliffordGens A (n + n))
    (j k : Fin n) :
    𝔊.witt j * 𝔊.witt k + 𝔊.witt k * 𝔊.witt j = 0 ∧
      𝔊.wittDagger j * 𝔊.wittDagger k + 𝔊.wittDagger k * 𝔊.wittDagger j = 0 ∧
      𝔊.witt j * 𝔊.wittDagger k + 𝔊.wittDagger k * 𝔊.witt j = if j = k then 1 else 0 :=
  ⟨𝔊.witt_anticomm j k, 𝔊.wittDagger_anticomm j k, 𝔊.witt_mul_wittDagger_add j k⟩

section

variable {R : Type*} [Ring R] [Algebra ℂ R] (T : FormCalculus R (n + n))

/-- **[BDeSES08c], p. 1**: with `eⱼ ↔ dxⱼ`, `e_{n+j} ↔ dyⱼ`, `𝔣ⱼ ↔ ½dz̄ⱼ` and `𝔣ⱼ† ↔ −½dzⱼ`, in their
wedge and dot parts (`dz̄ⱼ • = −2∂_{zⱼ}⌋`, `dzⱼ • = −2∂_{z̄ⱼ}⌋`), and `𝔣ⱼ = 𝔣ⱼ • + 𝔣ⱼ ∧`. -/
theorem introduction_identification (j : Fin n) :
    T.fW j = (1 / 2 : ℂ) • T.dzcW j ∧ T.fdW j = (-(1 / 2) : ℂ) • T.dzW j ∧
      T.fC j = (1 / 2 : ℂ) • ((-2 : ℂ) • T.czC j) ∧ T.fdC j = (-(1 / 2) : ℂ) • ((-2 : ℂ) • T.czcC j) ∧
      T.cliffordSystem.witt j = T.fW j + T.fC j ∧
      T.cliffordSystem.wittDagger j = T.fdW j + T.fdC j :=
  ⟨rfl, rfl, T.fC_eq_czC j, T.fdC_eq_czcC j, T.cliffordSystem_witt j, T.cliffordSystem_wittDagger j⟩

omit [Algebra ℂ R] in
/-- **[BDeSES08c], p. 1**: `∂ ∧ ↔ d`, `∂ · ↔ d*`, so `∂_X = d + d*`. -/
theorem introduction_dirac : T.cliffordSystem.dirac = T.d + T.dStar :=
  T.cliffordSystem_dirac

/-- **[BDeSES08c], p. 2**: `∂_z ∧ ↔ −½∂`, `∂_z · ↔ −½∂*ᶜ`, `∂_z† ∧ ↔ ½∂ᶜ`, `∂_z† · ↔ ½∂*`. -/
theorem introduction_operators :
    T.hWedge = (-(1 / 2) : ℂ) • T.del ∧ T.hDot = (-(1 / 2) : ℂ) • T.delBarStar ∧
      T.hWedgeDagger = (1 / 2 : ℂ) • T.delBar ∧ T.hDotDagger = (1 / 2 : ℂ) • T.delStar :=
  ⟨T.hWedge_eq_del, T.hDot_eq_delBarStar, T.hWedgeDagger_eq_delBar, T.hDotDagger_eq_delStar⟩

/-! ## The flat Kähler metric (p. 2) -/

/-- **[BDeSES08c], p. 2**: `Ω = (i/2) ∑ dzⱼ ∧ dz̄ⱼ = ∑ dxⱼ ∧ dyⱼ`. -/
theorem kaehler_fundamental_form :
    T.lefschetz = (Complex.I / 2) • ∑ j, T.dzW j * T.dzcW j :=
  T.lefschetz_eq_dz

end

/-- **[BDeSES08c], p. 2**, corrected (`kaehler_potential_printed`): `Ω = (i/2)∂∂ᶜ|z|²`, on a
constant `ψ`. -/
theorem kaehler_potential {M : Type*} [AddCommGroup M] [Module ℂ M]
    (T : FormCalculus (Module.End ℂ M) (n + n)) {ψ : M} (hψ : ∀ i, T.D i ψ = 0) :
    ((Complex.I / 2) • (T.del * T.delBar * T.cliffordSystem.hNormSq)) ψ = T.lefschetz ψ :=
  T.del_delBar_normSq_apply hψ

section

variable {R : Type*} [Ring R] [Algebra ℂ R] (T : FormCalculus R (n + n))

/-- **[BDeSES08c], p. 2**: `|z|² = zz† + z†z` (`U = ½|z|² = ½(zz† + z†z)`). -/
theorem kaehler_U :
    T.cliffordSystem.hz * T.cliffordSystem.hzDagger + T.cliffordSystem.hzDagger * T.cliffordSystem.hz =
      T.cliffordSystem.hNormSq :=
  T.cliffordSystem.hz_mul_hzDagger_add

end

/-- **[BDeSES08c], p. 2**: `Ω̃ ∧ = (i/2)(−2∂_z ∧)(2∂_z† ∧)|z|²`, on a constant `ψ`. -/
theorem kaehler_multivector {M : Type*} [AddCommGroup M] [Module ℂ M]
    (T : FormCalculus (Module.End ℂ M) (n + n)) {ψ : M} (hψ : ∀ i, T.D i ψ = 0) :
    T.lefschetz ψ = ((Complex.I / 2) • (((-2 : ℂ) • T.hWedge) * ((2 : ℂ) • T.hWedgeDagger) *
      T.cliffordSystem.hNormSq)) ψ :=
  T.lefschetz_apply_eq hψ

section

variable {R : Type*} [Ring R] [Algebra ℂ R] (T : FormCalculus R (n + n))

/-- **[BDeSES08c], p. 2**: `Ω̃ ∧ = (2/i) ∑ 𝔣ⱼ† ∧ 𝔣ⱼ ∧ = ∑ eⱼ ∧ e_{n+j} ∧`, `2/i = −2i`. -/
theorem kaehler_witt : T.lefschetz = (-2 * Complex.I) • ∑ j, T.fdW j * T.fW j :=
  T.lefschetz_eq_witt

end

/-- **[BDeSES08c], p. 2**: `ω̃ = Ω̃/(2i) = n/2 − β = βᶜ − n/2`, `β = ∑ 𝔣ⱼ†𝔣ⱼ`, `βᶜ = ∑ 𝔣ⱼ𝔣ⱼ†`. -/
theorem kaehler_omega {A : Type*} [Ring A] [Algebra ℂ A] (𝔊 : CliffordGens A (n + n)) :
    (1 / (2 * Complex.I)) • 𝔊.fundForm = (n / 2 : ℂ) • (1 : A) - 𝔊.spinElt ∧
      (1 / (2 * Complex.I)) • 𝔊.fundForm = 𝔊.spinEltC - (n / 2 : ℂ) • (1 : A) :=
  𝔊.fundForm_div n rfl

/-! ## Multivector functions in the Hermitean setting (p. 3) -/

section Bidegree

variable {M : Type*} [AddCommGroup M] [Module ℂ M] (T : FormCalculus (Module.End ℂ M) (n + n))

/-- **[BDeSES08c], p. 3**: `∂_z† ∧ : 𝓔^{p,q} → 𝓔^{p,q+1}`, `∂_z† · : 𝓔^{p,q} → 𝓔^{p−1,q}`,
`∂_z ∧ : 𝓔^{p,q} → 𝓔^{p+1,q}`, `∂_z · : 𝓔^{p,q} → 𝓔^{p,q−1}`. -/
theorem multivector_actions {p q : ℤ} {F : M} (hF : T.IsBidegree p q F) :
    T.IsBidegree p (q + 1) (T.hWedgeDagger F) ∧ T.IsBidegree (p - 1) q (T.hDotDagger F) ∧
      T.IsBidegree (p + 1) q (T.hWedge F) ∧ T.IsBidegree p (q - 1) (T.hDot F) :=
  ⟨hF.hWedgeDagger, hF.hDotDagger, hF.hWedge, hF.hDot⟩

/-- **[BDeSES08c, Proposition 1 (i)], p. 3**: a `(p, q)`-multivector function is Hermitean
monogenic iff `∂_z† ∧ F = ∂_z† · F = ∂_z ∧ F = ∂_z · F = 0`. -/
theorem proposition_1_i {p q : ℤ} {F : M} (hF : T.IsBidegree p q F) :
    T.cliffordSystem.hDirac F = 0 ∧ T.cliffordSystem.hDiracDagger F = 0 ↔
      T.hWedgeDagger F = 0 ∧ T.hWedge F = 0 ∧ T.hDotDagger F = 0 ∧ T.hDot F = 0 :=
  (T.dirac_eq_zero_iff hF).2.2

/-- **[BDeSES08c, Proposition 1 (ii)], p. 3**: for a `(p, q)`-multivector function, Euclidean left
and right `∂`-monogenicity and Hermitean left and right `(∂_z, ∂_z†)`-monogenicity coincide. -/
theorem proposition_1_ii {p q : ℤ} {F : M} (hF : T.IsBidegree p q F) {γ : Module.End ℂ M}
    (hγ : ∀ i, γ * T.D i = T.D i * γ) {ε : ℂ} (hε : ε ≠ 0) (hγF : γ F = ε • F) :
    (T.cliffordSystem.dirac F = 0 ↔ T.rightDirac γ F = 0) ∧
      (T.cliffordSystem.dirac F = 0 ↔
        T.cliffordSystem.hDirac F = 0 ∧ T.cliffordSystem.hDiracDagger F = 0) ∧
      (T.cliffordSystem.dirac F = 0 ↔ T.rightHDirac γ F = 0 ∧ T.rightHDiracDagger γ F = 0) := by
  have h := T.dirac_eq_zero_iff hF; have h' := T.right_monogenic_iff hF hγ hε hγF
  exact ⟨h.1.trans h'.1.symm, h.1.trans h.2.2.symm, h.1.trans h'.2.symm⟩

end Bidegree

end Forms

/-! ## A fundamental operator (p. 3) -/

section Clifford

variable {A : Type*} [Ring A] [Algebra ℂ A] {n : ℕ} (𝔊 : CliffordGens A (n + n))

/-- **[BDeSES08c], p. 3**: `𝒥` is a derivation with `𝒥[𝔣ⱼ] = 𝔣ⱼ`, `𝒥[𝔣ⱼ†] = −𝔣ⱼ†`. -/
theorem section_3_derivation (x y : A) (j : Fin n) :
    𝔊.derivJ (x * y) = 𝔊.derivJ x * y + x * 𝔊.derivJ y ∧ 𝔊.derivJ (𝔊.witt j) = 𝔊.witt j ∧
      𝔊.derivJ (𝔊.wittDagger j) = -𝔊.wittDagger j :=
  ⟨𝔊.derivJ_mul x y, 𝔊.derivJ_witt j, 𝔊.derivJ_wittDagger j⟩

/-- **[BDeSES08c], p. 3**: `𝒥[F^{p,q}] = (q − p)F^{p,q}` on a product of `p` of the `𝔣†`'s and `q`
of the `𝔣`'s. -/
theorem section_3_eigen (l : List (Bool × Fin n)) :
    𝔊.derivJ (l.map fun x => 𝔊.wittOf x.1 x.2).prod =
      (((l.countP fun x => !x.1 : ℕ) : ℂ) - ((l.countP fun x => x.1 : ℕ) : ℂ)) •
        (l.map fun x => 𝔊.wittOf x.1 x.2).prod :=
  𝔊.derivJ_prod l

/-- **[BDeSES08c, Lemma 1], p. 3**: `𝒥[λ] = [ω, λ] = [βᶜ, λ] = [λ, β]`, `ω = n/2 − β`. -/
theorem lemma_1 (x : A) :
    𝔊.derivJ x = ((n / 2 : ℂ) • (1 : A) - 𝔊.spinElt) * x - x * ((n / 2 : ℂ) • (1 : A) - 𝔊.spinElt) ∧
      𝔊.derivJ x = 𝔊.spinEltC * x - x * 𝔊.spinEltC ∧ 𝔊.derivJ x = x * 𝔊.spinElt - 𝔊.spinElt * x :=
  ⟨(𝔊.derivJ_eq x).1, (𝔊.derivJ_eq x).2, 𝔊.derivJ_apply x⟩

/-! ## A representation of `𝔰𝔩(2, ℂ)` on `ℂ_{2n}` (pp. 3–4) -/

/-- **[BDeSES08c, Lemma 2], p. 3**: `𝒦[λ] = {ω̃, λ} = nλ − {β, λ} = {βᶜ, λ} − nλ = βᶜλ − λβ`. -/
theorem lemma_2 (x : A) :
    𝔊.squeezeK x = ((n / 2 : ℂ) • (1 : A) - 𝔊.spinElt) * x + x * ((n / 2 : ℂ) • (1 : A) - 𝔊.spinElt) ∧
      𝔊.squeezeK x = (n : A) * x - (𝔊.spinElt * x + x * 𝔊.spinElt) ∧
      𝔊.squeezeK x = 𝔊.spinEltC * x + x * 𝔊.spinEltC - (n : A) * x ∧
      𝔊.squeezeK x = 𝔊.spinEltC * x - x * 𝔊.spinElt :=
  ⟨(𝔊.squeezeK_eq x).2.2.2, (𝔊.squeezeK_eq x).1, (𝔊.squeezeK_eq x).2.1, (𝔊.squeezeK_eq x).2.2.1⟩

/-- **[BDeSES08c], p. 4**: `[𝒦, ℒ] = 2ℒ` and `[𝒦, ℒᶜ] = −2ℒᶜ`. -/
theorem section_4_sl2 (x : A) :
    𝔊.squeezeK (𝔊.squeezeL x) - 𝔊.squeezeL (𝔊.squeezeK x) = (2 : ℂ) • 𝔊.squeezeL x ∧
      𝔊.squeezeK (𝔊.squeezeLC x) - 𝔊.squeezeLC (𝔊.squeezeK x) = (-2 : ℂ) • 𝔊.squeezeLC x :=
  ⟨𝔊.squeezeK_squeezeL x, 𝔊.squeezeK_squeezeLC x⟩

/-! ## (Anti-)diagonal spinor spaces (p. 4) -/

/-- **[BDeSES08c], p. 4**: `∂_z : ℂ_{2n}^{(j,k)} → ℂ_{2n}^{(j−1,k−1)}` and
`∂_z† : ℂ_{2n}^{(j,k)} → ℂ_{2n}^{(j+1,k+1)}`, on `A`-valued polynomials. -/
theorem section_4_dirac {F : HPoly A n} {j k : ℂ} (hj : valueOp 𝔊.derivJ F = j • F)
    (hk : valueOp 𝔊.squeezeK F = k • F) :
    (valueOp 𝔊.derivJ ((hPolyDW 𝔊).hDirac F) = (j - 1) • (hPolyDW 𝔊).hDirac F ∧
      valueOp 𝔊.squeezeK ((hPolyDW 𝔊).hDirac F) = (k - 1) • (hPolyDW 𝔊).hDirac F) ∧
    (valueOp 𝔊.derivJ ((hPolyDW 𝔊).hDiracDagger F) = (j + 1) • (hPolyDW 𝔊).hDiracDagger F ∧
      valueOp 𝔊.squeezeK ((hPolyDW 𝔊).hDiracDagger F) = (k + 1) • (hPolyDW 𝔊).hDiracDagger F) :=
  hDirac_shift 𝔊 hj hk

/-- **[BDeSES08c], p. 4**, corrected (`section_4_diagonal_printed`): with `s` the eigenvalue of `β`
from the right and `t` that of `βᶜ` from the left, the diagonal is `j − k = 2s − n` and the
anti-diagonal `j + k = 2t − n`. -/
theorem section_4_diagonal {x : A} (hx : x ≠ 0) {s t j k : ℂ} (hs : x * 𝔊.spinElt = s • x)
    (ht : 𝔊.spinEltC * x = t • x) (hj : 𝔊.derivJ x = j • x) (hk : 𝔊.squeezeK x = k • x) :
    j - k = 2 * s - n ∧ j + k = 2 * t - n :=
  𝔊.diagonal_of_eigen hx hs ht hj hk

/-- **[BDeSES08c], p. 4**: the spinor space `ℂ_{2n} I` is an eigenspace of `β` from the right. -/
theorem section_4_spinor (x : A) : x * 𝔊.hermIdem * 𝔊.spinElt = (0 : ℂ) • (x * 𝔊.hermIdem) := by
  rw [mul_assoc, 𝔊.hermIdem_spinElt.1, zero_smul, zero_smul, mul_zero]

end Clifford

/-! ## Errata -/

section Errata

/-- **[BDeSES08c], p. 2**, as printed: `Ω = (i/2)∂∂ᶜU` with `U = ½|z|²`. It fails on the constant
form `1` for `n ≥ 1`: `(i/2)∂∂ᶜU = ½Ω` (`kaehler_potential`). -/
theorem kaehler_potential_printed (n : ℕ) :
    (polyFormCalculus (n + 1)).lefschetz (formsVacuum (n + 1)) ≠
      ((Complex.I / 2) • ((polyFormCalculus (n + 1)).del * (polyFormCalculus (n + 1)).delBar *
        ((1 / 2 : ℂ) • (polyFormCalculus (n + 1)).cliffordSystem.hNormSq))) (formsVacuum (n + 1)) :=
  not_lefschetz_eq_del_delBar_halfNormSq n

/-- **[BDeSES08c], p. 4**, as printed: the diagonal `j − k = 2t − n` and the anti-diagonal
`j + k = 2s − n`, `s` the eigenvalue of `β` from the right and `t` that of `βᶜ` from the left. Both
fail in `ℂ_{2n}`, `n ≥ 1`, at `λ = I` (`s = 0`, `t = n`, `j = 0`, `k = n`). -/
theorem section_4_diagonal_printed (n : ℕ) :
    ¬ (complexEucGens (n + 1 + (n + 1))).DiagonalPrinted :=
  fun h => Nat.succ_ne_zero n ((complexEucGens _).diagonal_printed hermIdem_ne_zero h)

end Errata

end CliffordAnalysis.BDeSES08c
