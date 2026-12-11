/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.DiracWeyl.HermitianMonogenicProjection
public import CliffordAnalysis.Hermitian.SpinorDegreeDimension
public import CliffordAnalysis.Hermitian.ComplexStructureCover
public import CliffordAnalysis.Hermitian.UnitaryAction

/-!
# [BDeSES08b]: Explicit formulae for the Hermitean monogenic projection operator

F. Brackx, H. De Schepper, D. Eelbode and V. Souček, "Explicit formulae for the Hermitean
monogenic projection operator," in *Numerical Analysis and Applied Mathematics* (ICNAAM 2008,
Psalidi, Kos), AIP Conference Proceedings **1048**, American Institute of Physics, 2008,
pp. 658–661, doi:10.1063/1.2991013 (bibliographic data from Crossref, which records no volume; the
volume is that of the proceedings, as for [BDeSES08]). Read on the authors' version, the PDF of
4 pp. (unnumbered; the PDF's pages are cited). pp. 1–2: basic elements of Hermitean Clifford
analysis, Definition 1, `Spin_J(2n)`. pp. 2–3: the Fischer decomposition, (1)–(5). pp. 3–4: the
`h`-monogenic projection operator, (6) and the coefficients `α_{ij}`.

The setting: a Dirac–Weyl system on `ℝ^{n+n}` (`ClassicalAnalysis.DiracWeylSystem`) over a complex
algebra, with the Hermitean operators `Z = z`, `Z† = z†`, `∂_Z = ∂_z`, `∂_Z† = ∂_z†`, `|Z|²` and
`β = ∑ⱼ 𝔣ⱼ†𝔣ⱼ`; the polynomials are its realization `ℂ[z, zᶜ] ⊗ A` (`HPoly A n`, `hPolyDW 𝔊`),
`A` a complex algebra with Clifford generators `𝔊` (`ℂ_{2n}` among them). `P_{a,b,k}` is
`hPolySpin 𝔊 a b (n − k)` (the spinor degree `v = n − k` of [BDS10]: `β = k`, `S^{(k)} =
(CΛ†ₙ)^{(k)} I`), `H_{a,b,k}` is `hHarmSpin`, `M_{a,b,k}` is `hMonSpin`; the words `(Z)_j =
Z Z† Z ⋯` and `(∂_Z)_j = ∂_Z ∂_Z† ∂_Z ⋯` are `altWord`; the operator of (6) is `hMonProj`, its
coefficients `hAlpha11`, `hAlpha12`, `hAlpha21`, `hAlpha22`.

Where the formal statement departs from the paper:

* "`S^{(k)}`-valued" is read as `β p = k p` on `A`-valued polynomials, as in [BDeSES10], [BDS10]
  and [BDeSLS10];
* (1), (5) and the uniqueness in (6) are stated for `A` with a basis in which the generators are
  skew (`ℂ_{2n}`), and (1), (2), (5) for `n ≥ 1`; the decompositions are sums together with
  independence (`iSupIndep`), over all `l ∈ ℕ`, the pieces beyond `min(a, b)` being `{0}`;
* (2) quotes "well-known explicit expressions" for `α_l` from [DX01]; they are stated as
  `α_l = (−1)^l/(4^l l! (N − 2)(N − 3) ⋯ (N − l − 1))`, `N = n + a + b`, and proved from the
  `𝔰𝔩(2)` of `(|Z|², Δ)`;
* (3) is [BDS10, (8)] with the last operator `c₁ Z Z† − c₂ Z† Z`; the formulae (4) are stated at
  `H_{a,b,k}` (for `H_{a−l,b−l,k}` replace `a`, `b` by `a − l`, `b − l`), for `c₁, c₂ ≠ 0`, where
  they are defined;
* in (6) "the `h`-monogenic projection of `P`" is read as: `π P` is `h`-monogenic and
  `P − π P ∈ Z P_{a−1,b,k+1} + Z† P_{a,b−1,k−1}`, which every piece of (5) other than
  `M_{a,b,k}` is (`section_3_projection`), so that `π P` is the component `M_{a,b,k}` of (5);
* the invariance of the Dirac operators under `Spin(m)` is the recalled [BDS82] (not stated
  here); the `U(n)`-representations `S^{(k)}` and the "representation theoretic considerations"
  behind (3) are not formalized.

The section *Errata* states the printed forms the library refutes (`decisions.md` D25): the
factors `1/c₁`, `1/c₂` of `M_{a−l−1,b−l,k+1}`, `M_{a−l,b−l−1,k−1}` (for `1/(1 + c₁)`,
`1/(1 + c₂)`) and the first factor `1 − (1/c₁) Z Z† − (1/c₂) ∂_Z∂_Z†` of (4) (for
`1 − Z∂_Z/(1 + c₁) − Z†∂_Z†/(1 + c₂)`), all on p. 3.

This file is [BDeSES08b]'s reference key: `references.md` points here and records how the paper
was read.
-/

@[expose] public section

noncomputable section

open ClassicalAnalysis
open scoped TensorProduct

namespace CliffordAnalysis.BDeSES08b

/-! ## Basic elements of Hermitean Clifford analysis (pp. 1–2) -/

/-- **[BDeSES08b], p. 1**: `eⱼ² = −1` and `eⱼeₖ + eₖeⱼ = 0` for `j ≠ k`. -/
theorem section_1_clifford {R : Type*} [Ring R] {m : ℕ} (𝔊 : CliffordGens R m) (i j : Fin m) :
    𝔊.G i * 𝔊.G i = -1 ∧ (i ≠ j → 𝔊.G i * 𝔊.G j + 𝔊.G j * 𝔊.G i = 0) :=
  ⟨𝔊.G_sq i, fun h => by rw [𝔊.G_anticomm i j h, neg_add_cancel]⟩

/-- **[BDeSES08b], p. 2**: the Witt basis `𝔣ⱼ = ½(eⱼ − i e_{n+j})`, `𝔣ⱼ† = −½(eⱼ + i e_{n+j})`,
`𝔣ⱼ𝔣ₖ + 𝔣ₖ𝔣ⱼ = 0 = 𝔣ⱼ†𝔣ₖ† + 𝔣ₖ†𝔣ⱼ†` and `𝔣ⱼ𝔣ₖ† + 𝔣ₖ†𝔣ⱼ = δⱼₖ`. -/
theorem section_1_witt {R : Type*} [Ring R] [Algebra ℂ R] {n : ℕ} (S : DiracWeylSystem R (n + n))
    (j k : Fin n) :
    S.witt j = (1 / 2 : ℂ) • (S.G (Fin.castAdd n j) - Complex.I • S.G (Fin.natAdd n j)) ∧
    S.wittDagger j = -((1 / 2 : ℂ) • (S.G (Fin.castAdd n j) + Complex.I • S.G (Fin.natAdd n j))) ∧
    S.witt j * S.witt k + S.witt k * S.witt j = 0 ∧
    S.wittDagger j * S.wittDagger k + S.wittDagger k * S.wittDagger j = 0 ∧
    S.witt j * S.wittDagger k + S.wittDagger k * S.witt j = if j = k then 1 else 0 :=
  ⟨S.witt_eq j, S.wittDagger_eq j, S.witt_anticomm j k, S.wittDagger_anticomm j k,
    S.witt_mul_wittDagger_add j k⟩

/-- **[BDeSES08b], p. 2**: `X = Z − Z†`, `∂_X = 2(∂_Z† − ∂_Z)`, `∂_{X|} = −2i(∂_Z† + ∂_Z)`,
`Z² = (Z†)² = ∂_Z² = (∂_Z†)² = 0`, `Δ = 4(∂_Z∂_Z† + ∂_Z†∂_Z)` and `Z Z† + Z† Z = |Z|²`. -/
theorem section_1_hermitean {R : Type*} [Ring R] [Algebra ℂ R] {n : ℕ}
    (S : DiracWeylSystem R (n + n)) :
    S.pos = S.hz - S.hzDagger ∧ S.dirac = (2 : ℂ) • (S.hDiracDagger - S.hDirac) ∧
    S.twistedDirac = (-2 * Complex.I) • (S.hDiracDagger + S.hDirac) ∧
    S.hz * S.hz = 0 ∧ S.hzDagger * S.hzDagger = 0 ∧ S.hDirac * S.hDirac = 0 ∧
    S.hDiracDagger * S.hDiracDagger = 0 ∧
    S.laplacian = (4 : ℂ) • (S.hDirac * S.hDiracDagger + S.hDiracDagger * S.hDirac) ∧
    S.hz * S.hzDagger + S.hzDagger * S.hz = S.hNormSq :=
  ⟨S.pos_eq, S.dirac_eq, S.twistedDirac_eq, S.hz_mul_hz, S.hzDagger_mul_hzDagger,
    S.hDirac_mul_hDirac, S.hDiracDagger_mul_hDiracDagger, S.laplacian_eq, S.hz_mul_hzDagger_add⟩

/-- **[BDeSES08b, Definition 1], p. 2**: `g` is `h`-monogenic, `∂_Z g = 0 = ∂_Z† g`, if and only if
`∂_X g = 0 = ∂_{X|} g` (smooth `ℂ_{2n}`-valued functions on `ℝ^{2n}`). -/
theorem definition_1 {n : ℕ} (g : cliffordSmoothFun (n + n)) :
    (smoothDiracWeylC (n + n)).hDirac • g = 0 ∧ (smoothDiracWeylC (n + n)).hDiracDagger • g = 0 ↔
      (smoothDiracWeylC (n + n)).dirac • g = 0 ∧
        (smoothDiracWeylC (n + n)).twistedDirac • g = 0 :=
  ((smoothDiracWeylC (n + n)).dirac_twistedDirac_eq_zero_iff g).symm

/-- **[BDeSES08b, Definition 1], p. 2**, on polynomials: `∂_Z F = 0 = ∂_Z† F` if and only if
`∂_X F = 0 = ∂_{X|} F`. -/
theorem definition_1_poly {n : ℕ} {A : Type*} [Ring A] [Algebra ℂ A]
    (𝔊 : CliffordGens A (n + n)) (F : HPoly A n) :
    (hPolyDW 𝔊).hDirac • F = 0 ∧ (hPolyDW 𝔊).hDiracDagger • F = 0 ↔
      (hPolyDW 𝔊).dirac • F = 0 ∧ (hPolyDW 𝔊).twistedDirac • F = 0 :=
  ((hPolyDW 𝔊).dirac_twistedDirac_eq_zero_iff F).symm

/-- **[BDeSES08b], p. 2**: `Spin_J(2n) = {s ∈ Spin(2n) : s s_J = s_J s}`, `s_J ∈ Spin(2n)` with
`χ[s_J] = J` (`s_J eⱼ s̄_J = −e_{n+j}`, `s_J e_{n+j} s̄_J = eⱼ`). -/
theorem section_1_spinJ {n : ℕ} (s : EuclideanCliffordAlgebra (n + n)) :
    (s ∈ spinJ n ↔ s ∈ spinGroup (euclideanQuadraticForm (n + n)) ∧ s * sJ n = sJ n * s) ∧
      sJ n ∈ spinGroup (euclideanQuadraticForm (n + n)) ∧
      ∀ k : Fin n, sJ n * euclideanCliffordGenerator (Fin.castAdd n k) * star (sJ n) =
          -euclideanCliffordGenerator (Fin.natAdd n k) ∧
        sJ n * euclideanCliffordGenerator (Fin.natAdd n k) * star (sJ n) =
          euclideanCliffordGenerator (Fin.castAdd n k) :=
  ⟨Iff.rfl, sJ_mem_spinGroup, fun k => ⟨sJ_conj_castAdd k, sJ_conj_natAdd k⟩⟩

/-- **[BDeSES08b], p. 2**: the Hermitean Dirac operators commute with the action `L(s)` of
`s ∈ Spin_J(2n)`. -/
theorem section_1_invariance {n : ℕ} {s : EuclideanCliffordAlgebra (n + n)} (hs : s ∈ spinJ n) :
    (smoothDiracWeylC (n + n)).hDirac * smoothSpinL ⟨s, hs.1⟩ =
        smoothSpinL ⟨s, hs.1⟩ * (smoothDiracWeylC (n + n)).hDirac ∧
      (smoothDiracWeylC (n + n)).hDiracDagger * smoothSpinL ⟨s, hs.1⟩ =
        smoothSpinL ⟨s, hs.1⟩ * (smoothDiracWeylC (n + n)).hDiracDagger :=
  ⟨hDirac_comm_smoothSpinL (mem_unitarySpin_of_mem_spinJ hs),
    hDiracDagger_comm_smoothSpinL (mem_unitarySpin_of_mem_spinJ hs)⟩

/-! ## The Fischer decomposition (pp. 2–3) -/

section Fischer

variable {n : ℕ} {A : Type*} [Ring A] [Algebra ℂ A] (𝔊 : CliffordGens A (n + n))

/-- **[BDeSES08b, §2], p. 2**: `P(ℝ^{2n}; S) = ⨁_{k=0}^{n} ⨁_{a,b} P_{a,b,k}`: the pieces are
independent and span. -/
theorem section_2_decomposition :
    DirectSum.IsInternal (fun x : ℤ × ℤ × ℤ => hPolySpin 𝔊 x.1 x.2.1 x.2.2) ∧
    ∀ a b : ℤ, hPolyHom A n a b ≤ ⨆ v ∈ Finset.Icc 0 (n : ℤ), hPolySpin 𝔊 a b v :=
  ⟨isInternal_hPolySpin 𝔊, hPolyHom_le_iSup_hPolySpin 𝔊⟩

/-- **[BDeSES08b, (1)], p. 3**: `P_{a,b,k} = ∑_{l=0}^{min(a,b)} |Z|^{2l} H_{a−l,b−l,k}`, the sum and
its independence (`n ≥ 1`). -/
theorem equation_1 [FiniteDimensional ℂ A] {ι : Type*} [Fintype ι] (bA : Module.Basis ι ℂ A)
    (hn : 0 < n) (a b v : ℤ) :
    ⨆ l, radialPiece 𝔊 a b v l = hPolySpin 𝔊 a b v ∧ iSupIndep (radialPiece 𝔊 a b v) :=
  ⟨iSup_radialPiece bA a b v, iSupIndep_radialPiece bA hn a b v⟩

/-- **[BDeSES08b, (1)], p. 3**, the ranges: `|Z|^{2l} H_{a−l,b−l,k} = {0}` for `l > min(a, b)`. -/
theorem equation_1_ranges (a b v : ℤ) (l : ℕ) (hl : min a b < l) : radialPiece 𝔊 a b v l = ⊥ :=
  radialPiece_eq_bot hl

/-- **[BDeSES08b, (2)], p. 3**: for `P ∈ P_{a,b,k}` (`n ≥ 1`), `π^{harm} P = P + ∑_{l=1}^{min(a,b)}
α_l |Z|^{2l} Δ^l P` (`harmProj`), `α_l = (−1)^l/(4^l l! ∏_{i<l} (n + a + b − 2 − i))` (`harmCoeff`),
is harmonic, in `H_{a,b,k}`, and `π^{harm} P − P ∈ |Z|² P_{a−1,b−1,k}`: the `l = 0` term of (1). -/
theorem equation_2 (hn : 0 < n) {a b k : ℕ} {P : HPoly A n}
    (hP : P ∈ hPolySpin 𝔊 a b ((n : ℤ) - k)) :
    harmProj 𝔊 a b P ∈ hHarmSpin 𝔊 a b ((n : ℤ) - k) ∧
      harmProj 𝔊 a b P - P ∈ (hPolySpin 𝔊 (a - 1) (b - 1) ((n : ℤ) - k)).map (hPolyDW 𝔊).hNormSq :=
  harmProj_spec hn hP

/-- **[BDeSES08b, (3)], p. 3**: `H_{a−l,b−l,k} = M_{a−l,b−l,k} + Z M_{a−l−1,b−l,k+1} +
Z† M_{a−l,b−l−1,k−1} + (c₁ Z Z† − c₂ Z† Z) M_{a−l−1,b−l−1,k}`, `c₁ = a − l − 1 + k`,
`c₂ = b − l − 1 + n − k`. -/
theorem equation_3 (a b l k : ℤ) :
    hHarmSpin 𝔊 (a - l) (b - l) (n - k) = hMonSpin 𝔊 (a - l) (b - l) (n - k) ⊔
      (hMonSpin 𝔊 (a - l - 1) (b - l) (n - k - 1)).map (hPolyDW 𝔊).hz ⊔
      (hMonSpin 𝔊 (a - l) (b - l - 1) (n - k + 1)).map (hPolyDW 𝔊).hzDagger ⊔
      (hMonSpin 𝔊 (a - l - 1) (b - l - 1) (n - k)).map
        (((a : ℂ) - l - 1 + k) • ((hPolyDW 𝔊).hz * (hPolyDW 𝔊).hzDagger) -
          ((b : ℂ) - l - 1 + n - k) • ((hPolyDW 𝔊).hzDagger * (hPolyDW 𝔊).hz)) := by
  rw [← hTopC_sub, hHarmSpin_eq_hTopC]

/-- **[BDeSES08b, (3)], p. 3**, the uniqueness: a vanishing sum of elements of the four summands
has all its terms `0`. -/
theorem equation_3_unique {a b v : ℤ} {x₁ x₂ x₃ x₄ : HPoly A n} (h₁ : x₁ ∈ hMonSpin 𝔊 a b v)
    (h₂ : x₂ ∈ (hMonSpin 𝔊 (a - 1) b (v - 1)).map (hPolyDW 𝔊).hz)
    (h₃ : x₃ ∈ (hMonSpin 𝔊 a (b - 1) (v + 1)).map (hPolyDW 𝔊).hzDagger)
    (h₄ : x₄ ∈ (hMonSpin 𝔊 (a - 1) (b - 1) v).map (hTopC 𝔊 a b v))
    (h : x₁ + x₂ + x₃ + x₄ = 0) : x₁ = 0 ∧ x₂ = 0 ∧ x₃ = 0 ∧ x₄ = 0 :=
  hHarmSpin_unique_hTopC h₁ h₂ h₃ h₄ h

/-- **[BDeSES08b, (4)], p. 3**, corrected: for `H ∈ H_{a,b,k}` (`v = n − k`, `0 ≤ v ≤ n`) with
`c₁ = a − 1 + k ≠ 0`, `c₂ = b − 1 + n − k ≠ 0` and
`K = (1 + (c₁ Z Z† − c₂ Z† Z)/(c₁c₂(1 + c₁ + c₂)) ∂_Z∂_Z†) H` (`hFormK`):
`M_{a−1,b−1,k} = −∂_Z∂_Z† H/(c₁c₂(1 + c₁ + c₂))`, `M_{a−1,b,k+1} = ∂_Z K/(1 + c₁)`,
`M_{a,b−1,k−1} = ∂_Z† K/(1 + c₂)` and `M_{a,b,k} = (1 − Z∂_Z/(1 + c₁) − Z†∂_Z†/(1 + c₂)) K` are
`h`-monogenic and give (3). Printed with `1/c₁`, `1/c₂` and `1 − (1/c₁) Z Z† − (1/c₂) ∂_Z∂_Z†`,
refuted in `equation_4_printed_one`, `equation_4_printed_two`, `equation_4_printed`. -/
theorem equation_4 {a b v : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hv0 : 0 ≤ v) (hvn : v ≤ n)
    (hc₁ : (a : ℂ) - 1 + n - v ≠ 0) (hc₂ : (b : ℂ) - 1 + v ≠ 0) {H : HPoly A n}
    (hH : H ∈ hHarmSpin 𝔊 a b v) :
    (-((((a : ℂ) - 1 + n - v) * ((b : ℂ) - 1 + v)) *
        (1 + ((a : ℂ) - 1 + n - v) + ((b : ℂ) - 1 + v)))⁻¹) •
        (hPolyDW 𝔊).hDirac ((hPolyDW 𝔊).hDiracDagger H) ∈ hMonSpin 𝔊 (a - 1) (b - 1) v ∧
      (1 + ((a : ℂ) - 1 + n - v))⁻¹ • (hPolyDW 𝔊).hDirac (hFormK 𝔊 a b v H) ∈
        hMonSpin 𝔊 (a - 1) b (v - 1) ∧
      (1 + ((b : ℂ) - 1 + v))⁻¹ • (hPolyDW 𝔊).hDiracDagger (hFormK 𝔊 a b v H) ∈
        hMonSpin 𝔊 a (b - 1) (v + 1) ∧
      hFormK 𝔊 a b v H -
          (1 + ((a : ℂ) - 1 + n - v))⁻¹ • (hPolyDW 𝔊).hz ((hPolyDW 𝔊).hDirac (hFormK 𝔊 a b v H)) -
          (1 + ((b : ℂ) - 1 + v))⁻¹ •
            (hPolyDW 𝔊).hzDagger ((hPolyDW 𝔊).hDiracDagger (hFormK 𝔊 a b v H)) ∈
        hMonSpin 𝔊 a b v ∧
      H = (hFormK 𝔊 a b v H -
          (1 + ((a : ℂ) - 1 + n - v))⁻¹ • (hPolyDW 𝔊).hz ((hPolyDW 𝔊).hDirac (hFormK 𝔊 a b v H)) -
          (1 + ((b : ℂ) - 1 + v))⁻¹ •
            (hPolyDW 𝔊).hzDagger ((hPolyDW 𝔊).hDiracDagger (hFormK 𝔊 a b v H))) +
        (hPolyDW 𝔊).hz ((1 + ((a : ℂ) - 1 + n - v))⁻¹ • (hPolyDW 𝔊).hDirac (hFormK 𝔊 a b v H)) +
        (hPolyDW 𝔊).hzDagger
          ((1 + ((b : ℂ) - 1 + v))⁻¹ • (hPolyDW 𝔊).hDiracDagger (hFormK 𝔊 a b v H)) +
        hTopC 𝔊 a b v ((-((((a : ℂ) - 1 + n - v) * ((b : ℂ) - 1 + v)) *
          (1 + ((a : ℂ) - 1 + n - v) + ((b : ℂ) - 1 + v)))⁻¹) •
            (hPolyDW 𝔊).hDirac ((hPolyDW 𝔊).hDiracDagger H)) :=
  hHarmSpin_formulae_explicit ha hb hv0 hvn hc₁ hc₂ hH

/-- **[BDeSES08b, (5)], p. 3**: `P_{a,b,k} = ∑_{l=0}^{min(a,b)} (|Z|^{2l} M_{a−l,b−l,k} +
Z |Z|^{2l} M_{a−l−1,b−l,k+1} + Z† |Z|^{2l} M_{a−l,b−l−1,k−1} +
(c₁ Z Z† − c₂ Z† Z) |Z|^{2l} M_{a−l−1,b−l−1,k})`, the sum and its independence (`n ≥ 1`; the
pieces beyond `min(a, b)` are `{0}`). -/
theorem equation_5 [FiniteDimensional ℂ A] {ι : Type*} [Fintype ι] (bA : Module.Basis ι ℂ A)
    (hn : 0 < n) (a b v : ℤ) :
    ⨆ x, fischerHPiece 𝔊 a b v x = hPolySpin 𝔊 a b v ∧ iSupIndep (fischerHPiece 𝔊 a b v) :=
  ⟨iSup_fischerHPiece bA a b v, iSupIndep_fischerHPiece bA hn a b v⟩

end Fischer

/-! ## The `h`-monogenic projection operator (pp. 3–4) -/

section Projection

variable {n : ℕ} {A : Type*} [Ring A] [Algebra ℂ A] (𝔊 : CliffordGens A (n + n))

/-- **[BDeSES08b, §3], p. 3**: `M_{a,b,k}` (`l = 0` in (4)) is the only `h`-monogenic component of
(5): the piece `(0, 0)` is `M_{a,b,k}`, every other piece lies in
`Z P_{a−1,b,k+1} + Z† P_{a,b−1,k−1}`, which meets `M_{a,b,k}` only in `0` (for `A` with a basis in
which the generators are skew). -/
theorem section_3_projection [FiniteDimensional ℂ A] {ι : Type*} [Fintype ι]
    (bA : Module.Basis ι ℂ A)
    (hG : ∀ a x y, basisInner bA (𝔊.G a * x) y = -basisInner bA x (𝔊.G a * y)) (a b v : ℤ) :
    fischerHPiece 𝔊 a b v (0, 0) = hMonSpin 𝔊 a b v ∧
      (∀ x, x ≠ (0, 0) → fischerHPiece 𝔊 a b v x ≤ hzRangeSpin 𝔊 a b v) ∧
      Disjoint (hMonSpin 𝔊 a b v) (hzRangeSpin 𝔊 a b v) :=
  ⟨fischerHPiece_zero a b v, fun _ hx => fischerHPiece_le_hzRangeSpin hx,
    disjoint_hMonSpin_hzRangeSpin bA hG a b v⟩

/-- **[BDeSES08b], p. 4**, the coefficients for `j = 2ℓ`:
`α₁₁^{(2ℓ)} = (−1)^ℓ/ℓ! · (n + a + b − ℓ − 1)!/(n + a + b − 1)! = α₂₂^{(2ℓ)}`,
`α₁₂^{(2ℓ)} = (−1)^ℓ/ℓ! · (a + k − ℓ)/(a + k) · (n + a + b − ℓ − 1)!/(n + a + b − 1)!`,
`α₂₁^{(2ℓ)} = (−1)^ℓ/ℓ! · (n + b − k − ℓ)/(n + b − k) · (n + a + b − ℓ − 1)!/(n + a + b − 1)!`. -/
theorem equation_6_even (a b k ℓ : ℕ) :
    hAlpha11 n a b k (2 * ℓ) = (-1 : ℂ) ^ ℓ / (ℓ.factorial : ℂ) *
        ((n + a + b - ℓ - 1).factorial / (n + a + b - 1).factorial : ℂ) ∧
      hAlpha22 n a b k (2 * ℓ) = hAlpha11 n a b k (2 * ℓ) ∧
      hAlpha12 n a b k (2 * ℓ) = (-1 : ℂ) ^ ℓ / (ℓ.factorial : ℂ) *
        (((a : ℂ) + k - ℓ) / ((a : ℂ) + k)) *
        ((n + a + b - ℓ - 1).factorial / (n + a + b - 1).factorial : ℂ) ∧
      hAlpha21 n a b k (2 * ℓ) = (-1 : ℂ) ^ ℓ / (ℓ.factorial : ℂ) *
        (((n : ℂ) + b - k - ℓ) / ((n : ℂ) + b - k)) *
        ((n + a + b - ℓ - 1).factorial / (n + a + b - 1).factorial : ℂ) :=
  hAlpha_two_mul n a b k ℓ

/-- **[BDeSES08b], p. 4**, the coefficients for `j = 2ℓ − 1`:
`α₁₁^{(2ℓ−1)} = (−1)^ℓ/(ℓ − 1)! · 1/(a + k) · (n + a + b − ℓ)!/(n + a + b − 1)!`,
`α₂₂^{(2ℓ−1)} = (−1)^ℓ/(ℓ − 1)! · 1/(n + b − k) · (n + a + b − ℓ)!/(n + a + b − 1)!`,
`α₁₂^{(2ℓ−1)} = 0 = α₂₁^{(2ℓ−1)}`. -/
theorem equation_6_odd (a b k : ℕ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    hAlpha11 n a b k (2 * ℓ - 1) = (-1 : ℂ) ^ ℓ / ((ℓ - 1).factorial : ℂ) * (1 / ((a : ℂ) + k)) *
        ((n + a + b - ℓ).factorial / (n + a + b - 1).factorial : ℂ) ∧
      hAlpha22 n a b k (2 * ℓ - 1) = (-1 : ℂ) ^ ℓ / ((ℓ - 1).factorial : ℂ) *
        (1 / ((n : ℂ) + b - k)) * ((n + a + b - ℓ).factorial / (n + a + b - 1).factorial : ℂ) ∧
      hAlpha12 n a b k (2 * ℓ - 1) = 0 ∧ hAlpha21 n a b k (2 * ℓ - 1) = 0 :=
  hAlpha_two_mul_sub_one n a b k hℓ

/-- **[BDeSES08b, (6)], p. 4**: for `P ∈ P_{a,b,k}` (`k ≤ n`),
`π P = P + ∑_{j=1}^{a+b} (α₁₁ (Z)_j (∂_Z)_j + α₁₂ (Z)_j (∂_Z†)_j + α₂₁ (Z†)_j (∂_Z)_j +
α₂₂ (Z†)_j (∂_Z†)_j) P` is `h`-monogenic, in `M_{a,b,k}`, and
`P − π P ∈ Z P_{a−1,b,k+1} + Z† P_{a,b−1,k−1}`: "the correctness of the conjectured form (6)". -/
theorem equation_6 {a b k : ℕ} (hk : k ≤ n) {P : HPoly A n}
    (hP : P ∈ hPolySpin 𝔊 a b ((n : ℤ) - k)) :
    hMonProj 𝔊 a b k P ∈ hMonSpin 𝔊 a b ((n : ℤ) - k) ∧
      P - hMonProj 𝔊 a b k P ∈ hzRangeSpin 𝔊 a b ((n : ℤ) - k) :=
  hMonProj_spec hk hP

/-- **[BDeSES08b, (6)], p. 4**, `π P` is the `h`-monogenic projection: every `h`-monogenic `M` with
`P − M ∈ Z P_{a−1,b,k+1} + Z† P_{a,b−1,k−1}` (as the component `M_{a,b,k}` of (5)) is `π P`. -/
theorem equation_6_unique [FiniteDimensional ℂ A] {ι : Type*} [Fintype ι]
    (bA : Module.Basis ι ℂ A)
    (hG : ∀ a x y, basisInner bA (𝔊.G a * x) y = -basisInner bA x (𝔊.G a * y)) {a b k : ℕ}
    (hk : k ≤ n) {P M : HPoly A n} (hP : P ∈ hPolySpin 𝔊 a b ((n : ℤ) - k))
    (hM : M ∈ hMonSpin 𝔊 a b ((n : ℤ) - k)) (hPM : P - M ∈ hzRangeSpin 𝔊 a b ((n : ℤ) - k)) :
    M = hMonProj 𝔊 a b k P :=
  hMonProj_unique bA hG hk hP hM hPM

end Projection

/-! ## Errata -/

section Errata

variable {n : ℕ}

/-- **[BDeSES08b, (4)], p. 3, `M_{a−l−1,b−l,k+1} = (1/c₁) ∂_Z K` as printed — false**: in the model
`ℂ[z, zᶜ] ⊗ ℂ_{2n}`, `n ≥ 3`, `H = Z g` with `0 ≠ g ∈ M_{0,0,n−1}` has the component `g`, while
`(1/c₁) ∂_Z K = (n − 1)/(n − 2) g`. Corrected (`1/(1 + c₁)`) in `equation_4`. -/
theorem equation_4_printed_one (hn : 3 ≤ n) :
    ¬ ∀ (a b v : ℤ) (H g : HPoly (ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + n)) n),
      H ∈ hHarmSpin (complexEucGens (n + n)) a b v → (a : ℂ) - 1 + n - v ≠ 0 →
      (b : ℂ) - 1 + v ≠ 0 → g ∈ hMonSpin (complexEucGens (n + n)) (a - 1) b (v - 1) →
      H = (hPolyDW (complexEucGens (n + n))).hz g →
        ((a : ℂ) - 1 + n - v)⁻¹ •
          (hPolyDW (complexEucGens (n + n))).hDirac (hFormK (complexEucGens (n + n)) a b v H) = g :=
  not_hFormula_one_printed hn <| by
    simpa using exists_ne_zero_hMonSpin_model (n := n) (v := 1) (by omega) one_pos (by omega)

/-- **[BDeSES08b, (4)], p. 3, `M_{a−l,b−l−1,k−1} = (1/c₂) ∂_Z† K` as printed — false**: in the
model, `n ≥ 3`, `H = Z† g` with `0 ≠ g ∈ M_{0,0,n−2}` has the component `g`, while
`(1/c₂) ∂_Z† K = 2g`. Corrected (`1/(1 + c₂)`) in `equation_4`. -/
theorem equation_4_printed_two (hn : 3 ≤ n) :
    ¬ ∀ (a b v : ℤ) (H g : HPoly (ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + n)) n),
      H ∈ hHarmSpin (complexEucGens (n + n)) a b v → (a : ℂ) - 1 + n - v ≠ 0 →
      (b : ℂ) - 1 + v ≠ 0 → g ∈ hMonSpin (complexEucGens (n + n)) a (b - 1) (v + 1) →
      H = (hPolyDW (complexEucGens (n + n))).hzDagger g →
        ((b : ℂ) - 1 + v)⁻¹ • (hPolyDW (complexEucGens (n + n))).hDiracDagger
          (hFormK (complexEucGens (n + n)) a b v H) = g :=
  not_hFormula_two_printed hn <| by
    simpa using exists_ne_zero_hMonSpin_model (n := n) (v := 2) (by omega) two_pos (by omega)

/-- **[BDeSES08b, (4)], p. 3, `M_{a−l,b−l,k} = (1 − (1/c₁) Z Z† − (1/c₂) ∂_Z∂_Z†) K` as printed —
false**: in the model, `n ≥ 3`, `H = Z g` with `0 ≠ g ∈ M_{0,0,n−1}` has `h`-monogenic component
`0`, while the printed operator gives `Z g − (1/c₁) Z Z† Z g ≠ 0`. Corrected
(`1 − Z∂_Z/(1 + c₁) − Z†∂_Z†/(1 + c₂)`) in `equation_4`. -/
theorem equation_4_printed (hn : 3 ≤ n) :
    ¬ ∀ (a b v : ℤ) (H g : HPoly (ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + n)) n),
      H ∈ hHarmSpin (complexEucGens (n + n)) a b v → (a : ℂ) - 1 + n - v ≠ 0 →
      (b : ℂ) - 1 + v ≠ 0 → g ∈ hMonSpin (complexEucGens (n + n)) (a - 1) b (v - 1) →
      H = (hPolyDW (complexEucGens (n + n))).hz g →
        hFormK (complexEucGens (n + n)) a b v H - ((a : ℂ) - 1 + n - v)⁻¹ •
            (hPolyDW (complexEucGens (n + n))).hz ((hPolyDW (complexEucGens (n + n))).hzDagger
              (hFormK (complexEucGens (n + n)) a b v H)) -
          ((b : ℂ) - 1 + v)⁻¹ • (hPolyDW (complexEucGens (n + n))).hDirac
            ((hPolyDW (complexEucGens (n + n))).hDiracDagger
              (hFormK (complexEucGens (n + n)) a b v H)) = 0 :=
  not_hFormula_four_printed hn <| by
    simpa using exists_ne_zero_hMonSpin_model (n := n) (v := 1) (by omega) one_pos (by omega)

end Errata

end CliffordAnalysis.BDeSES08b
