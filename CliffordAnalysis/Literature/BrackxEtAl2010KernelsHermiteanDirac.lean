/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.DiracWeyl.HermitianKernelFischer

/-!
# [BDeSLS10]: Fischer decompositions of kernels of Hermitean Dirac operators

F. Brackx, H. De Schepper, R. Lávička and V. Souček, "Fischer decompositions of kernels of
Hermitean Dirac operators," in *Numerical Analysis and Applied Mathematics (ICNAAM 2010)*, AIP
Conf. Proc., 2010, pp. 1484–1487, doi:10.1063/1.3498050 (bibliographic data from Crossref, which
records no volume). Read on the authors' version, the TeX source and its PDF (4 pp., unnumbered;
the PDF's pages are cited). pp. 1–2: preliminaries of Hermitean Clifford analysis, (1). pp. 2–4:
Fischer decompositions, (2), Theorem 1, Remark 1, (3), Lemmas 1–2, the proofs.

The setting: a Dirac–Weyl system on `ℝ^{n+n}` (`ClassicalAnalysis.DiracWeylSystem`) over a complex
algebra, with the Hermitean operators `z`, `z†`, `∂_z`, `∂_z†`, `E_z`, `E_{zᶜ}`, `β = ∑ⱼ 𝔣ⱼ†𝔣ⱼ` and
`|z|²`; the polynomials are its realization `ℂ[z, zᶜ] ⊗ A` (`HPoly A n`, `hPolyDW 𝔊`), `A` a complex
algebra with Clifford generators `𝔊` (`ℂ_{2n}` among them). The library indexes the spinor degree
as [BDS10] does, by `v = n − r`: `P^r_{a,b}` is `hPolySpin 𝔊 a b (n − r)`, `M^r_{a,b}` is
`hMonSpin`, `Ker^r_{a,b} ∂_z` and `Ker^r_{a,b} ∂_z†` are `kerDz`, `kerDzD`; the pieces of (2) and
of Theorem 1 are `fischerPiece`, `kerDzPiece`, `kerDzDPiece`, indexed by `j` and the kind of the
piece; `A = E_z + β`, `B = E_{zᶜ} + n − β`.

Where the formal statement departs from the paper:

* "`S^{(r)}`-valued" is read as `β p = r p` on `A`-valued polynomials, as in [BDeSES10] and [BDS10]
  (`β = ∑ⱼ 𝔣ⱼ†𝔣ⱼ`, eigenvalues `0, …, n`), the polynomials indexed by integers and `{0}` outside
  `a, b ≥ 0`, `0 ≤ r ≤ n`;
* **the irreducibility and multiplicity-freeness under `Pin_J(2n)`** claimed for (2) and
  Theorem 1 are not formalized; the decompositions are stated as sums together with independence
  (`iSupIndep`), over all `j ∈ ℕ`, the pieces beyond the printed ranges `min(a, b − 1)`,
  `min(a − 1, b)`, `min(a − 1, b − 1)` being `{0}`;
* (2), which the paper quotes from [BDeSES10, Proposition 1], is proved as the spinor-degree-`r`
  part of (10) of [BDeSES10], so for `A` with a basis in which the generators are skew (`ℂ_{2n}`);
  Theorem 1, proved from (2), carries the same hypothesis;
* Lemma 1 is stated for any Dirac–Weyl system, `|z|^{2(j−1)}` for `j = 0` read as `|z|^0` (its
  coefficient `j` is `0`); the projections of Lemma 2 need `A`, `B` invertible on `P^r_{a,b}`,
  `a + r ≠ 0`, `b + n − r ≠ 0`, which Theorem 1's `1 ≤ r ≤ n − 1` gives; the proof's displays are
  stated with `a + r ≠ 0` (`b + n − r ≠ 0` for `P†`).

Not stated: §1's recall of `Pin(m)`, its `L`-action, `Pin_J(2n)`, `O_J(2n)`, `SO_J(2n) ≅ U(n)`
and the spinor space `S = ℂ_{2n} I = ⊕ S^{(r)}` (stated where proved, in
`Literature/BrackxEtAl2008HermiteanToolbox.lean` and
`Literature/BrackxEtAl2010FischerDecompositions.lean`).

This file is [BDeSLS10]'s reference key: `references.md` points here and records how the paper was
read.
-/

@[expose] public section

noncomputable section

open ClassicalAnalysis

namespace CliffordAnalysis.BDeSLS10

/-! ## Preliminaries of Hermitean Clifford analysis (pp. 1–2) -/

/-- **[BDeSLS10, (1)], p. 1**: `e_α e_β + e_β e_α = −2δ_{αβ}`. -/
theorem equation_1 {R : Type*} [Ring R] {m : ℕ} (𝔊 : CliffordGens R m) (i j : Fin m) :
    𝔊.G i * 𝔊.G i = -1 ∧ (i ≠ j → 𝔊.G i * 𝔊.G j + 𝔊.G j * 𝔊.G i = 0) :=
  ⟨𝔊.G_sq i, fun h => by rw [𝔊.G_anticomm i j h, neg_add_cancel]⟩

/-- **[BDeSLS10, §1], p. 1**: the Witt basis `𝔣ⱼ = ½(eⱼ − i e_{n+j})`, `𝔣ⱼ† = −½(eⱼ + i e_{n+j})`,
the Grassmann identities `𝔣ⱼ𝔣ₖ + 𝔣ₖ𝔣ⱼ = 0 = 𝔣ⱼ†𝔣ₖ† + 𝔣ₖ†𝔣ⱼ†` and the duality
`𝔣ⱼ𝔣ₖ† + 𝔣ₖ†𝔣ⱼ = δⱼₖ`. -/
theorem section_1_witt {R : Type*} [Ring R] [Algebra ℂ R] {n : ℕ} (S : DiracWeylSystem R (n + n))
    (j k : Fin n) :
    S.witt j = (1 / 2 : ℂ) • (S.G (Fin.castAdd n j) - Complex.I • S.G (Fin.natAdd n j)) ∧
    S.wittDagger j = -((1 / 2 : ℂ) • (S.G (Fin.castAdd n j) + Complex.I • S.G (Fin.natAdd n j))) ∧
    S.witt j * S.witt k + S.witt k * S.witt j = 0 ∧
    S.wittDagger j * S.wittDagger k + S.wittDagger k * S.wittDagger j = 0 ∧
    S.witt j * S.wittDagger k + S.wittDagger k * S.witt j = if j = k then 1 else 0 :=
  ⟨S.witt_eq j, S.wittDagger_eq j, S.witt_anticomm j k, S.wittDagger_anticomm j k,
    S.witt_mul_wittDagger_add j k⟩

/-- **[BDeSLS10, §1], pp. 1–2**: `z² = (z†)² = ∂_z² = (∂_z†)² = 0`, `Δ = 4(∂_z∂_z† + ∂_z†∂_z)`,
`z z† + z† z = |z|²` and `∂_X = 2(∂_z† − ∂_z)`, `X = z − z†`. -/
theorem section_1_hermitean {R : Type*} [Ring R] [Algebra ℂ R] {n : ℕ}
    (S : DiracWeylSystem R (n + n)) :
    S.hz * S.hz = 0 ∧ S.hzDagger * S.hzDagger = 0 ∧ S.hDirac * S.hDirac = 0 ∧
    S.hDiracDagger * S.hDiracDagger = 0 ∧
    S.laplacian = (4 : ℂ) • (S.hDirac * S.hDiracDagger + S.hDiracDagger * S.hDirac) ∧
    S.hz * S.hzDagger + S.hzDagger * S.hz = S.hNormSq ∧
    S.dirac = (2 : ℂ) • (S.hDiracDagger - S.hDirac) ∧ S.pos = S.hz - S.hzDagger :=
  ⟨S.hz_mul_hz, S.hzDagger_mul_hzDagger, S.hDirac_mul_hDirac, S.hDiracDagger_mul_hDiracDagger,
    S.laplacian_eq, S.hz_mul_hzDagger_add, S.dirac_eq, S.pos_eq⟩

/-! ## Fischer decompositions (pp. 2–4) -/

section Fischer

variable {n : ℕ}

section

variable {A : Type*} [Ring A] [Algebra ℂ A] (𝔊 : CliffordGens A (n + n))

/-- **[BDeSLS10, §2], p. 3**: for `p ∈ P^r_{a,b}`, `A p = (a + r) p` and `B p = (b + n − r) p`. -/
theorem section_2_euler {a b r : ℤ} {p : HPoly A n} (hp : p ∈ hPolySpin 𝔊 a b (n - r)) :
    ((hPolyDW 𝔊).spinEuler + (hPolyDW 𝔊).hEuler) p = ((a : ℂ) + r) • p ∧
      (((n : Module.End ℂ (HPoly A n)) - (hPolyDW 𝔊).spinEuler) + (hPolyDW 𝔊).hEulerDagger) p =
        ((b : ℂ) + n - r) • p :=
  ⟨kerA_apply_sub hp, kerB_apply_sub hp⟩

end

/-- **[BDeSLS10, (3)], p. 3**: `{z, ∂_z} = A`, `{z†, ∂_z†} = B` and `{z, ∂_z†} = 0 = {z†, ∂_z}`. -/
theorem equation_3 {R : Type*} [Ring R] [Algebra ℂ R] (S : DiracWeylSystem R (n + n)) :
    S.hz * S.hDirac + S.hDirac * S.hz = S.spinEuler + S.hEuler ∧
      S.hzDagger * S.hDiracDagger + S.hDiracDagger * S.hzDagger =
        ((n : R) - S.spinEuler) + S.hEulerDagger ∧
      S.hz * S.hDiracDagger + S.hDiracDagger * S.hz = 0 ∧
      S.hzDagger * S.hDirac + S.hDirac * S.hzDagger = 0 :=
  ⟨S.hz_mul_hDirac_add, S.hzDagger_mul_hDiracDagger_add, S.hz_mul_hDiracDagger_add,
    S.hzDagger_mul_hDirac_add⟩

/-- **[BDeSLS10, Lemma 1], p. 3**: `[∂_z, |z|^{2j}] = j |z|^{2(j−1)} z†`,
`[∂_z, (z†z)^{j+1}] = −|z|^{2j} z† A`, `[∂_z, (z z†)^{j+1}] = |z|^{2j} z† (A + j + 1)`,
`[∂_z†, |z|^{2j}] = j |z|^{2(j−1)} z`, `[∂_z†, (z z†)^{j+1}] = −|z|^{2j} z B` and
`[∂_z†, (z†z)^{j+1}] = |z|^{2j} z (B + j + 1)`. -/
theorem lemma_1 {R : Type*} [Ring R] [Algebra ℂ R] (S : DiracWeylSystem R (n + n)) (j : ℕ) :
    S.hDirac * S.hNormSq ^ j - S.hNormSq ^ j * S.hDirac =
        (j : ℂ) • (S.hNormSq ^ (j - 1) * S.hzDagger) ∧
      S.hDirac * (S.hzDagger * S.hz) ^ (j + 1) - (S.hzDagger * S.hz) ^ (j + 1) * S.hDirac =
        -(S.hNormSq ^ j * S.hzDagger * (S.spinEuler + S.hEuler)) ∧
      S.hDirac * (S.hz * S.hzDagger) ^ (j + 1) - (S.hz * S.hzDagger) ^ (j + 1) * S.hDirac =
        S.hNormSq ^ j * S.hzDagger * (S.spinEuler + S.hEuler + ((j + 1 : ℕ) : ℂ) • 1) ∧
      S.hDiracDagger * S.hNormSq ^ j - S.hNormSq ^ j * S.hDiracDagger =
        (j : ℂ) • (S.hNormSq ^ (j - 1) * S.hz) ∧
      S.hDiracDagger * (S.hz * S.hzDagger) ^ (j + 1) -
          (S.hz * S.hzDagger) ^ (j + 1) * S.hDiracDagger =
        -(S.hNormSq ^ j * S.hz * (((n : R) - S.spinEuler) + S.hEulerDagger)) ∧
      S.hDiracDagger * (S.hzDagger * S.hz) ^ (j + 1) -
          (S.hzDagger * S.hz) ^ (j + 1) * S.hDiracDagger =
        S.hNormSq ^ j * S.hz * (((n : R) - S.spinEuler) + S.hEulerDagger + ((j + 1 : ℕ) : ℂ) • 1) :=
  S.kerRel_comm j

section

variable {A : Type*} [Ring A] [Algebra ℂ A] (𝔊 : CliffordGens A (n + n))

/-- **[BDeSLS10, Lemma 2], p. 3**: `P^r_{a,b} = Ker^r_{a,b} ∂_z ⊕ z Ker^{r+1}_{a−1,b} ∂_z
= Ker^r_{a,b} ∂_z† ⊕ z† Ker^{r−1}_{a,b−1} ∂_z†` (`r = n − v`). -/
theorem lemma_2 (a b v : ℤ) :
    (hPolySpin 𝔊 a b v = kerDz 𝔊 a b v ⊔ (kerDz 𝔊 (a - 1) b (v - 1)).map (hPolyDW 𝔊).hz ∧
      Disjoint (kerDz 𝔊 a b v) ((kerDz 𝔊 (a - 1) b (v - 1)).map (hPolyDW 𝔊).hz)) ∧
    (hPolySpin 𝔊 a b v = kerDzD 𝔊 a b v ⊔ (kerDzD 𝔊 a (b - 1) (v + 1)).map (hPolyDW 𝔊).hzDagger ∧
      Disjoint (kerDzD 𝔊 a b v) ((kerDzD 𝔊 a (b - 1) (v + 1)).map (hPolyDW 𝔊).hzDagger)) :=
  ⟨hPolySpin_eq_kerDz_sup a b v, hPolySpin_eq_kerDzD_sup a b v⟩

/-- **[BDeSLS10, Lemma 2], p. 3**, the projections: for `a + r ≠ 0`, `P = ∂_z z A⁻¹` maps
`P^r_{a,b}` into `Ker^r_{a,b} ∂_z`, `1 − P` into `z Ker^{r+1}_{a−1,b} ∂_z`, and fixes
`Ker^r_{a,b} ∂_z` (`A = a + r = a + n − v`). -/
theorem lemma_2_projection {a b v : ℤ} (hc : (a : ℂ) + n - v ≠ 0) {x : HPoly A n}
    (hx : x ∈ hPolySpin 𝔊 a b v) :
    ((a : ℂ) + n - v)⁻¹ • (hPolyDW 𝔊).hDirac ((hPolyDW 𝔊).hz x) ∈ kerDz 𝔊 a b v ∧
      x - ((a : ℂ) + n - v)⁻¹ • (hPolyDW 𝔊).hDirac ((hPolyDW 𝔊).hz x) ∈
        (kerDz 𝔊 (a - 1) b (v - 1)).map (hPolyDW 𝔊).hz ∧
      (x ∈ kerDz 𝔊 a b v →
        ((a : ℂ) + n - v)⁻¹ • (hPolyDW 𝔊).hDirac ((hPolyDW 𝔊).hz x) = x) :=
  kerDz_projection hc hx

/-- **[BDeSLS10, Lemma 2], p. 3**, the projections: for `b + n − r ≠ 0`, `P† = ∂_z† z† B⁻¹` maps
`P^r_{a,b}` into `Ker^r_{a,b} ∂_z†`, `1 − P†` into `z† Ker^{r−1}_{a,b−1} ∂_z†`, and fixes
`Ker^r_{a,b} ∂_z†` (`B = b + n − r = b + v`). -/
theorem lemma_2_projection_dagger {a b v : ℤ} (hc : (b : ℂ) + v ≠ 0) {x : HPoly A n}
    (hx : x ∈ hPolySpin 𝔊 a b v) :
    ((b : ℂ) + v)⁻¹ • (hPolyDW 𝔊).hDiracDagger ((hPolyDW 𝔊).hzDagger x) ∈ kerDzD 𝔊 a b v ∧
      x - ((b : ℂ) + v)⁻¹ • (hPolyDW 𝔊).hDiracDagger ((hPolyDW 𝔊).hzDagger x) ∈
        (kerDzD 𝔊 a (b - 1) (v + 1)).map (hPolyDW 𝔊).hzDagger ∧
      (x ∈ kerDzD 𝔊 a b v →
        ((b : ℂ) + v)⁻¹ • (hPolyDW 𝔊).hDiracDagger ((hPolyDW 𝔊).hzDagger x) = x) :=
  kerDzD_projection hc hx

/-- **[BDeSLS10, Remark 1], p. 3**: `Ker^0_{a,b} ∂_z = M^0_{a,b}`, `Ker^n_{a,b} ∂_z = P^n_{a,b}`,
`Ker^0_{a,b} ∂_z† = P^0_{a,b}` and `Ker^n_{a,b} ∂_z† = M^n_{a,b}` (`r = 0, n` are `v = n, 0`). -/
theorem remark_1 (a b : ℤ) :
    kerDz 𝔊 a b n = hMonSpin 𝔊 a b n ∧ kerDz 𝔊 a b 0 = hPolySpin 𝔊 a b 0 ∧
      kerDzD 𝔊 a b n = hPolySpin 𝔊 a b n ∧ kerDzD 𝔊 a b 0 = hMonSpin 𝔊 a b 0 :=
  kerDz_remark a b

/-- **[BDeSLS10, (2)], p. 3**, the printed ranges: the pieces `|z|^{2j} z† M^{r−1}_{a−j,b−j−1}`,
`|z|^{2j} z M^{r+1}_{a−j−1,b−j}`, `(z†z)^{j+1} M^r_{a−j−1,b−j−1}`, `(z z†)^{j+1} M^r_{a−j−1,b−j−1}`
are `{0}` for `j` beyond `min(a, b − 1)`, `min(a − 1, b)`, `min(a − 1, b − 1)`. -/
theorem equation_2_ranges (a b v : ℤ) (j : ℕ) :
    (min a (b - 1) < j → fischerPiece 𝔊 a b v (some (false, false, j)) = ⊥) ∧
    (min (a - 1) b < j → fischerPiece 𝔊 a b v (some (false, true, j)) = ⊥) ∧
    (min (a - 1) (b - 1) < j → fischerPiece 𝔊 a b v (some (true, false, j)) = ⊥) ∧
    (min (a - 1) (b - 1) < j → fischerPiece 𝔊 a b v (some (true, true, j)) = ⊥) :=
  fischerPiece_eq_bot 𝔊 a b v j

/-- **[BDeSLS10, Theorem 1], p. 3**, the printed ranges and coefficients: the pieces beyond
`min(a, b − 1)`, `min(a − 1, b − 1)` (`min(a − 1, b)`, `min(a − 1, b − 1)` for `∂_z†`) are `{0}`,
and the last pieces are `|z|^{2j}(z†z + (a − j − 1 + r)/(a + r) z z†) M^r_{a−j−1,b−j−1}` and
`|z|^{2j}(z z† + (b − j − 1 + n − r)/(b + n − r) z†z) M^r_{a−j−1,b−j−1}`. -/
theorem theorem_1_pieces (a b r : ℤ) (j : ℕ) :
    ((min a (b - 1) < j → kerDzPiece 𝔊 a b (n - r) (some (false, j)) = ⊥) ∧
      (min (a - 1) (b - 1) < j → kerDzPiece 𝔊 a b (n - r) (some (true, j)) = ⊥) ∧
      (min (a - 1) b < j → kerDzDPiece 𝔊 a b (n - r) (some (false, j)) = ⊥) ∧
      (min (a - 1) (b - 1) < j → kerDzDPiece 𝔊 a b (n - r) (some (true, j)) = ⊥)) ∧
    kerDzPiece 𝔊 a b (n - r) (some (true, j)) =
      (hMonSpin 𝔊 (a - j - 1) (b - j - 1) (n - r)).map
        ((hPolyDW 𝔊).hNormSq ^ j * ((hPolyDW 𝔊).hzDagger * (hPolyDW 𝔊).hz +
          (((a : ℂ) - j - 1 + r) / ((a : ℂ) + r)) • ((hPolyDW 𝔊).hz * (hPolyDW 𝔊).hzDagger))) ∧
    kerDzDPiece 𝔊 a b (n - r) (some (true, j)) =
      (hMonSpin 𝔊 (a - j - 1) (b - j - 1) (n - r)).map
        ((hPolyDW 𝔊).hNormSq ^ j * ((hPolyDW 𝔊).hz * (hPolyDW 𝔊).hzDagger +
          (((b : ℂ) - j - 1 + n - r) / ((b : ℂ) + n - r)) •
            ((hPolyDW 𝔊).hzDagger * (hPolyDW 𝔊).hz))) :=
  ⟨kerDzPiece_eq_bot 𝔊 a b (n - r) j, kerDzPiece_sub 𝔊 a b r j, kerDzDPiece_sub 𝔊 a b r j⟩

/-- **[BDeSLS10, proof of Theorem 1], p. 4**: `P(P^r_{a,b}) = Ker^r_{a,b} ∂_z`, `P(M) = M`,
`P(|z|^{2j} z† M^{r−1}) = |z|^{2j} z† M^{r−1}`, `P((z†z)^{j+1} M^r) =
|z|^{2j}(z†z + (a − j − 1 + r)/(a + r) z z†) M^r`, and `P` vanishes on `|z|^{2j} z M^{r+1}` and
`(z z†)^{j+1} M^r`, for `a + r = a + n − v ≠ 0`. -/
theorem theorem_1_proof {a b v : ℤ} (hc : (a : ℂ) + n - v ≠ 0) (j : ℕ) :
    kerDz 𝔊 a b v = (hPolySpin 𝔊 a b v).map
      (((a : ℂ) + n - v)⁻¹ • ((hPolyDW 𝔊).hDirac * (hPolyDW 𝔊).hz)) ∧
    ((fischerPiece 𝔊 a b v none).map
        (((a : ℂ) + n - v)⁻¹ • ((hPolyDW 𝔊).hDirac * (hPolyDW 𝔊).hz)) = kerDzPiece 𝔊 a b v none ∧
    (fischerPiece 𝔊 a b v (some (false, false, j))).map
        (((a : ℂ) + n - v)⁻¹ • ((hPolyDW 𝔊).hDirac * (hPolyDW 𝔊).hz)) =
      kerDzPiece 𝔊 a b v (some (false, j)) ∧
    (fischerPiece 𝔊 a b v (some (false, true, j))).map
        (((a : ℂ) + n - v)⁻¹ • ((hPolyDW 𝔊).hDirac * (hPolyDW 𝔊).hz)) = ⊥ ∧
    (fischerPiece 𝔊 a b v (some (true, false, j))).map
        (((a : ℂ) + n - v)⁻¹ • ((hPolyDW 𝔊).hDirac * (hPolyDW 𝔊).hz)) =
      kerDzPiece 𝔊 a b v (some (true, j)) ∧
    (fischerPiece 𝔊 a b v (some (true, true, j))).map
        (((a : ℂ) + n - v)⁻¹ • ((hPolyDW 𝔊).hDirac * (hPolyDW 𝔊).hz)) = ⊥) :=
  ⟨kerDz_eq_map 𝔊 hc, map_fischerPiece_kerDz 𝔊 hc j⟩

/-- **[BDeSLS10, proof of Theorem 1], p. 4**, "similar computations for `P†`": `P†(P^r_{a,b}) =
Ker^r_{a,b} ∂_z†`, `P†` fixes `M` and `|z|^{2j} z M^{r+1}`, sends `(z z†)^{j+1} M^r` to
`|z|^{2j}(z z† + (b − j − 1 + n − r)/(b + n − r) z†z) M^r` and vanishes on `|z|^{2j} z† M^{r−1}` and
`(z†z)^{j+1} M^r`, for `b + n − r = b + v ≠ 0`. -/
theorem theorem_1_proof_dagger {a b v : ℤ} (hc : (b : ℂ) + v ≠ 0) (j : ℕ) :
    kerDzD 𝔊 a b v = (hPolySpin 𝔊 a b v).map
      (((b : ℂ) + v)⁻¹ • ((hPolyDW 𝔊).hDiracDagger * (hPolyDW 𝔊).hzDagger)) ∧
    ((fischerPiece 𝔊 a b v none).map
        (((b : ℂ) + v)⁻¹ • ((hPolyDW 𝔊).hDiracDagger * (hPolyDW 𝔊).hzDagger)) =
      kerDzDPiece 𝔊 a b v none ∧
    (fischerPiece 𝔊 a b v (some (false, true, j))).map
        (((b : ℂ) + v)⁻¹ • ((hPolyDW 𝔊).hDiracDagger * (hPolyDW 𝔊).hzDagger)) =
      kerDzDPiece 𝔊 a b v (some (false, j)) ∧
    (fischerPiece 𝔊 a b v (some (false, false, j))).map
        (((b : ℂ) + v)⁻¹ • ((hPolyDW 𝔊).hDiracDagger * (hPolyDW 𝔊).hzDagger)) = ⊥ ∧
    (fischerPiece 𝔊 a b v (some (true, true, j))).map
        (((b : ℂ) + v)⁻¹ • ((hPolyDW 𝔊).hDiracDagger * (hPolyDW 𝔊).hzDagger)) =
      kerDzDPiece 𝔊 a b v (some (true, j)) ∧
    (fischerPiece 𝔊 a b v (some (true, false, j))).map
        (((b : ℂ) + v)⁻¹ • ((hPolyDW 𝔊).hDiracDagger * (hPolyDW 𝔊).hzDagger)) = ⊥) :=
  ⟨kerDzD_eq_map 𝔊 hc, map_fischerPiece_kerDzD 𝔊 hc j⟩

end

end Fischer

/-! ### With a basis of `A` in which the generators are skew -/

section Basis

variable {n : ℕ} {A : Type*} [Ring A] [Algebra ℂ A] (𝔊 : CliffordGens A (n + n))
  {ι : Type*} [Fintype ι] (bA : Module.Basis ι ℂ A)
  (hG : ∀ a x y, basisInner bA (𝔊.G a * x) y = -basisInner bA x (𝔊.G a * y))
include hG

/-- **[BDeSLS10, (2)], p. 3**: `P^r_{a,b} = M^r_{a,b} ⊕ ⨁ⱼ |z|^{2j} z† M^{r−1}_{a−j,b−j−1} ⊕
⨁ⱼ |z|^{2j} z M^{r+1}_{a−j−1,b−j} ⊕ ⨁ⱼ (z†z)^{j+1} M^r_{a−j−1,b−j−1} ⊕
⨁ⱼ (z z†)^{j+1} M^r_{a−j−1,b−j−1}` (`r = n − v`), the sum and its independence. -/
theorem equation_2 [FiniteDimensional ℂ A] (a b v : ℤ) :
    ⨆ i, fischerPiece 𝔊 a b v i = hPolySpin 𝔊 a b v ∧ iSupIndep (fischerPiece 𝔊 a b v) :=
  ⟨iSup_fischerPiece 𝔊 bA hG a b v, iSupIndep_fischerPiece 𝔊 bA hG a b v⟩

/-- **[BDeSLS10, Theorem 1 (i)], p. 3**: for `1 ≤ r ≤ n − 1` (`r ≤ n − 1` is not needed),
`Ker^r_{a,b} ∂_z = M^r_{a,b} ⊕ ⨁ⱼ |z|^{2j} z† M^{r−1}_{a−j,b−j−1} ⊕
⨁ⱼ |z|^{2j}(z†z + (a − j − 1 + r)/(a + r) z z†) M^r_{a−j−1,b−j−1}`, the sum and its
independence. -/
theorem theorem_1_i [FiniteDimensional ℂ A] (a b r : ℕ) (hr : 1 ≤ r) :
    ⨆ i, kerDzPiece 𝔊 a b (n - r) i = kerDz 𝔊 a b (n - r) ∧
      iSupIndep (kerDzPiece 𝔊 a b (n - r)) :=
  kerDz_eq_iSup 𝔊 bA hG a b r hr

/-- **[BDeSLS10, Theorem 1 (ii)], p. 3**: for `1 ≤ r ≤ n − 1`,
`Ker^r_{a,b} ∂_z† = M^r_{a,b} ⊕ ⨁ⱼ |z|^{2j} z M^{r+1}_{a−j−1,b−j} ⊕
⨁ⱼ |z|^{2j}(z z† + (b − j − 1 + n − r)/(b + n − r) z†z) M^r_{a−j−1,b−j−1}`, the sum and its
independence. -/
theorem theorem_1_ii [FiniteDimensional ℂ A] (a b r : ℕ) (hr : 1 ≤ r) (hrn : r ≤ n - 1) :
    ⨆ i, kerDzDPiece 𝔊 a b (n - r) i = kerDzD 𝔊 a b (n - r) ∧
      iSupIndep (kerDzDPiece 𝔊 a b (n - r)) :=
  kerDzD_eq_iSup 𝔊 bA hG a b r hr hrn

end Basis

end CliffordAnalysis.BDeSLS10
