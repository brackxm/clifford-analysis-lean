/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.DiracWeyl.HermitianHoweDecomposition
public import ClassicalAnalysis.DiracWeyl.DiracWeylCasimir
public import CliffordAnalysis.Polynomial.SpinorFischer

/-!
# [BDeSES10]: The Howe dual pair in Hermitean Clifford analysis

F. Brackx, H. De Schepper, D. Eelbode and V. Souček, "The Howe dual pair in Hermitean Clifford
analysis," *Rev. Mat. Iberoam.* 26 (2010), no. 2, 449–479, doi:10.4171/rmi/606 (bibliographic
data from Crossref). Read on the authors' preprint of 23 April 2008 (26 pp.), whose numbering the
docstrings cite. §2, pp. 3–7: Clifford algebra and the Hermitean setting. §3, pp. 7–10: harmonic
analysis for `SO(m)`, Lemmas 1–2, Theorem 1, (1)–(2). §4, pp. 10–13: harmonic analysis for `U(n)`,
Theorem 2, (3)–(5). §5, pp. 13–17: Euclidean Clifford analysis, Definition 1, Lemma 3, Theorem 3,
(6)–(7). §6, pp. 17–24: Hermitean Clifford analysis, Propositions 1–2, Lemmas 4–5, Theorem 4,
(8)–(14).

The setting: a Dirac–Weyl system on `ℝ^{n+n}` (`ClassicalAnalysis.DiracWeylSystem`) over a complex
algebra, or over `Module.End ℂ M` for statements about vectors of a realization `M` (the
polynomials); the Hermitean operators `z`, `z†`, `∂_z`, `∂_z†`, `E_z`, `E_{z†}`, `β = Σⱼ𝔣ⱼ†𝔣ⱼ`,
`|z|²` and `hLap = ∂_z∂_z† + ∂_z†∂_z = Δ/4`; the generators `H`, `E±`, `Z`, `F±`, `F̄±` of §6
(`howeH`, `howeEp`, `howeEm`, `howeZ`, `howeF`, `howeFm`, `howeFb`, `howeFbm`); the span
`span{Xˡ w}` (`lowestSpan`).

Where the formal statement departs from the paper:

* **the multiplicity-free decompositions** (2), (3), (5), (6) and Theorems 1–4 are read through
  their concrete parts: the Fischer decompositions (1), (7), (10); the relations of the dual
  partner; the irreducibility of each lowest-weight module as "a nonzero subspace stable under
  the raising and lowering operators is everything" (Lemma 2, Lemmas 4–5); "isomorphic only if the
  lowest weights agree" as: an intertwiner of `H` and `Y` sending `w` to a nonzero vector forces
  equal lowest weights; the irreducibility of the group modules `H_k`, `H_{a,b}`, `M_k`,
  `M_{a,b,k}` under `SO(m)`, `U(n)`, `Pin(m)`, `Pin_J(2n)` and the tensor products `I ⊗ H` are not
  formalized;
* Lemma 1 is stated with the sign of the `𝔰𝔩(2)` relations as printed, `[X, Y] = H`:
  `Y X^{l+1} w = −(l + 1)(λ + l) X^l w`; the printed `+` fails (`lemma_1_printed`);
* §4's decomposition (4) is stated for the polynomials in `z`, `zᶜ` with complex coefficients
  (`ℂ[z, zᶜ] ⊗ ℂ`), `H_{a,b}` the kernel of `∑ⱼ ∂_{zⱼ}∂_{zⱼᶜ} = Δ/4` in bidegree `(a, b)`, the
  pieces indexed by `(p, a, b)`, `n ≥ 1` (`equation_4`); Theorem 2 is stated through the
  `𝔤𝔩(2)`-relations (`section_4`);
* §5's `H = ½(E + n)` is read with `n = m/2` (the relations are stated with `E + m/2`);
* Definition 1 is stated for the supercommutator of an associative superalgebra (the paper's
  example), with graded antisymmetry and the generalized Jacobi identity;
* (8)–(9), the spinor space `S = ℂ_{2n}I = ⊕ S^{(k)}`, are recalled from [BBDeSESS07b] and not
  restated; Proposition 1 is stated for `A`-valued polynomials with a basis in which the
  generators are skew (`ℂ_{2n}`, `CliffordAnalysis/Hermitian/PolynomialFischer.lean`), the pieces
  `w_p^{(i)} M` being `hPolyPiece`, mutually orthogonal for the Fischer form; the splitting by
  `S^{(k)}` reads "`S^{(k)}`-valued" as `β M = k M` (`β = ∑ⱼ𝔣ⱼ†𝔣ⱼ` acting on `ℂ_{2n}`, with the
  eigenvalues `0, …, n`), and (10) is stated in each degree `(k, l)` of the polynomials, direct
  over `(s, i, j)` (`equation_10`);
* in Lemmas 4–5 the modules are `span{(E⁺)ˡ v}` for the four singular vectors `v` (`E⁺ = ½|z|²`,
  so the span is the printed `span{|z|^{2l} v}`), with `a`, `b ∈ ℕ` and `k ∈ ℂ`; **the printed
  labels of Lemma 4 fail**: `W^{(1)}`, `W^{(2)}` have `2Z`-eigenvalues `n − 2k + b − a ± 1`, not the
  `n − 2k + b − a` of `Ũ^{(1)}`, so no nonzero map commuting with `Z` sends `z M` into `Ũ^{(1)}`
  (`lemma_4_printed`); "four isomorphic" in (12) is read as "four irreducible";
* **(11), (13), (14) and the proof of Proposition 1 hold with `c₂ = n + b − k`**: with the
  printed `c₂ = b + m − k`, `m = 2n`, the Laplacian of `(c₁ z z† − c₂ z† z) M` is `−n(a + k)M`
  (`equation_11_printed`);
* Proposition 2 is stated in an abstract realization `M` (`proposition_2_irreducible`), with
  `c₁ = a + k ≠ 0` and `c₂ = n + b − k ≠ 0` (the proof's "non-trivial multiple"), irreducibility
  read as for Lemmas 4–5 with the four odd generators `z`, `z†`, `∂_z`, `∂_z†`; the proof's
  reduction to the top term by `Δ^ℓ` is carried out with weight vectors: `Z` separates
  `W^{(1)}`, `W^{(2)}` from `Ũ^{(1)}`, `Ũ^{(2)}`, and the `𝔰𝔩(2)`-Casimir separates `Ũ^{(1)}`
  from `Ũ^{(2)}` (lowest weights `a + b + n`, `a + b + n + 2`), so the sum (12) is direct
  (`equation_12`); its singular vectors, their weights and the lowering identities (13)–(14) are
  `proposition_2`; "infinite-dimensional" is not restated (`M` may be `0`).

Not stated: §1, §2's recall of Clifford algebra, `Spin(m)`, `SO_J(2n) ≅ U(n)` and the Hermitean
setting (stated where proved, in `Literature/BrackxEtAl2008HermiteanToolbox.lean` and
`Literature/BrackxEtAl2007HermiteanComplexStructure.lean`), the invariant theory of `𝓘`, and the
remarks on [Goo04], [How89].

This file is [BDeSES10]'s reference key: `references.md` points here and records how the paper was
read.
-/

@[expose] public section

noncomputable section

open ClassicalAnalysis

open scoped TensorProduct

namespace CliffordAnalysis.BDeSES10

/-! ## §2 ([BDeSES10, §2], pp. 3–7) -/

/-- **[BDeSES10, §2], pp. 6–7**: `z² = (z†)² = ∂_z² = (∂_z†)² = 0`, `z z† + z† z = |z|²` and
`Δ = 4(∂_z∂_z† + ∂_z†∂_z)`. -/
theorem section_2 {R : Type*} [Ring R] [Algebra ℂ R] {n : ℕ} (S : DiracWeylSystem R (n + n)) :
    S.hz * S.hz = 0 ∧ S.hzDagger * S.hzDagger = 0 ∧ S.hDirac * S.hDirac = 0 ∧
      S.hDiracDagger * S.hDiracDagger = 0 ∧ S.hz * S.hzDagger + S.hzDagger * S.hz = S.hNormSq ∧
      S.laplacian = (4 : ℂ) • (S.hDirac * S.hDiracDagger + S.hDiracDagger * S.hDirac) :=
  ⟨S.hz_mul_hz, S.hzDagger_mul_hzDagger, S.hDirac_mul_hDirac, S.hDiracDagger_mul_hDiracDagger,
    S.hz_mul_hzDagger_add, S.laplacian_eq⟩

/-! ## §3: harmonic analysis for `SO(m)` ([BDeSES10, §3], pp. 7–10) -/

/-- **[BDeSES10, §3], p. 8**: `[X, Y] = [½r², −½Δ] = E + m/2 = H`, `[H, r²] = 2r²`,
`[H, Δ] = −2Δ`. -/
theorem section_3 {R : Type*} [Ring R] [Algebra ℝ R] {m : ℕ} (S : DiracWeylSystem R m) :
    S.ospX * S.ospY - S.ospY * S.ospX = S.ospH ∧
      S.ospH * S.normSq - S.normSq * S.ospH = 2 * S.normSq ∧
      S.ospH * S.laplacian - S.laplacian * S.ospH = -2 * S.laplacian :=
  ⟨S.ospX_mul_ospY_sub, S.ospH_mul_normSq_sub, S.ospH_mul_laplacian_sub⟩

section SlTwo

variable {M : Type*} [AddCommGroup M] [Module ℂ M]

/-- **[BDeSES10, Lemma 1], p. 8**: for `H w = λ w`, `Y w = 0`,
`Y X^{l+1} w = −(l + 1)(λ + l) X^l w`, hence `Y^l X^l w = C_{λ,l} w`,
`C_{λ,l} = (−1)^l l! (λ + l − 1) ⋯ λ`. -/
theorem lemma_1 {H X Y : Module.End ℂ M} (h : IsSlTwoTriple H X Y) {w : M} {c : ℂ}
    (hw : H w = c • w) (hy : Y w = 0) (l : ℕ) :
    Y ((X ^ (l + 1)) w) = (-(((l : ℂ) + 1) * (c + l))) • (X ^ l) w ∧
      (Y ^ l) ((X ^ (0 + l)) w) =
        (∏ i ∈ Finset.range l, -((((0 + i : ℕ) : ℂ) + 1) * (c + (0 + i : ℕ)))) • (X ^ 0) w :=
  ⟨h.Y_X_pow_succ hw hy l, h.Y_pow_X_pow_add hw hy l 0⟩

/-- **[BDeSES10, Lemma 1], p. 8, as printed, fails**: `Y X w = λ w` is false for `w = e₂` in the
two-dimensional representation of `𝔰𝔩(2)`. -/
theorem lemma_1_printed :
    ∃ (H X Y : Module.End ℂ (Fin 2 → ℂ)) (w : Fin 2 → ℂ) (c : ℂ), IsSlTwoTriple H X Y ∧
      H w = c • w ∧ Y w = 0 ∧ Y ((X ^ 1) w) ≠ ((1 : ℂ) * (c + 1 - 1)) • (X ^ 0) w :=
  exists_slTwo_Y_X_ne_printed

/-- **[BDeSES10, Lemma 2], p. 9**: `V = span{Xˡ w}` is irreducible for `λ ∉ −ℕ`, and two such
modules are isomorphic only if their lowest weights agree. -/
theorem lemma_2 {H X Y : Module.End ℂ M} (h : IsSlTwoTriple H X Y) {w : M} {c : ℂ}
    (hw : H w = c • w) (hy : Y w = 0) (hc : ∀ i : ℕ, c + i ≠ 0) :
    (∀ U : Submodule ℂ M, U ≤ lowestSpan X w → (∀ u ∈ U, X u ∈ U) → (∀ u ∈ U, Y u ∈ U) →
      U ≠ ⊥ → U = lowestSpan X w) ∧
    ∀ {H' Y' : Module.End ℂ M} {w' : M} {c' : ℂ}, H' w' = c' • w' → Y' w' = 0 →
      ∀ T : M →ₗ[ℂ] M, (∀ v, T (H' v) = H (T v)) → (∀ v, T (Y' v) = Y (T v)) →
        T w' ∈ lowestSpan X w → T w' ≠ 0 → w ≠ 0 → c' = c :=
  ⟨fun _ hU hX hY hne => h.eq_lowestSpan hw hy hc hU hX hY hne,
    fun hw' hy' T hTH hTY hT hT0 hw0 => IsSlTwoTriple.eq_of_intertwine h hw hy hc hw0
      hw' hy' T hTH hTY hT hT0⟩

end SlTwo

/-- **[BDeSES10, (1)] and Theorem 1, p. 7 and p. 10**: `P_k = ⨁ⱼ r^{2j} H_{k−2j}`, the Fischer
decomposition, independent and spanning. -/
theorem theorem_1 (m k : ℕ) :
    iSupIndep (layerPiece (LinearMap.mulLeft ℂ (polyRadiusSq ℂ m))
        (fun d (_ : Fin 1) => harmonicSubmodule ℂ m d) k) ∧
      ⨆ i, layerPiece (LinearMap.mulLeft ℂ (polyRadiusSq ℂ m))
        (fun d (_ : Fin 1) => harmonicSubmodule ℂ m d) k i =
        MvPolynomial.homogeneousSubmodule (Fin m) ℂ k :=
  homogeneous_harmonic_decomposition k

/-! ## §4: harmonic analysis for `U(n)` ([BDeSES10, §4], pp. 10–13) -/

/-- **[BDeSES10, (3)–(5)], pp. 10–13, and Theorem 2, p. 13**: `[r², E_z] = [r², E_{z†}] = −r²`,
`[Δ, E_z] = [Δ, E_{z†}] = Δ` (`Δ = 4 hLap`), `[½r², −½Δ] = E_z + E_{z†} + n`, and
`E_{z†} − E_z + n` commutes with `½r²` and `−½Δ`: the even algebra `𝔤𝔩(2)`. -/
theorem section_4 {R : Type*} [Ring R] [Algebra ℂ R] {n : ℕ} (S : DiracWeylSystem R (n + n)) :
    (S.hNormSq * S.hEuler - S.hEuler * S.hNormSq = -S.hNormSq ∧
      S.hNormSq * S.hEulerDagger - S.hEulerDagger * S.hNormSq = -S.hNormSq ∧
      S.hLap * S.hEuler - S.hEuler * S.hLap = S.hLap ∧
      S.hLap * S.hEulerDagger - S.hEulerDagger * S.hLap = S.hLap ∧
      S.howeEp * S.howeEm - S.howeEm * S.howeEp = S.hEuler + S.hEulerDagger + (n : R)) ∧
    ((S.hEulerDagger - S.hEuler + (n : R)) * S.howeEp =
        S.howeEp * (S.hEulerDagger - S.hEuler + (n : R)) ∧
      (S.hEulerDagger - S.hEuler + (n : R)) * S.howeEm =
        S.howeEm * (S.hEulerDagger - S.hEuler + (n : R))) :=
  ⟨S.hNormSq_hLap_euler, S.eulerDiff_commute⟩

/-- **[BDeSES10, (4)], p. 11**: `P(ℝ^{2n}; ℂ) = ⨁_{p,k} ⨁_{a ≤ k} r^{2p} H_{a,k−a}`, the
polynomials in `z`, `zᶜ` (`ℂ[z, zᶜ] ⊗ ℂ`) as the direct sum of the `r^{2p} H_{a,b}`, `H_{a,b}` the
harmonic (`∑ⱼ ∂_{zⱼ}∂_{zⱼᶜ} H = 0`, `Δ = 4∑ⱼ ∂_{zⱼ}∂_{zⱼᶜ}`) polynomials of bidegree `(a, b)`,
indexed by `(p, a, b)`. -/
theorem equation_4 {n : ℕ} (hn : 0 < n) :
    ⨆ x : ℕ × ℕ × ℕ, hPolyRadial ℂ n x.1 x.2.1 x.2.2 = ⊤ ∧
      iSupIndep fun x : ℕ × ℕ × ℕ => hPolyRadial ℂ n x.1 x.2.1 x.2.2 :=
  ⟨iSup_hPolyRadial_eq_top (Module.Basis.singleton (Fin 1) ℂ),
    iSupIndep_hPolyRadial_all (Module.Basis.singleton (Fin 1) ℂ) hn⟩

/-! ## §5: Euclidean Clifford analysis ([BDeSES10, §5], pp. 13–17) -/

/-- **[BDeSES10, Definition 1], p. 14**: the supercommutator of an associative superalgebra is a
graded bracket with graded antisymmetry and the generalized Jacobi identity. -/
theorem definition_1 {A : Type*} [Ring A] (i j k : ZMod 2) (a b c : A) :
    superBracket i j a b = -(((-1 : ℤ) ^ (i.val * j.val)) • superBracket j i b a) ∧
      ((-1 : ℤ) ^ (i.val * k.val)) • superBracket i (j + k) a (superBracket j k b c) +
        ((-1 : ℤ) ^ (j.val * i.val)) • superBracket j (k + i) b (superBracket k i c a) +
        ((-1 : ℤ) ^ (k.val * j.val)) • superBracket k (i + j) c (superBracket i j a b) = 0 :=
  ⟨superBracket_antisymm i j a b, superBracket_jacobi i j k a b c⟩

/-- **[BDeSES10, §5], pp. 15–16, and Lemma 3**: `{X, X} = −2r²`, `{∂, ∂} = −2Δ`,
`{∂, X} = −2(E + m/2)`, `[r², Δ] = −4(E + m/2)`, `[E + m/2, r²] = 2r²`, `[E + m/2, Δ] = −2Δ`,
`[X, r²] = 0`, `[X, Δ] = −2∂`, `[X, E + m/2] = −X`, the relations of `𝔬𝔰𝔭(1|2)`; `(F⁻)²` is a
multiple of `Δ`, `∂² = −Δ`. -/
theorem section_5 {R : Type*} [Ring R] [Algebra ℝ R] {m : ℕ} (S : DiracWeylSystem R m) :
    S.pos * S.pos + S.pos * S.pos = -2 * S.normSq ∧
      S.dirac * S.dirac + S.dirac * S.dirac = -2 * S.laplacian ∧
      S.dirac * S.pos + S.pos * S.dirac = -((2 : ℝ) • S.ospH) ∧
      S.normSq * S.laplacian - S.laplacian * S.normSq = -((4 : ℝ) • S.ospH) ∧
      S.ospH * S.normSq - S.normSq * S.ospH = 2 * S.normSq ∧
      S.ospH * S.laplacian - S.laplacian * S.ospH = -2 * S.laplacian ∧
      S.pos * S.normSq = S.normSq * S.pos ∧
      S.pos * S.laplacian - S.laplacian * S.pos = -2 * S.dirac ∧
      S.pos * S.ospH - S.ospH * S.pos = -S.pos ∧ S.laplacian = -(S.dirac * S.dirac) :=
  ⟨S.pos_mul_pos_add, S.dirac_mul_dirac_add, S.dirac_mul_pos_add, S.normSq_mul_laplacian_sub,
    S.ospH_mul_normSq_sub, S.ospH_mul_laplacian_sub, S.pos_commute_normSq, S.pos_mul_laplacian_sub,
    S.pos_mul_ospH_sub, S.laplacian_eq_neg_dirac_mul_dirac⟩

/-- **[BDeSES10, (7)] and Theorem 3, pp. 15–17**: `P(ℝ^m; S) = ⨁ X^p M_k(S)`, `S = ℂ_m I` for an
idempotent `I`, in each degree, independent and spanning. -/
theorem theorem_3 {m : ℕ} (hm : 0 < m) {I : ℂ ⊗[ℝ] EuclideanCliffordAlgebra m} (hI : I * I = I)
    (d : ℕ) :
    iSupIndep (spinorPositionMonogenicPiece I d) ∧
      ⨆ s, spinorPositionMonogenicPiece I d s = spinorHomogeneousSubmodule I d :=
  spinorFischer_internal_directSum hm hI d

/-! ## §6: Hermitean Clifford analysis ([BDeSES10, §6], pp. 17–24) -/

/-- **[BDeSES10, §6], p. 20**: `{z, ∂_z} = E_z + β`, `{z, ∂_z†} = 0`, `{z†, ∂_z†} = E_{z†} + n − β`,
`{z†, ∂_z} = 0`, `{z, z†} = |z|²`, `{∂_z, ∂_z†} = Δ/4`. -/
theorem section_6_anticommutators {R : Type*} [Ring R] [Algebra ℂ R] {n : ℕ}
    (S : DiracWeylSystem R (n + n)) :
    S.hz * S.hDirac + S.hDirac * S.hz = S.spinEuler + S.hEuler ∧
      S.hz * S.hDiracDagger + S.hDiracDagger * S.hz = 0 ∧
      S.hzDagger * S.hDiracDagger + S.hDiracDagger * S.hzDagger =
        ((n : R) - S.spinEuler) + S.hEulerDagger ∧
      S.hzDagger * S.hDirac + S.hDirac * S.hzDagger = 0 ∧
      S.hz * S.hzDagger + S.hzDagger * S.hz = S.hNormSq ∧
      S.laplacian = (4 : ℂ) • (S.hDirac * S.hDiracDagger + S.hDiracDagger * S.hDirac) :=
  ⟨S.hz_mul_hDirac_add, S.hz_mul_hDiracDagger_add, S.hzDagger_mul_hDiracDagger_add,
    S.hzDagger_mul_hDirac_add, S.hz_mul_hzDagger_add, S.laplacian_eq⟩

/-- **[BDeSES10, §6], p. 21**: `H`, `E±`, `Z`, `F±`, `F̄±` satisfy the commutation relations of
`𝔰𝔩(1|2)` in the Cartan–Weyl basis. -/
theorem section_6_sl12 {R : Type*} [Ring R] [Algebra ℂ R] {n : ℕ}
    (S : DiracWeylSystem R (n + n)) :
    (S.howeH * S.howeEp - S.howeEp * S.howeH = S.howeEp ∧
      S.howeH * S.howeEm - S.howeEm * S.howeH = -S.howeEm ∧
      S.howeEp * S.howeEm - S.howeEm * S.howeEp = (2 : ℂ) • S.howeH ∧
      S.howeZ * S.howeEp - S.howeEp * S.howeZ = 0 ∧
      S.howeZ * S.howeEm - S.howeEm * S.howeZ = 0 ∧
      S.howeZ * S.howeH - S.howeH * S.howeZ = 0) ∧
    (S.howeH * S.howeF - S.howeF * S.howeH = (1 / 2 : ℂ) • S.howeF ∧
      S.howeH * S.howeFm - S.howeFm * S.howeH = (-(1 / 2) : ℂ) • S.howeFm ∧
      S.howeH * S.howeFb - S.howeFb * S.howeH = (1 / 2 : ℂ) • S.howeFb ∧
      S.howeH * S.howeFbm - S.howeFbm * S.howeH = (-(1 / 2) : ℂ) • S.howeFbm ∧
      S.howeZ * S.howeF - S.howeF * S.howeZ = (1 / 2 : ℂ) • S.howeF ∧
      S.howeZ * S.howeFm - S.howeFm * S.howeZ = (1 / 2 : ℂ) • S.howeFm ∧
      S.howeZ * S.howeFb - S.howeFb * S.howeZ = (-(1 / 2) : ℂ) • S.howeFb ∧
      S.howeZ * S.howeFbm - S.howeFbm * S.howeZ = (-(1 / 2) : ℂ) • S.howeFbm) ∧
    (S.howeEp * S.howeF - S.howeF * S.howeEp = 0 ∧
      S.howeEm * S.howeFm - S.howeFm * S.howeEm = 0 ∧
      S.howeEp * S.howeFm - S.howeFm * S.howeEp = -S.howeF ∧
      S.howeEm * S.howeF - S.howeF * S.howeEm = -S.howeFm ∧
      S.howeEp * S.howeFbm - S.howeFbm * S.howeEp = S.howeFb ∧
      S.howeEm * S.howeFb - S.howeFb * S.howeEm = S.howeFbm ∧
      S.howeEp * S.howeFb - S.howeFb * S.howeEp = 0 ∧
      S.howeEm * S.howeFbm - S.howeFbm * S.howeEm = 0) ∧
    (S.howeF * S.howeF + S.howeF * S.howeF = 0 ∧
      S.howeFm * S.howeFm + S.howeFm * S.howeFm = 0 ∧
      S.howeFb * S.howeFb + S.howeFb * S.howeFb = 0 ∧
      S.howeFbm * S.howeFbm + S.howeFbm * S.howeFbm = 0 ∧
      S.howeF * S.howeFm + S.howeFm * S.howeF = 0 ∧
      S.howeFb * S.howeFbm + S.howeFbm * S.howeFb = 0 ∧
      S.howeF * S.howeFb + S.howeFb * S.howeF = S.howeEp ∧
      S.howeFm * S.howeFbm + S.howeFbm * S.howeFm = S.howeEm ∧
      S.howeF * S.howeFbm + S.howeFbm * S.howeF = S.howeZ - S.howeH ∧
      S.howeFm * S.howeFb + S.howeFb * S.howeFm = S.howeZ + S.howeH) :=
  ⟨S.howe_even, S.howe_H_Z_odd, S.howe_E_odd, S.howe_odd_odd⟩

/-- **[BDeSES10, Proposition 1, (10)], p. 19, and Theorem 4, p. 24** (with `proposition_2`): the
polynomials of degree `(k, l)` are the sum of
the pieces `w_s M + w'_s M` (`M` `h`-monogenic, `w_s`, `w'_s` the words `z z† z ⋯`, `z† z z† ⋯` of
length `s`), mutually orthogonal for the Fischer form. -/
theorem proposition_1 {n : ℕ} {A : Type*} [Ring A] [Algebra ℂ A] [FiniteDimensional ℂ A]
    {ι : Type*} [Fintype ι] (b : Module.Basis ι ℂ A) (𝔊 : CliffordGens A (n + n))
    (hG : ∀ a x y, basisInner b (𝔊.G a * x) y = -basisInner b x (𝔊.G a * y)) (k l : ℤ) :
    ⨆ s, hPolyPiece 𝔊 k l s = hPolyHom A n k l ∧
      ∀ {s t : ℕ}, s ≠ t → ∀ {x y : HPoly A n}, x ∈ hPolyPiece 𝔊 k l s →
        y ∈ hPolyPiece 𝔊 k l t → hPolyFischerForm b x y = 0 :=
  ⟨iSup_hPolyPiece b hG k l, fun hst _ _ hx hy => hPolyPiece_orthogonal b hG k l hst hx hy⟩

/-- **[BDeSES10, (10)], p. 19, with the spinor degree**: the polynomials of degree `(k, l)` are
the direct sum of the `M_{·,·,j}` and the `w_s^{(i)} M_{·,·,j}`, `s ≥ 1`, `i = 1, 2`, `M_{·,·,j}` the
`h`-monogenics with `β M = j M` (`S^{(j)}`-valued), indexed by `(s, i, j)`. -/
theorem equation_10 {n : ℕ} {A : Type*} [Ring A] [Algebra ℂ A] [FiniteDimensional ℂ A]
    {ι : Type*} [Fintype ι] (b : Module.Basis ι ℂ A) (𝔊 : CliffordGens A (n + n))
    (hG : ∀ a x y, basisInner b (𝔊.G a * x) y = -basisInner b x (𝔊.G a * y)) (k l : ℤ) :
    ⨆ x : ℕ × Bool × ℕ, hPolyWordPiece 𝔊 k l x.1 x.2.1 x.2.2 = hPolyHom A n k l ∧
      iSupIndep fun x : ℕ × Bool × ℕ => hPolyWordPiece 𝔊 k l x.1 x.2.1 x.2.2 :=
  ⟨iSup_hPolyWordPiece 𝔊 b hG k l, iSupIndep_hPolyWordPiece 𝔊 b hG k l⟩

section Singular

variable {M : Type*} [AddCommGroup M] [Module ℂ M]

variable {n : ℕ} (S : DiracWeylSystem (Module.End ℂ M) (n + n)) {M₀ : M} {a b : ℕ} {k : ℂ}
  (h₁ : S.hDirac M₀ = 0) (h₂ : S.hDiracDagger M₀ = 0) (hE : S.hEuler M₀ = (a : ℂ) • M₀)
  (hE' : S.hEulerDagger M₀ = (b : ℂ) • M₀) (hβ : S.spinEuler M₀ = k • M₀)
include h₁ h₂ hE hE' hβ

/-- **[BDeSES10, Lemma 4], p. 21**: `W^{(1)} = span{|z|^{2l} z M}` and
`W^{(2)} = span{|z|^{2l} z† M}` are irreducible `𝔤𝔩(2)`-modules, generated by the singular vectors
`z M`, `z† M` of `2H`-eigenvalue `a + b + n + 1`. -/
theorem lemma_4 :
    (∀ U : Submodule ℂ M, U ≤ lowestSpan S.howeEp (S.hz M₀) → (∀ u ∈ U, S.howeEp u ∈ U) →
      (∀ u ∈ U, S.howeEm u ∈ U) → U ≠ ⊥ → U = lowestSpan S.howeEp (S.hz M₀)) ∧
    ∀ U : Submodule ℂ M, U ≤ lowestSpan S.howeEp (S.hzDagger M₀) → (∀ u ∈ U, S.howeEp u ∈ U) →
      (∀ u ∈ U, S.howeEm u ∈ U) → U ≠ ⊥ → U = lowestSpan S.howeEp (S.hzDagger M₀) := by
  obtain ⟨-, -, -, h4, h5, -, h7, h8, -⟩ := S.howe_singular h₁ h₂ hE hE' hβ
  exact ⟨fun U => S.isSlTwoTriple_howe.eq_lowestSpan h5 h4 (fun i => by norm_cast; omega),
    fun U => S.isSlTwoTriple_howe.eq_lowestSpan h8 h7 (fun i => by norm_cast; omega)⟩

/-- **[BDeSES10, Lemma 4], p. 21, as printed, fails**: `Z` acts on `z M` by
`½(n − 2k + b − a + 1)` and on `Ũ^{(1)} = span{|z|^{2l} M}` by `½(n − 2k + b − a)`, so a map
commuting with `Z` sends `z M` into `Ũ^{(1)}` only to `0`: `W^{(1)}` is not isomorphic to the
module `I_{a+k,b−k}` that `Ũ^{(1)}` realizes. -/
theorem lemma_4_printed (T : M →ₗ[ℂ] M) (hT : ∀ v, T (S.howeZ v) = S.howeZ (T v))
    (hTw : T (S.hz M₀) ∈ lowestSpan S.howeEp M₀) : T (S.hz M₀) = 0 :=
  S.intertwine_howeZ_hz_eq_zero h₁ h₂ hE hE' hβ T hT hTw

/-- **[BDeSES10, (11)], p. 21**, with `c₂ = n + b − k`: `((a + k) z z† − (n + b − k) z† z) M` is
harmonic, of `2H`-eigenvalue `a + b + n + 2` and `2Z`-eigenvalue `n − 2k + b − a`. -/
theorem equation_11 :
    S.hLap ((a + k) • S.hz (S.hzDagger M₀) - (n + b - k) • S.hzDagger (S.hz M₀)) = 0 := by
  have h := (S.howe_singular h₁ h₂ hE hE' hβ).2.2.2.2.2.2.2.2.2.1
  rwa [DiracWeylSystem.howeEm_apply, smul_eq_zero, or_iff_right (by norm_num)] at h

/-- **[BDeSES10, (11)], p. 21, as printed, fails**: with `c₂ = b + m − k`, `m = 2n`, the
Laplacian is `−n(a + k) M`. -/
theorem equation_11_printed :
    S.hLap ((a + k) • S.hz (S.hzDagger M₀) - (b + 2 * n - k) • S.hzDagger (S.hz M₀)) =
      (-(n * (a + k))) • M₀ :=
  S.hLap_howe_printed h₁ h₂ hE hE' hβ

/-- **[BDeSES10, Lemma 5], p. 22**: `Ũ^{(1)} = span{|z|^{2l} M}` and
`Ũ^{(2)} = span{|z|^{2l} (c₁ z z† − c₂ z† z) M}` are irreducible, generated by singular vectors of
`2H`-eigenvalues `a + b + n` and `a + b + n + 2` and the same `2Z`-eigenvalue `n − 2k + b − a`. -/
theorem lemma_5 (hn : 0 < n) :
    (∀ U : Submodule ℂ M, U ≤ lowestSpan S.howeEp M₀ → (∀ u ∈ U, S.howeEp u ∈ U) →
      (∀ u ∈ U, S.howeEm u ∈ U) → U ≠ ⊥ → U = lowestSpan S.howeEp M₀) ∧
    ∀ U : Submodule ℂ M,
      U ≤ lowestSpan S.howeEp ((a + k) • S.hz (S.hzDagger M₀) - (n + b - k) • S.hzDagger (S.hz M₀)) →
      (∀ u ∈ U, S.howeEp u ∈ U) → (∀ u ∈ U, S.howeEm u ∈ U) → U ≠ ⊥ →
      U = lowestSpan S.howeEp ((a + k) • S.hz (S.hzDagger M₀) - (n + b - k) • S.hzDagger (S.hz M₀)) := by
  obtain ⟨h1, h2, -, -, -, -, -, -, -, h10, h11, -⟩ := S.howe_singular h₁ h₂ hE hE' hβ
  exact ⟨fun U => S.isSlTwoTriple_howe.eq_lowestSpan h2 h1 (fun i => by norm_cast; omega),
    fun U => S.isSlTwoTriple_howe.eq_lowestSpan h11 h10 (fun i => by norm_cast; omega)⟩

/-- **[BDeSES10, (12)–(14) and Proposition 2], pp. 22–23**: the singular vectors `M`, `z M`, `z† M`,
`(c₁ z z† − c₂ z† z) M` (`c₁ = a + k`, `c₂ = n + b − k`) with their weights, and the lowering
identities `∂_z(z M) = c₁ M`, `∂_z†(z M) = 0`, `∂_z(z† M) = 0`, `∂_z†(z† M) = c₂ M`,
`∂_z∂_z†(c₁ z z† − c₂ z† z) M = −c₁c₂(1 + c₁ + c₂) M`. -/
theorem proposition_2 :
    (S.howeEm M₀ = 0 ∧ ((2 : ℂ) • S.howeH) M₀ = ((a : ℂ) + b + n) • M₀ ∧
      ((2 : ℂ) • S.howeZ) M₀ = (n - 2 * k + b - a) • M₀ ∧
    S.howeEm (S.hz M₀) = 0 ∧ ((2 : ℂ) • S.howeH) (S.hz M₀) = ((a : ℂ) + b + n + 1) • S.hz M₀ ∧
      ((2 : ℂ) • S.howeZ) (S.hz M₀) = (n - 2 * k + b - a + 1) • S.hz M₀ ∧
    S.howeEm (S.hzDagger M₀) = 0 ∧
      ((2 : ℂ) • S.howeH) (S.hzDagger M₀) = ((a : ℂ) + b + n + 1) • S.hzDagger M₀ ∧
      ((2 : ℂ) • S.howeZ) (S.hzDagger M₀) = (n - 2 * k + b - a - 1) • S.hzDagger M₀ ∧
    S.howeEm ((a + k) • S.hz (S.hzDagger M₀) - (n + b - k) • S.hzDagger (S.hz M₀)) = 0 ∧
      ((2 : ℂ) • S.howeH) ((a + k) • S.hz (S.hzDagger M₀) - (n + b - k) • S.hzDagger (S.hz M₀)) =
        ((a : ℂ) + b + n + 2) •
          ((a + k) • S.hz (S.hzDagger M₀) - (n + b - k) • S.hzDagger (S.hz M₀)) ∧
      ((2 : ℂ) • S.howeZ) ((a + k) • S.hz (S.hzDagger M₀) - (n + b - k) • S.hzDagger (S.hz M₀)) =
        (n - 2 * k + b - a) •
          ((a + k) • S.hz (S.hzDagger M₀) - (n + b - k) • S.hzDagger (S.hz M₀))) ∧
    (S.hDirac (S.hz M₀) = (a + k) • M₀ ∧ S.hDiracDagger (S.hz M₀) = 0 ∧
      S.hDirac (S.hzDagger M₀) = 0 ∧ S.hDiracDagger (S.hzDagger M₀) = (n + b - k) • M₀ ∧
      S.hDirac (S.hDiracDagger
        ((a + k) • S.hz (S.hzDagger M₀) - (n + b - k) • S.hzDagger (S.hz M₀))) =
        (-((a + k) * (n + b - k) * (1 + (a + k) + (n + b - k)))) • M₀) :=
  ⟨S.howe_singular h₁ h₂ hE hE' hβ, S.howe_lowering h₁ h₂ hE hE' hβ⟩

/-- **[BDeSES10, (12)], p. 22**: `𝕍 = span{w_s^{(i)} M} = (Ũ⁽¹⁾ ⊕ Ũ⁽²⁾) ⊕ (W⁽¹⁾ ⊕ W⁽²⁾)`, the
`span{|z|^{2l} v}` of the four singular vectors `v`, the sum direct. -/
theorem equation_12 (hn : 0 < n) :
    S.howeModule M₀ = lowestSpan S.howeEp M₀ ⊔ lowestSpan S.howeEp (S.howeQ M₀ a b k) ⊔
      lowestSpan S.howeEp (S.hz M₀) ⊔ lowestSpan S.howeEp (S.hzDagger M₀) ∧
    ∀ {x₁ x₄ x₂ x₃ : M}, x₁ ∈ lowestSpan S.howeEp M₀ →
      x₄ ∈ lowestSpan S.howeEp (S.howeQ M₀ a b k) → x₂ ∈ lowestSpan S.howeEp (S.hz M₀) →
      x₃ ∈ lowestSpan S.howeEp (S.hzDagger M₀) → x₁ + x₄ + x₂ + x₃ = 0 →
      x₁ = 0 ∧ x₄ = 0 ∧ x₂ = 0 ∧ x₃ = 0 :=
  S.howeModule_eq_sup h₁ h₂ hE hE' hβ hn

/-- **[BDeSES10, Proposition 2], p. 22**: `𝕍 = span{w_s^{(i)} M}` is an irreducible
`𝔰𝔩(1|2)`-module: `∂_z`, `∂_z†` keep it (as `z`, `z†` do), and a nonzero subspace stable under
`z`, `z†`, `∂_z`, `∂_z†` is all of it (`c₁ = a + k ≠ 0`, `c₂ = n + b − k ≠ 0`). -/
theorem proposition_2_irreducible (hn : 0 < n) (hc₁ : (a : ℂ) + k ≠ 0)
    (hc₂ : (n : ℂ) + b - k ≠ 0) :
    (∀ u ∈ S.howeModule M₀, S.hDirac u ∈ S.howeModule M₀ ∧
      S.hDiracDagger u ∈ S.howeModule M₀) ∧
    ∀ U : Submodule ℂ M, U ≤ S.howeModule M₀ → (∀ u ∈ U, S.hz u ∈ U) →
      (∀ u ∈ U, S.hzDagger u ∈ U) → (∀ u ∈ U, S.hDirac u ∈ U) →
      (∀ u ∈ U, S.hDiracDagger u ∈ U) → U ≠ ⊥ → U = S.howeModule M₀ :=
  ⟨fun _ hu => S.hDirac_mem_howeModule h₁ h₂ hE hE' hβ hn hu,
    fun _ hU hz hzd hd hdd hne => S.eq_howeModule h₁ h₂ hE hE' hβ hn hc₁ hc₂ hU hz hzd hd hdd hne⟩

end Singular

end CliffordAnalysis.BDeSES10
