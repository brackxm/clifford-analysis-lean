/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Distribution.RadialFamiliesMeromorphic
public import CliffordAnalysis.Distribution.RadialFamiliesSpecial
public import CliffordAnalysis.Distribution.RotationInvariance

/-!
# [Bra25]: Clifford distributions revisited

F. Brackx, "Clifford distributions revisited," *Axioms* **14** (2025), 533,
doi:10.3390/axioms14070533. Read in full in the published version (90 pages, page numbers as
printed, "n of 90"), checked against the rendered pages; every page pin, statement number and
display number below is the published version's. The file was first written from the author's
version dated 2025-06-14 (109 pages) and its declaration names keep that version's numbering (see
*Concordance* below). The author's version is a revision of [Bra24a] (arXiv:2402.03825, read in its
version of 2024-03-21): the two texts share about 31,100 of their about 33,300 words, the displays
(1)–(116) keep their numbers, and so do Definitions 1–16, Propositions 1–8, Remarks 1–12 and
Example 1. The published paper's statements: Definitions 1–15 and A1–A3, Lemmas 1–2 and A1–A9,
Propositions 1–3 and A1–A5, Remarks 1–11 and A1, Example 1 and the displays (1)–(117) and (A1).
Its sections: §1 introduction (pp. 1–3); §2 signumdistributions (pp. 3–4); §3 cartesian operators
(pp. 4–9); §4 signum-pairs and cross-pairs (pp. 9–12); §5 spherical operators (pp. 12–15); §6
action uniqueness (pp. 15–16); §7 cartesian derivatives of signumdistributions (pp. 16–17); §8 the
actions on `T_λ`, `U_λ` (§§8.1–8.9, pp. 17–42); §9 their cartesian derivatives (pp. 42–55); §10
powers of `x` (pp. 55–65); §11 physics in `ℝ³` (pp. 65–75); §12 conclusions (p. 75); Appendix A,
`Fp x₊^μ` (pp. 75–77); Appendix B, `T_λ`, `U_λ` and their normalizations `T*_λ`, `U*_λ` (pp.
77–83); Appendix C, the spherical means (pp. 83–84); Appendix D, some specific distributions (pp.
84–88); Appendix E, Clifford algebra and Clifford analysis (pp. 88–89).

Against [Bra24a]: [Bra24a]'s §11 (the normalized distributions, Lemma 2, Propositions 4–8, Remark
12) is the second half of Appendix B, its Lemma 2 now Lemma A4, its Propositions 4–8 now
Propositions A1–A5, its Remark 12 now Remark A1, its list of properties (i)–(iv) of `T*_λ`, `U*_λ`
now (i), (ii), (v), (vi) with the new (iii) `ET*_λ = λT*_λ`, `EU*_λ = λU*_λ` and (iv) `ΓT*_λ = 0`,
`ΓU*_λ = (m − 1)U*_λ`; [Bra24a]'s §12 is §11 (§§12.1–12.6 now §§11.1–11.6), its Lemma 3 now Lemma
2, its Lemmas 4–6 now Lemmas A1–A3, its Appendix 3 now Appendix D; Definition A1 now defines the
spherical means it uses; Appendix C (Definition A2, Lemmas A5–A9) is new, the spherical means of
[BDS04, §3] and [Bra24c, §11, Lemmas 5–9]; Lemma 1 adds "`c` being an arbitrary vector constant";
§2 states the product rules as `eⱼ² = −1`, `eᵢeⱼ = −eⱼeᵢ` (`i ≠ j`).

The published version against the author's version of 2025-06-14: the same sections in the same
order, the text copy-edited, the pages shifted (§4 from p. 9 instead of p. 8, §8.1 from p. 18
instead of p. 20, §9 from p. 42 instead of p. 52, §11 from p. 65 instead of p. 79, the appendices
from p. 75 instead of p. 90);
the appendices lettered, Appendices 1–4 now Appendices A–D, and a new Appendix E (the basics of
Clifford algebra and Clifford analysis, Definition A3 of monogenicity); the appendix statements
renumbered, Definitions 16–17 now Definitions A1–A2, Lemmas 3–11 now Lemmas A1–A9, Propositions 4–8
now Propositions A1–A5, Remark 12 now Remark A1; Definitions 1–15, Lemmas 1–2, Propositions 1–3,
Remarks 1–11 and Example 1 keep their numbers. The displays: (1)–(22) keep their numbers, the
empty display label (23) is merged into (22), (24)–(30) are now (23)–(29), (31) is split into (30)
(`EU_{−m−2ℓ+1}`) and (31) (`ΓU_{−m−2ℓ+1}`), (32)–(104) keep their numbers, §9.3 numbers two
formulas of the author's version as (105), (106) (`∂ₖ∂ⱼT_{−m+2}`, `∂ⱼ²T_{−m+2}`), (105)–(115) are
now (107)–(117), and (116) is (A1). Every numbered statement and display of the author's version
is in the published version, and the eight errata below and the index misprints listed under the
departures are all still printed there.

*Concordance.* The declaration names are those of the author's version and stay as released; in the
published numbering:

* `definition_16` is Definition A1 (p. 77), `definition_17` Definition A2 (p. 83);
* `lemma_3`, `lemma_3_mul` are Lemma A1, `lemma_4`, `lemma_4_zero`, `lemma_4_neg` Lemma A2,
  `lemma_5` Lemma A3 (p. 77); `lemma_6`, `lemma_6_U` Lemma A4 (p. 82); `lemma_7*`, `lemma_8*`,
  `lemma_9*` Lemmas A5, A6, A7 (p. 83); `lemma_10*`, `lemma_11*` Lemmas A8, A9 (p. 84);
* `proposition_4` … `proposition_8` are Propositions A1–A5 (pp. 80–83), `remark_12` Remark A1
  (p. 81);
* `appendix_1` is in Appendix A, `appendix_2*` in Appendix B, `appendix_3_*` in Appendix C,
  `appendix_4_*` in Appendix D;
* `equation_22` is (22); `equation_24` … `equation_27` are (23)–(26); `equation_28_30` is (27),
  (29); `equation_28`, `equation_29` are (27), (28); `equation_29_31_33` is (28), (31), (33);
  `equation_30`, `equation_30_succ` are (29); `equation_31` is (30); `equation_105` … `equation_108`
  are (107)–(110); `equation_109_110` is (111), (112); `equation_111_112` is (113), (114);
  `equation_113` is (115); `equation_114`, `equation_114_three` are (116); `equation_115` is (117);
  `equation_116` is (A1); every other `equation_N` is (N), and the new (105), (106) are
  `section_9_3_coordDerivD_coordDerivD_distT_two_sub`;
* the names carrying a page of the author's version: `section_8_p19`,
  `section_8_p19_radialFamilyT_removable_eq`, `section_8_p19_finitePartComplex_removable` and
  `section_8_p20_continuousAt_radialFamilyU_removable` are on p. 17,
  `section_8_p20_radialFamilyU_removable_eq` on p. 18; `section_8_2_p23_T_zero`,
  `section_8_2_p23_log` on p. 20; `section_8_7_p39` on p. 32; `section_9_p52_commutator_printed`,
  `section_9_p52_sum_sq_printed` on p. 42; `section_10_3_p70_entire_printed` on p. 58;
  `section_10_4_p75_entire_printed` on p. 62; `section_11_4_p84`, `section_11_4_p84_rightVecMulD`,
  `section_11_4_p84_divergence`, `section_11_4_p84_printed` on p. 70, `section_11_4_p85` on p. 71;
  `appendix_2_p93`, `appendix_2_p93_residue`, `appendix_2_p94`, `appendix_2_p94_U` on p. 79
  (Appendix B); `appendix_4_p101_fundamental` on p. 85, `appendix_4_p103_fundamental` on p. 86,
  `appendix_4_p107` on p. 88 (Appendix D).

The setting: test functions `φ ∈ D(ℝ^m)` are `𝓓(euclideanOpens m, ℝ)` on `EuclideanPoint m`; a
distribution is an `ℝ`-linear functional with values in `ℂ ⊗ ℝ_{0,m}` (`CliffordDist m`, values in
`ComplexClifford m` with generators `cliffordE j`, `eⱼ² = −1`); `λ ∈ ℂ` is `s`.  The library reads
the paper's objects as follows (`Distribution/ComplexCliffordDistribution.lean`,
`Distribution/RadialFamilies.lean`, `Distribution/SignumCalculus.lean`,
`Distribution/RadialFamiliesSignum.lean` and the modules after them):

* `T_λ`, `U_λ` (Definition 1) are `distT m s`, `distU m s`, through the complex finite part
  `Fp r₊^μ` (`finitePartComplex`, Appendix A) of the spherical means `a_mΣ⁰[φ]`, `a_mΣ¹[φ]`;
  `a_m` is `sphereArea m`, `C(m, ℓ)` is `cmlCoeff m ℓ`; `δ` is `deltaD m`, `∂ᵏδ` is
  `diracDeltaPow m k`; the spherical means `Σ⁰[φ]`, `Σ¹[φ]` (Definitions A1–A2) are
  `sphericalMean m φ` and, coordinate by coordinate, `sphericalMeanCoord m j φ`, and
  `a_mΣ⁰[φ]`, `a_mΣ¹[φ]` are `sphereIntegralRadial m φ`, `sphereIntegralRadialCoord m j φ`;
* `x`, `∂`, `E`, `Γ`, `Δ`, `r²`, `xⱼ`, `∂ⱼ`, `L_{jk}` are `vecMulD`, `diracD`, `eulerD`, `gammaD`,
  `lapD`, `normSqMulD`, `coordMulD j`, `coordDerivD j`, `angMomD j k`; left and right products by a
  constant `a` are `lmulD a`, `rmulD a`; the vector variable at a point is `cliffordVec m x`;
* a signumdistribution `ˢU`, a functional on `Ω = {ωφ : φ ∈ D(ℝ^m)}`, is stored as its pairing
  `φ ↦ ⟨ˢU, ωφ⟩` (`CliffordSignum m`; `CliffordSignum.onOmega` is the functional on `Ω`, `φ ↦ ωφ`
  being one-to-one); `T^∨ = ωT` and `ˢU^∧ = (−ω)ˢU` are `vee`, `wedge`; `ˢT_λ`, `ˢU_λ` are
  `signumT m s`, `signumU m s`;
* the signum-partner `P^∨ = ωP(−ω)` of `P` is `signumPartner P` (`sVecMul`, `sDirac` = `D`,
  `sEuler`, `sGamma`, `sLap` = `Z`, `sNormSqMul`, `sCoordDeriv j` = `dⱼ`, …); the cross operators
  of §5 are `omegaD` (`ωT`), `radialMulD` (`rT`), `radialDerivD` (`∂_rT`), `angularDerivD`
  (`∂_ωT`), `radialDivD` (`T/r`), `omegaCoordD j` (`ωⱼT`), `angularDerivCoordD j` (`∂_{ωⱼ}T`) and
  their partners `sOmega`, `sRadialMul`, `sRadialDeriv`, `sAngularDeriv`, `sRadialDiv`,
  `sOmegaCoord j`;
* the powers of §10 are `fpPow m k` (`Fp x^k`), `sFpPow m k`, `ixPow m s` (`(ix)^λ`), `sIxPow m s`;
  the normalized distributions of Appendix B are `distTStar`, `distUStar`, `signumTStar`,
  `signumUStar`.

Numbered statements are tagged with their page; the section headers give the page ranges.

Where the formal statement departs from the paper (as for [Bra24a]):

* an action that the paper describes as an equivalence class (a division by `x`, `r` or `r²`:
  `x⁻¹`, `r⁻¹`, `r⁻²`, `ω∂_r`, `r⁻¹∂_ω`, `D` and `Z` on distributions, `∂` and `Δ` on
  signumdistributions, `∂_r`, `ωⱼ`, `∂_{ωⱼ}`, `∂_r²`, `r⁻¹∂_r`, `r⁻²Δ*`, `r⁻²Z*`, `dⱼ` on
  distributions, `∂ⱼ` on signumdistributions) is a set, the class of all solutions (`divX`,
  `divNormSq`, …), and the paper's formula `P X = Y` for it is stated as `Y ∈ P X`; "for arbitrary
  constants `c`" is `∀ c`; uniquely determined actions are stated as equalities;
* signumdistributions are modelled by their pairing `φ ↦ ⟨ˢU, ωφ⟩` on `Ω ≅ D(ℝ^m)`, and
  distributions and signumdistributions are linear functionals, continuity a hypothesis where a
  statement needs it (`IsContinuousD`); the topology of `Ω` through the spaces `V`, `W` of [Bra19]
  is built and is that of `D(ℝ^m)`, a signumdistribution in the paper's sense being one whose
  associated distribution is continuous (`IsSignumDistribution`, `isSignumDistribution_iff_wedge`,
  `Distribution/SignumContinuity.lean`); test functions are real-valued, values lie in
  `ℂ ⊗ ℝ_{0,m}`;
* radiality (Definition 10) is read infinitesimally, as `L_{jk}T = 0` for every angular momentum
  (`IsRadialD`), and for signumdistributions only through the associated distribution
  (`IsSignumRadial`); with the rotation group itself, invariance under every `Q ∈ SO(m)`
  (`IsRotationInvariantD`, `IsRotationInvariantSignum`), a continuous (signum)distribution is
  radial if and only if it is radial in the infinitesimal reading (`definition_10_group`,
  `definition_10_group_signum`), so that §6 applies to it, and `T_λ`, `ˢU_λ` are rotation
  invariant for every `λ` (`definition_10_distT_group`, `definition_10_signumU_group`);
* holomorphy, meromorphy, residues and the limits in `λ` (Appendix B, §§10.3–10.4) are stated test
  function by test function, for `λ ↦ ⟨T_λ, φ⟩`;
* the pairs `j ≠ k` and `j = k` of §9 are one statement, `if j = k then … else 0` being the extra
  term of `∂ⱼ²`, `dⱼ²`; where the paper indexes by `ℓ = 1, 2, …` the statement is at `ℓ + 1`;
* the ill-typed index misprints of [Bra24a] that [Bra25] keeps, all still printed in the published
  version, are corrected silently: p. 31 `U_{−m+1}` for `U_{−m−2ℓ+1}`; p. 32 `T_{m−2ℓ}`,
  `ˢU_{m−2ℓ}` for `T_{−m−2ℓ}`, `ˢU_{−m−2ℓ}`; p. 41 `U_{−m+2ℓ−1}` for `U_{−m−2ℓ−1}` and
  `ˢT_{−m+2ℓ−1}` for `ˢT_{−m−2ℓ−1}`; p. 43 `ET_{−m−2ℓ+1}` for
  `ET_{−m−2ℓ}`; p. 45 `Σ^m_{ℓ=1}` for `Σ^m_{j=1}`; p. 46 `EU_{−m+2ℓ+1}` for `EU_{−m−2ℓ+1}`; p. 47
  `Σ^ℓ_{j=1}` for `Σ^m_{j=1}`; p. 64 `∂Fp ˢx^{−m−2ℓ−1} = (2ℓ + 2)Fp x^{−m−2ℓ−2}` for
  `Fp ˢx^{−m−2ℓ−2}`; p. 77, the second bullet of Lemma A3, `⟨Fp x₊ⁿ, φ/x^k⟩ = ⟨Fp x₊^{μ−k}, φ⟩`
  for `⟨Fp x₊^{n−k}, φ⟩`; in the proofs, p. 81 `x⁻¹U_{−m−2ℓ−1}` for `x⁻¹U*_{−m−2ℓ−1}` in (ii′) of
  Proposition A1 and p. 81 the stray factor `∂^{2ℓ+1}` before the bracket in (ii′) of Proposition
  A2;
* p. 40 prints `r⁻²Z*U_{−m+2} = 0` and `r⁻²Z*U_{−m} = 0` (the author's version alike, pp. 48 and 49)
  in the lists for `ˢU_{−m+2}` and `ˢU_{−m}`, whose other three lines carry the `ˢ`. The printed
  forms are true, `section_8_9_lapParts_distU` at `λ = −m + 2` and `λ = −m`, so they are no errata;
  the lists are read on `ˢU`, `r⁻²Z*ˢU_{−m+2} ∋ 0` and `r⁻²Z*ˢU_{−m} ∋ 0`
  (`section_8_9_lapParts_signumU_two_sub`, `section_8_9_lapParts_signumU_neg`), as the signum pair
  `(Δ*, Z*)` gives them from `r⁻²Δ*T_{−m+2} ∋ 0`, `r⁻²Δ*T_{−m} ∋ 0`;
* Appendix B (p. 80) refers the Fourier transform to "property (iv)"; it is property (vi)
  (`appendix_2_vi`), (iv) being `ΓT*_λ = 0`, `ΓU*_λ = (m − 1)U*_λ` since the revision;
* Remark 6 is read on distributions, where `dⱼ`, `D`, `x⁻¹`, `r⁻²` act by classes: the
  printed value is a member built from one `B ∈ [r⁻²T]` (`remark_6`, `remark_6_D`), and for the
  partner pairs `[D, ∂]`, `[dⱼ, ∂ⱼ]` on signumdistributions with the left product `sLmul`
  (`remark_6_partner`, `remark_6_partner_D`);
* §6's "uniquely determined" (the sufficient conditions (i)–(v) recalled from [Bra18]) is read on
  the class as the source parametrizes it, a particular solution plus the arbitrary constants of
  Lemma 1 and Proposition 2 (`S + δc`, `S + δc + Σⱼ∂ⱼδcⱼ`): at most one member of the prescribed
  kind (`section_6_i` … `section_6_v`); signum-radial distributions (`T = ωf(r)`) and radial
  signumdistributions are read through the spherical Dirac operator, `ΓT = (m − 1)T`
  (`IsSignumRadialD`, `IsRadialSignum`). On the full class of all solutions (i), (iv) and (v) hold
  for its continuous members (`IsContinuousD`; `section_6_i_full`, `section_6_iv_full`,
  `section_6_v_full`), through the structure of the distributions supported at the origin, and
  (ii) and (iii) fail for `m ≥ 2` (Errata); there, members with a radial difference still coincide
  (`section_6_ii_radial_difference`);
* the spherical means of `ωφ` (Lemma A5) are taken for `r > 0`, where `ωφ = (x/|x|)φ` is smooth;
  Lemmas A5–A7, Clifford-valued in the paper, are stated in coordinates, Lemmas A6–A7 for `a_mΣ⁰`,
  `a_mΣ¹` and Lemma A7 times `r`, as in [Bra24c]; `{∂^{2ℓ}φ}(0) = (−1)^ℓΔ^ℓφ(0)` and
  `{∂^{2ℓ+1}φ}ⱼ(0) = (−1)^ℓ∂ⱼΔ^ℓφ(0)` in Lemmas A8–A9.

Not stated: §1's introduction and survey; Table 1 (a list of the signum-pairs, each stated where it
is used); Remark 3 (the action of `ωⱼ` on Clifford-valued (signum)distributions is defined by
linearity in the components: notation); Remark 5 (defines `−ω∂_{ωⱼ}` through a commutative
diagram); Remark 7 and Remark 9 (comments on a choice and on notation); the convolution operators
`H`, `(−Δ)^{1/2}` and `HD` of Appendix D (pp. 87–88; their kernels are stated,
`appendix_4_p107`); §12, the conclusions; Appendix E (the basics of Clifford algebra and Clifford
analysis, recalled).

The section *Errata* states, for the paper's errors that the library refutes, the printed form and
its failure, each proved by one declaration; the README's errors found in the
sources lists them with the corrected forms. All eight printed forms refuted in [Bra24a] are kept
in [Bra25], in the author's version and in the published version alike, with the same declarations
refuting them.

This file is [Bra25]'s reference key: `references.md` points here and records how the paper was
read.
-/

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory ClassicalAnalysis
open scoped Distributions ContDiff

namespace CliffordAnalysis.Bra25

/-! ### §1: the distributions `T_λ`, `U_λ` (pp. 1–2) -/

/-- **[Bra25, Definition 1, p. 1]**: for all `λ ∈ ℂ` and test functions `φ`,
`⟨T_λ, φ⟩ = a_m⟨Fp r₊^{λ+m−1}, Σ⁰[φ]⟩`, the spherical mean `a_mΣ⁰[φ]` being
`sphereIntegralRadial m φ` and `Fp r₊^μ` the complex finite part `finitePartComplex`. -/
theorem definition_1 {m : ℕ} (s : ℂ) (φ : 𝓓(euclideanOpens m, ℝ)) :
    distT m s φ =
      finitePartComplex (s + m - 1) (sphereIntegralRadial m φ) • (1 : ComplexClifford m) :=
  distT_apply s φ

/-- **[Bra25, Definition 1, p. 2]**: `⟨U_λ, φ⟩ = a_m⟨Fp r₊^{λ+m−1}, Σ¹[φ]⟩`, `a_mΣ¹[φ]` having the
coordinates `sphereIntegralRadialCoord m j φ`. -/
theorem definition_1_U {m : ℕ} (s : ℂ) (φ : 𝓓(euclideanOpens m, ℝ)) :
    distU m s φ =
      ∑ j, finitePartComplex (s + m - 1) (sphereIntegralRadialCoord m j φ) • cliffordE j :=
  distU_apply s φ

/-! ### §2: signumdistributions (pp. 3–4) -/

/-- **[Bra25, §2, p. 3]**: the product rules of the basis vectors, `eⱼ² = −1`. -/
theorem section_2_sq {m : ℕ} (j : Fin m) : cliffordE j * cliffordE j = -1 :=
  cliffordE_mul_self j

/-- **[Bra25, §2, p. 3]**: the product rules of the basis vectors, `eᵢeⱼ = −eⱼeᵢ` for `i ≠ j`. -/
theorem section_2_anticomm {m : ℕ} {i j : Fin m} (h : i ≠ j) :
    cliffordE i * cliffordE j = -(cliffordE j * cliffordE i) :=
  cliffordE_mul_comm_of_ne h

/-- **[Bra25, §2, p. 3]**: in `xy = x·y + x∧y` the dot product `x·y = ½(xy + yx)` is the scalar
`−Σⱼxⱼyⱼ`, commutative, and `x∧y = ½(xy − yx)` is anticommutative: `xy + yx = −2Σⱼxⱼyⱼ`. -/
theorem section_2_dot {m : ℕ} (x y : EuclideanPoint m) :
    cliffordVec m x * cliffordVec m y + cliffordVec m y * cliffordVec m x =
      (-(2 * ∑ j, x j * y j : ℝ) : ℂ) • (1 : ComplexClifford m) :=
  cliffordVec_mul_add_swap x y

/-- **[Bra25, §2, p. 3]**: `xx = x·x = −|x|²`. -/
theorem section_2_sq_vec {m : ℕ} (x : EuclideanPoint m) :
    cliffordVec m x * cliffordVec m x = -((euclideanNorm x ^ 2 : ℝ) : ℂ) • (1 : ComplexClifford m) :=
  cliffordVec_mul_self x

/-- **[Bra25, §2, p. 3]**: `ωω = ω·ω = −|ω|² = −1` for `ω ∈ S^{m−1}`. -/
theorem section_2_omega_sq {m : ℕ} {w : EuclideanPoint m} (hw : euclideanNorm w = 1) :
    cliffordVec m w * cliffordVec m w = -1 :=
  cliffordVec_mul_self_of_euclideanNorm_eq_one hw

/-- **[Bra25, §2]**: **The associated signumdistribution is unique**. -/
theorem section_2 {m : ℕ} {T : CliffordDist m} {S : CliffordSignum m} (h : ∀ φ, S φ = -T φ) : S =
    vee T :=
  eq_vee_of_forall h

/-- **[Bra25, §2]**: a signumdistribution is a functional on `Ω = {ωφ : φ ∈ D(ℝ^m)}`; the library
stores it as `φ ↦ ⟨ˢU, ωφ⟩`, and `ˢU.onOmega` is the functional on `Ω` itself. -/
theorem section_2_omega {m : ℕ} (hm : 0 < m) (S : CliffordSignum m) (φ : 𝓓(euclideanOpens m, ℝ)) :
    S.onOmega hm (signumEquiv hm φ) = S φ :=
  CliffordSignum.onOmega_apply hm S φ

/-- **[Bra25, §2]**: the distribution `ˢU^∧ = (−ω)ˢU` associated to `ˢU`,
`⟨ˢU^∧, φ⟩ = −⟨ˢU, ωφ⟩`. -/
theorem section_2_wedge {m : ℕ} (S : CliffordSignum m) (φ : 𝓓(euclideanOpens m, ℝ)) :
    wedge S φ = -S φ :=
  wedge_apply S φ

/-- **[Bra25, §2]**: `T^{∨∧} = T`. -/
theorem section_2_wedge_vee {m : ℕ} (T : CliffordDist m) : wedge (vee T) = T :=
  wedge_vee T

/-- **[Bra25, §2]**: `ˢU^{∧∨} = ˢU`. -/
theorem section_2_vee_wedge {m : ℕ} (S : CliffordSignum m) : vee (wedge S) = S :=
  vee_wedge S

/-- **[Bra25, (1), p. 4; Definition 3, p. 12]**: the signumdistribution `T^∨ = ωT` associated to `T`,
`⟨T^∨, ωφ⟩ = −⟨T, φ⟩`. -/
theorem equation_1 {m : ℕ} (T : CliffordDist m) (φ : 𝓓(euclideanOpens m, ℝ)) : vee T φ = -T φ :=
  vee_apply T φ

/-! ### §3: cartesian operators (pp. 4–9) -/

/-- **[Bra25, §3, Remark 1, p. 9]**: **`r²Δ = E(E − 1) + (m − 1)E + Δ*`**, `Δ* = (m − 2)Γ − Γ²`: the
cartesian form of `Δ = ∂_r² + (m − 1)r⁻¹∂_r + r⁻²Δ*`. -/
theorem section_3 {m : ℕ} (T : CliffordDist m) : normSqMulD (lapD T) = eulerD (eulerD T) - eulerD T
    + ((m : ℂ) - 1) • eulerD T + lapBeltramiD T :=
  normSqMulD_lapD T

/-- **[Bra25, Lemma 1, the true half, p. 4]**: **`xδc = 0`**: with `S`, every `S + δc` solves
`xS = T`, `c` being an arbitrary vector constant `Σⱼcⱼeⱼ` (indeed any constant of `ℂ ⊗ ℝ_{0,m}`). -/
theorem lemma_1 {m : ℕ} {S T : CliffordDist m} (h : S ∈ divX T) (c : Fin m → ℂ) :
    S + rmulD (∑ j, c j • cliffordE j) (deltaD m) ∈ divX T :=
  add_deltaD_mem_divX h _

/-- **[Bra25, (2), p. 5]**: `x∂ = −E − Γ`, i.e. `x·∂ = −E` and `x∧∂ = −Γ`. -/
theorem equation_2 {m : ℕ} (T : CliffordDist m) : vecMulD (diracD T) = -eulerD T - gammaD T :=
  vecMulD_diracD T

/-- **[Bra25, (3), Definition 2, p. 6]**: `(ω∂_r)T = [−x⁻¹ET]`, the class of the solutions `S` of
`xS = −ET`. -/
theorem equation_3 {m : ℕ} (T : CliffordDist m) : radialDiracD T = divX (-eulerD T) :=
  rfl

/-- **[Bra25, (4), Definition 2, p. 7]**: `(r⁻¹∂_ω)T = [−x⁻¹ΓT]`. -/
theorem equation_4 {m : ℕ} (T : CliffordDist m) : angularDiracD T = divX (-gammaD T) :=
  rfl

/-- **[Bra25, (5), p. 7], the entanglement condition**: for `S₁ ∈ (ω∂_r)T`, `S₂ ∈ (r⁻¹∂_ω)T`, the
difference `∂T − S₁ − S₂` is a null-solution of `x`, as `x∂ = −E − Γ`. -/
theorem equation_5 {m : ℕ} {T S₁ S₂ : CliffordDist m} (h₁ : S₁ ∈ radialDiracD T)
    (h₂ : S₂ ∈ angularDiracD T) : diracD T - S₁ - S₂ ∈ divX 0 :=
  diracD_sub_mem_divX_zero h₁ h₂

/-- **[Bra25, Proposition 1, p. 7]**: `∂_ω² = Γ² − (m − 1)Γ`. -/
theorem proposition_1 {m : ℕ} (T : CliffordDist m) : angularSqD T = gammaD (gammaD T) -
    ((m : ℂ) - 1) • gammaD T :=
  angularSqD_eq T

/-- **[Bra25, Proposition 1, p. 7]**: `Δ* = ω∂_ω − ∂_ω² = (m − 2)Γ − Γ²`, `ω∂_ωT = −ΓT`. -/
theorem proposition_1_lapBeltrami {m : ℕ} (T : CliffordDist m) : -gammaD T - angularSqD T =
    lapBeltramiD T :=
  neg_gammaD_sub_angularSqD T

/-- **[Bra25, Proposition 2 (i), p. 8]**: for `xS₁ = −ET`, `xS₂ = ES₁` and any constants,
`S₂ + δc₂ − ∑ⱼ ∂ⱼδ c₁ⱼ ∈ ∂_r²T`. -/
theorem proposition_2_i {m : ℕ} {T S₁ S₂ : CliffordDist m} (h₁ : vecMulD S₁ = -eulerD T)
    (h₂ : vecMulD S₂ = eulerD S₁) (c₂ : ComplexClifford m) (c₁ : Fin m → ComplexClifford m) : S₂ +
    rmulD c₂ (deltaD m) - ∑ j, rmulD (c₁ j) (coordDerivD j (deltaD m)) ∈ radialSecondD T :=
  mem_radialSecondD h₁ h₂ c₂ c₁

/-- **[Bra25, Proposition 2 (ii), p. 8]**: for `xS₁ = −ET`, `xS₃ = S₁` and any constants,
`S₃ + (1/m)∑ⱼ ∂ⱼδ c₁ⱼ + δc₃ ∈ r⁻¹∂_rT`. -/
theorem proposition_2_ii {m : ℕ} {T S₁ S₃ : CliffordDist m} (h₁ : vecMulD S₁ = -eulerD T)
    (h₃ : vecMulD S₃ = S₁) (c₁ : Fin m → ComplexClifford m) (c₃ : ComplexClifford m) : S₃ +
    (1 / (m : ℂ)) • ∑ j, rmulD (c₁ j) (coordDerivD j (deltaD m)) + rmulD c₃ (deltaD m) ∈
    radialFirstOverRD T :=
  mem_radialFirstOverRD h₁ h₃ c₁ c₃

/-- **[Bra25, Proposition 2 (iii), p. 8]**: for `r²S₄ = Δ*T` and any constants,
`S₄ + δc₄ + ∑ⱼ ∂ⱼδ c₅ⱼ ∈ r⁻²Δ*T`. -/
theorem proposition_2_iii {m : ℕ} {T S₄ : CliffordDist m} (h₄ : normSqMulD S₄ = lapBeltramiD T)
    (c₄ : ComplexClifford m) (c₅ : Fin m → ComplexClifford m) : S₄ + rmulD c₄ (deltaD m) + ∑ j,
    rmulD (c₅ j) (coordDerivD j (deltaD m)) ∈ lapBeltramiOverR2D T :=
  mem_lapBeltramiOverR2D h₄ c₄ c₅

/-- **[Bra25, Remark 1, p. 9]**: representatives of `∂_r²T`, `r⁻¹∂_rT`, `r⁻²Δ*T` add up to `ΔT` up to the
kernel of `r²`: `r²(A + (m − 1)B + C) = r²ΔT`. -/
theorem remark_1 {m : ℕ} {T A B C : CliffordDist m} (hA : A ∈ radialSecondD T)
    (hB : B ∈ radialFirstOverRD T) (hC : C ∈ lapBeltramiOverR2D T) : normSqMulD
    (A + ((m : ℂ) - 1) • B + C) = normSqMulD (lapD T) :=
  normSqMulD_entanglement hA hB hC

/-! ### §4: signum-pairs and cross-pairs of operators (pp. 9–12) -/

/-- **[Bra25, §4]**: the signum-partner `P^∨ = ωP(−ω)` of an operator `P`,
`P^∨ˢU = (PˢU^∧)^∨`. -/
theorem section_4 {m : ℕ} (P : CliffordDist m →ₗ[ℂ] CliffordDist m) (S : CliffordSignum m) :
    signumPartner P S = vee (P (wedge S)) :=
  signumPartner_apply P S

/-- **[Bra25, Remark 2, p. 9]**: for a signum-pair `(P, P^∨)`, `P^∨ω = ωP`, i.e. `P = (−ω)P^∨ω`:
`P^∨T^∨ = (PT)^∨`. -/
theorem remark_2 {m : ℕ} (P : CliffordDist m →ₗ[ℂ] CliffordDist m) (T : CliffordDist m) :
    signumPartner P (vee T) = vee (P T) :=
  signumPartner_vee P T

/-- **[Bra25, Proposition 3, p. 11]**: `−r⁻¹∂_ωT + (m − 1)r⁻¹ωT ⊆ x⁻¹(Γ − (m − 1))T`, with `r⁻¹ω = −x⁻¹`.
-/
theorem proposition_3 {m : ℕ} {T A B : CliffordDist m} (hA : A ∈ angularDiracD T) (hB : B ∈ divX T)
    : -A - ((m : ℂ) - 1) • B ∈ angularDiracPartnerD T :=
  neg_add_mem_angularDiracPartnerD hA hB

/-- **[Bra25, Proposition 3, p. 11]**: `D = ∂ + x⁻¹(2Γ − (m − 1))`. -/
theorem proposition_3_eq {m : ℕ} (T : CliffordDist m) : signumDiracD T = (diracD T + ·) '' divX
    ((2 : ℂ) • gammaD T - ((m : ℂ) - 1) • T) :=
  signumDiracD_eq_diracD_add T

/-- **[Bra25, Proposition 3, p. 11]**: `D = −∂ + x⁻¹(−2E − (m − 1))`. -/
theorem proposition_3_eq_neg {m : ℕ} (T : CliffordDist m) : signumDiracD T = (-diracD T + ·) '' divX
    (-(2 : ℂ) • eulerD T - ((m : ℂ) - 1) • T) :=
  signumDiracD_eq_neg_diracD_add T

/-- **[Bra25, Proposition 3, p. 11]**: `DT = [x⁻¹(−E + Γ − (m − 1))T]`, the signum-partner of `∂`
on distributions. -/
theorem proposition_3_def {m : ℕ} (T : CliffordDist m) :
    signumDiracD T = divX (-eulerD T + gammaD T - ((m : ℂ) - 1) • T) :=
  rfl

/-! ### §5: spherical operators (pp. 12–15) -/

/-- **[Bra25, Definition 3, p. 12]**: `⟨ωT, ωφ⟩ = −⟨T, φ⟩`. -/
theorem definition_3 {m : ℕ} (T : CliffordDist m) (φ : 𝓓(euclideanOpens m, ℝ)) : omegaD T φ = -T
    φ :=
  omegaD_apply T φ

/-- **[Bra25, Definition 4, p. 12]**: `ωⱼT = xⱼ[r⁻¹T]`, the class `xⱼ(ˢU)` over `ˢU ∈ [r⁻¹T]`. -/
theorem definition_4 {m : ℕ} (j : Fin m) (T : CliffordDist m) :
    omegaCoordD j T = sCoordMul j '' radialDivD T :=
  rfl

/-- **[Bra25, Definition 5, p. 12]**: `⟨rT, ωφ⟩ = ⟨xT, φ⟩`. -/
theorem definition_5 {m : ℕ} (T : CliffordDist m) (φ : 𝓓(euclideanOpens m, ℝ)) : radialMulD T φ =
    vecMulD T φ :=
  radialMulD_apply T φ

/-- **[Bra25, Definition 6, p. 13]**: `[∂_rT] = [x⁻¹ET]^∨`. -/
theorem definition_6 {m : ℕ} (T : CliffordDist m) : radialDerivD T = vee '' divX (eulerD T) :=
  rfl

/-- **[Bra25, Definition 7, p. 13]**: `⟨ωφ, ∂_ωT⟩ = ⟨φ, −ΓT⟩`. -/
theorem definition_7 {m : ℕ} (T : CliffordDist m) (φ : 𝓓(euclideanOpens m, ℝ)) : angularDerivD T φ =
    -gammaD T φ :=
  angularDerivD_apply T φ

/-- **[Bra25, Definition 7, p. 13]**: `ω ∂_ωT = −ΓT`. -/
theorem definition_7_partner {m : ℕ} (T : CliffordDist m) : sOmega (angularDerivD T) = -gammaD T :=
  sOmega_angularDerivD T

/-- **[Bra25, Definition 8, p. 13]**: `∂_{ωⱼ}T = r∂ⱼT − ωⱼET`, the class over `ωⱼET`. -/
theorem definition_8 {m : ℕ} (j : Fin m) (T : CliffordDist m) :
    angularDerivCoordD j T =
      (fun S => radialMulD (coordDerivD j T) - S) '' omegaCoordD j (eulerD T) :=
  rfl

/-- **[Bra25, Remark 4 (i), p. 14]**: `∂_ωT = r∂T − ωET`, from `−ΓT = x∂T + ET`. -/
theorem remark_4_i {m : ℕ} (T : CliffordDist m) : angularDerivD T = radialMulD (diracD T) - omegaD
    (eulerD T) :=
  angularDerivD_eq T

/-- **[Bra25, Definition 9, p. 14]**: `[r⁻¹T] = [x⁻¹T]^∨`. -/
theorem definition_9 {m : ℕ} (T : CliffordDist m) : radialDivD T = vee '' divX T :=
  rfl

/-- **[Bra25, Example 1, p. 15]**: `∂_ωδ = 0`, and `r∂δ + mωδ = 0`. -/
theorem example_1 {m : ℕ} : angularDerivD (deltaD m) = 0 :=
  angularDerivD_deltaD

/-- **[Bra25, Example 1, p. 15], componentwise**: `0 ∈ ∂_{ωⱼ}δ`, the representative `x⁻¹δ ∋ ∂δ/m`. -/
theorem example_1_omega {m : ℕ} (j : Fin m) : (0 : CliffordSignum m) ∈ angularDerivCoordD j
    (deltaD m) :=
  zero_mem_angularDerivCoordD_deltaD j

/-! ### §6: action uniqueness of some operators (pp. 15–16) -/

/-- **[Bra25, Definition 10 (i), p. 15]**: **`T_λ` is radial** for every `λ ∈ ℂ`. -/
theorem definition_10_distT {m : ℕ} (s : ℂ) : IsRadialD (distT m s) :=
  isRadialD_distT s

/-- **[Bra25, Definition 10 (ii), p. 15]**: **`ˢU_λ` is signum-radial** for every `λ ∈ ℂ`. -/
theorem definition_10_signumU {m : ℕ} (s : ℂ) : IsSignumRadial (signumU m s) :=
  isSignumRadial_signumU s

/-- **[Bra25, Definition 10 (i), p. 15]**: `T` is radial when every angular momentum
`L_{jk} = xⱼ∂ₖ − xₖ∂ⱼ` annihilates it (rotation invariance, infinitesimally). -/
theorem definition_10 {m : ℕ} (T : CliffordDist m) : IsRadialD T ↔ ∀ j k, angMomD j k T = 0 :=
  Iff.rfl

/-- **[Bra25, Definition 10 (ii), p. 15]**: a signumdistribution is signum-radial when its associated
distribution is radial. -/
theorem definition_10_signum {m : ℕ} (S : CliffordSignum m) :
    IsSignumRadial S ↔ IsRadialD (wedge S) :=
  Iff.rfl

/-- **[Bra25, Definition 10 (i)], p. 15** with the rotation group: a distribution is radial when it is
`SO(m)`-invariant, `T(Qx) = T(x)` for every `Q ∈ SO(m)`; a continuous one is so if and only if it
is radial in the infinitesimal reading of §6, `L_{jk}T = 0`. -/
theorem definition_10_group {m : ℕ} {T : CliffordDist m} (hc : IsContinuousD T) :
    IsRotationInvariantD T ↔ IsRadialD T :=
  isRotationInvariantD_iff_isRadialD hc

/-- **[Bra25, Definition 10 (ii)], p. 15** with the rotation group: a signumdistribution is
signum-radial when its associated distribution is rotation invariant; with that distribution
continuous, it is so if and only if it is signum-radial in the infinitesimal reading. -/
theorem definition_10_group_signum {m : ℕ} {S : CliffordSignum m}
    (hc : IsContinuousD (wedge S)) :
    IsRotationInvariantSignum S ↔ IsSignumRadial S :=
  isRotationInvariantSignum_iff_isSignumRadial hc

/-- **[Bra25, Definition 10 (i)], p. 15** with the rotation group: **`T_λ` is invariant under `SO(m)`**
for every `λ ∈ ℂ`. -/
theorem definition_10_distT_group {m : ℕ} (s : ℂ) : IsRotationInvariantD (distT m s) :=
  isRotationInvariantD_distT s

/-- **[Bra25, Definition 10 (ii)], p. 15** with the rotation group: **`ˢU_λ` is signum-radial under
`SO(m)`** for every `λ ∈ ℂ`. -/
theorem definition_10_signumU_group {m : ℕ} (s : ℂ) : IsRotationInvariantSignum (signumU m s) :=
  isRotationInvariantSignum_signumU s

/-- **[Bra25, §6]**: `T` is homogeneous of degree `k` when `ET = kT`. -/
theorem section_6_homogeneous {m : ℕ} (k : ℂ) (T : CliffordDist m) :
    IsHomogeneousD k T ↔ eulerD T = k • T :=
  Iff.rfl

/-- **[Bra25, Definition 10 (ii), p. 15]**: a distribution is signum-radial, `T = ωf(r)`, read through
the spherical Dirac operator: `ΓT = (m − 1)T`. -/
theorem definition_10_signum_radial {m : ℕ} (T : CliffordDist m) :
    IsSignumRadialD T ↔ gammaD T = ((m : ℂ) - 1) • T :=
  Iff.rfl

/-- **[Bra25, Definition 10 (i), p. 15]**: a signumdistribution is radial when its associated
distribution is signum-radial. -/
theorem definition_10_radial_signum {m : ℕ} (S : CliffordSignum m) :
    IsRadialSignum S ↔ IsSignumRadialD (wedge S) :=
  Iff.rfl

/-- **[Bra25, §6]**: uniqueness passes to the classes of the signum-partner operators,
`P^∨ˢU = [P ˢU^∧]^∨` being the image under `vee`. -/
theorem section_6_partner {m : ℕ} {A : Set (CliffordDist m)} (h : A.Subsingleton) :
    (vee '' A).Subsingleton :=
  subsingleton_image_vee h

/-- **[Bra25, §6 (i)]**, after [Bra18, Proposition 6]: for a radial `T` the source's class
`[x⁻¹T] = S + δc` has at most one signum-radial member (`m ≥ 2`), `δc` not being signum-radial; so
are `(ω∂_r)T = [−x⁻¹ET]`, `(−r⁻¹∂_ω + (m − 1)r⁻¹ω)T = [x⁻¹(Γ − (m − 1))T]`, `DT`, and, through
`vee`, `∂_rT`, `r⁻¹T`. -/
theorem section_6_i {m : ℕ} (hm : 2 ≤ m) (S : CliffordDist m) :
    {R ∈ deltaCoset S | IsSignumRadialD R}.Subsingleton :=
  subsingleton_deltaCoset_isSignumRadialD hm S

/-- **[Bra25, §6 (ii)]**, after [Bra18, Proposition 7]: for `k ≠ −m + 1` the source's class
`[x⁻¹T] = S + δc` has at most one member homogeneous of degree `k − 1`, `δ` being homogeneous of
degree `−m`. -/
theorem section_6_ii {m : ℕ} {k : ℂ} (hk : k ≠ -(m : ℂ) + 1) (S : CliffordDist m) :
    {R ∈ deltaCoset S | IsHomogeneousD (k - 1) R}.Subsingleton :=
  subsingleton_deltaCoset_isHomogeneousD hk S

/-- **[Bra25, §6 (ii)] in the full class, for members with a radial difference**: two solutions of
`xS = T`, homogeneous of degree `k − 1 ≠ −m` and differing by a radial distribution, coincide — the
argument of [Bra18, Proposition 7], valid without [Bra25, Lemma 1, p. 4]. -/
theorem section_6_ii_radial_difference {m : ℕ} {T S₁ S₂ : CliffordDist m} {k : ℂ}
    (hk : k ≠ -(m : ℂ) + 1) (h₁ : S₁ ∈ divX T) (h₂ : S₂ ∈ divX T) (hh₁ : IsHomogeneousD (k - 1) S₁)
    (hh₂ : IsHomogeneousD (k - 1) S₂) (hR : IsRadialD (S₁ - S₂)) : S₁ = S₂ :=
  eq_of_mem_divX_of_isHomogeneousD hk h₁ h₂ hh₁ hh₂ hR

/-- **[Bra25, §6]**: **a radial null-solution of `x` is homogeneous of degree `−m`**, as
`x∂D = −ED − ΓD = −ED` and `x∂D + ∂xD = −2ED − mD`. -/
theorem section_6_radial_null_solution {m : ℕ} {D : CliffordDist m} (hR : IsRadialD D)
    (hx : vecMulD D = 0) : eulerD D = -(m : ℂ) • D :=
  eulerD_eq_of_isRadialD_of_vecMulD_eq_zero hR hx

/-- **[Bra25, §6 (iii)]**, after [Bra18, Remark 3]: for `k ≠ −m + 1, −m + 2` the source's class
`[r⁻²T] = S + δc + Σⱼ∂ⱼδcⱼ` has at most one member homogeneous of degree `k − 2`, `δ` and `∂ⱼδ`
being homogeneous of degree `−m` and `−m − 1`. -/
theorem section_6_iii {m : ℕ} {k : ℂ} (hk₁ : k ≠ -(m : ℂ) + 1) (hk₂ : k ≠ -(m : ℂ) + 2)
    (S : CliffordDist m) : {R ∈ deltaCoset2 S | IsHomogeneousD (k - 2) R}.Subsingleton :=
  subsingleton_deltaCoset2_isHomogeneousD hk₁ hk₂ S

/-- **[Bra25, §6 (iv)]**: for `k ≠ −m + 2` the source's class `[r⁻²T] = S + δc + Σⱼ∂ⱼδcⱼ` has at
most one radial member homogeneous of degree `k − 2` (`m ≥ 2`), `Σⱼ∂ⱼδcⱼ` not being radial. -/
theorem section_6_iv {m : ℕ} (hm : 2 ≤ m) {k : ℂ} (hk : k ≠ -(m : ℂ) + 2) (S : CliffordDist m) :
    {R ∈ deltaCoset2 S | IsRadialD R ∧ IsHomogeneousD (k - 2) R}.Subsingleton :=
  subsingleton_deltaCoset2_isRadialD hm hk S

/-- **[Bra25, §6 (v)]**: for `k ≠ −m + 1` the source's class `[r⁻²T] = S + δc + Σⱼ∂ⱼδcⱼ` has at
most one signum-radial member homogeneous of degree `k − 2` (`m ≥ 2`), `δc` not being signum-radial.
-/
theorem section_6_v {m : ℕ} (hm : 2 ≤ m) {k : ℂ} (hk : k ≠ -(m : ℂ) + 1) (S : CliffordDist m) :
    {R ∈ deltaCoset2 S | IsSignumRadialD R ∧ IsHomogeneousD (k - 2) R}.Subsingleton :=
  subsingleton_deltaCoset2_isSignumRadialD hm hk S

/-- **[Bra25, §6 (i)] on the full class of all solutions**: for `m ≥ 2` the class
`[x⁻¹T] = {S : xS = T}` has at most one signum-radial member, the distributions continuous
(`IsContinuousD`): two differ by a null-solution `D` of `x`, supported at the origin, with
`ED = −D` (`ΓD = (m − 1)D` and `∂xD = −ED + ΓD − mD`), a degree no distribution supported at the
origin has. -/
theorem section_6_i_full {m : ℕ} (hm : 2 ≤ m) (T : CliffordDist m) :
    {S ∈ divX T | IsContinuousD S ∧ IsSignumRadialD S}.Subsingleton :=
  subsingleton_divX_isSignumRadialD hm T

/-- **[Bra25, §6 (iv)] on the full class of all solutions**: for `k ≠ −m + 2` and `m ≥ 2`,
`[r⁻²T] = {S : r²S = T}` has at most one continuous radial member homogeneous of degree
`k − 2`: the difference `D` of two has `(μ + 2)(μ + m)D = 0`, `μ = k − 2`, by `Δr² = r²Δ + 4E + 2m`
and `r²Δ = E(E − 1) + (m − 1)E + Δ*`, and `−2 ≠ −m` is not a degree at the origin. -/
theorem section_6_iv_full {m : ℕ} (hm : 2 ≤ m) {k : ℂ} (hk : k ≠ -(m : ℂ) + 2)
    (T : CliffordDist m) :
    {S ∈ divNormSq T | IsContinuousD S ∧ IsRadialD S ∧ IsHomogeneousD (k - 2) S}.Subsingleton :=
  subsingleton_divNormSq_isRadialD hm hk T

/-- **[Bra25, §6 (v)] on the full class of all solutions**: for `k ≠ −m + 1` and `m ≥ 2` the class
`[r⁻²T] = {S : r²S = T}` has at most one continuous signum-radial member homogeneous of degree
`k − 2`: now `(μ + 1)(μ + m + 1)D = 0`, and `−1` is not a degree at the origin. -/
theorem section_6_v_full {m : ℕ} (hm : 2 ≤ m) {k : ℂ} (hk : k ≠ -(m : ℂ) + 1)
    (T : CliffordDist m) :
    {S ∈ divNormSq T | IsContinuousD S ∧ IsSignumRadialD S ∧
      IsHomogeneousD (k - 2) S}.Subsingleton :=
  subsingleton_divNormSq_isSignumRadialD hm hk T

/-! ### §7: cartesian derivatives of signumdistributions (pp. 16–17) -/

/-- **[Bra25, Remark 6, p. 17]**: `∂ = Σⱼeⱼdⱼ + (m − 1)(1/r²)x` on distributions: for every `B ∈ [r⁻²T]`
there are representatives `Rⱼ ∈ dⱼT` with `∂T = Σⱼ eⱼRⱼ + (m − 1)xB`. -/
theorem remark_6 {m : ℕ} {T B : CliffordDist m} (hB : B ∈ divNormSq T) : ∃ R : Fin m → CliffordDist
    m, (∀ j, R j ∈ dCoordD j T) ∧ diracD T = ∑ j, lmulD (cliffordE j) (R j) + ((m : ℂ) - 1) •
    vecMulD B :=
  diracD_eq_sum_dCoordD hB

/-- **[Bra25, Remark 6, p. 17]**: `∂ = Σⱼeⱼdⱼ − (m − 1)x⁻¹` on distributions: with `−xB ∈ [x⁻¹T]`. -/
theorem remark_6_divX {m : ℕ} {T B : CliffordDist m} (hB : B ∈ divNormSq T) : ∃ R : Fin m →
    CliffordDist m, (∀ j, R j ∈ dCoordD j T) ∧ ∃ C ∈ divX T, diracD T = ∑ j, lmulD (cliffordE j)
    (R j) - ((m : ℂ) - 1) • C :=
  diracD_eq_sum_dCoordD_sub_divX hB

/-- **[Bra25, Remark 6, p. 17]**: `D = −Σⱼeⱼdⱼ − 2x⁻¹E` on distributions: for `B ∈ [r⁻²T]` and every
`C ∈ [x⁻¹ET]`, `−Σⱼ eⱼRⱼ − 2C ∈ DT` with representatives `Rⱼ ∈ dⱼT`. -/
theorem remark_6_D {m : ℕ} {T B C : CliffordDist m} (hB : B ∈ divNormSq T)
    (hC : C ∈ divX (eulerD T)) : ∃ R : Fin m → CliffordDist m, (∀ j, R j ∈ dCoordD j T) ∧ -∑ j,
    lmulD (cliffordE j) (R j) - (2 : ℂ) • C ∈ signumDiracD T :=
  neg_sum_dCoordD_sub_mem_signumDiracD hB hC

/-- **[Bra25, Remark 6, p. 17]**: `D = −Σⱼeⱼdⱼ + 2(1/r²)xE` on distributions: for `B ∈ [r⁻²T]` and every
`B' ∈ [r⁻²ET]`, `−Σⱼ eⱼRⱼ + 2xB' ∈ DT` with representatives `Rⱼ ∈ dⱼT`. -/
theorem remark_6_D_normSq {m : ℕ} {T B B' : CliffordDist m} (hB : B ∈ divNormSq T)
    (hB' : B' ∈ divNormSq (eulerD T)) : ∃ R : Fin m → CliffordDist m, (∀ j, R j ∈ dCoordD j T) ∧ -∑
    j, lmulD (cliffordE j) (R j) + (2 : ℂ) • vecMulD B' ∈ signumDiracD T :=
  neg_sum_dCoordD_add_mem_signumDiracD hB hB'

/-- **[Bra25, Remark 6, p. 17] for the partners `[D, ∂]`, `[dⱼ, ∂ⱼ]`**:
`D ˢU = Σⱼ eⱼ∂ⱼˢU + (m − 1)(x/r²)ˢU`: for every `B ∈ [r⁻²ˢU]` there are `Rⱼ ∈ [∂ⱼˢU]` with
`DˢU = Σⱼ eⱼRⱼ + (m − 1)xB`. -/
theorem remark_6_partner {m : ℕ} {S B : CliffordSignum m} (hB : B ∈ sDivNormSq S) : ∃ R : Fin m →
    CliffordSignum m, (∀ j, R j ∈ sCoordDerivClass j S) ∧ sDirac S = ∑ j, sLmul (cliffordE j) (R j)
    + ((m : ℂ) - 1) • sVecMul B :=
  sDirac_eq_sum_sCoordDerivClass hB

/-- **[Bra25, Remark 6, p. 17] for the partners `[D, ∂]`, `[dⱼ, ∂ⱼ]`**: `∂ˢU = −Σⱼ eⱼ∂ⱼˢU − 2x⁻¹EˢU`: for
`B ∈ [r⁻²ˢU]` and every `C ∈ [x⁻¹EˢU]` there are `Rⱼ ∈ [∂ⱼˢU]` with `−Σⱼ eⱼRⱼ − 2C ∈ [∂ˢU]`. -/
theorem remark_6_partner_D {m : ℕ} {S B C : CliffordSignum m} (hB : B ∈ sDivNormSq S)
    (hC : C ∈ sDivX (sEuler S)) : ∃ R : Fin m → CliffordSignum m, (∀ j, R j ∈ sCoordDerivClass j S)
    ∧ -∑ j, sLmul (cliffordE j) (R j) - (2 : ℂ) • C ∈ sDiracClass S :=
  neg_sum_sCoordDerivClass_sub_mem_sDiracClass hB hC

/-- **[Bra25, Definition 11, p. 16]**: `dⱼ = ∂ⱼ + (1/x)eⱼ − xⱼ/r²` on distributions, the class of
`A − xⱼB + ∂ⱼT` over `xA = eⱼT`, `r²B = T`. -/
theorem definition_11 {m : ℕ} (j : Fin m) (T : CliffordDist m) :
    dCoordD j T = {R | ∃ A ∈ divX (lmulD (cliffordE j) T), ∃ B ∈ divNormSq T,
      R = A - coordMulD j B + coordDerivD j T} :=
  rfl

/-- **[Bra25, Definition 11, p. 16]**: on signumdistributions `dⱼ` is the signum-partner of `∂ⱼ`. -/
theorem definition_11_signum {m : ℕ} (j : Fin m) : sCoordDeriv j = signumPartner (coordDerivD j) :=
  rfl

/-- **[Bra25, Definition 11, p. 16]**: `∂ⱼ` on signumdistributions, the class-valued partner of `dⱼ`. -/
theorem definition_11_class {m : ℕ} (j : Fin m) (S : CliffordSignum m) :
    sCoordDerivClass j S = signumPartnerSet (dCoordD j) S :=
  rfl

/-! ### §8: actions on `T_λ` and `U_λ` (pp. 17–18) -/

/-- **[Bra25, §8, p. 17; Appendix B]**: the singular points `λ = −m − 2ℓ − 1` of `T_λ` are
removable, `⟨T_λ, φ⟩ → ⟨T_{−m−2ℓ−1}, φ⟩`, since `Σ⁰[φ]` has vanishing odd derivatives at `0`. -/
theorem section_8_p19 {m : ℕ} {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hcs : HasCompactSupport φ) (l : ℕ) : ContinuousAt (fun s => radialFamilyT m s φ)
    (-(m : ℂ) - 2 * l - 1) :=
  continuousAt_radialFamilyT_removable hφ hcs l

/-- **[Bra25, §8, p. 17]**: "remarkably, this limit is precisely `a_m⟨Fp r₊^{−2ℓ−2}, Σ⁰[φ]⟩`", the
monomial pseudofunction. -/
theorem section_8_p19_radialFamilyT_removable_eq {m : ℕ} {φ : EuclideanPoint m → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) (l : ℕ) : radialFamilyT m
    (-(m : ℂ) - 2 * l - 1) φ = pseudofunction (2 * l + 2) (sphereIntegralRadial m φ) :=
  radialFamilyT_removable_eq hφ hcs l

/-- **[Bra25, §8, p. 17; Appendix B]**: the singular points `λ = −m − 2ℓ` of `U_λ` are removable,
`⟨U_λ, φ⟩ⱼ → ⟨U_{−m−2ℓ}, φ⟩ⱼ`, since `Σ¹[φ]` has vanishing even derivatives at `0`. -/
theorem section_8_p20_continuousAt_radialFamilyU_removable {m : ℕ} {φ : EuclideanPoint m → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) (j : Fin m) (l : ℕ) : ContinuousAt
    (fun s => radialFamilyU m j s φ) (-(m : ℂ) - 2 * l) :=
  continuousAt_radialFamilyU_removable hφ hcs j l

/-- **[Bra25, §8, p. 18]**: the limit at `λ = −m − 2ℓ` is `a_m⟨Fp r₊^{−2ℓ−1}, Σ¹[φ]⟩`, the monomial
pseudofunction. -/
theorem section_8_p20_radialFamilyU_removable_eq {m : ℕ} {φ : EuclideanPoint m → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) (j : Fin m) (l : ℕ) : radialFamilyU m j
    (-(m : ℂ) - 2 * l) φ = pseudofunction (2 * l + 1) (sphereIntegralRadialCoord m j φ) :=
  radialFamilyU_removable_eq hφ hcs j l

/-- **[Bra25, §8, p. 17; Appendix B]**: **A removable singularity of `Fp x₊^μ`**: if `g⁽ⁿ⁾(0) = 0`,
`μ ↦ ⟨Fp x₊^μ, g⟩` is continuous at `μ = −n − 1`, the limit being its value there, the monomial
pseudofunction. -/
theorem section_8_p19_finitePartComplex_removable {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) {n : ℕ}
    (h0 : iteratedDeriv n g 0 = 0) : ContinuousAt (fun μ => finitePartComplex μ g) (-(n : ℂ) - 1) :=
  continuousAt_finitePartComplex_of_removable hg hc h0

/-! ### §8.1: the operators `x`, `r` and `r²` (pp. 18–19) -/

/-- **[Bra25, §8.1]**: `rT_λ = ˢT_{λ+1}`. -/
theorem section_8_1 {m : ℕ} (s : ℂ) : radialMulD (distT m s) = signumT m (s + 1) :=
  radialMulD_distT s

/-- **[Bra25, §8.1]**: `r ˢU_λ = U_{λ+1}`. -/
theorem section_8_1_sRadialMul_signumU {m : ℕ} (s : ℂ) : sRadialMul (signumU m s) = distU m
    (s + 1) :=
  sRadialMul_signumU s

/-- **[Bra25, §8.1]**: `x ˢU_λ = −ˢT_{λ+1}`. -/
theorem section_8_1_sVecMul_signumU {m : ℕ} (s : ℂ) : sVecMul (signumU m s) = -signumT m (s + 1) :=
  sVecMul_signumU s

/-- **[Bra25, §8.1]**: `r ˢT_λ = T_{λ+1}`. -/
theorem section_8_1_sRadialMul_signumT {m : ℕ} (s : ℂ) : sRadialMul (signumT m s) = distT m
    (s + 1) :=
  sRadialMul_signumT s

/-- **[Bra25, §8.1]**: `rU_λ = ˢU_{λ+1}`. -/
theorem section_8_1_radialMulD_distU {m : ℕ} (s : ℂ) : radialMulD (distU m s) = signumU m (s + 1) :=
  radialMulD_distU s

/-- **[Bra25, §8.1]**: `x ˢT_λ = ˢU_{λ+1}`. -/
theorem section_8_1_sVecMul_signumT {m : ℕ} (s : ℂ) : sVecMul (signumT m s) = signumU m (s + 1) :=
  sVecMul_signumT s

/-- **[Bra25, §8.1]**: `r²ˢT_λ = ˢT_{λ+2}`, `r²ˢU_λ = ˢU_{λ+2}`. -/
theorem section_8_1_sNormSqMul_signumT_signumU {m : ℕ} (s : ℂ) : sNormSqMul (signumT m s) = signumT
    m (s + 2) ∧ sNormSqMul (signumU m s) = signumU m (s + 2) :=
  sNormSqMul_signumT_signumU s

/-- **[Bra25, §8.1]**: `r^{2l}ˢT_λ = ˢT_{λ+2l}`, `r^{2l}ˢU_λ = ˢU_{λ+2l}`. -/
theorem section_8_1_sNormSqMul_iterate {m : ℕ} (l : ℕ) (s : ℂ) : sNormSqMul^[l] (signumT m s) =
    signumT m (s + 2 * l) ∧ sNormSqMul^[l] (signumU m s) = signumU m (s + 2 * l) :=
  sNormSqMul_iterate l s

/-- **[Bra25, §8.1]**: `r^{2l+1}T_λ = ˢT_{λ+2l+1}`, `r^{2l+1}U_λ = ˢU_{λ+2l+1}`. -/
theorem section_8_1_radialMulD_normSqMulD_iterate {m : ℕ} (l : ℕ) (s : ℂ) : radialMulD
    (normSqMulD^[l] (distT m s)) = signumT m (s + 2 * l + 1) ∧ radialMulD
    (normSqMulD^[l] (distU m s)) = signumU m (s + 2 * l + 1) :=
  radialMulD_normSqMulD_iterate l s

/-- **[Bra25, (6), p. 18]**: `xT_λ = U_{λ+1}` for every `λ ∈ ℂ`. -/
theorem equation_6 {m : ℕ} (s : ℂ) : vecMulD (distT m s) = distU m (s + 1) :=
  vecMulD_distT s

/-- **[Bra25, (6), p. 18]**: `xU_λ = −T_{λ+1}` for every `λ ∈ ℂ`. -/
theorem equation_6_U {m : ℕ} (s : ℂ) : vecMulD (distU m s) = -distT m (s + 1) :=
  vecMulD_distU s

/-! ### §8.2: the operators `∂` and `Δ` (pp. 19–22) -/

/-- **[Bra25, §8.2]**: `C(m, l) = 2ˡ l! m(m + 2)⋯(m + 2l)`. -/
theorem section_8_2 {m : ℕ} (hm : 0 < m) (l : ℕ) : cmlCoeff m l = 2 ^ l * l.factorial * ∏ i ∈
    Finset.range (l + 1), ((m : ℝ) + 2 * i) :=
  cmlCoeff_eq_prod hm l

/-- **[Bra25, §8.2]**: `DˢU_λ = −λˢT_{λ−1}` for `λ ∉ {−m, −m − 2, …}`. -/
theorem section_8_2_sDirac_signumU {m : ℕ} {s : ℂ} (hs : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l) : sDirac
    (signumU m s) = -s • signumT m (s - 1) :=
  sDirac_signumU hs

/-- **[Bra25, §8.2]**: `DˢT_λ = (λ + m − 1)ˢU_{λ−1}` for `λ ∉ {−m + 1, −m − 1, …}`. -/
theorem section_8_2_sDirac_signumT {m : ℕ} {s : ℂ} (hs : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l + 1) : sDirac
    (signumT m s) = (s + m - 1) • signumU m (s - 1) :=
  sDirac_signumT hs

/-- **[Bra25, §8.2]**: `DˢU_{−m−2l} = (m + 2l)ˢT_{−m−2l−1} + (−1)^{l+1}a_m/C(m, l) ω∂^{2l+1}δ`. -/
theorem section_8_2_sDirac_signumU_exceptional {m : ℕ} (hm : 0 < m) (l : ℕ) : sDirac
    (signumU m (-(m : ℂ) - 2 * l)) = ((m : ℂ) + 2 * l) • signumT m (-(m : ℂ) - 2 * l - 1) +
    (((-1) ^ (l + 1) * sphereArea m / cmlCoeff m l : ℝ) : ℂ) • omegaD
    (diracDeltaPow m (2 * l + 1)) :=
  sDirac_signumU_exceptional hm l

/-- **[Bra25, §8.2]**: `DˢT_{−m−2l−1} = −(2l + 2)ˢU_{−m−2l−2} + (−1)^{l+1} (m + 2l + 2)a_m/C(m, l +
1) ω∂^{2l+2}δ`, the source's `DˢT_{−m−2l+1}` at `l + 1`. -/
theorem section_8_2_sDirac_signumT_exceptional {m : ℕ} (hm : 0 < m) (l : ℕ) : sDirac
    (signumT m (-(m : ℂ) - 2 * l - 1)) = -(2 * (l : ℂ) + 2) • signumU m (-(m : ℂ) - 2 * l - 2) +
    (((-1) ^ (l + 1) * (m + 2 * l + 2) * sphereArea m / cmlCoeff m (l + 1) : ℝ) : ℂ) • omegaD
    (diracDeltaPow m (2 * l + 2)) :=
  sDirac_signumT_exceptional hm l

/-- **[Bra25, §8.2]**: `DˢT_{−m+1} = a_mωδ`. -/
theorem section_8_2_sDirac_signumT_one_sub {m : ℕ} : sDirac (signumT m (1 - m)) =
    ((sphereArea m : ℝ) : ℂ) • omegaD (deltaD m) :=
  sDirac_signumT_one_sub

/-- **[Bra25, (7), p. 19]**: **`∂ⱼT_λ = λU_{λ−1,j}`** for `λ ∈ ℂ ∖ {−m, −m − 2, …}`:
`−⟨T_λ, ∂ⱼφ⟩ = λ⟨U_{λ−1}, φ⟩ⱼ`. -/
theorem equation_7_coordinates {m : ℕ} {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hcs : HasCompactSupport φ) (j : Fin m) {s : ℂ} (hs : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l) :
    -radialFamilyT m s (coordDeriv j φ) = s * radialFamilyU m j (s - 1) φ :=
  neg_radialFamilyT_coordDeriv hφ hcs j hs

/-- **[Bra25, (7), p. 19]**: `∂T_λ = λU_{λ−1}` for `λ ∉ {−m, −m − 2, …}`. -/
theorem equation_7 {m : ℕ} {s : ℂ} (hs : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l) : diracD (distT m s) = s •
    distU m (s - 1) :=
  diracD_distT hs

/-- **[Bra25, (8), p. 19]**: **The scalar part of `∂U_λ = −(λ + m − 1)T_{λ−1}`** for
`λ ∈ ℂ ∖ {−m + 1, −m − 1, …}`: `∑ⱼ ⟨U_λ, ∂ⱼφ⟩ⱼ = −(λ + m − 1)⟨T_{λ−1}, φ⟩`. -/
theorem equation_8_coordinates {m : ℕ} {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hcs : HasCompactSupport φ) {s : ℂ} (hs : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l + 1) : ∑ j,
    radialFamilyU m j s (coordDeriv j φ) = -((s + m - 1) * radialFamilyT m (s - 1) φ) :=
  sum_radialFamilyU_coordDeriv hφ hcs hs

/-- **[Bra25, (8), p. 19]**: `∂U_λ = −(λ + m − 1)T_{λ−1}` for `λ ∉ {−m + 1, −m − 1, …}`. -/
theorem equation_8 {m : ℕ} {s : ℂ} (hs : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l + 1) : diracD (distU m s) =
    -(s + m - 1) • distT m (s - 1) :=
  diracD_distU hs

/-- **[Bra25, (9), p. 20], in coordinates**: `∂ⱼT_{−m−2l} = −(m + 2l)U_{−m−2l−1,j} + (−1)^{l+1} 2(l +
1)C̃(l + 1)⟨∂^{2l+1}δ, φ⟩ⱼ`, `⟨∂^{2l+1}δ, φ⟩ⱼ = −(−1)ˡ∂ⱼΔˡφ(0)`. -/
theorem equation_9_coordinates {m : ℕ} {φ : EuclideanPoint m → ℝ} (hm : 0 < m) (hφ : ContDiff ℝ ∞ φ)
    (hcs : HasCompactSupport φ) (j : Fin m) (l : ℕ) : -radialFamilyT m (-(m : ℂ) - 2 * l)
    (coordDeriv j φ) = -((m : ℂ) + 2 * l) * radialFamilyU m j (-(m : ℂ) - 2 * l - 1) φ +
    (((-1) ^ (l + 1) * (2 * ((l : ℝ) + 1)) * radialResidueCoeff m (l + 1) *
    (-(-1) ^ l * coordDeriv j (hessianTrace^[l] φ) 0) : ℝ) : ℂ) :=
  neg_radialFamilyT_coordDeriv_exceptional hm hφ hcs j l

/-- **[Bra25, (9), p. 20]**: `∂T_{−m−2l} = −(m + 2l)U_{−m−2l−1} + (−1)^{l+1} a_m/C(m, l) ∂^{2l+1}δ`. -/
theorem equation_9 {m : ℕ} (hm : 0 < m) (l : ℕ) : diracD (distT m (-(m : ℂ) - 2 * l)) =
    -((m : ℂ) + 2 * l) • distU m (-(m : ℂ) - 2 * l - 1) +
    (((-1) ^ (l + 1) * sphereArea m / cmlCoeff m l : ℝ) : ℂ) • diracDeltaPow m (2 * l + 1) :=
  diracD_distT_exceptional hm l

/-- **[Bra25, (10), p. 20] for `l ≥ 1`, the scalar part, in coordinates**: `∑ⱼ ⟨U_{−m−2l−1}, ∂ⱼφ⟩ⱼ = (2l +
2)⟨T_{−m−2l−2}, φ⟩ − C̃(l + 1)Δ^{l+1}φ(0)`. -/
theorem equation_10_coordinates {m : ℕ} {φ : EuclideanPoint m → ℝ} (hm : 0 < m)
    (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) (l : ℕ) : ∑ j, radialFamilyU m j
    (-(m : ℂ) - 2 * l - 1) (coordDeriv j φ) = (2 * (l : ℂ) + 2) * radialFamilyT m
    (-(m : ℂ) - 2 * ((l + 1 : ℕ) : ℂ)) φ -
    ((radialResidueCoeff m (l + 1) * (hessianTrace^[l + 1] φ) 0 : ℝ) : ℂ) :=
  sum_radialFamilyU_coordDeriv_exceptional hm hφ hcs l

/-- **[Bra25, (10), p. 20] at `l + 1`**: `∂U_{−m−2l−1} = (2l + 2)T_{−m−2l−2} + (−1)ˡ (m + 2l + 2) a_m/C(m,
l + 1) ∂^{2l+2}δ`. -/
theorem equation_10 {m : ℕ} (hm : 0 < m) (l : ℕ) : diracD (distU m (-(m : ℂ) - 2 * l - 1)) =
    (2 * (l : ℂ) + 2) • distT m (-(m : ℂ) - 2 * l - 2) +
    (((-1) ^ l * (m + 2 * l + 2) * sphereArea m / cmlCoeff m (l + 1) : ℝ) : ℂ) • diracDeltaPow m
    (2 * l + 2) :=
  diracD_distU_exceptional hm l

/-- **[Bra25, (11), p. 20]**: `∂T_{−m} = −mU_{−m−1} − (1/m)a_m∂δ`, (9) at `ℓ = 0`. -/
theorem equation_11 {m : ℕ} (hm : 0 < m) : diracD (distT m (-(m : ℂ))) = -(m : ℂ) • distU m
    (-(m : ℂ) - 1) - ((1 / m * sphereArea m : ℝ) : ℂ) • diracDeltaPow m 1 :=
  diracD_distT_neg hm

/-- **[Bra25, (12), p. 20], in coordinates**: the scalar part of `∂U_{−m+1} = −a_mδ`,
`∑ⱼ ⟨U_{1−m}, ∂ⱼφ⟩ⱼ = −a_mφ(0)`. -/
theorem equation_12_coordinates {m : ℕ} {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hcs : HasCompactSupport φ) : ∑ j, radialFamilyU m j (1 - m) (coordDeriv j φ) =
    -(((sphereMeasure m).real univ * φ 0 : ℝ) : ℂ) :=
  sum_radialFamilyU_coordDeriv_one_sub hφ hcs

/-- **[Bra25, (12), p. 20]**: `∂U_{−m+1} = −a_mδ`. -/
theorem equation_12 {m : ℕ} : diracD (distU m (1 - m)) = -((sphereArea m : ℝ) : ℂ) • deltaD m :=
  diracD_distU_one_sub

/-- **[Bra25, (13), p. 21]**: `ΔT_λ = λ(λ + m − 2)T_{λ−2}` for `λ ∉ {−m + 2, −m, −m − 2, …}`. -/
theorem equation_13 {m : ℕ} {s : ℂ} (hs : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l + 2) : lapD (distT m s) =
    (s * (s + m - 2)) • distT m (s - 2) :=
  lapD_distT hs

/-- **[Bra25, (14), p. 21]**: `ΔU_λ = (λ − 1)(λ + m − 1)U_{λ−2}` for `λ ∉ {−m + 1, −m − 1, …}`. -/
theorem equation_14 {m : ℕ} {s : ℂ} (hs : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l + 1) : lapD (distU m s) =
    ((s - 1) * (s + m - 1)) • distU m (s - 2) :=
  lapD_distU hs

/-- **[Bra25, (15), p. 21]**: `ΔT_{−m−2l} = (m + 2l)(2l + 2)T_{−m−2l−2} + (−1)ˡ a_m (m + 4l + 2)(m + 2l +
2)/C(m, l + 1) ∂^{2l+2}δ`. -/
theorem equation_15 {m : ℕ} (hm : 0 < m) (l : ℕ) : lapD (distT m (-(m : ℂ) - 2 * l)) =
    (((m : ℂ) + 2 * l) * (2 * l + 2)) • distT m (-(m : ℂ) - 2 * l - 2) +
    (((-1) ^ l * sphereArea m * ((m + 4 * l + 2) * (m + 2 * l + 2)) / cmlCoeff m (l + 1) : ℝ) : ℂ) •
    diracDeltaPow m (2 * l + 2) :=
  lapD_distT_exceptional hm l

/-- **[Bra25, (16), p. 21] at `l + 1`**: `ΔU_{−m−2l−1} = (m + 2l + 2)(2l + 2)U_{−m−2l−3} + (−1)^{l+1} a_m
(m + 4l + 4)/C(m, l + 1) ∂^{2l+3}δ`. -/
theorem equation_16 {m : ℕ} (hm : 0 < m) (l : ℕ) : lapD (distU m (-(m : ℂ) - 2 * l - 1)) =
    (((m : ℂ) + 2 * l + 2) * (2 * l + 2)) • distU m (-(m : ℂ) - 2 * l - 3) +
    (((-1) ^ (l + 1) * sphereArea m * (m + 4 * l + 4) / cmlCoeff m (l + 1) : ℝ) : ℂ) • diracDeltaPow
    m (2 * l + 3) :=
  lapD_distU_exceptional hm l

/-- **[Bra25, (17), p. 21]**: `ΔT_{−m} = 2mT_{−m−2} + (m + 2)/(2m) a_m∂²δ`, (15) at `ℓ = 0`. -/
theorem equation_17 {m : ℕ} (hm : 0 < m) : lapD (distT m (-(m : ℂ))) = (2 * (m : ℂ)) • distT m
    (-(m : ℂ) - 2) + (((m + 2) / (2 * m) * sphereArea m : ℝ) : ℂ) • diracDeltaPow m 2 :=
  lapD_distT_neg hm

/-- **[Bra25, (18), p. 21]**: `ΔU_{−m+1} = a_m∂δ`. -/
theorem equation_18 {m : ℕ} : lapD (distU m (1 - m)) = ((sphereArea m : ℝ) : ℂ) • diracDeltaPow m
    1 :=
  lapD_distU_one_sub

/-- **[Bra25, (19), p. 21]**: `ΔT_{−m+2} = −(m − 2)a_mδ`. -/
theorem equation_19 {m : ℕ} : lapD (distT m (2 - m)) = (-((m : ℂ) - 2) * ((sphereArea m : ℝ) : ℂ)) •
    deltaD m :=
  lapD_distT_two_sub

/-- **[Bra25, (20), p. 22]**: `ZˢU_λ = λ(λ + m − 2)ˢU_{λ−2}` for `λ ∉ {−m + 2, −m, …}`. -/
theorem equation_20 {m : ℕ} {s : ℂ} (hs : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l + 2) : sLap (signumU m s) =
    (s * (s + m - 2)) • signumU m (s - 2) :=
  sLap_signumU hs

/-- **[Bra25, (21), p. 22]**: `ZˢT_λ = (λ − 1)(λ + m − 1)ˢT_{λ−2}` for `λ ∉ {−m + 1, −m − 1, …}`. -/
theorem equation_21 {m : ℕ} {s : ℂ} (hs : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l + 1) : sLap (signumT m s) =
    ((s - 1) * (s + m - 1)) • signumT m (s - 2) :=
  sLap_signumT hs

/-- **[Bra25, (22), p. 22]**: `ZˢU_{−m−2l} = (m + 2l)(2l + 2)ˢU_{−m−2l−2} + (−1)ˡ a_m (m + 4l + 2)(m + 2l
+ 2)/C(m, l + 1) ω∂^{2l+2}δ`. -/
theorem equation_22 {m : ℕ} (hm : 0 < m) (l : ℕ) : sLap (signumU m (-(m : ℂ) - 2 * l)) =
    (((m : ℂ) + 2 * l) * (2 * l + 2)) • signumU m (-(m : ℂ) - 2 * l - 2) +
    (((-1) ^ l * sphereArea m * ((m + 4 * l + 2) * (m + 2 * l + 2)) / cmlCoeff m (l + 1) : ℝ) : ℂ) •
    omegaD (diracDeltaPow m (2 * l + 2)) :=
  sLap_signumU_exceptional hm l

/-- **[Bra25, (23), p. 22] at `l + 1`**: `ZˢT_{−m−2l−1} = (m + 2l + 2)(2l + 2)ˢT_{−m−2l−3} + (−1)^{l+2}
a_m (m + 4l + 4)/C(m, l + 1) ω∂^{2l+3}δ`. -/
theorem equation_24 {m : ℕ} (hm : 0 < m) (l : ℕ) : sLap (signumT m (-(m : ℂ) - 2 * l - 1)) =
    (((m : ℂ) + 2 * l + 2) * (2 * l + 2)) • signumT m (-(m : ℂ) - 2 * l - 3) +
    (((-1) ^ (l + 2) * sphereArea m * (m + 4 * l + 4) / cmlCoeff m (l + 1) : ℝ) : ℂ) • omegaD
    (diracDeltaPow m (2 * l + 3)) :=
  sLap_signumT_exceptional hm l

/-- **[Bra25, (24), p. 22]**: `ZˢU_{−m} = 2mˢU_{−m−2} + (m + 2)/(2m) a_mω∂²δ`, (22) at `ℓ = 0`. -/
theorem equation_25 {m : ℕ} (hm : 0 < m) : sLap (signumU m (-(m : ℂ))) = (2 * (m : ℂ)) • signumU m
    (-(m : ℂ) - 2) + (((m + 2) / (2 * m) * sphereArea m : ℝ) : ℂ) • omegaD (diracDeltaPow m 2) :=
  sLap_signumU_neg hm

/-- **[Bra25, (25), p. 22]**: `ZˢT_{−m+1} = a_m∂_rδ`, `∂_rδ = −ω∂δ`. -/
theorem equation_26 {m : ℕ} : sLap (signumT m (1 - m)) = -((sphereArea m : ℝ) : ℂ) • omegaD
    (diracDeltaPow m 1) :=
  sLap_signumT_one_sub

/-- **[Bra25, (26), p. 22]**: `ZˢU_{−m+2} = −(m − 2)a_mωδ`. -/
theorem equation_27 {m : ℕ} : sLap (signumU m (2 - m)) = (-((m : ℂ) - 2) * ((sphereArea m : ℝ) : ℂ))
    • omegaD (deltaD m) :=
  sLap_signumU_two_sub

/-- **[Bra25, §8.2, p. 20]**: **`∂T₀ = 0`**: `T₀ = 1`. -/
theorem section_8_2_p23_T_zero {m : ℕ} (hm : 0 < m) : diracD (distT m 0) = 0 :=
  diracD_distT_zero hm

/-- **[Bra25, §8.2, p. 20]**: **`∂ ln r = U_{−1}`**. -/
theorem section_8_2_p23_log {m : ℕ} (hm : 0 < m) : diracD (logD m hm) = distU m (-1) :=
  diracD_logD hm

/-! ### §8.3: the operators `E`, `Γ` and `∂_ω` (pp. 22–24) -/

/-- **[Bra25, §8.3]**: `EˢU_λ = λˢU_λ` for `λ ∉ {−m, −m − 2, …}`. -/
theorem section_8_3 {m : ℕ} {s : ℂ} (hs : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l) : sEuler (signumU m s) = s
    • signumU m s :=
  sEuler_signumU hs

/-- **[Bra25, §8.3]**: `EˢT_λ = λˢT_λ` for `λ ∉ {−m + 1, −m − 1, …}`. -/
theorem section_8_3_sEuler_signumT {m : ℕ} {s : ℂ} (hs : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l + 1) : sEuler
    (signumT m s) = s • signumT m s :=
  sEuler_signumT hs

/-- **[Bra25, §8.3]**: `EˢU_{−m−2l} = −(m + 2l)ˢU_{−m−2l} + (−1)ˡ (m + 2l)a_m/C(m, l) ω∂^{2l}δ`. -/
theorem section_8_3_sEuler_signumU_exceptional {m : ℕ} (hm : 0 < m) (l : ℕ) : sEuler
    (signumU m (-(m : ℂ) - 2 * l)) = -((m : ℂ) + 2 * l) • signumU m (-(m : ℂ) - 2 * l) +
    (((-1) ^ l * (m + 2 * l) * sphereArea m / cmlCoeff m l : ℝ) : ℂ) • omegaD
    (diracDeltaPow m (2 * l)) :=
  sEuler_signumU_exceptional hm l

/-- **[Bra25, §8.3]**: `EˢT_{−m−2l−1} = −(m + 2l + 1)ˢT_{−m−2l−1} + (−1)^{l+2} a_m/C(m, l)
ω∂^{2l+1}δ`, the source's `EˢT_{−m−2l+1}` at `l + 1`. -/
theorem section_8_3_sEuler_signumT_exceptional {m : ℕ} (hm : 0 < m) (l : ℕ) : sEuler
    (signumT m (-(m : ℂ) - 2 * l - 1)) = -((m : ℂ) + 2 * l + 1) • signumT m (-(m : ℂ) - 2 * l - 1) +
    (((-1) ^ (l + 2) * sphereArea m / cmlCoeff m l : ℝ) : ℂ) • omegaD
    (diracDeltaPow m (2 * l + 1)) :=
  sEuler_signumT_exceptional hm l

/-- **[Bra25, §8.3]**: `EˢT_{−m+1} = (−m + 1)ˢT_{−m+1}`. -/
theorem section_8_3_sEuler_signumT_one_sub {m : ℕ} (hm : 0 < m) : sEuler (signumT m (1 - m)) =
    (1 - (m : ℂ)) • signumT m (1 - m) :=
  sEuler_signumT_one_sub hm

/-- **[Bra25, §8.3]**: `∂_ωT_λ = 0` for every `λ ∈ ℂ`. -/
theorem section_8_3_angularDerivD_distT {m : ℕ} (s : ℂ) : angularDerivD (distT m s) = 0 :=
  angularDerivD_distT s

/-- **[Bra25, §8.3]**: `∂_ωU_λ = −(m − 1)ˢT_λ` for every `λ ∈ ℂ`. -/
theorem section_8_3_angularDerivD_distU {m : ℕ} (s : ℂ) : angularDerivD (distU m s) = -((m : ℂ) - 1)
    • signumT m s :=
  angularDerivD_distU s

/-- **[Bra25, §8.3]**: `∂_ωω ˢU_λ = 0`, `ω∂_ωω ˢU_λ = 0` (with `ωˢU_λ = −T_λ`). -/
theorem section_8_3_angularDerivD_sOmega_signumU {m : ℕ} (s : ℂ) : angularDerivD
    (sOmega (signumU m s)) = 0 ∧ sOmega (angularDerivD (sOmega (signumU m s))) = 0 :=
  angularDerivD_sOmega_signumU s

/-- **[Bra25, §8.3]**: `∂_ωω ˢT_λ = −(m − 1)ˢT_λ`, `ω∂_ωω ˢT_λ = −(m − 1)U_λ` (with `ωˢT_λ = U_λ`).
-/
theorem section_8_3_angularDerivD_sOmega_signumT {m : ℕ} (s : ℂ) : angularDerivD
    (sOmega (signumT m s)) = -((m : ℂ) - 1) • signumT m s ∧ sOmega
    (angularDerivD (sOmega (signumT m s))) = -((m : ℂ) - 1) • distU m s :=
  angularDerivD_sOmega_signumT s

/-- **[Bra25, (27), (29), pp. 22–23]**: **`ΓT_λ = 0`** for every `λ ∈ ℂ`. -/
theorem equation_28_30 {m : ℕ} (s : ℂ) : gammaD (distT m s) = 0 :=
  gammaD_distT s

/-- **[Bra25, (27), p. 22]**: `ET_λ = λT_λ` for `λ ∉ {−m, −m − 2, …}`. -/
theorem equation_28 {m : ℕ} {s : ℂ} (hs : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l) : eulerD (distT m s) = s •
    distT m s :=
  eulerD_distT hs

/-- **[Bra25, (28), p. 22]**: `EU_λ = λU_λ` for `λ ∉ {−m + 1, −m − 1, …}`. -/
theorem equation_29 {m : ℕ} {s : ℂ} (hs : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l + 1) : eulerD (distU m s) =
    s • distU m s :=
  eulerD_distU hs

/-- **[Bra25, (28), (31), (33), pp. 22–23]**: **`ΓU_λ = (m − 1)U_λ` for every `λ ∈ ℂ`**. -/
theorem equation_29_31_33 {m : ℕ} (s : ℂ) : gammaD (distU m s) = ((m : ℂ) - 1) • distU m s :=
  gammaD_distU s

/-- **[Bra25, (29), p. 23]**: `ET_{−m−2l} = −(m + 2l)T_{−m−2l} + (−1)ˡ (m + 2l)a_m/C(m, l) ∂^{2l}δ`. -/
theorem equation_30 {m : ℕ} (hm : 0 < m) (l : ℕ) : eulerD (distT m (-(m : ℂ) - 2 * l)) =
    -((m : ℂ) + 2 * l) • distT m (-(m : ℂ) - 2 * l) +
    (((-1) ^ l * (m + 2 * l) * sphereArea m / cmlCoeff m l : ℝ) : ℂ) • diracDeltaPow m (2 * l) :=
  eulerD_distT_exceptional hm l

/-- **[Bra25, (29), p. 23]**: `ET_{−m−2l−2}`, at `l + 1`. -/
theorem equation_30_succ {m : ℕ} (hm : 0 < m) (l : ℕ) : eulerD (distT m (-(m : ℂ) - 2 * l - 2)) =
    -((m : ℂ) + 2 * l + 2) • distT m (-(m : ℂ) - 2 * l - 2) +
    (((-1) ^ (l + 1) * (m + 2 * l + 2) * sphereArea m / cmlCoeff m (l + 1) : ℝ) : ℂ) • diracDeltaPow
    m (2 * l + 2) :=
  eulerD_distT_exceptional_succ hm l

/-- **[Bra25, (30), p. 23] at `l + 1`**: `EU_{−m−2l−1} = −(m + 2l + 1)U_{−m−2l−1} + (−1)^{l+1} a_m/C(m, l)
∂^{2l+1}δ`. -/
theorem equation_31 {m : ℕ} (hm : 0 < m) (l : ℕ) : eulerD (distU m (-(m : ℂ) - 2 * l - 1)) =
    -((m : ℂ) + 2 * l + 1) • distU m (-(m : ℂ) - 2 * l - 1) +
    (((-1) ^ (l + 1) * sphereArea m / cmlCoeff m l : ℝ) : ℂ) • diracDeltaPow m (2 * l + 1) :=
  eulerD_distU_exceptional hm l

/-- **[Bra25, (32), p. 23]**: `ET_{−m} = −mT_{−m} + a_mδ`. -/
theorem equation_32 {m : ℕ} (hm : 0 < m) : eulerD (distT m (-(m : ℂ))) = -(m : ℂ) • distT m
    (-(m : ℂ)) + ((sphereArea m : ℝ) : ℂ) • deltaD m :=
  eulerD_distT_neg hm

/-- **[Bra25, (33), p. 23]**: `EU_{−m+1} = (−m + 1)U_{−m+1}`. -/
theorem equation_33 {m : ℕ} (hm : 0 < m) : eulerD (distU m (1 - m)) = (1 - (m : ℂ)) • distU m
    (1 - m) :=
  eulerD_distU_one_sub hm

/-- **[Bra25, (34), p. 24]**: `ΓˢU_λ = (m − 1)ˢU_λ` for every `λ ∈ ℂ`. -/
theorem equation_34 {m : ℕ} (s : ℂ) : sGamma (signumU m s) = ((m : ℂ) - 1) • signumU m s :=
  sGamma_signumU s

/-- **[Bra25, (35), p. 24]**: `ΓˢT_λ = 0` for every `λ ∈ ℂ`. -/
theorem equation_35 {m : ℕ} (s : ℂ) : sGamma (signumT m s) = 0 :=
  sGamma_signumT s

/-! ### §8.4: the operators `∂_ωω`, `ω∂_ωω`, `Δ*` and `Z*` (pp. 24–25) -/

/-- **[Bra25, §8.4]**: `∂_ωω T_λ = −(m − 1)T_λ`, `∂_ωω U_λ = 0` for every `λ ∈ ℂ`. -/
theorem section_8_4 {m : ℕ} (s : ℂ) : angOmegaD (distT m s) = -((m : ℂ) - 1) • distT m s ∧ angOmegaD
    (distU m s) = 0 :=
  angOmegaD_distT_distU s

/-- **[Bra25, §8.4]**: `ω∂_ωω T_λ = −(m − 1)ˢU_λ`, `∂_ω ˢU_λ = −(m − 1)T_λ`, `ω∂_ωω U_λ = 0`,
`∂_ω ˢT_λ = 0`. -/
theorem section_8_4_omegaD_angOmegaD_sAngularDeriv {m : ℕ} (s : ℂ) : omegaD (angOmegaD (distT m s))
    = -((m : ℂ) - 1) • signumU m s ∧ sAngularDeriv (signumU m s) = -((m : ℂ) - 1) • distT m s ∧
    omegaD (angOmegaD (distU m s)) = 0 ∧ sAngularDeriv (signumT m s) = 0 :=
  omegaD_angOmegaD_sAngularDeriv s

/-- **[Bra25, (36), p. 25]**: `Δ*T_λ = 0` and `Z*ˢU_λ = 0`. -/
theorem equation_36 {m : ℕ} (s : ℂ) : lapBeltramiD (distT m s) = 0 ∧ sZStar (signumU m s) = 0 :=
  lapBeltramiD_distT_sZStar s

/-- **[Bra25, (37), p. 25]**: `Δ*U_λ = −(m − 1)U_λ` and `Z*ˢT_λ = −(m − 1)ˢT_λ`. -/
theorem equation_37 {m : ℕ} (s : ℂ) : lapBeltramiD (distU m s) = -((m : ℂ) - 1) • distU m s ∧ sZStar
    (signumT m s) = -((m : ℂ) - 1) • signumT m s :=
  lapBeltramiD_distU_sZStar s

/-- **[Bra25, (38), p. 25]**: `Δ*ˢT_λ = 0` and `Z*U_λ = 0`. -/
theorem equation_38 {m : ℕ} (s : ℂ) : sLapBeltrami (signumT m s) = 0 ∧ zStarD (distU m s) = 0 :=
  sLapBeltrami_signumT_zStarD s

/-- **[Bra25, (39), p. 25]**: `Δ*ˢU_λ = −(m − 1)ˢU_λ` and `Z*T_λ = −(m − 1)T_λ`. -/
theorem equation_39 {m : ℕ} (s : ℂ) : sLapBeltrami (signumU m s) = -((m : ℂ) - 1) • signumU m s ∧
    zStarD (distT m s) = -((m : ℂ) - 1) • distT m s :=
  sLapBeltrami_signumU_zStarD s

/-! ### §8.5: the operators `x⁻¹`, `r⁻¹` and `r⁻²` (pp. 25–26) -/

/-- **[Bra25, §8.5]**: `x⁻¹T_λ ∋ −U_{λ−1}` for every `λ ∈ ℂ`. -/
theorem section_8_5 {m : ℕ} (s : ℂ) : -distU m (s - 1) ∈ divX (distT m s) :=
  neg_distU_mem_divX_distT s

/-- **[Bra25, §8.5]**: `x⁻¹U_λ ∋ T_{λ−1}` for every `λ ∈ ℂ`. -/
theorem section_8_5_distT_mem_divX_distU {m : ℕ} (s : ℂ) : distT m (s - 1) ∈ divX (distU m s) :=
  distT_mem_divX_distU s

/-- **[Bra25, §8.5]**: `r⁻¹T_λ ∋ ˢT_{λ−1}` for every `λ ∈ ℂ`. -/
theorem section_8_5_signumT_mem_radialDivD_distT {m : ℕ} (s : ℂ) : signumT m (s - 1) ∈ radialDivD
    (distT m s) :=
  signumT_mem_radialDivD_distT s

/-- **[Bra25, §8.5]**: `r⁻¹U_λ ∋ ˢU_{λ−1}` for every `λ ∈ ℂ`. -/
theorem section_8_5_signumU_mem_radialDivD_distU {m : ℕ} (s : ℂ) : signumU m (s - 1) ∈ radialDivD
    (distU m s) :=
  signumU_mem_radialDivD_distU s

/-- **[Bra25, §8.5]**: `r⁻¹ˢU_λ ∋ U_{λ−1}` for every `λ ∈ ℂ`. -/
theorem section_8_5_distU_mem_sRadialDiv_signumU {m : ℕ} (s : ℂ) : distU m (s - 1) ∈ sRadialDiv
    (signumU m s) :=
  distU_mem_sRadialDiv_signumU s

/-- **[Bra25, §8.5]**: `r⁻¹ˢT_λ ∋ T_{λ−1}` for every `λ ∈ ℂ`. -/
theorem section_8_5_distT_mem_sRadialDiv_signumT {m : ℕ} (s : ℂ) : distT m (s - 1) ∈ sRadialDiv
    (signumT m s) :=
  distT_mem_sRadialDiv_signumT s

/-- **[Bra25, §8.5]**: `x⁻¹ˢU_λ ∋ ˢT_{λ−1}` for every `λ ∈ ℂ`. -/
theorem section_8_5_signumT_mem_sDivX_signumU {m : ℕ} (s : ℂ) : signumT m (s - 1) ∈ sDivX
    (signumU m s) :=
  signumT_mem_sDivX_signumU s

/-- **[Bra25, §8.5]**: `x⁻¹ˢT_λ ∋ −ˢU_{λ−1}` for every `λ ∈ ℂ`. -/
theorem section_8_5_neg_signumU_mem_sDivX_signumT {m : ℕ} (s : ℂ) : -signumU m (s - 1) ∈ sDivX
    (signumT m s) :=
  neg_signumU_mem_sDivX_signumT s

/-- **[Bra25, §8.5]**, the exceptional `λ = −m + 1`: `x⁻¹U_{−m+1} ∋ T_{−m} + δc` and
`r⁻¹U_{−m+1} ∋ ˢU_{−m} + ωδc` for every constant `c`. -/
theorem section_8_5_mem_divX_radialDivD_distU_one_sub {m : ℕ} (c : ComplexClifford m) : distT m
    (-(m : ℂ)) + rmulD c (deltaD m) ∈ divX (distU m (1 - m)) ∧ signumU m (-(m : ℂ)) + omegaD
    (rmulD c (deltaD m)) ∈ radialDivD (distU m (1 - m)) :=
  mem_divX_radialDivD_distU_one_sub c

/-- **[Bra25, §8.5]**, the exceptional `λ = −m + 1`: `x⁻¹ˢT_{−m+1} ∋ −ˢU_{−m} − ωδc` and
`r⁻¹ˢT_{−m+1} ∋ T_{−m} + δc`. -/
theorem section_8_5_mem_sDivX_sRadialDiv_signumT_one_sub {m : ℕ} (c : ComplexClifford m) : -signumU
    m (-(m : ℂ)) - omegaD (rmulD c (deltaD m)) ∈ sDivX (signumT m (1 - m)) ∧ distT m (-(m : ℂ)) +
    rmulD c (deltaD m) ∈ sRadialDiv (signumT m (1 - m)) :=
  mem_sDivX_sRadialDiv_signumT_one_sub c

/-- **[Bra25, §8.5]**: `r⁻²T_λ ∋ T_{λ−2}`, `r⁻²U_λ ∋ U_{λ−2}` for every `λ ∈ ℂ`. -/
theorem section_8_5_mem_divNormSq_distT_distU {m : ℕ} (s : ℂ) : distT m (s - 2) ∈ divNormSq
    (distT m s) ∧ distU m (s - 2) ∈ divNormSq (distU m s) :=
  mem_divNormSq_distT_distU s

/-- **[Bra25, §8.5]**: `r⁻²ˢT_λ ∋ ˢT_{λ−2}`, `r⁻²ˢU_λ ∋ ˢU_{λ−2}` for every `λ ∈ ℂ`. -/
theorem section_8_5_mem_sDivNormSq_signumT_signumU {m : ℕ} (s : ℂ) : signumT m (s - 2) ∈ sDivNormSq
    (signumT m s) ∧ signumU m (s - 2) ∈ sDivNormSq (signumU m s) :=
  mem_sDivNormSq_signumT_signumU s

/-- **[Bra25, §8.5]**, the exceptional values: `r⁻²T_{−m+2} ∋ T_{−m} + δc`,
`r⁻²ˢU_{−m+2} ∋ ˢU_{−m} + ωδc`. -/
theorem section_8_5_mem_divNormSq_distT_two_sub {m : ℕ} (c : ComplexClifford m) : distT m (-(m : ℂ))
    + rmulD c (deltaD m) ∈ divNormSq (distT m (2 - m)) ∧ signumU m (-(m : ℂ)) + omegaD
    (rmulD c (deltaD m)) ∈ sDivNormSq (signumU m (2 - m)) :=
  mem_divNormSq_distT_two_sub c

/-! ### §8.6: the operators `ωⱼ` (pp. 26–27) -/

/-- **[Bra25, §8.6]**: `ωⱼT_λ ∋ xⱼˢT_{λ−1}` for every `λ ∈ ℂ`. -/
theorem section_8_6 {m : ℕ} (j : Fin m) (s : ℂ) : sCoordMul j (signumT m (s - 1)) ∈ omegaCoordD j
    (distT m s) :=
  sCoordMul_signumT_mem_omegaCoordD j s

/-- **[Bra25, §8.6]**: `ωⱼˢU_λ ∋ xⱼU_{λ−1}` for every `λ ∈ ℂ`. -/
theorem section_8_6_coordMulD_distU_mem_sOmegaCoord {m : ℕ} (j : Fin m) (s : ℂ) : coordMulD j
    (distU m (s - 1)) ∈ sOmegaCoord j (signumU m s) :=
  coordMulD_distU_mem_sOmegaCoord j s

/-- **[Bra25, §8.6]**: `ωⱼU_λ ∋ xⱼˢU_{λ−1}` for every `λ ∈ ℂ`. -/
theorem section_8_6_sCoordMul_signumU_mem_omegaCoordD {m : ℕ} (j : Fin m) (s : ℂ) : sCoordMul j
    (signumU m (s - 1)) ∈ omegaCoordD j (distU m s) :=
  sCoordMul_signumU_mem_omegaCoordD j s

/-- **[Bra25, §8.6]**: `ωⱼˢT_λ ∋ xⱼT_{λ−1}` for every `λ ∈ ℂ`. -/
theorem section_8_6_coordMulD_distT_mem_sOmegaCoord {m : ℕ} (j : Fin m) (s : ℂ) : coordMulD j
    (distT m (s - 1)) ∈ sOmegaCoord j (signumT m s) :=
  coordMulD_distT_mem_sOmegaCoord j s

/-- **[Bra25, §8.6]**: `ωˢT_λ = Σⱼ eⱼxⱼT_{λ−1} = xT_{λ−1} = U_λ`. -/
theorem section_8_6_sum_cliffordE_coordMulD_distT {m : ℕ} (s : ℂ) : ∑ j, lmulD (cliffordE j)
    (coordMulD j (distT m (s - 1))) = vecMulD (distT m (s - 1)) ∧ vecMulD (distT m (s - 1)) = distU
    m s ∧ sOmega (signumT m s) = distU m s :=
  sum_cliffordE_coordMulD_distT s

/-- **[Bra25, §8.6]**: `ωˢU_λ = Σⱼ eⱼxⱼU_{λ−1} = xU_{λ−1} = −T_λ`. -/
theorem section_8_6_sum_cliffordE_coordMulD_distU {m : ℕ} (s : ℂ) : ∑ j, lmulD (cliffordE j)
    (coordMulD j (distU m (s - 1))) = vecMulD (distU m (s - 1)) ∧ vecMulD (distU m (s - 1)) = -distT
    m s ∧ sOmega (signumU m s) = -distT m s :=
  sum_cliffordE_coordMulD_distU s

/-- **[Bra25, §8.6]**: the components, `ωⱼ(xₖT_{λ−1}) ∋ xₖxⱼˢT_{λ−2}`. -/
theorem section_8_6_sCoordMul_sCoordMul_signumT_mem_omegaCoordD {m : ℕ} (j k : Fin m) (s : ℂ) :
    sCoordMul k (sCoordMul j (signumT m (s - 2))) ∈ omegaCoordD j (coordMulD k (distT m (s - 1))) :=
  sCoordMul_sCoordMul_signumT_mem_omegaCoordD j k s

/-- **[Bra25, §8.6]**: `ωₖωⱼT_λ ∋ xₖxⱼT_{λ−2}`, through `ωⱼT_λ ∋ xⱼˢT_{λ−1}`. -/
theorem section_8_6_omegaCoord_omegaCoord_distT {m : ℕ} (j k : Fin m) (s : ℂ) : sCoordMul j
    (signumT m (s - 1)) ∈ omegaCoordD j (distT m s) ∧ coordMulD k (coordMulD j (distT m (s - 2))) ∈
    sOmegaCoord k (sCoordMul j (signumT m (s - 1))) :=
  omegaCoord_omegaCoord_distT j k s

/-- **[Bra25, §8.6]**: `ωₖωⱼU_λ ∋ xₖxⱼU_{λ−2}`, through `ωⱼU_λ ∋ xⱼˢU_{λ−1}`. -/
theorem section_8_6_omegaCoord_omegaCoord_distU {m : ℕ} (j k : Fin m) (s : ℂ) : sCoordMul j
    (signumU m (s - 1)) ∈ omegaCoordD j (distU m s) ∧ coordMulD k (coordMulD j (distU m (s - 2))) ∈
    sOmegaCoord k (sCoordMul j (signumU m (s - 1))) :=
  omegaCoord_omegaCoord_distU j k s

/-- **[Bra25, §8.6]**: `ωₖωⱼˢT_λ ∋ xₖxⱼˢT_{λ−2}`, through `ωⱼˢT_λ ∋ xⱼT_{λ−1}`. -/
theorem section_8_6_omegaCoord_omegaCoord_signumT {m : ℕ} (j k : Fin m) (s : ℂ) : coordMulD j
    (distT m (s - 1)) ∈ sOmegaCoord j (signumT m s) ∧ sCoordMul k (sCoordMul j (signumT m (s - 2)))
    ∈ omegaCoordD k (coordMulD j (distT m (s - 1))) :=
  omegaCoord_omegaCoord_signumT j k s

/-- **[Bra25, §8.6]**: `ωₖωⱼˢU_λ ∋ xₖxⱼˢU_{λ−2}`, through `ωⱼˢU_λ ∋ xⱼU_{λ−1}`. -/
theorem section_8_6_omegaCoord_omegaCoord_signumU {m : ℕ} (j k : Fin m) (s : ℂ) : coordMulD j
    (distU m (s - 1)) ∈ sOmegaCoord j (signumU m s) ∧ sCoordMul k (sCoordMul j (signumU m (s - 2)))
    ∈ omegaCoordD k (coordMulD j (distU m (s - 1))) :=
  omegaCoord_omegaCoord_signumU j k s

/-! ### §8.7: the operators `ω∂_r`, `r⁻¹∂_ω` and `∂_r` (pp. 27–32) -/

/-- **[Bra25, §8.7]**, for `λ ∉ {−m, −m − 2, …}`: `∂_rT_λ ∋ λˢT_{λ−1}`, `∂_rˢU_λ ∋ λU_{λ−1}`,
`(ω∂_r)ˢU_λ ∋ −λˢT_{λ−1}` [(47)]. -/
theorem section_8_7 {m : ℕ} {s : ℂ} (hs : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l) : s • signumT m (s - 1) ∈
    radialDerivD (distT m s) ∧ s • distU m (s - 1) ∈ sRadialDeriv (signumU m s) ∧ -s • signumT m
    (s - 1) ∈ signumPartnerSet radialDiracD (signumU m s) :=
  radialDeriv_distT_signumU hs

/-- **[Bra25, §8.7]**, `λ = −m − 2l`: `∂_rT_{−m−2l} ∋ −(m + 2l)ˢT_{−m−2l−1} + (−1)ˡ a_m/C(m, l)
ω∂^{2l+1}δ`, `∂_rˢU_{−m−2l} ∋ −(m + 2l)U_{−m−2l−1} + (−1)^{l+1} a_m/C(m, l) ∂^{2l+1}δ`,
`(ω∂_r)ˢU_{−m−2l} ∋ (m + 2l)ˢT_{−m−2l−1} + (−1)^{l+1} a_m/C(m, l) ω∂^{2l+1}δ` [(63)]. -/
theorem section_8_7_radialDeriv_distT_signumU_exceptional {m : ℕ} (hm : 0 < m) (l : ℕ) :
    -((m : ℂ) + 2 * l) • signumT m (-(m : ℂ) - 2 * l - 1) +
    (((-1) ^ l * sphereArea m / cmlCoeff m l : ℝ) : ℂ) • omegaD (diracDeltaPow m (2 * l + 1)) ∈
    radialDerivD (distT m (-(m : ℂ) - 2 * l)) ∧ -((m : ℂ) + 2 * l) • distU m (-(m : ℂ) - 2 * l - 1)
    + (((-1) ^ (l + 1) * sphereArea m / cmlCoeff m l : ℝ) : ℂ) • diracDeltaPow m (2 * l + 1) ∈
    sRadialDeriv (signumU m (-(m : ℂ) - 2 * l)) ∧ ((m : ℂ) + 2 * l) • signumT m
    (-(m : ℂ) - 2 * l - 1) + (((-1) ^ (l + 1) * sphereArea m / cmlCoeff m l : ℝ) : ℂ) • omegaD
    (diracDeltaPow m (2 * l + 1)) ∈ signumPartnerSet radialDiracD (signumU m (-(m : ℂ) - 2 * l)) :=
  radialDeriv_distT_signumU_exceptional hm l

/-- **[Bra25, §8.7]**, `λ = −m`: `∂_rT_{−m} ∋ −mˢT_{−m−1} − (1/m)a_m∂_rδ`,
`∂_rˢU_{−m} ∋ −mU_{−m−1} − (1/m)a_m∂δ`, `(ω∂_r)ˢU_{−m} ∋ mˢT_{−m−1} + (1/m)a_m∂_rδ` [(55)]. -/
theorem section_8_7_radialDeriv_distT_signumU_neg {m : ℕ} (hm : 0 < m) : -(m : ℂ) • signumT m
    (-(m : ℂ) - 1) - ((sphereArea m / m : ℝ) : ℂ) • radialDerivDelta m ∈ radialDerivD
    (distT m (-(m : ℂ))) ∧ -(m : ℂ) • distU m (-(m : ℂ) - 1) - ((sphereArea m / m : ℝ) : ℂ) •
    diracDeltaPow m 1 ∈ sRadialDeriv (signumU m (-(m : ℂ))) ∧ (m : ℂ) • signumT m (-(m : ℂ) - 1) +
    ((sphereArea m / m : ℝ) : ℂ) • radialDerivDelta m ∈ signumPartnerSet radialDiracD
    (signumU m (-(m : ℂ))) :=
  radialDeriv_distT_signumU_neg hm

/-- **[Bra25, §8.7]**, for every `λ ∈ ℂ`: `r⁻¹ΓT_λ ∋ 0`, `r⁻¹ΓˢU_λ ∋ (m − 1)U_{λ−1}`,
`(r⁻¹∂_ω)ˢU_λ ∋ −(m − 1)ˢT_{λ−1}` [(48), (56), (64)]. -/
theorem section_8_7_angular_distT_signumU {m : ℕ} (s : ℂ) : (0 : CliffordSignum m) ∈ radialDivD
    (gammaD (distT m s)) ∧ ((m : ℂ) - 1) • distU m (s - 1) ∈ sRadialDiv (sGamma (signumU m s)) ∧
    -((m : ℂ) - 1) • signumT m (s - 1) ∈ signumPartnerSet angularDiracPartnerD (signumU m s) :=
  angular_distT_signumU s

/-- **[Bra25, §8.7]**, `λ ∉ {−m + 2, −m, −m − 2, …}`:
`(ω∂_r)²T_λ = (ω∂_r)(λU_{λ−1}) ∋ −λ(λ − 1)T_{λ−2}`, `(r⁻¹∂_ω)(ω∂_r)T_λ ∋ −λ(m − 1)T_{λ−2}`, and with
`(r⁻¹∂_ω)T_λ ∋ 0` the sum confirms `ΔT_λ = λ(λ + m − 2)T_{λ−2}`. -/
theorem section_8_7_lapD_recovery_distT {m : ℕ} {s : ℂ} (hs : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l + 2) : s
    • distU m (s - 1) ∈ radialDiracD (distT m s) ∧ -(s * (s - 1)) • distT m (s - 2) ∈ radialDiracD
    (s • distU m (s - 1)) ∧ -(s * ((m : ℂ) - 1)) • distT m (s - 2) ∈ angularDiracD
    (s • distU m (s - 1)) ∧ lapD (distT m s) =
    -(-(s * (s - 1)) • distT m (s - 2) + -(s * ((m : ℂ) - 1)) • distT m (s - 2)) :=
  lapD_recovery_distT hs

/-- **[Bra25, §8.7]**, `λ = −m + 2`: `(ω∂_r)²T_{−m+2} = (ω∂_r)((−m + 2)U_{−m+1}) ∋ −(m − 2)((m −
1)T_{−m} − a_mδ)`, `(r⁻¹∂_ω)(ω∂_r)T_{−m+2} ∋ (m − 2)(m − 1)T_{−m}`, confirming
`ΔT_{−m+2} = −(m − 2)a_mδ`. -/
theorem section_8_7_lapD_recovery_distT_two_sub {m : ℕ} (hm : 0 < m) : (2 - (m : ℂ)) • distU m
    (1 - m) ∈ radialDiracD (distT m (2 - m)) ∧ -((m : ℂ) - 2) •
    (((m : ℂ) - 1) • distT m (-(m : ℂ)) - ((sphereArea m : ℝ) : ℂ) • deltaD m) ∈ radialDiracD
    ((2 - (m : ℂ)) • distU m (1 - m)) ∧ (((m : ℂ) - 2) * ((m : ℂ) - 1)) • distT m (-(m : ℂ)) ∈
    angularDiracD ((2 - (m : ℂ)) • distU m (1 - m)) ∧ lapD (distT m (2 - m)) =
    -(-((m : ℂ) - 2) • (((m : ℂ) - 1) • distT m (-(m : ℂ)) - ((sphereArea m : ℝ) : ℂ) • deltaD m) +
    (((m : ℂ) - 2) * ((m : ℂ) - 1)) • distT m (-(m : ℂ))) :=
  lapD_recovery_distT_two_sub hm

/-- **[Bra25, §8.7]**, `λ = −m − 2l`: `(ω∂_r)T_{−m−2l} ∋ −(m + 2l)U_{−m−2l−1} + (−1)^{l+1}(2l +
2)(m + 2l + 2)/C(m, l + 1) a_m∂^{2l+1}δ`, `(ω∂_r)²T_{−m−2l} ∋ −(m + 2l)(m + 2l + 1)T_{−m−2l−2} +
(−1)^{l+1}(m + 2l + 2)(2m + 4l + 1)/C(m, l + 1) a_m∂^{2l+2}δ`, `(r⁻¹∂_ω)(ω∂_r)T_{−m−2l} ∋ −(m +
2l)(1 − m)T_{−m−2l−2} + (−1)^{l+1}(m + 2l + 2)(1 − m)/C(m, l + 1) a_m∂^{2l+2}δ`, confirming [Bra25,
(15), p. 21]. -/
theorem section_8_7_lapD_recovery_distT_exceptional {m : ℕ} (hm : 0 < m) (l : ℕ) :
    (let A₀ : CliffordDist m := -((m : ℂ) + 2 * l) • distU m (-(m : ℂ) - 2 * l - 1) +
       (((-1) ^ (l + 1) * (2 * l + 2) * (m + 2 * l + 2) * sphereArea m / cmlCoeff m (l + 1) : ℝ) :
         ℂ) • diracDeltaPow m (2 * l + 1)
     let A : CliffordDist m :=
       -(((m : ℂ) + 2 * l) * ((m : ℂ) + 2 * l + 1)) • distT m (-(m : ℂ) - 2 * l - 2) +
         (((-1) ^ (l + 1) * (m + 2 * l + 2) * (2 * m + 4 * l + 1) * sphereArea m /
           cmlCoeff m (l + 1) : ℝ) : ℂ) • diracDeltaPow m (2 * l + 2)
     let B : CliffordDist m :=
       -(((m : ℂ) + 2 * l) * (1 - (m : ℂ))) • distT m (-(m : ℂ) - 2 * l - 2) +
         (((-1) ^ (l + 1) * (m + 2 * l + 2) * (1 - m) * sphereArea m / cmlCoeff m (l + 1) : ℝ) :
           ℂ) • diracDeltaPow m (2 * l + 2)
     A₀ ∈ radialDiracD (distT m (-(m : ℂ) - 2 * l)) ∧ A ∈ radialDiracD A₀ ∧
       B ∈ angularDiracD A₀ ∧ lapD (distT m (-(m : ℂ) - 2 * l)) = -(A + B)) :=
  lapD_recovery_distT_exceptional hm l

/-- **[Bra25, §8.7]**, `λ ∉ {−m + 1, −m − 1, …}`:
`(ω∂_r)²U_λ = (ω∂_r)(−λT_{λ−1}) ∋ −λ(λ − 1)U_{λ−2}`, `(r⁻¹∂_ω)(ω∂_r)U_λ ∋ 0`, `(ω∂_r)(r⁻¹∂_ω)U_λ =
(ω∂_r)(−(m − 1)T_{λ−1}) ∋ −(m − 1)(λ − 1)U_{λ−2}`, `(r⁻¹∂_ω)²U_λ ∋ 0`, confirming
`ΔU_λ = (λ − 1)(λ + m − 1)U_{λ−2}`. -/
theorem section_8_7_lapD_recovery_distU {m : ℕ} {s : ℂ} (hs : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l + 1) :
    -s • distT m (s - 1) ∈ radialDiracD (distU m s) ∧ -(s * (s - 1)) • distU m (s - 2) ∈
    radialDiracD (-s • distT m (s - 1)) ∧ (0 : CliffordDist m) ∈ angularDiracD
    (-s • distT m (s - 1)) ∧ -((m : ℂ) - 1) • distT m (s - 1) ∈ angularDiracD (distU m s) ∧
    -(((m : ℂ) - 1) * (s - 1)) • distU m (s - 2) ∈ radialDiracD (-((m : ℂ) - 1) • distT m (s - 1)) ∧
    (0 : CliffordDist m) ∈ angularDiracD (-((m : ℂ) - 1) • distT m (s - 1)) ∧ lapD (distU m s) =
    -(-(s * (s - 1)) • distU m (s - 2) + 0 + -(((m : ℂ) - 1) * (s - 1)) • distU m (s - 2) + 0) :=
  lapD_recovery_distU hs

/-- **[Bra25, §8.7]**, `λ = −m + 1`, with the constants of Definition 12: `(ω∂_r)²U_{−m+1} =
(ω∂_r)((m − 1)T_{−m} − a_mδ) ∋ −(m − 1)mU_{−m−1} − (2m − 1)/m a_m∂δ`, `(r⁻¹∂_ω)(ω∂_r)U_{−m+1} ∋ 0`,
`(ω∂_r)(r⁻¹∂_ω)U_{−m+1} = (ω∂_r)(−(m − 1)T_{−m}) ∋ (m − 1)mU_{−m−1} + (m − 1)/m a_m∂δ`,
`(r⁻¹∂_ω)²U_{−m+1} ∋ 0`, confirming `ΔU_{−m+1} = a_m∂δ`. -/
theorem section_8_7_lapD_recovery_distU_one_sub {m : ℕ} (hm : 0 < m) : ((m : ℂ) - 1) • distT m
    (-(m : ℂ)) - ((sphereArea m : ℝ) : ℂ) • deltaD m ∈ radialDiracD (distU m (1 - m)) ∧
    -(((m : ℂ) - 1) * m) • distU m (-(m : ℂ) - 1) - (((2 * m - 1) / m * sphereArea m : ℝ) : ℂ) •
    diracDeltaPow m 1 ∈ radialDiracD
    (((m : ℂ) - 1) • distT m (-(m : ℂ)) - ((sphereArea m : ℝ) : ℂ) • deltaD m) ∧
    (0 : CliffordDist m) ∈ angularDiracD
    (((m : ℂ) - 1) • distT m (-(m : ℂ)) - ((sphereArea m : ℝ) : ℂ) • deltaD m) ∧ -((m : ℂ) - 1) •
    distT m (-(m : ℂ)) ∈ angularDiracD (distU m (1 - m)) ∧ (((m : ℂ) - 1) * m) • distU m
    (-(m : ℂ) - 1) + ((((m : ℝ) - 1) / m * sphereArea m : ℝ) : ℂ) • diracDeltaPow m 1 ∈ radialDiracD
    (-((m : ℂ) - 1) • distT m (-(m : ℂ))) ∧ (0 : CliffordDist m) ∈ angularDiracD
    (-((m : ℂ) - 1) • distT m (-(m : ℂ))) ∧ lapD (distU m (1 - m)) =
    -(-(((m : ℂ) - 1) * m) • distU m (-(m : ℂ) - 1) - (((2 * m - 1) / m * sphereArea m : ℝ) : ℂ) •
    diracDeltaPow m 1 + 0 +
    ((((m : ℂ) - 1) * m) • distU m (-(m : ℂ) - 1) + ((((m : ℝ) - 1) / m * sphereArea m : ℝ) : ℂ) •
    diracDeltaPow m 1) + 0) :=
  lapD_recovery_distU_one_sub hm

/-- **[Bra25, §8.7]**, `λ = −m − 2ℓ + 1` at `ℓ = l + 1` (the source prints `U_{−m+1}` for
`U_{−m−2ℓ+1}` in the four lines): `(ω∂_r)²U_{−m−2l−1} ∋ −(m + 2l + 1)(m + 2l + 2)U_{−m−2l−3} + (−1)ˡ
(2m + 4l + 3)/C(m, l + 1) a_m∂^{2l+3}δ`, `(r⁻¹∂_ω)(ω∂_r)U_{−m−2l−1} ∋ 0`, `(ω∂_r)(r⁻¹∂_ω)U_{−m−2l−1}
∋ (m + 2l + 2)(m − 1)U_{−m−2l−3} + (−1)^{l+1} (m − 1)/C(m, l + 1) a_m∂^{2l+3}δ`,
`(r⁻¹∂_ω)²U_{−m−2l−1} ∋ 0`, confirming [Bra25, (16), p. 21]. -/
theorem section_8_7_lapD_recovery_distU_exceptional {m : ℕ} (hm : 0 < m) (l : ℕ) :
    (let A₀ : CliffordDist m := ((m : ℂ) + 2 * l + 1) • distT m (-(m : ℂ) - 2 * l - 2) +
       (((-1) ^ l * (m + 2 * l + 2) * sphereArea m / cmlCoeff m (l + 1) : ℝ) : ℂ) •
         diracDeltaPow m (2 * l + 2)
     let B₀ : CliffordDist m := -((m : ℂ) - 1) • distT m (-(m : ℂ) - 2 * l - 2)
     let A : CliffordDist m :=
       -(((m : ℂ) + 2 * l + 1) * ((m : ℂ) + 2 * l + 2)) • distU m (-(m : ℂ) - 2 * l - 3) +
         (((-1) ^ l * (2 * m + 4 * l + 3) * sphereArea m / cmlCoeff m (l + 1) : ℝ) : ℂ) •
           diracDeltaPow m (2 * l + 3)
     let C : CliffordDist m :=
       (((m : ℂ) + 2 * l + 2) * ((m : ℂ) - 1)) • distU m (-(m : ℂ) - 2 * l - 3) +
         (((-1) ^ (l + 1) * (m - 1) * sphereArea m / cmlCoeff m (l + 1) : ℝ) : ℂ) •
           diracDeltaPow m (2 * l + 3)
     A₀ ∈ radialDiracD (distU m (-(m : ℂ) - 2 * l - 1)) ∧ A ∈ radialDiracD A₀ ∧
       (0 : CliffordDist m) ∈ angularDiracD A₀ ∧
       B₀ ∈ angularDiracD (distU m (-(m : ℂ) - 2 * l - 1)) ∧ C ∈ radialDiracD B₀ ∧
       (0 : CliffordDist m) ∈ angularDiracD B₀ ∧
       lapD (distU m (-(m : ℂ) - 2 * l - 1)) = -(A + 0 + C + 0)) :=
  lapD_recovery_distU_exceptional hm l

/-- **[Bra25, §8.7]**, for `λ ∉ {−m + 1, −m − 1, …}`: `∂_rU_λ ∋ λˢU_{λ−1}`, `∂_rˢT_λ ∋ λT_{λ−1}`,
`(ω∂_r)ˢT_λ ∋ λˢU_{λ−1}` [(71)]. -/
theorem section_8_7_radialDeriv_distU_signumT {m : ℕ} {s : ℂ}
    (hs : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l + 1) : s • signumU m (s - 1) ∈ radialDerivD (distU m s) ∧ s
    • distT m (s - 1) ∈ sRadialDeriv (signumT m s) ∧ s • signumU m (s - 1) ∈ signumPartnerSet
    radialDiracD (signumT m s) :=
  radialDeriv_distU_signumT hs

/-- **[Bra25, §8.7]**, `λ = −m − 2ℓ + 1` at `ℓ = l + 1`: `∂_rU_{−m−2l−1} ∋ −(m + 2l +
1)ˢU_{−m−2l−2} + (−1)^{l+1}(m + 2l + 2)/C(m, l + 1) a_mω∂^{2l+2}δ`, `∂_rˢT_{−m−2l−1} ∋ −(m + 2l +
1)T_{−m−2l−2} + (−1)^{l+1}(m + 2l + 2)/C(m, l + 1) a_m∂^{2l+2}δ`, `(ω∂_r)ˢT_{−m−2l−1} ∋ −(m + 2l +
1)ˢU_{−m−2l−2} + (−1)^{l+1}(m + 2l + 2)/C(m, l + 1) a_mω∂^{2l+2}δ` [(79)]. -/
theorem section_8_7_radialDeriv_distU_signumT_exceptional {m : ℕ} (hm : 0 < m) (l : ℕ) :
    -((m : ℂ) + 2 * l + 1) • signumU m (-(m : ℂ) - 2 * l - 2) +
    (((-1) ^ (l + 1) * (m + 2 * l + 2) * sphereArea m / cmlCoeff m (l + 1) : ℝ) : ℂ) • omegaD
    (diracDeltaPow m (2 * l + 2)) ∈ radialDerivD (distU m (-(m : ℂ) - 2 * l - 1)) ∧
    -((m : ℂ) + 2 * l + 1) • distT m (-(m : ℂ) - 2 * l - 2) +
    (((-1) ^ (l + 1) * (m + 2 * l + 2) * sphereArea m / cmlCoeff m (l + 1) : ℝ) : ℂ) • diracDeltaPow
    m (2 * l + 2) ∈ sRadialDeriv (signumT m (-(m : ℂ) - 2 * l - 1)) ∧ -((m : ℂ) + 2 * l + 1) •
    signumU m (-(m : ℂ) - 2 * l - 2) +
    (((-1) ^ (l + 1) * (m + 2 * l + 2) * sphereArea m / cmlCoeff m (l + 1) : ℝ) : ℂ) • omegaD
    (diracDeltaPow m (2 * l + 2)) ∈ signumPartnerSet radialDiracD
    (signumT m (-(m : ℂ) - 2 * l - 1)) :=
  radialDeriv_distU_signumT_exceptional hm l

/-- **[Bra25, §8.7]**, `λ = −m + 1`, for every constant `c₁`:
`∂_rU_{−m+1} ∋ −(m − 1)ˢU_{−m} − ωδc₁`, `∂_rˢT_{−m+1} ∋ −(m − 1)T_{−m} − δc₁`,
`(ω∂_r)ˢT_{−m+1} ∋ −(m − 1)ˢU_{−m} − ωδc₁`. -/
theorem section_8_7_radialDeriv_distU_signumT_one_sub {m : ℕ} (hm : 0 < m) (c₁ : ComplexClifford m)
    : -((m : ℂ) - 1) • signumU m (-(m : ℂ)) - omegaD (rmulD c₁ (deltaD m)) ∈ radialDerivD
    (distU m (1 - m)) ∧ -((m : ℂ) - 1) • distT m (-(m : ℂ)) - rmulD c₁ (deltaD m) ∈ sRadialDeriv
    (signumT m (1 - m)) ∧ -((m : ℂ) - 1) • signumU m (-(m : ℂ)) - omegaD (rmulD c₁ (deltaD m)) ∈
    signumPartnerSet radialDiracD (signumT m (1 - m)) :=
  radialDeriv_distU_signumT_one_sub hm c₁

/-- **[Bra25, §8.7]**, for every `λ ∈ ℂ` (so in particular for `λ = −m − 2ℓ + 1`, where the source
prints `T_{m−2ℓ}`, `ˢU_{m−2ℓ}` for `T_{−m−2ℓ}`, `ˢU_{−m−2ℓ}`):
`(−r⁻¹Γ + (m − 1)r⁻¹)ˢT_λ ∋ (m − 1)T_{λ−1}`, `r⁻¹ΓU_λ ∋ (m − 1)ˢU_{λ−1}`,
`(−r⁻¹∂_ω + (m − 1)r⁻¹ω)ˢT_λ ∋ (m − 1)ˢU_{λ−1}`, `(r⁻¹∂_ω)ˢT_λ ∋ 0` [(72), (80), (88)]. -/
theorem section_8_7_angular_distU_signumT {m : ℕ} (s : ℂ) : ((m : ℂ) - 1) • distT m (s - 1) ∈
    sRadialDiv (((m : ℂ) - 1) • signumT m s - sGamma (signumT m s)) ∧ ((m : ℂ) - 1) • signumU m
    (s - 1) ∈ radialDivD (gammaD (distU m s)) ∧ ((m : ℂ) - 1) • signumU m (s - 1) ∈ signumPartnerSet
    angularDiracD (signumT m s) ∧ (0 : CliffordSignum m) ∈ signumPartnerSet angularDiracPartnerD
    (signumT m s) :=
  angular_distU_signumT s

/-- **[Bra25, §8.7]**, `λ = −m + 1`, for every constant `c₂`:
`(−r⁻¹Γ + (m − 1)r⁻¹)ˢT_{−m+1} ∋ (m − 1)T_{−m} − δc₂`, `r⁻¹ΓU_{−m+1} ∋ (m − 1)ˢU_{−m} + ωδc₂`,
`(−r⁻¹∂_ω + (m − 1)r⁻¹ω)ˢT_{−m+1} ∋ (m − 1)ˢU_{−m} − ωδc₂`. -/
theorem section_8_7_angular_distU_signumT_one_sub {m : ℕ} (c₂ : ComplexClifford m) : ((m : ℂ) - 1) •
    distT m (-(m : ℂ)) - rmulD c₂ (deltaD m) ∈ sRadialDiv
    (((m : ℂ) - 1) • signumT m (1 - m) - sGamma (signumT m (1 - m))) ∧ ((m : ℂ) - 1) • signumU m
    (-(m : ℂ)) + omegaD (rmulD c₂ (deltaD m)) ∈ radialDivD (gammaD (distU m (1 - m))) ∧
    ((m : ℂ) - 1) • signumU m (-(m : ℂ)) - omegaD (rmulD c₂ (deltaD m)) ∈ signumPartnerSet
    angularDiracD (signumT m (1 - m)) :=
  angular_distU_signumT_one_sub c₂

/-- **[Bra25, (40), p. 29]**: `(ω∂_r)U_{−m+1} ∋ (m − 1)T_{−m} + δc₁` for every constant `c₁`. -/
theorem equation_40 {m : ℕ} (hm : 0 < m) (c₁ : ComplexClifford m) : ((m : ℂ) - 1) • distT m
    (-(m : ℂ)) + rmulD c₁ (deltaD m) ∈ radialDiracD (distU m (1 - m)) :=
  mem_radialDiracD_distU_one_sub hm c₁

/-- **[Bra25, (41), p. 29]**: `(r⁻¹∂_ω)U_{−m+1} ∋ −(m − 1)T_{−m} + δc₂` for every constant `c₂`. -/
theorem equation_41 {m : ℕ} (c₂ : ComplexClifford m) : -((m : ℂ) - 1) • distT m (-(m : ℂ)) + rmulD
    c₂ (deltaD m) ∈ angularDiracD (distU m (1 - m)) :=
  mem_angularDiracD_distU_one_sub c₂

/-- **[Bra25, (42), p. 29], the entanglement condition**: the representatives (40) and (41) add up to
`∂U_{−m+1} = −a_mδ` if and only if `c₁ + c₂ = −a_m`. -/
theorem equation_42 {m : ℕ} (c₁ c₂ : ComplexClifford m) : ((m : ℂ) - 1) • distT m (-(m : ℂ)) + rmulD
    c₁ (deltaD m) + (-((m : ℂ) - 1) • distT m (-(m : ℂ)) + rmulD c₂ (deltaD m)) = diracD
    (distU m (1 - m)) ↔ c₁ + c₂ = -((sphereArea m : ℝ) : ℂ) • (1 : ComplexClifford m) :=
  entanglement_distU_one_sub c₁ c₂

/-- **[Bra25, §8.7, p. 32]**: the class `x⁻¹U_{−m+1}` may not be replaced by one fixed value `V`:
with `(ω∂_r)U_{−m+1} ∋ (m − 1)V` and `(r⁻¹∂_ω)U_{−m+1} ∋ −(m − 1)V` the sum would be
`0 ≠ ∂U_{−m+1} = −a_mδ`. -/
theorem section_8_7_p39 {m : ℕ} (hm : 0 < m) {V : CliffordDist m} (hV : V ∈ divX (distU m (1 - m)))
    : ((m : ℂ) - 1) • V ∈ radialDiracD (distU m (1 - m)) ∧ -((m : ℂ) - 1) • V ∈ angularDiracD
    (distU m (1 - m)) ∧ ((m : ℂ) - 1) • V + -((m : ℂ) - 1) • V ≠ diracD (distU m (1 - m)) :=
  fixed_divX_distU_one_sub_ne hm hV

/-! ### §8.8: the operators `D` and `Z` (pp. 32–38) -/

/-- **[Bra25, §8.8]**, `λ = −m + 1` before the choice of constants: for all `c₁`, `c₂`, `c*`,
`(ω∂_r)U_{−m+1} ∋ (m − 1)T_{−m} + δc₁`, `(r⁻¹∂_ω)U_{−m+1} ∋ −(m − 1)T_{−m} + δc₂`,
`∂U_{−m+1} = −a_mδ`, `DU_{−m+1} ∋ (m − 1)T_{−m} + δc*`, and
`(ω∂_r)ˢT_{−m+1} ∋ −(m − 1)ˢU_{−m} − ωδc₁`, `(r⁻¹∂_ω)ˢT_{−m+1} ∋ 0`, `DˢT_{−m+1} = a_mωδ`,
`∂ˢT_{−m+1} ∋ −(m − 1)ˢU_{−m} − ωδc*`. -/
theorem section_8_8 {m : ℕ} (hm : 0 < m) (c₁ c₂ c : ComplexClifford m) : ((m : ℂ) - 1) • distT m
    (-(m : ℂ)) + rmulD c₁ (deltaD m) ∈ radialDiracD (distU m (1 - m)) ∧ -((m : ℂ) - 1) • distT m
    (-(m : ℂ)) + rmulD c₂ (deltaD m) ∈ angularDiracD (distU m (1 - m)) ∧ diracD (distU m (1 - m)) =
    -((sphereArea m : ℝ) : ℂ) • deltaD m ∧ ((m : ℂ) - 1) • distT m (-(m : ℂ)) + rmulD c (deltaD m) ∈
    signumDiracD (distU m (1 - m)) ∧ -((m : ℂ) - 1) • signumU m (-(m : ℂ)) - omegaD
    (rmulD c₁ (deltaD m)) ∈ signumPartnerSet radialDiracD (signumT m (1 - m)) ∧
    (0 : CliffordSignum m) ∈ signumPartnerSet angularDiracPartnerD (signumT m (1 - m)) ∧ sDirac
    (signumT m (1 - m)) = ((sphereArea m : ℝ) : ℂ) • omegaD (deltaD m) ∧ -((m : ℂ) - 1) • signumU m
    (-(m : ℂ)) - omegaD (rmulD c (deltaD m)) ∈ sDiracClass (signumT m (1 - m)) :=
  dirac_distU_signumT_one_sub hm c₁ c₂ c

/-- **[Bra25, §8.7, (43), p. 33]**: `(ω∂_r)T_λ ∋ λU_{λ−1}` for `λ ∉ {−m, −m − 2, …}`. -/
theorem equation_43 {m : ℕ} {s : ℂ} (hs : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l) : s • distU m (s - 1) ∈
    radialDiracD (distT m s) :=
  smul_distU_mem_radialDiracD_distT hs

/-- **[Bra25, (43)–(46), p. 33]**, `λ ∉ {−m, −m − 2, …}`: `(ω∂_r)T_λ ∋ λU_{λ−1}`, `(r⁻¹∂_ω)T_λ ∋ 0`,
`∂T_λ = λU_{λ−1}`, `DT_λ ∋ (λ + m − 1)U_{λ−1}`. -/
theorem equations_43_46 {m : ℕ} {s : ℂ} (hs : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l) : s • distU m (s - 1) ∈
    radialDiracD (distT m s) ∧ (0 : CliffordDist m) ∈ angularDiracD (distT m s) ∧ diracD (distT m s)
    = s • distU m (s - 1) ∧ (s + m - 1) • distU m (s - 1) ∈ signumDiracD (distT m s) :=
  dirac_distT hs

/-- **[Bra25, §8.7, (44), (52), (60), p. 33]**: `(r⁻¹∂_ω)T_λ ∋ 0` for every `λ ∈ ℂ`. -/
theorem equation_44_52_60 {m : ℕ} (s : ℂ) : (0 : CliffordDist m) ∈ angularDiracD (distT m s) :=
  zero_mem_angularDiracD_distT s

/-- **[Bra25, (47)–(50), p. 33]**, `λ ∉ {−m, −m − 2, …}`: `(ω∂_r)ˢU_λ ∋ −λˢT_{λ−1}`,
`(r⁻¹∂_ω)ˢU_λ ∋ −(m − 1)ˢT_{λ−1}`, `DˢU_λ = −λˢT_{λ−1}`, `∂ˢU_λ ∋ −(λ + m − 1)ˢT_{λ−1}`. -/
theorem equations_47_50 {m : ℕ} {s : ℂ} (hs : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l) : -s • signumT m
    (s - 1) ∈ signumPartnerSet radialDiracD (signumU m s) ∧ -((m : ℂ) - 1) • signumT m (s - 1) ∈
    signumPartnerSet angularDiracPartnerD (signumU m s) ∧ sDirac (signumU m s) = -s • signumT m
    (s - 1) ∧ -(s + m - 1) • signumT m (s - 1) ∈ sDiracClass (signumU m s) :=
  dirac_signumU hs

/-- **[Bra25, §8.7, (51), p. 33]**: `(ω∂_r)T_{−m} ∋ −mU_{−m−1} − (1/m)a_m∂δ`. -/
theorem equation_51 {m : ℕ} (hm : 0 < m) : -(m : ℂ) • distU m (-(m : ℂ) - 1) -
    ((sphereArea m / m : ℝ) : ℂ) • diracDeltaPow m 1 ∈ radialDiracD (distT m (-(m : ℂ))) :=
  mem_radialDiracD_distT_neg hm

/-- **[Bra25, (51)–(54), p. 33]**, `λ = −m`: `(ω∂_r)T_{−m} ∋ −mU_{−m−1} − (1/m)a_m∂δ`,
`(r⁻¹∂_ω)T_{−m} ∋ 0`, `∂T_{−m} = −mU_{−m−1} − (1/m)a_m∂δ`, `DT_{−m} ∋ −U_{−m−1} − (1/m)a_m∂δ`. -/
theorem equations_51_54 {m : ℕ} (hm : 0 < m) : -(m : ℂ) • distU m (-(m : ℂ) - 1) -
    ((sphereArea m / m : ℝ) : ℂ) • diracDeltaPow m 1 ∈ radialDiracD (distT m (-(m : ℂ))) ∧
    (0 : CliffordDist m) ∈ angularDiracD (distT m (-(m : ℂ))) ∧ diracD (distT m (-(m : ℂ))) =
    -(m : ℂ) • distU m (-(m : ℂ) - 1) - ((sphereArea m / m : ℝ) : ℂ) • diracDeltaPow m 1 ∧ -distU m
    (-(m : ℂ) - 1) - ((sphereArea m / m : ℝ) : ℂ) • diracDeltaPow m 1 ∈ signumDiracD
    (distT m (-(m : ℂ))) :=
  dirac_distT_neg hm

/-- **[Bra25, (55)–(58), p. 33]**, `λ = −m`: `(ω∂_r)ˢU_{−m} ∋ mˢT_{−m−1} + (1/m)a_m∂_rδ`,
`(r⁻¹∂_ω)ˢU_{−m} ∋ −(m − 1)ˢT_{−m−1}`, `DˢU_{−m} = mˢT_{−m−1} + (1/m)a_m∂_rδ`,
`∂ˢU_{−m} ∋ ˢT_{−m−1} + (1/m)a_m∂_rδ`. -/
theorem equations_55_58 {m : ℕ} (hm : 0 < m) : (m : ℂ) • signumT m (-(m : ℂ) - 1) +
    ((sphereArea m / m : ℝ) : ℂ) • radialDerivDelta m ∈ signumPartnerSet radialDiracD
    (signumU m (-(m : ℂ))) ∧ -((m : ℂ) - 1) • signumT m (-(m : ℂ) - 1) ∈ signumPartnerSet
    angularDiracPartnerD (signumU m (-(m : ℂ))) ∧ sDirac (signumU m (-(m : ℂ))) = (m : ℂ) • signumT
    m (-(m : ℂ) - 1) + ((sphereArea m / m : ℝ) : ℂ) • radialDerivDelta m ∧ signumT m (-(m : ℂ) - 1)
    + ((sphereArea m / m : ℝ) : ℂ) • radialDerivDelta m ∈ sDiracClass (signumU m (-(m : ℂ))) :=
  dirac_signumU_neg hm

/-- **[Bra25, §8.7, (59), p. 33]**: `(ω∂_r)T_{−m−2l} ∋ −(m + 2l)U_{−m−2l−1} + (−1)^{l+1} a_m/C(m, l)
∂^{2l+1}δ`. -/
theorem equation_59 {m : ℕ} (hm : 0 < m) (l : ℕ) : -((m : ℂ) + 2 * l) • distU m
    (-(m : ℂ) - 2 * l - 1) + (((-1) ^ (l + 1) * sphereArea m / cmlCoeff m l : ℝ) : ℂ) •
    diracDeltaPow m (2 * l + 1) ∈ radialDiracD (distT m (-(m : ℂ) - 2 * l)) :=
  mem_radialDiracD_distT_exceptional hm l

/-- **[Bra25, (59)–(62), p. 33]**, `λ = −m − 2l`: `(ω∂_r)T_{−m−2l} ∋ −(m + 2l)U_{−m−2l−1} + (−1)^{l+1}
a_m/C(m, l) ∂^{2l+1}δ`, `(r⁻¹∂_ω)T_{−m−2l} ∋ 0`, `∂T_{−m−2l}` by (9), and `DT_{−m−2l} ∋ −(2l +
1)U_{−m−2l−1} + (−1)^{l+1} a_m/C(m, l) ∂^{2l+1}δ`. -/
theorem equations_59_62 {m : ℕ} (hm : 0 < m) (l : ℕ) : -((m : ℂ) + 2 * l) • distU m
    (-(m : ℂ) - 2 * l - 1) + (((-1) ^ (l + 1) * sphereArea m / cmlCoeff m l : ℝ) : ℂ) •
    diracDeltaPow m (2 * l + 1) ∈ radialDiracD (distT m (-(m : ℂ) - 2 * l)) ∧ (0 : CliffordDist m) ∈
    angularDiracD (distT m (-(m : ℂ) - 2 * l)) ∧ diracD (distT m (-(m : ℂ) - 2 * l)) =
    -((m : ℂ) + 2 * l) • distU m (-(m : ℂ) - 2 * l - 1) +
    (((-1) ^ (l + 1) * sphereArea m / cmlCoeff m l : ℝ) : ℂ) • diracDeltaPow m (2 * l + 1) ∧
    -(2 * (l : ℂ) + 1) • distU m (-(m : ℂ) - 2 * l - 1) +
    (((-1) ^ (l + 1) * sphereArea m / cmlCoeff m l : ℝ) : ℂ) • diracDeltaPow m (2 * l + 1) ∈
    signumDiracD (distT m (-(m : ℂ) - 2 * l)) :=
  dirac_distT_exceptional hm l

/-- **[Bra25, (63)–(66), p. 34]**, `λ = −m − 2l`: `(ω∂_r)ˢU_{−m−2l} ∋ (m + 2l)ˢT_{−m−2l−1} + (−1)^{l+1}
a_m/C(m, l) ω∂^{2l+1}δ`, `(r⁻¹∂_ω)ˢU_{−m−2l} ∋ −(m − 1)ˢT_{−m−2l−1}`, `DˢU_{−m−2l}` by §8.2, and
`∂ˢU_{−m−2l} ∋ (2l + 1)ˢT_{−m−2l−1} + (−1)^{l+1} a_m/C(m, l) ω∂^{2l+1}δ`. -/
theorem equations_63_66 {m : ℕ} (hm : 0 < m) (l : ℕ) : ((m : ℂ) + 2 * l) • signumT m
    (-(m : ℂ) - 2 * l - 1) + (((-1) ^ (l + 1) * sphereArea m / cmlCoeff m l : ℝ) : ℂ) • omegaD
    (diracDeltaPow m (2 * l + 1)) ∈ signumPartnerSet radialDiracD (signumU m (-(m : ℂ) - 2 * l)) ∧
    -((m : ℂ) - 1) • signumT m (-(m : ℂ) - 2 * l - 1) ∈ signumPartnerSet angularDiracPartnerD
    (signumU m (-(m : ℂ) - 2 * l)) ∧ sDirac (signumU m (-(m : ℂ) - 2 * l)) = ((m : ℂ) + 2 * l) •
    signumT m (-(m : ℂ) - 2 * l - 1) + (((-1) ^ (l + 1) * sphereArea m / cmlCoeff m l : ℝ) : ℂ) •
    omegaD (diracDeltaPow m (2 * l + 1)) ∧ (2 * (l : ℂ) + 1) • signumT m (-(m : ℂ) - 2 * l - 1) +
    (((-1) ^ (l + 1) * sphereArea m / cmlCoeff m l : ℝ) : ℂ) • omegaD (diracDeltaPow m (2 * l + 1))
    ∈ sDiracClass (signumU m (-(m : ℂ) - 2 * l)) :=
  dirac_signumU_exceptional hm l

/-- **[Bra25, §8.7, (67), p. 34]**: `(ω∂_r)U_λ ∋ −λT_{λ−1}` for `λ ∉ {−m + 1, −m − 1, …}`. -/
theorem equation_67 {m : ℕ} {s : ℂ} (hs : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l + 1) : -s • distT m (s - 1)
    ∈ radialDiracD (distU m s) :=
  neg_smul_distT_mem_radialDiracD_distU hs

/-- **[Bra25, (67)–(70), p. 34]**, `λ ∉ {−m + 1, −m − 1, …}`: `(ω∂_r)U_λ ∋ −λT_{λ−1}`,
`(r⁻¹∂_ω)U_λ ∋ −(m − 1)T_{λ−1}`, `∂U_λ = −(λ + m − 1)T_{λ−1}`, `DU_λ ∋ −λT_{λ−1}`. -/
theorem equations_67_70 {m : ℕ} {s : ℂ} (hs : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l + 1) : -s • distT m
    (s - 1) ∈ radialDiracD (distU m s) ∧ -((m : ℂ) - 1) • distT m (s - 1) ∈ angularDiracD
    (distU m s) ∧ diracD (distU m s) = -(s + m - 1) • distT m (s - 1) ∧ -s • distT m (s - 1) ∈
    signumDiracD (distU m s) :=
  dirac_distU hs

/-- **[Bra25, §8.7, (68), (76), (84), pp. 34–35]**: `(r⁻¹∂_ω)U_λ ∋ −(m − 1)T_{λ−1}` for every `λ ∈ ℂ`. -/
theorem equation_68_76_84 {m : ℕ} (s : ℂ) : -((m : ℂ) - 1) • distT m (s - 1) ∈ angularDiracD
    (distU m s) :=
  neg_smul_distT_mem_angularDiracD_distU s

/-- **[Bra25, (71)–(74), p. 34]**, `λ ∉ {−m + 1, −m − 1, …}`: `(ω∂_r)ˢT_λ ∋ λˢU_{λ−1}`,
`(r⁻¹∂_ω)ˢT_λ ∋ 0`, `DˢT_λ = (λ + m − 1)ˢU_{λ−1}`, `∂ˢT_λ ∋ λˢU_{λ−1}`. -/
theorem equations_71_74 {m : ℕ} {s : ℂ} (hs : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l + 1) : s • signumU m
    (s - 1) ∈ signumPartnerSet radialDiracD (signumT m s) ∧ (0 : CliffordSignum m) ∈
    signumPartnerSet angularDiracPartnerD (signumT m s) ∧ sDirac (signumT m s) = (s + m - 1) •
    signumU m (s - 1) ∧ s • signumU m (s - 1) ∈ sDiracClass (signumT m s) :=
  dirac_signumT hs

/-- **[Bra25, §8.7, (75), p. 34] at `ℓ = l + 1`**: `(ω∂_r)U_{−m−2l−1} ∋ (m + 2l + 1)T_{−m−2l−2} + (−1)ˡ (m
+ 2l + 2)a_m/C(m, l + 1) ∂^{2l+2}δ`. -/
theorem equation_75 {m : ℕ} (hm : 0 < m) (l : ℕ) : ((m : ℂ) + 2 * l + 1) • distT m
    (-(m : ℂ) - 2 * l - 2) +
    (((-1) ^ l * (m + 2 * l + 2) * sphereArea m / cmlCoeff m (l + 1) : ℝ) : ℂ) • diracDeltaPow m
    (2 * l + 2) ∈ radialDiracD (distU m (-(m : ℂ) - 2 * l - 1)) :=
  mem_radialDiracD_distU_exceptional hm l

/-- **[Bra25, (75)–(78), p. 34] at `ℓ = l + 1`**: `(ω∂_r)U_{−m−2l−1} ∋ (m + 2l + 1)T_{−m−2l−2} + (−1)ˡ(m +
2l + 2)/C(m, l + 1) a_m∂^{2l+2}δ`, `(r⁻¹∂_ω)U_{−m−2l−1} ∋ −(m − 1)T_{−m−2l−2}`, `∂U_{−m−2l−1}` by
(10), and `DU_{−m−2l−1}` contains the same value as `(ω∂_r)U_{−m−2l−1}`. -/
theorem equations_75_78 {m : ℕ} (hm : 0 < m) (l : ℕ) : ((m : ℂ) + 2 * l + 1) • distT m
    (-(m : ℂ) - 2 * l - 2) +
    (((-1) ^ l * (m + 2 * l + 2) * sphereArea m / cmlCoeff m (l + 1) : ℝ) : ℂ) • diracDeltaPow m
    (2 * l + 2) ∈ radialDiracD (distU m (-(m : ℂ) - 2 * l - 1)) ∧ -((m : ℂ) - 1) • distT m
    (-(m : ℂ) - 2 * l - 2) ∈ angularDiracD (distU m (-(m : ℂ) - 2 * l - 1)) ∧ diracD
    (distU m (-(m : ℂ) - 2 * l - 1)) = (2 * (l : ℂ) + 2) • distT m (-(m : ℂ) - 2 * l - 2) +
    (((-1) ^ l * (m + 2 * l + 2) * sphereArea m / cmlCoeff m (l + 1) : ℝ) : ℂ) • diracDeltaPow m
    (2 * l + 2) ∧ ((m : ℂ) + 2 * l + 1) • distT m (-(m : ℂ) - 2 * l - 2) +
    (((-1) ^ l * (m + 2 * l + 2) * sphereArea m / cmlCoeff m (l + 1) : ℝ) : ℂ) • diracDeltaPow m
    (2 * l + 2) ∈ signumDiracD (distU m (-(m : ℂ) - 2 * l - 1)) :=
  dirac_distU_exceptional hm l

/-- **[Bra25, (79)–(82), p. 34] at `ℓ = l + 1`**: `(ω∂_r)ˢT_{−m−2l−1} ∋ −(m + 2l + 1)ˢU_{−m−2l−2} +
(−1)^{l+1}(m + 2l + 2)/C(m, l + 1) a_mω∂^{2l+2}δ`, `(r⁻¹∂_ω)ˢT_{−m−2l−1} ∋ 0`, `DˢT_{−m−2l−1}` by
§8.2, and `∂ˢT_{−m−2l−1}` contains the same value as `(ω∂_r)ˢT_{−m−2l−1}`. -/
theorem equations_79_82 {m : ℕ} (hm : 0 < m) (l : ℕ) : -((m : ℂ) + 2 * l + 1) • signumU m
    (-(m : ℂ) - 2 * l - 2) +
    (((-1) ^ (l + 1) * (m + 2 * l + 2) * sphereArea m / cmlCoeff m (l + 1) : ℝ) : ℂ) • omegaD
    (diracDeltaPow m (2 * l + 2)) ∈ signumPartnerSet radialDiracD (signumT m (-(m : ℂ) - 2 * l - 1))
    ∧ (0 : CliffordSignum m) ∈ signumPartnerSet angularDiracPartnerD
    (signumT m (-(m : ℂ) - 2 * l - 1)) ∧ sDirac (signumT m (-(m : ℂ) - 2 * l - 1)) =
    -(2 * (l : ℂ) + 2) • signumU m (-(m : ℂ) - 2 * l - 2) +
    (((-1) ^ (l + 1) * (m + 2 * l + 2) * sphereArea m / cmlCoeff m (l + 1) : ℝ) : ℂ) • omegaD
    (diracDeltaPow m (2 * l + 2)) ∧ -((m : ℂ) + 2 * l + 1) • signumU m (-(m : ℂ) - 2 * l - 2) +
    (((-1) ^ (l + 1) * (m + 2 * l + 2) * sphereArea m / cmlCoeff m (l + 1) : ℝ) : ℂ) • omegaD
    (diracDeltaPow m (2 * l + 2)) ∈ sDiracClass (signumT m (-(m : ℂ) - 2 * l - 1)) :=
  dirac_signumT_exceptional hm l

/-- **[Bra25, Definition 12, (83)–(86), p. 35]**: the chosen values are representatives,
`(ω∂_r)U_{−m+1} ∋ (m − 1)T_{−m} − a_mδ`, `(r⁻¹∂_ω)U_{−m+1} ∋ −(m − 1)T_{−m}`, `∂U_{−m+1} = −a_mδ`,
`DU_{−m+1} ∋ (m − 1)T_{−m} − a_mδ`, and they satisfy the entanglement condition (42):
`(ω∂_r)U_{−m+1} + (r⁻¹∂_ω)U_{−m+1} = ∂U_{−m+1}`. -/
theorem equations_83_86 {m : ℕ} (hm : 0 < m) : radialDiracUOneSub m ∈ radialDiracD (distU m (1 - m))
    ∧ angularDiracUOneSub m ∈ angularDiracD (distU m (1 - m)) ∧ diracD (distU m (1 - m)) =
    -((sphereArea m : ℝ) : ℂ) • deltaD m ∧ radialDiracUOneSub m ∈ signumDiracD (distU m (1 - m)) ∧
    radialDiracUOneSub m + angularDiracUOneSub m = diracD (distU m (1 - m)) :=
  mem_diracClasses_distU_one_sub hm

/-- **[Bra25, Definition 12, (87)–(90), p. 35]**: `(ω∂_r)ˢT_{−m+1} ∋ −(m − 1)ˢU_{−m} + a_mωδ`,
`(r⁻¹∂_ω)ˢT_{−m+1} ∋ 0`, `DˢT_{−m+1} = a_mωδ`, `∂ˢT_{−m+1} ∋ −(m − 1)ˢU_{−m} + a_mωδ`; the chosen
value is the signum-associate of (83). -/
theorem equations_87_90 {m : ℕ} (hm : 0 < m) : sRadialDiracTOneSub m ∈ signumPartnerSet radialDiracD
    (signumT m (1 - m)) ∧ (0 : CliffordSignum m) ∈ signumPartnerSet angularDiracPartnerD
    (signumT m (1 - m)) ∧ sDirac (signumT m (1 - m)) = ((sphereArea m : ℝ) : ℂ) • omegaD (deltaD m)
    ∧ sRadialDiracTOneSub m ∈ sDiracClass (signumT m (1 - m)) ∧ sRadialDiracTOneSub m = vee
    (-radialDiracUOneSub m) :=
  mem_diracClasses_signumT_one_sub hm

/-- **[Bra25, Definition 12, p. 35]**: the chosen `(ω∂_r)U_{−m+1} = DU_{−m+1} = (m − 1)T_{−m} − a_mδ`
(83), (86). -/
theorem definition_12 (m : ℕ) :
    radialDiracUOneSub m =
      ((m : ℂ) - 1) • distT m (-(m : ℂ)) - ((sphereArea m : ℝ) : ℂ) • deltaD m :=
  rfl

/-- **[Bra25, Definition 12, p. 35]**: the chosen `(r⁻¹∂_ω)U_{−m+1} = −(m − 1)T_{−m}` (84). -/
theorem definition_12_angular (m : ℕ) :
    angularDiracUOneSub m = -((m : ℂ) - 1) • distT m (-(m : ℂ)) :=
  rfl

/-- **[Bra25, Definition 12, p. 35]**: the chosen `(ω∂_r)ˢT_{−m+1} = ∂ˢT_{−m+1} = −(m − 1)ˢU_{−m} + a_mωδ`
(87), (90). -/
theorem definition_12_signum (m : ℕ) :
    sRadialDiracTOneSub m =
      -((m : ℂ) - 1) • signumU m (-(m : ℂ)) + ((sphereArea m : ℝ) : ℂ) • omegaD (deltaD m) :=
  rfl

/-- **[Bra25, (91), p. 36]**, `λ ∉ {−m + 2, −m, …}`: `ZT_λ = −D(DT_λ) ∋ (λ − 1)(λ + m − 1)T_{λ−2}`,
through `DT_λ ∋ (λ + m − 1)U_{λ−1}` and `D((λ + m − 1)U_{λ−1}) ∋ −(λ − 1)(λ + m − 1)T_{λ−2}`. -/
theorem equation_91 {m : ℕ} {s : ℂ} (hs : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l + 2) : (s + m - 1) • distU m
    (s - 1) ∈ signumDiracD (distT m s) ∧ -((s - 1) * (s + m - 1)) • distT m (s - 2) ∈ signumDiracD
    ((s + m - 1) • distU m (s - 1)) ∧ ((s - 1) * (s + m - 1)) • distT m (s - 2) ∈ signumLapD
    (distT m s) :=
  signumLapD_distT hs

/-- **[Bra25, (92), p. 36]**, `λ ∉ {−m + 2, −m, …}`: `ΔˢU_λ ∋ (λ − 1)(λ + m − 1)ˢU_{λ−2}`. -/
theorem equation_92 {m : ℕ} {s : ℂ} (hs : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l + 2) :
    ((s - 1) * (s + m - 1)) • signumU m (s - 2) ∈ sLapClass (signumU m s) :=
  sLapClass_signumU hs

/-- **[Bra25, (93), p. 36]**: `ZT_{−m+2} ∋ −(m − 1)T_{−m} + a_mδ`, through `DT_{−m+2} ∋ U_{−m+1}` and
`DU_{−m+1} ∋ (m − 1)T_{−m} − a_mδ` (Definition 12). -/
theorem equation_93 {m : ℕ} (hm : 0 < m) : distU m (1 - m) ∈ signumDiracD (distT m (2 - m)) ∧
    radialDiracUOneSub m ∈ signumDiracD (distU m (1 - m)) ∧ -((m : ℂ) - 1) • distT m (-(m : ℂ)) +
    ((sphereArea m : ℝ) : ℂ) • deltaD m ∈ signumLapD (distT m (2 - m)) :=
  signumLapD_distT_two_sub hm

/-- **[Bra25, (94), p. 36]**: `ΔˢU_{−m+2} ∋ −(m − 1)ˢU_{−m} + a_mωδ`. -/
theorem equation_94 {m : ℕ} (hm : 0 < m) : -((m : ℂ) - 1) • signumU m (-(m : ℂ)) +
    ((sphereArea m : ℝ) : ℂ) • omegaD (deltaD m) ∈ sLapClass (signumU m (2 - m)) :=
  sLapClass_signumU_two_sub hm

/-- **[Bra25, (95), p. 36]**: `ZT_{−m} ∋ (m + 1)T_{−m−2} + (m + 2)/(2m) a_m∂²δ`, through
`DT_{−m} ∋ −U_{−m−1} − (1/m)a_m∂δ` (54). -/
theorem equation_95 {m : ℕ} (hm : 0 < m) : -distU m (-(m : ℂ) - 1) - ((sphereArea m / m : ℝ) : ℂ) •
    diracDeltaPow m 1 ∈ signumDiracD (distT m (-(m : ℂ))) ∧
    -(((m : ℂ) + 1) • distT m (-(m : ℂ) - 2) + (((m + 2) / (2 * m) * sphereArea m : ℝ) : ℂ) •
    diracDeltaPow m 2) ∈ signumDiracD
    (-distU m (-(m : ℂ) - 1) - ((sphereArea m / m : ℝ) : ℂ) • diracDeltaPow m 1) ∧ ((m : ℂ) + 1) •
    distT m (-(m : ℂ) - 2) + (((m + 2) / (2 * m) * sphereArea m : ℝ) : ℂ) • diracDeltaPow m 2 ∈
    signumLapD (distT m (-(m : ℂ))) :=
  signumLapD_distT_neg hm

/-- **[Bra25, (96), p. 36]**: `ΔˢU_{−m} ∋ (m + 1)ˢU_{−m−2} + (m + 2)/(2m) a_mω∂²δ`. -/
theorem equation_96 {m : ℕ} (hm : 0 < m) : ((m : ℂ) + 1) • signumU m (-(m : ℂ) - 2) +
    (((m + 2) / (2 * m) * sphereArea m : ℝ) : ℂ) • omegaD (diracDeltaPow m 2) ∈ sLapClass
    (signumU m (-(m : ℂ))) :=
  sLapClass_signumU_neg hm

/-- **[Bra25, (97), p. 37]**: `ZT_{−m−2l} ∋ (m + 2l + 1)(2l + 1)T_{−m−2l−2} + (−1)ˡ(m + 4l + 2)(m + 2l +
2)/C(m, l + 1) a_m∂^{2l+2}δ`, through (62). -/
theorem equation_97 {m : ℕ} (hm : 0 < m) (l : ℕ) :
    (let S : CliffordDist m := -(2 * (l : ℂ) + 1) • distU m (-(m : ℂ) - 2 * l - 1) +
       (((-1) ^ (l + 1) * sphereArea m / cmlCoeff m l : ℝ) : ℂ) • diracDeltaPow m (2 * l + 1)
     let R : CliffordDist m :=
       (((m : ℂ) + 2 * l + 1) * (2 * l + 1)) • distT m (-(m : ℂ) - 2 * l - 2) +
         (((-1) ^ l * (m + 4 * l + 2) * (m + 2 * l + 2) * sphereArea m / cmlCoeff m (l + 1) : ℝ) :
           ℂ) • diracDeltaPow m (2 * l + 2)
     S ∈ signumDiracD (distT m (-(m : ℂ) - 2 * l)) ∧ -R ∈ signumDiracD S ∧
       R ∈ signumLapD (distT m (-(m : ℂ) - 2 * l))) :=
  signumLapD_distT_exceptional hm l

/-- **[Bra25, (98), p. 37]**: `ΔˢU_{−m−2l} ∋ (m + 2l + 1)(2l + 1)ˢU_{−m−2l−2} + (−1)ˡ(m + 4l + 2)(m + 2l +
2)/C(m, l + 1) a_mω∂^{2l+2}δ`. -/
theorem equation_98 {m : ℕ} (hm : 0 < m) (l : ℕ) : (((m : ℂ) + 2 * l + 1) * (2 * l + 1)) • signumU m
    (-(m : ℂ) - 2 * l - 2) +
    (((-1) ^ l * (m + 4 * l + 2) * (m + 2 * l + 2) * sphereArea m / cmlCoeff m (l + 1) : ℝ) : ℂ) •
    omegaD (diracDeltaPow m (2 * l + 2)) ∈ sLapClass (signumU m (-(m : ℂ) - 2 * l)) :=
  sLapClass_signumU_exceptional hm l

/-- **[Bra25, (99), p. 37]**, `λ ∉ {−m + 1, −m − 1, …}`: `ZU_λ ∋ λ(λ + m − 2)U_{λ−2}`, through
`DU_λ ∋ −λT_{λ−1}` (70). -/
theorem equation_99 {m : ℕ} {s : ℂ} (hs : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l + 1) : -s • distT m (s - 1)
    ∈ signumDiracD (distU m s) ∧ -(s * (s + m - 2)) • distU m (s - 2) ∈ signumDiracD
    (-s • distT m (s - 1)) ∧ (s * (s + m - 2)) • distU m (s - 2) ∈ signumLapD (distU m s) :=
  signumLapD_distU hs

/-- **[Bra25, (100), p. 37]**, `λ ∉ {−m + 1, −m − 1, …}`: `ΔˢT_λ ∋ λ(λ + m − 2)ˢT_{λ−2}`. -/
theorem equation_100 {m : ℕ} {s : ℂ} (hs : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l + 1) : (s * (s + m - 2)) •
    signumT m (s - 2) ∈ sLapClass (signumT m s) :=
  sLapClass_signumT hs

/-- **[Bra25, (101), p. 37]**: `ZU_{−m+1} ∋ (m − 1)U_{−m−1} + a_m∂δ`, through
`DU_{−m+1} ∋ (m − 1)T_{−m} − a_mδ` (Definition 12, (86)). -/
theorem equation_101 {m : ℕ} (hm : 0 < m) : radialDiracUOneSub m ∈ signumDiracD (distU m (1 - m)) ∧
    -(((m : ℂ) - 1) • distU m (-(m : ℂ) - 1) + ((sphereArea m : ℝ) : ℂ) • diracDeltaPow m 1) ∈
    signumDiracD (radialDiracUOneSub m) ∧ ((m : ℂ) - 1) • distU m (-(m : ℂ) - 1) +
    ((sphereArea m : ℝ) : ℂ) • diracDeltaPow m 1 ∈ signumLapD (distU m (1 - m)) :=
  signumLapD_distU_one_sub hm

/-- **[Bra25, (102), p. 37]**: `ΔˢT_{−m+1} ∋ (m − 1)ˢT_{−m−1} − a_mω∂δ`. -/
theorem equation_102 {m : ℕ} (hm : 0 < m) : ((m : ℂ) - 1) • signumT m (-(m : ℂ) - 1) -
    ((sphereArea m : ℝ) : ℂ) • omegaD (diracDeltaPow m 1) ∈ sLapClass (signumT m (1 - m)) :=
  sLapClass_signumT_one_sub hm

/-- **[Bra25, (103), p. 38] at `ℓ = l + 1`**: `ZU_{−m−2l−1} ∋ (m + 2l + 1)(2l + 3)U_{−m−2l−3} +
(−1)^{l+1}(m + 4l + 4)/C(m, l + 1) a_m∂^{2l+3}δ`, through (78). At `ℓ = 0` the source's formula is
(101). -/
theorem equation_103 {m : ℕ} (hm : 0 < m) (l : ℕ) :
    (let S : CliffordDist m := ((m : ℂ) + 2 * l + 1) • distT m (-(m : ℂ) - 2 * l - 2) +
       (((-1) ^ l * (m + 2 * l + 2) * sphereArea m / cmlCoeff m (l + 1) : ℝ) : ℂ) •
         diracDeltaPow m (2 * l + 2)
     let R : CliffordDist m :=
       (((m : ℂ) + 2 * l + 1) * (2 * l + 3)) • distU m (-(m : ℂ) - 2 * l - 3) +
         (((-1) ^ (l + 1) * (m + 4 * l + 4) * sphereArea m / cmlCoeff m (l + 1) : ℝ) : ℂ) •
           diracDeltaPow m (2 * l + 3)
     S ∈ signumDiracD (distU m (-(m : ℂ) - 2 * l - 1)) ∧ -R ∈ signumDiracD S ∧
       R ∈ signumLapD (distU m (-(m : ℂ) - 2 * l - 1))) :=
  signumLapD_distU_exceptional hm l

/-- **[Bra25, (104), p. 38] at `ℓ = l + 1`**: `ΔˢT_{−m−2l−1} ∋ (m + 2l + 1)(2l + 3)ˢT_{−m−2l−3} + (−1)ˡ(m
+ 4l + 4)/C(m, l + 1) a_mω∂^{2l+3}δ`. -/
theorem equation_104 {m : ℕ} (hm : 0 < m) (l : ℕ) : (((m : ℂ) + 2 * l + 1) * (2 * l + 3)) • signumT
    m (-(m : ℂ) - 2 * l - 3) +
    (((-1) ^ l * (m + 4 * l + 4) * sphereArea m / cmlCoeff m (l + 1) : ℝ) : ℂ) • omegaD
    (diracDeltaPow m (2 * l + 3)) ∈ sLapClass (signumT m (-(m : ℂ) - 2 * l - 1)) :=
  sLapClass_signumT_exceptional hm l

/-! ### §8.9: the operators `∂_r²`, `r⁻¹∂_r`, `r⁻²Δ*` and `r⁻²Z*` (pp. 38–42) -/

/-- **[Bra25, §8.9]**, `λ ∉ {−m + 2, −m, …}`: `∂_r²T_λ ∋ λ(λ − 1)T_{λ−2}`, `r⁻¹∂_rT_λ ∋ λT_{λ−2}`,
`r⁻²Δ*T_λ ∋ 0`, `r⁻²Z*T_λ ∋ −(m − 1)T_{λ−2}`, and `∂_r² + (m − 1)r⁻¹∂_r + r⁻²Δ*` gives `ΔT_λ`,
`∂_r² + (m − 1)r⁻¹∂_r + r⁻²Z*` a value of `ZT_λ` [(13), (91)]. -/
theorem section_8_9 {m : ℕ} {s : ℂ} (hs : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l + 2) : (s * (s - 1)) • distT
    m (s - 2) ∈ radialSecondD (distT m s) ∧ s • distT m (s - 2) ∈ radialFirstOverRD (distT m s) ∧
    (0 : CliffordDist m) ∈ lapBeltramiOverR2D (distT m s) ∧ -((m : ℂ) - 1) • distT m (s - 2) ∈
    zStarOverR2D (distT m s) ∧ lapD (distT m s) = (s * (s - 1)) • distT m (s - 2) + ((m : ℂ) - 1) •
    s • distT m (s - 2) + 0 ∧ (s * (s - 1)) • distT m (s - 2) + ((m : ℂ) - 1) • s • distT m (s - 2)
    + -((m : ℂ) - 1) • distT m (s - 2) ∈ signumLapD (distT m s) :=
  lapParts_distT hs

/-- **[Bra25, §8.9]**, `λ ∉ {−m + 1, −m − 1, …}`: `∂_r²U_λ ∋ λ(λ − 1)U_{λ−2}`,
`r⁻¹∂_rU_λ ∋ λU_{λ−2}`, `r⁻²Δ*U_λ ∋ −(m − 1)U_{λ−2}`, `r⁻²Z*U_λ ∋ 0`, confirming `ΔU_λ` [(14)] and
`ZU_λ` [(99)]. -/
theorem section_8_9_lapParts_distU {m : ℕ} {s : ℂ} (hs : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l + 1) :
    (s * (s - 1)) • distU m (s - 2) ∈ radialSecondD (distU m s) ∧ s • distU m (s - 2) ∈
    radialFirstOverRD (distU m s) ∧ -((m : ℂ) - 1) • distU m (s - 2) ∈ lapBeltramiOverR2D
    (distU m s) ∧ (0 : CliffordDist m) ∈ zStarOverR2D (distU m s) ∧ lapD (distU m s) = (s * (s - 1))
    • distU m (s - 2) + ((m : ℂ) - 1) • s • distU m (s - 2) + -((m : ℂ) - 1) • distU m (s - 2) ∧
    (s * (s - 1)) • distU m (s - 2) + ((m : ℂ) - 1) • s • distU m (s - 2) + 0 ∈ signumLapD
    (distU m s) :=
  lapParts_distU hs

/-- **[Bra25, §8.9]**, `λ ∉ {−m + 1, −m − 1, …}`: `∂_r²ˢT_λ ∋ λ(λ − 1)ˢT_{λ−2}`,
`r⁻¹∂_rˢT_λ ∋ λˢT_{λ−2}`, `r⁻²Δ*ˢT_λ ∋ 0`, `r⁻²Z*ˢT_λ ∋ −(m − 1)ˢT_{λ−2}`, confirming `ΔˢT_λ`
[(100)] and `ZˢT_λ` [(21)]. -/
theorem section_8_9_lapParts_signumT {m : ℕ} {s : ℂ} (hs : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l + 1) :
    (s * (s - 1)) • signumT m (s - 2) ∈ signumPartnerSet radialSecondD (signumT m s) ∧ s • signumT m
    (s - 2) ∈ signumPartnerSet radialFirstOverRD (signumT m s) ∧ (0 : CliffordSignum m) ∈
    signumPartnerSet zStarOverR2D (signumT m s) ∧ -((m : ℂ) - 1) • signumT m (s - 2) ∈
    signumPartnerSet lapBeltramiOverR2D (signumT m s) ∧ (s * (s - 1)) • signumT m (s - 2) +
    ((m : ℂ) - 1) • s • signumT m (s - 2) + 0 ∈ sLapClass (signumT m s) ∧ sLap (signumT m s) =
    (s * (s - 1)) • signumT m (s - 2) + ((m : ℂ) - 1) • s • signumT m (s - 2) + -((m : ℂ) - 1) •
    signumT m (s - 2) :=
  lapParts_signumT hs

/-- **[Bra25, §8.9]**, `λ ∉ {−m + 2, −m, …}`: `∂_r²ˢU_λ ∋ λ(λ − 1)ˢU_{λ−2}`,
`r⁻¹∂_rˢU_λ ∋ λˢU_{λ−2}`, `r⁻²Δ*ˢU_λ ∋ −(m − 1)ˢU_{λ−2}`, `r⁻²Z*ˢU_λ ∋ 0`, confirming `ZˢU_λ` [(20)]
and `ΔˢU_λ` [(92)]. -/
theorem section_8_9_lapParts_signumU {m : ℕ} {s : ℂ} (hs : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l + 2) :
    (s * (s - 1)) • signumU m (s - 2) ∈ signumPartnerSet radialSecondD (signumU m s) ∧ s • signumU m
    (s - 2) ∈ signumPartnerSet radialFirstOverRD (signumU m s) ∧ -((m : ℂ) - 1) • signumU m (s - 2)
    ∈ signumPartnerSet zStarOverR2D (signumU m s) ∧ (0 : CliffordSignum m) ∈ signumPartnerSet
    lapBeltramiOverR2D (signumU m s) ∧ sLap (signumU m s) = (s * (s - 1)) • signumU m (s - 2) +
    ((m : ℂ) - 1) • s • signumU m (s - 2) + 0 ∧ (s * (s - 1)) • signumU m (s - 2) + ((m : ℂ) - 1) •
    s • signumU m (s - 2) + -((m : ℂ) - 1) • signumU m (s - 2) ∈ sLapClass (signumU m s) :=
  lapParts_signumU hs

/-- **[Bra25, §8.9]**, `λ = −m + 2`, for all constants `c₃`, `c₄`:
`∂_r²T_{−m+2} ∋ (m − 1)(m − 2)T_{−m} − (m − 2)a_mδ`, `r⁻¹∂_rT_{−m+2} = r⁻¹(−(m − 2)ˢT_{−m+1}) ∋ −(m
− 2)(T_{−m} + δc₃)` (through `∂_rT_{−m+2} ∋ (−m + 2)ˢT_{−m+1}`), `r⁻²Δ*T_{−m+2} ∋ 0`,
`r⁻²Z*T_{−m+2} ∋ −(m − 1)T_{−m} − (m − 1)c₄δ`. -/
theorem section_8_9_lapParts_distT_two_sub {m : ℕ} (c₃ c₄ : ComplexClifford m) :
    (((m : ℂ) - 1) * ((m : ℂ) - 2)) • distT m (-(m : ℂ)) -
    (((m : ℂ) - 2) * ((sphereArea m : ℝ) : ℂ)) • deltaD m ∈ radialSecondD (distT m (2 - m)) ∧
    (2 - (m : ℂ)) • signumT m (1 - m) ∈ radialDerivD (distT m (2 - m)) ∧ -((m : ℂ) - 2) •
    (distT m (-(m : ℂ)) + rmulD c₃ (deltaD m)) ∈ sRadialDiv ((2 - (m : ℂ)) • signumT m (1 - m)) ∧
    -((m : ℂ) - 2) • (distT m (-(m : ℂ)) + rmulD c₃ (deltaD m)) ∈ radialFirstOverRD
    (distT m (2 - m)) ∧ (0 : CliffordDist m) ∈ lapBeltramiOverR2D (distT m (2 - m)) ∧ -((m : ℂ) - 1)
    • distT m (-(m : ℂ)) - ((m : ℂ) - 1) • rmulD c₄ (deltaD m) ∈ zStarOverR2D (distT m (2 - m)) :=
  lapParts_distT_two_sub c₃ c₄

/-- **[Bra25, §8.9]**, the entanglement fixing `c₃` (for `m ≥ 3`): the values of `∂_r²T_{−m+2}`,
`r⁻¹∂_rT_{−m+2}`, `r⁻²Δ*T_{−m+2}` add up to `ΔT_{−m+2} = −(m − 2)a_mδ` if and only if `c₃ = 0`. For
`m = 2` the factor `m − 2` vanishes and `c₃` stays free. -/
theorem section_8_9_entanglement_distT_two_sub_c₃ {m : ℕ} (hm : 3 ≤ m) (c₃ : ComplexClifford m) :
    (((m : ℂ) - 1) * ((m : ℂ) - 2)) • distT m (-(m : ℂ)) -
    (((m : ℂ) - 2) * ((sphereArea m : ℝ) : ℂ)) • deltaD m + ((m : ℂ) - 1) •
    (-((m : ℂ) - 2) • (distT m (-(m : ℂ)) + rmulD c₃ (deltaD m))) + 0 = lapD (distT m (2 - m)) ↔ c₃
    = 0 :=
  entanglement_distT_two_sub_c₃ hm c₃

/-- **[Bra25, §8.9]**, the entanglement fixing `c₄` (for `m ≥ 2`): with `c₃ = 0`, the values of
`∂_r²T_{−m+2}`, `r⁻¹∂_rT_{−m+2}`, `r⁻²Z*T_{−m+2}` add up to `ZT_{−m+2} = −(m − 1)T_{−m} + a_mδ`
[(93)] if and only if `c₄ = −a_m`. -/
theorem section_8_9_entanglement_distT_two_sub_c₄ {m : ℕ} (hm : 2 ≤ m) (c₄ : ComplexClifford m) :
    (((m : ℂ) - 1) * ((m : ℂ) - 2)) • distT m (-(m : ℂ)) -
    (((m : ℂ) - 2) * ((sphereArea m : ℝ) : ℂ)) • deltaD m + ((m : ℂ) - 1) •
    (-((m : ℂ) - 2) • distT m (-(m : ℂ))) +
    (-((m : ℂ) - 1) • distT m (-(m : ℂ)) - ((m : ℂ) - 1) • rmulD c₄ (deltaD m)) = -((m : ℂ) - 1) •
    distT m (-(m : ℂ)) + ((sphereArea m : ℝ) : ℂ) • deltaD m ↔ c₄ = -((sphereArea m : ℝ) : ℂ) •
    (1 : ComplexClifford m) :=
  entanglement_distT_two_sub_c₄ hm c₄

/-- **[Bra25, §8.9]**, `λ = −m + 2` with `c₃ = 0`, `c₄ = −a_m`:
`∂_r²T_{−m+2} ∋ (m − 1)(m − 2)T_{−m} − (m − 2)a_mδ`, `r⁻¹∂_rT_{−m+2} ∋ −(m − 2)T_{−m}`,
`r⁻²Δ*T_{−m+2} ∋ 0`, `r⁻²Z*T_{−m+2} ∋ −(m − 1)T_{−m} + (m − 1)a_mδ`, confirming
`ΔT_{−m+2} = −(m − 2)a_mδ` [(19)] and `ZT_{−m+2} ∋ −(m − 1)T_{−m} + a_mδ` [(93)]. -/
theorem section_8_9_lapParts_distT_two_sub_fixed {m : ℕ} (hm : 0 < m) :
    (((m : ℂ) - 1) * ((m : ℂ) - 2)) • distT m (-(m : ℂ)) -
    (((m : ℂ) - 2) * ((sphereArea m : ℝ) : ℂ)) • deltaD m ∈ radialSecondD (distT m (2 - m)) ∧
    -((m : ℂ) - 2) • distT m (-(m : ℂ)) ∈ radialFirstOverRD (distT m (2 - m)) ∧ (0 : CliffordDist m)
    ∈ lapBeltramiOverR2D (distT m (2 - m)) ∧ -((m : ℂ) - 1) • distT m (-(m : ℂ)) +
    (((m : ℂ) - 1) * ((sphereArea m : ℝ) : ℂ)) • deltaD m ∈ zStarOverR2D (distT m (2 - m)) ∧ lapD
    (distT m (2 - m)) = (((m : ℂ) - 1) * ((m : ℂ) - 2)) • distT m (-(m : ℂ)) -
    (((m : ℂ) - 2) * ((sphereArea m : ℝ) : ℂ)) • deltaD m + ((m : ℂ) - 1) •
    (-((m : ℂ) - 2) • distT m (-(m : ℂ))) + 0 ∧ (((m : ℂ) - 1) * ((m : ℂ) - 2)) • distT m (-(m : ℂ))
    - (((m : ℂ) - 2) * ((sphereArea m : ℝ) : ℂ)) • deltaD m + ((m : ℂ) - 1) •
    (-((m : ℂ) - 2) • distT m (-(m : ℂ))) +
    (-((m : ℂ) - 1) • distT m (-(m : ℂ)) + (((m : ℂ) - 1) * ((sphereArea m : ℝ) : ℂ)) • deltaD m) ∈
    signumLapD (distT m (2 - m)) :=
  lapParts_distT_two_sub_fixed hm

/-- **[Bra25, §8.9]**, `λ = −m + 1`: `∂_r²U_{−m+1} ∋ m(m − 1)U_{−m−1} + (2m − 1)/m a_m∂δ`,
`r⁻¹∂_rU_{−m+1} ∋ −(m − 1)U_{−m−1} − (1/m)a_m∂δ`, `r⁻²Δ*U_{−m+1} ∋ −(m − 1)U_{−m−1}`,
`r⁻²Z*U_{−m+1} ∋ 0`, confirming `ΔU_{−m+1} = a_m∂δ` [(18)] and `ZU_{−m+1} ∋ (m − 1)U_{−m−1} + a_m∂δ`
[(101)]. -/
theorem section_8_9_lapParts_distU_one_sub {m : ℕ} (hm : 0 < m) : (((m : ℂ)) * ((m : ℂ) - 1)) •
    distU m (-(m : ℂ) - 1) + (((2 * m - 1) / m * sphereArea m : ℝ) : ℂ) • diracDeltaPow m 1 ∈
    radialSecondD (distU m (1 - m)) ∧ -((m : ℂ) - 1) • distU m (-(m : ℂ) - 1) -
    ((sphereArea m / m : ℝ) : ℂ) • diracDeltaPow m 1 ∈ radialFirstOverRD (distU m (1 - m)) ∧
    -((m : ℂ) - 1) • distU m (-(m : ℂ) - 1) ∈ lapBeltramiOverR2D (distU m (1 - m)) ∧
    (0 : CliffordDist m) ∈ zStarOverR2D (distU m (1 - m)) ∧ lapD (distU m (1 - m)) =
    (((m : ℂ)) * ((m : ℂ) - 1)) • distU m (-(m : ℂ) - 1) +
    (((2 * m - 1) / m * sphereArea m : ℝ) : ℂ) • diracDeltaPow m 1 + ((m : ℂ) - 1) •
    (-((m : ℂ) - 1) • distU m (-(m : ℂ) - 1) - ((sphereArea m / m : ℝ) : ℂ) • diracDeltaPow m 1) +
    -((m : ℂ) - 1) • distU m (-(m : ℂ) - 1) ∧ (((m : ℂ)) * ((m : ℂ) - 1)) • distU m (-(m : ℂ) - 1) +
    (((2 * m - 1) / m * sphereArea m : ℝ) : ℂ) • diracDeltaPow m 1 + ((m : ℂ) - 1) •
    (-((m : ℂ) - 1) • distU m (-(m : ℂ) - 1) - ((sphereArea m / m : ℝ) : ℂ) • diracDeltaPow m 1) + 0
    ∈ signumLapD (distU m (1 - m)) :=
  lapParts_distU_one_sub hm

/-- **[Bra25, §8.9]**, `λ = −m + 2` on `ˢU` (the source prints `r⁻²Z*U_{−m+2}` for
`r⁻²Z*ˢU_{−m+2}`): `∂_r²ˢU_{−m+2} ∋ (m − 1)(m − 2)ˢU_{−m} − (m − 2)a_mωδ`,
`r⁻¹∂_rˢU_{−m+2} ∋ −(m − 2)ˢU_{−m}`, `r⁻²Z*ˢU_{−m+2} ∋ 0`,
`r⁻²Δ*ˢU_{−m+2} ∋ −(m − 1)ˢU_{−m} + (m − 1)a_mωδ`, confirming `ZˢU_{−m+2} = −(m − 2)a_mωδ` [(26)]
and `ΔˢU_{−m+2} ∋ −(m − 1)ˢU_{−m} + a_mωδ` [(94)]. -/
theorem section_8_9_lapParts_signumU_two_sub {m : ℕ} (hm : 0 < m) : (((m : ℂ) - 1) * ((m : ℂ) - 2))
    • signumU m (-(m : ℂ)) - (((m : ℂ) - 2) * ((sphereArea m : ℝ) : ℂ)) • omegaD (deltaD m) ∈
    signumPartnerSet radialSecondD (signumU m (2 - m)) ∧ -((m : ℂ) - 2) • signumU m (-(m : ℂ)) ∈
    signumPartnerSet radialFirstOverRD (signumU m (2 - m)) ∧ (0 : CliffordSignum m) ∈
    signumPartnerSet lapBeltramiOverR2D (signumU m (2 - m)) ∧ -((m : ℂ) - 1) • signumU m (-(m : ℂ))
    + (((m : ℂ) - 1) * ((sphereArea m : ℝ) : ℂ)) • omegaD (deltaD m) ∈ signumPartnerSet zStarOverR2D
    (signumU m (2 - m)) ∧ sLap (signumU m (2 - m)) = (((m : ℂ) - 1) * ((m : ℂ) - 2)) • signumU m
    (-(m : ℂ)) - (((m : ℂ) - 2) * ((sphereArea m : ℝ) : ℂ)) • omegaD (deltaD m) + ((m : ℂ) - 1) •
    (-((m : ℂ) - 2) • signumU m (-(m : ℂ))) + 0 ∧ (((m : ℂ) - 1) * ((m : ℂ) - 2)) • signumU m
    (-(m : ℂ)) - (((m : ℂ) - 2) * ((sphereArea m : ℝ) : ℂ)) • omegaD (deltaD m) + ((m : ℂ) - 1) •
    (-((m : ℂ) - 2) • signumU m (-(m : ℂ))) +
    (-((m : ℂ) - 1) • signumU m (-(m : ℂ)) + (((m : ℂ) - 1) * ((sphereArea m : ℝ) : ℂ)) • omegaD
    (deltaD m)) ∈ sLapClass (signumU m (2 - m)) :=
  lapParts_signumU_two_sub hm

/-- **[Bra25, §8.9]**, `λ = −m + 1` on `ˢT`:
`∂_r²ˢT_{−m+1} ∋ m(m − 1)ˢT_{−m−1} − (2m − 1)/m a_mω∂δ`,
`r⁻¹∂_rˢT_{−m+1} ∋ −(m − 1)ˢT_{−m−1} + (1/m)a_mω∂δ`, `r⁻²Z*ˢT_{−m+1} ∋ −(m − 1)ˢT_{−m−1}`,
`r⁻²Δ*ˢT_{−m+1} ∋ 0`, confirming `ZˢT_{−m+1} = −a_mω∂δ` [(25)] and
`ΔˢT_{−m+1} ∋ (m − 1)ˢT_{−m−1} − a_mω∂δ` [(102)]. -/
theorem section_8_9_lapParts_signumT_one_sub {m : ℕ} (hm : 0 < m) : (((m : ℂ)) * ((m : ℂ) - 1)) •
    signumT m (-(m : ℂ) - 1) - (((2 * m - 1) / m * sphereArea m : ℝ) : ℂ) • omegaD
    (diracDeltaPow m 1) ∈ signumPartnerSet radialSecondD (signumT m (1 - m)) ∧ -((m : ℂ) - 1) •
    signumT m (-(m : ℂ) - 1) + ((sphereArea m / m : ℝ) : ℂ) • omegaD (diracDeltaPow m 1) ∈
    signumPartnerSet radialFirstOverRD (signumT m (1 - m)) ∧ -((m : ℂ) - 1) • signumT m
    (-(m : ℂ) - 1) ∈ signumPartnerSet lapBeltramiOverR2D (signumT m (1 - m)) ∧
    (0 : CliffordSignum m) ∈ signumPartnerSet zStarOverR2D (signumT m (1 - m)) ∧ sLap
    (signumT m (1 - m)) = (((m : ℂ)) * ((m : ℂ) - 1)) • signumT m (-(m : ℂ) - 1) -
    (((2 * m - 1) / m * sphereArea m : ℝ) : ℂ) • omegaD (diracDeltaPow m 1) + ((m : ℂ) - 1) •
    (-((m : ℂ) - 1) • signumT m (-(m : ℂ) - 1) + ((sphereArea m / m : ℝ) : ℂ) • omegaD
    (diracDeltaPow m 1)) + -((m : ℂ) - 1) • signumT m (-(m : ℂ) - 1) ∧ (((m : ℂ)) * ((m : ℂ) - 1)) •
    signumT m (-(m : ℂ) - 1) - (((2 * m - 1) / m * sphereArea m : ℝ) : ℂ) • omegaD
    (diracDeltaPow m 1) + ((m : ℂ) - 1) •
    (-((m : ℂ) - 1) • signumT m (-(m : ℂ) - 1) + ((sphereArea m / m : ℝ) : ℂ) • omegaD
    (diracDeltaPow m 1)) + 0 ∈ sLapClass (signumT m (1 - m)) :=
  lapParts_signumT_one_sub hm

/-- **[Bra25, §8.9]**, `λ = −m`: `∂_r²T_{−m} ∋ m(m + 1)T_{−m−2} + (2m + 1)/(2m) a_m∂²δ`,
`r⁻¹∂_rT_{−m} ∋ −mT_{−m−2} − 1/(2m) a_m∂²δ`, `r⁻²Δ*T_{−m} ∋ 0`, `r⁻²Z*T_{−m} ∋ −(m − 1)T_{−m−2}`,
confirming `ΔT_{−m} = 2mT_{−m−2} + (m + 2)/(2m) a_m∂²δ` [(15) at `l = 0`] and
`ZT_{−m} ∋ (m + 1)T_{−m−2} + (m + 2)/(2m) a_m∂²δ` [(95)]. -/
theorem section_8_9_lapParts_distT_neg {m : ℕ} (hm : 0 < m) : ((m : ℂ) * (m + 1)) • distT m
    (-(m : ℂ) - 2) + (((2 * m + 1) / (2 * m) * sphereArea m : ℝ) : ℂ) • diracDeltaPow m 2 ∈
    radialSecondD (distT m (-(m : ℂ))) ∧ -(m : ℂ) • distT m (-(m : ℂ) - 2) -
    ((sphereArea m / (2 * m) : ℝ) : ℂ) • diracDeltaPow m 2 ∈ radialFirstOverRD (distT m (-(m : ℂ)))
    ∧ (0 : CliffordDist m) ∈ lapBeltramiOverR2D (distT m (-(m : ℂ))) ∧ -((m : ℂ) - 1) • distT m
    (-(m : ℂ) - 2) ∈ zStarOverR2D (distT m (-(m : ℂ))) ∧ lapD (distT m (-(m : ℂ))) =
    ((m : ℂ) * (m + 1)) • distT m (-(m : ℂ) - 2) + (((2 * m + 1) / (2 * m) * sphereArea m : ℝ) : ℂ)
    • diracDeltaPow m 2 + ((m : ℂ) - 1) •
    (-(m : ℂ) • distT m (-(m : ℂ) - 2) - ((sphereArea m / (2 * m) : ℝ) : ℂ) • diracDeltaPow m 2) + 0
    ∧ ((m : ℂ) * (m + 1)) • distT m (-(m : ℂ) - 2) +
    (((2 * m + 1) / (2 * m) * sphereArea m : ℝ) : ℂ) • diracDeltaPow m 2 + ((m : ℂ) - 1) •
    (-(m : ℂ) • distT m (-(m : ℂ) - 2) - ((sphereArea m / (2 * m) : ℝ) : ℂ) • diracDeltaPow m 2) +
    -((m : ℂ) - 1) • distT m (-(m : ℂ) - 2) ∈ signumLapD (distT m (-(m : ℂ))) :=
  lapParts_distT_neg hm

/-- **[Bra25, §8.9]**, `λ = −m` on `ˢU` (the source prints `r⁻²Z*U_{−m}` for `r⁻²Z*ˢU_{−m}`):
`∂_r²ˢU_{−m} ∋ m(m + 1)ˢU_{−m−2} + (2m + 1)/(2m) a_mω∂²δ`,
`r⁻¹∂_rˢU_{−m} ∋ −mˢU_{−m−2} − 1/(2m) a_mω∂²δ`, `r⁻²Z*ˢU_{−m} ∋ 0`, `r⁻²Δ*ˢU_{−m} ∋ −(m − 1)ˢU_{−m−2}`. -/
theorem section_8_9_lapParts_signumU_neg {m : ℕ} (hm : 0 < m) : ((m : ℂ) * (m + 1)) • signumU m
    (-(m : ℂ) - 2) + (((2 * m + 1) / (2 * m) * sphereArea m : ℝ) : ℂ) • omegaD (diracDeltaPow m 2) ∈
    signumPartnerSet radialSecondD (signumU m (-(m : ℂ))) ∧ -(m : ℂ) • signumU m (-(m : ℂ) - 2) -
    ((sphereArea m / (2 * m) : ℝ) : ℂ) • omegaD (diracDeltaPow m 2) ∈ signumPartnerSet
    radialFirstOverRD (signumU m (-(m : ℂ))) ∧ (0 : CliffordSignum m) ∈ signumPartnerSet
    lapBeltramiOverR2D (signumU m (-(m : ℂ))) ∧ -((m : ℂ) - 1) • signumU m (-(m : ℂ) - 2) ∈
    signumPartnerSet zStarOverR2D (signumU m (-(m : ℂ))) :=
  lapParts_signumU_neg hm

/-- **[Bra25, §8.9]**, `λ = −m − 2l`: `∂_r²T_{−m−2l} ∋ (m + 2l)(m + 2l + 1)T_{−m−2l−2} + (−1)ˡ(m +
2l + 2)(2m + 4l + 1)/C(m, l + 1) a_m∂^{2l+2}δ`, `r⁻¹∂_rT_{−m−2l} ∋ −(m + 2l)T_{−m−2l−2} +
(−1)^{l+1}(m + 2l + 2)/C(m, l + 1) a_m∂^{2l+2}δ`, `r⁻²Δ*T_{−m−2l} ∋ 0`,
`r⁻²Z*T_{−m−2l} ∋ −(m − 1)T_{−m−2l−2}`, confirming (15) and (97). -/
theorem section_8_9_lapParts_distT_exceptional {m : ℕ} (hm : 0 < m) (l : ℕ) :
    (let A : CliffordDist m :=
       (((m : ℂ) + 2 * l) * ((m : ℂ) + 2 * l + 1)) • distT m (-(m : ℂ) - 2 * l - 2) +
         (((-1) ^ l * (m + 2 * l + 2) * (2 * m + 4 * l + 1) * sphereArea m /
           cmlCoeff m (l + 1) : ℝ) : ℂ) • diracDeltaPow m (2 * l + 2)
     let B : CliffordDist m := -((m : ℂ) + 2 * l) • distT m (-(m : ℂ) - 2 * l - 2) +
       (((-1) ^ (l + 1) * (m + 2 * l + 2) * sphereArea m / cmlCoeff m (l + 1) : ℝ) : ℂ) •
         diracDeltaPow m (2 * l + 2)
     A ∈ radialSecondD (distT m (-(m : ℂ) - 2 * l)) ∧
       B ∈ radialFirstOverRD (distT m (-(m : ℂ) - 2 * l)) ∧
       (0 : CliffordDist m) ∈ lapBeltramiOverR2D (distT m (-(m : ℂ) - 2 * l)) ∧
       -((m : ℂ) - 1) • distT m (-(m : ℂ) - 2 * l - 2) ∈
         zStarOverR2D (distT m (-(m : ℂ) - 2 * l)) ∧
       lapD (distT m (-(m : ℂ) - 2 * l)) = A + ((m : ℂ) - 1) • B + 0 ∧
       A + ((m : ℂ) - 1) • B + -((m : ℂ) - 1) • distT m (-(m : ℂ) - 2 * l - 2) ∈
         signumLapD (distT m (-(m : ℂ) - 2 * l))) :=
  lapParts_distT_exceptional hm l

/-- **[Bra25, §8.9]**, `λ = −m − 2ℓ + 1` at `ℓ = l + 1` (the source prints `U_{−m+2ℓ−1}` for
`U_{−m−2ℓ−1}` in `r⁻²Δ*`): `∂_r²U_{−m−2l−1} ∋ (m + 2l + 2)(m + 2l + 1)U_{−m−2l−3} + (−1)^{l+1}(2m +
4l + 3)/C(m, l + 1) a_m∂^{2l+3}δ`, `r⁻¹∂_rU_{−m−2l−1} ∋ −(m + 2l + 1)U_{−m−2l−3} + (−1)ˡ/C(m, l + 1)
a_m∂^{2l+3}δ`, `r⁻²Δ*U_{−m−2l−1} ∋ −(m − 1)U_{−m−2l−3}`, `r⁻²Z*U_{−m−2l−1} ∋ 0`, confirming (16) and
(103). -/
theorem section_8_9_lapParts_distU_exceptional {m : ℕ} (hm : 0 < m) (l : ℕ) :
    (let A : CliffordDist m :=
       (((m : ℂ) + 2 * l + 2) * ((m : ℂ) + 2 * l + 1)) • distU m (-(m : ℂ) - 2 * l - 3) +
         (((-1) ^ (l + 1) * (2 * m + 4 * l + 3) * sphereArea m / cmlCoeff m (l + 1) : ℝ) : ℂ) •
           diracDeltaPow m (2 * l + 3)
     let B : CliffordDist m := -((m : ℂ) + 2 * l + 1) • distU m (-(m : ℂ) - 2 * l - 3) +
       (((-1) ^ l * sphereArea m / cmlCoeff m (l + 1) : ℝ) : ℂ) • diracDeltaPow m (2 * l + 3)
     A ∈ radialSecondD (distU m (-(m : ℂ) - 2 * l - 1)) ∧
       B ∈ radialFirstOverRD (distU m (-(m : ℂ) - 2 * l - 1)) ∧
       -((m : ℂ) - 1) • distU m (-(m : ℂ) - 2 * l - 3) ∈
         lapBeltramiOverR2D (distU m (-(m : ℂ) - 2 * l - 1)) ∧
       (0 : CliffordDist m) ∈ zStarOverR2D (distU m (-(m : ℂ) - 2 * l - 1)) ∧
       lapD (distU m (-(m : ℂ) - 2 * l - 1)) =
         A + ((m : ℂ) - 1) • B + -((m : ℂ) - 1) • distU m (-(m : ℂ) - 2 * l - 3) ∧
       A + ((m : ℂ) - 1) • B + 0 ∈ signumLapD (distU m (-(m : ℂ) - 2 * l - 1))) :=
  lapParts_distU_exceptional hm l

/-- **[Bra25, §8.9]**, `λ = −m − 2l` on `ˢU`: `∂_r²ˢU_{−m−2l} ∋ (m + 2l)(m + 2l + 1)ˢU_{−m−2l−2} +
(−1)ˡ(m + 2l + 2)(2m + 4l + 1)/C(m, l + 1) a_mω∂^{2l+2}δ`, `r⁻¹∂_rˢU_{−m−2l} ∋ −(m + 2l)ˢU_{−m−2l−2}
+ (−1)^{l+1}(m + 2l + 2)/C(m, l + 1) a_mω∂^{2l+2}δ`, `r⁻²Z*ˢU_{−m−2l} ∋ 0`,
`r⁻²Δ*ˢU_{−m−2l} ∋ −(m − 1)ˢU_{−m−2l−2}`. -/
theorem section_8_9_lapParts_signumU_exceptional {m : ℕ} (hm : 0 < m) (l : ℕ) :
    (((m : ℂ) + 2 * l) * ((m : ℂ) + 2 * l + 1)) • signumU m (-(m : ℂ) - 2 * l - 2) +
    (((-1) ^ l * (m + 2 * l + 2) * (2 * m + 4 * l + 1) * sphereArea m / cmlCoeff m (l + 1) : ℝ) : ℂ)
    • omegaD (diracDeltaPow m (2 * l + 2)) ∈ signumPartnerSet radialSecondD
    (signumU m (-(m : ℂ) - 2 * l)) ∧ -((m : ℂ) + 2 * l) • signumU m (-(m : ℂ) - 2 * l - 2) +
    (((-1) ^ (l + 1) * (m + 2 * l + 2) * sphereArea m / cmlCoeff m (l + 1) : ℝ) : ℂ) • omegaD
    (diracDeltaPow m (2 * l + 2)) ∈ signumPartnerSet radialFirstOverRD
    (signumU m (-(m : ℂ) - 2 * l)) ∧ (0 : CliffordSignum m) ∈ signumPartnerSet lapBeltramiOverR2D
    (signumU m (-(m : ℂ) - 2 * l)) ∧ -((m : ℂ) - 1) • signumU m (-(m : ℂ) - 2 * l - 2) ∈
    signumPartnerSet zStarOverR2D (signumU m (-(m : ℂ) - 2 * l)) :=
  lapParts_signumU_exceptional hm l

/-- **[Bra25, §8.9]**, `λ = −m − 2ℓ + 1` on `ˢT` at `ℓ = l + 1` (the source prints `ˢT_{−m+2ℓ−1}`
for `ˢT_{−m−2ℓ−1}` in `r⁻²Z*`): `∂_r²ˢT_{−m−2l−1} ∋ (m + 2l + 2)(m + 2l + 1)ˢT_{−m−2l−3} +
(−1)^{l+2}(2m + 4l + 3)/C(m, l + 1) a_mω∂^{2l+3}δ`, `r⁻¹∂_rˢT_{−m−2l−1} ∋ −(m + 2l + 1)ˢT_{−m−2l−3}
+ (−1)^{l+1}/C(m, l + 1) a_mω∂^{2l+3}δ`, `r⁻²Δ*ˢT_{−m−2l−1} ∋ 0`,
`r⁻²Z*ˢT_{−m−2l−1} ∋ −(m − 1)ˢT_{−m−2l−3}`. -/
theorem section_8_9_lapParts_signumT_exceptional {m : ℕ} (hm : 0 < m) (l : ℕ) :
    (((m : ℂ) + 2 * l + 2) * ((m : ℂ) + 2 * l + 1)) • signumT m (-(m : ℂ) - 2 * l - 3) +
    (((-1) ^ (l + 2) * (2 * m + 4 * l + 3) * sphereArea m / cmlCoeff m (l + 1) : ℝ) : ℂ) • omegaD
    (diracDeltaPow m (2 * l + 3)) ∈ signumPartnerSet radialSecondD
    (signumT m (-(m : ℂ) - 2 * l - 1)) ∧ -((m : ℂ) + 2 * l + 1) • signumT m (-(m : ℂ) - 2 * l - 3) +
    (((-1) ^ (l + 1) * sphereArea m / cmlCoeff m (l + 1) : ℝ) : ℂ) • omegaD
    (diracDeltaPow m (2 * l + 3)) ∈ signumPartnerSet radialFirstOverRD
    (signumT m (-(m : ℂ) - 2 * l - 1)) ∧ (0 : CliffordSignum m) ∈ signumPartnerSet zStarOverR2D
    (signumT m (-(m : ℂ) - 2 * l - 1)) ∧ -((m : ℂ) - 1) • signumT m (-(m : ℂ) - 2 * l - 3) ∈
    signumPartnerSet lapBeltramiOverR2D (signumT m (-(m : ℂ) - 2 * l - 1)) :=
  lapParts_signumT_exceptional hm l

/-- **[Bra25, Remark 8, p. 41]**, the direct proof of (90): `⟨ωφ, ∂ˢT_{−m+1}⟩ = (m − 1)⟨r⁻¹φ, ˢT_{−m+1}⟩ −
⟨ω∂φ, ˢT_{−m+1}⟩`, where the first term is `(m − 1)⟨φ, x⁻¹U_{−m+1}⟩ = (m − 1)⟨φ, T_{−m}⟩` and the
second `⟨φ, ∂U_{−m+1}⟩ = −a_m⟨φ, δ⟩`; together `⟨ωφ, −(m − 1)ˢU_{−m} + a_mωδ⟩`, a value of
`∂ˢT_{−m+1}`. -/
theorem remark_8 {m : ℕ} (hm : 0 < m) : distT m (-(m : ℂ)) ∈ divX (distU m (1 - m)) ∧
    (∀ φ : 𝓓(euclideanOpens m, ℝ), sRadialDiracTOneSub m φ = ((m : ℂ) - 1) • distT m (-(m : ℂ)) φ +
    diracD (distU m (1 - m)) φ) ∧ sRadialDiracTOneSub m ∈ sDiracClass (signumT m (1 - m)) :=
  sRadialDiracTOneSub_apply_mem_sDiracClass hm

/-! ### §9: cartesian derivatives of `T_λ` and `U_λ` (p. 42) -/

/-- **[Bra25, §9]**: `Σⱼ dⱼ² = Z` on signumdistributions: `Σⱼ dⱼ²ˢU = (ΔˢU^∧)^∨`. -/
theorem section_9_sum_sq {m : ℕ} (S : CliffordSignum m) : ∑ j, sCoordDeriv j (sCoordDeriv j S) =
    sLap S :=
  sum_sCoordDeriv_sq S

/-- **[Bra25, §9]**: the correct form: `Z* − Δ* = 2Γ − (m − 1)`, so that
`Σⱼ dⱼ² = Z = Δ + (1/r²)(2Γ − (m − 1))`. -/
theorem section_9 {m : ℕ} (T : CliffordDist m) : zStarD T - lapBeltramiD T = (2 : ℂ) • gammaD T -
    ((m : ℂ) - 1) • T :=
  zStarD_sub_lapBeltramiD T

/-! ### §9.1: first order partial derivatives of `T_λ` (pp. 43–45) -/

/-- **[Bra25, §9.1]**: **`∂ⱼT_λ = λxⱼT_{λ−2}`** for `λ ∉ {−m, −m − 2, …}`. -/
theorem section_9_1 {m : ℕ} {s : ℂ} (hs : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l) (j : Fin m) : coordDerivD j
    (distT m s) = s • coordMulD j (distT m (s - 2)) :=
  coordDerivD_distT hs j

/-- **[Bra25, §9.1]**: **`∂ⱼT_{−m−2l} = −(m + 2l)xⱼT_{−m−2l−2} − a_m/C(m, l) ∂ⱼΔˡδ`**. -/
theorem section_9_1_coordDerivD_distT_exceptional {m : ℕ} (hm : 0 < m) (l : ℕ) (j : Fin m) :
    coordDerivD j (distT m (-(m : ℂ) - 2 * l)) = -((m : ℂ) + 2 * l) • coordMulD j
    (distT m (-(m : ℂ) - 2 * l - 2)) - ((sphereArea m / cmlCoeff m l : ℝ) : ℂ) • coordDerivD j
    (lapD^[l] (deltaD m)) :=
  coordDerivD_distT_exceptional hm l j

/-- **[Bra25, §9.1], `ℓ = 0`**: `∂ⱼT_{−m} = −m xⱼT_{−m−2} − (1/m)a_m ∂ⱼδ`. -/
theorem section_9_1_coordDerivD_distT_neg {m : ℕ} (hm : 0 < m) (j : Fin m) : coordDerivD j
    (distT m (-(m : ℂ))) = -(m : ℂ) • coordMulD j (distT m (-(m : ℂ) - 2)) -
    ((sphereArea m / m : ℝ) : ℂ) • coordDerivD j (deltaD m) :=
  coordDerivD_distT_neg hm j

/-- **[Bra25, §9.1]**, the verification of (9):
`∂T_{−m−2ℓ} = −(m + 2ℓ)xT_{−m−2ℓ−2} − a_m/C(m, ℓ) ∂Δˡδ`, where `x T_{−m−2ℓ−2} = U_{−m−2ℓ−1}` and
`∂Δˡδ = (−1)ˡ∂^{2ℓ+1}δ` (`omegaD_diracD_lapD_iterate_deltaD`). -/
theorem section_9_1_diracD_distT_exceptional_eq {m : ℕ} (hm : 0 < m) (l : ℕ) : diracD
    (distT m (-(m : ℂ) - 2 * l)) = -((m : ℂ) + 2 * l) • vecMulD (distT m (-(m : ℂ) - 2 * l - 2)) -
    ((sphereArea m / cmlCoeff m l : ℝ) : ℂ) • diracD (lapD^[l] (deltaD m)) :=
  diracD_distT_exceptional_eq hm l

/-- **[Bra25, §9.1]**: `dⱼˢU_λ = λxⱼˢU_{λ−2}` for `λ ∉ {−m, −m − 2, …}`. -/
theorem section_9_1_sCoordDeriv_signumU {m : ℕ} {s : ℂ} (hs : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l)
    (j : Fin m) : sCoordDeriv j (signumU m s) = s • sCoordMul j (signumU m (s - 2)) :=
  sCoordDeriv_signumU hs j

/-- **[Bra25, §9.1]**: `dⱼZˡ(ωδ) = ω∂ⱼΔˡδ`. -/
theorem section_9_1_sCoordDeriv_sLap_iterate_omegaD_deltaD {m : ℕ} (j : Fin m) (l : ℕ) : sCoordDeriv
    j (sLap^[l] (omegaD (deltaD m))) = omegaD (coordDerivD j (lapD^[l] (deltaD m))) :=
  sCoordDeriv_sLap_iterate_omegaD_deltaD j l

/-- **[Bra25, §9.1]**: `dⱼˢU_{−m−2ℓ} = −(m + 2ℓ)xⱼˢU_{−m−2ℓ−2} − a_m/C(m, ℓ) ω∂ⱼΔˡδ`. -/
theorem section_9_1_sCoordDeriv_signumU_exceptional {m : ℕ} (hm : 0 < m) (l : ℕ) (j : Fin m) :
    sCoordDeriv j (signumU m (-(m : ℂ) - 2 * l)) = -((m : ℂ) + 2 * l) • sCoordMul j
    (signumU m (-(m : ℂ) - 2 * l - 2)) - ((sphereArea m / cmlCoeff m l : ℝ) : ℂ) • omegaD
    (coordDerivD j (lapD^[l] (deltaD m))) :=
  sCoordDeriv_signumU_exceptional hm l j

/-- **[Bra25, §9.1], `ℓ = 0`**: `dⱼˢU_{−m} = −m xⱼˢU_{−m−2} − (1/m)a_m ω∂ⱼδ`. -/
theorem section_9_1_sCoordDeriv_signumU_neg {m : ℕ} (hm : 0 < m) (j : Fin m) : sCoordDeriv j
    (signumU m (-(m : ℂ))) = -(m : ℂ) • sCoordMul j (signumU m (-(m : ℂ) - 2)) -
    ((sphereArea m / m : ℝ) : ℂ) • omegaD (coordDerivD j (deltaD m)) :=
  sCoordDeriv_signumU_neg hm j

/-- **[Bra25, §9.1]**: `dⱼT_λ ∋ −U_{λ−1}eⱼ + (λ − 1)xⱼT_{λ−2}` for `λ ∉ {−m, −m − 2, …}`. -/
theorem section_9_1_dCoordD_distT {m : ℕ} {s : ℂ} (hs : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l) (j : Fin m) :
    -rmulD (cliffordE j) (distU m (s - 1)) + (s - 1) • coordMulD j (distT m (s - 2)) ∈ dCoordD j
    (distT m s) :=
  dCoordD_distT hs j

/-- **[Bra25, §9.1]**: `−U_{λ−1}eⱼ + (λ − 1)xⱼT_{λ−2} = eⱼU_{λ−1} + (λ + 1)xⱼT_{λ−2}`. -/
theorem section_9_1_dCoordD_distT_value_eq {m : ℕ} (j : Fin m) (s : ℂ) : -rmulD (cliffordE j)
    (distU m (s - 1)) + (s - 1) • coordMulD j (distT m (s - 2)) = lmulD (cliffordE j)
    (distU m (s - 1)) + (s + 1) • coordMulD j (distT m (s - 2)) :=
  dCoordD_distT_value_eq j s

/-- **[Bra25, §9.1]**: `dⱼT_{−m−2ℓ} ∋ −U_{−m−2ℓ−1}eⱼ − (m + 2ℓ + 1)xⱼT_{−m−2ℓ−2} − a_m/C(m, ℓ)
∂ⱼΔˡδ`. -/
theorem section_9_1_dCoordD_distT_exceptional {m : ℕ} (hm : 0 < m) (l : ℕ) (j : Fin m) : -rmulD
    (cliffordE j) (distU m (-(m : ℂ) - 2 * l - 1)) - ((m : ℂ) + 2 * l + 1) • coordMulD j
    (distT m (-(m : ℂ) - 2 * l - 2)) - ((sphereArea m / cmlCoeff m l : ℝ) : ℂ) • coordDerivD j
    (lapD^[l] (deltaD m)) ∈ dCoordD j (distT m (-(m : ℂ) - 2 * l)) :=
  dCoordD_distT_exceptional hm l j

/-- **[Bra25, §9.1], `ℓ = 0`**: `dⱼT_{−m} ∋ −U_{−m−1}eⱼ − (m + 1)xⱼT_{−m−2} − (1/m)a_m∂ⱼδ`. -/
theorem section_9_1_dCoordD_distT_neg {m : ℕ} (hm : 0 < m) (j : Fin m) : -rmulD (cliffordE j)
    (distU m (-(m : ℂ) - 1)) - ((m : ℂ) + 1) • coordMulD j (distT m (-(m : ℂ) - 2)) -
    ((sphereArea m / m : ℝ) : ℂ) • coordDerivD j (deltaD m) ∈ dCoordD j (distT m (-(m : ℂ))) :=
  dCoordD_distT_neg hm j

/-- **[Bra25, §9.1]**: `∂ⱼˢU_λ ∋ ˢT_{λ−1}eⱼ + (λ − 1)xⱼˢU_{λ−2}` for `λ ∉ {−m, −m − 2, …}`. -/
theorem section_9_1_mem_sCoordDerivClass_signumU {m : ℕ} {s : ℂ}
    (hs : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l) (j : Fin m) : sRmulD (cliffordE j) (signumT m (s - 1)) +
    (s - 1) • sCoordMul j (signumU m (s - 2)) ∈ sCoordDerivClass j (signumU m s) :=
  mem_sCoordDerivClass_signumU hs j

/-- **[Bra25, §9.1]**: `∂ⱼˢU_{−m−2ℓ} ∋ ˢT_{−m−2ℓ−1}eⱼ − (m + 2ℓ + 1)xⱼˢU_{−m−2ℓ−2} − a_m/C(m, ℓ)
ω∂ⱼΔˡδ`. -/
theorem section_9_1_mem_sCoordDerivClass_signumU_exceptional {m : ℕ} (hm : 0 < m) (l : ℕ)
    (j : Fin m) : sRmulD (cliffordE j) (signumT m (-(m : ℂ) - 2 * l - 1)) - ((m : ℂ) + 2 * l + 1) •
    sCoordMul j (signumU m (-(m : ℂ) - 2 * l - 2)) - ((sphereArea m / cmlCoeff m l : ℝ) : ℂ) •
    omegaD (coordDerivD j (lapD^[l] (deltaD m))) ∈ sCoordDerivClass j
    (signumU m (-(m : ℂ) - 2 * l)) :=
  mem_sCoordDerivClass_signumU_exceptional hm l j

/-- **[Bra25, §9.1], `ℓ = 0`**: `∂ⱼˢU_{−m} ∋ ˢT_{−m−1}eⱼ − (m + 1)xⱼˢU_{−m−2} − (1/m)a_m ω∂ⱼδ`. -/
theorem section_9_1_mem_sCoordDerivClass_signumU_neg {m : ℕ} (hm : 0 < m) (j : Fin m) : sRmulD
    (cliffordE j) (signumT m (-(m : ℂ) - 1)) - ((m : ℂ) + 1) • sCoordMul j
    (signumU m (-(m : ℂ) - 2)) - ((sphereArea m / m : ℝ) : ℂ) • omegaD (coordDerivD j (deltaD m)) ∈
    sCoordDerivClass j (signumU m (-(m : ℂ))) :=
  mem_sCoordDerivClass_signumU_neg hm j

/-- **[Bra25, §9.1]**: `∂Δˡδ = (−1)ˡ∂^{2l+1}δ`, so that, `Δˡδ` being radial,
`Σⱼ eⱼω∂ⱼΔˡδ = ω∂Δˡδ = (−1)ˡω∂^{2l+1}δ`. -/
theorem section_9_1_omegaD_diracD_lapD_iterate_deltaD {m : ℕ} (l : ℕ) : omegaD
    (diracD (lapD^[l] (deltaD m))) = ((-1 : ℂ) ^ l) • omegaD (diracDeltaPow m (2 * l + 1)) :=
  omegaD_diracD_lapD_iterate_deltaD l

/-! ### §9.2: first order partial derivatives of `U_λ` (pp. 45–47) -/

/-- **[Bra25, §9.2]**: `∂ⱼU_λ = T_{λ−1}eⱼ + (λ − 1)xⱼU_{λ−2}` for `λ ∉ {−m + 1, −m − 1, …}`. -/
theorem section_9_2 {m : ℕ} {s : ℂ} (hs : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l + 1) (j : Fin m) :
    coordDerivD j (distU m s) = rmulD (cliffordE j) (distT m (s - 1)) + (s - 1) • coordMulD j
    (distU m (s - 2)) :=
  coordDerivD_distU hs j

/-- **[Bra25, §9.2]**: `∂ⱼU_{−m−2ℓ+1} = T_{−m−2ℓ}eⱼ − (m + 2ℓ)xⱼU_{−m−2ℓ−1} + (−1)^{ℓ−1} a_m/C(m,
ℓ) xⱼ∂^{2ℓ+1}δ`, `(−1)^{ℓ−1} = (−1)^{ℓ+1}`; for `ℓ = 0` the case `λ = −m + 1`
(`coordDerivD_distU_one_sub`). -/
theorem section_9_2_coordDerivD_distU_exceptional {m : ℕ} (hm : 0 < m) (l : ℕ) (j : Fin m) :
    coordDerivD j (distU m (-(m : ℂ) - 2 * l + 1)) = rmulD (cliffordE j)
    (distT m (-(m : ℂ) - 2 * l)) - ((m : ℂ) + 2 * l) • coordMulD j (distU m (-(m : ℂ) - 2 * l - 1))
    + (((-1) ^ (l + 1) * sphereArea m / cmlCoeff m l : ℝ) : ℂ) • coordMulD j
    (diracDeltaPow m (2 * l + 1)) :=
  coordDerivD_distU_exceptional hm l j

/-- **[Bra25, §9.2]**: `∂ⱼU_{−m+1} = T_{−m}eⱼ − m xⱼU_{−m−1} + (1/m)a_m δeⱼ`. -/
theorem section_9_2_coordDerivD_distU_one_sub {m : ℕ} (hm : 0 < m) (j : Fin m) : coordDerivD j
    (distU m (1 - m)) = rmulD (cliffordE j) (distT m (-(m : ℂ))) - (m : ℂ) • coordMulD j
    (distU m (-(m : ℂ) - 1)) + ((sphereArea m / m : ℝ) : ℂ) • rmulD (cliffordE j) (deltaD m) :=
  coordDerivD_distU_one_sub hm j

/-- **[Bra25, §9.2]**: `dⱼˢT_λ = −ˢU_{λ−1}eⱼ + (λ − 1)xⱼˢT_{λ−2}` for `λ ∉ {−m + 1, −m − 1, …}`. -/
theorem section_9_2_sCoordDeriv_signumT {m : ℕ} {s : ℂ} (hs : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l + 1)
    (j : Fin m) : sCoordDeriv j (signumT m s) = -sRmulD (cliffordE j) (signumU m (s - 1)) + (s - 1)
    • sCoordMul j (signumT m (s - 2)) :=
  sCoordDeriv_signumT hs j

/-- **[Bra25, §9.2]**: `dⱼˢT_{−m+1} = −ˢU_{−m}eⱼ − m xⱼˢT_{−m−1} + (1/m)a_m xⱼDωδ = −ˢU_{−m}eⱼ − m
xⱼˢT_{−m−1} − (1/m)a_m ωδ eⱼ`. -/
theorem section_9_2_sCoordDeriv_signumT_one_sub {m : ℕ} (hm : 0 < m) (j : Fin m) : sCoordDeriv j
    (signumT m (1 - m)) = -sRmulD (cliffordE j) (signumU m (-(m : ℂ))) - (m : ℂ) • sCoordMul j
    (signumT m (-(m : ℂ) - 1)) - ((sphereArea m / m : ℝ) : ℂ) • sRmulD (cliffordE j)
    (omegaD (deltaD m)) :=
  sCoordDeriv_signumT_one_sub hm j

/-- **[Bra25, §9.2]**: `dⱼˢT_{−m−2ℓ+1} = −ˢU_{−m−2ℓ}eⱼ − (m + 2ℓ)xⱼˢT_{−m−2ℓ−1} + (−1)ˡ a_m/C(m, ℓ)
ω xⱼ∂^{2ℓ+1}δ`, and `xⱼD^{2ℓ+1}ωδ = ωxⱼ∂^{2ℓ+1}δ`. -/
theorem section_9_2_sCoordDeriv_signumT_exceptional {m : ℕ} (hm : 0 < m) (l : ℕ) (j : Fin m) :
    sCoordDeriv j (signumT m (-(m : ℂ) - 2 * l + 1)) = -sRmulD (cliffordE j)
    (signumU m (-(m : ℂ) - 2 * l)) - ((m : ℂ) + 2 * l) • sCoordMul j
    (signumT m (-(m : ℂ) - 2 * l - 1)) + (((-1) ^ l * sphereArea m / cmlCoeff m l : ℝ) : ℂ) • omegaD
    (coordMulD j (diracDeltaPow m (2 * l + 1))) ∧ sCoordMul j
    (sDirac^[2 * l + 1] (omegaD (deltaD m))) = omegaD (coordMulD j (diracDeltaPow m (2 * l + 1))) :=
  sCoordDeriv_signumT_exceptional hm l j

/-- **[Bra25, §9.2]**: `dⱼU_λ ∋ λxⱼU_{λ−2}` for `λ ∉ {−m + 1, −m − 1, …}`. -/
theorem section_9_2_dCoordD_distU {m : ℕ} {s : ℂ} (hs : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l + 1)
    (j : Fin m) : s • coordMulD j (distU m (s - 2)) ∈ dCoordD j (distU m s) :=
  dCoordD_distU hs j

/-- **[Bra25, §9.2]**: `dⱼU_{−m−2ℓ+1} ∋ −(m + 2ℓ − 1)xⱼU_{−m−2ℓ−1} + (−1)^{ℓ−1} a_m/C(m, ℓ)
xⱼ∂^{2ℓ+1}δ`; for `ℓ = 0` this is the case `λ = −m + 1` with `c* = −a_m/m`. -/
theorem section_9_2_dCoordD_distU_exceptional {m : ℕ} (hm : 0 < m) (l : ℕ) (j : Fin m) :
    -((m : ℂ) + 2 * l - 1) • coordMulD j (distU m (-(m : ℂ) - 2 * l - 1)) +
    (((-1) ^ (l + 1) * sphereArea m / cmlCoeff m l : ℝ) : ℂ) • coordMulD j
    (diracDeltaPow m (2 * l + 1)) ∈ dCoordD j (distU m (-(m : ℂ) - 2 * l + 1)) :=
  dCoordD_distU_exceptional hm l j

/-- **[Bra25, §9.2]**: `dⱼU_{−m+1} ∋ −(m − 1)xⱼU_{−m−1} + c* xⱼ∂δ` for every constant `c*`: the
action of `dⱼ` on `U_{−m+1}` is not uniquely determined. -/
theorem section_9_2_dCoordD_distU_one_sub {m : ℕ} (hm : 0 < m) (j : Fin m) (c : ℂ) : -((m : ℂ) - 1)
    • coordMulD j (distU m (-(m : ℂ) - 1)) + c • coordMulD j (diracDeltaPow m 1) ∈ dCoordD j
    (distU m (1 - m)) :=
  dCoordD_distU_one_sub hm j c

/-- **[Bra25, §9.2]**: with `c* = −a_m/m`, `dⱼU_{−m+1} ∋ −(m − 1)xⱼU_{−m−1} − (1/m)a_m xⱼ∂δ`. -/
theorem section_9_2_dCoordD_distU_one_sub_fixed {m : ℕ} (hm : 0 < m) (j : Fin m) : -((m : ℂ) - 1) •
    coordMulD j (distU m (-(m : ℂ) - 1)) - ((sphereArea m / m : ℝ) : ℂ) • coordMulD j
    (diracDeltaPow m 1) ∈ dCoordD j (distU m (1 - m)) :=
  dCoordD_distU_one_sub_fixed hm j

/-- **[Bra25, §9.2]: `c* = −a_m/m`**. With `∂ⱼˢT_{−m+1} = −(m − 1)xⱼˢT_{−m−1} + c* xⱼ∂_rδ`, summing
`Σⱼ eⱼ(⋯)` gives `∂ˢT_{−m+1} = −(m − 1)xˢT_{−m−1} + c* x∂_rδ`; this equals the value
`−(m − 1)ˢU_{−m} + a_m ωδ` of [Bra25, (90), p. 35] if and only if `c* = −a_m/m`. -/
theorem section_9_2_cStar_determined {m : ℕ} (hm : 0 < m) (c : ℂ) : -((m : ℂ) - 1) • sVecMul
    (signumT m (-(m : ℂ) - 1)) + c • sVecMul (radialDerivDelta m) = -((m : ℂ) - 1) • signumU m
    (-(m : ℂ)) + ((sphereArea m : ℝ) : ℂ) • omegaD (deltaD m) ↔ c = -((sphereArea m / m : ℝ) : ℂ) :=
  cStar_determined hm c

/-- **[Bra25, §9.2]**: `∂ⱼˢT_λ ∋ λxⱼˢT_{λ−2}` for `λ ∉ {−m + 1, −m − 1, …}`. -/
theorem section_9_2_mem_sCoordDerivClass_signumT {m : ℕ} {s : ℂ}
    (hs : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l + 1) (j : Fin m) : s • sCoordMul j (signumT m (s - 2)) ∈
    sCoordDerivClass j (signumT m s) :=
  mem_sCoordDerivClass_signumT hs j

/-- **[Bra25, §9.2]**: `∂ⱼˢT_{−m−2ℓ+1} ∋ −(m + 2ℓ − 1)xⱼˢT_{−m−2ℓ−1} + (−1)ˡ a_m/C(m, ℓ) ω
xⱼ∂^{2ℓ+1}δ`. -/
theorem section_9_2_mem_sCoordDerivClass_signumT_exceptional {m : ℕ} (hm : 0 < m) (l : ℕ)
    (j : Fin m) : -((m : ℂ) + 2 * l - 1) • sCoordMul j (signumT m (-(m : ℂ) - 2 * l - 1)) +
    (((-1) ^ l * sphereArea m / cmlCoeff m l : ℝ) : ℂ) • omegaD
    (coordMulD j (diracDeltaPow m (2 * l + 1))) ∈ sCoordDerivClass j
    (signumT m (-(m : ℂ) - 2 * l + 1)) :=
  mem_sCoordDerivClass_signumT_exceptional hm l j

/-- **[Bra25, §9.2]**: `∂ⱼˢT_{−m+1} ∋ −(m − 1)xⱼˢT_{−m−1} + (1/m)a_m xⱼω∂δ`. -/
theorem section_9_2_mem_sCoordDerivClass_signumT_one_sub {m : ℕ} (hm : 0 < m) (j : Fin m) :
    -((m : ℂ) - 1) • sCoordMul j (signumT m (-(m : ℂ) - 1)) + ((sphereArea m / m : ℝ) : ℂ) •
    sCoordMul j (omegaD (diracDeltaPow m 1)) ∈ sCoordDerivClass j (signumT m (1 - m)) :=
  mem_sCoordDerivClass_signumT_one_sub hm j

/-- **[Bra25, §9.2]**: `Σⱼ eⱼωxⱼ∂^{2ℓ+1}δ = xω∂^{2ℓ+1}δ = (m + 2ℓ)ω∂^{2ℓ}δ`. -/
theorem section_9_2_sVecMul_omegaD_diracDeltaPow_odd {m : ℕ} (l : ℕ) : sVecMul
    (omegaD (diracDeltaPow m (2 * l + 1))) = ((m : ℂ) + 2 * l) • omegaD (diracDeltaPow m (2 * l)) :=
  sVecMul_omegaD_diracDeltaPow_odd l

/-! ### §9.3: second order partial derivatives of `T_λ` (pp. 47–51) -/

/-- **[Bra25, §9.3]**: `∂ₖ∂ⱼT_λ = λ(λ − 2)xₖxⱼT_{λ−4}` (`j ≠ k`) and
`∂ⱼ²T_λ = λ(λ − 2)xⱼ²T_{λ−4} + λT_{λ−2}`, for `λ ∉ {−m + 2, −m, −m − 2, …}`. -/
theorem section_9_3 {m : ℕ} {s : ℂ} (hs : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l + 2) (j k : Fin m) :
    coordDerivD k (coordDerivD j (distT m s)) = (s * (s - 2)) • coordMulD k
    (coordMulD j (distT m (s - 4))) + if j = k then s • distT m (s - 2) else 0 :=
  coordDerivD_coordDerivD_distT hs j k

/-- **[Bra25, §9.3]**: `dₖdⱼˢU_λ = λ(λ − 2)xₖxⱼˢU_{λ−4}` (`j ≠ k`) and
`dⱼ²ˢU_λ = λ(λ − 2)xⱼ²ˢU_{λ−4} + λˢU_{λ−2}`, for `λ ∉ {−m + 2, −m, −m − 2, …}`. -/
theorem section_9_3_sCoordDeriv_sCoordDeriv_signumU {m : ℕ} {s : ℂ}
    (hs : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l + 2) (j k : Fin m) : sCoordDeriv k
    (sCoordDeriv j (signumU m s)) = (s * (s - 2)) • sCoordMul k (sCoordMul j (signumU m (s - 4))) +
    if j = k then s • signumU m (s - 2) else 0 :=
  sCoordDeriv_sCoordDeriv_signumU hs j k

/-- **[Bra25, §9.3, (105), (106), p. 48]**, `λ = −m + 2`: `∂ₖ∂ⱼT_{−m+2} = m(m − 2)xₖxⱼT_{−m−2}`
(`j ≠ k`) and `∂ⱼ²T_{−m+2} = m(m − 2)xⱼ²T_{−m−2} − (m − 2)T_{−m} − ((m − 2)/m)a_m δ`. -/
theorem section_9_3_coordDerivD_coordDerivD_distT_two_sub {m : ℕ} (hm : 0 < m) (j k : Fin m) :
    coordDerivD k (coordDerivD j (distT m (2 - m))) = ((m : ℂ) * (m - 2)) • coordMulD k
    (coordMulD j (distT m (-(m : ℂ) - 2))) + if j = k then -((m : ℂ) - 2) • distT m (-(m : ℂ)) -
    (((m - 2) / m * sphereArea m : ℝ) : ℂ) • deltaD m else 0 :=
  coordDerivD_coordDerivD_distT_two_sub hm j k

/-- **[Bra25, §9.3]**, `λ = −m + 2`: `dₖdⱼˢU_{−m+2} = m(m − 2)xₖxⱼˢU_{−m−2}` (`j ≠ k`) and
`dⱼ²ˢU_{−m+2} = m(m − 2)xⱼ²ˢU_{−m−2} − (m − 2)ˢU_{−m} − ((m − 2)/m)a_m ωδ`. -/
theorem section_9_3_sCoordDeriv_sCoordDeriv_signumU_two_sub {m : ℕ} (hm : 0 < m) (j k : Fin m) :
    sCoordDeriv k (sCoordDeriv j (signumU m (2 - m))) = ((m : ℂ) * (m - 2)) • sCoordMul k
    (sCoordMul j (signumU m (-(m : ℂ) - 2))) + if j = k then -((m : ℂ) - 2) • signumU m (-(m : ℂ)) -
    (((m - 2) / m * sphereArea m : ℝ) : ℂ) • omegaD (deltaD m) else 0 :=
  sCoordDeriv_sCoordDeriv_signumU_two_sub hm j k

/-- **[Bra25, §9.3]**, `λ = −m − 2ℓ`: `∂ₖ∂ⱼT_{−m−2ℓ} = (m + 2ℓ)(m + 2ℓ + 2)xₖxⱼT_{−m−2ℓ−4} − (2m +
4ℓ + 2)/((m + 2ℓ + 2)C(m, ℓ)) a_m ∂ₖ∂ⱼΔˡδ` (`j ≠ k`), and `∂ⱼ²T_{−m−2ℓ}` has the further terms
`−(m + 2ℓ)T_{−m−2ℓ−2} − (m + 2ℓ)/C(m, ℓ + 1) a_m Δ^{ℓ+1}δ`. -/
theorem section_9_3_coordDerivD_coordDerivD_distT_exceptional {m : ℕ} (hm : 0 < m) (l : ℕ)
    (j k : Fin m) : coordDerivD k (coordDerivD j (distT m (-(m : ℂ) - 2 * l))) =
    (((m : ℂ) + 2 * l) * (m + 2 * l + 2)) • coordMulD k
    (coordMulD j (distT m (-(m : ℂ) - 2 * l - 4))) -
    (((2 * m + 4 * l + 2) / ((m + 2 * l + 2) * cmlCoeff m l) * sphereArea m : ℝ) : ℂ) • coordDerivD
    k (coordDerivD j (lapD^[l] (deltaD m))) + if j = k then -((m : ℂ) + 2 * l) • distT m
    (-(m : ℂ) - 2 * l - 2) - (((m + 2 * l) / cmlCoeff m (l + 1) * sphereArea m : ℝ) : ℂ) •
    lapD^[l + 1] (deltaD m) else 0 :=
  coordDerivD_coordDerivD_distT_exceptional hm l j k

/-- **[Bra25, §9.3]**, `λ = −m − 2ℓ`: `dₖdⱼˢU_{−m−2ℓ} = (m + 2ℓ)(m + 2ℓ + 2)xₖxⱼˢU_{−m−2ℓ−4} − (2m
+ 4ℓ + 2)/((m + 2ℓ + 2)C(m, ℓ)) a_m ω∂ₖ∂ⱼΔˡδ` (`j ≠ k`), and `dⱼ²ˢU_{−m−2ℓ}` has the further terms
`−(m + 2ℓ)ˢU_{−m−2ℓ−2} − (m + 2ℓ)/C(m, ℓ + 1) a_m ωΔ^{ℓ+1}δ`. -/
theorem section_9_3_sCoordDeriv_sCoordDeriv_signumU_exceptional {m : ℕ} (hm : 0 < m) (l : ℕ)
    (j k : Fin m) : sCoordDeriv k (sCoordDeriv j (signumU m (-(m : ℂ) - 2 * l))) =
    (((m : ℂ) + 2 * l) * (m + 2 * l + 2)) • sCoordMul k
    (sCoordMul j (signumU m (-(m : ℂ) - 2 * l - 4))) -
    (((2 * m + 4 * l + 2) / ((m + 2 * l + 2) * cmlCoeff m l) * sphereArea m : ℝ) : ℂ) • omegaD
    (coordDerivD k (coordDerivD j (lapD^[l] (deltaD m)))) + if j = k then -((m : ℂ) + 2 * l) •
    signumU m (-(m : ℂ) - 2 * l - 2) - (((m + 2 * l) / cmlCoeff m (l + 1) * sphereArea m : ℝ) : ℂ) •
    omegaD (lapD^[l + 1] (deltaD m)) else 0 :=
  sCoordDeriv_sCoordDeriv_signumU_exceptional hm l j k

/-- **[Bra25, §9.3]**, `λ = −m`: `∂ₖ∂ⱼT_{−m} = m(m + 2)xₖxⱼT_{−m−4} − (2m + 2)/(m(m + 2)) a_m
∂ₖ∂ⱼδ` (`j ≠ k`), and `∂ⱼ²T_{−m}` has the further terms `−mT_{−m−2} − 1/(2(m + 2)) a_m Δδ`. -/
theorem section_9_3_coordDerivD_coordDerivD_distT_neg {m : ℕ} (hm : 0 < m) (j k : Fin m) :
    coordDerivD k (coordDerivD j (distT m (-(m : ℂ)))) = ((m : ℂ) * (m + 2)) • coordMulD k
    (coordMulD j (distT m (-(m : ℂ) - 4))) - (((2 * m + 2) / (m * (m + 2)) * sphereArea m : ℝ) : ℂ)
    • coordDerivD k (coordDerivD j (deltaD m)) + if j = k then -(m : ℂ) • distT m (-(m : ℂ) - 2) -
    ((1 / (2 * (m + 2)) * sphereArea m : ℝ) : ℂ) • lapD (deltaD m) else 0 :=
  coordDerivD_coordDerivD_distT_neg hm j k

/-- **[Bra25, §9.3]**, `λ = −m`: `dₖdⱼˢU_{−m} = m(m + 2)xₖxⱼˢU_{−m−4} − (2m + 2)/(m(m + 2)) a_m
ω∂ₖ∂ⱼδ` (`j ≠ k`), and `dⱼ²ˢU_{−m}` has the further terms `−mˢU_{−m−2} − 1/(2(m + 2)) a_m ωΔδ`. -/
theorem section_9_3_sCoordDeriv_sCoordDeriv_signumU_neg {m : ℕ} (hm : 0 < m) (j k : Fin m) :
    sCoordDeriv k (sCoordDeriv j (signumU m (-(m : ℂ)))) = ((m : ℂ) * (m + 2)) • sCoordMul k
    (sCoordMul j (signumU m (-(m : ℂ) - 4))) -
    (((2 * m + 2) / (m * (m + 2)) * sphereArea m : ℝ) : ℂ) • omegaD
    (coordDerivD k (coordDerivD j (deltaD m))) + if j = k then -(m : ℂ) • signumU m (-(m : ℂ) - 2) -
    ((1 / (2 * (m + 2)) * sphereArea m : ℝ) : ℂ) • omegaD (lapD (deltaD m)) else 0 :=
  sCoordDeriv_sCoordDeriv_signumU_neg hm j k

/-- **[Bra25, §9.3]**: `dₖdⱼT_λ ∋ (λ − 1)(λ − 3)xₖxⱼT_{λ−4} − (λ − 1)U_{λ−3}(xₖeⱼ + xⱼeₖ)`
(`j ≠ k`) and `dⱼ²T_λ ∋ (λ − 1)(λ − 3)xⱼ²T_{λ−4} − 2(λ − 1)U_{λ−3}xⱼeⱼ + (λ − 1)T_{λ−2}`, for
`λ ∉ {−m + 2, −m, −m − 2, …}`. -/
theorem section_9_3_dCoordD2_distT {m : ℕ} {s : ℂ} (hs : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l + 2)
    (j k : Fin m) : ((s - 1) * (s - 3)) • coordMulD k (coordMulD j (distT m (s - 4))) - (s - 1) •
    (rmulD (cliffordE j) (coordMulD k (distU m (s - 3))) + rmulD (cliffordE k)
    (coordMulD j (distU m (s - 3)))) + (if j = k then (s - 1) • distT m (s - 2) else 0) ∈ dCoordD2 k
    j (distT m s) :=
  dCoordD2_distT hs j k

/-- **[Bra25, §9.3]**: `∂ₖ∂ⱼˢU_λ ∋ (λ − 1)(λ − 3)xₖxⱼˢU_{λ−4} + (λ − 1)ˢT_{λ−3}(xₖeⱼ + xⱼeₖ)`
(`j ≠ k`) and `∂ⱼ²ˢU_λ ∋ (λ − 1)(λ − 3)xⱼ²ˢU_{λ−4} + 2(λ − 1)ˢT_{λ−3}xⱼeⱼ + (λ − 1)ˢU_{λ−2}`, for
`λ ∉ {−m + 2, −m, −m − 2, …}`. -/
theorem section_9_3_mem_sCoordDerivClass2_signumU {m : ℕ} {s : ℂ}
    (hs : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l + 2) (j k : Fin m) : ((s - 1) * (s - 3)) • sCoordMul k
    (sCoordMul j (signumU m (s - 4))) + (s - 1) •
    (sRmulD (cliffordE j) (sCoordMul k (signumT m (s - 3))) + sRmulD (cliffordE k)
    (sCoordMul j (signumT m (s - 3)))) + (if j = k then (s - 1) • signumU m (s - 2) else 0) ∈
    sCoordDerivClass2 k j (signumU m s) :=
  mem_sCoordDerivClass2_signumU hs j k

/-- **[Bra25, §9.3]**, `λ = −m + 2`: for every constant `α`, `dₖdⱼT_{−m+2} ∋ (m − 1)(m +
1)xⱼxₖT_{−m−2} + (m − 1)U_{−m−1}(xₖeⱼ + xⱼeₖ) − αδeₖeⱼ` (`j ≠ k`) and `dⱼ²T_{−m+2} ∋ (m − 1)(m +
1)xⱼ²T_{−m−2} + 2(m − 1)U_{−m−1}xⱼeⱼ + (−m + 1)T_{−m} + (α − ((m − 1)/m)a_m)δ` (the `δeⱼeⱼ = −δ`
term and the `if` term together): the action of `dₖdⱼ` on `T_{−m+2}` is not uniquely determined. -/
theorem section_9_3_dCoordD2_distT_two_sub {m : ℕ} (hm : 0 < m) (j k : Fin m) (α : ℂ) :
    (((m : ℂ) - 1) * (m + 1)) • coordMulD k (coordMulD j (distT m (-(m : ℂ) - 2))) + ((m : ℂ) - 1) •
    (rmulD (cliffordE j) (coordMulD k (distU m (-(m : ℂ) - 1))) + rmulD (cliffordE k)
    (coordMulD j (distU m (-(m : ℂ) - 1)))) - α • rmulD (cliffordE k * cliffordE j) (deltaD m) +
    (if j = k then (1 - (m : ℂ)) • distT m (-(m : ℂ)) - (((m - 1) / m * sphereArea m : ℝ) : ℂ) •
    deltaD m else 0) ∈ dCoordD2 k j (distT m (2 - m)) :=
  dCoordD2_distT_two_sub hm j k α

/-- **[Bra25, §9.3]**, `λ = −m + 2`: for every `α`, `∂ₖ∂ⱼˢU_{−m+2} ∋ (m − 1)(m + 1)xⱼxₖˢU_{−m−2} +
(−m + 1)ˢT_{−m−1}(xₖeⱼ + xⱼeₖ) − αωδeₖeⱼ` (`j ≠ k`), with the further terms
`(−m + 1)ˢU_{−m} − ((m − 1)/m)a_m ωδ` for `∂ⱼ²ˢU_{−m+2}`. -/
theorem section_9_3_mem_sCoordDerivClass2_signumU_two_sub {m : ℕ} (hm : 0 < m) (j k : Fin m) (α : ℂ)
    : (((m : ℂ) - 1) * (m + 1)) • sCoordMul k (sCoordMul j (signumU m (-(m : ℂ) - 2))) +
    (1 - (m : ℂ)) •
    (sRmulD (cliffordE j) (sCoordMul k (signumT m (-(m : ℂ) - 1))) + sRmulD (cliffordE k)
    (sCoordMul j (signumT m (-(m : ℂ) - 1)))) - α • sRmulD (cliffordE k * cliffordE j)
    (omegaD (deltaD m)) +
    (if j = k then (1 - (m : ℂ)) • signumU m (-(m : ℂ)) - (((m - 1) / m * sphereArea m : ℝ) : ℂ) •
    omegaD (deltaD m) else 0) ∈ sCoordDerivClass2 k j (signumU m (2 - m)) :=
  mem_sCoordDerivClass2_signumU_two_sub hm j k α

/-- **[Bra25, §9.3]**, the "leading to" line: with the constants `αⱼ`, the values of `∂ⱼ²ˢU_{−m+2}`
of `mem_sCoordDerivClass2_signumU_two_sub` sum to `−(m − 1)ˢU_{−m} + ((Σⱼαⱼ) − (m − 1)a_m)ωδ`. -/
theorem section_9_3_sum_sCoordDerivClass2_value_signumU_two_sub {m : ℕ} (hm : 0 < m) (α : Fin m → ℂ)
    : ∑ j,
    ((((m : ℂ) - 1) * (m + 1)) • sCoordMul j (sCoordMul j (signumU m (-(m : ℂ) - 2))) +
    (1 - (m : ℂ)) •
    (sRmulD (cliffordE j) (sCoordMul j (signumT m (-(m : ℂ) - 1))) + sRmulD (cliffordE j)
    (sCoordMul j (signumT m (-(m : ℂ) - 1)))) - α j • sRmulD (cliffordE j * cliffordE j)
    (omegaD (deltaD m)) +
    ((1 - (m : ℂ)) • signumU m (-(m : ℂ)) - (((m - 1) / m * sphereArea m : ℝ) : ℂ) • omegaD
    (deltaD m))) = -((m : ℂ) - 1) • signumU m (-(m : ℂ)) +
    ((∑ j, α j) - ((m : ℂ) - 1) * ((sphereArea m : ℝ) : ℂ)) • omegaD (deltaD m) :=
  sum_sCoordDerivClass2_value_signumU_two_sub hm α

/-- **[Bra25, §9.3]: the constants `αⱼ`**. The sum of `sum_sCoordDerivClass2_value_signumU_two_sub`
equals the value `−(m − 1)ˢU_{−m} + a_mωδ` of `ΔˢU_{−m+2}` found before if and only if
`Σⱼαⱼ = m a_m`; in particular, if all `αⱼ` are equal, they equal `a_m`. The source's conclusion "all
`αⱼ` must be equal to `a_m`" needs this symmetry: the sum alone fixes only `Σⱼαⱼ`. -/
theorem section_9_3_alpha_determined {m : ℕ} (α : Fin m → ℂ) :
    (-((m : ℂ) - 1) • signumU m (-(m : ℂ)) + ((∑ j, α j) - ((m : ℂ) - 1) * ((sphereArea m : ℝ) : ℂ))
    • omegaD (deltaD m) = -((m : ℂ) - 1) • signumU m (-(m : ℂ)) + ((sphereArea m : ℝ) : ℂ) • omegaD
    (deltaD m)) ↔ ∑ j, α j = (m : ℂ) * ((sphereArea m : ℝ) : ℂ) :=
  alpha_determined α

/-- **[Bra25, §9.3]**: with all `αⱼ = c`, `Σⱼαⱼ = m a_m` if and only if `c = a_m`. -/
theorem section_9_3_alpha_determined_const {m : ℕ} (hm : 0 < m) (c : ℂ) : (∑ _j : Fin m, c) =
    (m : ℂ) * ((sphereArea m : ℝ) : ℂ) ↔ c = ((sphereArea m : ℝ) : ℂ) :=
  alpha_determined_const hm c

/-- **[Bra25, §9.3]**, `λ = −m + 2`, with all `αⱼ = a_m`: `dₖdⱼT_{−m+2} ∋ (m − 1)(m +
1)xⱼxₖT_{−m−2} + (m − 1)U_{−m−1}(xₖeⱼ + xⱼeₖ) − a_mδeₖeⱼ` (`j ≠ k`) and `dⱼ²T_{−m+2} ∋ (m − 1)(m +
1)xⱼ²T_{−m−2} + 2(m − 1)U_{−m−1}xⱼeⱼ + (−m + 1)T_{−m} + (1/m)a_mδ`. -/
theorem section_9_3_dCoordD2_distT_two_sub_fixed {m : ℕ} (hm : 0 < m) (j k : Fin m) :
    (((m : ℂ) - 1) * (m + 1)) • coordMulD k (coordMulD j (distT m (-(m : ℂ) - 2))) + ((m : ℂ) - 1) •
    (rmulD (cliffordE j) (coordMulD k (distU m (-(m : ℂ) - 1))) + rmulD (cliffordE k)
    (coordMulD j (distU m (-(m : ℂ) - 1)))) +
    (if j = k then (1 - (m : ℂ)) • distT m (-(m : ℂ)) + ((sphereArea m / m : ℝ) : ℂ) • deltaD m else
    -((sphereArea m : ℝ) : ℂ) • rmulD (cliffordE k * cliffordE j) (deltaD m)) ∈ dCoordD2 k j
    (distT m (2 - m)) :=
  dCoordD2_distT_two_sub_fixed hm j k

/-- **[Bra25, §9.3]**, `λ = −m + 2`, with all `αⱼ = a_m`: `∂ₖ∂ⱼˢU_{−m+2} ∋ (m − 1)(m +
1)xⱼxₖˢU_{−m−2} + (−m + 1)ˢT_{−m−1}(xₖeⱼ + xⱼeₖ) − a_mωδeₖeⱼ` (`j ≠ k`) and `∂ⱼ²ˢU_{−m+2} ∋ (m −
1)(m + 1)xⱼ²ˢU_{−m−2} + 2(−m + 1)ˢT_{−m−1}xⱼeⱼ + (−m + 1)ˢU_{−m} + (1/m)a_mωδ`. -/
theorem section_9_3_mem_sCoordDerivClass2_signumU_two_sub_fixed {m : ℕ} (hm : 0 < m) (j k : Fin m) :
    (((m : ℂ) - 1) * (m + 1)) • sCoordMul k (sCoordMul j (signumU m (-(m : ℂ) - 2))) + (1 - (m : ℂ))
    •
    (sRmulD (cliffordE j) (sCoordMul k (signumT m (-(m : ℂ) - 1))) + sRmulD (cliffordE k)
    (sCoordMul j (signumT m (-(m : ℂ) - 1)))) +
    (if j = k then (1 - (m : ℂ)) • signumU m (-(m : ℂ)) + ((sphereArea m / m : ℝ) : ℂ) • omegaD
    (deltaD m) else -((sphereArea m : ℝ) : ℂ) • sRmulD (cliffordE k * cliffordE j)
    (omegaD (deltaD m))) ∈ sCoordDerivClass2 k j (signumU m (2 - m)) :=
  mem_sCoordDerivClass2_signumU_two_sub_fixed hm j k

/-- **[Bra25, §9.3]**, `λ = −m − 2ℓ`: `dₖdⱼT_{−m−2ℓ} ∋ (m + 2ℓ + 1)U_{−m−2ℓ−3}(xₖeⱼ + xⱼeₖ) + (m +
2ℓ + 1)(m + 2ℓ + 3)xⱼxₖT_{−m−2ℓ−4} + (−1)^{ℓ+1} 1/((m + 2ℓ + 2)C(m, ℓ)) a_m (∂ₖ∂^{2ℓ+1}δ eⱼ +
∂ⱼ∂^{2ℓ+1}δ eₖ) + 2(−1)^{ℓ+1} a_m/C(m, ℓ) ∂ⱼ∂ₖ∂^{2ℓ}δ` (`j ≠ k`), and `dⱼ²T_{−m−2ℓ}` has the further
terms `−(m + 2ℓ + 1)T_{−m−2ℓ−2} + (−1)ˡ(m + 2ℓ)/C(m, ℓ + 1) a_m ∂^{2ℓ+2}δ`. -/
theorem section_9_3_dCoordD2_distT_exceptional {m : ℕ} (hm : 0 < m) (l : ℕ) (j k : Fin m) :
    ((m : ℂ) + 2 * l + 1) •
    (rmulD (cliffordE j) (coordMulD k (distU m (-(m : ℂ) - 2 * l - 3))) + rmulD (cliffordE k)
    (coordMulD j (distU m (-(m : ℂ) - 2 * l - 3)))) + (((m : ℂ) + 2 * l + 1) * (m + 2 * l + 3)) •
    coordMulD k (coordMulD j (distT m (-(m : ℂ) - 2 * l - 4))) +
    (((-1) ^ (l + 1) / ((m + 2 * l + 2) * cmlCoeff m l) * sphereArea m : ℝ) : ℂ) •
    (rmulD (cliffordE j) (coordDerivD k (diracDeltaPow m (2 * l + 1))) + rmulD (cliffordE k)
    (coordDerivD j (diracDeltaPow m (2 * l + 1)))) +
    ((2 * (-1) ^ (l + 1) * sphereArea m / cmlCoeff m l : ℝ) : ℂ) • coordDerivD j
    (coordDerivD k (diracDeltaPow m (2 * l))) +
    (if j = k then -((m : ℂ) + 2 * l + 1) • distT m (-(m : ℂ) - 2 * l - 2) +
    (((-1) ^ l * (m + 2 * l) / cmlCoeff m (l + 1) * sphereArea m : ℝ) : ℂ) • diracDeltaPow m
    (2 * l + 2) else 0) ∈ dCoordD2 k j (distT m (-(m : ℂ) - 2 * l)) :=
  dCoordD2_distT_exceptional hm l j k

/-- **[Bra25, §9.3]**, `λ = −m − 2ℓ`: `∂ₖ∂ⱼˢU_{−m−2ℓ} ∋ −(m + 2ℓ + 1)ˢT_{−m−2ℓ−3}(xₖeⱼ + xⱼeₖ) + (m
+ 2ℓ + 1)(m + 2ℓ + 3)xⱼxₖˢU_{−m−2ℓ−4} + (−1)^{ℓ+1} 1/((m + 2ℓ + 2)C(m, ℓ)) a_m ω(∂ₖ∂^{2ℓ+1}δ eⱼ +
∂ⱼ∂^{2ℓ+1}δ eₖ) + 2(−1)^{ℓ+1} a_m/C(m, ℓ) ω∂ⱼ∂ₖ∂^{2ℓ}δ` (`j ≠ k`), and `∂ⱼ²ˢU_{−m−2ℓ}` has the
further terms `−(m + 2ℓ + 1)ˢU_{−m−2ℓ−2} + (−1)ˡ(m + 2ℓ)/C(m, ℓ + 1) a_m ω∂^{2ℓ+2}δ`. -/
theorem section_9_3_mem_sCoordDerivClass2_signumU_exceptional {m : ℕ} (hm : 0 < m) (l : ℕ)
    (j k : Fin m) : -((m : ℂ) + 2 * l + 1) •
    (sRmulD (cliffordE j) (sCoordMul k (signumT m (-(m : ℂ) - 2 * l - 3))) + sRmulD (cliffordE k)
    (sCoordMul j (signumT m (-(m : ℂ) - 2 * l - 3)))) + (((m : ℂ) + 2 * l + 1) * (m + 2 * l + 3)) •
    sCoordMul k (sCoordMul j (signumU m (-(m : ℂ) - 2 * l - 4))) +
    (((-1) ^ (l + 1) / ((m + 2 * l + 2) * cmlCoeff m l) * sphereArea m : ℝ) : ℂ) • omegaD
    (rmulD (cliffordE j) (coordDerivD k (diracDeltaPow m (2 * l + 1))) + rmulD (cliffordE k)
    (coordDerivD j (diracDeltaPow m (2 * l + 1)))) +
    ((2 * (-1) ^ (l + 1) * sphereArea m / cmlCoeff m l : ℝ) : ℂ) • omegaD
    (coordDerivD j (coordDerivD k (diracDeltaPow m (2 * l)))) +
    (if j = k then -((m : ℂ) + 2 * l + 1) • signumU m (-(m : ℂ) - 2 * l - 2) +
    (((-1) ^ l * (m + 2 * l) / cmlCoeff m (l + 1) * sphereArea m : ℝ) : ℂ) • omegaD
    (diracDeltaPow m (2 * l + 2)) else 0) ∈ sCoordDerivClass2 k j (signumU m (-(m : ℂ) - 2 * l)) :=
  mem_sCoordDerivClass2_signumU_exceptional hm l j k

/-- **[Bra25, §9.3]**, `λ = −m`: `dₖdⱼT_{−m} ∋ (m + 1)U_{−m−3}(xₖeⱼ + xⱼeₖ) + (m + 1)(m +
3)xⱼxₖT_{−m−4} − 1/(m(m + 2)) a_m(∂ₖ∂δ eⱼ + ∂ⱼ∂δ eₖ) − (2/m)a_m ∂ⱼ∂ₖδ` (`j ≠ k`), and `dⱼ²T_{−m}`
has the further terms `−(m + 1)T_{−m−2} + 1/(2(m + 2)) a_m ∂²δ`. -/
theorem section_9_3_dCoordD2_distT_neg {m : ℕ} (hm : 0 < m) (j k : Fin m) : ((m : ℂ) + 1) •
    (rmulD (cliffordE j) (coordMulD k (distU m (-(m : ℂ) - 3))) + rmulD (cliffordE k)
    (coordMulD j (distU m (-(m : ℂ) - 3)))) + (((m : ℂ) + 1) * (m + 3)) • coordMulD k
    (coordMulD j (distT m (-(m : ℂ) - 4))) - ((1 / (m * (m + 2)) * sphereArea m : ℝ) : ℂ) •
    (rmulD (cliffordE j) (coordDerivD k (diracDeltaPow m 1)) + rmulD (cliffordE k)
    (coordDerivD j (diracDeltaPow m 1))) - ((2 / m * sphereArea m : ℝ) : ℂ) • coordDerivD j
    (coordDerivD k (deltaD m)) +
    (if j = k then -((m : ℂ) + 1) • distT m (-(m : ℂ) - 2) +
    ((1 / (2 * (m + 2)) * sphereArea m : ℝ) : ℂ) • diracDeltaPow m 2 else 0) ∈ dCoordD2 k j
    (distT m (-(m : ℂ))) :=
  dCoordD2_distT_neg hm j k

/-- **[Bra25, §9.3]**, `λ = −m`: `∂ₖ∂ⱼˢU_{−m} ∋ −(m + 1)ˢT_{−m−3}(xₖeⱼ + xⱼeₖ) + (m + 1)(m +
3)xⱼxₖˢU_{−m−4} − 1/(m(m + 2)) a_m ω(∂ₖ∂δ eⱼ + ∂ⱼ∂δ eₖ) − (2/m)a_m ω∂ⱼ∂ₖδ` (`j ≠ k`), and
`∂ⱼ²ˢU_{−m}` has the further terms `−(m + 1)ˢU_{−m−2} + 1/(2(m + 2)) a_m ω∂²δ`. -/
theorem section_9_3_mem_sCoordDerivClass2_signumU_neg {m : ℕ} (hm : 0 < m) (j k : Fin m) :
    -((m : ℂ) + 1) •
    (sRmulD (cliffordE j) (sCoordMul k (signumT m (-(m : ℂ) - 3))) + sRmulD (cliffordE k)
    (sCoordMul j (signumT m (-(m : ℂ) - 3)))) + (((m : ℂ) + 1) * (m + 3)) • sCoordMul k
    (sCoordMul j (signumU m (-(m : ℂ) - 4))) - ((1 / (m * (m + 2)) * sphereArea m : ℝ) : ℂ) • omegaD
    (rmulD (cliffordE j) (coordDerivD k (diracDeltaPow m 1)) + rmulD (cliffordE k)
    (coordDerivD j (diracDeltaPow m 1))) - ((2 / m * sphereArea m : ℝ) : ℂ) • omegaD
    (coordDerivD j (coordDerivD k (deltaD m))) +
    (if j = k then -((m : ℂ) + 1) • signumU m (-(m : ℂ) - 2) +
    ((1 / (2 * (m + 2)) * sphereArea m : ℝ) : ℂ) • omegaD (diracDeltaPow m 2) else 0) ∈
    sCoordDerivClass2 k j (signumU m (-(m : ℂ))) :=
  mem_sCoordDerivClass2_signumU_neg hm j k

/-! ### §9.4: second order partial derivatives of `U_λ` (pp. 51–55) -/

/-- **[Bra25, §9.4]**: `∂ₖ∂ⱼU_λ = (λ − 1)(λ − 3)xₖxⱼU_{λ−4} + (λ − 1)T_{λ−3}(xₖeⱼ + xⱼeₖ)`
(`j ≠ k`) and `∂ⱼ²U_λ = (λ − 1)(λ − 3)xⱼ²U_{λ−4} + 2(λ − 1)T_{λ−3}xⱼeⱼ + (λ − 1)U_{λ−2}`, for
`λ ∉ {−m + 3, −m + 1, −m − 1, …}`. -/
theorem section_9_4 {m : ℕ} {s : ℂ} (hs : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l + 3) (j k : Fin m) :
    coordDerivD k (coordDerivD j (distU m s)) = ((s - 1) * (s - 3)) • coordMulD k
    (coordMulD j (distU m (s - 4))) + (s - 1) •
    (rmulD (cliffordE j) (coordMulD k (distT m (s - 3))) + rmulD (cliffordE k)
    (coordMulD j (distT m (s - 3)))) + if j = k then (s - 1) • distU m (s - 2) else 0 :=
  coordDerivD_coordDerivD_distU hs j k

/-- **[Bra25, §9.4]**: `dₖdⱼˢT_λ = (λ − 1)(λ − 3)xₖxⱼˢT_{λ−4} − (λ − 1)ˢU_{λ−3}(xₖeⱼ + xⱼeₖ)`
(`j ≠ k`) and `dⱼ²ˢT_λ = (λ − 1)(λ − 3)xⱼ²ˢT_{λ−4} − 2(λ − 1)ˢU_{λ−3}xⱼeⱼ + (λ − 1)ˢT_{λ−2}`, for
`λ ∉ {−m + 3, −m + 1, −m − 1, …}`. -/
theorem section_9_4_sCoordDeriv_sCoordDeriv_signumT {m : ℕ} {s : ℂ}
    (hs : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l + 3) (j k : Fin m) : sCoordDeriv k
    (sCoordDeriv j (signumT m s)) = ((s - 1) * (s - 3)) • sCoordMul k
    (sCoordMul j (signumT m (s - 4))) - (s - 1) •
    (sRmulD (cliffordE j) (sCoordMul k (signumU m (s - 3))) + sRmulD (cliffordE k)
    (sCoordMul j (signumU m (s - 3)))) + if j = k then (s - 1) • signumT m (s - 2) else 0 :=
  sCoordDeriv_sCoordDeriv_signumT hs j k

/-- **[Bra25, §9.4]**, `λ = −m − 2ℓ + 1`, `ℓ = l + 1 ≥ 1`: `∂ₖ∂ⱼU_{−m−2ℓ+1} = −(m +
2ℓ)T_{−m−2ℓ−2}(xₖeⱼ + xⱼeₖ) + (m + 2ℓ)(m + 2ℓ + 2)xⱼxₖU_{−m−2ℓ−3} + (−1)^{ℓ+1}(m + 2ℓ)/C(m, ℓ + 1)
a_m xⱼxₖ∂^{2ℓ+3}δ + (−1)^{ℓ+1}(2ℓ) a_m/C(m, ℓ) ∂ₖ∂ⱼ∂^{2ℓ−1}δ` (`j ≠ k`), and `∂ⱼ²U_{−m−2ℓ+1}` has
the further term `−(m + 2ℓ)U_{−m−2ℓ−1}`. -/
theorem section_9_4_coordDerivD_coordDerivD_distU_exceptional {m : ℕ} (hm : 0 < m) (l : ℕ)
    (j k : Fin m) : coordDerivD k (coordDerivD j (distU m (-(m : ℂ) - 2 * l - 1))) =
    -((m : ℂ) + 2 * l + 2) •
    (rmulD (cliffordE j) (coordMulD k (distT m (-(m : ℂ) - 2 * l - 4))) + rmulD (cliffordE k)
    (coordMulD j (distT m (-(m : ℂ) - 2 * l - 4)))) + (((m : ℂ) + 2 * l + 2) * (m + 2 * l + 4)) •
    coordMulD k (coordMulD j (distU m (-(m : ℂ) - 2 * l - 5))) +
    (((-1) ^ (l + 2) * (m + 2 * l + 2) / cmlCoeff m (l + 2) * sphereArea m : ℝ) : ℂ) • coordMulD k
    (coordMulD j (diracDeltaPow m (2 * l + 5))) +
    (((-1) ^ (l + 2) * (2 * l + 2) * sphereArea m / cmlCoeff m (l + 1) : ℝ) : ℂ) • coordDerivD k
    (coordDerivD j (diracDeltaPow m (2 * l + 1))) + if j = k then -((m : ℂ) + 2 * l + 2) • distU m
    (-(m : ℂ) - 2 * l - 3) else 0 :=
  coordDerivD_coordDerivD_distU_exceptional hm l j k

/-- **[Bra25, §9.4]**, `λ = −m + 1`: `∂ₖ∂ⱼU_{−m+1} = −mT_{−m−2}(xₖeⱼ + xⱼeₖ) + m(m + 2)xⱼxₖU_{−m−3}
− a_m/(2(m + 2)) xⱼxₖ∂³δ` (`j ≠ k`), and `∂ⱼ²U_{−m+1}` has the further term `−mU_{−m−1}`. -/
theorem section_9_4_coordDerivD_coordDerivD_distU_one_sub {m : ℕ} (hm : 0 < m) (j k : Fin m) :
    coordDerivD k (coordDerivD j (distU m (1 - m))) = -(m : ℂ) •
    (rmulD (cliffordE j) (coordMulD k (distT m (-(m : ℂ) - 2))) + rmulD (cliffordE k)
    (coordMulD j (distT m (-(m : ℂ) - 2)))) + ((m : ℂ) * (m + 2)) • coordMulD k
    (coordMulD j (distU m (-(m : ℂ) - 3))) - ((sphereArea m / (2 * (m + 2)) : ℝ) : ℂ) • coordMulD k
    (coordMulD j (diracDeltaPow m 3)) + if j = k then -(m : ℂ) • distU m (-(m : ℂ) - 1) else 0 :=
  coordDerivD_coordDerivD_distU_one_sub hm j k

/-- **[Bra25, §9.4]**, `λ = −m − 2ℓ + 1`, `ℓ = l + 1 ≥ 1`: `dₖdⱼˢT_{−m−2ℓ+1} = (m +
2ℓ)ˢU_{−m−2ℓ−2}(xₖeⱼ + xⱼeₖ) + (m + 2ℓ)(m + 2ℓ + 2)xⱼxₖˢT_{−m−2ℓ−3} + (−1)ˡ(m + 2ℓ)/C(m, ℓ + 1) a_m
xⱼxₖω∂^{2ℓ+3}δ + (−1)ˡ(2ℓ) a_m/C(m, ℓ) ω∂ₖ∂ⱼ∂^{2ℓ−1}δ` (`j ≠ k`), and `dⱼ²ˢT_{−m−2ℓ+1}` has the
further term `−(m + 2ℓ)ˢT_{−m−2ℓ−1}`; the source's `xⱼeⱼˢU_{−m−2ℓ−2}` is `ˢU_{−m−2ℓ−2}xⱼeⱼ`. -/
theorem section_9_4_sCoordDeriv_sCoordDeriv_signumT_exceptional {m : ℕ} (hm : 0 < m) (l : ℕ)
    (j k : Fin m) : sCoordDeriv k (sCoordDeriv j (signumT m (-(m : ℂ) - 2 * l - 1))) =
    ((m : ℂ) + 2 * l + 2) •
    (sRmulD (cliffordE j) (sCoordMul k (signumU m (-(m : ℂ) - 2 * l - 4))) + sRmulD (cliffordE k)
    (sCoordMul j (signumU m (-(m : ℂ) - 2 * l - 4)))) + (((m : ℂ) + 2 * l + 2) * (m + 2 * l + 4)) •
    sCoordMul k (sCoordMul j (signumT m (-(m : ℂ) - 2 * l - 5))) +
    (((-1) ^ (l + 1) * (m + 2 * l + 2) / cmlCoeff m (l + 2) * sphereArea m : ℝ) : ℂ) • omegaD
    (coordMulD k (coordMulD j (diracDeltaPow m (2 * l + 5)))) +
    (((-1) ^ (l + 1) * (2 * l + 2) * sphereArea m / cmlCoeff m (l + 1) : ℝ) : ℂ) • omegaD
    (coordDerivD k (coordDerivD j (diracDeltaPow m (2 * l + 1)))) + if j = k then
    -((m : ℂ) + 2 * l + 2) • signumT m (-(m : ℂ) - 2 * l - 3) else 0 :=
  sCoordDeriv_sCoordDeriv_signumT_exceptional hm l j k

/-- **[Bra25, §9.4]**, `λ = −m + 1`: `dₖdⱼˢT_{−m+1} = mˢU_{−m−2}(xₖeⱼ + xⱼeₖ) + m(m +
2)xⱼxₖˢT_{−m−3} + a_m/(2(m + 2)) xⱼxₖω∂³δ` (`j ≠ k`), and `dⱼ²ˢT_{−m+1}` has the further term
`−mˢT_{−m−1}`. -/
theorem section_9_4_sCoordDeriv_sCoordDeriv_signumT_one_sub {m : ℕ} (hm : 0 < m) (j k : Fin m) :
    sCoordDeriv k (sCoordDeriv j (signumT m (1 - m))) = (m : ℂ) •
    (sRmulD (cliffordE j) (sCoordMul k (signumU m (-(m : ℂ) - 2))) + sRmulD (cliffordE k)
    (sCoordMul j (signumU m (-(m : ℂ) - 2)))) + ((m : ℂ) * (m + 2)) • sCoordMul k
    (sCoordMul j (signumT m (-(m : ℂ) - 3))) + ((sphereArea m / (2 * (m + 2)) : ℝ) : ℂ) • omegaD
    (coordMulD k (coordMulD j (diracDeltaPow m 3))) + if j = k then -(m : ℂ) • signumT m
    (-(m : ℂ) - 1) else 0 :=
  sCoordDeriv_sCoordDeriv_signumT_one_sub hm j k

/-- **[Bra25, §9.4]**: `dₖdⱼU_λ ∋ λ(λ − 2)xₖxⱼU_{λ−4}` (`j ≠ k`) and
`dⱼ²U_λ ∋ λ(λ − 2)xⱼ²U_{λ−4} + λU_{λ−2}`, for `λ ∉ {−m + 3, −m + 1, −m − 1, …}`. -/
theorem section_9_4_dCoordD2_distU {m : ℕ} {s : ℂ} (hs : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l + 3)
    (j k : Fin m) : (s * (s - 2)) • coordMulD k (coordMulD j (distU m (s - 4))) +
    (if j = k then s • distU m (s - 2) else 0) ∈ dCoordD2 k j (distU m s) :=
  dCoordD2_distU hs j k

/-- **[Bra25, §9.4]**: `∂ₖ∂ⱼˢT_λ ∋ λ(λ − 2)xₖxⱼˢT_{λ−4}` (`j ≠ k`) and
`∂ⱼ²ˢT_λ ∋ λ(λ − 2)xⱼ²ˢT_{λ−4} + λˢT_{λ−2}`, for `λ ∉ {−m + 3, −m + 1, −m − 1, …}`. -/
theorem section_9_4_mem_sCoordDerivClass2_signumT {m : ℕ} {s : ℂ}
    (hs : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l + 3) (j k : Fin m) : (s * (s - 2)) • sCoordMul k
    (sCoordMul j (signumT m (s - 4))) + (if j = k then s • signumT m (s - 2) else 0) ∈
    sCoordDerivClass2 k j (signumT m s) :=
  mem_sCoordDerivClass2_signumT hs j k

/-- **[Bra25, §9.4]**, `λ = −m − 2ℓ + 1`, `ℓ = l + 1 ≥ 1`: `dₖdⱼU_{−m−2ℓ+1} ∋ (m + 2ℓ − 1)(m + 2ℓ +
1)xⱼxₖU_{−m−2ℓ−3} + (−1)ˡ 2(m + 2ℓ)(2ℓ + 2)/C(m, ℓ + 1) a_m (eₖ∂ⱼ∂^{2ℓ}δ + eⱼ∂ₖ∂^{2ℓ}δ) + (−1)^{ℓ+1}
2(m + 2ℓ)(2ℓ + 2)(2ℓ)/C(m, ℓ + 1) a_m ∂ⱼ∂ₖ∂^{2ℓ−1}δ` (`j ≠ k`), and `dⱼ²U_{−m−2ℓ+1}` has the further
terms `−(m + 2ℓ − 1)U_{−m−2ℓ−1} + (−1)ˡ(2ℓ + 2)(m + 2ℓ − 2)/C(m, ℓ + 1) a_m ∂^{2ℓ+1}δ`. -/
theorem section_9_4_dCoordD2_distU_exceptional {m : ℕ} (hm : 0 < m) (l : ℕ) (j k : Fin m) :
    (((m : ℂ) + 2 * l + 1) * (m + 2 * l + 3)) • coordMulD k
    (coordMulD j (distU m (-(m : ℂ) - 2 * l - 5))) +
    (((-1) ^ (l + 1) * 2 * (m + 2 * l + 2) * (2 * l + 4) / cmlCoeff m (l + 2) * sphereArea m : ℝ) :
    ℂ) •
    (lmulD (cliffordE k) (coordDerivD j (diracDeltaPow m (2 * l + 2))) + lmulD (cliffordE j)
    (coordDerivD k (diracDeltaPow m (2 * l + 2)))) +
    (((-1) ^ (l + 2) * 2 * (m + 2 * l + 2) * (2 * l + 4) * (2 * l + 2) / cmlCoeff m (l + 2) *
    sphereArea m : ℝ) : ℂ) • coordDerivD j (coordDerivD k (diracDeltaPow m (2 * l + 1))) +
    (if j = k then -((m : ℂ) + 2 * l + 1) • distU m (-(m : ℂ) - 2 * l - 3) +
    (((-1) ^ (l + 1) * (2 * l + 4) * (m + 2 * l) / cmlCoeff m (l + 2) * sphereArea m : ℝ) : ℂ) •
    diracDeltaPow m (2 * l + 3) else 0) ∈ dCoordD2 k j (distU m (-(m : ℂ) - 2 * l - 1)) :=
  dCoordD2_distU_exceptional hm l j k

/-- **[Bra25, §9.4]**, `λ = −m + 1` ("putting `ℓ = 0`"): `dₖdⱼU_{−m+1} ∋ (m − 1)(m + 1)xₖxⱼU_{−m−3}
+ 2/(m + 2) a_m(eₖ∂ⱼδ + eⱼ∂ₖδ)` (`j ≠ k`), and `dⱼ²U_{−m+1}` has the further terms
`−(m − 1)U_{−m−1} + (m − 2)/(m(m + 2)) a_m ∂δ`. -/
theorem section_9_4_dCoordD2_distU_one_sub {m : ℕ} (hm : 0 < m) (j k : Fin m) :
    (((m : ℂ) - 1) * (m + 1)) • coordMulD k (coordMulD j (distU m (-(m : ℂ) - 3))) +
    ((2 / (m + 2) * sphereArea m : ℝ) : ℂ) •
    (lmulD (cliffordE k) (coordDerivD j (deltaD m)) + lmulD (cliffordE j)
    (coordDerivD k (deltaD m))) +
    (if j = k then -((m : ℂ) - 1) • distU m (-(m : ℂ) - 1) +
    (((m - 2) / (m * (m + 2)) * sphereArea m : ℝ) : ℂ) • diracDeltaPow m 1 else 0) ∈ dCoordD2 k j
    (distU m (1 - m)) :=
  dCoordD2_distU_one_sub hm j k

/-- **[Bra25, §9.4]**, `λ = −m − 2ℓ + 1`, `ℓ = l + 1 ≥ 1`: `∂ₖ∂ⱼˢT_{−m−2ℓ+1} ∋ (m + 2ℓ − 1)(m + 2ℓ
+ 1)xⱼxₖˢT_{−m−2ℓ−3} + (−1)^{ℓ+1} 2(m + 2ℓ)(2ℓ + 2)/C(m, ℓ + 1) a_m ω(eₖ∂ⱼ∂^{2ℓ}δ + eⱼ∂ₖ∂^{2ℓ}δ) +
(−1)ˡ 2(m + 2ℓ)(2ℓ + 2)(2ℓ)/C(m, ℓ + 1) a_m ω∂ⱼ∂ₖ∂^{2ℓ−1}δ` (`j ≠ k`), and `∂ⱼ²ˢT_{−m−2ℓ+1}` has the
further terms `−(m + 2ℓ − 1)ˢT_{−m−2ℓ−1} + (−1)^{ℓ+1}(2ℓ + 2)(m + 2ℓ − 2)/C(m, ℓ + 1) a_m
ω∂^{2ℓ+1}δ`. -/
theorem section_9_4_mem_sCoordDerivClass2_signumT_exceptional {m : ℕ} (hm : 0 < m) (l : ℕ)
    (j k : Fin m) : (((m : ℂ) + 2 * l + 1) * (m + 2 * l + 3)) • sCoordMul k
    (sCoordMul j (signumT m (-(m : ℂ) - 2 * l - 5))) +
    (((-1) ^ (l + 2) * 2 * (m + 2 * l + 2) * (2 * l + 4) / cmlCoeff m (l + 2) * sphereArea m : ℝ) :
    ℂ) • omegaD
    (lmulD (cliffordE k) (coordDerivD j (diracDeltaPow m (2 * l + 2))) + lmulD (cliffordE j)
    (coordDerivD k (diracDeltaPow m (2 * l + 2)))) +
    (((-1) ^ (l + 1) * 2 * (m + 2 * l + 2) * (2 * l + 4) * (2 * l + 2) / cmlCoeff m (l + 2) *
    sphereArea m : ℝ) : ℂ) • omegaD (coordDerivD j (coordDerivD k (diracDeltaPow m (2 * l + 1)))) +
    (if j = k then -((m : ℂ) + 2 * l + 1) • signumT m (-(m : ℂ) - 2 * l - 3) +
    (((-1) ^ (l + 2) * (2 * l + 4) * (m + 2 * l) / cmlCoeff m (l + 2) * sphereArea m : ℝ) : ℂ) •
    omegaD (diracDeltaPow m (2 * l + 3)) else 0) ∈ sCoordDerivClass2 k j
    (signumT m (-(m : ℂ) - 2 * l - 1)) :=
  mem_sCoordDerivClass2_signumT_exceptional hm l j k

/-- **[Bra25, §9.4]**, `λ = −m + 1`: `∂ₖ∂ⱼˢT_{−m+1} ∋ (m − 1)(m + 1)xₖxⱼˢT_{−m−3} − 2/(m + 2) a_m
ω(eₖ∂ⱼδ + eⱼ∂ₖδ)` (`j ≠ k`), and `∂ⱼ²ˢT_{−m+1}` has the further terms
`−(m − 1)ˢT_{−m−1} − (m − 2)/(m(m + 2)) a_m ω∂δ`. -/
theorem section_9_4_mem_sCoordDerivClass2_signumT_one_sub {m : ℕ} (hm : 0 < m) (j k : Fin m) :
    (((m : ℂ) - 1) * (m + 1)) • sCoordMul k (sCoordMul j (signumT m (-(m : ℂ) - 3))) -
    ((2 / (m + 2) * sphereArea m : ℝ) : ℂ) • omegaD
    (lmulD (cliffordE k) (coordDerivD j (deltaD m)) + lmulD (cliffordE j)
    (coordDerivD k (deltaD m))) +
    (if j = k then -((m : ℂ) - 1) • signumT m (-(m : ℂ) - 1) -
    (((m - 2) / (m * (m + 2)) * sphereArea m : ℝ) : ℂ) • omegaD (diracDeltaPow m 1) else 0) ∈
    sCoordDerivClass2 k j (signumT m (1 - m)) :=
  mem_sCoordDerivClass2_signumT_one_sub hm j k

/-! ### §10.1: integer powers of `x` as regular (signum)distributions (pp. 55–57) -/

/-- **[Bra25, §10.1]**, `2ℓ ≥ −m + 1`: `⟨x^{2ℓ}, φ⟩ = (−1)^ℓ ∫ r^{2ℓ}φ = (−1)^ℓ⟨T_{2ℓ}, φ⟩`, the
function `x^{2ℓ} = (−1)^ℓ r^{2ℓ}` being `cliffordVec_pow_two_mul`. -/
theorem section_10_1 {m : ℕ} (hm : 0 < m) {l : ℤ} (hl : -(m : ℤ) < 2 * l)
    (φ : 𝓓(euclideanOpens m, ℝ)) : fpPow m (2 * l) φ =
    ((-1 : ℂ) ^ l * ((∫ y, euclideanNorm y ^ ((2 * l : ℤ) : ℝ) * φ y : ℝ) : ℂ)) •
    (1 : ComplexClifford m) :=
  fpPow_two_mul_apply_eq_integral hm hl φ

/-- **[Bra25, §10.1]**, `2ℓ ≥ −m`: `⟨x^{2ℓ+1}, φ⟩ = (−1)^ℓ ∫ ω r^{2ℓ+1}φ = (−1)^ℓ⟨U_{2ℓ+1}, φ⟩`,
the function `x^{2ℓ+1} = (−1)^ℓ r^{2ℓ}x` being `cliffordVec_pow_two_mul_add_one`. -/
theorem section_10_1_fpPow_two_mul_add_one_apply_eq_integral {m : ℕ} (hm : 0 < m) {l : ℤ}
    (hl : -(m : ℤ) < 2 * l + 1) (φ : 𝓓(euclideanOpens m, ℝ)) : fpPow m (2 * l + 1) φ = ∑ j,
    ((-1 : ℂ) ^ l *
    ((∫ y, y j / euclideanNorm y * (euclideanNorm y ^ ((2 * l + 1 : ℤ) : ℝ) * φ y) : ℝ) : ℂ)) •
    cliffordE j :=
  fpPow_two_mul_add_one_apply_eq_integral hm hl φ

/-- **[Bra25, §10.1]**, `2ℓ ≥ −m + 1`: `⟨ˢx^{2ℓ}, ωφ⟩ = (−1)^ℓ ∫ ω r^{2ℓ}φ = (−1)^ℓ⟨ˢT_{2ℓ}, ωφ⟩`.
-/
theorem section_10_1_sFpPow_two_mul_apply_eq_integral {m : ℕ} (hm : 0 < m) {l : ℤ}
    (hl : -(m : ℤ) < 2 * l) (φ : 𝓓(euclideanOpens m, ℝ)) : sFpPow m (2 * l) φ = ∑ j,
    ((-1 : ℂ) ^ l *
    ((∫ y, y j / euclideanNorm y * (euclideanNorm y ^ ((2 * l : ℤ) : ℝ) * φ y) : ℝ) : ℂ)) •
    cliffordE j :=
  sFpPow_two_mul_apply_eq_integral hm hl φ

/-- **[Bra25, §10.1]**, `2ℓ ≥ −m`: `⟨ˢx^{2ℓ+1}, ωφ⟩ = (−1)^{ℓ+1} ∫ r^{2ℓ+1}φ = (−1)^ℓ⟨ˢU_{2ℓ+1},
ωφ⟩`. -/
theorem section_10_1_sFpPow_two_mul_add_one_apply_eq_integral {m : ℕ} (hm : 0 < m) {l : ℤ}
    (hl : -(m : ℤ) < 2 * l + 1) (φ : 𝓓(euclideanOpens m, ℝ)) : sFpPow m (2 * l + 1) φ =
    ((-1 : ℂ) ^ (l + 1) * ((∫ y, euclideanNorm y ^ ((2 * l + 1 : ℤ) : ℝ) * φ y : ℝ) : ℂ)) •
    (1 : ComplexClifford m) :=
  sFpPow_two_mul_add_one_apply_eq_integral hm hl φ

/-- **[Bra25, §10.1]**: `(x^{2ℓ})^∨ = ωx^{2ℓ} = (−1)^ℓ ˢU_{2ℓ}`. -/
theorem section_10_1_vee_fpPow_two_mul {m : ℕ} (l : ℤ) : vee (fpPow m (2 * l)) = ((-1 : ℂ) ^ l) •
    signumU m (2 * l) :=
  vee_fpPow_two_mul l

/-- **[Bra25, §10.1]**: `(x^{2ℓ+1})^∨ = ωx^{2ℓ+1} = (−1)^{ℓ+1} ˢT_{2ℓ+1}`. -/
theorem section_10_1_vee_fpPow_two_mul_add_one {m : ℕ} (l : ℤ) : vee (fpPow m (2 * l + 1)) =
    ((-1 : ℂ) ^ (l + 1)) • signumT m (2 * l + 1) :=
  vee_fpPow_two_mul_add_one l

/-- **[Bra25, §10.1]**: `(ˢx^{2ℓ})^∧ = −ωˢx^{2ℓ} = (−1)^{ℓ+1} U_{2ℓ}`. -/
theorem section_10_1_wedge_sFpPow_two_mul {m : ℕ} (l : ℤ) : wedge (sFpPow m (2 * l)) =
    ((-1 : ℂ) ^ (l + 1)) • distU m (2 * l) :=
  wedge_sFpPow_two_mul l

/-- **[Bra25, §10.1]**: `(ˢx^{2ℓ+1})^∧ = −ωˢx^{2ℓ+1} = (−1)^ℓ T_{2ℓ+1}`. -/
theorem section_10_1_wedge_sFpPow_two_mul_add_one {m : ℕ} (l : ℤ) : wedge (sFpPow m (2 * l + 1)) =
    ((-1 : ℂ) ^ l) • distT m (2 * l + 1) :=
  wedge_sFpPow_two_mul_add_one l

/-- **[Bra25, §10.1]**, `2ℓ − 1 ≥ −m + 1`: `∂x^{2ℓ} = −(2ℓ)x^{2ℓ−1}`,
`Dx^{2ℓ} ∋ −(m + 2ℓ − 1)x^{2ℓ−1}`, and for the associated signumdistributions
`D(ωx^{2ℓ}) = −(2ℓ)(ωx^{2ℓ−1})`, `∂(ωx^{2ℓ}) ∋ −(m + 2ℓ − 1)(ωx^{2ℓ−1})`. -/
theorem section_10_1_diracD_fpPow_two_mul {m : ℕ} {l : ℤ} (hl : -(m : ℤ) + 1 ≤ 2 * l - 1) : diracD
    (fpPow m (2 * l)) = -(2 * (l : ℂ)) • fpPow m (2 * l - 1) ∧ -((m : ℂ) + 2 * l - 1) • fpPow m
    (2 * l - 1) ∈ signumDiracD (fpPow m (2 * l)) ∧ sDirac (vee (fpPow m (2 * l))) = -(2 * (l : ℂ)) •
    vee (fpPow m (2 * l - 1)) ∧ -((m : ℂ) + 2 * l - 1) • vee (fpPow m (2 * l - 1)) ∈ sDiracClass
    (vee (fpPow m (2 * l))) :=
  diracD_fpPow_two_mul hl

/-- **[Bra25, §10.1]**, `2ℓ ≥ −m + 1`: `∂x^{2ℓ+1} = −(m + 2ℓ)x^{2ℓ}`,
`Dx^{2ℓ+1} ∋ −(2ℓ + 1)x^{2ℓ}`, and `D(ωx^{2ℓ+1}) = −(m + 2ℓ)(ωx^{2ℓ})`,
`∂(ωx^{2ℓ+1}) ∋ −(2ℓ + 1)(ωx^{2ℓ})`. -/
theorem section_10_1_diracD_fpPow_two_mul_add_one {m : ℕ} {l : ℤ} (hl : -(m : ℤ) + 1 ≤ 2 * l) :
    diracD (fpPow m (2 * l + 1)) = -((m : ℂ) + 2 * l) • fpPow m (2 * l) ∧ -(2 * (l : ℂ) + 1) • fpPow
    m (2 * l) ∈ signumDiracD (fpPow m (2 * l + 1)) ∧ sDirac (vee (fpPow m (2 * l + 1))) =
    -((m : ℂ) + 2 * l) • vee (fpPow m (2 * l)) ∧ -(2 * (l : ℂ) + 1) • vee (fpPow m (2 * l)) ∈
    sDiracClass (vee (fpPow m (2 * l + 1))) :=
  diracD_fpPow_two_mul_add_one hl

/-- **[Bra25, §10.1]**, `2ℓ − 1 ≥ −m + 1`: `∂ˢx^{2ℓ} ∋ −(2ℓ)ˢx^{2ℓ−1}`,
`Dˢx^{2ℓ} = −(m + 2ℓ − 1)ˢx^{2ℓ−1}`, and for the associated distributions (`ωˢx = −(ˢx)^∧`)
`D(ωˢx^{2ℓ}) ∋ −(2ℓ)(ωˢx^{2ℓ−1})`, `∂(ωˢx^{2ℓ}) = −(m + 2ℓ − 1)(ωˢx^{2ℓ−1})`. -/
theorem section_10_1_sDirac_sFpPow_two_mul {m : ℕ} {l : ℤ} (hl : -(m : ℤ) + 1 ≤ 2 * l - 1) :
    -(2 * (l : ℂ)) • sFpPow m (2 * l - 1) ∈ sDiracClass (sFpPow m (2 * l)) ∧ sDirac
    (sFpPow m (2 * l)) = -((m : ℂ) + 2 * l - 1) • sFpPow m (2 * l - 1) ∧ -(2 * (l : ℂ)) • -wedge
    (sFpPow m (2 * l - 1)) ∈ signumDiracD (-wedge (sFpPow m (2 * l))) ∧ diracD
    (-wedge (sFpPow m (2 * l))) = -((m : ℂ) + 2 * l - 1) • -wedge (sFpPow m (2 * l - 1)) :=
  sDirac_sFpPow_two_mul hl

/-- **[Bra25, §10.1]**, `2ℓ ≥ −m + 1`: `∂ˢx^{2ℓ+1} ∋ −(m + 2ℓ)ˢx^{2ℓ}`,
`Dˢx^{2ℓ+1} = −(2ℓ + 1)ˢx^{2ℓ}`, and `D(ωˢx^{2ℓ+1}) ∋ −(m + 2ℓ)(ωˢx^{2ℓ})`,
`∂(ωˢx^{2ℓ+1}) = −(2ℓ + 1)(ωˢx^{2ℓ})`. -/
theorem section_10_1_sDirac_sFpPow_two_mul_add_one {m : ℕ} {l : ℤ} (hl : -(m : ℤ) + 1 ≤ 2 * l) :
    -((m : ℂ) + 2 * l) • sFpPow m (2 * l) ∈ sDiracClass (sFpPow m (2 * l + 1)) ∧ sDirac
    (sFpPow m (2 * l + 1)) = -(2 * (l : ℂ) + 1) • sFpPow m (2 * l) ∧ -((m : ℂ) + 2 * l) • -wedge
    (sFpPow m (2 * l)) ∈ signumDiracD (-wedge (sFpPow m (2 * l + 1))) ∧ diracD
    (-wedge (sFpPow m (2 * l + 1))) = -(2 * (l : ℂ) + 1) • -wedge (sFpPow m (2 * l)) :=
  sDirac_sFpPow_two_mul_add_one hl

/-! ### §10.2: integer powers of `x` as finite part (signum)distributions (p. 57) -/

/-- **[Bra25, §10.2]**: `x⁻¹Fp x^{2ℓ} ∋ Fp x^{2ℓ−1}`, for every `ℓ ∈ ℤ`. -/
theorem section_10_2 {m : ℕ} (l : ℤ) : fpPow m (2 * l - 1) ∈ divX (fpPow m (2 * l)) :=
  fpPow_two_mul_sub_one_mem_divX l

/-- **[Bra25, §10.2]**: `x⁻¹Fp x^{2ℓ+1} ∋ Fp x^{2ℓ}`, for every `ℓ ∈ ℤ` (the source's restriction
`2ℓ ≠ −m` marks the case where the source writes the class `[Fp x^{−m}]`, the next statement). -/
theorem section_10_2_fpPow_two_mul_mem_divX {m : ℕ} (l : ℤ) : fpPow m (2 * l) ∈ divX
    (fpPow m (2 * l + 1)) :=
  fpPow_two_mul_mem_divX l

/-- **[Bra25, §10.2]**, `m` even: `x⁻¹Fp x^{−m+1} = [Fp x^{−m}] ∋ Fp x^{−m} + δc` for all `c` (true
for every `m`). -/
theorem section_10_2_fpPow_neg_add_deltaD_mem_divX {m : ℕ} (c : ComplexClifford m) : fpPow m
    (-(m : ℤ)) + rmulD c (deltaD m) ∈ divX (fpPow m (-(m : ℤ) + 1)) :=
  fpPow_neg_add_deltaD_mem_divX c

/-- **[Bra25, Definition 13, p. 57]**: `Fp x^{2ℓ} = (−1)^ℓ T_{2ℓ}`. -/
theorem definition_13 {m : ℕ} (l : ℤ) : fpPow m (2 * l) = ((-1 : ℂ) ^ l) • distT m (2 * l) :=
  fpPow_two_mul l

/-- **[Bra25, Definition 13, p. 57]**: `Fp x^{2ℓ+1} = (−1)^ℓ U_{2ℓ+1}`. -/
theorem definition_13_odd {m : ℕ} (l : ℤ) : fpPow m (2 * l + 1) = ((-1 : ℂ) ^ l) • distU m
    (2 * l + 1) :=
  fpPow_two_mul_add_one l

/-- **[Bra25, Definition 13, p. 57]**: `Fp ˢx^{2ℓ} = (−1)^ℓ ˢT_{2ℓ}`. -/
theorem definition_13_signum {m : ℕ} (l : ℤ) : sFpPow m (2 * l) = ((-1 : ℂ) ^ l) • signumT m
    (2 * l) :=
  sFpPow_two_mul l

/-- **[Bra25, Definition 13, p. 57]**: `Fp ˢx^{2ℓ+1} = (−1)^ℓ ˢU_{2ℓ+1}`. -/
theorem definition_13_signum_odd {m : ℕ} (l : ℤ) : sFpPow m (2 * l + 1) = ((-1 : ℂ) ^ l) • signumU m
    (2 * l + 1) :=
  sFpPow_two_mul_add_one l

/-- **[Bra25, Definition 13, p. 57]**: `(Fp x^{2ℓ})^∨ = (−1)^ℓ ˢU_{2ℓ}`,
`(Fp x^{2ℓ+1})^∨ = (−1)^{ℓ+1}ˢT_{2ℓ+1}`, `(Fp ˢx^{2ℓ})^∧ = (−1)^{ℓ+1}U_{2ℓ}`,
`(Fp ˢx^{2ℓ+1})^∧ = (−1)^ℓ T_{2ℓ+1}`, for every `ℓ ∈ ℤ`. -/
theorem definition_13_vee_wedge {m : ℕ} (l : ℤ) : vee (fpPow m (2 * l)) = ((-1 : ℂ) ^ l) • signumU m
    (2 * l) ∧ vee (fpPow m (2 * l + 1)) = ((-1 : ℂ) ^ (l + 1)) • signumT m (2 * l + 1) ∧ wedge
    (sFpPow m (2 * l)) = ((-1 : ℂ) ^ (l + 1)) • distU m (2 * l) ∧ wedge (sFpPow m (2 * l + 1)) =
    ((-1 : ℂ) ^ l) • distT m (2 * l + 1) :=
  fpPow_vee_wedge l

/-! ### §10.3: complex powers of `x` as distributions (pp. 57–62) -/

/-- **[Bra25, §10.3]**, `m` odd: `(ix)^{−m−2ℓ} = iU_{−m−2ℓ}` and `(ix)^{−m−2ℓ−1} = T_{−m−2ℓ−1}`. -/
theorem section_10_3 {m : ℕ} (hm : Odd m) (l : ℕ) : ixPow m (-(m : ℂ) - 2 * l) = Complex.I • distU m
    (-(m : ℂ) - 2 * l) ∧ ixPow m (-(m : ℂ) - 2 * l - 1) = distT m (-(m : ℂ) - 2 * l - 1) :=
  ixPow_odd_dim hm l

/-- **[Bra25, §10.3]**, `m` even: `(ix)^{−m−2ℓ} = T_{−m−2ℓ}` and `(ix)^{−m−2ℓ−1} = iU_{−m−2ℓ−1}`.
-/
theorem section_10_3_ixPow_even_dim {m : ℕ} (hm : Even m) (l : ℕ) : ixPow m (-(m : ℂ) - 2 * l) =
    distT m (-(m : ℂ) - 2 * l) ∧ ixPow m (-(m : ℂ) - 2 * l - 1) = Complex.I • distU m
    (-(m : ℂ) - 2 * l - 1) :=
  ixPow_even_dim hm l

/-- **[Bra25, §10.3]**, holomorphy off the integers: the coefficients `λ ↦ ½(1 + e^{iπλ})⟨T_λ, φ⟩`
and `λ ↦ i½(1 − e^{iπλ})⟨U_λ, φ⟩ⱼ` of `(ix)^λ` are analytic at every `λ ∉ ℤ`. -/
theorem section_10_3_analyticAt_ixPow_coeff {m : ℕ} {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hcs : HasCompactSupport φ) {z : ℂ} (hz : z ∉ Set.range (Int.cast : ℤ → ℂ)) : AnalyticAt ℂ
    (fun s => (1 + Complex.exp (Real.pi * Complex.I * s)) / 2 * radialFamilyT m s φ) z ∧ ∀ j,
    AnalyticAt ℂ
    (fun s => Complex.I * ((1 - Complex.exp (Real.pi * Complex.I * s)) / 2) * radialFamilyU m j s φ)
    z :=
  analyticAt_ixPow_coeff hφ hcs hz

/-- **[Bra25, §10.3]**, `λ = −m + 1`, `m` odd: `(ix)^{−m+1} = T_{−m+1}`,
`∂(ix)^{−m+1} = (−m + 1)U_{−m}`, `∂Fp x^{−m+1} = (m − 1)Fp x^{−m}`, `D(ix)^{−m+1} = DT_{−m+1} ∋ 0`,
`D Fp x^{−m+1} ∋ 0`. -/
theorem section_10_3_ixPow_one_sub_of_odd {m : ℕ} {k : ℕ} (hk : m = 2 * k + 1) : ixPow m (1 - m) =
    distT m (1 - m) ∧ diracD (ixPow m (1 - m)) = (-(m : ℂ) + 1) • distU m (-(m : ℂ)) ∧ diracD
    (fpPow m (-(m : ℤ) + 1)) = ((m : ℂ) - 1) • fpPow m (-(m : ℤ)) ∧ (0 : CliffordDist m) ∈
    signumDiracD (ixPow m (1 - m)) ∧ (0 : CliffordDist m) ∈ signumDiracD (fpPow m (-(m : ℤ) + 1)) :=
  ixPow_one_sub_of_odd hk

/-- **[Bra25, §10.3]**, `λ = −m + 1`, `m` even: `(ix)^{−m+1} = iU_{−m+1}`,
`∂(ix)^{−m+1} = i(−a_m)δ`, `∂Fp x^{−m+1} = (−1)^{m/2+1}a_mδ`,
`D(ix)^{−m+1} = iDU_{−m+1} ∋ i(m − 1)T_{−m} − ia_mδ`, and
`D Fp x^{−m+1} ∋ (m − 1)Fp x^{−m} + (−1)^{m/2+1}a_mδ` (the source's sign `(−1)^{−m/2+1}`). -/
theorem section_10_3_ixPow_one_sub_of_even {m : ℕ} {k : ℕ} (hk : m = 2 * k) (hm : 0 < m) : ixPow m
    (1 - m) = Complex.I • distU m (1 - m) ∧ diracD (ixPow m (1 - m)) = Complex.I •
    (-((sphereArea m : ℝ) : ℂ) • deltaD m) ∧ diracD (fpPow m (-(m : ℤ) + 1)) =
    ((-1 : ℂ) ^ (m / 2 + 1) * ((sphereArea m : ℝ) : ℂ)) • deltaD m ∧ Complex.I •
    (((m : ℂ) - 1) • distT m (-(m : ℂ)) - ((sphereArea m : ℝ) : ℂ) • deltaD m) ∈ signumDiracD
    (ixPow m (1 - m)) ∧ ((m : ℂ) - 1) • fpPow m (-(m : ℤ)) +
    ((-1 : ℂ) ^ (m / 2 + 1) * ((sphereArea m : ℝ) : ℂ)) • deltaD m ∈ signumDiracD
    (fpPow m (-(m : ℤ) + 1)) :=
  ixPow_one_sub_of_even hk hm

/-- **[Bra25, §10.3]**, `λ = −m`, `m` odd: `(ix)^{−m} = iU_{−m}`, `∂(ix)^{−m} = iT_{−m−1}`,
`∂Fp x^{−m} = Fp x^{−m−1}`, `D(ix)^{−m} = iDU_{−m} ∋ imT_{−m−1}`, `D Fp x^{−m} ∋ m Fp x^{−m−1}`. -/
theorem section_10_3_ixPow_neg_of_odd {m : ℕ} {k : ℕ} (hk : m = 2 * k + 1) : ixPow m (-(m : ℂ)) =
    Complex.I • distU m (-(m : ℂ)) ∧ diracD (ixPow m (-(m : ℂ))) = Complex.I • distT m
    (-(m : ℂ) - 1) ∧ diracD (fpPow m (-(m : ℤ))) = fpPow m (-(m : ℤ) - 1) ∧ Complex.I •
    ((m : ℂ) • distT m (-(m : ℂ) - 1)) ∈ signumDiracD (ixPow m (-(m : ℂ))) ∧ (m : ℂ) • fpPow m
    (-(m : ℤ) - 1) ∈ signumDiracD (fpPow m (-(m : ℤ))) :=
  ixPow_neg_of_odd hk

/-- **[Bra25, §10.3]**, `λ = −m`, `m` even: `(ix)^{−m} = T_{−m}`,
`∂(ix)^{−m} = (−m)U_{−m−1} − (1/m)a_m∂δ`, `∂Fp x^{−m} = m Fp x^{−m−1} + (−1)^{m/2+1}(1/m)a_m∂δ`,
`D(ix)^{−m} = DT_{−m} ∋ −U_{−m−1} − (1/m)a_m∂δ`, and
`D Fp x^{−m} ∋ Fp x^{−m−1} + (−1)^{m/2+1}(1/m)a_m∂δ` (the source's sign `(−1)^{−m/2+1}`). -/
theorem section_10_3_ixPow_neg_of_even {m : ℕ} {k : ℕ} (hk : m = 2 * k) (hm : 0 < m) : ixPow m
    (-(m : ℂ)) = distT m (-(m : ℂ)) ∧ diracD (ixPow m (-(m : ℂ))) = -(m : ℂ) • distU m
    (-(m : ℂ) - 1) - ((sphereArea m / m : ℝ) : ℂ) • diracDeltaPow m 1 ∧ diracD (fpPow m (-(m : ℤ)))
    = (m : ℂ) • fpPow m (-(m : ℤ) - 1) + ((-1 : ℂ) ^ (m / 2 + 1) * ((sphereArea m / m : ℝ) : ℂ)) •
    diracDeltaPow m 1 ∧ -distU m (-(m : ℂ) - 1) - ((sphereArea m / m : ℝ) : ℂ) • diracDeltaPow m 1 ∈
    signumDiracD (ixPow m (-(m : ℂ))) ∧ fpPow m (-(m : ℤ) - 1) +
    ((-1 : ℂ) ^ (m / 2 + 1) * ((sphereArea m / m : ℝ) : ℂ)) • diracDeltaPow m 1 ∈ signumDiracD
    (fpPow m (-(m : ℤ))) :=
  ixPow_neg_of_even hk hm

/-- **[Bra25, §10.3]**, `λ = −m − 2ℓ`, `m` odd: `(ix)^{−m−2ℓ} = iU_{−m−2ℓ}`,
`∂(ix)^{−m−2ℓ} = i(2ℓ + 1)T_{−m−2ℓ−1}`, `∂Fp x^{−m−2ℓ} = (2ℓ + 1)Fp x^{−m−2ℓ−1}`,
`D(ix)^{−m−2ℓ} = iDU_{−m−2ℓ} ∋ i(m + 2ℓ)T_{−m−2ℓ−1}`, `D Fp x^{−m−2ℓ} ∋ (m + 2ℓ)Fp x^{−m−2ℓ−1}`. -/
theorem section_10_3_ixPow_exceptional_of_odd {m : ℕ} {k : ℕ} (hk : m = 2 * k + 1) (l : ℕ) : ixPow m
    (-(m : ℂ) - 2 * l) = Complex.I • distU m (-(m : ℂ) - 2 * l) ∧ diracD
    (ixPow m (-(m : ℂ) - 2 * l)) = Complex.I • ((2 * (l : ℂ) + 1) • distT m (-(m : ℂ) - 2 * l - 1))
    ∧ diracD (fpPow m (-(m : ℤ) - 2 * l)) = (2 * (l : ℂ) + 1) • fpPow m (-(m : ℤ) - 2 * l - 1) ∧
    Complex.I • (((m : ℂ) + 2 * l) • distT m (-(m : ℂ) - 2 * l - 1)) ∈ signumDiracD
    (ixPow m (-(m : ℂ) - 2 * l)) ∧ ((m : ℂ) + 2 * l) • fpPow m (-(m : ℤ) - 2 * l - 1) ∈ signumDiracD
    (fpPow m (-(m : ℤ) - 2 * l)) :=
  ixPow_exceptional_of_odd hk l

/-- **[Bra25, §10.3]**, `λ = −m − 2ℓ`, `m` even: `(ix)^{−m−2ℓ} = T_{−m−2ℓ}`, `∂(ix)^{−m−2ℓ} = (−m −
2ℓ)U_{−m−2ℓ−1} + (−1)^{ℓ+1}a_m/C(m, ℓ) ∂^{2ℓ+1}δ`, `∂Fp x^{−m−2ℓ} = (m + 2ℓ)Fp x^{−m−2ℓ−1} +
(−1)^{m/2+1}a_m/C(m, ℓ) ∂^{2ℓ+1}δ`, `D(ix)^{−m−2ℓ} = DT_{−m−2ℓ} ∋ −(2ℓ + 1)U_{−m−2ℓ−1} +
(−1)^{ℓ+1}a_m/C(m, ℓ) ∂^{2ℓ+1}δ`, and `D Fp x^{−m−2ℓ} ∋ (2ℓ + 1)Fp x^{−m−2ℓ−1} +
(−1)^{m/2+1}a_m/C(m, ℓ) ∂^{2ℓ+1}δ` (the source's sign `(−1)^{−m/2+1}`). -/
theorem section_10_3_ixPow_exceptional_of_even {m : ℕ} {k : ℕ} (hk : m = 2 * k) (hm : 0 < m) (l : ℕ)
    : ixPow m (-(m : ℂ) - 2 * l) = distT m (-(m : ℂ) - 2 * l) ∧ diracD (ixPow m (-(m : ℂ) - 2 * l))
    = -((m : ℂ) + 2 * l) • distU m (-(m : ℂ) - 2 * l - 1) +
    (((-1) ^ (l + 1) * sphereArea m / cmlCoeff m l : ℝ) : ℂ) • diracDeltaPow m (2 * l + 1) ∧ diracD
    (fpPow m (-(m : ℤ) - 2 * l)) = ((m : ℂ) + 2 * l) • fpPow m (-(m : ℤ) - 2 * l - 1) +
    ((-1 : ℂ) ^ (m / 2 + 1) * ((sphereArea m / cmlCoeff m l : ℝ) : ℂ)) • diracDeltaPow m (2 * l + 1)
    ∧ -(2 * (l : ℂ) + 1) • distU m (-(m : ℂ) - 2 * l - 1) +
    (((-1) ^ (l + 1) * sphereArea m / cmlCoeff m l : ℝ) : ℂ) • diracDeltaPow m (2 * l + 1) ∈
    signumDiracD (ixPow m (-(m : ℂ) - 2 * l)) ∧ (2 * (l : ℂ) + 1) • fpPow m (-(m : ℤ) - 2 * l - 1) +
    ((-1 : ℂ) ^ (m / 2 + 1) * ((sphereArea m / cmlCoeff m l : ℝ) : ℂ)) • diracDeltaPow m (2 * l + 1)
    ∈ signumDiracD (fpPow m (-(m : ℤ) - 2 * l)) :=
  ixPow_exceptional_of_even hk hm l

/-- **[Bra25, §10.3]**, `λ = −m − 2ℓ − 1`, `m` odd: `(ix)^{−m−2ℓ−1} = T_{−m−2ℓ−1}`,
`∂(ix)^{−m−2ℓ−1} = −(m + 2ℓ + 1)U_{−m−2ℓ−2}`, `∂Fp x^{−m−2ℓ−1} = (m + 2ℓ + 1)Fp x^{−m−2ℓ−2}`,
`D(ix)^{−m−2ℓ−1} = DT_{−m−2ℓ−1} ∋ −(2ℓ + 2)U_{−m−2ℓ−2}`,
`D Fp x^{−m−2ℓ−1} ∋ (2ℓ + 2)Fp x^{−m−2ℓ−2}`. -/
theorem section_10_3_ixPow_exceptional_sub_one_of_odd {m : ℕ} {k : ℕ} (hk : m = 2 * k + 1) (l : ℕ) :
    ixPow m (-(m : ℂ) - 2 * l - 1) = distT m (-(m : ℂ) - 2 * l - 1) ∧ diracD
    (ixPow m (-(m : ℂ) - 2 * l - 1)) = -((m : ℂ) + 2 * l + 1) • distU m (-(m : ℂ) - 2 * l - 2) ∧
    diracD (fpPow m (-(m : ℤ) - 2 * l - 1)) = ((m : ℂ) + 2 * l + 1) • fpPow m (-(m : ℤ) - 2 * l - 2)
    ∧ -(2 * (l : ℂ) + 2) • distU m (-(m : ℂ) - 2 * l - 2) ∈ signumDiracD
    (ixPow m (-(m : ℂ) - 2 * l - 1)) ∧ (2 * (l : ℂ) + 2) • fpPow m (-(m : ℤ) - 2 * l - 2) ∈
    signumDiracD (fpPow m (-(m : ℤ) - 2 * l - 1)) :=
  ixPow_exceptional_sub_one_of_odd hk l

/-- **[Bra25, §10.3]**, `λ = −m − 2ℓ − 1`, `m` even: `(ix)^{−m−2ℓ−1} = iU_{−m−2ℓ−1}`,
`∂(ix)^{−m−2ℓ−1} = i(2ℓ + 2)T_{−m−2ℓ−2} + i(−1)^ℓ(m + 2ℓ + 2)/C(m, ℓ + 1) a_m∂^{2ℓ+2}δ`, `∂Fp
x^{−m−2ℓ−1} = (2ℓ + 2)Fp x^{−m−2ℓ−2} + (−1)^{m/2+1}(m + 2ℓ + 2)/C(m, ℓ + 1) a_m∂^{2ℓ+2}δ`,
`D(ix)^{−m−2ℓ−1} = iDU_{−m−2ℓ−1} ∋ i(m + 2ℓ + 1)T_{−m−2ℓ−2} + i(−1)^ℓ(m + 2ℓ + 2)/C(m, ℓ + 1)
a_m∂^{2ℓ+2}δ`, and `D Fp x^{−m−2ℓ−1} ∋ (m + 2ℓ + 1)Fp x^{−m−2ℓ−2} + (−1)^{m/2+1}(m + 2ℓ + 2)/C(m, ℓ
+ 1) a_m∂^{2ℓ+2}δ` (the source's sign `(−1)^{−m/2−1}`). -/
theorem section_10_3_ixPow_exceptional_sub_one_of_even {m : ℕ} {k : ℕ} (hk : m = 2 * k) (hm : 0 < m)
    (l : ℕ) : ixPow m (-(m : ℂ) - 2 * l - 1) = Complex.I • distU m (-(m : ℂ) - 2 * l - 1) ∧ diracD
    (ixPow m (-(m : ℂ) - 2 * l - 1)) = Complex.I •
    ((2 * (l : ℂ) + 2) • distT m (-(m : ℂ) - 2 * l - 2) +
    (((-1) ^ l * (m + 2 * l + 2) * sphereArea m / cmlCoeff m (l + 1) : ℝ) : ℂ) • diracDeltaPow m
    (2 * l + 2)) ∧ diracD (fpPow m (-(m : ℤ) - 2 * l - 1)) = (2 * (l : ℂ) + 2) • fpPow m
    (-(m : ℤ) - 2 * l - 2) +
    ((-1 : ℂ) ^ (m / 2 + 1) * (((m + 2 * l + 2) * sphereArea m / cmlCoeff m (l + 1) : ℝ) : ℂ)) •
    diracDeltaPow m (2 * l + 2) ∧ Complex.I •
    (((m : ℂ) + 2 * l + 1) • distT m (-(m : ℂ) - 2 * l - 2) +
    (((-1) ^ l * (m + 2 * l + 2) * sphereArea m / cmlCoeff m (l + 1) : ℝ) : ℂ) • diracDeltaPow m
    (2 * l + 2)) ∈ signumDiracD (ixPow m (-(m : ℂ) - 2 * l - 1)) ∧ ((m : ℂ) + 2 * l + 1) • fpPow m
    (-(m : ℤ) - 2 * l - 2) +
    ((-1 : ℂ) ^ (m / 2 + 1) * (((m + 2 * l + 2) * sphereArea m / cmlCoeff m (l + 1) : ℝ) : ℂ)) •
    diracDeltaPow m (2 * l + 2) ∈ signumDiracD (fpPow m (-(m : ℤ) - 2 * l - 1)) :=
  ixPow_exceptional_sub_one_of_even hk hm l

/-- **[Bra25, §10.3]**, `m` odd, corrected: at `λ₀ = −m − 2ℓ` the singularity of `(ix)^λ` is
removable, but `(ix)^λ → iU_{λ₀} − (iπ/2)(m + 2ℓ)/C(m, ℓ) a_m Δ^ℓδ`, not `(ix)^{λ₀} = iU_{λ₀}`: the
coefficient `½(1 + e^{iπλ})⟨T_λ, φ⟩` tends to `−(iπ/2) Res_{λ₀}⟨T_λ, φ⟩`, the coefficients
`i½(1 − e^{iπλ})⟨U_λ, φ⟩ⱼ` to `i⟨U_{λ₀}, φ⟩ⱼ`. -/
theorem section_10_3_tendsto_ixPow_coeff_of_odd {m : ℕ} {φ : EuclideanPoint m → ℝ} (hm : Odd m)
    (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) (l : ℕ) : Tendsto
    (fun s => (1 + Complex.exp (Real.pi * Complex.I * s)) / 2 * radialFamilyT m s φ)
    (𝓝[≠] (-(m : ℂ) - 2 * l))
    (𝓝
    (-(Real.pi * Complex.I / 2) *
    (((m + 2 * l) / cmlCoeff m l * sphereArea m * (hessianTrace^[l] φ) 0 : ℝ) : ℂ))) ∧ ∀ j, Tendsto
    (fun s => Complex.I * ((1 - Complex.exp (Real.pi * Complex.I * s)) / 2) * radialFamilyU m j s φ)
    (𝓝[≠] (-(m : ℂ) - 2 * l)) (𝓝 (Complex.I * radialFamilyU m j (-(m : ℂ) - 2 * l) φ)) :=
  tendsto_ixPow_coeff_of_odd hm hφ hcs l

/-- **[Bra25, Definition 14, p. 57]**: `(ix)^λ = ½(1 + e^{iπλ})T_λ + i½(1 − e^{iπλ})U_λ`. -/
theorem definition_14 (m : ℕ) (s : ℂ) :
    ixPow m s = ((1 + Complex.exp (Real.pi * Complex.I * s)) / 2) • distT m s +
      (Complex.I * ((1 - Complex.exp (Real.pi * Complex.I * s)) / 2)) • distU m s :=
  rfl

/-- **[Bra25, Remark 10, pp. 57–58]**: `(ix)^{2ℓ} = T_{2ℓ} = (−1)^ℓ Fp x^{2ℓ}` and
`(ix)^{2ℓ+1} = iU_{2ℓ+1} = i(−1)^ℓ Fp x^{2ℓ+1}`, `ℓ ∈ ℤ`. -/
theorem remark_10 {m : ℕ} (l : ℤ) : ixPow m (2 * l) = distT m (2 * l) ∧ distT m (2 * l) =
    ((-1 : ℂ) ^ l) • fpPow m (2 * l) ∧ ixPow m (2 * l + 1) = Complex.I • distU m (2 * l + 1) ∧
    Complex.I • distU m (2 * l + 1) = Complex.I • ((-1 : ℂ) ^ l) • fpPow m (2 * l + 1) :=
  ixPow_intCast l

/-- **[Bra25, (107), p. 58]**: `∂(ix)^λ = ½(1 − e^{iπ(λ−1)})∂T_λ + i½(1 + e^{iπ(λ−1)})∂U_λ =
(−i)λ(ix)^{λ−1} − ½i(m − 1)(1 − e^{iπλ})T_{λ−1}`, for every `λ` if `m` is odd, and for
`λ ∉ {−m + 1, −m, −m − 1, …}` if `m` is even. -/
theorem equation_105 {m : ℕ} {s : ℂ} (h : Odd m ∨ ∀ n : ℕ, s ≠ -(m : ℂ) + 1 - n) : diracD
    (ixPow m s) = ((1 - Complex.exp (Real.pi * Complex.I * (s - 1))) / 2) • diracD (distT m s) +
    (Complex.I * ((1 + Complex.exp (Real.pi * Complex.I * (s - 1))) / 2)) • diracD (distU m s) ∧
    diracD (ixPow m s) = (-Complex.I * s) • ixPow m (s - 1) -
    (Complex.I * (m - 1) * ((1 - Complex.exp (Real.pi * Complex.I * s)) / 2)) • distT m (s - 1) :=
  diracD_ixPow h

/-- **[Bra25, (108), p. 60]**: `D(ix)^λ ∋ ½(1 + e^{iπλ})(λ + m − 1)U_{λ−1} − i½(1 − e^{iπλ})λT_{λ−1}` (`D`
on distributions is a class), for every `λ` if `m` is odd, and for `λ ∉ {−m + 1, −m, −m − 1, …}` if
`m` is even. -/
theorem equation_106 {m : ℕ} {s : ℂ} (hm : 0 < m) (h : Odd m ∨ ∀ n : ℕ, s ≠ -(m : ℂ) + 1 - n) :
    ((1 + Complex.exp (Real.pi * Complex.I * s)) / 2 * (s + m - 1)) • distU m (s - 1) -
    (Complex.I * ((1 - Complex.exp (Real.pi * Complex.I * s)) / 2) * s) • distT m (s - 1) ∈
    signumDiracD (ixPow m s) :=
  mem_signumDiracD_ixPow hm h

/-! ### §10.4: complex powers of `x` as signumdistributions (pp. 62–65) -/

/-- **[Bra25, §10.4]**, `m` even: `ˢ(ix)^{−m−2ℓ} = ˢT_{−m−2ℓ}` and
`ˢ(ix)^{−m−2ℓ−1} = iˢU_{−m−2ℓ−1}`. -/
theorem section_10_4 {m : ℕ} (hm : Even m) (l : ℕ) : sIxPow m (-(m : ℂ) - 2 * l) = signumT m
    (-(m : ℂ) - 2 * l) ∧ sIxPow m (-(m : ℂ) - 2 * l - 1) = Complex.I • signumU m
    (-(m : ℂ) - 2 * l - 1) :=
  sIxPow_even_dim hm l

/-- **[Bra25, §10.4]**, `m` odd: `ˢ(ix)^{−m−2ℓ} = iˢU_{−m−2ℓ}` and
`ˢ(ix)^{−m−2ℓ−1} = ˢT_{−m−2ℓ−1}`. -/
theorem section_10_4_sIxPow_odd_dim {m : ℕ} (hm : Odd m) (l : ℕ) : sIxPow m (-(m : ℂ) - 2 * l) =
    Complex.I • signumU m (-(m : ℂ) - 2 * l) ∧ sIxPow m (-(m : ℂ) - 2 * l - 1) = signumT m
    (-(m : ℂ) - 2 * l - 1) :=
  sIxPow_odd_dim hm l

/-- **[Bra25, §10.4]**, `λ = −m + 1`, `m` even: `ˢ(ix)^{−m+1} = iˢU_{−m+1}`,
`∂ˢ(ix)^{−m+1} = i∂ˢU_{−m+1} ∋ 0`, `∂Fp ˢx^{−m+1} ∋ 0`, `Dˢ(ix)^{−m+1} = i(m − 1)ˢT_{−m}`,
`D Fp ˢx^{−m+1} = (m − 1)Fp ˢx^{−m}`. -/
theorem section_10_4_sIxPow_one_sub_of_even {m : ℕ} {k : ℕ} (hk : m = 2 * k) : sIxPow m (1 - m) =
    Complex.I • signumU m (1 - m) ∧ (0 : CliffordSignum m) ∈ sDiracClass (sIxPow m (1 - m)) ∧
    (0 : CliffordSignum m) ∈ sDiracClass (sFpPow m (-(m : ℤ) + 1)) ∧ sDirac (sIxPow m (1 - m)) =
    Complex.I • (((m : ℂ) - 1) • signumT m (-(m : ℂ))) ∧ sDirac (sFpPow m (-(m : ℤ) + 1)) =
    ((m : ℂ) - 1) • sFpPow m (-(m : ℤ)) :=
  sIxPow_one_sub_of_even hk

/-- **[Bra25, §10.4]**, `λ = −m + 1`, `m` odd: `ˢ(ix)^{−m+1} = ˢT_{−m+1}`,
`∂ˢ(ix)^{−m+1} ∋ −(m − 1)ˢU_{−m} + a_mωδ`,
`∂Fp ˢx^{−m+1} ∋ (m − 1)Fp ˢx^{−m} + (−1)^{(m−1)/2}a_mωδ`, `Dˢ(ix)^{−m+1} = a_mωδ`,
`D Fp ˢx^{−m+1} = (−1)^{(m−1)/2}a_mωδ` (the source's sign `(−1)^{(−m+1)/2}`). -/
theorem section_10_4_sIxPow_one_sub_of_odd {m : ℕ} {k : ℕ} (hk : m = 2 * k + 1) : sIxPow m (1 - m) =
    signumT m (1 - m) ∧ -((m : ℂ) - 1) • signumU m (-(m : ℂ)) + ((sphereArea m : ℝ) : ℂ) • omegaD
    (deltaD m) ∈ sDiracClass (sIxPow m (1 - m)) ∧ ((m : ℂ) - 1) • sFpPow m (-(m : ℤ)) +
    ((-1 : ℂ) ^ ((m - 1) / 2) * ((sphereArea m : ℝ) : ℂ)) • omegaD (deltaD m) ∈ sDiracClass
    (sFpPow m (-(m : ℤ) + 1)) ∧ sDirac (sIxPow m (1 - m)) = ((sphereArea m : ℝ) : ℂ) • omegaD
    (deltaD m) ∧ sDirac (sFpPow m (-(m : ℤ) + 1)) =
    ((-1 : ℂ) ^ ((m - 1) / 2) * ((sphereArea m : ℝ) : ℂ)) • omegaD (deltaD m) :=
  sIxPow_one_sub_of_odd hk

/-- **[Bra25, §10.4]**, `λ = −m`, `m` even: `ˢ(ix)^{−m} = ˢT_{−m}`, `∂ˢ(ix)^{−m} ∋ −mˢU_{−m−1}`,
`∂Fp ˢx^{−m} ∋ m Fp ˢx^{−m−1}`, `Dˢ(ix)^{−m} = −ˢU_{−m−1}`, `D Fp ˢx^{−m} = Fp ˢx^{−m−1}`. -/
theorem section_10_4_sIxPow_neg_of_even {m : ℕ} {k : ℕ} (hk : m = 2 * k) : sIxPow m (-(m : ℂ)) =
    signumT m (-(m : ℂ)) ∧ -(m : ℂ) • signumU m (-(m : ℂ) - 1) ∈ sDiracClass (sIxPow m (-(m : ℂ))) ∧
    (m : ℂ) • sFpPow m (-(m : ℤ) - 1) ∈ sDiracClass (sFpPow m (-(m : ℤ))) ∧ sDirac
    (sIxPow m (-(m : ℂ))) = -signumU m (-(m : ℂ) - 1) ∧ sDirac (sFpPow m (-(m : ℤ))) = sFpPow m
    (-(m : ℤ) - 1) :=
  sIxPow_neg_of_even hk

/-- **[Bra25, §10.4]**, `λ = −m`, `m` odd: `ˢ(ix)^{−m} = iˢU_{−m}`,
`∂ˢ(ix)^{−m} ∋ iˢT_{−m−1} − i(1/m)a_mω∂δ`, `∂Fp ˢx^{−m} ∋ Fp ˢx^{−m−1} + (−1)^{(m−1)/2}(1/m)a_mω∂δ`,
`Dˢ(ix)^{−m} = i(mˢT_{−m−1} − (1/m)a_mω∂δ)`, and
`D Fp ˢx^{−m} = m Fp ˢx^{−m−1} + (−1)^{(m−1)/2}(1/m)a_mω∂δ` (the source's sign `(−1)^{(−m+1)/2}`).
-/
theorem section_10_4_sIxPow_neg_of_odd {m : ℕ} {k : ℕ} (hk : m = 2 * k + 1) : sIxPow m (-(m : ℂ)) =
    Complex.I • signumU m (-(m : ℂ)) ∧ Complex.I •
    (signumT m (-(m : ℂ) - 1) - ((sphereArea m / m : ℝ) : ℂ) • omegaD (diracDeltaPow m 1)) ∈
    sDiracClass (sIxPow m (-(m : ℂ))) ∧ sFpPow m (-(m : ℤ) - 1) +
    ((-1 : ℂ) ^ ((m - 1) / 2) * ((sphereArea m / m : ℝ) : ℂ)) • omegaD (diracDeltaPow m 1) ∈
    sDiracClass (sFpPow m (-(m : ℤ))) ∧ sDirac (sIxPow m (-(m : ℂ))) = Complex.I •
    ((m : ℂ) • signumT m (-(m : ℂ) - 1) - ((sphereArea m / m : ℝ) : ℂ) • omegaD (diracDeltaPow m 1))
    ∧ sDirac (sFpPow m (-(m : ℤ))) = (m : ℂ) • sFpPow m (-(m : ℤ) - 1) +
    ((-1 : ℂ) ^ ((m - 1) / 2) * ((sphereArea m / m : ℝ) : ℂ)) • omegaD (diracDeltaPow m 1) :=
  sIxPow_neg_of_odd hk

/-- **[Bra25, §10.4]**, `λ = −m − 2ℓ`, `m` even: `ˢ(ix)^{−m−2ℓ} = ˢT_{−m−2ℓ}`,
`∂ˢ(ix)^{−m−2ℓ} ∋ (−m − 2ℓ)ˢU_{−m−2ℓ−1}`, `∂Fp ˢx^{−m−2ℓ} ∋ (m + 2ℓ)Fp ˢx^{−m−2ℓ−1}`,
`Dˢ(ix)^{−m−2ℓ} = −(2ℓ + 1)ˢU_{−m−2ℓ−1}`, `D Fp ˢx^{−m−2ℓ} = (2ℓ + 1)Fp ˢx^{−m−2ℓ−1}`. -/
theorem section_10_4_sIxPow_exceptional_of_even {m : ℕ} {k : ℕ} (hk : m = 2 * k) (l : ℕ) : sIxPow m
    (-(m : ℂ) - 2 * l) = signumT m (-(m : ℂ) - 2 * l) ∧ (-(m : ℂ) - 2 * l) • signumU m
    (-(m : ℂ) - 2 * l - 1) ∈ sDiracClass (sIxPow m (-(m : ℂ) - 2 * l)) ∧ ((m : ℂ) + 2 * l) • sFpPow
    m (-(m : ℤ) - 2 * l - 1) ∈ sDiracClass (sFpPow m (-(m : ℤ) - 2 * l)) ∧ sDirac
    (sIxPow m (-(m : ℂ) - 2 * l)) = -(2 * (l : ℂ) + 1) • signumU m (-(m : ℂ) - 2 * l - 1) ∧ sDirac
    (sFpPow m (-(m : ℤ) - 2 * l)) = (2 * (l : ℂ) + 1) • sFpPow m (-(m : ℤ) - 2 * l - 1) :=
  sIxPow_exceptional_of_even hk l

/-- **[Bra25, §10.4]**, `λ = −m − 2ℓ`, `m` odd: `ˢ(ix)^{−m−2ℓ} = iˢU_{−m−2ℓ}`, `∂ˢ(ix)^{−m−2ℓ} ∋
i((2ℓ + 1)ˢT_{−m−2ℓ−1} + (−1)^{ℓ+1}a_m/C(m, ℓ) ω∂^{2ℓ+1}δ)`, `∂Fp ˢx^{−m−2ℓ} ∋ (2ℓ + 1)Fp
ˢx^{−m−2ℓ−1} + (−1)^{(m−1)/2}a_m/C(m, ℓ) ω∂^{2ℓ+1}δ`, `Dˢ(ix)^{−m−2ℓ} = i((m + 2ℓ)ˢT_{−m−2ℓ−1} +
(−1)^{ℓ+1}a_m/C(m, ℓ) ω∂^{2ℓ+1}δ)`, and `D Fp ˢx^{−m−2ℓ} = (m + 2ℓ)Fp ˢx^{−m−2ℓ−1} +
(−1)^{(m−1)/2}a_m/C(m, ℓ) ω∂^{2ℓ+1}δ` (the source's sign `(−1)^{(−m+1)/2}`). -/
theorem section_10_4_sIxPow_exceptional_of_odd {m : ℕ} {k : ℕ} (hk : m = 2 * k + 1) (l : ℕ) : sIxPow
    m (-(m : ℂ) - 2 * l) = Complex.I • signumU m (-(m : ℂ) - 2 * l) ∧ Complex.I •
    ((2 * (l : ℂ) + 1) • signumT m (-(m : ℂ) - 2 * l - 1) +
    (((-1) ^ (l + 1) * sphereArea m / cmlCoeff m l : ℝ) : ℂ) • omegaD (diracDeltaPow m (2 * l + 1)))
    ∈ sDiracClass (sIxPow m (-(m : ℂ) - 2 * l)) ∧ (2 * (l : ℂ) + 1) • sFpPow m
    (-(m : ℤ) - 2 * l - 1) + ((-1 : ℂ) ^ ((m - 1) / 2) * ((sphereArea m / cmlCoeff m l : ℝ) : ℂ)) •
    omegaD (diracDeltaPow m (2 * l + 1)) ∈ sDiracClass (sFpPow m (-(m : ℤ) - 2 * l)) ∧ sDirac
    (sIxPow m (-(m : ℂ) - 2 * l)) = Complex.I •
    (((m : ℂ) + 2 * l) • signumT m (-(m : ℂ) - 2 * l - 1) +
    (((-1) ^ (l + 1) * sphereArea m / cmlCoeff m l : ℝ) : ℂ) • omegaD (diracDeltaPow m (2 * l + 1)))
    ∧ sDirac (sFpPow m (-(m : ℤ) - 2 * l)) = ((m : ℂ) + 2 * l) • sFpPow m (-(m : ℤ) - 2 * l - 1) +
    ((-1 : ℂ) ^ ((m - 1) / 2) * ((sphereArea m / cmlCoeff m l : ℝ) : ℂ)) • omegaD
    (diracDeltaPow m (2 * l + 1)) :=
  sIxPow_exceptional_of_odd hk l

/-- **[Bra25, §10.4]**, `λ = −m − 2ℓ − 1`, `m` even: `ˢ(ix)^{−m−2ℓ−1} = iˢU_{−m−2ℓ−1}`,
`∂ˢ(ix)^{−m−2ℓ−1} ∋ i(2ℓ + 2)ˢT_{−m−2ℓ−2}`, `∂Fp ˢx^{−m−2ℓ−1} ∋ (2ℓ + 2)Fp ˢx^{−m−2ℓ−2}` (the source
prints `Fp x^{−m−2ℓ−2}`), `Dˢ(ix)^{−m−2ℓ−1} = i(m + 2ℓ + 1)ˢT_{−m−2ℓ−2}`, and
`D Fp ˢx^{−m−2ℓ−1} = (m + 2ℓ + 1)Fp ˢx^{−m−2ℓ−2}`. -/
theorem section_10_4_sIxPow_exceptional_sub_one_of_even {m : ℕ} {k : ℕ} (hk : m = 2 * k) (l : ℕ) :
    sIxPow m (-(m : ℂ) - 2 * l - 1) = Complex.I • signumU m (-(m : ℂ) - 2 * l - 1) ∧ Complex.I •
    ((2 * (l : ℂ) + 2) • signumT m (-(m : ℂ) - 2 * l - 2)) ∈ sDiracClass
    (sIxPow m (-(m : ℂ) - 2 * l - 1)) ∧ (2 * (l : ℂ) + 2) • sFpPow m (-(m : ℤ) - 2 * l - 2) ∈
    sDiracClass (sFpPow m (-(m : ℤ) - 2 * l - 1)) ∧ sDirac (sIxPow m (-(m : ℂ) - 2 * l - 1)) =
    Complex.I • (((m : ℂ) + 2 * l + 1) • signumT m (-(m : ℂ) - 2 * l - 2)) ∧ sDirac
    (sFpPow m (-(m : ℤ) - 2 * l - 1)) = ((m : ℂ) + 2 * l + 1) • sFpPow m (-(m : ℤ) - 2 * l - 2) :=
  sIxPow_exceptional_sub_one_of_even hk l

/-- **[Bra25, §10.4]**, `λ = −m − 2ℓ − 1`, `m` odd: `ˢ(ix)^{−m−2ℓ−1} = ˢT_{−m−2ℓ−1}`,
`∂ˢ(ix)^{−m−2ℓ−1} ∋ −(m + 2ℓ + 1)ˢU_{−m−2ℓ−2} + (−1)^{ℓ+1}(m + 2ℓ + 2)/C(m, ℓ + 1) a_mω∂^{2ℓ+2}δ`,
`∂Fp ˢx^{−m−2ℓ−1} ∋ (m + 2ℓ + 1)Fp ˢx^{−m−2ℓ−2} + (−1)^{(m−1)/2}(m + 2ℓ + 2)/ C(m, ℓ + 1)
a_mω∂^{2ℓ+2}δ`, `Dˢ(ix)^{−m−2ℓ−1} = −(2ℓ + 2)ˢU_{−m−2ℓ−2} + (−1)^{ℓ+1}(m + 2ℓ + 2)/ C(m, ℓ + 1)
a_mω∂^{2ℓ+2}δ`, and `D Fp ˢx^{−m−2ℓ−1} = (2ℓ + 2)Fp ˢx^{−m−2ℓ−2} + (−1)^{(m−1)/2}(m + 2ℓ + 2)/C(m, ℓ
+ 1) a_mω∂^{2ℓ+2}δ` (the source's sign `(−1)^{(−m+1)/2}`). -/
theorem section_10_4_sIxPow_exceptional_sub_one_of_odd {m : ℕ} {k : ℕ} (hk : m = 2 * k + 1) (l : ℕ)
    : sIxPow m (-(m : ℂ) - 2 * l - 1) = signumT m (-(m : ℂ) - 2 * l - 1) ∧ -((m : ℂ) + 2 * l + 1) •
    signumU m (-(m : ℂ) - 2 * l - 2) +
    (((-1) ^ (l + 1) * (m + 2 * l + 2) * sphereArea m / cmlCoeff m (l + 1) : ℝ) : ℂ) • omegaD
    (diracDeltaPow m (2 * l + 2)) ∈ sDiracClass (sIxPow m (-(m : ℂ) - 2 * l - 1)) ∧
    ((m : ℂ) + 2 * l + 1) • sFpPow m (-(m : ℤ) - 2 * l - 2) +
    ((-1 : ℂ) ^ ((m - 1) / 2) * (((m + 2 * l + 2) * sphereArea m / cmlCoeff m (l + 1) : ℝ) : ℂ)) •
    omegaD (diracDeltaPow m (2 * l + 2)) ∈ sDiracClass (sFpPow m (-(m : ℤ) - 2 * l - 1)) ∧ sDirac
    (sIxPow m (-(m : ℂ) - 2 * l - 1)) = -(2 * (l : ℂ) + 2) • signumU m (-(m : ℂ) - 2 * l - 2) +
    (((-1) ^ (l + 1) * (m + 2 * l + 2) * sphereArea m / cmlCoeff m (l + 1) : ℝ) : ℂ) • omegaD
    (diracDeltaPow m (2 * l + 2)) ∧ sDirac (sFpPow m (-(m : ℤ) - 2 * l - 1)) = (2 * (l : ℂ) + 2) •
    sFpPow m (-(m : ℤ) - 2 * l - 2) +
    ((-1 : ℂ) ^ ((m - 1) / 2) * (((m + 2 * l + 2) * sphereArea m / cmlCoeff m (l + 1) : ℝ) : ℂ)) •
    omegaD (diracDeltaPow m (2 * l + 2)) :=
  sIxPow_exceptional_sub_one_of_odd hk l

/-- **[Bra25, §10.4]**, `m` even, corrected: at `λ₀ = −m − 2ℓ` the singularity of `ˢ(ix)^λ` is
removable, but the limit is not `ˢ(ix)^{λ₀} = ˢT_{λ₀}`: the coefficient `i½(1 − e^{iπλ})⟨T_λ, φ⟩` of
`ˢU_λ` (its pairing being `−⟨T_λ, φ⟩`) tends to `(π/2) Res_{λ₀}⟨T_λ, φ⟩`, and the coefficients
`½(1 + e^{iπλ})⟨U_λ, φ⟩ⱼ` of `ˢT_λ` to `⟨U_{λ₀}, φ⟩ⱼ`. -/
theorem section_10_4_tendsto_sIxPow_coeff_of_even {m : ℕ} {φ : EuclideanPoint m → ℝ} (hm : Even m)
    (hm0 : 0 < m) (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) (l : ℕ) : Tendsto
    (fun s => Complex.I * ((1 - Complex.exp (Real.pi * Complex.I * s)) / 2) * radialFamilyT m s φ)
    (𝓝[≠] (-(m : ℂ) - 2 * l))
    (𝓝
    ((Real.pi / 2 : ℂ) *
    (((m + 2 * l) / cmlCoeff m l * sphereArea m * (hessianTrace^[l] φ) 0 : ℝ) : ℂ))) ∧ ∀ j, Tendsto
    (fun s => (1 + Complex.exp (Real.pi * Complex.I * s)) / 2 * radialFamilyU m j s φ)
    (𝓝[≠] (-(m : ℂ) - 2 * l)) (𝓝 (radialFamilyU m j (-(m : ℂ) - 2 * l) φ)) :=
  tendsto_sIxPow_coeff_of_even hm hm0 hφ hcs l

/-- **[Bra25, Definition 15, p. 62]**: `ˢ(ix)^λ = ½(1 + e^{iπλ})ˢT_λ + i½(1 − e^{iπλ})ˢU_λ`. -/
theorem definition_15 (m : ℕ) (s : ℂ) :
    sIxPow m s = ((1 + Complex.exp (Real.pi * Complex.I * s)) / 2) • signumT m s +
      (Complex.I * ((1 - Complex.exp (Real.pi * Complex.I * s)) / 2)) • signumU m s :=
  rfl

/-- **[Bra25, Remark 11, p. 62]**: `ˢ(ix)^{2ℓ} = ˢT_{2ℓ} = (−1)^ℓ Fp ˢx^{2ℓ}` and
`ˢ(ix)^{2ℓ+1} = iˢU_{2ℓ+1} = i(−1)^ℓ Fp ˢx^{2ℓ+1}`, `ℓ ∈ ℤ`. -/
theorem remark_11 {m : ℕ} (l : ℤ) : sIxPow m (2 * l) = signumT m (2 * l) ∧ signumT m (2 * l) =
    ((-1 : ℂ) ^ l) • sFpPow m (2 * l) ∧ sIxPow m (2 * l + 1) = Complex.I • signumU m (2 * l + 1) ∧
    Complex.I • signumU m (2 * l + 1) = Complex.I • ((-1 : ℂ) ^ l) • sFpPow m (2 * l + 1) :=
  sIxPow_intCast l

/-- **[Bra25, (109), p. 63]**: `∂ˢ(ix)^λ ∋ ½(1 + e^{iπλ})λˢU_{λ−1} − i½(1 − e^{iπλ})(λ + m − 1)ˢT_{λ−1}`
(`∂` on signumdistributions is a class), for every `λ` if `m` is even, and for
`λ ∉ {−m + 1, −m, −m − 1, …}` if `m` is odd. -/
theorem equation_107 {m : ℕ} {s : ℂ} (hm : 0 < m) (h : Even m ∨ ∀ n : ℕ, s ≠ -(m : ℂ) + 1 - n) :
    ((1 + Complex.exp (Real.pi * Complex.I * s)) / 2 * s) • signumU m (s - 1) -
    (Complex.I * ((1 - Complex.exp (Real.pi * Complex.I * s)) / 2) * (s + m - 1)) • signumT m
    (s - 1) ∈ sDiracClass (sIxPow m s) :=
  mem_sDiracClass_sIxPow hm h

/-- **[Bra25, (110), p. 64]**: `Dˢ(ix)^λ = ½(1 + e^{iπλ})(λ + m − 1)ˢU_{λ−1} − i½(1 − e^{iπλ})λˢT_{λ−1}`,
for every `λ` if `m` is even, and for `λ ∉ {−m + 1, −m, −m − 1, …}` if `m` is odd. -/
theorem equation_108 {m : ℕ} {s : ℂ} (h : Even m ∨ ∀ n : ℕ, s ≠ -(m : ℂ) + 1 - n) : sDirac
    (sIxPow m s) = ((1 + Complex.exp (Real.pi * Complex.I * s)) / 2 * (s + m - 1)) • signumU m
    (s - 1) - (Complex.I * ((1 - Complex.exp (Real.pi * Complex.I * s)) / 2) * s) • signumT m
    (s - 1) :=
  sDirac_sIxPow h

/-! ### §11: physics in three-dimensional Euclidean space (pp. 65–75) -/

/-- **[Bra25, §11.1]**: `∂ ∧ U_λ = 0` for all `λ ∈ ℂ`, i.e. `∂U_λ` is a scalar distribution
(`∂U_{−m+1} = −a_mδ` among them). -/
theorem section_11_1 {m : ℕ} (hm : 0 < m) (s : ℂ) : IsScalarD (diracD (distU m s)) :=
  isScalarD_diracD_distU hm s

/-- **[Bra25, (111), (112), p. 67]**, `m = 3`: `∂ₖ∂ⱼ(1/r) = 3xₖxⱼ/r⁵` (`j ≠ k`) and
`∂ⱼ²(1/r) = 3xⱼ²/r⁵ − 1/r³ − (4π/3)δ`, i.e. `∂ₖ∂ⱼT_{−1} = 3xₖxⱼT_{−5}` and
`∂ⱼ²T_{−1} = 3xⱼ²T_{−5} − T_{−3} − (4π/3)δ`. With Lemma 2 (`(xⱼ²/r²)δ ∋ (1/3)δ`, `(xⱼxₖ/r²)δ ∋ 0`)
these are the formulas (113), (114) with `−4π(xⱼxₖ/r²)δ`. -/
theorem equation_109_110 (j k : Fin 3) : coordDerivD k (coordDerivD j (distT 3 (-1))) = (3 : ℂ) •
    coordMulD k (coordMulD j (distT 3 (-5))) + if j = k then -distT 3 (-3) -
    ((4 * Real.pi / 3 : ℝ) : ℂ) • deltaD 3 else 0 :=
  coordDerivD_coordDerivD_distT_neg_one_three j k

/-- **[Bra25, (113), (114), p. 67]**, `m = 3`: the formulas of the physics literature with the class
`(xⱼxₖ/r²)δ`: a member `S` of `r⁻²(xⱼxₖδ)` gives `∂ₖ∂ⱼ(1/r) = 3xₖxⱼ/r⁵ − 4πS` (`j ≠ k`) and
`∂ⱼ²(1/r) = 3xⱼ²/r⁵ − 4πS − 1/r³`; by Lemma 2 they coincide with (111), (112). -/
theorem equation_111_112 (j k : Fin 3) : ∃ S ∈ divNormSq (coordMulD k (coordMulD j (deltaD 3))),
    coordDerivD k (coordDerivD j (distT 3 (-1))) = (3 : ℂ) • coordMulD k
    (coordMulD j (distT 3 (-5))) - ((4 * Real.pi : ℝ) : ℂ) • S - if j = k then distT 3 (-3) else
    0 :=
  exists_coordDerivD_coordDerivD_distT_neg_one_three j k

/-- **[Bra25, Lemma 2 (i), (ii), p. 67]**: `xⱼ²Δδ = 2δ` and `xⱼxₖΔδ = 0` for `j ≠ k`. -/
theorem lemma_2_i_ii {m : ℕ} (j k : Fin m) : coordMulD k (coordMulD j (lapD (deltaD m))) = if j = k
    then (2 : ℂ) • deltaD m else 0 :=
  coordMulD_coordMulD_lapD_deltaD j k

/-- **[Bra25, Lemma 2 (iii), p. 67]**: `r²Δδ = 2mδ`. -/
theorem lemma_2_iii {m : ℕ} : normSqMulD (lapD (deltaD m)) = (2 * (m : ℂ)) • deltaD m :=
  normSqMulD_lapD_deltaD

/-- **[Bra25, Lemma 2 (iv)–(vi), p. 67]**: `r⁻²δ ∋ (1/(2m))Δδ`, and for this member `S`, `xⱼ²S = (1/m)δ`
(`(xⱼ²/r²)δ = (1/m)δ`) and `xⱼxₖS = 0` for `j ≠ k` (`(xⱼxₖ/r²)δ = 0`). -/
theorem lemma_2_iv_vi {m : ℕ} (hm : 0 < m) (j k : Fin m) : ((1 / (2 * m) : ℂ)) • lapD (deltaD m) ∈
    divNormSq (deltaD m) ∧ coordMulD k (coordMulD j (((1 / (2 * m) : ℂ)) • lapD (deltaD m))) = if j
    = k then ((1 / m : ℂ)) • deltaD m else 0 :=
  smul_lapD_deltaD_mem_divNormSq hm j k

/-- **[Bra25, §11.4]**: the dipole potential `φ = p∘x/r^m = −p·U_{−m+1}` is the scalar
`ΣⱼpⱼxⱼT_{−m}`. -/
theorem section_11_4 {m : ℕ} (p : EuclideanPoint m) : -vecDotD p (distU m (1 - m)) = ∑ j,
    ((p j : ℝ) : ℂ) • coordMulD j (distT m (-(m : ℂ))) :=
  dipolePotential_eq p

/-- **[Bra25, §11.4]**: `ΔU_{−m+1} = a_m∂δ`, so `Δφ = −a_m p·∂δ` for `φ = −p·U_{−m+1}`. -/
theorem section_11_4_lapD_dipolePotential {m : ℕ} (p : EuclideanPoint m) : lapD
    (-vecDotD p (distU m (1 - m))) = -(((sphereArea m : ℝ) : ℂ) • vecDotD p (diracDeltaPow m 1)) :=
  lapD_dipolePotential p

/-- **[Bra25, §11.4]**: `∂_{xᵢ}φ = pᵢT_{−m} + mxᵢ(p·U_{−m−1}) + (1/m)a_m pᵢδ` for
`φ = −p·U_{−m+1}`. -/
theorem section_11_4_coordDerivD_dipolePotential {m : ℕ} (hm : 0 < m) (p : EuclideanPoint m)
    (i : Fin m) : coordDerivD i (-vecDotD p (distU m (1 - m))) = ((p i : ℝ) : ℂ) • distT m
    (-(m : ℂ)) + (m : ℂ) • coordMulD i (vecDotD p (distU m (-(m : ℂ) - 1))) +
    ((sphereArea m / m * p i : ℝ) : ℂ) • deltaD m :=
  coordDerivD_dipolePotential hm p i

/-- **[Bra25, §11.4]**: the electric field `E = −∇φ = −∂φ` of the dipole is
`E = −pT_{−m} − m(p·x)U_{−m−1} − (1/m)a_mδp`, with `p·x = −Σⱼpⱼxⱼ`. -/
theorem section_11_4_dipoleField_eq {m : ℕ} (hm : 0 < m) (p : EuclideanPoint m) : -diracD
    (-vecDotD p (distU m (1 - m))) = -lmulD (cliffordVec m p) (distT m (-(m : ℂ))) + (m : ℂ) • ∑ j,
    ((p j : ℝ) : ℂ) • coordMulD j (distU m (-(m : ℂ) - 1)) - ((sphereArea m / m : ℝ) : ℂ) • lmulD
    (cliffordVec m p) (deltaD m) :=
  dipoleField_eq hm p

/-- **[Bra25, §11.4]**: `∂E = −a_m(p·∂)δ`, and `E∂ = ∂E`: `∂·E = ½(∂E + E∂) = −a_m(p·∂)δ` and
`∂ ∧ E = ½(∂E − E∂) = 0`. -/
theorem section_11_4_diracD_dipoleField {m : ℕ} (p : EuclideanPoint m) : diracD
    (-diracD (-vecDotD p (distU m (1 - m)))) =
    -(((sphereArea m : ℝ) : ℂ) • vecDotD p (diracDeltaPow m 1)) ∧ rightDiracD
    (-diracD (-vecDotD p (distU m (1 - m)))) = diracD (-diracD (-vecDotD p (distU m (1 - m)))) :=
  diracD_dipoleField p

/-- **[Bra25, §11.4]**, `m = 3`: `E = −(4π/3)δp + 3(p∘x)x/r⁵ − p/r³`, i.e.
`E = −pT_{−3} − 3(p·x)U_{−4} − (4π/3)δp`. -/
theorem section_11_4_dipoleField_three (p : EuclideanPoint 3) : -diracD
    (-vecDotD p (distU 3 (1 - 3))) = -lmulD (cliffordVec 3 p) (distT 3 (-3)) + (3 : ℂ) • ∑ j,
    ((p j : ℝ) : ℂ) • coordMulD j (distU 3 (-4)) - ((4 * Real.pi / 3 : ℝ) : ℂ) • lmulD
    (cliffordVec 3 p) (deltaD 3) :=
  dipoleField_three p

/-- **[Bra25, §11.4]**: `B = ((m − 1)/m)a_mδM − T_{−m}M + m(M∘x)U_{−m−1}`. -/
theorem section_11_4_magneticDipoleField_eq {m : ℕ} (hm : 0 < m) (M : EuclideanPoint m) :
    magneticDipoleField M = (((m - 1) / m * sphereArea m : ℝ) : ℂ) • rmulD (cliffordVec m M)
    (deltaD m) - rmulD (cliffordVec m M) (distT m (-(m : ℂ))) + (m : ℂ) • ∑ j, ((M j : ℝ) : ℂ) •
    coordMulD j (distU m (-(m : ℂ) - 1)) :=
  magneticDipoleField_eq hm M

/-- **[Bra25, §11.4]**: `∂B = a_m∂δ ∧ M` (so `∂·B = 0` and `∂ ∧ B = a_m∂δ ∧ M`). -/
theorem section_11_4_diracD_magneticDipoleField {m : ℕ} (M : EuclideanPoint m) : diracD
    (magneticDipoleField M) = ((sphereArea m : ℝ) : ℂ) • vecWedgeD M (diracDeltaPow m 1) :=
  diracD_magneticDipoleField M

/-- **[Bra25, §11.4]**, `m = 3`: `B = (8π/3)δM + 3(M∘x)x/r⁵ − M/r³`, i.e.
`B = (8π/3)δM − T_{−3}M + 3(M∘x)U_{−4}`. -/
theorem section_11_4_magneticDipoleField_three (M : EuclideanPoint 3) : magneticDipoleField M =
    ((8 * Real.pi / 3 : ℝ) : ℂ) • rmulD (cliffordVec 3 M) (deltaD 3) - rmulD (cliffordVec 3 M)
    (distT 3 (-3)) + (3 : ℂ) • ∑ j, ((M j : ℝ) : ℂ) • coordMulD j (distU 3 (-4)) :=
  magneticDipoleField_three M

/-- **[Bra25, (115), p. 68]**, `m = 3`: `∂T_{−3} = −3U_{−4} − (4π/3)∂δ`, with `(1/3)∂δ ∈ x⁻¹δ` (so
`−(4π/3)∂δ = 4π(ω/r)δ`), and `−ω(∂T_{−3}) = −3ˢT_{−4} + (4π/3)ω∂δ`, the radial signumdistribution
`g(r)` (`∇(1/r³) = −3e_r/r⁴ + 4π e_rδ/r`). -/
theorem equation_113  : diracD (distT 3 (-3)) = -(3 : ℂ) • distU 3 (-4) -
    ((4 * Real.pi / 3 : ℝ) : ℂ) • diracDeltaPow 3 1 ∧ ((1 / 3 : ℂ)) • diracDeltaPow 3 1 ∈ divX
    (deltaD 3) ∧ -vee (diracD (distT 3 (-3))) = -(3 : ℂ) • signumT 3 (-4) +
    ((4 * Real.pi / 3 : ℝ) : ℂ) • omegaD (diracDeltaPow 3 1) :=
  diracD_distT_neg_three_three

/-- **[Bra25, §11.4, p. 70]**, the third line of the computation of `∂E`, corrected:
`∂E = −½a_mΣⱼpⱼxⱼΔδ`, which is the printed last line `−a_m(p·∂)δ`. -/
theorem section_11_4_p84 {m : ℕ} (p : EuclideanPoint m) : diracD
    (-diracD (-vecDotD p (distU m (1 - m)))) = -((sphereArea m / 2 : ℝ) : ℂ) • ∑ j, ((p j : ℝ) : ℂ)
    • coordMulD j (lapD (deltaD m)) :=
  diracD_dipoleField_eq_sum p

/-- **[Bra25, §11.5]**: `∂ₖ∂ⱼT_{−m+1} = (−m + 1)(−m − 1)xₖxⱼT_{−m−3}` for `j ≠ k` and `∂ⱼ²T_{−m+1}
= (−m + 1)(−m − 1)xⱼ²T_{−m−3} + (−m + 1)T_{−m−1}`, and `ΔT_{−m+1} = (m − 1)T_{−m−1}`. -/
theorem section_11_5 {m : ℕ} (j k : Fin m) : coordDerivD k (coordDerivD j (distT m (1 - m))) =
    ((-(m : ℂ) + 1) * (-(m : ℂ) - 1)) • coordMulD k (coordMulD j (distT m (-(m : ℂ) - 3))) +
    (if j = k then (-(m : ℂ) + 1) • distT m (-(m : ℂ) - 1) else 0) ∧ lapD (distT m (1 - m)) =
    ((m : ℂ) - 1) • distT m (-(m : ℂ) - 1) :=
  coordDerivD_coordDerivD_distT_one_sub j k

/-- **[Bra25, §11.5]**, `m = 3`: `∂ᵢ∂ⱼ(1/r²) = 8xᵢxⱼ/r⁶ = 8ωᵢωⱼ/r⁴` for `i ≠ j` and
`∂ᵢ²(1/r²) = 8xᵢ²/r⁶ − 2/r⁴`, i.e. `∂ₖ∂ⱼT_{−2} = 8xₖxⱼT_{−6} − 2δⱼₖT_{−4}`; `ΔT_{−2} = 2T_{−4}`. -/
theorem section_11_5_coordDerivD_coordDerivD_distT_neg_two (j k : Fin 3) : coordDerivD k
    (coordDerivD j (distT 3 (-2))) = (8 : ℂ) • coordMulD k (coordMulD j (distT 3 (-6))) +
    (if j = k then -((2 : ℂ) • distT 3 (-4)) else 0) ∧ lapD (distT 3 (-2)) = (2 : ℂ) • distT 3
    (-4) :=
  coordDerivD_coordDerivD_distT_neg_two j k

/-- **[Bra25, §11.5]**: with `r⁻⁴δ ∋ S = 1/(8m(m + 2)) ∂⁴δ` (`r²S = (1/(2m))Δδ ∈ r⁻²δ`,
Lemma 2 (iv)), `ωⱼωₖ r⁻²δ = xⱼxₖ r⁻⁴δ ∋ xₖxⱼS = 1/(m(m + 2)) ∂ₖ∂ⱼδ` for `j ≠ k`, and
`ωⱼ² r⁻²δ ∋ 1/(2m(m + 2)) Δδ + 1/(m(m + 2)) ∂ⱼ²δ`. -/
theorem section_11_5_coordMulD_coordMulD_divNormSq_sq_deltaD {m : ℕ} (hm : 0 < m) (j k : Fin m) :
    normSqMulD ((1 / (8 * m * (m + 2)) : ℂ) • diracDeltaPow m 4) = (1 / (2 * m) : ℂ) • lapD
    (deltaD m) ∧ coordMulD k (coordMulD j ((1 / (8 * m * (m + 2)) : ℂ) • diracDeltaPow m 4)) =
    (1 / (m * (m + 2)) : ℂ) • coordDerivD k (coordDerivD j (deltaD m)) + if j = k then
    (1 / (2 * m * (m + 2)) : ℂ) • lapD (deltaD m) else 0 :=
  coordMulD_coordMulD_divNormSq_sq_deltaD hm j k

/-- **[Bra25, §11.5]**, `m = 3`: `ωᵢωⱼ r⁻²δ ∋ (1/15)∂ᵢ∂ⱼδ` (`i ≠ j`) and
`ωᵢ² r⁻²δ ∋ (1/30)Δδ + (1/15)∂ᵢ²δ`, the member `(1/120)∂⁴δ` of `r⁻⁴δ`. -/
theorem section_11_5_coordMulD_coordMulD_divNormSq_sq_deltaD_three (j k : Fin 3) : coordMulD k
    (coordMulD j ((1 / 120 : ℂ) • diracDeltaPow 3 4)) = (1 / 15 : ℂ) • coordDerivD k
    (coordDerivD j (deltaD 3)) + if j = k then (1 / 30 : ℂ) • lapD (deltaD 3) else 0 :=
  coordMulD_coordMulD_divNormSq_sq_deltaD_three j k

/-- **[Bra25, (116), p. 73]** in dimension `m`: with `ωⱼˢT_{−m+1} = xⱼT_{−m}`,
`∂ᵢ(xⱼT_{−m}) = δᵢⱼT_{−m} − m xᵢxⱼT_{−m−2} + δᵢⱼ(a_m/m)δ` (`xⱼ∂ᵢδ = −δᵢⱼδ`). -/
theorem equation_114 {m : ℕ} (hm : 0 < m) (i j : Fin m) : coordDerivD i
    (coordMulD j (distT m (-(m : ℂ)))) =
    (if i = j then distT m (-(m : ℂ)) + ((sphereArea m / m : ℝ) : ℂ) • deltaD m else 0) - (m : ℂ) •
    coordMulD i (coordMulD j (distT m (-(m : ℂ) - 2))) :=
  coordDerivD_coordMulD_distT_neg hm i j

/-- **[Bra25, (116), p. 73]**, `m = 3`: `∂ᵢ(ωⱼ(1/r²)) = δᵢⱼ/r³ − 3ωᵢωⱼ/r³ + (4π/3)δᵢⱼδ`, i.e.
`∂ᵢ(xⱼT_{−3}) = δᵢⱼT_{−3} − 3xᵢxⱼT_{−5} + (4π/3)δᵢⱼδ`. -/
theorem equation_114_three (i j : Fin 3) : coordDerivD i (coordMulD j (distT 3 (-3))) =
    (if i = j then distT 3 (-3) + ((4 * Real.pi / 3 : ℝ) : ℂ) • deltaD 3 else 0) - (3 : ℂ) •
    coordMulD i (coordMulD j (distT 3 (-5))) :=
  coordDerivD_coordMulD_distT_neg_three_three i j

/-- **[Bra25, (117), p. 73]** in dimension `m`: with `ωⱼωₖT_{−m+1} = xⱼxₖT_{−m−1}`, `∂ᵢ(xⱼxₖT_{−m−1}) =
δᵢⱼxₖT_{−m−1} + δᵢₖxⱼT_{−m−1} − (m + 1)xᵢxⱼxₖT_{−m−3}`; at `m = 3` this is
`∂ᵢ(ωⱼωₖ/r²) = δᵢⱼωₖ/r³ + δᵢₖωⱼ/r³ − 4ωᵢωⱼωₖ/r³`. -/
theorem equation_115 {m : ℕ} (i j k : Fin m) : coordDerivD i
    (coordMulD j (coordMulD k (distT m (-(m : ℂ) - 1)))) =
    (if i = j then coordMulD k (distT m (-(m : ℂ) - 1)) else 0) +
    (if i = k then coordMulD j (distT m (-(m : ℂ) - 1)) else 0) - ((m : ℂ) + 1) • coordMulD i
    (coordMulD j (coordMulD k (distT m (-(m : ℂ) - 3)))) :=
  coordDerivD_coordMulD_coordMulD_distT i j k

/-- **[Bra25, §11.4, p. 70]**: `(p·U_λ)x = (p·x)U_λ`, with `p·x = −Σⱼpⱼxⱼ`. -/
theorem section_11_4_p84_rightVecMulD {m : ℕ} (p : EuclideanPoint m) (s : ℂ) : rightVecMulD
    (vecDotD p (distU m s)) = -∑ j, ((p j : ℝ) : ℂ) • coordMulD j (distU m s) :=
  rightVecMulD_vecDotD_distU p s

/-- **[Bra25, §11.4, p. 70]**: the divergence of the dipole field through the potential,
`∂E = −∂∂φ = Δφ = −p·ΔU_{−m+1} = −a_m p·∂δ`, for `E = −∂φ`, `φ = −p·U_{−m+1}`. -/
theorem section_11_4_p84_divergence {m : ℕ} (p : EuclideanPoint m) : diracD
    (-diracD (-vecDotD p (distU m (1 - m)))) = lapD (-vecDotD p (distU m (1 - m))) ∧ lapD
    (-vecDotD p (distU m (1 - m))) = -vecDotD p (lapD (distU m (1 - m))) :=
  diracD_dipoleField_eq_lapD p

/-- **[Bra25, §11.4, p. 71]**: `∇∘(x/r^m) = −[∂U_{−m+1}]₀ = a_mδ` and `(M∘∇)(x/r^m) =
ΣⱼMⱼ∂ⱼU_{−m+1} = T_{−m}M − m(ΣⱼMⱼxⱼ)U_{−m−1} + (1/m)a_mδM`. -/
theorem section_11_4_p85 {m : ℕ} (hm : 0 < m) (M : EuclideanPoint m) : -diracD (distU m (1 - m)) =
    ((sphereArea m : ℝ) : ℂ) • deltaD m ∧ ∑ j, ((M j : ℝ) : ℂ) • coordDerivD j (distU m (1 - m)) =
    rmulD (cliffordVec m M) (distT m (-(m : ℂ))) - (m : ℂ) • ∑ j, ((M j : ℝ) : ℂ) • coordMulD j
    (distU m (-(m : ℂ) - 1)) + ((sphereArea m / m : ℝ) : ℂ) • rmulD (cliffordVec m M) (deltaD m) :=
  neg_diracD_distU_one_sub_and_sum hm M

/-! ### Appendix A: the distribution `Fp x₊^μ` on the real line (pp. 75–77) -/

/-- **[Bra25, Appendix A]**, the monomial pseudofunction: for `n ≥ 1`, `⟨Fp x₊^{−n}, φ⟩ =
lim_{ε→0+} (∫_ε^∞ x^{−n}φ + Σ_{j<n−1} φ^{(j)}(0)/j! ε^{j−n+1}/(j − n + 1) + φ^{(n−1)}(0)/(n − 1)! ln
ε)`. -/
theorem appendix_1 {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) {n : ℕ} (hn : 1 ≤ n)
    : finitePartComplex (-(n : ℂ)) g = ((pseudofunction n g : ℝ) : ℂ) ∧ Tendsto
    (fun ε : ℝ => (∫ x in Ioi ε, x ^ (-(n : ℝ)) * g x) + ∑ j ∈ Finset.range (n - 1), iteratedDeriv j
    g 0 / (j.factorial : ℝ) * (ε ^ ((j : ℝ) - n + 1) / ((j : ℝ) - n + 1)) + iteratedDeriv (n - 1) g
    0 / ((n - 1).factorial : ℝ) * Real.log ε) (𝓝[>] 0) (𝓝 (pseudofunction n g)) :=
  pseudofunction_tendsto hg hc hn

/-- **[Bra25, (A1), p. 76]**: for `−n − 1 < μ < −n`, `⟨Fp x₊^μ, φ⟩ = lim_{ε→0+} (∫_ε^∞ x^μφ + Σ_{j<n}
φ^{(j)}(0)/j! ε^{μ+j+1}/(μ + j + 1))`, for real `μ`. -/
theorem equation_116 {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) {n : ℕ} {μ : ℝ}
    (h1 : -(n : ℝ) - 1 < μ) (h2 : μ < -(n : ℝ)) : finitePartComplex μ g =
    ((finitePartPow μ g : ℝ) : ℂ) ∧ Tendsto
    (fun ε : ℝ => (∫ x in Ioi ε, x ^ μ * g x) + ∑ j ∈ Finset.range n, iteratedDeriv j g 0 /
    (j.factorial : ℝ) * (ε ^ (μ + j + 1) / (μ + j + 1))) (𝓝[>] 0) (𝓝 (finitePartPow μ g)) :=
  finitePartComplex_ofReal_eq_tendsto hg hc h1 h2

/-- **[Bra25, Lemma A1, p. 77]**: **The multiplication rule**: `x Fp x₊^μ = Fp x₊^{μ+1}` for every `μ ∈ ℂ`,
`⟨Fp x₊^μ, xg⟩ = ⟨Fp x₊^{μ+1}, g⟩`. -/
theorem lemma_3_mul {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) (μ : ℂ) :
    finitePartComplex μ (fun x => x * g x) = finitePartComplex (μ + 1) g :=
  finitePartComplex_mul_id hg hc μ

/-- **[Bra25, Lemma A1, p. 77]**: `x Fp x₊^μ = Fp x₊^{μ+1}` for every `μ ∈ ℂ` (the source's three bullets:
`μ ∉ {−1, −2, …}`, `x Fp x₊^{−1} = Fp x₊⁰ = Y`, `x Fp x₊^{−n} = Fp x₊^{−n+1}`), and
`⟨Fp x₊⁰, g⟩ = lim_{ε→0+} ∫_ε^∞ g = ⟨Y, g⟩`. -/
theorem lemma_3 {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    (∀ μ : ℂ, finitePartComplex μ (fun x => x * g x) = finitePartComplex (μ + 1) g) ∧
    finitePartComplex (-1 + 1) g = ((finitePartPow 0 g : ℝ) : ℂ) ∧ Tendsto
    (fun ε : ℝ => ∫ x in Ioi ε, x ^ (0 : ℝ) * g x) (𝓝[>] 0) (𝓝 (finitePartPow 0 g)) :=
  finitePartComplex_id_mul hg hc

/-- **[Bra25, Lemma A2, p. 77]**: `(d/dx) Fp x₊^μ = μ Fp x₊^{μ−1}`, `−⟨Fp x₊^μ, g′⟩ = μ⟨Fp x₊^{μ−1}, g⟩`,
for complex `μ ∉ {0, −1, −2, …}`; from the real rule `neg_finitePartPow_deriv_of_ne` by the identity
theorem. -/
theorem lemma_4 {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) {μ : ℂ}
    (hμ : ∀ n : ℕ, μ ≠ -(n : ℂ)) : -finitePartComplex μ (deriv g) = μ * finitePartComplex (μ - 1)
    g :=
  neg_finitePartComplex_deriv hg hc hμ

/-- **[Bra25, Lemma A2, p. 77]**: `(d/dx) Fp x₊⁰ = δ`, `−⟨Fp x₊⁰, g′⟩ = g(0)`. -/
theorem lemma_4_zero {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    -finitePartComplex 0 (deriv g) = g 0 :=
  neg_finitePartComplex_zero_deriv hg hc

/-- **[Bra25, Lemma A2, p. 77]**: `(d/dx) Fp x₊^{−n} = −n Fp x₊^{−n−1} + (−1)ⁿ/n! δ^{(n)}`, `n ≥ 1`: `−⟨Fp
x₊^{−n}, g′⟩ = −n⟨Fp x₊^{−n−1}, g⟩ + (−1)ⁿ/n! ⟨δ^{(n)}, g⟩`, `⟨δ^{(n)}, g⟩ = (−1)ⁿg^{(n)}(0)` (true
for `n = 0` as well). -/
theorem lemma_4_neg {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) (n : ℕ) :
    -finitePartComplex (-(n : ℂ)) (deriv g) = -(n : ℂ) * finitePartComplex (-(n : ℂ) - 1) g +
    (((-1) ^ n / (n.factorial : ℝ) * ((-1) ^ n * iteratedDeriv n g 0) : ℝ) : ℂ) :=
  neg_finitePartComplex_neg_natCast_deriv hg hc n

/-- **[Bra25, Lemma A3, p. 77]**: `⟨Fp x₊^μ, φ/x^k⟩ = ⟨Fp x₊^{μ−k}, φ⟩` when `φ = x^k h` (which is the case
when `φ(0) = ⋯ = φ^{(k)}(0) = 0`), for every `μ ∈ ℂ`: `⟨Fp x₊^{μ−k}, x^k h⟩ = ⟨Fp x₊^μ, h⟩`. -/
theorem lemma_5 {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) (μ : ℂ) (k : ℕ) :
    finitePartComplex (μ - k) (fun x => x ^ k * g x) = finitePartComplex μ g :=
  finitePartComplex_sub_natCast_pow_mul hg hc μ k

/-! ### Appendix B: the distributions `T_λ` and `U_λ` in `ℝ^m` (pp. 77–79) -/

/-- **[Bra25, Appendix B]**: **The residues of `Fp x₊^μ`**, for real `g`, smooth with compact
support: `(μ + n + 1)⟨Fp x₊^μ, g⟩ → g⁽ⁿ⁾(0)/n!` as `μ → −n − 1`, i.e.
`Res_{μ=−n−1} Fp x₊^μ = (−1)ⁿ/n! δ⁽ⁿ⁾`. -/
theorem appendix_2 {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) (n : ℕ) : Tendsto
    (fun μ => (μ + n + 1) * finitePartComplex μ g) (𝓝[≠] (-(n : ℂ) - 1))
    (𝓝 ((iteratedDeriv n g 0 / n.factorial : ℝ) : ℂ)) :=
  tendsto_mul_finitePartComplex hg hc n

/-- **[Bra25, Appendix B]**: **`Fp x₊^μ` is meromorphic in `μ ∈ ℂ`**: holomorphic off `{−1, −2, …}`
and `(μ + n + 1)²⟨Fp x₊^μ, g⟩` holomorphic at `μ = −n − 1`. -/
theorem appendix_2_meromorphic {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) (μ : ℂ)
    : MeromorphicAt (fun ν => finitePartComplex ν g) μ :=
  meromorphicAt_finitePartComplex hg hc μ

/-- **[Bra25, Appendix B]**: `λ ↦ ⟨T_λ, φ⟩` is meromorphic on `ℂ`. -/
theorem appendix_2_meromorphic_T {m : ℕ} {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hcs : HasCompactSupport φ) (z : ℂ) : MeromorphicAt (fun s => radialFamilyT m s φ) z :=
  meromorphicAt_radialFamilyT hφ hcs z

/-- **[Bra25, Appendix B]**: `λ ↦ ⟨U_λ, φ⟩ⱼ` is meromorphic on `ℂ`. -/
theorem appendix_2_meromorphic_U {m : ℕ} {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hcs : HasCompactSupport φ) (j : Fin m) (z : ℂ) : MeromorphicAt (fun s => radialFamilyU m j s φ)
    z :=
  meromorphicAt_radialFamilyU hφ hcs j z

/-- **[Bra25, Definition A1, p. 77]** (= Definition 1): `⟨T_λ, φ⟩ = a_m⟨Fp r₊^μ, Σ⁰[φ]⟩`,
`⟨U_λ, φ⟩ = a_m⟨Fp r₊^μ, Σ¹[φ]⟩`, `μ = λ + m − 1`, the spherical means `Σ⁰[φ]`, `Σ¹[φ]` defined
there as in Definition A2 (`definition_17`). -/
theorem definition_16 {m : ℕ} (s : ℂ) (φ : 𝓓(euclideanOpens m, ℝ)) : distT m s φ = finitePartComplex
    (s + m - 1) (sphereIntegralRadial m φ) • (1 : ComplexClifford m) ∧ distU m s φ = ∑ j,
    finitePartComplex (s + m - 1) (sphereIntegralRadialCoord m j φ) • cliffordE j :=
  ⟨rfl, rfl⟩

/-- **[Bra25, Appendix B, p. 79]**: `Res_{λ=−m−2ℓ}⟨T_λ, φ⟩ = (−1)^ℓ (m + 2ℓ)/C(m, ℓ) a_m
{∂^{2ℓ}φ}(0)`, i.e. `(λ + m + 2ℓ)⟨T_λ, φ⟩` tends to it as `λ → −m − 2ℓ`; here
`{∂^{2ℓ}φ}(0) = (−1)^ℓΔ^ℓφ(0)`. -/
theorem appendix_2_p93 {m : ℕ} {φ : EuclideanPoint m → ℝ} (hm : 0 < m) (hφ : ContDiff ℝ ∞ φ)
    (hcs : HasCompactSupport φ) (l : ℕ) : Tendsto (fun s => (s + m + 2 * l) * radialFamilyT m s φ)
    (𝓝[≠] (-(m : ℂ) - 2 * l))
    (𝓝
    (((-1) ^ l * (m + 2 * l) / cmlCoeff m l * sphereArea m * ((-1) ^ l * (hessianTrace^[l] φ) 0) :
    ℝ) : ℂ)) :=
  tendsto_mul_radialFamilyT hm hφ hcs l

/-- **[Bra25, Appendix B, p. 79]**: `Res_{λ=−m−2ℓ−1}⟨U_λ, φ⟩ = (−1)^{ℓ+1} a_m/C(m, ℓ)
{∂^{2ℓ+1}φ}(0)`, in coordinates: `(λ + m + 2ℓ + 1)⟨U_λ, φ⟩ⱼ` tends to it as `λ → −m − 2ℓ − 1`,
`{∂^{2ℓ+1}φ}ⱼ(0) = −(−1)^ℓ∂ⱼΔ^ℓφ(0)`. -/
theorem appendix_2_p94_U {m : ℕ} {φ : EuclideanPoint m → ℝ} (hm : 0 < m) (hφ : ContDiff ℝ ∞ φ)
    (hcs : HasCompactSupport φ) (j : Fin m) (l : ℕ) : Tendsto
    (fun s => (s + m + 2 * l + 1) * radialFamilyU m j s φ) (𝓝[≠] (-(m : ℂ) - 2 * l - 1))
    (𝓝
    (((-1) ^ (l + 1) / cmlCoeff m l * sphereArea m *
    (-(-1) ^ l * coordDeriv j (hessianTrace^[l] φ) 0) : ℝ) : ℂ)) :=
  tendsto_mul_radialFamilyU hm hφ hcs j l

/-- **[Bra25, Appendix B, p. 79]**: `Res_{λ=−m−2ℓ} T_λ = (−1)^ℓ (m + 2ℓ)/C(m, ℓ) a_m ∂^{2ℓ}δ`: for
every test function the residue of `⟨T_λ, φ⟩` exists and is
`⟨(−1)^ℓ (m + 2ℓ)/C(m, ℓ) a_m ∂^{2ℓ}δ, φ⟩`. -/
theorem appendix_2_p93_residue {m : ℕ} (hm : 0 < m) (l : ℕ) (φ : 𝓓(euclideanOpens m, ℝ)) : ∃ z : ℂ,
    Tendsto (fun s => (s + m + 2 * l) * radialFamilyT m s φ) (𝓝[≠] (-(m : ℂ) - 2 * l)) (𝓝 z) ∧ z •
    (1 : ComplexClifford m) = (((-1) ^ l * (m + 2 * l) / cmlCoeff m l * sphereArea m : ℝ) : ℂ) •
    diracDeltaPow m (2 * l) φ :=
  residue_distT hm l φ

/-- **[Bra25, Appendix B, p. 79]**: `Res_{λ=−m−2ℓ−1} U_λ = (−1)^{ℓ+1} a_m/C(m, ℓ) ∂^{2ℓ+1}δ`: for
every test function the residues of the coordinates `⟨U_λ, φ⟩ⱼ` exist and assemble to
`⟨(−1)^{ℓ+1} a_m/C(m, ℓ) ∂^{2ℓ+1}δ, φ⟩`. -/
theorem appendix_2_p94 {m : ℕ} (hm : 0 < m) (l : ℕ) (φ : 𝓓(euclideanOpens m, ℝ)) : ∃ z : Fin m → ℂ,
    (∀ j, Tendsto (fun s => (s + m + 2 * l + 1) * radialFamilyU m j s φ)
    (𝓝[≠] (-(m : ℂ) - 2 * l - 1)) (𝓝 (z j))) ∧ ∑ j, z j • cliffordE j =
    (((-1) ^ (l + 1) / cmlCoeff m l * sphereArea m : ℝ) : ℂ) • diracDeltaPow m (2 * l + 1) φ :=
  residue_distU hm l φ

/-! ### Appendix B, continued: the normalized distributions `T*_λ`, `U*_λ` (pp. 79–83) -/

/-- **[Bra25, Appendix B, (ii), p. 80]**: `∂T*_λ = λU*_{λ−1}` for all `λ ∈ ℂ`. -/
theorem appendix_2_ii {m : ℕ} (hm : 0 < m) (s : ℂ) : diracD (distTStar m s) = s • distUStar m
    (s - 1) :=
  diracD_distTStar hm s

/-- **[Bra25, Appendix B, (ii), p. 80]**: `∂U*_λ = −2πT*_{λ−1}` for all `λ ∈ ℂ`. -/
theorem appendix_2_ii_diracD_distUStar {m : ℕ} (s : ℂ) : diracD (distUStar m s) =
    (-2 * (Real.pi : ℂ)) • distTStar m (s - 1) :=
  diracD_distUStar s

/-- **[Bra25, Appendix B, (i), p. 80]**: `xT*_λ = (λ + m)/(2π) U*_{λ+1}` for all `λ ∈ ℂ`. -/
theorem appendix_2_i {m : ℕ} (s : ℂ) : vecMulD (distTStar m s) = ((s + m) / (2 * Real.pi)) •
    distUStar m (s + 1) :=
  vecMulD_distTStar s

/-- **[Bra25, Appendix B, (i), p. 80]**: `xU*_λ = −T*_{λ+1}` for all `λ ∈ ℂ`. -/
theorem appendix_2_i_vecMulD_distUStar {m : ℕ} (hm : 0 < m) (s : ℂ) : vecMulD (distUStar m s) =
    -distTStar m (s + 1) :=
  vecMulD_distUStar hm s

/-- **[Bra25, Appendix B, (i), p. 80]**: `U*_λx = xU*_λ = −T*_{λ+1}` for all `λ ∈ ℂ` (`x` acting from the right).
-/
theorem appendix_2_i_rightVecMulD_distUStar {m : ℕ} (hm : 0 < m) (s : ℂ) : rightVecMulD
    (distUStar m s) = -distTStar m (s + 1) :=
  rightVecMulD_distUStar hm s

/-- **[Bra25, Appendix B, (ii), p. 80]**: `U*_λ∂ = ∂U*_λ = −2πT*_{λ−1}` for all `λ ∈ ℂ` (`∂` acting from the
right). -/
theorem appendix_2_ii_rightDiracD_distUStar {m : ℕ} (s : ℂ) : rightDiracD (distUStar m s) =
    (-2 * (Real.pi : ℂ)) • distTStar m (s - 1) :=
  rightDiracD_distUStar s

/-- **[Bra25, Appendix B, (iii), p. 80]**: `ET*_λ = λT*_λ` for all `λ ∈ ℂ` (new in [Bra25]). -/
theorem appendix_2_iii {m : ℕ} (s : ℂ) : eulerD (distTStar m s) = s • distTStar m s :=
  eulerD_distTStar s

/-- **[Bra25, Appendix B, (iii), p. 80]**: `EU*_λ = λU*_λ` for all `λ ∈ ℂ` (new in [Bra25]). -/
theorem appendix_2_iii_eulerD_distUStar {m : ℕ} (hm : 0 < m) (s : ℂ) :
    eulerD (distUStar m s) = s • distUStar m s :=
  eulerD_distUStar hm s

/-- **[Bra25, Appendix B, (iv), p. 80]**: `ΓT*_λ = 0` for all `λ ∈ ℂ` (new in [Bra25]). -/
theorem appendix_2_iv {m : ℕ} (s : ℂ) : gammaD (distTStar m s) = 0 :=
  gammaD_distTStar s

/-- **[Bra25, Appendix B, (iv), p. 80]**: `ΓU*_λ = (m − 1)U*_λ` for all `λ ∈ ℂ` (new in [Bra25]). -/
theorem appendix_2_iv_gammaD_distUStar {m : ℕ} (s : ℂ) :
    gammaD (distUStar m s) = ((m : ℂ) - 1) • distUStar m s :=
  gammaD_distUStar s

/-- **[Bra25, Appendix B, (v), p. 80]**: `ΔT*_λ = 2πλT*_{λ−2}` for all `λ ∈ ℂ`. -/
theorem appendix_2_v {m : ℕ} (hm : 0 < m) (s : ℂ) : lapD (distTStar m s) = (2 * Real.pi * s : ℂ) •
    distTStar m (s - 2) :=
  lapD_distTStar hm s

/-- **[Bra25, Appendix B, (v), p. 80]**: `ΔU*_λ = 2π(λ − 1)U*_{λ−2}` for all `λ ∈ ℂ`. -/
theorem appendix_2_v_lapD_distUStar {m : ℕ} (hm : 0 < m) (s : ℂ) : lapD (distUStar m s) =
    (2 * Real.pi * (s - 1) : ℂ) • distUStar m (s - 2) :=
  lapD_distUStar hm s

/-- **[Bra25, Appendix B, (vi), p. 80]**: `F[T*_λ] = T*_{−λ−m}`, through the tempered `tStar`: `T*_λ` and
`T*_{−λ−m}` are `tStar_λ`, `tStar_{−λ−m}` on test functions, and `F[tStar_λ] = tStar_{−λ−m}`
(`fourier_tStar`, `F[f](y) = ∫ f(x)e^{−2πi⟨x, y⟩}dx`, the transform the paper attaches to
"property (iv)"). -/
theorem appendix_2_vi {m : ℕ} (hm : 0 < m) (s : ℂ) :
    (∀ φ : 𝓓(euclideanOpens m, ℝ), distTStar m s φ = ClassicalAnalysis.tStar
    (EuclideanSpace ℝ (Fin m)) s (testSchwartz φ.contDiff φ.hasCompactSupport) •
    (1 : ComplexClifford m)) ∧ FourierTransform.fourier
    (ClassicalAnalysis.tStar (EuclideanSpace ℝ (Fin m)) s) = ClassicalAnalysis.tStar
    (EuclideanSpace ℝ (Fin m)) (-s - m) ∧ ∀ φ : 𝓓(euclideanOpens m, ℝ), distTStar m (-s - m) φ =
    ClassicalAnalysis.tStar (EuclideanSpace ℝ (Fin m)) (-s - m)
    (testSchwartz φ.contDiff φ.hasCompactSupport) • (1 : ComplexClifford m) :=
  fourier_distTStar hm s

/-- **[Bra25, Appendix B, (vi), p. 80]**: `F[U*_λ] = −iU*_{−λ−m}`, through the tempered `uStar`, coordinatewise:
`F[uStar_{λ,j}] = −i uStar_{−λ−m,j}` (`fourier_uStar`). -/
theorem appendix_2_vi_fourier_distUStar {m : ℕ} (hm : 0 < m) (s : ℂ) :
    (∀ φ : 𝓓(euclideanOpens m, ℝ), distUStar m s φ = ∑ j, ClassicalAnalysis.uStar
    (EuclideanSpace ℝ (Fin m)) (EuclideanSpace.single j 1) s
    (testSchwartz φ.contDiff φ.hasCompactSupport) • cliffordE j) ∧
    (∀ j : Fin m, FourierTransform.fourier
    (ClassicalAnalysis.uStar (EuclideanSpace ℝ (Fin m)) (EuclideanSpace.single j 1) s) =
    (-Complex.I) • ClassicalAnalysis.uStar (EuclideanSpace ℝ (Fin m)) (EuclideanSpace.single j 1)
    (-s - m)) ∧ ∀ φ : 𝓓(euclideanOpens m, ℝ), distUStar m (-s - m) φ = ∑ j, ClassicalAnalysis.uStar
    (EuclideanSpace ℝ (Fin m)) (EuclideanSpace.single j 1) (-s - m)
    (testSchwartz φ.contDiff φ.hasCompactSupport) • cliffordE j :=
  fourier_distUStar hm s

/-- **[Bra25, Proposition A1, p. 80]**: `x⁻¹T*_λ ∋ −U*_{λ−1}` for all `λ`, and
`x⁻¹U*_λ ∋ 2π/(λ + m − 1) T*_{λ−1}` for `λ ≠ −m + 1`. -/
theorem proposition_4 {m : ℕ} (hm : 0 < m) (s : ℂ) : -distUStar m (s - 1) ∈ divX (distTStar m s) ∧
    (s ≠ 1 - m → ((2 * Real.pi) / (s + m - 1) : ℂ) • distTStar m (s - 1) ∈ divX (distUStar m s)) :=
  divX_distTStar_distUStar hm s

/-- **[Bra25, Remark A1, p. 81]**: `U*_{−m+1} = πU_{−m+1}`, `x⁻¹U_{−m+1} ∋ T_{−m} + δc` for all `c`, and
`δ = T*_{−m}/(π^{m/2}/Γ(m/2))`, so that the class `x⁻¹U*_{−m+1}` contains `πT_{−m}`, which is not in
the family `T*_λ`. -/
theorem remark_12 {m : ℕ} (c : ComplexClifford m) : distUStar m (1 - m) = (Real.pi : ℂ) • distU m
    (1 - m) ∧ distT m (-(m : ℂ)) + rmulD c (deltaD m) ∈ divX (distU m (1 - m)) ∧ distTStar m
    (-(m : ℂ)) = ((tStarDeltaCoeff m 0 : ℝ) : ℂ) • deltaD m :=
  distUStar_one_sub_eq_pi_smul_distU c

/-- **[Bra25, Proposition A2, p. 81]**: `DT*_λ ∋ (λ + m − 1)U*_{λ−1}` for all `λ`, and
`DU*_λ ∋ −2πλ/(λ + m − 1) T*_{λ−1}` for `λ ≠ −m + 1` (`D` on distributions is a class). -/
theorem proposition_5 {m : ℕ} (hm : 0 < m) (s : ℂ) : (s + m - 1) • distUStar m (s - 1) ∈
    signumDiracD (distTStar m s) ∧
    (s ≠ 1 - m → (-(2 * Real.pi * s) / (s + m - 1) : ℂ) • distTStar m (s - 1) ∈ signumDiracD
    (distUStar m s)) :=
  signumDiracD_distTStar_distUStar hm s

/-- **[Bra25, Lemma A4, p. 82]**: `(T*_λ)^∨ = ωT*_λ = ˢU*_λ` for all `λ`. -/
theorem lemma_6 {m : ℕ} (s : ℂ) : vee (distTStar m s) = signumUStar m s :=
  vee_distTStar s

/-- **[Bra25, Lemma A4, p. 82]**: `(U*_λ)^∨ = ωU*_λ = −ˢT*_λ` for all `λ`. -/
theorem lemma_6_U {m : ℕ} (s : ℂ) : vee (distUStar m s) = -signumTStar m s :=
  vee_distUStar s

/-- **[Bra25, Proposition A3, p. 82]**: `xˢT*_λ = ˢU*_{λ+1}` and `xˢU*_λ = −(λ + m)/(2π) ˢT*_{λ+1}` for all
`λ`. -/
theorem proposition_6 {m : ℕ} (hm : 0 < m) (s : ℂ) : sVecMul (signumTStar m s) = signumUStar m
    (s + 1) ∧ sVecMul (signumUStar m s) = -((s + m) / (2 * Real.pi) : ℂ) • signumTStar m (s + 1) :=
  sVecMul_signumTStar_signumUStar hm s

/-- **[Bra25, Proposition A4, p. 82]**: `DˢT*_λ = 2πˢU*_{λ−1}` and `DˢU*_λ = −λˢT*_{λ−1}` for all `λ`. -/
theorem proposition_7 {m : ℕ} (hm : 0 < m) (s : ℂ) : sDirac (signumTStar m s) = (2 * Real.pi : ℂ) •
    signumUStar m (s - 1) ∧ sDirac (signumUStar m s) = -s • signumTStar m (s - 1) :=
  sDirac_signumTStar_signumUStar hm s

/-- **[Bra25, Proposition A5, p. 83]**: for `λ ≠ −m + 1`, `x⁻¹ˢT*_λ ∋ −2π/(λ + m − 1) ˢU*_{λ−1}` and
`∂ˢT*_λ ∋ 2πλ/(λ + m − 1) ˢU*_{λ−1}`; for all `λ`, `x⁻¹ˢU*_λ ∋ ˢT*_{λ−1}` and
`∂ˢU*_λ ∋ −(λ + m − 1)ˢT*_{λ−1}` (`x⁻¹` and `∂` on signumdistributions are classes). -/
theorem proposition_8 {m : ℕ} (hm : 0 < m) (s : ℂ) :
    (s ≠ 1 - m → (-(2 * Real.pi) / (s + m - 1) : ℂ) • signumUStar m (s - 1) ∈ sDivX
    (signumTStar m s) ∧ ((2 * Real.pi * s) / (s + m - 1) : ℂ) • signumUStar m (s - 1) ∈ sDiracClass
    (signumTStar m s)) ∧ signumTStar m (s - 1) ∈ sDivX (signumUStar m s) ∧ -(s + m - 1) •
    signumTStar m (s - 1) ∈ sDiracClass (signumUStar m s) :=
  sDivX_sDiracClass_signumTStar_signumUStar hm s

/-! ### Appendix C: spherical means (pp. 83–84) -/

/-- **[Bra25, Definition A2, p. 83]**: the spherical means
`Σ⁰[φ](r) = (1/a_m)∫_{S^{m−1}} φ(rω) dS_ω` and `Σ¹[φ](r) = (1/a_m)∫_{S^{m−1}} ωφ(rω) dS_ω`, the
latter coordinate by coordinate; they are defined for every real `r`. -/
theorem definition_17 {m : ℕ} (φ : EuclideanPoint m → ℝ) (r : ℝ) :
    sphericalMean m φ r = (sphereArea m)⁻¹ * ∫ w, φ (r • euclideanSpaceEquiv m w) ∂sphereMeasure m ∧
      ∀ j, sphericalMeanCoord m j φ r = (sphereArea m)⁻¹ *
        ∫ w, (w : EuclideanSpace ℝ (Fin m)) j * φ (r • euclideanSpaceEquiv m w) ∂sphereMeasure m :=
  ⟨rfl, fun _ => rfl⟩

/-- **[Bra25, Appendix C, p. 83]**: `Σ⁰[φ](0) = φ(0)` and `Σ¹[φ](0) = 0`, `∫_{S^{m−1}} ω dS_ω`
vanishing. -/
theorem appendix_3_zero {m : ℕ} (hm : 0 < m) (φ : EuclideanPoint m → ℝ) :
    sphericalMean m φ 0 = φ 0 ∧ (∀ j, sphericalMeanCoord m j φ 0 = 0) ∧
      ∀ j : Fin m, ∫ w : unitSphere m, (w : EuclideanSpace ℝ (Fin m)) j ∂sphereMeasure m = 0 :=
  sphericalMean_zero hm φ

/-- **[Bra25, Appendix C, p. 83]**: for `r < 0` the spherical mean `Σ⁰[φ]` is the even extension,
`a_mΣ⁰[φ](−r) = a_mΣ⁰[φ](r)`. -/
theorem appendix_3_even {m : ℕ} (φ : EuclideanPoint m → ℝ) (r : ℝ) :
    sphereIntegralRadial m φ (-r) = sphereIntegralRadial m φ r :=
  sphereIntegralRadial_neg φ r

/-- **[Bra25, Appendix C, p. 83]**: for `r < 0` the spherical mean `Σ¹[φ]` is the odd extension,
`a_mΣ¹[φ](−r) = −a_mΣ¹[φ](r)`, in coordinates. -/
theorem appendix_3_odd {m : ℕ} (j : Fin m) (φ : EuclideanPoint m → ℝ) (r : ℝ) :
    sphereIntegralRadialCoord m j φ (-r) = -sphereIntegralRadialCoord m j φ r :=
  sphereIntegralRadialCoord_neg j φ r

/-- **[Bra25, Lemma A5, p. 83]**: `Σ⁰[ωφ] = Σ¹[φ]`, in coordinates, `r > 0` ([Bra24c, Lemma 5]). -/
theorem lemma_7 {m : ℕ} (j : Fin m) (φ : EuclideanPoint m → ℝ) {r : ℝ} (hr : 0 < r) :
    sphericalMean m (fun x => x j / euclideanNorm x * φ x) r = sphericalMeanCoord m j φ r :=
  sphericalMean_omega_mul j φ hr

/-- **[Bra25, Lemma A5, p. 83]**: `Σ¹[ωφ] = −Σ⁰[φ]`, its scalar part: `Σⱼ Σ¹ⱼ[ωⱼφ] = Σ⁰[φ]`, `r > 0`
([Bra24c, Lemma 5]). -/
theorem lemma_7_coord {m : ℕ} (φ : EuclideanPoint m → ℝ) {r : ℝ} (hr : 0 < r) (hφ : Continuous φ) :
    ∑ j, sphericalMeanCoord m j (fun x => x j / euclideanNorm x * φ x) r = sphericalMean m φ r :=
  sum_sphericalMeanCoord_omega_mul φ hr hφ

/-- **[Bra25, Lemma A5, p. 83]**: `Σ¹[ωφ] = −Σ⁰[φ]` is scalar, its bivector part vanishing:
`Σ¹ⱼ[ωₖφ] = Σ¹ₖ[ωⱼφ]`. -/
theorem lemma_7_bivector {m : ℕ} (j k : Fin m) (φ : EuclideanPoint m → ℝ) (r : ℝ) :
    sphericalMeanCoord m j (fun x => x k / euclideanNorm x * φ x) r =
      sphericalMeanCoord m k (fun x => x j / euclideanNorm x * φ x) r :=
  sphericalMeanCoord_omega_mul_comm j k φ r

/-- **[Bra25, Lemma A6, p. 83]**: `Σ⁰[∂_ωφ] = (m − 1)Σ¹[φ]`, in coordinates and times `a_m`, `r > 0`
([Bra24c, Lemma 6], [BDS04, Proposition 3.1 (iii)]). -/
theorem lemma_8 {m : ℕ} {φ : EuclideanPoint m → ℝ} (hm : 0 < m) (hφ : ContDiff ℝ ∞ φ) (j : Fin m)
    {r : ℝ} (hr : 0 < r) :
    sphereIntegralRadial m (angularDeriv m j φ) r = ((m : ℝ) - 1) * sphereIntegralRadialCoord m j φ r :=
  sphereIntegralRadial_angularDeriv hm hφ j hr

/-- **[Bra25, Lemma A6, p. 83]**: `Σ¹[∂_ωφ] = 0`, its scalar part times `a_m`, `r > 0`. -/
theorem lemma_8_coord {m : ℕ} {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ) {r : ℝ}
    (hr : 0 < r) : ∑ j, sphereIntegralRadialCoord m j (angularDeriv m j φ) r = 0 :=
  sum_sphereIntegralRadialCoord_angularDeriv hφ hr

/-- **[Bra25, Lemma A6, p. 83]**: `Σ¹[∂_ωφ] = 0`, its bivector part, `r > 0`. -/
theorem lemma_8_bivector {m : ℕ} {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ) (j k : Fin m)
    {r : ℝ} (hr : 0 < r) :
    sphereIntegralRadialCoord m j (angularDeriv m k φ) r =
      sphereIntegralRadialCoord m k (angularDeriv m j φ) r :=
  sphereIntegralRadialCoord_angularDeriv_comm hφ j k hr

/-- **[Bra25, Lemma A7, p. 83]**: `Σ⁰[∂φ] = (∂_r + (m − 1)/r)Σ¹[φ]`, in coordinates, times `a_m` and
`r` ([Bra24c, Lemma 7], [BDS04, Proposition 3.1 (i)]). -/
theorem lemma_9 {m : ℕ} {φ : EuclideanPoint m → ℝ} (hm : 0 < m) (hφ : ContDiff ℝ ∞ φ) (j : Fin m)
    {r : ℝ} (hr : 0 < r) :
    r * sphereIntegralRadial m (coordDeriv j φ) r =
      r * deriv (sphereIntegralRadialCoord m j φ) r +
        ((m : ℝ) - 1) * sphereIntegralRadialCoord m j φ r :=
  mul_sphereIntegralRadial_coordDeriv hm hφ j hr

/-- **[Bra25, Lemma A7, p. 83]**: `Σ¹[∂φ] = −∂_rΣ⁰[φ]`, the scalar part times `a_m` and `r`. -/
theorem lemma_9_coord {m : ℕ} {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ) (r : ℝ) :
    r * ∑ j, sphereIntegralRadialCoord m j (coordDeriv j φ) r =
      r * deriv (sphereIntegralRadial m φ) r :=
  mul_sum_sphereIntegralRadialCoord_coordDeriv hφ r

/-- **[Bra25, Lemma A7, p. 83]**: `Σ¹[∂φ]` is scalar, its bivector part vanishing. -/
theorem lemma_9_bivector {m : ℕ} {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ) (r : ℝ)
    (j k : Fin m) :
    sphereIntegralRadialCoord m j (coordDeriv k φ) r =
      sphereIntegralRadialCoord m k (coordDeriv j φ) r :=
  sphereIntegralRadialCoord_coordDeriv_comm hφ k j r

/-- **[Bra25, Lemma A8, p. 84]**: `{∂_r^{2ℓ}Σ⁰[φ](r)}_{r=0} = (−1)^ℓ (2ℓ)!(m + 2ℓ)/C(m, ℓ)
{∂^{2ℓ}φ(x)}_{x=0}`, `{∂^{2ℓ}φ}(0) = (−1)^ℓΔ^ℓφ(0)`. -/
theorem lemma_10 {m : ℕ} {φ : EuclideanPoint m → ℝ} (hm : 0 < m) (hφ : ContDiff ℝ ∞ φ) (l : ℕ) :
    iteratedDeriv (2 * l) (sphericalMean m φ) 0 =
      (-1) ^ l * ((2 * l).factorial * (m + 2 * l) / cmlCoeff m l) *
        ((-1) ^ l * (hessianTrace^[l] φ) 0) :=
  iteratedDeriv_two_mul_sphericalMean_zero hm hφ l

/-- **[Bra25, Lemma A8, p. 84]**: `{∂_r^{2ℓ+1}Σ⁰[φ](r)}_{r=0} = 0`. -/
theorem lemma_10_odd {m : ℕ} {φ : EuclideanPoint m → ℝ} (hm : 0 < m) (hφ : ContDiff ℝ ∞ φ)
    (hcs : HasCompactSupport φ) (l : ℕ) : iteratedDeriv (2 * l + 1) (sphericalMean m φ) 0 = 0 :=
  (sphericalMean_taylor hm hφ hcs).2.2.2.1 (2 * l + 1) (odd_two_mul_add_one l)

/-- **[Bra25, Lemma A8, p. 84]**: `C(m, ℓ) = 2^ℓ ℓ! m(m + 2)⋯(m + 2ℓ)`. -/
theorem lemma_10_constant {m : ℕ} (hm : 0 < m) (l : ℕ) :
    cmlCoeff m l = 2 ^ l * l.factorial * ∏ i ∈ Finset.range (l + 1), ((m : ℝ) + 2 * i) :=
  cmlCoeff_eq_prod hm l

/-- **[Bra25, Lemma A9, p. 84]**: `{∂_r^{2ℓ}Σ¹[φ](r)}_{r=0} = 0`, in coordinates. -/
theorem lemma_11_even {m : ℕ} {φ : EuclideanPoint m → ℝ} (hm : 0 < m) (hφ : ContDiff ℝ ∞ φ)
    (hcs : HasCompactSupport φ) (j : Fin m) (l : ℕ) :
    iteratedDeriv (2 * l) (sphericalMeanCoord m j φ) 0 = 0 :=
  (sphericalMeanCoord_taylor hm hφ hcs j).2.2.2.1 (2 * l) (even_two_mul l)

/-- **[Bra25, Lemma A9, p. 84]**: `{∂_r^{2ℓ+1}Σ¹[φ](r)}_{r=0} = (−1)^ℓ (2ℓ + 1)!/C(m, ℓ)
{∂^{2ℓ+1}φ(x)}_{x=0}`, in coordinates, `{∂^{2ℓ+1}φ}ⱼ(0) = (−1)^ℓ∂ⱼΔ^ℓφ(0)`. -/
theorem lemma_11 {m : ℕ} {φ : EuclideanPoint m → ℝ} (hm : 0 < m) (hφ : ContDiff ℝ ∞ φ)
    (j : Fin m) (l : ℕ) :
    iteratedDeriv (2 * l + 1) (sphericalMeanCoord m j φ) 0 =
      (-1) ^ l * ((2 * l + 1).factorial / cmlCoeff m l) *
        ((-1) ^ l * coordDeriv j (hessianTrace^[l] φ) 0) :=
  iteratedDeriv_two_mul_add_one_sphericalMeanCoord_zero hm hφ j l

/-! ### Appendix D: some specific distributions (pp. 84–88) -/

/-- **[Bra25, Appendix D]**: `⟨T₀, φ⟩ = ∫φ`, so `T₀ = 1`. -/
theorem appendix_4_T_zero {m : ℕ} (hm : 0 < m) (φ : 𝓓(euclideanOpens m, ℝ)) : radialFamilyT m 0 φ =
    ((∫ y, φ y : ℝ) : ℂ) :=
  distT_zero_apply_eq_integral hm φ

/-- **[Bra25, Appendix D]**: `⟨U₀, φ⟩ⱼ = ∫ωⱼφ`, so `U₀ = ω`. -/
theorem appendix_4_U_zero_integral {m : ℕ} (hm : 0 < m) (φ : 𝓓(euclideanOpens m, ℝ)) (j : Fin m) :
    radialFamilyU m j 0 φ = ((∫ y, y j / euclideanNorm y * φ y : ℝ) : ℂ) :=
  distU_zero_apply_eq_integral hm φ j

/-- **[Bra25, Appendix D], `U₀ = ω`** (`m ≥ 2`): `xU₀ = −T₁`, `∂U₀ = −(m − 1)T_{−1}`,
`ΔU₀ = −(m − 1)U_{−2}`, `EU₀ = 0`, `ΓU₀ = (m − 1)U₀`, `Δ*U₀ = −(m − 1)U₀`. -/
theorem appendix_4_U_zero {m : ℕ} (hm : 2 ≤ m) : vecMulD (distU m 0) = -distT m 1 ∧ diracD
    (distU m 0) = -((m : ℂ) - 1) • distT m (-1) ∧ lapD (distU m 0) = -((m : ℂ) - 1) • distU m (-2) ∧
    eulerD (distU m 0) = 0 ∧ gammaD (distU m 0) = ((m : ℂ) - 1) • distU m 0 ∧ lapBeltramiD
    (distU m 0) = -((m : ℂ) - 1) • distU m 0 :=
  distU_zero_operators hm

/-- **[Bra25, Appendix D], `T_{−m+2} = 1/r^{m−2}`**: `xT_{−m+2} = U_{−m+3}`,
`∂T_{−m+2} = −(m − 2)U_{−m+1}`, `ΔT_{−m+2} = −a_m(m − 2)δ`, `ET_{−m+2} = −(m − 2)T_{−m+2}`,
`ΓT_{−m+2} = 0`, `Δ*T_{−m+2} = 0`. -/
theorem appendix_4_T_two_sub {m : ℕ} : vecMulD (distT m (2 - m)) = distU m (3 - m) ∧ diracD
    (distT m (2 - m)) = -((m : ℂ) - 2) • distU m (1 - m) ∧ lapD (distT m (2 - m)) =
    -(((sphereArea m * (m - 2) : ℝ)) : ℂ) • deltaD m ∧ eulerD (distT m (2 - m)) = -((m : ℂ) - 2) •
    distT m (2 - m) ∧ gammaD (distT m (2 - m)) = 0 ∧ lapBeltramiD (distT m (2 - m)) = 0 :=
  distT_two_sub_operators

/-- **[Bra25, Appendix D], `T_{−m+1} = 1/r^{m−1}`**: `xT_{−m+1} = U_{−m+2}`,
`∂T_{−m+1} = −(m − 1)U_{−m}`, `ΔT_{−m+1} = (m − 1)T_{−m−1}`, `ET_{−m+1} = −(m − 1)T_{−m+1}`,
`ΓT_{−m+1} = 0`, `Δ*T_{−m+1} = 0`. -/
theorem appendix_4_T_one_sub {m : ℕ} : vecMulD (distT m (1 - m)) = distU m (2 - m) ∧ diracD
    (distT m (1 - m)) = -((m : ℂ) - 1) • distU m (-(m : ℂ)) ∧ lapD (distT m (1 - m)) = ((m : ℂ) - 1)
    • distT m (-(m : ℂ) - 1) ∧ eulerD (distT m (1 - m)) = -((m : ℂ) - 1) • distT m (1 - m) ∧ gammaD
    (distT m (1 - m)) = 0 ∧ lapBeltramiD (distT m (1 - m)) = 0 :=
  distT_one_sub_operators

/-- **[Bra25, Appendix D], `U_{−m+1} = ω/r^{m−1}`**: `xU_{−m+1} = −T_{−m+2}`, `∂U_{−m+1} = −a_mδ`,
`ΔU_{−m+1} = a_m∂δ`, `EU_{−m+1} = −(m − 1)U_{−m+1}`, `ΓU_{−m+1} = (m − 1)U_{−m+1}`,
`Δ*U_{−m+1} = −(m − 1)U_{−m+1}`. -/
theorem appendix_4_U_one_sub {m : ℕ} (hm : 0 < m) : vecMulD (distU m (1 - m)) = -distT m (2 - m) ∧
    diracD (distU m (1 - m)) = -((sphereArea m : ℝ) : ℂ) • deltaD m ∧ lapD (distU m (1 - m)) =
    ((sphereArea m : ℝ) : ℂ) • diracDeltaPow m 1 ∧ eulerD (distU m (1 - m)) = -((m : ℂ) - 1) • distU
    m (1 - m) ∧ gammaD (distU m (1 - m)) = ((m : ℂ) - 1) • distU m (1 - m) ∧ lapBeltramiD
    (distU m (1 - m)) = -((m : ℂ) - 1) • distU m (1 - m) :=
  distU_one_sub_operators hm

/-- **[Bra25, Appendix D], `T_{−m}`**: `xT_{−m} = U_{−m+1}`, `∂T_{−m} = −mU_{−m−1} − (1/m)a_m∂δ`,
`ET_{−m} = −mT_{−m} + a_mδ`, `ΓT_{−m} = 0`, `Δ*T_{−m} = 0`. -/
theorem appendix_4_T_neg {m : ℕ} (hm : 0 < m) : vecMulD (distT m (-(m : ℂ))) = distU m (1 - m) ∧
    diracD (distT m (-(m : ℂ))) = -(m : ℂ) • distU m (-(m : ℂ) - 1) - ((sphereArea m / m : ℝ) : ℂ) •
    diracDeltaPow m 1 ∧ eulerD (distT m (-(m : ℂ))) = -(m : ℂ) • distT m (-(m : ℂ)) +
    ((sphereArea m : ℝ) : ℂ) • deltaD m ∧ gammaD (distT m (-(m : ℂ))) = 0 ∧ lapBeltramiD
    (distT m (-(m : ℂ))) = 0 :=
  distT_neg_operators hm

/-- **[Bra25, Appendix D], `U_{−m} = Pv ω/r^m`**: `xU_{−m} = −T_{−m+1}`, `∂U_{−m} = T_{−m−1}`,
`ΔU_{−m} = (m + 1)U_{−m−2}`, `EU_{−m} = −mU_{−m}`, `ΓU_{−m} = (m − 1)U_{−m}`,
`Δ*U_{−m} = −(m − 1)U_{−m}`. -/
theorem appendix_4_U_neg {m : ℕ} : vecMulD (distU m (-(m : ℂ))) = -distT m (1 - m) ∧ diracD
    (distU m (-(m : ℂ))) = distT m (-(m : ℂ) - 1) ∧ lapD (distU m (-(m : ℂ))) = ((m : ℂ) + 1) •
    distU m (-(m : ℂ) - 2) ∧ eulerD (distU m (-(m : ℂ))) = -(m : ℂ) • distU m (-(m : ℂ)) ∧ gammaD
    (distU m (-(m : ℂ))) = ((m : ℂ) - 1) • distU m (-(m : ℂ)) ∧ lapBeltramiD (distU m (-(m : ℂ))) =
    -((m : ℂ) - 1) • distU m (-(m : ℂ)) :=
  distU_neg_operators

/-- **[Bra25, Appendix D], `T_{−m−1}`**: `xT_{−m−1} = U_{−m}`, `∂T_{−m−1} = −(m + 1)U_{−m−2}`,
`ΔT_{−m−1} = 3(m + 1)T_{−m−3}`, `ET_{−m−1} = −(m + 1)T_{−m−1}`, `ΓT_{−m−1} = 0`, `Δ*T_{−m−1} = 0`.
-/
theorem appendix_4_T_neg_sub_one {m : ℕ} : vecMulD (distT m (-(m : ℂ) - 1)) = distU m (-(m : ℂ)) ∧
    diracD (distT m (-(m : ℂ) - 1)) = -((m : ℂ) + 1) • distU m (-(m : ℂ) - 2) ∧ lapD
    (distT m (-(m : ℂ) - 1)) = (3 * ((m : ℂ) + 1)) • distT m (-(m : ℂ) - 3) ∧ eulerD
    (distT m (-(m : ℂ) - 1)) = -((m : ℂ) + 1) • distT m (-(m : ℂ) - 1) ∧ gammaD
    (distT m (-(m : ℂ) - 1)) = 0 ∧ lapBeltramiD (distT m (-(m : ℂ) - 1)) = 0 :=
  distT_neg_sub_one_operators

/-- **[Bra25, Appendix D], `U₀ = ω`, spherical part** (`m ≥ 2`): `(ω∂_r)U₀ = 0`,
`(r⁻¹∂_ω)U₀ = −(m − 1)T_{−1}`, `∂_ωU₀ = −(m − 1)ˢT₀`, `r⁻²Δ*U₀ = −(m − 1)U_{−2}`, `∂_r²U₀ = 0`,
`r⁻¹∂_rU₀ = 0`, `DU₀ = 0`, `ZU₀ = 0`, `r⁻²Z*U₀ = 0`. -/
theorem appendix_4_U_zero_spherical {m : ℕ} (hm : 2 ≤ m) : (0 : CliffordDist m) ∈ radialDiracD
    (distU m 0) ∧ -((m : ℂ) - 1) • distT m (-1) ∈ angularDiracD (distU m 0) ∧ angularDerivD
    (distU m 0) = -((m : ℂ) - 1) • signumT m 0 ∧ -((m : ℂ) - 1) • distU m (-2) ∈ lapBeltramiOverR2D
    (distU m 0) ∧ (0 : CliffordDist m) ∈ radialSecondD (distU m 0) ∧ (0 : CliffordDist m) ∈
    radialFirstOverRD (distU m 0) ∧ (0 : CliffordDist m) ∈ signumDiracD (distU m 0) ∧
    (0 : CliffordDist m) ∈ signumLapD (distU m 0) ∧ (0 : CliffordDist m) ∈ zStarOverR2D
    (distU m 0) :=
  distU_zero_spherical_operators hm

/-- **[Bra25, Appendix D], `T_{−m+2} = 1/r^{m−2}`, spherical part**:
`(ω∂_r)T_{−m+2} = −(m − 2)U_{−m+1}`, `(r⁻¹∂_ω)T_{−m+2} = 0`,
`∂_r²T_{−m+2} = (m − 2)(m − 1)T_{−m} − a_m(m − 2)δ`, `r⁻¹∂_rT_{−m+2} = −(m − 2)T_{−m}`,
`r⁻²Δ*T_{−m+2} = 0`, `DT_{−m+2} = U_{−m+1}`, `ZT_{−m+2} = −(m − 1)T_{−m} + a_mδ`,
`r⁻²Z*T_{−m+2} = −(m − 1)T_{−m} + (m − 1)a_mδ`. -/
theorem appendix_4_T_two_sub_spherical {m : ℕ} (hm : 0 < m) : -((m : ℂ) - 2) • distU m (1 - m) ∈
    radialDiracD (distT m (2 - m)) ∧ (0 : CliffordDist m) ∈ angularDiracD (distT m (2 - m)) ∧
    (((m : ℂ) - 2) * ((m : ℂ) - 1)) • distT m (-(m : ℂ)) - ((sphereArea m : ℝ) * ((m : ℂ) - 2)) •
    deltaD m ∈ radialSecondD (distT m (2 - m)) ∧ -((m : ℂ) - 2) • distT m (-(m : ℂ)) ∈
    radialFirstOverRD (distT m (2 - m)) ∧ (0 : CliffordDist m) ∈ lapBeltramiOverR2D
    (distT m (2 - m)) ∧ distU m (1 - m) ∈ signumDiracD (distT m (2 - m)) ∧ -((m : ℂ) - 1) • distT m
    (-(m : ℂ)) + ((sphereArea m : ℝ) : ℂ) • deltaD m ∈ signumLapD (distT m (2 - m)) ∧ -((m : ℂ) - 1)
    • distT m (-(m : ℂ)) + (((m : ℂ) - 1) * (sphereArea m : ℝ)) • deltaD m ∈ zStarOverR2D
    (distT m (2 - m)) :=
  distT_two_sub_spherical_operators hm

/-- **[Bra25, Appendix D], `T_{−m+1} = 1/r^{m−1}`, spherical part**:
`(ω∂_r)T_{−m+1} = −(m − 1)U_{−m}`, `(r⁻¹∂_ω)T_{−m+1} = 0`, `∂_r²T_{−m+1} = (m − 1)mT_{−m−1}`,
`r⁻¹∂_rT_{−m+1} = −(m − 1)T_{−m−1}`, `r⁻²Δ*T_{−m+1} = 0`, `DT_{−m+1} = 0`, `ZT_{−m+1} = 0`,
`r⁻²Z*T_{−m+1} = −(m − 1)T_{−m−1}`. -/
theorem appendix_4_T_one_sub_spherical {m : ℕ} : -((m : ℂ) - 1) • distU m (-(m : ℂ)) ∈ radialDiracD
    (distT m (1 - m)) ∧ (0 : CliffordDist m) ∈ angularDiracD (distT m (1 - m)) ∧ (((m : ℂ) - 1) * m)
    • distT m (-(m : ℂ) - 1) ∈ radialSecondD (distT m (1 - m)) ∧ -((m : ℂ) - 1) • distT m
    (-(m : ℂ) - 1) ∈ radialFirstOverRD (distT m (1 - m)) ∧ (0 : CliffordDist m) ∈ lapBeltramiOverR2D
    (distT m (1 - m)) ∧ (0 : CliffordDist m) ∈ signumDiracD (distT m (1 - m)) ∧ (0 : CliffordDist m)
    ∈ signumLapD (distT m (1 - m)) ∧ -((m : ℂ) - 1) • distT m (-(m : ℂ) - 1) ∈ zStarOverR2D
    (distT m (1 - m)) :=
  distT_one_sub_spherical_operators

/-- **[Bra25, Appendix D], `U_{−m+1} = ω/r^{m−1}`, spherical part**:
`(ω∂_r)U_{−m+1} = (m − 1)T_{−m} − a_mδ`, `(r⁻¹∂_ω)U_{−m+1} = −(m − 1)T_{−m}`,
`r⁻²Δ*U_{−m+1} = −(m − 1)U_{−m−1}`, `∂_r²U_{−m+1} = (m − 1)mU_{−m−1} + ((2m − 1)/m)a_m∂δ`,
`r⁻¹∂_rU_{−m+1} = −(m − 1)U_{−m−1} − (1/m)a_m∂δ`, `DU_{−m+1} = (m − 1)T_{−m} − a_mδ`,
`ZU_{−m+1} = (m − 1)U_{−m−1} + a_m∂δ`, `r⁻²Z*U_{−m+1} = 0`. -/
theorem appendix_4_U_one_sub_spherical {m : ℕ} (hm : 0 < m) : ((m : ℂ) - 1) • distT m (-(m : ℂ)) -
    ((sphereArea m : ℝ) : ℂ) • deltaD m ∈ radialDiracD (distU m (1 - m)) ∧ -((m : ℂ) - 1) • distT m
    (-(m : ℂ)) ∈ angularDiracD (distU m (1 - m)) ∧ -((m : ℂ) - 1) • distU m (-(m : ℂ) - 1) ∈
    lapBeltramiOverR2D (distU m (1 - m)) ∧ (((m : ℂ) - 1) * m) • distU m (-(m : ℂ) - 1) +
    (((2 * m - 1) / m * sphereArea m : ℝ) : ℂ) • diracDeltaPow m 1 ∈ radialSecondD (distU m (1 - m))
    ∧ -((m : ℂ) - 1) • distU m (-(m : ℂ) - 1) - ((sphereArea m / m : ℝ) : ℂ) • diracDeltaPow m 1 ∈
    radialFirstOverRD (distU m (1 - m)) ∧ ((m : ℂ) - 1) • distT m (-(m : ℂ)) -
    ((sphereArea m : ℝ) : ℂ) • deltaD m ∈ signumDiracD (distU m (1 - m)) ∧ ((m : ℂ) - 1) • distU m
    (-(m : ℂ) - 1) + ((sphereArea m : ℝ) : ℂ) • diracDeltaPow m 1 ∈ signumLapD (distU m (1 - m)) ∧
    (0 : CliffordDist m) ∈ zStarOverR2D (distU m (1 - m)) :=
  distU_one_sub_spherical_operators hm

/-- **[Bra25, Appendix D], `T_{−m}`**: `ΔT_{−m} = 2mT_{−m−2} + ((m + 2)/2m)a_m∂²δ`, and the
spherical part: `(ω∂_r)T_{−m} = −mU_{−m−1} − (1/m)a_m∂δ`, `(r⁻¹∂_ω)T_{−m} = 0`,
`∂_r²T_{−m} = m(m + 1)T_{−m−2} + ((2m + 1)/2m)a_m∂²δ`, `r⁻¹∂_rT_{−m} = −mT_{−m−2} − (1/2m)a_m∂²δ`,
`r⁻²Δ*T_{−m} = 0`, `DT_{−m} = −U_{−m−1} − (1/m)a_m∂δ`,
`ZT_{−m} = (m + 1)T_{−m−2} + ((m + 2)/2m)a_m∂²δ`, `r⁻²Z*T_{−m} = −(m − 1)T_{−m−2}`. -/
theorem appendix_4_T_neg_spherical {m : ℕ} (hm : 0 < m) : lapD (distT m (-(m : ℂ))) = (2 * (m : ℂ))
    • distT m (-(m : ℂ) - 2) + (((m + 2) / (2 * m) * sphereArea m : ℝ) : ℂ) • diracDeltaPow m 2 ∧
    -(m : ℂ) • distU m (-(m : ℂ) - 1) - ((sphereArea m / m : ℝ) : ℂ) • diracDeltaPow m 1 ∈
    radialDiracD (distT m (-(m : ℂ))) ∧ (0 : CliffordDist m) ∈ angularDiracD (distT m (-(m : ℂ))) ∧
    ((m : ℂ) * (m + 1)) • distT m (-(m : ℂ) - 2) + (((2 * m + 1) / (2 * m) * sphereArea m : ℝ) : ℂ)
    • diracDeltaPow m 2 ∈ radialSecondD (distT m (-(m : ℂ))) ∧ -(m : ℂ) • distT m (-(m : ℂ) - 2) -
    ((sphereArea m / (2 * m) : ℝ) : ℂ) • diracDeltaPow m 2 ∈ radialFirstOverRD (distT m (-(m : ℂ)))
    ∧ (0 : CliffordDist m) ∈ lapBeltramiOverR2D (distT m (-(m : ℂ))) ∧ -distU m (-(m : ℂ) - 1) -
    ((sphereArea m / m : ℝ) : ℂ) • diracDeltaPow m 1 ∈ signumDiracD (distT m (-(m : ℂ))) ∧
    ((m : ℂ) + 1) • distT m (-(m : ℂ) - 2) + (((m + 2) / (2 * m) * sphereArea m : ℝ) : ℂ) •
    diracDeltaPow m 2 ∈ signumLapD (distT m (-(m : ℂ))) ∧ -((m : ℂ) - 1) • distT m (-(m : ℂ) - 2) ∈
    zStarOverR2D (distT m (-(m : ℂ))) :=
  distT_neg_spherical_operators hm

/-- **[Bra25, Appendix D], `T_{−m}`**: `⟨T_{−m}, φ⟩ = lim_{ε→0+} (∫_{|x|>ε} φ/r^m + C₀φ(0) ln ε)`,
`C₀ = a_m` the residue constant of `T_λ` at `λ = −m` (`radialResidueCoeff m 0`). -/
theorem appendix_4_T_neg_limit {m : ℕ} (hm : 0 < m) (φ : 𝓓(euclideanOpens m, ℝ)) : Tendsto
    (fun ε : ℝ =>
    (∫ y in {y : EuclideanPoint m | ε < euclideanNorm y}, euclideanNorm y ^ (-(m : ℝ)) * φ y) +
    radialResidueCoeff m 0 * φ 0 * Real.log ε) (𝓝[>] 0) (𝓝 (radialFamilyT m (-(m : ℂ)) φ).re) :=
  tendsto_integral_distT_neg hm φ

/-- **[Bra25, Appendix D], `U_{−m} = Pv ω/r^m`, spherical part**: `(ω∂_r)U_{−m} = mT_{−m−1}`,
`(r⁻¹∂_ω)U_{−m} = −(m − 1)T_{−m−1}`, `r⁻²Δ*U_{−m} = −(m − 1)U_{−m−2}`,
`∂_r²U_{−m} = m(m + 1)U_{−m−2}`, `r⁻¹∂_rU_{−m} = −mU_{−m−2}`, `DU_{−m} = mT_{−m−1}`,
`ZU_{−m} = 2mU_{−m−2}`, `r⁻²Z*U_{−m} = 0`. -/
theorem appendix_4_U_neg_spherical {m : ℕ} : (m : ℂ) • distT m (-(m : ℂ) - 1) ∈ radialDiracD
    (distU m (-(m : ℂ))) ∧ -((m : ℂ) - 1) • distT m (-(m : ℂ) - 1) ∈ angularDiracD
    (distU m (-(m : ℂ))) ∧ -((m : ℂ) - 1) • distU m (-(m : ℂ) - 2) ∈ lapBeltramiOverR2D
    (distU m (-(m : ℂ))) ∧ ((m : ℂ) * (m + 1)) • distU m (-(m : ℂ) - 2) ∈ radialSecondD
    (distU m (-(m : ℂ))) ∧ -(m : ℂ) • distU m (-(m : ℂ) - 2) ∈ radialFirstOverRD
    (distU m (-(m : ℂ))) ∧ (m : ℂ) • distT m (-(m : ℂ) - 1) ∈ signumDiracD (distU m (-(m : ℂ))) ∧
    (2 * (m : ℂ)) • distU m (-(m : ℂ) - 2) ∈ signumLapD (distU m (-(m : ℂ))) ∧ (0 : CliffordDist m)
    ∈ zStarOverR2D (distU m (-(m : ℂ))) :=
  distU_neg_spherical_operators

/-- **[Bra25, Appendix D], `U_{−m} = Pv ω/r^m`**:
`⟨U_{−m}, φ⟩ⱼ = lim_{R→∞} ∫_{|x|<R} (ωⱼ/r^m)(φ(x) − φ(0))`, the principal value of `ωⱼ/r^m` ([BDS04,
§6.2]). -/
theorem appendix_4_U_neg_pv {m : ℕ} (hm : 0 < m) (φ : 𝓓(euclideanOpens m, ℝ)) (j : Fin m) : Tendsto
    (fun R : ℝ => ∫ y in {y : EuclideanPoint m | euclideanNorm y < R}, y j / euclideanNorm y *
    (euclideanNorm y ^ (-(m : ℝ)) * (φ y - φ 0))) atTop (𝓝 (radialFamilyU m j (-(m : ℂ)) φ).re) :=
  tendsto_integral_distU_neg_pv hm φ j

/-- **[Bra25, Appendix D], `T_{−m−1} = Fp 1/r^{m+1}`, spherical part**:
`(ω∂_r)T_{−m−1} = −(m + 1)U_{−m−2}`, `(r⁻¹∂_ω)T_{−m−1} = 0`,
`∂_r²T_{−m−1} = (m + 1)(m + 2)T_{−m−3}`, `r⁻¹∂_rT_{−m−1} = −(m + 1)T_{−m−3}`, `r⁻²Δ*T_{−m−1} = 0`,
`DT_{−m−1} = −2U_{−m−2}`, `ZT_{−m−1} = 2(m + 2)T_{−m−3}`, `r⁻²Z*T_{−m−1} = −(m − 1)T_{−m−3}`. -/
theorem appendix_4_T_neg_sub_one_spherical {m : ℕ} : -((m : ℂ) + 1) • distU m (-(m : ℂ) - 2) ∈
    radialDiracD (distT m (-(m : ℂ) - 1)) ∧ (0 : CliffordDist m) ∈ angularDiracD
    (distT m (-(m : ℂ) - 1)) ∧ (((m : ℂ) + 1) * (m + 2)) • distT m (-(m : ℂ) - 3) ∈ radialSecondD
    (distT m (-(m : ℂ) - 1)) ∧ -((m : ℂ) + 1) • distT m (-(m : ℂ) - 3) ∈ radialFirstOverRD
    (distT m (-(m : ℂ) - 1)) ∧ (0 : CliffordDist m) ∈ lapBeltramiOverR2D (distT m (-(m : ℂ) - 1)) ∧
    -(2 : ℂ) • distU m (-(m : ℂ) - 2) ∈ signumDiracD (distT m (-(m : ℂ) - 1)) ∧ (2 * ((m : ℂ) + 2))
    • distT m (-(m : ℂ) - 3) ∈ signumLapD (distT m (-(m : ℂ) - 1)) ∧ -((m : ℂ) - 1) • distT m
    (-(m : ℂ) - 3) ∈ zStarOverR2D (distT m (-(m : ℂ) - 1)) :=
  distT_neg_sub_one_spherical_operators

/-- **[Bra25, Appendix D, p. 88]**: the kernel of the Hilbert–Dirac operator,
`∂(−(2/a_{m+1})Pv ω/r^m) = −(2/a_{m+1})Fp 1/r^{m+1}`, and `∂𝓗 = 𝓗∂`. -/
theorem appendix_4_p107 {m : ℕ} : diracD (-((2 / sphereArea (m + 1) : ℝ) : ℂ) • distU m (-(m : ℂ)))
    = -((2 / sphereArea (m + 1) : ℝ) : ℂ) • distT m (-(m : ℂ) - 1) ∧ rightDiracD
    (distU m (-(m : ℂ))) = diracD (distU m (-(m : ℂ))) :=
  diracD_hilbertDiracKernel

/-- **[Bra25, Appendix D, p. 85]**: `−(1/a_m)(1/(m − 2))(1/r^{m−2})` is the fundamental solution
of the Laplace operator (`m ≥ 3`). -/
theorem appendix_4_p101_fundamental {m : ℕ} (hm : 2 < m) : lapD
    (-((1 / (sphereArea m * (m - 2)) : ℝ) : ℂ) • distT m (2 - m)) = deltaD m :=
  lapD_fundamentalSolution_distT hm

/-- **[Bra25, Appendix D, p. 86]**: `−(1/a_m)ω/r^{m−1}` is the fundamental solution of the Dirac
operator. -/
theorem appendix_4_p103_fundamental {m : ℕ} (hm : 0 < m) : diracD
    (-((1 / sphereArea m : ℝ) : ℂ) • distU m (1 - m)) = deltaD m :=
  diracD_fundamentalSolution_distU hm

/-! ### Errata: the printed forms that fail -/

/-- **[Bra25, Lemma 1, p. 4]**, as printed: for a scalar distribution `T`, `x⁻¹T = S + δc` for any
`S` with `xS = T`, `c` being an arbitrary vector constant, i.e. the null-solutions of `x` are the
`δc` (as in [Bra24a, Lemma 1]). It fails for `m ≥ 2`:
`S₀ = e₁∂₂δ + e₂∂₁δ` solves `xS = 0` and is not of the form `δc` for any constant `c`, vector or
not. The true half, `S + δc ∈ x⁻¹T`, is `lemma_1`. -/
theorem lemma_1_printed {m : ℕ} (hm : 2 ≤ m) : ∃ S : CliffordDist m, vecMulD S = 0 ∧ ∀ c :
    ComplexClifford m, S ≠ rmulD c (deltaD m) :=
  exists_vecMulD_eq_zero_ne_deltaD hm

/-- **[Bra25, §9, p. 42]**, as printed: `Σ_{j<k} eⱼeₖ(dⱼdₖ − dₖdⱼ) = −(1/r²)Γ`. It fails for
`m ≥ 2`: `dⱼdₖ = dₖdⱼ` on signumdistributions, so the left side vanishes, and `0 ∈ [r⁻²(−ΓˢU)]`
fails at `ˢU = ωδ`, `Γ(ωδ) = (m − 1)ωδ`. -/
theorem section_9_p52_commutator_printed {m : ℕ} (hm : 2 ≤ m) : ¬ ∀ S : CliffordSignum m, ∑ p ∈
    Finset.univ.filter (fun p : Fin m × Fin m => p.1 < p.2), signumPartner
    (lmulD (cliffordE p.1 * cliffordE p.2))
    (sCoordDeriv p.1 (sCoordDeriv p.2 S) - sCoordDeriv p.2 (sCoordDeriv p.1 S)) ∈ sDivNormSq
    (-sGamma S) :=
  commutator_identity_printed_false hm

/-- **[Bra25, §9, p. 42]**, as printed: `Σⱼ dⱼ² = Δ − (m − 1)(1/r²)`, which with
`Σⱼ dⱼ² = Z` (`section_9_sum_sq`) says `Z* − Δ* = −(m − 1)`. It fails for `m ≥ 2`:
`Z* − Δ* = 2Γ − (m − 1)` (`section_9_zStarD_sub_lapBeltramiD`), which differs at `∂δ`. -/
theorem section_9_p52_sum_sq_printed {m : ℕ} (hm : 2 ≤ m) : ¬ ∀ T : CliffordDist m, zStarD T -
    lapBeltramiD T = -((m : ℂ) - 1) • T :=
  sum_dCoord_sq_printed_false hm

/-- **[Bra25, §10.3, p. 58]**, as printed: for odd `m`, "`(ix)^λ` is an entire function of
`λ ∈ ℂ` showing no singularities". It fails: the scalar coefficient `½(1 + e^{iπλ})⟨T_λ, φ⟩` of
`(ix)^λ` is not continuous at `λ = −m − 2ℓ` (witness `ℓ = 0` and a bump `φ`, `φ(0) = 1`). -/
theorem section_10_3_p70_entire_printed {m : ℕ} (hm : Odd m) : ¬ ∀ (l : ℕ)
    (φ : 𝓓(euclideanOpens m, ℝ)), ContinuousAt
    (fun s => (1 + Complex.exp (Real.pi * Complex.I * s)) / 2 * radialFamilyT m s φ)
    (-(m : ℂ) - 2 * l) :=
  ixPow_continuousAt_printed hm

/-- **[Bra25, §10.4, p. 62]**, as printed: for even `m`, "`ˢ(ix)^λ` is an entire function of
`λ ∈ ℂ`". It fails: the coefficient `i½(1 − e^{iπλ})⟨T_λ, φ⟩` of `ˢ(ix)^λ` is not continuous at
`λ = −m − 2ℓ` (witness `ℓ = 0` and a bump). -/
theorem section_10_4_p75_entire_printed {m : ℕ} (hm : Even m) (hm0 : 0 < m) : ¬ ∀ (l : ℕ)
    (φ : 𝓓(euclideanOpens m, ℝ)), ContinuousAt
    (fun s => Complex.I * ((1 - Complex.exp (Real.pi * Complex.I * s)) / 2) * radialFamilyT m s φ)
    (-(m : ℂ) - 2 * l) :=
  sIxPow_continuousAt_printed hm hm0

/-- **[Bra25, §11.4, p. 70]**, as printed: the third line `∂E = ½a_mΣⱼpⱼxⱼΔδ` of the
computation of `∂E` for the dipole field `E = −∂φ`. It fails for every `p ≠ 0`: the sign is wrong
(`section_11_4_p84`). -/
theorem section_11_4_p84_printed {m : ℕ} (hm : 0 < m) : ¬ ∀ p : EuclideanPoint m, diracD
    (-diracD (-vecDotD p (distU m (1 - m)))) = ((sphereArea m / 2 : ℝ) : ℂ) • ∑ j, ((p j : ℝ) : ℂ) •
    coordMulD j (lapD (deltaD m)) :=
  diracD_dipoleField_printed hm

/-- **[Bra25, §6 (ii), p. 15]**, as printed, read on the full class `[x⁻¹T] = {S : xS = T}`: for
`T` homogeneous of degree `k ≠ −m + 1`, `x⁻¹T` is uniquely determined among the homogeneous
distributions of degree `k − 1`. It fails for `m ≥ 2`: for `δ`, of degree `k = −m`, both
`(1/m)∂δ` and `(1/m)∂δ + e₁∂₂δ + e₂∂₁δ` solve `xS = δ` and are homogeneous of degree `−m − 1`;
[Bra18, Example 2] `x⁻¹δ = (1/m)∂δ` fails as a uniqueness statement in the same way. -/
theorem section_6_ii_printed {m : ℕ} (hm : 2 ≤ m) : ¬ ∀ k : ℂ, k ≠ -(m : ℂ) + 1 → ∀ T : CliffordDist
    m, IsHomogeneousD k T → {S ∈ divX T | IsHomogeneousD (k - 1) S}.Subsingleton :=
  not_subsingleton_divX_homogeneous hm

/-- **[Bra25, §6 (iii), p. 16]**, as printed, read on the full class `[r⁻²T] = {S : r²S = T}`:
for `T` homogeneous of degree `k ≠ −m + 1, −m + 2`, `r⁻²T` is uniquely determined among the
homogeneous distributions of degree `k − 2`. It fails for `m ≥ 2`: for `δ`, of degree `k = −m`,
both `−(1/2m)∂²δ` and `−(1/2m)∂²δ + ∂₁∂₂δ` solve `r²S = δ` and are homogeneous of degree
`−m − 2`. -/
theorem section_6_iii_printed {m : ℕ} (hm : 2 ≤ m) : ¬ ∀ k : ℂ, k ≠ -(m : ℂ) + 1 → k ≠ -(m : ℂ) + 2
    → ∀ T : CliffordDist m, IsHomogeneousD k T →
    {S ∈ divNormSq T | IsHomogeneousD (k - 2) S}.Subsingleton :=
  not_subsingleton_divNormSq_homogeneous hm

end CliffordAnalysis.Bra25
