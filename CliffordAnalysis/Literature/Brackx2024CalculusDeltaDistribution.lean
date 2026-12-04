/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Distribution.DiracFundamentalPowers
public import CliffordAnalysis.Distribution.DeltaRadialQuotients
public import CliffordAnalysis.Distribution.RadialFamiliesMeromorphic
public import ClassicalAnalysis.DistributionTheory.RealLineDelta
public import ClassicalAnalysis.PotentialTheory.LogFundamentalConvolution
public import CliffordAnalysis.Harmonic.CauchyTransform
public import CliffordAnalysis.Distribution.SphericalCoordinateOperators
public import CliffordAnalysis.Distribution.PointSupportClasses

/-!
# [Bra24c]: Calculus for the delta distribution

F. Brackx, "Calculus for the Delta Distribution," *Contemporary Mathematics* **5**(4) (2024),
5238–5325, doi:10.37256/cm.5420244698 (received 2024-04-05, accepted 2024-06-19); 90 pages, printed
5238–5325 and an Appendix (5326–5327), page numbers as printed, checked against the rendered pages.

The paper's results the library proves, each stated as the paper states it and proved by one
declaration of the library.  The paper's setting is that of [Bra24a]
(`Literature/Brackx2024CliffordDistributionsRevisited.lean`), whose library objects it uses:
distributions with values in `ℂ ⊗ ℝ_{0,m}` are `CliffordDist m` (linear functionals on the real test
functions `𝓓(euclideanOpens m, ℝ)`), `δ = deltaD m`, `∂ᵏδ = diracDeltaPow m k`, `x`, `∂`, `E`, `Γ`,
`Δ`, `r²`, `xⱼ`, `∂ⱼ` are `vecMulD`, `diracD`, `eulerD`, `gammaD`, `lapD`, `normSqMulD`, `coordMulD j`,
`coordDerivD j`; a signumdistribution is `CliffordSignum m`, stored as its pairing
`φ ↦ ⟨ˢU, ωφ⟩`, `ωT = omegaD T = vee T`, `rT = radialMulD T`, the classes `x⁻¹T = divX T`,
`r⁻²T = divNormSq T`, `(ω∂_r)T = radialDiracD T`, `(r⁻¹∂_ω)T = angularDiracD T`,
`∂_r²T = radialSecondD T`, `r⁻¹∂_rT = radialFirstOverRD T`, `∂_rT = radialDerivD T`,
`r⁻¹T = radialDivD T`, and their signum-partners; `T_λ`, `U_λ`, `ˢT_λ`, `ˢU_λ` are `distT m λ`,
`distU m λ`, `signumT m λ`, `signumU m λ`; `a_m = sphereArea m`, `C(m, l) = cmlCoeff m l`.
The objects of this paper are in `Distribution/DeltaMultiplication.lean` (the products by `x`, `xⱼ`
and the quotients by `x`), `Distribution/DeltaRadialCalculus.lean` (the radial operators on `δ`, the
spherical means), `Distribution/DeltaSignumCalculus.lean` (the signumdistributions of §§16–20, the
operator `F`), `Distribution/DeltaRadialQuotients.lean` (the quotients by powers of `r`),
`Distribution/DiracFundamentalPowers.lean` ((38), (39)) and, for §3,
`ClassicalAnalysis/DistributionTheory/RealLineDelta.lean`: `∂_r^{2k}δ = radialSecondPowDelta m k`,
`ω∂_r^{2k+1}δ = omegaRadialOddPowDelta m k`, `∂_r^{2k+1}δ = radialOddPowDelta m k`,
`(ω∂_r)ⁿ∂ˢδ = radialDiracChain m s n`, `(r⁻¹∂_r)ᵏδ = radialFirstPowDelta m k`, `x⁻ᵏT = divXPow k T`,
`r^{−2k}T = divNormSqPow k T`, `r^{−2k−1}T = radialDivOddPowD k T`, `F = fOperatorD`,
`E_{2l+2} = fundEvenD m l`, `E_{2l+1} = fundOddD m l`.  §§23–24 are stated, as in [BDKDE06]
(`Literature/BrackxEtAl2006CalculusScheme.lean`), for tempered functionals on `𝓢(V, ℂ)`, `V` a real
inner product space of dimension `m = finrank ℝ V`: `T*_λ = tStar V λ`, `U*_λ` in the direction `v`
is `uStar V v λ`, the convolution with `f` is `temperedConvolve`.

Where the formal statement departs from the paper:

* an action the paper describes as an equivalence class is a set, the class of all solutions, and
  the paper's `P X = Y` is `Y ∈ P X`, as in [Bra24a]; "uniquely determined" is read on the class as
  the source parametrizes it (`S + δc`, `S + δc + Σⱼ∂ⱼδcⱼ`, and on the line `S + Σ_{i<j}cᵢδ⁽ⁱ⁾`): at
  most one member homogeneous of the degree of the value (and radial, for `∂_r²`, `r⁻¹∂_r`);
  homogeneity is `ET = kT`; §15 (i), (iv), (v) also hold on the full classes of all solutions, for
  their continuous members (`section_15_i_full`, `section_15_iv_full`, `section_15_v_full`);
* the chains `(ω∂_r)ᵏδ`, `∂_r^{2k}δ`, `(r⁻¹∂_r)ᵏδ` are the values the classes take step by step
  (`radialDiracChain_succ_mem`, `radialSecondPowDelta_succ_mem`, `radialFirstPowDelta_succ_mem`),
  `∂_r^{2k} = (−1)ᵏ(ω∂_r)^{2k}` and `ω∂_r^{2k+1} = (−1)ᵏ(ω∂_r)^{2k+1}` (Corollary 3) being taken as
  their definitions; the quotient `x⁻ᵏ` is the class of the solutions of `xᵏS = T`, `r^{−2k}` that of
  `r^{2k}S = T`, `r^{−2k−1} = ω(−1)ᵏx^{−2k−1}` (Definition 22) between distributions and
  signumdistributions;
* the paper's `{xⱼ, ∂ₖ} = −δⱼₖ` of Lemma 3 is the commutator `xⱼ∂ₖ − ∂ₖxⱼ`, as its proof computes;
* in Proposition 3's (3) the products `x_{j₁}⋯x_{j_p}` and `∂_{k₁}⋯∂_{k_q}` are ordered lists, the
  first sum runs over the subsets of `s` of the indices `1, …, q` (the derivatives kept, in their
  order) and the second over the bijections of `1, …, p` onto the other indices, the Kronecker
  symbols being `[jᵢ = k_{πi}]`; it is also stated in the multi-index form
  `x^α∂^βδ = (−1)^{|α|}∏ⱼ βⱼ!/(βⱼ − αⱼ)! ∂^{β−α}δ` (`proposition_3_multiIndex`);
* §3 is stated for linear functionals on `𝓓(ℝ)`; the reflection `δ(−t)` and the dilation `δ(at)` are
  `⟨T(−t), φ⟩ = ⟨T, φ(−t)⟩` and `⟨T(at), φ⟩ = |a|⁻¹⟨T, φ(t/a)⟩`; "of finite order k" is the estimate
  `|⟨δ⁽ᵏ⁾, φ⟩| ≤ sup|φ⁽ᵏ⁾|`, "pointly supported" the vanishing on test functions vanishing near `0`;
  in §4 `δ(Ax) = δ(x)` is stated for every linear automorphism with `det A = 1`;
* where the paper indexes by `ℓ = 1, 2, …` the statement is at `ℓ + 1` or with `ℕ`-subtraction and
  a vanishing coefficient at `ℓ = 0`; Proposition 10 (ii) needs `ℓ < k` (at `k = ℓ` the printed
  `(k − ℓ − 1)!` and `∂^{−1}δ` are undefined);
* §11's displays (7), (9), (11) in the "physics language" `δ(r)/(a_m r^{m−1})` are read through (8),
  (10) and Corollary 3: as identities of pairings with the spherical means `Σ⁰[φ]`, `Σ¹[φ]`, with
  `⟨δ⁽ⁿ⁾(r), g⟩ = (−1)ⁿg⁽ⁿ⁾(0)`; the paper's own warning against multiplying (11) by `ω` is not a
  claim; the bullet computations of §11 through (7) are formal, their results are stated where the
  results first appear (§§5, 7, 9);
* §8's operators act on the smooth functions on `ℝᵐ ∖ {0}` (`puncturedSmooth`, with the partial
  derivatives as commuting derivations), real-valued, a Clifford-valued function acting through its
  real components; `∂_{ωⱼ} = r∂ⱼ − ωⱼE` is the tangential derivative (Remark 4 (i)), `∂_r = r⁻¹E`,
  identified with the derivative along the ray (`section_8_euler`), `L_{jk}` with the derivative
  along the rotation in the `(xⱼ, xₖ)`-plane; a Clifford-valued operator on a vector `∑ₗgₗeₗ` acts
  on its coefficients (`radOp`, `angOp`); the Clifford identities are stated at a point `x ≠ 0`;
  in dimensions 2 and 3 the derivatives `∂_r`, `∂_θ`, `∂_φ` are those of `f` composed with the polar
  and spherical coordinates;
* Tables 1 and 2 list the signum- and cross-pairs; each pair is stated where it is used;
* §14's `Z = ∂_r² + (m − 1)r⁻¹∂_r + r⁻²Z*` is read on the classes: every member of `ZT` lies in
  `A + (m − 1)B + r⁻²Z*T` for all members `A`, `B` of `∂_r²T`, `r⁻¹∂_rT`;
* §20 (i): the printed last line `(m + 2k − 2)(m + 2k − 1)(ω∂_r^{2k−2})δ` (p. 5306) is read
  `(m + 2k − 2)(m + 2k − 1)∂_r^{2k−2}δ`, the left side being a distribution of the first sequence;
* §22: Definition 33's `∂(E₁ ⋆ φ) = φ` is stated for `φ` of class `C¹` with compact support, the
  classical convolution, and Definition 34's `∂^{2ℓ}(E_{2ℓ} ∗ T) = T` for even `n = 2ℓ < m` and every
  tempered `T` for which the convolution is genuine (`F[W] = F[E_{2ℓ}]·F[T]`), on `𝓢′(V, ℂ)`; for
  odd `n = 2ℓ + 1` the convolution with the vector kernel is read in components, as [BDKDE06] reads
  `U*` (`utConv`, `uuConv`), given that `E_{2ℓ+2} ∗ T` is genuine (`E_{2ℓ+1} = ∂E_{2ℓ+2}`); for even
  `m` and `n ≥ m − 1` the kernels are the logarithmic ones of (40)–(41) as tempered distributions
  (`logFundamentalEven`, `logFundamentalOdd`, with `E_{m−1} = ∂E_m` and `E_{m+2k+1} = ∂E_{m+2k+2}` by
  the recurrence of p. 5314), so that Definition 34 and the sequences of p. 5319 are stated for every
  `n` in every dimension; `F[ln r] = −(1/a_m) Fp r^{−m} + ½(ψ(m/2) − γ − 2 ln π)δ`, the symbol behind
  `E_m`, is stated beside them (`definition_34_fourier_log`); `Eₙ ∗ ∂ⁿT = T` is claimed, and stated,
  for `T = δ` only (p. 5319); the remarks that
  Definition 33 "applies to all tempered distributions" and that `E₁ ⋆ φ ∉ 𝒟` "for each test
  function" are refuted (`definition_33_printed`, `definition_33_test_printed`), the latter's true
  content being `definition_33_not_test`;
* §23: (49) and its `𝒫_U^γ` analogue are stated for `Re γ > 0`, where the finite part is the
  integral; the printed `(ω − ξ)` of p. 5321 is read `(x − y)/|x − y|`;
* §24: (50) is `z⁺_μ a_μ T*_{−m−μ} − z⁻_μ b_μ U*_{−m−μ}` (`diracPowScalar`, `diracPowVector`);
  `∂^μ(∂^{−μ}δ) = δ` for `μ ∉ ℤ` is the formal identity of [BDKDE06, §7.3] with the convolutions of
  its Definition 4.3, genuine for `|Re μ| < m`; "well-defined for all `μ`" (i), (ii) is read as the
  coefficients of (50) being, off the poles of their Gamma factors, the values of entire functions
  (odd `m`) and holomorphic off `−m, −m − 1, …` (every `m`).

The section *Errata* states, for the paper's errors that the library refutes, the printed form and
its failure, each proved by one declaration (`decisions.md` D25); the README's errors found in the
sources lists them with the corrected forms.

This file is [Bra24c]'s reference key: `references.md` points here and records how the paper was
read.
-/

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory ClassicalAnalysis Real Module
open scoped Distributions ContDiff SchwartzMap FourierTransform InnerProductSpace LineDeriv Laplacian

namespace CliffordAnalysis.Bra24c

/-! ### §1: introduction -/

/-- **[Bra24c, §1], p. 5239**, `m = 3`: `∂ₖ∂ⱼ(1/r) = 3xₖxⱼ/r⁵` (`j ≠ k`) and
`∂ⱼ²(1/r) = 3xⱼ²/r⁵ − (4/3)πδ − 1/r³`, i.e. `∂ₖ∂ⱼT_{−1} = 3xₖxⱼT_{−5}` and the extra terms. -/
theorem section_1 (j k : Fin 3) : coordDerivD k (coordDerivD j (distT 3 (-1))) = (3 : ℂ) •
    coordMulD k (coordMulD j (distT 3 (-5))) + if j = k then -distT 3 (-3) -
    ((4 * Real.pi / 3 : ℝ) : ℂ) • deltaD 3 else 0 :=
  coordDerivD_coordDerivD_distT_neg_one_three j k

/-- **[Bra24c, §1], p. 5239**, the alternative formulæ of [Franklin]: with a member `S` of
`r⁻²(xⱼxₖδ)`, `∂ₖ∂ⱼ(1/r) = 3xₖxⱼ/r⁵ − 4πS − δⱼₖ/r³`; they coincide with the above. -/
theorem section_1_alternative (j k : Fin 3) : ∃ S ∈ divNormSq (coordMulD k (coordMulD j (deltaD 3))),
    coordDerivD k (coordDerivD j (distT 3 (-1))) = (3 : ℂ) • coordMulD k
    (coordMulD j (distT 3 (-5))) - ((4 * Real.pi : ℝ) : ℂ) • S - if j = k then distT 3 (-3) else
    0 :=
  exists_coordDerivD_coordDerivD_distT_neg_one_three j k

/-- **[Bra24c, §1], p. 5239**: `(xⱼ²/r²)δ = (1/m)δ` and `(xⱼxₖ/r²)δ = 0` for `j ≠ k`, read with the
member `(1/(2m))Δδ` of `r⁻²δ`. -/
theorem section_1_delta {m : ℕ} (hm : 0 < m) (j k : Fin m) : ((1 / (2 * m) : ℂ)) • lapD (deltaD m) ∈
    divNormSq (deltaD m) ∧ coordMulD k (coordMulD j (((1 / (2 * m) : ℂ)) • lapD (deltaD m))) = if j
    = k then ((1 / m : ℂ)) • deltaD m else 0 :=
  smul_lapD_deltaD_mem_divNormSq hm j k

/-- **[Bra24c, (1)]**, `m = 3`: `∂ᵢ(ωⱼ/r²) = δᵢⱼ/r³ − 3ωᵢωⱼ/r³ + (4π/3)δᵢⱼδ`, with
`ωⱼ/r² = xⱼT_{−3}`. -/
theorem equation_1 (i j : Fin 3) : coordDerivD i (coordMulD j (distT 3 (-3))) =
    (if i = j then distT 3 (-3) + ((4 * Real.pi / 3 : ℝ) : ℂ) • deltaD 3 else 0) - (3 : ℂ) •
    coordMulD i (coordMulD j (distT 3 (-5))) :=
  coordDerivD_coordMulD_distT_neg_three_three i j

/-! ### §2: basic notions and notations -/

/-- **[Bra24c, §2], p. 5242**: `⟨δ, φ⟩ = φ(0)`. -/
theorem section_2_delta {m : ℕ} (φ : 𝓓(euclideanOpens m, ℝ)) :
    deltaD m φ = ((φ 0 : ℝ) : ℂ) • (1 : ComplexClifford m) :=
  deltaD_apply φ

/-- **[Bra24c, §2], p. 5242**: `⟨∂ⱼT, φ⟩ = −⟨T, ∂ⱼφ⟩`. -/
theorem section_2_derivative {m : ℕ} (j : Fin m) (T : CliffordDist m) (φ : 𝓓(euclideanOpens m, ℝ)) :
    coordDerivD j T φ = -T (testCoordDeriv m j φ) :=
  coordDerivD_apply j T φ

/-- **[Bra24c, §2], p. 5242**: `⟨xⱼT, φ⟩ = ⟨T, xⱼφ⟩`, the multiplication by an analytic function. -/
theorem section_2_multiplication {m : ℕ} (j : Fin m) (T : CliffordDist m)
    (φ : 𝓓(euclideanOpens m, ℝ)) : coordMulD j T φ = T (testCoordMul m j φ) :=
  coordMulD_apply j T φ

/-- **[Bra24c, §2], p. 5242**: division is not uniquely determined: the class `x⁻¹T` is
`S + {T* : xT* = 0}` for any `S` with `xS = T`. -/
theorem section_2_division {m : ℕ} {S T : CliffordDist m} (h : vecMulD S = T) :
    divX T = (S + ·) '' divX 0 := by
  rw [divX_eq_image_add T S, h, sub_self]

/-- **[Bra24c, Lemma 1], the true half**: with `S`, every `S + δc` solves `xS = T`. -/
theorem lemma_1 {m : ℕ} {S T : CliffordDist m} (h : S ∈ divX T) (c : ComplexClifford m) :
    S + rmulD c (deltaD m) ∈ divX T :=
  add_deltaD_mem_divX h c

/-- **[Bra24c, §2], p. 5243**: `{x, ∂} = x∂ + ∂x = −2E − m`. -/
theorem section_2_anticommutator {m : ℕ} (T : CliffordDist m) :
    vecMulD (diracD T) + diracD (vecMulD T) = -(2 : ℂ) • eulerD T - (m : ℂ) • T :=
  vecMulD_diracD_add T

/-- **[Bra24c, §2], p. 5243**: `[x, ∂] = x∂ − ∂x = m − 2Γ`. -/
theorem section_2_commutator {m : ℕ} (T : CliffordDist m) :
    vecMulD (diracD T) - diracD (vecMulD T) = (m : ℂ) • T - (2 : ℂ) • gammaD T :=
  vecMulD_diracD_sub_diracD_vecMulD T

/-- **[Bra24c, §2], p. 5243**: `x∂ = −E − Γ`. -/
theorem section_2_vecMul_dirac {m : ℕ} (T : CliffordDist m) :
    vecMulD (diracD T) = -eulerD T - gammaD T :=
  vecMulD_diracD T

/-- **[Bra24c, (2)]**: `x·∂ = −E`. -/
theorem equation_2 {m : ℕ} (T : CliffordDist m) : vecDotDiracD T = -eulerD T :=
  vecDotDiracD_eq T

/-- **[Bra24c, (2)]**: `x∧∂ = −Γ`. -/
theorem equation_2_wedge {m : ℕ} (T : CliffordDist m) : vecWedgeDiracD T = -gammaD T :=
  vecWedgeDiracD_eq T

/-- **[Bra24c, (2)]**: `x∂ = x·∂ + x∧∂`. -/
theorem equation_2_split {m : ℕ} (T : CliffordDist m) :
    vecMulD (diracD T) = vecDotDiracD T + vecWedgeDiracD T :=
  vecMulD_diracD_eq_add T

/-- **[Bra24c, §2], p. 5244**: `∂x = −m − E + Γ`. -/
theorem section_2_dirac_vecMul {m : ℕ} (T : CliffordDist m) :
    diracD (vecMulD T) = -eulerD T + gammaD T - (m : ℂ) • T :=
  diracD_vecMulD T

/-- **[Bra24c, §2], p. 5244**: `∂·x = −m − E`. -/
theorem section_2_dirac_dot_vecMul {m : ℕ} (T : CliffordDist m) :
    diracDotVecD T = -(m : ℂ) • T - eulerD T :=
  diracDotVecD_eq T

/-- **[Bra24c, §2], p. 5244**: `∂∧x = Γ`. -/
theorem section_2_dirac_wedge_vecMul {m : ℕ} (T : CliffordDist m) : diracWedgeVecD T = gammaD T :=
  diracWedgeVecD_eq T

/-- **[Bra24c, §2], p. 5244**: `∂x = ∂·x + ∂∧x`. -/
theorem section_2_dirac_vecMul_split {m : ℕ} (T : CliffordDist m) :
    diracD (vecMulD T) = diracDotVecD T + diracWedgeVecD T :=
  diracD_vecMulD_eq_add T

/-- **[Bra24c, §2], p. 5245**: `δ` is tempered. -/
theorem section_2_tempered {m : ℕ} : IsTemperedD (deltaD m) :=
  isTemperedD_deltaD

/-- **[Bra24c, §2], p. 5245**: `F[δ] = 1`. -/
theorem section_2_fourier {m : ℕ} : fourierD (deltaD m) = oneD m :=
  fourierD_deltaD

/-! ### §3: the one-dimensional delta distribution -/

/-- **[Bra24c, §3]**: `⟨δ(t), φ(t)⟩ = φ(0)`. -/
theorem section_3_delta (φ : LineTest) : lineDelta φ = φ 0 :=
  lineDelta_apply φ

/-- **[Bra24c, §3]**: `δ` is pointly supported at the origin. -/
theorem section_3_support {φ : LineTest} (hφ : (φ : ℝ → ℝ) =ᶠ[𝓝 0] 0) : lineDelta φ = 0 :=
  lineDeltaDeriv_eq_zero_of_eventuallyEq_zero 0 hφ

/-- **[Bra24c, §3]**: `δ(−t) = δ(t)`. -/
theorem section_3_even : lineFlipD lineDelta = lineDelta :=
  lineFlipD_lineDelta

/-- **[Bra24c, §3]**: `δ(at) = δ(t)/|a|`. -/
theorem section_3_homogeneous {a : ℝ} (ha : a ≠ 0) : lineDilateD ha lineDelta = |a|⁻¹ • lineDelta :=
  lineDilateD_lineDelta ha

/-- **[Bra24c, §3]**: `δ` is of order zero, and `δ⁽ᵏ⁾` of order `k`: `|⟨δ⁽ᵏ⁾, φ⟩| ≤ sup|φ⁽ᵏ⁾|`. -/
theorem section_3_order (k : ℕ) (φ : LineTest) {M : ℝ} (hM : ∀ t, |iteratedDeriv k φ t| ≤ M) :
    |lineDeltaDeriv k φ| ≤ M :=
  abs_lineDeltaDeriv_apply_le k φ hM

/-- **[Bra24c, §3]**: `⟨δ⁽ᵏ⁾(t), φ(t)⟩ = (−1)ᵏφ⁽ᵏ⁾(0)`. -/
theorem section_3_derivative (k : ℕ) (φ : LineTest) :
    lineDeltaDeriv k φ = (-1) ^ k * iteratedDeriv k φ 0 :=
  lineDeltaDeriv_apply k φ

/-- **[Bra24c, §3]**: `tδ(t) = 0`. -/
theorem section_3_mul : lineMulD lineDelta = 0 :=
  lineMulD_lineDelta

/-- **[Bra24c, §3]**: `tδ⁽ᵏ⁺¹⁾(t) = −(k + 1)δ⁽ᵏ⁾(t)`: `tδ′ = −δ`, `tδ″ = −2δ′`, … -/
theorem section_3_mul_succ (k : ℕ) :
    lineMulD (lineDeltaDeriv (k + 1)) = -((k : ℝ) + 1) • lineDeltaDeriv k :=
  lineMulD_lineDeltaDeriv_succ k

/-- **[Bra24c, §3]**: `tʲδ⁽ᵏ⁾(t) = (−1)ʲk(k − 1)⋯(k − j + 1)δ⁽ᵏ⁻ʲ⁾(t)`, `0` for `j > k`; in
particular `tᵏδ⁽ᵏ⁾ = (−1)ᵏk!δ`, `t²δ′ = 0`, `t²δ″ = 2δ`, `t³δ‴ = 0`. -/
theorem section_3_mul_pow (j k : ℕ) :
    lineMulD^[j] (lineDeltaDeriv k) =
      ((-1) ^ j * (k.descFactorial j : ℝ)) • lineDeltaDeriv (k - j) :=
  lineMulD_iterate_lineDeltaDeriv j k

/-- **[Bra24c, §3]**: `t⁻¹δ = −δ′ + cδ`: every `−δ′ + cδ` solves `tS = δ`, the class as the paper
parametrizes it. -/
theorem section_3_div {j k : ℕ} (hjk : j ≤ k) :
    ((-1) ^ j * ((k - j).factorial / k.factorial : ℝ)) • lineDeltaDeriv k ∈
      lineDivD j (lineDeltaDeriv (k - j)) :=
  mem_lineDivD_lineDeltaDeriv hjk

/-- **[Bra24c, §3]**: `S + ∑_{i<j}cᵢδ⁽ⁱ⁾` solves `tʲS = T` with `S`. -/
theorem section_3_div_class {j : ℕ} {S T : LineDist} (h : S ∈ lineDivD j T) :
    lineDeltaCoset j S ⊆ lineDivD j T :=
  lineDeltaCoset_subset_lineDivD h

/-- **[Bra24c, §3]**: `δ⁽ᵏ⁾` is homogeneous of degree `−k − 1`. -/
theorem section_3_homogeneous_deriv (k : ℕ) :
    IsLineHomogeneous (-(k : ℝ) - 1) (lineDeltaDeriv k) :=
  isLineHomogeneous_lineDeltaDeriv k

/-- **[Bra24c, §3]**: the quotient `t⁻ʲδ⁽ᵏ⁻ʲ⁾` is homogeneous of degree `−k − 1`, which forces the
arbitrary constants to vanish: at most one member of `S + ∑_{i<j}cᵢδ⁽ⁱ⁾` is homogeneous of that
degree. -/
theorem section_3_div_unique {j k : ℕ} (hjk : j ≤ k) (S : LineDist) :
    {R ∈ lineDeltaCoset j S | IsLineHomogeneous (-(k : ℝ) - 1) R}.Subsingleton :=
  subsingleton_lineDeltaCoset_isLineHomogeneous hjk S

/-! ### §4: the higher dimensional delta distribution -/

/-- **[Bra24c, §4]**: `δ` is rotation invariant, `δ(Ax) = δ(x)` for `det A = 1`. -/
theorem section_4_rotation {m : ℕ} {A : EuclideanPoint m ≃L[ℝ] EuclideanPoint m}
    (hA : LinearMap.det (A : EuclideanPoint m →ₗ[ℝ] EuclideanPoint m) = 1) :
    compD A (deltaD m) = deltaD m :=
  compD_deltaD_of_det_eq_one hA

/-- **[Bra24c, §4]**: `δ` is even, `δ(−x) = δ(x)`. -/
theorem section_4_even {m : ℕ} : compD (ContinuousLinearEquiv.neg ℝ) (deltaD m) = deltaD m :=
  compD_neg_deltaD

/-- **[Bra24c, §4]**: `δ` is homogeneous of order `−m`, `δ(ax) = |a|^{−m}δ(x)`. -/
theorem section_4_homogeneous {m : ℕ} {a : ℝ} (ha : a ≠ 0) :
    compD (ContinuousLinearEquiv.smulLeft (Units.mk0 a ha)) (deltaD m) =
      (((|a| ^ m)⁻¹ : ℝ) : ℂ) • deltaD m :=
  compD_smul_deltaD ha

/-- **[Bra24c, §4]**: `δ` is of finite order zero: `⟨δ, φ⟩` depends on `φ(0)` only. -/
theorem section_4_order {m : ℕ} {φ ψ : 𝓓(euclideanOpens m, ℝ)} (h : φ 0 = ψ 0) :
    deltaD m φ = deltaD m ψ :=
  deltaD_apply_eq_of_apply_zero h

/-- **[Bra24c, §4]**: `⟨∂ˢ_{xⱼ}δ, φ⟩ = (−1)ˢ{∂ˢ_{xⱼ}φ}_{x=0}`. -/
theorem section_4_derivative {m : ℕ} (j : Fin m) (s : ℕ) (φ : 𝓓(euclideanOpens m, ℝ)) :
    (coordDerivD j)^[s] (deltaD m) φ =
      ((((-1) ^ s * (coordDeriv j)^[s] ⇑φ 0 : ℝ)) : ℂ) • (1 : ComplexClifford m) :=
  coordDerivD_iterate_deltaD_apply j s φ

/-- **[Bra24c, §4]**: `⟨∂δ, φ⟩ = −{∂φ}_{x=0}`. -/
theorem section_4_dirac {m : ℕ} (φ : 𝓓(euclideanOpens m, ℝ)) :
    diracDeltaPow m (2 * 0 + 1) φ =
      ∑ j, (((-(-1) ^ 0 * coordDeriv j (hessianTrace^[0] ⇑φ) 0 : ℝ)) : ℂ) • cliffordE j :=
  diracDeltaPow_odd_apply 0 φ

/-- **[Bra24c, §4]**: `Eδ = (−m)δ`. -/
theorem section_4_euler {m : ℕ} : eulerD (deltaD m) = -(m : ℂ) • deltaD m :=
  eulerD_deltaD

/-- **[Bra24c, §4]**: `Γδ = 0`. -/
theorem section_4_gamma {m : ℕ} : gammaD (deltaD m) = 0 :=
  gammaD_deltaD

/-! ### §5: multiplication by natural powers of `x` -/

/-- **[Bra24c, §5]**: `xδ = 0`. -/
theorem section_5 {m : ℕ} : vecMulD (deltaD m) = 0 :=
  vecMulD_deltaD

/-- **[Bra24c, §5]**: `x∂δ = mδ`. -/
theorem section_5_one {m : ℕ} : vecMulD (diracDeltaPow m 1) = (m : ℂ) • deltaD m :=
  vecMulD_diracDeltaPow_one

/-- **[Bra24c, §5]**: `xᵏ∂ⁿδ = cₙcₙ₋₁⋯cₙ₋ₖ₊₁ ∂ⁿ⁻ᵏδ`, `c_{2l} = 2l`, `c_{2l+1} = m + 2l`, which
vanishes for `k > n`: `x²δ = 0`, `x³∂²δ = 0`, …, the chains of p. 5248. -/
theorem section_5_pow {m : ℕ} (k n : ℕ) :
    vecMulD^[k] (diracDeltaPow m n) =
      (∏ i ∈ Finset.range k, deltaMulCoeff m (n - i)) • diracDeltaPow m (n - k) :=
  vecMulD_iterate_diracDeltaPow k n

/-- **[Bra24c, §5]**: `x∂^{2ℓ+1}δ = (m + 2ℓ)∂^{2ℓ}δ`: `x∂³δ = (m + 2)∂²δ`, … -/
theorem section_5_odd {m : ℕ} (l : ℕ) :
    vecMulD (diracDeltaPow m (2 * l + 1)) = ((m : ℂ) + 2 * l) • diracDeltaPow m (2 * l) :=
  vecMulD_diracDeltaPow_odd l

/-- **[Bra24c, §5]**: `x∂^{2ℓ}δ = (2ℓ)∂^{2ℓ−1}δ`, at `ℓ + 1`: `x∂²δ = 2∂δ`, … -/
theorem section_5_even {m : ℕ} (l : ℕ) :
    vecMulD (diracDeltaPow m (2 * l + 2)) = (2 * (l : ℂ) + 2) • diracDeltaPow m (2 * l + 1) :=
  vecMulD_diracDeltaPow_even l

/-- **[Bra24c, §5]**: `x^{2ℓ+1}∂^{2ℓ+1}δ = C(m, ℓ)δ`. -/
theorem section_5_odd_self {m : ℕ} (hm : 0 < m) (l : ℕ) :
    vecMulD^[2 * l + 1] (diracDeltaPow m (2 * l + 1)) = ((cmlCoeff m l : ℝ) : ℂ) • deltaD m :=
  vecMulD_iterate_diracDeltaPow_odd_self hm l

/-- **[Bra24c, §5]**: `C(m, ℓ) = (m + 2ℓ)(m + 2ℓ − 2)⋯m (2ℓ)(2ℓ − 2)⋯2`. -/
theorem section_5_C {m : ℕ} (hm : 0 < m) (l : ℕ) :
    cmlCoeff m l = (∏ i ∈ Finset.range (l + 1), ((m : ℝ) + 2 * i)) *
      ∏ i ∈ Finset.range l, (2 * (i : ℝ) + 2) :=
  cmlCoeff_eq_prod_mul_prod hm l

/-- **[Bra24c, §5]**: `C(m, ℓ) = 2^ℓ ℓ! m(m + 2)⋯(m + 2ℓ)`. -/
theorem section_5_C_prod {m : ℕ} (hm : 0 < m) (l : ℕ) :
    cmlCoeff m l = 2 ^ l * l.factorial * ∏ i ∈ Finset.range (l + 1), ((m : ℝ) + 2 * i) :=
  cmlCoeff_eq_prod hm l

/-- **[Bra24c, §5]**: `C(m, ℓ) = 2^{2ℓ+1}ℓ! Γ(m/2 + ℓ + 1)/Γ(m/2)`. -/
theorem section_5_C_gamma {m : ℕ} (l : ℕ) :
    cmlCoeff m l = 2 ^ (2 * l + 1) * l.factorial * Real.Gamma (m / 2 + l + 1) / Real.Gamma (m / 2) :=
  rfl

/-- **[Bra24c, §5]**: `x^{2ℓ}∂^{2ℓ}δ = C(m, ℓ)/(m + 2ℓ) δ`. -/
theorem section_5_even_self {m : ℕ} (hm : 0 < m) (l : ℕ) :
    vecMulD^[2 * l] (diracDeltaPow m (2 * l)) = ((cmlCoeff m l / (m + 2 * l) : ℝ) : ℂ) • deltaD m :=
  vecMulD_iterate_diracDeltaPow_even_self hm l

/-- **[Bra24c, §5]**, `k ≤ ℓ`: `x^{2k}∂^{2ℓ}δ = (2ℓ)(2ℓ − 2)⋯(2ℓ − 2k + 2)(m + 2ℓ − 2)⋯(m + 2ℓ − 2k)
∂^{2ℓ−2k}δ`; at `k = 1`, `x²∂^{2ℓ}δ = (m + 2ℓ − 2)(2ℓ)∂^{2ℓ−2}δ`, at `k = 2` the line `x⁴∂^{2ℓ}δ`. -/
theorem section_5_even_even {m k l : ℕ} (hk : k ≤ l) :
    vecMulD^[2 * k] (diracDeltaPow m (2 * l)) =
      ((∏ i ∈ Finset.range k, (2 * (l : ℂ) - 2 * i)) *
        ∏ i ∈ Finset.range k, ((m : ℂ) + 2 * l - 2 - 2 * i)) •
        diracDeltaPow m (2 * l - 2 * k) :=
  vecMulD_iterate_even_diracDeltaPow_even hk

/-- **[Bra24c, §5]**, `k ≤ ℓ`: `x^{2k+1}∂^{2ℓ}δ = (2ℓ)⋯(2ℓ − 2k)(m + 2ℓ − 2)⋯(m + 2ℓ − 2k)
∂^{2ℓ−2k−1}δ`; at `k = 1`, `x³∂^{2ℓ}δ`. -/
theorem section_5_odd_even {m k l : ℕ} (hk : k ≤ l) :
    vecMulD^[2 * k + 1] (diracDeltaPow m (2 * l)) =
      ((∏ i ∈ Finset.range (k + 1), (2 * (l : ℂ) - 2 * i)) *
        ∏ i ∈ Finset.range k, ((m : ℂ) + 2 * l - 2 - 2 * i)) •
        diracDeltaPow m (2 * l - 2 * k - 1) :=
  vecMulD_iterate_odd_diracDeltaPow_even hk

/-- **[Bra24c, §5]**, `k ≤ ℓ`: `x^{2k}∂^{2ℓ+1}δ = (2ℓ)⋯(2ℓ − 2k + 2)(m + 2ℓ)⋯(m + 2ℓ − 2k + 2)
∂^{2ℓ−2k+1}δ`; at `k = 1`, `x²∂^{2ℓ+1}δ = (m + 2ℓ)(2ℓ)∂^{2ℓ−1}δ`, at `k = 2`, `x⁴∂^{2ℓ+1}δ`. -/
theorem section_5_even_odd {m k l : ℕ} (hk : k ≤ l) :
    vecMulD^[2 * k] (diracDeltaPow m (2 * l + 1)) =
      ((∏ i ∈ Finset.range k, (2 * (l : ℂ) - 2 * i)) *
        ∏ i ∈ Finset.range k, ((m : ℂ) + 2 * l - 2 * i)) •
        diracDeltaPow m (2 * l - 2 * k + 1) :=
  vecMulD_iterate_even_diracDeltaPow_odd hk

/-- **[Bra24c, §5]**, `k ≤ ℓ`: `x^{2k+1}∂^{2ℓ+1}δ = (2ℓ)⋯(2ℓ − 2k + 2)(m + 2ℓ)⋯(m + 2ℓ − 2k)
∂^{2ℓ−2k}δ`; at `k = 1`, `x³∂^{2ℓ+1}δ = (m + 2ℓ)(2ℓ)(m + 2ℓ − 2)∂^{2ℓ−2}δ`. -/
theorem section_5_odd_odd {m k l : ℕ} (hk : k ≤ l) :
    vecMulD^[2 * k + 1] (diracDeltaPow m (2 * l + 1)) =
      ((∏ i ∈ Finset.range k, (2 * (l : ℂ) - 2 * i)) *
        ∏ i ∈ Finset.range (k + 1), ((m : ℂ) + 2 * l - 2 * i)) •
        diracDeltaPow m (2 * l - 2 * k) :=
  vecMulD_iterate_odd_diracDeltaPow_odd hk

/-! ### §6: multiplication by natural powers of the cartesian variables -/

/-- **[Bra24c, Lemma 2]**: `xⱼδ = 0`. -/
theorem lemma_2 {m : ℕ} (j : Fin m) : coordMulD j (deltaD m) = 0 :=
  coordMulD_deltaD j

/-- **[Bra24c, Lemma 3]**: `xⱼ∂ₖ − ∂ₖxⱼ = −δⱼₖ`, the paper's `{xⱼ, ∂ⱼ} = −1`, `{xⱼ, ∂ₖ} = 0`. -/
theorem lemma_3 {m : ℕ} (j k : Fin m) (T : CliffordDist m) :
    coordMulD j (coordDerivD k T) - coordDerivD k (coordMulD j T) = -(if j = k then T else 0) :=
  coordMulD_coordDerivD_sub j k T

/-- **[Bra24c, Corollary 1]** and **[Bra24c, Example 2]**: `xⱼ∂ⱼδ = −δ`, `xⱼ∂ₖδ = 0` for `j ≠ k`. -/
theorem corollary_1 {m : ℕ} (j k : Fin m) :
    coordMulD j (coordDerivD k (deltaD m)) = -(if j = k then deltaD m else 0) :=
  coordMulD_coordDerivD_deltaD j k

/-- **[Bra24c, Lemma 4]**: `xⱼⁿ∂ⱼⁿδ = (−1)ⁿn!δ`. -/
theorem lemma_4 {m : ℕ} (j : Fin m) (n : ℕ) :
    (coordMulD j ^ n) ((coordDerivD j ^ n) (deltaD m)) = ((-1) ^ n * (n.factorial : ℂ)) • deltaD m :=
  coordMulD_pow_coordDerivD_pow_deltaD j n

/-- **[Bra24c, Proposition 1]**: `x^α∂^βδ = 0` whenever some `αⱼ > βⱼ`. -/
theorem proposition_1 {m : ℕ} {α β : Fin m → ℕ} {j : Fin m} (h : β j < α j) :
    coordMulPowD α (coordDerivPowD β (deltaD m)) = 0 :=
  coordMulPowD_coordDerivPowD_deltaD_eq_zero h

/-- **[Bra24c, Proposition 2]**: `x^α∂^αδ = (−1)^{α₁}α₁!⋯(−1)^{α_m}α_m!δ = (−1)^{|α|}α!δ`. -/
theorem proposition_2 {m : ℕ} (α : Fin m → ℕ) :
    coordMulPowD α (coordDerivPowD α (deltaD m)) =
      ((-1) ^ (∑ j, α j) * ∏ j, ((α j).factorial : ℂ)) • deltaD m :=
  coordMulPowD_coordDerivPowD_self_deltaD α

/-- **[Bra24c, Propositions 1–3]**, the multi-index form: `x^α∂^βδ = (−1)^{|α|}∏ⱼ βⱼ(βⱼ − 1)⋯(βⱼ − αⱼ + 1)
∂^{β−α}δ`. -/
theorem proposition_3_multiIndex {m : ℕ} (α β : Fin m → ℕ) :
    coordMulPowD α (coordDerivPowD β (deltaD m)) =
      ((-1) ^ (∑ j, α j) * ∏ j, ((β j).descFactorial (α j) : ℂ)) •
        coordDerivPowD (β - α) (deltaD m) :=
  coordMulPowD_coordDerivPowD_deltaD α β

/-- **[Bra24c, Proposition 3]**, the step of its proof by induction on `p` (p. 5253):
`x_{j₀}∂_{k₁}⋯∂_{k_q}δ = −∑ᵢ δ_{j₀kᵢ} ∂_{k₁}⋯∂̂_{kᵢ}⋯∂_{k_q}δ`. -/
theorem proposition_3_step {m : ℕ} (j : Fin m) (L : List (Fin m)) :
    coordMulD j ((L.map coordDerivD).prod (deltaD m)) =
      -∑ i : Fin L.length, if j = L.get i then ((L.eraseIdx i).map coordDerivD).prod (deltaD m)
        else 0 :=
  coordMulD_list_prod_coordDerivD_deltaD j L

/-- **[Bra24c, Proposition 3, (3)]**: for `p + s = q`, `x_{j₁}⋯x_{j_p}∂_{k₁}⋯∂_{k_q}δ =
(−1)^p ∑_{(k_{p+1}…k_{p+s})} ∑_π δ_{j₁k_{π1}}⋯δ_{j_pk_{πp}} ∂_{k_{p+1}}⋯∂_{k_{p+s}}δ`, the first sum
over the combinations of `s` of the indices `1, …, q` (the derivatives kept, in their order), the
second over the matchings `π` of `j₁, …, j_p` with the remaining `p` indices. -/
theorem proposition_3 {m q p s : ℕ} (h : p + s = q) (j : Fin p → Fin m) (k : Fin q → Fin m) :
    (List.ofFn fun i => coordMulD (j i)).prod
        ((List.ofFn fun l => coordDerivD (k l)).prod (deltaD m)) =
      ((-1 : ℂ) ^ p) • ∑ C ∈ Finset.univ.powersetCard s, ∑ σ : Fin p ≃ ↥(Finset.univ \ C),
        (∏ i, if j i = k (σ i) then (1 : ℂ) else 0) •
          (((List.finRange q).filter (· ∈ C)).map fun l => coordDerivD (k l)).prod (deltaD m) :=
  list_prod_coordMulD_list_prod_coordDerivD_deltaD k h j

/-- **[Bra24c, Proposition 3]**, the index set of (3): summing over the injections
`ι : {1, …, p} → {1, …, q}` is summing over the combinations `C` of `s = q − p` indices and the
bijections of `{1, …, p}` onto the complement of `C`. -/
theorem proposition_3_index_set {M : Type*} [AddCommMonoid M] {p q s : ℕ} (h : p + s = q)
    (F : (Fin p → Fin q) → Finset (Fin q) → M) :
    ∑ ι : Fin p → Fin q,
        (if Function.Injective ι then F ι (Finset.univ \ Finset.univ.image ι) else 0) =
      ∑ C ∈ Finset.univ.powersetCard s, ∑ σ : Fin p ≃ ↥(Finset.univ \ C),
        F (fun i => (σ i : Fin q)) C :=
  ClassicalAnalysis.sum_injective_eq_sum_powersetCard h F

/-- **[Bra24c, Proposition 3]**, the case `p = 2`, `q = 4` computed in its proof (p. 5252):
`xⱼxₖ∂ₐ∂_b∂_c∂_dδ = (δⱼ_cδₖ_d + δⱼ_dδₖ_c)∂ₐ∂_bδ + (δⱼ_bδₖ_d + δⱼ_dδₖ_b)∂ₐ∂_cδ +
(δⱼ_bδₖ_c + δⱼ_cδₖ_b)∂ₐ∂_dδ + (δⱼₐδₖ_d + δⱼ_dδₖₐ)∂_b∂_cδ + (δⱼₐδₖ_c + δⱼ_cδₖₐ)∂_b∂_dδ +
(δⱼₐδₖ_b + δⱼ_bδₖₐ)∂_c∂_dδ`. -/
theorem proposition_3_example {m : ℕ} (j k a b c d : Fin m) :
    coordMulD j (coordMulD k (coordDerivD a (coordDerivD b (coordDerivD c (coordDerivD d
      (deltaD m)))))) =
      ((if j = c then (1 : ℂ) else 0) * (if k = d then 1 else 0) +
          (if j = d then 1 else 0) * (if k = c then 1 else 0)) •
        coordDerivD a (coordDerivD b (deltaD m)) +
      ((if j = b then (1 : ℂ) else 0) * (if k = d then 1 else 0) +
          (if j = d then 1 else 0) * (if k = b then 1 else 0)) •
        coordDerivD a (coordDerivD c (deltaD m)) +
      ((if j = b then (1 : ℂ) else 0) * (if k = c then 1 else 0) +
          (if j = c then 1 else 0) * (if k = b then 1 else 0)) •
        coordDerivD a (coordDerivD d (deltaD m)) +
      ((if j = a then (1 : ℂ) else 0) * (if k = d then 1 else 0) +
          (if j = d then 1 else 0) * (if k = a then 1 else 0)) •
        coordDerivD b (coordDerivD c (deltaD m)) +
      ((if j = a then (1 : ℂ) else 0) * (if k = c then 1 else 0) +
          (if j = c then 1 else 0) * (if k = a then 1 else 0)) •
        coordDerivD b (coordDerivD d (deltaD m)) +
      ((if j = a then (1 : ℂ) else 0) * (if k = b then 1 else 0) +
          (if j = b then 1 else 0) * (if k = a then 1 else 0)) •
        coordDerivD c (coordDerivD d (deltaD m)) :=
  coordMulD_coordMulD_four_coordDerivD_deltaD j k a b c d

/-- **[Bra24c, Example 1]**: `xⱼxₖ∂ₐδ = 0`. -/
theorem example_1 {m : ℕ} (j k a : Fin m) :
    coordMulD j (coordMulD k (coordDerivD a (deltaD m))) = 0 := by
  rw [coordMulD_coordDerivD_deltaD]; split_ifs <;> simp [coordMulD_deltaD]

/-- **[Bra24c, Example 1]**: `x²∂δ = 0`. -/
theorem example_1_vecMul {m : ℕ} : vecMulD (vecMulD (diracDeltaPow m 1)) = 0 := by
  rw [vecMulD_diracDeltaPow_one, map_smul, vecMulD_deltaD, smul_zero]

/-- **[Bra24c, Example 2]**: `x∂δ = Σⱼ Σₖ eⱼeₖxⱼ∂ₖδ = mδ`. -/
theorem example_2 {m : ℕ} : vecMulD (diracDeltaPow m 1) = (m : ℂ) • deltaD m :=
  vecMulD_diracDeltaPow_one

/-- **[Bra24c, Example 2]**: `xⱼ∂δ = −eⱼδ`. -/
theorem example_2_coordMul {m : ℕ} (j : Fin m) :
    coordMulD j (diracDeltaPow m 1) = -lmulD (cliffordE j) (deltaD m) :=
  coordMulD_diracDeltaPow_one j

/-- **[Bra24c, Example 2]**: `x∂ⱼδ = −eⱼδ`. -/
theorem example_2_vecMul {m : ℕ} (j : Fin m) :
    vecMulD (coordDerivD j (deltaD m)) = -lmulD (cliffordE j) (deltaD m) :=
  vecMulD_coordDerivD_deltaD j

/-- **[Bra24c, Example 3]**: `xⱼ∂ₖ²δ = 0` for `j ≠ k` and `xⱼ∂ⱼ²δ = −2∂ⱼδ`. -/
theorem example_3 {m : ℕ} (k a b : Fin m) :
    coordMulD k (coordDerivD a (coordDerivD b (deltaD m))) =
      -(if k = b then coordDerivD a (deltaD m) else 0) -
        if k = a then coordDerivD b (deltaD m) else 0 :=
  coordMulD_coordDerivD_coordDerivD_deltaD k a b

/-- **[Bra24c, Example 3]**: `xⱼ∂²δ = 2∂ⱼδ`. -/
theorem example_3_dirac {m : ℕ} (j : Fin m) :
    coordMulD j (diracDeltaPow m (2 * 0 + 2)) =
      (2 * ((0 : ℕ) : ℂ) + 2) • coordDerivD j (diracDeltaPow m (2 * 0)) :=
  coordMulD_diracDeltaPow_even j 0

/-- **[Bra24c, Example 3]**: `x∂²δ = 2∂δ`. -/
theorem example_3_vecMul {m : ℕ} :
    vecMulD (diracDeltaPow m (2 * 0 + 2)) = (2 * ((0 : ℕ) : ℂ) + 2) • diracDeltaPow m (2 * 0 + 1) :=
  vecMulD_diracDeltaPow_even 0

/-- **[Bra24c, Example 4]**: `xⱼxₖ∂ₐ²δ = (Σ_{π(jk)} δⱼₐδₖₐ)δ = 2δⱼₐδₖₐδ`: `0` for `j ≠ k` or `j ≠ a`,
`xⱼ²∂ⱼ²δ = 2δ`. -/
theorem example_4 {m : ℕ} (j k a : Fin m) :
    coordMulD j (coordMulD k (coordDerivD a (coordDerivD a (deltaD m)))) =
      if j = a ∧ k = a then (2 : ℂ) • deltaD m else 0 :=
  coordMulD_coordMulD_coordDerivD_sq_deltaD j k a

/-- **[Bra24c, Example 4]**: `xⱼxₖ∂²δ = 0` for `j ≠ k`, `xⱼ²∂²δ = −2δ`, through `∂² = −Δ` and
`xⱼxₖΔδ = 2δⱼₖδ`. -/
theorem example_4_dirac {m : ℕ} (j k : Fin m) :
    coordMulD k (coordMulD j (lapD (deltaD m))) = if j = k then (2 : ℂ) • deltaD m else 0 :=
  coordMulD_coordMulD_lapD_deltaD j k

/-- **[Bra24c, Example 4]**: `x²∂²δ = 2mδ`. -/
theorem example_4_vecMul {m : ℕ} :
    vecMulD (vecMulD (diracDeltaPow m 2)) = (2 * (m : ℂ)) • deltaD m :=
  vecMulD_vecMulD_diracDeltaPow_two

/-- **[Bra24c, Example 5]**: `xⱼ∂ₖ∂ₐ²δ = −2δⱼₐ∂ₖ∂ₐδ − δⱼₖ∂ₐ²δ`: for `j ≠ k` it is `−2δⱼₐ∂ₖ∂ₐδ`,
`0` for `j ≠ a`; `xⱼ∂ⱼ∂ₐ²δ = −2δⱼₐ∂ⱼ∂ₐδ − ∂ₐ²δ`; `xⱼ∂ⱼ∂ⱼ²δ = −3∂ⱼ∂ⱼδ`. -/
theorem example_5 {m : ℕ} (j k a : Fin m) :
    coordMulD j (coordDerivD k (coordDerivD a (coordDerivD a (deltaD m)))) =
      -(2 : ℂ) • (if j = a then coordDerivD k (coordDerivD a (deltaD m)) else 0) -
        if j = k then coordDerivD a (coordDerivD a (deltaD m)) else 0 :=
  coordMulD_coordDerivD_coordDerivD_sq_deltaD j k a

/-- **[Bra24c, Example 5]**: `xⱼ∂ₖ∂²δ = 2∂ⱼ∂ₖδ` (`j ≠ k`) and `xⱼ∂ⱼ∂²δ = −∂²δ + 2∂ⱼ²δ`, Proposition 5
at `ℓ = 1`. -/
theorem example_5_dirac {m : ℕ} (j k : Fin m) :
    coordMulD j (coordDerivD k (diracDeltaPow m (2 * 1))) =
      (2 * ((1 : ℕ) : ℂ)) • coordDerivD j (coordDerivD k (diracDeltaPow m (2 * 1 - 2))) -
        if j = k then diracDeltaPow m (2 * 1) else 0 :=
  coordMulD_coordDerivD_diracDeltaPow_two_mul j k 1

/-- **[Bra24c, Example 5]**: `x∂³δ = (m + 2)∂²δ`. -/
theorem example_5_vecMul {m : ℕ} :
    vecMulD (diracDeltaPow m (2 * 1 + 1)) = ((m : ℂ) + 2 * ((1 : ℕ) : ℂ)) • diracDeltaPow m (2 * 1) :=
  vecMulD_diracDeltaPow_odd 1

/-- **[Bra24c, Example 5]**: `E∂²δ = −(m + 2)∂²δ`. -/
theorem example_5_euler {m : ℕ} :
    eulerD (diracDeltaPow m 2) = -((m : ℂ) + ((2 : ℕ) : ℂ)) • diracDeltaPow m 2 :=
  eulerD_diracDeltaPow 2

/-- **[Bra24c, Example 5]**: `Γ∂²δ = 0`. -/
theorem example_5_gamma {m : ℕ} : gammaD (diracDeltaPow m (2 * 1)) = 0 :=
  gammaD_diracDeltaPow_even 1

/-- **[Bra24c, Proposition 4]**: `xⱼ∂^{2ℓ+1}δ = −eⱼ∂^{2ℓ}δ + (2ℓ)∂ⱼ∂^{2ℓ−1}δ`. -/
theorem proposition_4 {m : ℕ} (j : Fin m) (l : ℕ) :
    coordMulD j (diracDeltaPow m (2 * l + 1)) =
      -lmulD (cliffordE j) (diracDeltaPow m (2 * l)) +
        (2 * (l : ℂ)) • coordDerivD j (diracDeltaPow m (2 * l - 1)) :=
  coordMulD_diracDeltaPow_two_mul_add_one j l

/-- **[Bra24c, Proposition 4]**: `xⱼ∂^{2ℓ}δ = (2ℓ)∂ⱼ∂^{2ℓ−2}δ`. -/
theorem proposition_4_even {m : ℕ} (j : Fin m) (l : ℕ) :
    coordMulD j (diracDeltaPow m (2 * l)) =
      (2 * (l : ℂ)) • coordDerivD j (diracDeltaPow m (2 * l - 2)) :=
  coordMulD_diracDeltaPow_two_mul j l

/-- **[Bra24c, Proposition 5]**: `xⱼ∂ₖ∂^{2ℓ}δ = (2ℓ)∂ⱼ∂ₖ∂^{2ℓ−2}δ` for `j ≠ k`, and
`xⱼ∂ⱼ∂^{2ℓ}δ = −∂^{2ℓ}δ + (2ℓ)∂ⱼ²∂^{2ℓ−2}δ`. -/
theorem proposition_5 {m : ℕ} (j k : Fin m) (l : ℕ) :
    coordMulD j (coordDerivD k (diracDeltaPow m (2 * l))) =
      (2 * (l : ℂ)) • coordDerivD j (coordDerivD k (diracDeltaPow m (2 * l - 2))) -
        if j = k then diracDeltaPow m (2 * l) else 0 :=
  coordMulD_coordDerivD_diracDeltaPow_two_mul j k l

/-- **[Bra24c, Proposition 5]**: `xⱼ∂ₖ∂^{2ℓ+1}δ = −eⱼ∂ₖ∂^{2ℓ}δ + (2ℓ)∂ⱼ∂ₖ∂^{2ℓ−1}δ` for `j ≠ k`, and
`xⱼ∂ⱼ∂^{2ℓ+1}δ = −∂^{2ℓ+1}δ − eⱼ∂ⱼ∂^{2ℓ}δ + (2ℓ)∂ⱼ²∂^{2ℓ−1}δ`. -/
theorem proposition_5_odd {m : ℕ} (j k : Fin m) (l : ℕ) :
    coordMulD j (coordDerivD k (diracDeltaPow m (2 * l + 1))) =
      -lmulD (cliffordE j) (coordDerivD k (diracDeltaPow m (2 * l))) +
        (2 * (l : ℂ)) • coordDerivD j (coordDerivD k (diracDeltaPow m (2 * l - 1))) -
          if j = k then diracDeltaPow m (2 * l + 1) else 0 :=
  coordMulD_coordDerivD_diracDeltaPow_two_mul_add_one j k l

/-- **[Bra24c, Corollary 2 (i), (ii)]**: `E∂ⁿδ = −(m + n)∂ⁿδ`. -/
theorem corollary_2 {m : ℕ} (n : ℕ) :
    eulerD (diracDeltaPow m n) = -((m : ℂ) + n) • diracDeltaPow m n :=
  eulerD_diracDeltaPow n

/-- **[Bra24c, Corollary 2 (iii)]**: `Γ∂^{2ℓ}δ = 0`. -/
theorem corollary_2_iii {m : ℕ} (l : ℕ) : gammaD (diracDeltaPow m (2 * l)) = 0 :=
  gammaD_diracDeltaPow_even l

/-- **[Bra24c, Corollary 2 (iv)]**: `Γ∂^{2ℓ+1}δ = (m − 1)∂^{2ℓ+1}δ`. -/
theorem corollary_2_iv {m : ℕ} (l : ℕ) :
    gammaD (diracDeltaPow m (2 * l + 1)) = ((m : ℂ) - 1) • diracDeltaPow m (2 * l + 1) :=
  gammaD_diracDeltaPow_odd l

/-! ### §7: division by natural powers of `x` -/

/-- **[Bra24c, §7]**: `x⁻¹δ = (1/m)∂δ + δc₀` for every `c₀`. -/
theorem section_7 {m : ℕ} (hm : 0 < m) (c : ComplexClifford m) :
    (∏ i ∈ Finset.range 1, deltaMulCoeff m (0 + 1 - i))⁻¹ • diracDeltaPow m (0 + 1) +
      rmulD c (deltaD m) ∈ divX (diracDeltaPow m 0) :=
  add_deltaD_mem_divX (mem_divXPow_diracDeltaPow hm 1 0) c

/-- **[Bra24c, §7]**: the division of `∂ⁿδ` by `x` is uniquely determined: in the class `S + δc`
at most one member is homogeneous of degree `−m − n − 1`, which forces `c₀ = 0`. -/
theorem section_7_unique {m : ℕ} (n : ℕ) (S : CliffordDist m) :
    {R ∈ deltaCoset S | IsHomogeneousD (-(m : ℂ) - n - 1) R}.Subsingleton :=
  subsingleton_deltaCoset_diracDeltaPow n S

/-- **[Bra24c, §7]**: `∂ⁿδ` is homogeneous of degree `−m − n`. -/
theorem section_7_homogeneous {m : ℕ} (n : ℕ) :
    IsHomogeneousD (-(m : ℂ) - n) (diracDeltaPow m n) :=
  isHomogeneousD_diracDeltaPow n

/-- **[Bra24c, §7]**: `x⁻ᵏ∂ⁿδ = ∂ⁿ⁺ᵏδ/(cₙ₊ₖ⋯cₙ₊₁)`. -/
theorem section_7_pow {m : ℕ} (hm : 0 < m) (k n : ℕ) :
    (∏ i ∈ Finset.range k, deltaMulCoeff m (n + k - i))⁻¹ • diracDeltaPow m (n + k) ∈
      divXPow k (diracDeltaPow m n) :=
  mem_divXPow_diracDeltaPow hm k n

/-- **[Bra24c, §7]**: `x^{−2k}∂^{2ℓ}δ = ∂^{2ℓ+2k}δ/(2ᵏ(ℓ + 1)⋯(ℓ + k)(m + 2ℓ)⋯(m + 2ℓ + 2k − 2))`;
`x⁻²δ = ∂²δ/(2m)`, `x⁻²∂²δ = ∂⁴δ/(4(m + 2))`, … -/
theorem section_7_even_even {m : ℕ} (hm : 0 < m) (k l : ℕ) :
    ((2 : ℂ) ^ k * (∏ i ∈ Finset.range k, ((l : ℂ) + 1 + i)) *
        ∏ i ∈ Finset.range k, ((m : ℂ) + 2 * l + 2 * i))⁻¹ • diracDeltaPow m (2 * l + 2 * k) ∈
      divXPow (2 * k) (diracDeltaPow m (2 * l)) :=
  mem_divXPow_even_diracDeltaPow_even hm k l

/-- **[Bra24c, §7]**: `x^{−2k−1}∂^{2ℓ}δ = ∂^{2ℓ+2k+1}δ/(2ᵏ(ℓ + 1)⋯(ℓ + k)(m + 2ℓ)⋯(m + 2ℓ + 2k))`; at
`k = 0`, `x⁻¹∂^{2ℓ}δ = ∂^{2ℓ+1}δ/(m + 2ℓ)`: `x⁻¹δ = ∂δ/m`, `x⁻¹∂²δ = ∂³δ/(m + 2)`, … -/
theorem section_7_odd_even {m : ℕ} (hm : 0 < m) (k l : ℕ) :
    ((2 : ℂ) ^ k * (∏ i ∈ Finset.range k, ((l : ℂ) + 1 + i)) *
        ∏ i ∈ Finset.range (k + 1), ((m : ℂ) + 2 * l + 2 * i))⁻¹ •
        diracDeltaPow m (2 * l + 2 * k + 1) ∈
      divXPow (2 * k + 1) (diracDeltaPow m (2 * l)) :=
  mem_divXPow_odd_diracDeltaPow_even hm k l

/-- **[Bra24c, §7]**: `x^{−2k}∂^{2ℓ+1}δ = ∂^{2ℓ+2k+1}δ/(2ᵏ(ℓ + 1)⋯(ℓ + k)(m + 2ℓ + 2)⋯(m + 2ℓ + 2k))`;
`x⁻²∂δ = ∂³δ/(2(m + 2))`, … -/
theorem section_7_even_odd {m : ℕ} (hm : 0 < m) (k l : ℕ) :
    ((2 : ℂ) ^ k * (∏ i ∈ Finset.range k, ((l : ℂ) + 1 + i)) *
        ∏ i ∈ Finset.range k, ((m : ℂ) + 2 * l + 2 + 2 * i))⁻¹ •
        diracDeltaPow m (2 * l + 2 * k + 1) ∈
      divXPow (2 * k) (diracDeltaPow m (2 * l + 1)) :=
  mem_divXPow_even_diracDeltaPow_odd hm k l

/-- **[Bra24c, §7]**: `x^{−2k−1}∂^{2ℓ+1}δ = ∂^{2ℓ+2k+2}δ/(2^{k+1}(ℓ + 1)⋯(ℓ + k + 1)(m + 2ℓ + 2)⋯
(m + 2ℓ + 2k))`; at `k = 0`, `x⁻¹∂^{2ℓ+1}δ = ∂^{2ℓ+2}δ/(2ℓ + 2)`: `x⁻¹∂δ = ∂²δ/2`, … -/
theorem section_7_odd_odd {m : ℕ} (hm : 0 < m) (k l : ℕ) :
    ((2 : ℂ) ^ (k + 1) * (∏ i ∈ Finset.range (k + 1), ((l : ℂ) + 1 + i)) *
        ∏ i ∈ Finset.range k, ((m : ℂ) + 2 * l + 2 + 2 * i))⁻¹ •
        diracDeltaPow m (2 * l + 2 * k + 2) ∈
      divXPow (2 * k + 1) (diracDeltaPow m (2 * l + 1)) :=
  mem_divXPow_odd_diracDeltaPow_odd hm k l

/-! ### §8: spherical coordinates -/

/-- **[Bra24c, Definition 4, (4)]**: `∂_radT = (ω∂_r)T = [−x⁻¹ET]`. -/
theorem equation_4 {m : ℕ} (T : CliffordDist m) : radialDiracD T = divX (-eulerD T) :=
  rfl

/-- **[Bra24c, Definition 4, (5)]**: `∂_angT = (r⁻¹∂_ω)T = [−x⁻¹ΓT]`. -/
theorem equation_5 {m : ℕ} (T : CliffordDist m) : angularDiracD T = divX (-gammaD T) :=
  rfl

/-- **[Bra24c, (6)], the entanglement condition**: for `S₁ ∈ ∂_radT`, `S₂ ∈ ∂_angT`, `∂T − S₁ − S₂`
is a null-solution of `x`, a combination of the arbitrary constants. -/
theorem equation_6 {m : ℕ} {T S₁ S₂ : CliffordDist m} (h₁ : S₁ ∈ radialDiracD T)
    (h₂ : S₂ ∈ angularDiracD T) : diracD T - S₁ - S₂ ∈ divX 0 :=
  diracD_sub_mem_divX_zero h₁ h₂

/-- **[Bra24c, §8]**: `r²Δ = E(E − 1) + (m − 1)E + Δ*`, the cartesian form of
`Δ = ∂_r² + (m − 1)r⁻¹∂_r + r⁻²Δ*`. -/
theorem section_8_laplace {m : ℕ} (T : CliffordDist m) : normSqMulD (lapD T) = eulerD (eulerD T) -
    eulerD T + ((m : ℂ) - 1) • eulerD T + lapBeltramiD T :=
  normSqMulD_lapD T

/-- **[Bra24c, Proposition 6]**: `∂_ω² = Γ² − (m − 1)Γ`. -/
theorem proposition_6 {m : ℕ} (T : CliffordDist m) :
    angularSqD T = gammaD (gammaD T) - ((m : ℂ) - 1) • gammaD T :=
  angularSqD_eq T

/-- **[Bra24c, Proposition 6]**: `Δ* = ω∂_ω − ∂_ω² = (m − 2)Γ − Γ²`. -/
theorem proposition_6_lapBeltrami {m : ℕ} (T : CliffordDist m) :
    -gammaD T - angularSqD T = lapBeltramiD T :=
  neg_gammaD_sub_angularSqD T

/-- **[Bra24c, Proposition 7]**: `∂_r² = r⁻²E(E − 1)`. -/
theorem proposition_7 {m : ℕ} (T : CliffordDist m) :
    radialSecondD T = divNormSq (eulerD (eulerD T) - eulerD T) :=
  rfl

/-- **[Bra24c, Proposition 7]**: `r⁻¹∂_r = r⁻²E`. -/
theorem proposition_7_first {m : ℕ} (T : CliffordDist m) :
    radialFirstOverRD T = divNormSq (eulerD T) :=
  rfl

/-- **[Bra24c, Proposition 7]**: `r⁻²Δ* = r⁻²((m − 2)Γ − Γ²)`. -/
theorem proposition_7_lapBeltrami {m : ℕ} (T : CliffordDist m) :
    lapBeltramiOverR2D T = divNormSq (lapBeltramiD T) :=
  rfl

/-- **[Bra24c, Proposition 7 (i)]**: for `xS₁ = −ET`, `xS₂ = ES₁` and any constants,
`S₂ + δc₂ − Σⱼ∂ⱼδc₁ⱼ ∈ ∂_r²T`. -/
theorem proposition_7_i {m : ℕ} {T S₁ S₂ : CliffordDist m} (h₁ : vecMulD S₁ = -eulerD T)
    (h₂ : vecMulD S₂ = eulerD S₁) (c₂ : ComplexClifford m) (c₁ : Fin m → ComplexClifford m) :
    S₂ + rmulD c₂ (deltaD m) - ∑ j, rmulD (c₁ j) (coordDerivD j (deltaD m)) ∈ radialSecondD T :=
  mem_radialSecondD h₁ h₂ c₂ c₁

/-- **[Bra24c, Proposition 7 (ii)]**: for `xS₁ = −ET`, `xS₃ = S₁` and any constants,
`S₃ + (1/m)Σⱼ∂ⱼδc₁ⱼ + δc₃ ∈ r⁻¹∂_rT`. -/
theorem proposition_7_ii {m : ℕ} {T S₁ S₃ : CliffordDist m} (h₁ : vecMulD S₁ = -eulerD T)
    (h₃ : vecMulD S₃ = S₁) (c₁ : Fin m → ComplexClifford m) (c₃ : ComplexClifford m) :
    S₃ + (1 / (m : ℂ)) • ∑ j, rmulD (c₁ j) (coordDerivD j (deltaD m)) + rmulD c₃ (deltaD m) ∈
      radialFirstOverRD T :=
  mem_radialFirstOverRD h₁ h₃ c₁ c₃

/-- **[Bra24c, Proposition 7 (iii)]**: for `r²S₄ = Δ*T` and any constants,
`S₄ + δc₄ + Σⱼ∂ⱼδc₅ⱼ ∈ r⁻²Δ*T`. -/
theorem proposition_7_iii {m : ℕ} {T S₄ : CliffordDist m} (h₄ : normSqMulD S₄ = lapBeltramiD T)
    (c₄ : ComplexClifford m) (c₅ : Fin m → ComplexClifford m) :
    S₄ + rmulD c₄ (deltaD m) + ∑ j, rmulD (c₅ j) (coordDerivD j (deltaD m)) ∈
      lapBeltramiOverR2D T :=
  mem_lapBeltramiOverR2D h₄ c₄ c₅

/-- **[Bra24c, Remark 1]**: the representatives of `∂_r²T`, `r⁻¹∂_rT`, `r⁻²Δ*T` add up to `ΔT` up to
the kernel of `r²`, the entanglement condition. -/
theorem remark_1 {m : ℕ} {T A B C : CliffordDist m} (hA : A ∈ radialSecondD T)
    (hB : B ∈ radialFirstOverRD T) (hC : C ∈ lapBeltramiOverR2D T) :
    normSqMulD (A + ((m : ℂ) - 1) • B + C) = normSqMulD (lapD T) :=
  normSqMulD_entanglement hA hB hC

/-- **[Bra24c, §8, p. 5262]**: off the origin, `∂ⱼ = ωⱼ∂_r + r⁻¹∂_{ωⱼ}` for the smooth functions on
`ℝᵐ ∖ {0}`, `∂_r = r⁻¹E`, `∂_{ωⱼ} = r∂ⱼ − ωⱼE`. -/
theorem section_8_partial {m : ℕ} (j : Fin m) (f : ClassicalAnalysis.puncturedSmooth m) :
    (ClassicalAnalysis.puncturedFrame m).d j f = (ClassicalAnalysis.puncturedFrame m).om j *
        (ClassicalAnalysis.puncturedFrame m).radial f +
      (ClassicalAnalysis.puncturedFrame m).rinv * (ClassicalAnalysis.puncturedFrame m).ang j f :=
  (ClassicalAnalysis.puncturedFrame m).d_eq_om_mul_radial_add j f

/-- **[Bra24c, §8, p. 5262]: `∂ = ∂_rad + ∂_ang = ω∂_r + r⁻¹∂_ω`**, at a point `x ≠ 0`. -/
theorem section_8_dirac {m : ℕ} (f : ClassicalAnalysis.puncturedSmooth m)
    (x : ClassicalAnalysis.punctured m) :
    diracVec (ClassicalAnalysis.puncturedFrame m) (ClassicalAnalysis.puncturedEval x) f =
      ((ClassicalAnalysis.puncturedEval x ((ClassicalAnalysis.puncturedFrame m).radial f) : ℝ) :
          ℂ) • omegaVec (ClassicalAnalysis.puncturedFrame m) (ClassicalAnalysis.puncturedEval x) +
        ((ClassicalAnalysis.puncturedEval x (ClassicalAnalysis.puncturedFrame m).rinv : ℝ) : ℂ) •
          sphDiracVec (ClassicalAnalysis.puncturedFrame m) (ClassicalAnalysis.puncturedEval x) f :=
  diracVec_eq _ _ f

/-- **[Bra24c, §8, p. 5263], `m = 2`: `(∂_r, r⁻¹∂_θ) = A₂(∂_{x₁}, ∂_{x₂})`**. -/
theorem section_8_polar {f : (Fin 2 → ℝ) → ℝ} {r θ : ℝ}
    (hf : DifferentiableAt ℝ f (ClassicalAnalysis.polarTwo r θ)) :
    HasDerivAt (fun s => f (ClassicalAnalysis.polarTwo s θ))
        (Real.cos θ * ClassicalAnalysis.pdAt f (ClassicalAnalysis.polarTwo r θ) 0 +
          Real.sin θ * ClassicalAnalysis.pdAt f (ClassicalAnalysis.polarTwo r θ) 1) r ∧
      HasDerivAt (fun t => f (ClassicalAnalysis.polarTwo r t))
        (r * (-Real.sin θ * ClassicalAnalysis.pdAt f (ClassicalAnalysis.polarTwo r θ) 0 +
          Real.cos θ * ClassicalAnalysis.pdAt f (ClassicalAnalysis.polarTwo r θ) 1)) θ :=
  ClassicalAnalysis.hasDerivAt_polarTwo hf

/-- **[Bra24c, §8, p. 5263], `m = 2`**: `∂ = e₁(cos θ ∂_r − r⁻¹sin θ ∂_θ) + e₂(sin θ ∂_r + r⁻¹cos θ ∂_θ)`. -/
theorem section_8_polar_dirac (f : (Fin 2 → ℝ) → ℝ) {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    ∑ j, ((ClassicalAnalysis.pdAt f (ClassicalAnalysis.polarTwo r θ) j : ℝ) : ℂ) •
        cliffordE (m := 2) j =
      ((Real.cos θ * ClassicalAnalysis.radialDerivTwo f r θ -
          Real.sin θ * (r⁻¹ * ClassicalAnalysis.thetaDerivTwo f r θ) : ℝ) : ℂ) • cliffordE 0 +
        ((Real.sin θ * ClassicalAnalysis.radialDerivTwo f r θ +
          Real.cos θ * (r⁻¹ * ClassicalAnalysis.thetaDerivTwo f r θ) : ℝ) : ℂ) • cliffordE 1 :=
  dirac_polarTwo f hr θ

/-- **[Bra24c, §8, p. 5263], `m = 2`: `∂_ω = e_θ∂_θ`**, `e_θ = −e₁sin θ + e₂cos θ`. -/
theorem section_8_polar_sphDirac (f : (Fin 2 → ℝ) → ℝ) {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    ∑ j, ((ClassicalAnalysis.angAt f (ClassicalAnalysis.polarTwo r θ) j : ℝ) : ℂ) •
        cliffordE (m := 2) j =
      ((ClassicalAnalysis.thetaDerivTwo f r θ : ℝ) : ℂ) •
        (((-Real.sin θ : ℝ) : ℂ) • cliffordE 0 + ((Real.cos θ : ℝ) : ℂ) • cliffordE 1) :=
  sphDirac_polarTwo f hr θ

/-- **[Bra24c, §8, p. 5263], `m = 2`: `∂_{ω₁} = −sin θ ∂_θ`, `∂_{ω₂} = cos θ ∂_θ`**. -/
theorem section_8_polar_ang (f : (Fin 2 → ℝ) → ℝ) {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    ClassicalAnalysis.angAt f (ClassicalAnalysis.polarTwo r θ) 0 = -Real.sin θ *
        (r * (-Real.sin θ * ClassicalAnalysis.pdAt f (ClassicalAnalysis.polarTwo r θ) 0 +
          Real.cos θ * ClassicalAnalysis.pdAt f (ClassicalAnalysis.polarTwo r θ) 1)) ∧
      ClassicalAnalysis.angAt f (ClassicalAnalysis.polarTwo r θ) 1 = Real.cos θ *
        (r * (-Real.sin θ * ClassicalAnalysis.pdAt f (ClassicalAnalysis.polarTwo r θ) 0 +
          Real.cos θ * ClassicalAnalysis.pdAt f (ClassicalAnalysis.polarTwo r θ) 1)) :=
  ClassicalAnalysis.angAt_polarTwo f hr θ

/-- **[Bra24c, §8, p. 5263], `m = 3`: `(∂_r, r⁻¹∂_θ, (r sin θ)⁻¹∂_φ) = A₃(∂_{x₁}, ∂_{x₂}, ∂_{x₃})`**. -/
theorem section_8_spherical {f : (Fin 3 → ℝ) → ℝ} {r θ φ : ℝ}
    (hf : DifferentiableAt ℝ f (ClassicalAnalysis.sphThree r θ φ)) :
    HasDerivAt (fun s => f (ClassicalAnalysis.sphThree s θ φ))
        (Real.sin θ * Real.cos φ * ClassicalAnalysis.pdAt f (ClassicalAnalysis.sphThree r θ φ) 0 +
          Real.sin θ * Real.sin φ * ClassicalAnalysis.pdAt f (ClassicalAnalysis.sphThree r θ φ) 1 +
            Real.cos θ * ClassicalAnalysis.pdAt f (ClassicalAnalysis.sphThree r θ φ) 2) r ∧
      HasDerivAt (fun t => f (ClassicalAnalysis.sphThree r t φ))
        (r * (Real.cos θ * Real.cos φ * ClassicalAnalysis.pdAt f (ClassicalAnalysis.sphThree r θ φ) 0 +
          Real.cos θ * Real.sin φ * ClassicalAnalysis.pdAt f (ClassicalAnalysis.sphThree r θ φ) 1 -
            Real.sin θ * ClassicalAnalysis.pdAt f (ClassicalAnalysis.sphThree r θ φ) 2)) θ ∧
      HasDerivAt (fun u => f (ClassicalAnalysis.sphThree r θ u))
        (r * Real.sin θ * (-Real.sin φ * ClassicalAnalysis.pdAt f (ClassicalAnalysis.sphThree r θ φ) 0 +
          Real.cos φ * ClassicalAnalysis.pdAt f (ClassicalAnalysis.sphThree r θ φ) 1)) φ :=
  ClassicalAnalysis.hasDerivAt_sphThree hf

/-- **[Bra24c, §8, p. 5264], `m = 3`: `∂ = [e₁ e₂ e₃]A₃⁻¹[∂_r, r⁻¹∂_θ, (r sin θ)⁻¹∂_φ]ᵀ`**. -/
theorem section_8_spherical_dirac (f : (Fin 3 → ℝ) → ℝ) {r : ℝ} (hr : 0 < r) (θ φ : ℝ)
    (hs : Real.sin θ ≠ 0) :
    ∑ j, ((ClassicalAnalysis.pdAt f (ClassicalAnalysis.sphThree r θ φ) j : ℝ) : ℂ) •
        cliffordE (m := 3) j =
      ((Real.sin θ * Real.cos φ * ClassicalAnalysis.radialDerivThree f r θ φ +
          Real.cos θ * Real.cos φ * (r⁻¹ * ClassicalAnalysis.thetaDerivThree f r θ φ) -
            Real.sin φ * ((r * Real.sin θ)⁻¹ * ClassicalAnalysis.phiDerivThree f r θ φ) : ℝ) :
              ℂ) • cliffordE 0 +
        ((Real.sin θ * Real.sin φ * ClassicalAnalysis.radialDerivThree f r θ φ +
          Real.cos θ * Real.sin φ * (r⁻¹ * ClassicalAnalysis.thetaDerivThree f r θ φ) +
            Real.cos φ * ((r * Real.sin θ)⁻¹ * ClassicalAnalysis.phiDerivThree f r θ φ) : ℝ) :
              ℂ) • cliffordE 1 +
        ((Real.cos θ * ClassicalAnalysis.radialDerivThree f r θ φ -
          Real.sin θ * (r⁻¹ * ClassicalAnalysis.thetaDerivThree f r θ φ) : ℝ) : ℂ) • cliffordE 2 :=
  dirac_sphThree f hr θ φ hs

/-- **[Bra24c, §8, p. 5264], `m = 3`: `∂_ω = e_θ∂_θ + e_φ(1/sin θ)∂_φ`**. -/
theorem section_8_spherical_sphDirac (f : (Fin 3 → ℝ) → ℝ) {r : ℝ} (hr : 0 < r) (θ φ : ℝ)
    (hs : Real.sin θ ≠ 0) :
    ∑ j, ((ClassicalAnalysis.angAt f (ClassicalAnalysis.sphThree r θ φ) j : ℝ) : ℂ) •
        cliffordE (m := 3) j =
      ((ClassicalAnalysis.thetaDerivThree f r θ φ : ℝ) : ℂ) •
          (((Real.cos θ * Real.cos φ : ℝ) : ℂ) • cliffordE 0 +
            ((Real.cos θ * Real.sin φ : ℝ) : ℂ) • cliffordE 1 + ((-Real.sin θ : ℝ) : ℂ) • cliffordE 2) +
        (((Real.sin θ)⁻¹ * ClassicalAnalysis.phiDerivThree f r θ φ : ℝ) : ℂ) •
          (((-Real.sin φ : ℝ) : ℂ) • cliffordE 0 + ((Real.cos φ : ℝ) : ℂ) • cliffordE 1) :=
  sphDirac_sphThree f hr θ φ hs

/-- **[Bra24c, §8, p. 5264], `m = 3`**: `∂_{ω₁} = cos θ cos φ ∂_θ − sin φ (1/sin θ)∂_φ`,
`∂_{ω₂} = cos θ sin φ ∂_θ + cos φ (1/sin θ)∂_φ`, `∂_{ω₃} = −sin θ ∂_θ`. -/
theorem section_8_spherical_ang (f : (Fin 3 → ℝ) → ℝ) {r : ℝ} (hr : 0 < r) (θ φ : ℝ)
    (hs : Real.sin θ ≠ 0) :
    ClassicalAnalysis.angAt f (ClassicalAnalysis.sphThree r θ φ) 0 =
        Real.cos θ * Real.cos φ * ClassicalAnalysis.thetaDerivThree f r θ φ -
          Real.sin φ * ((Real.sin θ)⁻¹ * ClassicalAnalysis.phiDerivThree f r θ φ) ∧
      ClassicalAnalysis.angAt f (ClassicalAnalysis.sphThree r θ φ) 1 =
        Real.cos θ * Real.sin φ * ClassicalAnalysis.thetaDerivThree f r θ φ +
          Real.cos φ * ((Real.sin θ)⁻¹ * ClassicalAnalysis.phiDerivThree f r θ φ) ∧
      ClassicalAnalysis.angAt f (ClassicalAnalysis.sphThree r θ φ) 2 =
        -Real.sin θ * ClassicalAnalysis.thetaDerivThree f r θ φ :=
  ClassicalAnalysis.angAt_sphThree f hr θ φ hs

/-- **[Bra24c, §8, p. 5264]: `∂_{ωᵢ}[ωᵢ] = 1 − ωᵢ²`, `∂_{ωᵢ}[ωⱼ] = −ωᵢωⱼ`** (`i ≠ j`). -/
theorem section_8_ang_om {m : ℕ} (i k : Fin m) :
    (ClassicalAnalysis.puncturedFrame m).ang i ((ClassicalAnalysis.puncturedFrame m).om k) =
      (if i = k then 1 else 0) -
        (ClassicalAnalysis.puncturedFrame m).om i * (ClassicalAnalysis.puncturedFrame m).om k :=
  (ClassicalAnalysis.puncturedFrame m).ang_om i k

/-- **[Bra24c, §8]: `∂_{ωᵢ}r = 0`**. -/
theorem section_8_ang_r {m : ℕ} (i : Fin m) :
    (ClassicalAnalysis.puncturedFrame m).ang i (ClassicalAnalysis.puncturedFrame m).r = 0 :=
  (ClassicalAnalysis.puncturedFrame m).ang_r i

/-- **[Bra24c, §8, p. 5264]: `∂_{ωⱼ}[ω] = eⱼ − ωⱼω`**. -/
theorem section_8_ang_omega {m : ℕ} (x : ClassicalAnalysis.punctured m) (j : Fin m) :
    frameVec (ClassicalAnalysis.puncturedEval x)
        (fun k => (ClassicalAnalysis.puncturedFrame m).ang j
          ((ClassicalAnalysis.puncturedFrame m).om k)) =
      cliffordE j - ((ClassicalAnalysis.puncturedEval x
        ((ClassicalAnalysis.puncturedFrame m).om j) : ℝ) : ℂ) •
          omegaVec (ClassicalAnalysis.puncturedFrame m) (ClassicalAnalysis.puncturedEval x) :=
  frameVec_ang_om _ _ j

/-- **[Bra24c, §8, p. 5264]: `∂_ω[ωⱼ] = eⱼ − ωⱼω`**. -/
theorem section_8_sphDirac_om {m : ℕ} (x : ClassicalAnalysis.punctured m) (j : Fin m) :
    frameVec (ClassicalAnalysis.puncturedEval x)
        (fun i => (ClassicalAnalysis.puncturedFrame m).ang i
          ((ClassicalAnalysis.puncturedFrame m).om j)) =
      cliffordE j - ((ClassicalAnalysis.puncturedEval x
        ((ClassicalAnalysis.puncturedFrame m).om j) : ℝ) : ℂ) •
          omegaVec (ClassicalAnalysis.puncturedFrame m) (ClassicalAnalysis.puncturedEval x) :=
  frameVec_ang_om_right _ _ j

/-- **[Bra24c, §8, p. 5264]: `∂_ω[ω] = 1 − m`**. -/
theorem section_8_sphDirac_omega {m : ℕ} (x : ClassicalAnalysis.punctured m) :
    ∑ j, cliffordE j * frameVec (ClassicalAnalysis.puncturedEval x)
        (fun k => (ClassicalAnalysis.puncturedFrame m).ang j
          ((ClassicalAnalysis.puncturedFrame m).om k)) = (1 - (m : ℂ)) • 1 :=
  sum_cliffordE_mul_frameVec_ang_om _ _

/-- **[Bra24c, §8, p. 5264]: `E = r∂_r`**, `∂_r` the derivative along the ray through `x`. -/
theorem section_8_euler {m : ℕ} (f : ClassicalAnalysis.puncturedSmooth m)
    (x : ClassicalAnalysis.punctured m) :
    HasDerivAt (fun t : ℝ => ClassicalAnalysis.extendPunct (f : ClassicalAnalysis.punctured m → ℝ)
      (t • (ClassicalAnalysis.radiusAt (x : Fin m → ℝ))⁻¹ • (x : Fin m → ℝ)))
      (ClassicalAnalysis.puncturedEval x ((ClassicalAnalysis.puncturedFrame m).radial f))
        (ClassicalAnalysis.radiusAt (x : Fin m → ℝ)) ∧
      (ClassicalAnalysis.puncturedFrame m).euler f =
        (ClassicalAnalysis.puncturedFrame m).r * (ClassicalAnalysis.puncturedFrame m).radial f :=
  ⟨ClassicalAnalysis.hasDerivAt_ray_radial f x,
    (ClassicalAnalysis.puncturedFrame m).euler_eq_r_mul_radial f⟩

/-- **[Bra24c, §8, p. 5264]: `Γ = −ω∂_ω = −∑_{j<k} eⱼeₖ(ωⱼ∂_{ωₖ} − ωₖ∂_{ωⱼ})`**. -/
theorem section_8_gamma {m : ℕ} (f : ClassicalAnalysis.puncturedSmooth m)
    (x : ClassicalAnalysis.punctured m) :
    gammaVec (ClassicalAnalysis.puncturedFrame m) (ClassicalAnalysis.puncturedEval x) f =
      -(omegaVec (ClassicalAnalysis.puncturedFrame m) (ClassicalAnalysis.puncturedEval x) *
        sphDiracVec (ClassicalAnalysis.puncturedFrame m) (ClassicalAnalysis.puncturedEval x) f) ∧
      ∀ j k, (ClassicalAnalysis.puncturedFrame m).om j * (ClassicalAnalysis.puncturedFrame m).ang k f -
        (ClassicalAnalysis.puncturedFrame m).om k * (ClassicalAnalysis.puncturedFrame m).ang j f =
          (ClassicalAnalysis.puncturedFrame m).angMom j k f :=
  ⟨gammaVec_eq _ _ f, fun j k => (ClassicalAnalysis.puncturedFrame m).om_mul_ang_sub j k f⟩

/-- **[Bra24c, §8, p. 5264], `m = 2`: `Γ = −e₁e₂∂_θ`**. -/
theorem section_8_polar_gamma (f : (Fin 2 → ℝ) → ℝ) (r θ : ℝ) :
    -∑ p ∈ Finset.univ.filter (fun p : Fin 2 × Fin 2 => p.1 < p.2),
        ((ClassicalAnalysis.angMomAt f (ClassicalAnalysis.polarTwo r θ) p.1 p.2 : ℝ) : ℂ) •
          (cliffordE p.1 * cliffordE p.2) =
      -(((ClassicalAnalysis.thetaDerivTwo f r θ : ℝ) : ℂ) • (cliffordE (m := 2) 0 * cliffordE 1)) :=
  gamma_polarTwo f r θ

/-- **[Bra24c, §8, p. 5265], `m = 3`**:
`Γ = e₂e₃(sin φ ∂_θ + cot θ cos φ ∂_φ) + e₃e₁(cot θ sin φ ∂_φ − cos φ ∂_θ) + e₁e₂(−∂_φ)`. -/
theorem section_8_spherical_gamma (f : (Fin 3 → ℝ) → ℝ) (r θ φ : ℝ) (hs : Real.sin θ ≠ 0) :
    -∑ p ∈ Finset.univ.filter (fun p : Fin 3 × Fin 3 => p.1 < p.2),
        ((ClassicalAnalysis.angMomAt f (ClassicalAnalysis.sphThree r θ φ) p.1 p.2 : ℝ) : ℂ) •
          (cliffordE p.1 * cliffordE p.2) =
      ((Real.sin φ * ClassicalAnalysis.thetaDerivThree f r θ φ + Real.cos θ / Real.sin θ *
          Real.cos φ * ClassicalAnalysis.phiDerivThree f r θ φ : ℝ) : ℂ) •
          (cliffordE (m := 3) 1 * cliffordE 2) +
        ((Real.cos θ / Real.sin θ * Real.sin φ * ClassicalAnalysis.phiDerivThree f r θ φ -
          Real.cos φ * ClassicalAnalysis.thetaDerivThree f r θ φ : ℝ) : ℂ) •
            (cliffordE 2 * cliffordE 0) +
        ((-ClassicalAnalysis.phiDerivThree f r θ φ : ℝ) : ℂ) • (cliffordE 0 * cliffordE 1) :=
  gamma_sphThree f r θ φ hs

/-- **[Bra24c, §8, p. 5265]: `L_{jk} = ∂_{θ_{jk}}`**: `L_{jk}f` is the derivative of `f` along the
rotation in the `(xⱼ, xₖ)`-plane. -/
theorem section_8_angMom {m : ℕ} (f : ClassicalAnalysis.puncturedSmooth m)
    (x : ClassicalAnalysis.punctured m) (j k : Fin m) :
    HasDerivAt (fun θ => ClassicalAnalysis.extendPunct (f : ClassicalAnalysis.punctured m → ℝ)
      (ClassicalAnalysis.planeRotationCoord j k θ x))
      (ClassicalAnalysis.puncturedEval x ((ClassicalAnalysis.puncturedFrame m).angMom j k f)) 0 :=
  ClassicalAnalysis.hasDerivAt_planeRotationCoord_angMom f x j k

/-- **[Bra24c, §8, p. 5265]: `∂_ω = ω·Γ = ωΓ`** with `Γω = −ωΓ`. -/
theorem section_8_sphDirac_gamma {m : ℕ} (f : ClassicalAnalysis.puncturedSmooth m)
    (x : ClassicalAnalysis.punctured m) :
    sphDiracVec (ClassicalAnalysis.puncturedFrame m) (ClassicalAnalysis.puncturedEval x) f =
        omegaVec (ClassicalAnalysis.puncturedFrame m) (ClassicalAnalysis.puncturedEval x) *
          gammaVec (ClassicalAnalysis.puncturedFrame m) (ClassicalAnalysis.puncturedEval x) f ∧
      gammaVec (ClassicalAnalysis.puncturedFrame m) (ClassicalAnalysis.puncturedEval x) f *
          omegaVec (ClassicalAnalysis.puncturedFrame m) (ClassicalAnalysis.puncturedEval x) =
        -(omegaVec (ClassicalAnalysis.puncturedFrame m) (ClassicalAnalysis.puncturedEval x) *
          gammaVec (ClassicalAnalysis.puncturedFrame m) (ClassicalAnalysis.puncturedEval x) f) :=
  ⟨sphDiracVec_eq_omegaVec_mul_gammaVec _ _ f, gammaVec_mul_omegaVec _ _ f⟩

/-- **[Bra24c, §8, p. 5265]: `∂_ω = ∑ⱼ∑ₖ ωⱼeₖL_{jk}`**. -/
theorem section_8_sphDirac_sum {m : ℕ} (f : ClassicalAnalysis.puncturedSmooth m)
    (x : ClassicalAnalysis.punctured m) :
    sphDiracVec (ClassicalAnalysis.puncturedFrame m) (ClassicalAnalysis.puncturedEval x) f =
      ∑ j, ∑ k, ((ClassicalAnalysis.puncturedEval x ((ClassicalAnalysis.puncturedFrame m).om j *
        (ClassicalAnalysis.puncturedFrame m).angMom j k f) : ℝ) : ℂ) • cliffordE k :=
  sphDiracVec_eq_sum _ _ f

/-- **[Bra24c, §8, p. 5265]: `∂_{ωₖ} = ∑ⱼ ωⱼL_{jk}`**. -/
theorem section_8_ang_sum {m : ℕ} (k : Fin m) (f : ClassicalAnalysis.puncturedSmooth m) :
    (ClassicalAnalysis.puncturedFrame m).ang k f = ∑ j, (ClassicalAnalysis.puncturedFrame m).om j *
      (ClassicalAnalysis.puncturedFrame m).angMom j k f :=
  (ClassicalAnalysis.puncturedFrame m).ang_eq_sum_om_mul_angMom k f

/-- **[Bra24c, §8, p. 5266]: `∂_rad = ω∂_r = −x⁻¹E`**: `x∂_rad = −E`. -/
theorem section_8_rad {m : ℕ} (f : ClassicalAnalysis.puncturedSmooth m)
    (x : ClassicalAnalysis.punctured m) :
    frameVec (ClassicalAnalysis.puncturedEval x) (ClassicalAnalysis.puncturedFrame m).X *
        (((ClassicalAnalysis.puncturedEval x ((ClassicalAnalysis.puncturedFrame m).radial f) : ℝ) :
          ℂ) • omegaVec (ClassicalAnalysis.puncturedFrame m) (ClassicalAnalysis.puncturedEval x)) =
      -(((ClassicalAnalysis.puncturedEval x ((ClassicalAnalysis.puncturedFrame m).euler f) : ℝ) :
        ℂ) • (1 : ComplexClifford m)) :=
  frameVec_X_mul_rad _ _ f

/-- **[Bra24c, §8, p. 5266]: `∂_ang = r⁻¹∂_ω = −x⁻¹Γ`**: `x∂_ang = −Γ`. -/
theorem section_8_ang {m : ℕ} (f : ClassicalAnalysis.puncturedSmooth m)
    (x : ClassicalAnalysis.punctured m) :
    frameVec (ClassicalAnalysis.puncturedEval x) (ClassicalAnalysis.puncturedFrame m).X *
        (((ClassicalAnalysis.puncturedEval x (ClassicalAnalysis.puncturedFrame m).rinv : ℝ) : ℂ) •
          sphDiracVec (ClassicalAnalysis.puncturedFrame m) (ClassicalAnalysis.puncturedEval x) f) =
      -gammaVec (ClassicalAnalysis.puncturedFrame m) (ClassicalAnalysis.puncturedEval x) f :=
  frameVec_X_mul_ang _ _ f

/-- **[Bra24c, §8, p. 5267]: `∂_rad∂_rad = −∂_r²`**. -/
theorem section_8_rad_rad {m : ℕ} (f : ClassicalAnalysis.puncturedSmooth m)
    (x : ClassicalAnalysis.punctured m) :
    radOp (ClassicalAnalysis.puncturedFrame m) (ClassicalAnalysis.puncturedEval x)
        (fun l => (ClassicalAnalysis.puncturedFrame m).om l *
          (ClassicalAnalysis.puncturedFrame m).radial f) =
      -(((ClassicalAnalysis.puncturedEval x ((ClassicalAnalysis.puncturedFrame m).radial
        ((ClassicalAnalysis.puncturedFrame m).radial f)) : ℝ) : ℂ) • (1 : ComplexClifford m)) :=
  radOp_rad _ _ f

/-- **[Bra24c, §8, p. 5267]: `∂_rad∂_ang = −r⁻²ω∂_ω + r⁻¹ω∂_ω∂_r`**. -/
theorem section_8_rad_ang {m : ℕ} (f : ClassicalAnalysis.puncturedSmooth m)
    (x : ClassicalAnalysis.punctured m) :
    radOp (ClassicalAnalysis.puncturedFrame m) (ClassicalAnalysis.puncturedEval x)
        (fun l => (ClassicalAnalysis.puncturedFrame m).rinv *
          (ClassicalAnalysis.puncturedFrame m).ang l f) =
      -(((ClassicalAnalysis.puncturedEval x ((ClassicalAnalysis.puncturedFrame m).rinv *
        (ClassicalAnalysis.puncturedFrame m).rinv) : ℝ) : ℂ) •
          (omegaVec (ClassicalAnalysis.puncturedFrame m) (ClassicalAnalysis.puncturedEval x) *
            sphDiracVec (ClassicalAnalysis.puncturedFrame m) (ClassicalAnalysis.puncturedEval x) f)) +
        ((ClassicalAnalysis.puncturedEval x (ClassicalAnalysis.puncturedFrame m).rinv : ℝ) : ℂ) •
          (omegaVec (ClassicalAnalysis.puncturedFrame m) (ClassicalAnalysis.puncturedEval x) *
            sphDiracVec (ClassicalAnalysis.puncturedFrame m) (ClassicalAnalysis.puncturedEval x)
              ((ClassicalAnalysis.puncturedFrame m).radial f)) :=
  radOp_ang _ _ f

/-- **[Bra24c, §8, p. 5267]: `∂_ang∂_rad = −(m − 1)r⁻¹∂_r − r⁻¹∂_rω∂_ω`**. -/
theorem section_8_ang_rad {m : ℕ} (f : ClassicalAnalysis.puncturedSmooth m)
    (x : ClassicalAnalysis.punctured m) :
    angOp (ClassicalAnalysis.puncturedFrame m) (ClassicalAnalysis.puncturedEval x)
        (fun l => (ClassicalAnalysis.puncturedFrame m).om l *
          (ClassicalAnalysis.puncturedFrame m).radial f) =
      -((((m : ℝ) - 1) * ClassicalAnalysis.puncturedEval x ((ClassicalAnalysis.puncturedFrame m).rinv *
        (ClassicalAnalysis.puncturedFrame m).radial f) : ℝ) : ℂ) • (1 : ComplexClifford m) -
        ((ClassicalAnalysis.puncturedEval x (ClassicalAnalysis.puncturedFrame m).rinv : ℝ) : ℂ) •
          (omegaVec (ClassicalAnalysis.puncturedFrame m) (ClassicalAnalysis.puncturedEval x) *
            sphDiracVec (ClassicalAnalysis.puncturedFrame m) (ClassicalAnalysis.puncturedEval x)
              ((ClassicalAnalysis.puncturedFrame m).radial f)) :=
  angOp_rad _ _ f

/-- **[Bra24c, §8, p. 5267]: `∂_ang∂_ang = r⁻²∂_ω²`**. -/
theorem section_8_ang_ang {m : ℕ} (f : ClassicalAnalysis.puncturedSmooth m)
    (x : ClassicalAnalysis.punctured m) :
    angOp (ClassicalAnalysis.puncturedFrame m) (ClassicalAnalysis.puncturedEval x)
        (fun l => (ClassicalAnalysis.puncturedFrame m).rinv *
          (ClassicalAnalysis.puncturedFrame m).ang l f) =
      ((ClassicalAnalysis.puncturedEval x ((ClassicalAnalysis.puncturedFrame m).rinv *
        (ClassicalAnalysis.puncturedFrame m).rinv) : ℝ) : ℂ) •
          sphDiracSq (ClassicalAnalysis.puncturedFrame m) (ClassicalAnalysis.puncturedEval x) f :=
  angOp_ang _ _ f

/-- **[Bra24c, §8, p. 5267]: `Δ = ∂_r² + (m − 1)r⁻¹∂_r + r⁻²Δ*`**, `Δ* = ∑ⱼ∂_{ωⱼ}² = −∂_ω·∂_ω`. -/
theorem section_8_laplace_spherical {m : ℕ} (f : ClassicalAnalysis.puncturedSmooth m) :
    (ClassicalAnalysis.puncturedFrame m).laplacian f =
      (ClassicalAnalysis.puncturedFrame m).radial ((ClassicalAnalysis.puncturedFrame m).radial f) +
        ((m : ClassicalAnalysis.puncturedSmooth m) - 1) * (ClassicalAnalysis.puncturedFrame m).rinv *
          (ClassicalAnalysis.puncturedFrame m).radial f +
        (ClassicalAnalysis.puncturedFrame m).rinv * (ClassicalAnalysis.puncturedFrame m).rinv *
          (ClassicalAnalysis.puncturedFrame m).lapBeltrami f :=
  (ClassicalAnalysis.puncturedFrame m).laplacian_eq f

/-- **[Bra24c, §8, p. 5266]: `−∂² = Δ`**: the four products sum to `−Δ`. -/
theorem section_8_four_products {m : ℕ} (f : ClassicalAnalysis.puncturedSmooth m)
    (x : ClassicalAnalysis.punctured m) :
    radOp (ClassicalAnalysis.puncturedFrame m) (ClassicalAnalysis.puncturedEval x)
          (fun l => (ClassicalAnalysis.puncturedFrame m).om l *
            (ClassicalAnalysis.puncturedFrame m).radial f) +
        radOp (ClassicalAnalysis.puncturedFrame m) (ClassicalAnalysis.puncturedEval x)
          (fun l => (ClassicalAnalysis.puncturedFrame m).rinv *
            (ClassicalAnalysis.puncturedFrame m).ang l f) +
        angOp (ClassicalAnalysis.puncturedFrame m) (ClassicalAnalysis.puncturedEval x)
          (fun l => (ClassicalAnalysis.puncturedFrame m).om l *
            (ClassicalAnalysis.puncturedFrame m).radial f) +
        angOp (ClassicalAnalysis.puncturedFrame m) (ClassicalAnalysis.puncturedEval x)
          (fun l => (ClassicalAnalysis.puncturedFrame m).rinv *
            (ClassicalAnalysis.puncturedFrame m).ang l f) =
      -(((ClassicalAnalysis.puncturedEval x ((ClassicalAnalysis.puncturedFrame m).laplacian f) : ℝ) :
        ℂ) • (1 : ComplexClifford m)) :=
  four_products_sum _ _ f

/-- **[Bra24c, §8, p. 5267]: `Δ* = ω∂_ω − ∂_ω²`**. -/
theorem section_8_lapBeltrami {m : ℕ} (f : ClassicalAnalysis.puncturedSmooth m)
    (x : ClassicalAnalysis.punctured m) :
    ((ClassicalAnalysis.puncturedEval x ((ClassicalAnalysis.puncturedFrame m).lapBeltrami f) :
        ℝ) : ℂ) • (1 : ComplexClifford m) =
      omegaVec (ClassicalAnalysis.puncturedFrame m) (ClassicalAnalysis.puncturedEval x) *
          sphDiracVec (ClassicalAnalysis.puncturedFrame m) (ClassicalAnalysis.puncturedEval x) f -
        sphDiracSq (ClassicalAnalysis.puncturedFrame m) (ClassicalAnalysis.puncturedEval x) f :=
  lapBeltrami_eq_omega_sub_sq _ _ f

/-- **[Bra24c, §8, p. 5267]: `Δ* = ω∧∂_ω − ∂_ω·∂_ω − ∂_ω∧∂_ω`**, `∂_ω·∂_ω = −Δ*`. -/
theorem section_8_lapBeltrami_wedge {m : ℕ} (f : ClassicalAnalysis.puncturedSmooth m)
    (x : ClassicalAnalysis.punctured m) :
    ((ClassicalAnalysis.puncturedEval x ((ClassicalAnalysis.puncturedFrame m).lapBeltrami f) :
        ℝ) : ℂ) • (1 : ComplexClifford m) =
      frameBivec (ClassicalAnalysis.puncturedEval x) (fun j k =>
          (ClassicalAnalysis.puncturedFrame m).om j * (ClassicalAnalysis.puncturedFrame m).ang k f -
            (ClassicalAnalysis.puncturedFrame m).om k * (ClassicalAnalysis.puncturedFrame m).ang j f) -
        -(((ClassicalAnalysis.puncturedEval x ((ClassicalAnalysis.puncturedFrame m).lapBeltrami f) :
          ℝ) : ℂ) • (1 : ComplexClifford m)) -
        frameBivec (ClassicalAnalysis.puncturedEval x) (fun j k =>
          (ClassicalAnalysis.puncturedFrame m).ang j ((ClassicalAnalysis.puncturedFrame m).ang k f) -
            (ClassicalAnalysis.puncturedFrame m).ang k ((ClassicalAnalysis.puncturedFrame m).ang j f)) :=
  lapBeltrami_eq_wedge_sub_dot_sub_wedge _ _ f

/-- **[Bra24c, §8, p. 5267]: `ω∧∂_ω = ∂_ω∧∂_ω = −Γ`**. -/
theorem section_8_wedge {m : ℕ} (f : ClassicalAnalysis.puncturedSmooth m)
    (x : ClassicalAnalysis.punctured m) :
    frameBivec (ClassicalAnalysis.puncturedEval x) (fun j k =>
        (ClassicalAnalysis.puncturedFrame m).om j * (ClassicalAnalysis.puncturedFrame m).ang k f -
          (ClassicalAnalysis.puncturedFrame m).om k * (ClassicalAnalysis.puncturedFrame m).ang j f) =
        -gammaVec (ClassicalAnalysis.puncturedFrame m) (ClassicalAnalysis.puncturedEval x) f ∧
      frameBivec (ClassicalAnalysis.puncturedEval x) (fun j k =>
        (ClassicalAnalysis.puncturedFrame m).ang j ((ClassicalAnalysis.puncturedFrame m).ang k f) -
          (ClassicalAnalysis.puncturedFrame m).ang k ((ClassicalAnalysis.puncturedFrame m).ang j f)) =
        -gammaVec (ClassicalAnalysis.puncturedFrame m) (ClassicalAnalysis.puncturedEval x) f :=
  ⟨frameBivec_om_ang_sub _ _ f, frameBivec_ang_ang_sub _ _ f⟩

/-- **[Bra24c, §8, p. 5267]: `∂_ω² = ∂_ω·∂_ω + ∂_ω∧∂_ω`**, `∂_ω·∂_ω = −Δ*`. -/
theorem section_8_sphDirac_sq {m : ℕ} (f : ClassicalAnalysis.puncturedSmooth m)
    (x : ClassicalAnalysis.punctured m) :
    sphDiracSq (ClassicalAnalysis.puncturedFrame m) (ClassicalAnalysis.puncturedEval x) f =
      -(((ClassicalAnalysis.puncturedEval x ((ClassicalAnalysis.puncturedFrame m).lapBeltrami f) :
        ℝ) : ℂ) • (1 : ComplexClifford m)) +
        frameBivec (ClassicalAnalysis.puncturedEval x) (fun j k =>
          (ClassicalAnalysis.puncturedFrame m).ang j ((ClassicalAnalysis.puncturedFrame m).ang k f) -
            (ClassicalAnalysis.puncturedFrame m).ang k ((ClassicalAnalysis.puncturedFrame m).ang j f)) :=
  sphDiracSq_eq _ _ f

/-! ### §9: `ω∂_r`, `∂_r²` and `r⁻¹∂_r` on `δ` -/

/-- **[Bra24c, Proposition 8]**: `∂_radδ = (ω∂_r)δ = ∂δ`. -/
theorem proposition_8 {m : ℕ} : diracDeltaPow m 1 ∈ radialDiracD (deltaD m) :=
  diracDeltaPow_one_mem_radialDiracD

/-- **[Bra24c, Proposition 8]**: `∂_angδ = (r⁻¹∂_ω)δ = 0`. -/
theorem proposition_8_angular {m : ℕ} : (0 : CliffordDist m) ∈ angularDiracD (deltaD m) :=
  zero_mem_angularDiracD_deltaD

/-- **[Bra24c, Proposition 8]**: both actions are uniquely determined, by homogeneity. -/
theorem proposition_8_unique {m : ℕ} (S : CliffordDist m) :
    {R ∈ deltaCoset S | IsHomogeneousD (-(m : ℂ) - (0 : ℕ) - 1) R}.Subsingleton :=
  subsingleton_deltaCoset_diracDeltaPow 0 S

/-- **[Bra24c, §9]**: `Δ*δ = 0`, so that `Δδ = ∂_r²δ + (m − 1)r⁻¹∂_rδ`. -/
theorem section_9_lapBeltrami {m : ℕ} : lapBeltramiD (deltaD m) = 0 :=
  lapBeltramiD_deltaD

/-- **[Bra24c, Proposition 9]**: `(∂_r²)δ = ½(m + 1)Δδ`. -/
theorem proposition_9 {m : ℕ} :
    (((m : ℂ) + 1) / 2) • lapD (deltaD m) ∈ radialSecondD (deltaD m) :=
  half_lapD_deltaD_mem_radialSecondD

/-- **[Bra24c, Proposition 9]**: `(r⁻¹∂_r)δ = −½Δδ`. -/
theorem proposition_9_first {m : ℕ} :
    (-(1 / 2 : ℂ)) • lapD (deltaD m) ∈ radialFirstOverRD (deltaD m) :=
  neg_half_lapD_deltaD_mem_radialFirstOverRD

/-- **[Bra24c, Proposition 9]**: both actions are uniquely determined: at most one radial member of
`S + δc + Σⱼ∂ⱼδcⱼ` is homogeneous of degree `−m − 2` (`m ≥ 2`). -/
theorem proposition_9_unique {m : ℕ} (hm : 2 ≤ m) (S : CliffordDist m) :
    {R ∈ deltaCoset2 S | IsRadialD R ∧ IsHomogeneousD (-(m : ℂ) - (0 : ℕ) - 2) R}.Subsingleton :=
  subsingleton_deltaCoset2_diracDeltaPow hm 0 S

/-- **[Bra24c, Proposition 9]**: `Δδ` is radial and homogeneous of degree `−m − 2`. -/
theorem proposition_9_radial {m : ℕ} :
    IsRadialD (lapD (deltaD m)) ∧ IsHomogeneousD (-(m : ℂ) - 2) (lapD (deltaD m)) :=
  ⟨isRadialD_lapD_deltaD, isHomogeneousD_lapD_deltaD⟩

/-- **[Bra24c, Remark 2]**: `(∂_r²)δ + (m − 1)(r⁻¹∂_r)δ = ½(m + 1)Δδ − ½(m − 1)Δδ = Δδ`. -/
theorem remark_2 {m : ℕ} : (((m : ℂ) + 1) / 2) • lapD (deltaD m) + ((m : ℂ) - 1) •
    ((-(1 / 2 : ℂ)) • lapD (deltaD m)) = lapD (deltaD m) := by
  module

/-- **[Bra24c, Corollary 3]**: `(ω∂_r)ⁿ⁺¹δ ∈ (ω∂_r)((ω∂_r)ⁿδ)`, the chain of the actions of `ω∂_r`. -/
theorem corollary_3_chain {m : ℕ} (s n : ℕ) :
    radialDiracChain m s (n + 1) ∈ radialDiracD (radialDiracChain m s n) :=
  radialDiracChain_succ_mem s n

/-- **[Bra24c, Corollary 3]**: `(ω∂_r)^{2k}δ = (−1)ᵏ∂_r^{2k}δ = (m + 1)(m + 3)⋯(m + 2k − 1)/(2ᵏk!)
∂^{2k}δ`. -/
theorem corollary_3 {m : ℕ} (k : ℕ) :
    radialDiracChain m 0 (2 * k) = radialCoeff m k • diracDeltaPow m (2 * k) :=
  radialDiracChain_zero_two_mul k

/-- **[Bra24c, Corollary 3]**: `(ω∂_r)^{2k+1}δ = (−1)ᵏω∂_r^{2k+1}δ = (m + 1)⋯(m + 2k − 1)/(2ᵏk!)
∂^{2k+1}δ`. -/
theorem corollary_3_odd {m : ℕ} (k : ℕ) :
    radialDiracChain m 0 (2 * k + 1) = radialCoeff m k • diracDeltaPow m (2 * k + 1) :=
  radialDiracChain_zero_two_mul_add_one k

/-- **[Bra24c, Corollary 3]**: `∂_r^{2k}δ = (−1)ᵏ(m + 1)⋯(m + 2k − 1)/(2ᵏk!) ∂^{2k}δ`. -/
theorem corollary_3_radial {m : ℕ} (k : ℕ) :
    radialSecondPowDelta m k = ((-1) ^ k * radialCoeff m k) • diracDeltaPow m (2 * k) :=
  radialSecondPowDelta_eq k

/-- **[Bra24c, Corollary 3]**: `ω∂_r^{2k+1}δ = (−1)ᵏ(m + 1)⋯(m + 2k − 1)/(2ᵏk!) ∂^{2k+1}δ`. -/
theorem corollary_3_radial_odd {m : ℕ} (k : ℕ) :
    omegaRadialOddPowDelta m k = ((-1) ^ k * radialCoeff m k) • diracDeltaPow m (2 * k + 1) :=
  omegaRadialOddPowDelta_eq k

/-- **[Bra24c, Corollary 3]**: `∂_r^{2k+2}δ ∈ ∂_r²(∂_r^{2k}δ)`. -/
theorem corollary_3_radialSecond {m : ℕ} (k : ℕ) :
    radialSecondPowDelta m (k + 1) ∈ radialSecondD (radialSecondPowDelta m k) :=
  radialSecondPowDelta_succ_mem k

/-- **[Bra24c, Corollary 3]**: `(ω∂_r)∂^{2ℓ}δ = ∂^{2ℓ+1}δ = ∂^{2ℓ}(ω∂_r)δ`. -/
theorem corollary_3_even {m : ℕ} (l : ℕ) :
    diracDeltaPow m (2 * l + 1) ∈ radialDiracD (diracDeltaPow m (2 * l)) :=
  diracDeltaPow_succ_mem_radialDiracD_even l

/-- **[Bra24c, Corollary 3]**: `(ω∂_r)∂^{2ℓ+1}δ = (m + 2ℓ + 1)/(2(ℓ + 1)) ∂^{2ℓ+2}δ`. -/
theorem corollary_3_odd_step {m : ℕ} (l : ℕ) :
    (((m : ℂ) + 2 * l + 1) / (2 * (l + 1))) • diracDeltaPow m (2 * l + 2) ∈
      radialDiracD (diracDeltaPow m (2 * l + 1)) :=
  smul_diracDeltaPow_mem_radialDiracD_odd l

/-- **[Bra24c, Corollary 4]**: `(r⁻¹∂_r)ᵏ⁺¹δ ∈ r⁻¹∂_r((r⁻¹∂_r)ᵏδ)` with
`(r⁻¹∂_r)ᵏδ = ∂^{2k}δ/(2ᵏk!)`. -/
theorem corollary_4 {m : ℕ} (k : ℕ) :
    radialFirstPowDelta m (k + 1) ∈ radialFirstOverRD (radialFirstPowDelta m k) :=
  radialFirstPowDelta_succ_mem k

/-- **[Bra24c, Corollary 4]**: `(r⁻¹∂_r)ᵏδ = (−1)ᵏΔᵏδ/(2ᵏk!)`. -/
theorem corollary_4_lap {m : ℕ} (k : ℕ) :
    radialFirstPowDelta m k = ((-1) ^ k / (2 ^ k * k.factorial : ℂ)) • lapD^[k] (deltaD m) :=
  radialFirstPowDelta_eq_lapD k

/-- **[Bra24c, Proposition 10 (i)]**: `r^{2ℓ}∂_r^{2k}δ`, `k ≥ ℓ`. -/
theorem proposition_10_i {m k l : ℕ} (h : l ≤ k) :
    normSqMulD^[l] (radialSecondPowDelta m k) =
      ((-1) ^ (k + l) * (∏ i ∈ Finset.range k, ((m : ℂ) + 2 * i + 1)) /
          (2 ^ (k - l) * ((k - l).factorial : ℂ)) *
        ∏ i ∈ Finset.range l, ((m : ℂ) + 2 * k - 2 - 2 * i)) •
        diracDeltaPow m (2 * k - 2 * l) :=
  normSqMulD_iterate_radialSecondPowDelta h

/-- **[Bra24c, Proposition 10 (ii)]**: `ωr^{2ℓ+1}∂_r^{2k}δ`, `k > ℓ`. -/
theorem proposition_10_ii {m k l : ℕ} (h : l < k) :
    sOmega (radialMulD (normSqMulD^[l] (radialSecondPowDelta m k))) =
      ((-1) ^ (k + l) * (∏ i ∈ Finset.range k, ((m : ℂ) + 2 * i + 1)) /
          (2 ^ (k - l - 1) * ((k - l - 1).factorial : ℂ)) *
        ∏ i ∈ Finset.range l, ((m : ℂ) + 2 * k - 2 - 2 * i)) •
        diracDeltaPow m (2 * k - 2 * l - 1) :=
  sOmega_radialMulD_normSqMulD_iterate_radialSecondPowDelta h

/-- **[Bra24c, Proposition 10 (iii)]**: `ωr^{2ℓ}∂_r^{2k+1}δ`, `k ≥ ℓ`. -/
theorem proposition_10_iii {m k l : ℕ} (h : l ≤ k) :
    sOmega (sNormSqMul^[l] (radialOddPowDelta m k)) =
      ((-1) ^ (k + l) * (∏ i ∈ Finset.range k, ((m : ℂ) + 2 * i + 1)) /
          (2 ^ (k - l) * ((k - l).factorial : ℂ)) *
        ∏ i ∈ Finset.range l, ((m : ℂ) + 2 * k - 2 * i)) •
        diracDeltaPow m (2 * k - 2 * l + 1) :=
  sOmega_sNormSqMul_iterate_radialOddPowDelta h

/-- **[Bra24c, Proposition 10 (iv)]**: `r^{2ℓ+1}∂_r^{2k+1}δ`, `k ≥ ℓ`. -/
theorem proposition_10_iv {m k l : ℕ} (h : l ≤ k) :
    normSqMulD^[l] (sRadialMul (radialOddPowDelta m k)) =
      ((-1) ^ (k + l + 1) * (∏ i ∈ Finset.range k, ((m : ℂ) + 2 * i + 1)) /
          (2 ^ (k - l) * ((k - l).factorial : ℂ)) *
        ∏ i ∈ Finset.range (l + 1), ((m : ℂ) + 2 * k - 2 * i)) •
        diracDeltaPow m (2 * k - 2 * l) :=
  normSqMulD_iterate_sRadialMul_radialOddPowDelta h

/-- **[Bra24c, Proposition 11 (i)]**: `(ω∂_r)^{2k}∂^{2ℓ}δ = (1/2ᵏ)(m + 2ℓ + 1)⋯(m + 2ℓ + 2k − 1)/
((ℓ + 1)⋯(ℓ + k)) ∂^{2ℓ+2k}δ`. -/
theorem proposition_11_i {m : ℕ} (l k : ℕ) :
    radialDiracChain m (2 * l) (2 * k) = radialChainCoeff m l k • diracDeltaPow m (2 * l + 2 * k) :=
  radialDiracChain_even_even l k

/-- **[Bra24c, Proposition 11 (ii)]**: `(ω∂_r)^{2k}∂^{2ℓ+1}δ`. -/
theorem proposition_11_ii {m : ℕ} (l k : ℕ) :
    radialDiracChain m (2 * l + 1) (2 * k) =
      radialChainCoeff m l k • diracDeltaPow m (2 * l + 2 * k + 1) :=
  radialDiracChain_odd_even l k

/-- **[Bra24c, Proposition 11 (iii)]**: `(ω∂_r)^{2k+1}∂^{2ℓ}δ`. -/
theorem proposition_11_iii {m : ℕ} (l k : ℕ) :
    radialDiracChain m (2 * l) (2 * k + 1) =
      radialChainCoeff m l k • diracDeltaPow m (2 * l + 2 * k + 1) :=
  radialDiracChain_even_odd l k

/-- **[Bra24c, Proposition 11 (iv)]**: `(ω∂_r)^{2k+1}∂^{2ℓ+1}δ = (1/2^{k+1})(m + 2ℓ + 1)⋯
(m + 2ℓ + 2k + 1)/((ℓ + 1)⋯(ℓ + k + 1)) ∂^{2ℓ+2k+2}δ`. -/
theorem proposition_11_iv {m : ℕ} (l k : ℕ) :
    radialDiracChain m (2 * l + 1) (2 * k + 1) =
      radialChainCoeff m l (k + 1) • diracDeltaPow m (2 * l + 2 * k + 2) :=
  radialDiracChain_odd_odd l k

/-! ### §10: `r⁻¹∂_ω` on `δ` -/

/-- **[Bra24c, §10]**: `(r⁻¹∂_ω)∂^{2ℓ}δ = 0`. -/
theorem section_10 {m : ℕ} (l : ℕ) :
    (0 : CliffordDist m) ∈ angularDiracD (diracDeltaPow m (2 * l)) :=
  zero_mem_angularDiracD_diracDeltaPow_two_mul l

/-- **[Bra24c, §10]**: `(r⁻¹∂_ω)∂^{2ℓ+1}δ = −(m − 1)/(2ℓ + 2) ∂^{2ℓ+2}δ`; `(r⁻¹∂_ω)∂δ =
−½(m − 1)∂²δ`, `(r⁻¹∂_ω)∂³δ = −¼(m − 1)∂⁴δ`. -/
theorem section_10_odd {m : ℕ} (l : ℕ) :
    (-((m : ℂ) - 1) / (2 * l + 2)) • diracDeltaPow m (2 * l + 2) ∈
      angularDiracD (diracDeltaPow m (2 * l + 1)) :=
  mem_angularDiracD_diracDeltaPow_two_mul_add_one l

/-- **[Bra24c, §10]**: `(r⁻¹∂_r)∂^{2ℓ}δ = ∂^{2ℓ+2}δ/(2ℓ + 2) = 2ˡℓ!(r⁻¹∂_r)^{ℓ+1}δ`, the step
`(1 − m)(r⁻¹∂_r)∂^{2ℓ}δ = −2ˡℓ!(m − 1)(r⁻¹∂_r)^{ℓ+1}δ`. -/
theorem section_10_first {m : ℕ} (l : ℕ) :
    ((1 : ℂ) / (2 * l + 2)) • diracDeltaPow m (2 * l + 2) ∈
      radialFirstOverRD (diracDeltaPow m (2 * l)) :=
  mem_radialFirstOverRD_diracDeltaPow_two_mul l

/-! ### §11: the delta distribution in spherical coordinates -/

/-- **[Bra24c, (8)]**: `φ(0) = ⟨δ, φ⟩ = ⟨δ(r), Σ⁰[φ](r)⟩ = Σ⁰[φ](0)`, the reading of (7). -/
theorem equation_8 {m : ℕ} (hm : 0 < m) (φ : 𝓓(euclideanOpens m, ℝ)) :
    deltaD m φ = ((sphericalMean m φ 0 : ℝ) : ℂ) • (1 : ComplexClifford m) :=
  deltaD_apply_eq_sphericalMean hm φ

/-- **[Bra24c, §11], (9)**: `{∂^{2ℓ}φ}_{x=0} = ⟨∂^{2ℓ}δ, φ⟩ = (−1)ˡ C(m, ℓ)/((2ℓ)!(m + 2ℓ))
{∂_r^{2ℓ}Σ⁰[φ]}_{r=0}`. -/
theorem equation_9 {m : ℕ} (hm : 0 < m) (l : ℕ) (φ : 𝓓(euclideanOpens m, ℝ)) :
    diracDeltaPow m (2 * l) φ =
      ((((-1) ^ l * (cmlCoeff m l / ((2 * l).factorial * (m + 2 * l))) *
        iteratedDeriv (2 * l) (sphericalMean m φ) 0 : ℝ)) : ℂ) • (1 : ComplexClifford m) :=
  diracDeltaPow_two_mul_apply_sphericalMean hm l φ

/-- **[Bra24c, §11]**, (9) with Corollary 3: `⟨∂_r^{2ℓ}δ, φ⟩ = m(m + 1)⋯(m + 2ℓ − 1)/(2ℓ)!
{∂_r^{2ℓ}Σ⁰[φ]}_{r=0}`. -/
theorem equation_9_radial {m : ℕ} (hm : 0 < m) (l : ℕ) (φ : 𝓓(euclideanOpens m, ℝ)) :
    radialSecondPowDelta m l φ =
      (((∏ i ∈ Finset.range (2 * l), ((m : ℝ) + i)) / (2 * l).factorial *
        iteratedDeriv (2 * l) (sphericalMean m φ) 0 : ℝ) : ℂ) • (1 : ComplexClifford m) :=
  radialSecondPowDelta_apply_sphericalMean hm l φ

/-- **[Bra24c, (10)]**: `⟨∂^{2ℓ+1}δ, φ⟩ = (−1)ˡ C(m, ℓ)/(2ℓ + 1)! ⟨∂_r^{2ℓ+1}δ(r), Σ¹[φ](r)⟩`, in
coordinates. -/
theorem equation_10 {m : ℕ} (hm : 0 < m) (l : ℕ) (φ : 𝓓(euclideanOpens m, ℝ)) :
    diracDeltaPow m (2 * l + 1) φ =
      ∑ j, ((((-1) ^ l * (cmlCoeff m l / (2 * l + 1).factorial) *
        (-iteratedDeriv (2 * l + 1) (sphericalMeanCoord m j φ) 0) : ℝ)) : ℂ) • cliffordE j :=
  diracDeltaPow_two_mul_add_one_apply_sphericalMeanCoord hm l φ

/-- **[Bra24c, (11)]**: `⟨ω∂_r^{2ℓ+1}δ, φ⟩ = m(m + 1)⋯(m + 2ℓ)/(2ℓ + 1)! ⟨∂_r^{2ℓ+1}δ(r), Σ¹[φ](r)⟩`; at
`ℓ = 0`, `∂δ = (ω∂_r)δ = (m/a_m)ωδ′(r)/r^{m−1}`. -/
theorem equation_11 {m : ℕ} (hm : 0 < m) (l : ℕ) (φ : 𝓓(euclideanOpens m, ℝ)) :
    omegaRadialOddPowDelta m l φ =
      ∑ j, (((∏ i ∈ Finset.range (2 * l + 1), ((m : ℝ) + i)) / (2 * l + 1).factorial *
        (-iteratedDeriv (2 * l + 1) (sphericalMeanCoord m j φ) 0) : ℝ) : ℂ) • cliffordE j :=
  omegaRadialOddPowDelta_apply_sphericalMeanCoord hm l φ

/-- **[Bra24c, §11]** and **[Bra24c, Definition 35]**: `Σ⁰[φ]` is an even function with
`Σ⁰[φ](0) = φ(0)`, its odd derivatives vanish at `0`; **[Bra24c, Lemma 8]**:
`{∂_r^{2ℓ}Σ⁰[φ]}_{r=0} = (−1)ˡ(2ℓ)!(m + 2ℓ)/C(m, ℓ) {∂^{2ℓ}φ}_{x=0}`, in the form
`(−1)ˡΔˡφ(0) = (−1)ˡ C(ℓ) Σ⁰[φ]^{(2ℓ)}(0)` with `C(ℓ) = C(m, ℓ)/((2ℓ)!(m + 2ℓ))`. -/
theorem lemma_8 {m : ℕ} {φ : EuclideanPoint m → ℝ} (hm : 0 < m) (hφ : ContDiff ℝ ∞ φ)
    (hcs : HasCompactSupport φ) :
    (∀ r, sphericalMean m φ (-r) = sphericalMean m φ r) ∧ ContDiff ℝ ∞ (sphericalMean m φ) ∧
      HasCompactSupport (sphericalMean m φ) ∧
      (∀ k : ℕ, Odd k → iteratedDeriv k (sphericalMean m φ) 0 = 0) ∧
      ∀ l : ℕ, (-1) ^ l * (hessianTrace^[l] φ) 0 =
        (-1) ^ l * sphericalMeanCoeff m l * iteratedDeriv (2 * l) (sphericalMean m φ) 0 :=
  sphericalMean_taylor hm hφ hcs

/-- **[Bra24c, Lemma 8]**: `C(ℓ) = C(m, ℓ)/((2ℓ)!(m + 2ℓ))`. -/
theorem lemma_8_constant {m : ℕ} (hm : 0 < m) (l : ℕ) :
    sphericalMeanCoeff m l = cmlCoeff m l / ((2 * l).factorial * (m + 2 * l)) :=
  sphericalMeanCoeff_eq_cmlCoeff hm l

/-- **[Bra24c, Lemma 9]** and **[Bra24c, Definition 35]**: `Σ¹[φ]` is odd, its even derivatives
vanish at `0`, and `{∂_r^{2ℓ+1}Σ¹[φ]}_{r=0} = (−1)ˡ(2ℓ + 1)!/C(m, ℓ) {∂^{2ℓ+1}φ}_{x=0}`, in
coordinates, `C(ℓ + 1) = C(m, ℓ)/(2ℓ + 1)!`. -/
theorem lemma_9 {m : ℕ} {φ : EuclideanPoint m → ℝ} (hm : 0 < m) (hφ : ContDiff ℝ ∞ φ)
    (hcs : HasCompactSupport φ) (j : Fin m) :
    (∀ r, sphericalMeanCoord m j φ (-r) = -sphericalMeanCoord m j φ r) ∧
      ContDiff ℝ ∞ (sphericalMeanCoord m j φ) ∧ HasCompactSupport (sphericalMeanCoord m j φ) ∧
      (∀ k : ℕ, Even k → iteratedDeriv k (sphericalMeanCoord m j φ) 0 = 0) ∧
      ∀ l : ℕ, (-1) ^ l * coordDeriv j (hessianTrace^[l] φ) 0 =
        (-1) ^ l * sphericalMeanCoeff m (l + 1) *
          iteratedDeriv (2 * l + 1) (sphericalMeanCoord m j φ) 0 :=
  sphericalMeanCoord_taylor hm hφ hcs j

/-- **[Bra24c, Lemma 9]**: `C(ℓ + 1) = C(m, ℓ)/(2ℓ + 1)!`. -/
theorem lemma_9_constant {m : ℕ} (hm : 0 < m) (l : ℕ) :
    sphericalMeanCoeff m (l + 1) = cmlCoeff m l / (2 * l + 1).factorial :=
  sphericalMeanCoeff_succ_eq_cmlCoeff hm l

/-- **[Bra24c, Definition 35]**: `Σ⁰[φ](0) = φ(0)` and `Σ¹[φ](0) = 0`. -/
theorem definition_35 {m : ℕ} (hm : 0 < m) (φ : EuclideanPoint m → ℝ) :
    sphericalMean m φ 0 = φ 0 ∧ (∀ j, sphericalMeanCoord m j φ 0 = 0) ∧
      ∀ j : Fin m, ∫ w : unitSphere m, (w : EuclideanSpace ℝ (Fin m)) j ∂sphereMeasure m = 0 :=
  sphericalMean_zero hm φ

/-- **[Bra24c, Lemma 5]**: `Σ⁰[ωφ] = Σ¹[φ]`, in coordinates, `r > 0`. -/
theorem lemma_5 {m : ℕ} (j : Fin m) (φ : EuclideanPoint m → ℝ) {r : ℝ} (hr : 0 < r) :
    sphericalMean m (fun x => x j / euclideanNorm x * φ x) r = sphericalMeanCoord m j φ r :=
  sphericalMean_omega_mul j φ hr

/-- **[Bra24c, Lemma 5]**: `Σ¹[ωφ] = −Σ⁰[φ]`: its scalar part `Σⱼ Σ¹ⱼ[ωⱼφ] = Σ⁰[φ]`, `r > 0`. -/
theorem lemma_5_coord {m : ℕ} (φ : EuclideanPoint m → ℝ) {r : ℝ} (hr : 0 < r) (hφ : Continuous φ) :
    ∑ j, sphericalMeanCoord m j (fun x => x j / euclideanNorm x * φ x) r = sphericalMean m φ r :=
  sum_sphericalMeanCoord_omega_mul φ hr hφ

/-- **[Bra24c, Lemma 6]**: `Σ⁰[∂_ωφ] = (m − 1)Σ¹[φ]`, in coordinates and times `a_m`, `r > 0`. -/
theorem lemma_6 {m : ℕ} {φ : EuclideanPoint m → ℝ} (hm : 0 < m) (hφ : ContDiff ℝ ∞ φ) (j : Fin m)
    {r : ℝ} (hr : 0 < r) :
    sphereIntegralRadial m (angularDeriv m j φ) r = ((m : ℝ) - 1) * sphereIntegralRadialCoord m j φ r :=
  sphereIntegralRadial_angularDeriv hm hφ j hr

/-- **[Bra24c, Lemma 6]**: `Σ¹[∂_ωφ] = 0`, its scalar part times `a_m`, `r > 0`. -/
theorem lemma_6_coord {m : ℕ} {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ) {r : ℝ}
    (hr : 0 < r) : ∑ j, sphereIntegralRadialCoord m j (angularDeriv m j φ) r = 0 :=
  sum_sphereIntegralRadialCoord_angularDeriv hφ hr

/-- **[Bra24c, Lemma 6]**: `Σ¹[∂_ωφ] = 0`, its bivector part, `r > 0`. -/
theorem lemma_6_bivector {m : ℕ} {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ) (j k : Fin m)
    {r : ℝ} (hr : 0 < r) :
    sphereIntegralRadialCoord m j (angularDeriv m k φ) r =
      sphereIntegralRadialCoord m k (angularDeriv m j φ) r :=
  sphereIntegralRadialCoord_angularDeriv_comm hφ j k hr

/-- **[Bra24c, Lemma 7]**: `Σ⁰[∂φ] = (∂_r + (m − 1)/r)Σ¹[φ]`, in coordinates, times `a_m` and `r`. -/
theorem lemma_7 {m : ℕ} {φ : EuclideanPoint m → ℝ} (hm : 0 < m) (hφ : ContDiff ℝ ∞ φ) (j : Fin m)
    {r : ℝ} (hr : 0 < r) :
    r * sphereIntegralRadial m (coordDeriv j φ) r =
      r * deriv (sphereIntegralRadialCoord m j φ) r +
        ((m : ℝ) - 1) * sphereIntegralRadialCoord m j φ r :=
  mul_sphereIntegralRadial_coordDeriv hm hφ j hr

/-- **[Bra24c, Lemma 7]**: `Σ¹[∂φ] = −∂_rΣ⁰[φ]`, the scalar part times `a_m` and `r`. -/
theorem lemma_7_coord {m : ℕ} {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ) (r : ℝ) :
    r * ∑ j, sphereIntegralRadialCoord m j (coordDeriv j φ) r =
      r * deriv (sphereIntegralRadial m φ) r :=
  mul_sum_sphereIntegralRadialCoord_coordDeriv hφ r

/-- **[Bra24c, Lemma 7]**: `Σ¹[∂φ]` is scalar, its bivector part vanishing. -/
theorem lemma_7_bivector {m : ℕ} {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ) (r : ℝ)
    (j k : Fin m) :
    sphereIntegralRadialCoord m j (coordDeriv k φ) r =
      sphereIntegralRadialCoord m k (coordDeriv j φ) r :=
  sphereIntegralRadialCoord_coordDeriv_comm hφ k j r

/-! ### §12: signumdistributions -/

/-- **[Bra24c, (12)]**: the signumdistribution `T^∨` associated to `T`, `⟨T^∨, ωφ⟩ = −⟨T, φ⟩`. -/
theorem equation_12 {m : ℕ} (T : CliffordDist m) (φ : 𝓓(euclideanOpens m, ℝ)) : vee T φ = -T φ :=
  vee_apply T φ

/-- **[Bra24c, §12]**: the associated signumdistribution is unique. -/
theorem section_12_unique {m : ℕ} {T : CliffordDist m} {S : CliffordSignum m}
    (h : ∀ φ, S φ = -T φ) : S = vee T :=
  eq_vee_of_forall h

/-- **[Bra24c, §12]**: `⟨ˢU^∧, φ⟩ = −⟨ˢU, ωφ⟩`. -/
theorem section_12_wedge {m : ℕ} (S : CliffordSignum m) (φ : 𝓓(euclideanOpens m, ℝ)) :
    wedge S φ = -S φ :=
  wedge_apply S φ

/-- **[Bra24c, §12]**: `T^{∨∧} = T`. -/
theorem section_12_wedge_vee {m : ℕ} (T : CliffordDist m) : wedge (vee T) = T :=
  wedge_vee T

/-- **[Bra24c, §12]**: `ˢU^{∧∨} = ˢU`. -/
theorem section_12_vee_wedge {m : ℕ} (S : CliffordSignum m) : vee (wedge S) = S :=
  vee_wedge S

/-- **[Bra24c, §12]**: the signum-partner `P^∨ = ωP(−ω)` of `P`, `P^∨ˢU = (PˢU^∧)^∨`. -/
theorem section_12_partner {m : ℕ} (P : CliffordDist m →ₗ[ℂ] CliffordDist m) (S : CliffordSignum m) :
    signumPartner P S = vee (P (wedge S)) :=
  signumPartner_apply P S

/-- **[Bra24c, §12]**, the commutative diagram: `P^∨T^∨ = (PT)^∨`. -/
theorem section_12_diagram {m : ℕ} (P : CliffordDist m →ₗ[ℂ] CliffordDist m) (T : CliffordDist m) :
    signumPartner P (vee T) = vee (P T) :=
  signumPartner_vee P T

/-- **[Bra24c, §12]**: for a class-valued `P`, `[P, P^∨]`, the partner class is the image under
`∨`. -/
theorem section_12_diagram_class {m : ℕ} {F : CliffordDist m → Set (CliffordDist m)}
    {T R : CliffordDist m} (h : R ∈ F T) : vee R ∈ signumPartnerSet F (vee T) :=
  vee_mem_signumPartnerSet h

/-! ### §13: spherical operators -/

/-- **[Bra24c, Definition 5]**: `⟨ωT, ωφ⟩ = ⟨T^∨, ωφ⟩ = −⟨T, φ⟩`. -/
theorem definition_5 {m : ℕ} (T : CliffordDist m) (φ : 𝓓(euclideanOpens m, ℝ)) :
    omegaD T φ = -T φ :=
  omegaD_apply T φ

/-- **[Bra24c, Definition 5]**: the product of `ωT` by `−ω` is `T`, `ω² = −1`. -/
theorem definition_5_omega {m : ℕ} (T : CliffordDist m) : sOmega (omegaD T) = -T :=
  sOmega_omegaD T

/-- **[Bra24c, Definition 6]**: `ωⱼT = xⱼ[r⁻¹T]`, the components of `ωT`. -/
theorem definition_6 {m : ℕ} (j : Fin m) (T : CliffordDist m) :
    omegaCoordD j T = sCoordMul j '' radialDivD T :=
  rfl

/-- **[Bra24c, Definition 7]**: `⟨rT, ωφ⟩ = ⟨xT, φ⟩ = ⟨T, xφ⟩`. -/
theorem definition_7 {m : ℕ} (T : CliffordDist m) (φ : 𝓓(euclideanOpens m, ℝ)) :
    radialMulD T φ = vecMulD T φ :=
  radialMulD_apply T φ

/-- **[Bra24c, Definition 7]**: `x(ωT) = −rT`. -/
theorem definition_7_vecMul {m : ℕ} (T : CliffordDist m) :
    sVecMul (omegaD T) = -radialMulD T := by
  rw [sVecMul, omegaD, signumPartner_vee, radialMulD, vee_neg, neg_neg]

/-- **[Bra24c, Definition 8]**: `[∂_rT] = [x⁻¹ET]^∨`. -/
theorem definition_8 {m : ℕ} (T : CliffordDist m) : radialDerivD T = vee '' divX (eulerD T) :=
  rfl

/-- **[Bra24c, Definition 8]**: `(ω∂_r)(ωT) = [−∂_rT]`: for `R ∈ x⁻¹ET`, `−R^∨ ∈ (ω∂_r)^∨(ωT)`. -/
theorem definition_8_partner {m : ℕ} {T R : CliffordDist m} (h : R ∈ divX (eulerD T)) :
    vee (-R) ∈ signumPartnerSet radialDiracD (omegaD T) :=
  vee_mem_signumPartnerSet (by rw [radialDiracD, mem_divX, map_neg, h])

/-- **[Bra24c, Definition 9]**: `⟨ωφ, ∂_ωT⟩ = ⟨φ, −ΓT⟩`. -/
theorem definition_9 {m : ℕ} (T : CliffordDist m) (φ : 𝓓(euclideanOpens m, ℝ)) :
    angularDerivD T φ = -gammaD T φ :=
  angularDerivD_apply T φ

/-- **[Bra24c, Definition 9]**: `ω∂_ωT = −ΓT`. -/
theorem definition_9_omega {m : ℕ} (T : CliffordDist m) : sOmega (angularDerivD T) = -gammaD T :=
  sOmega_angularDerivD T

/-- **[Bra24c, Example 6]**: `∂_ωδ = 0`. -/
theorem example_6 {m : ℕ} : angularDerivD (deltaD m) = 0 :=
  angularDerivD_deltaD

/-- **[Bra24c, Definition 10]**: `[r⁻¹T] = ω[x⁻¹T]`. -/
theorem definition_10 {m : ℕ} (T : CliffordDist m) : radialDivD T = vee '' divX T :=
  rfl

/-- **[Bra24c, Definition 10]**: `x⁻¹(ωT) = r⁻¹T`. -/
theorem definition_10_partner {m : ℕ} (T : CliffordDist m) : sDivX (omegaD T) = radialDivD T := by
  rw [sDivX, signumPartnerSet, omegaD, wedge_vee]; rfl

/-- **[Bra24c, Definition 11]** and **[Bra24c, Remark 4 (i)]**: `∂_{ωⱼ}T = r∂ⱼT − ωⱼET`. -/
theorem definition_11 {m : ℕ} (j : Fin m) (T : CliffordDist m) :
    angularDerivCoordD j T =
      (fun S => radialMulD (coordDerivD j T) - S) '' omegaCoordD j (eulerD T) :=
  rfl

/-- **[Bra24c, Remark 4 (i)]**: `∂_ωT = r∂T − ωET`, from `−ΓT = x∂T + ET`. -/
theorem remark_4 {m : ℕ} (T : CliffordDist m) :
    angularDerivD T = radialMulD (diracD T) - omegaD (eulerD T) :=
  angularDerivD_eq T

/-- **[Bra24c, Example 7]**: `∂_{ωⱼ}δ = 0`. -/
theorem example_7 {m : ℕ} (j : Fin m) :
    (0 : CliffordSignum m) ∈ angularDerivCoordD j (deltaD m) :=
  zero_mem_angularDerivCoordD_deltaD j

/-! ### §14: signum-partners of cartesian operators -/

/-- **[Bra24c, §14]**: `Z* = Δ*^∨ = −Γ² + mΓ − (m − 1)`. -/
theorem section_14_zStar {m : ℕ} (T : CliffordDist m) :
    zStarD T = -gammaD (gammaD T) + (m : ℂ) • gammaD T - ((m : ℂ) - 1) • T :=
  zStarD_apply T

/-- **[Bra24c, Proposition 12]**: `DT = [x⁻¹(−E + Γ − (m − 1))T]`. -/
theorem proposition_12 {m : ℕ} (T : CliffordDist m) :
    signumDiracD T = divX (-eulerD T + gammaD T - ((m : ℂ) - 1) • T) :=
  rfl

/-- **[Bra24c, Proposition 12]**: `D = ∂ + x⁻¹(2Γ − (m − 1))`. -/
theorem proposition_12_eq {m : ℕ} (T : CliffordDist m) :
    signumDiracD T = (diracD T + ·) '' divX ((2 : ℂ) • gammaD T - ((m : ℂ) - 1) • T) :=
  signumDiracD_eq_diracD_add T

/-- **[Bra24c, Proposition 12]**: `D = −∂ + x⁻¹(−2E − (m − 1))`. -/
theorem proposition_12_eq_neg {m : ℕ} (T : CliffordDist m) :
    signumDiracD T = (-diracD T + ·) '' divX (-(2 : ℂ) • eulerD T - ((m : ℂ) - 1) • T) :=
  signumDiracD_eq_neg_diracD_add T

/-- **[Bra24c, Proposition 12]**: `−r⁻¹∂_ωT + (m − 1)r⁻¹ωT ⊆ x⁻¹(Γ − (m − 1))T`. -/
theorem proposition_12_angular {m : ℕ} {T A B : CliffordDist m} (hA : A ∈ angularDiracD T)
    (hB : B ∈ divX T) : -A - ((m : ℂ) - 1) • B ∈ angularDiracPartnerD T :=
  neg_add_mem_angularDiracPartnerD hA hB

/-- **[Bra24c, §14]**: `D² = −Δ^∨ = −Z`. -/
theorem section_14_D_sq {m : ℕ} (S : CliffordSignum m) : sDirac (sDirac S) = -sLap S := by
  rw [sDirac, sLap, signumPartner_apply, signumPartner_apply, signumPartner_apply, wedge_vee,
    diracD_diracD, map_neg]

/-- **[Bra24c, §14]: `Z = ∂_r² + (m − 1)r⁻¹∂_r + r⁻²Z*`** on the classes: for every `R ∈ ZT`,
`A ∈ ∂_r²T`, `B ∈ r⁻¹∂_rT`, the remainder `R − A − (m − 1)B` lies in `r⁻²Z*T`, i.e.
`ZT ⊆ A + (m − 1)B + r⁻²Z*T`. -/
theorem section_14_Z {m : ℕ} {T R A B : CliffordDist m} (hR : R ∈ signumLapD T)
    (hA : A ∈ radialSecondD T) (hB : B ∈ radialFirstOverRD T) :
    R - A - ((m : ℂ) - 1) • B ∈ zStarOverR2D T :=
  sub_mem_zStarOverR2D_of_mem_signumLapD hR hA hB

/-- **[Bra24c, §14]**, the entanglement of the three parts of `Z`:
`r²(A + (m − 1)B + C) = r²R` for `R ∈ ZT`, `A ∈ ∂_r²T`, `B ∈ r⁻¹∂_rT`, `C ∈ r⁻²Z*T`. -/
theorem section_14_Z_entanglement {m : ℕ} {T R A B C : CliffordDist m} (hR : R ∈ signumLapD T)
    (hA : A ∈ radialSecondD T) (hB : B ∈ radialFirstOverRD T) (hC : C ∈ zStarOverR2D T) :
    normSqMulD (A + ((m : ℂ) - 1) • B + C) = normSqMulD R :=
  normSqMulD_zStar_entanglement hR hA hB hC

/-- **[Bra24c, §14]: `Z = ∂_r² + (m − 1)r⁻¹∂_r + r⁻²Z*` on signumdistributions**, `Z = −D²` the
signum-partner of `Δ`: `ZˢU − A − (m − 1)B ∈ r⁻²Z*ˢU` for `A ∈ ∂_r²ˢU`, `B ∈ r⁻¹∂_rˢU`. -/
theorem section_14_Z_signum {m : ℕ} {S A B : CliffordSignum m}
    (hA : A ∈ signumPartnerSet radialSecondD S) (hB : B ∈ signumPartnerSet radialFirstOverRD S) :
    sLap S - A - ((m : ℂ) - 1) • B ∈ signumPartnerSet lapBeltramiOverR2D S :=
  sLap_sub_mem_signumPartnerSet_lapBeltramiOverR2D hA hB

/-- **[Bra24c, §14]: `(∂_r²)^∨ = ∂_r²`**. -/
theorem section_14_partner_radialSecond {m : ℕ} (S : CliffordSignum m) :
    signumPartnerSet radialSecondD S = {A | sNormSqMul A = sEuler (sEuler S) - sEuler S} :=
  signumPartnerSet_radialSecondD S

/-- **[Bra24c, §14]: `(r⁻¹∂_r)^∨ = r⁻¹∂_r`**. -/
theorem section_14_partner_radialFirst {m : ℕ} (S : CliffordSignum m) :
    signumPartnerSet radialFirstOverRD S = {A | sNormSqMul A = sEuler S} :=
  signumPartnerSet_radialFirstOverRD S

/-- **[Bra24c, §14]: `(r⁻²Δ*)^∨ = r⁻²Z*`**. -/
theorem section_14_partner_lapBeltrami {m : ℕ} (S : CliffordSignum m) :
    signumPartnerSet lapBeltramiOverR2D S = {A | sNormSqMul A = sZStar S} :=
  signumPartnerSet_lapBeltramiOverR2D S

/-! ### §15: action uniqueness -/

/-- **[Bra24c, Definition 12 (i)]**: `T` is radial when every angular momentum annihilates it. -/
theorem definition_12 {m : ℕ} (T : CliffordDist m) : IsRadialD T ↔ ∀ j k, angMomD j k T = 0 :=
  Iff.rfl

/-- **[Bra24c, Definition 12 (ii)]**: a signumdistribution is signum-radial when its associated
distribution is radial. -/
theorem definition_12_signum {m : ℕ} (S : CliffordSignum m) : IsSignumRadial S ↔ IsRadialD (wedge S) :=
  Iff.rfl

/-- **[Bra24c, Definition 12 (ii)]**: a signum-radial distribution, `T = ωf(r)`, read through
`ΓT = (m − 1)T`. -/
theorem definition_12_signum_radial {m : ℕ} (T : CliffordDist m) :
    IsSignumRadialD T ↔ gammaD T = ((m : ℂ) - 1) • T :=
  Iff.rfl

/-- **[Bra24c, §15 (i)]**: for a radial `T` the class `[x⁻¹T] = S + δc` has at most one signum-radial
member (`m ≥ 2`). -/
theorem section_15_i {m : ℕ} (hm : 2 ≤ m) (S : CliffordDist m) :
    {R ∈ deltaCoset S | IsSignumRadialD R}.Subsingleton :=
  subsingleton_deltaCoset_isSignumRadialD hm S

/-- **[Bra24c, §15 (ii)]**: for `k ≠ −m + 1` the class `[x⁻¹T] = S + δc` has at most one member
homogeneous of degree `k − 1`. -/
theorem section_15_ii {m : ℕ} {k : ℂ} (hk : k ≠ -(m : ℂ) + 1) (S : CliffordDist m) :
    {R ∈ deltaCoset S | IsHomogeneousD (k - 1) R}.Subsingleton :=
  subsingleton_deltaCoset_isHomogeneousD hk S

/-- **[Bra24c, §15 (iii)]**: for `k ≠ −m + 1, −m + 2` the class `[r⁻²T] = S + δc + Σⱼ∂ⱼδcⱼ` has at
most one member homogeneous of degree `k − 2`. -/
theorem section_15_iii {m : ℕ} {k : ℂ} (hk₁ : k ≠ -(m : ℂ) + 1) (hk₂ : k ≠ -(m : ℂ) + 2)
    (S : CliffordDist m) : {R ∈ deltaCoset2 S | IsHomogeneousD (k - 2) R}.Subsingleton :=
  subsingleton_deltaCoset2_isHomogeneousD hk₁ hk₂ S

/-- **[Bra24c, §15 (iv)]**: for `k ≠ −m + 2`, at most one radial member homogeneous of degree
`k − 2` (`m ≥ 2`). -/
theorem section_15_iv {m : ℕ} (hm : 2 ≤ m) {k : ℂ} (hk : k ≠ -(m : ℂ) + 2) (S : CliffordDist m) :
    {R ∈ deltaCoset2 S | IsRadialD R ∧ IsHomogeneousD (k - 2) R}.Subsingleton :=
  subsingleton_deltaCoset2_isRadialD hm hk S

/-- **[Bra24c, §15 (v)]**: for `k ≠ −m + 1`, at most one signum-radial member homogeneous of degree
`k − 2` (`m ≥ 2`). -/
theorem section_15_v {m : ℕ} (hm : 2 ≤ m) {k : ℂ} (hk : k ≠ -(m : ℂ) + 1) (S : CliffordDist m) :
    {R ∈ deltaCoset2 S | IsSignumRadialD R ∧ IsHomogeneousD (k - 2) R}.Subsingleton :=
  subsingleton_deltaCoset2_isSignumRadialD hm hk S

/-- **[Bra24c, §15 (i)] on the full class of all solutions**: `[x⁻¹T] = {S : xS = T}` has at most
one continuous signum-radial member (`m ≥ 2`), as in [Bra24a, §6 (i)]. -/
theorem section_15_i_full {m : ℕ} (hm : 2 ≤ m) (T : CliffordDist m) :
    {S ∈ divX T | IsContinuousD S ∧ IsSignumRadialD S}.Subsingleton :=
  subsingleton_divX_isSignumRadialD hm T

/-- **[Bra24c, §15 (iv)] on the full class of all solutions**: for `k ≠ −m + 2`,
`[r⁻²T] = {S : r²S = T}` has at most one continuous radial member homogeneous of degree `k − 2`
(`m ≥ 2`). -/
theorem section_15_iv_full {m : ℕ} (hm : 2 ≤ m) {k : ℂ} (hk : k ≠ -(m : ℂ) + 2)
    (T : CliffordDist m) :
    {S ∈ divNormSq T | IsContinuousD S ∧ IsRadialD S ∧ IsHomogeneousD (k - 2) S}.Subsingleton :=
  subsingleton_divNormSq_isRadialD hm hk T

/-- **[Bra24c, §15 (v)] on the full class of all solutions**: for `k ≠ −m + 1`,
`[r⁻²T] = {S : r²S = T}` has at most one continuous signum-radial member homogeneous of degree
`k − 2` (`m ≥ 2`). -/
theorem section_15_v_full {m : ℕ} (hm : 2 ≤ m) {k : ℂ} (hk : k ≠ -(m : ℂ) + 1)
    (T : CliffordDist m) :
    {S ∈ divNormSq T | IsContinuousD S ∧ IsSignumRadialD S ∧
      IsHomogeneousD (k - 2) S}.Subsingleton :=
  subsingleton_divNormSq_isSignumRadialD hm hk T

/-- **[Bra24c, §15]**: uniqueness passes to the signum-partner classes. -/
theorem section_15_partner {m : ℕ} {A : Set (CliffordDist m)} (h : A.Subsingleton) :
    (vee '' A).Subsingleton :=
  subsingleton_image_vee h

/-! ### §16: the signumdistributions associated to `δ` -/

/-- **[Bra24c, Definition 13, (13)]**: `⟨ωδ, ωφ⟩ = −φ(0)`. -/
theorem equation_13 {m : ℕ} (φ : 𝓓(euclideanOpens m, ℝ)) : omegaD (deltaD m) φ = -deltaD m φ :=
  omegaD_apply (deltaD m) φ

/-- **[Bra24c, Definition 14, (14)]**: `∂_rδ = −((ω∂_r)δ)^∨ = −ω∂δ`, `⟨∂_rδ, ωφ⟩ = ⟨∂δ, φ⟩`. -/
theorem equation_14 {m : ℕ} : radialDerivDelta m = -omegaD (diracDeltaPow m 1) :=
  rfl

/-- **[Bra24c, Definition 14]**: `∂_rδ ∈ [∂_rδ] = [x⁻¹Eδ]^∨`. -/
theorem definition_14 {m : ℕ} : radialDerivDelta m ∈ radialDerivD (deltaD m) :=
  radialDerivDelta_mem_radialDerivD

/-- **[Bra24c, Definition 14]**: `(ω∂_r)(ωδ) = −∂_rδ`. -/
theorem definition_14_partner {m : ℕ} :
    -radialDerivDelta m ∈ signumPartnerSet radialDiracD (omegaD (deltaD m)) :=
  neg_radialDerivDelta_mem_signumPartnerSet_radialDiracD

/-- **[Bra24c, §16]**, the diagram: `(−ω∂_r)(ω∂_r^{2k+1}δ) = ∂_r^{2k+2}δ`. -/
theorem section_16_diagram {m : ℕ} (k : ℕ) :
    -radialSecondPowDelta m (k + 1) ∈ radialDiracD (omegaRadialOddPowDelta m k) :=
  neg_radialSecondPowDelta_succ_mem_radialDiracD k

/-- **[Bra24c, §16]**, the diagram: `∂_r(ω∂_r^{2k+1}δ) = ω∂_r^{2k+2}δ`. -/
theorem section_16_diagram_radial {m : ℕ} (k : ℕ) :
    omegaD (radialSecondPowDelta m (k + 1)) ∈ radialDerivD (omegaRadialOddPowDelta m k) :=
  omegaD_radialSecondPowDelta_succ_mem_radialDerivD k

/-- **[Bra24c, Definition 15]**: `rδ = 0`. -/
theorem definition_15 {m : ℕ} : radialMulD (deltaD m) = 0 :=
  radialMulD_deltaD

/-- **[Bra24c, Definition 15]**: `x(ωδ) = 0`. -/
theorem definition_15_vecMul {m : ℕ} : sVecMul (omegaD (deltaD m)) = 0 :=
  sVecMul_omegaD_deltaD

/-- **[Bra24c, (15)]**: `r(ω∂_r)δ = r∂δ = (−m)ωδ`. -/
theorem equation_15 {m : ℕ} : radialMulD (diracDeltaPow m 1) = -(m : ℂ) • omegaD (deltaD m) :=
  radialMulD_diracDeltaPow_one

/-- **[Bra24c, Definition 16]**: `⟨r∂^{2k+1}δ, ωφ⟩ = (m + 2k)⟨∂^{2k}δ, φ⟩`, `r∂^{2k+1}δ =
−(m + 2k)ω∂^{2k}δ`. -/
theorem definition_16 {m : ℕ} (k : ℕ) :
    radialMulD (diracDeltaPow m (2 * k + 1)) = -((m : ℂ) + 2 * k) • omegaD (diracDeltaPow m (2 * k)) :=
  radialMulD_diracDeltaPow_two_mul_add_one k

/-- **[Bra24c, Definition 16]** and **[Bra24c, Property 1]**: `rω∂_r^{2k+1}δ = −(m + 2k)ω∂_r^{2k}δ`. -/
theorem definition_16_radial {m : ℕ} (k : ℕ) :
    radialMulD (omegaRadialOddPowDelta m k) = -((m : ℂ) + 2 * k) • omegaD (radialSecondPowDelta m k) :=
  radialMulD_omegaRadialOddPowDelta k

/-- **[Bra24c, §16]**: `∂_r∂^{2k+1}δ = (−1)ᵏ ½ (m + 2k + 1)/(k + 1) ωΔ^{k+1}δ`; at `k = 0`,
`∂_r∂δ = ω∂_r²δ = ½(m + 1)ωΔδ`. -/
theorem section_16_radialDeriv {m : ℕ} (k : ℕ) :
    ((-1) ^ k * (((m : ℂ) + 2 * k + 1) / (2 * (k + 1)))) • omegaD (lapD^[k + 1] (deltaD m)) ∈
      radialDerivD (diracDeltaPow m (2 * k + 1)) :=
  omegaD_lapD_iterate_mem_radialDerivD k

/-- **[Bra24c, Definition 17]**: `rΔδ = −2∂_rδ`. -/
theorem definition_17 {m : ℕ} : radialMulD (lapD (deltaD m)) = -(2 : ℂ) • radialDerivDelta m :=
  radialMulD_lapD_deltaD

/-- **[Bra24c, Definition 18]**: `r∂^{2k}δ = −(2k)ω∂^{2k−1}δ`, at `k + 1`. -/
theorem definition_18 {m : ℕ} (k : ℕ) :
    radialMulD (diracDeltaPow m (2 * k + 2)) =
      -(2 * (k : ℂ) + 2) • omegaD (diracDeltaPow m (2 * k + 1)) :=
  radialMulD_diracDeltaPow_two_mul_add_two k

/-- **[Bra24c, Definition 18]** and **[Bra24c, Property 1]**: `r∂_r^{2k}δ = −(m + 2k − 1)∂_r^{2k−1}δ`,
at `k + 1`; at `k = 0`, `r(∂_r²)δ = −(m + 1)∂_rδ`. -/
theorem definition_18_radial {m : ℕ} (k : ℕ) :
    radialMulD (radialSecondPowDelta m (k + 1)) = -((m : ℂ) + 2 * k + 1) • radialOddPowDelta m k :=
  radialMulD_radialSecondPowDelta_succ k

/-- **[Bra24c, Definition 19]**: `(m + 1)(m + 3)⋯(m + 2k − 1)/(2ᵏk!) ω∂^{2k}δ = (−1)ᵏω∂_r^{2k}δ`. -/
theorem definition_19 {m : ℕ} (k : ℕ) :
    radialCoeff m k • omegaD (diracDeltaPow m (2 * k)) =
      ((-1 : ℂ) ^ k) • omegaD (radialSecondPowDelta m k) :=
  radialCoeff_smul_omegaD_diracDeltaPow k

/-- **[Bra24c, Definition 20]**: `∂_r∂^{2k}δ = −ω∂^{2k+1}δ`. -/
theorem definition_20 {m : ℕ} (k : ℕ) :
    -omegaD (diracDeltaPow m (2 * k + 1)) ∈ radialDerivD (diracDeltaPow m (2 * k)) :=
  neg_omegaD_diracDeltaPow_mem_radialDerivD k

/-- **[Bra24c, Definition 20]**: `−ω∂^{2k+1}δ = (−1)ᵏ2ᵏk!/((m + 1)⋯(m + 2k − 1)) ∂_r^{2k+1}δ`. -/
theorem definition_20_radial {m : ℕ} (hm : 0 < m) (k : ℕ) :
    -omegaD (diracDeltaPow m (2 * k + 1)) = ((-1) ^ k / radialCoeff m k) • radialOddPowDelta m k :=
  neg_omegaD_diracDeltaPow_eq hm k

/-- **[Bra24c, §16]** and **[Bra24c, Property 1]**: `∂_r∂_r^{2k}δ = ∂_r^{2k+1}δ`. -/
theorem section_16_radial_radial {m : ℕ} (k : ℕ) :
    radialOddPowDelta m k ∈ radialDerivD (radialSecondPowDelta m k) :=
  radialOddPowDelta_mem_radialDerivD k

/-! ### §17: signum-operators on `δ` -/

/-- **[Bra24c, §17]**: `D(ωδ) = ω∂δ`. -/
theorem section_17_D {m : ℕ} : sDirac (omegaD (deltaD m)) = omegaD (diracDeltaPow m 1) :=
  sDirac_omegaD_deltaD

/-- **[Bra24c, §17]**: `Z(ωδ) = ωΔδ`. -/
theorem section_17_Z {m : ℕ} : sLap (omegaD (deltaD m)) = omegaD (lapD (deltaD m)) :=
  sLap_omegaD_deltaD

/-- **[Bra24c, §17]**: `Dδ = (1/m)∂δ`. -/
theorem section_17_D_delta {m : ℕ} (hm : 0 < m) :
    ((1 : ℂ) / m) • diracDeltaPow m 1 ∈ signumDiracD (deltaD m) :=
  inv_smul_diracDeltaPow_one_mem_signumDiracD hm

/-- **[Bra24c, §17]**: `∂(ωδ) = (1/m)ω∂δ`. -/
theorem section_17_dirac_omega {m : ℕ} (hm : 0 < m) :
    ((1 : ℂ) / m) • omegaD (diracDeltaPow m 1) ∈ sDiracClass (omegaD (deltaD m)) :=
  smul_omegaD_mem_sDiracClass hm

/-- **[Bra24c, §17]**: `(1/m)ω∂δ = −(1/m)∂_rδ`. -/
theorem section_17_dirac_omega_eq {m : ℕ} :
    ((1 : ℂ) / m) • omegaD (diracDeltaPow m 1) = -((1 : ℂ) / m) • radialDerivDelta m :=
  smul_omegaD_diracDeltaPow_one_eq

/-- **[Bra24c, §17]**: the actions of `D` and `Z` on `δ` are uniquely determined, `δ` being radial
and homogeneous of degree `−m`: the class `x⁻¹δ` has one member of degree `−m − 1`. -/
theorem section_17_unique {m : ℕ} (S : CliffordDist m) :
    {R ∈ deltaCoset S | IsHomogeneousD (-(m : ℂ) - (0 : ℕ) - 1) R}.Subsingleton :=
  subsingleton_deltaCoset_diracDeltaPow 0 S

/-- **[Bra24c, §17]**: `Zδ = (m + 1)/(2m) Δδ`. -/
theorem section_17_Z_delta {m : ℕ} (hm : 0 < m) :
    (((m : ℂ) + 1) / (2 * m)) • lapD (deltaD m) ∈ signumLapD (deltaD m) :=
  smul_lapD_deltaD_mem_signumLapD hm

/-- **[Bra24c, §17]**: `Δ(ωδ) = (m + 1)/(2m) ωΔδ`. -/
theorem section_17_lap_omega {m : ℕ} (hm : 0 < m) :
    (((m : ℂ) + 1) / (2 * m)) • omegaD (lapD (deltaD m)) ∈ sLapClass (omegaD (deltaD m)) :=
  smul_omegaD_lapD_mem_sLapClass hm

/-- **[Bra24c, §17]**: `F = D + r⁻¹∂_ω = ω∂_r + (m − 1)r⁻¹ω = −x⁻¹(E + (m − 1))`. -/
theorem section_17_F {m : ℕ} (T : CliffordDist m) :
    fOperatorD T = divX (-(eulerD T + ((m : ℂ) - 1) • T)) :=
  rfl

/-- **[Bra24c, §17]**: `∂ + D − F = ω∂_r`. -/
theorem section_17_F_sum {m : ℕ} {T A B : CliffordDist m} (hA : A ∈ signumDiracD T)
    (hB : B ∈ fOperatorD T) : diracD T + A - B ∈ radialDiracD T :=
  diracD_add_sub_mem_radialDiracD hA hB

/-- **[Bra24c, §17]**: `F` is signum-invariant, `−ωFω = F`. -/
theorem section_17_F_invariant {m : ℕ} (S : CliffordSignum m) :
    signumPartnerSet fOperatorD S = sFOperator S :=
  signumPartnerSet_fOperatorD S

/-- **[Bra24c, §17 (i)]**: for a radial `T`, `FT = DT`. -/
theorem section_17_i {m : ℕ} {T : CliffordDist m} (h : IsRadialD T) :
    fOperatorD T = signumDiracD T :=
  fOperatorD_eq_signumDiracD_of_isRadialD h

/-- **[Bra24c, §17 (ii)]**: for a signum-radial `T`, `FT = ∂T`. -/
theorem section_17_ii {m : ℕ} {T : CliffordDist m} (h : IsSignumRadialD T) :
    diracD T ∈ fOperatorD T :=
  diracD_mem_fOperatorD_of_isSignumRadialD h

/-- **[Bra24c, §17]**: `Fδ = Dδ = (1/m)∂δ`. -/
theorem section_17_F_delta {m : ℕ} (hm : 0 < m) :
    ((1 : ℂ) / m) • diracDeltaPow m 1 ∈ fOperatorD (deltaD m) :=
  inv_smul_diracDeltaPow_one_mem_fOperatorD hm

/-- **[Bra24c, §17]**: `F(ωδ) = ∂(ωδ) = (1/m)ω∂δ`. -/
theorem section_17_F_omega {m : ℕ} (hm : 0 < m) :
    ((1 : ℂ) / m) • omegaD (diracDeltaPow m 1) ∈ sFOperator (omegaD (deltaD m)) :=
  smul_omegaD_mem_sFOperator hm

/-- **[Bra24c, §17]**: `−F² = ∂_r² + 2(m − 1)r⁻¹∂_r + (m − 1)(m − 2)r⁻²`, a purely radial operator. -/
theorem section_17_F_sq {m : ℕ} {T B C : CliffordDist m} (hB : B ∈ fOperatorD T)
    (hC : C ∈ fOperatorD B) :
    -C ∈ divNormSq (eulerD (eulerD T) - eulerD T + (2 * ((m : ℂ) - 1)) • eulerD T +
      (((m : ℂ) - 1) * ((m : ℂ) - 2)) • T) :=
  neg_mem_divNormSq_of_mem_fOperatorD hB hC

/-- **[Bra24c, §17]**: `−F²δ = −(1/m)∂²δ = (1/m)Δδ`. -/
theorem section_17_F_sq_delta {m : ℕ} :
    -(((1 : ℂ) / m) • lapD (deltaD m)) ∈ fOperatorD (((1 : ℂ) / m) • diracDeltaPow m 1) :=
  neg_smul_lapD_mem_fOperatorD

/-- **[Bra24c, §17]**: `−F²(ωδ) = (1/m)ωΔδ`. -/
theorem section_17_F_sq_omega {m : ℕ} :
    -(((1 : ℂ) / m) • omegaD (lapD (deltaD m))) ∈
      sFOperator (((1 : ℂ) / m) • omegaD (diracDeltaPow m 1)) :=
  neg_smul_omegaD_lapD_mem_sFOperator

/-- **[Bra24c, §17]**: `r⁻²Z*δ = −(m − 1)/(2m) Δδ`. -/
theorem section_17_zStar {m : ℕ} (hm : 0 < m) :
    (-((m : ℂ) - 1) / (2 * m)) • lapD (deltaD m) ∈ zStarOverR2D (deltaD m) :=
  smul_lapD_deltaD_mem_zStarOverR2D hm

/-- **[Bra24c, §17]**: `r⁻²Δ*δ = 0`. -/
theorem section_17_lapBeltrami {m : ℕ} : (0 : CliffordDist m) ∈ lapBeltramiOverR2D (deltaD m) :=
  zero_mem_lapBeltramiOverR2D_deltaD

/-- **[Bra24c, §17]**: `Zδ = ½(m + 1)Δδ − ½(m − 1)Δδ − (m − 1)/(2m)Δδ = (m + 1)/(2m)Δδ`. -/
theorem section_17_Z_check {m : ℕ} (hm : 0 < m) : (((m : ℂ) + 1) / 2) • lapD (deltaD m) +
    ((m : ℂ) - 1) • ((-(1 / 2 : ℂ)) • lapD (deltaD m)) +
      (-((m : ℂ) - 1) / (2 * m)) • lapD (deltaD m) = (((m : ℂ) + 1) / (2 * m)) • lapD (deltaD m) := by
  have : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [← smul_assoc, ← add_smul, ← add_smul]; congr 1; field_simp; ring

/-- **[Bra24c, §17]**: `−F²δ = ½(m + 1)Δδ − (m − 1)Δδ + (m − 1)(m − 2)/(2m)Δδ = (1/m)Δδ`. -/
theorem section_17_F_check {m : ℕ} (hm : 0 < m) : (((m : ℂ) + 1) / 2) • lapD (deltaD m) +
    (2 * ((m : ℂ) - 1)) • ((-(1 / 2 : ℂ)) • lapD (deltaD m)) +
      (((m : ℂ) - 1) * ((m : ℂ) - 2) / (2 * m)) • lapD (deltaD m) = ((1 : ℂ) / m) • lapD (deltaD m) := by
  have : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [← smul_assoc, ← add_smul, ← add_smul]; congr 1; field_simp; ring

/-! ### §18: division by natural powers of `r` -/

/-- **[Bra24c, Definition 21]**: `r⁻¹δ = (1/m)ω∂δ = −(1/m)∂_rδ`. -/
theorem definition_21 {m : ℕ} (hm : 0 < m) :
    ((1 : ℂ) / m) • omegaD (diracDeltaPow m 1) ∈ radialDivD (deltaD m) :=
  smul_omegaD_mem_radialDivD_deltaD hm

/-- **[Bra24c, Definition 21]**: `x⁻¹(ωδ) = r⁻¹δ`. -/
theorem definition_21_partner {m : ℕ} (hm : 0 < m) :
    ((1 : ℂ) / m) • omegaD (diracDeltaPow m 1) ∈ sDivX (omegaD (deltaD m)) :=
  smul_omegaD_mem_sDivX_omegaD_deltaD hm

/-- **[Bra24c, Definition 22]**: `r^{−2k−1}δ = (−1)ᵏx^{−2k−1}(ωδ) = (−1)ᵏ/C(m, k) ω∂^{2k+1}δ`. -/
theorem definition_22 {m : ℕ} (hm : 0 < m) (k : ℕ) :
    (((-1 : ℂ) ^ k) / (cmlCoeff m k : ℂ)) • omegaD (diracDeltaPow m (2 * k + 1)) ∈
      radialDivOddPowD k (deltaD m) :=
  smul_omegaD_mem_radialDivOddPowD_deltaD hm k

/-- **[Bra24c, Definition 22]**: `r^{−2k−1}δ = −(m − 1)!/(m + 2k)! ∂_r^{2k+1}δ`. -/
theorem definition_22_radial {m : ℕ} (hm : 0 < m) (k : ℕ) :
    (((-1 : ℂ) ^ k) / (cmlCoeff m k : ℂ)) • omegaD (diracDeltaPow m (2 * k + 1)) =
      -(((m - 1).factorial : ℂ) / (m + 2 * k).factorial) • radialOddPowDelta m k :=
  omegaD_diracDeltaPow_odd_eq_radialOddPowDelta hm k

/-- **[Bra24c, Definition 23]**: `r^{−2k}δ = (−1)ᵏ/(2ᵏk!m(m + 2)⋯(m + 2k − 2)) ∂^{2k}δ`. -/
theorem definition_23 {m : ℕ} (hm : 0 < m) (k : ℕ) :
    (((-1 : ℂ) ^ k) / (2 ^ k * k.factorial * ∏ i ∈ Finset.range k, ((m : ℂ) + 2 * i))) •
      diracDeltaPow m (2 * k) ∈ divNormSqPow k (deltaD m) :=
  smul_diracDeltaPow_mem_divNormSqPow_deltaD hm k

/-- **[Bra24c, Definition 23]**: `r^{−2k}δ = (m − 1)!/(m + 2k − 1)! ∂_r^{2k}δ`. -/
theorem definition_23_radial {m : ℕ} (hm : 0 < m) (k : ℕ) :
    (((-1 : ℂ) ^ k) / (2 ^ k * k.factorial * ∏ i ∈ Finset.range k, ((m : ℂ) + 2 * i))) •
      diracDeltaPow m (2 * k) =
      (((m - 1).factorial : ℂ) / (m + 2 * k - 1).factorial) • radialSecondPowDelta m k :=
  smul_diracDeltaPow_eq_radialSecondPowDelta hm k

/-- **[Bra24c, Definition 24]**: `r^{−2k}(ωδ) = (m − 1)!/(m + 2k − 1)! ω∂_r^{2k}δ`. -/
theorem definition_24 {m : ℕ} (hm : 0 < m) (k : ℕ) :
    (((m - 1).factorial : ℂ) / (m + 2 * k - 1).factorial) • omegaD (radialSecondPowDelta m k) ∈
      sDivNormSqPow k (omegaD (deltaD m)) :=
  smul_omegaD_mem_sDivNormSqPow_omegaD_deltaD hm k

/-- **[Bra24c, §18]**: `r⁻¹∂^{2k}δ = 1/(m + 2k) ω∂^{2k+1}δ`. -/
theorem section_18_even {m : ℕ} (hm : 0 < m) (k : ℕ) :
    ((1 : ℂ) / (m + 2 * k)) • omegaD (diracDeltaPow m (2 * k + 1)) ∈
      radialDivD (diracDeltaPow m (2 * k)) :=
  smul_omegaD_mem_radialDivD_diracDeltaPow_even hm k

/-- **[Bra24c, §18]**: `r⁻¹∂_r^{2k}δ = −1/(m + 2k) ∂_r^{2k+1}δ`. -/
theorem section_18_even_radial {m : ℕ} (hm : 0 < m) (k : ℕ) :
    -((1 : ℂ) / (m + 2 * k)) • radialOddPowDelta m k ∈ radialDivD (radialSecondPowDelta m k) :=
  neg_smul_radialOddPowDelta_mem_radialDivD hm k

/-- **[Bra24c, §18]**: `r⁻¹∂^{2k+1}δ = 1/(2k + 2) ω∂^{2k+2}δ`. -/
theorem section_18_odd {m : ℕ} (k : ℕ) :
    ((1 : ℂ) / (2 * k + 2)) • omegaD (diracDeltaPow m (2 * k + 2)) ∈
      radialDivD (diracDeltaPow m (2 * k + 1)) :=
  smul_omegaD_mem_radialDivD_diracDeltaPow_odd k

/-- **[Bra24c, §18]**: `r⁻¹(ω∂_r^{2k+1})δ = −1/(m + 2k + 1) ω∂_r^{2k+2}δ`. -/
theorem section_18_odd_radial {m : ℕ} (k : ℕ) :
    -((1 : ℂ) / (m + 2 * k + 1)) • omegaD (radialSecondPowDelta m (k + 1)) ∈
      radialDivD (omegaRadialOddPowDelta m k) :=
  neg_smul_omegaD_mem_radialDivD k

/-- **[Bra24c, §18 (i)]**: `r^{−2k−1}∂^{2ℓ}δ = (−1)ᵏ/(2ᵏ(ℓ + 1)⋯(ℓ + k)(m + 2ℓ)⋯(m + 2ℓ + 2k))
ω∂^{2ℓ+2k+1}δ`. -/
theorem section_18_i {m : ℕ} (hm : 0 < m) (k l : ℕ) :
    (((-1 : ℂ) ^ k) / (2 ^ k * (∏ i ∈ Finset.range k, ((l : ℂ) + 1 + i)) *
        ∏ i ∈ Finset.range (k + 1), ((m : ℂ) + 2 * l + 2 * i))) •
      omegaD (diracDeltaPow m (2 * l + 2 * k + 1)) ∈ radialDivOddPowD k (diracDeltaPow m (2 * l)) :=
  smul_omegaD_mem_radialDivOddPowD_even hm k l

/-- **[Bra24c, §18 (i)]**: `r^{−2k−1}∂_r^{2ℓ}δ = −(m + 2ℓ − 1)!/(m + 2ℓ + 2k)! ∂_r^{2ℓ+2k+1}δ`. -/
theorem section_18_i_radial {m : ℕ} (hm : 0 < m) (k l : ℕ) :
    -(((m + 2 * l - 1).factorial : ℂ) / (m + 2 * l + 2 * k).factorial) •
      radialOddPowDelta m (l + k) ∈ radialDivOddPowD k (radialSecondPowDelta m l) :=
  neg_smul_radialOddPowDelta_mem_radialDivOddPowD hm k l

/-- **[Bra24c, §18 (ii)]**: `r^{−2k}∂^{2ℓ}δ = (−1)ᵏ/(2ᵏ(ℓ + 1)⋯(ℓ + k)(m + 2ℓ)⋯(m + 2ℓ + 2k − 2))
∂^{2ℓ+2k}δ`. -/
theorem section_18_ii {m : ℕ} (hm : 0 < m) (k l : ℕ) :
    (((-1 : ℂ) ^ k) / (2 ^ k * (∏ i ∈ Finset.range k, ((l : ℂ) + 1 + i)) *
        ∏ i ∈ Finset.range k, ((m : ℂ) + 2 * l + 2 * i))) • diracDeltaPow m (2 * l + 2 * k) ∈
      divNormSqPow k (diracDeltaPow m (2 * l)) :=
  smul_diracDeltaPow_mem_divNormSqPow_even hm k l

/-- **[Bra24c, §18 (ii)]**: `r^{−2k}∂_r^{2ℓ}δ = (m + 2ℓ − 1)!/(m + 2ℓ + 2k − 1)! ∂_r^{2ℓ+2k}δ`. -/
theorem section_18_ii_radial {m : ℕ} (hm : 0 < m) (k l : ℕ) :
    (((m + 2 * l - 1).factorial : ℂ) / (m + 2 * l + 2 * k - 1).factorial) •
      radialSecondPowDelta m (l + k) ∈ divNormSqPow k (radialSecondPowDelta m l) :=
  smul_radialSecondPowDelta_mem_divNormSqPow hm k l

/-- **[Bra24c, §18 (iii)]**: `r^{−2k−1}∂^{2ℓ+1}δ = (−1)ᵏ/(2^{k+1}(ℓ + 1)⋯(ℓ + k + 1)(m + 2ℓ + 2)⋯
(m + 2ℓ + 2k)) ω∂^{2ℓ+2k+2}δ`. -/
theorem section_18_iii {m : ℕ} (hm : 0 < m) (k l : ℕ) :
    (((-1 : ℂ) ^ k) / (2 ^ (k + 1) * (∏ i ∈ Finset.range (k + 1), ((l : ℂ) + 1 + i)) *
        ∏ i ∈ Finset.range k, ((m : ℂ) + 2 * l + 2 + 2 * i))) •
      omegaD (diracDeltaPow m (2 * l + 2 * k + 2)) ∈
        radialDivOddPowD k (diracDeltaPow m (2 * l + 1)) :=
  smul_omegaD_mem_radialDivOddPowD_odd hm k l

/-- **[Bra24c, §18 (iii)]**: `r^{−2k−1}∂_r^{2ℓ+1}δ = −(m + 2ℓ)!/(m + 2ℓ + 2k + 1)! ∂_r^{2ℓ+2k+2}δ`. -/
theorem section_18_iii_radial {m : ℕ} (hm : 0 < m) (k l : ℕ) :
    -(((m + 2 * l).factorial : ℂ) / (m + 2 * l + 2 * k + 1).factorial) •
      radialSecondPowDelta m (l + k + 1) ∈ sRadialDivOddPow k (radialOddPowDelta m l) :=
  neg_smul_radialSecondPowDelta_mem_sRadialDivOddPow hm k l

/-- **[Bra24c, §18 (iv)]**: `r^{−2k}∂^{2ℓ+1}δ = (−1)ᵏ/(2ᵏ(ℓ + 1)⋯(ℓ + k)(m + 2ℓ + 2)⋯(m + 2ℓ + 2k))
∂^{2ℓ+2k+1}δ`. -/
theorem section_18_iv {m : ℕ} (hm : 0 < m) (k l : ℕ) :
    (((-1 : ℂ) ^ k) / (2 ^ k * (∏ i ∈ Finset.range k, ((l : ℂ) + 1 + i)) *
        ∏ i ∈ Finset.range k, ((m : ℂ) + 2 * l + 2 + 2 * i))) • diracDeltaPow m (2 * l + 2 * k + 1) ∈
      divNormSqPow k (diracDeltaPow m (2 * l + 1)) :=
  smul_diracDeltaPow_mem_divNormSqPow_odd hm k l

/-- **[Bra24c, §18 (iv)]**: `r^{−2k}∂_r^{2ℓ+1}δ = (m + 2ℓ)!/(m + 2ℓ + 2k)! ∂_r^{2ℓ+2k+1}δ`. -/
theorem section_18_iv_radial {m : ℕ} (hm : 0 < m) (k l : ℕ) :
    (((m + 2 * l).factorial : ℂ) / (m + 2 * l + 2 * k).factorial) • radialOddPowDelta m (l + k) ∈
      sDivNormSqPow k (radialOddPowDelta m l) :=
  smul_radialOddPowDelta_mem_sDivNormSqPow hm k l

/-! ### §19: the two fundamental sequences -/

/-- **[Bra24c, Definition 25, (16)]**: `⟨ω∂_r^{2k}δ, ωφ⟩ = ⟨−∂_r^{2k}δ, φ⟩`. -/
theorem equation_16 {m : ℕ} (k : ℕ) (φ : 𝓓(euclideanOpens m, ℝ)) :
    omegaD (radialSecondPowDelta m k) φ = -radialSecondPowDelta m k φ :=
  omegaD_apply _ φ

/-- **[Bra24c, Definition 26, (18)]**: `⟨∂_r^{2k+1}δ, ωφ⟩ = ⟨(ω∂_r^{2k+1})δ, φ⟩`. -/
theorem equation_18 {m : ℕ} (k : ℕ) (φ : 𝓓(euclideanOpens m, ℝ)) :
    radialOddPowDelta m k φ = omegaRadialOddPowDelta m k φ := by
  simp [radialOddPowDelta, omegaD]

/-- **[Bra24c, Definition 27, (19)]**: `⟨ω(ω∂_r^{2k})δ, φ⟩ = ⟨ω∂_r^{2k}δ, ωφ⟩`, so that
`ω(ω∂_r^{2k})δ = −∂_r^{2k}δ`. -/
theorem equation_19 {m : ℕ} (k : ℕ) :
    sOmega (omegaD (radialSecondPowDelta m k)) = -radialSecondPowDelta m k :=
  sOmega_omegaD _

/-- **[Bra24c, Definition 27, (20)]**: `ω(∂_r^{2k+1}δ) = (ω∂_r^{2k+1})δ`. -/
theorem equation_20 {m : ℕ} (k : ℕ) : sOmega (radialOddPowDelta m k) = omegaRadialOddPowDelta m k :=
  sOmega_radialOddPowDelta k

/-- **[Bra24c, Property 1]**: `∂_r(ω∂_r^{2k+1})δ = ω∂_r^{2k+2}δ`. -/
theorem property_1 {m : ℕ} (k : ℕ) :
    omegaD (radialSecondPowDelta m (k + 1)) ∈ radialDerivD (omegaRadialOddPowDelta m k) :=
  omegaD_radialSecondPowDelta_succ_mem_radialDerivD k

/-- **[Bra24c, Property 2]**: `r∂_r^{2k+1}δ = −(m + 2k)∂_r^{2k}δ`. -/
theorem property_2 {m : ℕ} (k : ℕ) :
    sRadialMul (radialOddPowDelta m k) = -((m : ℂ) + 2 * k) • radialSecondPowDelta m k :=
  sRadialMul_radialOddPowDelta k

/-- **[Bra24c, Property 2]**: `r(ω∂_r^{2k})δ = −(m + 2k − 1)(ω∂_r^{2k−1})δ`, at `k + 1`. -/
theorem property_2_omega {m : ℕ} (k : ℕ) :
    sRadialMul (omegaD (radialSecondPowDelta m (k + 1))) =
      -((m : ℂ) + 2 * k + 1) • omegaRadialOddPowDelta m k :=
  sRadialMul_omegaD_radialSecondPowDelta_succ k

/-- **[Bra24c, Property 2]**: `r(r⁻¹T) = T`: `r(r⁻¹∂_r^{2k}δ) = ∂_r^{2k}δ`,
`r(r⁻¹ω∂_r^{2k+1}δ) = ω∂_r^{2k+1}δ`. -/
theorem property_2_div {m : ℕ} {T : CliffordDist m} {S : CliffordSignum m}
    (h : S ∈ radialDivD T) : sRadialMul S = T :=
  sRadialMul_of_mem_radialDivD h

/-- **[Bra24c, Property 2]**: `∂_r∂_r^{2k+1}δ = ∂_r^{2k+2}δ`. -/
theorem property_2_radial {m : ℕ} (k : ℕ) :
    radialSecondPowDelta m (k + 1) ∈ sRadialDeriv (radialOddPowDelta m k) :=
  radialSecondPowDelta_succ_mem_sRadialDeriv k

/-- **[Bra24c, Property 2]**: `∂_r(ω∂_r^{2k})δ = (ω∂_r^{2k+1})δ`. -/
theorem property_2_radial_omega {m : ℕ} (k : ℕ) :
    omegaRadialOddPowDelta m k ∈ sRadialDeriv (omegaD (radialSecondPowDelta m k)) :=
  omegaRadialOddPowDelta_mem_sRadialDeriv k

/-! ### §20: composition of spherical operators -/

/-- **[Bra24c, §20 (i)]**: `r²(ω∂_r^{2k+1}δ) = (m + 2k − 1)(m + 2k)(ω∂_r^{2k−1})δ`, at `k + 1`. -/
theorem section_20_i {m : ℕ} (k : ℕ) :
    normSqMulD (omegaRadialOddPowDelta m (k + 1)) =
      (((m : ℂ) + 2 * k + 1) * ((m : ℂ) + 2 * k + 2)) • omegaRadialOddPowDelta m k :=
  normSqMulD_omegaRadialOddPowDelta_succ k

/-- **[Bra24c, §20 (i)]**: `r²∂_r^{2k}δ = (m + 2k − 2)(m + 2k − 1)∂_r^{2k−2}δ`, at `k + 1`. -/
theorem section_20_i_even {m : ℕ} (k : ℕ) :
    normSqMulD (radialSecondPowDelta m (k + 1)) =
      (((m : ℂ) + 2 * k) * ((m : ℂ) + 2 * k + 1)) • radialSecondPowDelta m k :=
  normSqMulD_radialSecondPowDelta_succ k

/-- **[Bra24c, §20 (i)]**: `r²` through the calculus rules, `r(rT) = r²T`. -/
theorem section_20_i_rules {m : ℕ} (T : CliffordDist m) :
    sRadialMul (radialMulD T) = normSqMulD T :=
  sRadialMul_radialMulD T

/-- **[Bra24c, §20 (ii)]**: `r∂_r(ω∂_r^{2k+1}δ) = E(ω∂_r^{2k+1}δ) = −(m + 2k + 1)ω∂_r^{2k+1}δ`. -/
theorem section_20_ii {m : ℕ} (k : ℕ) :
    eulerD (omegaRadialOddPowDelta m k) = -((m : ℂ) + 2 * k + 1) • omegaRadialOddPowDelta m k :=
  eulerD_omegaRadialOddPowDelta k

/-- **[Bra24c, §20 (ii)]**: `r∂_r(∂_r^{2k}δ) = −(m + 2k)∂_r^{2k}δ`. -/
theorem section_20_ii_even {m : ℕ} (k : ℕ) :
    eulerD (radialSecondPowDelta m k) = -((m : ℂ) + 2 * k) • radialSecondPowDelta m k :=
  eulerD_radialSecondPowDelta k

/-- **[Bra24c, §20 (iii)]**: `rω(ω∂_r^{2k+1}δ) = −r∂_r^{2k+1}δ = (m + 2k)∂_r^{2k}δ`, `xω∂_r^{2k+1}δ`. -/
theorem section_20_iii {m : ℕ} (k : ℕ) :
    vecMulD (omegaRadialOddPowDelta m k) = ((m : ℂ) + 2 * k) • radialSecondPowDelta m k :=
  vecMulD_omegaRadialOddPowDelta k

/-- **[Bra24c, §20 (iii)]**: `rω(∂_r^{2k}δ) = −(m + 2k − 1)ω∂_r^{2k−1}δ`, at `k + 1`. -/
theorem section_20_iii_even {m : ℕ} (k : ℕ) :
    vecMulD (radialSecondPowDelta m (k + 1)) = -((m : ℂ) + 2 * k + 1) • omegaRadialOddPowDelta m k :=
  vecMulD_radialSecondPowDelta_succ k

/-- **[Bra24c, §20 (iv)]**: `∂_r²(ω∂_r^{2k+1}δ) = ω∂_r^{2k+3}δ`. -/
theorem section_20_iv {m : ℕ} (k : ℕ) :
    omegaRadialOddPowDelta m (k + 1) ∈ radialSecondD (omegaRadialOddPowDelta m k) :=
  omegaRadialOddPowDelta_succ_mem_radialSecondD k

/-- **[Bra24c, §20 (iv)]**: `∂_r²(∂_r^{2k}δ) = ∂_r^{2k+2}δ`. -/
theorem section_20_iv_even {m : ℕ} (k : ℕ) :
    radialSecondPowDelta m (k + 1) ∈ radialSecondD (radialSecondPowDelta m k) :=
  radialSecondPowDelta_succ_mem k

/-- **[Bra24c, §20 (v)]**: `ω∂_r(ω∂_r^{2k+1}δ) = −∂_r^{2k+2}δ`. -/
theorem section_20_v {m : ℕ} (k : ℕ) :
    -radialSecondPowDelta m (k + 1) ∈ radialDiracD (omegaRadialOddPowDelta m k) :=
  neg_radialSecondPowDelta_succ_mem_radialDiracD k

/-- **[Bra24c, §20 (v)]**: `ω∂_r(∂_r^{2k}δ) = ω∂_r^{2k+1}δ`. -/
theorem section_20_v_even {m : ℕ} (k : ℕ) :
    omegaRadialOddPowDelta m k ∈ radialDiracD (radialSecondPowDelta m k) :=
  omegaRadialOddPowDelta_mem_radialDiracD k

/-- **[Bra24c, §20 (vi)]**: `ω² = −1`. -/
theorem section_20_vi {m : ℕ} (T : CliffordDist m) : sOmega (omegaD T) = -T :=
  sOmega_omegaD T

/-! ### §21: two families of specific distributions -/

/-- **[Bra24c, Definition 28]**: `⟨T_λ, φ⟩ = a_m⟨Fp r₊^{λ+m−1}, Σ⁰[φ]⟩`. -/
theorem definition_28 {m : ℕ} (s : ℂ) (φ : 𝓓(euclideanOpens m, ℝ)) :
    distT m s φ =
      finitePartComplex (s + m - 1) (sphereIntegralRadial m φ) • (1 : ComplexClifford m) :=
  distT_apply s φ

/-- **[Bra24c, Definition 28]**: `⟨U_λ, φ⟩ = a_m⟨Fp r₊^{λ+m−1}, Σ¹[φ]⟩`. -/
theorem definition_28_U {m : ℕ} (s : ℂ) (φ : 𝓓(euclideanOpens m, ℝ)) :
    distU m s φ =
      ∑ j, finitePartComplex (s + m - 1) (sphereIntegralRadialCoord m j φ) • cliffordE j :=
  distU_apply s φ


/-- **[Bra24c, Definition 29, (23)]**: for `−n − 1 < μ < −n`, `⟨Fp x₊^μ, φ⟩ = lim_{ε→0+}(∫_ε^∞ x^μφ
+ Σ_{j<n} φ^{(j)}(0)/j! ε^{μ+j+1}/(μ + j + 1))`, for real `μ`. -/
theorem equation_23 {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) {n : ℕ} {μ : ℝ}
    (h1 : -(n : ℝ) - 1 < μ) (h2 : μ < -(n : ℝ)) : finitePartComplex μ g =
    ((finitePartPow μ g : ℝ) : ℂ) ∧ Tendsto
    (fun ε : ℝ => (∫ x in Ioi ε, x ^ μ * g x) + ∑ j ∈ Finset.range n, iteratedDeriv j g 0 /
    (j.factorial : ℝ) * (ε ^ (μ + j + 1) / (μ + j + 1))) (𝓝[>] 0) (𝓝 (finitePartPow μ g)) :=
  finitePartComplex_ofReal_eq_tendsto hg hc h1 h2

/-- **[Bra24c, §21]**: at `μ = −n` the monomial pseudofunction `Fp x₊^{−n}`. -/
theorem section_21_pseudofunction {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) {n :
    ℕ} (hn : 1 ≤ n)
    : finitePartComplex (-(n : ℂ)) g = ((pseudofunction n g : ℝ) : ℂ) ∧ Tendsto
    (fun ε : ℝ => (∫ x in Ioi ε, x ^ (-(n : ℝ)) * g x) + ∑ j ∈ Finset.range (n - 1), iteratedDeriv j
    g 0 / (j.factorial : ℝ) * (ε ^ ((j : ℝ) - n + 1) / ((j : ℝ) - n + 1)) + iteratedDeriv (n - 1) g
    0 / ((n - 1).factorial : ℝ) * Real.log ε) (𝓝[>] 0) (𝓝 (pseudofunction n g)) :=
  pseudofunction_tendsto hg hc hn

/-- **[Bra24c, §21]**: the singular points `λ = −m − 2ℓ − 1` of `T_λ` are removable, since `Σ⁰[φ]`
has vanishing odd derivatives at `0`. -/
theorem section_21_removable_T {m : ℕ} {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hcs : HasCompactSupport φ) (l : ℕ) : ContinuousAt (fun s => radialFamilyT m s φ)
    (-(m : ℂ) - 2 * l - 1) :=
  continuousAt_radialFamilyT_removable hφ hcs l

/-- **[Bra24c, §21]**: the limit at `λ = −m − 2ℓ − 1` is precisely `a_m⟨Fp r₊^{−2ℓ−2}, Σ⁰[φ]⟩`, the
monomial pseudofunction. -/
theorem section_21_removable_T_eq {m : ℕ} {φ : EuclideanPoint m → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) (l : ℕ) : radialFamilyT m
    (-(m : ℂ) - 2 * l - 1) φ = pseudofunction (2 * l + 2) (sphereIntegralRadial m φ) :=
  radialFamilyT_removable_eq hφ hcs l

/-- **[Bra24c, §21]**: the singular points `λ = −m − 2ℓ` of `U_λ` are removable. -/
theorem section_21_removable_U {m : ℕ} {φ : EuclideanPoint m → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) (j : Fin m) (l : ℕ) : ContinuousAt
    (fun s => radialFamilyU m j s φ) (-(m : ℂ) - 2 * l) :=
  continuousAt_radialFamilyU_removable hφ hcs j l

/-- **[Bra24c, §21]**: the limit at `λ = −m − 2ℓ` is `a_m⟨Fp r₊^{−2ℓ−1}, Σ¹[φ]⟩`. -/
theorem section_21_removable_U_eq {m : ℕ} {φ : EuclideanPoint m → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) (j : Fin m) (l : ℕ) : radialFamilyU m j
    (-(m : ℂ) - 2 * l) φ = pseudofunction (2 * l + 1) (sphereIntegralRadialCoord m j φ) :=
  radialFamilyU_removable_eq hφ hcs j l

/-- **[Bra24c, §21]**: `T_λ` is radial. -/
theorem section_21_radial {m : ℕ} (s : ℂ) : IsRadialD (distT m s) :=
  isRadialD_distT s

/-- **[Bra24c, §21]**: `ˢU_λ` is signum-radial. -/
theorem section_21_signum_radial {m : ℕ} (s : ℂ) : IsSignumRadial (signumU m s) :=
  isSignumRadial_signumU s

/-- **[Bra24c, (24)]**: `xT_λ = U_{λ+1}`. -/
theorem equation_24 {m : ℕ} (s : ℂ) : vecMulD (distT m s) = distU m (s + 1) :=
  vecMulD_distT s

/-- **[Bra24c, (24)]**: `xU_λ = −T_{λ+1}`. -/
theorem equation_24_U {m : ℕ} (s : ℂ) : vecMulD (distU m s) = -distT m (s + 1) :=
  vecMulD_distU s


/-- **[Bra24c, §21]**: `rT_λ = ˢT_{λ+1}`. -/
theorem section_21_r_T {m : ℕ} (s : ℂ) : radialMulD (distT m s) = signumT m (s + 1) :=
  radialMulD_distT s

/-- **[Bra24c, §21]**: `rˢU_λ = U_{λ+1}`. -/
theorem section_21_r_sU {m : ℕ} (s : ℂ) : sRadialMul (signumU m s) = distU m
    (s + 1) :=
  sRadialMul_signumU s

/-- **[Bra24c, §21]**: `xˢU_λ = −ˢT_{λ+1}`. -/
theorem section_21_x_sU {m : ℕ} (s : ℂ) : sVecMul (signumU m s) = -signumT m (s + 1) :=
  sVecMul_signumU s

/-- **[Bra24c, §21]**: `rˢT_λ = T_{λ+1}`. -/
theorem section_21_r_sT {m : ℕ} (s : ℂ) : sRadialMul (signumT m s) = distT m
    (s + 1) :=
  sRadialMul_signumT s

/-- **[Bra24c, §21]**: `rU_λ = ˢU_{λ+1}`. -/
theorem section_21_r_U {m : ℕ} (s : ℂ) : radialMulD (distU m s) = signumU m (s + 1) :=
  radialMulD_distU s

/-- **[Bra24c, §21]**: `xˢT_λ = ˢU_{λ+1}`. -/
theorem section_21_x_sT {m : ℕ} (s : ℂ) : sVecMul (signumT m s) = signumU m (s + 1) :=
  sVecMul_signumT s

/-- **[Bra24c, §21]**: `r²ˢT_λ = ˢT_{λ+2}`, `r²ˢU_λ = ˢU_{λ+2}`. -/
theorem section_21_r_sq_signum {m : ℕ} (s : ℂ) : sNormSqMul (signumT m s) = signumT
    m (s + 2) ∧ sNormSqMul (signumU m s) = signumU m (s + 2) :=
  sNormSqMul_signumT_signumU s

/-- **[Bra24c, §21]**: `C(m, ℓ) = 2ˡℓ!m(m + 2)⋯(m + 2ℓ)`. -/
theorem section_21_C {m : ℕ} (hm : 0 < m) (l : ℕ) : cmlCoeff m l = 2 ^ l * l.factorial * ∏ i ∈
    Finset.range (l + 1), ((m : ℝ) + 2 * i) :=
  cmlCoeff_eq_prod hm l

/-- **[Bra24c, (25)]**: `∂T_λ = λU_{λ−1}`, `λ ≠ −m, −m − 2, …`. -/
theorem equation_25 {m : ℕ} {s : ℂ} (hs : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l) : diracD (distT m s) = s •
    distU m (s - 1) :=
  diracD_distT hs

/-- **[Bra24c, (26)]**: `∂U_λ = −(λ + m − 1)T_{λ−1}`, `λ ≠ −m + 1, −m − 1, …`. -/
theorem equation_26 {m : ℕ} {s : ℂ} (hs : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l + 1) : diracD (distU m s) =
    -(s + m - 1) • distT m (s - 1) :=
  diracD_distU hs

/-- **[Bra24c, (27)]**: `∂T_{−m−2ℓ} = −(m + 2ℓ)U_{−m−2ℓ−1} + (−1)^{ℓ+1}a_m/C(m, ℓ) ∂^{2ℓ+1}δ`. -/
theorem equation_27 {m : ℕ} (hm : 0 < m) (l : ℕ) : diracD (distT m (-(m : ℂ) - 2 * l)) =
    -((m : ℂ) + 2 * l) • distU m (-(m : ℂ) - 2 * l - 1) +
    (((-1) ^ (l + 1) * sphereArea m / cmlCoeff m l : ℝ) : ℂ) • diracDeltaPow m (2 * l + 1) :=
  diracD_distT_exceptional hm l

/-- **[Bra24c, (28)]** at `ℓ + 1`: `∂U_{−m−2ℓ−1} = (2ℓ + 2)T_{−m−2ℓ−2} + (−1)^ℓ(m + 2ℓ + 2)a_m/C(m,
ℓ + 1) ∂^{2ℓ+2}δ`. -/
theorem equation_28 {m : ℕ} (hm : 0 < m) (l : ℕ) : diracD (distU m (-(m : ℂ) - 2 * l - 1)) =
    (2 * (l : ℂ) + 2) • distT m (-(m : ℂ) - 2 * l - 2) +
    (((-1) ^ l * (m + 2 * l + 2) * sphereArea m / cmlCoeff m (l + 1) : ℝ) : ℂ) • diracDeltaPow m
    (2 * l + 2) :=
  diracD_distU_exceptional hm l

/-- **[Bra24c, (29)]**: `∂T_{−m} = −mU_{−m−1} − (1/m)a_m∂δ`. -/
theorem equation_29 {m : ℕ} (hm : 0 < m) : diracD (distT m (-(m : ℂ))) = -(m : ℂ) • distU m
    (-(m : ℂ) - 1) - ((1 / m * sphereArea m : ℝ) : ℂ) • diracDeltaPow m 1 :=
  diracD_distT_neg hm

/-- **[Bra24c, (30)]**: `∂U_{−m+1} = −a_mδ`, (28) at `ℓ = 0`: `−(1/a_m)U_{−m+1}` is the fundamental
solution of `∂`. -/
theorem equation_30 {m : ℕ} : diracD (distU m (1 - m)) = -((sphereArea m : ℝ) : ℂ) • deltaD m :=
  diracD_distU_one_sub

/-- **[Bra24c, §21]**: `DˢU_λ = −λˢT_{λ−1}`, `λ ≠ −m, −m − 2, …`. -/
theorem section_21_D_sU {m : ℕ} {s : ℂ} (hs : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l) : sDirac
    (signumU m s) = -s • signumT m (s - 1) :=
  sDirac_signumU hs

/-- **[Bra24c, §21]**: `DˢT_λ = (λ + m − 1)ˢU_{λ−1}`, `λ ≠ −m + 1, −m − 1, …`. -/
theorem section_21_D_sT {m : ℕ} {s : ℂ} (hs : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l + 1) : sDirac
    (signumT m s) = (s + m - 1) • signumU m (s - 1) :=
  sDirac_signumT hs

/-- **[Bra24c, §21]**: `DˢU_{−m−2ℓ} = (m + 2ℓ)ˢT_{−m−2ℓ−1} + (−1)^{ℓ+1}a_m/C(m, ℓ) ω∂^{2ℓ+1}δ`; at
`ℓ = 0`, `DˢU_{−m} = mˢT_{−m−1} − (1/m)a_mω∂δ`. -/
theorem section_21_D_sU_exceptional {m : ℕ} (hm : 0 < m) (l : ℕ) : sDirac
    (signumU m (-(m : ℂ) - 2 * l)) = ((m : ℂ) + 2 * l) • signumT m (-(m : ℂ) - 2 * l - 1) +
    (((-1) ^ (l + 1) * sphereArea m / cmlCoeff m l : ℝ) : ℂ) • omegaD
    (diracDeltaPow m (2 * l + 1)) :=
  sDirac_signumU_exceptional hm l

/-- **[Bra24c, §21]** at `ℓ + 1`: `DˢT_{−m−2ℓ−1} = −(2ℓ + 2)ˢU_{−m−2ℓ−2} + (−1)^{ℓ+1}(m + 2ℓ +
2)a_m/C(m, ℓ + 1) ω∂^{2ℓ+2}δ`. -/
theorem section_21_D_sT_exceptional {m : ℕ} (hm : 0 < m) (l : ℕ) : sDirac
    (signumT m (-(m : ℂ) - 2 * l - 1)) = -(2 * (l : ℂ) + 2) • signumU m (-(m : ℂ) - 2 * l - 2) +
    (((-1) ^ (l + 1) * (m + 2 * l + 2) * sphereArea m / cmlCoeff m (l + 1) : ℝ) : ℂ) • omegaD
    (diracDeltaPow m (2 * l + 2)) :=
  sDirac_signumT_exceptional hm l

/-- **[Bra24c, §21]**: `DˢT_{−m+1} = a_mωδ`. -/
theorem section_21_D_sT_one_sub {m : ℕ} : sDirac (signumT m (1 - m)) =
    ((sphereArea m : ℝ) : ℂ) • omegaD (deltaD m) :=
  sDirac_signumT_one_sub

/-- **[Bra24c, (31)]**: `ΔT_λ = λ(λ + m − 2)T_{λ−2}`, `λ ≠ −m + 2, −m, …`. -/
theorem equation_31 {m : ℕ} {s : ℂ} (hs : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l + 2) : lapD (distT m s) =
    (s * (s + m - 2)) • distT m (s - 2) :=
  lapD_distT hs

/-- **[Bra24c, (32)]**: `ΔU_λ = (λ − 1)(λ + m − 1)U_{λ−2}`, `λ ≠ −m + 1, −m − 1, …`. -/
theorem equation_32 {m : ℕ} {s : ℂ} (hs : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l + 1) : lapD (distU m s) =
    ((s - 1) * (s + m - 1)) • distU m (s - 2) :=
  lapD_distU hs

/-- **[Bra24c, (33)]**: `ΔT_{−m−2ℓ} = (m + 2ℓ)(2ℓ + 2)T_{−m−2ℓ−2} + (−1)^ℓa_m(m + 4ℓ + 2)(m + 2ℓ +
2)/C(m, ℓ + 1) ∂^{2ℓ+2}δ`. -/
theorem equation_33 {m : ℕ} (hm : 0 < m) (l : ℕ) : lapD (distT m (-(m : ℂ) - 2 * l)) =
    (((m : ℂ) + 2 * l) * (2 * l + 2)) • distT m (-(m : ℂ) - 2 * l - 2) +
    (((-1) ^ l * sphereArea m * ((m + 4 * l + 2) * (m + 2 * l + 2)) / cmlCoeff m (l + 1) : ℝ) : ℂ) •
    diracDeltaPow m (2 * l + 2) :=
  lapD_distT_exceptional hm l

/-- **[Bra24c, (34)]** at `ℓ + 1`: `ΔU_{−m−2ℓ−1} = (m + 2ℓ + 2)(2ℓ + 2)U_{−m−2ℓ−3} + (−1)^{ℓ+1}a_m(m
+ 4ℓ + 4)/C(m, ℓ + 1) ∂^{2ℓ+3}δ`. -/
theorem equation_34 {m : ℕ} (hm : 0 < m) (l : ℕ) : lapD (distU m (-(m : ℂ) - 2 * l - 1)) =
    (((m : ℂ) + 2 * l + 2) * (2 * l + 2)) • distU m (-(m : ℂ) - 2 * l - 3) +
    (((-1) ^ (l + 1) * sphereArea m * (m + 4 * l + 4) / cmlCoeff m (l + 1) : ℝ) : ℂ) • diracDeltaPow
    m (2 * l + 3) :=
  lapD_distU_exceptional hm l

/-- **[Bra24c, (35)]**: `ΔT_{−m} = 2mT_{−m−2} + (m + 2)/(2m) a_m∂²δ`. -/
theorem equation_35 {m : ℕ} (hm : 0 < m) : lapD (distT m (-(m : ℂ))) = (2 * (m : ℂ)) • distT m
    (-(m : ℂ) - 2) + (((m + 2) / (2 * m) * sphereArea m : ℝ) : ℂ) • diracDeltaPow m 2 :=
  lapD_distT_neg hm

/-- **[Bra24c, (36)]**: `ΔU_{−m+1} = a_m∂δ`. -/
theorem equation_36 {m : ℕ} : lapD (distU m (1 - m)) = ((sphereArea m : ℝ) : ℂ) • diracDeltaPow m
    1 :=
  lapD_distU_one_sub

/-- **[Bra24c, (37)]**: `ΔT_{−m+2} = −(m − 2)a_mδ`: `−(1/(m − 2))(1/a_m)T_{−m+2}` is the fundamental
solution of `Δ`. -/
theorem equation_37 {m : ℕ} : lapD (distT m (2 - m)) = (-((m : ℂ) - 2) * ((sphereArea m : ℝ) : ℂ)) •
    deltaD m :=
  lapD_distT_two_sub

/-- **[Bra24c, (42)]**: `ZˢU_λ = λ(λ + m − 2)ˢU_{λ−2}`. -/
theorem equation_42 {m : ℕ} {s : ℂ} (hs : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l + 2) : sLap (signumU m s) =
    (s * (s + m - 2)) • signumU m (s - 2) :=
  sLap_signumU hs

/-- **[Bra24c, (43)]**: `ZˢT_λ = (λ − 1)(λ + m − 1)ˢT_{λ−2}`. -/
theorem equation_43 {m : ℕ} {s : ℂ} (hs : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l + 1) : sLap (signumT m s) =
    ((s - 1) * (s + m - 1)) • signumT m (s - 2) :=
  sLap_signumT hs

/-- **[Bra24c, (44)]**: `ZˢU_{−m−2ℓ} = (m + 2ℓ)(2ℓ + 2)ˢU_{−m−2ℓ−2} + (−1)^ℓa_m(m + 4ℓ + 2)(m + 2ℓ +
2)/C(m, ℓ + 1) ω∂^{2ℓ+2}δ`. -/
theorem equation_44 {m : ℕ} (hm : 0 < m) (l : ℕ) : sLap (signumU m (-(m : ℂ) - 2 * l)) =
    (((m : ℂ) + 2 * l) * (2 * l + 2)) • signumU m (-(m : ℂ) - 2 * l - 2) +
    (((-1) ^ l * sphereArea m * ((m + 4 * l + 2) * (m + 2 * l + 2)) / cmlCoeff m (l + 1) : ℝ) : ℂ) •
    omegaD (diracDeltaPow m (2 * l + 2)) :=
  sLap_signumU_exceptional hm l

/-- **[Bra24c, (45)]** at `ℓ + 1`: `ZˢT_{−m−2ℓ−1} = (m + 2ℓ + 2)(2ℓ + 2)ˢT_{−m−2ℓ−3} +
(−1)^{ℓ+2}a_m(m + 4ℓ + 4)/C(m, ℓ + 1) ω∂^{2ℓ+3}δ`. -/
theorem equation_45 {m : ℕ} (hm : 0 < m) (l : ℕ) : sLap (signumT m (-(m : ℂ) - 2 * l - 1)) =
    (((m : ℂ) + 2 * l + 2) * (2 * l + 2)) • signumT m (-(m : ℂ) - 2 * l - 3) +
    (((-1) ^ (l + 2) * sphereArea m * (m + 4 * l + 4) / cmlCoeff m (l + 1) : ℝ) : ℂ) • omegaD
    (diracDeltaPow m (2 * l + 3)) :=
  sLap_signumT_exceptional hm l

/-- **[Bra24c, (46)]**: `ZˢU_{−m} = 2mˢU_{−m−2} + (m + 2)/(2m) a_mω∂²δ`. -/
theorem equation_46 {m : ℕ} (hm : 0 < m) : sLap (signumU m (-(m : ℂ))) = (2 * (m : ℂ)) • signumU m
    (-(m : ℂ) - 2) + (((m + 2) / (2 * m) * sphereArea m : ℝ) : ℂ) • omegaD (diracDeltaPow m 2) :=
  sLap_signumU_neg hm

/-- **[Bra24c, (47)]**: `ZˢT_{−m+1} = a_m∂_rδ = −a_mω∂δ`. -/
theorem equation_47 {m : ℕ} : sLap (signumT m (1 - m)) = -((sphereArea m : ℝ) : ℂ) • omegaD
    (diracDeltaPow m 1) :=
  sLap_signumT_one_sub

/-- **[Bra24c, (48)]**: `ZˢU_{−m+2} = −(m − 2)a_mωδ`. -/
theorem equation_48 {m : ℕ} : sLap (signumU m (2 - m)) = (-((m : ℂ) - 2) * ((sphereArea m : ℝ) : ℂ))
    • omegaD (deltaD m) :=
  sLap_signumU_two_sub


/-- **[Bra24c, §21]**: `T₀ = 1`. -/
theorem section_21_T_zero {m : ℕ} (hm : 0 < m) : distT m 0 = oneD m :=
  distT_zero_eq_oneD hm

/-- **[Bra24c, §21]**: `T_λ^∨ = ˢU_λ`. -/
theorem section_21_vee_T {m : ℕ} (s : ℂ) : vee (distT m s) = signumU m s :=
  vee_distT s

/-- **[Bra24c, §21]**: `U_λ^∨ = −ˢT_λ`. -/
theorem section_21_vee_U {m : ℕ} (s : ℂ) : vee (distU m s) = -signumT m s :=
  vee_distU s

/-- **[Bra24c, §21]**: `ˢU_λ^∧ = T_λ`. -/
theorem section_21_wedge_sU {m : ℕ} (s : ℂ) : wedge (signumU m s) = distT m s :=
  wedge_signumU s

/-- **[Bra24c, §21]**: `ˢT_λ^∧ = −U_λ`. -/
theorem section_21_wedge_sT {m : ℕ} (s : ℂ) : wedge (signumT m s) = -distU m s :=
  wedge_signumT s

/-- **[Bra24c, §21]**: `⟨ˢT_λ, ωφ⟩ = a_m⟨Fp r₊^{λ+m−1}, Σ¹[φ]⟩`. -/
theorem section_21_signumT {m : ℕ} (s : ℂ) (φ : 𝓓(euclideanOpens m, ℝ)) :
    signumT m s φ = ∑ j, radialFamilyU m j s φ • cliffordE j :=
  signumT_apply s φ

/-- **[Bra24c, §21]**: `⟨ˢU_λ, ωφ⟩ = −a_m⟨Fp r₊^{λ+m−1}, Σ⁰[φ]⟩`. -/
theorem section_21_signumU {m : ℕ} (s : ℂ) (φ : 𝓓(euclideanOpens m, ℝ)) :
    signumU m s φ = -(radialFamilyT m s φ • (1 : ComplexClifford m)) :=
  signumU_apply s φ

/-- **[Bra24c, §21]**: `r²T_λ = T_{λ+2}`, so `T_{2ℓ} = r^{2ℓ}`. -/
theorem section_21_r_sq_T {m : ℕ} (s : ℂ) : normSqMulD (distT m s) = distT m (s + 2) :=
  normSqMulD_distT s

/-- **[Bra24c, §21]**: `r²U_λ = U_{λ+2}`, so `U_{2ℓ} = ωr^{2ℓ}`. -/
theorem section_21_r_sq_U {m : ℕ} (s : ℂ) : normSqMulD (distU m s) = distU m (s + 2) :=
  normSqMulD_distU s

/-- **[Bra24c, (38)]**: `∂^{2ℓ}E_{2ℓ} = δ` with `E_{2ℓ} = T_{−m+2ℓ}/(2^{ℓ−1}(ℓ − 1)!(m − 2)⋯(m − 2ℓ)a_m)`,
at `ℓ + 1`, whenever `(m − 2)⋯(m − 2ℓ) ≠ 0`. -/
theorem equation_38 {m : ℕ} (hm : 0 < m) {l : ℕ}
    (h : ∏ i ∈ Finset.range (l + 1), ((m : ℂ) - 2 * (i + 1)) ≠ 0) :
    diracD^[2 * (l + 1)] (fundEvenD m l) = deltaD m :=
  diracD_iterate_fundEvenD hm h

/-- **[Bra24c, (38)]**: `E_{2ℓ} = (1/2^{2ℓ})(1/(ℓ − 1)!) Γ(m/2 − ℓ)/π^{m/2} T_{−m+2ℓ}`, at `ℓ + 1`. -/
theorem equation_38_gamma {m : ℕ} (hm : 0 < m) {l : ℕ}
    (h : ∏ i ∈ Finset.range (l + 1), ((m : ℂ) - 2 * (i + 1)) ≠ 0) :
    (fundEvenCoeff m l)⁻¹ = ((Real.Gamma ((m : ℝ) / 2 - (l + 1)) /
      (2 ^ (2 * (l + 1)) * l.factorial * Real.pi ^ ((m : ℝ) / 2)) : ℝ) : ℂ) :=
  fundEvenCoeff_inv_eq_gamma hm h

/-- **[Bra24c, (39)]**: `∂^{2ℓ+1}E_{2ℓ+1} = δ` with `E_{2ℓ+1} = −U_{−m+2ℓ+1}/(2ˡℓ!(m − 2)⋯(m − 2ℓ)a_m)`,
whenever `(m − 2)⋯(m − 2ℓ) ≠ 0`. -/
theorem equation_39 {m : ℕ} (hm : 0 < m) {l : ℕ}
    (h : ∏ i ∈ Finset.range l, ((m : ℂ) - 2 * (i + 1)) ≠ 0) :
    diracD^[2 * l + 1] (fundOddD m l) = deltaD m :=
  diracD_iterate_fundOddD hm h

/-- **[Bra24c, (39)]**: `E_{2ℓ+1} = −(1/2^{2ℓ+1})(1/ℓ!) Γ(m/2 − ℓ)/π^{m/2} U_{−m+2ℓ+1}`. -/
theorem equation_39_gamma {m : ℕ} (hm : 0 < m) {l : ℕ}
    (h : ∏ i ∈ Finset.range l, ((m : ℂ) - 2 * (i + 1)) ≠ 0) :
    (fundOddCoeff m l)⁻¹ = ((Real.Gamma ((m : ℝ) / 2 - l) /
      (2 ^ (2 * l + 1) * l.factorial * Real.pi ^ ((m : ℝ) / 2)) : ℝ) : ℂ) :=
  fundOddCoeff_inv_eq_gamma hm h

/-- **[Bra24c, §21]**: for odd `m`, (38) and (39) hold for every `ℓ`: the constants do not vanish. -/
theorem section_21_odd {m : ℕ} (hm : Odd m) (n : ℕ) :
    ∏ i ∈ Finset.range n, ((m : ℂ) - 2 * (i + 1)) ≠ 0 :=
  prod_sub_two_mul_ne_zero_of_odd hm n

/-- **[Bra24c, §21]**: for even `m`, (38) and (39) hold as long as `ℓ < m/2`. -/
theorem section_21_even {m n : ℕ} (hn : 2 * n < m) :
    ∏ i ∈ Finset.range n, ((m : ℂ) - 2 * (i + 1)) ≠ 0 :=
  prod_sub_two_mul_ne_zero_of_lt hn

/-- **[Bra24c, §21]**: the recurrence `p_{2k} = p_{2k−1}/(2k)`, `q_{2k} = (q_{2k−1} − p_{2k−1}/(2k))/(2k)`,
at `k + 1`. -/
theorem section_21_recurrence_even (m k : ℕ) :
    pEven m (k + 1) = pOdd m k / (2 * (k + 1 : ℕ)) ∧
      qEven m (k + 1) = (qOdd m k - pOdd m k / (2 * (k + 1 : ℕ))) / (2 * (k + 1 : ℕ)) :=
  pEven_qEven_succ m k

/-- **[Bra24c, §21]**: the recurrence `p_{2k+1} = −p_{2k}/(2π)`,
`q_{2k+1} = −(q_{2k} − p_{2k}/(m + 2k))/(2π)`. -/
theorem section_21_recurrence_odd (m k : ℕ) :
    pOdd m k = -(1 / (2 * π)) * pEven m k ∧
      qOdd m k = -(1 / (2 * π)) * (qEven m k - pEven m k / ((m : ℂ) + 2 * k)) :=
  pOdd_qOdd m k

/-- **[Bra24c, §21]**: the initial values `p₀ = −1/(2^{m−1}π^m)`, `q₀ = 0`. -/
theorem section_21_initial (m : ℕ) :
    pEven m 0 = -1 / (2 ^ (m - 1) * (π : ℂ) ^ m) ∧ qEven m 0 = 0 :=
  pEven_zero_qEven_zero m

/-! ### §22: negative integer powers of the Dirac operator -/

/-- **[Bra24c, §22]**: the `T`-operator `T(φ)(x) = ∫E₁(x − y)φ(y) dy`, `E₁ = −(1/a_m)x/r^m`, is an
inverse of `∂`: `∂(E₁ ⋆ φ) = φ`, for `φ` of class `C¹` with compact support. -/
theorem section_22 {n : ℕ} {g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hg : CliffordContDiffOn 1 g univ) (hgs : HasCompactSupport g) :
    CliffordContDiffOn 1 (fun x => (euclideanCliffordCoordinateEquiv (n + 1)).symm
        (∫ t, cliffordCoordinates (fun t => fundamentalSolution (n + 1) t * g (x - t)) t)) univ ∧
      ∀ x, smoothDirac (fun x => (euclideanCliffordCoordinateEquiv (n + 1)).symm
        (∫ t, cliffordCoordinates (fun t => fundamentalSolution (n + 1) t * g (x - t)) t)) x =
          g x :=
  smoothDirac_teodorescu hg hgs

/-- **[Bra24c, Definition 30]**: `⟨∂^{−1}δ, φ⟩ = −⟨δ, E₁ ⋆ φ⟩ = −∫E₁(−y)φ(y) dy = ∫E₁(y)φ(y) dy`,
in each component `E₁ⱼ(y) = −(1/a_m)yⱼ/|y|^m`: `∂^{−1}δ` is the regular distribution `E₁`. -/
theorem definition_30 {m : ℕ} (j : Fin m) (φ : EuclideanPoint m → ℝ) :
    -(∫ y, -(1 / sphereArea m) * ((0 - y) j / euclideanNorm (0 - y) ^ m) * φ y) =
      ∫ y, -(1 / sphereArea m) * (y j / euclideanNorm y ^ m) * φ y :=
  neg_integral_fundamentalSolution_comp_neg j φ

/-- **[Bra24c, Definition 30]**: the regular distribution `E₁ = −(1/a_m)U_{−m+1}`, componentwise
`⟨E₁ⱼ, φ⟩ = −(1/a_m)∫yⱼ/|y|^m φ(y) dy`. -/
theorem definition_30_regular {m : ℕ} (hm : 0 < m) (j : Fin m) (φ : 𝓓(euclideanOpens m, ℝ)) :
    fundamentalSolutionCompD m j φ =
      ((∫ y, -(1 / sphereArea m) * (y j / euclideanNorm y ^ m) * φ y : ℝ) : ℂ) •
        (1 : ComplexClifford m) :=
  fundamentalSolutionCompD_apply hm j φ

/-- **[Bra24c, Definition 31]**: `∂(∂^{−1}δ) = ∂E₁ = δ`. -/
theorem definition_31 {m : ℕ} (hm : 0 < m) : diracD (fundamentalSolutionD m) = deltaD m :=
  diracD_fundamentalSolutionD hm

/-- **[Bra24c, Definition 32]**: `D^{−1}(ωδ) = ωE₁ = (1/a_m)ˢT_{−m+1}`. -/
theorem definition_32 {m : ℕ} :
    omegaD (fundamentalSolutionD m) = ((1 / sphereArea m : ℝ) : ℂ) • signumT m (1 - m) := by
  rw [fundamentalSolutionD, omegaD, map_smul, vee_distU, smul_neg, neg_smul, neg_neg]

/-- **[Bra24c, Definition 32]** and the diagram of §22: `Dⁿ(ωT) = ω∂ⁿT`, so that `Dⁿ(ωEₙ) = ωδ` with
`∂ⁿEₙ = δ`. -/
theorem definition_32_diagram {m : ℕ} (n : ℕ) (T : CliffordDist m) :
    sDirac^[n] (omegaD T) = omegaD (diracD^[n] T) :=
  sDirac_iterate_omegaD n T

/-- **[Bra24c, Definition 33], p. 5318**: `∂(∂⁻¹φ) = ∂(E₁ ⋆ φ) = φ` for `φ` of class `C¹` with
compact support, `E₁ ⋆ φ` the classical convolution with `E₁ = −(1/a_m)x/r^m`. -/
theorem definition_33 {n : ℕ} {g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hg : CliffordContDiffOn 1 g univ) (hgs : HasCompactSupport g) :
    ∀ x, smoothDirac (fun x => (euclideanCliffordCoordinateEquiv (n + 1)).symm
        (∫ t, cliffordCoordinates (fun t => fundamentalSolution (n + 1) t * g (x - t)) t)) x =
      g x :=
  (smoothDirac_teodorescu hg hgs).2

/-- **[Bra24c, Definition 34], `n = 2ℓ`** (odd `m`, or `2ℓ < m`): `∂^{2ℓ}(E_{2ℓ} ∗ T) = T` whenever the convolution
`W = E_{2ℓ} ∗ T` is genuine (`F[W] = F[E_{2ℓ}]·F[T]`), `∂^{2ℓ} = (−Δ)^ℓ`,
`E_{2ℓ} = Γ(m/2 − ℓ)/(2^{2ℓ}π^{m/2+ℓ}) T*_{−m+2ℓ}`. -/
theorem definition_34 {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] {l : ℕ}
    (hl : Odd (finrank ℝ V) ∨ 2 * l < finrank ℝ V) {T W : 𝓢'(V, ℂ)}
    (h : IsTemperedConvolution ((Complex.Gamma ((finrank ℝ V : ℂ) / 2 - l) *
      ((2 : ℂ) ^ (2 * l) * (π : ℂ) ^ ((finrank ℝ V : ℂ) / 2 + l))⁻¹) •
        tStar V (-(finrank ℝ V : ℂ) + 2 * l)) T W) :
    (fun S : 𝓢'(V, ℂ) => -Δ S)^[l] W = T :=
  negLaplacian_iterate_eq_of_isTemperedConvolution_fundamental hl h

/-- **[Bra24c, Definition 34], `n = 2ℓ + 1`**: `∂^{2ℓ+1}(E_{2ℓ+1} ∗ T) = T`, the convolution with the
vector kernel read in components as in [BDKDE06] (`utConv`, `uuConv`), `W = ∑ᵢ eᵢWᵢ` with each
`Wᵢ = E_{2ℓ+1,i} ∗ T` a genuine convolution, given that `E_{2ℓ+2} ∗ T` is genuine
(`E_{2ℓ+1} = ∂E_{2ℓ+2}`): the scalar part `(−Δ)^ℓ(−∑ᵢ∂ᵢWᵢ) = T`, the bivector part vanishing, for odd `m` or
`n ≤ m − 3`; `n = m − 1` and `n ≥ m + 1` for even `m` in `definition_34_odd_top`,
`definition_34_log_odd`. -/
theorem definition_34_odd {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] {ι : Type*}
    [Fintype ι] (b : OrthonormalBasis ι ℝ V) {l : ℕ}
    (hl : Odd (finrank ℝ V) ∨ 2 * (l + 1) < finrank ℝ V) {T U : 𝓢'(V, ℂ)} {W : ι → 𝓢'(V, ℂ)}
    (hU : IsTemperedConvolution ((Complex.Gamma ((finrank ℝ V : ℂ) / 2 - (l + 1 : ℕ)) *
      ((2 : ℂ) ^ (2 * (l + 1)) * (π : ℂ) ^ ((finrank ℝ V : ℂ) / 2 + (l + 1 : ℕ)))⁻¹) •
        tStar V (-(finrank ℝ V : ℂ) + 2 * (l + 1 : ℕ))) T U)
    (hW : ∀ i, IsTemperedConvolution ((-(Complex.Gamma ((finrank ℝ V : ℂ) / 2 - l) *
        ((2 : ℂ) ^ (2 * l + 1) * (π : ℂ) ^ ((finrank ℝ V : ℂ) / 2 + l + 1))⁻¹)) •
          uStar V (b i) (-(finrank ℝ V : ℂ) + 2 * l + 1)) T (W i)) :
    (fun S : 𝓢'(V, ℂ) => -Δ S)^[l] (-∑ i, ∂_{b i} (W i)) = T ∧
      ∀ i j, ∂_{b i} (W j) = ∂_{b j} (W i) :=
  fundamental_odd_isTemperedConvolution b hl hU hW

/-- **[Bra24c, p. 5319], `n = 2ℓ`**: `∂^{−n}(∂ⁿδ) = Eₙ ∗ ∂ⁿδ = δ`, a genuine convolution, and
`∂ⁿEₙ = δ`: `∂ⁿδ = E_{−n}` is the fundamental solution of `∂^{−n}` and `∂^{−n}δ = Eₙ` that of `∂ⁿ`. -/
theorem section_22_sequences_even {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] {l : ℕ}
    (hl : Odd (finrank ℝ V) ∨ 2 * l < finrank ℝ V) :
    IsTemperedConvolution ((Complex.Gamma ((finrank ℝ V : ℂ) / 2 - l) *
      ((2 : ℂ) ^ (2 * l) * (π : ℂ) ^ ((finrank ℝ V : ℂ) / 2 + l))⁻¹) •
        tStar V (-(finrank ℝ V : ℂ) + 2 * l))
      ((fun S : 𝓢'(V, ℂ) => -Δ S)^[l] (TemperedDistribution.delta 0))
      (TemperedDistribution.delta 0) ∧
    (fun S : 𝓢'(V, ℂ) => -Δ S)^[l] ((Complex.Gamma ((finrank ℝ V : ℂ) / 2 - l) *
      ((2 : ℂ) ^ (2 * l) * (π : ℂ) ^ ((finrank ℝ V : ℂ) / 2 + l))⁻¹) •
        tStar V (-(finrank ℝ V : ℂ) + 2 * l)) = TemperedDistribution.delta 0 :=
  ⟨isTemperedConvolution_fundamental_even_delta hl,
    fundamental_even_of_Gamma_ne_zero l (Gamma_half_finrank_sub_ne_zero hl)⟩

/-- **[Bra24c, p. 5319], `n = 2ℓ + 1`** (odd `m`, or `n < m`): `Eₙ ∗ ∂ⁿδ = ∂ⁿEₙ = δ` in components:
each component
product `E_{n,i} ∗ ∂ⱼ∂^{2ℓ}δ` is a genuine convolution, equal to `∂ⱼ∂^{2ℓ}E_{n,i}`, and these
components make up `∂ⁿEₙ = δ` (scalar part `δ`, bivector part `0`). -/
theorem section_22_sequences_odd {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] {ι : Type*}
    [Fintype ι] (b : OrthonormalBasis ι ℝ V) {l : ℕ}
    (hl : Odd (finrank ℝ V) ∨ 2 * l + 1 < finrank ℝ V) :
    (∀ i j, IsTemperedConvolution ((-(Complex.Gamma ((finrank ℝ V : ℂ) / 2 - l) *
        ((2 : ℂ) ^ (2 * l + 1) * (π : ℂ) ^ ((finrank ℝ V : ℂ) / 2 + l + 1))⁻¹)) •
          uStar V (b i) (-(finrank ℝ V : ℂ) + 2 * l + 1))
        (∂_{b j} ((fun S : 𝓢'(V, ℂ) => -Δ S)^[l] (TemperedDistribution.delta 0)))
        (∂_{b j} ((fun S : 𝓢'(V, ℂ) => -Δ S)^[l] ((-(Complex.Gamma ((finrank ℝ V : ℂ) / 2 - l) *
          ((2 : ℂ) ^ (2 * l + 1) * (π : ℂ) ^ ((finrank ℝ V : ℂ) / 2 + l + 1))⁻¹)) •
            uStar V (b i) (-(finrank ℝ V : ℂ) + 2 * l + 1))))) ∧
    ((fun S : 𝓢'(V, ℂ) => -Δ S)^[l] (-∑ i, ∂_{b i}
        ((-(Complex.Gamma ((finrank ℝ V : ℂ) / 2 - l) *
          ((2 : ℂ) ^ (2 * l + 1) * (π : ℂ) ^ ((finrank ℝ V : ℂ) / 2 + l + 1))⁻¹)) •
            uStar V (b i) (-(finrank ℝ V : ℂ) + 2 * l + 1))) =
        TemperedDistribution.delta (0 : V) ∧
      ∀ u v : V, ∂_{u} (uStar V v (-(finrank ℝ V : ℂ) + 2 * l + 1)) =
        ∂_{v} (uStar V u (-(finrank ℝ V : ℂ) + 2 * l + 1))) :=
  ⟨fun _ j => isTemperedConvolution_lineDerivOp_negLaplacian_iterate_delta _ _ (b j),
    fundamental_odd_of_Gamma_ne_zero b l (Gamma_half_finrank_sub_ne_zero (hl.imp_right (by omega)))⟩

/-- **[Bra24c, Definition 34], `n = m + 2k`, even `m`** (`E_m` at `k = 0`): `∂ⁿ(Eₙ ∗ T) = T` whenever
`W = Eₙ ∗ T` is genuine, `Eₙ = (p_{2k} ln r + q_{2k})T*_{2k}` the kernel (41), `E_m` the multiple
`−1/(2^{m−1}π^{m/2}Γ(m/2)) ln r` (`logFundamentalEven_zero`). -/
theorem definition_34_log {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] {j : ℕ}
    (hm : finrank ℝ V = 2 * (j + 1)) (k : ℕ) {T W : 𝓢'(V, ℂ)}
    (h : IsTemperedConvolution (logFundamentalEven V k) T W) :
    (fun S : 𝓢'(V, ℂ) => -Δ S)^[k + 1 + j] W = T :=
  negLaplacian_iterate_eq_of_isTemperedConvolution_logFundamentalEven hm k h

/-- **[Bra24c, Definition 34], `n = m − 1`, even `m`**: the vector kernel `E_{m−1}` of (39) at
`ℓ = m/2 − 1` read in components, `W = ∑ᵢeᵢ(E_{m−1,i} ∗ T)`, given that `E_m ∗ T` is genuine with the
logarithmic `E_m` (`E_{m−1} = ∂E_m`): `(−Δ)^ℓ(−∑ᵢ∂ᵢWᵢ) = T`, the bivector part vanishing. -/
theorem definition_34_odd_top {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] {ι : Type*}
    [Fintype ι] (b : OrthonormalBasis ι ℝ V) {l : ℕ} (hm : finrank ℝ V = 2 * (l + 1))
    {T U : 𝓢'(V, ℂ)} {W : ι → 𝓢'(V, ℂ)}
    (hU : IsTemperedConvolution (logFundamentalEven V 0) T U)
    (hW : ∀ i, IsTemperedConvolution ((-(Complex.Gamma ((finrank ℝ V : ℂ) / 2 - l) *
        ((2 : ℂ) ^ (2 * l + 1) * (π : ℂ) ^ ((finrank ℝ V : ℂ) / 2 + l + 1))⁻¹)) •
          uStar V (b i) (-(finrank ℝ V : ℂ) + 2 * l + 1)) T (W i)) :
    (fun S : 𝓢'(V, ℂ) => -Δ S)^[l] (-∑ i, ∂_{b i} (W i)) = T ∧
      ∀ i j, ∂_{b i} (W j) = ∂_{b j} (W i) :=
  fundamental_odd_top_isTemperedConvolution b hm hU hW

/-- **[Bra24c, Definition 34], `n = m + 2k + 1`, even `m`**: the vector kernel
`Eₙ = (p_{2k+1} ln r + q_{2k+1})U*_{2k+1}` of (40) read in components, `W = ∑ᵢeᵢ(E_{n,i} ∗ T)`, given
that `E_{n+1} ∗ T` is genuine (`Eₙ = ∂E_{n+1}`): `(−Δ)^{m/2+k}(−∑ᵢ∂ᵢWᵢ) = T`, the bivector part
vanishing. -/
theorem definition_34_log_odd {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] {ι : Type*}
    [Fintype ι] (b : OrthonormalBasis ι ℝ V) {j : ℕ} (hm : finrank ℝ V = 2 * (j + 1)) (k : ℕ)
    {T U : 𝓢'(V, ℂ)} {W : ι → 𝓢'(V, ℂ)}
    (hU : IsTemperedConvolution (logFundamentalEven V (k + 1)) T U)
    (hW : ∀ i, IsTemperedConvolution (logFundamentalOdd V (b i) k) T (W i)) :
    (fun S : 𝓢'(V, ℂ) => -Δ S)^[k + 1 + j] (-∑ i, ∂_{b i} (W i)) = T ∧
      ∀ i i', ∂_{b i} (W i') = ∂_{b i'} (W i) :=
  logFundamentalOdd_isTemperedConvolution b hm k hU hW

/-- **[Bra24c, Definition 34]**, supporting: **the Fourier transform of `ln r`**,
`F[ln r] = −(1/a_m) Fp r^{−m} + ½(ψ(m/2) − γ − 2 ln π)δ`, `a_m = 2π^{m/2}/Γ(m/2)`,
`ψ = Γ′/Γ` (`Complex.digamma`), `F[f](ξ) = ∫f(x)e^{−2πi⟨x,ξ⟩} dx`, the finite part cut at
`r = 1`; it is the symbol of `E_m`, a multiple of `ln r`, not a function, so that `E_m ∗ T` is
genuine when `F[T]` is a function of temperate growth. -/
theorem definition_34_fourier_log {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] :
    𝓕 (logPowDist V 0) =
      (-(Complex.Gamma ((finrank ℝ V : ℂ) / 2) / (2 * (π : ℂ) ^ ((finrank ℝ V : ℂ) / 2)))) •
          finitePartNormPow V +
        ((Complex.digamma ((finrank ℝ V : ℂ) / 2) -
          Real.eulerMascheroniConstant - 2 * Real.log π) / 2) • TemperedDistribution.delta 0 :=
  fourier_logPowDist_zero

/-- **[Bra24c, p. 5319], `n = m + 2k`, even `m`**: `Eₙ ∗ ∂ⁿδ = δ`, a genuine convolution, and
`∂ⁿEₙ = δ`, `Eₙ` the logarithmic kernel (41). -/
theorem section_22_sequences_log {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] {j : ℕ}
    (hm : finrank ℝ V = 2 * (j + 1)) (k : ℕ) :
    IsTemperedConvolution (logFundamentalEven V k)
      ((fun S : 𝓢'(V, ℂ) => -Δ S)^[k + 1 + j] (TemperedDistribution.delta 0))
      (TemperedDistribution.delta 0) ∧
    (fun S : 𝓢'(V, ℂ) => -Δ S)^[k + 1 + j] (logFundamentalEven V k) =
      TemperedDistribution.delta 0 :=
  ⟨isTemperedConvolution_logFundamentalEven_delta hm k, negLaplacian_iterate_logFundamentalEven hm k⟩

/-- **[Bra24c, p. 5319], `n = m + 2k + 1`, even `m`**: `Eₙ ∗ ∂ⁿδ = ∂ⁿEₙ = δ` in components, `Eₙ` the
logarithmic kernel (40): each `E_{n,i} ∗ ∂ⱼ∂^{2ℓ}δ` is genuine, equal to `∂ⱼ∂^{2ℓ}E_{n,i}`, the scalar
part of `∂ⁿEₙ` is `δ` and its bivector part `0`. -/
theorem section_22_sequences_log_odd {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] {ι : Type*}
    [Fintype ι] (b : OrthonormalBasis ι ℝ V) {j : ℕ} (hm : finrank ℝ V = 2 * (j + 1)) (k : ℕ) :
    (∀ i i', IsTemperedConvolution (logFundamentalOdd V (b i) k)
        (∂_{b i'} ((fun S : 𝓢'(V, ℂ) => -Δ S)^[k + 1 + j] (TemperedDistribution.delta 0)))
        (∂_{b i'} ((fun S : 𝓢'(V, ℂ) => -Δ S)^[k + 1 + j] (logFundamentalOdd V (b i) k)))) ∧
    ((fun S : 𝓢'(V, ℂ) => -Δ S)^[k + 1 + j] (-∑ i, ∂_{b i} (logFundamentalOdd V (b i) k)) =
        TemperedDistribution.delta 0 ∧
      ∀ u v : V, ∂_{u} (logFundamentalOdd V v k) = ∂_{v} (logFundamentalOdd V u k)) :=
  ⟨fun _ i' => isTemperedConvolution_lineDerivOp_negLaplacian_iterate_delta _ _ (b i'),
    fundamental_logFundamentalOdd b hm k⟩

/-- **[Bra24c, Definition 33, p. 5318]: `∂⁻¹φ = E₁ ⋆ φ ∉ 𝒟(ℝᵐ)` in general**: for a test function
`φ ≥ 0`, `φ ≠ 0`, `⟨x, (E₁ ⋆ φ)(x)⟩ < 0` far out, and for one such `φ`, `E₁ ⋆ φ` is not compactly
supported. -/
theorem definition_33_not_test {m : ℕ} (hm : 0 < m) :
    ∃ φ : EuclideanPoint m → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      ¬ HasCompactSupport (fun x => fun j => fundamentalConvComp φ j x) :=
  exists_not_hasCompactSupport_fundamentalConvComp hm

/-- **[Bra24c, Definition 33, p. 5318]**: the far field, `⟨x, (E₁ ⋆ φ)(x)⟩ < 0` for `|x| > 2R`, `φ ≥ 0`
continuous, vanishing for `|y| ≥ R` and positive somewhere. -/
theorem definition_33_far_field {m : ℕ} (hm : 0 < m) {φ : EuclideanPoint m → ℝ}
    (hφc : Continuous φ) (hφ0 : ∀ y, 0 ≤ φ y) {R : ℝ}
    (hR : ∀ y, R ≤ euclideanNorm y → φ y = 0) (hpos : ∃ y, 0 < φ y) {x : EuclideanPoint m}
    (hx : 2 * R < euclideanNorm x) :
    ∑ j, x j * fundamentalConvComp φ j x < 0 :=
  sum_mul_fundamentalConvComp_neg hm hφc hφ0 hR hpos hx

/-- **[Bra24c, Definition 34], the diagram**: `∂ⁿW = T` gives `Dⁿ(ωW) = ωT`, so `ωEₙ ∗ T` is
`D^{−n}(ωT)` when `Eₙ ∗ T` is `∂^{−n}T`. -/
theorem definition_34_diagram {m : ℕ} {n : ℕ} {W T : CliffordDist m} (h : diracD^[n] W = T) :
    sDirac^[n] (omegaD W) = omegaD T :=
  sDirac_iterate_omegaD_of_diracD_iterate h

/-! ### §§23–24: the normalized distributions and complex powers of `∂` -/

/-- **[Bra24c, (49)]**: for `Re γ > 0`, `𝒫_T^γ[f] = T*_{γ−m} ∗ f = π^{γ/2}/Γ(γ/2) ∫|x − y|^{γ−m}f(y)
dy`. -/
theorem section_23_riesz_first_kind {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {γ : ℂ} (hγ : 0 < γ.re) (f : 𝓢(V, ℂ)) (y : V) :
    temperedConvolve (tStar V (γ - finrank ℝ V)) f y =
      (π : ℂ) ^ (γ / 2) * (Complex.Gamma (γ / 2))⁻¹ *
        ∫ u, (‖y - u‖ : ℂ) ^ (γ - finrank ℝ V) * f u :=
  temperedConvolve_tStar_sub_finrank hγ f y

/-- **[Bra24c, §23]**: `𝒫_T^{−2l}[f] = π^{m/2−l}/(2^{2l}Γ(m/2 + l)) (−Δ)ˡf`. -/
theorem section_23_riesz_first_kind_neg {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    (l : ℕ) (f : 𝓢(V, ℂ)) (y : V) :
    temperedConvolve (tStar V (-(finrank ℝ V : ℂ) - 2 * l)) f y =
      ((π ^ ((finrank ℝ V : ℝ) / 2 - l) / (2 ^ (2 * l) * Real.Gamma (finrank ℝ V / 2 + l)) : ℝ) :
        ℂ) * ((-1) ^ l * ((fun ψ : 𝓢(V, ℂ) => Δ ψ)^[l] f) y) :=
  temperedConvolve_tStar_neg_sub_two_mul l f y

/-- **[Bra24c, §23]**: `𝒫_T^γ = 2^γπ^{(γ+m)/2}/Γ((m − γ)/2) I^γ` for `γ ≠ m + 2k`, `I^γ` the
traditional Riesz potential. -/
theorem section_23_riesz_first_kind_I {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {γ : ℂ} (h : Complex.Gamma ((finrank ℝ V - γ) / 2) ≠ 0) :
    tStar V (γ - finrank ℝ V) =
      ((2 : ℂ) ^ γ * (π : ℂ) ^ ((γ + finrank ℝ V) / 2) * (Complex.Gamma ((finrank ℝ V - γ) / 2))⁻¹)
          •
        rieszKernel V γ :=
  tStar_eq_smul_rieszKernel h

/-- **[Bra24c, §23]**: `γ ↦ 𝒫_T^γ[f]` is entire. -/
theorem section_23_riesz_first_kind_entire {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ
    V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    (f : 𝓢(V, ℂ)) (y : V) :
    Differentiable ℂ (fun γ : ℂ => temperedConvolve (tStar V (γ - finrank ℝ V)) f y) :=
  differentiable_temperedConvolve_tStar f y

/-- **[Bra24c, §23]**: for `Re γ > 0`, `𝒫_U^γ[f] = U*_{γ−m} ∗ f = π^{(γ+1)/2}/Γ((γ+1)/2) ∫|x −
y|^{γ−m}ω(x − y)f(y) dy`, in the direction `v`. -/
theorem section_23_riesz_second_kind {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (v : V) {γ : ℂ} (hγ : 0 < γ.re) (f : 𝓢(V, ℂ)) (y : V) :
    temperedConvolve (uStar V v (γ - finrank ℝ V)) f y =
      (π : ℂ) ^ ((γ + 1) / 2) * (Complex.Gamma ((γ + 1) / 2))⁻¹ *
        ∫ u, (‖y - u‖ : ℂ) ^ (γ - finrank ℝ V) * ((⟪y - u, v⟫_ℝ / ‖y - u‖ : ℝ) : ℂ) * f u :=
  temperedConvolve_uStar_sub_finrank v hγ f y

/-- **[Bra24c, §23]**: `𝒫_U^{−2l−1}[f] = U*_{−m−2l−1} ∗ f = −π^{m/2−l}/(2^{2l+1}Γ(m/2 + l + 1))
∂^{2l+1}f`, in the direction `v`. -/
theorem section_23_riesz_second_kind_neg {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    (l : ℕ) (v : V) (f : 𝓢(V, ℂ)) (y : V) :
    temperedConvolve (uStar V v (-(finrank ℝ V : ℂ) - 2 * l - 1)) f y =
      -(((π ^ ((finrank ℝ V : ℝ) / 2 - l) /
        (2 ^ (2 * l + 1) * Real.Gamma (finrank ℝ V / 2 + l + 1)) : ℝ) : ℂ) *
        ((-1) ^ l * ((fun ψ : 𝓢(V, ℂ) => Δ ψ)^[l] (∂_{v} f)) y)) :=
  temperedConvolve_uStar_neg_sub_two_mul_sub_one l v f y

/-- **[Bra24c, §23]**: `𝒫_U^γ = −2^γπ^{(γ+m+1)/2}/Γ((m − γ + 1)/2) J^γ` for `γ ≠ m + 2k + 1`, in the
direction `v`. -/
theorem section_23_riesz_second_kind_J {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (v : V) {γ : ℂ} (h : Complex.Gamma ((finrank ℝ V - γ + 1) / 2) ≠ 0) :
    uStar V v (γ - finrank ℝ V) =
      (-((2 : ℂ) ^ γ * (π : ℂ) ^ ((γ + finrank ℝ V + 1) / 2) *
        (Complex.Gamma ((finrank ℝ V - γ + 1) / 2))⁻¹)) • rieszKernelJ V v γ :=
  uStar_eq_smul_rieszKernelJ v h

/-- **[Bra24c, §23]**: `γ ↦ 𝒫_U^γ[f]` is entire. -/
theorem section_23_riesz_second_kind_entire {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    (v : V) (f : 𝓢(V, ℂ)) (y : V) :
    Differentiable ℂ (fun γ : ℂ => temperedConvolve (uStar V v (γ - finrank ℝ V)) f y) :=
  differentiable_temperedConvolve_uStar v f y

/-- **[Bra24c, §23]**: `λ ↦ T*_λ` and `λ ↦ U*_λ` are holomorphic into `S′`: on each Schwartz `φ`,
entire. -/
theorem section_23_holomorphic {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    (v : V) (φ : 𝓢(V, ℂ)) :
    Differentiable ℂ (fun s => tStar V s φ) ∧ Differentiable ℂ (fun s => uStar V v s φ) :=
  ⟨differentiable_tStar φ, differentiable_uStar v φ⟩

/-- **[Bra24c, §23 (i)]**: `xT*_λ = (λ + m)/(2π) U*_{λ+1}`, in the direction `v`. -/
theorem section_23_i {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    (v : V) (s : ℂ) :
    innerCoordMul V v (tStar V s) = ((s + (finrank ℝ V : ℂ)) / (2 * π)) • uStar V v (s + 1) :=
  innerCoordMul_tStar v s

/-- **[Bra24c, §23 (i)]**: `xU*_λ = −T*_{λ+1}`, the scalar part. -/
theorem section_23_i_uStar {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V) (s : ℂ) :
    ∑ i, innerCoordMul V (b i) (uStar V (b i) s) = tStar V (s + 1) :=
  sum_innerCoordMul_uStar b s

/-- **[Bra24c, §23 (i)]**: `xU*_λ = U*_λx`, the bivector part. -/
theorem section_23_i_uStar_comm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    (u v : V) (s : ℂ) :
    innerCoordMul V u (uStar V v s) = innerCoordMul V v (uStar V u s) :=
  innerCoordMul_uStar_comm u v s

/-- **[Bra24c, §23 (ii)]**: `∂T*_λ = λU*_{λ−1}`, in the direction `v`. -/
theorem section_23_ii {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    (v : V) (s : ℂ) : ∂_{v} (tStar V s) = s • uStar V v (s - 1) :=
  lineDerivOp_tStar v s

/-- **[Bra24c, §23 (ii)]**: `∂U*_λ = U*_λ∂ = −2πT*_{λ−1}`, the scalar part. -/
theorem section_23_ii_uStar {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V) (s : ℂ) :
    ∑ i, ∂_{b i} (uStar V (b i) s) = (2 * π : ℂ) • tStar V (s - 1) :=
  sum_lineDerivOp_uStar b s

/-- **[Bra24c, §23 (ii)]**: `∂U*_λ = U*_λ∂`, the bivector part. -/
theorem section_23_ii_uStar_comm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    (u v : V) (s : ℂ) : ∂_{u} (uStar V v s) = ∂_{v} (uStar V u s) :=
  lineDerivOp_uStar_comm u v s

/-- **[Bra24c, §23 (iii)]**: `ΔT*_λ = 2πλT*_{λ−2}`. -/
theorem section_23_iii {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    (s : ℂ) : Δ (tStar V s) = (2 * π * s) • tStar V (s - 2) :=
  laplacian_tStar s

/-- **[Bra24c, §23 (iii)]**: `ΔU*_λ = 2π(λ − 1)U*_{λ−2}`. -/
theorem section_23_iii_uStar {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    (v : V) (s : ℂ) : Δ (uStar V v s) = (2 * π * (s - 1)) • uStar V v (s - 2) :=
  laplacian_uStar v s

/-- **[Bra24c, §23 (iv)]**: `F[T*_λ] = T*_{−λ−m}`. -/
theorem section_23_iv {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    (s : ℂ) : 𝓕 (tStar V s) = tStar V (-s - finrank ℝ V) :=
  fourier_tStar s

/-- **[Bra24c, §23 (iv)]**: `F[U*_λ] = −iU*_{−λ−m}`. -/
theorem section_23_iv_uStar {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    (v : V) (s : ℂ) :
    𝓕 (uStar V v s) = (-Complex.I) • uStar V v (-s - finrank ℝ V) :=
  fourier_uStar v s

/-- **[Bra24c, §23]**: `T*_{−m−2l} = π^{m/2−l}/(2^{2l}Γ(m/2 + l)) (−Δ)ˡδ`. -/
theorem section_23_tStar_exceptional {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    (l : ℕ) (φ : 𝓢(V, ℂ)) :
    tStar V (-(finrank ℝ V : ℂ) - 2 * l) φ =
      ((π ^ ((finrank ℝ V : ℝ) / 2 - l) / (2 ^ (2 * l) * Real.Gamma (finrank ℝ V / 2 + l)) : ℝ) :
        ℂ) * ((-1) ^ l * ((fun ψ : 𝓢(V, ℂ) => Δ ψ)^[l] φ) 0) :=
  tStar_neg_finrank_sub_two_mul l φ

/-- **[Bra24c, §23]**: `U*_{−m−2l−1} = −π^{m/2−l}/(2^{2l+1}Γ(m/2 + l + 1)) ∂^{2l+1}δ`, in the
direction `v`, `∂^{2l+1} = ∂(−Δ)ˡ`, up to the sign of the pairing. -/
theorem section_23_uStar_exceptional {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    (l : ℕ) (v : V) (φ : 𝓢(V, ℂ)) :
    uStar V v (-(finrank ℝ V : ℂ) - 2 * l - 1) φ =
      ((π ^ ((finrank ℝ V : ℝ) / 2 - l) /
        (2 ^ (2 * l + 1) * Real.Gamma (finrank ℝ V / 2 + l + 1)) : ℝ) : ℂ) *
        ((-1) ^ l * ((fun ψ : 𝓢(V, ℂ) => Δ ψ)^[l] (∂_{v} φ)) 0) :=
  uStar_neg_finrank_sub_two_mul_sub_one l v φ

/-- **[Bra24c, §24]**: **`∂^μ(∂^{−μ}δ) = δ`** for every `μ ∉ ℤ` (`Γ((m ± μ)/2)`, `Γ((m ± μ + 1)/2)`
finite), the scalar part, with the convolution formulæ of [BDKDE06, Definition 4.3]. -/
theorem section_24_fundamental {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    {μ : ℂ}
    (hA : Complex.Gamma ((finrank ℝ V + μ) / 2) ≠ 0)
    (hA' : Complex.Gamma ((finrank ℝ V - μ) / 2) ≠ 0)
    (hB : Complex.Gamma ((finrank ℝ V + μ + 1) / 2) ≠ 0)
    (hB' : Complex.Gamma ((finrank ℝ V - μ + 1) / 2) ≠ 0) :
    (zPlus μ * powConstA V μ * fundConstT V μ) •
        ttConv V (-finrank ℝ V - μ) (-finrank ℝ V + μ) -
      (zMinus μ * powConstB V μ * fundConstU V μ) •
        uuConv V (-finrank ℝ V - μ) (-finrank ℝ V + μ) = TemperedDistribution.delta (0 : V) :=
  fundamental_complex_formal_scalar hA hA' hB hB'

/-- **[Bra24c, §24]**: the vector part of `∂^μ(∂^{−μ}δ)` vanishes: the mixed terms cancel. -/
theorem section_24_fundamental_vector {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (v : V) {μ : ℂ}
    (hA : Complex.Gamma ((finrank ℝ V + μ) / 2) ≠ 0)
    (hA' : Complex.Gamma ((finrank ℝ V - μ) / 2) ≠ 0)
    (hB : Complex.Gamma ((finrank ℝ V + μ + 1) / 2) ≠ 0)
    (hB' : Complex.Gamma ((finrank ℝ V - μ + 1) / 2) ≠ 0) :
    (zPlus μ * powConstA V μ * fundConstU V μ) •
        utConv V v (-finrank ℝ V + μ) (-finrank ℝ V - μ) -
      (zMinus μ * powConstB V μ * fundConstT V μ) •
        utConv V v (-finrank ℝ V - μ) (-finrank ℝ V + μ) = 0 :=
  fundamental_complex_formal_vector v hA hA' hB hB'

/-- **[Bra24c, §24]**: for `|Re μ| < m`, `∂^μ(∂^{−μ}δ) = δ` with every convolution genuine, the
scalar part. -/
theorem section_24_fundamental_genuine {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V) {μ : ℂ}
    (h1 : -(finrank ℝ V : ℝ) < μ.re) (h2 : μ.re < finrank ℝ V) :
    IsTemperedConvolution (diracPowScalar V μ) (fundConstT V μ • tStar V (-finrank ℝ V + μ))
        ((zPlus μ * powConstA V μ * fundConstT V μ) •
          ttConv V (-finrank ℝ V - μ) (-finrank ℝ V + μ)) ∧
      IsTemperedConvolutionSum (fun i => diracPowVector V (b i) μ)
        (fun i => fundConstU V μ • uStar V (b i) (-finrank ℝ V + μ))
        ((zMinus μ * powConstB V μ * fundConstU V μ) •
          uuConv V (-finrank ℝ V - μ) (-finrank ℝ V + μ)) ∧
      (zPlus μ * powConstA V μ * fundConstT V μ) •
          ttConv V (-finrank ℝ V - μ) (-finrank ℝ V + μ) -
        (zMinus μ * powConstB V μ * fundConstU V μ) •
          uuConv V (-finrank ℝ V - μ) (-finrank ℝ V + μ) = TemperedDistribution.delta (0 : V) :=
  fundamental_complex_scalar b h1 h2

/-- **[Bra24c, §24]**: for `|Re μ| < m`, the mixed terms are genuine and cancel. -/
theorem section_24_fundamental_genuine_vector {V : Type*} [NormedAddCommGroup V] [InnerProductSpace
    ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    (v : V) {μ : ℂ} (h1 : -(finrank ℝ V : ℝ) < μ.re)
    (h2 : μ.re < finrank ℝ V) :
    IsTemperedConvolution (diracPowScalar V μ) (fundConstU V μ • uStar V v (-finrank ℝ V + μ))
        ((zPlus μ * powConstA V μ * fundConstU V μ) •
          utConv V v (-finrank ℝ V + μ) (-finrank ℝ V - μ)) ∧
      IsTemperedConvolution (diracPowVector V v μ) (fundConstT V μ • tStar V (-finrank ℝ V + μ))
        ((-(zMinus μ * powConstB V μ * fundConstT V μ)) •
          utConv V v (-finrank ℝ V - μ) (-finrank ℝ V + μ)) ∧
      (zPlus μ * powConstA V μ * fundConstU V μ) •
          utConv V v (-finrank ℝ V + μ) (-finrank ℝ V - μ) +
        (-(zMinus μ * powConstB V μ * fundConstT V μ)) •
          utConv V v (-finrank ℝ V - μ) (-finrank ℝ V + μ) = 0 :=
  fundamental_complex_vector v h1 h2

/-- **[Bra24c, §21]**: even `m`, `E_m = −1/(2^{m−1}π^{m/2}Γ(m/2)) ln r` is the fundamental solution
of `∂^m`: `⟨E_m, (−Δ)^{m/2}φ⟩ = φ(0)`. -/
theorem section_21_E_m {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    {j : ℕ} (hm : finrank ℝ V = 2 * (j + 1)) (φ : 𝓢(V, ℂ)) :
    -1 / (2 ^ (finrank ℝ V - 1) * (π : ℂ) ^ ((finrank ℝ V : ℂ) / 2) *
        Complex.Gamma ((finrank ℝ V : ℂ) / 2)) *
      ∫ x, Complex.log ‖x‖ * ((fun ψ : 𝓢(V, ℂ) => -Δ ψ)^[j + 1] φ) x = φ 0 :=
  fundamental_even_dim_m hm φ

/-- **[Bra24c, (41)]**: even `m`, `E_{m+2k} = (p_{2k} ln r + q_{2k}) π^{m/2+k}/Γ(m/2 + k) T_{2k} =
(p_{2k} ln r + q)T*_{2k}` is a fundamental solution of `∂^{m+2k}` for every `q`. -/
theorem equation_41 {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    {j : ℕ} (hm : finrank ℝ V = 2 * (j + 1)) (k : ℕ) (q : ℂ)
    (φ : 𝓢(V, ℂ)) :
    pEven (finrank ℝ V) k * (radialNormalizer V (2 * k) * ∫ x, (‖x‖ : ℂ) ^ (2 * k : ℂ) *
        Complex.log ‖x‖ * ((fun ψ : 𝓢(V, ℂ) => -Δ ψ)^[k + 1 + j] φ) x) +
      q * tStar V (2 * k) ((fun ψ : 𝓢(V, ℂ) => -Δ ψ)^[k + 1 + j] φ) = φ 0 :=
  fundamental_even_dim_log hm k q φ

/-- **[Bra24c, (40)]**: even `m`, `E_{m+2k+1} = (p_{2k+1} ln r + q)U*_{2k+1}` is a fundamental
solution of `∂^{m+2k+1}`, the scalar part (the paper's `E_{m+2k−1}` at `k + 1`). -/
theorem equation_40 {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V) {j : ℕ}
    (hm : finrank ℝ V = 2 * (j + 1)) (k : ℕ) (q : ℂ) (φ : 𝓢(V, ℂ)) :
    pOdd (finrank ℝ V) k * (radialNormalizer V (2 * k + 1 + 1) * ∑ i, ∫ x,
        (‖x‖ : ℂ) ^ (2 * k + 1 : ℂ) * Complex.log ‖x‖ * (((⟪x, b i⟫_ℝ / ‖x‖ : ℝ) : ℂ) *
          (∂_{b i} ((fun ψ : 𝓢(V, ℂ) => -Δ ψ)^[k + 1 + j] φ)) x)) +
      q * ∑ i, uStar V (b i) (2 * k + 1) (∂_{b i} ((fun ψ : 𝓢(V, ℂ) => -Δ ψ)^[k + 1 + j] φ)) =
        φ 0 :=
  fundamental_even_dim_log_odd b hm k q φ

/-- **[Bra24c, (40)]**: the bivector part of `∂^{m+2k+1}E_{m+2k+1}` vanishes. -/
theorem equation_40_bivector {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    (u v : V) (k : ℕ) (p q : ℂ) (ψ : 𝓢(V, ℂ)) :
    p * (radialNormalizer V (2 * k + 1 + 1) * ∫ x, (‖x‖ : ℂ) ^ (2 * k + 1 : ℂ) *
        Complex.log ‖x‖ * (((⟪x, v⟫_ℝ / ‖x‖ : ℝ) : ℂ) * (∂_{u} ψ) x)) +
      q * uStar V v (2 * k + 1) (∂_{u} ψ) =
    p * (radialNormalizer V (2 * k + 1 + 1) * ∫ x, (‖x‖ : ℂ) ^ (2 * k + 1 : ℂ) *
        Complex.log ‖x‖ * (((⟪x, u⟫_ℝ / ‖x‖ : ℝ) : ℂ) * (∂_{v} ψ) x)) +
      q * uStar V u (2 * k + 1) (∂_{v} ψ) :=
  fundamental_even_dim_log_odd_bivector u v k p q ψ

-- MISSING proposition_7_1_recurrence

/-- **[Bra24c, §24]**: the scalar part `(1 + e^{iπμ})/2 · 2^μΓ((m + μ)/2)/π^{(m−μ)/2} T*_{−m−μ}` of
the kernel of `∂^μ` acts on `f` by the symbol `z⁺_μ(2π|ξ|)^μ`, `Re μ > −m`. -/
theorem section_24 {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    {μ : ℂ} (hμ : -(finrank ℝ V : ℝ) < μ.re) (f : 𝓢(V, ℂ)) (y : V) :
    temperedConvolve (diracPowScalar V μ) f y =
      𝓕⁻ (fun ξ => zPlus μ * ((2 * π * ‖ξ‖ : ℝ) : ℂ) ^ μ * 𝓕 f ξ) y :=
  temperedConvolve_diracPowScalar hμ f y

/-- **[Bra24c, §24]**: the vector part `−(1 − e^{iπμ})/2 · 2^μΓ((m + μ + 1)/2)/π^{(m−μ+1)/2}
U*_{−m−μ}` of the kernel of `∂^μ` has the symbol `iz⁻_μ(2π|ξ|)^μ⟨ω, v⟩`. -/
theorem section_24_vector {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    (v : V) {μ : ℂ} (hμ : -(finrank ℝ V : ℝ) < μ.re) (f : 𝓢(V, ℂ)) (y : V) :
    temperedConvolve (diracPowVector V v μ) f y =
      𝓕⁻ (fun ξ => Complex.I * zMinus μ * ((2 * π * ‖ξ‖ : ℝ) : ℂ) ^ μ *
        ((⟪ξ, v⟫_ℝ / ‖ξ‖ : ℝ) : ℂ) * 𝓕 f ξ) y :=
  temperedConvolve_diracPowVector v hμ f y

/-- **[Bra24c, §24]**, `μ = −2ℓ − 2`, `−2ℓ`: in `∂^{−μ}δ = E_μ = C_T T*_{−m+μ} + C_U U*_{−m+μ}` at
`μ = 2l`, `C_T = Γ(m/2 − l)/(2^{2l}π^{m/2+l})`, `C_U = 0`. -/
theorem section_24_even {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (l : ℕ) :
    fundConstT V (2 * l) = Complex.Gamma ((finrank ℝ V : ℂ) / 2 - l) *
        ((2 : ℂ) ^ (2 * l) * (π : ℂ) ^ ((finrank ℝ V : ℂ) / 2 + l))⁻¹ ∧
      fundConstU V (2 * l) = 0 :=
  fundConst_two_mul l

/-- **[Bra24c, §24]**, `μ = −2ℓ − 1`: at `μ = 2l + 1`, `C_T = 0`, `C_U = −Γ(m/2 −
l)/(2^{2l+1}π^{m/2+l+1})`. -/
theorem section_24_odd {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (l : ℕ) :
    fundConstT V (2 * l + 1) = 0 ∧
      fundConstU V (2 * l + 1) = -(Complex.Gamma ((finrank ℝ V : ℂ) / 2 - l) *
        ((2 : ℂ) ^ (2 * l + 1) * (π : ℂ) ^ ((finrank ℝ V : ℂ) / 2 + l + 1))⁻¹) :=
  fundConst_two_mul_add_one l


/-- **[Bra24c, §24], (50)**: the scalar part of `∂^μδ`, `(1 + e^{iπμ})/2 · 2^μΓ((m + μ)/2)/π^{(m−μ)/2}
T*_{−m−μ}`. -/
theorem equation_50 {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (μ : ℂ) :
    diracPowScalar V μ = (zPlus μ * powConstA V μ) • tStar V (-finrank ℝ V - μ) :=
  rfl

/-- **[Bra24c, §24], (50)**: the vector part of `∂^μδ`, `−(1 − e^{iπμ})/2 · 2^μΓ((m + μ + 1)/2)/
π^{(m−μ+1)/2} U*_{−m−μ}`, in the direction `v`. -/
theorem equation_50_vector {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (v : V) (μ : ℂ) :
    diracPowVector V v μ = (-(zMinus μ * powConstB V μ)) • uStar V v (-finrank ℝ V - μ) :=
  rfl

/-- **[Bra24c, §24]**: at even `μ = 2k` (`k ∈ ℤ`) only the scalar part of (50) remains,
`(1 + e^{iπμ})/2 = 1`, `(1 − e^{iπμ})/2 = 0`. -/
theorem section_24_even_coeff (k : ℤ) : zPlus (2 * k) = 1 ∧ zMinus (2 * k) = 0 :=
  zPlus_zMinus_two_mul_int k

/-- **[Bra24c, §24]**: at odd `μ = 2k + 1` only the vector part of (50) remains. -/
theorem section_24_odd_coeff (k : ℤ) : zPlus (2 * k + 1) = 0 ∧ zMinus (2 * k + 1) = 1 :=
  zPlus_zMinus_two_mul_int_add_one k

/-- **[Bra24c, §24], p. 5322**: at `μ = 2ℓ`, (50) gives
`∂^{2ℓ}δ = 2^{2ℓ}Γ((m + 2ℓ)/2)/π^{(m−2ℓ)/2} T*_{−m−2ℓ}`, the natural power. -/
theorem section_24_natural_even {m : ℕ} (hm : 0 < m) (l : ℕ) :
    ((2 : ℂ) ^ (2 * (l : ℂ)) * Complex.Gamma (((m : ℂ) + 2 * l) / 2) *
      ((Real.pi : ℂ) ^ (((m : ℂ) - 2 * l) / 2))⁻¹) • distTStar m (-(m : ℂ) - 2 * l) =
        diracDeltaPow m (2 * l) :=
  dirac_pow_two_mul_eq hm l

/-- **[Bra24c, §24], p. 5322**: at `μ = 2ℓ + 1`, (50) gives
`∂^{2ℓ+1}δ = −2^{2ℓ+1}Γ((m + 2ℓ + 2)/2)/π^{(m−2ℓ)/2} U*_{−m−2ℓ−1}`, the natural power. -/
theorem section_24_natural_odd {m : ℕ} (hm : 0 < m) (l : ℕ) :
    (-((2 : ℂ) ^ (2 * (l : ℂ) + 1) * Complex.Gamma (((m : ℂ) + 2 * l + 2) / 2) *
      ((Real.pi : ℂ) ^ (((m : ℂ) - 2 * l) / 2))⁻¹)) • distUStar m (-(m : ℂ) - 2 * l - 1) =
        diracDeltaPow m (2 * l + 1) :=
  dirac_pow_two_mul_add_one_eq hm l

/-- **[Bra24c, §24], p. 5323**: at `μ = −2ℓ − 2`, (50) gives
`∂^{−2ℓ−2}δ = 2^{−2ℓ−2}Γ((m − 2ℓ − 2)/2)/π^{(m+2ℓ+2)/2} T*_{−m+2ℓ+2} = E_{2ℓ+2}`, whenever
`(m − 2)⋯(m − 2ℓ − 2) ≠ 0` (`m` odd, or `ℓ < m/2 − 1`). -/
theorem section_24_negative_even {m : ℕ} (hm : 0 < m) {l : ℕ}
    (h : ∏ i ∈ Finset.range (l + 1), ((m : ℂ) - 2 * (i + 1)) ≠ 0) :
    ((2 : ℂ) ^ (-(2 * (l : ℂ) + 2)) * Complex.Gamma (((m : ℂ) - 2 * l - 2) / 2) *
      ((Real.pi : ℂ) ^ (((m : ℂ) + 2 * l + 2) / 2))⁻¹) • distTStar m (2 * ((l : ℂ) + 1) - m) =
        fundEvenD m l :=
  dirac_pow_neg_two_mul_sub_two_eq hm h

/-- **[Bra24c, §24], p. 5322**, with the exponent `(m − μ + 1)/2` of (50): at `μ = −2ℓ − 1`,
`∂^{−2ℓ−1}δ = −2^{−2ℓ−1}Γ((m − 2ℓ)/2)/π^{(m+2ℓ+2)/2} U*_{−m+2ℓ+1} = E_{2ℓ+1}`, whenever
`(m − 2)⋯(m − 2ℓ) ≠ 0`; the printed exponent `(m + 2ℓ + 1)/2` is refuted by `section_24_printed`. -/
theorem section_24_negative_odd {m : ℕ} (hm : 0 < m) {l : ℕ}
    (h : ∏ i ∈ Finset.range l, ((m : ℂ) - 2 * (i + 1)) ≠ 0) :
    (-((2 : ℂ) ^ (-(2 * (l : ℂ) + 1)) * Complex.Gamma (((m : ℂ) - 2 * l) / 2) *
      ((Real.pi : ℂ) ^ (((m : ℂ) + 2 * l + 2) / 2))⁻¹)) • distUStar m (2 * (l : ℂ) + 1 - m) =
        fundOddD m l :=
  dirac_pow_neg_two_mul_sub_one_eq hm h

/-- **[Bra24c, §24 (i)], p. 5323**: for odd `m` the right-hand side of (50) is well-defined for all `μ ∈ ℂ`:
its coefficients `z⁺_μ a_μ`, `z⁻_μ b_μ` are, off the poles of their Gamma factors, the values of
entire functions. -/
theorem section_24_i {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (hm : Odd (finrank ℝ V)) :
    ∃ g h : ℂ → ℂ, Differentiable ℂ g ∧ Differentiable ℂ h ∧
      ∀ μ : ℂ, (∀ n : ℕ, μ ≠ -(finrank ℝ V : ℂ) - n) →
        g μ = zPlus μ * powConstA V μ ∧ h μ = zMinus μ * powConstB V μ :=
  exists_differentiable_zPlus_powConstA_of_odd hm

/-- **[Bra24c, §24 (ii)], p. 5323**: the coefficients of (50) are holomorphic off
`μ = −m, −m − 1, −m − 2, …`; this holds in every dimension, the content of (ii) being even `m`. -/
theorem section_24_ii {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {μ : ℂ} (hμ : ∀ n : ℕ, μ ≠ -(finrank ℝ V : ℂ) - n) :
    DifferentiableAt ℂ (fun μ => zPlus μ * powConstA V μ) μ ∧
      DifferentiableAt ℂ (fun μ => zMinus μ * powConstB V μ) μ :=
  differentiableAt_zPlus_powConstA hμ

/-! ### Errata: the printed forms that fail -/

/-- **[Bra24c, Lemma 1], p. 5243**, as printed: for a scalar distribution `T`, `x⁻¹T = S + δc` for
any `S` with `xS = T`, i.e. the null-solutions of `x` are the `δc`. It fails for `m ≥ 2`:
`eᵢ∂ⱼδ + eⱼ∂ᵢδ` (`i ≠ j`) is a null-solution of `x` that is no `δc`; the true half is `lemma_1`. -/
theorem lemma_1_printed {m : ℕ} (hm : 2 ≤ m) : ∃ S : CliffordDist m, vecMulD S = 0 ∧ ∀ c :
    ComplexClifford m, S ≠ rmulD c (deltaD m) :=
  exists_vecMulD_eq_zero_ne_deltaD hm

/-- **[Bra24c, §15 (ii)], p. 5290**, as printed, read on the full class `{S : xS = T}`: for `T`
homogeneous of degree `k ≠ −m + 1`, `x⁻¹T` is uniquely determined among the homogeneous
distributions of degree `k − 1`. It fails for `m ≥ 2` at `T = δ` (as in [Bra24a, §6 (ii)]). -/
theorem section_15_ii_printed {m : ℕ} (hm : 2 ≤ m) : ¬ ∀ k : ℂ, k ≠ -(m : ℂ) + 1 → ∀ T :
    CliffordDist m, IsHomogeneousD k T → {S ∈ divX T | IsHomogeneousD (k - 1) S}.Subsingleton :=
  not_subsingleton_divX_homogeneous hm

/-- **[Bra24c, §15 (iii)], p. 5290**, as printed, read on the full class `{S : r²S = T}`: it fails
for `m ≥ 2` at `T = δ` (as in [Bra24a, §6 (iii)]). -/
theorem section_15_iii_printed {m : ℕ} (hm : 2 ≤ m) : ¬ ∀ k : ℂ, k ≠ -(m : ℂ) + 1 → k ≠ -(m : ℂ) + 2
    → ∀ T : CliffordDist m, IsHomogeneousD k T →
    {S ∈ divNormSq T | IsHomogeneousD (k - 2) S}.Subsingleton :=
  not_subsingleton_divNormSq_homogeneous hm

/-- **[Bra24c, §24], p. 5322**, as printed: at `μ = −2ℓ − 1`,
`∂^{−2ℓ−1}δ = −2^{−2ℓ−1}Γ((m − 2ℓ)/2)/π^{(m+2ℓ+1)/2} U*_{−m+2ℓ+1} = E_{2ℓ+1}`. It fails at `ℓ = 0` by
a factor `π^{1/2}`; the exponent of (50) is `(m + 2ℓ + 2)/2`. -/
theorem section_24_printed {m : ℕ} (hm : 0 < m) :
    ¬ ∀ l : ℕ, (-((2 : ℂ) ^ (-(2 * (l : ℂ) + 1)) * Complex.Gamma (((m : ℂ) - 2 * l) / 2) *
      ((Real.pi : ℂ) ^ (((m : ℂ) + 2 * l + 1) / 2))⁻¹)) • distUStar m (2 * (l : ℂ) + 1 - m) =
        fundOddD m l :=
  not_forall_printed_dirac_neg_odd hm

/-- **[Bra24c, Definition 33], p. 5318, as printed: "Definition 33 applies to all tempered
distributions"**, read as the existence of an operator `∂⁻¹` on the tempered distributions that, as
every convolution operator `E₁ ∗ ·`, commutes with the partial derivatives and that is a right
inverse of `∂`. It fails at `T = 1`: `∂ⱼ(∂⁻¹1) = ∂⁻¹(∂ⱼ1) = 0`, so `∂(∂⁻¹1) = 0 ≠ 1`. -/
theorem definition_33_printed {m : ℕ} (hm : 0 < m) :
    ¬ ∃ A : CliffordDist m →ₗ[ℂ] CliffordDist m,
      (∀ j T, coordDerivD j (A T) = A (coordDerivD j T)) ∧
        ∀ T, IsTemperedD T → diracD (A T) = T :=
  not_exists_commuting_right_inverse_diracD hm


/-- **[Bra24c, Definition 33, p. 5318], as printed: "for each test function `φ`,
`∂⁻¹φ = E₁ ⋆ φ ∉ 𝒟(ℝᵐ)`"** fails: for `φ = 0`, `E₁ ⋆ φ = 0`; only "not in general" holds
(`definition_33_not_test`). -/
theorem definition_33_test_printed {m : ℕ} :
    ¬ ∀ φ : EuclideanPoint m → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ¬ HasCompactSupport (fun x => fun j => fundamentalConvComp φ j x) :=
  not_forall_not_hasCompactSupport_fundamentalConvComp

end CliffordAnalysis.Bra24c
