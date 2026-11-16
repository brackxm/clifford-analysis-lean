/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hardy.HalfSpaceConjugateHarmonic
public import CliffordAnalysis.Hardy.SpaceHardyHalfSpace

/-!
# [BDKD06c]: Generalized 2D Hilbert transforms in Clifford analysis

F. Brackx, B. De Knock and H. De Schepper, "Generalized 2D Hilbert transforms in Clifford
analysis," an unpublished report "prepared for the research group of Professor Gerald Sommer" (Kiel),
17 pp., undated (the PDF was produced on April 22, 2006); no journal version, DOI or zbMATH record
was found.  It "basically translates the results" of [BDKD05bb] ("to appear in IJMMS") "to a
two-dimensional context, adding also some specific and concrete examples".  Read in the authors' PDF
(pp. 1–17) and its LaTeX source; the PDF's pages are cited.  §1, pp. 1–3: introduction, the line and
Riesz transforms, the two generalizations.  §2, pp. 3–6: the geometric algebras `ℝ₂`, `ℝ₃`, function
spaces, the Fourier transform (2.1).  §3, pp. 6–10: the finite parts, the spherical means, the
families `T`, `U`, `V`, `W` and their normalizations, Remark 3.1, Propositions 3.2–3.5.  §4,
pp. 10–12: the classical 2D Hilbert transform, Proposition 4.1 (`P(1)`–`P(6)`), the Plemelj–Sokhotzki
formulae.  §5.1, pp. 12–14: (5.1)–(5.3), Examples 5.1–5.2.  §5.2, pp. 14–16: Propositions 5.3, 5.5,
5.6, Lemma 5.4, `E_p`, `h_p`, Example 5.7, Remark 5.8.

The setting: the geometric algebra `ℝ₂ = ℝ_{2,0}`, `eⱼ² = 1` (`PlaneAlgebra`,
`Euclidean/PlaneGeometricAlgebra.lean`), with the generators `planeGen`, the vectors `planeVec`, the
bivector `e₁₂ = planeBivector`, the spinors `planeSpinor` (`exp(αe₁₂) = planeSpinor (exp(αi))`), the
Dirac operator `planeDirac` (`Smooth/PlaneDirac.lean`); its tempered distributions read through every linear functional
(`PlaneDist`), with `x` and `∂` from both sides (`planeMulLeftX`, …) and the families `T*_{λ,p}`,
`U*_{λ,p}`, `V*_{λ,p}`, `W*_{λ,p}` (`planeTStar`, …, `Spherical/PlaneSphericalMonogenic.lean`) for a
vector-valued homogeneous monogenic `P_p = P₁e₁ + P₂e₂` (`IsVectorMonogenicHomogeneous p P`).  The
library proves these in `Cl_{0,2}` and reads them in `ℝ_{2,0}` through the linear isomorphism
`ψ = planeTransfer` (`sigTransfer 2`) with `ψ(eⱼa) = eⱼψ(â)`, and the CK model's theorems in
`ℝ₃ = ℝ_{3,0}` (`spaceGen`, `x̲ = x + ze₃`) through the algebra embedding `κ = spaceEven`, `𝐠ⱼ ↦ e₃eⱼ`,
with `e₃κ(a) = κ(â)e₃` and `ℝ_{2,0} ⊂ ℝ_{3,0}` (`planeToSpace`): the Cauchy kernel
`spaceCauchyKernel`, the Hilbert kernel `spaceHilbertKernel`, `h = (1/2π)U*_{−2,0}e₃`
(`spaceHilbertFamily`), `𝓗` (`spaceHilbertTransform`), `D_x = e₃∂̲` (`spaceCauchyRiemann`), `c_p`
(`spaceGeneralizedCauchyKernel`), `h_p = (2/a_{3,p})ē₃U*_{−2p−2,p}` (`spaceHilbertPFamily`); and
[BDKD05bb]'s vector model `Cl_{0,3}` on `ℝ³` through the linear isomorphism `Ψ = spaceTransfer`,
`𝐠₀ ↦ e₃`, `𝐠ⱼ ↦ eⱼ`, with `Ψ(−𝐠₀𝐠ⱼa) = e₃Ψ(𝐠ⱼ)Ψ(a)`: `D_x = e₃∂̲` on `ℝ_{3,0}`-valued tempered
distributions of `ℝ³` (`spaceCauchyRiemannTempered`), the distribution `c_p`
(`spaceGeneralizedCauchyFamily`), `P_p(∂)δ` (`spacePolyDeltaThree`).

Where the formal statement departs from the paper:

* §2.3 is stated for `F(x, z)` on `ℝ² × ℝ`, left monogenic of class `C¹` (`IsSpaceHardyUpper`,
  `∂̲F` through the coordinates of `ℝ_{3,0}`, `|F|² = ∑_A F_A²`); the non-tangential limits inside
  every cone `|x − x₀| < αz` (`spaceCone`) and the closure in `L₂` are read in the complexified
  coordinates (`spaceC`); the isomorphism as the boundary value map, a bijection with
  `∫|f|² = sup_{z>0} ∫|F(·, z)|²`; `H²(ℝ²; ℝ₃)` is `{f ∈ L₂ | 𝓗[f] = f}` for the Hilbert transform
  `𝓗 = h ∗` of §4 (`isSpaceHardyPlane_iff_isSpaceHardyBoundary`), the reading of §5.2;
* Propositions 3.2–3.4 are stated for a vector-valued `P_p`, `p ∈ ℕ₀` (`p = 0` a constant vector); the
  paper's convention `P₀ = 1` makes `W*_{λ,0} = T*_{λ,0}` (`ωω = 1`), for which the `W`-formulas and
  `U*∂ = 2π(λ − 1)/(λ + 1)W*` fail (`proposition_3_4_ii_printed`); Proposition 3.2's `T`, `U`, `V`
  formulas at `P₀ = 1` are stated with the families `planeTStarOne`, `planeUStarOne` of `ℝ_{2,0}`
  (`V*_{λ,0} = U*_{λ,0}`; `…_one`), those of Propositions 3.3–3.4 are [BDeS04b]'s (stated in
  `Literature/BrackxEtAl2011FamilyRelations.lean`);
* the normalizations of §3 are stated in coordinates, `T*_{λ,p}` for its coordinate `eₖ` (the
  coordinates of `T*_{λ,p}` do not depend on the signature), `∂^{2n}` read as `Δⁿ`, as in
  `ℝ_{2,0}`; `U*`, `V*`, `W*` read through every `ℓ` with the pairings of `ℝ_{2,0}`
  (`⟨∂ᵢΔᵏδ, ψ⟩ = −∂ᵢΔᵏψ(0)`); the case `λ = −2p − 1` of Proposition 3.2 (ii) on test functions,
  with the finite part `W_{−2p−2,p}` of `ℝ_{2,0}` (`planeW`);
* Proposition 3.5 is stated on [BDKDE06]'s region `Ω`, (i) as scalars, (ii) in a direction, (iii)
  for its scalar part `∑ⱼ eⱼ²U*_{λ,j} ∗ U*_{μ,j} = ∑ⱼ U*_{λ,j} ∗ U*_{μ,j}`, with the sign of
  `ℝ_{2,0}` (the printed sign fails, `proposition_3_5_iii_printed`);
* (5.1) is stated on test functions through every `ℓ`, with the finite parts `T`, `U`, `V`, `W` of
  `ℝ_{2,0}` (`planeT`, `planeU`, `planeV`, `planeW`); the symbols of §5.1 as those of the principal
  values through every `ℓ` (`HasPrincipalValueFourier`); the cancellation for `p ≥ 1` as the
  vanishing of the sphere integrals; (5.3) and the "no analogue of `P(4)`" are stated in `ℝ_{2,0}`,
  the convolution of `ℝ_{2,0}`-valued distributions taken coordinatewise in the basis `ψ(e_A)`
  (`IsPlaneConvolution`); the constants are those of the paper (`a₃ = 4π`, `c(λ, μ)`), the symbols
  left in their Gamma form (`πΓ(p/2)/Γ((2 + p)/2) = 2π/p`);
* §4 and §5.2 are read in `ℝ₃ = ℝ_{3,0}` through `κ : Cl_{0,2} → ℝ⁺_{3,0}`, `𝐠ⱼ ↦ e₃eⱼ` (`spaceEven`,
  `Euclidean/SpaceGeometricAlgebra.lean`), which carries the paravector `x₀ − x` of the library's CK
  model `ℝ × ℝ²` to `x̲e₃ = xe₃ + z`, its Cauchy kernel to `c` and its Hilbert kernel to `h`
  (`Hardy/SpaceCauchyKernel.lean`): the point `x̲ = x + ze₃` is written `(z, x)`, the points of `ℝ³`
  `(z, x, y)`; the signals are `ℝe₃`-valued test functions `f = fe₃` (for the Plemelj–Sokhotzki
  formulae the paper takes `f ∈ L₂`), the distributional limits are read through every `ℓ` on
  `ℝ_{3,0}` on test functions, `𝓗` and the Cauchy transform in the coordinates of `ℝ_{3,0}`
  (`spaceCoord`); `P(3)`–`P(5)` on `L₂` are stated for the Riesz transforms `R_j`, `P(4)` on the
  symbol; Proposition 5.5 and the symbol of `h_p` for a vector-valued `P_p`, where `c_p = −κ(C_p)e₃`
  and `h_p = −κ(H_p)e₃` (at `P₀ = 1` Proposition 5.5 is `P(6)`); `E_p` in `ℝ_{2,0}`;
* Proposition 5.3 (i)'s `lim_{|x̲|→∞} c_p = 0` is stated through every `ℓ` for the function `c_p`
  (`spaceGeneralizedCauchyKernel`) of `ℝ × ℝ²`, a vector-valued `P_p`, at `cocompact`;
* Proposition 5.3 (ii) is stated for a vector-valued `P_p` and the distribution `c_p = Ψ(C_p)`, `C_p`
  [BDKD05bb]'s `−(1/(πa_{3,p}))Ũ*_{−2−2p,p}` built on `𝐠₀P_p` (`Ψ(x̄𝐠₀P_p) = (xe₃ + z)P_p`; by
  Proposition 5.3 (i)'s failure `c_p` is not a function), `ℓ(D_xA) = ∂_zℓ(A) + ∂ₓℓ(e₃e₁A) +
  ∂_yℓ(e₃e₂A)` on the points `(z, x, y)`;
* the bound `W₂ⁿ → W₂^{n−p}` of `𝓗_p` and Proposition 5.6 are stated for a vector-valued `P_p` and
  `f = ∑_A f_Ae_A` given by its coordinates (`spaceOfCoords`), `W₂ⁿ` coordinatewise
  (`IsCoordSobolev`), the convolutions genuine, coordinatewise in the basis `e_A`
  (`IsSpaceConvolution`), the bound on the Fourier side for each `ℓ`, and `H²(ℝ³₊; ℝ₃)` read through
  its boundary values by [BDKD05bb, (5.32)]: square integrable and fixed by `𝓗 = h ∗`
  (`IsSpaceHardyBoundary`), which is `H²(ℝ²; ℝ₃)` of §2.3
  (`isSpaceHardyPlane_iff_isSpaceHardyBoundary`);
* Remark 5.8 is stated for the kernels, `h_p = ē₃c∂ᵖT_{−p−2,p}`, resp. `ē₃c∂ᵖU_{−p−2,p}`, read through
  `ℓ(h_p) = ℓ(ē₃ ·)(c∂ᵖT)`: the printed `𝓗_p[f] = ē₃h_p ∗ f = ē₃{c∂ᵖT_{−p−2,p} ∗ f}` repeats `ē₃`,
  where §5.2 has `𝓗_p[f] = h_p ∗ f` and `h_p = (2/a_{3,p})ē₃U*_{−2p−2,p}`; the corrected constant
  carries the sign `(−1)^{⌊p/2⌋}` of `∂² = Δ` in `ℝ_{2,0}`;
* (5.2) and Example 5.7 are stated for their numerators, as identities of `ℝ_{2,0}`, with `x·P_p =
  (p + 1)S_{p+1}` (Euler) as hypothesis; Examples 5.1–5.2 for the polynomials, through `planeSpinor`
  (`(x + ye₁₂)ⁿ = planeSpinor ((x + iy)ⁿ)`);
* Lemma 5.4's failure is stated at `p = 1` as the non-existence of the limit, a scalar statement, the
  same in `ℝ_{3,0}`; Proposition 5.3 (i)'s at `p = 1` on `ℝ³ = ℝ × ℝ²`, for the function `c₁`
  (`spaceGeneralizedCauchyKernel`), homogeneous of degree `−3`; the "no analogue of `P(4)`" at
  `p = 1`, where `(iT_{−3,1}/(2π))^{∗2} = δ` in `ℝ_{2,0}` (in `Cl_{0,2}` the factor is `1/(2π)`);
  Remark 5.8 at `p = 1`, where the printed `−1/3` meets the true `1/(2π)`.

Not stated: §1's commentary and the classical facts it recalls (inner and outer splitting, real parts
of monogenic functions), the definitions of `L₂` and `W₂ⁿ` in §2.3 (used, not stated), Remark 3.1 (a
remark on notation); the spherical means
`Σ⁽ᵏ⁾_p` enter through the finite parts: `section_3_normalization_T` is `T*_{λ,p}` as
`⟨Fp r₊^{λ+p_e+1}, Σ⁰_p[φ]⟩` (`weightedFinitePart`, `r^{p−p_e} = r^{p % 2}`).

The section *Errata* states the printed forms the library refutes (`decisions.md` D25).  Several are
[BDKD05bb]'s, kept at `m = 2` (Lemma 5.4, Proposition 5.3 (i), "no analogue of `P(4)`", Remark 5.8);
the others come from carrying `Cl_{0,m}`'s signs (`eⱼ² = −1`) into `ℝ_{2,0}`: the sign of
Proposition 3.5 (iii), of (5.2), of the exceptional values `(−1)ᵖ` for `(−1)ˡ` (`T*_{−4} = −¼Δδ`,
`section_3_normalization_T_printed`, `_U_printed`, `_V_printed`, `_W_printed`; for `W*` the signs
differ only for `p + l` even, and at `m = 2` the `l = 0` value vanishes, so the witness is at
`p = 0`, `l = 2`), plus the `W`-formulas at
`P₀ = 1`, the misprint `e₁e₂ + e₁e₂ = 0` and Example 5.1's `exp(αe₁₂)` for `exp(2αe₁₂)`.

This file is [BDKD06c]'s reference key.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology Real Module
open scoped ContDiff SchwartzMap FourierTransform InnerProductSpace LineDeriv Laplacian
open scoped ComplexInnerProductSpace

open ClassicalAnalysis

namespace CliffordAnalysis.BDKD06c

local notation "E2" => EuclideanSpace ℝ (Fin 2)

/-! ### §1: introduction, pp. 1–3 -/

/-- **[BDKD06c, §1], p. 1**: the Hilbert transform of the line, `𝓗[f] = (1/π) Pv ∫ f(u)/(x − u) du`,
as the operator `H = i𝓗` on `L²(ℝ)`, the multiplier `sgn ξ`. -/
theorem section_1_hilbert_line {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (hV : finrank ℝ V = 1) {v : V}
    (hv : ‖v‖ = 1) :
    (∀ f : Lp ℂ 2 (volume : Measure V),
      lineHilbertL2 V v f = Complex.I • rieszTransformL2 V v f) ∧
      (∀ f : 𝓢(V, ℂ), (rieszTransformL2 V v (f.toLp 2) : V → ℂ) =ᵐ[volume] fun y =>
        temperedConvolve (((1 / Real.pi : ℝ) : ℂ) • uStar V v (-1)) f y) ∧
      (∀ f, lineHilbertL2 V v (lineHilbertL2 V v f) = f) ∧
      (∀ f g, ⟪lineHilbertL2 V v f, g⟫ = ⟪f, lineHilbertL2 V v g⟫) ∧
      ∀ f, ‖lineHilbertL2 V v f‖ = ‖f‖ :=
  lineHilbertL2_properties hV hv

/-- **[BDKD06c, §1], p. 1**: the Riesz transforms `R_j = (1/2π) Pv (xⱼ − uⱼ)/|x − u|³ ∗` of the
plane, on Schwartz functions. -/
theorem section_1_riesz (v : E2) (f : 𝓢(E2, ℂ)) :
    (rieszTransformL2 E2 v (f.toLp 2) : E2 → ℂ) =ᵐ[volume] fun y =>
      temperedConvolve ((1 / (2 * Real.pi) : ℂ) • uStar E2 v (-2)) f y :=
  rieszTransformL2_toLp_plane v f

/-- **[BDKD06c, §1], p. 1; §2.1, p. 4**: `Δ = ∂∂` in `ℝ₂`. -/
theorem section_1_laplace {f : EuclideanPoint 2 → PlaneAlgebra}
    (hf : CliffordSmooth fun y => planeTransfer.symm (f y)) :
    planeDirac (planeDirac f) = planeLaplacian f :=
  planeDirac_planeDirac hf

/-- **[BDKD06c, §1], p. 2**: `ω = e₁exp(αe₁₂) = exp(−αe₁₂)e₁`, `x = e₁ r exp(αe₁₂) = r exp(−αe₁₂)e₁`. -/
theorem section_1_polar (r α : ℝ) :
    planeVec ![r * Real.cos α, r * Real.sin α] =
        r • (planeGen 0 * planeSpinor (Complex.exp (α * Complex.I))) ∧
      planeVec ![r * Real.cos α, r * Real.sin α] =
        r • (planeSpinor (Complex.exp (-α * Complex.I)) * planeGen 0) :=
  planeVec_polar r α

/-! ### §2: Clifford analysis, pp. 3–6 -/

/-- **[BDKD06c, §2.1], p. 3**: `e₁e₁ = e₂e₂ = 1`. -/
theorem section_2_1_square (j : Fin 2) : planeGen j * planeGen j = 1 :=
  planeGen_mul_self j

/-- **[BDKD06c, §2.1], p. 3**: `e₁e₂ + e₂e₁ = 0` (the printed `e₁e₂ + e₁e₂ = 0` fails,
`section_2_1_printed`). -/
theorem section_2_1_anticommute : planeGen 1 * planeGen 0 = -(planeGen 0 * planeGen 1) :=
  planeGen_one_mul_zero

/-- **[BDKD06c, §2.1], p. 3**: `e₁₂² = −1`, so the spinors `a₀ + a₁₂e₁₂` are `ℂ`. -/
theorem section_2_1_bivector : planeBivector * planeBivector = -1 :=
  planeBivector_mul_planeBivector

/-- **[BDKD06c, §2.1], p. 3**: `xu = x·u + x∧u`, `x·u = xu + yv`, `x∧u = (xv − yu)e₁₂`. -/
theorem section_2_1_product (x u : Fin 2 → ℝ) :
    planeVec x * planeVec u =
      (x 0 * u 0 + x 1 * u 1) • (1 : PlaneAlgebra) + (x 0 * u 1 - x 1 * u 0) • planeBivector :=
  planeVec_mul_planeVec x u

/-- **[BDKD06c, §2.1], p. 3**: `x·u = ½(xu + ux)`. -/
theorem section_2_1_dot (x u : Fin 2 → ℝ) :
    (x 0 * u 0 + x 1 * u 1) • (1 : PlaneAlgebra) =
      (1 / 2 : ℝ) • (planeVec x * planeVec u + planeVec u * planeVec x) :=
  planeVec_dot x u

/-- **[BDKD06c, §2.1], p. 3**: `x∧u = ½(xu − ux)`. -/
theorem section_2_1_wedge (x u : Fin 2 → ℝ) :
    (x 0 * u 1 - x 1 * u 0) • planeBivector =
      (1 / 2 : ℝ) • (planeVec x * planeVec u - planeVec u * planeVec x) :=
  planeVec_wedge x u

/-- **[BDKD06c, §2.1], p. 3**: `x² = |x|²`. -/
theorem section_2_1_square_vector (x : Fin 2 → ℝ) :
    planeVec x * planeVec x = (x 0 ^ 2 + x 1 ^ 2) • (1 : PlaneAlgebra) :=
  planeVec_mul_self x

/-- **[BDKD06c, §2.1], p. 3**: the conjugation is an anti-involution with `x̄ = −x`. -/
theorem section_2_1_conj (x : Fin 2 → ℝ) (a b : PlaneAlgebra) :
    planeConj (planeVec x) = -planeVec x ∧ planeConj (a * b) = planeConj b * planeConj a :=
  ⟨planeConj_planeVec x, planeConj_mul a b⟩

/-- **[BDKD06c, §2.1], p. 4**: `(∂f)‾ = −f̄∂`, so `f` is left monogenic iff `f̄` is right
monogenic. -/
theorem section_2_1_conj_dirac {f : EuclideanPoint 2 → PlaneAlgebra} {x : EuclideanPoint 2}
    (hf : DifferentiableAt ℝ (cliffordCoordinates fun y => planeTransfer.symm (f y)) x) :
    planeConj (planeDirac f x) = -planeRightDirac (fun y => planeConj (f y)) x :=
  planeConj_planeDirac hf

/-- **[BDKD06c, §2.1], p. 4**: `∂ = ω∂_r + (1/r)ωe₁₂∂_α`, `∂_r = ω₁∂ₓ + ω₂∂_y`, `∂_α = x∂_y − y∂ₓ`. -/
theorem section_2_1_polar (f : EuclideanPoint 2 → PlaneAlgebra) {x : EuclideanPoint 2} {r : ℝ}
    (hr : r ^ 2 = x 0 ^ 2 + x 1 ^ 2) (hr0 : r ≠ 0) :
    planeDirac f x = planeVec (r⁻¹ • x) * ((r⁻¹ * x 0) • planePartial 0 f x +
        (r⁻¹ * x 1) • planePartial 1 f x) +
      r⁻¹ • (planeVec (r⁻¹ • x) * planeBivector *
        (x 0 • planePartial 1 f x - x 1 • planePartial 0 f x)) :=
  planeDirac_eq_polar f hr hr0

/-- **[BDKD06c, §2.1], p. 3**: `E = (1/2π)x/|x|²` is the fundamental solution of `∂` in `ℝ₂`: the
distribution of the function `ℓ(E)` (`(1/2π²)U*_{−1,0}`, `P₀ = 1`) and `∂E = δ`. -/
theorem section_2_1_fundamental :
    (∀ ℓ : Module.Dual ℝ PlaneAlgebra,
      IsFunctionDist (((1 / (2 * Real.pi ^ 2) : ℝ) : ℂ) • planeUStarOne (-1) ℓ) fun x =>
        ((ℓ (planeVec (euclideanSpaceEquiv 2 x)) / (2 * Real.pi * ‖x‖ ^ 2) : ℝ) : ℂ)) ∧
      planeDiracLeft (fun ℓ => ((1 / (2 * Real.pi ^ 2) : ℝ) : ℂ) • planeUStarOne (-1) ℓ) =
        fun ℓ => (ℓ 1 : ℂ) • TemperedDistribution.delta (0 : E2) :=
  planeFundamental

/-- **[BDKD06c, §2.1], p. 4**: `P_p = ∂S_{p+1}` is monogenic for a harmonic `S_{p+1}`
(`∂P_p = ΔS_{p+1} = 0` in `ℝ₂`). -/
theorem section_2_1_monogenic {q : E2 → ℝ} (hq : ContDiff ℝ ∞ q) (hΔ : Δ q = 0) :
    planeDirac (planeDirac fun y => q ((euclideanSpaceEquiv 2).symm y) • (1 : PlaneAlgebra)) = 0 :=
  planeDirac_planeDirac_scalar hq hΔ

/-- **[BDKD06c, §2.1], p. 4**: `Q_p = xP_p/|x|^{2p+2}`, the spherical inversion of `P_p`, is left
monogenic in the complement of the origin. -/
theorem section_2_1_Q_monogenic {p : ℕ} {P : Fin 2 → EuclideanPoint 2 → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) {x : EuclideanPoint 2} (hx : x ≠ 0) :
    planeDirac (fun y => euclideanNorm y ^ (-(2 * (p : ℝ) + 2)) •
      (planeVec y * ∑ k, P k y • planeGen k)) x = 0 :=
  hP.planeDirac_outer hx

/-- **[BDKD06c, (2.1)], p. 5**: `F[∂f] = 2πiuF`, in `ℝ₂`. -/
theorem equation_2_1_dirac (A : PlaneDist) (ℓ : Module.Dual ℝ PlaneAlgebra) :
    𝓕 (planeDiracLeft A ℓ) = (2 * Real.pi * Complex.I) • planeMulLeftX (fun ℓ' => 𝓕 (A ℓ')) ℓ :=
  fourier_planeDiracLeft A ℓ

/-- **[BDKD06c, (2.1)], p. 5**: `2πiF[xf] = −∂F`, in `ℝ₂`. -/
theorem equation_2_1_mul (A : PlaneDist) (ℓ : Module.Dual ℝ PlaneAlgebra) :
    (2 * Real.pi * Complex.I) • 𝓕 (planeMulLeftX A ℓ) =
      -planeDiracLeft (fun ℓ' => 𝓕 (A ℓ')) ℓ :=
  fourier_planeMulLeftX A ℓ

/-- **[BDKD06c, (2.1)], p. 5**: `2πiF[fx] = −F∂`, in `ℝ₂`. -/
theorem equation_2_1_mul_right (A : PlaneDist) (ℓ : Module.Dual ℝ PlaneAlgebra) :
    (2 * Real.pi * Complex.I) • 𝓕 (planeMulRightX A ℓ) =
      -planeDiracRight (fun ℓ' => 𝓕 (A ℓ')) ℓ :=
  fourier_planeMulRightX A ℓ

/-- **[BDKD06c, (2.1)], p. 5**: `F[δ] = 1`. -/
theorem equation_2_1_delta :
    𝓕 (TemperedDistribution.delta (0 : E2)) = volume.toTemperedDistribution :=
  TemperedDistribution.fourier_delta_zero

/-- **[BDKD06c, (2.1)], p. 5**: `F[1] = δ`. -/
theorem equation_2_1_one :
    𝓕 (volume.toTemperedDistribution : 𝓢'(E2, ℂ)) = TemperedDistribution.delta 0 :=
  fourier_volume_eq_delta

/-! ### §3: four families of distributions, pp. 6–10 -/

/-- **[BDKD06c, §3], p. 6**: the finite part `⟨Fp x₊^μ, φ⟩ = lim_{ε→0⁺}(∫_ε^∞ x^μφ + ⋯)` for
`−n − 1 < μ < −n`. -/
theorem section_3_finite_part {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    {n : ℕ} {μ : ℝ} (h1 : -(n : ℝ) - 1 < μ) (h2 : n = 0 ∨ μ < -(n : ℝ)) :
    Tendsto (fun ε : ℝ => (∫ x in Ioi ε, x ^ μ * φ x) + ∑ j ∈ Finset.range n,
        iteratedDeriv j φ 0 / (j.factorial : ℝ) * (ε ^ (μ + j + 1) / (μ + j + 1)))
      (𝓝[>] 0) (𝓝 (finitePart n μ φ)) :=
  tendsto_finitePart hφ hc h1 h2

/-- **[BDKD06c, §3], p. 6**: `Fp x₊^μ` is holomorphic off `−1, −2, …`, with simple poles of residue
`(−1)^{n−1}/(n − 1)! δ^{(n−1)}`. -/
theorem section_3_holomorphic {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    (∀ μ : ℂ, -1 < μ.re → DifferentiableAt ℂ
        (fun μ : ℂ => ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ μ * (φ t : ℂ)) μ) ∧
      (∀ μ : ℂ, (∀ n : ℕ, μ ≠ -(n : ℂ) - 1) →
        DifferentiableAt ℂ (finitePartCont fun x => (φ x : ℂ)) μ) ∧
      (∀ μ : ℂ, -1 < μ.re → finitePartCont (fun x => (φ x : ℂ)) μ =
        ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ μ * (φ t : ℂ)) ∧
      (∀ (N : ℕ) (μ : ℝ), -(N : ℝ) - 1 < μ → (N = 0 ∨ μ < -(N : ℝ)) →
        finitePartCont (fun x => (φ x : ℂ)) μ = finitePart N μ φ) ∧
      ∀ n : ℕ, Tendsto (fun μ : ℂ => (μ + n + 1) * finitePartCont (fun x => (φ x : ℂ)) μ)
        (𝓝[≠] (-(n : ℂ) - 1))
        (𝓝 ((-1) ^ n / (n.factorial : ℂ) * ((-1) ^ n * ((iteratedDeriv n φ 0 : ℝ) : ℂ)))) :=
  finitePartCont_ofReal hφ hc

/-- **[BDKD06c, §3], p. 7**: `(d/dx) Fp x₊^μ = μ Fp x₊^{μ−1}`, `μ ≠ 0, −1, …`. -/
theorem section_3_derivative {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    {N : ℕ} {μ : ℝ} (h1 : -(N : ℝ) < μ) (h2 : N = 0 ∨ μ < -(N : ℝ) + 1) :
    -finitePart (N - 1) μ (deriv φ) = μ * finitePart N (μ - 1) φ :=
  finitePart_deriv hφ hc h1 h2

/-- **[BDKD06c, §3], p. 7**: `x Fp x₊^μ = Fp x₊^{μ+1}`, `μ ≠ −1, −2, …`. -/
theorem section_3_multiplication {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (n : ℕ) (μ : ℝ) :
    finitePart n μ (fun x => x * φ x) = finitePart (n - 1) (μ + 1) φ :=
  finitePart_mul_id hφ n μ

/-- **[BDKD06c, §3], p. 7**: the weights of `T_{λ,p}`, `U_{λ,p}`, `V_{λ,p}`, `W_{λ,p}` are `P_p`,
`xP_p`, `P_px`, `xP_px` of `ℝ₂`: `T*_{λ,p} = T*_{λ,ℓ(P_p)}`, read through `ℓ`. -/
theorem section_3_T (p : ℕ) (P : Fin 2 → EuclideanPoint 2 → ℝ) (s : ℂ)
    (ℓ : Module.Dual ℝ PlaneAlgebra) :
    planeTStar p P s ℓ = solidHarmonicTStar E2
      ((fun y => ℓ (∑ k, P k y • planeGen k)) ∘ euclideanSpaceEquiv 2) p s :=
  planeTStar_eq p P s ℓ

/-- **[BDKD06c, §3], p. 7**: `U*_{λ,p} = T*_{λ−1,ℓ(xP_p)}`, read through `ℓ`. -/
theorem section_3_U (p : ℕ) (P : Fin 2 → EuclideanPoint 2 → ℝ) (s : ℂ)
    (ℓ : Module.Dual ℝ PlaneAlgebra) :
    planeUStar p P s ℓ = solidHarmonicTStar E2
      ((fun y => ℓ (planeVec y * ∑ k, P k y • planeGen k)) ∘ euclideanSpaceEquiv 2) (p + 1)
        (s - 1) :=
  planeUStar_eq p P s ℓ

/-- **[BDKD06c, §3], p. 7**: `V*_{λ,p} = T*_{λ−1,ℓ(P_px)}`, read through `ℓ`. -/
theorem section_3_V (p : ℕ) (P : Fin 2 → EuclideanPoint 2 → ℝ) (s : ℂ)
    (ℓ : Module.Dual ℝ PlaneAlgebra) :
    planeVStar p P s ℓ = solidHarmonicTStar E2
      ((fun y => ℓ ((∑ k, P k y • planeGen k) * planeVec y)) ∘ euclideanSpaceEquiv 2) (p + 1)
        (s - 1) :=
  planeVStar_eq p P s ℓ

/-- **[BDKD06c, §3], p. 7**: `W*_{λ,p} = ((λ + 2)/2 + p)/π T*_{λ−2,ℓ(xP_px)}`, read through `ℓ`
(`xP_px` is harmonic at `m = 2`). -/
theorem section_3_W (p : ℕ) (P : Fin 2 → EuclideanPoint 2 → ℝ) (s : ℂ)
    (ℓ : Module.Dual ℝ PlaneAlgebra) :
    planeWStar p P s ℓ = (((s + 2) / 2 + p) / (Real.pi : ℂ)) •
      solidHarmonicTStar E2
        ((fun y => ℓ (planeVec y * (∑ k, P k y • planeGen k) * planeVec y)) ∘ euclideanSpaceEquiv 2)
          (p + 2) (s - 2) :=
  planeWStar_eq p P s ℓ

/-- **[BDKD06c, §3], p. 8**: `T*_{λ,p} = π^{λ/2+p+1}T_{λ,p}/Γ(λ/2 + p + 1)` for real
`λ ≠ −2p − 2l − 2`, coordinate `bₖ`. -/
theorem section_3_normalization_T {p : ℕ} {ι : Type*} [Fintype ι]
    {P : ι → EuclideanPoint 2 → ℝ} {b : ι → EuclideanCliffordAlgebra 2}
    (hP : IsCliffordMonogenicHomogeneous p P b) (hb : LinearIndependent ℝ b)
    {φ : EuclideanPoint 2 → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) (k : ι) {s : ℝ}
    (hs : ∀ l : ℕ, s ≠ -((2 : ℕ) : ℝ) - 2 * p - 2 * l) :
    sphericalTStarCoord 2 p P k s (testSchwartz hφ hcs) =
      radialNormalizer E2 (s + 2 * p) *
        (weightedFinitePart 2 (p % 2) (s + ((2 : ℕ) : ℝ) - 1 + ((2 * (p / 2) : ℕ) : ℝ)) (P k) φ : ℂ) :=
  hP.sphericalTStarCoord_testSchwartz_of_ne hb hφ hcs two_pos k hs

/-- **[BDKD06c, §3], p. 8**: `T*_{−2p−2l−2,p} = (−1)ˡ l! π^{1−l}/(2^{2p+2l}((p + l)!)²) P_p∂^{2p+2l}δ`
in `ℝ₂` (`∂² = Δ`), coordinate `bₖ`, `Γ(1 + p + l) = (p + l)!` (the printed sign `(−1)ᵖ` is that of
`Cl_{0,m}`). -/
theorem section_3_normalization_T_exceptional {p : ℕ} {ι : Type*} [Fintype ι]
    {P : ι → EuclideanPoint 2 → ℝ} {b : ι → EuclideanCliffordAlgebra 2}
    (hP : IsCliffordMonogenicHomogeneous p P b) (hb : LinearIndependent ℝ b)
    {φ : EuclideanPoint 2 → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) (k : ι) (l : ℕ) :
    sphericalTStarCoord 2 p P k (-((2 : ℕ) : ℂ) - 2 * p - 2 * l) (testSchwartz hφ hcs) =
      (-1) ^ l * (l.factorial : ℂ) * ((Real.pi ^ (((2 : ℕ) : ℝ) / 2 - l) /
        (2 ^ (2 * p + 2 * l) * ((p + l).factorial : ℝ) * Real.Gamma ((2 : ℕ) / 2 + p + l)) : ℝ) : ℂ) *
          ((hessianTrace^[p + l] (fun x => P k x * φ x) 0 : ℝ) : ℂ) :=
  hP.sphericalTStarCoord_testSchwartz_exceptional hb hφ hcs two_pos k l

/-- **[BDKD06c, §3], p. 8**: at `p = 0`, `l = 1`, `T*_{−4,0} = −¼Δδ` (`(−1)ˡ`, not the printed `(−1)ᵖ`). -/
theorem section_3_normalization_T_minus_four (φ : 𝓢(E2, ℂ)) :
    tStar E2 (-4) φ = -(1 / 4 : ℂ) * ((fun ψ : 𝓢(E2, ℂ) => Δ ψ)^[1] φ) 0 :=
  tStar_plane_neg_four φ

/-- **[BDKD06c, Proposition 3.2 (i)], p. 8**: `∂T*_{λ,p} = λU*_{λ−1,p}`. -/
theorem proposition_3_2_i_T_left {p : ℕ} {P : Fin 2 → EuclideanPoint 2 → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) (s : ℂ) :
    planeDiracLeft (planeTStar p P s) = fun ℓ => s • planeUStar p P (s - 1) ℓ :=
  hP.planeDiracLeft_planeTStar s

/-- **[BDKD06c, Proposition 3.2 (i)], p. 8**: `T*_{λ,p}∂ = λV*_{λ−1,p}`. -/
theorem proposition_3_2_i_T_right {p : ℕ} {P : Fin 2 → EuclideanPoint 2 → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) (s : ℂ) :
    planeDiracRight (planeTStar p P s) = fun ℓ => s • planeVStar p P (s - 1) ℓ :=
  hP.planeDiracRight_planeTStar s

/-- **[BDKD06c, Proposition 3.2 (i)], p. 8**: `∂W*_{λ,p} = (λ + 2p + 2)V*_{λ−1,p}`. -/
theorem proposition_3_2_i_W_left {p : ℕ} {P : Fin 2 → EuclideanPoint 2 → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) (s : ℂ) :
    planeDiracLeft (planeWStar p P s) = fun ℓ => (s + 2 * p + 2) • planeVStar p P (s - 1) ℓ :=
  hP.planeDiracLeft_planeWStar s

/-- **[BDKD06c, Proposition 3.2 (i)], p. 8**: `W*_{λ,p}∂ = (λ + 2p + 2)U*_{λ−1,p}`. -/
theorem proposition_3_2_i_W_right {p : ℕ} {P : Fin 2 → EuclideanPoint 2 → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) (s : ℂ) :
    planeDiracRight (planeWStar p P s) = fun ℓ => (s + 2 * p + 2) • planeUStar p P (s - 1) ℓ :=
  hP.planeDiracRight_planeWStar s

/-- **[BDKD06c, Proposition 3.2 (ii)], p. 8**: `∂U*_{λ,p} = 2πT*_{λ−1,p}`. -/
theorem proposition_3_2_ii_U_left {p : ℕ} {P : Fin 2 → EuclideanPoint 2 → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) (s : ℂ) :
    planeDiracLeft (planeUStar p P s) = fun ℓ => (2 * Real.pi : ℂ) • planeTStar p P (s - 1) ℓ :=
  hP.planeDiracLeft_planeUStar s

/-- **[BDKD06c, Proposition 3.2 (ii)], p. 8**: `V*_{λ,p}∂ = 2πT*_{λ−1,p}`. -/
theorem proposition_3_2_ii_V_right {p : ℕ} {P : Fin 2 → EuclideanPoint 2 → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) (s : ℂ) :
    planeDiracRight (planeVStar p P s) = fun ℓ => (2 * Real.pi : ℂ) • planeTStar p P (s - 1) ℓ :=
  hP.planeDiracRight_planeVStar s

/-- **[BDKD06c, Proposition 3.2 (ii)], p. 8**: `U*_{λ,p}∂ = 2π(λ − 1)/(λ + 2p + 1) W*_{λ−1,p}`,
`λ ≠ −2p − 1`. -/
theorem proposition_3_2_ii_U_right {p : ℕ} {P : Fin 2 → EuclideanPoint 2 → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) {s : ℂ} (hs : s ≠ -2 * p - 1) :
    planeDiracRight (planeUStar p P s) = fun ℓ =>
      (2 * Real.pi * (s - 1) / (s + 2 * p + 1) : ℂ) • planeWStar p P (s - 1) ℓ :=
  hP.planeDiracRight_planeUStar hs

/-- **[BDKD06c, Proposition 3.2 (ii)], p. 8**: `∂V*_{λ,p} = 2π(λ − 1)/(λ + 2p + 1) W*_{λ−1,p}`,
`λ ≠ −2p − 1`. -/
theorem proposition_3_2_ii_V_left {p : ℕ} {P : Fin 2 → EuclideanPoint 2 → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) {s : ℂ} (hs : s ≠ -2 * p - 1) :
    planeDiracLeft (planeVStar p P s) = fun ℓ =>
      (2 * Real.pi * (s - 1) / (s + 2 * p + 1) : ℂ) • planeWStar p P (s - 1) ℓ :=
  hP.planeDiracLeft_planeVStar hs

/-- **[BDKD06c, Proposition 3.2 (ii)], p. 8**: `U*_{−2p−1,p}∂ = −2π(p + 1)W_{−2p−2,p} +
2πW*_{−2p−2,p}`, on test functions. -/
theorem proposition_3_2_ii_U_right_exceptional {p : ℕ} {P : Fin 2 → EuclideanPoint 2 → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) {φ : EuclideanPoint 2 → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hcs : HasCompactSupport φ) (ℓ : Module.Dual ℝ PlaneAlgebra) :
    planeDiracRight (planeUStar p P (-((2 : ℕ) : ℂ) - 2 * p + 1)) ℓ (testSchwartz hφ hcs) =
      -(2 * Real.pi * ((p : ℂ) + 1)) * (ℓ (planeW p P (-((2 : ℕ) : ℝ) - 2 * p) φ) : ℂ) +
        2 * Real.pi * planeWStar p P (-((2 : ℕ) : ℂ) - 2 * p) ℓ (testSchwartz hφ hcs) :=
  hP.planeDiracRight_planeUStar_neg hφ hcs ℓ

/-- **[BDKD06c, Proposition 3.2 (ii)], p. 8**: `∂V*_{−2p−1,p} = −2π(p + 1)W_{−2p−2,p} +
2πW*_{−2p−2,p}`, on test functions. -/
theorem proposition_3_2_ii_V_left_exceptional {p : ℕ} {P : Fin 2 → EuclideanPoint 2 → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) {φ : EuclideanPoint 2 → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hcs : HasCompactSupport φ) (ℓ : Module.Dual ℝ PlaneAlgebra) :
    planeDiracLeft (planeVStar p P (-((2 : ℕ) : ℂ) - 2 * p + 1)) ℓ (testSchwartz hφ hcs) =
      -(2 * Real.pi * ((p : ℂ) + 1)) * (ℓ (planeW p P (-((2 : ℕ) : ℝ) - 2 * p) φ) : ℂ) +
        2 * Real.pi * planeWStar p P (-((2 : ℕ) : ℂ) - 2 * p) ℓ (testSchwartz hφ hcs) :=
  hP.planeDiracLeft_planeVStar_neg hφ hcs ℓ

/-- **[BDKD06c, Proposition 3.2 (i)], p. 8**, at `p = 0` (`P₀ = 1`): `∂T*_{λ,0} = λU*_{λ−1,0}`. -/
theorem proposition_3_2_i_T_left_one (s : ℂ) :
    planeDiracLeft (planeTStarOne s) = fun ℓ => s • planeUStarOne (s - 1) ℓ :=
  planeDiracLeft_planeTStarOne s

/-- **[BDKD06c, Proposition 3.2 (i)], p. 8**, at `p = 0`: `T*_{λ,0}∂ = λV*_{λ−1,0}`
(`V*_{λ,0} = U*_{λ,0}`). -/
theorem proposition_3_2_i_T_right_one (s : ℂ) :
    planeDiracRight (planeTStarOne s) = fun ℓ => s • planeUStarOne (s - 1) ℓ :=
  planeDiracRight_planeTStarOne s

/-- **[BDKD06c, Proposition 3.2 (ii)], p. 8**, at `p = 0`: `∂U*_{λ,0} = 2πT*_{λ−1,0}`. -/
theorem proposition_3_2_ii_U_left_one (s : ℂ) :
    planeDiracLeft (planeUStarOne s) = fun ℓ => (2 * Real.pi : ℂ) • planeTStarOne (s - 1) ℓ :=
  planeDiracLeft_planeUStarOne s

/-- **[BDKD06c, Proposition 3.2 (ii)], p. 8**, at `p = 0`: `V*_{λ,0}∂ = 2πT*_{λ−1,0}`. -/
theorem proposition_3_2_ii_V_right_one (s : ℂ) :
    planeDiracRight (planeUStarOne s) = fun ℓ => (2 * Real.pi : ℂ) • planeTStarOne (s - 1) ℓ :=
  planeDiracRight_planeUStarOne s

/-- **[BDKD06c, Proposition 3.3], p. 9**: `xT*_{λ,p} = (λ + 2p + 2)/(2π) U*_{λ+1,p}`. -/
theorem proposition_3_3_xT {p : ℕ} {P : Fin 2 → EuclideanPoint 2 → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) (s : ℂ) :
    planeMulLeftX (planeTStar p P s) = fun ℓ =>
      ((s + 2 * p + 2) / (2 * Real.pi) : ℂ) • planeUStar p P (s + 1) ℓ :=
  hP.planeMulLeftX_planeTStar s

/-- **[BDKD06c, Proposition 3.3], p. 9**: `W*_{λ,p}x = (λ + 2p + 2)/(2π) U*_{λ+1,p}`. -/
theorem proposition_3_3_Wx {p : ℕ} {P : Fin 2 → EuclideanPoint 2 → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) (s : ℂ) :
    planeMulRightX (planeWStar p P s) = fun ℓ =>
      ((s + 2 * p + 2) / (2 * Real.pi) : ℂ) • planeUStar p P (s + 1) ℓ :=
  hP.planeMulRightX_planeWStar s

/-- **[BDKD06c, Proposition 3.3], p. 9**: `T*_{λ,p}x = (λ + 2p + 2)/(2π) V*_{λ+1,p}`. -/
theorem proposition_3_3_Tx {p : ℕ} {P : Fin 2 → EuclideanPoint 2 → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) (s : ℂ) :
    planeMulRightX (planeTStar p P s) = fun ℓ =>
      ((s + 2 * p + 2) / (2 * Real.pi) : ℂ) • planeVStar p P (s + 1) ℓ :=
  hP.planeMulRightX_planeTStar s

/-- **[BDKD06c, Proposition 3.3], p. 9**: `xW*_{λ,p} = (λ + 2p + 2)/(2π) V*_{λ+1,p}`. -/
theorem proposition_3_3_xW {p : ℕ} {P : Fin 2 → EuclideanPoint 2 → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) (s : ℂ) :
    planeMulLeftX (planeWStar p P s) = fun ℓ =>
      ((s + 2 * p + 2) / (2 * Real.pi) : ℂ) • planeVStar p P (s + 1) ℓ :=
  hP.planeMulLeftX_planeWStar s

/-- **[BDKD06c, Proposition 3.3], p. 9**: `xU*_{λ,p} = T*_{λ+1,p}`. -/
theorem proposition_3_3_xU {p : ℕ} {P : Fin 2 → EuclideanPoint 2 → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) (s : ℂ) :
    planeMulLeftX (planeUStar p P s) = fun ℓ => planeTStar p P (s + 1) ℓ :=
  hP.planeMulLeftX_planeUStar s

/-- **[BDKD06c, Proposition 3.3], p. 9**: `V*_{λ,p}x = T*_{λ+1,p}`. -/
theorem proposition_3_3_Vx {p : ℕ} {P : Fin 2 → EuclideanPoint 2 → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) (s : ℂ) :
    planeMulRightX (planeVStar p P s) = fun ℓ => planeTStar p P (s + 1) ℓ :=
  hP.planeMulRightX_planeVStar s

/-- **[BDKD06c, Proposition 3.3], p. 9**: `U*_{λ,p}x = W*_{λ+1,p}`. -/
theorem proposition_3_3_Ux {p : ℕ} {P : Fin 2 → EuclideanPoint 2 → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) (s : ℂ) :
    planeMulRightX (planeUStar p P s) = fun ℓ => planeWStar p P (s + 1) ℓ :=
  hP.planeMulRightX_planeUStar s

/-- **[BDKD06c, Proposition 3.3], p. 9**: `xV*_{λ,p} = W*_{λ+1,p}`. -/
theorem proposition_3_3_xV {p : ℕ} {P : Fin 2 → EuclideanPoint 2 → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) (s : ℂ) :
    planeMulLeftX (planeVStar p P s) = fun ℓ => planeWStar p P (s + 1) ℓ :=
  hP.planeMulLeftX_planeVStar s

/-- **[BDKD06c, Proposition 3.4 (i)(a)], p. 9**: `F[T*_{λ,p}] = i^{−p}T*_{−λ−2p−2,p}`. -/
theorem proposition_3_4_i_a {p : ℕ} {P : Fin 2 → EuclideanPoint 2 → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) (s : ℂ) (ℓ : Module.Dual ℝ PlaneAlgebra) :
    𝓕 (planeTStar p P s ℓ) = ((-Complex.I) ^ p) • planeTStar p P (-s - 2 * p - 2) ℓ :=
  hP.fourier_planeTStar s ℓ

/-- **[BDKD06c, Proposition 3.4 (i)(b)], p. 9**: `F[U*_{λ,p}] = i^{−p−1}U*_{−λ−2p−2,p}`. -/
theorem proposition_3_4_i_b {p : ℕ} {P : Fin 2 → EuclideanPoint 2 → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) (s : ℂ) (ℓ : Module.Dual ℝ PlaneAlgebra) :
    𝓕 (planeUStar p P s ℓ) = ((-Complex.I) ^ (p + 1)) • planeUStar p P (-s - 2 * p - 2) ℓ :=
  hP.fourier_planeUStar s ℓ

/-- **[BDKD06c, Proposition 3.4 (i)(c)], p. 9**: `F[V*_{λ,p}] = i^{−p−1}V*_{−λ−2p−2,p}`. -/
theorem proposition_3_4_i_c {p : ℕ} {P : Fin 2 → EuclideanPoint 2 → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) (s : ℂ) (ℓ : Module.Dual ℝ PlaneAlgebra) :
    𝓕 (planeVStar p P s ℓ) = ((-Complex.I) ^ (p + 1)) • planeVStar p P (-s - 2 * p - 2) ℓ :=
  hP.fourier_planeVStar s ℓ

/-- **[BDKD06c, Proposition 3.4 (ii)], p. 9**: `F[W*_{λ,p}] = i^{−p}(λ + 2p + 2)/λ W*_{−λ−2p−2,p}`,
`λ ≠ 0`, for a vector-valued `P_p`. -/
theorem proposition_3_4_ii {p : ℕ} {P : Fin 2 → EuclideanPoint 2 → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) {s : ℂ} (hs : s ≠ 0) (ℓ : Module.Dual ℝ PlaneAlgebra) :
    𝓕 (planeWStar p P s ℓ) =
      ((-Complex.I) ^ p * ((s + 2 * p + 2) / s)) • planeWStar p P (-s - 2 * p - 2) ℓ :=
  hP.fourier_planeWStar hs ℓ

/-- **[BDKD06c, Proposition 3.5], p. 10**: `c(λ, μ) = π Γ(−(λ + μ)/2 − 1)/(Γ(−λ/2)Γ(−μ/2))`. -/
theorem proposition_3_5_c (α β : ℂ) :
    convConst E2 α β = (Real.pi : ℂ) * Complex.Gamma (-(α + β) / 2 - 1) *
      (Complex.Gamma (-α / 2))⁻¹ * (Complex.Gamma (-β / 2))⁻¹ :=
  convConst_plane α β

/-- **[BDKD06c, Proposition 3.5 (i)], p. 9**: `T*_{λ,0} ∗ T*_{μ,0} = c(λ, μ)T*_{λ+μ+2,0}`, a genuine
convolution on [BDKDE06]'s `Ω` where finite. -/
theorem proposition_3_5_i {α β : ℂ}
    (h : (α, β) ∈ convOmegaSet (finrank ℝ E2)) (hdef : ∀ n : ℕ, α + β + finrank ℝ E2 ≠ 2 * n) :
    IsTemperedConvolution (tStar E2 α) (tStar E2 β)
      (convConst E2 α β • tStar E2 (α + β + finrank ℝ E2)) :=
  isTemperedConvolution_tStar_tStar_of_mem h hdef

/-- **[BDKD06c, Proposition 3.5 (ii)], p. 9**: `T*_{λ,0} ∗ U*_{μ,0} = U*_{μ,0} ∗ T*_{λ,0} =
c(λ, μ − 1)U*_{λ+μ+2,0}`, in a direction (`c` symmetric). -/
theorem proposition_3_5_ii (v : E2) {α β : ℂ} (h : (α + 1, β) ∈ convOmegaSet (finrank ℝ E2))
    (hdef : ∀ n : ℕ, α + β + finrank ℝ E2 ≠ 2 * n + 1) :
    IsTemperedConvolution (uStar E2 v α) (tStar E2 β)
        (convConst E2 (α - 1) β • uStar E2 v (α + β + finrank ℝ E2)) ∧
      IsTemperedConvolution (tStar E2 β) (uStar E2 v α)
        (convConst E2 (α - 1) β • uStar E2 v (α + β + finrank ℝ E2)) :=
  isTemperedConvolution_uStar_tStar_of_mem v h hdef

/-- **[BDKD06c, Proposition 3.5 (iii)], p. 9**, with the sign of `ℝ₂`: the scalar part
`∑ⱼ eⱼ²U*_{λ,j} ∗ U*_{μ,j}` of `U*_{λ,0} ∗ U*_{μ,0}` is `2π/(λ + μ + 2) c(λ − 1, μ − 1)T*_{λ+μ+2,0}`
(the printed `−2π` fails, `proposition_3_5_iii_printed`). -/
theorem proposition_3_5_iii {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E2) {α β : ℂ}
    (h : (α + 1, β + 1) ∈ convOmegaSet 2) (hdef : ∀ n : ℕ, α + β + 2 ≠ 2 * n) :
    IsTemperedConvolutionSum (fun i => uStar E2 (b i) α) (fun i => uStar E2 (b i) β)
      ((2 * Real.pi / (α + β + 2) * convConst E2 (α - 1) (β - 1)) • tStar E2 (α + β + 2)) :=
  isTemperedConvolutionSum_uStar_uStar_plane b h hdef

/-! ### §4: the classical 2D Hilbert transform, pp. 10–12 -/

/-- **[BDKD06c, §4], p. 10**: the Hilbert kernel `h = (1/2π) Pv xe₃/|x|³ = (1/2π) Pv ω/r² e₃` belongs
to the `U`-family, `h = (1/2π)U*_{−2,0}e₃`: `lim_{ε→0+} ∫_{|x|>ε} ℓ(h(x))φ(x) dx =
⟨ℓ((1/2π)U*_{−2,0}e₃), φ⟩`. -/
theorem section_4_hilbert_kernel {φ : EuclideanPoint 2 → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hcs : HasCompactSupport φ) (ℓ : Module.Dual ℝ (SigCliffordAlgebra 3 0)) :
    Tendsto (fun ε : ℝ => ((∫ x in {x : EuclideanPoint 2 | ε < euclideanNorm x},
        ℓ (spaceHilbertKernel x) * φ x : ℝ) : ℂ)) (𝓝[>] 0)
      (𝓝 (spaceHilbertFamily ℓ (testSchwartz hφ hcs))) :=
  tendsto_principalValue_spaceHilbertKernel hφ hcs ℓ

/-- **[BDKD06c, §4], p. 11**: the Cauchy kernel `c(x, z) = (1/4π)(xe₃ + z)/|x + ze₃|³` is the
fundamental solution of the Cauchy–Riemann operator `D_x = e₃∂̲` in `ℝ³`: `D_x c = δ`, the points of
`ℝ³` written `(z, x, y)`. -/
theorem section_4_cauchy_kernel :
    spaceCauchyRiemann (Distribution.ofFun (euclideanOpens 3)
      (fun x => spaceCoord (spaceCauchyKernel ((ckVectorPoint 2).symm x))) volume ⊤) = spaceDelta :=
  spaceCauchyRiemann_spaceCauchyKernel

/-- **[BDKD06c, Proposition 4.1, P(1)], p. 11**: `𝓗[f(· − t)](x) = 𝓗[f](x − t)`. -/
theorem proposition_4_1_P1 (f : EuclideanPoint 2 → SigCliffordAlgebra 3 0) (t x : EuclideanPoint 2) :
    spaceHilbertTransform (fun y => f (y - t)) x = spaceHilbertTransform f (x - t) :=
  spaceHilbertTransform_comp_sub f t x

/-- **[BDKD06c, Proposition 4.1, P(2)], p. 11**: `h` is homogeneous of degree `−2`. -/
theorem proposition_4_1_P2_homogeneous {a : ℝ} (ha : 0 < a) (x : EuclideanPoint 2) :
    spaceHilbertKernel (a • x) = (a ^ 2)⁻¹ • spaceHilbertKernel x :=
  spaceHilbertKernel_smul ha x

/-- **[BDKD06c, Proposition 4.1, P(2)], p. 11**: `𝓗[f(a·)](x) = 𝓗[f](ax)`, `a > 0`, for an
`ℝe₃`-valued test function `f = fe₃`. -/
theorem proposition_4_1_P2 {f : EuclideanPoint 2 → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    {a : ℝ} (ha : 0 < a) (x : EuclideanPoint 2) :
    spaceHilbertTransform (fun y => f (a • y) • spaceGen 2) x =
      spaceHilbertTransform (fun y => f y • spaceGen 2) (a • x) :=
  spaceHilbertTransform_comp_smul hf hc ha x

/-- **[BDKD06c, Proposition 4.1, P(3)], p. 11**: the Fourier symbol of `h = (1/2π)U*_{−2,0}e₃` is the
bounded function `H(u) = −iξe₃`, `u = ρξ`, `ξ ∈ S¹`. -/
theorem proposition_4_1_P3 (ℓ : Module.Dual ℝ (SigCliffordAlgebra 3 0)) :
    IsFunctionDist (𝓕 (spaceHilbertFamily ℓ)) fun u => -Complex.I * ((‖u‖ : ℂ) ^ (-1 : ℂ) *
        (ℓ (planeToSpace (planeVec (euclideanSpaceEquiv 2 u)) * spaceGen 2) : ℂ)) :=
  isFunctionDist_fourier_spaceHilbertFamily ℓ

/-- **[BDKD06c, Proposition 4.1, P(3)–P(5)], p. 11**: `𝓗` is bounded on `L₂`: its components `R_j`
are bounded, skew-adjoint and `∑ⱼ R_j² = −1`. -/
theorem proposition_4_1_P3_L2 :
    (∀ (v : E2) (f : Lp ℂ 2 (volume : Measure E2)), ‖rieszTransformL2 E2 v f‖ ≤ ‖v‖ * ‖f‖) ∧
      (∀ (v : E2) (f g : Lp ℂ 2 (volume : Measure E2)),
        ⟪rieszTransformL2 E2 v f, g⟫ = -⟪f, rieszTransformL2 E2 v g⟫) ∧
      (∀ (v w : E2) (f : Lp ℂ 2 (volume : Measure E2)),
        rieszTransformL2 E2 v (rieszTransformL2 E2 w f) =
          rieszTransformL2 E2 w (rieszTransformL2 E2 v f)) ∧
      ∀ {ι : Type} [Fintype ι] (b : OrthonormalBasis ι ℝ E2) (f : Lp ℂ 2 (volume : Measure E2)),
        ∑ i, rieszTransformL2 E2 (b i) (rieszTransformL2 E2 (b i) f) = -f :=
  rieszTransformL2_properties

/-- **[BDKD06c, Proposition 4.1, P(4)], p. 11**: `𝓗² = 1` on the symbol, `(−iξe₃)² = 1`: `(ξe₃)² = −1`
for `ξ ∈ S¹`. -/
theorem proposition_4_1_P4 {ξ : Fin 2 → ℝ} (hξ : ξ 0 ^ 2 + ξ 1 ^ 2 = 1) :
    planeToSpace (planeVec ξ) * spaceGen 2 * (planeToSpace (planeVec ξ) * spaceGen 2) = -1 :=
  planeToSpace_planeVec_mul_spaceGen_two_sq hξ

/-- **[BDKD06c, Proposition 4.1, P(6)], p. 11**: `c(x, 0±) = ±½δ + ½h`, `h = (1/2π)U*_{−2,0}e₃`, on
test functions: `∫ ℓ(c(x, z))φ(x) dx → ±½ℓ(1)φ(0) + ½⟨ℓ(h), φ⟩` as `z → 0±`. -/
theorem proposition_4_1_P6 {φ : EuclideanPoint 2 → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ)
    (ℓ : Module.Dual ℝ (SigCliffordAlgebra 3 0)) :
    Tendsto (fun z : ℝ => ((∫ x, ℓ (spaceCauchyKernel (z, x)) * φ x : ℝ) : ℂ)) (𝓝[>] 0)
        (𝓝 ((1 / 2 : ℂ) * ((ℓ 1 * φ 0 : ℝ) : ℂ) +
          (1 / 2 : ℂ) * spaceHilbertFamily ℓ (testSchwartz hφ hcs))) ∧
      Tendsto (fun z : ℝ => ((∫ x, ℓ (spaceCauchyKernel (z, x)) * φ x : ℝ) : ℂ)) (𝓝[<] 0)
        (𝓝 (-((1 / 2 : ℂ) * ((ℓ 1 * φ 0 : ℝ) : ℂ)) +
          (1 / 2 : ℂ) * spaceHilbertFamily ℓ (testSchwartz hφ hcs))) :=
  tendsto_spaceCauchyKernel_pairing hφ hcs ℓ

/-- **[BDKD06c, §4], p. 11**: the Plemelj–Sokhotzki formulae `C^±[f] = ±½f + ½𝓗[f]` for an
`ℝe₃`-valued test function `f = fe₃`, `C[f](x, z) = ∫ c(x − y, z)f(y) dV(y)`. -/
theorem section_4_plemelj {f : EuclideanPoint 2 → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (x : EuclideanPoint 2) :
    Tendsto (fun z : ℝ => ∫ y, spaceCoord (spaceCauchyKernel (z, x - y) * (f y • spaceGen 2)))
        (𝓝[>] 0) (𝓝 (spaceCoord ((1 / 2 : ℝ) • (f x • spaceGen 2) +
          (1 / 2 : ℝ) • spaceHilbertTransform (fun y => f y • spaceGen 2) x))) ∧
      Tendsto (fun z : ℝ => ∫ y, spaceCoord (spaceCauchyKernel (z, x - y) * (f y • spaceGen 2)))
        (𝓝[<] 0) (𝓝 (spaceCoord (-(1 / 2 : ℝ) • (f x • spaceGen 2) +
          (1 / 2 : ℝ) • spaceHilbertTransform (fun y => f y • spaceGen 2) x))) :=
  tendsto_spaceCauchyTransform_plemelj hf hc x

/-! ### §5.1: the first generalization, pp. 12–14 -/

/-- **[BDKD06c, (5.1)], p. 12**: `T_{−p−2,p} = Fp P_p(ω)/r² = Pv P_p(ω)/r²`, `p ≥ 1`, in `ℝ₂`. -/
theorem equation_5_1_T {p : ℕ} (hp : 1 ≤ p) {P : Fin 2 → EuclideanPoint 2 → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) {φ : EuclideanPoint 2 → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) (ℓ : Module.Dual ℝ PlaneAlgebra) :
    Tendsto (fun ε : ℝ => ∫ y in {y : EuclideanPoint 2 | ε < euclideanNorm y},
        euclideanNorm y ^ (-((2 : ℕ) : ℝ)) *
          (ℓ (∑ k, P k ((euclideanNorm y)⁻¹ • y) • planeGen k) * φ y))
      (𝓝[>] 0) (𝓝 (ℓ (planeT p P (-((2 : ℕ) : ℝ) - p) φ))) :=
  hP.tendsto_planeT_principalValue hp hφ hcs ℓ

/-- **[BDKD06c, (5.1)], p. 12**: `U_{−p−2,p} = Fp ωP_p(ω)/r² = Pv ωP_p(ω)/r²` in `ℝ₂`. -/
theorem equation_5_1_U {p : ℕ} {P : Fin 2 → EuclideanPoint 2 → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) {φ : EuclideanPoint 2 → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) (ℓ : Module.Dual ℝ PlaneAlgebra) :
    Tendsto (fun ε : ℝ => ∫ y in {y : EuclideanPoint 2 | ε < euclideanNorm y},
        euclideanNorm y ^ (-((2 : ℕ) : ℝ)) *
          (ℓ (planeVec ((euclideanNorm y)⁻¹ • y) *
            ∑ k, P k ((euclideanNorm y)⁻¹ • y) • planeGen k) * φ y))
      (𝓝[>] 0) (𝓝 (ℓ (planeU p P (-((2 : ℕ) : ℝ) - p) φ))) :=
  hP.tendsto_planeU_principalValue hφ hcs ℓ

/-- **[BDKD06c, (5.1)], p. 12**: `V_{−p−2,p} = Fp P_p(ω)ω/r² = Pv P_p(ω)ω/r²` in `ℝ₂`. -/
theorem equation_5_1_V {p : ℕ} {P : Fin 2 → EuclideanPoint 2 → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) {φ : EuclideanPoint 2 → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) (ℓ : Module.Dual ℝ PlaneAlgebra) :
    Tendsto (fun ε : ℝ => ∫ y in {y : EuclideanPoint 2 | ε < euclideanNorm y},
        euclideanNorm y ^ (-((2 : ℕ) : ℝ)) *
          (ℓ ((∑ k, P k ((euclideanNorm y)⁻¹ • y) • planeGen k) *
            planeVec ((euclideanNorm y)⁻¹ • y)) * φ y))
      (𝓝[>] 0) (𝓝 (ℓ (planeV p P (-((2 : ℕ) : ℝ) - p) φ))) :=
  hP.tendsto_planeV_principalValue hφ hcs ℓ

/-- **[BDKD06c, (5.1)], p. 12**: `W_{−p−2,p} = Fp ωP_p(ω)ω/r² = Pv ωP_p(ω)ω/r²`, `p ≥ 1`, in `ℝ₂`. -/
theorem equation_5_1_W {p : ℕ} (hp : 1 ≤ p) {P : Fin 2 → EuclideanPoint 2 → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) {φ : EuclideanPoint 2 → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) (ℓ : Module.Dual ℝ PlaneAlgebra) :
    Tendsto (fun ε : ℝ => ∫ y in {y : EuclideanPoint 2 | ε < euclideanNorm y},
        euclideanNorm y ^ (-((2 : ℕ) : ℝ)) *
          (ℓ (planeVec ((euclideanNorm y)⁻¹ • y) *
            (∑ k, P k ((euclideanNorm y)⁻¹ • y) • planeGen k) *
              planeVec ((euclideanNorm y)⁻¹ • y)) * φ y))
      (𝓝[>] 0) (𝓝 (ℓ (planeW p P (-((2 : ℕ) : ℝ) - p) φ))) :=
  hP.tendsto_planeW_principalValue hp hφ hcs ℓ

/-- **[BDKD06c, (5.2)], p. 12**, in `ℝ₂` and for the numerators: `xP_p + P_px = 2(x·P_p) =
2(p + 1)S_{p+1}`, so `Pv S_{p+1}(ω)/r² = (U_{−p−2,p} + V_{−p−2,p})/(2(p + 1))` (the printed `−`
fails, `equation_5_2_S_printed`). -/
theorem equation_5_2_S (x u : Fin 2 → ℝ) :
    planeVec x * planeVec u + planeVec u * planeVec x =
      (2 * (x 0 * u 0 + x 1 * u 1)) • (1 : PlaneAlgebra) :=
  planeVec_mul_add_mul_planeVec x u

/-- **[BDKD06c, (5.2)], p. 12**, in `ℝ₂` and for the numerators: `xP_px + |x|²P_p = 2(x·P_p)x`, so
`Pv ωS_{p+1}(ω)/r² = (W_{−p−2,p} + T_{−p−2,p})/(2(p + 1))` (the printed `−(W − T)` fails,
`equation_5_2_omegaS_printed`). -/
theorem equation_5_2_omegaS (x u : Fin 2 → ℝ) :
    planeVec x * planeVec u * planeVec x + (x 0 ^ 2 + x 1 ^ 2) • planeVec u =
      (2 * (x 0 * u 0 + x 1 * u 1)) • planeVec x :=
  planeVec_mul_mul_add x u

/-- **[BDKD06c, §5.1], p. 12**: the cancellation `∫_0^{2π} Ω(ω) dα = 0` for `Ω(ω)` either of
`P_p(ω)`, `ωP_p(ω)`, `P_p(ω)ω`, `ωP_p(ω)ω`, in `ℝ₂`. -/
theorem section_5_1_cancellation {p : ℕ} (hp : 1 ≤ p) {P : Fin 2 → EuclideanPoint 2 → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) :
    ∑ k, (∫ u, P k (euclideanSpaceEquiv 2 u) ∂sphereMeasure 2) • planeGen k = 0 ∧
      ∑ i, ∑ k, (∫ u, (euclideanSpaceEquiv 2 u) i * P k (euclideanSpaceEquiv 2 u)
        ∂sphereMeasure 2) • (planeGen i * planeGen k) = 0 ∧
      ∑ i, ∑ k, (∫ u, (euclideanSpaceEquiv 2 u) i * P k (euclideanSpaceEquiv 2 u)
        ∂sphereMeasure 2) • (planeGen k * planeGen i) = 0 ∧
      ∑ i, ∑ k, ∑ j, (∫ u, (euclideanSpaceEquiv 2 u) i * P k (euclideanSpaceEquiv 2 u) *
        (euclideanSpaceEquiv 2 u) j ∂sphereMeasure 2) •
          (planeGen i * planeGen k * planeGen j) = 0 :=
  hP.sum_integral_sphere_planeKernels hp

/-- **[BDKD06c, §5.1], p. 12**: `F[T_{−p−2,p}] = i^{−p}(2π/p)P_p(ω)` in `ℝ₂`,
`2π/p = πΓ(p/2)/Γ((2 + p)/2)`. -/
theorem section_5_1_symbol_T {p : ℕ} (hp : 1 ≤ p) {P : Fin 2 → EuclideanPoint 2 → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) (ℓ : Module.Dual ℝ PlaneAlgebra) :
    HasPrincipalValueFourier 2 (fun x => ℓ (∑ k, P k x • planeGen k)) fun x =>
      (-Complex.I) ^ p * ((π ^ (((2 : ℕ) : ℝ) / 2) * Real.Gamma ((p : ℝ) / 2) /
        Real.Gamma ((((2 : ℕ) : ℝ) + p) / 2) : ℝ) : ℂ) * ℓ (∑ k, P k x • planeGen k) :=
  hP.hasPrincipalValueFourier_planeT hp ℓ

/-- **[BDKD06c, §5.1], p. 12**: `F[U_{−p−2,p}] = i^{−p−1}(2π/(p + 1))ωP_p(ω)` in `ℝ₂`,
`2π/(p + 1) = πΓ((p + 1)/2)/Γ((p + 3)/2)`. -/
theorem section_5_1_symbol_U {p : ℕ} {P : Fin 2 → EuclideanPoint 2 → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) (ℓ : Module.Dual ℝ PlaneAlgebra) :
    HasPrincipalValueFourier 2 (fun x => ℓ (planeVec x * ∑ k, P k x • planeGen k)) fun x =>
      (-Complex.I) ^ (p + 1) * ((π ^ (((2 : ℕ) : ℝ) / 2) * Real.Gamma (((p : ℝ) + 1) / 2) /
        Real.Gamma ((((2 : ℕ) : ℝ) + p + 1) / 2) : ℝ) : ℂ) *
          ℓ (planeVec x * ∑ k, P k x • planeGen k) :=
  hP.hasPrincipalValueFourier_planeU ℓ

/-- **[BDKD06c, §5.1], p. 12**: `F[V_{−p−2,p}] = i^{−p−1}(2π/(p + 1))P_p(ω)ω` in `ℝ₂`. -/
theorem section_5_1_symbol_V {p : ℕ} {P : Fin 2 → EuclideanPoint 2 → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) (ℓ : Module.Dual ℝ PlaneAlgebra) :
    HasPrincipalValueFourier 2 (fun x => ℓ ((∑ k, P k x • planeGen k) * planeVec x)) fun x =>
      (-Complex.I) ^ (p + 1) * ((π ^ (((2 : ℕ) : ℝ) / 2) * Real.Gamma (((p : ℝ) + 1) / 2) /
        Real.Gamma ((((2 : ℕ) : ℝ) + p + 1) / 2) : ℝ) : ℂ) *
          ℓ ((∑ k, P k x • planeGen k) * planeVec x) :=
  hP.hasPrincipalValueFourier_planeV ℓ

/-- **[BDKD06c, §5.1], p. 12**: `F[W_{−p−2,p}] = i^{−p−2}(2π/(p + 2))ωP_p(ω)ω` in `ℝ₂`, `p ≥ 1`, in
the form `i^{−p}πΓ(p/2)/((2 + p)Γ((2 + p)/2)) · (−p)ωP_p(ω)ω` (`= i^{−p−2}(2π/(p + 2))`). -/
theorem section_5_1_symbol_W {p : ℕ} (hp : 1 ≤ p) {P : Fin 2 → EuclideanPoint 2 → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) (ℓ : Module.Dual ℝ PlaneAlgebra) :
    HasPrincipalValueFourier 2
      (fun x => ℓ (planeVec x * (∑ k, P k x • planeGen k) * planeVec x)) fun x =>
        (-Complex.I) ^ p * ((π ^ (((2 : ℕ) : ℝ) / 2) * Real.Gamma ((p : ℝ) / 2) /
          ((((2 : ℕ) : ℝ) + p) * Real.Gamma ((((2 : ℕ) : ℝ) + p) / 2)) : ℝ) : ℂ) *
          ((-(p : ℝ)) * ℓ (planeVec x * (∑ k, P k x • planeGen k) * planeVec x) : ℝ) :=
  hP.hasPrincipalValueFourier_planeW hp ℓ

/-- **[BDKD06c, §5.1], p. 12**: `T_{−p−2,p} ∗` is a bounded operator on `L₂`: the symbol of
`T*_{−p−2,p}` (a positive multiple of `T_{−p−2,p}`) is a bounded measurable function and its Fourier
multiplier is bounded, read through `ℓ` in `ℝ₂`. -/
theorem section_5_1_L2_bounded {p : ℕ} {P : Fin 2 → EuclideanPoint 2 → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) (ℓ : Module.Dual ℝ PlaneAlgebra) :
    ∃ (σ : E2 → ℂ) (C : ℝ),
      IsFunctionDist (𝓕 (planeTStar p P (-2 - p) ℓ)) σ ∧ Measurable σ ∧ (∀ ξ, ‖σ ξ‖ ≤ C) ∧
        ∀ f : Lp ℂ 2 (volume : Measure E2), ‖fourierMultiplierL2 σ f‖ ≤ C * ‖f‖ :=
  hP.planeTStar_symbol_bounded ℓ

/-- **[BDKD06c, Example 5.7], p. 15**: for `P_n = Re(zⁿ)e₁ − Im(zⁿ)e₂`, `U*_{λ,n}` has the weight
`ℓ((x − ye₁₂)^{n+1})`, so `h_n = (2/a_{3,n})ē₃U*_{−2n−2,n} = (2/a_{3,n})ē₃ Fp (x − ye₁₂)^{n+1}/r^{2n+3}`. -/
theorem example_5_7 (n : ℕ) (s : ℂ) (ℓ : Module.Dual ℝ PlaneAlgebra) :
    planeUStar n ![fun y => ((⟨y 0, y 1⟩ : ℂ) ^ n).re, fun y => -((⟨y 0, y 1⟩ : ℂ) ^ n).im] s ℓ =
      solidHarmonicTStar E2
        ((fun y => ℓ (planeSpinor ((starRingEnd ℂ) ((⟨y 0, y 1⟩ : ℂ) ^ (n + 1))))) ∘
          euclideanSpaceEquiv 2) (n + 1) (s - 1) :=
  planeUStar_example n s ℓ

/-- **[BDKD06c, (5.3)], p. 13**: `T_{−p−2,p} ∗ T_{−p−2,p} = c T_{−2,p}P_p(∂)`, `p ≥ 1`, a genuine
convolution of `ℝ₂`-valued distributions (coordinatewise in the basis `ψ(e_A)`; the constant
`(−1)ᵖπ/(2^{p−2}p²Γ(p))` in Gamma form). -/
theorem equation_5_3 {p : ℕ} (hp : 1 ≤ p) {P : Fin 2 → EuclideanPoint 2 → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) :
    IsPlaneConvolution
      (fun ℓ => (Complex.Gamma ((p : ℂ) / 2) / (Real.pi : ℂ) ^ ((p : ℂ) / 2)) •
        planeTStar p P (-((2 : ℕ) : ℂ) - p) ℓ)
      (fun ℓ => (Complex.Gamma ((p : ℂ) / 2) / (Real.pi : ℂ) ^ ((p : ℂ) / 2)) •
        planeTStar p P (-((2 : ℕ) : ℂ) - p) ℓ)
      (fun ℓ => ((-1) ^ p / 2 ^ p * (Real.pi : ℂ) ^ (((2 : ℕ) : ℂ) / 2) *
          Complex.Gamma (((2 : ℕ) : ℂ) / 2) / Complex.Gamma p *
            (Complex.Gamma ((p : ℂ) / 2) / Complex.Gamma ((((2 : ℕ) : ℂ) + p) / 2)) ^ 2) •
        planePolyDerivRight P p (fun ℓ => (Complex.Gamma p / (Real.pi : ℂ) ^ p) •
          planeTStar p P (-((2 : ℕ) : ℂ)) ℓ) ℓ) :=
  hP.isPlaneConvolution_hilbertT hp

/-- **[BDKD06c, Example 5.1], p. 13**: `P̃₂ = −(1/π)(x + ye₁₂)² = −2(x² − y²)/(2π) − 4xy/(2π) e₁₂`,
in polar form `−(1/π)r² exp(2αe₁₂)` (the printed `exp(αe₁₂)` fails, `example_5_1_printed`); the
`n`-th power is Example 5.2's `(x + ye₁₂)ⁿ = rⁿexp(nαe₁₂)`. -/
theorem example_5_2_polar (n : ℕ) (r α : ℝ) :
    planeSpinor (⟨r * Real.cos α, r * Real.sin α⟩ ^ n) =
      r ^ n • (Real.cos (n * α) • (1 : PlaneAlgebra) + Real.sin (n * α) • planeBivector) :=
  planeSpinor_pow_polar n r α

/-- **[BDKD06c, Examples 5.1–5.2], pp. 13–14**: `P̃_n = P_nē₁`, `P_n = (x + ye₁₂)ⁿe₁ =
Re(zⁿ)e₁ − Im(zⁿ)e₂` is vector valued. -/
theorem example_5_2_vector (w : ℂ) :
    planeSpinor w = planeVec ![w.re, -w.im] * planeGen 0 :=
  planeSpinor_eq_vec_mul_gen_zero w

/-- **[BDKD06c, Examples 5.2, 5.7], pp. 14–15**: `xP_n(x) = x(x + ye₁₂)ⁿe₁ = (x − ye₁₂)^{n+1}`, so
`U_{−n−2,n} = Pv exp(−(n + 1)αe₁₂)/r²` and `h_n = (2/a_{3,n})ē₃ Fp (x − ye₁₂)^{n+1}/r^{2n+3}`. -/
theorem example_5_2_U (x : Fin 2 → ℝ) (w : ℂ) :
    planeVec x * (planeSpinor w * planeGen 0) = planeSpinor ((starRingEnd ℂ) (⟨x 0, x 1⟩ * w)) :=
  planeVec_mul_spinor_mul_gen x w

/-- **[BDKD06c, Example 5.2], p. 14**: `exp(nαe₁₂)e₁ = e₁exp(−nαe₁₂)`. -/
theorem example_5_2_T (w : ℂ) :
    planeGen 0 * planeSpinor w = planeSpinor ((starRingEnd ℂ) w) * planeGen 0 :=
  planeGen_zero_mul_planeSpinor w

/-! ### §5.2: the second generalization, pp. 14–16 -/

/-- **[BDKD06c, Proposition 5.3 (i)], p. 14**: `lim_{|x̲|→∞} c_p(x̲) = 0`, read through `ℓ`, for
`P_p = P₁e₁ + P₂e₂`, the point `x̲ = x + ze₃` written `(z, x)` (the printed `c_p ∈ L₁^loc(ℝ³; ℝ₃)`
fails, `proposition_5_3_i_printed`). -/
theorem proposition_5_3_i {p : ℕ} {P : Fin 2 → EuclideanPoint 2 → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) (ℓ : Module.Dual ℝ (SigCliffordAlgebra 3 0)) :
    Tendsto (fun q : ℝ × E2 => ℓ (spaceGeneralizedCauchyKernel p
      (fun x => planeToSpace (∑ k, P k (euclideanSpaceEquiv 2 x) • planeGen k)) q))
      (cocompact _) (𝓝 0) :=
  hP.tendsto_spaceGeneralizedCauchyKernel_cocompact ℓ

/-- **[BDKD06c, Proposition 5.3 (ii)], p. 14**: `D_xc_p = P_p(∂)δ` in `ℝ³`, `D_x = e₃∂̲`, for
`P_p = P₁e₁ + P₂e₂`, the points of `ℝ³` written `(z, x, y)`. -/
theorem proposition_5_3_ii {p : ℕ} {P : Fin 2 → EuclideanPoint 2 → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) :
    spaceCauchyRiemannTempered (spaceGeneralizedCauchyFamily p P) = spacePolyDeltaThree p P :=
  hP.spaceCauchyRiemannTempered_spaceGeneralizedCauchyFamily

/-- **[BDKD06c, Proposition 5.3 (iii)], p. 14**: for `p = 0`, `P₀ = 1`, `c₀` is the Cauchy kernel
`c`. -/
theorem proposition_5_3_iii (q : ℝ × EuclideanSpace ℝ (Fin 2)) :
    spaceGeneralizedCauchyKernel 0 (fun _ => 1) q = spaceCauchyKernel (q.1, euclideanSpaceEquiv 2 q.2) :=
  spaceGeneralizedCauchyKernel_zero q

/-- **[BDKD06c, §5.2], p. 14**: `E_p = (1/(πa_{2,p}))U*_{−2p−1,p}` is a generalized fundamental solution
of the Dirac operator in `ℝ₂`, `∂E_p = P_p(∂)δ`. -/
theorem section_5_2_fundamental {p : ℕ} {P : Fin 2 → EuclideanPoint 2 → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) :
    planeDiracLeft (fun ℓ => (1 / (Real.pi * cauchyConst 2 p : ℂ)) •
      planeUStar p P (-((2 : ℕ) : ℂ) - 2 * p + 1) ℓ) = planePolyDelta p P :=
  hP.planeDiracLeft_fundamentalP

/-- **[BDKD06c, Proposition 5.5], p. 15**: `c_p(x, 0±) = ±½P_p(∂)δ + ½h_p`, `h_p = (2/a_{3,p})ē₃U*_{−2p−2,p}`,
for `P_p = P₁e₁ + P₂e₂`, read through `ℓ`, on every Schwartz function. -/
theorem proposition_5_5 {p : ℕ} {P : Fin 2 → EuclideanPoint 2 → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) (ℓ : Module.Dual ℝ (SigCliffordAlgebra 3 0))
    (φ : 𝓢(E2, ℂ)) :
    Tendsto (fun z : ℝ => ∫ x, (ℓ (spaceGeneralizedCauchyKernel p
        (fun x => planeToSpace (∑ k, P k (euclideanSpaceEquiv 2 x) • planeGen k)) (z, x)) : ℂ) * φ x)
      (𝓝[>] 0) (𝓝 ((1 / 2 : ℂ) * spacePolyDelta p P ℓ φ + (1 / 2 : ℂ) * spaceHilbertPFamily p P ℓ φ)) ∧
    Tendsto (fun z : ℝ => ∫ x, (ℓ (spaceGeneralizedCauchyKernel p
        (fun x => planeToSpace (∑ k, P k (euclideanSpaceEquiv 2 x) • planeGen k)) (z, x)) : ℂ) * φ x)
      (𝓝[<] 0) (𝓝 (-((1 / 2 : ℂ) * spacePolyDelta p P ℓ φ) +
        (1 / 2 : ℂ) * spaceHilbertPFamily p P ℓ φ)) :=
  tendsto_spaceGeneralizedCauchyKernel hP ℓ φ

/-- **[BDKD06c, §5.2], p. 15**: `F[h_p] = (2/a_{3,p})i^{−p−1}ē₃U*_{0,p}`. -/
theorem section_5_2_symbol {p : ℕ} {P : Fin 2 → EuclideanPoint 2 → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) (ℓ : Module.Dual ℝ (SigCliffordAlgebra 3 0)) :
    𝓕 (spaceHilbertPFamily p P ℓ) =
      ((2 / (cauchyConst 3 p : ℂ)) * Complex.I ^ (-(p : ℤ) - 1)) •
        planeUStar p P 0 (ℓ ∘ₗ LinearMap.mulLeft ℝ (-spaceGen 2) ∘ₗ planeToSpace.toLinearMap) :=
  fourier_spaceHilbertPFamily hP ℓ

/-- **[BDKD06c, §5.2], p. 15**: the symbol of `h_p` is a polynomial of degree `p` times the bounded
`−iωe₃`, so `𝓗_p : W₂ⁿ → W₂^{n−p}`, `n ≥ p`, is bounded, for `f = ∑_A f_Ae_A` `ℝ₃`-valued. -/
theorem section_5_2_sobolev {p n : ℕ} (hpn : p ≤ n) {P : Fin 2 → EuclideanPoint 2 → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) (ℓ : Module.Dual ℝ (SigCliffordAlgebra 3 0)) :
    ∃ C, 0 ≤ C ∧ ∀ (u : Finset (Fin 3) → 𝓢'(E2, ℂ)) (û : Finset (Fin 3) → E2 → ℂ),
      (∀ J, IsFunctionDist (𝓕 (u J)) (û J)) →
      (∀ J, MemLp (fun ξ => (sobolevWeight n ξ : ℂ) * û J ξ) 2) →
      ∃ W : SpaceDist, IsSpaceConvolution (spaceHilbertPFamily p P) (spaceOfCoords u) W ∧
        (∀ ℓ', TemperedDistribution.MemSobolev ((n : ℝ) - p) 2 (W ℓ')) ∧
        ∃ ŵ : E2 → ℂ, IsFunctionDist (𝓕 (W ℓ)) ŵ ∧
          eLpNorm (fun ξ => (sobolevWeight ((n : ℝ) - p) ξ : ℂ) * ŵ ξ) 2 ≤
            ENNReal.ofReal C * ∑ J, eLpNorm (fun ξ => (sobolevWeight n ξ : ℂ) * û J ξ) 2 :=
  hP.spaceHilbertPFamily_conv_sobolev_bound (by exact_mod_cast hpn) ℓ

/-- **[BDKD06c, Proposition 5.6], p. 15**: the generalized Cauchy transform maps `W₂ⁿ`, `n ≥ p`, into
the Hardy space `H²(ℝ³₊; ℝ₃)`: for `f = ∑_A f_Ae_A ∈ W₂ⁿ`, the boundary value `½P_p(∂)f + ½𝓗_p[f]` is
square integrable and fixed by `𝓗`. -/
theorem proposition_5_6 {p n : ℕ} (hpn : p ≤ n) {P : Fin 2 → EuclideanPoint 2 → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) {u : Finset (Fin 3) → 𝓢'(E2, ℂ)}
    (hu : IsCoordSobolev 2 n u) :
    ∃ W : SpaceDist, IsSpaceConvolution (spaceHilbertPFamily p P) (spaceOfCoords u) W ∧
      IsSpaceHardyBoundary fun ℓ =>
        (1 / 2 : ℂ) • polyDerivLeft 2 P (fun k => spaceGen (Fin.castSucc k)) p (spaceOfCoords u) ℓ +
          (1 / 2 : ℂ) • W ℓ :=
  hP.spaceHilbertPFamily_conv_mem_hardy (by exact_mod_cast hpn) hu

/-- **[BDKD06c, Remark 5.8], p. 16**, with the constants corrected: `h_p = ē₃c∂ᵖT_{−p−2,p}` (odd `p`),
`h_p = ē₃c∂ᵖU_{−p−2,p}` (even `p`), `T_{−p−2,p} = Γ(p/2)/π^{p/2}T*_{−p−2,p}`,
`U_{−p−2,p} = Γ((p + 1)/2)/π^{(p+1)/2}U*_{−p−2,p}` of `ℝ_{2,0}`, read through `ℓ(h_p) =
ℓ(ē₃ ·)(c∂ᵖT)` (the printed constants fail, `remark_5_8_printed`). -/
theorem remark_5_8 {p : ℕ} {P : Fin 2 → EuclideanPoint 2 → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) :
    (Odd p → spaceHilbertPFamily p P = fun ℓ =>
      (((-1) ^ (p / 2) * (Real.Gamma ((((2 : ℕ) : ℝ) + p) / 2) /
          (Real.pi ^ (((2 : ℕ) : ℝ) / 2) * Real.Gamma ((p : ℝ) / 2))) : ℝ) : ℂ) •
        planeDiracLeft^[p] (fun ℓ =>
          ((Real.Gamma ((p : ℝ) / 2) / Real.pi ^ ((p : ℝ) / 2) : ℝ) : ℂ) •
            planeTStar p P (-((2 : ℕ) : ℂ) - p) ℓ) (spaceBarE3Dual ℓ)) ∧
    (Even p → spaceHilbertPFamily p P = fun ℓ =>
      (((-1) ^ (p / 2) * (Real.Gamma ((((2 : ℕ) : ℝ) + p + 1) / 2) /
          (Real.pi ^ (((2 : ℕ) : ℝ) / 2) * Real.Gamma (((p : ℝ) + 1) / 2))) : ℝ) : ℂ) •
        planeDiracLeft^[p] (fun ℓ =>
          ((Real.Gamma (((p : ℝ) + 1) / 2) / Real.pi ^ (((p : ℝ) + 1) / 2) : ℝ) : ℂ) •
            planeUStar p P (-((2 : ℕ) : ℂ) - p) ℓ) (spaceBarE3Dual ℓ)) :=
  hP.spaceHilbertPFamily_eq_iterate

/-- **[BDKD06c, §2.2], p. 4**: `e₃e₃ = 1` and the generators of `ℝ₃` square to `1`. -/
theorem section_2_2_square (j : Fin 3) : spaceGen j * spaceGen j = 1 :=
  spaceGen_mul_self j

/-- **[BDKD06c, §2.2], p. 4**: `e₁e₃ + e₃e₁ = 0`, `e₂e₃ + e₃e₂ = 0` (and `e₁e₂ + e₂e₁ = 0`). -/
theorem section_2_2_anticommute {i j : Fin 3} (h : i ≠ j) :
    spaceGen i * spaceGen j + spaceGen j * spaceGen i = 0 :=
  spaceGen_anticommute h

/-- **[BDKD06c, §2.2], p. 4**: `(1, e₁, e₂, e₃, e₁₂, e₁₃, e₂₃, e₁₂₃)` is a basis of `ℝ₃`. -/
theorem section_2_2_basis : Module.finrank ℝ (SigCliffordAlgebra 3 0) = 8 :=
  finrank_spaceAlgebra

/-- **[BDKD06c, §2.2], p. 4**: `x̲ = xe₁ + ye₂ + ze₃ = x + ze₃`. -/
theorem section_2_2_vector (x y z : ℝ) :
    CliffordAlgebra.ι (sigQuadraticForm 3 0) (![x, y, z], 0) =
      x • spaceGen 0 + y • spaceGen 1 + z • spaceGen 2 :=
  spaceVec_eq x y z

/-- **[BDKD06c, §2.3], p. 5**: "The Hardy spaces `H²(ℝ³₊; ℝ₃)` and `H²(ℝ²; ℝ₃)` are isomorphic":
`F ∈ H²(ℝ³₊; ℝ₃)`, left monogenic in `ℝ³₊` with `sup_{z>0} ∫|F(x, z)|² dV(x) < ∞`
(`IsSpaceHardyUpper`), has a boundary value `f ∈ H²(ℝ²; ℝ₃)`, the closure in `L₂` of the
non-tangential boundary values (`IsSpaceHardyPlane`), reached non-tangentially almost everywhere and
in `L₂`, with `∫|f|² = sup_{z>0} ∫|F(·, z)|²`; every `f ∈ H²(ℝ²; ℝ₃)` is the boundary value of some
`F`, and of one only. -/
theorem section_2_3_hardy_isomorphism :
    (∀ F : E2 × ℝ → SigCliffordAlgebra 3 0, IsSpaceHardyUpper F →
      ∃ f : E2 → SigCliffordAlgebra 3 0, IsSpaceHardyPlane f ∧
        (∀ᵐ x₀, ∀ α, 0 < α → Tendsto (fun p => spaceC (F p)) (spaceCone x₀ α)
          (𝓝 (spaceC (f x₀)))) ∧
        Tendsto (fun z => ∫ x, ‖spaceC (F (x, z) - f x)‖ ^ 2) (𝓝[>] 0) (𝓝 0) ∧
        IsLUB {r | ∃ z, 0 < z ∧ r = ∫ x, ‖spaceC (F (x, z))‖ ^ 2} (∫ x, ‖spaceC (f x)‖ ^ 2)) ∧
    (∀ f : E2 → SigCliffordAlgebra 3 0, IsSpaceHardyPlane f →
      ∃ F : E2 × ℝ → SigCliffordAlgebra 3 0, IsSpaceHardyUpper F ∧
        (∀ᵐ x₀, ∀ α, 0 < α → Tendsto (fun p => spaceC (F p)) (spaceCone x₀ α)
          (𝓝 (spaceC (f x₀)))) ∧
        Tendsto (fun z => ∫ x, ‖spaceC (F (x, z) - f x)‖ ^ 2) (𝓝[>] 0) (𝓝 0)) ∧
    ∀ (F₁ F₂ : E2 × ℝ → SigCliffordAlgebra 3 0) (f : E2 → SigCliffordAlgebra 3 0),
      IsSpaceHardyUpper F₁ → IsSpaceHardyUpper F₂ → MemLp (fun x => spaceC (f x)) 2 →
      Tendsto (fun z => ∫ x, ‖spaceC (F₁ (x, z) - f x)‖ ^ 2) (𝓝[>] 0) (𝓝 0) →
      Tendsto (fun z => ∫ x, ‖spaceC (F₂ (x, z) - f x)‖ ^ 2) (𝓝[>] 0) (𝓝 0) →
      ∀ q : E2 × ℝ, 0 < q.2 → F₁ q = F₂ q :=
  spaceHardyUpper_iso

/-- **[BDKD06c, §3], p. 8**: `U*_{−2p−2l−3,p} = (−1)^{l+1} l! π^{1−l}/(2^{2p+2l+1}(p + l)!(p + l + 1)!)
(∂^{2p+2l+1}δ)P_p` in `ℝ₂` (`∂^{2k+1} = ∂Δᵏ`; the printed sign `(−1)^{p+1}` is that of `Cl_{0,m}`). -/
theorem section_3_normalization_U_exceptional {p : ℕ} {P : Fin 2 → EuclideanPoint 2 → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) {φ : EuclideanPoint 2 → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hcs : HasCompactSupport φ) (ℓ : Module.Dual ℝ PlaneAlgebra) (l : ℕ) :
    planeUStar p P (-((2 : ℕ) : ℂ) - 2 * p - 2 * l - 1) ℓ (testSchwartz hφ hcs) =
      (-1) ^ (l + 1) * (l.factorial : ℂ) * ((Real.pi ^ (((2 : ℕ) : ℝ) / 2 - l) /
        (2 ^ (2 * p + 2 * l + 1) * ((p + l).factorial : ℝ) * Real.Gamma ((2 : ℕ) / 2 + p + l + 1)) :
          ℝ) : ℂ) * ((ℓ (∑ i, ∑ k, (-coordDeriv i (hessianTrace^[p + l] (fun x => P k x * φ x)) 0) •
            (planeGen i * planeGen k)) : ℝ) : ℂ) :=
  hP.planeUStar_testSchwartz_exceptional hφ hcs ℓ l

/-- **[BDKD06c, §3], p. 8**: `V*_{−2p−2l−3,p} = (−1)^{l+1} l! π^{1−l}/(2^{2p+2l+1}(p + l)!(p + l + 1)!)
P_p(∂^{2p+2l+1}δ)` in `ℝ₂` (the printed sign `(−1)^{p+1}` is that of `Cl_{0,m}`). -/
theorem section_3_normalization_V_exceptional {p : ℕ} {P : Fin 2 → EuclideanPoint 2 → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) {φ : EuclideanPoint 2 → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hcs : HasCompactSupport φ) (ℓ : Module.Dual ℝ PlaneAlgebra) (l : ℕ) :
    planeVStar p P (-((2 : ℕ) : ℂ) - 2 * p - 2 * l - 1) ℓ (testSchwartz hφ hcs) =
      (-1) ^ (l + 1) * (l.factorial : ℂ) * ((Real.pi ^ (((2 : ℕ) : ℝ) / 2 - l) /
        (2 ^ (2 * p + 2 * l + 1) * ((p + l).factorial : ℝ) * Real.Gamma ((2 : ℕ) / 2 + p + l + 1)) :
          ℝ) : ℂ) * ((ℓ (∑ i, ∑ k, (-coordDeriv i (hessianTrace^[p + l] (fun x => P k x * φ x)) 0) •
            (planeGen k * planeGen i)) : ℝ) : ℂ) :=
  hP.planeVStar_testSchwartz_exceptional hφ hcs ℓ l

/-- **[BDKD06c, §3], p. 8**: `W*_{−2p−2l−2,p} = (−1)ˡ l! π^{1−l}/(2^{2p+2l+2}((p + l + 1)!)²)
xP_px ∂^{2p+2l+2}δ` in `ℝ₂` (the printed sign `(−1)^{p+1}` is that of `Cl_{0,m}`). -/
theorem section_3_normalization_W_exceptional {p : ℕ} {P : Fin 2 → EuclideanPoint 2 → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) {φ : EuclideanPoint 2 → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hcs : HasCompactSupport φ) (ℓ : Module.Dual ℝ PlaneAlgebra) (l : ℕ) :
    planeWStar p P (-((2 : ℕ) : ℂ) - 2 * p - 2 * l) ℓ (testSchwartz hφ hcs) =
      (-1) ^ l * (l.factorial : ℂ) * ((Real.pi ^ (((2 : ℕ) : ℝ) / 2 - l) /
        (2 ^ (2 * (p + l + 1)) * ((p + l + 1).factorial : ℝ) *
          Real.Gamma ((2 : ℕ) / 2 + (p + l + 1 : ℕ))) : ℝ) : ℂ) *
        ((hessianTrace^[p + l + 1] (fun x =>
          ℓ (planeVec x * (∑ k, P k x • planeGen k) * planeVec x) * φ x) 0 : ℝ) : ℂ) :=
  hP.planeWStar_testSchwartz_exceptional hφ hcs ℓ l

/-- **[BDKD06c, (5.6)], p. 14**: `a_{3,p} = (−1)ᵖ4π/(2p + 1)!!`. -/
theorem equation_5_6 (p : ℕ) :
    cauchyConst 3 p = (-1) ^ p * (4 * Real.pi) / ((2 * p + 1).doubleFactorial : ℝ) :=
  cauchyConst_three p

/-- **[BDKD06c, §5.2], p. 14**: `a_{2,p} = (−1)ᵖπ/(2^{p−1}p!)`. -/
theorem section_5_2_a2 (p : ℕ) :
    cauchyConst 2 p = (-1) ^ p * Real.pi / ((2 : ℝ) ^ ((p : ℤ) - 1) * p.factorial) :=
  cauchyConst_two p

/-- **[BDKD06c, §5.2], p. 15**: `h_p` is homogeneous of degree `−p − 2` (`q = 2p + 3`), so `𝓗_p`
is not dilation invariant for `p ≥ 1`; for `q = 2p + 2`, `Q_p = xP_p/|x|^{2p+2}` is homogeneous
of degree `−p − 1` (§2.1, p. 4). -/
theorem section_5_2_homogeneous {p : ℕ} {P : Fin 2 → (Fin 2 → ℝ) → ℝ}
    (hP : ∀ k (t : ℝ) x, P k (t • x) = t ^ p * P k x) (q : ℝ) {a : ℝ} (ha : 0 < a)
    (x : Fin 2 → ℝ) :
    ((a • x) 0 ^ 2 + (a • x) 1 ^ 2) ^ (-q / 2) • (planeVec (a • x) * ∑ k, P k (a • x) • planeGen k) =
      a ^ ((p : ℝ) + 1 - q) •
        ((x 0 ^ 2 + x 1 ^ 2) ^ (-q / 2) • (planeVec x * ∑ k, P k x • planeGen k)) :=
  planeVec_mul_homogeneous hP q ha x

/-! ### Errata -/

/-- **[BDKD06c, §§1, 2.1], pp. 1, 3, as printed**: `e₁e₂ + e₁e₂ = 0` fails (`e₁₂ ≠ 0`). -/
theorem section_2_1_printed : planeGen 0 * planeGen 1 + planeGen 0 * planeGen 1 ≠ 0 :=
  planeGen_mul_add_self_ne_zero

/-- **[BDKD06c, §3], p. 8, as printed**: `T*_{−2p−2l−2,p} = (−1)ᵖ l! π^{1−l}/(2^{2p+2l}((p + l)!)²)
P_p∂^{2p+2l}δ` fails at `p = 0`, `l = 1` in `ℝ₂` (`∂² = Δ`): `T*_{−4} = −¼Δδ ≠ ¼Δδ`
(`section_3_normalization_T_minus_four`, `T*_{−4} ≠ 0`). -/
theorem section_3_normalization_T_printed :
    ¬ ∀ φ : 𝓢(E2, ℂ), tStar E2 (-4) φ = (1 / 4 : ℂ) * ((fun ψ : 𝓢(E2, ℂ) => Δ ψ)^[1] φ) 0 :=
  not_tStar_plane_neg_four_printed

/-- **[BDKD06c, §3], p. 8, as printed**: `U*_{−2p−2l−3,p} = (−1)^{p+1} l! π^{1−l}/(2^{2p+2l+1}(p + l)!
(p + l + 1)!) (∂^{2p+2l+1}δ)P_p` fails in `ℝ₂` (the sign is `(−1)^{l+1}`,
`section_3_normalization_U_exceptional`): at `p = 0`, `P = e₁`, `l = 1`, `φ = y₁³b`. -/
theorem section_3_normalization_U_printed :
    ¬ ∀ (p : ℕ) (P : Fin 2 → EuclideanPoint 2 → ℝ), IsVectorMonogenicHomogeneous p P →
      ∀ (φ : EuclideanPoint 2 → ℝ) (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ)
        (ℓ : Module.Dual ℝ PlaneAlgebra) (l : ℕ),
        planeUStar p P (-((2 : ℕ) : ℂ) - 2 * p - 2 * l - 1) ℓ (testSchwartz hφ hcs) =
          (-1) ^ (p + 1) * (l.factorial : ℂ) * ((Real.pi ^ (((2 : ℕ) : ℝ) / 2 - l) /
            (2 ^ (2 * p + 2 * l + 1) * ((p + l).factorial : ℝ) *
              Real.Gamma ((2 : ℕ) / 2 + p + l + 1)) : ℝ) : ℂ) *
            ((ℓ (∑ i, ∑ k, (-coordDeriv i (hessianTrace^[p + l] (fun x => P k x * φ x)) 0) •
              (planeGen i * planeGen k)) : ℝ) : ℂ) :=
  not_planeUStar_testSchwartz_exceptional_printed

/-- **[BDKD06c, §3], p. 8, as printed**: `V*_{−2p−2l−3,p} = (−1)^{p+1} l! π^{1−l}/(2^{2p+2l+1}(p + l)!
(p + l + 1)!) P_p(∂^{2p+2l+1}δ)` fails in `ℝ₂` (the sign is `(−1)^{l+1}`,
`section_3_normalization_V_exceptional`): at `p = 0`, `P = e₁`, `l = 1`, `φ = y₁³b`. -/
theorem section_3_normalization_V_printed :
    ¬ ∀ (p : ℕ) (P : Fin 2 → EuclideanPoint 2 → ℝ), IsVectorMonogenicHomogeneous p P →
      ∀ (φ : EuclideanPoint 2 → ℝ) (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ)
        (ℓ : Module.Dual ℝ PlaneAlgebra) (l : ℕ),
        planeVStar p P (-((2 : ℕ) : ℂ) - 2 * p - 2 * l - 1) ℓ (testSchwartz hφ hcs) =
          (-1) ^ (p + 1) * (l.factorial : ℂ) * ((Real.pi ^ (((2 : ℕ) : ℝ) / 2 - l) /
            (2 ^ (2 * p + 2 * l + 1) * ((p + l).factorial : ℝ) *
              Real.Gamma ((2 : ℕ) / 2 + p + l + 1)) : ℝ) : ℂ) *
            ((ℓ (∑ i, ∑ k, (-coordDeriv i (hessianTrace^[p + l] (fun x => P k x * φ x)) 0) •
              (planeGen k * planeGen i)) : ℝ) : ℂ) :=
  not_planeVStar_testSchwartz_exceptional_printed

/-- **[BDKD06c, §3], p. 8, as printed**: `W*_{−2p−2l−2,p} = (−1)^{p+1} l! π^{1−l}/(2^{2p+2l+2}
((p + l + 1)!)²) xP_px ∂^{2p+2l+2}δ` fails in `ℝ₂` (the sign is `(−1)ˡ`,
`section_3_normalization_W_exceptional`): at `p = 0`, `P = e₁`, `l = 2`, `ℓ(a) = ⟨ae₁⟩₀` (weight
`ℓ(xe₁x) = y₁² − y₂²`), `φ = y₁²|y|²b`, where `Δ³(ℓ(xe₁x)φ)(0) = 576`. -/
theorem section_3_normalization_W_printed :
    ¬ ∀ (p : ℕ) (P : Fin 2 → EuclideanPoint 2 → ℝ), IsVectorMonogenicHomogeneous p P →
      ∀ (φ : EuclideanPoint 2 → ℝ) (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ)
        (ℓ : Module.Dual ℝ PlaneAlgebra) (l : ℕ),
        planeWStar p P (-((2 : ℕ) : ℂ) - 2 * p - 2 * l) ℓ (testSchwartz hφ hcs) =
          (-1) ^ (p + 1) * (l.factorial : ℂ) * ((Real.pi ^ (((2 : ℕ) : ℝ) / 2 - l) /
            (2 ^ (2 * (p + l + 1)) * ((p + l + 1).factorial : ℝ) *
              Real.Gamma ((2 : ℕ) / 2 + (p + l + 1 : ℕ))) : ℝ) : ℂ) *
            ((hessianTrace^[p + l + 1] (fun x =>
              ℓ (planeVec x * (∑ k, P k x • planeGen k) * planeVec x) * φ x) 0 : ℝ) : ℂ) :=
  not_planeWStar_testSchwartz_exceptional_printed

/-- **[BDKD06c, Proposition 3.4 (ii)], p. 9, as printed**: "for all `(λ, p) ∈ ℂ∖{0} × ℕ₀`" fails at
`p = 0`: with `P₀ = 1`, `W*_{λ,0} = T*_{λ,0}` (`ωω = 1`) and `F[T*_λ] = (λ + 2)/λ T*_{−λ−2}` is
false (at `λ = −2`); likewise the `W`-formulas of Propositions 3.2–3.3 and `U*∂` at `p = 0`. -/
theorem proposition_3_4_ii_printed :
    ¬ ∀ s : ℂ, s ≠ 0 → 𝓕 (tStar E2 s) = ((s + 2) / s) • tStar E2 (-s - 2) :=
  not_fourier_tStar_plane_printed

/-- **[BDKD06c, Proposition 3.5 (iii)], p. 9, as printed**: `U*_{λ,0} ∗ U*_{μ,0} =
−2π/(λ + μ + 2) c(λ − 1, μ − 1)T*_{λ+μ+2,0}` fails in `ℝ₂` already for its scalar part, at
`λ = −3`, `μ = −1` (`proposition_3_5_iii`). -/
theorem proposition_3_5_iii_printed {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E2) :
    ¬ IsTemperedConvolutionSum (fun i => uStar E2 (b i) (-3)) (fun i => uStar E2 (b i) (-1))
      ((-(2 * Real.pi) / (-3 + -1 + 2) * convConst E2 (-3 - 1) (-1 - 1)) • tStar E2 (-3 + -1 + 2)) :=
  not_isTemperedConvolutionSum_uStar_uStar_plane_printed b

/-- **[BDKD06c, (5.2)], p. 12, as printed**: `Pv S_{p+1}(ω)/r² = −(U_{−p−2,p} + V_{−p−2,p})/(2(p + 1))`
fails in `ℝ₂`, for the numerators at `S₂ = x₁x₂`, `x = (1, 1)`. -/
theorem equation_5_2_S_printed :
    ¬ ((1 * 1 : ℝ) • (1 : PlaneAlgebra) =
      (-(1 / (2 * (1 + 1)) : ℝ)) • (planeVec ![1, 1] * planeVec ![1, 1] +
        planeVec ![1, 1] * planeVec ![1, 1])) :=
  not_planeScalar_numerator_printed

/-- **[BDKD06c, (5.2)], p. 12, as printed**: `Pv ωS_{p+1}(ω)/r² = −(W_{−p−2,p} − T_{−p−2,p})/(2(p + 1))`
fails in `ℝ₂`, for the numerators at `S₂ = x₁x₂`, `x = (1, 1)`. -/
theorem equation_5_2_omegaS_printed :
    ¬ ((1 * 1 : ℝ) • planeVec ![1, 1] =
      (-(1 / (2 * (1 + 1)) : ℝ)) • (planeVec ![1, 1] * planeVec ![1, 1] * planeVec ![1, 1] -
        ((1 : ℝ) ^ 2 + 1 ^ 2) • planeVec ![1, 1])) :=
  not_planeVector_numerator_printed

/-- **[BDKD06c, Example 5.1], p. 13, as printed**: `P̃₂(rω) = −(1/π)r²exp(αe₁₂)` (and `h₂`) fails:
`(x + ye₁₂)² = r²exp(2αe₁₂)` (`example_5_2_polar`), false at `α = π/2`. -/
theorem example_5_1_printed :
    ¬ ∀ r α : ℝ, planeSpinor (⟨r * Real.cos α, r * Real.sin α⟩ ^ 2) =
      r ^ 2 • (Real.cos α • (1 : PlaneAlgebra) + Real.sin α • planeBivector) :=
  not_planeSpinor_sq_polar_printed

/-- **[BDKD06c, Lemma 5.4], p. 15, as printed**: `lim_{z→0+} z/|x + ze₃|^{2p+3} =
(1/(2^{p+1}p!)) a_{3,p}∂^{2p}δ` fails at `p = 1` (kept from [BDKD05bb, Lemma 5.2]): no limit exists. -/
theorem lemma_5_4_printed :
    ∃ φ : E2 → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ ¬ ∃ L : ℝ,
      Tendsto (fun x₀ : ℝ => ∫ x, x₀ * (x₀ ^ 2 + ‖x‖ ^ 2) ^ (-((finrank ℝ E2 : ℝ) + 1 + 2 * ((1 : ℕ) : ℝ)) / 2) *
        φ x) (𝓝[>] 0) (𝓝 L) :=
  exists_not_tendsto_poissonPower (p := 1) le_rfl

/-- **[BDKD06c, Proposition 5.3 (i)], p. 14, as printed**: "`c_p ∈ L₁^loc(ℝ³; ℝ₃)` for all `p ∈ ℕ`"
fails (kept from [BDKD05bb, Proposition 5.1 (i)]): at `p = 1`, `c₁` is homogeneous of degree `−3` on
`ℝ³`, the points written `(z, x)`, and nonzero. -/
theorem proposition_5_3_i_printed :
    ¬ ∀ (p : ℕ) (P : Fin 2 → EuclideanPoint 2 → ℝ), IsVectorMonogenicHomogeneous p P →
      ∀ ℓ : Module.Dual ℝ (SigCliffordAlgebra 3 0),
        LocallyIntegrable (fun q : ℝ × E2 => ℓ (spaceGeneralizedCauchyKernel p
          (fun x => planeToSpace (∑ k, P k (euclideanSpaceEquiv 2 x) • planeGen k)) q)) volume :=
  not_forall_locallyIntegrable_spaceGeneralizedCauchyKernel_printed

/-- **[BDKD06c, §5.1], p. 13, as printed**: "(5.3) implies that `T_{−p−2,p} ∗ f` does not satisfy an
analogue of `P(4)`" fails at `p = 1` in `ℝ₂` (kept from [BDKD05bb, §5.1]):
`(iT_{−3,1}/(2π))^{∗2} = δ`. -/
theorem section_5_1_property_4_printed :
    ¬ ∀ (p : ℕ) (P : Fin 2 → EuclideanPoint 2 → ℝ), IsVectorMonogenicHomogeneous p P →
      1 ≤ p → ¬ ∃ c : ℂ, c ≠ 0 ∧
        IsPlaneConvolution (fun ℓ => c • planeTStar p P (-((2 : ℕ) : ℂ) - p) ℓ)
          (fun ℓ => c • planeTStar p P (-((2 : ℕ) : ℂ) - p) ℓ)
          (fun ℓ => (ℓ 1 : ℂ) • TemperedDistribution.delta 0) :=
  not_forall_not_isPlaneConvolution_planeTStar_printed

/-- **[BDKD06c, Remark 5.8], p. 16, as printed**: `h_p = ē₃c∂ᵖT_{−p−2,p}` with
`c = −1/(2^{(p+1)/2}(p − 2)!!) Γ((p + 2)/2)/Γ((2p + 3)/2)` for odd `p`, and
`h_p = ē₃c∂ᵖU_{−p−2,p}` with `c = 1/(2^{p/2}(p − 1)!!) Γ((p + 3)/2)/Γ((2p + 3)/2)` for even `p`, fail at
`p = 1` (kept from [BDKD05bb, Remark 5.6]): the printed `−1/3` against `1/(2π)`. -/
theorem remark_5_8_printed :
    ¬ ∀ (p : ℕ) (P : Fin 2 → EuclideanPoint 2 → ℝ), IsVectorMonogenicHomogeneous p P →
      (Odd p → spaceHilbertPFamily p P = fun ℓ =>
        ((-(1 / (2 ^ ((p + 1) / 2) * ((p - 2).doubleFactorial : ℝ))) *
            (Real.Gamma ((((2 : ℕ) : ℝ) + p) / 2) /
              Real.Gamma ((((2 : ℕ) : ℝ) + 2 * p + 1) / 2)) : ℝ) : ℂ) •
          planeDiracLeft^[p] (fun ℓ =>
            ((Real.Gamma ((p : ℝ) / 2) / Real.pi ^ ((p : ℝ) / 2) : ℝ) : ℂ) •
              planeTStar p P (-((2 : ℕ) : ℂ) - p) ℓ) (spaceBarE3Dual ℓ)) ∧
      (Even p → spaceHilbertPFamily p P = fun ℓ =>
        (((1 / (2 ^ (p / 2) * ((p - 1).doubleFactorial : ℝ))) *
            (Real.Gamma ((((2 : ℕ) : ℝ) + p + 1) / 2) /
              Real.Gamma ((((2 : ℕ) : ℝ) + 2 * p + 1) / 2)) : ℝ) : ℂ) •
          planeDiracLeft^[p] (fun ℓ =>
            ((Real.Gamma (((p : ℝ) + 1) / 2) / Real.pi ^ (((p : ℝ) + 1) / 2) : ℝ) : ℂ) •
              planeUStar p P (-((2 : ℕ) : ℂ) - p) ℓ) (spaceBarE3Dual ℓ)) :=
  not_forall_spaceHilbertPFamily_eq_iterate_printed

end CliffordAnalysis.BDKD06c
