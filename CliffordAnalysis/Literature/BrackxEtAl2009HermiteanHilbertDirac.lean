/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hermitian.HilbertDiracConnection
public import CliffordAnalysis.Distribution.IntermediateFundamentalSolution

/-!
# [BDKDeS09]: The Hermitean Hilbert–Dirac connection

F. Brackx, B. De Knock and H. De Schepper, "The Hermitean Hilbert–Dirac connection," *Advances in
Applied Clifford Algebras* 19(2) (2009), 211–224, doi:10.1007/s00006-009-0150-y (bibliographic
data from Crossref). Read on the authors' preprint in the corpus (14 pp., the PDF's pages cited),
dedicated to the memory of J. Bureš. §2, pp. 3–6: the Hilbert transform `𝓗_X`, its properties, the
Cauchy integral and the Plemelj–Sokhotski formulae, the Hardy space, the Hilbert–Dirac operator
`𝓗_X∂_X`. §3, pp. 6–8: the Hermitean setting, `𝓗_Z`, `𝓗_{Z†}`, `𝓗_X|` and their properties,
`𝓗_X|∂_X|`, (3.1). §4, pp. 9–12: `𝔣₀`, `E`, `E|`, (4.1)–(4.4), `𝔼`, `𝔼̃`, `D_Z`, `D_{Z†}`,
(4.5), the factorization `4𝐃𝐃† = diag(Δ, Δ)`, Definition 4.1, the H-monogenicity of `𝓔`,
(4.6)–(4.9), `C[G₀]`, its four Plemelj–Sokhotski formulae, the matrix Hilbert transform `𝓗`, its
properties and the matrix Hilbert–Dirac operator `𝓗𝐃_{2n}`.

The setting: `L² = L²(ℝ^{2n}; ℂ_{2n+1})` (`Hardy/MultivectorHilbertL2.lean`, coordinates
`(x₁, …, xₙ, y₁, …, yₙ)`, `e₀` the generator `0`); the paper's `𝓗_X`, the convolution with
`(2/a_{2n+1}) Pv X̄/|X|^{2n+1}`, is `H = ∑ⱼ ēⱼRⱼ` (`hilbertL2`), `𝓗_X|` is `H|` (`hilbertJL2`),
`𝓗_Z = ½(𝓗_X + i𝓗_X|)`, `𝓗_{Z†} = −½(𝓗_X − i𝓗_X|)` (`hZOp`, `hZdOp`); `ē₀` is `conjE0L2`, the
Cauchy integrals `𝒞`, `𝒞|` are `cauchyTransformL2`, `cauchyJTransformL2` (kernels `E(x₀, ·)e₀`,
`E|(y₀, ·)e₀`, `cauchyKernelHS`), `H²(ℝ^{2n})` is `euclideanHardyL2`; `∂_X`, `∂_X|` on Schwartz
functions are `diracS`, `diracJS`, `∂_Z f`, `∂_{Z†} f` in `L²` are `dZL2`, `dZdL2`; the symbols at
`ξ ≠ 0` of `𝓗_X`, `𝓗_X|`, `(−Δ)^{1/2}` are `hilbertSymbol ξ`, `hilbertSymbol (jRotVec ξ)`,
`sqrtLapSymbol ξ`; circulant matrices are `circ` (`ClassicalAnalysis/Operator/MatrixHilbertDirac.lean`)
or, as operators, first rows (`circOp`, `matHilbert`, `matHilbertDagger`, `circInner`). In
`ℝ^{2n+2}`: functions of `(Y, x₀, y₀)` with values in `ℂ_{2n+1}`, `D_Z`, `D_{Z†}` (`dZLift`,
`dZdLift`), H-monogenicity (`IsHMonogenicLiftAt`), `E`, `E|` acting on `w` (`fundE`, `fundEJ`), the
entries of `C[G₀]` (`cauchyMat`, `cauchyMatDagger`); in `ℝ^{2n+1}` the distributions `E`
(`fundamentalSolutionD`), `E|` (`twistedFundamentalSolution1D`) and `e₀∂_{y₀} + ∂_X|`
(`twistedDirac1D`); the Witt basis and Hermitean Dirac operators of a Dirac–Weyl system
(`ClassicalAnalysis/DiracWeyl/HermitianDiracWeyl.lean`).

Where the formal statement departs from the paper:

* the functions are `ℂ_{2n+1}`-valued (the paper's `ℂ_{2n}`-valued ones among them); the inner
  product `⟨f, g⟩ = ∫ f†g` is read through its scalar part, the Hermitian inner product of `L²`; the
  adjoints are taken for it; "bounded" is: a continuous linear map;
* `𝓗_X`, `𝓗_X|` are Fourier multipliers (their principal value kernels in [BDeS05],
  `Literature/BrackxDeSchepper2005HilbertDirac.lean`); `(−Δ)^{1/2}` is the multiplier `2π|ξ|`; the
  Hilbert–Dirac compositions `𝓗_X∂_X f` are stated on Schwartz functions `f`, the commutations
  `𝓗_X∂_X = ∂_X𝓗_X` and the squares through the Fourier symbols at `ξ ≠ 0`; the recalled
  §2 properties are stated for `m = 2n` where the library's statement is for `ℝ^{2n}`;
* the recalled Hermitean setting of §3 (Witt basis, `Z`, `Z†`, `∂_Z`, `∂_{Z†}`, `Ũ(n)`) is stated
  where it was proved, `Literature/BrackxEtAl2007HermiteanComplexStructure.lean`; here only `𝔣₀`
  and the Dirac–Weyl identities used are restated;
* (4.1)–(4.2) are `(e₀∂_{x₀} + ∂_X)E = δ`, `(e₀∂_{y₀} + ∂_X|)E| = δ` in `ℝ^{2n+1}` for
  `ℂ_{2n+1}`-valued distributions, `E| = J[E]`, with `2(∂_{Z†} − ∂_Z) = ∂_X`,
  `−2i(∂_{Z†} + ∂_Z) = ∂_X|` as identities of operators; the distributional limits (4.3)–(4.4) and
  (4.6)–(4.9) are read on `g ∈ L²` as the almost everywhere normal limits of the convolutions
  `E e₀ ∗ g`, `𝔼e₀ ∗ g`, `𝔼̃e₀ ∗ g`, in the quadrants as joint limits in `(x₀, y₀)`;
* in `ℝ^{2n+2}`, `D_Z`, `D_{Z†}` act on `ℂ_{2n+1}`-valued functions of `(Y, x₀, y₀)`, with values
  `a + ẽ₀b ∈ ℂ_{2n+2}` written as pairs `(a, b)`; `D_Z𝔼 + D_{Z†}𝔼̃ = ½(δ(x₀, X) + δ(y₀, X|))`,
  `D_Z𝔼̃ + D_{Z†}𝔼 = −½(δ(x₀, X) − δ(y₀, X|))` and (4.5) are stated as the paper derives them, the
  reduction to `½((e₀∂_{x₀} + ∂_X)E ± (e₀∂_{y₀} + ∂_X|)E|)` for functions of `(Y, x₀)`, `(Y, y₀)`
  (`section_4_dirac_hermitean`), with (4.1)–(4.2); the distributions `δ(x₀, X)`, `δ(y₀, X|)` on
  `ℝ^{2n+2}` themselves are not built; `𝐃𝐃†` is stated in any Dirac–Weyl system on `ℝ^{2n+2}`;
* `C[G₀]` is given by its first row, the entries `−𝒞[g] − i𝒞|[g]`, `𝒞[g] − i𝒞|[g]`, and is
  H-monogenic where `x₀ ≠ 0`, `y₀ ≠ 0` (the paper's `ℝ^{2n+2} ∖ ℝ^{2n}`: on `x₀ = 0` or `y₀ = 0` the
  Cauchy integrals are boundary values);
* `𝓗` acts on circulant pairs `[[g₁, g₂], [g₂, g₁]]` (on `G₀` it gives `𝓗[G₀]`), `𝓗†` is
  `[[𝓗_{Z†}, 𝓗_Z], [𝓗_Z, 𝓗_{Z†}]]` as `𝐃†`, and `⟨·, ·⟩` is extended to circulant pairs
  (`circInner`, on `G₀` the paper's form); `𝓗𝐃_{2n}`, `𝓗²`, `𝐃²_{2n}`, `(𝓗𝐃_{2n})²` are stated
  for the symbols at `ξ ≠ 0`.

The section *Errata* states, for the paper's errors that the library refutes, the printed form and
its failure, each proved by one declaration (`decisions.md` D25).

This file is [BDKDeS09]'s reference key: `references.md` points here and records how the paper
was read.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology ClassicalAnalysis Complex
open scoped ComplexInnerProductSpace SchwartzMap FourierTransform

namespace CliffordAnalysis.BDKDeS09

variable {n : ℕ}

/-! ## §2 -/

/-- **[BDKDeS09, §2], p. 5**: `𝓗_X` is bounded (norm preserving), `𝓗_X² = 1`, `𝓗_X* = 𝓗_X` and
`(𝓗_X[f], 𝓗_X[g]) = (f, g)`, `m ≥ 1`. -/
theorem section_2_hilbert {m : ℕ} (hm : 0 < m)
    (f g : Lp (CliffordC m) 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))) :
    ‖hilbertL2 m f‖ = ‖f‖ ∧ hilbertL2 m (hilbertL2 m f) = f ∧
      ⟪hilbertL2 m f, g⟫ = ⟪f, hilbertL2 m g⟫ ∧ ⟪hilbertL2 m f, hilbertL2 m g⟫ = ⟪f, g⟫ :=
  ⟨norm_hilbertL2 hm f, hilbertL2_hilbertL2 hm f, inner_hilbertL2 f g,
    by rw [inner_hilbertL2, hilbertL2_hilbertL2 hm]⟩

/-- **[BDKDeS09, §2], p. 5, the Plemelj–Sokhotski formulae**: `𝒞[f](t, ·) → ½f + ½ē₀𝓗_X[f]` as
`t → 0+` and `→ −½f + ½ē₀𝓗_X[f]` as `t → 0−`, non-tangentially, almost everywhere. -/
theorem section_2_plemelj {m : ℕ}
    (f : Lp (CliffordC m) 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))) :
    (∀ᵐ y, ∀ α, 0 < α → Tendsto (cauchyTransformL2 m f) (coneHS y α)
      (𝓝 ((cauchyPlusL2 m f : Lp (CliffordC m) 2 volume) y))) ∧
    (∀ᵐ y, ∀ α, 0 < α → Tendsto (cauchyTransformL2 m f) (coneLowerHS y α)
      (𝓝 ((cauchyPlusL2 m f - f : Lp (CliffordC m) 2 volume) y))) ∧
    cauchyPlusL2 m f = (2⁻¹ : ℂ) • (f + cliffordL2 m (conjGenZeroOp m) (hilbertL2 m f)) :=
  ⟨ae_tendsto_cauchyTransformL2 f, ae_tendsto_cauchyTransformL2_lower f, cauchyPlusL2_apply f⟩

/-- **[BDKDeS09, §2], p. 5, the Hardy space, corrected**: `f ∈ H²(ℝ^m)` iff `ē₀𝓗_X[f] = f`. -/
theorem section_2_hardy {m : ℕ}
    (f : Lp (CliffordC m) 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))) :
    f ∈ euclideanHardyL2 m ↔ cliffordL2 m (conjGenZeroOp m) (hilbertL2 m f) = f :=
  mem_euclideanHardyL2

/-- **[BDKDeS09, §2], p. 5, the Hilbert–Dirac operator**: `𝓗_X∂_X = (−Δ)^{1/2}` on Schwartz
functions, `𝓕[𝓗_X∂_X f] = 2π|ξ|𝓕f`. -/
theorem section_2_hilbert_dirac {m : ℕ} (f : 𝓢(EuclideanSpace ℝ (Fin m), CliffordC m)) :
    ((𝓕 (hilbertL2 m ((diracPartSchwartz m (lmulι m) f).toLp 2)) :
        Lp (CliffordC m) 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))) :
        EuclideanSpace ℝ (Fin m) → CliffordC m) =ᵐ[volume]
      fun ξ => ((2 * Real.pi * ‖ξ‖ : ℝ) : ℂ) • 𝓕 f ξ :=
  fourier_hilbertL2_dirac f

/-- **[BDKDeS09, §2], pp. 5–6, on the symbols at `ξ ≠ 0`**: `∂_X` has the symbol `t h`,
`𝓗_X∂_X = ∂_X𝓗_X = t`, and `(𝓗_X∂_X)² = t²`, the symbol of `−Δ`. -/
theorem section_2_hilbert_dirac_symbols {ξ : EuclideanSpace ℝ (Fin (n + n))} (hξ : ξ ≠ 0) :
    (2 * Real.pi * I) • cliffordLift (n + n) (lmulι (n + n) (spatialVec ξ)) =
        sqrtLapSymbol ξ * hilbertSymbol (n + n) ξ ∧
      hilbertSymbol (n + n) ξ * (sqrtLapSymbol ξ * hilbertSymbol (n + n) ξ) = sqrtLapSymbol ξ ∧
      sqrtLapSymbol ξ * hilbertSymbol (n + n) ξ * hilbertSymbol (n + n) ξ = sqrtLapSymbol ξ :=
  ⟨diracSymbol_eq hξ, (hilbertDiracSymbols hξ).h_mul_d, (hilbertDiracSymbols hξ).d_mul_h⟩

/-! ## §3 -/

/-- **[BDKDeS09, §3], p. 8**: `𝓗_X`, `𝓗_X|` are anticommuting self-adjoint involutions (the
associated Hilbert transform enjoys the properties of `𝓗_X`, and both anticommute). -/
theorem section_3_associated (hn : 0 < n) :
    AnticommInvolutions (hilbertL2 (n + n)) (hilbertJL2 n) :=
  anticommInvolutions_hilbert hn

/-- **[BDKDeS09, §3], p. 8, the properties of `𝓗_Z`, `𝓗_{Z†}`**: bounded, `𝓗_Z² = 0 = 𝓗_{Z†}²`,
`𝓗_Z* = −𝓗_{Z†}` (printed `𝓗_Z`, `section_3_adjoint_printed`), `𝓗_Z𝓗_{Z†} + 𝓗_{Z†}𝓗_Z = −1`,
`𝓗_Z𝓗_{Z†} − 𝓗_{Z†}𝓗_Z = i𝓗_X𝓗_X|`. -/
theorem section_3_properties (hn : 0 < n)
    (f g : Lp (CliffordC (n + n)) 2 (volume : Measure (EuclideanSpace ℝ (Fin (n + n))))) :
    (let U := hilbertL2 (n + n); let V := hilbertJL2 n
    hZOp U V (hZOp U V f) = 0 ∧ hZdOp U V (hZdOp U V f) = 0 ∧
      ⟪hZOp U V f, g⟫ = ⟪f, -hZdOp U V g⟫ ∧ ⟪hZdOp U V f, g⟫ = ⟪f, -hZOp U V g⟫ ∧
      hZOp U V (hZdOp U V f) + hZdOp U V (hZOp U V f) = -f ∧
      hZOp U V (hZdOp U V f) - hZdOp U V (hZOp U V f) = Complex.I • U (V f)) :=
  have h := anticommInvolutions_hilbert hn
  ⟨h.hZOp_hZOp f, h.hZdOp_hZdOp f, h.inner_hZOp f g, h.inner_hZdOp f g, h.hZOp_hZdOp_add f,
    h.hZOp_hZdOp_sub f⟩

/-- **[BDKDeS09, §3], p. 8, the associated Hilbert–Dirac operator**:
`𝓗_X|∂_X| = (−Δ)^{1/2} = 𝓗_X∂_X` on Schwartz functions. -/
theorem section_3_associated_hilbert_dirac (f : 𝓢(EuclideanSpace ℝ (Fin (n + n)), CliffordC (n + n))) :
    ((𝓕 (hilbertJL2 n ((diracJS f).toLp 2)) : Lp (CliffordC (n + n)) 2
        (volume : Measure (EuclideanSpace ℝ (Fin (n + n))))) :
        EuclideanSpace ℝ (Fin (n + n)) → CliffordC (n + n)) =ᵐ[volume]
      (fun ξ => ((2 * Real.pi * ‖ξ‖ : ℝ) : ℂ) • 𝓕 f ξ) ∧
    hilbertJL2 n ((diracJS f).toLp 2) = hilbertL2 (n + n) ((diracS f).toLp 2) :=
  ⟨fourier_hilbertJL2_diracJ f, hilbertJL2_diracJ_eq f⟩

/-- **[BDKDeS09, (3.1)], p. 8, corrected**: `𝓗_Z∂_Z + 𝓗_{Z†}∂_{Z†} = −½𝓗_X∂_X = −½(−Δ)^{1/2}`
(printed `+½`, `equation_3_1_printed`) and `𝓗_Z∂_{Z†} + 𝓗_{Z†}∂_Z = 0`, on Schwartz functions. -/
theorem equation_3_1 (f : 𝓢(EuclideanSpace ℝ (Fin (n + n)), CliffordC (n + n))) :
    hZOp (hilbertL2 (n + n)) (hilbertJL2 n) (dZL2 f) +
        hZdOp (hilbertL2 (n + n)) (hilbertJL2 n) (dZdL2 f) =
      (-1 / 2 : ℂ) • hilbertL2 (n + n) ((diracS f).toLp 2) ∧
    hZOp (hilbertL2 (n + n)) (hilbertJL2 n) (dZdL2 f) +
        hZdOp (hilbertL2 (n + n)) (hilbertJL2 n) (dZL2 f) = 0 :=
  ⟨hZ_dZ_add_eq f, hZ_dZd_add_eq f⟩

/-! ## §4 -/

/-- **[BDKDeS09, §4], p. 9, the Witt elements `𝔣₀ = ½(e₀ − iẽ₀)`, `𝔣₀† = −½(e₀ + iẽ₀)`**: isotropic,
anticommuting with the others, `𝔣₀𝔣₀† + 𝔣₀†𝔣₀ = 1` (index `0` of `ℝ^{2(n+1)}`). -/
theorem section_4_witt {R : Type*} [Ring R] [Algebra ℂ R] (S : DiracWeylSystem R ((n + 1) + (n + 1)))
    (k : Fin (n + 1)) :
    S.witt 0 * S.witt k + S.witt k * S.witt 0 = 0 ∧
      S.wittDagger 0 * S.wittDagger k + S.wittDagger k * S.wittDagger 0 = 0 ∧
      S.witt 0 * S.wittDagger k + S.wittDagger k * S.witt 0 = if 0 = k then 1 else 0 :=
  ⟨S.witt_anticomm 0 k, S.wittDagger_anticomm 0 k, S.witt_mul_wittDagger_add 0 k⟩

/-- **[BDKDeS09, (4.1)], p. 9**: `(e₀∂_{x₀} + ∂_X)E = δ` in `ℝ^{2n+1}`, with
`∂_X = 2(∂_{Z†} − ∂_Z)`. -/
theorem equation_4_1 {R : Type*} [Ring R] [Algebra ℂ R] (S : DiracWeylSystem R (n + n)) :
    diracD (fundamentalSolutionD (n + n + 1)) = deltaD (n + n + 1) ∧
      S.dirac = (2 : ℂ) • (S.hDiracDagger - S.hDirac) :=
  ⟨diracD_fundamentalSolutionD (by omega), S.dirac_eq⟩

/-- **[BDKDeS09, (4.2)], p. 9**: `(e₀∂_{y₀} + ∂_X|)E| = δ` in `ℝ^{2n+1}`, with
`∂_X| = −2i(∂_{Z†} + ∂_Z)`. -/
theorem equation_4_2 {R : Type*} [Ring R] [Algebra ℂ R] (S : DiracWeylSystem R (n + n)) :
    twistedDirac1D n (twistedFundamentalSolution1D n) = deltaD (n + n + 1) ∧
      S.twistedDirac = (-2 * Complex.I) • (S.hDiracDagger + S.hDirac) :=
  ⟨twistedDirac1D_twistedFundamentalSolution1D, S.twistedDirac_eq⟩

/-- **[BDKDeS09, (4.3)–(4.4)], p. 9**: `E(x₀, ·)e₀ ∗ g → ±½g + ½ē₀𝓗_X g` and
`E|(y₀, ·)e₀ ∗ g → ±½g + ½ē₀𝓗_X| g` as `x₀, y₀ → 0±`, almost everywhere. -/
theorem equation_4_3
    (g : Lp (CliffordC (n + n)) 2 (volume : Measure (EuclideanSpace ℝ (Fin (n + n))))) :
    ((∀ᵐ y, ∀ α, 0 < α → Tendsto (cauchyTransformL2 (n + n) g) (coneHS y α)
      (𝓝 ((pPlus (hilbertXL2 n) g : Lp (CliffordC (n + n)) 2 volume) y))) ∧
      ∀ᵐ y, ∀ α, 0 < α → Tendsto (cauchyTransformL2 (n + n) g) (coneLowerHS y α)
        (𝓝 (((pPlus (hilbertXL2 n) - 1) g : Lp (CliffordC (n + n)) 2 volume) y))) ∧
    ((∀ᵐ y, ∀ α, 0 < α → Tendsto (cauchyJTransformL2 n g) (coneHS y α)
      (𝓝 ((pPlus (hilbertXJL2 n) g : Lp (CliffordC (n + n)) 2 volume) y))) ∧
      ∀ᵐ y, ∀ α, 0 < α → Tendsto (cauchyJTransformL2 n g) (coneLowerHS y α)
        (𝓝 (((pPlus (hilbertXJL2 n) - 1) g : Lp (CliffordC (n + n)) 2 volume) y))) :=
  ⟨ae_tendsto_cauchyTransformL2_hilbertX g, ae_tendsto_cauchyJTransformL2_hilbertXJ g⟩

/-- **[BDKDeS09, §4], p. 10, and (4.5)**: for `E(Y, x₀)`, `E|(Y, y₀)` differentiable,
`D_Z𝔼 + D_{Z†}𝔼̃ = ½((e₀∂_{x₀} + ∂_X)E + (e₀∂_{y₀} + ∂_X|)E|)` and
`D_Z𝔼̃ + D_{Z†}𝔼 = −½((e₀∂_{x₀} + ∂_X)E − (e₀∂_{y₀} + ∂_X|)E|)`, the `ẽ₀`-parts vanishing; with
(4.1)–(4.2) these are `½(δ(x₀, X) ± δ(y₀, X|))`. -/
theorem section_4_dirac_hermitean {A B : EuclideanSpace ℝ (Fin (n + n)) × ℝ → CliffordC (n + n)}
    {q : EuclideanSpace ℝ (Fin (n + n)) × ℝ × ℝ} (hA : DifferentiableAt ℝ A (q.1, q.2.1))
    (hB : DifferentiableAt ℝ B (q.1, q.2.2)) :
    dZLift (fun p => (-1 : ℂ) • A (p.1, p.2.1) + (-I) • B (p.1, p.2.2)) q +
        dZdLift (fun p => (1 : ℂ) • A (p.1, p.2.1) + (-I) • B (p.1, p.2.2)) q =
      ((1 / 2 : ℂ) • (diracHS A (q.1, q.2.1) + diracJHS n B (q.1, q.2.2)), 0) ∧
    dZdLift (fun p => (-1 : ℂ) • A (p.1, p.2.1) + (-I) • B (p.1, p.2.2)) q +
        dZLift (fun p => (1 : ℂ) • A (p.1, p.2.1) + (-I) • B (p.1, p.2.2)) q =
      ((1 / 2 : ℂ) • (-diracHS A (q.1, q.2.1) + diracJHS n B (q.1, q.2.2)), 0) :=
  ⟨dZLift_add_dZdLift hA hB, dZdLift_add_dZLift hA hB⟩

/-- **[BDKDeS09, §4], p. 10**: `4𝐃_{2n+2}𝐃†_{2n+2} = 4𝐃†_{2n+2}𝐃_{2n+2} = diag(Δ_{2n+2}, Δ_{2n+2})`. -/
theorem section_4_factorization {R : Type*} [Ring R] [Algebra ℂ R]
    (S : DiracWeylSystem R ((n + 1) + (n + 1))) :
    (4 : ℂ) • (circ S.hDirac S.hDiracDagger * circ S.hDiracDagger S.hDirac) = circ S.laplacian 0 ∧
      (4 : ℂ) • (circ S.hDiracDagger S.hDirac * circ S.hDirac S.hDiracDagger) =
        circ S.laplacian 0 :=
  circ_hDirac_mul_circ_hDiracDagger S

/-- **[BDKDeS09, Definition 4.1], p. 10, and the note after it**: for `g₂ = 0`, H-monogenicity of
`[[g₁, 0], [0, g₁]]` is h-monogenicity of `g₁` for `D_Z`, `D_{Z†}`. -/
theorem definition_4_1 (g : EuclideanSpace ℝ (Fin (n + n)) × ℝ × ℝ → CliffordC (n + n))
    (q : EuclideanSpace ℝ (Fin (n + n)) × ℝ × ℝ) :
    IsHMonogenicLiftAt g 0 q ↔ dZLift g q = 0 ∧ dZdLift g q = 0 :=
  isHMonogenicLiftAt_zero_iff g q

/-- **[BDKDeS09, §4], p. 10**: `𝓔` is H-monogenic in `ℝ^{2n+2} ∖ ({X = 0, x₀ = 0} ∪ {X = 0, y₀ = 0})`;
`E`, `E|` are monogenic off the origin of `ℝ^{2n+1}`. -/
theorem section_4_kernel_hmonogenic (w : CliffordC (n + n))
    {q : EuclideanSpace ℝ (Fin (n + n)) × ℝ × ℝ} (hx : (q.1, q.2.1) ≠ 0) (hy : (q.1, q.2.2) ≠ 0) :
    IsHMonogenicLiftAt (fun p => (-1 : ℂ) • fundE w (p.1, p.2.1) + (-I) • fundEJ w (p.1, p.2.2))
      (fun p => (1 : ℂ) • fundE w (p.1, p.2.1) + (-I) • fundEJ w (p.1, p.2.2)) q :=
  isHMonogenicLiftAt_hermKernel w hx hy

/-- **[BDKDeS09, §4], p. 11**: `C[G₀]` is H-monogenic off `x₀ = 0`, `y₀ = 0`, `n ≥ 1`. -/
theorem section_4_cauchy_hmonogenic (hn : 0 < n)
    (g : Lp (CliffordC (n + n)) 2 (volume : Measure (EuclideanSpace ℝ (Fin (n + n)))))
    {q : EuclideanSpace ℝ (Fin (n + n)) × ℝ × ℝ} (hx : q.2.1 ≠ 0) (hy : q.2.2 ≠ 0) :
    IsHMonogenicLiftAt (cauchyMat g) (cauchyMatDagger g) q :=
  isHMonogenicLiftAt_cauchyMat hn g hx hy

/-- **[BDKDeS09, (4.6)–(4.9) and the four Plemelj–Sokhotski formulae], p. 11**: in each quadrant,
`C[G₀] → [[∓(1±i)/2, ±(1∓i)/2], …]G₀ − ē₀𝓗[G₀]` almost everywhere (`ae_tendsto_cauchyMat`). -/
theorem section_4_plemelj
    (g : Lp (CliffordC (n + n)) 2 (volume : Measure (EuclideanSpace ℝ (Fin (n + n))))) :
    (let HZ := hZOp (hilbertL2 (n + n)) (hilbertJL2 n) g
    let HZd := hZdOp (hilbertL2 (n + n)) (hilbertJL2 n) g
    ∀ᵐ y : EuclideanSpace ℝ (Fin (n + n)),
      (Tendsto (fun p : ℝ × ℝ => cauchyMat g (y, p)) (𝓝[>] 0 ×ˢ 𝓝[>] 0)
          (𝓝 (((-((1 + I) / 2)) • g - conjE0L2 HZ : Lp (CliffordC (n + n)) 2 volume) y)) ∧
        Tendsto (fun p : ℝ × ℝ => cauchyMatDagger g (y, p)) (𝓝[>] 0 ×ˢ 𝓝[>] 0)
          (𝓝 ((((1 - I) / 2) • g - conjE0L2 HZd : Lp (CliffordC (n + n)) 2 volume) y))) ∧
      (Tendsto (fun p : ℝ × ℝ => cauchyMat g (y, p)) (𝓝[<] 0 ×ˢ 𝓝[<] 0)
          (𝓝 ((((1 + I) / 2) • g - conjE0L2 HZ : Lp (CliffordC (n + n)) 2 volume) y)) ∧
        Tendsto (fun p : ℝ × ℝ => cauchyMatDagger g (y, p)) (𝓝[<] 0 ×ˢ 𝓝[<] 0)
          (𝓝 (((-((1 - I) / 2)) • g - conjE0L2 HZd : Lp (CliffordC (n + n)) 2 volume) y))) ∧
      (Tendsto (fun p : ℝ × ℝ => cauchyMat g (y, p)) (𝓝[>] 0 ×ˢ 𝓝[<] 0)
          (𝓝 (((-((1 - I) / 2)) • g - conjE0L2 HZ : Lp (CliffordC (n + n)) 2 volume) y)) ∧
        Tendsto (fun p : ℝ × ℝ => cauchyMatDagger g (y, p)) (𝓝[>] 0 ×ˢ 𝓝[<] 0)
          (𝓝 ((((1 + I) / 2) • g - conjE0L2 HZd : Lp (CliffordC (n + n)) 2 volume) y))) ∧
      (Tendsto (fun p : ℝ × ℝ => cauchyMat g (y, p)) (𝓝[<] 0 ×ˢ 𝓝[>] 0)
          (𝓝 ((((1 - I) / 2) • g - conjE0L2 HZ : Lp (CliffordC (n + n)) 2 volume) y)) ∧
        Tendsto (fun p : ℝ × ℝ => cauchyMatDagger g (y, p)) (𝓝[<] 0 ×ˢ 𝓝[>] 0)
          (𝓝 (((-((1 + I) / 2)) • g - conjE0L2 HZd : Lp (CliffordC (n + n)) 2 volume) y)))) :=
  ae_tendsto_cauchyMat g

/-- **[BDKDeS09, §4], p. 12, the matrix Hilbert transform**: on `G₀` (first row `(g, 0)`)
`𝓗[G₀] = [[𝓗_Z g, 𝓗_{Z†} g], …]` and `⟨F₀, G₀⟩ = diag(⟨f, g⟩, ⟨f, g⟩)`; `𝓗` is bounded,
`𝓗𝓗† = 𝓗†𝓗 = −𝐈`, and `𝓗* = −𝓗†` (printed `𝓗* = 𝓗`, `section_4_adjoint_printed`). -/
theorem section_4_matrix_hilbert (hn : 0 < n)
    (f g : Lp (CliffordC (n + n)) 2 (volume : Measure (EuclideanSpace ℝ (Fin (n + n)))))
    (F G : Lp (CliffordC (n + n)) 2 (volume : Measure (EuclideanSpace ℝ (Fin (n + n)))) ×
      Lp (CliffordC (n + n)) 2 (volume : Measure (EuclideanSpace ℝ (Fin (n + n))))) :
    (let U := hilbertL2 (n + n); let V := hilbertJL2 n
    matHilbert U V (g, 0) = (hZOp U V g, hZdOp U V g) ∧ circInner (f, 0) (g, 0) = (⟪f, g⟫, 0) ∧
      ‖matHilbert U V G‖ ≤ ‖matHilbert U V‖ * ‖G‖ ∧
      (matHilbert U V (matHilbertDagger U V G) = -G ∧ matHilbertDagger U V (matHilbert U V G) = -G) ∧
      circInner (matHilbert U V F) G = circInner F (-matHilbertDagger U V G)) :=
  have h := anticommInvolutions_hilbert hn
  ⟨matHilbert_diag g, circInner_diag f g, (matHilbert _ _).le_opNorm G,
    h.matHilbert_matHilbertDagger G, h.circInner_matHilbert_left F G⟩

/-- **[BDKDeS09, §4], p. 12, the matrix Hilbert–Dirac operator, on the symbols at `ξ ≠ 0`**:
`𝓗𝐃_{2n} = 𝐃_{2n}𝓗 = −½ diag(𝓗_X∂_X, 𝓗_X∂_X)` (printed `+½`, `section_4_hilbert_dirac_printed`),
`𝓗² = [[0, −1], [−1, 0]]`, `𝐃²_{2n} = [[0, ∂_{Z†}∂_Z + ∂_Z∂_{Z†}], …]` with
`∂_{Z†}∂_Z + ∂_Z∂_{Z†} = ¼Δ`, and `(𝓗𝐃_{2n})² = 𝓗²𝐃²_{2n} = −¼ diag(Δ, Δ)`. -/
theorem section_4_matrix_hilbert_dirac {ξ : EuclideanSpace ℝ (Fin (n + n))} (hξ : ξ ≠ 0) :
    (let h := hilbertSymbol (n + n) ξ; let k := hilbertSymbol (n + n) (jRotVec ξ)
    let t := sqrtLapSymbol ξ
    circ (hZ h k) (hZd h k) * circ (dZ (t * h) (t * k)) (dZd (t * h) (t * k)) =
        circ ((-1 / 2 : ℂ) • (h * (t * h))) 0 ∧
      circ (dZ (t * h) (t * k)) (dZd (t * h) (t * k)) * circ (hZ h k) (hZd h k) =
        circ ((-1 / 2 : ℂ) • (h * (t * h))) 0 ∧
      circ (hZ h k) (hZd h k) * circ (hZ h k) (hZd h k) = circ 0 (-1) ∧
      circ (dZ (t * h) (t * k)) (dZd (t * h) (t * k)) * circ (dZ (t * h) (t * k)) (dZd (t * h) (t * k))
        = circ 0 ((-1 / 4 : ℂ) • (t * t)) ∧
      (circ (hZ h k) (hZd h k) * circ (dZ (t * h) (t * k)) (dZd (t * h) (t * k))) ^ 2 =
        circ (hZ h k) (hZd h k) ^ 2 * circ (dZ (t * h) (t * k)) (dZd (t * h) (t * k)) ^ 2 ∧
      circ (hZ h k) (hZd h k) ^ 2 * circ (dZ (t * h) (t * k)) (dZd (t * h) (t * k)) ^ 2 =
        circ ((1 / 4 : ℂ) • (t * t)) 0) :=
  have s := hilbertDiracSymbols hξ
  ⟨by rw [s.h_mul_d]; exact s.circ_hZ_mul_circ_dZ, by rw [s.h_mul_d]; exact s.circ_dZ_mul_circ_hZ,
    s.circ_hZ_sq, s.circ_dZ_sq, s.circ_hZ_dZ_sq.1, s.circ_hZ_dZ_sq.2⟩

/-! ## Errata -/

/-- **[BDKDeS09, §2], p. 5, as printed, fails**: "`f ∈ H²(ℝ^m)` iff `𝓗_X[f] = f`" (it is
`ē₀𝓗_X[f] = f`, `section_2_hardy`), refuted for `m = 2n`, `n ≥ 1`. -/
theorem section_2_hardy_printed (hn : 0 < n) :
    ¬ ∀ f : Lp (CliffordC (n + n)) 2 (volume : Measure (EuclideanSpace ℝ (Fin (n + n)))),
      f ∈ euclideanHardyL2 (n + n) ↔ hilbertL2 (n + n) f = f :=
  not_forall_mem_euclideanHardyL2_iff hn

/-- **[BDKDeS09, §3], p. 8, as printed, fails**: "`𝓗_Z* = 𝓗_Z`, `𝓗_{Z†}* = 𝓗_{Z†}`" (they are
`−𝓗_{Z†}`, `−𝓗_Z`, `section_3_properties`). -/
theorem section_3_adjoint_printed (hn : 0 < n) :
    (¬ ∀ f g : Lp (CliffordC (n + n)) 2 (volume : Measure (EuclideanSpace ℝ (Fin (n + n)))),
      ⟪hZOp (hilbertL2 (n + n)) (hilbertJL2 n) f, g⟫ =
        ⟪f, hZOp (hilbertL2 (n + n)) (hilbertJL2 n) g⟫) ∧
    ¬ ∀ f g : Lp (CliffordC (n + n)) 2 (volume : Measure (EuclideanSpace ℝ (Fin (n + n)))),
      ⟪hZdOp (hilbertL2 (n + n)) (hilbertJL2 n) f, g⟫ =
        ⟪f, hZdOp (hilbertL2 (n + n)) (hilbertJL2 n) g⟫ :=
  not_forall_inner_hZ_eq hn

/-- **[BDKDeS09, (3.1)], p. 8, as printed, fails**: "`𝓗_Z∂_Z + 𝓗_{Z†}∂_{Z†} = ½𝓗_X∂_X`" (it is
`−½𝓗_X∂_X`, `equation_3_1`). -/
theorem equation_3_1_printed (hn : 0 < n) :
    ¬ ∀ f : 𝓢(EuclideanSpace ℝ (Fin (n + n)), CliffordC (n + n)),
      hZOp (hilbertL2 (n + n)) (hilbertJL2 n) (dZL2 f) +
          hZdOp (hilbertL2 (n + n)) (hilbertJL2 n) (dZdL2 f) =
        (1 / 2 : ℂ) • hilbertL2 (n + n) ((diracS f).toLp 2) :=
  not_forall_hZ_dZ_add_eq_half hn

/-- **[BDKDeS09, §4], p. 12, as printed, fails**: "`𝓗𝐃_{2n} = ½ diag(𝓗_X∂_X, 𝓗_X∂_X)`", on the
symbols at every `ξ ≠ 0` (it is `−½`, `section_4_matrix_hilbert_dirac`). -/
theorem section_4_hilbert_dirac_printed {ξ : EuclideanSpace ℝ (Fin (n + n))} (hξ : ξ ≠ 0) :
    circ (hZ (hilbertSymbol (n + n) ξ) (hilbertSymbol (n + n) (jRotVec ξ)))
        (hZd (hilbertSymbol (n + n) ξ) (hilbertSymbol (n + n) (jRotVec ξ))) *
      circ (dZ (sqrtLapSymbol ξ * hilbertSymbol (n + n) ξ)
          (sqrtLapSymbol ξ * hilbertSymbol (n + n) (jRotVec ξ)))
        (dZd (sqrtLapSymbol ξ * hilbertSymbol (n + n) ξ)
          (sqrtLapSymbol ξ * hilbertSymbol (n + n) (jRotVec ξ))) ≠
      circ ((1 / 2 : ℂ) • (hilbertSymbol (n + n) ξ *
        (sqrtLapSymbol ξ * hilbertSymbol (n + n) ξ))) 0 :=
  circ_hZ_mul_circ_dZ_ne_printed hξ

/-- **[BDKDeS09, §4], p. 12, as printed, fails**: "`𝓗* = 𝓗` w.r.t. `⟨·, ·⟩`" (it is `−𝓗†`,
`section_4_matrix_hilbert`). -/
theorem section_4_adjoint_printed (hn : 0 < n) :
    ¬ ∀ F G : Lp (CliffordC (n + n)) 2 (volume : Measure (EuclideanSpace ℝ (Fin (n + n)))) ×
        Lp (CliffordC (n + n)) 2 (volume : Measure (EuclideanSpace ℝ (Fin (n + n)))),
      circInner (matHilbert (hilbertL2 (n + n)) (hilbertJL2 n) F) G =
        circInner F (matHilbert (hilbertL2 (n + n)) (hilbertJL2 n) G) :=
  not_forall_circInner_matHilbert hn

end CliffordAnalysis.BDKDeS09
