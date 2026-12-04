/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Spherical.HermiteTransformBenchmarkClifford
public import CliffordAnalysis.Polynomial.GegenbauerHermiteExpansion
public import CliffordAnalysis.Spherical.CliffordHermiteReconstruction
public import CliffordAnalysis.Spherical.CliffordHermiteTransformRadial
public import CliffordAnalysis.Spherical.GeneralizedCliffordHermiteExpansion
public import CliffordAnalysis.Spherical.HermiteFilterGaussianFourier
public import CliffordAnalysis.Spherical.HermiteFilterZonalExpansion
public import CliffordAnalysis.Spherical.MultivectorSphericalMonogenic

/-!
# [BDeSS03]: The higher dimensional Hermite transform: a new approach

F. Brackx, N. De Schepper and F. Sommen, "The higher dimensional Hermite transform: a new approach,"
*Complex Variables, Theory and Application* **48** (2003), no. 3, 189–210
(doi:10.1080/0278107031000073579); read in the authors' LaTeX source and its 24-page preprint PDF,
whose pages the docstrings give.  §1, pp. 1–3: introduction.  §2, pp. 3–5: Martens' one-dimensional
Hermite transform: window, weight, (1), the orthonormal `G_n^σ`, (2), (3), Parseval, the filter
functions, the pattern functions.  §3, pp. 5–8: the tensor-product transform in `ℝᵐ` and the
generating functions of its filter functions and coefficients.  §4, pp. 8–10: Clifford analysis.
§5, pp. 10–14: the Fischer decomposition of `⟨u, x⟩ᵏ/k!` into zonal monogenics, the Proposition
(p. 11), (4), the generalized Clifford–Hermite polynomials and the expansion of the classical filter
functions.  §6, pp. 14–16: the Clifford–Hermite transform, (5), (6), the filter functions and their
Fourier transforms.  §7, pp. 16–17: the generalized Clifford–Hermite transform.  §8, pp. 17–20: the
Clifford–Hermite CWT, (7), (8), `σ = √2μ`, (9), (10).  §9, pp. 20–22: four benchmark signals for
`D_1^σ` in `ℝ³`.  The equations are numbered as the source's labelled displays, in order.  The
typescript "The Hermite transform in Clifford analysis" (with S. Makram-Ebeid, 23 pp.) is another
version of the paper, with the same sections and statements.

The setting.  §2: the window, polynomials, functions, filters, coefficients, weight and pattern
functions `Ṽ^σ, G_n^σ, K_n^σ, D_n^σ, L_n^σ, W̃^σ, Q_n^σ` are `hermiteWindow`,
`hermiteTransformPoly`, `hermiteTransformFunction`, `hermiteFilter`, `hermiteCoefficient`,
`hermiteWeight`, `hermitePattern`; `Hₙ` is `physHermite n`.  §3: `x ∈ ℝᵐ` is
`EuclideanSpace ℝ (Fin m)`; the multi-dimensional objects carry the suffix `Multi`, the grid
`P = Tℤᵐ` has the points `hermiteGridPoint T k`, `F̃_i^σ` and `F̃^σ` are
`hermiteFilterGeneratingTerm`, `hermiteFilterGenerating`, `L^σ(u; t)` is
`hermiteCoefficientGenerating`, `u^α` is `euclideanMonomial α u` and `∂^α` is
`euclideanPartialMulti α`.  §§4–8: Clifford-valued functions on `EuclideanPoint m` with values in
`EuclideanCliffordAlgebra m` (`e_j² = −1`), vectors `CliffordAlgebra.ι (euclideanQuadraticForm m) x`,
`u ∧ x = wedgeBivector u x`, the Dirac operators `smoothDirac`, `smoothRightDirac`; `B_{s,k}`, `Z_k`,
`Z_{k,s}` are `fischerZonalCoefficient`, `zonalMonogenic`, `fischerZonalMonogenic`; `S(∂)` is
`scalarPolynomialDiffOp`, `cliffordPolynomialDiffOp`; `F_k(u; x) = (1/k!)⟨u, ∂⟩ᵏ V` is
`gaussianDirectionalTerm`; `H_{n,k}` is `cliffordHermiteRadial m k n` (`H_n = H_{n,0}`), `γ_{n,k}` is
`cliffordHermiteTransformConst m n k`, `V^σ, K_n^σ, L_n^σ(p), D_n^σ, Q_n^σ` of §6 are
`cliffordHermiteWindow`, `cliffordHermiteTransformFunction`, `cliffordHermiteCoeff`,
`cliffordHermiteFilter`, `cliffordHermitePattern`, those of §7 carry the prefix `genCliffordHermite`;
`ψ_n`, `ψ_n^{a,b}`, `L_n(a, b)`, `C_n` are `cliffordHermiteWavelet`, `cliffordHermiteWaveletFamily`,
`cliffordHermiteCWT`, `cliffordHermiteAdmissibility`.  §9: `D_1^σ` with `γ_1` a parameter `γ`; the
paper's `p₁, p₂, p₃`, `e₁, e₂, e₃` are `p 0, p 1, p 2` and `euclideanCliffordGenerator 0, 1, 2`.

Where the formal statement departs from the paper:

* "under very general conditions" (2), (3), Parseval and their §3 analogues are read in the real
  `L²(ℝ)` / `L²(ℝᵐ)`, for `Ṽ^σ(· − a) L ∈ L²`; the pattern-function expansions for `L ∈ L²`, with the
  sum over the grid outside and over the orders inside (as they are derived from (1) and (2)), and in
  the paper's order (orders outside) under the amalgam condition `∑_p ‖Ṽ^σ(· − p) L‖₂ < ∞`, which
  every `L ∈ L²` of bounded support satisfies;
* the nested indices `i₁ ≥ ⋯ ≥ iₘ` of §3 are the multi-index `α = (i₁ − i₂, …, iₘ)`, `|α| = i₁`; the
  iterated integral `∫dx₁⋯∫dxₘ` is the integral over `ℝᵐ`; the square grid is `Tℤᵐ`;
  `(∑ uⱼ ∂/∂(xⱼ/σ))ⁱ` is `σⁱ` times the `i`-th line derivative along `u`; `F̃^σ` is defined by its
  closed form `Ṽ^σ(x + σu/√2)²` and both series of the paper are proved to sum to it;
* the zonal monogenics are stated for `m ≥ 3` (the printed `Γ(m/2 − 1)` is `Γ(0)` at `m = 2`); `Z_k` is
  defined as a polynomial, the printed formula with `t = ⟨u, x⟩/(|u||x|)` being a theorem for
  `u, x ≠ 0`, and `C_{−1}^{m/2}` is read as `0`; "left monogenic in `u`", "right monogenic in `x`"
  through the smooth Dirac operators;
* the Fourier transform is the paper's `∫ e^{−i⟨x, y⟩} F(x) dx`, in the complex coordinates of `ℂ_m`;
  the Funk–Hecke and Bessel steps of the proof of the Proposition are not restated, the end points of
  the proof are; in `D̂_{n,k}` the operator `P_k(i∂_y)` is replaced by its value from the corrected
  Proposition;
* §6's sampling grid `P` is any set of points with the weight summable and nonzero; `A_{m−1}` is the
  area of `S^{m−1}`, as the paper defines it (p. 11); the `γ_{n,k}` are the norms under the paper's
  tacit normalization `∫_{S^{m−1}} P̄_k P_k = A_{m−1}`;
* the reconstruction (8) of the CWT, quoted from [Bra2], is proved in its weak form: for real
  Schwartz signals `L`, `g`, `∫_0^∞ (∫ ⟨ψ_n^{a,b}, g⟩ L_n(a, b) db) da/a^{m+1} = C_n ∫ g L`, the
  integral over the dilations outside; the paper's constant `1/C_n` is right;
* the delta signals of §9 are the line, plane and half-line integrals of `D_1^σ(p − ·)`; the limits are
  read along filters uniform in the remaining coordinates; "perpendicular to the `x`-axis" as the
  difference from the infinite rod's coefficient, which has no `e₁`-component, tending to `0`.

Printed forms refuted (`_printed`): the Proposition and the last display of its proof (the constant
`A_{m−1}Γ((m−1)/2)/(2π^{(m−1)/2})`, Funk–Hecke's `A_{m−2}` replaced by `A_{m−1}`; corrected `1`,
resp. `(2π)^{m/2}`), the three displays of §5 that carry the same constant and the final decomposition of
`D^{√2σ}_α` (corrected `1/((2π)^{m/2}σ^{m+i₁})`), (6) and (10) (the radial and `x`-radial `K_j` span
no non-radial signal; corrected for radial signals and as the coefficient formula), the decomposition of
§7 with one `P_l` per degree (for every `m ≥ 3`),
and §9's "maximum value for `p₁ = 1` and minimum value for `p₁ = −1`"
(the signs are reversed and the extrema lie beyond `∓1`).

This file is [BDeSS03]'s reference key: `references.md` points here and records how the paper was
read.
-/

@[expose] public section

noncomputable section

open ClassicalAnalysis

namespace CliffordAnalysis.BDeSS03

/-! ## §2: the classical one-dimensional Hermite transform -/

section

open Real Polynomial MeasureTheory ClassicalAnalysis

/-- **[BDeSS03, §2]**, p. 4: the standard Hermite polynomial
`Hₙ(x) = (−1)ⁿ exp(x²) dⁿ/dxⁿ exp(−x²)` (Rodrigues' formula for `physHermite`). -/
theorem section_2_rodrigues (n : ℕ) (x : ℝ) :
    physHermite n x = (-1) ^ n * rexp (x ^ 2) * iteratedDeriv n (fun y => rexp (-y ^ 2)) x :=
  physHermite_eq_iteratedDeriv n x

/-- **[BDeSS03, §2]**, p. 3: the polynomials `G_n^σ` are orthonormal with respect to
`(Ṽ^σ(x))²`: `∫ (Ṽ^σ(x))² G_m^σ(x) G_n^σ(x) dx = δ_{m,n}`. -/
theorem section_2_orthonormal (σ : ℝ) (hσ : 0 < σ) (m n : ℕ) :
    ∫ x, hermiteWindow σ x ^ 2 * hermiteTransformPoly σ m x * hermiteTransformPoly σ n x =
      if m = n then 1 else 0 :=
  integral_hermiteWindow_sq_mul_hermiteTransformPoly hσ m n

/-- **[BDeSS03, §2]**, pp. 3–4: "these uniquely determined polynomials" — polynomials of degree
`n` with positive leading coefficient, orthonormal for `(Ṽ^σ)²`, are `G_n^σ = (2ⁿ n!)^{−1/2} Hₙ(x/σ)`. -/
theorem section_2_unique (σ : ℝ) (hσ : 0 < σ) (p : ℕ → ℝ[X])
    (hp : ∀ n, (p n).natDegree = n) (hpl : ∀ n, 0 < (p n).leadingCoeff)
    (hpo : ∀ m n, ∫ x, hermiteWindow σ x ^ 2 * (p m).eval x * (p n).eval x =
      if m = n then 1 else 0) (n : ℕ) (x : ℝ) :
    (p n).eval x = hermiteTransformPoly σ n x :=
  eval_eq_hermiteTransformPoly_of_orthonormal hσ hp hpl hpo n x

/-- **[BDeSS03, §2]**, p. 3: the weight function `W̃^σ(x) = ∑_k Ṽ^σ(x − kT)` converges. -/
theorem section_2_weight_summable (σ T : ℝ) (hσ : 0 < σ) (hT : 0 < T) (x : ℝ) :
    Summable fun k : ℤ => hermiteWindow σ (x - k * T) :=
  summable_hermiteWindow_sub hσ hT x

/-- **[BDeSS03, §2]**, p. 3: "The function `W̃^σ(x)`, the so-called weight function, is positive
for all `x`." -/
theorem section_2_weight_pos (σ T : ℝ) (hσ : 0 < σ) (hT : 0 < T) (x : ℝ) :
    0 < hermiteWeight σ T x :=
  hermiteWeight_pos hσ hT x

/-- **[BDeSS03, §2, (1)]**, p. 3:
`L(x) = (W̃^σ(x))⁻¹ ∑_{k=−∞}^{+∞} L(x) Ṽ^σ(x − kT)`. -/
theorem equation_1 (σ T : ℝ) (hσ : 0 < σ) (hT : 0 < T) (L : ℝ → ℝ) (x : ℝ) :
    L x = (hermiteWeight σ T x)⁻¹ * ∑' k : ℤ, L x * hermiteWindow σ (x - k * T) :=
  eq_hermiteWeight_inv_mul_tsum hσ hT L x

/-- **[BDeSS03, §2, (2)]**, p. 4: `Ṽ^σ(x − kT) L(x) = ∑_{n=0}^∞ L_n^σ(kT) K_n^σ(x − kT)`, read in
`L²(ℝ)` for `Ṽ^σ(· − kT) L ∈ L²(ℝ)` ("under very general conditions"). -/
theorem equation_2 (σ T : ℝ) (hσ : 0 < σ) (L : ℝ → ℝ) (k : ℤ)
    (hL : MemLp (fun x => hermiteWindow σ (x - k * T) * L x) 2 volume) :
    HasSum (fun n => hermiteCoefficient σ L n (k * T) • hermiteTransformLp σ n (k * T))
      (hL.toLp _) :=
  hasSum_hermiteCoefficient_smul_hermiteTransformLp hσ hL

/-- **[BDeSS03, §2, (2)]**, p. 4: the `K_n^σ(· − a)`, `K_n^σ = Ṽ^σ G_n^σ`, are an orthonormal
basis of `L²(ℝ)` (the "orthogonal functions" of the decomposition). -/
theorem section_2_basis (σ : ℝ) (hσ : 0 < σ) (a : ℝ) :
    ⇑(hermiteTransformBasis hσ a) = fun n => hermiteTransformLp σ n a :=
  coe_hermiteTransformBasis hσ a

/-- **[BDeSS03, §2, (3)]**, p. 4: the Hermite coefficient
`L_n^σ(kT) = ∫ L(x) G_n^σ(x − kT) (Ṽ^σ(x − kT))² dx` is the coefficient of (2). -/
theorem equation_3 (σ T : ℝ) (L : ℝ → ℝ) (n : ℕ) (k : ℤ)
    (hL : MemLp (fun x => hermiteWindow σ (x - k * T) * L x) 2 volume) :
    hermiteCoefficient σ L n (k * T) = inner ℝ (hermiteTransformLp σ n (k * T)) (hL.toLp _) :=
  hermiteCoefficient_eq_inner σ n hL

/-- **[BDeSS03, §2]**, p. 4, Parseval within each window:
`∫ L²(x) (Ṽ^σ(x − kT))² dx = ∑_{n=0}^∞ (L_n^σ(kT))²`. -/
theorem section_2_parseval (σ T : ℝ) (hσ : 0 < σ) (L : ℝ → ℝ) (k : ℤ)
    (hL : MemLp (fun x => hermiteWindow σ (x - k * T) * L x) 2 volume) :
    HasSum (fun n => hermiteCoefficient σ L n (k * T) ^ 2)
      (∫ x, L x ^ 2 * hermiteWindow σ (x - k * T) ^ 2) :=
  hasSum_hermiteCoefficient_sq hσ hL

/-- **[BDeSS03, §2]**, p. 4: `L_n^σ(kT)` is the convolution of `L` with `D_n^σ`, sampled at `kT`. -/
theorem section_2_convolution (σ T : ℝ) (L : ℝ → ℝ) (n : ℕ) (k : ℤ) :
    hermiteCoefficient σ L n (k * T) =
      convolution L (hermiteFilter σ n) (ContinuousLinearMap.mul ℝ ℝ) volume (k * T) :=
  hermiteCoefficient_eq_convolution σ L n (k * T)

/-- **[BDeSS03, §2]**, p. 4: `D_n^σ(x) = G_n^σ(−x)(Ṽ^σ(−x))²
= (−1)ⁿ/√(2ⁿ n!) · 1/(σ√π) · Hₙ(x/σ) exp(−x²/σ²)`. -/
theorem section_2_filter (σ : ℝ) (hσ : 0 < σ) (n : ℕ) (x : ℝ) :
    hermiteFilter σ n x = (-1) ^ n / √(2 ^ n * (n.factorial : ℝ)) * (1 / (σ * √π)) *
      physHermite n (x / σ) * rexp (-x ^ 2 / σ ^ 2) :=
  hermiteFilter_eq hσ n x

/-- **[BDeSS03, §2]**, p. 4: `D_n^σ(x) = σⁿ/√(2ⁿ n!) dⁿ/dxⁿ (1/(σ√π) exp(−x²/σ²))`. -/
theorem section_2_filter_derivative (σ : ℝ) (hσ : 0 < σ) (n : ℕ) (x : ℝ) :
    hermiteFilter σ n x = σ ^ n / √(2 ^ n * (n.factorial : ℝ)) *
      iteratedDeriv n (fun y => 1 / (σ * √π) * rexp (-y ^ 2 / σ ^ 2)) x :=
  hermiteFilter_eq_iteratedDeriv hσ n x

/-- **[BDeSS03, §2]**, p. 5: the expansion into pattern functions
`L(x) = ∑_{n=0}^∞ ∑_{k=−∞}^{+∞} L_n^σ(kT) Q_n^σ(x − kT)`, `Q_n^σ = K_n^σ / W̃^σ`, in the paper's
order, read in `L²(ℝ)` for `L ∈ L²(ℝ)` with `∑_k ‖Ṽ^σ(· − kT) L‖_{L²} < ∞`. -/
theorem section_2_pattern (σ T : ℝ) (hσ : 0 < σ) (hT : 0 < T) (L : ℝ → ℝ)
    (hL : MemLp L 2 volume)
    (hs : Summable fun k : ℤ => √(∫ x, (hermiteWindow σ (x - k * T) * L x) ^ 2)) :
    HasSum (fun n => ∑' k : ℤ,
        hermiteCoefficient σ L n (k * T) • (memLp_hermitePattern_sub hσ hT n (k * T)).toLp _)
      (hL.toLp L) :=
  hasSum_tsum_hermiteCoefficient_smul_hermitePattern hσ hT hL hs

/-- **[BDeSS03, §2]**, p. 5: the pattern-function expansion for every `L ∈ L²(ℝ)`, in the order
in which it comes from (1) and (2): within the window `k`,
`Ṽ^σ(x − kT) L(x) / W̃^σ(x) = ∑ₙ L_n^σ(kT) Q_n^σ(x − kT)`. -/
theorem section_2_pattern_window (σ T : ℝ) (hσ : 0 < σ) (hT : 0 < T) (L : ℝ → ℝ)
    (hL : MemLp L 2 volume) (k : ℤ) :
    HasSum (fun n => hermiteCoefficient σ L n (k * T) •
        (memLp_hermitePattern_sub hσ hT n (k * T)).toLp _)
      ((memLp_div_hermiteWeight hσ hT (memLp_hermiteWindow_sub_mul σ hL (k * T))).toLp _) :=
  hasSum_hermiteCoefficient_smul_hermitePattern hσ hT hL k

/-- **[BDeSS03, §2]**, p. 5: … and the windows reassemble `L`:
`∑_k Ṽ^σ(x − kT) L(x) / W̃^σ(x) = L(x)` in `L²(ℝ)`. -/
theorem section_2_pattern_windows (σ T : ℝ) (hσ : 0 < σ) (hT : 0 < T) (L : ℝ → ℝ)
    (hL : MemLp L 2 volume) :
    HasSum (fun k : ℤ =>
        (memLp_div_hermiteWeight hσ hT (memLp_hermiteWindow_sub_mul σ hL (k * T))).toLp _)
      (hL.toLp L) :=
  hasSum_hermiteWindow_mul_div_hermiteWeight hσ hT hL

end

/-! ## §3: the classical higher-dimensional Hermite transform -/

section

open ClassicalAnalysis Real MeasureTheory

variable {m : ℕ}

/-- **[BDeSS03, §3]**, p. 5: the window `Ṽ^σ(x) = (1/√(√π σ))ᵐ exp(−(x₁² + ⋯ + xₘ²)/(2σ²))` is
separable, `Ṽ^σ(x) = Ṽ^σ(x₁) ⋯ Ṽ^σ(xₘ)`. -/
theorem section_3_window_separable (σ : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    hermiteWindowMulti σ x = ∏ j, hermiteWindow σ (x j) :=
  hermiteWindowMulti_eq_prod σ x

/-- **[BDeSS03, §3]**, p. 5: `G_{i₁−i₂,…,iₘ}^σ(x) = (2^{i₁}(i₁ − i₂)! ⋯ iₘ!)^{−1/2}
H_{i₁−i₂}(x₁/σ) ⋯ H_{iₘ}(xₘ/σ) = G_{i₁−i₂}^σ(x₁) ⋯ G_{iₘ}^σ(xₘ)`. -/
theorem section_3_poly_separable (σ : ℝ) (α : Fin m → ℕ) (x : EuclideanSpace ℝ (Fin m)) :
    hermiteTransformPolyMulti σ α x =
      1 / √(2 ^ (∑ j, α j) * ∏ j, ((α j).factorial : ℝ)) * ∏ j, physHermite (α j) (x j / σ) ∧
    hermiteTransformPolyMulti σ α x = ∏ j, hermiteTransformPoly σ (α j) (x j) :=
  ⟨rfl, hermiteTransformPolyMulti_eq_prod σ α x⟩

/-- **[BDeSS03, §3]**, p. 6: the `G_α^σ` are orthonormal with respect to `(Ṽ^σ(x))²`,
`∫ (Ṽ^σ(x))² G_α^σ(x) G_β^σ(x) dx = δ_{α,β}`. -/
theorem section_3_orthonormal {σ : ℝ} (hσ : 0 < σ) (α β : Fin m → ℕ) :
    ∫ x, hermiteWindowMulti σ x ^ 2 * hermiteTransformPolyMulti σ α x *
      hermiteTransformPolyMulti σ β x = if α = β then 1 else 0 :=
  integral_hermiteWindowMulti_sq_mul_hermiteTransformPolyMulti hσ α β

/-- **[BDeSS03, §3]**, p. 6, "in a similar way as in the one dimensional case": the windowed
signal is expanded in the translates `K_α^σ(· − a)`, a Hilbert basis of `L²(ℝᵐ)`,
`Ṽ^σ(x − a) L(x) = ∑_α L_α^σ(a) K_α^σ(x − a)` in `L²(ℝᵐ)`. -/
theorem section_3_local_decomposition {σ : ℝ} (hσ : 0 < σ)
    {L : EuclideanSpace ℝ (Fin m) → ℝ} {a : EuclideanSpace ℝ (Fin m)}
    (hL : MemLp (fun x => hermiteWindowMulti σ (x - a) * L x) 2 volume) :
    HasSum (fun α => hermiteCoefficientMulti σ L α a • hermiteTransformLpMulti σ α a)
      (hL.toLp _) :=
  hasSum_hermiteCoefficientMulti_smul_hermiteTransformLpMulti hσ hL

/-- **[BDeSS03, §3]**, p. 6: Parseval's theorem in each window,
`∫ L²(x) (Ṽ^σ(x − a))² dx = ∑_α (L_α^σ(a))²`. -/
theorem section_3_parseval {σ : ℝ} (hσ : 0 < σ)
    {L : EuclideanSpace ℝ (Fin m) → ℝ} {a : EuclideanSpace ℝ (Fin m)}
    (hL : MemLp (fun x => hermiteWindowMulti σ (x - a) * L x) 2 volume) :
    HasSum (fun α => hermiteCoefficientMulti σ L α a ^ 2)
      (∫ x, L x ^ 2 * hermiteWindowMulti σ (x - a) ^ 2) :=
  hasSum_hermiteCoefficientMulti_sq hσ hL

/-- **[BDeSS03, §3]**, p. 6: the weight `W̃^σ(x) = ∑_{p ∈ P} Ṽ^σ(x − p)` over the square grid
`P = Tℤᵐ`. -/
theorem section_3_weight {σ T : ℝ} (hσ : 0 < σ) (hT : 0 < T) (x : EuclideanSpace ℝ (Fin m)) :
    HasSum (fun k : Fin m → ℤ => hermiteWindowMulti σ (x - hermiteGridPoint T k))
      (hermiteWeightMulti σ T x) :=
  hasSum_hermiteWeightMulti hσ hT x

/-- **[BDeSS03, §3]**, p. 6: "the positive weight function" `W̃^σ`. -/
theorem section_3_weight_pos {σ T : ℝ} (hσ : 0 < σ) (hT : 0 < T)
    (x : EuclideanSpace ℝ (Fin m)) : 0 < hermiteWeightMulti σ T x :=
  hermiteWeightMulti_pos hσ hT x

/-- **[BDeSS03, §3]**, p. 6: the pattern functions
`Q_α^σ(x) = Ṽ^σ(x) G_α^σ(x)/W̃^σ(x) = Q_{α₁}^σ(x₁) ⋯ Q_{αₘ}^σ(xₘ)`. -/
theorem section_3_pattern {σ T : ℝ} (hσ : 0 < σ) (hT : 0 < T) (α : Fin m → ℕ)
    (x : EuclideanSpace ℝ (Fin m)) :
    hermitePatternMulti σ T α x =
        hermiteWindowMulti σ x * hermiteTransformPolyMulti σ α x / hermiteWeightMulti σ T x ∧
      hermitePatternMulti σ T α x = ∏ j, hermitePattern σ T (α j) (x j) :=
  ⟨rfl, hermitePatternMulti_eq_prod hσ hT α x⟩

/-- **[BDeSS03, §3]**, p. 6: the decomposition `L(x) = ∑_α ∑_{p ∈ P} L_α^σ(p) Q_α^σ(x − p)` in
`L²(ℝᵐ)`, in the source's order, for `L ∈ L²(ℝᵐ)` with `∑_{p ∈ P} ‖Ṽ^σ(· − p) L‖_{L²} < ∞`. -/
theorem section_3_decomposition {σ T : ℝ} (hσ : 0 < σ) (hT : 0 < T)
    {L : EuclideanSpace ℝ (Fin m) → ℝ} (hL : MemLp L 2 volume)
    (hs : Summable fun k : Fin m → ℤ =>
      √(∫ x, (hermiteWindowMulti σ (x - hermiteGridPoint T k) * L x) ^ 2)) :
    HasSum (fun α => ∑' k : Fin m → ℤ, hermiteCoefficientMulti σ L α (hermiteGridPoint T k) •
        (memLp_hermitePatternMulti_sub hσ hT α (hermiteGridPoint T k)).toLp _) (hL.toLp L) :=
  hasSum_tsum_hermiteCoefficientMulti_smul_hermitePatternMulti hσ hT hL hs

/-- **[BDeSS03, §3]**, p. 6: the decomposition for every `L ∈ L²(ℝᵐ)`, the grid sum outside:
in the window `p_k`, `Ṽ^σ(x − p_k) L(x)/W̃^σ(x) = ∑_α L_α^σ(p_k) Q_α^σ(x − p_k)`, and these
windowed pieces sum to `L` over `k ∈ ℤᵐ`. -/
theorem section_3_decomposition_l2 {σ T : ℝ} (hσ : 0 < σ) (hT : 0 < T)
    {L : EuclideanSpace ℝ (Fin m) → ℝ} (hL : MemLp L 2 volume) :
    (∀ k : Fin m → ℤ, HasSum (fun α => hermiteCoefficientMulti σ L α (hermiteGridPoint T k) •
        (memLp_hermitePatternMulti_sub hσ hT α (hermiteGridPoint T k)).toLp _)
      ((memLp_div_hermiteWeightMulti hσ hT
        (memLp_hermiteWindowMulti_sub_mul σ hL (hermiteGridPoint T k))).toLp _)) ∧
    HasSum (fun k : Fin m → ℤ => (memLp_div_hermiteWeightMulti hσ hT
        (memLp_hermiteWindowMulti_sub_mul σ hL (hermiteGridPoint T k))).toLp _) (hL.toLp L) :=
  ⟨hasSum_hermiteCoefficientMulti_smul_hermitePatternMulti hσ hT hL,
    hasSum_hermiteWindowMulti_mul_div_hermiteWeightMulti hσ hT hL⟩

/-- **[BDeSS03, §3]**, p. 6: the Hermite coefficients are obtained by convolving the signal with
the filter functions, `L_α^σ(t) = (L ⋆ D_α^σ)(t)`. -/
theorem section_3_convolution (σ : ℝ) (L : EuclideanSpace ℝ (Fin m) → ℝ) (α : Fin m → ℕ)
    (t : EuclideanSpace ℝ (Fin m)) :
    hermiteCoefficientMulti σ L α t =
      convolution L (hermiteFilterMulti σ α) (ContinuousLinearMap.mul ℝ ℝ) volume t :=
  hermiteCoefficientMulti_eq_convolution σ L α t

/-- **[BDeSS03, §3]**, p. 6: the filter functions
`D_α^σ(x) = (Ṽ^σ(−x))² G_α^σ(−x) = (−1)^{i₁}/√(2^{i₁}(i₁ − i₂)! ⋯ iₘ!) (1/(√π σ))ᵐ
H_{i₁−i₂}(x₁/σ) ⋯ H_{iₘ}(xₘ/σ) exp(−(x₁² + ⋯ + xₘ²)/σ²) = D_{i₁−i₂}^σ(x₁) ⋯ D_{iₘ}^σ(xₘ)`. -/
theorem section_3_filter {σ : ℝ} (hσ : 0 < σ) (α : Fin m → ℕ) (x : EuclideanSpace ℝ (Fin m)) :
    hermiteFilterMulti σ α x =
        (-1) ^ (∑ j, α j) / √(2 ^ (∑ j, α j) * ∏ j, ((α j).factorial : ℝ)) *
          (1 / (√π * σ)) ^ m * (∏ j, physHermite (α j) (x j / σ)) *
            rexp (-(∑ j, x j ^ 2) / σ ^ 2) ∧
      hermiteFilterMulti σ α x = ∏ j, hermiteFilter σ (α j) (x j) :=
  ⟨hermiteFilterMulti_eq hσ α x, hermiteFilterMulti_eq_prod σ α x⟩

/-- **[BDeSS03, §3]**, p. 7: the filter functions are derivatives of a Gaussian,
`D_α^σ(x) = σ^{i₁}/√(2^{i₁}(i₁ − i₂)! ⋯ iₘ!) (1/(√π σ))ᵐ ∂^{i₁−i₂}/∂x₁^{i₁−i₂} ⋯ ∂^{iₘ}/∂xₘ^{iₘ}
exp(−(x₁² + ⋯ + xₘ²)/σ²)`. -/
theorem section_3_filter_derivative {σ : ℝ} (hσ : 0 < σ) (α : Fin m → ℕ)
    (x : EuclideanSpace ℝ (Fin m)) :
    hermiteFilterMulti σ α x =
      σ ^ (∑ j, α j) / √(2 ^ (∑ j, α j) * ∏ j, ((α j).factorial : ℝ)) * (1 / (√π * σ)) ^ m *
        euclideanPartialMulti α (fun y => rexp (-(∑ j, y j ^ 2) / σ ^ 2)) x :=
  hermiteFilterMulti_eq_euclideanPartialMulti hσ α x

/-- **[BDeSS03, §3]**, p. 7: the operator `∑ⱼ uⱼ ∂/∂(xⱼ/σ)` whose powers define `F̃_i^σ` is `σ`
times the derivative `∂_u = ∑ⱼ uⱼ ∂/∂xⱼ` in the direction `u`, on functions differentiable at
`x` (with `∂/∂(xⱼ/σ) = σ ∂/∂xⱼ`). -/
theorem section_3_directional {f : EuclideanSpace ℝ (Fin m) → ℝ}
    {x : EuclideanSpace ℝ (Fin m)} (hf : DifferentiableAt ℝ f x) (u : EuclideanSpace ℝ (Fin m)) :
    lineDeriv ℝ f x u = ∑ j, u j * euclideanPartial j f x :=
  lineDeriv_eq_sum_mul_euclideanPartial hf u

/-- **[BDeSS03, §3]**, p. 7: `F̃_{i₁}^σ(u; x) = (1/i₁!)(u₁ ∂/∂(x₁/σ) + ⋯ + uₘ ∂/∂(xₘ/σ))^{i₁}
(Ṽ^σ(x))² = (1/(√π σ))ᵐ ∑_{|k| = i₁} u^k/k! ∂^k/∂(x/σ)^k exp(−(x₁² + ⋯ + xₘ²)/σ²)`. -/
theorem section_3_generating_term {σ : ℝ} (hσ : 0 < σ) (i : ℕ) (u x : EuclideanSpace ℝ (Fin m)) :
    hermiteFilterGeneratingTerm σ i u x = (1 / (√π * σ)) ^ m *
      ∑ k ∈ Finset.Nat.antidiagonalTuple m i, euclideanMonomial k u /
        (∏ j, ((k j).factorial : ℝ)) *
          (σ ^ i * euclideanPartialMulti k (fun y => rexp (-(∑ j, y j ^ 2) / σ ^ 2)) x) :=
  hermiteFilterGeneratingTerm_eq_euclideanPartialMulti hσ i u x

/-- **[BDeSS03, §3]**, p. 7: `F̃_{i₁}^σ(u; x) = 2^{i₁/2} ∑_{|α| = i₁} (α!)^{−1/2} u^α D_α^σ(x)`. -/
theorem section_3_generating_term_filter {σ : ℝ} (hσ : 0 < σ) (i : ℕ)
    (u x : EuclideanSpace ℝ (Fin m)) :
    hermiteFilterGeneratingTerm σ i u x = 2 ^ ((i : ℝ) / 2) *
      ∑ α ∈ Finset.Nat.antidiagonalTuple m i,
        euclideanMonomial α u / √(∏ j, ((α j).factorial : ℝ)) * hermiteFilterMulti σ α x :=
  hermiteFilterGeneratingTerm_eq hσ i u x

/-- **[BDeSS03, §3]**, p. 7: `D_α^σ(x) = 2^{−i₁/2} (α!)^{−1/2} ∂^α/∂u^α F̃_{i₁}^σ(u; x)`,
`i₁ = |α|`, at every `u`. -/
theorem section_3_filter_from_generating_term {σ : ℝ} (hσ : 0 < σ) (α : Fin m → ℕ)
    (x u : EuclideanSpace ℝ (Fin m)) :
    hermiteFilterMulti σ α x = 1 / 2 ^ (((∑ j, α j : ℕ) : ℝ) / 2) *
      (1 / √(∏ j, ((α j).factorial : ℝ))) *
        euclideanPartialMulti α (fun v => hermiteFilterGeneratingTerm σ (∑ j, α j) v x) u :=
  hermiteFilterMulti_eq_euclideanPartialMulti_hermiteFilterGeneratingTerm hσ α x u

/-- **[BDeSS03, §3]**, pp. 7–8: the generating function
`F̃^σ(u; x) = ∑_{i₁} 2^{−i₁/2} (1/i₁!)(∑ⱼ uⱼ ∂/∂(xⱼ/σ))^{i₁} (Ṽ^σ(x))²
= ∑_α (α!)^{−1/2} u^α D_α^σ(x)`, with sum `(Ṽ^σ(x + σu/√2))²`. -/
theorem section_3_generating {σ : ℝ} (hσ : 0 < σ) (u x : EuclideanSpace ℝ (Fin m)) :
    HasSum (fun i : ℕ => 1 / 2 ^ ((i : ℝ) / 2) * hermiteFilterGeneratingTerm σ i u x)
        (hermiteFilterGenerating σ u x) ∧
      HasSum (fun α => euclideanMonomial α u / √(∏ j, ((α j).factorial : ℝ)) *
        hermiteFilterMulti σ α x) (hermiteFilterGenerating σ u x) :=
  ⟨hasSum_hermiteFilterGeneratingTerm hσ u x, hasSum_hermiteFilterGenerating hσ u x⟩

/-- **[BDeSS03, §3]**, p. 8: `F̃^σ` generates the filter functions,
`D_α^σ(x) = (α!)^{−1/2} (∂^α/∂u^α F̃^σ(u; x))_{u=0}`. -/
theorem section_3_filter_from_generating {σ : ℝ} (hσ : 0 < σ) (α : Fin m → ℕ)
    (x : EuclideanSpace ℝ (Fin m)) :
    hermiteFilterMulti σ α x = 1 / √(∏ j, ((α j).factorial : ℝ)) *
      euclideanPartialMulti α (fun u => hermiteFilterGenerating σ u x) 0 :=
  hermiteFilterMulti_eq_euclideanPartialMulti_hermiteFilterGenerating hσ α x

/-- **[BDeSS03, §3]**, p. 8: for `L ∈ L²(ℝᵐ)`,
`L_α^σ(t) = (L ⋆ D_α^σ)(t) = (α!)^{−1/2} (∂^α/∂u^α (L ⋆ F̃^σ(u; ·))(t))_{u=0}`. -/
theorem section_3_coefficient_from_generating {σ : ℝ} (hσ : 0 < σ)
    {L : EuclideanSpace ℝ (Fin m) → ℝ} (hL : MemLp L 2 volume) (α : Fin m → ℕ)
    (t : EuclideanSpace ℝ (Fin m)) :
    hermiteCoefficientMulti σ L α t = 1 / √(∏ j, ((α j).factorial : ℝ)) *
      euclideanPartialMulti α (fun u => hermiteCoefficientGenerating σ L u t) 0 :=
  hermiteCoefficientMulti_eq_euclideanPartialMulti_hermiteCoefficientGenerating hσ hL α t

/-- **[BDeSS03, §3]**, p. 8: the generating function of the Hermite coefficients, for
`L ∈ L²(ℝᵐ)`: the series `L̃^σ(u; t) = ∑_α (1/α!) u^α (∂^α/∂u^α L^σ(u; t))_{u=0}` sums to
`L^σ(u; t)`. -/
theorem section_3_coefficient_generating {σ : ℝ} (hσ : 0 < σ)
    {L : EuclideanSpace ℝ (Fin m) → ℝ} (hL : MemLp L 2 volume) (u t : EuclideanSpace ℝ (Fin m)) :
    HasSum (fun α => euclideanMonomial α u / (∏ j, ((α j).factorial : ℝ)) *
        euclideanPartialMulti α (fun v => hermiteCoefficientGenerating σ L v t) 0)
        (hermiteCoefficientGenerating σ L u t) :=
  hasSum_euclideanPartialMulti_hermiteCoefficientGenerating hσ hL u t

/-- **[BDeSS03, §3]**, p. 8: the generating function of the Hermite coefficients, for
`L ∈ L²(ℝᵐ)`: `L̃^σ(u; t) = ∑_α (α!)^{−1/2} u^α L_α^σ(t)`, summing to `L^σ(u; t)`. -/
theorem section_3_coefficient_generating_coefficients {σ : ℝ} (hσ : 0 < σ)
    {L : EuclideanSpace ℝ (Fin m) → ℝ} (hL : MemLp L 2 volume) (u t : EuclideanSpace ℝ (Fin m)) :
    HasSum (fun α => euclideanMonomial α u / √(∏ j, ((α j).factorial : ℝ)) *
        hermiteCoefficientMulti σ L α t) (hermiteCoefficientGenerating σ L u t) :=
  hasSum_hermiteCoefficientGenerating hσ hL u t

end

/-! ## §4: Clifford analysis -/

section

open ClassicalAnalysis

/-- **[BDeSS03, §4]**, p. 9: `eⱼeₖ + eₖeⱼ = −2δⱼₖ`. -/
theorem section_4_relations {m : ℕ} (j k : Fin m) :
    euclideanCliffordGenerator j * euclideanCliffordGenerator k +
        euclideanCliffordGenerator k * euclideanCliffordGenerator j =
      if j = k then -2 else 0 :=
  euclideanCliffordGenerator_anticommutator j k

/-- **[BDeSS03, §4]**, p. 9: conjugation is the anti-involution with `ēⱼ = −eⱼ`. -/
theorem section_4_conjugation {m : ℕ} (j : Fin m) :
    cliffordConj (euclideanCliffordGenerator j) = -euclideanCliffordGenerator j :=
  cliffordConj_generator j

/-- **[BDeSS03, §4]**, p. 9: `x y = −⟨x, y⟩ + x ∧ y`. -/
theorem section_4_product {m : ℕ} (x y : EuclideanPoint m) :
    CliffordAlgebra.ι (euclideanQuadraticForm m) x *
        CliffordAlgebra.ι (euclideanQuadraticForm m) y =
      wedgeBivector x y - algebraMap ℝ (EuclideanCliffordAlgebra m) (x ⬝ᵥ y) :=
  ι_mul_ι_eq_wedgeBivector x y

/-- **[BDeSS03, §4]**, p. 9: `x² = −⟨x, x⟩ = −|x|²`. -/
theorem section_4_square {m : ℕ} (x : EuclideanPoint m) :
    CliffordAlgebra.ι (euclideanQuadraticForm m) x *
        CliffordAlgebra.ι (euclideanQuadraticForm m) x =
      (-euclideanNormSq x) • (1 : EuclideanCliffordAlgebra m) :=
  ι_mul_ι_self x

/-- **[BDeSS03, §4]**, p. 9: the Dirac operator splits the Laplace operator, `Δ = −∂²`. -/
theorem section_4_laplace {m : ℕ} {f : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hf : CliffordSmooth f) : smoothDirac (smoothDirac f) = -smoothLaplacian f :=
  smoothDirac_sq hf

/-- **[BDeSS03, §4]**, p. 9: `M_l(k) ⊂ 𝓗(k)`: a left monogenic polynomial is harmonic. -/
theorem section_4_left_harmonic {m : ℕ} {f : CliffordPolynomial m} (hf : PolynomialMonogenic f) :
    PolynomialHarmonic f :=
  PolynomialMonogenic.polynomialHarmonic f hf

/-- **[BDeSS03, §4]**, p. 9: `M_r(k) ⊂ 𝓗(k)`: a right monogenic polynomial is harmonic. -/
theorem section_4_right_harmonic {m : ℕ} {f : CliffordPolynomial m}
    (hf : PolynomialRightMonogenic f) : PolynomialHarmonic f :=
  hf.polynomialHarmonic

end

/-! ## §5: the zonal monogenics -/

section

open ClassicalAnalysis Finset

variable {m : ℕ}

/-- **[BDeSS03, §5], p. 10**: the Fischer decomposition
`(1/k!) ⟨u, x⟩^k = ∑_{s=0}^k u^s Z_{k,s}(u, x) x^s`, `m ≥ 3`. -/
theorem section_5_fischer_zonal (hm : 3 ≤ m) (k : ℕ) (u x : EuclideanPoint m) :
    algebraMap ℝ (EuclideanCliffordAlgebra m) ((u ⬝ᵥ x) ^ k / k.factorial) =
      ∑ s ∈ range (k + 1), CliffordAlgebra.ι (euclideanQuadraticForm m) u ^ s *
        fischerZonalMonogenic m k s u x * CliffordAlgebra.ι (euclideanQuadraticForm m) x ^ s :=
  (sum_ι_pow_mul_fischerZonalMonogenic_mul_ι_pow hm k u x).symm

/-- **[BDeSS03, §5], p. 10**: `Z_{k,s}` is homogeneous of degree `k − s` in `u`. -/
theorem section_5_zonal_homogeneous_left (k s : ℕ) (c : ℝ) (u x : EuclideanPoint m) :
    fischerZonalMonogenic m k s (c • u) x = c ^ (k - s) • fischerZonalMonogenic m k s u x :=
  fischerZonalMonogenic_smul_left k s c u x

/-- **[BDeSS03, §5], p. 10**: `Z_{k,s}` is homogeneous of degree `k − s` in `x`. -/
theorem section_5_zonal_homogeneous_right (k s : ℕ) (c : ℝ) (u x : EuclideanPoint m) :
    fischerZonalMonogenic m k s u (c • x) = c ^ (k - s) • fischerZonalMonogenic m k s u x :=
  fischerZonalMonogenic_smul_right k s c u x

/-- **[BDeSS03, §5], p. 10**: `Z_{k,s}(u, x)` is left monogenic in `u`. -/
theorem section_5_zonal_left_monogenic (k s : ℕ) (x : EuclideanPoint m) :
    SmoothMonogenic (fun u => fischerZonalMonogenic m k s u x) :=
  smoothMonogenic_fischerZonalMonogenic k s x

/-- **[BDeSS03, §5], p. 10**: `Z_{k,s}(u, x)` is right monogenic in `x`. -/
theorem section_5_zonal_right_monogenic (k s : ℕ) (u y : EuclideanPoint m) :
    SmoothRightMonogenicAt (fun x => fischerZonalMonogenic m k s u x) y :=
  smoothRightMonogenicAt_fischerZonalMonogenic k s u y

/-- **[BDeSS03, §5], p. 10**: `Z_{k,s}(u, x) = Z_{k−s}(u, x)/(B_{s,k−s} ⋯ B_{1,k−s})`. -/
theorem section_5_zonal_form (k s : ℕ) (u x : EuclideanPoint m) :
    fischerZonalMonogenic m k s u x =
      (∏ i ∈ Icc 1 s, fischerZonalCoefficient m i (k - s))⁻¹ • zonalMonogenic m (k - s) u x :=
  rfl

/-- **[BDeSS03, §5], p. 10**: `B_{2s,k} = −2s`. -/
theorem section_5_B_even (s k : ℕ) : fischerZonalCoefficient m (2 * s) k = -(2 * s : ℝ) :=
  fischerZonalCoefficient_two_mul s k

/-- **[BDeSS03, §5], p. 10**: `B_{2s+1,k} = −(2s + 2k + m)`. -/
theorem section_5_B_odd (s k : ℕ) :
    fischerZonalCoefficient m (2 * s + 1) k = -(2 * s + 2 * k + m : ℝ) :=
  fischerZonalCoefficient_two_mul_add_one s k

/-- **[BDeSS03, §5], p. 10**: `Z_k(u, x) = Γ(m/2 − 1)/(2^{k+1} Γ(k + m/2)) (|u||x|)^k
((k + m − 2) C_k^{m/2−1}(t) + (m − 2) (u ∧ x)/(|u||x|) C_{k−1}^{m/2}(t))`,
`t = ⟨u, x⟩/(|u||x|)`, for `k ≥ 1` and `u, x ≠ 0`. -/
theorem section_5_zonal_closed_form {k : ℕ} (hk : 1 ≤ k) {u x : EuclideanPoint m} (hu : u ≠ 0)
    (hx : x ≠ 0) :
    zonalMonogenic m k u x =
      (Real.Gamma ((m : ℝ) / 2 - 1) / (2 ^ (k + 1) * Real.Gamma ((k : ℝ) + m / 2)) *
          (Real.sqrt (euclideanNormSq u) * Real.sqrt (euclideanNormSq x)) ^ k) •
        (algebraMap ℝ _ (((k : ℝ) + m - 2) * (gegenbauerPolynomial ((m : ℝ) / 2 - 1) k).eval
            ((u ⬝ᵥ x) / (Real.sqrt (euclideanNormSq u) * Real.sqrt (euclideanNormSq x)))) +
          (((m : ℝ) - 2) * (gegenbauerPolynomial ((m : ℝ) / 2) (k - 1)).eval
              ((u ⬝ᵥ x) / (Real.sqrt (euclideanNormSq u) * Real.sqrt (euclideanNormSq x)))) •
            ((Real.sqrt (euclideanNormSq u) * Real.sqrt (euclideanNormSq x))⁻¹ •
              wedgeBivector u x)) :=
  zonalMonogenic_eq_gegenbauer hk hu hx

/-- **[BDeSS03, §5], p. 10**: `Z_0 = Γ(m/2 − 1)/(2 Γ(m/2)) (m − 2) = 1`, the printed `Z_0` with
`C_{−1}^{m/2} = 0`, for `m ≥ 3`. -/
theorem section_5_zonal_zero (hm : 3 ≤ m) (u x : EuclideanPoint m) : zonalMonogenic m 0 u x = 1 :=
  zonalMonogenic_zero hm u x

/-- **[BDeSS03, §5], p. 10**: `u ∧ x = ∑_{j<k} eⱼeₖ (uⱼxₖ − uₖxⱼ)`. -/
theorem section_5_wedge (u x : EuclideanPoint m) :
    wedgeBivector u x = ∑ i, ∑ j, (if i < j then (u i * x j - u j * x i) else 0) •
      euclideanCliffordMonomial m {i, j} :=
  (sum_sum_ite_smul_monomial_eq_wedgeBivector u x).symm

end

/-! ## §5: the classical filter functions in Clifford–Hermite polynomials -/

section

open scoped BigOperators InnerProductSpace
open ClassicalAnalysis Finset Real

/-! ### The Proposition (p. 11) and its proof (pp. 11–12) -/

/-- **[BDeSS03, §5, Proposition]**, p. 11, as printed: for `S_k ∈ 𝓗(k)`,
`S_k(∂ₓ) e^{−|x|²/2} = (−1)ᵏ/(2π^{(m−1)/2}) A_{m−1} Γ((m−1)/2) S_k(x) e^{−|x|²/2}`,
`A_{m−1}` the area of `S^{m−1}`. **False** (`m = 3`, `S_0 = 1`, `x = 0`: `1 = 2`). -/
theorem proposition_printed : ¬ ∀ m : ℕ, 2 ≤ m → ∀ (k : ℕ) (S : MvPolynomial (Fin m) ℝ),
    S.IsHomogeneous k → ScalarHarmonic S → ∀ x : EuclideanPoint m,
      scalarPolynomialDiffOp S gaussian x =
        (-1) ^ k / (2 * π ^ (((m : ℝ) - 1) / 2)) * (sphereMeasure m).real Set.univ *
          Real.Gamma (((m : ℝ) - 1) / 2) * MvPolynomial.eval x S * gaussian x :=
  not_forall_scalarPolynomialDiffOp_gaussian_printed

/-- **[BDeSS03, §5, Proposition]**, p. 11, corrected (Hobson): for `S_k ∈ 𝓗(k)`,
`S_k(∂ₓ) e^{−|x|²/2} = (−1)ᵏ S_k(x) e^{−|x|²/2}`. -/
theorem proposition {m k : ℕ} {S : MvPolynomial (Fin m) ℝ} (hS : S.IsHomogeneous k)
    (hH : ScalarHarmonic S) (x : EuclideanPoint m) :
    scalarPolynomialDiffOp S gaussian x = (-1) ^ k * MvPolynomial.eval x S * gaussian x :=
  scalarPolynomialDiffOp_gaussian_of_harmonic hS hH x

/-- **[BDeSS03, §5, Proposition]**, p. 11, corrected, for a Clifford-valued harmonic `S_k`
homogeneous of degree `k` (the form used for `Z_{k,s}(u, ∂ₓ)`). -/
theorem proposition_clifford {m k : ℕ} {S : CliffordPolynomial m}
    (hS : S ∈ homogeneousCliffordSubmodule m k) (hH : PolynomialHarmonic S)
    (x : EuclideanPoint m) :
    cliffordPolynomialDiffOp S (fun y => gaussian y • (1 : EuclideanCliffordAlgebra m)) x =
      ((-1 : ℝ) ^ k * gaussian x) • cliffordPolynomialRealize m S x :=
  cliffordPolynomialDiffOp_gaussian_of_harmonic hS hH x

/-- **[BDeSS03, §5, proof of the Proposition]**, p. 11, first display, componentwise:
`(xⱼ V)^(y) = i ∂_{yⱼ} V̂(y)`, `F̂(y) = ∫ e^{−i⟨x, y⟩} F(x) dx`. -/
theorem section_5_fourier_x_gaussian {m : ℕ} (hm : 0 < m) (j : Fin m) (y : EuclideanSpace ℝ (Fin m)) :
    ∫ x : EuclideanSpace ℝ (Fin m), Complex.exp (-(Complex.I * ⟪x, y⟫_ℝ)) *
        ((x j * Real.exp (-(‖x‖ ^ 2) / 2) : ℝ) : ℂ) =
      Complex.I * lineDeriv ℝ (fun y : EuclideanSpace ℝ (Fin m) =>
        ∫ x : EuclideanSpace ℝ (Fin m), Complex.exp (-(Complex.I * ⟪x, y⟫_ℝ)) *
          ((Real.exp (-(‖x‖ ^ 2) / 2) : ℝ) : ℂ)) y (EuclideanSpace.single j 1) :=
  integral_cexp_mul_coord_gaussian_eq_I_mul_lineDeriv hm j y

/-- **[BDeSS03, §5, proof of the Proposition]**, p. 11, second display:
`(S_k V)^(y) = iᵏ (2π)^{m/2} S_k(∂_y) V(y)`. -/
theorem section_5_fourier_harmonic_gaussian {m k : ℕ} (hm : 0 < m) {S : MvPolynomial (Fin m) ℝ}
    (hS : S.IsHomogeneous k) (hH : ScalarHarmonic S) (y : EuclideanSpace ℝ (Fin m)) :
    ∫ x : EuclideanSpace ℝ (Fin m), Complex.exp (-(Complex.I * ⟪x, y⟫_ℝ)) *
        ((polyEval S x * Real.exp (-(‖x‖ ^ 2) / 2) : ℝ) : ℂ) =
      Complex.I ^ k * (((2 * π) ^ ((m : ℝ) / 2) : ℝ) : ℂ) *
        ((scalarPolynomialDiffOp S gaussian (WithLp.ofLp y) : ℝ) : ℂ) :=
  integral_cexp_mul_polyEval_gaussian_eq_scalarPolynomialDiffOp hm hS hH y

/-- **[BDeSS03, §5, proof of the Proposition]**, p. 11, third display:
`S_k(∂_y) V(y) = 1/(iᵏ (2π)^{m/2}) (S_k V)^(y)`. -/
theorem section_5_diffOp_gaussian_eq_fourier {m k : ℕ} (hm : 0 < m) {S : MvPolynomial (Fin m) ℝ}
    (hS : S.IsHomogeneous k) (hH : ScalarHarmonic S) (y : EuclideanSpace ℝ (Fin m)) :
    ((scalarPolynomialDiffOp S gaussian (WithLp.ofLp y) : ℝ) : ℂ) =
      1 / (Complex.I ^ k * (((2 * π) ^ ((m : ℝ) / 2) : ℝ) : ℂ)) *
        ∫ x : EuclideanSpace ℝ (Fin m), Complex.exp (-(Complex.I * ⟪x, y⟫_ℝ)) *
          ((polyEval S x * Real.exp (-(‖x‖ ^ 2) / 2) : ℝ) : ℂ) :=
  scalarPolynomialDiffOp_eq_integral_cexp hm hS hH y

/-- **[BDeSS03, §5, proof of the Proposition]**, p. 12: the Legendre polynomial of degree `k`
in `ℝᵐ` (normalized `P_k(1) = 1`) is `P_k(t) = k!(m−3)!/(k+m−3)! C_k^{(m−2)/2}(t)`, `m ≥ 3`. -/
theorem section_5_legendre_eq_gegenbauer {m : ℕ} (hm : 3 ≤ m) (k : ℕ) :
    dimLegendrePolynomial m k = Polynomial.C ((k.factorial : ℝ) * ((m - 3).factorial : ℝ) /
      ((k + m - 3).factorial : ℝ)) * gegenbauerPolynomial (((m : ℝ) - 2) / 2) k :=
  dimLegendrePolynomial_eq hm k

/-- **[BDeSS03, §5, proof of the Proposition]**, p. 12: `C_k^λ(−t) = (−1)ᵏ C_k^λ(t)`. -/
theorem section_5_gegenbauer_neg (μ : ℝ) (k : ℕ) (t : ℝ) :
    (gegenbauerPolynomial μ k).eval (-t) = (-1) ^ k * (gegenbauerPolynomial μ k).eval t :=
  gegenbauerPolynomial_eval_neg μ k t

/-- **[BDeSS03, §5, proof of the Proposition]**, p. 12, last display, as printed:
`(S_k V)^(y) = (−i)ᵏ 2^{m/2−1} √π A_{m−1} Γ((m−1)/2) S_k(y) V(y)`. **False**
(`m = 3`, `S_0 = 1`, `y = 0`: `(2π)^{3/2} = 4√2 π^{3/2}`). -/
theorem section_5_fourier_last_printed : ¬ ∀ m : ℕ, 2 ≤ m → ∀ (k : ℕ) (S : MvPolynomial (Fin m) ℝ),
    S.IsHomogeneous k → ScalarHarmonic S → ∀ y : EuclideanSpace ℝ (Fin m),
      ∫ x : EuclideanSpace ℝ (Fin m), Complex.exp (-(Complex.I * ⟪x, y⟫_ℝ)) *
          ((polyEval S x * Real.exp (-(‖x‖ ^ 2) / 2) : ℝ) : ℂ) =
        (-Complex.I) ^ k * ((2 ^ ((m : ℝ) / 2 - 1) * √π * (sphereMeasure m).real Set.univ *
          Real.Gamma (((m : ℝ) - 1) / 2) : ℝ) : ℂ) *
            ((polyEval S y * Real.exp (-(‖y‖ ^ 2) / 2) : ℝ) : ℂ) :=
  not_forall_integral_cexp_mul_polyEval_gaussian_printed

/-- **[BDeSS03, §5, proof of the Proposition]**, p. 12, last display, corrected (Hecke):
`(S_k V)^(y) = (−i)ᵏ (2π)^{m/2} S_k(y) V(y)`. -/
theorem section_5_fourier_last {m k : ℕ} (hm : 0 < m) {S : MvPolynomial (Fin m) ℝ}
    (hS : S.IsHomogeneous k) (hH : ScalarHarmonic S) (y : EuclideanSpace ℝ (Fin m)) :
    ∫ x : EuclideanSpace ℝ (Fin m), Complex.exp (-(Complex.I * ⟪x, y⟫_ℝ)) *
        ((polyEval S x * Real.exp (-(‖x‖ ^ 2) / 2) : ℝ) : ℂ) =
      (-Complex.I) ^ k * (((2 * π) ^ ((m : ℝ) / 2) : ℝ) : ℂ) *
        ((polyEval S y * Real.exp (-(‖y‖ ^ 2) / 2) : ℝ) : ℂ) :=
  integral_cexp_mul_polyEval_gaussian hm hS hH y

/-! ### The expansion (4) (p. 11) -/

/-- **[BDeSS03, §5, (4)]**, p. 11, first line: `F_k(u; x) = (1/k!)⟨u, ∂ₓ⟩ᵏ V(x) =
∑ₛ uˢ Z_{k,s}(u, ∂ₓ) ∂ₓˢ V(x)`, for Clifford polynomials `Zₛ = Z_{k,s}(u, ·)` with
`(1/k!)⟨u, x⟩ᵏ = ∑ₛ uˢ Z_{k,s}(u, x) xˢ`. -/
theorem equation_4 {m k : ℕ} {u : EuclideanPoint m} {Z : ℕ → CliffordPolynomial m}
    (hZ : ∀ x : EuclideanPoint m, ((k.factorial : ℝ)⁻¹ * (∑ j, u j * x j) ^ k) •
      (1 : EuclideanCliffordAlgebra m) = ∑ s ∈ range (k + 1),
        CliffordAlgebra.ι (euclideanQuadraticForm m) u ^ s * cliffordPolynomialRealize m (Z s) x *
          CliffordAlgebra.ι (euclideanQuadraticForm m) x ^ s) (x : EuclideanPoint m) :
    gaussianDirectionalTerm k u x • (1 : EuclideanCliffordAlgebra m) =
      ∑ s ∈ range (k + 1), CliffordAlgebra.ι (euclideanQuadraticForm m) u ^ s *
        cliffordPolynomialDiffOp (Z s)
          (smoothDirac^[s] fun y => gaussian y • (1 : EuclideanCliffordAlgebra m)) x :=
  gaussianDirectionalTerm_eq_sum_cliffordPolynomialDiffOp hZ x

/-- **[BDeSS03, §5, (4)]**, p. 11, second line:
`F_k(u; x) = ∑ₛ uˢ (Z_{k,s}(u, ∂ₓ) V(x)) ∂ₓˢ`, `f ∂ₓ = ∑ⱼ ∂ⱼ f eⱼ`. -/
theorem equation_4_right {m k : ℕ} {u : EuclideanPoint m} {Z : ℕ → CliffordPolynomial m}
    (hZ : ∀ x : EuclideanPoint m, ((k.factorial : ℝ)⁻¹ * (∑ j, u j * x j) ^ k) •
      (1 : EuclideanCliffordAlgebra m) = ∑ s ∈ range (k + 1),
        CliffordAlgebra.ι (euclideanQuadraticForm m) u ^ s * cliffordPolynomialRealize m (Z s) x *
          CliffordAlgebra.ι (euclideanQuadraticForm m) x ^ s) (x : EuclideanPoint m) :
    gaussianDirectionalTerm k u x • (1 : EuclideanCliffordAlgebra m) =
      ∑ s ∈ range (k + 1), CliffordAlgebra.ι (euclideanQuadraticForm m) u ^ s *
        smoothRightDirac^[s] (cliffordPolynomialDiffOp (Z s)
          fun y => gaussian y • (1 : EuclideanCliffordAlgebra m)) x :=
  gaussianDirectionalTerm_eq_sum_smoothRightDirac hZ x

/-! ### Combining (4) with the Proposition (p. 12) -/

/-- **[BDeSS03, §5]**, p. 12, as printed: `F_k(u; x) = A_{m−1}Γ((m−1)/2)/(2π^{(m−1)/2})
∑ₛ (−1)^{k−s} uˢ (Z_{k,s}(u, x) V(x)) ∂ₓˢ`. **False** (`m = 3`, `k = 0`, `Z_{0,0} = 1`,
`x = 0`: `1 = 2`). -/
theorem section_5_combined_printed : ¬ ∀ m : ℕ, 2 ≤ m →
    ∀ (k : ℕ) (u : EuclideanPoint m) (Z : ℕ → CliffordPolynomial m),
      (∀ x : EuclideanPoint m, ((k.factorial : ℝ)⁻¹ * (∑ j, u j * x j) ^ k) •
        (1 : EuclideanCliffordAlgebra m) = ∑ s ∈ range (k + 1),
          CliffordAlgebra.ι (euclideanQuadraticForm m) u ^ s * cliffordPolynomialRealize m (Z s) x *
            CliffordAlgebra.ι (euclideanQuadraticForm m) x ^ s) →
      (∀ s ∈ range (k + 1), Z s ∈ homogeneousCliffordSubmodule m (k - s)) →
      (∀ s ∈ range (k + 1), PolynomialRightMonogenic (Z s)) → ∀ x : EuclideanPoint m,
        gaussianDirectionalTerm k u x • (1 : EuclideanCliffordAlgebra m) =
          printedHermiteFourierConstant m • ∑ s ∈ range (k + 1), (-1 : ℝ) ^ (k - s) •
            (CliffordAlgebra.ι (euclideanQuadraticForm m) u ^ s *
              smoothRightDirac^[s] (fun y => cliffordPolynomialRealize m (Z s) y *
                algebraMap ℝ (EuclideanCliffordAlgebra m) (gaussian y)) x) :=
  not_forall_gaussianDirectionalTerm_smoothRightDirac_printed

/-- **[BDeSS03, §5]**, p. 12, corrected (constant `1`):
`F_k(u; x) = ∑ₛ (−1)^{k−s} uˢ (Z_{k,s}(u, x) V(x)) ∂ₓˢ`. -/
theorem section_5_combined {m k : ℕ} {u : EuclideanPoint m} {Z : ℕ → CliffordPolynomial m}
    (hZ : ∀ x : EuclideanPoint m, ((k.factorial : ℝ)⁻¹ * (∑ j, u j * x j) ^ k) •
      (1 : EuclideanCliffordAlgebra m) = ∑ s ∈ range (k + 1),
        CliffordAlgebra.ι (euclideanQuadraticForm m) u ^ s * cliffordPolynomialRealize m (Z s) x *
          CliffordAlgebra.ι (euclideanQuadraticForm m) x ^ s)
    (hhom : ∀ s ∈ range (k + 1), Z s ∈ homogeneousCliffordSubmodule m (k - s))
    (hmono : ∀ s ∈ range (k + 1), PolynomialRightMonogenic (Z s)) (x : EuclideanPoint m) :
    gaussianDirectionalTerm k u x • (1 : EuclideanCliffordAlgebra m) =
      ∑ s ∈ range (k + 1), (-1 : ℝ) ^ (k - s) •
        (CliffordAlgebra.ι (euclideanQuadraticForm m) u ^ s *
          smoothRightDirac^[s] (fun y => cliffordPolynomialRealize m (Z s) y *
            algebraMap ℝ (EuclideanCliffordAlgebra m) (gaussian y)) x) :=
  gaussianDirectionalTerm_eq_sum_smoothRightDirac_gaussian hZ hhom hmono x

/-! ### The generalized Clifford–Hermite polynomials (p. 13) -/

/-- **[BDeSS03, §5]**, p. 13: `∂ₓⁿ(V(x) P_k(x)) = (−1)ⁿ V(x) H_{n,k}(x) P_k(x)` for
`P_k ∈ M_l(k)`. -/
theorem section_5_hermite_def {m k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P) (n : ℕ)
    (x : EuclideanPoint m) :
    smoothDirac^[n] (fun y => gaussian y • cliffordPolynomialRealize m P y) x =
      (-1 : ℝ) ^ n •
        (gaussian x • (cliffordHermiteRadial m k n x * cliffordPolynomialRealize m P x)) :=
  iterate_smoothDirac_gaussian_smul_monogenic hP hPm n x

/-- **[BDeSS03, §5]**, p. 13: `H_{n,k}` is a real polynomial of degree `n` (in the vector
`x`): its leading coefficient. -/
theorem section_5_hermite_degree (m k n : ℕ) : (hermiteRadial (m + 2 * k) n).coeff n = 1 :=
  coeff_hermiteRadial_self (m + 2 * k) n

/-- **[BDeSS03, §5]**, p. 13: `H_{n,k}` is scalar valued for `n` even. -/
theorem section_5_hermite_even {m n : ℕ} (hn : Even n) (k : ℕ) (x : EuclideanPoint m) :
    ∃ c : ℝ, cliffordHermiteRadial m k n x = algebraMap ℝ (EuclideanCliffordAlgebra m) c :=
  cliffordHermiteRadial_even_eq_algebraMap hn k x

/-- **[BDeSS03, §5]**, p. 13: `H_{n,k}` is vector valued for `n` odd. -/
theorem section_5_hermite_odd {m n : ℕ} (hn : Odd n) (k : ℕ) (x : EuclideanPoint m) :
    ∃ c : ℝ, cliffordHermiteRadial m k n x = c • CliffordAlgebra.ι (euclideanQuadraticForm m) x :=
  cliffordHermiteRadial_odd_eq_smul hn k x

/-- **[BDeSS03, §5]**, p. 13: for `Z` right monogenic and homogeneous of degree `k − s`,
`(Z(x) V(x)) ∂ₓˢ = Z(x) H̄_{s,k−s}(x) V(x)`, `H̄_{s,k} = (−1)ˢ H_{s,k}`. -/
theorem section_5_hermite_right {m k s : ℕ} {Z : CliffordPolynomial m}
    (hZ : Z ∈ homogeneousCliffordSubmodule m (k - s)) (hZm : PolynomialRightMonogenic Z)
    (x : EuclideanPoint m) :
    smoothRightDirac^[s] (fun y => gaussian y • cliffordPolynomialRealize m Z y) x =
      gaussian x • (cliffordPolynomialRealize m Z x * cliffordHermiteFactorBar s (k - s) x) :=
  iterate_smoothRightDirac_gaussian_smul_rightMonogenic hZ hZm s x

/-! ### The decomposition (p. 13) -/

/-- **[BDeSS03, §5]**, p. 13, as printed: `F_k(u; x) = A_{m−1}Γ((m−1)/2)/(2π^{(m−1)/2})
∑ₛ (−1)^{k−s} uˢ Z_{k,s}(u, x) H̄_{s,k−s}(x) V(x)`. **False** (`m = 3`, `k = 0`, `Z_{0,0} = 1`,
`x = 0`). -/
theorem section_5_decomposition_printed : ¬ ∀ m : ℕ, 2 ≤ m →
    ∀ (k : ℕ) (u : EuclideanPoint m) (Z : ℕ → CliffordPolynomial m),
      (∀ x : EuclideanPoint m, ((k.factorial : ℝ)⁻¹ * (∑ j, u j * x j) ^ k) •
        (1 : EuclideanCliffordAlgebra m) = ∑ s ∈ range (k + 1),
          CliffordAlgebra.ι (euclideanQuadraticForm m) u ^ s * cliffordPolynomialRealize m (Z s) x *
            CliffordAlgebra.ι (euclideanQuadraticForm m) x ^ s) →
      (∀ s ∈ range (k + 1), Z s ∈ homogeneousCliffordSubmodule m (k - s)) →
      (∀ s ∈ range (k + 1), PolynomialRightMonogenic (Z s)) → ∀ x : EuclideanPoint m,
        gaussianDirectionalTerm k u x • (1 : EuclideanCliffordAlgebra m) =
          printedHermiteFourierConstant m • ∑ s ∈ range (k + 1), (-1 : ℝ) ^ (k - s) •
            (CliffordAlgebra.ι (euclideanQuadraticForm m) u ^ s *
              cliffordPolynomialRealize m (Z s) x * cliffordHermiteFactorBar s (k - s) x *
                algebraMap ℝ (EuclideanCliffordAlgebra m) (gaussian x)) :=
  not_forall_gaussianDirectionalTerm_cliffordHermiteFactorBar_printed

/-- **[BDeSS03, §5]**, p. 13, corrected (constant `1`):
`F_k(u; x) = (1/k!)⟨u, ∂ₓ⟩ᵏ V(x) = ∑ₛ (−1)^{k−s} uˢ Z_{k,s}(u, x) H̄_{s,k−s}(x) V(x)`. -/
theorem section_5_decomposition {m k : ℕ} {u : EuclideanPoint m} {Z : ℕ → CliffordPolynomial m}
    (hZ : ∀ x : EuclideanPoint m, ((k.factorial : ℝ)⁻¹ * (∑ j, u j * x j) ^ k) •
      (1 : EuclideanCliffordAlgebra m) = ∑ s ∈ range (k + 1),
        CliffordAlgebra.ι (euclideanQuadraticForm m) u ^ s * cliffordPolynomialRealize m (Z s) x *
          CliffordAlgebra.ι (euclideanQuadraticForm m) x ^ s)
    (hhom : ∀ s ∈ range (k + 1), Z s ∈ homogeneousCliffordSubmodule m (k - s))
    (hmono : ∀ s ∈ range (k + 1), PolynomialRightMonogenic (Z s)) (x : EuclideanPoint m) :
    gaussianDirectionalTerm k u x • (1 : EuclideanCliffordAlgebra m) =
      ∑ s ∈ range (k + 1), (-1 : ℝ) ^ (k - s) •
        (CliffordAlgebra.ι (euclideanQuadraticForm m) u ^ s *
          cliffordPolynomialRealize m (Z s) x * cliffordHermiteFactorBar s (k - s) x *
            algebraMap ℝ (EuclideanCliffordAlgebra m) (gaussian x)) :=
  gaussianDirectionalTerm_eq_sum_cliffordHermiteFactorBar hZ hhom hmono x

/-- **[BDeSS03, §5]**, p. 13, the substitution `x ↦ x/σ`, first line:
`F_k(u; x/σ) = σᵏ (1/k!)⟨u, ∂ₓ⟩ᵏ V^σ(x)`, `V^σ(x) = V(x/σ) = e^{−|x|²/(2σ²)}`. -/
theorem section_5_decomposition_sigma_first {m : ℕ} (k : ℕ) (u x : EuclideanPoint m) {σ : ℝ}
    (hσ : σ ≠ 0) :
    gaussianDirectionalTerm k u (σ⁻¹ • x) = σ ^ k * ((k.factorial : ℝ)⁻¹ *
      (fun g y => lineDeriv ℝ g y u)^[k] (fun y => gaussian (σ⁻¹ • y)) x) :=
  gaussianDirectionalTerm_inv_smul k u x hσ

/-- **[BDeSS03, §5]**, p. 13, `V^σ(x) = e^{−|x|²/(2σ²)}`. -/
theorem section_5_gaussian_sigma {m : ℕ} (σ : ℝ) (x : EuclideanPoint m) :
    gaussian (σ⁻¹ • x) = Real.exp (-euclideanNormSq x / (2 * σ ^ 2)) :=
  gaussian_inv_smul σ x

/-- **[BDeSS03, §5]**, p. 13, the substitution `x ↦ x/σ`, second line, as printed:
`F_k(u; x/σ) = A_{m−1}Γ((m−1)/2)/(σᵏ 2π^{(m−1)/2}) ∑ₛ (−1)^{k−s} σˢ uˢ Z_{k,s}(u, x)
H̄_{s,k−s}(x/σ) V^σ(x)`. **False** (`m = 3`, `k = 0`, `Z_{0,0} = 1`, `σ = 1`, `x = 0`). -/
theorem section_5_decomposition_sigma_printed : ¬ ∀ m : ℕ, 2 ≤ m →
    ∀ (k : ℕ) (u : EuclideanPoint m) (Z : ℕ → CliffordPolynomial m),
      (∀ x : EuclideanPoint m, ((k.factorial : ℝ)⁻¹ * (∑ j, u j * x j) ^ k) •
        (1 : EuclideanCliffordAlgebra m) = ∑ s ∈ range (k + 1),
          CliffordAlgebra.ι (euclideanQuadraticForm m) u ^ s * cliffordPolynomialRealize m (Z s) x *
            CliffordAlgebra.ι (euclideanQuadraticForm m) x ^ s) →
      (∀ s ∈ range (k + 1), Z s ∈ homogeneousCliffordSubmodule m (k - s)) →
      (∀ s ∈ range (k + 1), PolynomialRightMonogenic (Z s)) → ∀ σ : ℝ, 0 < σ →
        ∀ x : EuclideanPoint m,
          gaussianDirectionalTerm k u (σ⁻¹ • x) • (1 : EuclideanCliffordAlgebra m) =
            (printedHermiteFourierConstant m / σ ^ k) • ∑ s ∈ range (k + 1),
              ((-1 : ℝ) ^ (k - s) * σ ^ s) • (CliffordAlgebra.ι (euclideanQuadraticForm m) u ^ s *
                cliffordPolynomialRealize m (Z s) x * cliffordHermiteFactorBar s (k - s) (σ⁻¹ • x) *
                  algebraMap ℝ (EuclideanCliffordAlgebra m) (gaussian (σ⁻¹ • x))) :=
  not_forall_gaussianDirectionalTerm_inv_smul_printed

/-- **[BDeSS03, §5]**, p. 13, the substitution `x ↦ x/σ`, second line, corrected (constant `1`):
`F_k(u; x/σ) = σ⁻ᵏ ∑ₛ (−1)^{k−s} σˢ uˢ Z_{k,s}(u, x) H̄_{s,k−s}(x/σ) V^σ(x)`. -/
theorem section_5_decomposition_sigma {m k : ℕ} {u : EuclideanPoint m} {Z : ℕ → CliffordPolynomial m}
    (hZ : ∀ x : EuclideanPoint m, ((k.factorial : ℝ)⁻¹ * (∑ j, u j * x j) ^ k) •
      (1 : EuclideanCliffordAlgebra m) = ∑ s ∈ range (k + 1),
        CliffordAlgebra.ι (euclideanQuadraticForm m) u ^ s * cliffordPolynomialRealize m (Z s) x *
          CliffordAlgebra.ι (euclideanQuadraticForm m) x ^ s)
    (hhom : ∀ s ∈ range (k + 1), Z s ∈ homogeneousCliffordSubmodule m (k - s))
    (hmono : ∀ s ∈ range (k + 1), PolynomialRightMonogenic (Z s)) {σ : ℝ} (hσ : σ ≠ 0)
    (x : EuclideanPoint m) :
    gaussianDirectionalTerm k u (σ⁻¹ • x) • (1 : EuclideanCliffordAlgebra m) =
      (σ ^ k)⁻¹ • ∑ s ∈ range (k + 1), ((-1 : ℝ) ^ (k - s) * σ ^ s) •
        (CliffordAlgebra.ι (euclideanQuadraticForm m) u ^ s * cliffordPolynomialRealize m (Z s) x *
          cliffordHermiteFactorBar s (k - s) (σ⁻¹ • x) *
            algebraMap ℝ (EuclideanCliffordAlgebra m) (gaussian (σ⁻¹ • x))) :=
  gaussianDirectionalTerm_inv_smul_eq_sum hZ hhom hmono hσ x

/-! ### The filter functions (pp. 13–14) -/

/-- **[BDeSS03, §5]**, p. 13: `(1/i₁!)⟨u, ∂ₓ⟩^{i₁} V^σ(x) =
π^{m/2} σ^{m−i₁}/2^{(i₁−m)/2} F̃_{i₁}^{√2σ}(u; x)`. -/
theorem section_5_directional_eq_generatingTerm {m : ℕ} {σ : ℝ} (hσ : 0 < σ) (i : ℕ)
    (u x : EuclideanSpace ℝ (Fin m)) :
    1 / i.factorial * (fun g y => lineDeriv ℝ g y u)^[i]
        (fun y : EuclideanSpace ℝ (Fin m) => Real.exp (-‖y‖ ^ 2 / (2 * σ ^ 2))) x =
      π ^ ((m : ℝ) / 2) * σ ^ ((m : ℝ) - i) / 2 ^ (((i : ℝ) - m) / 2) *
        hermiteFilterGeneratingTerm (√2 * σ) i u x :=
  iterate_lineDeriv_exp_eq_hermiteFilterGeneratingTerm hσ i u x

/-- **[BDeSS03, §5]**, p. 14, first line of the final display:
`D_α^{√2σ}(x) = 2^{−i₁/2} (α!)^{−1/2} ∂_u^α F̃_{i₁}^{√2σ}(u; x)`, `|α| = i₁`, at every `u`. -/
theorem section_5_filter_eq_generatingTerm {m : ℕ} {σ : ℝ} (hσ : 0 < σ) (α : Fin m → ℕ)
    (x v : EuclideanSpace ℝ (Fin m)) :
    hermiteFilterMulti (√2 * σ) α x = 1 / 2 ^ (((∑ j, α j : ℕ) : ℝ) / 2) *
      (1 / √(∏ j, ((α j).factorial : ℝ))) *
        euclideanPartialMulti α
          (fun u => hermiteFilterGeneratingTerm (√2 * σ) (∑ j, α j) u x) v :=
  hermiteFilterMulti_eq_euclideanPartialMulti_hermiteFilterGeneratingTerm
    (mul_pos (Real.sqrt_pos.2 two_pos) hσ) α x v

/-- **[BDeSS03, §5]**, p. 14, the final formula, as printed:
`D_α^{√2σ}(x) = A_{m−1}Γ((m−1)/2)/(π^{m−1/2} 2^{m/2+1} σ^{m+i₁}) (α!)^{−1/2}
∑ₛ (−1)^{i₁−s} σˢ ∂_u^α(uˢ Z_{i₁,s}(u, x)) H̄_{s,i₁−s}(x/σ) V^σ(x)`. **False** (`m = 3`,
`σ = 1`, `α = 0`, `Z_{0,0} = 1`, `x = 0`: the printed constant is twice the true one). -/
theorem section_5_final_printed : ¬ ∀ m : ℕ, 2 ≤ m → ∀ σ : ℝ, 0 < σ → ∀ (α : Fin m → ℕ) (i : ℕ),
    ∑ j, α j = i → ∀ Z : EuclideanPoint m → ℕ → CliffordPolynomial m,
      (∀ u x : EuclideanPoint m, ((i.factorial : ℝ)⁻¹ * (∑ j, u j * x j) ^ i) •
        (1 : EuclideanCliffordAlgebra m) = ∑ s ∈ range (i + 1),
          CliffordAlgebra.ι (euclideanQuadraticForm m) u ^ s *
            cliffordPolynomialRealize m (Z u s) x *
              CliffordAlgebra.ι (euclideanQuadraticForm m) x ^ s) →
      (∀ u, ∀ s ∈ range (i + 1), Z u s ∈ homogeneousCliffordSubmodule m (i - s)) →
      (∀ u, ∀ s ∈ range (i + 1), PolynomialRightMonogenic (Z u s)) → ∀ x : EuclideanPoint m,
      (∀ s ∈ range (i + 1), CliffordSmooth fun u =>
        CliffordAlgebra.ι (euclideanQuadraticForm m) u ^ s *
          cliffordPolynomialRealize m (Z u s) x) →
      ∀ v : EuclideanPoint m,
        hermiteFilterMulti (√2 * σ) α (WithLp.toLp 2 x) • (1 : EuclideanCliffordAlgebra m) =
          printedHermiteFilterConstant m σ i • (1 / √(∏ j, ((α j).factorial : ℝ))) •
            ∑ s ∈ range (i + 1), ((-1 : ℝ) ^ (i - s) * σ ^ s) •
              (smoothPartialMulti α (fun u => CliffordAlgebra.ι (euclideanQuadraticForm m) u ^ s *
                cliffordPolynomialRealize m (Z u s) x) v *
                  cliffordHermiteFactorBar s (i - s) (σ⁻¹ • x) *
                    algebraMap ℝ (EuclideanCliffordAlgebra m) (gaussian (σ⁻¹ • x))) :=
  not_forall_hermiteFilterMulti_printed

/-- **[BDeSS03, §5]**, p. 14, the final formula, corrected: `D_α^{√2σ}(x) =
1/((2π)^{m/2} σ^{m+i₁}) (α!)^{−1/2} ∑ₛ (−1)^{i₁−s} σˢ ∂_u^α(uˢ Z_{i₁,s}(u, x)) H̄_{s,i₁−s}(x/σ)
V^σ(x)`, `|α| = i₁`, the `u`-derivative at any point `v`. -/
theorem section_5_final {m : ℕ} {σ : ℝ} (hσ : 0 < σ) (α : Fin m → ℕ) {i : ℕ} (hi : ∑ j, α j = i)
    {Z : EuclideanPoint m → ℕ → CliffordPolynomial m}
    (hZ : ∀ u x : EuclideanPoint m, ((i.factorial : ℝ)⁻¹ * (∑ j, u j * x j) ^ i) •
      (1 : EuclideanCliffordAlgebra m) = ∑ s ∈ range (i + 1),
        CliffordAlgebra.ι (euclideanQuadraticForm m) u ^ s * cliffordPolynomialRealize m (Z u s) x *
          CliffordAlgebra.ι (euclideanQuadraticForm m) x ^ s)
    (hhom : ∀ u, ∀ s ∈ range (i + 1), Z u s ∈ homogeneousCliffordSubmodule m (i - s))
    (hmono : ∀ u, ∀ s ∈ range (i + 1), PolynomialRightMonogenic (Z u s)) (x : EuclideanPoint m)
    (hsmooth : ∀ s ∈ range (i + 1), CliffordSmooth fun u =>
      CliffordAlgebra.ι (euclideanQuadraticForm m) u ^ s * cliffordPolynomialRealize m (Z u s) x)
    (v : EuclideanPoint m) :
    hermiteFilterMulti (√2 * σ) α (WithLp.toLp 2 x) • (1 : EuclideanCliffordAlgebra m) =
      (1 / ((2 * π) ^ ((m : ℝ) / 2) * σ ^ (m + i))) •
        (1 / √(∏ j, ((α j).factorial : ℝ))) • ∑ s ∈ range (i + 1), ((-1 : ℝ) ^ (i - s) * σ ^ s) •
          (smoothPartialMulti α (fun u => CliffordAlgebra.ι (euclideanQuadraticForm m) u ^ s *
            cliffordPolynomialRealize m (Z u s) x) v *
              cliffordHermiteFactorBar s (i - s) (σ⁻¹ • x) *
                algebraMap ℝ (EuclideanCliffordAlgebra m) (gaussian (σ⁻¹ • x))) :=
  hermiteFilterMulti_smul_one_eq_sum hσ α hi hZ hhom hmono x hsmooth v


/-! ### The expansions with the source's zonal monogenics `Z_{k,s}` (`m ≥ 3`) -/

/-- **[BDeSS03, §5]**, p. 10: for fixed `u`, `x ↦ Z_{k,s}(u, x)` is a Clifford polynomial. -/
theorem section_5_zonal_polynomial {m : ℕ} (k s : ℕ) (u x : EuclideanPoint m) :
    cliffordPolynomialRealize m (fischerZonalPolynomial m k s u) x =
      fischerZonalMonogenic m k s u x :=
  cliffordPolynomialRealize_fischerZonalPolynomial k s u x

/-- **[BDeSS03, §5, (4)]**, p. 11, first line, with the source's `Z_{k,s}`:
`F_k(u; x) = ∑ₛ uˢ Z_{k,s}(u, ∂ₓ) ∂ₓˢ V(x)`. -/
theorem equation_4_zonal {m : ℕ} (hm : 3 ≤ m) (k : ℕ) (u x : EuclideanPoint m) :
    gaussianDirectionalTerm k u x • (1 : EuclideanCliffordAlgebra m) =
      ∑ s ∈ range (k + 1), CliffordAlgebra.ι (euclideanQuadraticForm m) u ^ s *
        cliffordPolynomialDiffOp (fischerZonalPolynomial m k s u)
          (smoothDirac^[s] fun y => gaussian y • (1 : EuclideanCliffordAlgebra m)) x :=
  zonal_gaussianDirectionalTerm_eq_sum_cliffordPolynomialDiffOp hm k u x

/-- **[BDeSS03, §5, (4)]**, p. 11, second line, with the source's `Z_{k,s}`:
`F_k(u; x) = ∑ₛ uˢ (Z_{k,s}(u, ∂ₓ) V(x)) ∂ₓˢ`. -/
theorem equation_4_right_zonal {m : ℕ} (hm : 3 ≤ m) (k : ℕ) (u x : EuclideanPoint m) :
    gaussianDirectionalTerm k u x • (1 : EuclideanCliffordAlgebra m) =
      ∑ s ∈ range (k + 1), CliffordAlgebra.ι (euclideanQuadraticForm m) u ^ s *
        smoothRightDirac^[s] (cliffordPolynomialDiffOp (fischerZonalPolynomial m k s u)
          fun y => gaussian y • (1 : EuclideanCliffordAlgebra m)) x :=
  zonal_gaussianDirectionalTerm_eq_sum_smoothRightDirac hm k u x

/-- **[BDeSS03, §5]**, p. 12, corrected (constant `1`), with the source's `Z_{k,s}`:
`F_k(u; x) = ∑ₛ (−1)^{k−s} uˢ (Z_{k,s}(u, x) V(x)) ∂ₓˢ`. -/
theorem section_5_combined_zonal {m : ℕ} (hm : 3 ≤ m) (k : ℕ) (u x : EuclideanPoint m) :
    gaussianDirectionalTerm k u x • (1 : EuclideanCliffordAlgebra m) =
      ∑ s ∈ range (k + 1), (-1 : ℝ) ^ (k - s) •
        (CliffordAlgebra.ι (euclideanQuadraticForm m) u ^ s *
          smoothRightDirac^[s] (fun y => fischerZonalMonogenic m k s u y *
            algebraMap ℝ (EuclideanCliffordAlgebra m) (gaussian y)) x) :=
  zonal_gaussianDirectionalTerm_eq_sum_smoothRightDirac_gaussian hm k u x

/-- **[BDeSS03, §5]**, p. 13, corrected (constant `1`), with the source's `Z_{k,s}`:
`F_k(u; x) = ∑ₛ (−1)^{k−s} uˢ Z_{k,s}(u, x) H̄_{s,k−s}(x) V(x)`. -/
theorem section_5_decomposition_zonal {m : ℕ} (hm : 3 ≤ m) (k : ℕ) (u x : EuclideanPoint m) :
    gaussianDirectionalTerm k u x • (1 : EuclideanCliffordAlgebra m) =
      ∑ s ∈ range (k + 1), (-1 : ℝ) ^ (k - s) •
        (CliffordAlgebra.ι (euclideanQuadraticForm m) u ^ s * fischerZonalMonogenic m k s u x *
          cliffordHermiteFactorBar s (k - s) x *
            algebraMap ℝ (EuclideanCliffordAlgebra m) (gaussian x)) :=
  zonal_gaussianDirectionalTerm_eq_sum_cliffordHermiteFactorBar hm k u x

/-- **[BDeSS03, §5]**, p. 13, the substitution `x ↦ x/σ`, corrected, with the source's
`Z_{k,s}`: `F_k(u; x/σ) = σ⁻ᵏ ∑ₛ (−1)^{k−s} σˢ uˢ Z_{k,s}(u, x) H̄_{s,k−s}(x/σ) V^σ(x)`. -/
theorem section_5_decomposition_sigma_zonal {m : ℕ} (hm : 3 ≤ m) (k : ℕ) (u : EuclideanPoint m) {σ : ℝ}
    (hσ : σ ≠ 0) (x : EuclideanPoint m) :
    gaussianDirectionalTerm k u (σ⁻¹ • x) • (1 : EuclideanCliffordAlgebra m) =
      (σ ^ k)⁻¹ • ∑ s ∈ range (k + 1), ((-1 : ℝ) ^ (k - s) * σ ^ s) •
        (CliffordAlgebra.ι (euclideanQuadraticForm m) u ^ s * fischerZonalMonogenic m k s u x *
          cliffordHermiteFactorBar s (k - s) (σ⁻¹ • x) *
            algebraMap ℝ (EuclideanCliffordAlgebra m) (gaussian (σ⁻¹ • x))) :=
  zonal_gaussianDirectionalTerm_inv_smul_eq_sum hm k u hσ x

/-- **[BDeSS03, §5]**, p. 14, the final formula, corrected, with the source's `Z_{i₁,s}`:
`D_α^{√2σ}(x) = 1/((2π)^{m/2} σ^{m+i₁}) (α!)^{−1/2}
∑ₛ (−1)^{i₁−s} σˢ ∂_u^α(uˢ Z_{i₁,s}(u, x)) H̄_{s,i₁−s}(x/σ) V^σ(x)`, `|α| = i₁`. -/
theorem section_5_final_zonal {m : ℕ} (hm : 3 ≤ m) {σ : ℝ} (hσ : 0 < σ) (α : Fin m → ℕ) {i : ℕ}
    (hi : ∑ j, α j = i) (x v : EuclideanPoint m) :
    hermiteFilterMulti (√2 * σ) α (WithLp.toLp 2 x) • (1 : EuclideanCliffordAlgebra m) =
      (1 / ((2 * π) ^ ((m : ℝ) / 2) * σ ^ (m + i))) •
        (1 / √(∏ j, ((α j).factorial : ℝ))) • ∑ s ∈ range (i + 1), ((-1 : ℝ) ^ (i - s) * σ ^ s) •
          (smoothPartialMulti α (fun u => CliffordAlgebra.ι (euclideanQuadraticForm m) u ^ s *
            fischerZonalMonogenic m i s u x) v *
              cliffordHermiteFactorBar s (i - s) (σ⁻¹ • x) *
                algebraMap ℝ (EuclideanCliffordAlgebra m) (gaussian (σ⁻¹ • x))) :=
  zonal_hermiteFilterMulti_smul_one_eq_sum hm hσ α hi x v

end

/-! ## §§6–8: the Clifford–Hermite transforms and the CWT -/

section

open MeasureTheory Real Filter Topology
open scoped RealInnerProductSpace
open CliffordAnalysis ClassicalAnalysis

open CliffordAnalysis ClassicalAnalysis

/-! ## §6 -/

/-- **[BDeSS03, §6, (5)]**, p. 14: `L(x) = W^σ(x)⁻¹ ∑_{p ∈ P} L(x) V^σ(x − p)`, the weight
`W^σ(x) = ∑_{p ∈ P} V^σ(x − p)` nonzero. -/
theorem equation_5 (m : ℕ) {σ : ℝ} {P : Set (EuclideanPoint m)} (L : EuclideanPoint m → ℝ)
    {x : EuclideanPoint m} (hW : cliffordHermiteWeight σ P x ≠ 0) :
    L x = 1 / cliffordHermiteWeight σ P x * ∑' p : P, L x * cliffordHermiteWindow σ (x - (p : EuclideanPoint m)) :=
  mul_tsum_cliffordHermiteWindow_div L hW

/-- **[BDeSS03, §6]**, p. 14: the radial Clifford–Hermite polynomials
`H_n(x) = (−1)ⁿ e^{|x|²/2} ∂ⁿ e^{−|x|²/2}`. -/
theorem section_6_radialHermite_rodrigues (m n : ℕ) (x : EuclideanPoint m) :
    cliffordHermiteRadial m 0 n x =
      ((-1) ^ n * Real.exp (euclideanNormSq x / 2)) •
        (smoothDirac^[n] (fun y => Real.exp (-euclideanNormSq y / 2) • (1 : EuclideanCliffordAlgebra m))) x :=
  cliffordHermiteRadial_zero_eq_rodrigues n x

/-- **[BDeSS03, §6]**, p. 14: `∫ H̄_n(√2x/σ) H_{n'}(√2x/σ) V^σ(x)² dx = σᵐ/2^{m/2} γ_n δ_{nn'}`. -/
theorem section_6_radialHermite_orthogonality (m : ℕ) (hm : 0 < m) {σ : ℝ} (hσ : 0 < σ) (n n' : ℕ) :
    cliffordIntegral (fun x => cliffordHermiteWindow σ x ^ 2 •
        (cliffordConj (cliffordHermiteRadial m 0 n ((√2 / σ) • x)) *
          cliffordHermiteRadial m 0 n' ((√2 / σ) • x))) =
      if n = n' then (σ ^ m / 2 ^ ((m : ℝ) / 2) * cliffordHermiteTransformConst m n 0) •
        (1 : EuclideanCliffordAlgebra m) else 0 :=
  cliffordIntegral_cliffordConj_cliffordHermiteRadial_mul hm hσ n n'

/-- **[BDeSS03, §6]**, p. 14: `γ_{2p} = 2^{2p+m/2} p! π^{m/2} Γ(m/2 + p)/Γ(m/2)`. -/
theorem section_6_gamma_even (m p : ℕ) :
    cliffordHermiteTransformConst m (2 * p) 0 =
      2 ^ (2 * (p : ℝ) + m / 2) * p.factorial * π ^ ((m : ℝ) / 2) *
        Real.Gamma ((m : ℝ) / 2 + p) / Real.Gamma ((m : ℝ) / 2) :=
  cliffordHermiteTransformConst_two_mul_zero p

/-- **[BDeSS03, §6]**, p. 15: `γ_{2p+1} = 2^{2p+m/2+1} p! π^{m/2} Γ(m/2 + p + 1)/Γ(m/2)`. -/
theorem section_6_gamma_odd (m p : ℕ) :
    cliffordHermiteTransformConst m (2 * p + 1) 0 =
      2 ^ (2 * (p : ℝ) + m / 2 + 1) * p.factorial * π ^ ((m : ℝ) / 2) *
        Real.Gamma ((m : ℝ) / 2 + p + 1) / Real.Gamma ((m : ℝ) / 2) :=
  cliffordHermiteTransformConst_two_mul_add_one_zero p

/-- **[BDeSS03, §6, (6)]**, p. 15, as printed — refuted: "under very general conditions"
`V^σ(x − p) L(x) = ∑_j L_j^σ(p) K̄_j^σ(x − p)` fails for `m ≥ 2` already for Schwartz signals
(witness `x₁x₂ e^{−|x|²/2}`, `p = 0`). -/
theorem equation_6_printed (m : ℕ) (hm : 2 ≤ m) (σ : ℝ) :
    ¬ ∀ L : EuclideanPoint m → ℝ,
      (∃ f : SchwartzMap (EuclideanSpace ℝ (Fin m)) ℝ, ∀ x, L x = f ((euclideanSpaceEquiv m).symm x)) →
      ∀ p x : EuclideanPoint m,
        euclideanCliffordCoordinateEquiv m
            ((cliffordHermiteWindow σ (x - p) * L x) • (1 : EuclideanCliffordAlgebra m)) =
          ∑' j, euclideanCliffordCoordinateEquiv m
            (cliffordHermiteCoeff σ L j p * cliffordConj (cliffordHermiteTransformFunction σ j (x - p))) :=
  not_forall_cliffordHermiteLocalizedExpansion_printed hm σ

/-- **[BDeSS03, §6, (6)]**, p. 15, corrected (the "we obtain"): the coefficients of a finite
expansion `V^σ(x − p) L(x) = ∑_{j ∈ I} a_j K̄_j^σ(x − p)` are the `L_j^σ(p)`. -/
theorem equation_6_coefficients (m : ℕ) (hm : 0 < m) {σ : ℝ} (hσ : 0 < σ) {L : EuclideanPoint m → ℝ}
    {p : EuclideanPoint m} (I : Finset ℕ) (a : ℕ → EuclideanCliffordAlgebra m)
    (h : ∀ x, (cliffordHermiteWindow σ (x - p) * L x) • (1 : EuclideanCliffordAlgebra m) =
      ∑ j ∈ I, a j * cliffordConj (cliffordHermiteTransformFunction σ j (x - p)))
    {n : ℕ} (hn : n ∈ I) :
    a n = cliffordHermiteCoeff σ L n p :=
  eq_cliffordHermiteCoeff_of_eq_sum hm hσ I a h hn

/-- **[BDeSS03, §6, (6)]**, p. 15, corrected: for a signal radial about `p`, with
`V^σ(· − p) L ∈ L²`, (6) holds in `L²`. -/
theorem equation_6 (m : ℕ) (hm : 0 < m) {σ : ℝ} (hσ : 0 < σ) {L : EuclideanPoint m → ℝ}
    {p : EuclideanPoint m} {g : ℝ → ℝ} (hg : Measurable g) (hrad : ∀ z, L (p + z) = g (euclideanNorm z))
    (hL : MemLp (fun x => cliffordHermiteWindow σ (x - p) * L x) 2 volume) :
    Tendsto (fun N => ∫ x, ‖cliffordEuclideanCoords m
      ((cliffordHermiteWindow σ (x - p) * L x) • (1 : EuclideanCliffordAlgebra m) -
        ∑ j ∈ Finset.range N, cliffordHermiteCoeff σ L j p *
          cliffordConj (cliffordHermiteTransformFunction σ j (x - p)))‖ ^ 2) atTop (𝓝 0) :=
  tendsto_integral_cliffordHermiteExpansion_of_radial hm hσ hg hrad hL

/-- **[BDeSS03, §6]**, p. 15: `L_n^σ(p) = 2^{m/2}/(σᵐγ_n) ∫ L(x) K_n^σ(x − p) V^σ(x − p) dx`. -/
theorem section_6_coefficients_eq (m : ℕ) (σ : ℝ) (L : EuclideanPoint m → ℝ) (n : ℕ) (p : EuclideanPoint m) :
    cliffordHermiteCoeff σ L n p =
      (2 ^ ((m : ℝ) / 2) / (σ ^ m * cliffordHermiteTransformConst m n 0)) •
        cliffordIntegral fun x =>
          (L x * cliffordHermiteWindow σ (x - p)) • cliffordHermiteTransformFunction σ n (x - p) :=
  cliffordHermiteCoeff_eq_transformFunction σ L n p

/-- **[BDeSS03, §6]**, p. 15: the coefficients of even order are scalar. -/
theorem section_6_coefficients_even (m : ℕ) {n : ℕ} (hn : Even n) (σ : ℝ) (L : EuclideanPoint m → ℝ)
    (p : EuclideanPoint m) :
    ∃ r : ℝ, cliffordHermiteCoeff σ L n p = r • (1 : EuclideanCliffordAlgebra m) :=
  cliffordHermiteCoeff_even hn σ L p

/-- **[BDeSS03, §6]**, p. 15: the coefficients of odd order are vectors. -/
theorem section_6_coefficients_odd (m : ℕ) {n : ℕ} (hn : Odd n) (σ : ℝ) (L : EuclideanPoint m → ℝ)
    (p : EuclideanPoint m) :
    ∃ v : EuclideanPoint m, cliffordHermiteCoeff σ L n p = CliffordAlgebra.ι (euclideanQuadraticForm m) v :=
  cliffordHermiteCoeff_odd hn σ L p

/-- **[BDeSS03, §6]**, p. 15: `Q_j^σ(x) = H̄_j(√2 x/σ) V^σ(x)/W^σ(x)`. -/
theorem section_6_pattern_eq (m : ℕ) (σ : ℝ) (P : Set (EuclideanPoint m)) (n : ℕ) (x : EuclideanPoint m) :
    cliffordHermitePattern σ P n x =
      (cliffordHermiteWindow σ x / cliffordHermiteWeight σ P x) •
        cliffordConj (cliffordHermiteRadial m 0 n ((√2 / σ) • x)) :=
  cliffordHermitePattern_eq σ P n x

/-- **[BDeSS03, §6 and (10)]**, pp. 15, 19, as printed — refuted on every lattice `Tℤᵐ`, `m ≥ 2`:
`L(x) = ∑_j ∑_{p ∈ P} L_j^σ(p) Q_j^σ(x − p)` fails for `sin(2πx₁/T) sin(2πx₂/T)`. -/
theorem equation_10_printed (m : ℕ) (hm : 2 ≤ m) {T : ℝ} (hT : 0 < T) (σ : ℝ) :
    ¬ ∀ L : EuclideanPoint m → ℝ, ∀ x : EuclideanPoint m,
      euclideanCliffordCoordinateEquiv m (L x • (1 : EuclideanCliffordAlgebra m)) =
        ∑' j, ∑' p : cliffordHermiteLattice (m := m) T, euclideanCliffordCoordinateEquiv m
          (cliffordHermiteCoeff σ L j p *
            cliffordHermitePattern σ (cliffordHermiteLattice T) j (x - (p : EuclideanPoint m))) :=
  not_forall_cliffordHermitePatternExpansion_printed hm hT σ

/-- **[BDeSS03, §6 and (10)]**, corrected: "combining (5) and (6)", wherever (6) holds at every grid
point and the weight is periodic, (10) holds. -/
theorem equation_10 (m : ℕ) {σ : ℝ} {P : Set (EuclideanPoint m)}
    {L : EuclideanPoint m → ℝ} {x : EuclideanPoint m}
    (h6 : ∀ p ∈ P, HasSum (fun j => euclideanCliffordCoordinateEquiv m
        (cliffordHermiteCoeff σ L j p * cliffordConj (cliffordHermiteTransformFunction σ j (x - p))))
      (euclideanCliffordCoordinateEquiv m
        ((cliffordHermiteWindow σ (x - p) * L x) • (1 : EuclideanCliffordAlgebra m))))
    (hW : HasSum (fun p : P => cliffordHermiteWindow σ (x - (p : EuclideanPoint m)))
      (cliffordHermiteWeight σ P x))
    (hW0 : cliffordHermiteWeight σ P x ≠ 0)
    (hper : ∀ p ∈ P, cliffordHermiteWeight σ P (x - p) = cliffordHermiteWeight σ P x) :
    HasSum (fun p : P => ∑' j, euclideanCliffordCoordinateEquiv m
        (cliffordHermiteCoeff σ L j p * cliffordHermitePattern σ P j (x - (p : EuclideanPoint m))))
      (euclideanCliffordCoordinateEquiv m (L x • (1 : EuclideanCliffordAlgebra m))) :=
  hasSum_cliffordHermiteCoeff_mul_pattern h6 hW hW0 hper

/-- **[BDeSS03, §6]**, p. 16: `D_n^σ(x) = (−1)ⁿ 2^{m/2}/(σᵐγ_n) H_n(√2 x/σ) e^{−|x|²/σ²}`. -/
theorem section_6_filter_eq (m : ℕ) (σ : ℝ) (n : ℕ) (x : EuclideanPoint m) :
    cliffordHermiteFilter σ n x =
      ((-1) ^ n * 2 ^ ((m : ℝ) / 2) / (σ ^ m * cliffordHermiteTransformConst m n 0) *
        Real.exp (-euclideanNormSq x / σ ^ 2)) • cliffordHermiteRadial m 0 n ((√2 / σ) • x) :=
  cliffordHermiteFilter_eq σ n x

/-- **[BDeSS03, §6]**, p. 16: `D_n^σ(x) = 2^{(m−n)/2} σ^{n−m}/γ_n ∂ⁿ e^{−|x|²/σ²}`. -/
theorem section_6_filter_eq_derivative (m : ℕ) {σ : ℝ} (hσ : 0 < σ) (n : ℕ) (x : EuclideanPoint m) :
    cliffordHermiteFilter σ n x =
      (2 ^ (((m : ℝ) - n) / 2) * σ ^ ((n : ℝ) - m) / cliffordHermiteTransformConst m n 0) •
        smoothDirac^[n] (fun y => Real.exp (-euclideanNormSq y / σ ^ 2) • (1 : EuclideanCliffordAlgebra m)) x :=
  cliffordHermiteFilter_eq_iterate_smoothDirac hσ n x

/-- **[BDeSS03, §§6, 8]**, pp. 16, 19: `L_n^σ(p) = ∫ D_n^σ(p − x) L(x) dx`. -/
theorem section_6_coefficients_eq_convolution (m : ℕ) (σ : ℝ) (L : EuclideanPoint m → ℝ) (n : ℕ)
    (p : EuclideanPoint m) :
    cliffordHermiteCoeff σ L n p = cliffordIntegral fun x => L x • cliffordHermiteFilter σ n (p - x) :=
  cliffordHermiteCoeff_eq_integral_filter σ L n p

/-- **[BDeSS03, §6]**, p. 16: `D̂_n^σ(ρξ) = (iσ)ⁿ/(γ_n 2^{n/2}) (2π)^{m/2} ξⁿ ρⁿ e^{−σ²ρ²/4}`,
`F̂(y) = ∫ e^{−i⟨x, y⟩} F(x) dx` in the coordinates of `ℂ_m`. -/
theorem section_6_filter_fourier (m : ℕ) (hm : 0 < m) {σ : ℝ} (hσ : 0 < σ) (n : ℕ)
    (ρ : ℝ) {ξ : EuclideanSpace ℝ (Fin m)} (hξ : ‖ξ‖ = 1) :
    ∫ x, Complex.exp (-(Complex.I * ⟪x, ρ • ξ⟫)) • cliffordC m (cliffordHermiteFilter σ n (WithLp.ofLp x)) =
      ((Complex.I * σ) ^ n / (cliffordHermiteTransformConst m n 0 * 2 ^ ((n : ℝ) / 2) : ℝ) *
          ((2 * π) ^ ((m : ℝ) / 2) : ℝ) * ((ρ ^ n * Real.exp (-(σ ^ 2 * ρ ^ 2) / 4) : ℝ) : ℂ)) •
        cliffordC m (CliffordAlgebra.ι (euclideanQuadraticForm m) (WithLp.ofLp ξ) ^ n) :=
  integral_cexp_smul_cliffordHermiteFilter_polar hm hσ n ρ hξ

/-! ## §7 -/

/-- **[BDeSS03, §7]**, p. 17: `γ_{2p,k} = 2^{2p+m/2+k} p! π^{m/2} Γ(m/2 + k + p)/Γ(m/2)`. -/
theorem section_7_gamma_even (m p k : ℕ) :
    cliffordHermiteTransformConst m (2 * p) k =
      2 ^ (2 * (p : ℝ) + m / 2 + k) * p.factorial * π ^ ((m : ℝ) / 2) *
        Real.Gamma ((m : ℝ) / 2 + k + p) / Real.Gamma ((m : ℝ) / 2) :=
  cliffordHermiteTransformConst_two_mul p k

/-- **[BDeSS03, §7]**, p. 17: `γ_{2p+1,k} = 2^{2p+m/2+k+1} p! π^{m/2} Γ(m/2 + k + p + 1)/Γ(m/2)`. -/
theorem section_7_gamma_odd (m p k : ℕ) :
    cliffordHermiteTransformConst m (2 * p + 1) k =
      2 ^ (2 * (p : ℝ) + m / 2 + k + 1) * p.factorial * π ^ ((m : ℝ) / 2) *
        Real.Gamma ((m : ℝ) / 2 + k + p + 1) / Real.Gamma ((m : ℝ) / 2) :=
  cliffordHermiteTransformConst_two_mul_add_one p k

/-- **[BDeSS03, §7]**, pp. 16–17: the orthogonality behind the generalized coefficients, under the
source's normalization `∫_{S^{m−1}} P̄_k P_k dσ = A_m`:
`∫ Ḡ_{n,k}^σ G_{n,k}^σ V^σ(x)² dx = σ^{2k+m}/2^{k+m/2} γ_{n,k}`. -/
theorem section_7_genHermite_orthogonality (m : ℕ) (hm : 0 < m) {σ : ℝ} (hσ : 0 < σ)
    {k : ℕ} {P : CliffordPolynomial m} (hP : P ∈ homogeneousCliffordSubmodule m k)
    (hPm : PolynomialMonogenic P)
    (hA : sphereInner (sphereRestrict m P) (sphereRestrict m P) =
      (sphereMeasure m).real Set.univ • (1 : EuclideanCliffordAlgebra m)) (n : ℕ) :
    cliffordIntegral (fun x => cliffordHermiteWindow σ x ^ 2 •
        (cliffordConj (genCliffordHermitePoly σ P k n x) * genCliffordHermitePoly σ P k n x)) =
      (σ ^ (2 * k + m) / 2 ^ ((k : ℝ) + m / 2) * cliffordHermiteTransformConst m n k) •
        (1 : EuclideanCliffordAlgebra m) :=
  cliffordIntegral_cliffordConj_genCliffordHermitePoly_self hm hσ hP hPm hA n

/-- **[BDeSS03, §7]**, p. 17: `L_{n,k}^σ(p) = 2^{(2k+m)/2}/(σ^{2k+m}γ_{n,k}) ∫ L(x) K_{n,k}^σ(x − p) V^σ(x − p) dx`. -/
theorem section_7_genCoefficients_eq (m : ℕ) (σ : ℝ) (P : CliffordPolynomial m) (k : ℕ)
    (L : EuclideanPoint m → ℝ) (n : ℕ) (p : EuclideanPoint m) :
    genCliffordHermiteCoeff σ P k L n p =
      (2 ^ ((2 * k + m : ℝ) / 2) / (σ ^ (2 * k + m) * cliffordHermiteTransformConst m n k)) •
        cliffordIntegral fun x =>
          (L x * cliffordHermiteWindow σ (x - p)) • genCliffordHermiteFunction σ P k n (x - p) :=
  genCliffordHermiteCoeff_eq_transformFunction σ P k L n p

/-- **[BDeSS03, §7]**, p. 17: `D_{n,k}^σ(x) = (−1)^{n+k} 2^{(2k+m)/2}/(σ^{2k+m}γ_{n,k}) H_{n,k}(√2x/σ) P_k(x) e^{−|x|²/σ²}`. -/
theorem section_7_genFilter_eq (m : ℕ) {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) (σ : ℝ) (n : ℕ) (x : EuclideanPoint m) :
    genCliffordHermiteFilter σ P k n x =
      ((-1) ^ (n + k) * (2 ^ ((2 * k + m : ℝ) / 2) / (σ ^ (2 * k + m) * cliffordHermiteTransformConst m n k)) *
          Real.exp (-euclideanNormSq x / σ ^ 2)) •
        (cliffordHermiteRadial m k n ((√2 / σ) • x) * cliffordPolynomialRealize m P x) :=
  genCliffordHermiteFilter_eq hP σ n x

/-- **[BDeSS03, §7]**, p. 17: `D_{n,k}^σ(x) = 2^{(2k+m−n)/2} σ^{n−m−2k}/γ_{n,k} (−1)ᵏ ∂ⁿ(e^{−|x|²/σ²} P_k(x))`. -/
theorem section_7_genFilter_eq_derivative (m : ℕ) {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P) {σ : ℝ} (hσ : 0 < σ)
    (n : ℕ) (x : EuclideanPoint m) :
    genCliffordHermiteFilter σ P k n x =
      (2 ^ (((2 * k + m : ℝ) - n) / 2) * σ ^ ((n : ℝ) - m - 2 * k) / cliffordHermiteTransformConst m n k *
          (-1) ^ k) •
        smoothDirac^[n] (fun y => Real.exp (-euclideanNormSq y / σ ^ 2) • cliffordPolynomialRealize m P y) x :=
  genCliffordHermiteFilter_eq_iterate_smoothDirac hP hPm hσ n x

/-- **[BDeSS03, §7]**, p. 17: `D_{n,0}^σ = D_n^σ`. -/
theorem section_7_genFilter_zero (m : ℕ) (σ : ℝ) (n : ℕ) (x : EuclideanPoint m) :
    genCliffordHermiteFilter σ (CliffordPolynomial.ofClifford 1) 0 n x = cliffordHermiteFilter σ n x :=
  genCliffordHermiteFilter_one σ n x

/-- **[BDeSS03, §7]**, p. 17: `L_{n,k}^σ(p) = ∫ D_{n,k}^σ(p − x) L(x) dx`. -/
theorem section_7_genCoefficients_eq_convolution (m : ℕ) (σ : ℝ) (P : CliffordPolynomial m) (k : ℕ)
    (L : EuclideanPoint m → ℝ) (n : ℕ) (p : EuclideanPoint m) :
    genCliffordHermiteCoeff σ P k L n p =
      cliffordIntegral fun x => L x • genCliffordHermiteFilter σ P k n (p - x) :=
  genCliffordHermiteCoeff_eq_integral_filter σ P k L n p

/-- **[BDeSS03, §7]**, p. 17: `D̂_{n,k}^σ(y) = 2^{(2k−n)/2} σ^{n−2k}/γ_{n,k} (−1)ᵏ (2π)^{m/2} (iy)ⁿ P_k(i∂_y) e^{−σ²|y|²/4}`,
with `P_k(i∂_y) e^{−σ²|y|²/4} = iᵏ (−σ²/2)ᵏ P_k(y) e^{−σ²|y|²/4}`. -/
theorem section_7_genFilter_fourier (m : ℕ) {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P) (hm : 0 < m) {σ : ℝ}
    (hσ : 0 < σ) (n : ℕ) (y : EuclideanSpace ℝ (Fin m)) :
    ∫ x, Complex.exp (-(Complex.I * ⟪x, y⟫)) • cliffordC m (genCliffordHermiteFilter σ P k n (WithLp.ofLp x)) =
      (((2 ^ (((2 * k : ℝ) - n) / 2) * σ ^ ((n : ℝ) - 2 * k) / cliffordHermiteTransformConst m n k *
          (-1) ^ k * (2 * π) ^ ((m : ℝ) / 2) : ℝ) : ℂ) * Complex.I ^ n *
          (Complex.I ^ k * ((-(σ ^ 2 / 2)) ^ k : ℝ)) *
          (Real.exp (-(σ ^ 2 * euclideanNormSq (WithLp.ofLp y)) / 4) : ℂ)) •
        cliffordC m (CliffordAlgebra.ι (euclideanQuadraticForm m) (WithLp.ofLp y) ^ n *
          cliffordPolynomialRealize m P (WithLp.ofLp y)) :=
  integral_cexp_smul_genCliffordHermiteFilter hP hPm hm hσ n y

/-- **[BDeSS03, §7]**, p. 16, as printed — refuted for `m ≥ 3`: the decomposition
`L(x) V^σ(x − p) = ∑_j ∑_l L_{j,l}^σ(p) K̄_{j,l}^σ(x − p)` with one `P_l` per degree fails
(witness `P_l = zˡ`, `z = x₂ + x₁ e₁e₂`, `L = x₃ (2x₃² − 3x₁² − 3x₂²)`, `p = 0`). -/
theorem section_7_genDecomposition_printed (m : ℕ) (hm : 3 ≤ m) {σ : ℝ} (hσ : 0 < σ) :
    ¬ ∀ P : ℕ → CliffordPolynomial m, (∀ l, P l ∈ homogeneousCliffordSubmodule m l) →
      (∀ l, PolynomialMonogenic (P l)) → (∀ l, P l ≠ 0) →
      ∀ L : EuclideanPoint m → ℝ, Continuous L → ∀ p x : EuclideanPoint m,
        euclideanCliffordCoordinateEquiv m
            ((L x * cliffordHermiteWindow σ (x - p)) • (1 : EuclideanCliffordAlgebra m)) =
          ∑' j, ∑' l, euclideanCliffordCoordinateEquiv m (genCliffordHermiteCoeff σ (P l) l L j p *
            cliffordConj (genCliffordHermiteFunction σ (P l) l j (x - p))) :=
  not_forall_genCliffordHermiteLocalizedExpansion_printed hm hσ

/-- **[BDeSS03, §7]**, p. 17, corrected ("we obtain"): the coefficients of a finite expansion of the
localized signal are the generalized coefficients. -/
theorem section_7_genDecomposition_coefficients (m : ℕ) (hm : 0 < m) {σ : ℝ} (hσ : 0 < σ)
    {P : ℕ → CliffordPolynomial m} (hP : ∀ l, P l ∈ homogeneousCliffordSubmodule m l)
    (hPm : ∀ l, PolynomialMonogenic (P l))
    {L : EuclideanPoint m → ℝ} {p : EuclideanPoint m} (I : Finset (ℕ × ℕ))
    (a : ℕ × ℕ → EuclideanCliffordAlgebra m)
    (h : ∀ x, (cliffordHermiteWindow σ (x - p) * L x) • (1 : EuclideanCliffordAlgebra m) =
      ∑ i ∈ I, a i * cliffordConj (genCliffordHermiteFunction σ (P i.2) i.2 i.1 (x - p)))
    {i : ℕ × ℕ} (hi : i ∈ I)
    (hA : sphereInner (sphereRestrict m (P i.2)) (sphereRestrict m (P i.2)) =
      (sphereMeasure m).real Set.univ • (1 : EuclideanCliffordAlgebra m)) :
    a i = genCliffordHermiteCoeff σ (P i.2) i.2 L i.1 p :=
  eq_genCliffordHermiteCoeff_of_eq_sum hm hσ hP hPm I a h hi hA

/-! ## §8 -/

/-- **[BDeSS03, §8]**, p. 18: `ψ_n(x) = e^{−|x|²/2} H_n(x) = (−1)ⁿ ∂ⁿ e^{−|x|²/2}`. -/
theorem section_8_wavelet_eq (m n : ℕ) (x : EuclideanPoint m) :
    cliffordHermiteWavelet m n x =
      ((-1 : ℝ) ^ n) • smoothDirac^[n]
        (fun y => Real.exp (-euclideanNormSq y / 2) • (1 : EuclideanCliffordAlgebra m)) x :=
  cliffordHermiteWavelet_eq_iterate_smoothDirac n x

/-- **[BDeSS03, (7)]**, p. 18: `L_n(a, b) = a^{−m/2} ∫ e^{−|x−b|²/(2a²)} H̄_n((x − b)/a) L(x) dx`. -/
theorem equation_7 (m : ℕ) (L : EuclideanPoint m → ℝ) (n : ℕ) (a : ℝ) (b : EuclideanPoint m) :
    cliffordHermiteCWT L n a b =
      (a ^ (-(m : ℝ) / 2)) • cliffordIntegral fun x =>
        (Real.exp (-euclideanNormSq (x - b) / (2 * a ^ 2)) * L x) •
          cliffordConj (cliffordHermiteRadial m 0 n (a⁻¹ • (x - b))) :=
  cliffordHermiteCWT_eq L n a b

/-- **[BDeSS03, §8]**, p. 19: the admissibility constant is finite for `n ≥ 1`:
`∫ |ψ̂_n(ξ)|²/|ξ|ᵐ dξ < ∞`. -/
theorem section_8_admissibility_finite (m : ℕ) (hm : 0 < m) {n : ℕ} (hn : 1 ≤ n) :
    Integrable fun ξ : EuclideanSpace ℝ (Fin m) => ‖cliffordHermiteWaveletFourier m n ξ‖ ^ 2 / ‖ξ‖ ^ m :=
  integrable_admissibility hm hn

/-- **[BDeSS03, §8]**, p. 19: `C_n = A_{m−1}^{−1} ∫ |ψ̂_n(ξ)|²/|ξ|ᵐ dξ = (2π)ᵐ (n − 1)!/2`. -/
theorem section_8_admissibility_eq (m : ℕ) (hm : 0 < m) {n : ℕ} (hn : 1 ≤ n) :
    cliffordHermiteAdmissibility m n = (2 * π) ^ m * (n - 1).factorial / 2 :=
  cliffordHermiteAdmissibility_eq hm hn

/-- **[BDeSS03, §8]**, p. 19: `L_n^σ(p) = 2^{m/2}/(σᵐγ_n) ∫ e^{−|x−p|²/σ²} H_n(√2(x − p)/σ) L(x) dx`. -/
theorem section_8_coefficients_eq_exp (m : ℕ) (σ : ℝ) (L : EuclideanPoint m → ℝ) (n : ℕ) (p : EuclideanPoint m) :
    cliffordHermiteCoeff σ L n p =
      (2 ^ ((m : ℝ) / 2) / (σ ^ m * cliffordHermiteTransformConst m n 0)) •
        cliffordIntegral fun x => (Real.exp (-euclideanNormSq (x - p) / σ ^ 2) * L x) •
          cliffordHermiteRadial m 0 n ((√2 / σ) • (x - p)) :=
  cliffordHermiteCoeff_eq_exp σ L n p

/-- **[BDeSS03, (9)]**, p. 19: `L_n^{√2μ}(p) = 1/(μᵐγ_n) ∫ e^{−|x−p|²/(2μ²)} H_n((x − p)/μ) L(x) dx`. -/
theorem equation_9 (m : ℕ) {μ : ℝ} (hμ : 0 < μ) (L : EuclideanPoint m → ℝ) (n : ℕ) (p : EuclideanPoint m) :
    cliffordHermiteCoeff (√2 * μ) L n p =
      (1 / (μ ^ m * cliffordHermiteTransformConst m n 0)) •
        cliffordIntegral fun x => (Real.exp (-euclideanNormSq (x - p) / (2 * μ ^ 2)) * L x) •
          cliffordHermiteRadial m 0 n (μ⁻¹ • (x - p)) :=
  cliffordHermiteCoeff_sqrt_two_mul_eq hμ L n p

/-- **[BDeSS03, §8]**, p. 19: comparing (7) and (9), `σ = √2μ` plays the role of the dilation and `p`
of the translation: `L_n^{√2μ}(p) = μ^{−m/2} γ_n^{−1} \overline{L_n(μ, p)}`. -/
theorem section_8_connection (m : ℕ) {μ : ℝ} (hμ : 0 < μ) (L : EuclideanPoint m → ℝ) (n : ℕ) (p : EuclideanPoint m) :
    cliffordHermiteCoeff (√2 * μ) L n p =
      (μ ^ ((m : ℝ) / 2) * cliffordHermiteTransformConst m n 0)⁻¹ •
        cliffordConj (cliffordHermiteCWT L n μ p) :=
  cliffordHermiteCoeff_sqrt_two_mul_eq_cliffordConj_cliffordHermiteCWT hμ L n p

/-- **[BDeSS03, §8]**, p. 20: `ψ_{n,k}(x) = e^{−|x|²/2} H_{n,k}(x) P_k(x) = (−1)ⁿ ∂ⁿ(e^{−|x|²/2} P_k(x))`. -/
theorem section_8_genWavelet_eq (m : ℕ) {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P) (n : ℕ)
    (x : EuclideanPoint m) :
    genCliffordHermiteWavelet P k n x =
      ((-1 : ℝ) ^ n) • smoothDirac^[n]
        (fun y => Real.exp (-euclideanNormSq y / 2) • cliffordPolynomialRealize m P y) x :=
  genCliffordHermiteWavelet_eq_iterate_smoothDirac hP hPm n x

/-- **[BDeSS03, (8)]**, pp. 18–19, weak form: for real Schwartz signals `L`, `g`, `n ≥ 1`,
`∫₀^∞ (∫ [\overline{L^g_n(a,b)} L_n(a,b)]₀ db) da/a^{m+1} = C_n ∫ g L`, the pairing with `g` of
`L(x) = C_n⁻¹ ∫∫ ψ_n^{a,b}(x) L_n(a,b) da/a^{m+1} db` (`a`-integral outside). -/
theorem equation_8 (m : ℕ) (hm : 0 < m) {n : ℕ} (hn : 1 ≤ n)
    {L g : EuclideanPoint m → ℝ} (fL fg : SchwartzMap (EuclideanSpace ℝ (Fin m)) ℝ)
    (hL : ∀ x, L x = fL ((euclideanSpaceEquiv m).symm x)) (hg : ∀ x, g x = fg ((euclideanSpaceEquiv m).symm x)) :
    ∫ a in Set.Ioi (0 : ℝ), (∫ b, cliffordScalarCoord m
        (cliffordConj (cliffordHermiteCWT g n a b) * cliffordHermiteCWT L n a b)) / a ^ (m + 1) =
      cliffordHermiteAdmissibility m n * ∫ x, g x * L x :=
  integral_cliffordHermiteCWT_reconstruction hm hn fL fg hL hg

end

/-! ## §9: benchmarking the filter function `D_1^σ` -/

section

open Real MeasureTheory Filter Set Topology ClassicalAnalysis

/-- **[BDeSS03, §9]**, p. 20: the three-dimensional filter function
`D_1^σ(x) = 2^{3/2}/(σ³γ_1) H_1(−√2 x/σ) e^{−|x|²/σ²} = 4/(σ³γ_1) (−x/σ) e^{−|x|²/σ²}`. -/
theorem section_9_filter_D1 (σ γ : ℝ) (x : EuclideanPoint 3) :
    (2 ^ ((3 : ℝ) / 2) / (σ ^ 3 * γ) * rexp (-euclideanNormSq x / σ ^ 2)) •
        cliffordPolynomialRealize 3 (cliffordHermite 1 (CliffordPolynomial.ofClifford 1))
          (-(√2 / σ) • x) =
      (4 / (σ ^ 3 * γ) * rexp (-euclideanNormSq x / σ ^ 2)) •
        -(σ⁻¹ • CliffordAlgebra.ι (euclideanQuadraticForm 3) x) :=
  cliffordBenchmarkFilter_eq_hermite σ γ x

/-- **[BDeSS03, §9]**, p. 20: `L_1^σ(p) = ∫ L(x) D_1^σ(p − x) dx
= 4/(σ³γ_1) ∫ L(x) (x − p)/σ e^{−|x−p|²/σ²} dx`. -/
theorem section_9_coefficient_L1 (σ γ : ℝ) (L : EuclideanPoint 3 → ℝ) (p : EuclideanPoint 3) :
    cliffordBenchmarkCoefficient σ γ L p =
      (4 / (σ ^ 3 * γ)) • cliffordCoordIntegral volume fun x =>
        (L x * rexp (-euclideanNormSq (x - p) / σ ^ 2)) •
          (σ⁻¹ • CliffordAlgebra.ι (euclideanQuadraticForm 3) (x - p)) :=
  cliffordBenchmarkCoefficient_eq σ γ L p

/-- **[BDeSS03, §9]**, p. 21: the infinite rod `δ(y)δ(z)`,
`L_1^σ(p) = −4√π/(σ³γ_1) e^{−p_2²/σ²} e^{−p_3²/σ²} (p_2e_2 + p_3e_3)`. -/
theorem section_9_infinite_rod {σ : ℝ} (hσ : 0 < σ) (γ : ℝ) (p : EuclideanPoint 3) :
    cliffordInfiniteRodCoefficient σ γ p =
      (-(4 * √π / (σ ^ 3 * γ)) * rexp (-p 1 ^ 2 / σ ^ 2) * rexp (-p 2 ^ 2 / σ ^ 2)) •
        (p 1 • euclideanCliffordGenerator 1 + p 2 • euclideanCliffordGenerator 2) :=
  cliffordInfiniteRodCoefficient_eq hσ γ p

/-- **[BDeSS03, §9]**, p. 21: the infinite rod's coefficients "decay rapidly to zero for
`(p_2, p_3) → ∞`" (faster than any power, uniformly in `p_1`). -/
theorem section_9_infinite_rod_decay {σ : ℝ} (hσ : 0 < σ) (γ : ℝ) (k : ℕ) :
    Tendsto (fun p : EuclideanSpace ℝ (Fin 3) =>
        (p 1 ^ 2 + p 2 ^ 2) ^ k • infiniteRodCoefficient σ γ p)
      (comap (fun p : EuclideanSpace ℝ (Fin 3) => p 1 ^ 2 + p 2 ^ 2) atTop) (𝓝 0) :=
  tendsto_pow_smul_infiniteRodCoefficient hσ γ k

/-- **[BDeSS03, §9]**, p. 21: the infinite rod's coefficients "are zero in the sampling points on
the `x`-axis". -/
theorem section_9_infinite_rod_axis {σ : ℝ} (hσ : 0 < σ) (γ : ℝ) {p : EuclideanSpace ℝ (Fin 3)}
    (h₂ : p 1 = 0) (h₃ : p 2 = 0) : infiniteRodCoefficient σ γ p = 0 :=
  infiniteRodCoefficient_eq_zero hσ γ h₂ h₃

/-- **[BDeSS03, §9]**, p. 21: the thin plate `δ(z)`,
`F_1^σ(p) = −4π/(σ²γ_1) e^{−p_3²/σ²} p_3 e_3`. -/
theorem section_9_thin_plate {σ : ℝ} (hσ : 0 < σ) (γ : ℝ) (p : EuclideanPoint 3) :
    cliffordThinPlateCoefficient σ γ p =
      (-(4 * π / (σ ^ 2 * γ)) * rexp (-p 2 ^ 2 / σ ^ 2) * p 2) • euclideanCliffordGenerator 2 :=
  cliffordThinPlateCoefficient_eq hσ γ p

/-- **[BDeSS03, §9]**, p. 21: the thin plate's coefficients "are zero in the sampling points of the
`(x, y)`-plane". -/
theorem section_9_thin_plate_plane {σ : ℝ} (hσ : 0 < σ) (γ : ℝ) {p : EuclideanSpace ℝ (Fin 3)}
    (h : p 2 = 0) : thinPlateCoefficient σ γ p = 0 :=
  thinPlateCoefficient_eq_zero hσ γ h

/-- **[BDeSS03, §9]**, p. 21: the thin plate's coefficients "vanish for `p_3 → ∞`". -/
theorem section_9_thin_plate_decay {σ : ℝ} (hσ : 0 < σ) (γ : ℝ) :
    Tendsto (thinPlateCoefficient σ γ)
      (comap (fun p : EuclideanSpace ℝ (Fin 3) => |p 2|) atTop) (𝓝 0) :=
  tendsto_thinPlateCoefficient hσ γ

/-- **[BDeSS03, §9]**, p. 21: `erf(x) = 2/√π ∫_0^x e^{−t²} dt`. -/
theorem section_9_erf_def (x : ℝ) : erf x = 2 / √π * ∫ t in (0 : ℝ)..x, rexp (-t ^ 2) :=
  rfl

/-- **[BDeSS03, §9]**, p. 21: the semi-infinite rod `δ(y)δ(z)Y(x)`,
`R_1^σ(p) = e_1 (2/(σ²γ_1) e^{−|p|²/σ²}) − 2√π/(σ³γ_1) (1 + erf(p_1/σ)) e^{−p_2²/σ²} e^{−p_3²/σ²}
(p_2e_2 + p_3e_3)`. -/
theorem section_9_semi_infinite_rod {σ : ℝ} (hσ : 0 < σ) (γ : ℝ) (p : EuclideanPoint 3) :
    cliffordSemiInfiniteRodCoefficient σ γ p =
      (2 / (σ ^ 2 * γ) * rexp (-euclideanNormSq p / σ ^ 2)) • euclideanCliffordGenerator 0 -
        (2 * √π / (σ ^ 3 * γ) * (1 + erf (p 0 / σ)) * rexp (-p 1 ^ 2 / σ ^ 2) *
          rexp (-p 2 ^ 2 / σ ^ 2)) •
          (p 1 • euclideanCliffordGenerator 1 + p 2 • euclideanCliffordGenerator 2) :=
  cliffordSemiInfiniteRodCoefficient_eq hσ γ p

/-- **[BDeSS03, §9]**, p. 22: `R_1^σ(p_1e_1) = e_1 (2/(σ²γ_1) e^{−p_1²/σ²})`. -/
theorem section_9_semi_infinite_rod_axis {σ : ℝ} (hσ : 0 < σ) (γ t : ℝ) :
    cliffordSemiInfiniteRodCoefficient σ γ (t • standardBasisVector 0) =
      (2 / (σ ^ 2 * γ) * rexp (-t ^ 2 / σ ^ 2)) • euclideanCliffordGenerator 0 :=
  cliffordSemiInfiniteRodCoefficient_axis hσ γ t

/-- **[BDeSS03, §9]**, p. 22: "These coefficients have an extreme value at the origin." -/
theorem section_9_semi_infinite_rod_extreme {σ γ : ℝ} (hσ : 0 < σ) (hγ : 0 < γ) :
    IsMaxOn (fun t : ℝ => semiInfiniteRodCoefficient σ γ (t • EuclideanSpace.single 0 1) 0)
      univ 0 :=
  isMaxOn_semiInfiniteRodCoefficient_axis hσ hγ

/-- **[BDeSS03, §9]**, p. 22: "for `p_1 → −∞`, independently of `p_2` and `p_3`, the coefficients
vanish". -/
theorem section_9_semi_infinite_rod_atBot {σ : ℝ} (hσ : 0 < σ) (γ : ℝ) :
    Tendsto (semiInfiniteRodCoefficient σ γ)
      (comap (fun p : EuclideanSpace ℝ (Fin 3) => p 0) atBot) (𝓝 0) :=
  tendsto_semiInfiniteRodCoefficient_atBot hσ γ

/-- **[BDeSS03, §9]**, p. 22: "for `p_1 → +∞` they become perpendicular to the `x`-axis": they
approach the infinite rod's coefficients, uniformly in `(p_2, p_3)`. -/
theorem section_9_semi_infinite_rod_atTop {σ : ℝ} (hσ : 0 < σ) (γ : ℝ) :
    Tendsto (fun p => semiInfiniteRodCoefficient σ γ p - infiniteRodCoefficient σ γ p)
      (comap (fun p : EuclideanSpace ℝ (Fin 3) => p 0) atTop) (𝓝 0) :=
  tendsto_semiInfiniteRodCoefficient_sub_atTop hσ γ

/-- **[BDeSS03, §9]**, p. 22: the `e_1`-component vanishes for `p_1 → +∞`. -/
theorem section_9_semi_infinite_rod_atTop_e1 {σ : ℝ} (hσ : 0 < σ) (γ : ℝ) :
    Tendsto (fun p => semiInfiniteRodCoefficient σ γ p 0)
      (comap (fun p : EuclideanSpace ℝ (Fin 3) => p 0) atTop) (𝓝 0) :=
  tendsto_semiInfiniteRodCoefficient_apply_zero_atTop hσ γ

/-- **[BDeSS03, §9]**, p. 22: the finite rod `δ(y)δ(z)χ_{[−1,1]}(x)`. -/
theorem section_9_finite_rod {σ : ℝ} (hσ : 0 < σ) (γ : ℝ) (p : EuclideanPoint 3) :
    cliffordFiniteRodCoefficient σ γ p =
      (2 / (σ ^ 2 * γ) * rexp (-(p 1 ^ 2 + p 2 ^ 2) / σ ^ 2) *
          (rexp (-(1 + p 0) ^ 2 / σ ^ 2) - rexp (-(1 - p 0) ^ 2 / σ ^ 2))) •
          euclideanCliffordGenerator 0 -
        (2 * √π / (σ ^ 3 * γ) * (erf ((1 + p 0) / σ) - erf ((-1 + p 0) / σ)) *
          rexp (-p 1 ^ 2 / σ ^ 2) * rexp (-p 2 ^ 2 / σ ^ 2)) •
          (p 1 • euclideanCliffordGenerator 1 + p 2 • euclideanCliffordGenerator 2) :=
  cliffordFiniteRodCoefficient_eq hσ γ p

/-- **[BDeSS03, §9]**, p. 22: the finite rod's coefficients vanish for `p_1 → +∞`, independently
of `p_2` and `p_3`. -/
theorem section_9_finite_rod_atTop {σ : ℝ} (hσ : 0 < σ) (γ : ℝ) :
    Tendsto (finiteRodCoefficient σ γ)
      (comap (fun p : EuclideanSpace ℝ (Fin 3) => p 0) atTop) (𝓝 0) :=
  tendsto_finiteRodCoefficient_atTop hσ γ

/-- **[BDeSS03, §9]**, p. 22: the finite rod's coefficients vanish for `p_1 → −∞`, independently
of `p_2` and `p_3`. -/
theorem section_9_finite_rod_atBot {σ : ℝ} (hσ : 0 < σ) (γ : ℝ) :
    Tendsto (finiteRodCoefficient σ γ)
      (comap (fun p : EuclideanSpace ℝ (Fin 3) => p 0) atBot) (𝓝 0) :=
  tendsto_finiteRodCoefficient_atBot hσ γ

/-- **[BDeSS03, §9]**, p. 22:
`T_1^σ(p_1e_1) = e_1 2/(σ²γ_1) (e^{−(1+p_1)²/σ²} − e^{−(1−p_1)²/σ²})`. -/
theorem section_9_finite_rod_axis {σ : ℝ} (hσ : 0 < σ) (γ t : ℝ) :
    cliffordFiniteRodCoefficient σ γ (t • standardBasisVector 0) =
      (2 / (σ ^ 2 * γ) * (rexp (-(1 + t) ^ 2 / σ ^ 2) - rexp (-(1 - t) ^ 2 / σ ^ 2))) •
        euclideanCliffordGenerator 0 :=
  cliffordFiniteRodCoefficient_axis hσ γ t

/-- **[BDeSS03, §9]**, p. 22, as printed, **refuted**: "They achieve a maximum value for `p_1 = 1` and a
minimum value for `p_1 = −1`" — false for every `σ > 0`, `γ_1 > 0` (the value at `1` is
`2/(σ²γ_1)(e^{−4/σ²} − 1) < 0 <` the value at `−1`). -/
theorem section_9_finite_rod_extrema_printed {σ γ : ℝ} (hσ : 0 < σ) (hγ : 0 < γ) :
    ¬ (IsMaxOn (fun t : ℝ => finiteRodCoefficient σ γ (t • EuclideanSpace.single 0 1) 0) univ 1 ∧
      IsMinOn (fun t : ℝ => finiteRodCoefficient σ γ (t • EuclideanSpace.single 0 1) 0) univ
        (-1)) :=
  not_isMaxOn_isMinOn_finiteRodCoefficient_axis_printed hσ hγ

/-- **[BDeSS03, §9]**, p. 22, corrected: the maximum is at `p_1 = −(1 + s*)`, just left of `−1`,
and the minimum at `p_1 = 1 + s*`, `s* > 0` the root of `s e^{−s²/σ²} = (2+s) e^{−(2+s)²/σ²}`. -/
theorem section_9_finite_rod_extrema {σ γ : ℝ} (hσ : 0 < σ) (hγ : 0 < γ) {s : ℝ} (hs0 : 0 < s)
    (hs : s * rexp (-s ^ 2 / σ ^ 2) = (2 + s) * rexp (-(2 + s) ^ 2 / σ ^ 2)) :
    IsMaxOn (fun t : ℝ => finiteRodCoefficient σ γ (t • EuclideanSpace.single 0 1) 0) univ
        (-(1 + s)) ∧
      IsMinOn (fun t : ℝ => finiteRodCoefficient σ γ (t • EuclideanSpace.single 0 1) 0) univ
        (1 + s) :=
  isMaxOn_isMinOn_finiteRodCoefficient_axis hσ hγ hs0 hs

/-- **[BDeSS03, §9]**, p. 22, corrected: the root `s*` exists and is unique. -/
theorem section_9_finite_rod_root {σ : ℝ} (hσ : 0 < σ) :
    ∃! s, 0 < s ∧ s * rexp (-s ^ 2 / σ ^ 2) = (2 + s) * rexp (-(2 + s) ^ 2 / σ ^ 2) :=
  existsUnique_finiteRodRoot hσ

/-- **[BDeSS03, §9]**, p. 22, corrected: the maximum point tends to `−1` as `σ → 0⁺`. -/
theorem section_9_finite_rod_max_near {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ σ in 𝓝[>] (0 : ℝ), ∀ q, IsMaxOn (finiteRodProfile σ) univ q → |q + 1| < ε :=
  eventually_abs_add_one_lt_of_isMaxOn_finiteRodProfile hε

end

end CliffordAnalysis.BDeSS03
