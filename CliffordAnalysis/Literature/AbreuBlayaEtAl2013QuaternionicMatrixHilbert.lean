/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Quaternionic.QuaternionicMatrixCauchy
public import CliffordAnalysis.Quaternionic.QuaternionicMatrixHilbert

/-!
# [ABBDeSS13]: Matrix Cauchy and Hilbert transforms in Hermitian quaternionic Clifford analysis

R. Abreu Blaya, J. Bory Reyes, F. Brackx, H. De Schepper and F. Sommen, "Matrix Cauchy and Hilbert
transforms in Hermitian quaternionic Clifford analysis," *Complex Var. Elliptic Equ.* 58 (2013),
1057–1069, doi:10.1080/17476933.2011.626034. Read on the authors' version (PDF of 2011-09-15,
15 pp.), alongside the journal submission R1 of the same day, whose text is the same; the
docstrings cite the pages of the authors' version. §1, pp. 1–2: introduction. §2, pp. 2–7:
preliminaries recalled from [ABBDeSS12c]: Definition 1, (1), `Z_s`, `∂_{Z_s}`, Definition 2, `E_r`,
`𝓔_s`, Theorem 1, (2), Definition 3, (3), (4). §3, pp. 7–10: Theorem 2 (recalled), (5), Lemma 1,
(6), the circulant form of `C[G]`, (7)–(10). §4, pp. 10–13: Lemmas 2–3, Remark 1, Corollary 1,
(11), Theorem 3, Corollary 2, Theorem 4, the projections `P`, `Q`.

The setting is that of [ABBDeSS12c] (`Literature/AbreuBlayaEtAl2012QuaternionicCauchy.lean`):
`ℝ^{4n}` with the paper's `n` written `n + 1`, `ℍ_{4n} = ℝ_{0,4n} ⊗ ℍ` (`QAlg`) read on its four
parts; the structure matrices `M_r` (`quatStructure`), the twisted Cauchy integrals
`C_{r,s} g = qTwistCauchy D (M_r) (M_s) g`, the Hilbert transforms
`H_{r,s} g = 2 p.v. ∫ E_r n_s g = qTwistHilbert D (M_r) (M_s) g`, the densities
`−n_r n_s g` (`qTwistDensity`); `C[G]` (`qCauchyMat`) and its first column (`qCauchyCol`), `H[G]`
of (11) on first columns (`qHilbertCol`), `C^{0,α}(Γ)` (`QHolder`, and the module
`QHolderDensity` of `α`-Hölder densities extended by `0`), `H` on it (`qHilbertMatOp`),
`P = involutionPlus H`, `Q = involutionMinus H`.

The modules: `Hardy/HypersurfaceHolderInvolution.lean` (the Hilbert transform of Hölder
densities is an involution), `Quaternionic/TwistedCauchy.lean` (the twisted Cauchy integrals
`C_{M,N}`), `ClassicalAnalysis/Operator/CirculantQuaternionInvolution.lean` (circulant `4 × 4`
matrices over a quaternion unit), `Quaternionic/QuaternionicTransforms.lean` (`C_{r,s}`, `H_{r,s}`
on the parts), `Quaternionic/QuaternionicMatrixCauchy.lean` (`C[G]`) and
`Quaternionic/QuaternionicMatrixHilbert.lean` (`C[G]`, `H[G]` on Hölder densities, §4).

Where the formal statement departs from the paper:

* `Γ` is the boundary of a smooth domain `Γ⁺` (in place of a Liapunov surface; Remark 1 notes the
  role of the Hölder normal), `Ω⁻` its whole exterior; the paper's `Ω ∖ Γ` of p. 10 is read as
  `ℝ^{4n} ∖ Γ`; `𝓔(Z − V)` is evaluated at `X − Y`;
* a circulant matrix is its first column; `C[G] = circ(·)[G]` is the circulant matrix with first
  column `∑_c A_{a−c}[g_c]`;
* limits are taken in the coordinates of the four parts; the principal values of Lemma 2 are the
  subtracted integrals, their convergence as `ε → 0` proved (`lemma_2_pv`);
* `C^{0,α}(Γ)` is the class of densities whose parts are `α`-Hölder on `Γ`; the norms `‖G‖_α`,
  `‖G‖_p` of p. 7 only name the classes and are not stated (with the paper's `|λ| = [λλ†]₀`, a
  squared norm, the condition `‖G‖_α < ∞` would describe exponent `α/2`); "`H` is a bounded linear
  operator on `C^{0,α}`" is additivity, homogeneity and Privalov's estimate (a column with parts
  `α`-Hölder with constant `L` and bounded by `M` goes to one with constant and bound `C(M + L)`);
* Lemma 1 and the circulant form of `C[G]` are stated for densities continuous on `Γ`, Lemmas 2–3,
  Theorem 3 and Corollaries 1–2 for `α`-Hölder densities, `0 < α ≤ 1`, Theorem 4 and the projections
  for `0 < α < 1`; Corollary 1 is proved from (8) and (9) alone;
* the recalled preliminaries are stated as in [ABBDeSS12c]'s key: (3), (4) and the factorization
  of `Δ` in any quaternionic Dirac–Weyl system, distributions as pairings with `C¹` test functions;
* not stated: §1, the involutions of `ℍ` (stated in [ABBDeSS12c]'s key), the remark of p. 7 that
  `Q`-Hermitean monogenicity of `G` does not imply q-Hermitean monogenicity of its entries (no
  witness is printed), Remark 1 (a comment).

This file is [ABBDeSS13]'s reference key: `references.md` points here and records how the paper
was read.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology

open ClassicalAnalysis

open scoped TensorProduct NNReal Quaternion

open Classical

namespace CliffordAnalysis.ABBDeSS13

variable {n : ℕ}

local notation "𝔸" => EuclideanCliffordAlgebra (4 * n + 4)
local notation "ℍ𝔸" => QAlg (4 * n + 4)
local notation "𝔼" => EuclideanPoint (4 * n + 4)
local notation "𝔼₂" => EuclideanSpace ℝ (Fin (4 * n + 4))
local notation "𝔢" => euclideanSpaceEquiv (4 * n + 4)
local notation "𝐌" => quatStructure n

/-! ## §2: Preliminaries ([ABBDeSS13, §2], pp. 2–7) -/

/-- **[ABBDeSS13, p. 3]**: `[λ λ†]₀ = ∑_A |λ_A|²`. -/
theorem display_p3_norm (x : ℍ𝔸) :
    qScalar (x * qDagger x) = ∑ A, Quaternion.normSq (qCoeff A x) :=
  qScalar_mul_qDagger x

/-- **[ABBDeSS13, Definition 1], p. 3**: the quaternionic Witt basis,
`f_l = e_{4l−3} − i e_{4l−2} − j e_{4l−1} − k e_{4l}`. -/
theorem definition_1 (l : Fin (n + 1)) :
    wittF 0 l = qe l 0 ⊗ₜ 1 - qu 1 * (qe l 1 ⊗ₜ 1) - qu 2 * (qe l 2 ⊗ₜ 1) - qu 3 * (qe l 3 ⊗ₜ 1) :=
  wittF_zero l

/-- **[ABBDeSS13, (1)], p. 4**: `X_r² = −|X|²` and `{X_r, X_s} = 0` for `r ≠ s`. -/
theorem eq_1 {r s : Fin 4} (h : r ≠ s) (x : 𝔼) :
    twistVec (𝐌 r) x * twistVec (𝐌 r) x = algebraMap ℝ 𝔸 (-euclideanNormSq x) ∧
      twistVec (𝐌 r) x * twistVec (𝐌 s) x + twistVec (𝐌 s) x * twistVec (𝐌 r) x = 0 :=
  ⟨twistVec_mul_self (quatStructure_transpose_mul_self n r) x,
    twistVec_anticomm (quatStructure_transpose_mul_add n h) x⟩

/-- **[ABBDeSS13, p. 4]**: `∂_{X_r}² = −Δ` and `{∂_{X_r}, ∂_{X_s}} = 0` for `r ≠ s`. -/
theorem display_p4_dirac {R : Type*} [Ring R] [Algebra ℝ R]
    (S : QuaternionicDiracWeylSystem R (4 * n + 4)) {r s : Fin 4} (h : r ≠ s) :
    S.hDX r * S.hDX r = -S.laplacian ∧ S.hDX r * S.hDX s + S.hDX s * S.hDX r = 0 :=
  ⟨S.hDX_sq r, S.hDX_anticomm h⟩

/-- **[ABBDeSS13, p. 4]**: `Z_s = ∑_l f_l^s (x_{4l−3} ± i x_{4l−2} ± j x_{4l−1} ± k x_{4l})`. -/
theorem display_p4_Z (s : Fin 4) (x : 𝔼) :
    qZ s x = ∑ l, wittF s l *
      ((1 : 𝔸) ⊗ₜ ∑ t, ((qSign s t : ℝ) * x (quatIndex n (l, t))) • qb t) :=
  qZ_eq_sum_wittF s x

/-- **[ABBDeSS13, p. 5]**: `∑_s Z_s Z_s† = ∑_s Z_s† Z_s = 16 |X|²`. -/
theorem display_p5_ZZdagger (x : 𝔼) :
    ∑ s, qZ s x * qZDagger s x = ((16 * euclideanNormSq x) • (1 : 𝔸)) ⊗ₜ (1 : ℍ[ℝ]) ∧
      ∑ s, qZDagger s x * qZ s x = ((16 * euclideanNormSq x) • (1 : 𝔸)) ⊗ₜ (1 : ℍ[ℝ]) :=
  ⟨sum_qZ_mul_qZDagger x, sum_qZDagger_mul_qZ x⟩

/-- **[ABBDeSS13, p. 5]**: `Δ = 16 ∑_s ∂_{Z_s} ∂_{Z_s}† = 16 ∑_s ∂_{Z_s}† ∂_{Z_s}`. -/
theorem display_p5_laplacian {R : Type*} [Ring R] [Algebra ℝ R]
    (S : QuaternionicDiracWeylSystem R (4 * n + 4)) :
    (16 : ℝ) • ∑ s, S.hDZ s * S.hDZDagger s = S.laplacian ∧
      (16 : ℝ) • ∑ s, S.hDZDagger s * S.hDZ s = S.laplacian :=
  ⟨S.sum_hDZ_mul_hDZDagger, S.sum_hDZDagger_mul_hDZ⟩

/-- **[ABBDeSS13, Definition 2], p. 5**: the systems `∂_{Z_s} f = 0` and `∂_{X_r} f = 0` are
equivalent. -/
theorem definition_2 {g : 𝔼 → ℍ𝔸} {x : 𝔼} : IsQHMonogenicAt g x ↔ ∀ r, qDiracX r g x = 0 :=
  isQHMonogenicAt_iff

/-- **[ABBDeSS13, p. 5]**: a q-Hermitean monogenic function is monogenic and harmonic. -/
theorem definition_2_harmonic {g : 𝔼 → ℍ𝔸} {Ω : Set 𝔼} (hΩ : IsOpen Ω) (hg : QC1 g Ω)
    (hmon : ∀ x ∈ Ω, IsQHMonogenicAt g x) (w : Fin 4) :
    SmoothMonogenicOnNhd (fun y => qPart w (g y)) Ω ∧
      InnerProductSpace.HarmonicOnNhd (cliffordCoordinatesL2 fun y => qPart w (g y))
        ((euclideanSpaceEquiv (4 * n + 4)) ⁻¹' Ω) :=
  isQHMonogenic_parts_harmonic hΩ hg hmon w

/-- **[ABBDeSS13, p. 5]**: `∂_{X_r} E_r = δ`: `−∫ (∂_{X_r} φ) E_r = φ(0)` for a test function. -/
theorem display_p5_delta (r : Fin 4) {φ : 𝔼 → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hcs : HasCompactSupport φ) :
    -∫ x, euclideanCliffordCoordinateEquiv (4 * n + 4)
        (twistDirac (𝐌 r) (fun y => φ y • (1 : 𝔸)) x * twistFund (𝐌 r) x) =
      euclideanCliffordCoordinateEquiv (4 * n + 4) (φ 0 • (1 : 𝔸)) :=
  integral_twistDirac_mul_twistFund_self (quatStructure_transpose_mul_self n r) hφ hcs

/-- **[ABBDeSS13, p. 5]**: `𝓔_s(Z) = Z_s† / (a_{4n} |Z|^{4n})`. -/
theorem display_p5_kernel (s : Fin 4) (x : 𝔼) :
    qKernel s x = ((sphereArea (4 * n + 4))⁻¹ * (euclideanNorm x ^ (4 * n + 4))⁻¹) •
      qZDagger s x :=
  qKernel_eq_qZDagger s x

/-- **[ABBDeSS13, Theorem 1], p. 6**: `𝒟ᵀ𝓔 = 𝓔𝒟ᵀ = δ`, on test functions:
`∑_c ⟨∂_{Z_{c−a}} 𝓔_{c−b}, φ⟩ = ∑_c ⟨𝓔_{a−c} ∂_{Z_{b−c}}, φ⟩ = δ_{ab} φ(0)`. -/
theorem theorem_1 {φ : 𝔼 → ℝ} (hφ : ContDiff ℝ 1 φ) (hcs : HasCompactSupport φ) (a b : Fin 4) :
    ∑ c, -qInt volume (fun x => qDiracZ (c - a) (fun y => φ y • (1 : ℍ𝔸)) x * qKernel (c - b) x) =
        (if a = b then φ 0 • (1 : ℍ𝔸) else 0) ∧
      ∑ c, -qInt volume (fun x => qKernel (a - c) x *
        qRightDiracZ (b - c) (fun y => φ y • (1 : ℍ𝔸)) x) = if a = b then φ 0 • (1 : ℍ𝔸) else 0 :=
  ⟨sum_pairing_qDiracZ_qKernel hφ hcs a b, sum_pairing_qKernel_qRightDiracZ hφ hcs a b⟩

/-- **[ABBDeSS13, (2)], p. 6**: `G = circ(g₀, g₁, g₂, g₃)`, the entry `(a, b)` being `g_{a−b}`. -/
theorem eq_2 {β : Type*} (g : Fin 4 → β) (a b : Fin 4) : circ4 g a b = g (a - b) :=
  rfl

/-- **[ABBDeSS13, Definition 3 and (3)], p. 7**: `𝒟ᵀG = O` iff the printed system
`∑_c ∂_{Z_{c−a}} g_c = 0`, `a = 0, …, 3`, holds. -/
theorem definition_3 {g : Fin 4 → 𝔼 → ℍ𝔸} {x : 𝔼} :
    IsQMonogenicAt g x ↔ ∀ a, ∑ c, qDiracZ (c - a) (g c) x = 0 :=
  isQMonogenicAt_iff_column

/-- **[ABBDeSS13, (4)], p. 7**: `G₀` is Q-Hermitean monogenic iff `g` is q-Hermitean
monogenic. -/
theorem eq_4 {g : 𝔼 → ℍ𝔸} {x : 𝔼} : IsQMonogenicAt (diagG g) x ↔ IsQHMonogenicAt g x :=
  isQMonogenicAt_diagG_iff

/-! ## §3: The Q-Hermitean Cauchy transform ([ABBDeSS13, §3], pp. 7–10) -/

/-- **[ABBDeSS13, Theorem 2], p. 8 (recalled from [ABBDeSS12c])**: for `G` of class `C¹` and
Q-Hermitean monogenic in `Γ⁺`, `∫_{∂Γ} 𝓔(Z − V) 𝒩ᵀ(Z) G(X) dS(X)` is `G(Y)` in `Γ⁺`, `O` in
`Γ⁻`. -/
theorem theorem_2 (D : SmoothDomain (4 * n + 4)) {Y : 𝔼}
    (hY : Y ∈ domainInner D ∨ Y ∈ domainOuter D) {U : Set 𝔼} (hU : IsOpen U)
    (hsub : closure (domainInner D) ⊆ U) {g : Fin 4 → 𝔼 → ℍ𝔸} (hg : ∀ c, QC1 (g c) U)
    (hmon : ∀ x ∈ domainInner D, IsQMonogenicAt g x) :
    qIntMat D.surfaceMeasure (fun ζ => circ4 (fun s => qKernel s (𝔢 ζ - Y)) *
        (circ4 (fun s => qNormalZ D s ζ)).transpose * circ4 (fun c => g c (𝔢 ζ))) =
      if Y ∈ domainInner D then circ4 (fun c => g c Y) else 0 :=
  qCauchy_matrix D hY hU hsub hg hmon

/-- **[ABBDeSS13, (5) and p. 9]**: the Q-Hermitean Cauchy transform `C[G]` of a continuous
circulant `G` is Q-Hermitean monogenic in `ℝ^{4n} ∖ Γ` and vanishes at infinity. -/
theorem eq_5 {D : SmoothDomain (4 * n + 4)} {G : Fin 4 → 𝔼₂ → ℍ𝔸} (hG : ∀ c, QCont D (G c))
    {Y : 𝔼} (hY : Y ∉ domainBoundary D) (a : Fin 4) :
    qCauchyMat D G Y = circ4 (fun a => qCauchyCol D G a Y) ∧ IsQMonogenicAt (qCauchyCol D G) Y ∧
      Tendsto (fun Y => qCoord (qCauchyCol D G a Y)) (cocompact 𝔼) (𝓝 0) :=
  ⟨qCauchyMat_eq hG hY, isQMonogenicAt_qCauchyCol hG hY, tendsto_qCauchyCol_cocompact hG a⟩

/-- **[ABBDeSS13, (6)], p. 9**: `C_{r,s} g(Y) = ∫_Γ E_r(X − Y) n_s(X) g(X) dS(X)`. -/
theorem eq_6 (D : SmoothDomain (4 * n + 4)) (r s : Fin 4) (g : 𝔼₂ → ℍ𝔸) (Y : 𝔼) :
    qTwistCauchy D (𝐌 r) (𝐌 s) g Y =
      qInt D.surfaceMeasure (fun ζ => qE r (𝔢 ζ - Y) * qNormal D s ζ * g ζ) :=
  qTwistCauchy_eq_qInt r s g Y

/-- **[ABBDeSS13, Lemma 1], p. 9**: in `ℝ^{4n} ∖ Γ`, (i) `∂_{Y_r} C_{r,s} g = 0` and
(ii) `∂_{Y_r} C_{s,t} g + ∂_{Y_s} C_{r,t} g = 0`. -/
theorem lemma_1 {D : SmoothDomain (4 * n + 4)} {g : 𝔼₂ → ℍ𝔸} (hg : QCont D g) {Y : 𝔼}
    (hY : Y ∉ domainBoundary D) (r s t : Fin 4) :
    qDiracX r (qTwistCauchy D (𝐌 r) (𝐌 s) g) Y = 0 ∧
      qDiracX r (qTwistCauchy D (𝐌 s) (𝐌 t) g) Y +
        qDiracX s (qTwistCauchy D (𝐌 r) (𝐌 t) g) Y = 0 :=
  ⟨qDiracX_qTwistCauchy_self r s hg hY, qDiracX_qTwistCauchy_add r s t hg hY⟩

/-- **[ABBDeSS13, p. 9]**: `C[G] = ¼ circ(C₀₀ + C₁₁ + C₂₂ + C₃₃, C₀₀ − C₂₂ + j(C₁₃ + C₃₁),
C₀₀ − C₁₁ + C₂₂ − C₃₃, C₀₀ − C₂₂ − j(C₁₃ + C₃₁))[G]`, and for `G₀` the same column applied to
`g`. -/
theorem display_p9_circ {D : SmoothDomain (4 * n + 4)} {Y : 𝔼} (hY : Y ∉ domainBoundary D)
    {G : Fin 4 → 𝔼₂ → ℍ𝔸} (hG : ∀ c, QCont D (G c)) {g : 𝔼₂ → ℍ𝔸} (hg : QCont D g) :
    qCauchyMat D G Y = circ4 (fun a => ∑ c, qComb (fun r s => qTwistCauchy D (𝐌 r) (𝐌 s) (G c) Y)
      (a - c)) ∧
      qCauchyMat D (fun c => if c = 0 then g else 0) Y = circ4 (fun a => qCauchyCoeff D a g Y) :=
  ⟨qCauchyMat_eq hG hY, qCauchyMat_diag hg hY⟩

/-- **[ABBDeSS13, (7)–(9)], p. 10**: `C[G₀]` is diagonal iff `C₀₀ g = C₂₂ g`,
`C₁₃ g = −C₃₁ g` and `2 C₀₀ g = C₁₁ g + C₃₃ g`. -/
theorem eq_7_8_9 (D : SmoothDomain (4 * n + 4)) (g : 𝔼₂ → ℍ𝔸) (Y : 𝔼) :
    (qCauchyCol D (fun c => if c = 0 then g else 0) 1 Y = 0 ∧
      qCauchyCol D (fun c => if c = 0 then g else 0) 2 Y = 0 ∧
      qCauchyCol D (fun c => if c = 0 then g else 0) 3 Y = 0) ↔
    (qTwistCauchy D (𝐌 0) (𝐌 0) g Y = qTwistCauchy D (𝐌 2) (𝐌 2) g Y ∧
      qTwistCauchy D (𝐌 1) (𝐌 3) g Y = -qTwistCauchy D (𝐌 3) (𝐌 1) g Y ∧
      (2 : ℝ) • qTwistCauchy D (𝐌 0) (𝐌 0) g Y =
        qTwistCauchy D (𝐌 1) (𝐌 1) g Y + qTwistCauchy D (𝐌 3) (𝐌 3) g Y) :=
  qCauchyCol_diag_eq_zero_iff g Y

/-- **[ABBDeSS13, (10)], p. 10**: under (7)–(9), `C[G₀] = circ(C₂₂ g) = circ(C₀₀ g) =
½ circ(C₁₁ g + C₃₃ g)`. -/
theorem eq_10 {D : SmoothDomain (4 * n + 4)} {g : 𝔼₂ → ℍ𝔸} {Y : 𝔼}
    (h7 : qTwistCauchy D (𝐌 0) (𝐌 0) g Y = qTwistCauchy D (𝐌 2) (𝐌 2) g Y)
    (h9 : (2 : ℝ) • qTwistCauchy D (𝐌 0) (𝐌 0) g Y =
      qTwistCauchy D (𝐌 1) (𝐌 1) g Y + qTwistCauchy D (𝐌 3) (𝐌 3) g Y) :
    qCauchyCol D (fun c => if c = 0 then g else 0) 0 Y = qTwistCauchy D (𝐌 2) (𝐌 2) g Y ∧
      qCauchyCol D (fun c => if c = 0 then g else 0) 0 Y = qTwistCauchy D (𝐌 0) (𝐌 0) g Y ∧
      qCauchyCol D (fun c => if c = 0 then g else 0) 0 Y = (1 / 2 : ℝ) •
        (qTwistCauchy D (𝐌 1) (𝐌 1) g Y + qTwistCauchy D (𝐌 3) (𝐌 3) g Y) :=
  qCauchyCol_diag_zero_eq h7 h9

/-- **[ABBDeSS13, p. 10]**: under (7)–(9) in `ℝ^{4n} ∖ Γ`, `C₀₀ g` is q-Hermitean monogenic there,
through `∂_{Y₁} C₀₀ g = ½ ∂_{Y₁} C₃₃ g = −½ ∂_{Y₃} C₁₃ g = ½ ∂_{Y₃} C₃₁ g = 0` and
`∂_{Y₃} C₀₀ g = ∂_{Y₃} C₁₁ g = 0`. -/
theorem display_p10 {D : SmoothDomain (4 * n + 4)} {g : 𝔼₂ → ℍ𝔸} (hg : QCont D g)
    (h7 : ∀ Y ∉ domainBoundary D, qTwistCauchy D (𝐌 0) (𝐌 0) g Y = qTwistCauchy D (𝐌 2) (𝐌 2) g Y)
    (h8 : ∀ Y ∉ domainBoundary D,
      qTwistCauchy D (𝐌 1) (𝐌 3) g Y = -qTwistCauchy D (𝐌 3) (𝐌 1) g Y)
    (h9 : ∀ Y ∉ domainBoundary D, (2 : ℝ) • qTwistCauchy D (𝐌 0) (𝐌 0) g Y =
      qTwistCauchy D (𝐌 1) (𝐌 1) g Y + qTwistCauchy D (𝐌 3) (𝐌 3) g Y)
    {Y : 𝔼} (hY : Y ∉ domainBoundary D) :
    IsQHMonogenicAt (qTwistCauchy D (𝐌 0) (𝐌 0) g) Y ∧
      qDiracX 3 (qTwistCauchy D (𝐌 1) (𝐌 1) g) Y = 0 :=
  have ⟨_, _, _, _, _, h, _⟩ := qDiracX_qTwistCauchy_of_diag hg h7 h8 h9 hY
  ⟨isQHMonogenicAt_qTwistCauchy_zero_zero hg h7 h8 h9 hY, h⟩

/-! ## §4: The Q-Hermitean Hilbert transform ([ABBDeSS13, §4], pp. 10–13) -/

/-- **[ABBDeSS13, Lemma 2], p. 11, the principal value**: for `α`-Hölder `g`,
`2 ∫_{|X − U| > ε} E_r(X − U) n_s(X) g(X) dS(X) → H_{r,s} g(U)` as `ε → 0`. -/
theorem lemma_2_pv {D : SmoothDomain (4 * n + 4)} {ν : ℝ≥0} (hν : 0 < ν) (hν1 : ν ≤ 1)
    (r s : Fin 4) {g : 𝔼₂ → ℍ𝔸} (hg : QHolder D ν g) {ξ : 𝔼₂} (hξ : ξ ∈ D.boundary) :
    Tendsto (fun ε => (2 : ℝ) • qCoord (qTwistCauchyTrunc D (𝐌 r) (𝐌 s) g ξ ε)) (𝓝[>] 0)
      (𝓝 (qCoord (qTwistHilbert D (𝐌 r) (𝐌 s) g ξ))) :=
  tendsto_two_smul_qTwistCauchyTrunc (quatSpin_spec r) (quatStructure_transpose_mul_self n r) hν
    hν1 (𝐌 s) hg hξ

/-- **[ABBDeSS13, Lemma 2], p. 11**: for `α`-Hölder `g`, `C^±_{r,s} g(U) =
p.v.∫ E_r(X − U) n_s g dS ∓ ½ n_r n_s g(U)`; here `qTwistDensity = −n_r n_s g`. -/
theorem lemma_2 {D : SmoothDomain (4 * n + 4)} {ν : ℝ≥0} (hν : 0 < ν) (hν1 : ν ≤ 1)
    (r s : Fin 4) {g : 𝔼₂ → ℍ𝔸} (hg : QHolder D ν g) {ξ : 𝔼₂} (hξ : ξ ∈ D.boundary) :
    Tendsto (fun Y => qCoord (qTwistCauchy D (𝐌 r) (𝐌 s) g Y)) (𝓝[domainInner D] (𝔢 ξ))
      (𝓝 (qCoord ((2 : ℝ)⁻¹ • qTwistDensity D (𝐌 r) (𝐌 s) g ξ +
        (2 : ℝ)⁻¹ • qTwistHilbert D (𝐌 r) (𝐌 s) g ξ))) ∧
    Tendsto (fun Y => qCoord (qTwistCauchy D (𝐌 r) (𝐌 s) g Y)) (𝓝[domainOuter D] (𝔢 ξ))
      (𝓝 (qCoord (-((2 : ℝ)⁻¹ • qTwistDensity D (𝐌 r) (𝐌 s) g ξ) +
        (2 : ℝ)⁻¹ • qTwistHilbert D (𝐌 r) (𝐌 s) g ξ))) :=
  ⟨tendsto_qTwistCauchy_domainInner (quatSpin_spec r) (quatStructure_transpose_mul_self n r) hν
    hν1 (𝐌 s) hg hξ, tendsto_qTwistCauchy_domainOuter (quatSpin_spec r)
      (quatStructure_transpose_mul_self n r) hν hν1 (𝐌 s) hg hξ⟩

/-- **[ABBDeSS13, Lemma 3], p. 11**: `(C_{r,s} + C_{s,r})^± g(U) =
p.v.∫ (E_r n_s + E_s n_r) g dS ± δ_{rs} g(U)`. -/
theorem lemma_3 {D : SmoothDomain (4 * n + 4)} {ν : ℝ≥0} (hν : 0 < ν) (hν1 : ν ≤ 1)
    (r s : Fin 4) {g : 𝔼₂ → ℍ𝔸} (hg : QHolder D ν g) {ξ : 𝔼₂} (hξ : ξ ∈ D.boundary) :
    Tendsto (fun Y => qCoord (qTwistCauchy D (𝐌 r) (𝐌 s) g Y + qTwistCauchy D (𝐌 s) (𝐌 r) g Y))
      (𝓝[domainInner D] (𝔢 ξ)) (𝓝 (qCoord ((2 : ℝ)⁻¹ • (qTwistHilbert D (𝐌 r) (𝐌 s) g ξ +
        qTwistHilbert D (𝐌 s) (𝐌 r) g ξ) + if r = s then g ξ else 0))) ∧
    Tendsto (fun Y => qCoord (qTwistCauchy D (𝐌 r) (𝐌 s) g Y + qTwistCauchy D (𝐌 s) (𝐌 r) g Y))
      (𝓝[domainOuter D] (𝔢 ξ)) (𝓝 (qCoord ((2 : ℝ)⁻¹ • (qTwistHilbert D (𝐌 r) (𝐌 s) g ξ +
        qTwistHilbert D (𝐌 s) (𝐌 r) g ξ) - if r = s then g ξ else 0))) :=
  ⟨tendsto_qTwistCauchy_add_domainInner hν hν1 r s hg hξ,
    tendsto_qTwistCauchy_add_domainOuter hν hν1 r s hg hξ⟩

/-- **[ABBDeSS13, Corollary 1], p. 12**: under (8)–(9) in `ℝ^{4n} ∖ Γ`, for `α`-Hölder `g`,
`C₀₀ g = C₁₁ g = C₃₃ g` in `ℝ^{4n} ∖ Γ` (with (7) and (10) the paper's `C[G₀] = circ(C_{r,r} g)`). -/
theorem corollary_1 {D : SmoothDomain (4 * n + 4)} {ν : ℝ≥0} (hν : 0 < ν) (hν1 : ν ≤ 1)
    {g : 𝔼₂ → ℍ𝔸} (hg : QHolder D ν g)
    (h8 : ∀ Y ∉ domainBoundary D,
      qTwistCauchy D (𝐌 1) (𝐌 3) g Y = -qTwistCauchy D (𝐌 3) (𝐌 1) g Y)
    (h9 : ∀ Y ∉ domainBoundary D, (2 : ℝ) • qTwistCauchy D (𝐌 0) (𝐌 0) g Y =
      qTwistCauchy D (𝐌 1) (𝐌 1) g Y + qTwistCauchy D (𝐌 3) (𝐌 3) g Y) :
    (∀ Y ∉ domainBoundary D, qTwistCauchy D (𝐌 0) (𝐌 0) g Y = qTwistCauchy D (𝐌 1) (𝐌 1) g Y) ∧
      ∀ Y ∉ domainBoundary D, qTwistCauchy D (𝐌 0) (𝐌 0) g Y = qTwistCauchy D (𝐌 3) (𝐌 3) g Y :=
  qTwistCauchy_eq_of_diag hν hν1 hg h8 h9

/-- **[ABBDeSS13, (11)], p. 12**: `H[G] = ¼ circ(H₀₀ + H₁₁ + H₂₂ + H₃₃, H₀₀ − H₂₂ + j(H₁₃ + H₃₁),
H₀₀ − H₁₁ + H₂₂ − H₃₃, H₀₀ − H₂₂ − j(H₁₃ + H₃₁))[G]`, on first columns. -/
theorem eq_11 (D : SmoothDomain (4 * n + 4)) (G : Fin 4 → 𝔼₂ → ℍ𝔸) (a : Fin 4) (ξ : 𝔼₂) :
    qHilbertCol D G a ξ =
      ∑ c, qComb (fun r s => qTwistHilbert D (𝐌 r) (𝐌 s) (G c) ξ) (a - c) :=
  rfl

/-- **[ABBDeSS13, Theorem 3], p. 12**: for `G ∈ C^{0,α}(Γ)`, `0 < α ≤ 1`,
`C^±[G](U) = ½(H[G](U) ± G(U))`. -/
theorem theorem_3 {D : SmoothDomain (4 * n + 4)} {ν : ℝ≥0} (hν : 0 < ν) (hν1 : ν ≤ 1)
    {G : Fin 4 → 𝔼₂ → ℍ𝔸} (hG : ∀ c, QHolder D ν (G c)) (a : Fin 4) {ξ : 𝔼₂}
    (hξ : ξ ∈ D.boundary) :
    Tendsto (fun Y => qCoord (qCauchyCol D G a Y)) (𝓝[domainInner D] (𝔢 ξ))
      (𝓝 (qCoord ((2 : ℝ)⁻¹ • (qHilbertCol D G a ξ + G a ξ)))) ∧
    Tendsto (fun Y => qCoord (qCauchyCol D G a Y)) (𝓝[domainOuter D] (𝔢 ξ))
      (𝓝 (qCoord ((2 : ℝ)⁻¹ • (qHilbertCol D G a ξ - G a ξ)))) :=
  ⟨tendsto_qCauchyCol_domainInner hν hν1 hG a hξ, tendsto_qCauchyCol_domainOuter hν hν1 hG a hξ⟩

/-- **[ABBDeSS13, Corollary 2], p. 12**: for `g ∈ C^{0,α}(Γ)`, `C^±[G₀] = ½(H[G₀] ± G₀)`. -/
theorem corollary_2 {D : SmoothDomain (4 * n + 4)} {ν : ℝ≥0} (hν : 0 < ν) (hν1 : ν ≤ 1)
    {g : 𝔼₂ → ℍ𝔸} (hg : QHolder D ν g) (a : Fin 4) {ξ : 𝔼₂} (hξ : ξ ∈ D.boundary) :
    Tendsto (fun Y => qCoord (qCauchyCol D ![g, 0, 0, 0] a Y)) (𝓝[domainInner D] (𝔢 ξ))
      (𝓝 (qCoord ((2 : ℝ)⁻¹ • (qHilbertCol D ![g, 0, 0, 0] a ξ + ![g, 0, 0, 0] a ξ)))) ∧
    Tendsto (fun Y => qCoord (qCauchyCol D ![g, 0, 0, 0] a Y)) (𝓝[domainOuter D] (𝔢 ξ))
      (𝓝 (qCoord ((2 : ℝ)⁻¹ • (qHilbertCol D ![g, 0, 0, 0] a ξ - ![g, 0, 0, 0] a ξ)))) :=
  ⟨tendsto_qCauchyCol_diag_domainInner hν hν1 hg a hξ,
    tendsto_qCauchyCol_diag_domainOuter hν hν1 hg a hξ⟩

/-- **[ABBDeSS13, Theorem 4 (i)], p. 13**: `H` is linear on `C^{0,α}(Γ)` and bounded,
`0 < α < 1` (Privalov's estimate on the parts). -/
theorem theorem_4_i {D : SmoothDomain (4 * n + 4)} {ν : ℝ≥0} (hν : 0 < ν) (hν1 : ν < 1) :
    (∀ {G G' : Fin 4 → 𝔼₂ → ℍ𝔸}, (∀ c, QHolder D ν (G c)) → (∀ c, QHolder D ν (G' c)) →
      ∀ a, ∀ ξ ∈ D.boundary, qHilbertCol D (G + G') a ξ = qHilbertCol D G a ξ +
        qHilbertCol D G' a ξ) ∧
    (∀ (c : ℝ) (G : Fin 4 → 𝔼₂ → ℍ𝔸) a ξ, qHilbertCol D (c • G) a ξ = c • qHilbertCol D G a ξ) ∧
    ∃ C : ℝ≥0, ∀ (G : Fin 4 → 𝔼₂ → ℍ𝔸) (L : ℝ≥0) (M : ℝ), 0 ≤ M →
      (∀ c w, HolderOnWith L ν
        (fun ζ => euclideanCliffordCoordinateEquiv _ (qPart w (G c ζ))) D.boundary) →
      (∀ c w, ∀ ζ ∈ D.boundary, ‖euclideanCliffordCoordinateEquiv _ (qPart w (G c ζ))‖ ≤ M) →
      ∀ a w, HolderOnWith (C * (M.toNNReal + L)) ν
          (fun ξ => euclideanCliffordCoordinateEquiv _ (qPart w (qHilbertCol D G a ξ)))
          D.boundary ∧
        ∀ ξ ∈ D.boundary,
          ‖euclideanCliffordCoordinateEquiv _ (qPart w (qHilbertCol D G a ξ))‖ ≤ C * (M + L) :=
  ⟨fun hG hG' a _ hξ => qHilbertCol_add hν hν1.le hG hG' a hξ, qHilbertCol_smul,
    exists_holderBound_qHilbertCol hν hν1⟩

/-- **[ABBDeSS13, Theorem 4 (ii)], p. 13**: `H² = I` on `C^{0,α}(Γ)`, `0 < α < 1`. -/
theorem theorem_4_ii {D : SmoothDomain (4 * n + 4)} {ν : ℝ≥0} (hν : 0 < ν) (hν1 : ν < 1)
    {G : Fin 4 → 𝔼₂ → ℍ𝔸} (hG : ∀ c, QHolder D ν (G c)) (a : Fin 4) {ξ : 𝔼₂}
    (hξ : ξ ∈ D.boundary) : qHilbertCol D (qHilbertCol D G) a ξ = G a ξ :=
  qHilbertCol_qHilbertCol hν hν1 hG a hξ

/-- **[ABBDeSS13, p. 13]**: `P = ½(I + H)`, `Q = ½(I − H)` satisfy `P + Q = I`, `P − Q = H`,
`P² = P`, `Q² = Q`, `PQ = QP = O`, and `C^{0,α}(Γ) = P C^{0,α}(Γ) ⊕ Q C^{0,α}(Γ)`. -/
theorem display_p13_projections (D : SmoothDomain (4 * n + 4)) {ν : ℝ≥0} (hν : 0 < ν)
    (hν1 : ν < 1) :
    (involutionPlus (qHilbertMatOp D hν hν1) + involutionMinus (qHilbertMatOp D hν hν1) = 1 ∧
      involutionPlus (qHilbertMatOp D hν hν1) - involutionMinus (qHilbertMatOp D hν hν1) =
        qHilbertMatOp D hν hν1 ∧
      involutionPlus (qHilbertMatOp D hν hν1) ∘ₗ involutionPlus (qHilbertMatOp D hν hν1) =
        involutionPlus (qHilbertMatOp D hν hν1) ∧
      involutionMinus (qHilbertMatOp D hν hν1) ∘ₗ involutionMinus (qHilbertMatOp D hν hν1) =
        involutionMinus (qHilbertMatOp D hν hν1) ∧
      involutionPlus (qHilbertMatOp D hν hν1) ∘ₗ involutionMinus (qHilbertMatOp D hν hν1) = 0 ∧
      involutionMinus (qHilbertMatOp D hν hν1) ∘ₗ involutionPlus (qHilbertMatOp D hν hν1) = 0) ∧
    IsCompl (LinearMap.range (involutionPlus (qHilbertMatOp D hν hν1)))
      (LinearMap.range (involutionMinus (qHilbertMatOp D hν hν1))) :=
  ⟨qHilbertMatOp_projections hν hν1, isCompl_range_involutionPlus_qHilbertMatOp hν hν1⟩

/-- **[ABBDeSS13, p. 13]**: `P G = ½(H[G] + G)` is the interior boundary value of `C[G]` and
`Q G = ½(G − H[G])` minus the exterior one (Theorem 3). -/
theorem display_p13_values {D : SmoothDomain (4 * n + 4)} {ν : ℝ≥0} (hν : 0 < ν) (hν1 : ν < 1)
    (G : Fin 4 → QHolderDensity D ν) (a : Fin 4) {ξ : 𝔼₂} (hξ : ξ ∈ D.boundary) :
    involutionPlus (qHilbertMatOp D hν hν1) G a ξ =
        (2 : ℝ)⁻¹ • (qHilbertCol D (fun c => G c) a ξ + G a ξ) ∧
      involutionMinus (qHilbertMatOp D hν hν1) G a ξ =
        (2 : ℝ)⁻¹ • (G a ξ - qHilbertCol D (fun c => G c) a ξ) :=
  ⟨involutionPlus_qHilbertMatOp_apply hν hν1 G a hξ,
    involutionMinus_qHilbertMatOp_apply hν hν1 G a hξ⟩

end CliffordAnalysis.ABBDeSS13
