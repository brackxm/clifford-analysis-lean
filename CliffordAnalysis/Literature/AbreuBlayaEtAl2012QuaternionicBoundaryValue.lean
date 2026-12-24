/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Quaternionic.QuaternionicBoundaryValue

/-!
# [ABBDeSS12d]: Boundary value problems for the quaternionic Hermitian system in `ℝ^{4n}`

R. Abreu Blaya, J. Bory Reyes, F. Brackx, H. De Schepper and F. Sommen, "Boundary value problems
for the quaternionic Hermitian system in `R^{4n}`," *Bound. Value Probl.* 2012:74 (2012),
doi:10.1186/1687-2770-2012-74. Read on the authors' preprint in the corpus (PDF of 2012-01-05,
15 pp.); the docstrings cite its pages. §1, pp. 1–2: introduction. §2, pp. 2–7: preliminaries
recalled from [ABBDeSS12c] and [ABBDeSS13]: the involutions of `ℍ`, Definition 1, `X_r`, `Z_s`,
`∂_{Z_s}`, Definition 2, `E_r`, `𝓔_s`, Theorem 1, (1), Definition 3, `G₀`, `𝒩`, Theorems 2–3,
(2), `C_{r,s}`, the circulant form of `C[G]` and of `C[G₀]`, (3), Theorem 4, `H[G]`, `H_{r,s}`,
Theorem 5, the right-hand transforms `[G]C`, `[G]H`, `g H_{r,s}`. §3, pp. 7–13: the jump problem
(4), its uniqueness and its solution `C[G]`, Theorems 6–7 with (5)–(6), Theorem 8 with (7),
Theorems 9–10 with (8)–(10), Theorems 11–12.

The setting is that of [ABBDeSS12c] and [ABBDeSS13]
(`Literature/AbreuBlayaEtAl2012QuaternionicCauchy.lean`,
`Literature/AbreuBlayaEtAl2013QuaternionicMatrixHilbert.lean`): `ℝ^{4n}` with the paper's `n`
written `n + 1`, `ℍ_{4n}` read on its four parts (`QAlg`), the structure matrices `M_r`
(`quatStructure`), `C_{r,s} g = qTwistCauchy D (M_r) (M_s) g`, `H_{r,s} g = qTwistHilbert …`,
`C[G]`, `H[G]` through their first columns (`qCauchyCol`, `qHilbertCol`). The right-hand objects
are those of `Quaternionic/QuaternionicRightTransforms.lean`: `g C_{r,s}` and `g H_{r,s}`
(`qRightTwistCauchy`, `qRightTwistHilbert`), `[G]C`, `[G]H` (`qRightCauchyMat`,
`qRightCauchyCol`, `qRightHilbertCol`), right q- and Q-Hermitean monogenicity
(`IsQHRightMonogenicAt`, `IsQRightMonogenicAt`).

The modules: `ClassicalAnalysis/DiracWeyl/QuaternionicCirculantModes.lean` (the circulant
system `𝒟ᵀG` in Fourier modes), `Quaternionic/QuaternionicRightTransforms.lean` (the right-hand
transforms) and `Quaternionic/QuaternionicBoundaryValue.lean` (§3).

Where the formal statement departs from the paper:

* `Γ` is the boundary of a smooth domain `Ω = Γ⁺` (in place of a Liapunov surface bounding a
  simply connected domain), `Ω⁻` its whole exterior; `𝓔(Z − V)` is evaluated at `X − Y`;
  a circulant matrix is its first column;
* `C^{0,α}(Γ)` is the class of densities whose parts are `α`-Hölder on `Γ` (`QHolder`),
  `C^{0,α}(Ω ∪ Γ)` that of functions whose parts are `α`-Hölder on `Ω ∪ Γ` (`QHolderOn`), read on
  `Γ` through their traces; `0 < α ≤ 1` throughout, `0 < α < 1` for Theorem 5;
* a solution of a jump problem (4)–(6) is `C¹` and (Q- or q-Hermitean) monogenic in
  `ℝ^{4n} ∖ Γ`, vanishes at infinity and has limits `Ψ^±` on `Γ` from `Ω^±` with
  `Ψ⁺ − Ψ⁻ = G` (`IsQJumpSolution`, `IsQHJumpSolution`, `IsQHRightJumpSolution`); a solution of a
  Dirichlet problem (7), (8), (10) is `C¹` and monogenic in `Ω` with the boundary values `G` as
  limits from `Ω` (`IsQDirichletSolution`, `IsQRightDirichletSolution`, `IsQHDirichletSolution`,
  `IsQHRightDirichletSolution`); limits are taken in the coordinates of the four parts;
* the conditions (ii)–(iii) of Theorems 6–7 are stated in `ℝ^{4n} ∖ Γ`, those of Theorems 9–10
  and 12 on `Γ`; Theorem 10 (iii) is read as `g H₀₀ = g H₁₁ = g H₂₂ = g H₃₃ = g`;
* the right column of `[G]H` is printed, p. 7, as `[G] circ(…, H₀₀ − H₂₂ + j(H₁₃ + H₃₁), …,
  H₀₀ − H₂₂ − j(H₁₃ + H₃₁))`; computed from `[G]C = ∫ G 𝒩ᵀ 𝓔` it is `[G] B` with
  `B₁ = ¼(H₀₀ − H₂₂ − (H₁₃ + H₃₁) j)`, `B₃ = ¼(H₀₀ − H₂₂ + (H₁₃ + H₃₁) j)`, `j` acting on the
  right of `g H_{r,s}` (`qRightComb`): the printed column with the unit moved to the right and the
  signs of `j` exchanged, i.e. the circulant read by rows; the formal statements use the
  computed column (`display_p7_right`);
* proofs that differ from the paper's: Theorem 6 (i) → (ii) goes through (iii) (each
  `C_{r,r} g` solves the jump problem for `∂_{X_r}`, and `C₁₃ g + C₃₁ g` is `∂_{X₁}`-monogenic
  without jump); the uniqueness of the matrix jump problem (p. 8, by "Painlevé and Liouville") is
  proved through the Fourier modes of `𝒟ᵀ`, each monogenic for a Fourier operator `∂_{P_m}`
  (`isQMonogenicAt_iff_qFourierMode`); Theorem 9 (ii) → (iii) also proves (3) in `Ω⁻`, where the
  paper's harmonic argument covers `Ω` only; Theorem 12 is proved from Theorems 9–10 and harmonic
  uniqueness instead of [2, Theorem 3.2] and Theorem 11 (with the computed right column,
  condition (ii) of Theorem 12 is not `H[G₀] = [G₀]H`);
* not stated: §1; the norms `‖G‖_α`, `‖G‖_p` of p. 4, which only name the classes; Theorem 5 (i)
  for `[G]H` (the involution and the boundary values of `[G]C` are stated).

This file is [ABBDeSS12d]'s reference key: `references.md` points here and records how the paper
was read.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology

open ClassicalAnalysis

open scoped TensorProduct NNReal Quaternion

open Classical

namespace CliffordAnalysis.ABBDeSS12d

variable {n : ℕ}

local notation "𝔸" => EuclideanCliffordAlgebra (4 * n + 4)
local notation "ℍ𝔸" => QAlg (4 * n + 4)
local notation "𝔼" => EuclideanPoint (4 * n + 4)
local notation "𝔼₂" => EuclideanSpace ℝ (Fin (4 * n + 4))
local notation "𝔢" => euclideanSpaceEquiv (4 * n + 4)
local notation "𝐌" => quatStructure n

/-! ## §2: Preliminaries ([ABBDeSS12d, §2], pp. 2–7) -/

/-- **[ABBDeSS12d, p. 2]**: under `ℍ ≅ ℝ_{0,2}`, the Clifford conjugation is the
`ℍ`-conjugation `q̄ = x₀ − ix₁ − jx₂ − kx₃`. -/
theorem display_p2_conjugation (q : ℍ[ℝ]) :
    cliffordQuaternionEquiv (cliffordConj (cliffordQuaternionEquiv.symm q)) = star q :=
  cliffordQuaternionEquiv_cliffordConj q

/-- **[ABBDeSS12d, p. 2]**: under `ℍ ≅ ℝ_{0,2}`, the main involution is
`q^γ = x₀ − ix₁ − jx₂ + kx₃`. -/
theorem display_p2_gamma (q : ℍ[ℝ]) :
    cliffordQuaternionEquiv (CliffordAlgebra.involute (cliffordQuaternionEquiv.symm q)) =
      (⟨q.re, -q.imI, -q.imJ, q.imK⟩ : ℍ[ℝ]) :=
  cliffordQuaternionEquiv_involute q

/-- **[ABBDeSS12d, Definition 1], p. 2**: the quaternionic Witt basis,
`f_l = e_{4l−3} − i e_{4l−2} − j e_{4l−1} − k e_{4l}`. -/
theorem definition_1 (l : Fin (n + 1)) :
    wittF 0 l = qe l 0 ⊗ₜ 1 - qu 1 * (qe l 1 ⊗ₜ 1) - qu 2 * (qe l 2 ⊗ₜ 1) - qu 3 * (qe l 3 ⊗ₜ 1) :=
  wittF_zero l

/-- **[ABBDeSS12d, p. 3]**: `X_r² = −|X|²` and `{X_r, X_s} = 0` for `r ≠ s`. -/
theorem display_p3_X {r s : Fin 4} (h : r ≠ s) (x : 𝔼) :
    twistVec (𝐌 r) x * twistVec (𝐌 r) x = algebraMap ℝ 𝔸 (-euclideanNormSq x) ∧
      twistVec (𝐌 r) x * twistVec (𝐌 s) x + twistVec (𝐌 s) x * twistVec (𝐌 r) x = 0 :=
  ⟨twistVec_mul_self (quatStructure_transpose_mul_self n r) x,
    twistVec_anticomm (quatStructure_transpose_mul_add n h) x⟩

/-- **[ABBDeSS12d, p. 3]**: `∂_{X_r}² = −Δ` and `{∂_{X_r}, ∂_{X_s}} = 0` for `r ≠ s`. -/
theorem display_p3_dirac {R : Type*} [Ring R] [Algebra ℝ R]
    (S : QuaternionicDiracWeylSystem R (4 * n + 4)) {r s : Fin 4} (h : r ≠ s) :
    S.hDX r * S.hDX r = -S.laplacian ∧ S.hDX r * S.hDX s + S.hDX s * S.hDX r = 0 :=
  ⟨S.hDX_sq r, S.hDX_anticomm h⟩

/-- **[ABBDeSS12d, p. 3]**: `∑_s Z_s Z_s† = 16 |X|²`. -/
theorem display_p3_Z (x : 𝔼) :
    ∑ s, qZ s x * qZDagger s x = ((16 * euclideanNormSq x) • (1 : 𝔸)) ⊗ₜ (1 : ℍ[ℝ]) :=
  sum_qZ_mul_qZDagger x

/-- **[ABBDeSS12d, p. 3]**: `Δ = 16 ∑_s ∂_{Z_s} ∂_{Z_s}†`. -/
theorem display_p3_laplacian {R : Type*} [Ring R] [Algebra ℝ R]
    (S : QuaternionicDiracWeylSystem R (4 * n + 4)) :
    (16 : ℝ) • ∑ s, S.hDZ s * S.hDZDagger s = S.laplacian :=
  S.sum_hDZ_mul_hDZDagger

/-- **[ABBDeSS12d, Definition 2], p. 3**: the systems `∂_{Z_s} f = 0` and `∂_{X_r} f = 0` are
equivalent; and the right ones `f ∂_{Z_s} = 0`, `f ∂_{X_r} = 0`. -/
theorem definition_2 {g : 𝔼 → ℍ𝔸} {x : 𝔼} :
    (IsQHMonogenicAt g x ↔ ∀ r, qDiracX r g x = 0) ∧
      (IsQHRightMonogenicAt g x ↔ ∀ r, qRightDiracX r g x = 0) :=
  ⟨isQHMonogenicAt_iff, isQHRightMonogenicAt_iff_qRightDiracX⟩

/-- **[ABBDeSS12d, p. 3]**: a q-Hermitean monogenic function is monogenic and harmonic. -/
theorem definition_2_harmonic {g : 𝔼 → ℍ𝔸} {Ω : Set 𝔼} (hΩ : IsOpen Ω) (hg : QC1 g Ω)
    (hmon : ∀ x ∈ Ω, IsQHMonogenicAt g x) (w : Fin 4) :
    SmoothMonogenicOnNhd (fun y => qPart w (g y)) Ω ∧
      InnerProductSpace.HarmonicOnNhd (cliffordCoordinatesL2 fun y => qPart w (g y))
        ((euclideanSpaceEquiv (4 * n + 4)) ⁻¹' Ω) :=
  isQHMonogenic_parts_harmonic hΩ hg hmon w

/-- **[ABBDeSS12d, p. 4]**: `∂_{X_r} E_r = δ`: `−∫ (∂_{X_r} φ) E_r = φ(0)` for a test function. -/
theorem display_p4_delta (r : Fin 4) {φ : 𝔼 → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hcs : HasCompactSupport φ) :
    -∫ x, euclideanCliffordCoordinateEquiv (4 * n + 4)
        (twistDirac (𝐌 r) (fun y => φ y • (1 : 𝔸)) x * twistFund (𝐌 r) x) =
      euclideanCliffordCoordinateEquiv (4 * n + 4) (φ 0 • (1 : 𝔸)) :=
  integral_twistDirac_mul_twistFund_self (quatStructure_transpose_mul_self n r) hφ hcs

/-- **[ABBDeSS12d, p. 4]**: `𝓔_r(Z) = Z_r† / (a_{4n} |Z|^{4n})`. -/
theorem display_p4_kernel (s : Fin 4) (x : 𝔼) :
    qKernel s x = ((sphereArea (4 * n + 4))⁻¹ * (euclideanNorm x ^ (4 * n + 4))⁻¹) •
      qZDagger s x :=
  qKernel_eq_qZDagger s x

/-- **[ABBDeSS12d, Theorem 1], p. 4**: `𝒟ᵀ𝓔 = 𝓔𝒟ᵀ = δ`, on test functions. -/
theorem theorem_1 {φ : 𝔼 → ℝ} (hφ : ContDiff ℝ 1 φ) (hcs : HasCompactSupport φ) (a b : Fin 4) :
    ∑ c, -qInt volume (fun x => qDiracZ (c - a) (fun y => φ y • (1 : ℍ𝔸)) x * qKernel (c - b) x) =
        (if a = b then φ 0 • (1 : ℍ𝔸) else 0) ∧
      ∑ c, -qInt volume (fun x => qKernel (a - c) x *
        qRightDiracZ (b - c) (fun y => φ y • (1 : ℍ𝔸)) x) = if a = b then φ 0 • (1 : ℍ𝔸) else 0 :=
  ⟨sum_pairing_qDiracZ_qKernel hφ hcs a b, sum_pairing_qKernel_qRightDiracZ hφ hcs a b⟩

/-- **[ABBDeSS12d, (1)], p. 4**: `G = circ(g₀, g₁, g₂, g₃)`, the entry `(a, b)` being `g_{a−b}`. -/
theorem eq_1 {β : Type*} (g : Fin 4 → β) (a b : Fin 4) : circ4 g a b = g (a - b) :=
  rfl

/-- **[ABBDeSS12d, Definition 3], p. 5**: `𝒟ᵀG = O` iff `∑_c ∂_{Z_{c−a}} g_c = 0`; and, a reformulation of the
library's (not the paper's), in the Fourier modes `ĝ_m = ∑_c j^{mc} g_c`: iff `∂_{P_m} ĝ_m = 0`. -/
theorem definition_3 {g : Fin 4 → 𝔼 → ℍ𝔸} {x : 𝔼}
    (hg : ∀ c, DifferentiableAt ℝ (fun y => qCoord (g c y)) x) :
    (IsQMonogenicAt g x ↔ ∀ a, ∑ c, qDiracZ (c - a) (g c) x = 0) ∧
      (IsQMonogenicAt g x ↔ ∀ m, qTwistDirac (qP n m) (qFourierMode g m) x = 0) :=
  ⟨isQMonogenicAt_iff_column, isQMonogenicAt_iff_qFourierMode hg⟩

/-- **[ABBDeSS12d, p. 5]**: right Q-Hermitean monogenicity `G𝒟ᵀ = O` is left Q-Hermitean
monogenicity of `G†`. -/
theorem definition_3_right {g : Fin 4 → 𝔼 → ℍ𝔸} {x : 𝔼}
    (hg : ∀ c, DifferentiableAt ℝ (fun y => qCoord (g c y)) x) :
    IsQRightMonogenicAt g x ↔ IsQMonogenicAt (fun c y => qDagger (g c y)) x :=
  isQRightMonogenicAt_iff hg

/-- **[ABBDeSS12d, p. 5]**: `G₀` is left (right) Q-Hermitean monogenic iff `g` is left (right)
q-Hermitean monogenic. -/
theorem display_p5_G0 {g : 𝔼 → ℍ𝔸} {x : 𝔼} (hg : DifferentiableAt ℝ (fun y => qCoord (g y)) x) :
    (IsQMonogenicAt (diagG g) x ↔ IsQHMonogenicAt g x) ∧
      (IsQRightMonogenicAt (diagG g) x ↔ IsQHRightMonogenicAt g x) :=
  ⟨isQMonogenicAt_diagG_iff, isQRightMonogenicAt_diagG_iff hg⟩

/-- **[ABBDeSS12d, Theorem 2], p. 5 (recalled)**: for `G` of class `C¹` and Q-Hermitean
monogenic in `Γ⁺`, `∫_{∂Γ} 𝓔(Z − V) 𝒩ᵀ(Z) G(X) dS(X)` is `G(Y)` in `Γ⁺`, `O` in `Γ⁻`. -/
theorem theorem_2 (D : SmoothDomain (4 * n + 4)) {Y : 𝔼}
    (hY : Y ∈ domainInner D ∨ Y ∈ domainOuter D) {U : Set 𝔼} (hU : IsOpen U)
    (hsub : closure (domainInner D) ⊆ U) {g : Fin 4 → 𝔼 → ℍ𝔸} (hg : ∀ c, QC1 (g c) U)
    (hmon : ∀ x ∈ domainInner D, IsQMonogenicAt g x) :
    qIntMat D.surfaceMeasure (fun ζ => circ4 (fun s => qKernel s (𝔢 ζ - Y)) *
        (circ4 (fun s => qNormalZ D s ζ)).transpose * circ4 (fun c => g c (𝔢 ζ))) =
      if Y ∈ domainInner D then circ4 (fun c => g c Y) else 0 :=
  qCauchy_matrix D hY hU hsub hg hmon

/-- **[ABBDeSS12d, Theorem 3], p. 5 (recalled)**: the q-Hermitean Cauchy integral formula for
`G₀`. -/
theorem theorem_3 (D : SmoothDomain (4 * n + 4)) {Y : 𝔼}
    (hY : Y ∈ domainInner D ∨ Y ∈ domainOuter D) {U : Set 𝔼} (hU : IsOpen U)
    (hsub : closure (domainInner D) ⊆ U) {g : 𝔼 → ℍ𝔸} (hg : QC1 g U)
    (hmon : ∀ x ∈ domainInner D, IsQHMonogenicAt g x) :
    qIntMat D.surfaceMeasure (fun ζ => circ4 (fun s => qKernel s (𝔢 ζ - Y)) *
        (circ4 (fun s => qNormalZ D s ζ)).transpose * circ4 (fun c => diagG g c (𝔢 ζ))) =
      if Y ∈ domainInner D then circ4 (fun c => diagG g c Y) else 0 :=
  qCauchy_diagG D hY hU hsub hg hmon

/-- **[ABBDeSS12d, (2)], p. 6**: `C[G] = circ(∑_c A_{a−c}[g_c])` is Q-Hermitean monogenic in
`ℝ^{4n} ∖ Γ` and vanishes at infinity. -/
theorem eq_2 {D : SmoothDomain (4 * n + 4)} {G : Fin 4 → 𝔼₂ → ℍ𝔸} (hG : ∀ c, QCont D (G c))
    {Y : 𝔼} (hY : Y ∉ domainBoundary D) (a : Fin 4) :
    qCauchyMat D G Y = circ4 (fun a => qCauchyCol D G a Y) ∧ IsQMonogenicAt (qCauchyCol D G) Y ∧
      Tendsto (fun Y => qCoord (qCauchyCol D G a Y)) (cocompact 𝔼) (𝓝 0) :=
  ⟨qCauchyMat_eq hG hY, isQMonogenicAt_qCauchyCol hG hY, tendsto_qCauchyCol_cocompact hG a⟩

/-- **[ABBDeSS12d, p. 6]**: `C_{r,s} g(Y) = ∫_Γ E_r(X − Y) n_s(X) g(X) dS(X)`. -/
theorem display_p6_C (D : SmoothDomain (4 * n + 4)) (r s : Fin 4) (g : 𝔼₂ → ℍ𝔸) (Y : 𝔼) :
    qTwistCauchy D (𝐌 r) (𝐌 s) g Y =
      qInt D.surfaceMeasure (fun ζ => qE r (𝔢 ζ - Y) * qNormal D s ζ * g ζ) :=
  qTwistCauchy_eq_qInt r s g Y

/-- **[ABBDeSS12d, p. 6]**: the circulant forms of `C[G]` and of `C[G₀]`. -/
theorem display_p6_circ {D : SmoothDomain (4 * n + 4)} {Y : 𝔼} (hY : Y ∉ domainBoundary D)
    {G : Fin 4 → 𝔼₂ → ℍ𝔸} (hG : ∀ c, QCont D (G c)) {g : 𝔼₂ → ℍ𝔸} (hg : QCont D g) :
    qCauchyMat D G Y = circ4 (fun a => ∑ c, qComb (fun r s => qTwistCauchy D (𝐌 r) (𝐌 s) (G c) Y)
      (a - c)) ∧
      qCauchyMat D (fun c => if c = 0 then g else 0) Y = circ4 (fun a => qCauchyCoeff D a g Y) :=
  ⟨qCauchyMat_eq hG hY, qCauchyMat_diag hg hY⟩

/-- **[ABBDeSS12d, (3)], p. 6**: `C[G₀]` is diagonal iff `C₀₀ g = C₂₂ g`, `C₁₃ g = −C₃₁ g` and
`2 C₀₀ g = C₁₁ g + C₃₃ g`. -/
theorem eq_3 (D : SmoothDomain (4 * n + 4)) (g : 𝔼₂ → ℍ𝔸) (Y : 𝔼) :
    (qCauchyCol D (fun c => if c = 0 then g else 0) 1 Y = 0 ∧
      qCauchyCol D (fun c => if c = 0 then g else 0) 2 Y = 0 ∧
      qCauchyCol D (fun c => if c = 0 then g else 0) 3 Y = 0) ↔
    (qTwistCauchy D (𝐌 0) (𝐌 0) g Y = qTwistCauchy D (𝐌 2) (𝐌 2) g Y ∧
      qTwistCauchy D (𝐌 1) (𝐌 3) g Y = -qTwistCauchy D (𝐌 3) (𝐌 1) g Y ∧
      (2 : ℝ) • qTwistCauchy D (𝐌 0) (𝐌 0) g Y =
        qTwistCauchy D (𝐌 1) (𝐌 1) g Y + qTwistCauchy D (𝐌 3) (𝐌 3) g Y) :=
  qCauchyCol_diag_eq_zero_iff g Y

/-- **[ABBDeSS12d, p. 6]**: under (3), `C[G₀] = circ(C₀₀ g) = circ(C₂₂ g) =
½ circ(C₁₁ g + C₃₃ g)`. -/
theorem display_p6_diag {D : SmoothDomain (4 * n + 4)} {g : 𝔼₂ → ℍ𝔸} {Y : 𝔼}
    (h7 : qTwistCauchy D (𝐌 0) (𝐌 0) g Y = qTwistCauchy D (𝐌 2) (𝐌 2) g Y)
    (h9 : (2 : ℝ) • qTwistCauchy D (𝐌 0) (𝐌 0) g Y =
      qTwistCauchy D (𝐌 1) (𝐌 1) g Y + qTwistCauchy D (𝐌 3) (𝐌 3) g Y) :
    qCauchyCol D (fun c => if c = 0 then g else 0) 0 Y = qTwistCauchy D (𝐌 2) (𝐌 2) g Y ∧
      qCauchyCol D (fun c => if c = 0 then g else 0) 0 Y = qTwistCauchy D (𝐌 0) (𝐌 0) g Y ∧
      qCauchyCol D (fun c => if c = 0 then g else 0) 0 Y = (1 / 2 : ℝ) •
        (qTwistCauchy D (𝐌 1) (𝐌 1) g Y + qTwistCauchy D (𝐌 3) (𝐌 3) g Y) :=
  qCauchyCol_diag_zero_eq h7 h9

/-- **[ABBDeSS12d, Theorem 4], p. 6**: for `G ∈ C^{0,α}(Γ)`, `C^±[G](U) = ½(H[G](U) ± G(U))`. -/
theorem theorem_4 {D : SmoothDomain (4 * n + 4)} {ν : ℝ≥0} (hν : 0 < ν) (hν1 : ν ≤ 1)
    {G : Fin 4 → 𝔼₂ → ℍ𝔸} (hG : ∀ c, QHolder D ν (G c)) (a : Fin 4) {ξ : 𝔼₂}
    (hξ : ξ ∈ D.boundary) :
    Tendsto (fun Y => qCoord (qCauchyCol D G a Y)) (𝓝[domainInner D] (𝔢 ξ))
      (𝓝 (qCoord ((2 : ℝ)⁻¹ • (qHilbertCol D G a ξ + G a ξ)))) ∧
    Tendsto (fun Y => qCoord (qCauchyCol D G a Y)) (𝓝[domainOuter D] (𝔢 ξ))
      (𝓝 (qCoord ((2 : ℝ)⁻¹ • (qHilbertCol D G a ξ - G a ξ)))) :=
  ⟨tendsto_qCauchyCol_domainInner hν hν1 hG a hξ, tendsto_qCauchyCol_domainOuter hν hν1 hG a hξ⟩

/-- **[ABBDeSS12d, p. 7]**: `H[G] = ¼ circ(H₀₀ + H₁₁ + H₂₂ + H₃₃, H₀₀ − H₂₂ + j(H₁₃ + H₃₁),
H₀₀ − H₁₁ + H₂₂ − H₃₃, H₀₀ − H₂₂ − j(H₁₃ + H₃₁))[G]`, with
`H_{r,s} g(U) = 2 p.v. ∫ E_r(X − U) n_s(X) g(X) dS(X)`. -/
theorem display_p7_H {D : SmoothDomain (4 * n + 4)} {ν : ℝ≥0} (hν : 0 < ν) (hν1 : ν ≤ 1)
    (G : Fin 4 → 𝔼₂ → ℍ𝔸) (a r s : Fin 4) {g : 𝔼₂ → ℍ𝔸} (hg : QHolder D ν g) {ξ : 𝔼₂}
    (hξ : ξ ∈ D.boundary) :
    qHilbertCol D G a ξ = ∑ c, qComb (fun r s => qTwistHilbert D (𝐌 r) (𝐌 s) (G c) ξ) (a - c) ∧
      Tendsto (fun ε => (2 : ℝ) • qCoord (qTwistCauchyTrunc D (𝐌 r) (𝐌 s) g ξ ε)) (𝓝[>] 0)
        (𝓝 (qCoord (qTwistHilbert D (𝐌 r) (𝐌 s) g ξ))) :=
  ⟨rfl, tendsto_two_smul_qTwistCauchyTrunc (quatSpin_spec r) (quatStructure_transpose_mul_self n r)
    hν hν1 (𝐌 s) hg hξ⟩

/-- **[ABBDeSS12d, Theorem 5 (i)], p. 7**: `H` is linear and bounded on `C^{0,α}(Γ)`,
`0 < α < 1` (Privalov's estimate on the parts). -/
theorem theorem_5_i {D : SmoothDomain (4 * n + 4)} {ν : ℝ≥0} (hν : 0 < ν) (hν1 : ν < 1) :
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

/-- **[ABBDeSS12d, Theorem 5 (ii)], p. 7**: `H` is an involution on `C^{0,α}(Γ)`, `0 < α < 1`. -/
theorem theorem_5_ii {D : SmoothDomain (4 * n + 4)} {ν : ℝ≥0} (hν : 0 < ν) (hν1 : ν < 1)
    {G : Fin 4 → 𝔼₂ → ℍ𝔸} (hG : ∀ c, QHolder D ν (G c)) (a : Fin 4) {ξ : 𝔼₂}
    (hξ : ξ ∈ D.boundary) : qHilbertCol D (qHilbertCol D G) a ξ = G a ξ :=
  qHilbertCol_qHilbertCol hν hν1 hG a hξ

/-- **[ABBDeSS12d, p. 7], the right-hand transforms**: `[G]C(Y) = ∫ G(X) 𝒩ᵀ(Z) 𝓔(Z − V) dS(X)`
is the circulant matrix of `∑_c [g_c] B_{a−c}` with the right column `B` of the
`g C_{r,s}(Y) = ∫ g n_s E_r(X − Y) dS`, and `[G]H` that of the `g H_{r,s}`. -/
theorem display_p7_right {D : SmoothDomain (4 * n + 4)} {G : Fin 4 → 𝔼₂ → ℍ𝔸}
    (hG : ∀ c, QCont D (G c)) {Y : 𝔼} (hY : Y ∉ domainBoundary D) (a r s : Fin 4) (ξ : 𝔼₂) :
    qRightCauchyMat D G Y = circ4 (fun a => qRightCauchyCol D G a Y) ∧
      qRightCauchyCol D G a Y =
        ∑ c, qRightComb (fun r s => qRightTwistCauchy D (𝐌 r) (𝐌 s) (G c) Y) (a - c) ∧
      qRightHilbertCol D G a ξ =
        ∑ c, qRightComb (fun r s => qRightTwistHilbert D (𝐌 r) (𝐌 s) (G c) ξ) (a - c) ∧
      qRightTwistCauchy D (𝐌 r) (𝐌 s) (G a) Y =
        qInt D.surfaceMeasure (fun ζ => G a ζ * qNormal D s ζ * qE r (𝔢 ζ - Y)) :=
  ⟨qRightCauchyMat_eq hG hY, qRightCauchyCol_eq G a Y, qRightHilbertCol_eq G a ξ,
    qRightTwistCauchy_eq_qInt r s (G a) Y⟩

/-- **[ABBDeSS12d, p. 7]**: `g H_{r,s}(U) = 2 p.v. ∫ g(X) n_s(X) E_r(X − U) dS(X)`. -/
theorem display_p7_right_pv {D : SmoothDomain (4 * n + 4)} {ν : ℝ≥0} (hν : 0 < ν) (hν1 : ν ≤ 1)
    (r s : Fin 4) {g : 𝔼₂ → ℍ𝔸} (hg : QHolder D ν g) {ξ : 𝔼₂} (hξ : ξ ∈ D.boundary) :
    (∀ ε, qRightTwistCauchyTrunc D (𝐌 r) (𝐌 s) g ξ ε =
      qInt (D.surfaceMeasure.restrict {ζ | ε < ‖ζ - ξ‖})
        (fun ζ => g ζ * qNormal D s ζ * qE r (𝔢 ζ - 𝔢 ξ))) ∧
    Tendsto (fun ε => (2 : ℝ) • qCoord (qRightTwistCauchyTrunc D (𝐌 r) (𝐌 s) g ξ ε)) (𝓝[>] 0)
      (𝓝 (qCoord (qRightTwistHilbert D (𝐌 r) (𝐌 s) g ξ))) :=
  ⟨fun ε => qRightTwistCauchyTrunc_eq_qInt r s g ξ ε,
    tendsto_two_smul_qRightTwistCauchyTrunc hν hν1 r s hg hξ⟩

/-- **[ABBDeSS12d, p. 7], Theorem 4 for the right-hand transforms**: `[G]C` is right
Q-Hermitean monogenic off `Γ` and has the boundary values `[G]C^± = ½([G]H ± G)`. -/
theorem display_p7_right_theorem_4 {D : SmoothDomain (4 * n + 4)} {ν : ℝ≥0} (hν : 0 < ν)
    (hν1 : ν ≤ 1) {G : Fin 4 → 𝔼₂ → ℍ𝔸} (hG : ∀ c, QHolder D ν (G c)) (a : Fin 4) {ξ : 𝔼₂}
    (hξ : ξ ∈ D.boundary) {Y : 𝔼} (hY : Y ∉ domainBoundary D) :
    IsQRightMonogenicAt (qRightCauchyCol D G) Y ∧
    Tendsto (fun Y => qCoord (qRightCauchyCol D G a Y)) (𝓝[domainInner D] (𝔢 ξ))
      (𝓝 (qCoord ((2 : ℝ)⁻¹ • (qRightHilbertCol D G a ξ + G a ξ)))) ∧
    Tendsto (fun Y => qCoord (qRightCauchyCol D G a Y)) (𝓝[domainOuter D] (𝔢 ξ))
      (𝓝 (qCoord ((2 : ℝ)⁻¹ • (qRightHilbertCol D G a ξ - G a ξ)))) :=
  ⟨isQRightMonogenicAt_qRightCauchyCol (fun c => (hG c).qCont hν) hY,
    tendsto_qRightCauchyCol_domainInner hν hν1 hG a hξ,
    tendsto_qRightCauchyCol_domainOuter hν hν1 hG a hξ⟩

/-- **[ABBDeSS12d, p. 7]**: `[G]C` vanishes at infinity. -/
theorem display_p7_right_decay {D : SmoothDomain (4 * n + 4)} {G : Fin 4 → 𝔼₂ → ℍ𝔸}
    (hG : ∀ c, QCont D (G c)) (a : Fin 4) :
    Tendsto (fun Y => qCoord (qRightCauchyCol D G a Y)) (cocompact 𝔼) (𝓝 0) :=
  tendsto_qRightCauchyCol_cocompact hG a

/-- **[ABBDeSS12d, p. 7], Theorem 5 (ii) for the right-hand transforms**: `[G]H` is an
involution on `C^{0,α}(Γ)`, `0 < α < 1`. -/
theorem display_p7_right_theorem_5 {D : SmoothDomain (4 * n + 4)} {ν : ℝ≥0} (hν : 0 < ν)
    (hν1 : ν < 1) {G : Fin 4 → 𝔼₂ → ℍ𝔸} (hG : ∀ c, QHolder D ν (G c)) (a : Fin 4) {ξ : 𝔼₂}
    (hξ : ξ ∈ D.boundary) : qRightHilbertCol D (qRightHilbertCol D G) a ξ = G a ξ :=
  qRightHilbertCol_qRightHilbertCol hν hν1 hG a hξ

/-! ## §3: Boundary value problems for Q-monogenic functions ([ABBDeSS12d, §3], pp. 7–13) -/

/-- **[ABBDeSS12d, (4)], pp. 7–8**: for `G ∈ C^{0,α}(Γ)` the jump problem (4) has the solution
`Ψ = C[G]`, and it is unique. -/
theorem eq_4 {D : SmoothDomain (4 * n + 4)} {ν : ℝ≥0} (hν : 0 < ν) (hν1 : ν ≤ 1)
    {G : Fin 4 → 𝔼₂ → ℍ𝔸} (hG : ∀ c, QHolder D ν (G c)) :
    IsQJumpSolution D G (qCauchyCol D G) ∧ ∀ Ψ, IsQJumpSolution D G Ψ →
      ∀ Y ∉ domainBoundary D, ∀ a, Ψ a Y = qCauchyCol D G a Y :=
  ⟨isQJumpSolution_qCauchyCol hν hν1 hG, fun _ h _ hY a => h.eq_qCauchyCol hν hν1 hG hY a⟩

/-- **[ABBDeSS12d, Theorem 6], p. 8**: for `g ∈ C^{0,α}(Γ)`, (i) the jump problem (5) is solvable
in terms of q-Hermitean monogenic functions, iff (ii) `g` satisfies (3) off `Γ`, iff (iii)
`C₀₀ g = C₁₁ g = C₂₂ g = C₃₃ g` off `Γ`. -/
theorem theorem_6 {D : SmoothDomain (4 * n + 4)} {ν : ℝ≥0} (hν : 0 < ν) (hν1 : ν ≤ 1)
    {g : 𝔼₂ → ℍ𝔸} (hg : QHolder D ν g) :
    ((∃ ψ, IsQHJumpSolution D g ψ) ↔ ∀ Y ∉ domainBoundary D,
      qTwistCauchy D (𝐌 0) (𝐌 0) g Y = qTwistCauchy D (𝐌 2) (𝐌 2) g Y ∧
      qTwistCauchy D (𝐌 1) (𝐌 3) g Y = -qTwistCauchy D (𝐌 3) (𝐌 1) g Y ∧
      (2 : ℝ) • qTwistCauchy D (𝐌 0) (𝐌 0) g Y =
        qTwistCauchy D (𝐌 1) (𝐌 1) g Y + qTwistCauchy D (𝐌 3) (𝐌 3) g Y) ∧
    ((∀ Y ∉ domainBoundary D,
      qTwistCauchy D (𝐌 0) (𝐌 0) g Y = qTwistCauchy D (𝐌 2) (𝐌 2) g Y ∧
      qTwistCauchy D (𝐌 1) (𝐌 3) g Y = -qTwistCauchy D (𝐌 3) (𝐌 1) g Y ∧
      (2 : ℝ) • qTwistCauchy D (𝐌 0) (𝐌 0) g Y =
        qTwistCauchy D (𝐌 1) (𝐌 1) g Y + qTwistCauchy D (𝐌 3) (𝐌 3) g Y) ↔
      ∀ Y ∉ domainBoundary D,
        qTwistCauchy D (𝐌 0) (𝐌 0) g Y = qTwistCauchy D (𝐌 1) (𝐌 1) g Y ∧
        qTwistCauchy D (𝐌 0) (𝐌 0) g Y = qTwistCauchy D (𝐌 2) (𝐌 2) g Y ∧
        qTwistCauchy D (𝐌 0) (𝐌 0) g Y = qTwistCauchy D (𝐌 3) (𝐌 3) g Y) :=
  qJump_tfae hν hν1 hg

/-- **[ABBDeSS12d, Theorem 7], p. 9**: the right analogue of Theorem 6, for (6). -/
theorem theorem_7 {D : SmoothDomain (4 * n + 4)} {ν : ℝ≥0} (hν : 0 < ν) (hν1 : ν ≤ 1)
    {g : 𝔼₂ → ℍ𝔸} (hg : QHolder D ν g) :
    ((∃ ψ, IsQHRightJumpSolution D g ψ) ↔ ∀ Y ∉ domainBoundary D,
      qRightTwistCauchy D (𝐌 0) (𝐌 0) g Y = qRightTwistCauchy D (𝐌 2) (𝐌 2) g Y ∧
      qRightTwistCauchy D (𝐌 1) (𝐌 3) g Y = -qRightTwistCauchy D (𝐌 3) (𝐌 1) g Y ∧
      (2 : ℝ) • qRightTwistCauchy D (𝐌 0) (𝐌 0) g Y =
        qRightTwistCauchy D (𝐌 1) (𝐌 1) g Y + qRightTwistCauchy D (𝐌 3) (𝐌 3) g Y) ∧
    ((∀ Y ∉ domainBoundary D,
      qRightTwistCauchy D (𝐌 0) (𝐌 0) g Y = qRightTwistCauchy D (𝐌 2) (𝐌 2) g Y ∧
      qRightTwistCauchy D (𝐌 1) (𝐌 3) g Y = -qRightTwistCauchy D (𝐌 3) (𝐌 1) g Y ∧
      (2 : ℝ) • qRightTwistCauchy D (𝐌 0) (𝐌 0) g Y =
        qRightTwistCauchy D (𝐌 1) (𝐌 1) g Y + qRightTwistCauchy D (𝐌 3) (𝐌 3) g Y) ↔
      ∀ Y ∉ domainBoundary D,
        qRightTwistCauchy D (𝐌 0) (𝐌 0) g Y = qRightTwistCauchy D (𝐌 1) (𝐌 1) g Y ∧
        qRightTwistCauchy D (𝐌 0) (𝐌 0) g Y = qRightTwistCauchy D (𝐌 2) (𝐌 2) g Y ∧
        qRightTwistCauchy D (𝐌 0) (𝐌 0) g Y = qRightTwistCauchy D (𝐌 3) (𝐌 3) g Y) :=
  qRightJump_tfae hν hν1 hg

/-- **[ABBDeSS12d, Theorem 8], p. 9**: for `G ∈ C^{0,α}(Γ)`, the Dirichlet problem (7)
`𝒟ᵀF = O` (resp. `F𝒟ᵀ = O`) in `Ω`, `F = G` on `Γ`, has a solution iff `H[G] = G`
(resp. `[G]H = G`). -/
theorem theorem_8 {D : SmoothDomain (4 * n + 4)} {ν : ℝ≥0} (hν : 0 < ν) (hν1 : ν ≤ 1)
    {G : Fin 4 → 𝔼₂ → ℍ𝔸} (hG : ∀ c, QHolder D ν (G c)) :
    ((∃ F, IsQDirichletSolution D G F) ↔ ∀ a, ∀ ξ ∈ D.boundary, qHilbertCol D G a ξ = G a ξ) ∧
      ((∃ F, IsQRightDirichletSolution D G F) ↔
        ∀ a, ∀ ξ ∈ D.boundary, qRightHilbertCol D G a ξ = G a ξ) :=
  ⟨dirichlet_iff_qHilbertCol hν hν1 hG, rightDirichlet_iff_qRightHilbertCol hν hν1 hG⟩

/-- **[ABBDeSS12d, Theorem 9], p. 10**: for `g ∈ C^{0,α}(Γ)`, (i) the Dirichlet problem (8) has a
solution, iff (ii) `H₀₀ g = H₂₂ g = g`, `H₁₃ g = −H₃₁ g`, `H₁₁ g + H₃₃ g = 2g`, iff (iii)
`H₀₀ g = H₁₁ g = H₂₂ g = H₃₃ g = g`, on `Γ`. -/
theorem theorem_9 {D : SmoothDomain (4 * n + 4)} {ν : ℝ≥0} (hν : 0 < ν) (hν1 : ν ≤ 1)
    {g : 𝔼₂ → ℍ𝔸} (hg : QHolder D ν g) :
    ((∃ f, IsQHDirichletSolution D g f) ↔ ∀ ξ ∈ D.boundary,
      qTwistHilbert D (𝐌 0) (𝐌 0) g ξ = g ξ ∧ qTwistHilbert D (𝐌 2) (𝐌 2) g ξ = g ξ ∧
      qTwistHilbert D (𝐌 1) (𝐌 3) g ξ = -qTwistHilbert D (𝐌 3) (𝐌 1) g ξ ∧
      qTwistHilbert D (𝐌 1) (𝐌 1) g ξ + qTwistHilbert D (𝐌 3) (𝐌 3) g ξ = (2 : ℝ) • g ξ) ∧
    ((∀ ξ ∈ D.boundary,
      qTwistHilbert D (𝐌 0) (𝐌 0) g ξ = g ξ ∧ qTwistHilbert D (𝐌 2) (𝐌 2) g ξ = g ξ ∧
      qTwistHilbert D (𝐌 1) (𝐌 3) g ξ = -qTwistHilbert D (𝐌 3) (𝐌 1) g ξ ∧
      qTwistHilbert D (𝐌 1) (𝐌 1) g ξ + qTwistHilbert D (𝐌 3) (𝐌 3) g ξ = (2 : ℝ) • g ξ) ↔
      ∀ ξ ∈ D.boundary,
        qTwistHilbert D (𝐌 0) (𝐌 0) g ξ = g ξ ∧ qTwistHilbert D (𝐌 1) (𝐌 1) g ξ = g ξ ∧
        qTwistHilbert D (𝐌 2) (𝐌 2) g ξ = g ξ ∧ qTwistHilbert D (𝐌 3) (𝐌 3) g ξ = g ξ) :=
  qDirichlet_tfae hν hν1 hg

/-- **[ABBDeSS12d, Theorem 10], p. 11**: the right analogue of Theorem 9, for (10). -/
theorem theorem_10 {D : SmoothDomain (4 * n + 4)} {ν : ℝ≥0} (hν : 0 < ν) (hν1 : ν ≤ 1)
    {g : 𝔼₂ → ℍ𝔸} (hg : QHolder D ν g) :
    ((∃ f, IsQHRightDirichletSolution D g f) ↔ ∀ ξ ∈ D.boundary,
      qRightTwistHilbert D (𝐌 0) (𝐌 0) g ξ = g ξ ∧ qRightTwistHilbert D (𝐌 2) (𝐌 2) g ξ = g ξ ∧
      qRightTwistHilbert D (𝐌 1) (𝐌 3) g ξ = -qRightTwistHilbert D (𝐌 3) (𝐌 1) g ξ ∧
      qRightTwistHilbert D (𝐌 1) (𝐌 1) g ξ + qRightTwistHilbert D (𝐌 3) (𝐌 3) g ξ =
        (2 : ℝ) • g ξ) ∧
    ((∀ ξ ∈ D.boundary,
      qRightTwistHilbert D (𝐌 0) (𝐌 0) g ξ = g ξ ∧ qRightTwistHilbert D (𝐌 2) (𝐌 2) g ξ = g ξ ∧
      qRightTwistHilbert D (𝐌 1) (𝐌 3) g ξ = -qRightTwistHilbert D (𝐌 3) (𝐌 1) g ξ ∧
      qRightTwistHilbert D (𝐌 1) (𝐌 1) g ξ + qRightTwistHilbert D (𝐌 3) (𝐌 3) g ξ =
        (2 : ℝ) • g ξ) ↔
      ∀ ξ ∈ D.boundary,
        qRightTwistHilbert D (𝐌 0) (𝐌 0) g ξ = g ξ ∧ qRightTwistHilbert D (𝐌 1) (𝐌 1) g ξ = g ξ ∧
        qRightTwistHilbert D (𝐌 2) (𝐌 2) g ξ = g ξ ∧
        qRightTwistHilbert D (𝐌 3) (𝐌 3) g ξ = g ξ) :=
  qRightDirichlet_tfae hν hν1 hg

/-- **[ABBDeSS12d, Theorem 11], p. 12**: for `G ∈ C^{0,α}(Ω ∪ Γ)` with `𝒟ᵀG = O` in `Ω`, `G` is
two-sided Q-Hermitean monogenic in `Ω` iff `H[G|_Γ] = [G|_Γ]H`. -/
theorem theorem_11 {D : SmoothDomain (4 * n + 4)} {ν : ℝ≥0} (hν : 0 < ν) (hν1 : ν ≤ 1)
    {G : Fin 4 → 𝔼 → ℍ𝔸} (hH : ∀ c, QHolderOn ν (G c) (closure (domainInner D)))
    (h1 : ∀ c, QC1 (G c) (domainInner D)) (hm : ∀ Y ∈ domainInner D, IsQMonogenicAt G Y) :
    (∀ Y ∈ domainInner D, IsQRightMonogenicAt G Y) ↔
      ∀ a, ∀ ξ ∈ D.boundary, qHilbertCol D (fun c ζ => G c (𝔢 ζ)) a ξ =
        qRightHilbertCol D (fun c ζ => G c (𝔢 ζ)) a ξ :=
  twoSided_iff_qHilbertCol hν hν1 hH h1 hm

/-- **[ABBDeSS12d, Theorem 12], p. 12**: for `g ∈ C^{0,α}(Ω ∪ Γ)` left q-Hermitean monogenic in
`Ω`, (i) `g` is two-sided q-Hermitean monogenic, iff (ii) `H₀₀ g = g H₀₀`, `H₂₂ g = g H₂₂`,
`H₁₃ g + H₃₁ g = g H₁₃ + g H₃₁`, `H₁₁ g + H₃₃ g = g H₁₁ + g H₃₃`, iff (iii)
`H_{r,r} g = g H_{r,r}`, `r = 0, …, 3`. -/
theorem theorem_12 {D : SmoothDomain (4 * n + 4)} {ν : ℝ≥0} (hν : 0 < ν) (hν1 : ν ≤ 1)
    {g : 𝔼 → ℍ𝔸} (hH : QHolderOn ν g (closure (domainInner D))) (h1 : QC1 g (domainInner D))
    (hm : ∀ Y ∈ domainInner D, IsQHMonogenicAt g Y) :
    ((∀ Y ∈ domainInner D, IsQHRightMonogenicAt g Y) ↔ ∀ ξ ∈ D.boundary,
      qTwistHilbert D (𝐌 0) (𝐌 0) (fun ζ => g (𝔢 ζ)) ξ =
        qRightTwistHilbert D (𝐌 0) (𝐌 0) (fun ζ => g (𝔢 ζ)) ξ ∧
      qTwistHilbert D (𝐌 2) (𝐌 2) (fun ζ => g (𝔢 ζ)) ξ =
        qRightTwistHilbert D (𝐌 2) (𝐌 2) (fun ζ => g (𝔢 ζ)) ξ ∧
      qTwistHilbert D (𝐌 1) (𝐌 3) (fun ζ => g (𝔢 ζ)) ξ +
          qTwistHilbert D (𝐌 3) (𝐌 1) (fun ζ => g (𝔢 ζ)) ξ =
        qRightTwistHilbert D (𝐌 1) (𝐌 3) (fun ζ => g (𝔢 ζ)) ξ +
          qRightTwistHilbert D (𝐌 3) (𝐌 1) (fun ζ => g (𝔢 ζ)) ξ ∧
      qTwistHilbert D (𝐌 1) (𝐌 1) (fun ζ => g (𝔢 ζ)) ξ +
          qTwistHilbert D (𝐌 3) (𝐌 3) (fun ζ => g (𝔢 ζ)) ξ =
        qRightTwistHilbert D (𝐌 1) (𝐌 1) (fun ζ => g (𝔢 ζ)) ξ +
          qRightTwistHilbert D (𝐌 3) (𝐌 3) (fun ζ => g (𝔢 ζ)) ξ) ∧
    ((∀ Y ∈ domainInner D, IsQHRightMonogenicAt g Y) ↔ ∀ ξ ∈ D.boundary, ∀ r : Fin 4,
      qTwistHilbert D (𝐌 r) (𝐌 r) (fun ζ => g (𝔢 ζ)) ξ =
        qRightTwistHilbert D (𝐌 r) (𝐌 r) (fun ζ => g (𝔢 ζ)) ξ) :=
  twoSided_q_tfae hν hν1 hH h1 hm

end CliffordAnalysis.ABBDeSS12d
