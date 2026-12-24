/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Quaternionic.QuaternionicCauchy

/-!
# [ABBDeSS12c]: Cauchy integral formulae in quaternionic Hermitean Clifford analysis

R. Abreu Blaya, J. Bory Reyes, F. Brackx, H. De Schepper and F. Sommen, "Cauchy integral formulae
in quaternionic Hermitean Clifford analysis," *Complex Anal. Oper. Theory* 6 (2012), no. 5,
971–985, doi:10.1007/s11785-011-0168-8. Read on the authors' revision (PDF of 2011-06-16, 15 pp.)
and its TeX source; the docstrings cite the pages of that PDF. §1, pp. 1–2: introduction. §2,
pp. 2–5: preliminaries, Definition 1, (1)–(4), the variables `Z_s`, the operators `∂_{Z_s}`,
Definition 2. §3, pp. 5–8: the kernels `E_r`, `𝓔_s`, (5), (6), Proposition 1, (7), Definition 3,
(8), (9). §4, pp. 8–11: Theorems 1–4. §5, pp. 11–13: the Martinelli–Bochner type formula, (10),
the `3/4` limit, the `1/4` formula, Remark 1. §6, p. 13: conclusions.

The setting: `ℝ^{4n}` with the paper's `n ≥ 1` written `n + 1` (`EuclideanPoint (4 * n + 4)`), the
index `4l + t` the paper's `e_{4l+t+1}` (`quatIndex`); `ℍ_{4n} = ℝ_{0,4n} ⊗ ℍ` (`QAlg`) with the
four `ℝ_{0,4n}`-valued parts of an element (`qPart`), the units `u = (1, i, j, k)` (`qu`), the
integral of an `ℍ_{4n}`-valued function taken on the parts (`qInt`, entrywise on matrices
`qIntMat`), limits read in the coordinates of the parts (`qCoord`); the structure matrices
`M_r = 1 ⊗ B_r` (`quatStructure`) with `X_r = ∑ₐ eₐ (M_r x)ₐ` (`twistVec`, `qX`), `∂_{X_r}`, `n_r`,
`E_r` (`twistDirac`, `twistRightDirac`, `twistNormal`, `twistFund`; `qDiracX`, `qRightDiracX`,
`qNormal`, `qE`), the sign tables of `Z_s` and `𝓔_s` (`qSign`, `qSignBar`), `Z_s`, `Z_s†`,
`∂_{Z_s}`, `𝓔_s`, `𝒩_s` (`qZ`, `qZDagger`, `qDiracZ`, `qRightDiracZ`, `qKernel`, `qNormalZ`),
the Witt basis (`wittF`), the Hermitean conjugation (`qDagger`); the circulant matrices
(`circ4`), `𝒟ᵀG`, `F𝒟ᵀ` (`qDiracMatT`, `qRightDiracMatT`), `G₀` (`diagG`); the smooth domain `Γ⁺`
with boundary `∂Γ` and exterior `Γ⁻` (`D : ClassicalAnalysis.SmoothDomain`, `domainInner D`,
`domainOuter D`), the surface measure `dS`; the operator identities (3), (4) and the
factorizations of `Δ` in any quaternionic Dirac–Weyl system (`QuaternionicDiracWeylSystem`,
realized on `R ⊗ ℍ` from any real Dirac–Weyl system by `DiracWeylSystem.quaternionic`).

The modules: `ClassicalAnalysis/DiracWeyl/QuaternionicDiracWeyl.lean` (the twisted operators of a
real matrix in any Dirac–Weyl system, the quaternionic Dirac–Weyl system, (3), (4)),
`Quaternionic/TwistedStokes.lean` (Stokes, Borel–Pompeiu and Cauchy formulae for the twisted
operators of any real matrix, the sphere limits) and `Quaternionic/QuaternionicCauchy.lean`
(`ℍ_{4n}`, Theorems 1–4, §5).

Where the formal statement departs from the paper:

* `Γ` is the closure of a smooth domain `Γ⁺` with a global defining function, `Γ⁻` its whole
  exterior (the paper's `Ω ∖ Γ`), the functions of class `C¹` on an open `U ⊇ closure Γ⁺`;
  `𝓔(Z − V)` is evaluated at `X − Y`, the paper's `V` the Hermitean variable of `Y`;
* an `ℍ_{4n}`-valued function is read on its four `ℝ_{0,4n}`-valued parts: its integral, its
  regularity (`QC1`) and the operators `∂_{X_r}`, `g ∂_{X_r}` act on the parts; the quaternion
  units of `∂_{Z_s}` stand on the left of `∂_{X_r} g`, those of the right operator `g ∂_{Z_s}` on
  the right of `g ∂_{X_r}`; limits `R → 0⁺` are `Tendsto … (𝓝[>] 0)` of the coordinates;
* the paper's `|λ| = [λ λ†]₀ = ∑_A |λ_A|²` is a squared norm, stated as such
  (`display_p3_norm`); the Hermitean conjugation is also stated on `Z_s` (`display_p5_dagger`);
  `𝒟†` (p. 8) is the matrix of the `∂_{Z_s}†` of p. 5 (with only the
  quaternion conjugation of the coefficients the product is `−diag(Δ)`);
* (3), (4) and the factorizations of `Δ` are stated in a quaternionic Dirac–Weyl system (the
  operators `∂ᵢ`, `xᵢ`, `eᵢ`, `i`, `j` in any ring with their relations);
* the distributional statements (the display `∂_{X_r} E_r = δ` of p. 5, the distributional (6),
  Proposition 1) are stated against `C¹` test functions with compact support, the pairing
  `⟨∂ K, φ⟩ = −∫ (∂ φ) K`; (5) and (6) are also stated pointwise off the origin;
* Remark 1 is stated as the vanishing of the `(a, 0)` entries, `a = 1, 2, 3`,
  `∑_c [∫_{∂Γ} 𝓔_{a−c} 𝒩_{−c} g − ∫_Γ 𝓔_{a−c} ∂_{Z_{−c}} g] = 0`, the paper's identity of the
  integrals of the four-term sums written term by term;
* the `1/4` formula is stated as the existence of the limit and its value,
  `lim_{R→0} ∫_{Γ∖B(Y,R)} [𝓔₀ ∂_{Z₀}] g = ∫_{∂Γ} 𝓔₀ 𝒩₀ g − ∫_Γ 𝓔₀ ∂_{Z₀} g − ¼ g(Y)`;
* the `ℍ`-involutions of p. 2 are read through `Cl_{0,2} ≅ ℍ` (`cliffordQuaternionEquiv`): the
  conjugation and the main involution `γ` are stated (`display_p2_conjugation`,
  `display_p2_gamma`), `α` and `β` are definitions (`quatAlpha`, `quatBeta`);
* not stated: §1, the remaining automorphisms recalled in §2, the translation to
  [PSS] after the `1/4` formula (its source is outside the corpus), the limits in the proof of
  Theorem 2 (the theorem itself is proved), and §6.

This file is [ABBDeSS12c]'s reference key: `references.md` points here and records how the paper
was read.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology

open ClassicalAnalysis

open scoped TensorProduct Quaternion

open Classical

namespace CliffordAnalysis.ABBDeSS12c

variable {n : ℕ}

local notation "𝔸" => EuclideanCliffordAlgebra (4 * n + 4)
local notation "ℍ𝔸" => QAlg (4 * n + 4)
local notation "𝔼" => EuclideanPoint (4 * n + 4)
local notation "𝔈" => euclideanCliffordCoordinateEquiv (4 * n + 4)
local notation "𝔢" => euclideanSpaceEquiv (4 * n + 4)
local notation "𝐌" => quatStructure n

/-! ## §2: Preliminaries ([ABBDeSS12c, §2], pp. 2–5) -/

/-- **[ABBDeSS12c, p. 2]**: under `ℍ ≅ ℝ_{0,2}` (`i ↔ e₁`, `j ↔ e₂`, `k ↔ e₁e₂`), the Clifford
conjugation is the `ℍ`-conjugation, `q̄ = x₀ − ix₁ − jx₂ − kx₃`. -/
theorem display_p2_conjugation (q : ℍ[ℝ]) :
    cliffordQuaternionEquiv (cliffordConj (cliffordQuaternionEquiv.symm q)) = star q :=
  cliffordQuaternionEquiv_cliffordConj q

/-- **[ABBDeSS12c, p. 2]**: under `ℍ ≅ ℝ_{0,2}`, the main involution is
`q^γ = x₀ − ix₁ − jx₂ + kx₃` (`quatGamma`); the other two `ℍ`-involutions are
`q^α = x₀ + ix₁ − jx₂ − kx₃`, `q^β = x₀ − ix₁ + jx₂ − kx₃` (`quatAlpha`, `quatBeta`). -/
theorem display_p2_gamma (q : ℍ[ℝ]) :
    cliffordQuaternionEquiv (CliffordAlgebra.involute (cliffordQuaternionEquiv.symm q)) =
      (⟨q.re, -q.imI, -q.imJ, q.imK⟩ : ℍ[ℝ]) :=
  cliffordQuaternionEquiv_involute q

/-- **[ABBDeSS12c, Definition 1], p. 3**: the quaternionic Witt basis,
`f_l = e_{4l−3} − i e_{4l−2} − j e_{4l−1} − k e_{4l}` (and `f_l^α`, `f_l^β`, `f_l^γ`, the signs of
`𝓔₁`, `𝓔₂`, `𝓔₃`, `wittF s l`). -/
theorem definition_1 (l : Fin (n + 1)) :
    wittF 0 l = qe l 0 ⊗ₜ 1 - qu 1 * (qe l 1 ⊗ₜ 1) - qu 2 * (qe l 2 ⊗ₜ 1) - qu 3 * (qe l 3 ⊗ₜ 1) :=
  wittF_zero l

/-- **[ABBDeSS12c, p. 3]**: for `λ = ∑_A e_A λ_A ∈ ℍ_{4n}`, `[λ λ†]₀ = ∑_A |λ_A|²`, the scalar
part `[·]₀` taken in `ℝ_{0,4n}` and in `ℍ` (`qScalar`), `λ_A` the quaternion coefficient
(`qCoeff`). -/
theorem display_p3_norm (x : ℍ𝔸) :
    qScalar (x * qDagger x) = ∑ A, Quaternion.normSq (qCoeff A x) :=
  qScalar_mul_qDagger x

/-- **[ABBDeSS12c, p. 4]**: `X_r = ∑_l ∑_t (B_r x_l)_t e_{4l+t}`, the blocks
`B₁ x = (x₂, −x₁, −x₄, x₃)`, `B₂ x = (x₃, x₄, −x₁, −x₂)`, `B₃ x = (x₄, −x₃, x₂, −x₁)`. -/
theorem display_p4_X (r : Fin 4) (x : 𝔼) :
    twistVec (𝐌 r) x = ∑ l, ∑ t, (∑ t', (quatBlockZ r t t' : ℝ) * x (quatIndex n (l, t'))) •
      qe l t :=
  twistVec_quatStructure r x

/-- **[ABBDeSS12c, (1)], p. 4**: `X_r² = −|X|²`. -/
theorem eq_1 (r : Fin 4) (x : 𝔼) :
    twistVec (𝐌 r) x * twistVec (𝐌 r) x = algebraMap ℝ 𝔸 (-euclideanNormSq x) :=
  twistVec_mul_self (quatStructure_transpose_mul_self n r) x

/-- **[ABBDeSS12c, (2)], p. 4**: `{X_r, X_s} = 0` for `r ≠ s`. -/
theorem eq_2 {r s : Fin 4} (h : r ≠ s) (x : 𝔼) :
    twistVec (𝐌 r) x * twistVec (𝐌 s) x + twistVec (𝐌 s) x * twistVec (𝐌 r) x = 0 :=
  twistVec_anticomm (quatStructure_transpose_mul_add n h) x

/-- **[ABBDeSS12c, (3)], p. 5**: `∂_{X_r}² = −Δ_{4n}`. -/
theorem eq_3 {R : Type*} [Ring R] [Algebra ℝ R] (S : QuaternionicDiracWeylSystem R (4 * n + 4))
    (r : Fin 4) : S.hDX r * S.hDX r = -S.laplacian :=
  S.hDX_sq r

/-- **[ABBDeSS12c, (4)], p. 5**: `{∂_{X_r}, ∂_{X_s}} = 0` for `r ≠ s`. -/
theorem eq_4 {R : Type*} [Ring R] [Algebra ℝ R] (S : QuaternionicDiracWeylSystem R (4 * n + 4))
    {r s : Fin 4} (h : r ≠ s) : S.hDX r * S.hDX s + S.hDX s * S.hDX r = 0 :=
  S.hDX_anticomm h

/-- **[ABBDeSS12c, p. 5]**: `Z₀ = ∑_l f_l (x_{4l−3} + i x_{4l−2} + j x_{4l−1} + k x_{4l})`,
`Z₁ = ∑_l f_l^α (x_{4l−3} + i x_{4l−2} − j x_{4l−1} − k x_{4l})`, `Z₂`, `Z₃` likewise. -/
theorem display_p5_Z (s : Fin 4) (x : 𝔼) :
    qZ s x = ∑ l, wittF s l *
      ((1 : 𝔸) ⊗ₜ ∑ t, ((qSign s t : ℝ) * x (quatIndex n (l, t))) • qb t) :=
  qZ_eq_sum_wittF s x

/-- **[ABBDeSS12c, p. 5]**: the Hermitean conjugate of `Z_s` is `Z_s†`. -/
theorem display_p5_dagger (s : Fin 4) (x : 𝔼) : qDagger (qZ s x) = qZDagger s x :=
  qDagger_qZ s x

/-- **[ABBDeSS12c, p. 5]**: `∑_s Z_s Z_s† = ∑_s Z_s† Z_s = 16 |X|²`. -/
theorem display_p5_ZZdagger (x : 𝔼) :
    ∑ s, qZ s x * qZDagger s x = ((16 * euclideanNormSq x) • (1 : 𝔸)) ⊗ₜ (1 : ℍ[ℝ]) ∧
      ∑ s, qZDagger s x * qZ s x = ((16 * euclideanNormSq x) • (1 : 𝔸)) ⊗ₜ (1 : ℍ[ℝ]) :=
  ⟨sum_qZ_mul_qZDagger x, sum_qZDagger_mul_qZ x⟩

/-- **[ABBDeSS12c, p. 5]**: `Δ_{4n} = 16 ∑_s ∂_{Z_s} ∂_{Z_s}† = 16 ∑_s ∂_{Z_s}† ∂_{Z_s}`. -/
theorem display_p5_laplacian {R : Type*} [Ring R] [Algebra ℝ R]
    (S : QuaternionicDiracWeylSystem R (4 * n + 4)) :
    (16 : ℝ) • ∑ s, S.hDZ s * S.hDZDagger s = S.laplacian ∧
      (16 : ℝ) • ∑ s, S.hDZDagger s * S.hDZ s = S.laplacian :=
  ⟨S.sum_hDZ_mul_hDZDagger, S.sum_hDZDagger_mul_hDZ⟩

/-- **[ABBDeSS12c, Definition 2], p. 5**: the systems `∂_{Z_s} g = 0` and `∂_{X_r} g = 0` are
equivalent. -/
theorem definition_2 {g : 𝔼 → ℍ𝔸} {x : 𝔼} :
    IsQHMonogenicAt g x ↔ ∀ r, qDiracX r g x = 0 :=
  isQHMonogenicAt_iff

/-- **[ABBDeSS12c, p. 5]**: a q-Hermitean monogenic function is monogenic, hence harmonic. -/
theorem definition_2_harmonic {g : 𝔼 → ℍ𝔸} {Ω : Set 𝔼} (hΩ : IsOpen Ω) (hg : QC1 g Ω)
    (hmon : ∀ x ∈ Ω, IsQHMonogenicAt g x) (w : Fin 4) :
    SmoothMonogenicOnNhd (fun y => qPart w (g y)) Ω ∧
      InnerProductSpace.HarmonicOnNhd (cliffordCoordinatesL2 fun y => qPart w (g y))
        ((euclideanSpaceEquiv (4 * n + 4)) ⁻¹' Ω) :=
  isQHMonogenic_parts_harmonic hΩ hg hmon w

/-! ## §3: A matrix approach ([ABBDeSS12c, §3], pp. 5–8) -/

/-- **[ABBDeSS12c, p. 6]**: `∂_{X_r} E_r = δ`: `−∫ (∂_{X_r} φ) E_r = φ(0)` for a test function
`φ`. -/
theorem display_p6_delta (r : Fin 4) {φ : 𝔼 → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hcs : HasCompactSupport φ) :
    -∫ x, 𝔈 (twistDirac (𝐌 r) (fun y => φ y • (1 : 𝔸)) x * twistFund (𝐌 r) x) =
      𝔈 (φ 0 • (1 : 𝔸)) :=
  integral_twistDirac_mul_twistFund_self (quatStructure_transpose_mul_self n r) hφ hcs

/-- **[ABBDeSS12c, (5)], p. 6**: `E_r = ∂_{X_r} [1/((4n − 2) a_{4n} |X|^{4n−2})]` off the origin. -/
theorem eq_5 (r : Fin 4) {x : 𝔼} (hx : x ≠ 0) :
    twistDirac (𝐌 r) (fun y => twistPotential y • (1 : 𝔸)) x = twistFund (𝐌 r) x :=
  twistDirac_twistPotential (by omega) (𝐌 r) hx

/-- **[ABBDeSS12c, (6)], p. 6**: `∂_{X_r} E_s + ∂_{X_s} E_r = (∂_{X_r}∂_{X_s} + ∂_{X_s}∂_{X_r})[Φ]
= 0` off the origin, `r ≠ s`. -/
theorem eq_6 {r s : Fin 4} (h : r ≠ s) {x : 𝔼} (hx : x ≠ 0) :
    twistDirac (𝐌 r) (twistDirac (𝐌 s) fun y => twistPotential y • (1 : 𝔸)) x +
        twistDirac (𝐌 s) (twistDirac (𝐌 r) fun y => twistPotential y • (1 : 𝔸)) x =
      twistDirac (𝐌 r) (twistFund (𝐌 s)) x + twistDirac (𝐌 s) (twistFund (𝐌 r)) x ∧
    twistDirac (𝐌 r) (twistFund (𝐌 s)) x + twistDirac (𝐌 s) (twistFund (𝐌 r)) x = 0 :=
  twistDirac_twistDirac_twistPotential_add (by omega) (quatStructure_transpose_mul_add n h) hx

/-- **[ABBDeSS12c, (6)], p. 6, distributionally**: `∂_{X_r} E_s + ∂_{X_s} E_r = 0`. -/
theorem eq_6_distribution {r s : Fin 4} (h : r ≠ s) {φ : 𝔼 → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hcs : HasCompactSupport φ) :
    (∫ x, 𝔈 (twistDirac (𝐌 s) (fun y => φ y • (1 : 𝔸)) x * twistFund (𝐌 r) x)) +
      ∫ x, 𝔈 (twistDirac (𝐌 r) (fun y => φ y • (1 : 𝔸)) x * twistFund (𝐌 s) x) = 0 :=
  integral_twistDirac_mul_twistFund_add (quatStructure_transpose_mul_add n h) hφ hcs

/-- **[ABBDeSS12c, p. 6]**: `𝓔_s(Z) = Z_s† / (a_{4n} |Z|^{4n})`. -/
theorem display_p6_kernel (s : Fin 4) (x : 𝔼) :
    qKernel s x = ((sphereArea (4 * n + 4))⁻¹ * (euclideanNorm x ^ (4 * n + 4))⁻¹) •
      qZDagger s x :=
  qKernel_eq_qZDagger s x

/-- **[ABBDeSS12c, Proposition 1], p. 6 (`𝒟ᵀ𝓔 = δ`)**: for a test function `φ`,
`∑_c ⟨∂_{Z_{c−a}} 𝓔_{c−b}, φ⟩ = δ_{ab} φ(0)`, `⟨∂_{Z_s} 𝓔_{s'}, φ⟩ = −∫ (∂_{Z_s} φ) 𝓔_{s'}`. -/
theorem proposition_1 {φ : 𝔼 → ℝ} (hφ : ContDiff ℝ 1 φ) (hcs : HasCompactSupport φ)
    (a b : Fin 4) :
    ∑ c, -qInt volume (fun x => qDiracZ (c - a) (fun y => φ y • (1 : ℍ𝔸)) x * qKernel (c - b) x) =
      if a = b then φ 0 • (1 : ℍ𝔸) else 0 :=
  sum_pairing_qDiracZ_qKernel hφ hcs a b

/-- **[ABBDeSS12c, (9) and p. 8]**: `G₀` is Q-Hermitean monogenic iff `g` is q-Hermitean
monogenic. -/
theorem display_p8_G0 {g : 𝔼 → ℍ𝔸} {x : 𝔼} :
    IsQMonogenicAt (diagG g) x ↔ IsQHMonogenicAt g x :=
  isQMonogenicAt_diagG_iff

/-- **[ABBDeSS12c, p. 8]**: `16 (𝒟ᵀ𝒟†) = diag(Δ_{4n})`. -/
theorem display_p8_laplacian {R : Type*} [Ring R] [Algebra ℝ R]
    (S : QuaternionicDiracWeylSystem R (4 * n + 4)) (a b : Fin 4) :
    (16 : ℝ) • ∑ c, S.hDZ (c - a) * S.hDZDagger (c - b) = if a = b then S.laplacian else 0 :=
  S.circ_hDZ_mul_hDZDagger a b

/-! ## §4: Cauchy integral formulae ([ABBDeSS12c, §4], pp. 8–11) -/

/-- **[ABBDeSS12c, Theorem 1], p. 9**: `∫_Γ [(F 𝒟ᵀ) G + F (𝒟ᵀ G)] dV = ∫_{∂Γ} F 𝒩ᵀ G dS`. -/
theorem theorem_1 (D : SmoothDomain (4 * n + 4)) {U : Set 𝔼} (hU : IsOpen U)
    (hsub : closure (domainInner D) ⊆ U) {f g : Fin 4 → 𝔼 → ℍ𝔸} (hf : ∀ c, QC1 (f c) U)
    (hg : ∀ c, QC1 (g c) U) :
    qIntMat (volume.restrict (domainInner D))
        (fun x => qRightDiracMatT f x * circ4 (fun c => g c x) +
          circ4 (fun c => f c x) * qDiracMatT g x) =
      qIntMat D.surfaceMeasure (fun ζ => circ4 (fun c => f c (𝔢 ζ)) *
        (circ4 (fun s => qNormalZ D s ζ)).transpose * circ4 (fun c => g c (𝔢 ζ))) :=
  qStokes_matrix D hU hsub hf hg

/-- **[ABBDeSS12c, Theorem 2], p. 9 (Q-Hermitean Borel–Pompeiu formula), `Y ∈ Γ⁺`**:
`∫_{∂Γ} 𝓔(Z − V) 𝒩ᵀ(Z) G(X) dS(X) − ∫_Γ 𝓔(Z − V) [𝒟ᵀG(X)] dV(X) = G(Y)`. -/
theorem theorem_2_inner (D : SmoothDomain (4 * n + 4)) {Y : 𝔼} (hY : Y ∈ domainInner D)
    {U : Set 𝔼} (hU : IsOpen U) (hsub : closure (domainInner D) ⊆ U) {g : Fin 4 → 𝔼 → ℍ𝔸}
    (hg : ∀ c, QC1 (g c) U) :
    qIntMat D.surfaceMeasure (fun ζ => circ4 (fun s => qKernel s (𝔢 ζ - Y)) *
        (circ4 (fun s => qNormalZ D s ζ)).transpose * circ4 (fun c => g c (𝔢 ζ))) -
      qIntMat (volume.restrict (domainInner D))
        (fun x => circ4 (fun s => qKernel s (x - Y)) * qDiracMatT g x) =
      circ4 (fun c => g c Y) :=
  qBorelPompeiu_inner D hY hU hsub hg

/-- **[ABBDeSS12c, Theorem 2], p. 9, `Y ∈ Γ⁻`**: the same difference is `O`. -/
theorem theorem_2_outer (D : SmoothDomain (4 * n + 4)) {Y : 𝔼} (hY : Y ∈ domainOuter D)
    {U : Set 𝔼} (hU : IsOpen U) (hsub : closure (domainInner D) ⊆ U) {g : Fin 4 → 𝔼 → ℍ𝔸}
    (hg : ∀ c, QC1 (g c) U) :
    qIntMat D.surfaceMeasure (fun ζ => circ4 (fun s => qKernel s (𝔢 ζ - Y)) *
        (circ4 (fun s => qNormalZ D s ζ)).transpose * circ4 (fun c => g c (𝔢 ζ))) -
      qIntMat (volume.restrict (domainInner D))
        (fun x => circ4 (fun s => qKernel s (x - Y)) * qDiracMatT g x) = 0 :=
  qBorelPompeiu_outer D hY hU hsub hg

/-- **[ABBDeSS12c, p. 10] (proof of Theorem 2)**: `𝒟ᵀ𝓔 = 𝓔𝒟ᵀ = O` off the pole. -/
theorem display_p10_kernel {Y x : 𝔼} (hx : x ≠ Y) (a b : Fin 4) :
    ∑ c, qDiracZ (c - a) (fun y => qKernel (c - b) (y - Y)) x = 0 ∧
      ∑ c, qRightDiracZ (b - c) (fun y => qKernel (a - c) (y - Y)) x = 0 :=
  ⟨qDiracMatT_qKernel_eq_zero hx a b, qKernel_qRightDiracMatT_eq_zero hx a b⟩

/-- **[ABBDeSS12c, Theorem 3], p. 11 (Q-Hermitean Cauchy integral formula)**: for `G`
Q-Hermitean monogenic, `∫_{∂Γ} 𝓔(Z − V) 𝒩ᵀ(Z) G(X) dS(X)` is `G(Y)` in `Γ⁺`, `O` in `Γ⁻`. -/
theorem theorem_3 (D : SmoothDomain (4 * n + 4)) {Y : 𝔼}
    (hY : Y ∈ domainInner D ∨ Y ∈ domainOuter D) {U : Set 𝔼} (hU : IsOpen U)
    (hsub : closure (domainInner D) ⊆ U) {g : Fin 4 → 𝔼 → ℍ𝔸} (hg : ∀ c, QC1 (g c) U)
    (hmon : ∀ x ∈ domainInner D, IsQMonogenicAt g x) :
    qIntMat D.surfaceMeasure (fun ζ => circ4 (fun s => qKernel s (𝔢 ζ - Y)) *
        (circ4 (fun s => qNormalZ D s ζ)).transpose * circ4 (fun c => g c (𝔢 ζ))) =
      if Y ∈ domainInner D then circ4 (fun c => g c Y) else 0 :=
  qCauchy_matrix D hY hU hsub hg hmon

/-- **[ABBDeSS12c, Theorem 4], p. 11 (q-Hermitean Cauchy integral formula)**: for `g`
q-Hermitean monogenic, `∫_{∂Γ} 𝓔(Z − V) 𝒩ᵀ(Z) G₀(X) dS(X)` is `G₀(Y)` in `Γ⁺`, `O` in `Γ⁻`. -/
theorem theorem_4 (D : SmoothDomain (4 * n + 4)) {Y : 𝔼}
    (hY : Y ∈ domainInner D ∨ Y ∈ domainOuter D) {U : Set 𝔼} (hU : IsOpen U)
    (hsub : closure (domainInner D) ⊆ U) {g : 𝔼 → ℍ𝔸} (hg : QC1 g U)
    (hmon : ∀ x ∈ domainInner D, IsQHMonogenicAt g x) :
    qIntMat D.surfaceMeasure (fun ζ => circ4 (fun s => qKernel s (𝔢 ζ - Y)) *
        (circ4 (fun s => qNormalZ D s ζ)).transpose * circ4 (fun c => diagG g c (𝔢 ζ))) =
      if Y ∈ domainInner D then circ4 (fun c => diagG g c Y) else 0 :=
  qCauchy_diagG D hY hU hsub hg hmon

/-! ## §5: A Martinelli–Bochner type formula ([ABBDeSS12c, §5], pp. 11–13) -/

/-- **[ABBDeSS12c, (10)], p. 11**: `∑_s [∫_{∂Γ} 𝓔_s 𝒩_s g dS − ∫_Γ 𝓔_s (∂_{Z_s} g) dV] = g(Y)`. -/
theorem eq_10 (D : SmoothDomain (4 * n + 4)) {Y : 𝔼} (hY : Y ∈ domainInner D) {U : Set 𝔼}
    (hU : IsOpen U) (hsub : closure (domainInner D) ⊆ U) {g : 𝔼 → ℍ𝔸} (hg : QC1 g U) :
    ∑ s, (qInt D.surfaceMeasure (fun ζ => qKernel s (𝔢 ζ - Y) * qNormalZ D s ζ * g (𝔢 ζ)) -
      qInt (volume.restrict (domainInner D)) (fun x => qKernel s (x - Y) * qDiracZ s g x)) =
        g Y :=
  qBorelPompeiu_diag D hY hU hsub hg

/-- **[ABBDeSS12c, p. 11]**:
`lim_{R→0} ∫_{Γ∖B(Y,R)} 𝓔_s [∂_{Z_s} g] dV = ∫_Γ 𝓔_s [∂_{Z_s} g] dV`. -/
theorem display_p11_limit (D : SmoothDomain (4 * n + 4)) {Y : 𝔼} {U : Set 𝔼} (hU : IsOpen U)
    (hsub : closure (domainInner D) ⊆ U) {g : 𝔼 → ℍ𝔸} (hg : QC1 g U) (s : Fin 4) :
    Tendsto (fun R => qCoord (qInt (volume.restrict (domainInner D \ euclideanBall Y R))
        (fun x => qKernel s (x - Y) * qDiracZ s g x))) (𝓝[>] 0)
      (𝓝 (qCoord (qInt (volume.restrict (domainInner D))
        (fun x => qKernel s (x - Y) * qDiracZ s g x)))) :=
  tendsto_qInt_sdiff_ball D hU hsub hg s s

/-- **[ABBDeSS12c, p. 12]**: `∑_s [𝓔_s(Z − V) ∂_{Z_s}] = 0` for `Z ≠ V`. -/
theorem display_p12_sum {Y x : 𝔼} (hx : x ≠ Y) :
    ∑ s, qRightDiracZ s (fun y => qKernel s (y - Y)) x = 0 :=
  sum_qRightDiracZ_qKernel hx

/-- **[ABBDeSS12c, p. 12]**: `lim_{R→0} ∑_{s=1}^3 ∫_{∂B(Y,R)} 𝓔_s 𝒩_s g dS = ¾ g(Y)`. -/
theorem display_p12_three_quarters {g : 𝔼 → ℍ𝔸} {U : Set 𝔼} (hU : IsOpen U) {Y : 𝔼}
    (hYU : Y ∈ U) (hg : ∀ w, ContinuousOn (cliffordCoordinates fun y => qPart w (g y)) U) :
    Tendsto (fun R => qCoord (qSphereFlux Y R 1 1 g + qSphereFlux Y R 2 2 g +
      qSphereFlux Y R 3 3 g)) (𝓝[>] 0) (𝓝 (qCoord ((3 / 4 : ℝ) • g Y))) :=
  tendsto_qSphereFlux_three_quarters hU hYU hg

/-- **[ABBDeSS12c, p. 13] (the `1/4` formula)**: `lim_{R→0} ∫_{Γ∖B(Y,R)} [𝓔₀ ∂_{Z₀}] g dV`
exists and `∫_{∂Γ} 𝓔₀ 𝒩₀ g dS − ∫_Γ 𝓔₀ [∂_{Z₀} g] dV − lim_{R→0} ∫_{Γ∖B(Y,R)} [𝓔₀ ∂_{Z₀}] g dV
= ¼ g(Y)`. -/
theorem display_p13_one_quarter (D : SmoothDomain (4 * n + 4)) {Y : 𝔼} (hY : Y ∈ domainInner D)
    {U : Set 𝔼} (hU : IsOpen U) (hsub : closure (domainInner D) ⊆ U) {g : 𝔼 → ℍ𝔸}
    (hg : QC1 g U) :
    Tendsto (fun R => qCoord (qInt (volume.restrict (domainInner D \ euclideanBall Y R))
        (fun x => qRightDiracZ 0 (fun y => qKernel 0 (y - Y)) x * g x))) (𝓝[>] 0)
      (𝓝 (qCoord (qInt D.surfaceMeasure (fun ζ => qKernel 0 (𝔢 ζ - Y) * qNormalZ D 0 ζ * g (𝔢 ζ)) -
        qInt (volume.restrict (domainInner D)) (fun x => qKernel 0 (x - Y) * qDiracZ 0 g x) -
          (1 / 4 : ℝ) • g Y))) :=
  tendsto_quarter_formula D hY hU hsub hg

/-- **[ABBDeSS12c, Remark 1], p. 13**: the `(a, 0)` entries, `a = 1, 2, 3`, of the Borel–Pompeiu
formula for `G₀` vanish, in `Γ⁺` and in `Γ⁻`: for `a = 1`,
`∫_{∂Γ} [𝓔₁𝒩₀ + 𝓔₀𝒩₃ + 𝓔₃𝒩₂ + 𝓔₂𝒩₁] g = ∫_Γ [𝓔₁∂_{Z₀}g + 𝓔₀∂_{Z₃}g + 𝓔₃∂_{Z₂}g + 𝓔₂∂_{Z₁}g]`. -/
theorem remark_1 (D : SmoothDomain (4 * n + 4)) {Y : 𝔼}
    (hY : Y ∈ domainInner D ∨ Y ∈ domainOuter D) {U : Set 𝔼} (hU : IsOpen U)
    (hsub : closure (domainInner D) ⊆ U) {g : 𝔼 → ℍ𝔸} (hg : QC1 g U) {a : Fin 4} (ha : a ≠ 0) :
    ∑ c, (qInt D.surfaceMeasure (fun ζ => qKernel (a - c) (𝔢 ζ - Y) * qNormalZ D (0 - c) ζ *
      g (𝔢 ζ)) - qInt (volume.restrict (domainInner D))
        (fun x => qKernel (a - c) (x - Y) * qDiracZ (0 - c) g x)) = 0 :=
  qBorelPompeiu_offdiag D hY hU hsub hg ha

end CliffordAnalysis.ABBDeSS12c
