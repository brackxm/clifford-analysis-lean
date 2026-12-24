/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Quaternionic.QuaternionicMatrixCauchy
public import CliffordAnalysis.Quaternionic.QuaternionicMatrixHilbert

/-!
# The comparator challenge: [ABBDeSS13]

Generated from `CliffordAnalysis/Literature/AbreuBlayaEtAl2013QuaternionicMatrixHilbert.lean`, not written by hand:
its statements, word for word, with `sorry`, importing what it imports.
-/

public section

open Filter MeasureTheory Set Topology

open ClassicalAnalysis

open scoped TensorProduct NNReal Quaternion

open Classical

namespace CliffordAnalysis.Comparator.ABBDeSS13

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
    qScalar (x * qDagger x) = ∑ A, Quaternion.normSq (qCoeff A x) := sorry

/-- **[ABBDeSS13, Definition 1], p. 3**: the quaternionic Witt basis,
`f_l = e_{4l−3} − i e_{4l−2} − j e_{4l−1} − k e_{4l}`. -/
theorem definition_1 (l : Fin (n + 1)) :
    wittF 0 l = qe l 0 ⊗ₜ 1 - qu 1 * (qe l 1 ⊗ₜ 1) - qu 2 * (qe l 2 ⊗ₜ 1) - qu 3 * (qe l 3 ⊗ₜ 1) := sorry

/-- **[ABBDeSS13, (1)], p. 4**: `X_r² = −|X|²` and `{X_r, X_s} = 0` for `r ≠ s`. -/
theorem eq_1 {r s : Fin 4} (h : r ≠ s) (x : 𝔼) :
    twistVec (𝐌 r) x * twistVec (𝐌 r) x = algebraMap ℝ 𝔸 (-euclideanNormSq x) ∧
      twistVec (𝐌 r) x * twistVec (𝐌 s) x + twistVec (𝐌 s) x * twistVec (𝐌 r) x = 0 := sorry

/-- **[ABBDeSS13, p. 4]**: `∂_{X_r}² = −Δ` and `{∂_{X_r}, ∂_{X_s}} = 0` for `r ≠ s`. -/
theorem display_p4_dirac {R : Type*} [Ring R] [Algebra ℝ R]
    (S : QuaternionicDiracWeylSystem R (4 * n + 4)) {r s : Fin 4} (h : r ≠ s) :
    S.hDX r * S.hDX r = -S.laplacian ∧ S.hDX r * S.hDX s + S.hDX s * S.hDX r = 0 := sorry

/-- **[ABBDeSS13, p. 4]**: `Z_s = ∑_l f_l^s (x_{4l−3} ± i x_{4l−2} ± j x_{4l−1} ± k x_{4l})`. -/
theorem display_p4_Z (s : Fin 4) (x : 𝔼) :
    qZ s x = ∑ l, wittF s l *
      ((1 : 𝔸) ⊗ₜ ∑ t, ((qSign s t : ℝ) * x (quatIndex n (l, t))) • qb t) := sorry

/-- **[ABBDeSS13, p. 5]**: `∑_s Z_s Z_s† = ∑_s Z_s† Z_s = 16 |X|²`. -/
theorem display_p5_ZZdagger (x : 𝔼) :
    ∑ s, qZ s x * qZDagger s x = ((16 * euclideanNormSq x) • (1 : 𝔸)) ⊗ₜ (1 : ℍ[ℝ]) ∧
      ∑ s, qZDagger s x * qZ s x = ((16 * euclideanNormSq x) • (1 : 𝔸)) ⊗ₜ (1 : ℍ[ℝ]) := sorry

/-- **[ABBDeSS13, p. 5]**: `Δ = 16 ∑_s ∂_{Z_s} ∂_{Z_s}† = 16 ∑_s ∂_{Z_s}† ∂_{Z_s}`. -/
theorem display_p5_laplacian {R : Type*} [Ring R] [Algebra ℝ R]
    (S : QuaternionicDiracWeylSystem R (4 * n + 4)) :
    (16 : ℝ) • ∑ s, S.hDZ s * S.hDZDagger s = S.laplacian ∧
      (16 : ℝ) • ∑ s, S.hDZDagger s * S.hDZ s = S.laplacian := sorry

/-- **[ABBDeSS13, Definition 2], p. 5**: the systems `∂_{Z_s} f = 0` and `∂_{X_r} f = 0` are
equivalent. -/
theorem definition_2 {g : 𝔼 → ℍ𝔸} {x : 𝔼} : IsQHMonogenicAt g x ↔ ∀ r, qDiracX r g x = 0 := sorry

/-- **[ABBDeSS13, p. 5]**: a q-Hermitean monogenic function is monogenic and harmonic. -/
theorem definition_2_harmonic {g : 𝔼 → ℍ𝔸} {Ω : Set 𝔼} (hΩ : IsOpen Ω) (hg : QC1 g Ω)
    (hmon : ∀ x ∈ Ω, IsQHMonogenicAt g x) (w : Fin 4) :
    SmoothMonogenicOnNhd (fun y => qPart w (g y)) Ω ∧
      InnerProductSpace.HarmonicOnNhd (cliffordCoordinatesL2 fun y => qPart w (g y))
        ((euclideanSpaceEquiv (4 * n + 4)) ⁻¹' Ω) := sorry

/-- **[ABBDeSS13, p. 5]**: `∂_{X_r} E_r = δ`: `−∫ (∂_{X_r} φ) E_r = φ(0)` for a test function. -/
theorem display_p5_delta (r : Fin 4) {φ : 𝔼 → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hcs : HasCompactSupport φ) :
    -∫ x, euclideanCliffordCoordinateEquiv (4 * n + 4)
        (twistDirac (𝐌 r) (fun y => φ y • (1 : 𝔸)) x * twistFund (𝐌 r) x) =
      euclideanCliffordCoordinateEquiv (4 * n + 4) (φ 0 • (1 : 𝔸)) := sorry

/-- **[ABBDeSS13, p. 5]**: `𝓔_s(Z) = Z_s† / (a_{4n} |Z|^{4n})`. -/
theorem display_p5_kernel (s : Fin 4) (x : 𝔼) :
    qKernel s x = ((sphereArea (4 * n + 4))⁻¹ * (euclideanNorm x ^ (4 * n + 4))⁻¹) •
      qZDagger s x := sorry

/-- **[ABBDeSS13, Theorem 1], p. 6**: `𝒟ᵀ𝓔 = 𝓔𝒟ᵀ = δ`, on test functions:
`∑_c ⟨∂_{Z_{c−a}} 𝓔_{c−b}, φ⟩ = ∑_c ⟨𝓔_{a−c} ∂_{Z_{b−c}}, φ⟩ = δ_{ab} φ(0)`. -/
theorem theorem_1 {φ : 𝔼 → ℝ} (hφ : ContDiff ℝ 1 φ) (hcs : HasCompactSupport φ) (a b : Fin 4) :
    ∑ c, -qInt volume (fun x => qDiracZ (c - a) (fun y => φ y • (1 : ℍ𝔸)) x * qKernel (c - b) x) =
        (if a = b then φ 0 • (1 : ℍ𝔸) else 0) ∧
      ∑ c, -qInt volume (fun x => qKernel (a - c) x *
        qRightDiracZ (b - c) (fun y => φ y • (1 : ℍ𝔸)) x) = if a = b then φ 0 • (1 : ℍ𝔸) else 0 := sorry

/-- **[ABBDeSS13, (2)], p. 6**: `G = circ(g₀, g₁, g₂, g₃)`, the entry `(a, b)` being `g_{a−b}`. -/
theorem eq_2 {β : Type*} (g : Fin 4 → β) (a b : Fin 4) : circ4 g a b = g (a - b) := sorry

/-- **[ABBDeSS13, Definition 3 and (3)], p. 7**: `𝒟ᵀG = O` iff the printed system
`∑_c ∂_{Z_{c−a}} g_c = 0`, `a = 0, …, 3`, holds. -/
theorem definition_3 {g : Fin 4 → 𝔼 → ℍ𝔸} {x : 𝔼} :
    IsQMonogenicAt g x ↔ ∀ a, ∑ c, qDiracZ (c - a) (g c) x = 0 := sorry

/-- **[ABBDeSS13, (4)], p. 7**: `G₀` is Q-Hermitean monogenic iff `g` is q-Hermitean
monogenic. -/
theorem eq_4 {g : 𝔼 → ℍ𝔸} {x : 𝔼} : IsQMonogenicAt (diagG g) x ↔ IsQHMonogenicAt g x := sorry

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
      if Y ∈ domainInner D then circ4 (fun c => g c Y) else 0 := sorry

/-- **[ABBDeSS13, (5) and p. 9]**: the Q-Hermitean Cauchy transform `C[G]` of a continuous
circulant `G` is Q-Hermitean monogenic in `ℝ^{4n} ∖ Γ` and vanishes at infinity. -/
theorem eq_5 {D : SmoothDomain (4 * n + 4)} {G : Fin 4 → 𝔼₂ → ℍ𝔸} (hG : ∀ c, QCont D (G c))
    {Y : 𝔼} (hY : Y ∉ domainBoundary D) (a : Fin 4) :
    qCauchyMat D G Y = circ4 (fun a => qCauchyCol D G a Y) ∧ IsQMonogenicAt (qCauchyCol D G) Y ∧
      Tendsto (fun Y => qCoord (qCauchyCol D G a Y)) (cocompact 𝔼) (𝓝 0) := sorry

/-- **[ABBDeSS13, (6)], p. 9**: `C_{r,s} g(Y) = ∫_Γ E_r(X − Y) n_s(X) g(X) dS(X)`. -/
theorem eq_6 (D : SmoothDomain (4 * n + 4)) (r s : Fin 4) (g : 𝔼₂ → ℍ𝔸) (Y : 𝔼) :
    qTwistCauchy D (𝐌 r) (𝐌 s) g Y =
      qInt D.surfaceMeasure (fun ζ => qE r (𝔢 ζ - Y) * qNormal D s ζ * g ζ) := sorry

/-- **[ABBDeSS13, Lemma 1], p. 9**: in `ℝ^{4n} ∖ Γ`, (i) `∂_{Y_r} C_{r,s} g = 0` and
(ii) `∂_{Y_r} C_{s,t} g + ∂_{Y_s} C_{r,t} g = 0`. -/
theorem lemma_1 {D : SmoothDomain (4 * n + 4)} {g : 𝔼₂ → ℍ𝔸} (hg : QCont D g) {Y : 𝔼}
    (hY : Y ∉ domainBoundary D) (r s t : Fin 4) :
    qDiracX r (qTwistCauchy D (𝐌 r) (𝐌 s) g) Y = 0 ∧
      qDiracX r (qTwistCauchy D (𝐌 s) (𝐌 t) g) Y +
        qDiracX s (qTwistCauchy D (𝐌 r) (𝐌 t) g) Y = 0 := sorry

/-- **[ABBDeSS13, p. 9]**: `C[G] = ¼ circ(C₀₀ + C₁₁ + C₂₂ + C₃₃, C₀₀ − C₂₂ + j(C₁₃ + C₃₁),
C₀₀ − C₁₁ + C₂₂ − C₃₃, C₀₀ − C₂₂ − j(C₁₃ + C₃₁))[G]`, and for `G₀` the same column applied to
`g`. -/
theorem display_p9_circ {D : SmoothDomain (4 * n + 4)} {Y : 𝔼} (hY : Y ∉ domainBoundary D)
    {G : Fin 4 → 𝔼₂ → ℍ𝔸} (hG : ∀ c, QCont D (G c)) {g : 𝔼₂ → ℍ𝔸} (hg : QCont D g) :
    qCauchyMat D G Y = circ4 (fun a => ∑ c, qComb (fun r s => qTwistCauchy D (𝐌 r) (𝐌 s) (G c) Y)
      (a - c)) ∧
      qCauchyMat D (fun c => if c = 0 then g else 0) Y = circ4 (fun a => qCauchyCoeff D a g Y) := sorry

/-- **[ABBDeSS13, (7)–(9)], p. 10**: `C[G₀]` is diagonal iff `C₀₀ g = C₂₂ g`,
`C₁₃ g = −C₃₁ g` and `2 C₀₀ g = C₁₁ g + C₃₃ g`. -/
theorem eq_7_8_9 (D : SmoothDomain (4 * n + 4)) (g : 𝔼₂ → ℍ𝔸) (Y : 𝔼) :
    (qCauchyCol D (fun c => if c = 0 then g else 0) 1 Y = 0 ∧
      qCauchyCol D (fun c => if c = 0 then g else 0) 2 Y = 0 ∧
      qCauchyCol D (fun c => if c = 0 then g else 0) 3 Y = 0) ↔
    (qTwistCauchy D (𝐌 0) (𝐌 0) g Y = qTwistCauchy D (𝐌 2) (𝐌 2) g Y ∧
      qTwistCauchy D (𝐌 1) (𝐌 3) g Y = -qTwistCauchy D (𝐌 3) (𝐌 1) g Y ∧
      (2 : ℝ) • qTwistCauchy D (𝐌 0) (𝐌 0) g Y =
        qTwistCauchy D (𝐌 1) (𝐌 1) g Y + qTwistCauchy D (𝐌 3) (𝐌 3) g Y) := sorry

/-- **[ABBDeSS13, (10)], p. 10**: under (7)–(9), `C[G₀] = circ(C₂₂ g) = circ(C₀₀ g) =
½ circ(C₁₁ g + C₃₃ g)`. -/
theorem eq_10 {D : SmoothDomain (4 * n + 4)} {g : 𝔼₂ → ℍ𝔸} {Y : 𝔼}
    (h7 : qTwistCauchy D (𝐌 0) (𝐌 0) g Y = qTwistCauchy D (𝐌 2) (𝐌 2) g Y)
    (h9 : (2 : ℝ) • qTwistCauchy D (𝐌 0) (𝐌 0) g Y =
      qTwistCauchy D (𝐌 1) (𝐌 1) g Y + qTwistCauchy D (𝐌 3) (𝐌 3) g Y) :
    qCauchyCol D (fun c => if c = 0 then g else 0) 0 Y = qTwistCauchy D (𝐌 2) (𝐌 2) g Y ∧
      qCauchyCol D (fun c => if c = 0 then g else 0) 0 Y = qTwistCauchy D (𝐌 0) (𝐌 0) g Y ∧
      qCauchyCol D (fun c => if c = 0 then g else 0) 0 Y = (1 / 2 : ℝ) •
        (qTwistCauchy D (𝐌 1) (𝐌 1) g Y + qTwistCauchy D (𝐌 3) (𝐌 3) g Y) := sorry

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
      qDiracX 3 (qTwistCauchy D (𝐌 1) (𝐌 1) g) Y = 0 := sorry

/-! ## §4: The Q-Hermitean Hilbert transform ([ABBDeSS13, §4], pp. 10–13) -/

/-- **[ABBDeSS13, Lemma 2], p. 11, the principal value**: for `α`-Hölder `g`,
`2 ∫_{|X − U| > ε} E_r(X − U) n_s(X) g(X) dS(X) → H_{r,s} g(U)` as `ε → 0`. -/
theorem lemma_2_pv {D : SmoothDomain (4 * n + 4)} {ν : ℝ≥0} (hν : 0 < ν) (hν1 : ν ≤ 1)
    (r s : Fin 4) {g : 𝔼₂ → ℍ𝔸} (hg : QHolder D ν g) {ξ : 𝔼₂} (hξ : ξ ∈ D.boundary) :
    Tendsto (fun ε => (2 : ℝ) • qCoord (qTwistCauchyTrunc D (𝐌 r) (𝐌 s) g ξ ε)) (𝓝[>] 0)
      (𝓝 (qCoord (qTwistHilbert D (𝐌 r) (𝐌 s) g ξ))) := sorry

/-- **[ABBDeSS13, Lemma 2], p. 11**: for `α`-Hölder `g`, `C^±_{r,s} g(U) =
p.v.∫ E_r(X − U) n_s g dS ∓ ½ n_r n_s g(U)`; here `qTwistDensity = −n_r n_s g`. -/
theorem lemma_2 {D : SmoothDomain (4 * n + 4)} {ν : ℝ≥0} (hν : 0 < ν) (hν1 : ν ≤ 1)
    (r s : Fin 4) {g : 𝔼₂ → ℍ𝔸} (hg : QHolder D ν g) {ξ : 𝔼₂} (hξ : ξ ∈ D.boundary) :
    Tendsto (fun Y => qCoord (qTwistCauchy D (𝐌 r) (𝐌 s) g Y)) (𝓝[domainInner D] (𝔢 ξ))
      (𝓝 (qCoord ((2 : ℝ)⁻¹ • qTwistDensity D (𝐌 r) (𝐌 s) g ξ +
        (2 : ℝ)⁻¹ • qTwistHilbert D (𝐌 r) (𝐌 s) g ξ))) ∧
    Tendsto (fun Y => qCoord (qTwistCauchy D (𝐌 r) (𝐌 s) g Y)) (𝓝[domainOuter D] (𝔢 ξ))
      (𝓝 (qCoord (-((2 : ℝ)⁻¹ • qTwistDensity D (𝐌 r) (𝐌 s) g ξ) +
        (2 : ℝ)⁻¹ • qTwistHilbert D (𝐌 r) (𝐌 s) g ξ))) := sorry

/-- **[ABBDeSS13, Lemma 3], p. 11**: `(C_{r,s} + C_{s,r})^± g(U) =
p.v.∫ (E_r n_s + E_s n_r) g dS ± δ_{rs} g(U)`. -/
theorem lemma_3 {D : SmoothDomain (4 * n + 4)} {ν : ℝ≥0} (hν : 0 < ν) (hν1 : ν ≤ 1)
    (r s : Fin 4) {g : 𝔼₂ → ℍ𝔸} (hg : QHolder D ν g) {ξ : 𝔼₂} (hξ : ξ ∈ D.boundary) :
    Tendsto (fun Y => qCoord (qTwistCauchy D (𝐌 r) (𝐌 s) g Y + qTwistCauchy D (𝐌 s) (𝐌 r) g Y))
      (𝓝[domainInner D] (𝔢 ξ)) (𝓝 (qCoord ((2 : ℝ)⁻¹ • (qTwistHilbert D (𝐌 r) (𝐌 s) g ξ +
        qTwistHilbert D (𝐌 s) (𝐌 r) g ξ) + if r = s then g ξ else 0))) ∧
    Tendsto (fun Y => qCoord (qTwistCauchy D (𝐌 r) (𝐌 s) g Y + qTwistCauchy D (𝐌 s) (𝐌 r) g Y))
      (𝓝[domainOuter D] (𝔢 ξ)) (𝓝 (qCoord ((2 : ℝ)⁻¹ • (qTwistHilbert D (𝐌 r) (𝐌 s) g ξ +
        qTwistHilbert D (𝐌 s) (𝐌 r) g ξ) - if r = s then g ξ else 0))) := sorry

/-- **[ABBDeSS13, Corollary 1], p. 12**: under (8)–(9) in `ℝ^{4n} ∖ Γ`, for `α`-Hölder `g`,
`C₀₀ g = C₁₁ g = C₃₃ g` in `ℝ^{4n} ∖ Γ` (with (7) and (10) the paper's `C[G₀] = circ(C_{r,r} g)`). -/
theorem corollary_1 {D : SmoothDomain (4 * n + 4)} {ν : ℝ≥0} (hν : 0 < ν) (hν1 : ν ≤ 1)
    {g : 𝔼₂ → ℍ𝔸} (hg : QHolder D ν g)
    (h8 : ∀ Y ∉ domainBoundary D,
      qTwistCauchy D (𝐌 1) (𝐌 3) g Y = -qTwistCauchy D (𝐌 3) (𝐌 1) g Y)
    (h9 : ∀ Y ∉ domainBoundary D, (2 : ℝ) • qTwistCauchy D (𝐌 0) (𝐌 0) g Y =
      qTwistCauchy D (𝐌 1) (𝐌 1) g Y + qTwistCauchy D (𝐌 3) (𝐌 3) g Y) :
    (∀ Y ∉ domainBoundary D, qTwistCauchy D (𝐌 0) (𝐌 0) g Y = qTwistCauchy D (𝐌 1) (𝐌 1) g Y) ∧
      ∀ Y ∉ domainBoundary D, qTwistCauchy D (𝐌 0) (𝐌 0) g Y = qTwistCauchy D (𝐌 3) (𝐌 3) g Y := sorry

/-- **[ABBDeSS13, (11)], p. 12**: `H[G] = ¼ circ(H₀₀ + H₁₁ + H₂₂ + H₃₃, H₀₀ − H₂₂ + j(H₁₃ + H₃₁),
H₀₀ − H₁₁ + H₂₂ − H₃₃, H₀₀ − H₂₂ − j(H₁₃ + H₃₁))[G]`, on first columns. -/
theorem eq_11 (D : SmoothDomain (4 * n + 4)) (G : Fin 4 → 𝔼₂ → ℍ𝔸) (a : Fin 4) (ξ : 𝔼₂) :
    qHilbertCol D G a ξ =
      ∑ c, qComb (fun r s => qTwistHilbert D (𝐌 r) (𝐌 s) (G c) ξ) (a - c) := sorry

/-- **[ABBDeSS13, Theorem 3], p. 12**: for `G ∈ C^{0,α}(Γ)`, `0 < α ≤ 1`,
`C^±[G](U) = ½(H[G](U) ± G(U))`. -/
theorem theorem_3 {D : SmoothDomain (4 * n + 4)} {ν : ℝ≥0} (hν : 0 < ν) (hν1 : ν ≤ 1)
    {G : Fin 4 → 𝔼₂ → ℍ𝔸} (hG : ∀ c, QHolder D ν (G c)) (a : Fin 4) {ξ : 𝔼₂}
    (hξ : ξ ∈ D.boundary) :
    Tendsto (fun Y => qCoord (qCauchyCol D G a Y)) (𝓝[domainInner D] (𝔢 ξ))
      (𝓝 (qCoord ((2 : ℝ)⁻¹ • (qHilbertCol D G a ξ + G a ξ)))) ∧
    Tendsto (fun Y => qCoord (qCauchyCol D G a Y)) (𝓝[domainOuter D] (𝔢 ξ))
      (𝓝 (qCoord ((2 : ℝ)⁻¹ • (qHilbertCol D G a ξ - G a ξ)))) := sorry

/-- **[ABBDeSS13, Corollary 2], p. 12**: for `g ∈ C^{0,α}(Γ)`, `C^±[G₀] = ½(H[G₀] ± G₀)`. -/
theorem corollary_2 {D : SmoothDomain (4 * n + 4)} {ν : ℝ≥0} (hν : 0 < ν) (hν1 : ν ≤ 1)
    {g : 𝔼₂ → ℍ𝔸} (hg : QHolder D ν g) (a : Fin 4) {ξ : 𝔼₂} (hξ : ξ ∈ D.boundary) :
    Tendsto (fun Y => qCoord (qCauchyCol D ![g, 0, 0, 0] a Y)) (𝓝[domainInner D] (𝔢 ξ))
      (𝓝 (qCoord ((2 : ℝ)⁻¹ • (qHilbertCol D ![g, 0, 0, 0] a ξ + ![g, 0, 0, 0] a ξ)))) ∧
    Tendsto (fun Y => qCoord (qCauchyCol D ![g, 0, 0, 0] a Y)) (𝓝[domainOuter D] (𝔢 ξ))
      (𝓝 (qCoord ((2 : ℝ)⁻¹ • (qHilbertCol D ![g, 0, 0, 0] a ξ - ![g, 0, 0, 0] a ξ)))) := sorry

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
          ‖euclideanCliffordCoordinateEquiv _ (qPart w (qHilbertCol D G a ξ))‖ ≤ C * (M + L) := sorry

/-- **[ABBDeSS13, Theorem 4 (ii)], p. 13**: `H² = I` on `C^{0,α}(Γ)`, `0 < α < 1`. -/
theorem theorem_4_ii {D : SmoothDomain (4 * n + 4)} {ν : ℝ≥0} (hν : 0 < ν) (hν1 : ν < 1)
    {G : Fin 4 → 𝔼₂ → ℍ𝔸} (hG : ∀ c, QHolder D ν (G c)) (a : Fin 4) {ξ : 𝔼₂}
    (hξ : ξ ∈ D.boundary) : qHilbertCol D (qHilbertCol D G) a ξ = G a ξ := sorry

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
      (LinearMap.range (involutionMinus (qHilbertMatOp D hν hν1))) := sorry

/-- **[ABBDeSS13, p. 13]**: `P G = ½(H[G] + G)` is the interior boundary value of `C[G]` and
`Q G = ½(G − H[G])` minus the exterior one (Theorem 3). -/
theorem display_p13_values {D : SmoothDomain (4 * n + 4)} {ν : ℝ≥0} (hν : 0 < ν) (hν1 : ν < 1)
    (G : Fin 4 → QHolderDensity D ν) (a : Fin 4) {ξ : 𝔼₂} (hξ : ξ ∈ D.boundary) :
    involutionPlus (qHilbertMatOp D hν hν1) G a ξ =
        (2 : ℝ)⁻¹ • (qHilbertCol D (fun c => G c) a ξ + G a ξ) ∧
      involutionMinus (qHilbertMatOp D hν hν1) G a ξ =
        (2 : ℝ)⁻¹ • (G a ξ - qHilbertCol D (fun c => G c) a ξ) := sorry

end CliffordAnalysis.Comparator.ABBDeSS13
