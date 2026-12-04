/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedPower.FueterSceQianFourier
public import ClassicalAnalysis.RadialDistribution.FinitePartHomogeneous

/-!
# Qian's even-dimensional Fueter–Sce theorem on `x^{−k}` with the finite parts

[DDG23, (3.1)–(3.3), Theorem 4.4, `ℓ = −k`] for `n` even, `m = n + 1` odd, and every `k`: the
distribution `[x^{−k}]_S` of `GeneralizedPower/FueterSceQianFourier.lean`, the distributional derivative
`((−1)^{k−1}/(k−1)!) ∂₀^{k−1}[x^{−1}]_S`, is the finite-part regularization of [BDKS05, §5],

`⟨[x^{−k}]_S, χ⟩ = ⟨Fp r₊^{n−k}, ∫_{S^n} [ω^{−k}]_S χ(rω) dσ(ω)⟩`,

the radial finite part of the angular part `[ω^{−k}]_S` of `[x^{−k}]_S`; for `k ≤ n` this is the
function `[x^{−k}]_S`, for `k > n` a finite part with the Taylor polynomial of degree `< k − n − 1`
subtracted and no logarithmic term. Both sides are homogeneous of degree `−k` and of parity `(−1)^k`,
and agree off the origin; that no multiple of `∂^βδ`, `|β| = k − m`, separates them is the parity
argument of [BDKS05, Theorem 5.1], carried out on the `ε`-boundary terms
(`ClassicalAnalysis/RadialDistribution/FinitePartHomogeneous.lean`).

* `fueterSceQian_zpow_neg_coordinate_eq_finitePart` — **the identification**: for every Schwartz `χ`
  on the inner-product model `CKInner n` of `ℝ^{n+1}` and every linear isometry `L` onto
  `EuclideanSpace ℝ (Fin (n + 1))`, the finite part of `[x^{−(j+1)}]_S ∘ L⁻¹` against `χ ∘ L⁻¹` is
  `((−1)^j/j!) (−1)^j ∫ [x^{−1}]_S ∂₀^j χ`;
* `fueterSceQian_zpow_neg_coordinate_finitePart` — **[DDG23, Theorem 4.4] for `ℓ = −k`, `n` even, with
  the finite parts**: the finite part `[x^{−k}]_S` has the Fourier transform
  `((−1)^{k−1}/(k−1)!) (−i π^{(1−n)/2} Γ((n+1)/2)) (2πiξ₀)^{k−1} ⟨ξ, m_S⟩/|ξ|^{n+1}`, and the multiplier
  `(2π|ξ|)^{n−1}` sends that to `λₙ ((−1)^{k−1}/(k−1)!) ∂₀^{k−1}(⟨x, m_S⟩/|x|^{n+1})`, the `S`-th
  coordinate of `P^{(−k)}`, as a distributional derivative.

The image `P^{(−k)}` is left as the distributional derivative: `∂₀^{k−1}(⟨x, m_S⟩/|x|^{n+1})` is
homogeneous of degree `−(n + k − 1)` with the parity `(−1)^k`, which is not `(−1)^{n+k−1}` for `n`
even, so the parity argument does not apply to it. As in `GeneralizedPower/FueterSceQianFourier.lean`,
the source's factor `(−1)^{(1−n)/2} sgn(−x₀)^{n−1}` is left out.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Set MeasureTheory Real
open scoped ContDiff InnerProductSpace

namespace CliffordAnalysis

open ClassicalAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv n

open scoped Nat SchwartzMap in
open LineDeriv in
/-- **The distribution `[x^{−k}]_S` is the finite part** [DDG23, Theorem 4.4; BDKS05, §5, Theorem 5.1],
`n` even, `k = j + 1`, every `j`: read in `ℝ^{n+1}` through a linear isometry `L`,
`⟨Fp r₊^{n−k}, ∫_{S^n} [ω^{−k}]_S χ(rω) dσ(ω)⟩ = ((−1)^j/j!) (−1)^j ∫ [x^{−1}]_S ∂₀^j χ`, the
distributional derivative `((−1)^j/j!) ∂₀^j [x^{−1}]_S` of the library's statement. -/
theorem fueterSceQian_zpow_neg_coordinate_eq_finitePart (S : Finset (Fin n)) (j : ℕ) (hn : Even n)
    (hn1 : 1 ≤ n) (L : CKInner n ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1))) (χ : 𝓢(CKInner n, ℂ)) :
    homogeneousFinitePart (j + 1)
        (fun y => ((𝔈 (ckParavectorInv (ckInnerEquiv n (L.symm y)) ^ (j + 1)) S : ℝ) : ℂ))
        (fun y => χ (L.symm y)) =
      ((-1) ^ j / (j ! : ℂ)) * ((-1) ^ j * ∫ x, ((𝔈 (ckParavectorInv (ckInnerEquiv n x)) S : ℝ) : ℂ) *
        ((fun ψ : 𝓢(CKInner n, ℂ) => ∂_{(ckInnerEquiv n).symm ((1 : ℝ), (0 : EuclideanPoint n))} ψ)^[j]
          χ) x) := by
  set e : CKInner n := (ckInnerEquiv n).symm ((1 : ℝ), (0 : EuclideanPoint n)) with he
  have hodd : Odd (n + 1) := hn.add_one
  have hjf : (j ! : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos j).ne'
  have hm1 : ((-1 : ℂ) ^ j) * ((-1) ^ j) = 1 := by rw [← mul_pow]; norm_num
  have key := homogeneousFinitePart_innerNormSqInvDeriv_comp hodd (by omega) L e (ckCoordVec S) j χ
  rw [homogeneousFinitePart_congr (h₂ := fun y => ((-1) ^ j / (j ! : ℂ)) *
      innerNormSqInvDeriv e (ckCoordVec S) j (L.symm y)) (fun y hy => by
        have hp : L.symm y ≠ 0 := (L.symm.map_ne_zero_iff).2 hy
        rw [innerNormSqInvDeriv_ckCoordVec S j hp]
        set X : ℂ := ((𝔈 (ckParavectorInv (ckInnerEquiv n (L.symm y)) ^ (j + 1)) S : ℝ) : ℂ)
        rw [show (-1 : ℂ) ^ j / (j ! : ℂ) * ((-1) ^ j * (j ! : ℂ) * X) =
          ((-1) ^ j * (-1) ^ j) * ((j ! : ℂ) / j !) * X by ring, hm1, div_self hjf, one_mul,
          one_mul]),
    homogeneousFinitePart_const_mul, key]
  have : Nontrivial (CKInner n) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_ckInner]; omega)
  have hae : ∀ᵐ x : CKInner n, x ≠ 0 := by
    rw [ae_iff]; simp
  congr 2
  refine integral_congr_ae ?_
  filter_upwards [hae] with x hx
  rw [innerNormSqInvDeriv_ckCoordVec S 0 hx]
  simp

open scoped Nat SchwartzMap FourierTransform in
open LineDeriv Complex in
/-- **[DDG23, Theorem 4.4] for `ℓ = −k`, `n` even, with `x^{−k}` the finite part** [BDKS05, §5],
`k = j + 1`, every `j`: the finite part `[x^{−k}]_S` of `fueterSceQian_zpow_neg_coordinate_eq_finitePart`
has Fourier transform `((−1)^j/j!) (−i π^{(1−n)/2} Γ((n+1)/2)) (2πiξ₀)^j ⟨ξ, m_S⟩/|ξ|^{n+1}`, and
`F⁻¹[(2π|ξ|)^{n−1} ·]` of that is `λₙ ((−1)^j/j!) ∂₀^j(⟨x, m_S⟩/|x|^{n+1})` as a distributional
derivative, `λₙ = 2^{n−1} Γ((n+1)/2)²`, the `S`-th coordinate of `P^{(−k)}`. -/
theorem fueterSceQian_zpow_neg_coordinate_finitePart (S : Finset (Fin n)) (j : ℕ) (hn : Even n)
    (hn1 : 1 ≤ n) (L : CKInner n ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1))) (g : 𝓢(CKInner n, ℂ)) :
    (homogeneousFinitePart (j + 1)
        (fun y => ((𝔈 (ckParavectorInv (ckInnerEquiv n (L.symm y)) ^ (j + 1)) S : ℝ) : ℂ))
        (fun y => (𝓕 g : 𝓢(CKInner n, ℂ)) (L.symm y)) =
      ∫ ξ, (((-1) ^ j / (j ! : ℂ)) * ((-I * ((π ^ (1 - (n + 1 : ℝ) / 2) *
        Real.Gamma ((n + 1 : ℝ) / 2) : ℝ) : ℂ)) *
        (2 * π * I * ⟪ξ, (ckInnerEquiv n).symm ((1 : ℝ), (0 : EuclideanPoint n))⟫_ℝ) ^ j *
          ((⟪ξ, ckCoordVec S⟫_ℝ * ‖ξ‖ ^ (-((n + 1 : ℝ))) : ℝ) : ℂ))) * g ξ) ∧
    ∫ ξ, ((2 * π * ‖ξ‖) ^ ((n : ℝ) - 1) : ℝ) •
        ((((-1) ^ j / (j ! : ℂ)) * ((-I * ((π ^ (1 - (n + 1 : ℝ) / 2) *
          Real.Gamma ((n + 1 : ℝ) / 2) : ℝ) : ℂ)) *
          (2 * π * I * ⟪ξ, (ckInnerEquiv n).symm ((1 : ℝ), (0 : EuclideanPoint n))⟫_ℝ) ^ j *
            ((⟪ξ, ckCoordVec S⟫_ℝ * ‖ξ‖ ^ (-((n + 1 : ℝ))) : ℝ) : ℂ))) * 𝓕⁻ (⇑g) ξ) =
      ((2 ^ ((n : ℝ) - 1) * Real.Gamma ((n + 1 : ℝ) / 2) ^ 2 : ℝ) : ℂ) * ((-1) ^ j / (j ! : ℂ)) *
        ((-1) ^ j * ∫ x, (⟪x, ckCoordVec S⟫_ℝ * ‖x‖ ^ (-((n + 1 : ℝ)))) •
          ((fun ψ : 𝓢(CKInner n, ℂ) => ∂_{(ckInnerEquiv n).symm ((1 : ℝ), (0 : EuclideanPoint n))} ψ)^[j]
            g) x) := by
  obtain ⟨h1, h2⟩ := fueterSceQian_zpow_neg_coordinate_distrib S j hn1 g
  exact ⟨(fueterSceQian_zpow_neg_coordinate_eq_finitePart S j hn hn1 L (𝓕 g)).trans h1, h2⟩

end CliffordAnalysis
