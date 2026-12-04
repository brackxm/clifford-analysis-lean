/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Polyaxial.Block.BlockLaurentRadial

/-!
# Biaxially and axially monogenic functions: the Laurent equations on a ball

For two blocks, `ℝ^m = ℝ^{m_1} × ℝ^{m_2}`, [DSS92, II.2.4.1–2.4.2, (2.10)–(2.13), pp. 240–241]
writes out the Laurent equations (2.9) of a biaxially monogenic function, and for an axial first
block, `m_1 = 1`, shows that only the degrees `(0, l)` survive. Here `f` is monogenic near
`B(0, R)`, `A^{σ_1σ_2}` are the profiles `polySignProfile` of its pieces in a basis `P_i` of
`M⁺_{(k,l)}` (`Polyaxial/Block/BlockLaurentProfile.lean`), and the equations are instances of
`sum_fderiv_polySignProfile_eq_zero` (`Polyaxial/Block/BlockLaurentRadial.lean`).

* `blockFlip_zero_vec`, `blockFlip_one_vec`, `blockSignExponent_vec` — the flips and signs on
  `{0, 1}²`.
* `biaxialLaurent_polySignProfile` — **the biaxial Laurent equations** (II.2.4.1, p. 240): the
  source's two systems
  `(∂_{r_1} + (k + m_1 − 1)/r_1) A^{10} + (∂_{r_2} + (l + m_2 − 1)/r_2) A^{01} = 0`,
  `−(∂_{r_1} − k/r_1) A^{01} + (∂_{r_2} − l/r_2) A^{10} = 0`, and
  `(∂_{r_1} + (k + m_1 − 1)/r_1) A^{11} − (∂_{r_2} − l/r_2) A^{00} = 0`,
  `−(∂_{r_1} − k/r_1) A^{00} − (∂_{r_2} + (l + m_2 − 1)/r_2) A^{11} = 0`.
* `polySignDim_eq_zero_of_axial`, `polySignComponent_eq_zero_of_axial` — **(2.10)–(2.11)**: for
  `m_1 = 1` and `k > 0`, `M⁺_{(k,l)} = {0}`, so every piece `x^σ A^σ_{(k,l)}` vanishes on
  `B(0, R)`.
* `axialLaurent_polySignProfile` — **(2.12)–(2.13)**: for `m_1 = 1` and degree `(0, l)`,
  `∂_{r_1} A^{10} + (∂_{r_2} + (l + m_2 − 1)/r_2) A^{01} = 0`,
  `−∂_{r_1} A^{01} + (∂_{r_2} − l/r_2) A^{10} = 0`, and
  `∂_{r_1} A^{11} − (∂_{r_2} − l/r_2) A^{00} = 0`,
  `−∂_{r_1} A^{00} − (∂_{r_2} + (l + m_2 − 1)/r_2) A^{11} = 0`.

## Deviations from the source

The domain is a ball about the origin and the equations hold at radii `r_1, r_2 > 0`; the
building blocks are read through a basis of `M⁺_{(k,l)}` (one system for each basis element).
The source's vanishing argument for `k > 0` goes through the projections `P_{(k)}` of
`L₂(S⁰; V)`; here it is `M⁺_{(k,l)} = {0}` (`eq_zero_of_blockDirac_eq_zero_of_card_eq_one`) read
through (2.6). The remark that (2.12) and (2.13) determine the same system is not formalized.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Metric

open ClassicalAnalysis

namespace CliffordAnalysis

/-- `σ ↦ σ ± e_0` on `{0, 1}²`. -/
theorem blockFlip_zero_vec (a b : Bool) : blockFlip 0 ![a, b] = ![!a, b] := by
  funext i
  fin_cases i <;> simp [blockFlip_apply]

/-- `σ ↦ σ ± e_1` on `{0, 1}²`. -/
theorem blockFlip_one_vec (a b : Bool) : blockFlip 1 ![a, b] = ![a, !b] := by
  funext i
  fin_cases i <;> simp [blockFlip_apply]

/-- The sign exponents on `{0, 1}²`: `0` for the first block, `σ_1` for the second. -/
theorem blockSignExponent_vec (a b : Bool) :
    blockSignExponent ![a, b] 0 = 0 ∧ blockSignExponent ![a, b] 1 = a.toNat := by
  constructor <;> simp [blockSignExponent, Finset.sum_filter]

variable {m : Fin 2 → ℕ} (hm : ∀ j, 0 < m j) (hn : 2 ≤ polyDim m)
  {f : EuclideanPoint (polyDim m) → EuclideanCliffordAlgebra (polyDim m)}
  {Ω : Set (EuclideanPoint (polyDim m))} (hΩ : IsOpen Ω) (hf : CliffordContDiffOn 2 f Ω)
  (hD : Set.EqOn (smoothDirac f) 0 Ω) {R : ℝ}
  (hB : ball (0 : EuclideanSpace ℝ (Fin (polyDim m))) R ⊆ euclideanSpaceEquiv (polyDim m) ⁻¹' Ω)
include hm hn hΩ hf hD hB

/-- **The biaxial Laurent equations** ([DSS92, II.2.4.1, p. 240]): for
`ℝ^m = ℝ^{m_1} × ℝ^{m_2}`, `m_j ≥ 1`, `m ≥ 2`, `f` monogenic near `B(0, R)`, degrees
`(k) = (k, l)` and a basis element `P_i` of `M⁺_{(k,l)}`, the profiles `A^{σ_1σ_2} = A_{σ,i}` of
the building blocks satisfy at radii `r_1, r_2 > 0`, `r_1² + r_2² < R²`, the source's two systems

* `(∂_{r_1} + (k + m_1 − 1)/r_1) A^{10} + (∂_{r_2} + (l + m_2 − 1)/r_2) A^{01} = 0`,
  `−(∂_{r_1} − k/r_1) A^{01} + (∂_{r_2} − l/r_2) A^{10} = 0`;
* `(∂_{r_1} + (k + m_1 − 1)/r_1) A^{11} − (∂_{r_2} − l/r_2) A^{00} = 0`,
  `−(∂_{r_1} − k/r_1) A^{00} − (∂_{r_2} + (l + m_2 − 1)/r_2) A^{11} = 0`.

These are `sum_fderiv_polySignProfile_eq_zero` at `τ = 00, 11, 01, 10`. -/
theorem biaxialLaurent_polySignProfile (k : Fin 2 → ℕ) (i : Fin (polySignDim m k))
    {ρ : Fin 2 → ℝ} (hρ0 : ∀ l, 0 < ρ l) (hρ : Real.sqrt (∑ l, ρ l ^ 2) < R) :
    (fderiv ℝ (fun ρ => polySignProfile m f ![true, false] k ρ i) ρ (Pi.single 0 1) +
        ((k 0 : ℝ) + m 0 - 1) / ρ 0 * polySignProfile m f ![true, false] k ρ i +
      (fderiv ℝ (fun ρ => polySignProfile m f ![false, true] k ρ i) ρ (Pi.single 1 1) +
        ((k 1 : ℝ) + m 1 - 1) / ρ 1 * polySignProfile m f ![false, true] k ρ i) = 0) ∧
    (-(fderiv ℝ (fun ρ => polySignProfile m f ![false, true] k ρ i) ρ (Pi.single 0 1) -
        (k 0 : ℝ) / ρ 0 * polySignProfile m f ![false, true] k ρ i) +
      (fderiv ℝ (fun ρ => polySignProfile m f ![true, false] k ρ i) ρ (Pi.single 1 1) -
        (k 1 : ℝ) / ρ 1 * polySignProfile m f ![true, false] k ρ i) = 0) ∧
    (fderiv ℝ (fun ρ => polySignProfile m f ![true, true] k ρ i) ρ (Pi.single 0 1) +
        ((k 0 : ℝ) + m 0 - 1) / ρ 0 * polySignProfile m f ![true, true] k ρ i -
      (fderiv ℝ (fun ρ => polySignProfile m f ![false, false] k ρ i) ρ (Pi.single 1 1) -
        (k 1 : ℝ) / ρ 1 * polySignProfile m f ![false, false] k ρ i) = 0) ∧
    (-(fderiv ℝ (fun ρ => polySignProfile m f ![false, false] k ρ i) ρ (Pi.single 0 1) -
        (k 0 : ℝ) / ρ 0 * polySignProfile m f ![false, false] k ρ i) -
      (fderiv ℝ (fun ρ => polySignProfile m f ![true, true] k ρ i) ρ (Pi.single 1 1) +
        ((k 1 : ℝ) + m 1 - 1) / ρ 1 * polySignProfile m f ![true, true] k ρ i) = 0) := by
  have h := fun a b => sum_fderiv_polySignProfile_eq_zero hm hn hΩ hf hD hB ![a, b] k i hρ0 hρ
  simp only [Fin.sum_univ_two, blockFlip_zero_vec, blockFlip_one_vec,
    (blockSignExponent_vec _ _).1, (blockSignExponent_vec _ _).2] at h
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h' := h false false
    simp at h'
    linear_combination h'
  · have h' := h true true
    simp at h'
    linear_combination h'
  · have h' := h false true
    simp at h'
    linear_combination h'
  · have h' := h true false
    simp at h'
    linear_combination h'

omit hm hn hΩ hf hD hB in
/-- **`M⁺_{(k,l)} = {0}` for `k > 0` on an axial block** ([DSS92, II.2.4.2, (2.11), p. 241]):
if `m_1 = 1` and `k > 0`, the dimension of `M⁺_{(k,l)}` is `0`. -/
theorem polySignDim_eq_zero_of_axial (hm0 : m 0 = 1) {k : Fin 2 → ℕ} (hk : 0 < k 0) :
    polySignDim m k = 0 := by
  refine Submodule.finrank_eq_zero.2 ((Submodule.eq_bot_iff _).2 fun P hP => ?_)
  have hcard : (polyBlock m 0).card = 1 := by simp [polyBlock, hm0]
  exact eq_zero_of_blockDirac_eq_zero_of_card_eq_one hcard hk (hP 0).1 (hP 0).2

/-- **The axial pieces of degree `k > 0` vanish** ([DSS92, II.2.4.2, (2.10)–(2.11), p. 241]):
for `m_1 = 1` and `k > 0`, every piece `x^σ A^σ_{(k,l)}` of `f` vanishes on `B(0, R)`, the
source's `A^σ_{kl} = 0` for `k > 0`: at fixed radii it lies in `ω^σ M⁺_{(k,l)} = {0}`. -/
theorem polySignComponent_eq_zero_of_axial (hm0 : m 0 = 1) (σ : Fin 2 → Bool)
    {k : Fin 2 → ℕ} (hk : 0 < k 0) {x : EuclideanPoint (polyDim m)}
    (hx : (euclideanSpaceEquiv (polyDim m)).symm x ∈ ball 0 R) :
    polySignComponent m f σ k x = 0 := by
  obtain ⟨ρ, p, hv, -⟩ := exists_eq_polySphereRadialPoint hm ((euclideanSpaceEquiv _).symm x)
  rw [ContinuousLinearEquiv.apply_symm_apply] at hv
  have hρ : Real.sqrt (∑ l, ρ l ^ 2) < R := by
    rw [← norm_symm_polySphereRadialPoint ρ p, ← hv]
    exact mem_ball_zero_iff.1 hx
  rw [hv, polySignComponent_polySphereRadialPoint_eq_frame hm hn hΩ hf hD hB σ k hρ,
    polySignFrame_apply_eq_sum]
  have h0 := polySignDim_eq_zero_of_axial hm0 hk
  exact Finset.sum_eq_zero fun i _ => absurd i.2 (by omega)

/-- **The axial Laurent equations** ([DSS92, II.2.4.2, (2.12)–(2.13), p. 241]): for
`ℝ^m = ℝ × ℝ^{m_2}`, `m ≥ 2`, `f` monogenic near `B(0, R)`, only the degrees `(0, l)` remain
(`polySignComponent_eq_zero_of_axial`), and their profiles satisfy at radii `r_1, r_2 > 0`,
`r_1² + r_2² < R²`,

* (2.12) `∂_{r_1} A^{10} + (∂_{r_2} + (l + m_2 − 1)/r_2) A^{01} = 0`,
  `−∂_{r_1} A^{01} + (∂_{r_2} − l/r_2) A^{10} = 0`;
* (2.13) `∂_{r_1} A^{11} − (∂_{r_2} − l/r_2) A^{00} = 0`,
  `−∂_{r_1} A^{00} − (∂_{r_2} + (l + m_2 − 1)/r_2) A^{11} = 0`. -/
theorem axialLaurent_polySignProfile (hm0 : m 0 = 1) {k : Fin 2 → ℕ} (hk : k 0 = 0)
    (i : Fin (polySignDim m k)) {ρ : Fin 2 → ℝ} (hρ0 : ∀ l, 0 < ρ l)
    (hρ : Real.sqrt (∑ l, ρ l ^ 2) < R) :
    (fderiv ℝ (fun ρ => polySignProfile m f ![true, false] k ρ i) ρ (Pi.single 0 1) +
      (fderiv ℝ (fun ρ => polySignProfile m f ![false, true] k ρ i) ρ (Pi.single 1 1) +
        ((k 1 : ℝ) + m 1 - 1) / ρ 1 * polySignProfile m f ![false, true] k ρ i) = 0) ∧
    (-fderiv ℝ (fun ρ => polySignProfile m f ![false, true] k ρ i) ρ (Pi.single 0 1) +
      (fderiv ℝ (fun ρ => polySignProfile m f ![true, false] k ρ i) ρ (Pi.single 1 1) -
        (k 1 : ℝ) / ρ 1 * polySignProfile m f ![true, false] k ρ i) = 0) ∧
    (fderiv ℝ (fun ρ => polySignProfile m f ![true, true] k ρ i) ρ (Pi.single 0 1) -
      (fderiv ℝ (fun ρ => polySignProfile m f ![false, false] k ρ i) ρ (Pi.single 1 1) -
        (k 1 : ℝ) / ρ 1 * polySignProfile m f ![false, false] k ρ i) = 0) ∧
    (-fderiv ℝ (fun ρ => polySignProfile m f ![false, false] k ρ i) ρ (Pi.single 0 1) -
      (fderiv ℝ (fun ρ => polySignProfile m f ![true, true] k ρ i) ρ (Pi.single 1 1) +
        ((k 1 : ℝ) + m 1 - 1) / ρ 1 * polySignProfile m f ![true, true] k ρ i) = 0) := by
  obtain ⟨h1, h2, h3, h4⟩ :=
    biaxialLaurent_polySignProfile hm hn hΩ hf hD hB k i hρ0 hρ
  simp only [hm0, hk] at h1 h2 h3 h4
  push_cast at h1 h2 h3 h4
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination h1
  · linear_combination h2
  · linear_combination h3
  · linear_combination h4

end CliffordAnalysis
