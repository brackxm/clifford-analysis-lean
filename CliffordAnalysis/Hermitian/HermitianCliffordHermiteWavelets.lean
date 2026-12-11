/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hermitian.HermitianHeaviside
public import ClassicalAnalysis.DiracWeyl.HermitianDiracWeylFourier
public import CliffordAnalysis.Transform.TwoIndexCliffordMorletWavelet
public import CliffordAnalysis.Hermitian.UnitaryAction
public import CliffordAnalysis.Hermitian.HolomorphicSpinor

/-!
# The Hermitean Clifford–Hermite mother wavelets as Schwartz functions

[BDeSDeSS08b, §§4, 6, 7]: the four types of Hermitean Clifford–Hermite mother wavelets

`ψ_{2p+1}^{(1)} = ∂_z†Δᵖ e^{−|z|²/2}`, `ψ_{2p+1}^{(2)} = ∂_zΔᵖ e^{−|z|²/2}`,
`ψ_{2p+2}^{(3)} = ∂_z∂_z†Δᵖ e^{−|z|²/2}`, `ψ_{2p+2}^{(4)} = ∂_z†∂_zΔᵖ e^{−|z|²/2}`

in `𝓢(ℝ^{2n}; ℂ_{2n})` (`hchWavelet₁` … `hchWavelet₄`, the operators of `schwartzDiracWeyl (n + n)`):

* `hchWavelet_eq` — they are `e^{−|z|²/2}` times the Hermitean Clifford–Hermite polynomials of
  [BDeSDeSS07] (`hCliffordHermiteOdd₁`, …, `Hermitian/CliffordHermite.lean`), and
  `hchWavelet_eq_four_pow` — `ψ^{(1)} = 4ᵖ∂_z†(∂_z∂_z†)ᵖ e^{−|z|²/2}`, …;
* `unitaryFourier_hchWavelet` — their Fourier transforms `F[ψ^{(1)}](w) = (−1)ᵖ (i/2) w|w|^{2p}e^{−|w|²/2}`,
  `F[ψ^{(2)}] = (−1)ᵖ (i/2) w†|w|^{2p}e^{−|w|²/2}`, `F[ψ^{(3)}] = (−1)^{p+1} ¼ w†w|w|^{2p}e^{−|w|²/2}`,
  `F[ψ^{(4)}] = (−1)^{p+1} ¼ w w†|w|^{2p}e^{−|w|²/2}`, from the differentiation rules (2.5);
* `integral_hchWavelet_moments` — the vanishing moments `∫ P†ψ = 0` for every polynomial `P` of degree
  below the order, the zero momentum (4.1) for `P = 1`, through the orthogonality of [BDeSDeSS07];
* `hchWavelet₁_sub_hchWavelet₂`, `hchWavelet₃_add_hchWavelet₄` — the relations of §7 with the radial
  Clifford–Hermite wavelets `ψ_ℓ(X) = (−1)^ℓ ∂_X^ℓ e^{−|X|²/2}` (`cliffordHermiteWaveletC`):
  `ψ_{2p+1}(X) = 2(−1)^{p−1}(ψ^{(1)} − ψ^{(2)})`, `ψ_{2p+2}(X) = 4(−1)^{p−1}(ψ^{(3)} + ψ^{(4)})`, and for the
  wavelets `ψ_ℓ(X|) = (−1)^ℓ ∂_{X|}^ℓ e^{−|X|²/2}` (`twistedWavelet`): `ψ_{2p+1}(X|) = (2/i)(−1)^{p−1}(ψ^{(1)} +
  ψ^{(2)})`, `ψ_{2p+2}(X|) = ψ_{2p+2}(X)`.
* `smoothSpinH_hchWavelet` — the mother wavelets are `Ũ(n)`-invariant: `H(s)[ψ](X) = s ψ(s̄ X s) s̄ = ψ(X)`
  for `s ∈ Ũ(n)` (`smoothSpinH`), since `H(s)` commutes with `∂_z`, `∂_z†` (`smoothSpinH_comm`, from
  `hDirac_comm_smoothSpinL`) and fixes the Gaussian (`s̄ X s` has the norm of `X`, `norm_matPt_spinMatrix`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ClassicalAnalysis ClassicalAnalysis.DiracWeylSystem SchwartzMap
open scoped ComplexInnerProductSpace TensorProduct

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔚" => schwartzDiracWeyl (n + n)
local notation "𝔉" => schwartzDiracWeylFourier (n + n)
local notation "𝒮" => smoothDiracWeylC (n + n)
local notation "𝔈" => complexEucGens (n + n)
local notation "𝔼" => EuclideanSpace ℝ (Fin (n + n))
local notation "V" => CliffordCoordVec (n + n)

/-! ## The mother wavelets -/

variable (n) in
/-- **`ψ_{2p+1}^{(1)} = ∂_z†Δᵖ e^{−|z|²/2}`**. -/
def hchWavelet₁ (p : ℕ) : CliffordSchwartz (n + n) :=
  ((𝔚).hDiracDagger * (𝔚).laplacian ^ p) (gaussianC (n + n))

variable (n) in
/-- **`ψ_{2p+1}^{(2)} = ∂_zΔᵖ e^{−|z|²/2}`**. -/
def hchWavelet₂ (p : ℕ) : CliffordSchwartz (n + n) :=
  ((𝔚).hDirac * (𝔚).laplacian ^ p) (gaussianC (n + n))

variable (n) in
/-- **`ψ_{2p+2}^{(3)} = ∂_z∂_z†Δᵖ e^{−|z|²/2}`**. -/
def hchWavelet₃ (p : ℕ) : CliffordSchwartz (n + n) :=
  ((𝔚).hDirac * (𝔚).hDiracDagger * (𝔚).laplacian ^ p) (gaussianC (n + n))

variable (n) in
/-- **`ψ_{2p+2}^{(4)} = ∂_z†∂_zΔᵖ e^{−|z|²/2}`**. -/
def hchWavelet₄ (p : ℕ) : CliffordSchwartz (n + n) :=
  ((𝔚).hDiracDagger * (𝔚).hDirac * (𝔚).laplacian ^ p) (gaussianC (n + n))

private theorem intertwinesC_pow {M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    {φ : M →ₗ[ℂ] N} {a : Module.End ℂ M} {b : Module.End ℂ N} (h : IntertwinesC φ a b) (p : ℕ) :
    IntertwinesC φ (a ^ p) (b ^ p) := by
  induction p with
  | zero => exact IntertwinesC.of_apply fun x => rfl
  | succ k ih => rw [pow_succ, pow_succ]; exact ih.mul h

private theorem intertwinesC_toSmoothC_herm :
    IntertwinesC toSmoothC (𝔚).hz (𝒮).hz ∧ IntertwinesC toSmoothC (𝔚).hzDagger (𝒮).hzDagger ∧
      IntertwinesC toSmoothC (𝔚).hDirac (𝒮).hDirac ∧
        IntertwinesC toSmoothC (𝔚).hDiracDagger (𝒮).hDiracDagger :=
  IntertwinesC.hermitian intertwinesC_toSmoothC_D intertwinesC_toSmoothC_X intertwinesC_toSmoothC_G

/-- **The mother wavelets are `e^{−|z|²/2}` times the Hermitean Clifford–Hermite polynomials**
`ψ_ℓ^{(i)} = H_ℓ^{(i)} e^{−|z|²/2}` (§§4, 6). -/
theorem toSmoothC_hchWavelet (p : ℕ) :
    toSmoothC (hchWavelet₁ n p) = gaussianMulC _ (hCliffordHermiteOdd₁ n p) ∧
      toSmoothC (hchWavelet₂ n p) = gaussianMulC _ (hCliffordHermiteOdd₂ n p) ∧
      toSmoothC (hchWavelet₃ n p) = gaussianMulC _ (hCliffordHermiteEven₁ n p) ∧
      toSmoothC (hchWavelet₄ n p) = gaussianMulC _ (hCliffordHermiteEven₂ n p) := by
  obtain ⟨-, -, hD, hDd⟩ := intertwinesC_toSmoothC_herm (n := n)
  have hL := intertwinesC_pow (intertwinesC_toSmoothC (m := n + n)).2.2.2.2.1 p
  obtain ⟨h1, h2, h3, h4⟩ := hCliffordHermite_rodrigues (n := n) p
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hchWavelet₁, (hDd.mul hL).apply, toSmoothC_gaussianC, h1]
  · rw [hchWavelet₂, (hD.mul hL).apply, toSmoothC_gaussianC, h2]
  · rw [hchWavelet₃, ((hD.mul hDd).mul hL).apply, toSmoothC_gaussianC, h3]
  · rw [hchWavelet₄, ((hDd.mul hD).mul hL).apply, toSmoothC_gaussianC, h4]

private theorem hchWavelet_apply (p : ℕ) (x : 𝔼) :
    hchWavelet₁ n p x = ((Real.exp (-(‖x‖ ^ 2) / 2) : ℝ) : ℂ) • hCliffordHermiteOdd₁ n p x ∧
      hchWavelet₂ n p x = ((Real.exp (-(‖x‖ ^ 2) / 2) : ℝ) : ℂ) • hCliffordHermiteOdd₂ n p x ∧
      hchWavelet₃ n p x = ((Real.exp (-(‖x‖ ^ 2) / 2) : ℝ) : ℂ) • hCliffordHermiteEven₁ n p x ∧
      hchWavelet₄ n p x = ((Real.exp (-(‖x‖ ^ 2) / 2) : ℝ) : ℂ) • hCliffordHermiteEven₂ n p x := by
  obtain ⟨h1, h2, h3, h4⟩ := toSmoothC_hchWavelet (n := n) p
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← toSmoothC_apply, h1, gaussianMulC_apply]
  · rw [← toSmoothC_apply, h2, gaussianMulC_apply]
  · rw [← toSmoothC_apply, h3, gaussianMulC_apply]
  · rw [← toSmoothC_apply, h4, gaussianMulC_apply]

/-- **`ψ^{(1)} = 4ᵖ∂_z†(∂_z∂_z†)ᵖ e^{−|z|²/2}`, `ψ^{(2)} = 4ᵖ∂_z(∂_z†∂_z)ᵖ e^{−|z|²/2}`,
`ψ^{(3)} = 4ᵖ(∂_z∂_z†)^{p+1} e^{−|z|²/2}`, `ψ^{(4)} = 4ᵖ(∂_z†∂_z)^{p+1} e^{−|z|²/2}`**, by (2.2)–(2.3). -/
theorem hchWavelet_eq_four_pow (p : ℕ) :
    hchWavelet₁ n p = ((4 : ℂ) ^ p) • ((𝔚).hDiracDagger * ((𝔚).hDirac * (𝔚).hDiracDagger) ^ p)
        (gaussianC (n + n)) ∧
      hchWavelet₂ n p = ((4 : ℂ) ^ p) • ((𝔚).hDirac * ((𝔚).hDiracDagger * (𝔚).hDirac) ^ p)
        (gaussianC (n + n)) ∧
      hchWavelet₃ n p = ((4 : ℂ) ^ p) • (((𝔚).hDirac * (𝔚).hDiracDagger) ^ (p + 1)) (gaussianC (n + n)) ∧
      hchWavelet₄ n p = ((4 : ℂ) ^ p) • (((𝔚).hDiracDagger * (𝔚).hDirac) ^ (p + 1))
        (gaussianC (n + n)) := by
  have hc : ∀ (a b : Module.End ℂ (CliffordSchwartz (n + n))) (k : ℕ), (a * b) ^ k * a = a * (b * a) ^ k := by
    intro a b k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_assoc, ih, ← mul_assoc, pow_succ' (b * a), ← mul_assoc, ← mul_assoc]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hchWavelet₁, hDiracDagger_mul_laplacian_pow, hc]; rfl
  · rw [hchWavelet₂, hDirac_mul_laplacian_pow, hc]; rfl
  · rw [hchWavelet₃, hDirac_mul_hDiracDagger_mul_laplacian_pow, ← pow_succ]; rfl
  · rw [hchWavelet₄, hDiracDagger_mul_hDirac_mul_laplacian_pow, ← pow_succ]; rfl

/-! ## The Fourier transforms -/

private theorem normSq_smoothC_apply (g : cliffordSmoothFun (n + n)) (ξ : 𝔼) :
    ((𝒮).normSq g) ξ = ((‖ξ‖ ^ 2 : ℝ) : ℂ) • g ξ := by
  rw [← hNormSq_eq_normSq, hNormSq_apply, sum_zAt_mul_conj]

private theorem normSq_pow_smoothC_apply (p : ℕ) (g : cliffordSmoothFun (n + n)) (ξ : 𝔼) :
    (((𝒮).normSq ^ p) g) ξ = (((‖ξ‖ ^ 2) ^ p : ℝ) : ℂ) • g ξ := by
  induction p with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, normSq_smoothC_apply, ih, smul_smul]
    push_cast
    ring_nf

private theorem toSmoothC_normSq_pow (p : ℕ) (f : CliffordSchwartz (n + n)) :
    toSmoothC (((𝔚).normSq ^ p) f) = ((𝒮).normSq ^ p) (toSmoothC f) :=
  (intertwinesC_pow (intertwinesC_toSmoothC (m := n + n)).2.2.2.2.2.1 p).apply f

/-- The value `|ξ|^{2p} e^{−|ξ|²/2}` of `|x|^{2p} e^{−|x|²/2}`. -/
private theorem normSq_pow_gaussianC_apply (p : ℕ) (ξ : 𝔼) :
    (((𝔚).normSq ^ p) (gaussianC (n + n))) ξ =
      coordOf ((((‖ξ‖ ^ 2) ^ p * Real.exp (-(‖ξ‖ ^ 2) / 2) : ℝ) : ℂ) • (1 : ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + n))) := by
  rw [← toSmoothC_apply, toSmoothC_normSq_pow, toSmoothC_gaussianC, normSq_pow_smoothC_apply,
    gaussianMulC_apply, smoothOneC_apply, smul_smul, coordOf_smul,
    show (1 : ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + n)) = (1 : ℂ) ⊗ₜ 1 from rfl, coordOf_tmul, one_smul]
  push_cast
  ring_nf

private theorem hz_schwartz_apply_of_eq {f : CliffordSchwartz (n + n)} {ξ : 𝔼}
    {μ : ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + n)} (h : f ξ = coordOf μ) :
    ((𝔚).hz f) ξ = coordOf ((𝔈).hvec (zAt ξ) * μ) ∧
      ((𝔚).hzDagger f) ξ = coordOf ((𝔈).hvecDagger (zAt ξ) * μ) := by
  obtain ⟨hz, hzd, -, -⟩ := intertwinesC_toSmoothC_herm (n := n)
  constructor
  · rw [← toSmoothC_apply, hz.apply, hz_apply_of_eq (by rw [toSmoothC_apply]; exact h)]
  · rw [← toSmoothC_apply, hzd.apply, hzDagger_apply_of_eq (by rw [toSmoothC_apply]; exact h)]

/-- `F Δᵖ e^{−|x|²/2} = (−1)ᵖ |ξ|^{2p} e^{−|ξ|²/2}`. -/
private theorem unitaryFourier_laplacian_pow_gaussianC (hn : 0 < n) (p : ℕ) :
    unitaryFourier _ _ (((𝔚).laplacian ^ p) (gaussianC (n + n))) =
      ((-1 : ℂ) ^ p) • ((𝔚).normSq ^ p) (gaussianC (n + n)) := by
  have h := LinearMap.congr_fun ((𝔉).F_laplacian_pow p) (gaussianC (n + n))
  have hneg : (-(𝔚).normSq) ^ p = ((-1 : ℂ) ^ p) • (𝔚).normSq ^ p := by
    rw [← neg_one_smul ℂ (𝔚).normSq, smul_pow]
  rw [hneg, mul_apply_eq_comp, mul_apply_eq_comp, schwartzDiracWeylFourier_F_apply,
    schwartzDiracWeylFourier_F_apply, unitaryFourier_gaussianC (m := n + n) (by omega)] at h
  rw [h]
  rfl

/-- **(4.2) and §6: the Fourier transforms of the mother wavelets**, operator form:
`F ψ^{(1)} = (−1)ᵖ (i/2) z|x|^{2p}e^{−|x|²/2}`, …, in the frequency variable `x`. -/
private theorem unitaryFourier_hchWavelet_op (hn : 0 < n) (p : ℕ) :
    unitaryFourier _ _ (hchWavelet₁ n p) =
        ((-1 : ℂ) ^ p * (Complex.I / 2)) • (𝔚).hz (((𝔚).normSq ^ p) (gaussianC (n + n))) ∧
      unitaryFourier _ _ (hchWavelet₂ n p) =
        ((-1 : ℂ) ^ p * (Complex.I / 2)) • (𝔚).hzDagger (((𝔚).normSq ^ p) (gaussianC (n + n))) ∧
      unitaryFourier _ _ (hchWavelet₃ n p) =
        ((-1 : ℂ) ^ (p + 1) * (1 / 4)) • (𝔚).hzDagger ((𝔚).hz (((𝔚).normSq ^ p) (gaussianC (n + n)))) ∧
      unitaryFourier _ _ (hchWavelet₄ n p) =
        ((-1 : ℂ) ^ (p + 1) * (1 / 4)) • (𝔚).hz ((𝔚).hzDagger (((𝔚).normSq ^ p) (gaussianC (n + n)))) := by
  have hL := unitaryFourier_laplacian_pow_gaussianC (n := n) hn p
  have hd : ∀ f, unitaryFourier _ _ ((𝔚).hDirac f) = (Complex.I / 2) • (𝔚).hzDagger (unitaryFourier _ _ f) :=
    fun f => by simpa only [mul_apply_eq_comp, LinearMap.smul_apply, schwartzDiracWeylFourier_F_apply]
      using LinearMap.congr_fun (𝔉).F_hDirac f
  have hdd : ∀ f, unitaryFourier _ _ ((𝔚).hDiracDagger f) = (Complex.I / 2) • (𝔚).hz (unitaryFourier _ _ f) :=
    fun f => by simpa only [mul_apply_eq_comp, LinearMap.smul_apply, schwartzDiracWeylFourier_F_apply]
      using LinearMap.congr_fun (𝔉).F_hDiracDagger f
  have hI : (Complex.I / 2) * (Complex.I / 2) = -(1 / 4) := by
    rw [div_mul_div_comm, Complex.I_mul_I]; norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hchWavelet₁, mul_apply_eq_comp, hdd, hL, map_smul, smul_smul, mul_comm]
  · rw [hchWavelet₂, mul_apply_eq_comp, hd, hL, map_smul, smul_smul, mul_comm]
  · rw [hchWavelet₃, mul_apply_eq_comp, mul_apply_eq_comp, hd, hdd, hL, map_smul, map_smul, map_smul,
      smul_smul, smul_smul, pow_succ]
    congr 1
    linear_combination ((-1 : ℂ) ^ p) * hI
  · rw [hchWavelet₄, mul_apply_eq_comp, mul_apply_eq_comp, hdd, hd, hL, map_smul, map_smul, map_smul,
      smul_smul, smul_smul, pow_succ]
    congr 1
    linear_combination ((-1 : ℂ) ^ p) * hI

/-- **(4.2) and §6: the Fourier transforms of the mother wavelets**, pointwise:
`F[ψ^{(1)}](w) = (−1)ᵖ (i/2) w|w|^{2p}e^{−|w|²/2}`, `F[ψ^{(2)}](w) = (−1)ᵖ (i/2) w†|w|^{2p}e^{−|w|²/2}`,
`F[ψ^{(3)}](w) = (−1)^{p+1} ¼ (w†w)|w|^{2p}e^{−|w|²/2}`, `F[ψ^{(4)}](w) = (−1)^{p+1} ¼ (w w†)|w|^{2p}e^{−|w|²/2}`,
`w = ∑ⱼ 𝔣ⱼ wⱼ` the Hermitean variable of the frequency `ξ`. -/
theorem unitaryFourier_hchWavelet (hn : 0 < n) (p : ℕ) (ξ : 𝔼) :
    unitaryFourier _ _ (hchWavelet₁ n p) ξ =
        ((-1 : ℂ) ^ p * (Complex.I / 2) * (((‖ξ‖ ^ 2) ^ p * Real.exp (-(‖ξ‖ ^ 2) / 2) : ℝ) : ℂ)) •
          coordOf ((𝔈).hvec (zAt ξ)) ∧
      unitaryFourier _ _ (hchWavelet₂ n p) ξ =
        ((-1 : ℂ) ^ p * (Complex.I / 2) * (((‖ξ‖ ^ 2) ^ p * Real.exp (-(‖ξ‖ ^ 2) / 2) : ℝ) : ℂ)) •
          coordOf ((𝔈).hvecDagger (zAt ξ)) ∧
      unitaryFourier _ _ (hchWavelet₃ n p) ξ =
        ((-1 : ℂ) ^ (p + 1) * (1 / 4) * (((‖ξ‖ ^ 2) ^ p * Real.exp (-(‖ξ‖ ^ 2) / 2) : ℝ) : ℂ)) •
          coordOf ((𝔈).hvecDagger (zAt ξ) * (𝔈).hvec (zAt ξ)) ∧
      unitaryFourier _ _ (hchWavelet₄ n p) ξ =
        ((-1 : ℂ) ^ (p + 1) * (1 / 4) * (((‖ξ‖ ^ 2) ^ p * Real.exp (-(‖ξ‖ ^ 2) / 2) : ℝ) : ℂ)) •
          coordOf ((𝔈).hvec (zAt ξ) * (𝔈).hvecDagger (zAt ξ)) := by
  obtain ⟨h1, h2, h3, h4⟩ := unitaryFourier_hchWavelet_op (n := n) hn p
  have hg := normSq_pow_gaussianC_apply (n := n) p ξ
  set c : ℂ := (((‖ξ‖ ^ 2) ^ p * Real.exp (-(‖ξ‖ ^ 2) / 2) : ℝ) : ℂ)
  have hz := (hz_schwartz_apply_of_eq hg).1
  have hzd := (hz_schwartz_apply_of_eq hg).2
  have hzzd := (hz_schwartz_apply_of_eq hzd).1
  have hzdz := (hz_schwartz_apply_of_eq hz).2
  simp only [mul_smul_comm, mul_one] at hz hzd hzzd hzdz
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h1, smul_apply, hz, coordOf_smul, smul_smul]
  · rw [h2, smul_apply, hzd, coordOf_smul, smul_smul]
  · rw [h3, smul_apply, hzdz, coordOf_smul, smul_smul]
  · rw [h4, smul_apply, hzzd, coordOf_smul, smul_smul]

/-! ## Zero momentum and vanishing moments -/

private theorem integral_dagger_mul_eq_gaussPair (f H : cliffordSmoothFun (n + n)) :
    ∫ x, cliffordCoordMul (cliffordDagger (n + n) (f x))
        (((Real.exp (-(‖x‖ ^ 2) / 2) : ℝ) : ℂ) • H x) = gaussPair f H := by
  rw [gaussPair]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  rw [cliffordCoordMul_smul_right, Complex.coe_smul]

/-- **[BDeSDeSS08b, §§4, 6]: the vanishing moments** `∫ P† ψ = 0` for every polynomial `P` of degree
`< 2p + 1` (types one and two) or `< 2p + 2` (types three and four), from the orthogonality of the
Hermitean Clifford–Hermite polynomials. -/
theorem integral_hchWavelet_moments (p : ℕ) {f : cliffordSmoothFun (n + n)} {d : ℕ} (hf : PolyLE f d) :
    (d < 2 * p + 1 → ∫ x, cliffordCoordMul (cliffordDagger (n + n) (f x)) (hchWavelet₁ n p x) = 0) ∧
      (d < 2 * p + 1 → ∫ x, cliffordCoordMul (cliffordDagger (n + n) (f x)) (hchWavelet₂ n p x) = 0) ∧
      (d < 2 * p + 2 → ∫ x, cliffordCoordMul (cliffordDagger (n + n) (f x)) (hchWavelet₃ n p x) = 0) ∧
      (d < 2 * p + 2 → ∫ x, cliffordCoordMul (cliffordDagger (n + n) (f x)) (hchWavelet₄ n p x) = 0) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · simp_rw [fun x => (hchWavelet_apply (n := n) p x).1]
    rw [integral_dagger_mul_eq_gaussPair]; exact gaussPair_odd₁_eq_zero hf h
  · simp_rw [fun x => (hchWavelet_apply (n := n) p x).2.1]
    rw [integral_dagger_mul_eq_gaussPair]; exact gaussPair_odd₂_eq_zero hf h
  · simp_rw [fun x => (hchWavelet_apply (n := n) p x).2.2.1]
    rw [integral_dagger_mul_eq_gaussPair]; exact gaussPair_even₁_eq_zero hf h
  · simp_rw [fun x => (hchWavelet_apply (n := n) p x).2.2.2]
    rw [integral_dagger_mul_eq_gaussPair]; exact gaussPair_even₂_eq_zero hf h

/-- **(4.1) and §6: zero momentum**, `∫ ψ = 0` for the four types. -/
theorem integral_hchWavelet (p : ℕ) :
    ∫ x, hchWavelet₁ n p x = 0 ∧ ∫ x, hchWavelet₂ n p x = 0 ∧ ∫ x, hchWavelet₃ n p x = 0 ∧
      ∫ x, hchWavelet₄ n p x = 0 := by
  have h1 : ∀ v : V, cliffordCoordMul (cliffordDagger (n + n) (smoothOneC (n + n) 0)) v = v := fun v => by
    rw [smoothOneC_apply, cliffordDagger_cliffordC, cliffordConj_one, cliffordCoordMul_cliffordC_one_left]
  obtain ⟨m1, m2, m3, m4⟩ := integral_hchWavelet_moments (n := n) p (PolyLE.one 0)
  simp only [smoothOneC_apply] at h1 m1 m2 m3 m4
  simp only [h1] at m1 m2 m3 m4
  exact ⟨m1 (by omega), m2 (by omega), m3 (by omega), m4 (by omega)⟩

variable (n) in
/-- `(z†z)ᵗ`. -/
def momentZdZ (t : ℕ) : cliffordSmoothFun (n + n) := (((smoothDiracWeylC (n + n)).hzDagger *
  (smoothDiracWeylC (n + n)).hz) ^ t) (smoothOneC (n + n))

variable (n) in
/-- `(z z†)ᵗ`. -/
def momentZZd (t : ℕ) : cliffordSmoothFun (n + n) := (((smoothDiracWeylC (n + n)).hz *
  (smoothDiracWeylC (n + n)).hzDagger) ^ t) (smoothOneC (n + n))

private theorem polyLE_moments (t : ℕ) :
    PolyLE (momentZdZ n t) (2 * t) ∧ PolyLE (momentZZd n t) (2 * t) ∧
      PolyLE ((smoothDiracWeylC (n + n)).hz (momentZdZ n t)) (2 * t + 1) ∧
      PolyLE ((smoothDiracWeylC (n + n)).hzDagger (momentZZd n t)) (2 * t + 1) := by
  have hA : ∀ t, PolyLE (momentZdZ n t) (2 * t) := fun t => by
    induction t with
    | zero => exact PolyLE.one 0
    | succ k ih =>
      rw [momentZdZ, pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
      exact (PolyLE.hz ih).hzDagger.mono (by omega)
  have hB : ∀ t, PolyLE (momentZZd n t) (2 * t) := fun t => by
    induction t with
    | zero => exact PolyLE.one 0
    | succ k ih =>
      rw [momentZZd, pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
      exact (PolyLE.hzDagger ih).hz.mono (by omega)
  exact ⟨hA t, hB t, PolyLE.hz (hA t), PolyLE.hzDagger (hB t)⟩

/-- **[BDeSDeSS08b, §§4, 6]: the vanishing moments against `(z†z)ᵗ`, `(zz†)ᵗ`, `z(z†z)ˢ`, `z†(zz†)ˢ`**:
for types one and two with `t ≤ p`, `s < p`, for types three and four with `t ≤ p`, `s ≤ p` (stated as
`∫ P†ψ`; the list is closed under `†`). -/
theorem integral_hchWavelet_moments_list (p : ℕ) :
    (∀ t ≤ p, ∀ s < p,
      ∫ x, cliffordCoordMul (cliffordDagger (n + n) (momentZdZ n t x)) (hchWavelet₁ n p x) = 0 ∧
      ∫ x, cliffordCoordMul (cliffordDagger (n + n) (momentZZd n t x)) (hchWavelet₁ n p x) = 0 ∧
      ∫ x, cliffordCoordMul (cliffordDagger (n + n) ((smoothDiracWeylC (n + n)).hz (momentZdZ n s) x))
        (hchWavelet₁ n p x) = 0 ∧
      ∫ x, cliffordCoordMul (cliffordDagger (n + n) ((smoothDiracWeylC (n + n)).hzDagger (momentZZd n s) x))
        (hchWavelet₁ n p x) = 0 ∧
      ∫ x, cliffordCoordMul (cliffordDagger (n + n) (momentZdZ n t x)) (hchWavelet₂ n p x) = 0 ∧
      ∫ x, cliffordCoordMul (cliffordDagger (n + n) (momentZZd n t x)) (hchWavelet₂ n p x) = 0 ∧
      ∫ x, cliffordCoordMul (cliffordDagger (n + n) ((smoothDiracWeylC (n + n)).hz (momentZdZ n s) x))
        (hchWavelet₂ n p x) = 0 ∧
      ∫ x, cliffordCoordMul (cliffordDagger (n + n) ((smoothDiracWeylC (n + n)).hzDagger (momentZZd n s) x))
        (hchWavelet₂ n p x) = 0) ∧
    (∀ t ≤ p, ∀ s ≤ p,
      ∫ x, cliffordCoordMul (cliffordDagger (n + n) (momentZdZ n t x)) (hchWavelet₃ n p x) = 0 ∧
      ∫ x, cliffordCoordMul (cliffordDagger (n + n) (momentZZd n t x)) (hchWavelet₃ n p x) = 0 ∧
      ∫ x, cliffordCoordMul (cliffordDagger (n + n) ((smoothDiracWeylC (n + n)).hz (momentZdZ n s) x))
        (hchWavelet₃ n p x) = 0 ∧
      ∫ x, cliffordCoordMul (cliffordDagger (n + n) ((smoothDiracWeylC (n + n)).hzDagger (momentZZd n s) x))
        (hchWavelet₃ n p x) = 0 ∧
      ∫ x, cliffordCoordMul (cliffordDagger (n + n) (momentZdZ n t x)) (hchWavelet₄ n p x) = 0 ∧
      ∫ x, cliffordCoordMul (cliffordDagger (n + n) (momentZZd n t x)) (hchWavelet₄ n p x) = 0 ∧
      ∫ x, cliffordCoordMul (cliffordDagger (n + n) ((smoothDiracWeylC (n + n)).hz (momentZdZ n s) x))
        (hchWavelet₄ n p x) = 0 ∧
      ∫ x, cliffordCoordMul (cliffordDagger (n + n) ((smoothDiracWeylC (n + n)).hzDagger (momentZZd n s) x))
        (hchWavelet₄ n p x) = 0) := by
  refine ⟨fun t ht s hs => ?_, fun t ht s hs => ?_⟩
  · obtain ⟨a1, a2, -, -⟩ := integral_hchWavelet_moments (n := n) p (polyLE_moments (n := n) t).1
    obtain ⟨b1, b2, -, -⟩ := integral_hchWavelet_moments (n := n) p (polyLE_moments (n := n) t).2.1
    obtain ⟨c1, c2, -, -⟩ := integral_hchWavelet_moments (n := n) p (polyLE_moments (n := n) s).2.2.1
    obtain ⟨d1, d2, -, -⟩ := integral_hchWavelet_moments (n := n) p (polyLE_moments (n := n) s).2.2.2
    exact ⟨a1 (by omega), b1 (by omega), c1 (by omega), d1 (by omega), a2 (by omega), b2 (by omega),
      c2 (by omega), d2 (by omega)⟩
  · obtain ⟨-, -, a1, a2⟩ := integral_hchWavelet_moments (n := n) p (polyLE_moments (n := n) t).1
    obtain ⟨-, -, b1, b2⟩ := integral_hchWavelet_moments (n := n) p (polyLE_moments (n := n) t).2.1
    obtain ⟨-, -, c1, c2⟩ := integral_hchWavelet_moments (n := n) p (polyLE_moments (n := n) s).2.2.1
    obtain ⟨-, -, d1, d2⟩ := integral_hchWavelet_moments (n := n) p (polyLE_moments (n := n) s).2.2.2
    exact ⟨a1 (by omega), b1 (by omega), c1 (by omega), d1 (by omega), a2 (by omega), b2 (by omega),
      c2 (by omega), d2 (by omega)⟩

/-! ## `Ũ(n)`-invariance of the mother wavelets -/

/-- The point `A_s ξ` of `L(s)` is `(spinSandwich s)⁻¹ ξ`, `s̄ X s`. -/
theorem matPt_spinMatrix_eq_symm {m : ℕ} (s : spinGroup (euclideanQuadraticForm m))
    (ξ : EuclideanSpace ℝ (Fin m)) : matPt (spinMatrix s) ξ = (spinSandwich s).symm ξ := by
  rw [LinearIsometryEquiv.eq_symm_apply]
  have h : euclideanVec (spinSandwich s (matPt (spinMatrix s) ξ)) = euclideanVec ξ := by
    rw [euclideanVec_spinSandwich]
    have := ι_matPt_spinMatrix s ξ
    change (s : EuclideanCliffordAlgebra m) * CliffordAlgebra.ι _ (EuclideanSpace.equiv (Fin m) ℝ
      (matPt (spinMatrix s) ξ)) * star (s : EuclideanCliffordAlgebra m) = CliffordAlgebra.ι _
        (EuclideanSpace.equiv (Fin m) ℝ ξ)
    rw [this, ← mul_assoc, ← mul_assoc, spinGroup.mul_star_self_of_mem s.2, one_mul, mul_assoc,
      spinGroup.mul_star_self_of_mem s.2, mul_one]
  exact WithLp.ofLp_injective _ (ι_euclidean_injective h)

theorem norm_matPt_spinMatrix {m : ℕ} (s : spinGroup (euclideanQuadraticForm m))
    (ξ : EuclideanSpace ℝ (Fin m)) : ‖matPt (spinMatrix s) ξ‖ = ‖ξ‖ := by
  rw [matPt_spinMatrix_eq_symm, LinearIsometryEquiv.norm_map]

private theorem smoothCliffordOpCC_smoothMulRightCC {m : ℕ} (a lam : ℂ ⊗[ℝ] EuclideanCliffordAlgebra m)
    (g : cliffordSmoothFun m) :
    smoothCliffordOpCC a (smoothMulRightCC lam g) = smoothMulRightCC lam (smoothCliffordOpCC a g) := by
  rw [smoothCliffordOpCC_eq_smoothPointwiseCC]
  refine cliffordSmoothFun.ext fun ξ => ?_
  simp only [smoothMulRightCC, smoothPointwiseCC_apply, coordEquiv_symm_coordOf,
    LinearMap.mulLeft_apply, LinearMap.mulRight_apply, mul_assoc]

private theorem hDirac_smoothMulRightCC (lam : ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + n)) :
    (𝒮).hDirac * smoothMulRightCC lam = smoothMulRightCC lam * (𝒮).hDirac := by
  refine LinearMap.ext fun g => ?_
  simp only [hDirac, mul_apply_eq_comp, LinearMap.sum_apply, map_sum, dz_smoothMulRightCC,
    ← smoothCliffordOpCC_wittDagger, smoothCliffordOpCC_smoothMulRightCC]

private theorem hDiracDagger_smoothMulRightCC (lam : ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + n)) :
    (𝒮).hDiracDagger * smoothMulRightCC lam = smoothMulRightCC lam * (𝒮).hDiracDagger := by
  refine LinearMap.ext fun g => ?_
  simp only [hDiracDagger, mul_apply_eq_comp, LinearMap.sum_apply, map_sum, dzc_smoothMulRightCC,
    ← smoothCliffordOpCC_witt, smoothCliffordOpCC_smoothMulRightCC]

/-- **`H(s)[g](X) = s g(s̄ X s) s̄`**, the action of a spin element on functions. -/
def smoothSpinH {m : ℕ} (s : spinGroup (euclideanQuadraticForm m)) : Module.End ℂ (cliffordSmoothFun m) :=
  smoothMulRightCC (oneTmul (star (s : EuclideanCliffordAlgebra m))) * smoothSpinL s

theorem smoothSpinH_gaussian {m : ℕ} (s : spinGroup (euclideanQuadraticForm m)) :
    smoothSpinH s (gaussianMulC m (smoothOneC m)) = gaussianMulC m (smoothOneC m) := by
  refine cliffordSmoothFun.ext fun ξ => ?_
  have h1 : cliffordC m 1 = coordOf 1 := by simp [coordOf]
  simp only [smoothSpinH, mul_apply_eq_comp, smoothMulRightCC, smoothPointwiseCC_apply,
    smoothSpinL, smoothSubstOp_apply, gaussianMulC_apply, smoothOneC_apply, norm_matPt_spinMatrix,
    h1, map_smul, cliffordMulCC_coordOf, LinearMap.mulRight_apply, mul_one]
  rw [coordEquiv_symm_coordOf, oneTmul_mul, spinGroup.mul_star_self_of_mem s.2, coordOf_smul]
  rfl

/-- `H(s)` commutes with `∂_z`, `∂_z†` for `s ∈ Ũ(n)`. -/
theorem smoothSpinH_comm {s : EuclideanCliffordAlgebra (n + n)} (hs : s ∈ unitarySpin n) :
    (𝒮).hDirac * smoothSpinH ⟨s, hs.1⟩ = smoothSpinH ⟨s, hs.1⟩ * (𝒮).hDirac ∧
      (𝒮).hDiracDagger * smoothSpinH ⟨s, hs.1⟩ = smoothSpinH ⟨s, hs.1⟩ * (𝒮).hDiracDagger := by
  refine ⟨?_, ?_⟩
  · rw [smoothSpinH, ← mul_assoc, hDirac_smoothMulRightCC, mul_assoc, hDirac_comm_smoothSpinL hs,
      ← mul_assoc]
  · rw [smoothSpinH, ← mul_assoc, hDiracDagger_smoothMulRightCC, mul_assoc,
      hDiracDagger_comm_smoothSpinL hs, ← mul_assoc]

private theorem smoothSpinH_apply_of_comm {m : ℕ} {s : spinGroup (euclideanQuadraticForm m)}
    {D : Module.End ℂ (cliffordSmoothFun m)} (h : D * smoothSpinH s = smoothSpinH s * D)
    (g : cliffordSmoothFun m) (hg : smoothSpinH s g = g) : smoothSpinH s (D g) = D g := by
  rw [← mul_apply_eq_comp, ← h, mul_apply_eq_comp, hg]

/-- **The mother wavelets are `Ũ(n)`-invariant** [BDeSDeSS08b, §§4, 6]: `s ψ(s̄ X s) s̄ = ψ(X)`. -/
theorem smoothSpinH_hchWavelet {s : EuclideanCliffordAlgebra (n + n)} (hs : s ∈ unitarySpin n)
    (p : ℕ) :
    smoothSpinH ⟨s, hs.1⟩ (toSmoothC (hchWavelet₁ n p)) = toSmoothC (hchWavelet₁ n p) ∧
      smoothSpinH ⟨s, hs.1⟩ (toSmoothC (hchWavelet₂ n p)) = toSmoothC (hchWavelet₂ n p) ∧
      smoothSpinH ⟨s, hs.1⟩ (toSmoothC (hchWavelet₃ n p)) = toSmoothC (hchWavelet₃ n p) ∧
      smoothSpinH ⟨s, hs.1⟩ (toSmoothC (hchWavelet₄ n p)) = toSmoothC (hchWavelet₄ n p) := by
  obtain ⟨hD, hDd⟩ := smoothSpinH_comm hs
  have hL : (𝒮).laplacian * smoothSpinH ⟨s, hs.1⟩ = smoothSpinH ⟨s, hs.1⟩ * (𝒮).laplacian := by
    have cD : Commute (𝒮).hDirac (smoothSpinH ⟨s, hs.1⟩) := hD
    have cDd : Commute (𝒮).hDiracDagger (smoothSpinH ⟨s, hs.1⟩) := hDd
    rw [laplacian_eq]
    exact (((cD.mul_left cDd).add_left (cDd.mul_left cD)).smul_left (4 : ℂ)).eq
  have hLp : ∀ k : ℕ, (𝒮).laplacian ^ k * smoothSpinH ⟨s, hs.1⟩ =
      smoothSpinH ⟨s, hs.1⟩ * (𝒮).laplacian ^ k := fun k => ((Commute.pow_left hL) k).eq
  have hg := smoothSpinH_gaussian (m := n + n) ⟨s, hs.1⟩
  obtain ⟨-, -, hzD, hzDd⟩ := intertwinesC_toSmoothC_herm (n := n)
  have hLi := intertwinesC_pow (intertwinesC_toSmoothC (m := n + n)).2.2.2.2.1 p
  have hG : smoothSpinH ⟨s, hs.1⟩ (((𝒮).laplacian ^ p) (toSmoothC (gaussianC (n + n)))) =
      ((𝒮).laplacian ^ p) (toSmoothC (gaussianC (n + n))) := by
    rw [toSmoothC_gaussianC]; exact smoothSpinH_apply_of_comm (hLp p) _ hg
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hchWavelet₁, (hzDd.mul hLi).apply, mul_apply_eq_comp]
    exact smoothSpinH_apply_of_comm hDd _ hG
  · rw [hchWavelet₂, (hzD.mul hLi).apply, mul_apply_eq_comp]
    exact smoothSpinH_apply_of_comm hD _ hG
  · rw [hchWavelet₃, ((hzD.mul hzDd).mul hLi).apply, mul_apply_eq_comp, mul_apply_eq_comp]
    exact smoothSpinH_apply_of_comm hD _ (smoothSpinH_apply_of_comm hDd _ hG)
  · rw [hchWavelet₄, ((hzDd.mul hzD).mul hLi).apply, mul_apply_eq_comp, mul_apply_eq_comp]
    exact smoothSpinH_apply_of_comm hDd _ (smoothSpinH_apply_of_comm hD _ hG)

end CliffordAnalysis
