/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Fourier.SolidHarmonicFourier
public import CliffordAnalysis.Spherical.NormalizedRadialDistributions
public import CliffordAnalysis.Spherical.SphericalMonogenicPrincipalValue
public import CliffordAnalysis.Spherical.FinitePartResidue

/-!
# The Fourier spectra of `T*_{λ,p}`, `U*_{λ,p}`, `V*_{λ,p}`

[BDKD06]. For `P_p = ∑ₖ Pₖbₖ` a homogeneous monogenic of degree `p`
(`IsCliffordMonogenicHomogeneous`, `bₖ` linearly independent), the coordinates `Pₖ` and, for every
linear functional `ℓ` on `R_{0,m}`, the coordinates `ℓ(xP_p(x))`, `ℓ(P_p(x)x)` are solid harmonics on
`EuclideanSpace ℝ (Fin m)`, of degrees `p` and `p + 1` (`isSolidHarmonic_coord`,
`isSolidHarmonic_weightU`, `isSolidHarmonic_weightV`: `Δ(xP_p) = 2∂P_p = 0`). The normalized
distributions of [BDKD06, §§3.3, 5] are, coordinatewise,

`T*_{λ,p} = ∑ₖ T*_{λ,Pₖ} bₖ`, `ℓ(U*_{λ,p}) = T*_{λ−1,ℓ(xP_p)}`, `ℓ(V*_{λ,p}) = T*_{λ−1,ℓ(P_px)}`,

with `T*_{s,Q}` of `ClassicalAnalysis/Fourier/SolidHarmonicFourier.lean`:

* `sphericalTStarCoord`, `sphericalUStarCoord`, `sphericalVStarCoord`; `fourier_sphericalTStarCoord`,
  `fourier_sphericalUStarCoord`, `fourier_sphericalVStarCoord` — **[BDKD06, Theorem 2 and
  Proposition 3]**;
* `weightedFinitePartCont` — the continuation `⟨Fp r₊^ν, rᵉM_w[φ]⟩` of [BDS04]'s finite part in the
  complex `ν`; `solidHarmonicTStar_testSchwartz_eq_weightedFinitePartCont` — **`T*_{λ,Q} =
  π^{(λ+m)/2+q}/Γ((λ+m)/2+q) ⟨Fp r₊^{λ+m−1+q−e}, rᵉM_w[φ]⟩`** off the poles, for a solid harmonic
  `Q = w` of degree `q` (the source's normalization, [BDKD06, §3.3]);
* `sphericalTStarCoord_testSchwartz_of_ne`, `sphericalTStarCoord_testSchwartz_exceptional` — the
  normalization for every real `λ`: off `−m − 2p − 2l` with [BDS04]'s finite part (the monomial
  pseudofunctions at the removable points, CASES A and B of [BDKD06, §3.2]), and
  `P_pΔ^{p+l}δ` at `λ = −m − 2p − 2l`; the same for `U*`, `V*` off the integers and at
  `λ = −m − 2p − 2l − 1`;
* `tendsto_mul_weightedFinitePartCont`, `residue_case_A`, `residue_case_B`,
  `residue_case_B_eq_zero`, `residue_pole` — (3.3), CASE A, (3.7) and **[BDKD06, Theorem 1]**;
* `weightedFinitePartCont_eq_finitePartCont_mul` — **(3.2)**, `T_{λ,p} = T_λP_p` off the poles.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory Module
open scoped ContDiff SchwartzMap FourierTransform InnerProductSpace LineDeriv Laplacian

namespace CliffordAnalysis

open ClassicalAnalysis

variable {m : ℕ}

/-! ## Solid harmonics on `EuclideanSpace ℝ (Fin m)` -/

/-- **Mathlib's Laplacian of `w ∘ e` is the coordinate trace `Δw ∘ e`.** -/
theorem laplacian_comp_euclideanSpaceEquiv_eq_hessianTrace {w : EuclideanPoint m → ℝ} (hw : ContDiff ℝ 2 w)
    (x : EuclideanSpace ℝ (Fin m)) :
    Δ (w ∘ euclideanSpaceEquiv m) x = hessianTrace w (euclideanSpaceEquiv m x) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis (w ∘ euclideanSpaceEquiv m)
    (EuclideanSpace.basisFun (Fin m) ℝ), hessianTrace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show w ∘ euclideanSpaceEquiv m = w ∘ ((euclideanSpaceEquiv m :
    EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanPoint m)) from rfl,
    ContinuousLinearMap.iteratedFDeriv_comp_right _ hw _ (by simp)]
  have hdir : (fun j : Fin 2 => (euclideanSpaceEquiv m : EuclideanSpace ℝ (Fin m) →L[ℝ]
      EuclideanPoint m) (![EuclideanSpace.basisFun (Fin m) ℝ i,
        EuclideanSpace.basisFun (Fin m) ℝ i] j)) = fun _ => Pi.single i 1 := by
    funext j
    fin_cases j <;> simp
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply, hdir]
  rfl

/-- **A harmonic homogeneous function on `EuclideanPoint m` is a solid harmonic** on
`EuclideanSpace ℝ (Fin m)`. -/
theorem isSolidHarmonic_comp {q : ℕ} {w : EuclideanPoint m → ℝ} (hw : ContDiff ℝ ∞ w)
    (hh : ∀ (t : ℝ) x, w (t • x) = t ^ q * w x) (hΔ : hessianTrace w = 0) :
    IsSolidHarmonic q (w ∘ euclideanSpaceEquiv m) where
  contDiff := hw.comp (euclideanSpaceEquiv m).contDiff
  homogeneous t x := by simp only [Function.comp_apply, map_smul, hh]
  harmonic := by
    funext x
    rw [laplacian_comp_euclideanSpaceEquiv_eq_hessianTrace (hw.of_le (by simp)), hΔ]
    rfl

variable {p : ℕ} {ι : Type*} [Fintype ι] {P : ι → EuclideanPoint m → ℝ}
  {b : ι → EuclideanCliffordAlgebra m}

namespace IsCliffordMonogenicHomogeneous

variable (hP : IsCliffordMonogenicHomogeneous p P b)
include hP

/-- **The coordinates `Pₖ` are solid harmonics of degree `p`.** -/
theorem isSolidHarmonic_coord (hb : LinearIndependent ℝ b) (k : ι) :
    IsSolidHarmonic p (P k ∘ euclideanSpaceEquiv m) :=
  isSolidHarmonic_comp (hP.contDiff k) (hP.homogeneous k) (hP.hessianTrace_eq_zero hb k)

end IsCliffordMonogenicHomogeneous

/-- The weight `ℓ(xP_p(x)) = ∑ᵢₖ ℓ(eᵢbₖ) xᵢPₖ(x)` of `U_{λ,p}` read by `ℓ`. -/
def weightU (P : ι → EuclideanPoint m → ℝ) (b : ι → EuclideanCliffordAlgebra m)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) (y : EuclideanPoint m) : ℝ :=
  ℓ (∑ i, ∑ k, (y i * P k y) • (euclideanCliffordGenerator i * b k))

/-- The weight `ℓ(P_p(x)x) = ∑ᵢₖ ℓ(bₖeᵢ) xᵢPₖ(x)` of `V_{λ,p}` read by `ℓ`. -/
def weightV (P : ι → EuclideanPoint m → ℝ) (b : ι → EuclideanCliffordAlgebra m)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) (y : EuclideanPoint m) : ℝ :=
  ℓ (∑ i, ∑ k, (y i * P k y) • (b k * euclideanCliffordGenerator i))

theorem weight_eq_sum (c : Fin m → ι → EuclideanCliffordAlgebra m)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) (y : EuclideanPoint m) :
    ℓ (∑ i, ∑ k, (y i * P k y) • c i k) = ∑ i, ∑ k, ℓ (c i k) * (y i * P k y) := by
  simp only [map_sum, map_smul, smul_eq_mul, mul_comm]

namespace IsCliffordMonogenicHomogeneous

variable (hP : IsCliffordMonogenicHomogeneous p P b)
include hP

/-- `∑ᵢₖ cᵢₖ xᵢPₖ` is smooth, homogeneous of degree `p + 1`, and its Laplacian is
`2∑ᵢₖ cᵢₖ ∂ᵢPₖ` when the `Pₖ` are harmonic. -/
theorem isSolidHarmonic_weight (hb : LinearIndependent ℝ b) (c : Fin m → ι → ℝ)
    (hc : ∀ x, ∑ i, ∑ k, c i k * coordDeriv i (P k) x = 0) :
    IsSolidHarmonic (p + 1) ((fun y => ∑ i, ∑ k, c i k * (y i * P k y)) ∘ euclideanSpaceEquiv m) := by
  have hs : ∀ i k, ContDiff ℝ ∞ fun y : EuclideanPoint m => y i * P k y := fun i k =>
    (contDiff_apply ℝ (fun _ => ℝ) i).mul (hP.contDiff k)
  refine isSolidHarmonic_comp ?_ ?_ ?_
  · exact ContDiff.sum fun i _ => ContDiff.sum fun k _ => contDiff_const.mul (hs i k)
  · intro t x
    simp only [Pi.smul_apply, smul_eq_mul, hP.homogeneous, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    ring
  · rw [hessianTrace_sum _ fun i _ => ContDiff.sum fun k _ => contDiff_const.mul (hs i k)]
    funext x
    simp only [Pi.zero_apply]
    rw [← mul_zero (2 : ℝ), ← hc x, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hessianTrace_sum _ fun k _ => contDiff_const.mul (hs i k), Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hessianTrace_const_mul (hs i k), hessianTrace_coord_mul (hP.contDiff k) i,
      hP.hessianTrace_eq_zero hb k]
    simp only [Pi.zero_apply]
    ring

/-- **`ℓ(xP_p(x))` is a solid harmonic of degree `p + 1`**: `Δ(xP_p) = 2∂P_p = 0`. -/
theorem isSolidHarmonic_weightU (hb : LinearIndependent ℝ b)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    IsSolidHarmonic (p + 1) (weightU P b ℓ ∘ euclideanSpaceEquiv m) := by
  have h := hP.isSolidHarmonic_weight hb (fun i k => ℓ (euclideanCliffordGenerator i * b k)) fun x => by
    have := congrArg ℓ (hP.left_coord x)
    simpa [map_sum, map_smul, mul_comm] using this
  convert h using 2
  funext y
  exact weight_eq_sum _ ℓ y

/-- **`ℓ(P_p(x)x)` is a solid harmonic of degree `p + 1`**: `Δ(P_px) = 2P_p∂ = 0`. -/
theorem isSolidHarmonic_weightV (hb : LinearIndependent ℝ b)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    IsSolidHarmonic (p + 1) (weightV P b ℓ ∘ euclideanSpaceEquiv m) := by
  have h := hP.isSolidHarmonic_weight hb (fun i k => ℓ (b k * euclideanCliffordGenerator i)) fun x => by
    have := congrArg ℓ (hP.right_coord x)
    simpa [map_sum, map_smul, mul_comm] using this
  convert h using 2
  funext y
  exact weight_eq_sum _ ℓ y

end IsCliffordMonogenicHomogeneous

/-! ## The normalized distributions and their Fourier spectra -/

variable (m) in
/-- **The coordinate `k` of `T*_{λ,p} = ∑ₖ T*_{λ,Pₖ} bₖ`** [BDKD06, §3.3]. -/
abbrev sphericalTStarCoord (p : ℕ) (P : ι → EuclideanPoint m → ℝ) (k : ι) (s : ℂ) :
    𝓢'(EuclideanSpace ℝ (Fin m), ℂ) :=
  solidHarmonicTStar (EuclideanSpace ℝ (Fin m)) (P k ∘ euclideanSpaceEquiv m) p s

variable (m) in
/-- **The coordinate `ℓ(U*_{λ,p}) = T*_{λ−1,ℓ(xP_p)}`** [BDKD06, §5]: `U_{λ,p} = r^{λ−1}xP_p(x)`
normalized by `π^{(λ+m+1)/2+p}/Γ((λ+m+1)/2+p)`. -/
abbrev sphericalUStarCoord (p : ℕ) (P : ι → EuclideanPoint m → ℝ)
    (b : ι → EuclideanCliffordAlgebra m) (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m))
    (s : ℂ) : 𝓢'(EuclideanSpace ℝ (Fin m), ℂ) :=
  solidHarmonicTStar (EuclideanSpace ℝ (Fin m)) (weightU P b ℓ ∘ euclideanSpaceEquiv m) (p + 1)
    (s - 1)

variable (m) in
/-- **The coordinate `ℓ(V*_{λ,p}) = T*_{λ−1,ℓ(P_px)}`** [BDKD06, §5]. -/
abbrev sphericalVStarCoord (p : ℕ) (P : ι → EuclideanPoint m → ℝ)
    (b : ι → EuclideanCliffordAlgebra m) (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m))
    (s : ℂ) : 𝓢'(EuclideanSpace ℝ (Fin m), ℂ) :=
  solidHarmonicTStar (EuclideanSpace ℝ (Fin m)) (weightV P b ℓ ∘ euclideanSpaceEquiv m) (p + 1)
    (s - 1)

namespace IsCliffordMonogenicHomogeneous

variable (hP : IsCliffordMonogenicHomogeneous p P b) (hb : LinearIndependent ℝ b)
include hP hb

/-- **[BDKD06, Theorem 2]: `F[T*_{λ,p}] = i^{−p} T*_{−λ−m−2p,p}`** for every complex `λ`, in each
coordinate `bₖ`. -/
theorem fourier_sphericalTStarCoord (hm : 0 < m) (k : ι) (s : ℂ) :
    𝓕 (sphericalTStarCoord m p P k s) =
      ((-Complex.I) ^ p) • sphericalTStarCoord m p P k (-s - m - 2 * p) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin m)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hm)
  have h := (hP.isSolidHarmonic_coord hb k).fourier_solidHarmonicTStar s
  simpa using h

/-- **[BDKD06, Proposition 3]: `F[U*_{λ,p}] = i^{−p−1} U*_{−λ−m−2p,p}`** for every complex `λ`,
in every coordinate `ℓ`. -/
theorem fourier_sphericalUStarCoord (hm : 0 < m) (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m))
    (s : ℂ) : 𝓕 (sphericalUStarCoord m p P b ℓ s) =
      ((-Complex.I) ^ (p + 1)) • sphericalUStarCoord m p P b ℓ (-s - m - 2 * p) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin m)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hm)
  have h := (hP.isSolidHarmonic_weightU hb ℓ).fourier_solidHarmonicTStar (s - 1)
  simp only [finrank_euclideanSpace_fin] at h
  rw [h]
  congr 2
  push_cast; ring

/-- **[BDKD06, Proposition 3]: `F[V*_{λ,p}] = i^{−p−1} V*_{−λ−m−2p,p}`** for every complex `λ`,
in every coordinate `ℓ`. -/
theorem fourier_sphericalVStarCoord (hm : 0 < m) (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m))
    (s : ℂ) : 𝓕 (sphericalVStarCoord m p P b ℓ s) =
      ((-Complex.I) ^ (p + 1)) • sphericalVStarCoord m p P b ℓ (-s - m - 2 * p) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin m)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hm)
  have h := (hP.isSolidHarmonic_weightV hb ℓ).fourier_solidHarmonicTStar (s - 1)
  simp only [finrank_euclideanSpace_fin] at h
  rw [h]
  congr 2
  push_cast; ring

end IsCliffordMonogenicHomogeneous

/-! ## The normalization: `T*` and the finite parts of [BDS04] -/

variable (m) in
/-- **`⟨Fp r₊^ν, rᵉM_w[φ]⟩` for complex `ν`**, the continuation `finitePartCont` of [BDS04]'s
weighted finite part `weightedFinitePart`. -/
def weightedFinitePartCont (e : ℕ) (w φ : EuclideanPoint m → ℝ) (ν : ℂ) : ℂ :=
  finitePartCont (fun r => ((r ^ e * sphereIntegralRadialWeight m w φ r : ℝ) : ℂ)) ν

section Link

variable {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ)
include hφ hcs

/-- On the real line off `ν = −1, −2, …` the continuation is [BDS04]'s finite part. -/
theorem weightedFinitePartCont_ofReal_of_ne {w : EuclideanPoint m → ℝ} (hw : Continuous w)
    (e : ℕ) {ν : ℝ} (hν : ∀ n : ℕ, 0 < n → ν ≠ -(n : ℝ)) :
    weightedFinitePartCont m e w φ ν = weightedFinitePart m e ν w φ := by
  have hstrip := finitePartIndex_strip hν
  rw [weightedFinitePartCont, (finitePartCont_ofReal
    (contDiff_pow_mul_sphereIntegralRadialWeight hw hφ e)
    (hasCompactSupport_pow_mul_sphereIntegralRadialWeight w hcs e)).2.2.2.1 _ _ hstrip.1 hstrip.2,
    weightedFinitePart, finitePartPow_of_ne hν, finitePartIndex_eq_floor]

theorem analyticAt_weightedFinitePartCont {w : EuclideanPoint m → ℝ} (hw : Continuous w)
    (e : ℕ) {ν : ℂ} (h : ∀ n : ℕ, ν ≠ -(n : ℂ) - 1) :
    AnalyticAt ℂ (weightedFinitePartCont m e w φ) ν :=
  analyticAt_finitePartCont (Complex.ofRealCLM.contDiff.comp
    (contDiff_pow_mul_sphereIntegralRadialWeight hw hφ e))
    (isBigO_rpow_of_hasCompactSupport
      ((hasCompactSupport_pow_mul_sphereIntegralRadialWeight w hcs e).comp_left
        Complex.ofReal_zero)) h

/-- **The normalization off the poles** [BDKD06, §3.3]: for `w` homogeneous of degree `q` with
`w ∘ e` a solid harmonic and `e ≤ q`,
`T*_{s,w} = π^{(s+m)/2+q}/Γ((s+m)/2+q) ⟨Fp r₊^{s+m−1+q−e}, rᵉM_w[φ]⟩` for every complex `s` off the
poles of the finite part, by the identity theorem from `1 < s < 2`. -/
theorem solidHarmonicTStar_testSchwartz_eq_weightedFinitePartCont (hm : 0 < m) {q e : ℕ}
    (he : e ≤ q) {w : EuclideanPoint m → ℝ} (hw : Continuous w)
    (hh : ∀ (t : ℝ) x, w (t • x) = t ^ q * w x)
    (hQ : IsSolidHarmonic q (w ∘ euclideanSpaceEquiv m)) {s : ℂ}
    (hs : ∀ n : ℕ, s + ((m : ℂ) - 1 + q - e) ≠ -(n : ℂ) - 1) :
    solidHarmonicTStar (EuclideanSpace ℝ (Fin m)) (w ∘ euclideanSpaceEquiv m) q s
        (testSchwartz hφ hcs) =
      radialNormalizer (EuclideanSpace ℝ (Fin m)) (s + 2 * q) *
        weightedFinitePartCont m e w φ (s + ((m : ℂ) - 1 + q - e)) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin m)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hm)
  have hmr : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have heq : (e : ℝ) ≤ q := by exact_mod_cast he
  set c : ℂ := (m : ℂ) - 1 + q - e with hc
  have hnot : s ∉ Set.range fun n : ℕ => -(n : ℂ) - 1 - c := fun ⟨n, hn⟩ =>
    hs n (by rw [← hn]; ring)
  refine eqOn_compl_of_eqOn_real_Ioo (Set.countable_range _)
    (f := fun s => solidHarmonicTStar (EuclideanSpace ℝ (Fin m)) (w ∘ euclideanSpaceEquiv m) q s
      (testSchwartz hφ hcs))
    (g := fun s => radialNormalizer (EuclideanSpace ℝ (Fin m)) (s + 2 * q) *
      weightedFinitePartCont m e w φ (s + c))
    (fun s _ => (hQ.differentiable_solidHarmonicTStar _).analyticAt s)
    (fun s hs => ((differentiable_radialNormalizer.comp
        (differentiable_id.add_const _)).analyticAt s).mul
      ((analyticAt_weightedFinitePartCont hφ hcs hw e (fun n h => hs ⟨n, by
        rw [show s = s + c - c by ring, h]⟩)).comp (analyticAt_id.add analyticAt_const)))
    (a := 1) (b := 2) one_lt_two (fun x hx _ ⟨n, hn⟩ => by
      have := congrArg Complex.re hn
      simp [hc] at this
      have : (0 : ℝ) ≤ n := n.cast_nonneg
      linarith) (fun x hx1 hx2 => ?_) hnot
  simp only
  have hx0 : (0 : ℝ) < x := by linarith
  have hν : (0 : ℝ) < x + (m - 1 + q - e) := by linarith
  rw [hQ.solidHarmonicTStar_apply_of_lt (by simp only [Complex.ofReal_re]; linarith),
    show (x : ℂ) + c = ((x + (m - 1 + q - e) : ℝ) : ℂ) by rw [hc]; push_cast; ring,
    weightedFinitePartCont_ofReal_of_ne hφ hcs hw e (fun n hn h => by
      have : (0 : ℝ) < n := by exact_mod_cast hn
      linarith),
    weightedFinitePart_eq_integral hm hw hφ hcs e (by linarith)]
  congr 1
  rw [← integral_complex_ofReal, ← integral_euclideanSpaceEquiv]
  congr 1; funext y
  rw [testSchwartz_apply, euclideanNorm_euclideanSpaceEquiv]
  rcases eq_or_ne y 0 with rfl | hy
  · simp [Real.zero_rpow (by linarith : x + (m - 1 + q - e) + e - m + 1 ≠ 0),
      Complex.zero_cpow (by exact_mod_cast hx0.ne' : (x : ℂ) ≠ 0)]
  · have hn : 0 < ‖y‖ := norm_pos_iff.2 hy
    have hhom := hh ‖y‖⁻¹ (euclideanSpaceEquiv m y)
    rw [hhom, ← Complex.ofReal_cpow hn.le,
      show x + (m - 1 + q - e) + e - m + 1 = x + q by ring, Real.rpow_add hn, Real.rpow_natCast]
    simp only [Function.comp_apply]
    have : ‖y‖ ^ q * ‖y‖⁻¹ ^ q = 1 := by rw [← mul_pow, mul_inv_cancel₀ hn.ne', one_pow]
    have this' : ((‖y‖ : ℂ)) ^ q * ((‖y‖ : ℂ))⁻¹ ^ q = 1 := by exact_mod_cast this
    push_cast
    linear_combination (-(↑(‖y‖ ^ x) * ↑(w (euclideanSpaceEquiv m y)) *
      ↑(φ (euclideanSpaceEquiv m y))) : ℂ) * this'

end Link

/-- **[BDKD06, (3.6)] for `l < q`, on test functions**: `Δˡ(wφ)(0) = 0` for a solid harmonic `w` of
degree `q`. -/
theorem hessianTrace_iterate_mul_apply_zero_of_isSolidHarmonic (hm : 0 < m) {q : ℕ}
    {w : EuclideanPoint m → ℝ} (hw : ContDiff ℝ ∞ w)
    (hQ : IsSolidHarmonic q (w ∘ euclideanSpaceEquiv m)) {φ : EuclideanPoint m → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) {l : ℕ} (hl : l < q) :
    hessianTrace^[l] (fun x => w x * φ x) 0 = 0 := by
  have : Nontrivial (EuclideanSpace ℝ (Fin m)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hm)
  have h := hQ.iterate_laplacian_schwartzMul_apply_zero hl (testSchwartz hφ hcs)
  have hs : schwartzMul (w ∘ euclideanSpaceEquiv m) (testSchwartz hφ hcs) =
      testSchwartz (hw.mul hφ) (hcs.mul_left (f := w)) := by
    ext x
    rw [schwartzMul_apply hQ.hasTemperateGrowth_ofReal, testSchwartz_apply, testSchwartz_apply]
    push_cast
    rfl
  rw [hs, iterate_laplacian_testSchwartz, testSchwartz_apply, map_zero] at h
  exact_mod_cast h

namespace IsCliffordMonogenicHomogeneous

variable (hP : IsCliffordMonogenicHomogeneous p P b) (hb : LinearIndependent ℝ b)
  {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ)
include hP hb hφ hcs

omit hb in
theorem schwartzMul_testSchwartz (k : ι) (hQ : IsSolidHarmonic p (P k ∘ euclideanSpaceEquiv m)) :
    schwartzMul (P k ∘ euclideanSpaceEquiv m) (testSchwartz hφ hcs) =
      testSchwartz ((hP.contDiff k).mul hφ) (hcs.mul_left (f := P k)) := by
  ext x
  rw [schwartzMul_apply hQ.hasTemperateGrowth_ofReal, testSchwartz_apply, testSchwartz_apply]
  push_cast
  rfl

/-- **[BDKD06, (3.6)] for `l < p`, on test functions**: `Δˡ(Pₖφ)(0) = 0`. -/
theorem hessianTrace_iterate_mul_apply_zero (hm : 0 < m) (k : ι) {l : ℕ} (hl : l < p) :
    hessianTrace^[l] (fun x => P k x * φ x) 0 = 0 :=
  hessianTrace_iterate_mul_apply_zero_of_isSolidHarmonic hm (hP.contDiff k)
    (hP.isSolidHarmonic_coord hb k) hφ hcs hl

/-- **The normalization off the poles of the finite part**, complex `λ` [BDKD06, §3.3]:
`T*_{λ,Pₖ} = π^{(λ+m)/2+p}/Γ((λ+m)/2+p) ⟨Fp r₊^{λ+m−1+p_e}, rᵉM_{Pₖ}[φ]⟩`. -/
theorem sphericalTStarCoord_testSchwartz (hm : 0 < m) (k : ι) {s : ℂ}
    (hs : ∀ n : ℕ, s + m - 1 + ((2 * (p / 2) : ℕ) : ℂ) ≠ -(n : ℂ) - 1) :
    sphericalTStarCoord m p P k s (testSchwartz hφ hcs) =
      radialNormalizer (EuclideanSpace ℝ (Fin m)) (s + 2 * p) *
        weightedFinitePartCont m (p % 2) (P k) φ (s + m - 1 + ((2 * (p / 2) : ℕ) : ℂ)) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin m)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hm)
  have hc : ((m : ℂ) - 1 + p - ((p % 2 : ℕ) : ℂ)) = m - 1 + ((2 * (p / 2) : ℕ) : ℂ) := by
    linear_combination -natCast_two_mul_div_two_add_mod_two (R := ℂ) p
  have h := solidHarmonicTStar_testSchwartz_eq_weightedFinitePartCont hφ hcs hm (Nat.mod_le p 2)
    (hP.contDiff k).continuous (hP.homogeneous k) (hP.isSolidHarmonic_coord hb k)
    (s := s) (fun n => by rw [hc, ← add_assoc, ← add_sub_assoc]; exact hs n)
  rw [hc, ← add_assoc, ← add_sub_assoc] at h
  exact h

/-- **The normalization for every real `λ` but the poles `−m − 2p − 2l`** [BDKD06, §3.3]:
`T*_{λ,Pₖ} = π^{(λ+m)/2+p}/Γ((λ+m)/2+p) ⟨Fp r₊^{λ+m−1+p_e}, rᵉM_{Pₖ}[φ]⟩` with [BDS04]'s finite part,
which at `λ + m − 1 + p_e = −n` is the monomial pseudofunction `Fp r₊^{−n}` — the limits of CASES A
and B of [BDKD06, §3.2], whose residues vanish. -/
theorem sphericalTStarCoord_testSchwartz_of_ne (hm : 0 < m) (k : ι) {s : ℝ}
    (hs : ∀ l : ℕ, s ≠ -(m : ℝ) - 2 * p - 2 * l) :
    sphericalTStarCoord m p P k s (testSchwartz hφ hcs) =
      radialNormalizer (EuclideanSpace ℝ (Fin m)) (s + 2 * p) *
        (weightedFinitePart m (p % 2) (s + m - 1 + ((2 * (p / 2) : ℕ) : ℝ)) (P k) φ : ℂ) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin m)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hm)
  have hGs := contDiff_pow_mul_sphereIntegralRadialWeight (hP.contDiff k).continuous hφ (p % 2)
  have hGc := hasCompactSupport_pow_mul_sphereIntegralRadialWeight (P k) hcs (p % 2)
  set ν : ℝ := s + m - 1 + ((2 * (p / 2) : ℕ) : ℝ) with hν
  have hνc : (s : ℂ) + m - 1 + ((2 * (p / 2) : ℕ) : ℂ) = (ν : ℂ) := by rw [hν]; push_cast; ring
  by_cases hint : ∀ n : ℕ, 0 < n → ν ≠ -(n : ℝ)
  · rw [hP.sphericalTStarCoord_testSchwartz hb hφ hcs hm k (fun n h => hint (n + 1) n.succ_pos
      (by rw [hνc] at h; exact_mod_cast (by rw [h]; push_cast; ring : (ν : ℂ) = -((n + 1 : ℕ) : ℂ)))),
      hνc, weightedFinitePartCont_ofReal_of_ne hφ hcs (hP.contDiff k).continuous _ hint]
  · push Not at hint
    obtain ⟨n, hn, hνn⟩ := hint
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [add_comm] at hνn
    -- the Taylor coefficient of order `n` vanishes: by parity, or by (3.6)
    have hk : iteratedDeriv n (fun r => r ^ (p % 2) * sphereIntegralRadialWeight m (P k) φ r) 0 =
        0 := by
      rcases Nat.even_or_odd n with ⟨l, rfl⟩ | hodd
      · rw [← two_mul, (hP.mean_taylor hm hφ k).2.2 l,
          hP.hessianTrace_iterate_mul_apply_zero hb hφ hcs hm k ?_, mul_zero, mul_zero]
        by_contra hge
        push Not at hge
        refine hs (p / 2 + l - p) ?_
        have hp2 := natCast_two_mul_div_two_add_mod_two (R := ℝ) p
        have : ((p / 2 + l - p : ℕ) : ℝ) = (p / 2 : ℕ) + l - p := by
          rw [Nat.cast_sub hge]; push_cast; ring
        rw [this]
        have e1 := hνn
        rw [hν] at e1
        push_cast at e1
        linarith
      · exact (hP.mean_taylor hm hφ k).2.1 n hodd
    have hval := eq_mul_pseudofunction_of_removable
      (F := fun z => sphericalTStarCoord m p P k z (testSchwartz hφ hcs))
      (c := fun z => radialNormalizer (EuclideanSpace ℝ (Fin m)) (z + 2 * p)) (s₀ := (s : ℂ))
      (a := (m : ℂ) - 1 + ((2 * (p / 2) : ℕ) : ℂ))
      (((hP.isSolidHarmonic_coord hb k).differentiable_solidHarmonicTStar _).continuous.continuousAt)
      ((differentiable_radialNormalizer.comp (differentiable_id.add_const _)).continuous.continuousAt)
      hGs hGc hk (by
        rw [show (s : ℂ) + ((m : ℂ) - 1 + ((2 * (p / 2) : ℕ) : ℂ)) = ν by rw [← hνc]; ring, hνn]
        push_cast; ring) (by
        have h0 : (s : ℂ) + ((m : ℂ) - 1 + ((2 * (p / 2) : ℕ) : ℂ)) = -((n + 1 : ℕ) : ℂ) := by
          rw [show (s : ℂ) + ((m : ℂ) - 1 + ((2 * (p / 2) : ℕ) : ℂ)) = ν by rw [← hνc]; ring, hνn]
          push_cast; ring
        filter_upwards [eventually_add_ne_neg_natCast_sub_one h0] with z hz
        refine ⟨fun k' h => hz k' (by linear_combination h), ?_⟩
        rw [hP.sphericalTStarCoord_testSchwartz hb hφ hcs hm k (fun n' h => hz n' (by
          rw [← h]; ring))]
        rw [weightedFinitePartCont]
        congr 2
        ring)
    rw [hval, weightedFinitePart, hνn, finitePartPow_neg_natCast (by omega)]

/-- **The normalization at the poles** [BDKD06, §3.3]: `T*_{−m−2p−2l,p} = (−1)ˡ l! π^{m/2−l}/
(2^{2p+2l}(p + l)! Γ(m/2 + p + l)) P_pΔ^{p+l}δ`, in the coordinate `bₖ`:
`⟨P_pΔ^{p+l}δ, φ⟩ = ∑ₖ Δ^{p+l}(Pₖφ)(0) bₖ`. -/
theorem sphericalTStarCoord_testSchwartz_exceptional (hm : 0 < m) (k : ι) (l : ℕ) :
    sphericalTStarCoord m p P k (-(m : ℂ) - 2 * p - 2 * l) (testSchwartz hφ hcs) =
      (-1) ^ l * (l.factorial : ℂ) * ((Real.pi ^ ((m : ℝ) / 2 - l) /
        (2 ^ (2 * p + 2 * l) * ((p + l).factorial : ℝ) * Real.Gamma (m / 2 + p + l)) : ℝ) : ℂ) *
          ((hessianTrace^[p + l] (fun x => P k x * φ x) 0 : ℝ) : ℂ) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin m)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hm)
  have hQ := hP.isSolidHarmonic_coord hb k
  have h := hQ.solidHarmonicTStar_exceptional l (testSchwartz hφ hcs)
  simp only [finrank_euclideanSpace_fin] at h
  rw [hP.schwartzMul_testSchwartz hφ hcs k hQ, iterate_laplacian_testSchwartz, testSchwartz_apply,
    map_zero] at h
  exact h

omit hb in
/-- **[BDKD06, (3.3)]**: at `λ = −m − p_e − n`, the residue of `⟨T_{λ,p}, φ⟩`, coordinate `bₖ`, is
`a_m⟨(−1)ⁿ/n! δ⁽ⁿ⁾, Σ⁰_p[φ]⟩ = (−1)ⁿ/n! (−1)ⁿ (rᵉM_{Pₖ})⁽ⁿ⁾(0)` (the source's `n` is `n + 1`). -/
theorem tendsto_mul_weightedFinitePartCont (k : ι) (n : ℕ) :
    Tendsto (fun z : ℂ => (z - (-(m : ℂ) - ((2 * (p / 2) : ℕ) : ℂ) - n)) *
        weightedFinitePartCont m (p % 2) (P k) φ (z + m - 1 + ((2 * (p / 2) : ℕ) : ℂ)))
      (𝓝[≠] (-(m : ℂ) - ((2 * (p / 2) : ℕ) : ℂ) - n))
      (𝓝 ((-1) ^ n / (n.factorial : ℂ) * ((-1) ^ n * ((iteratedDeriv n
        (fun r => r ^ (p % 2) * sphereIntegralRadialWeight m (P k) φ r) 0 : ℝ) : ℂ)))) := by
  have h := (finitePartCont_ofReal (contDiff_pow_mul_sphereIntegralRadialWeight
    (hP.contDiff k).continuous hφ (p % 2))
    (hasCompactSupport_pow_mul_sphereIntegralRadialWeight (P k) hcs (p % 2))).2.2.2.2 n
  have hs := tendsto_add_const_nhdsNE ((m : ℂ) - 1 + ((2 * (p / 2) : ℕ) : ℂ))
    (-(m : ℂ) - ((2 * (p / 2) : ℕ) : ℂ) - n)
  rw [show -(m : ℂ) - ((2 * (p / 2) : ℕ) : ℂ) - n + ((m : ℂ) - 1 + ((2 * (p / 2) : ℕ) : ℂ)) =
    -(n : ℂ) - 1 by ring] at hs
  refine (h.comp hs).congr fun z => ?_
  simp only [Function.comp_apply, weightedFinitePartCont]
  congr 1 <;> ring_nf

omit hb in
/-- **CASE A of [BDKD06, §3.2]**: at `λ = −m − p_e − 2l − 1` the residue vanishes, the odd
derivatives of the mean vanishing at `0` (Proposition 1). -/
theorem residue_case_A (hm : 0 < m) (k : ι) (l : ℕ) :
    Tendsto (fun z : ℂ => (z - (-(m : ℂ) - ((2 * (p / 2) : ℕ) : ℂ) - (2 * l + 1 : ℕ))) *
        weightedFinitePartCont m (p % 2) (P k) φ (z + m - 1 + ((2 * (p / 2) : ℕ) : ℂ)))
      (𝓝[≠] (-(m : ℂ) - ((2 * (p / 2) : ℕ) : ℂ) - (2 * l + 1 : ℕ))) (𝓝 0) := by
  have h := hP.tendsto_mul_weightedFinitePartCont hφ hcs k (2 * l + 1)
  rwa [(hP.mean_taylor hm hφ k).2.1 (2 * l + 1) (odd_two_mul_add_one l), Complex.ofReal_zero,
    mul_zero, mul_zero] at h

omit hb in
/-- **CASE B of [BDKD06, §3.2], (3.7)**: at `λ = −m − p_e − 2l` the residue of `⟨T_{λ,p}, φ⟩`,
coordinate `bₖ`, is `a_m/((p_e + 2l)! C(p_e/2 + l)) ⟨P_pΔ^{p_e/2+l}δ, φ⟩`. -/
theorem residue_case_B (hm : 0 < m) (k : ι) (l : ℕ) :
    Tendsto (fun z : ℂ => (z - (-(m : ℂ) - ((2 * (p / 2) : ℕ) : ℂ) - (2 * l : ℕ))) *
        weightedFinitePartCont m (p % 2) (P k) φ (z + m - 1 + ((2 * (p / 2) : ℕ) : ℂ)))
      (𝓝[≠] (-(m : ℂ) - ((2 * (p / 2) : ℕ) : ℂ) - (2 * l : ℕ)))
      (𝓝 ((radialResidueCoeff m (p / 2 + l) *
        hessianTrace^[p / 2 + l] (fun x => P k x * φ x) 0 : ℝ) : ℂ)) := by
  have h := hP.tendsto_mul_weightedFinitePartCont hφ hcs k (2 * l)
  convert h using 2
  rw [(hP.mean_taylor hm hφ k).2.2 l, radialResidueCoeff, sphericalMeanCoeff]
  have hf : ((2 * l).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have hpow : ((-1 : ℂ) ^ (2 * l)) = 1 := by rw [pow_mul]; norm_num
  rw [hpow]
  push_cast
  field_simp

/-- **CASE B of [BDKD06, §3.2], the removable points**: by (3.6), the residue at
`λ = −m − p_e − 2l` vanishes for `l < p − p_e/2`. -/
theorem residue_case_B_eq_zero (hm : 0 < m) (k : ι) {l : ℕ} (hl : p / 2 + l < p) :
    Tendsto (fun z : ℂ => (z - (-(m : ℂ) - ((2 * (p / 2) : ℕ) : ℂ) - (2 * l : ℕ))) *
        weightedFinitePartCont m (p % 2) (P k) φ (z + m - 1 + ((2 * (p / 2) : ℕ) : ℂ)))
      (𝓝[≠] (-(m : ℂ) - ((2 * (p / 2) : ℕ) : ℂ) - (2 * l : ℕ))) (𝓝 0) := by
  have h := hP.residue_case_B hφ hcs hm k l
  rwa [hP.hessianTrace_iterate_mul_apply_zero hb hφ hcs hm k hl, mul_zero, Complex.ofReal_zero] at h

omit hb in
/-- **[BDKD06, Theorem 1]**: `T_{λ,p}` has at `λ = −m − 2p − 2l` the residue
`a_m/((2p + 2l)! C(p + l)) P_pΔ^{p+l}δ`, in the coordinate `bₖ`. -/
theorem residue_pole (hm : 0 < m) (k : ι) (l : ℕ) :
    Tendsto (fun z : ℂ => (z - (-(m : ℂ) - 2 * p - 2 * l)) *
        weightedFinitePartCont m (p % 2) (P k) φ (z + m - 1 + ((2 * (p / 2) : ℕ) : ℂ)))
      (𝓝[≠] (-(m : ℂ) - 2 * p - 2 * l))
      (𝓝 ((radialResidueCoeff m (p + l) *
        hessianTrace^[p + l] (fun x => P k x * φ x) 0 : ℝ) : ℂ)) := by
  have h := hP.residue_case_B hφ hcs hm k (p - p / 2 + l)
  have hp : p / 2 + (p - p / 2 + l) = p + l := by omega
  have hz : -(m : ℂ) - ((2 * (p / 2) : ℕ) : ℂ) - ((2 * (p - p / 2 + l) : ℕ) : ℂ) =
      -(m : ℂ) - 2 * p - 2 * l := by
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_sub (Nat.div_le_self p 2)]
    push_cast; ring
  rwa [hp, hz] at h

/-- **[BDKD06, (3.2)]: `T_{λ,p} = T_λP_p`** for complex `λ ∉ {−m − n} ∪ {−m − n − p_e}`, coordinate
`bₖ`: `⟨Fp r₊^{λ+m−1+p_e}, rᵉM_{Pₖ}[φ]⟩ = ⟨Fp r₊^{λ+m−1}, M[Pₖφ]⟩ = ⟨T_λ, Pₖφ⟩`. -/
theorem weightedFinitePartCont_eq_finitePartCont_mul (hm : 0 < m) (k : ι) {s : ℂ}
    (hs : ∀ n : ℕ, s ≠ -(m : ℂ) - n) :
    weightedFinitePartCont m (p % 2) (P k) φ (s + m - 1 + ((2 * (p / 2) : ℕ) : ℂ)) =
      finitePartCont (fun r => (sphereIntegralRadial m (fun x => P k x * φ x) r : ℂ))
        (s + m - 1) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin m)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hm)
  have hQ := hP.isSolidHarmonic_coord hb k
  have h1 := hP.sphericalTStarCoord_testSchwartz hb hφ hcs hm k (s := s) (fun n h => hs
    (n + 2 * (p / 2)) (by push_cast at h ⊢; linear_combination h))
  have h2 := hQ.pochC_mul_solidHarmonicTStar s (testSchwartz hφ hcs)
  rw [hP.schwartzMul_testSchwartz hφ hcs k hQ, tStar_testSchwartz_eq_finitePartCont hm _ _ hs] at h2
  have h3 := pochC_mul_radialNormalizer (V := EuclideanSpace ℝ (Fin m)) s p
  simp only [finrank_euclideanSpace_fin] at h2 h3
  rw [h1] at h2
  have hN : radialNormalizer (EuclideanSpace ℝ (Fin m)) s ≠ 0 := by
    rw [radialNormalizer_euclideanSpace]
    refine mul_ne_zero ?_ (inv_ne_zero (Complex.Gamma_ne_zero fun j hj => hs (2 * j) ?_))
    · exact (Complex.cpow_ne_zero_iff_of_exponent_ne_zero (by
        intro h0; exact hs 0 (by linear_combination 2 * h0))).2 (by exact_mod_cast Real.pi_ne_zero)
    · push_cast; linear_combination 2 * hj
  have hπ : (Real.pi : ℂ) ^ p ≠ 0 := pow_ne_zero _ (by exact_mod_cast Real.pi_ne_zero)
  refine mul_left_cancel₀ (mul_ne_zero hπ hN) ?_
  linear_combination h2 - weightedFinitePartCont m (p % 2) (P k) φ
    (s + m - 1 + ((2 * (p / 2) : ℕ) : ℂ)) * h3

end IsCliffordMonogenicHomogeneous

/-! ## `U*_{λ,p}` and `V*_{λ,p}`: the normalization -/

namespace IsCliffordMonogenicHomogeneous

variable (hP : IsCliffordMonogenicHomogeneous p P b)
include hP

theorem contDiff_coordWeight (c : Fin m → ι → ℝ) :
    ContDiff ℝ ∞ (fun y : EuclideanPoint m => ∑ i, ∑ k, c i k * (y i * P k y)) :=
  ContDiff.sum fun i _ => ContDiff.sum fun k _ => contDiff_const.mul
    ((contDiff_apply ℝ (fun _ => ℝ) i).mul (hP.contDiff k))

theorem coordWeight_homogeneous (c : Fin m → ι → ℝ) (t : ℝ) (x : EuclideanPoint m) :
    (fun y : EuclideanPoint m => ∑ i, ∑ k, c i k * (y i * P k y)) (t • x) =
      t ^ (p + 1) * (fun y : EuclideanPoint m => ∑ i, ∑ k, c i k * (y i * P k y)) x := by
  simp only [Pi.smul_apply, smul_eq_mul, hP.homogeneous, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  ring

omit hP in
theorem weightU_eq (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    weightU P b ℓ = fun y => ∑ i, ∑ k, ℓ (euclideanCliffordGenerator i * b k) * (y i * P k y) :=
  funext fun y => weight_eq_sum _ ℓ y

omit hP in
theorem weightV_eq (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    weightV P b ℓ = fun y => ∑ i, ∑ k, ℓ (b k * euclideanCliffordGenerator i) * (y i * P k y) :=
  funext fun y => weight_eq_sum _ ℓ y

variable {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ)
include hφ hcs

/-- `ℓ(U_{λ,p}) = ⟨Fp r₊^{λ+m−1+p_e}, rᵉM_{ℓ(xP_p)}[φ]⟩`. -/
theorem dual_cliffordSphericalU (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) (s : ℝ) :
    ℓ (cliffordSphericalU m p P b s φ) =
      weightedFinitePart m (p % 2) (s + m - 1 + ((2 * (p / 2) : ℕ) : ℝ)) (weightU P b ℓ) φ := by
  have hdual := dual_sum_weightedFinitePart_smul hφ hcs (p % 2)
    (s + m - 1 + ((2 * (p / 2) : ℕ) : ℝ))
    (fun (ik : Fin m × ι) x => x ik.1 * P ik.2 x)
    (fun (ik : Fin m × ι) => euclideanCliffordGenerator ik.1 * b ik.2)
    (fun ik => (continuous_apply ik.1).mul (hP.contDiff ik.2).continuous) ℓ
  rw [cliffordSphericalU, ← Fintype.sum_prod_type' (f := fun i k =>
      weightedFinitePart m (p % 2) (s + m - 1 + ((2 * (p / 2) : ℕ) : ℝ))
        (fun x => x i * P k x) φ • (euclideanCliffordGenerator i * b k)), hdual]
  refine congrArg (fun w => weightedFinitePart m (p % 2) _ w φ) (funext fun y => ?_)
  rw [weightU, ← Fintype.sum_prod_type']

/-- `ℓ(V_{λ,p}) = ⟨Fp r₊^{λ+m−1+p_e}, rᵉM_{ℓ(P_px)}[φ]⟩`. -/
theorem dual_cliffordSphericalV (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) (s : ℝ) :
    ℓ (cliffordSphericalV m p P b s φ) =
      weightedFinitePart m (p % 2) (s + m - 1 + ((2 * (p / 2) : ℕ) : ℝ)) (weightV P b ℓ) φ := by
  have hdual := dual_sum_weightedFinitePart_smul hφ hcs (p % 2)
    (s + m - 1 + ((2 * (p / 2) : ℕ) : ℝ))
    (fun (ik : Fin m × ι) x => x ik.1 * P ik.2 x)
    (fun (ik : Fin m × ι) => b ik.2 * euclideanCliffordGenerator ik.1)
    (fun ik => (continuous_apply ik.1).mul (hP.contDiff ik.2).continuous) ℓ
  rw [cliffordSphericalV, ← Fintype.sum_prod_type' (f := fun i k =>
      weightedFinitePart m (p % 2) (s + m - 1 + ((2 * (p / 2) : ℕ) : ℝ))
        (fun x => x i * P k x) φ • (b k * euclideanCliffordGenerator i)), hdual]
  refine congrArg (fun w => weightedFinitePart m (p % 2) _ w φ) (funext fun y => ?_)
  rw [weightV, ← Fintype.sum_prod_type']

/-- The normalization of `U*`, `V*` off the poles of the finite part, for the weight
`∑ᵢₖ cᵢₖ xᵢPₖ`: `T*_{λ−1,w} = π^{(λ+m+1)/2+p}/Γ((λ+m+1)/2+p) ⟨Fp r₊^{λ+m−1+p_e}, rᵉM_w[φ]⟩`. -/
theorem coordWeight_testSchwartz (hm : 0 < m) (c : Fin m → ι → ℝ)
    (hQ : IsSolidHarmonic (p + 1)
      ((fun y => ∑ i, ∑ k, c i k * (y i * P k y)) ∘ euclideanSpaceEquiv m)) {s : ℂ}
    (hs : ∀ n : ℕ, s + m - 1 + ((2 * (p / 2) : ℕ) : ℂ) ≠ -(n : ℂ) - 1) :
    solidHarmonicTStar (EuclideanSpace ℝ (Fin m))
        ((fun y => ∑ i, ∑ k, c i k * (y i * P k y)) ∘ euclideanSpaceEquiv m) (p + 1) (s - 1)
        (testSchwartz hφ hcs) =
      radialNormalizer (EuclideanSpace ℝ (Fin m)) (s + 2 * p + 1) *
        weightedFinitePartCont m (p % 2) (fun y => ∑ i, ∑ k, c i k * (y i * P k y)) φ
          (s + m - 1 + ((2 * (p / 2) : ℕ) : ℂ)) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin m)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hm)
  have hc : s - 1 + ((m : ℂ) - 1 + ((p + 1 : ℕ) : ℂ) - ((p % 2 : ℕ) : ℂ)) =
      s + m - 1 + ((2 * (p / 2) : ℕ) : ℂ) := by
    have := natCast_two_mul_div_two_add_mod_two (R := ℂ) p
    push_cast at this ⊢
    linear_combination -this
  have h := solidHarmonicTStar_testSchwartz_eq_weightedFinitePartCont hφ hcs hm
    (q := p + 1) (e := p % 2) (by have := Nat.mod_le p 2; omega)
    (hP.contDiff_coordWeight c).continuous (hP.coordWeight_homogeneous c) hQ (s := s - 1)
    (fun n => by rw [hc]; exact hs n)
  rw [hc, show s - 1 + 2 * ((p + 1 : ℕ) : ℂ) = s + 2 * p + 1 by push_cast; ring] at h
  exact h

/-- At the poles: `T*_{λ−1,w}` at `λ = −m − 2p − 2l − 1`, `w = ∑ᵢₖ cᵢₖxᵢPₖ`, is
`(−1)ˡ l! π^{m/2−l}/(2^{2p+2l+2}(p + l + 1)! Γ(m/2 + p + l + 1)) ∑ᵢₖ cᵢₖ 2(p + l + 1) ∂ᵢΔ^{p+l}(Pₖφ)(0)`,
from `Δ^{j+1}(xᵢψ)(0) = 2(j + 1)∂ᵢΔʲψ(0)`. -/
theorem coordWeight_exceptional (hm : 0 < m) (c : Fin m → ι → ℝ)
    (hQ : IsSolidHarmonic (p + 1)
      ((fun y => ∑ i, ∑ k, c i k * (y i * P k y)) ∘ euclideanSpaceEquiv m)) (l : ℕ) :
    solidHarmonicTStar (EuclideanSpace ℝ (Fin m))
        ((fun y => ∑ i, ∑ k, c i k * (y i * P k y)) ∘ euclideanSpaceEquiv m) (p + 1)
        ((-(m : ℂ) - 2 * p - 2 * l - 1) - 1) (testSchwartz hφ hcs) =
      (-1) ^ l * (l.factorial : ℂ) * ((Real.pi ^ ((m : ℝ) / 2 - l) /
        (2 ^ (2 * (p + 1) + 2 * l) * ((p + 1 + l).factorial : ℝ) *
          Real.Gamma (m / 2 + (p + 1 : ℕ) + l)) : ℝ) : ℂ) *
        ((∑ i, ∑ k, c i k * (2 * (p + l + 1 : ℕ) *
          coordDeriv i (hessianTrace^[p + l] (fun x => P k x * φ x)) 0) : ℝ) : ℂ) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin m)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hm)
  have h := hQ.solidHarmonicTStar_exceptional l (testSchwartz hφ hcs)
  simp only [finrank_euclideanSpace_fin] at h
  rw [show (-(m : ℂ) - 2 * p - 2 * l - 1) - 1 = -(m : ℂ) - 2 * ((p + 1 : ℕ) : ℂ) - 2 * l by
    push_cast; ring, h]
  have hsm : ∀ i k, ContDiff ℝ ∞ fun y : EuclideanPoint m => c i k * (y i * (P k y * φ y)) :=
    fun i k => contDiff_const.mul ((contDiff_apply ℝ (fun _ => ℝ) i).mul
      ((hP.contDiff k).mul hφ))
  have hS : schwartzMul ((fun y => ∑ i, ∑ k, c i k * (y i * P k y)) ∘ euclideanSpaceEquiv m)
      (testSchwartz hφ hcs) = testSchwartz (ContDiff.sum fun i _ => ContDiff.sum fun k _ => hsm i k)
        (HasCompactSupport.mono (f' := fun x : EuclideanPoint m =>
          ∑ i, ∑ k, c i k * (x i * (P k x * φ x))) hcs fun x hx h0 => hx (by simp [h0])) := by
    ext x
    rw [schwartzMul_apply hQ.hasTemperateGrowth_ofReal, testSchwartz_apply, testSchwartz_apply]
    simp only [Function.comp_apply]
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [hS, iterate_laplacian_testSchwartz, testSchwartz_apply, map_zero,
    show p + 1 + l = (p + l) + 1 by ring,
    hessianTrace_iterate_sum _ (fun i _ => ContDiff.sum fun k _ => hsm i k)]
  congr 2
  simp only
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hessianTrace_iterate_sum _ (fun k _ => hsm i k)]
  push_cast
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hessianTrace_iterate_const_mul ((contDiff_apply ℝ (fun _ => ℝ) i).mul
    ((hP.contDiff k).mul hφ))]
  beta_reduce
  rw [hessianTrace_iterate_coord_mul_zero ((hP.contDiff k).mul hφ) i]
  push_cast
  ring

variable (hb : LinearIndependent ℝ b)
include hb

/-- **The normalization of `U*_{λ,p}` off the poles of the finite part** [BDKD06, §5], complex
`λ`: `ℓ(U*_{λ,p}) = π^{(λ+m+1)/2+p}/Γ((λ+m+1)/2+p) ⟨Fp r₊^{λ+m−1+p_e}, rᵉM_{ℓ(xP_p)}[φ]⟩`. -/
theorem sphericalUStarCoord_testSchwartz (hm : 0 < m)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) {s : ℂ}
    (hs : ∀ n : ℕ, s + m - 1 + ((2 * (p / 2) : ℕ) : ℂ) ≠ -(n : ℂ) - 1) :
    sphericalUStarCoord m p P b ℓ s (testSchwartz hφ hcs) =
      radialNormalizer (EuclideanSpace ℝ (Fin m)) (s + 2 * p + 1) *
        weightedFinitePartCont m (p % 2) (weightU P b ℓ) φ (s + m - 1 + ((2 * (p / 2) : ℕ) : ℂ)) := by
  have hQ := hP.isSolidHarmonic_weightU hb ℓ
  rw [sphericalUStarCoord]
  rw [weightU_eq ℓ] at hQ ⊢
  exact hP.coordWeight_testSchwartz hφ hcs hm _ hQ hs

/-- **The normalization of `V*_{λ,p}` off the poles of the finite part** [BDKD06, §5]. -/
theorem sphericalVStarCoord_testSchwartz (hm : 0 < m)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) {s : ℂ}
    (hs : ∀ n : ℕ, s + m - 1 + ((2 * (p / 2) : ℕ) : ℂ) ≠ -(n : ℂ) - 1) :
    sphericalVStarCoord m p P b ℓ s (testSchwartz hφ hcs) =
      radialNormalizer (EuclideanSpace ℝ (Fin m)) (s + 2 * p + 1) *
        weightedFinitePartCont m (p % 2) (weightV P b ℓ) φ (s + m - 1 + ((2 * (p / 2) : ℕ) : ℂ)) := by
  have hQ := hP.isSolidHarmonic_weightV hb ℓ
  rw [sphericalVStarCoord]
  rw [weightV_eq ℓ] at hQ ⊢
  exact hP.coordWeight_testSchwartz hφ hcs hm _ hQ hs

/-- **`U*_{λ,p} = π^{(λ+m+1)/2+p}U_{λ,p}/Γ((λ+m+1)/2+p)`** [BDKD06, §5] for real `λ` with
`λ + m − 1 + p_e ∉ {−1, −2, …}`, `U_{λ,p}` [BDS04]'s, in every coordinate `ℓ`. -/
theorem sphericalUStarCoord_testSchwartz_ofReal (hm : 0 < m)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) {s : ℝ}
    (hs : ∀ n : ℕ, 0 < n → s + m - 1 + ((2 * (p / 2) : ℕ) : ℝ) ≠ -(n : ℝ)) :
    sphericalUStarCoord m p P b ℓ s (testSchwartz hφ hcs) =
      radialNormalizer (EuclideanSpace ℝ (Fin m)) (s + 2 * p + 1) *
        (ℓ (cliffordSphericalU m p P b s φ) : ℂ) := by
  have hs' : ∀ n : ℕ, (s : ℂ) + m - 1 + ((2 * (p / 2) : ℕ) : ℂ) ≠ -(n : ℂ) - 1 := fun n h => by
    apply hs (n + 1) n.succ_pos
    have := congrArg Complex.re h
    simp at this
    push_cast
    linarith
  have hw : Continuous (weightU P b ℓ) := by
    rw [weightU_eq ℓ]; exact (hP.contDiff_coordWeight _).continuous
  rw [hP.sphericalUStarCoord_testSchwartz hφ hcs hb hm ℓ hs', hP.dual_cliffordSphericalU hφ hcs,
    show (s : ℂ) + m - 1 + ((2 * (p / 2) : ℕ) : ℂ) = ((s + m - 1 + ((2 * (p / 2) : ℕ) : ℝ) : ℝ) : ℂ)
      by push_cast; ring, weightedFinitePartCont_ofReal_of_ne hφ hcs hw _ hs]

/-- **`V*_{λ,p} = π^{(λ+m+1)/2+p}V_{λ,p}/Γ((λ+m+1)/2+p)`** for real `λ` off the integers of the
finite part, in every coordinate `ℓ`. -/
theorem sphericalVStarCoord_testSchwartz_ofReal (hm : 0 < m)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) {s : ℝ}
    (hs : ∀ n : ℕ, 0 < n → s + m - 1 + ((2 * (p / 2) : ℕ) : ℝ) ≠ -(n : ℝ)) :
    sphericalVStarCoord m p P b ℓ s (testSchwartz hφ hcs) =
      radialNormalizer (EuclideanSpace ℝ (Fin m)) (s + 2 * p + 1) *
        (ℓ (cliffordSphericalV m p P b s φ) : ℂ) := by
  have hs' : ∀ n : ℕ, (s : ℂ) + m - 1 + ((2 * (p / 2) : ℕ) : ℂ) ≠ -(n : ℂ) - 1 := fun n h => by
    apply hs (n + 1) n.succ_pos
    have := congrArg Complex.re h
    simp at this
    push_cast
    linarith
  have hw : Continuous (weightV P b ℓ) := by
    rw [weightV_eq ℓ]; exact (hP.contDiff_coordWeight _).continuous
  rw [hP.sphericalVStarCoord_testSchwartz hφ hcs hb hm ℓ hs', hP.dual_cliffordSphericalV hφ hcs,
    show (s : ℂ) + m - 1 + ((2 * (p / 2) : ℕ) : ℂ) = ((s + m - 1 + ((2 * (p / 2) : ℕ) : ℝ) : ℝ) : ℂ)
      by push_cast; ring, weightedFinitePartCont_ofReal_of_ne hφ hcs hw _ hs]

omit hP hφ hcs hb in
/-- The constant of the poles: `(−1)ˡ l! π^{m/2−l} 2(L + 1)/(2^{2L+2}(L + 1)! Γ(m/2 + L + 1))` with
`L = p + l` is `(−1)ˡ l! π^{m/2−l}/(2^{2L+1} L! Γ(m/2 + L + 1))`. -/
theorem exceptional_const_eq (p l : ℕ) :
    (Real.pi ^ ((m : ℝ) / 2 - l) / (2 ^ (2 * (p + 1) + 2 * l) * ((p + 1 + l).factorial : ℝ) *
      Real.Gamma (m / 2 + (p + 1 : ℕ) + l)) : ℝ) * (2 * ((p + l + 1 : ℕ) : ℝ)) =
      Real.pi ^ ((m : ℝ) / 2 - l) / (2 ^ (2 * p + 2 * l + 1) * ((p + l).factorial : ℝ) *
        Real.Gamma (m / 2 + p + l + 1)) := by
  rw [show p + 1 + l = (p + l) + 1 by ring, Nat.factorial_succ,
    show (m : ℝ) / 2 + ((p + 1 : ℕ) : ℝ) + l = m / 2 + p + l + 1 by push_cast; ring,
    show 2 * (p + 1) + 2 * l = (2 * p + 2 * l + 1) + 1 by ring, pow_succ]
  have hf : ((p + l).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have hG : Real.Gamma (m / 2 + p + l + 1) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  push_cast
  field_simp

/-- **The normalization of `U*` at the poles** [BDKD06, §5]:
`U*_{−m−2p−2l−1,p} = (−1)^{p+1} l! π^{m/2−l}/(2^{2p+2l+1}(p + l)! Γ(m/2 + p + l + 1)) (∂^{2p+2l+1}δ)P_p`,
in every coordinate `ℓ`, with `⟨(∂^{2L+1}δ)P_p, φ⟩ = ∑ᵢₖ ⟨∂ᵢ(−Δ)ᴸδ, Pₖφ⟩ eᵢbₖ` and
`⟨∂ᵢ(−Δ)ᴸδ, ψ⟩ = −(−1)ᴸ∂ᵢΔᴸψ(0)`. -/
theorem sphericalUStarCoord_testSchwartz_exceptional (hm : 0 < m)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) (l : ℕ) :
    sphericalUStarCoord m p P b ℓ (-(m : ℂ) - 2 * p - 2 * l - 1) (testSchwartz hφ hcs) =
      (-1) ^ (p + 1) * (l.factorial : ℂ) * ((Real.pi ^ ((m : ℝ) / 2 - l) /
        (2 ^ (2 * p + 2 * l + 1) * ((p + l).factorial : ℝ) * Real.Gamma (m / 2 + p + l + 1)) : ℝ) :
          ℂ) * ((ℓ (∑ i, ∑ k, (-(-1) ^ (p + l) *
            coordDeriv i (hessianTrace^[p + l] (fun x => P k x * φ x)) 0) •
              (euclideanCliffordGenerator i * b k)) : ℝ) : ℂ) := by
  have hQ := hP.isSolidHarmonic_weightU hb ℓ
  rw [weightU_eq ℓ] at hQ
  rw [sphericalUStarCoord, weightU_eq ℓ, hP.coordWeight_exceptional hφ hcs hm _ hQ l]
  have hc := exceptional_const_eq (m := m) p l
  set K := Real.pi ^ ((m : ℝ) / 2 - l) / (2 ^ (2 * (p + 1) + 2 * l) * ((p + 1 + l).factorial : ℝ) *
      Real.Gamma (m / 2 + (p + 1 : ℕ) + l))
  set K' := Real.pi ^ ((m : ℝ) / 2 - l) / (2 ^ (2 * p + 2 * l + 1) * ((p + l).factorial : ℝ) *
        Real.Gamma (m / 2 + p + l + 1))
  set D := fun i k => coordDeriv i (hessianTrace^[p + l] (fun x => P k x * φ x)) 0
  have h1 : ∑ i, ∑ k, ℓ (euclideanCliffordGenerator i * b k) * (2 * ((p + l + 1 : ℕ) : ℝ) * D i k) =
      2 * ((p + l + 1 : ℕ) : ℝ) * ∑ i, ∑ k, ℓ (euclideanCliffordGenerator i * b k) * D i k := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have h2 : ℓ (∑ i, ∑ k, (-(-1) ^ (p + l) * D i k) • (euclideanCliffordGenerator i * b k)) =
      -(-1) ^ (p + l) * ∑ i, ∑ k, ℓ (euclideanCliffordGenerator i * b k) * D i k := by
    simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [h1, h2]
  have hpow : ((-1 : ℝ) ^ (p + 1)) * (-(-1) ^ (p + l)) = (-1) ^ l := by
    rw [pow_add, pow_add, pow_one]; ring_nf
    rw [show ((-1 : ℝ)) ^ (p * 2) = 1 by rw [pow_mul']; norm_num]; ring
  have hpowc : ((-1 : ℂ) ^ (p + 1)) * (-(-1) ^ (p + l)) = (-1) ^ l := by exact_mod_cast hpow
  rw [← hc]
  set S := ∑ i, ∑ k, ℓ (euclideanCliffordGenerator i * b k) * D i k
  push_cast
  linear_combination (↑l.factorial * ↑K * (2 * ((p : ℂ) + l + 1)) * (S : ℂ)) * hpowc.symm

/-- **The normalization of `V*` at the poles** [BDKD06, §5]:
`V*_{−m−2p−2l−1,p} = (−1)^{p+1} l! π^{m/2−l}/(2^{2p+2l+1}(p + l)! Γ(m/2 + p + l + 1)) P_p(∂^{2p+2l+1}δ)`,
in every coordinate `ℓ`, with `⟨P_p(∂^{2L+1}δ), φ⟩ = ∑ᵢₖ ⟨∂ᵢ(−Δ)ᴸδ, Pₖφ⟩ bₖeᵢ` and
`⟨∂ᵢ(−Δ)ᴸδ, ψ⟩ = −(−1)ᴸ∂ᵢΔᴸψ(0)`. -/
theorem sphericalVStarCoord_testSchwartz_exceptional (hm : 0 < m)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) (l : ℕ) :
    sphericalVStarCoord m p P b ℓ (-(m : ℂ) - 2 * p - 2 * l - 1) (testSchwartz hφ hcs) =
      (-1) ^ (p + 1) * (l.factorial : ℂ) * ((Real.pi ^ ((m : ℝ) / 2 - l) /
        (2 ^ (2 * p + 2 * l + 1) * ((p + l).factorial : ℝ) * Real.Gamma (m / 2 + p + l + 1)) : ℝ) :
          ℂ) * ((ℓ (∑ i, ∑ k, (-(-1) ^ (p + l) *
            coordDeriv i (hessianTrace^[p + l] (fun x => P k x * φ x)) 0) •
              (b k * euclideanCliffordGenerator i)) : ℝ) : ℂ) := by
  have hQ := hP.isSolidHarmonic_weightV hb ℓ
  rw [weightV_eq ℓ] at hQ
  rw [sphericalVStarCoord, weightV_eq ℓ, hP.coordWeight_exceptional hφ hcs hm _ hQ l]
  have hc := exceptional_const_eq (m := m) p l
  set K := Real.pi ^ ((m : ℝ) / 2 - l) / (2 ^ (2 * (p + 1) + 2 * l) * ((p + 1 + l).factorial : ℝ) *
      Real.Gamma (m / 2 + (p + 1 : ℕ) + l))
  set K' := Real.pi ^ ((m : ℝ) / 2 - l) / (2 ^ (2 * p + 2 * l + 1) * ((p + l).factorial : ℝ) *
        Real.Gamma (m / 2 + p + l + 1))
  set D := fun i k => coordDeriv i (hessianTrace^[p + l] (fun x => P k x * φ x)) 0
  have h1 : ∑ i, ∑ k, ℓ (b k * euclideanCliffordGenerator i) * (2 * ((p + l + 1 : ℕ) : ℝ) * D i k) =
      2 * ((p + l + 1 : ℕ) : ℝ) * ∑ i, ∑ k, ℓ (b k * euclideanCliffordGenerator i) * D i k := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have h2 : ℓ (∑ i, ∑ k, (-(-1) ^ (p + l) * D i k) • (b k * euclideanCliffordGenerator i)) =
      -(-1) ^ (p + l) * ∑ i, ∑ k, ℓ (b k * euclideanCliffordGenerator i) * D i k := by
    simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [h1, h2]
  have hpow : ((-1 : ℝ) ^ (p + 1)) * (-(-1) ^ (p + l)) = (-1) ^ l := by
    rw [pow_add, pow_add, pow_one]; ring_nf
    rw [show ((-1 : ℝ)) ^ (p * 2) = 1 by rw [pow_mul']; norm_num]; ring
  have hpowc : ((-1 : ℂ) ^ (p + 1)) * (-(-1) ^ (p + l)) = (-1) ^ l := by exact_mod_cast hpow
  rw [← hc]
  set S := ∑ i, ∑ k, ℓ (b k * euclideanCliffordGenerator i) * D i k
  push_cast
  linear_combination (↑l.factorial * ↑K * (2 * ((p : ℂ) + l + 1)) * (S : ℂ)) * hpowc.symm

end IsCliffordMonogenicHomogeneous

/-! ## Remark 2 and Proposition 1 as printed -/

namespace IsCliffordMonogenicHomogeneous

variable (hP : IsCliffordMonogenicHomogeneous p P b) (hb : LinearIndependent ℝ b)
  {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ)
include hP hb hφ hcs

/-- **[BDKD06, Remark 2]**: `T_λP_p = T_{λ,p}` extends holomorphically to every `λ` with
`λ + 2p ∉ {−m − 2l}`: coordinate `bₖ`, the function `T*_{λ,Pₖ}/(π^{(λ+m)/2+p}/Γ((λ+m)/2+p))` is
holomorphic there and is both `⟨T_λ, Pₖφ⟩` and `⟨T_{λ,p}, φ⟩ₖ` off the poles `λ = −m − n`. -/
theorem exists_analyticOnNhd_eq_finitePartCont (hm : 0 < m) (k : ι) :
    ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F {z | ∀ l : ℕ, z ≠ -(m : ℂ) - 2 * p - 2 * l} ∧
      ∀ z : ℂ, (∀ n : ℕ, z ≠ -(m : ℂ) - n) →
        F z = finitePartCont (fun r => (sphereIntegralRadial m (fun x => P k x * φ x) r : ℂ))
          (z + m - 1) ∧
        F z = weightedFinitePartCont m (p % 2) (P k) φ (z + m - 1 + ((2 * (p / 2) : ℕ) : ℂ)) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin m)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hm)
  have hQ := hP.isSolidHarmonic_coord hb k
  have hN : ∀ z : ℂ, (∀ l : ℕ, z ≠ -(m : ℂ) - 2 * p - 2 * l) →
      radialNormalizer (EuclideanSpace ℝ (Fin m)) (z + 2 * p) ≠ 0 := fun z hz => by
    rw [radialNormalizer_euclideanSpace]
    refine mul_ne_zero ((Complex.cpow_ne_zero_iff_of_exponent_ne_zero (fun h0 => hz 0 (by
      linear_combination 2 * h0))).2 (by exact_mod_cast Real.pi_ne_zero))
      (inv_ne_zero (Complex.Gamma_ne_zero fun j hj => hz j ?_))
    linear_combination 2 * hj
  refine ⟨fun z => sphericalTStarCoord m p P k z (testSchwartz hφ hcs) *
    (radialNormalizer (EuclideanSpace ℝ (Fin m)) (z + 2 * p))⁻¹, fun z hz => ?_, fun z hz => ?_⟩
  · exact ((hQ.differentiable_solidHarmonicTStar _).analyticAt z).mul
      (((differentiable_radialNormalizer.comp (differentiable_id.add_const _)).analyticAt z).inv
        (hN z hz))
  · have hz' : ∀ n : ℕ, z + m - 1 + ((2 * (p / 2) : ℕ) : ℂ) ≠ -(n : ℂ) - 1 := fun n h => hz
      (n + 2 * (p / 2)) (by push_cast at h ⊢; linear_combination h)
    have hz'' : ∀ l : ℕ, z ≠ -(m : ℂ) - 2 * p - 2 * l := fun l h => hz (2 * p + 2 * l)
      (by rw [h]; push_cast; ring)
    have h1 := hP.sphericalTStarCoord_testSchwartz hb hφ hcs hm k hz'
    have hW : sphericalTStarCoord m p P k z (testSchwartz hφ hcs) *
        (radialNormalizer (EuclideanSpace ℝ (Fin m)) (z + 2 * p))⁻¹ =
          weightedFinitePartCont m (p % 2) (P k) φ (z + m - 1 + ((2 * (p / 2) : ℕ) : ℂ)) := by
      rw [h1, mul_comm, ← mul_assoc, inv_mul_cancel₀ (hN z hz''), one_mul]
    exact ⟨hW.trans (hP.weightedFinitePartCont_eq_finitePartCont_mul hb hφ hcs hm k hz), hW⟩

@[deprecated (since := "2026-11-18")] alias remark_2 := exists_analyticOnNhd_eq_finitePartCont

end IsCliffordMonogenicHomogeneous

/-- **[BDKD06, Proposition 1] as printed fails for `p ≥ 1`**: the printed
`{∂^{2l}φ}_{x=0} = (−1)ˡC(l){∂_r^{2l}Σ⁰_p[φ]}_{r=0}` holds for `p = 0` ([BDS04, Proposition 3.2]),
but for `P_p` of degree `p ≥ 1` the Taylor coefficients of `Σ⁰_p[φ]` are those of
[BDS04, Proposition 8.1] (`IsCliffordMonogenicHomogeneous.mean_taylor`): at `p = 1`, `l = 0`,
`Σ⁰_1[φ](0) = 0` while `φ(0) = 1` for a bump `φ` about `0`, `P_1 = (x₁, x₀)` on `ℝ²`. -/
theorem not_forall_iterate_hessianTrace_eq_iteratedDeriv_sphereIntegralRadialWeight_printed :
    ¬ ∀ (P : Fin 2 → EuclideanPoint 2 → ℝ), IsVectorMonogenicHomogeneous 1 P →
      ∀ φ : EuclideanPoint 2 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → ∀ l : ℕ,
        ((-1 : ℝ) ^ l * hessianTrace^[l] φ 0) • (1 : EuclideanCliffordAlgebra 2) =
          ((-1 : ℝ) ^ l * sphericalMeanCoeff 2 l / (sphereMeasure 2).real univ) •
            ∑ k, iteratedDeriv (2 * l)
              (fun r => r ^ (1 % 2) * sphereIntegralRadialWeight 2 (P k) φ r) 0 •
                euclideanCliffordGenerator k := by
  intro h
  let bmp : ContDiffBump (0 : EuclideanPoint 2) := ⟨1, 2, one_pos, one_lt_two⟩
  have h0 := h gradientProductPlane isVectorMonogenicHomogeneous_gradientProductPlane bmp
    bmp.contDiff bmp.hasCompactSupport 0
  have hb0 : bmp 0 = 1 := bmp.one_of_mem_closedBall (by simp [bmp])
  rw [mul_zero] at h0
  simp only [iteratedDeriv_zero,pow_zero, Function.iterate_zero, id_eq, hb0, one_mul, one_smul, Nat.one_mod, pow_one,
    zero_mul, zero_smul, Finset.sum_const_zero, smul_zero] at h0
  exact euclideanClifford_one_ne_zero h0

@[deprecated (since := "2026-11-18")] alias not_forall_proposition_1_printed :=
  not_forall_iterate_hessianTrace_eq_iteratedDeriv_sphereIntegralRadialWeight_printed

/-- **The residue of `Γ((λ + m + 2p)/2)`** [BDKD06, §3.3]: at `λ = −m − 2p − 2l`,
`(λ + m + 2p + 2l) Γ((λ + m + 2p)/2) → 2(−1)ˡ/l!`, `λ` real. -/
theorem tendsto_sub_mul_Gamma_half (m p l : ℕ) :
    Tendsto (fun s : ℝ => (s - (-(m : ℝ) - 2 * p - 2 * l)) * Real.Gamma ((s + m + 2 * p) / 2))
      (𝓝[≠] (-(m : ℝ) - 2 * p - 2 * l)) (𝓝 (2 * ((-1) ^ l / (l.factorial : ℝ)))) := by
  have h := tendsto_mul_Gamma_add_one (n := l + 1) (by omega)
  simp only [Nat.add_sub_cancel] at h
  have hs : Tendsto (fun s : ℝ => (s + m + 2 * p) / 2 - 1) (𝓝[≠] (-(m : ℝ) - 2 * p - 2 * l))
      (𝓝[≠] (-((l + 1 : ℕ) : ℝ))) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((Continuous.tendsto (by fun_prop) _).mono_left nhdsWithin_le_nhds |>.trans
        (by rw [show (-(m : ℝ) - 2 * p - 2 * l + m + 2 * p) / 2 - 1 = -((l + 1 : ℕ) : ℝ) by
          push_cast; ring])) ?_
    filter_upwards [self_mem_nhdsWithin] with s hs h'
    apply hs
    simp only [mem_singleton_iff] at h' ⊢
    push_cast at h'
    linarith
  refine ((h.comp hs).const_mul 2).congr fun s => ?_
  simp only [Function.comp_apply]
  rw [show (s + m + 2 * p) / 2 - 1 + 1 = (s + m + 2 * p) / 2 by ring]
  push_cast
  ring

/-- **[BDKD06, §5], `p = 0`**: `Σ³_0 = Σ¹_0` for `P_0 = 1`, so `U_{λ,0} = V_{λ,0}`. -/
theorem cliffordSphericalU_one_eq_V (P : Unit → EuclideanPoint m → ℝ) (s : ℝ)
    (φ : EuclideanPoint m → ℝ) :
    cliffordSphericalU m 0 P (fun _ => 1) s φ = cliffordSphericalV m 0 P (fun _ => 1) s φ := by
  simp [cliffordSphericalU, cliffordSphericalV]

namespace IsCliffordMonogenicHomogeneous

variable (hP : IsCliffordMonogenicHomogeneous p P b) (hb : LinearIndependent ℝ b)
include hP hb

/-- **[BDKD06, (4.2)]**: `F[T*_{−m−2p−2l,p}] = i^{−p} π^{m/2+p+l}/Γ(m/2 + p + l) ρ^{2l} P_p(y) =
i^{−p}T*_{2l,p}`, coordinate `bₖ`. -/
theorem fourier_sphericalTStarCoord_exceptional (hm : 0 < m) (k : ι) (l : ℕ)
    (φ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) :
    𝓕 (sphericalTStarCoord m p P k (-(m : ℂ) - 2 * p - 2 * l)) φ =
      (-Complex.I) ^ p * (((Real.pi ^ ((m : ℝ) / 2 + p + l) / Real.Gamma (m / 2 + p + l)) : ℝ) : ℂ) *
        ∫ y, (‖y‖ : ℂ) ^ (2 * l) * (P k (euclideanSpaceEquiv m y) : ℂ) * φ y := by
  have : Nontrivial (EuclideanSpace ℝ (Fin m)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hm)
  have hQ := hP.isSolidHarmonic_coord hb k
  rw [hP.fourier_sphericalTStarCoord hb hm, smul_apply, smul_eq_mul,
    show -(-(m : ℂ) - 2 * p - 2 * l) - m - 2 * p = ((2 * l : ℕ) : ℝ) by push_cast; ring,
    hQ.solidHarmonicTStar_apply_of_lt (by
      simp only [Complex.ofReal_re]; have : (0 : ℝ) ≤ ((2 * l : ℕ) : ℝ) := Nat.cast_nonneg _
      have : (0 : ℝ) < m := by exact_mod_cast hm
      simp only [finrank_euclideanSpace_fin]; linarith),
    show (((2 * l : ℕ) : ℝ) : ℂ) + 2 * p = (((2 * l + 2 * p : ℕ) : ℝ) : ℂ) by push_cast; ring,
    radialNormalizer_ofReal, mul_assoc]
  simp only [finrank_euclideanSpace_fin, Function.comp_apply]
  congr 2
  · rw [show ((((2 * l + 2 * p : ℕ) : ℝ) + m) / 2) = (m : ℝ) / 2 + p + l by push_cast; ring]
  · congr 1; funext y
    rw [show ((((2 * l : ℕ) : ℝ)) : ℂ) = ((2 * l : ℕ) : ℂ) by push_cast; ring, Complex.cpow_natCast]

end IsCliffordMonogenicHomogeneous

end CliffordAnalysis
