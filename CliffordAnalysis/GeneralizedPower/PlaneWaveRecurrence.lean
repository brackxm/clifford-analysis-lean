/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedPower.PlaneWaveCK
public import CliffordAnalysis.GeneralizedPower.Integral

/-!
# The recurrences of the plane-wave constants

[DSS92, III.4.3, Theorem 4.3.3 and Corollary 4.3.4, pp. 343–344]; [Som88, Theorem 2 and Corollary 1,
p. 108]. The plane-wave integrals `C_α(Pₖ) = ∫ ψ_ω((⟨x, ω⟩ + i x₀)^α) Pₖ dσ` and `S_α(Pₖ) = ∫
ψ_ω((⟨x, ω⟩ + i x₀)^α) ω Pₖ dσ` satisfy Sommen's recurrences `D C_{α+1} = (α + 1) S_α`, `D S_{α+1} =
−(α + 1) C_α` (`GeneralizedPower/PlaneWaveGlobal.lean`; `ψ_ω(−i w) h = ψ_ω(w) ω h`,
`planeWaveIntegral_neg_I_mul`), and on `{0 < x₀ < |x|}` they are combinations of the generalized
powers with the Funk–Hecke constants `λ_k(Re t^α)`, `λ_{k+1}(Im t^α)`
(`GeneralizedPower/PlaneWaveCK.lean`), whose derivatives are known
(`GeneralizedPower/Derivative.lean`). Comparing coefficients — `CK(|x|^γ Pₖ)` and `CK(x |x|^{γ−1}
Pₖ)` are independent for `Pₖ ≠
0` (`eq_zero_of_smul_innerGeneralizedPower_add_smul_outerGeneralizedPower`) — gives, for `n ≥ 2`, `α
> 0` and every `k`,

`(α + 1) λ_{k+1}(Re t^α) = (α + 1 − k) λ_k(Re t^{α+1})`,
`(α + 1) λ_k(Im t^α) = (n + k + α) λ_{k+1}(Im t^{α+1})`   (`funkHecke_cpow_recurrence_re_succ`),
`(α + 1) λ_k(Re t^α) = (n + k + α) λ_{k+1}(Re t^{α+1})`,
`(α + 1) λ_{k+1}(Im t^α) = (α + 1 − k) λ_k(Im t^{α+1})`   (`funkHecke_cpow_recurrence_re`),

the source's `C_{k+1}(α) = (α + 1 − k)/(α + 1) C_k(α + 1)` and its companions, with
`A_{m−1} C_k(α) = λ_k(Re t^α)` and `A_{m−1} S_k(α) = λ_{k+1}(Im t^α)`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Complex MeasureTheory Set Filter Topology

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv n
local notation "ιₙ" => CliffordAlgebra.ι (euclideanQuadraticForm n)

/-- `ψ_ω(−i w) h(ω) = ψ_ω(w) ω h(ω)`: the plane-wave integral of `−i f` against `h` is that of `f`
against `ω h`. -/
theorem planeWaveIntegral_neg_I_mul (f : ℂ → ℂ)
    (h : C(unitSphere n, EuclideanCliffordCoordinates n)) :
    planeWaveIntegral n (fun z => -I * f z) h = planeWaveIntegral n f (sphereMulWeight h) := by
  funext p
  simp only [planeWaveIntegral]
  congr 1
  funext ω
  simp only [sphereMulWeight, ContinuousMap.coe_mk, cliffordMulCoord_apply_coords,
    LinearEquiv.symm_apply_apply, spherePoint]
  rw [map_mul, planeWaveHom_apply ω (-I), planeWaveHom_apply ω (f _)]
  simp only [neg_re, I_re, neg_zero, map_zero, neg_im, I_im, neg_smul, one_smul, zero_sub, neg_neg]
  rw [Algebra.algebraMap_eq_smul_one]
  simp only [mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, mul_assoc]

/-- `∂₀ (a F − b G) = a ∂₀F − b ∂₀G` at points where `F` and `G` are monogenic. -/
theorem smoothCKTimeDerivative_smul_sub_smul
    {F G : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} {p : ℝ × EuclideanPoint n}
    (hF : SmoothCKMonogenicAt F p) (hG : SmoothCKMonogenicAt G p) (a b : ℝ) :
    smoothCKTimeDerivative (fun q => a • F q - b • G q) p =
      a • smoothCKTimeDerivative F p - b • smoothCKTimeDerivative G p := by
  have hd : ∀ (c : ℝ) (H : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n),
      SmoothCKMonogenicAt H p → DifferentiableAt ℝ (ckCoordinates fun q => c • H q) p :=
    fun c H hH => by
      have he : ckCoordinates (fun q => c • H q) = c • ckCoordinates H :=
        ckCoordinates_smul _ _
      rw [he]
      exact (hH.1.differentiableAt (by simp)).const_smul c
  rw [smoothCKTimeDerivative_sub_apply (hd a F hF) (hd b G hG), smoothCKTimeDerivative_const_smul,
    smoothCKTimeDerivative_const_smul]

/-- At a monogenic point, `D F = −∂₀ F`. -/
theorem smoothCKSpatialDirac_eq_neg_of_smoothCKMonogenicAt
    {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} {p : ℝ × EuclideanPoint n}
    (hF : SmoothCKMonogenicAt F p) :
    smoothCKSpatialDirac F p = -smoothCKTimeDerivative F p := by
  have h := hF.2
  simp only [smoothCKDirac] at h
  exact eq_neg_of_add_eq_zero_right h

/-- A nonzero `Pₖ` does not vanish at some `x ≠ 0`. -/
theorem exists_ne_zero_cliffordPolynomialRealize_ne_zero (hn : 1 ≤ n) {k : ℕ}
    {M : CliffordPolynomial n} (hM : M ∈ homogeneousMonogenicSubmodule n k) (hM0 : M ≠ 0) :
    ∃ x : EuclideanPoint n, x ≠ 0 ∧ cliffordPolynomialRealize n M x ≠ 0 := by
  obtain ⟨hhom, -⟩ := (mem_homogeneousMonogenicSubmodule M).1 hM
  have hR : cliffordPolynomialRealize n M ≠ 0 := fun h =>
    hM0 (cliffordPolynomialRealize_injective n (by rw [h, map_zero]))
  obtain ⟨y, hy⟩ : ∃ y, cliffordPolynomialRealize n M y ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hR (funext hc)
  by_cases hy0 : y = 0
  · set e : EuclideanPoint n := standardBasisVector ⟨0, by omega⟩
    have he : e ≠ 0 := fun h => by
      have := congrFun h ⟨0, by omega⟩
      simp [e, standardBasisVector] at this
    refine ⟨e, he, fun h => hy ?_⟩
    rw [hy0, show (0 : EuclideanPoint n) = (0 : ℝ) • e by simp,
      cliffordPolynomialRealize_smul_of_mem_homogeneous hhom, h, smul_zero]
  · exact ⟨y, hy0, hy⟩

/-- **`CK(|x|^γ Pₖ)` and `CK(x |x|^{γ−1} Pₖ)` are independent**, `n ≥ 2`, `Pₖ ≠ 0`: if
`c₁ CK(|x|^γ Pₖ) + c₂ CK(x |x|^{γ−1} Pₖ)` vanishes on a nonempty open subset of `{|x₀| < |x|}`, then
`c₁ = c₂ = 0` — by the identity theorem it vanishes on `x₀ = 0`, where `x² = −|x|²`. -/
theorem eq_zero_of_smul_innerGeneralizedPower_add_smul_outerGeneralizedPower (hn : 2 ≤ n) {k : ℕ}
    {M : CliffordPolynomial n} (hM : M ∈ homogeneousMonogenicSubmodule n k) (hM0 : M ≠ 0)
    (γ c₁ c₂ : ℝ) {U : Set (ℝ × EuclideanPoint n)} (hU : IsOpen U)
    (hUO : U ⊆ axialDomain n generalizedPowerDomain) (hUne : U.Nonempty)
    (h : ∀ p ∈ U, c₁ • innerGeneralizedPower γ k M p + c₂ •
        outerGeneralizedPower (γ - 1) k M p = 0) :
    c₁ = 0 ∧ c₂ = 0 := by
  set O := axialDomain n generalizedPowerDomain
  have hO : IsOpen O := isOpen_axialDomain isOpen_generalizedPowerDomain
  have hF : SmoothCKMonogenicOnNhd (fun p => c₁ • innerGeneralizedPower γ k M p -
      (-c₂) • outerGeneralizedPower (γ - 1) k M p) O :=
    ((smoothCKMonogenicOnNhd_innerGeneralizedPower γ hM).const_smul hO c₁).sub hO
      ((smoothCKMonogenicOnNhd_outerGeneralizedPower (γ - 1) hM).const_smul hO (-c₂))
  have h0 : SmoothCKMonogenicOnNhd (fun p => (0 : ℝ) • innerGeneralizedPower γ k M p) O :=
    (smoothCKMonogenicOnNhd_innerGeneralizedPower γ hM).const_smul hO 0
  obtain ⟨p₀, hp₀⟩ := hUne
  have hev : (fun p => c₁ • innerGeneralizedPower γ k M p - (-c₂) •
      outerGeneralizedPower (γ - 1) k M p)
      =ᶠ[𝓝 p₀] fun p => (0 : ℝ) • innerGeneralizedPower γ k M p := by
    filter_upwards [hU.mem_nhds hp₀] with p hp
    rw [neg_smul, sub_neg_eq_add, h p hp, zero_smul]
  have hall := eqOn_of_smoothCKMonogenicOnNhd_of_eventuallyEq (by omega) hO
    (isPreconnected_axialDomain_generalizedPowerDomain hn) hF h0 (hUO hp₀) hev
  obtain ⟨x, hx0, hx⟩ := exists_ne_zero_cliffordPolynomialRealize_ne_zero (by omega) hM hM0
  have hs : 0 < euclideanNormSq x := by
    rcases lt_or_eq_of_le (show 0 ≤ euclideanNormSq x by
      simp only [euclideanNormSq]; positivity) with h' | h'
    · exact h'
    · exfalso
      refine hx0 (funext fun i => ?_)
      have hsum : ∑ j, x j ^ 2 = 0 := by simpa [euclideanNormSq] using h'.symm
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (x j))).1 hsum i
        (Finset.mem_univ i)
      simpa using this
  have hx0O : ((0 : ℝ), x) ∈ O := mem_axialDomain_generalizedPowerDomain.2 ⟨hs, by simpa using hs⟩
  have heq := hall hx0O
  simp only [neg_smul, sub_neg_eq_add, zero_smul, innerGeneralizedPower_zero_fst,
    outerGeneralizedPower_zero_fst] at heq
  set u := cliffordPolynomialRealize n M x
  set s := euclideanNormSq x ^ (γ / 2)
  set s' := euclideanNormSq x ^ ((γ - 1) / 2)
  have hs1 : 0 < s := Real.rpow_pos_of_pos hs _
  have hs2 : 0 < s' := Real.rpow_pos_of_pos hs _
  -- `c₁ s u + c₂ s' x u = 0`
  have e1 : (c₁ * s) • u + (c₂ * s') • (ιₙ x * u) = 0 := by
    rw [mul_smul, mul_smul]; exact heq
  have e2 : (c₁ * s) • (ιₙ x * u) - (c₂ * s' * euclideanNormSq x) • u = 0 := by
    have := congrArg (fun v => ιₙ x * v) e1
    simp only [mul_add, mul_smul_comm, ← mul_assoc, ι_mul_ι_self, smul_mul_assoc, one_mul,
      mul_zero, smul_smul] at this
    linear_combination (norm := module) this
  have e3 : ((c₁ * s) ^ 2 + (c₂ * s') ^ 2 * euclideanNormSq x) • u = 0 := by
    linear_combination (norm := module) (c₁ * s) • e1 - (c₂ * s') • e2
  have hc : (c₁ * s) ^ 2 + (c₂ * s') ^ 2 * euclideanNormSq x = 0 :=
    (smul_eq_zero.1 e3).resolve_right hx
  have hc1 : c₁ * s = 0 := by nlinarith [sq_nonneg (c₁ * s), sq_nonneg (c₂ * s')]
  have hc2 : (c₂ * s') ^ 2 * euclideanNormSq x = 0 := by
    nlinarith [sq_nonneg (c₁ * s), sq_nonneg (c₂ * s')]
  have hc2' : c₂ * s' = 0 :=
    pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 hc2).resolve_right hs.ne')
  exact ⟨(mul_eq_zero.1 hc1).resolve_right hs1.ne', (mul_eq_zero.1 hc2').resolve_right hs2.ne'⟩

/-- For `n ≥ 2` every `M_k` contains a nonzero element. -/
theorem exists_ne_zero_mem_homogeneousMonogenicSubmodule (hn : 2 ≤ n) (k : ℕ) :
    ∃ M ∈ homogeneousMonogenicSubmodule n k, M ≠ 0 := by
  have h := finrank_homogeneousMonogenic_closedForm (n := n) (by omega) k
  have hpos : 0 < Module.finrank ℝ (HomogeneousMonogenicPolynomial n k) := by
    rw [h]
    exact Nat.mul_pos (by positivity) (Nat.choose_pos (by omega))
  have := Module.nontrivial_of_finrank_pos hpos
  obtain ⟨⟨M, hM⟩, hne⟩ := exists_ne (0 : HomogeneousMonogenicPolynomial n k)
  exact ⟨M, hM, fun h => hne (Subtype.ext h)⟩

/-- The set `{0 < x₀ < |x|}` is open and nonempty. -/
theorem isOpen_generalizedPowerDomain_inter_pos :
    IsOpen (axialDomain n generalizedPowerDomain ∩ {p : ℝ × EuclideanPoint n | 0 < p.1}) :=
  (isOpen_axialDomain isOpen_generalizedPowerDomain).inter
      (isOpen_lt continuous_const continuous_fst)

theorem nonempty_generalizedPowerDomain_inter_pos (hn : 1 ≤ n) :
    (axialDomain n generalizedPowerDomain ∩ {p : ℝ × EuclideanPoint n | 0 < p.1}).Nonempty := by
  set e : EuclideanPoint n := standardBasisVector ⟨0, by omega⟩
  have he : euclideanNormSq e = 1 := by
    simp only [e, euclideanNormSq, standardBasisVector]
    rw [Finset.sum_eq_single ⟨0, by omega⟩ (fun j _ hj => by simp [hj]) (by simp)]
    simp
  refine ⟨((1 : ℝ) / 2, e), mem_axialDomain_generalizedPowerDomain.2 ⟨by rw [he]; norm_num, ?_⟩,
    show (0 : ℝ) < 1 / 2 by norm_num⟩
  rw [he]; norm_num

/-- The recurrences of `funkHecke_cpow_recurrence_re_succ` for `α > −1`, given (4.11) against
`ω Pₖ` at `α`. -/
theorem funkHecke_cpow_recurrence_re_succ_of_eqOn (hn : 2 ≤ n) {α : ℝ} (hα : -1 < α) (k : ℕ)
    (hrep' : ∀ {M : CliffordPolynomial n}, M ∈ homogeneousMonogenicSubmodule n k →
      EqOn (planeWaveIntegral n (fun z => z ^ (α : ℂ)) (sphereMulWeight (sphereRestrictCoord n M)))
        (fun p => funkHeckeCoefficient n (k + 1) (fun t => ((t : ℂ) ^ (α : ℂ)).re) •
            outerGeneralizedPower (α - k - 1) k M p +
          funkHeckeCoefficient n k (fun t => ((t : ℂ) ^ (α : ℂ)).im) •
            innerGeneralizedPower (α - k) k M p)
        (axialDomain n generalizedPowerDomain ∩ {p | 0 < p.1})) :
    (α + 1) * funkHeckeCoefficient n (k + 1) (fun t => ((t : ℂ) ^ (α : ℂ)).re) =
        (α + 1 - k) * funkHeckeCoefficient n k (fun t => ((t : ℂ) ^ ((α + 1 : ℝ) : ℂ)).re) ∧
      (α + 1) * funkHeckeCoefficient n k (fun t => ((t : ℂ) ^ (α : ℂ)).im) =
        (n + k + α) *
          funkHeckeCoefficient n (k + 1) (fun t => ((t : ℂ) ^ ((α + 1 : ℝ) : ℂ)).im) := by
  obtain ⟨M, hM, hM0⟩ := exists_ne_zero_mem_homogeneousMonogenicSubmodule hn k
  set h := sphereRestrictCoord n M
  set U := axialDomain n generalizedPowerDomain ∩ {p : ℝ × EuclideanPoint n | 0 < p.1}
  set a := funkHeckeCoefficient n k (fun t => ((t : ℂ) ^ ((α + 1 : ℝ) : ℂ)).re)
  set b := funkHeckeCoefficient n (k + 1) (fun t => ((t : ℂ) ^ ((α + 1 : ℝ) : ℂ)).im)
  set a' := funkHeckeCoefficient n (k + 1) (fun t => ((t : ℂ) ^ (α : ℂ)).re)
  set b' := funkHeckeCoefficient n k (fun t => ((t : ℂ) ^ (α : ℂ)).im)
  have hO : IsOpen (axialDomain n generalizedPowerDomain) :=
      isOpen_axialDomain isOpen_generalizedPowerDomain
  have hI := smoothCKMonogenicOnNhd_innerGeneralizedPower (α + 1 - k) hM
  have hOu := smoothCKMonogenicOnNhd_outerGeneralizedPower (α + 1 - k - 1) hM
  have hG := (hI.const_smul hO a).sub hO (hOu.const_smul hO b)
  have hrep := eqOn_planeWaveIntegral_cpow_generalizedPower_of_pos hn (α := α + 1) (by linarith) hM
  have hcast : ((α + 1 : ℝ) : ℂ) = (α : ℂ) + 1 := by push_cast; ring
  have key : ∀ p ∈ U, ((α + 1) * b' - (n + k + α) * b) • innerGeneralizedPower (α - k) k M p +
      ((α + 1) * a' - (α + 1 - k) * a) • outerGeneralizedPower (α - k - 1) k M p = 0 := by
    intro p hp
    have hpO := hp.1
    have hD := smoothCKSpatialDirac_planeWaveIntegral_cpow α h (p := p) (ne_of_gt hp.2)
    have hS : planeWaveIntegral n (fun z => -I * z ^ (α : ℂ)) h p =
        planeWaveIntegral n (fun z => z ^ (α : ℂ)) (sphereMulWeight h) p :=
      congrFun (planeWaveIntegral_neg_I_mul (fun w : ℂ => w ^ (α : ℂ)) h) p
    have hev : planeWaveIntegral n (fun z => z ^ ((α + 1 : ℝ) : ℂ)) h =ᶠ[𝓝 p] fun q =>
        a • innerGeneralizedPower (α + 1 - k) k M q - b •
            outerGeneralizedPower (α + 1 - k - 1) k M q := by
      filter_upwards [isOpen_generalizedPowerDomain_inter_pos.mem_nhds hp] with q hq
      exact hrep hq
    rw [← hcast, smoothCKSpatialDirac_congr_of_eventuallyEq hev,
      smoothCKSpatialDirac_eq_neg_of_smoothCKMonogenicAt (hG p hpO),
      smoothCKTimeDerivative_smul_sub_smul (hI p hpO) (hOu p hpO),
      eqOn_smoothCKTimeDerivative_innerGeneralizedPower hn _ hM hpO,
      eqOn_smoothCKTimeDerivative_outerGeneralizedPower hn _ hM hpO, hS,
      hrep' hM hp] at hD
    have e1 : α + 1 - (k : ℝ) - 2 = α - k - 1 := by ring
    have e2 : α + 1 - (k : ℝ) - 1 = α - k := by ring
    simp only [e1, e2] at hD
    linear_combination (norm := module) (-1 : ℝ) • hD
  obtain ⟨h1, h2⟩ := eq_zero_of_smul_innerGeneralizedPower_add_smul_outerGeneralizedPower hn hM hM0
      (α - k) _ _
    isOpen_generalizedPowerDomain_inter_pos inter_subset_left
        (nonempty_generalizedPowerDomain_inter_pos (by omega))
    key
  constructor <;> linarith

/-- **The recurrences from `D C_{α+1} = (α + 1) S_α`** [DSS92, III.4.3, Theorem 4.3.3 and
Corollary 4.3.4, pp. 343–344; Som88, Corollary 1, p. 108], `n ≥ 2`, `α > 0`, every `k`:
`(α + 1) λ_{k+1}(Re t^α) = (α + 1 − k) λ_k(Re t^{α+1})`, the sources'
`C_{k+1}(α) = (α + 1 − k)/(α + 1) C_k(α + 1)`, and
`(α + 1) λ_k(Im t^α) = (n + k + α) λ_{k+1}(Im t^{α+1})`, Sommen's
`S_{k−1}(α) = (α + k + m)/(α + 1) S_k(α + 1)`. -/
theorem funkHecke_cpow_recurrence_re_succ (hn : 2 ≤ n) {α : ℝ} (hα : 0 < α) (k : ℕ) :
    (α + 1) * funkHeckeCoefficient n (k + 1) (fun t => ((t : ℂ) ^ (α : ℂ)).re) =
        (α + 1 - k) * funkHeckeCoefficient n k (fun t => ((t : ℂ) ^ ((α + 1 : ℝ) : ℂ)).re) ∧
      (α + 1) * funkHeckeCoefficient n k (fun t => ((t : ℂ) ^ (α : ℂ)).im) =
        (n + k + α) *
          funkHeckeCoefficient n (k + 1) (fun t => ((t : ℂ) ^ ((α + 1 : ℝ) : ℂ)).im) :=
  funkHecke_cpow_recurrence_re_succ_of_eqOn hn (by linarith) k fun hM =>
    eqOn_planeWaveIntegral_cpow_sphereMulWeight_generalizedPower_of_pos hn hα hM

/-- The recurrences of `funkHecke_cpow_recurrence_re` for `α > −1`, given (4.11) against `Pₖ`
at `α`. -/
theorem funkHecke_cpow_recurrence_re_of_eqOn (hn : 2 ≤ n) {α : ℝ} (hα : -1 < α) (k : ℕ)
    (hrep' : ∀ {M : CliffordPolynomial n}, M ∈ homogeneousMonogenicSubmodule n k →
      EqOn (planeWaveIntegral n (fun z => z ^ (α : ℂ)) (sphereRestrictCoord n M))
        (fun p => funkHeckeCoefficient n k (fun t => ((t : ℂ) ^ (α : ℂ)).re) •
            innerGeneralizedPower (α - k) k M p -
          funkHeckeCoefficient n (k + 1) (fun t => ((t : ℂ) ^ (α : ℂ)).im) •
            outerGeneralizedPower (α - k - 1) k M p)
        (axialDomain n generalizedPowerDomain ∩ {p | 0 < p.1})) :
    (α + 1) * funkHeckeCoefficient n k (fun t => ((t : ℂ) ^ (α : ℂ)).re) =
        (n + k + α) * funkHeckeCoefficient n (k + 1) (fun t => ((t : ℂ) ^ ((α + 1 : ℝ) : ℂ)).re) ∧
      (α + 1) * funkHeckeCoefficient n (k + 1) (fun t => ((t : ℂ) ^ (α : ℂ)).im) =
        (α + 1 - k) * funkHeckeCoefficient n k (fun t => ((t : ℂ) ^ ((α + 1 : ℝ) : ℂ)).im) := by
  obtain ⟨M, hM, hM0⟩ := exists_ne_zero_mem_homogeneousMonogenicSubmodule hn k
  set h := sphereRestrictCoord n M
  set U := axialDomain n generalizedPowerDomain ∩ {p : ℝ × EuclideanPoint n | 0 < p.1}
  set a₂ := funkHeckeCoefficient n (k + 1) (fun t => ((t : ℂ) ^ ((α + 1 : ℝ) : ℂ)).re)
  set b₂ := funkHeckeCoefficient n k (fun t => ((t : ℂ) ^ ((α + 1 : ℝ) : ℂ)).im)
  set a := funkHeckeCoefficient n k (fun t => ((t : ℂ) ^ (α : ℂ)).re)
  set b := funkHeckeCoefficient n (k + 1) (fun t => ((t : ℂ) ^ (α : ℂ)).im)
  have hO : IsOpen (axialDomain n generalizedPowerDomain) :=
      isOpen_axialDomain isOpen_generalizedPowerDomain
  have hOu := smoothCKMonogenicOnNhd_outerGeneralizedPower (α + 1 - k - 1) hM
  have hI := smoothCKMonogenicOnNhd_innerGeneralizedPower (α + 1 - k) hM
  have hG := (hOu.const_smul hO a₂).sub hO (hI.const_smul hO (-b₂))
  have hrep := eqOn_planeWaveIntegral_cpow_sphereMulWeight_generalizedPower_of_pos hn (α := α + 1)
      (by linarith) hM
  have hcast : ((α + 1 : ℝ) : ℂ) = (α : ℂ) + 1 := by push_cast; ring
  have key : ∀ p ∈ U, ((α + 1) * a - (n + k + α) * a₂) • innerGeneralizedPower (α - k) k M p +
      ((α + 1 - k) * b₂ - (α + 1) * b) • outerGeneralizedPower (α - k - 1) k M p = 0 := by
    intro p hp
    have hpO := hp.1
    have hD := smoothCKSpatialDirac_planeWaveIntegral_cpow_sphereMulWeight α h (p := p)
      (ne_of_gt hp.2)
    have hev : planeWaveIntegral n (fun z => z ^ ((α + 1 : ℝ) : ℂ)) (sphereMulWeight h)
        =ᶠ[𝓝 p] fun q =>
          a₂ • outerGeneralizedPower (α + 1 - k - 1) k M q - (-b₂) •
              innerGeneralizedPower (α + 1 - k) k M q := by
      filter_upwards [isOpen_generalizedPowerDomain_inter_pos.mem_nhds hp] with q hq
      rw [hrep hq, neg_smul, sub_neg_eq_add]
    rw [← hcast, smoothCKSpatialDirac_congr_of_eventuallyEq hev,
      smoothCKSpatialDirac_eq_neg_of_smoothCKMonogenicAt (hG p hpO),
      smoothCKTimeDerivative_smul_sub_smul (hOu p hpO) (hI p hpO),
      eqOn_smoothCKTimeDerivative_innerGeneralizedPower hn _ hM hpO,
      eqOn_smoothCKTimeDerivative_outerGeneralizedPower hn _ hM hpO,
      hrep' hM hp] at hD
    have e1 : α + 1 - (k : ℝ) - 2 = α - k - 1 := by ring
    have e2 : α + 1 - (k : ℝ) - 1 = α - k := by ring
    simp only [e1, e2] at hD
    linear_combination (norm := module) hD
  obtain ⟨h1, h2⟩ := eq_zero_of_smul_innerGeneralizedPower_add_smul_outerGeneralizedPower hn hM hM0
      (α - k) _ _
    isOpen_generalizedPowerDomain_inter_pos inter_subset_left
        (nonempty_generalizedPowerDomain_inter_pos (by omega))
    key
  constructor <;> linarith

/-- **The recurrences from `D S_{α+1} = −(α + 1) C_α`** [DSS92, III.4.3, Theorem 4.3.3 and
Corollary 4.3.4, pp. 343–344], `n ≥ 2`, `α > 0`, every `k`:
`(α + 1) λ_k(Re t^α) = (n + k + α) λ_{k+1}(Re t^{α+1})` and
`(α + 1) λ_{k+1}(Im t^α) = (α + 1 − k) λ_k(Im t^{α+1})`, the source's recurrence for `S_k`. -/
theorem funkHecke_cpow_recurrence_re (hn : 2 ≤ n) {α : ℝ} (hα : 0 < α) (k : ℕ) :
    (α + 1) * funkHeckeCoefficient n k (fun t => ((t : ℂ) ^ (α : ℂ)).re) =
        (n + k + α) * funkHeckeCoefficient n (k + 1) (fun t => ((t : ℂ) ^ ((α + 1 : ℝ) : ℂ)).re) ∧
      (α + 1) * funkHeckeCoefficient n (k + 1) (fun t => ((t : ℂ) ^ (α : ℂ)).im) =
        (α + 1 - k) * funkHeckeCoefficient n k (fun t => ((t : ℂ) ^ ((α + 1 : ℝ) : ℂ)).im) :=
  funkHecke_cpow_recurrence_re_of_eqOn hn (by linarith) k fun hM =>
    eqOn_planeWaveIntegral_cpow_generalizedPower_of_pos hn hα hM

end CliffordAnalysis
