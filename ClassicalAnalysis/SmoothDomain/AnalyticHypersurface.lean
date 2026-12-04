/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Calculus.AnalyticStraightening
public import ClassicalAnalysis.SmoothDomain.NormalTube
public import ClassicalAnalysis.Sphere.EuclideanPoint
public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft

/-!
# Analytic hypersurfaces of `ℝ × ℝⁿ` and their normal neighbourhoods

[BDS84, §7, pp. 64–65]. In `ℝ^{n+1} = ℝ × ℝⁿ`, with the Euclidean structure written in the
coordinates `(x₀, x)`, an **analytic surface** `S` with unit normal `N` (`IsAnalyticSurface`) is,
near each of its points, the zero set `{φ = 0}` of a function `φ` analytic on an open `U` with
`Dφ ≠ 0` on `U`, and `N = ∇φ/|∇φ|` on `S ∩ U` (`unitNormalOf`, the gradient `ckCoordGradient` taken in
the coordinates and normalized by the Euclidean norm `ckEuclidNormSq`). A function on `S` is
**analytic** (`IsSurfaceAnalytic`) when near each point of `S` it is the trace of a function
analytic in an open neighbourhood.

* `fderiv_ckCoordGradient`: `Dφ(x)(∇φ(x)) = |∇φ(x)|²`; `ckEuclidNormSq_ckCoordGradient_pos`: `∇φ ≠ 0` where
  `Dφ ≠ 0`; `norm_unitNormalOf_le`: the unit normal has sup norm `≤ 1`;
  `contDiffAt_unitNormalOf`: it is `C^∞` where `φ` is analytic with `Dφ ≠ 0`.
* `IsAnalyticSurface.exists_local` — near each `p ∈ S` the normal map `(q, t) ↦ q + t N(q)` is
  inverted by `C^∞` maps on `{‖q − p‖ < δ, |t| < δ}`: `S` is parametrized by the straightening
  chart `Ψ(x) = (L(x − p), φ(x))` (`exists_straightening`) as `χ(y) = Ψ⁻¹(y, 0)`, and the map
  `(y, t) ↦ χ(y) + t N(χ(y))`, whose derivative at `0` is `(w, s) ↦ Dχ(0) w + s N(p)` with
  `Dφ(p) N(p) = |∇φ(p)| ≠ 0`, is inverted by the smooth inverse function theorem.
* `IsAnalyticSurface.exists_isNormalNhd` — **every analytic surface has a normal neighbourhood**
  ([BDS84, Definition 5]), by the tubular neighbourhood theorem
  `exists_isNormalNhd_of_local`.
* `isAnalyticSurface_ckUnitSphere`, `not_isNormalNhdPrinted_ckUnitSphere` — the unit sphere `Sⁿ`
  with `N(x) = x` is an analytic surface without a normal neighbourhood as printed
  (`IsNormalNhdPrinted`): every point `(1 + ε, 0)` near it is `p + ε N(p)` and
  `−p − (2 + ε) N(−p)`, `p = (1, 0)`.

Clifford-free.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric
open scoped ContDiff

namespace ClassicalAnalysis

variable {n : ℕ}

local notation "𝔼" => ℝ × EuclideanPoint n

/-! ## Gradient, Euclidean norm and unit normal in the coordinates `(x₀, x)` -/

/-- The gradient `∇φ(x) = (∂₀φ, ∂₁φ, …, ∂ₙφ)` in the coordinates `(x₀, x)` of `ℝ × ℝⁿ`. -/
def ckCoordGradient (φ : ℝ × EuclideanPoint n → ℝ) (x : ℝ × EuclideanPoint n) :
    ℝ × EuclideanPoint n :=
  (fderiv ℝ φ x (1, 0), fun j => fderiv ℝ φ x (0, Pi.single j 1))

/-- The squared Euclidean norm `x₀² + ∑ xⱼ²` of `ℝ^{n+1} = ℝ × ℝⁿ`. -/
def ckEuclidNormSq (v : ℝ × EuclideanPoint n) : ℝ := v.1 ^ 2 + ∑ j, v.2 j ^ 2

/-- The unit normal `∇φ/|∇φ|` of the level sets of `φ`. -/
def unitNormalOf (φ : ℝ × EuclideanPoint n → ℝ) (x : ℝ × EuclideanPoint n) :
    ℝ × EuclideanPoint n :=
  (√(ckEuclidNormSq (ckCoordGradient φ x)))⁻¹ • ckCoordGradient φ x

/-- **An analytic surface with unit normal `N`** [BDS84, §7, p. 64]: near each `p ∈ S`, `S` is
the zero set of a function `φ` analytic on an open `U ∋ p` with `Dφ ≠ 0` on `U`, and
`N = ∇φ/|∇φ|` on `S ∩ U`. -/
def IsAnalyticSurface (S : Set (ℝ × EuclideanPoint n)) (N : ℝ × EuclideanPoint n →
    ℝ × EuclideanPoint n) : Prop :=
  ∀ p ∈ S, ∃ U : Set (ℝ × EuclideanPoint n), IsOpen U ∧ p ∈ U ∧
    ∃ φ : ℝ × EuclideanPoint n → ℝ, AnalyticOnNhd ℝ φ U ∧ (∀ x ∈ U, fderiv ℝ φ x ≠ 0) ∧
      S ∩ U = {x | x ∈ U ∧ φ x = 0} ∧ ∀ x ∈ S ∩ U, N x = unitNormalOf φ x

/-- **A function analytic on `S`** [BDS84, §7, p. 64]: near each point of `S` it is the trace of a
function analytic at that point. -/
def IsSurfaceAnalytic {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (S : Set (ℝ × EuclideanPoint n)) (g : ℝ × EuclideanPoint n → V) : Prop :=
  ∀ p ∈ S, ∃ G : ℝ × EuclideanPoint n → V, AnalyticAt ℝ G p ∧ ∀ᶠ x in 𝓝 p, x ∈ S → g x = G x

/-- A linear map on `ℝ × ℝⁿ` in the coordinate basis. -/
theorem clm_apply_eq_coord_sum {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (ℓ : ℝ × EuclideanPoint n →L[ℝ] V) (v : ℝ × EuclideanPoint n) :
    ℓ v = v.1 • ℓ (1, 0) + ∑ j, v.2 j • ℓ (0, Pi.single j 1) := by
  have hv : v = v.1 • ((1 : ℝ), (0 : EuclideanPoint n)) +
      ∑ j, v.2 j • ((0 : ℝ), (Pi.single j 1 : EuclideanPoint n)) := by
    refine Prod.ext ?_ ?_
    · simp [Prod.fst_sum]
    · rw [Prod.snd_add, Prod.snd_sum]
      simp only [Prod.smul_snd, smul_zero, zero_add]
      funext i
      simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_add, map_sum, map_smul]
  simp only [map_smul]

/-- `Dφ(x)(∇φ(x)) = |∇φ(x)|²`. -/
theorem fderiv_ckCoordGradient (φ : ℝ × EuclideanPoint n → ℝ) (x : ℝ × EuclideanPoint n) :
    fderiv ℝ φ x (ckCoordGradient φ x) = ckEuclidNormSq (ckCoordGradient φ x) := by
  rw [clm_apply_eq_coord_sum, ckEuclidNormSq]
  simp only [ckCoordGradient, smul_eq_mul, sq]

theorem ckEuclidNormSq_nonneg (v : ℝ × EuclideanPoint n) : 0 ≤ ckEuclidNormSq v :=
  add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- `|∇φ(x)| > 0` where `Dφ(x) ≠ 0`. -/
theorem ckEuclidNormSq_ckCoordGradient_pos {φ : ℝ × EuclideanPoint n → ℝ} {x : ℝ × EuclideanPoint n}
    (h : fderiv ℝ φ x ≠ 0) : 0 < ckEuclidNormSq (ckCoordGradient φ x) := by
  refine lt_of_le_of_ne (ckEuclidNormSq_nonneg _) fun h0 => h ?_
  have h0' := h0.symm
  rw [ckEuclidNormSq, add_eq_zero_iff_of_nonneg (sq_nonneg _)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _), Finset.sum_eq_zero_iff_of_nonneg
    fun _ _ => sq_nonneg _] at h0'
  obtain ⟨h1, h2⟩ := h0'
  refine ContinuousLinearMap.ext fun v => ?_
  rw [clm_apply_eq_coord_sum]
  have e1 : fderiv ℝ φ x (1, 0) = 0 := pow_eq_zero_iff (two_ne_zero) |>.1 h1
  have e2 : ∀ j, fderiv ℝ φ x (0, Pi.single j 1) = 0 := fun j =>
    pow_eq_zero_iff two_ne_zero |>.1 (h2 j (Finset.mem_univ _))
  simp [e1, e2]

/-- `|vᵢ| ≤ |v|` for the coordinates of `v ∈ ℝ^{n+1}`. -/
theorem norm_le_sqrt_ckEuclidNormSq (v : ℝ × EuclideanPoint n) : ‖v‖ ≤ √(ckEuclidNormSq v) := by
  refine (norm_prod_le_iff).2 ⟨?_, ?_⟩
  · rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  · refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun j => ?_
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    refine Real.sqrt_le_sqrt ?_
    have : v.2 j ^ 2 ≤ ∑ i, v.2 i ^ 2 :=
      Finset.single_le_sum (f := fun i => v.2 i ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
    unfold ckEuclidNormSq
    linarith [sq_nonneg v.1]

/-- **The unit normal has norm `≤ 1`** in the sup norm of `ℝ × ℝⁿ`. -/
theorem norm_unitNormalOf_le (φ : ℝ × EuclideanPoint n → ℝ) (x : ℝ × EuclideanPoint n) :
    ‖unitNormalOf φ x‖ ≤ 1 := by
  rw [unitNormalOf, norm_smul, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  rcases eq_or_lt_of_le (Real.sqrt_nonneg (ckEuclidNormSq (ckCoordGradient φ x))) with h | h
  · rw [← h, inv_zero, zero_mul]; exact zero_le_one
  · rw [inv_mul_le_iff₀ h, mul_one]
    exact norm_le_sqrt_ckEuclidNormSq _

/-- `Dφ(x)(∇φ/|∇φ|) = |∇φ(x)| > 0` where `Dφ(x) ≠ 0`. -/
theorem fderiv_unitNormalOf_pos {φ : ℝ × EuclideanPoint n → ℝ} {x : ℝ × EuclideanPoint n}
    (h : fderiv ℝ φ x ≠ 0) : 0 < fderiv ℝ φ x (unitNormalOf φ x) := by
  have hpos := ckEuclidNormSq_ckCoordGradient_pos h
  rw [unitNormalOf, map_smul, fderiv_ckCoordGradient, smul_eq_mul]
  have hs := Real.sqrt_pos.2 hpos
  have : (√(ckEuclidNormSq (ckCoordGradient φ x)))⁻¹ * ckEuclidNormSq (ckCoordGradient φ x) =
      √(ckEuclidNormSq (ckCoordGradient φ x)) := by
    rw [inv_mul_eq_div, div_eq_iff hs.ne', Real.mul_self_sqrt hpos.le]
  rw [this]
  exact hs

/-- **The unit normal is `C^∞`** where `φ` is analytic with `Dφ ≠ 0`. -/
theorem contDiffAt_unitNormalOf {φ : ℝ × EuclideanPoint n → ℝ} {x : ℝ × EuclideanPoint n}
    (hφ : AnalyticAt ℝ φ x) (h : fderiv ℝ φ x ≠ 0) : ContDiffAt ℝ ∞ (unitNormalOf φ) x := by
  have hD : ContDiffAt ℝ ∞ (fderiv ℝ φ) x := hφ.fderiv.contDiffAt
  have hc : ∀ v : ℝ × EuclideanPoint n, ContDiffAt ℝ ∞ (fun y => fderiv ℝ φ y v) x := fun v =>
    (ContinuousLinearMap.apply ℝ ℝ v).contDiff.contDiffAt.comp x hD
  have hg : ContDiffAt ℝ ∞ (ckCoordGradient φ) x :=
    (hc _).prodMk (contDiffAt_pi.2 fun j => hc _)
  have hN : ContDiffAt ℝ ∞ (fun y => ckEuclidNormSq (ckCoordGradient φ y)) x := by
    unfold ckEuclidNormSq
    exact ((hc _).pow 2).add (ContDiffAt.sum fun j _ => ((hc _).pow 2))
  have hpos := ckEuclidNormSq_ckCoordGradient_pos h
  exact ((hN.sqrt hpos.ne').inv (Real.sqrt_pos.2 hpos).ne').smul hg

/-! ## The local normal chart -/

theorem finrank_ckSpace : Module.finrank ℝ (ℝ × EuclideanPoint n) = n + 1 := by
  rw [Module.finrank_prod, Module.finrank_self, Module.finrank_fin_fun]
  ring

namespace IsAnalyticSurface

variable {S : Set (ℝ × EuclideanPoint n)} {N : ℝ × EuclideanPoint n → ℝ × EuclideanPoint n}

/-- The unit normal of an analytic surface has norm `≤ 1` on it. -/
theorem norm_le_one (hS : IsAnalyticSurface S N) {q : ℝ × EuclideanPoint n} (hq : q ∈ S) :
    ‖N q‖ ≤ 1 := by
  obtain ⟨U, -, hqU, φ, -, -, -, hN⟩ := hS q hq
  rw [hN q ⟨hq, hqU⟩]
  exact norm_unitNormalOf_le φ q

/-- The invertible linear map `(w, s) ↦ (w + s a, c s)`, `c ≠ 0`. -/
def shearEquiv (a : EuclideanSpace ℝ (Fin n)) {c : ℝ} (hc : c ≠ 0) :
    (EuclideanSpace ℝ (Fin n) × ℝ) ≃L[ℝ] (EuclideanSpace ℝ (Fin n) × ℝ) :=
  ContinuousLinearEquiv.equivOfInverse
    ((ContinuousLinearMap.fst ℝ _ ℝ + (ContinuousLinearMap.snd ℝ _ ℝ).smulRight a).prod
      (c • ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) ℝ))
    ((ContinuousLinearMap.fst ℝ _ ℝ - (c⁻¹ • ContinuousLinearMap.snd ℝ _ ℝ).smulRight a).prod
      (c⁻¹ • ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) ℝ))
    (fun z => by
      refine Prod.ext ?_ ?_ <;> simp [inv_mul_cancel_left₀ hc])
    (fun z => by
      refine Prod.ext ?_ ?_ <;> simp [mul_inv_cancel_left₀ hc])

theorem shearEquiv_apply (a : EuclideanSpace ℝ (Fin n)) {c : ℝ} (hc : c ≠ 0)
    (z : EuclideanSpace ℝ (Fin n) × ℝ) : shearEquiv a hc z = (z.1 + z.2 • a, c * z.2) := by
  simp [shearEquiv]

/-- **The local normal chart** of an analytic surface: near each `p ∈ S` the normal map
`(q, t) ↦ q + t N(q)` is inverted on `{‖q − p‖ < δ, |t| < δ}` by maps `π`, `ν`, `C^∞` on an open
`O`, every point of which is `π x + ν x N(π x)` with `π x ∈ S`, `‖π x − p‖ < δ`, `|ν x| < δ`. -/
theorem exists_local (hS : IsAnalyticSurface S N) {p : ℝ × EuclideanPoint n} (hp : p ∈ S) :
    ∃ δ > 0, ∃ O : Set (ℝ × EuclideanPoint n), IsOpen O ∧
      ∃ π : ℝ × EuclideanPoint n → ℝ × EuclideanPoint n, ∃ ν : ℝ × EuclideanPoint n → ℝ,
      ContDiffOn ℝ ∞ π O ∧ ContDiffOn ℝ ∞ ν O ∧
      (∀ q ∈ S, ‖q - p‖ < δ → ∀ t : ℝ, |t| < δ →
        q + t • N q ∈ O ∧ π (q + t • N q) = q ∧ ν (q + t • N q) = t) ∧
      (∀ x ∈ O, π x ∈ S ∧ ‖π x - p‖ < δ ∧ |ν x| < δ ∧ π x + ν x • N (π x) = x) := by
  obtain ⟨U, hU, hpU, φ, hφ, hdφ, hSU, hN⟩ := hS p hp
  have hzero : ∀ x, x ∈ S ∩ U ↔ x ∈ U ∧ φ x = 0 := fun x => by rw [hSU]; rfl
  have hφp : φ p = 0 := ((hzero p).1 ⟨hp, hpU⟩).2
  obtain ⟨L, M, hM, R, hpR, hRU, hR, hRd, -, hRs⟩ :=
    exists_straightening (hφ p hpU) (hdφ p hpU) finrank_ckSpace hU hpU
  have hRp : R p = 0 := by rw [hR, sub_self, map_zero, hφp]; rfl
  have h0t : (0 : EuclideanSpace ℝ (Fin n) × ℝ) ∈ R.target := hRp ▸ R.map_source hpR
  have hR0 : R.symm 0 = p := by rw [← hRp, R.left_inv hpR]
  set χ : EuclideanSpace ℝ (Fin n) → ℝ × EuclideanPoint n := fun y => R.symm (y, 0)
  set nrm := unitNormalOf φ
  set Φ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ × EuclideanPoint n := fun z => χ z.1 + z.2 • nrm (χ z.1)
  -- the domain of the chart of the normal map
  set V' : Set (EuclideanSpace ℝ (Fin n) × ℝ) :=
    (fun z => (z.1, (0 : ℝ))) ⁻¹' (R.target ∩ R.symm ⁻¹' U)
  have hV' : IsOpen V' :=
    (R.continuousOn_symm.isOpen_inter_preimage R.open_target hU).preimage (by fun_prop)
  have h0V' : (0 : EuclideanSpace ℝ (Fin n) × ℝ) ∈ V' := by
    refine ⟨h0t, ?_⟩
    change R.symm 0 ∈ U
    rw [hR0]; exact hpU
  have hχ : ∀ y, (y, (0 : ℝ)) ∈ R.target → ContDiffAt ℝ ∞ χ y := fun y hy =>
    (hRs _ hy).contDiffAt.comp y (by fun_prop)
  have hχU : ∀ z ∈ V', χ z.1 ∈ U ∧ fderiv ℝ φ (χ z.1) ≠ 0 := fun z hz => ⟨hz.2, hdφ _ hz.2⟩
  have hΦ : ContDiffOn ℝ ∞ Φ V' := fun z hz => by
    have h1 : ContDiffAt ℝ ∞ (fun z : EuclideanSpace ℝ (Fin n) × ℝ => χ z.1) z :=
      (hχ z.1 hz.1).comp z contDiffAt_fst
    have h2 : ContDiffAt ℝ ∞ (fun z : EuclideanSpace ℝ (Fin n) × ℝ => nrm (χ z.1)) z :=
      ContDiffAt.comp (g := nrm) z (contDiffAt_unitNormalOf (hφ _ (hχU z hz).1) (hχU z hz).2) h1
    exact (h1.add (contDiffAt_snd.smul h2)).contDiffWithinAt
  -- the derivative at `0`
  have hc : fderiv ℝ φ p (nrm p) ≠ 0 := (fderiv_unitNormalOf_pos (hdφ p hpU)).ne'
  set J := shearEquiv (L (nrm p)) hc
  have hχd : HasFDerivAt χ ((M.symm : EuclideanSpace ℝ (Fin n) × ℝ →L[ℝ] ℝ × EuclideanPoint n).comp
      (ContinuousLinearMap.inl ℝ _ ℝ)) 0 := by
    have hs := R.hasFDerivAt_symm h0t (by rw [hR0]; exact hRd)
    exact HasFDerivAt.comp (f := ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) ℝ)
      (g := R.symm) (0 : EuclideanSpace ℝ (Fin n)) hs
      (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) ℝ).hasFDerivAt
  have hnrmχ : DifferentiableAt ℝ (fun y => nrm (χ y)) 0 := by
    have h1 := hχ 0 h0t
    have hχ0 : χ 0 = p := hR0
    have h2 := contDiffAt_unitNormalOf (hφ _ (hχ0 ▸ hpU)) (hχ0 ▸ hdφ p hpU)
    exact (h2.comp (0 : EuclideanSpace ℝ (Fin n)) h1).differentiableAt (by simp)
  have hΦd : HasFDerivAt Φ ((J.trans M.symm : (EuclideanSpace ℝ (Fin n) × ℝ) ≃L[ℝ]
      (ℝ × EuclideanPoint n)) : (EuclideanSpace ℝ (Fin n) × ℝ) →L[ℝ] (ℝ × EuclideanPoint n)) 0 := by
    have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) × ℝ => χ z.1)
        (((M.symm : EuclideanSpace ℝ (Fin n) × ℝ →L[ℝ] ℝ × EuclideanPoint n).comp
          (ContinuousLinearMap.inl ℝ _ ℝ)).comp (ContinuousLinearMap.fst ℝ _ ℝ)) 0 :=
      HasFDerivAt.comp (f := Prod.fst) (g := χ) (0 : EuclideanSpace ℝ (Fin n) × ℝ) hχd
        hasFDerivAt_fst
    have h2 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) × ℝ => nrm (χ z.1))
        ((fderiv ℝ (fun y => nrm (χ y)) 0).comp (ContinuousLinearMap.fst ℝ _ ℝ)) 0 :=
      HasFDerivAt.comp (f := Prod.fst) (g := fun y => nrm (χ y))
        (0 : EuclideanSpace ℝ (Fin n) × ℝ) hnrmχ.hasFDerivAt hasFDerivAt_fst
    have h3 := h1.add (hasFDerivAt_snd.fun_smul h2)
    refine h3.congr_fderiv ?_
    refine ContinuousLinearMap.ext fun z => ?_
    have hMν : M.symm (L (nrm p), fderiv ℝ φ p (nrm p)) = nrm p := by
      rw [← hM, ContinuousLinearEquiv.symm_apply_apply]
    have hχ0 : χ 0 = p := hR0
    simp [hχ0, J, shearEquiv_apply]
    rw [show ((z.1 + z.2 • L (nrm p), fderiv ℝ φ p (nrm p) * z.2) : EuclideanSpace ℝ (Fin n) × ℝ) =
        (z.1, 0) + z.2 • (L (nrm p), fderiv ℝ φ p (nrm p)) by ext <;> simp [mul_comm], map_add,
      map_smul, hMν]
  -- the inverse function theorem
  obtain ⟨Q, hQ0, hQV, hQ, hQs⟩ := exists_contDiff_openPartialHomeomorph hV' h0V' hΦ hΦd
  obtain ⟨r, hr, hrQ⟩ := Metric.isOpen_iff.1 Q.open_source 0 hQ0
  obtain ⟨r₁, hr₁, hr₁R⟩ := Metric.isOpen_iff.1 (R.open_source.inter hU) p ⟨hpR, hpU⟩
  set δ := min r₁ (r / (‖L‖ + 1))
  have hδ : 0 < δ := lt_min hr₁ (div_pos hr (by positivity))
  set π : ℝ × EuclideanPoint n → ℝ × EuclideanPoint n := fun x => χ (Q.symm x).1
  set ν : ℝ × EuclideanPoint n → ℝ := fun x => (Q.symm x).2
  have hπ : ContDiffOn ℝ ∞ π Q.target := fun x hx => by
    have hz := hQV (Q.map_target hx)
    exact ((hχ _ hz.1).comp x (contDiffAt_fst.comp x (hQs x hx))).contDiffWithinAt
  have hν : ContDiffOn ℝ ∞ ν Q.target := fun x hx =>
    (contDiffAt_snd.comp x (hQs x hx)).contDiffWithinAt
  set O := Q.target ∩ π ⁻¹' ball p δ ∩ ν ⁻¹' ball 0 δ
  have hO : IsOpen O := (hν.continuousOn.mono inter_subset_left).isOpen_inter_preimage
    (hπ.continuousOn.isOpen_inter_preimage Q.open_target isOpen_ball) isOpen_ball
  have hOt : O ⊆ Q.target := fun x hx => hx.1.1
  refine ⟨δ, hδ, O, hO, π, ν, hπ.mono hOt, hν.mono hOt, fun q hq hqp t ht => ?_,
    fun x hx => ?_⟩
  · -- the normal map lands in the chart
    have hqRU : q ∈ R.source ∩ U :=
      hr₁R (mem_ball_iff_norm.2 (lt_of_lt_of_le hqp (min_le_left _ _)))
    have hφq : φ q = 0 := ((hzero q).1 ⟨hq, hqRU.2⟩).2
    have hχq : χ (L (q - p)) = q := by
      change R.symm (L (q - p), 0) = q
      rw [← hφq, ← hR, R.left_inv hqRU.1]
    have hz : (L (q - p), t) ∈ Q.source := by
      refine hrQ (mem_ball_zero_iff.2 ?_)
      have hL : ‖L (q - p)‖ < r := by
        calc ‖L (q - p)‖ ≤ ‖L‖ * ‖q - p‖ := L.le_opNorm _
          _ ≤ ‖L‖ * (r / (‖L‖ + 1)) := mul_le_mul_of_nonneg_left
              (hqp.le.trans (min_le_right _ _)) (norm_nonneg _)
          _ < r := by
              rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
              nlinarith [norm_nonneg L]
      have ht' : |t| < r := by
        calc |t| < δ := ht
          _ ≤ r / (‖L‖ + 1) := min_le_right _ _
          _ ≤ r := div_le_self hr.le (by linarith [norm_nonneg L])
      rw [Prod.norm_def]
      exact max_lt hL (by rwa [Real.norm_eq_abs])
    have hQz : Q (L (q - p), t) = q + t • N q := by
      rw [hQ]
      change χ (L (q - p)) + t • nrm (χ (L (q - p))) = q + t • N q
      rw [hχq, hN q ⟨hq, hqRU.2⟩]
    have hsymm : Q.symm (q + t • N q) = (L (q - p), t) := by
      rw [← hQz, Q.left_inv hz]
    have hπq : π (q + t • N q) = q := by
      change χ (Q.symm (q + t • N q)).1 = q
      rw [hsymm, hχq]
    have hνq : ν (q + t • N q) = t := by
      change (Q.symm (q + t • N q)).2 = t
      rw [hsymm]
    refine ⟨⟨⟨hQz ▸ Q.map_source hz, ?_⟩, ?_⟩, hπq, hνq⟩
    · rw [mem_preimage, hπq, mem_ball_iff_norm]; exact hqp
    · rw [mem_preimage, hνq, mem_ball_zero_iff, Real.norm_eq_abs]; exact ht
  · -- every point of the chart is on a normal
    have hxt : x ∈ Q.target := hOt hx
    set z := Q.symm x
    have hz : z ∈ V' := hQV (Q.map_target hxt)
    have hRz : R (χ z.1) = (z.1, 0) := R.right_inv hz.1
    have hχS : χ z.1 ∈ S := by
      have hφ0 : φ (χ z.1) = 0 := by
        have := congrArg Prod.snd hRz
        rwa [hR] at this
      exact ((hzero _).2 ⟨hz.2, hφ0⟩).1
    refine ⟨hχS, mem_ball_iff_norm.1 hx.1.2, ?_, ?_⟩
    · have := hx.2
      rwa [mem_preimage, mem_ball_zero_iff, Real.norm_eq_abs] at this
    · change χ z.1 + z.2 • N (χ z.1) = x
      rw [hN _ ⟨hχS, hz.2⟩]
      change Φ z = x
      rw [← hQ, Q.right_inv hxt]

/-- **An analytic surface has a normal neighbourhood** [BDS84, Definition 5, p. 64]. -/
theorem exists_isNormalNhd (hS : IsAnalyticSurface S N) : ∃ Ω, IsNormalNhd S N Ω :=
  exists_isNormalNhd_of_local (fun _ hq => hS.norm_le_one hq) fun _ hp => hS.exists_local hp

end IsAnalyticSurface


/-! ## The unit sphere -/

/-- The unit sphere `Sⁿ = {x₀² + ∑ xⱼ² = 1}` of `ℝ × ℝⁿ`. -/
def ckUnitSphere (n : ℕ) : Set (ℝ × EuclideanPoint n) := {x | ckEuclidNormSq x = 1}

/-- The derivative of `|x|² − 1`: `v ↦ 2 (x₀ v₀ + ∑ xⱼ vⱼ)`. -/
theorem hasFDerivAt_ckEuclidNormSq_sub_one (x : ℝ × EuclideanPoint n) :
    HasFDerivAt (fun v : ℝ × EuclideanPoint n => ckEuclidNormSq v - 1)
      ((2 : ℝ) • ((x.1 • ContinuousLinearMap.fst ℝ ℝ (EuclideanPoint n)) +
        ∑ j, x.2 j • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j).comp
          (ContinuousLinearMap.snd ℝ ℝ (EuclideanPoint n))))) x := by
  have h1 : HasFDerivAt (fun v : ℝ × EuclideanPoint n => v.1 ^ 2)
      ((2 * x.1) • ContinuousLinearMap.fst ℝ ℝ (EuclideanPoint n)) x := by
    have := (hasFDerivAt_fst (p := x) (𝕜 := ℝ)).pow 2
    convert this using 1
    ext v <;> simp [mul_comm]
  have h2 : ∀ j, HasFDerivAt (fun v : ℝ × EuclideanPoint n => v.2 j ^ 2)
      ((2 * x.2 j) • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j).comp
        (ContinuousLinearMap.snd ℝ ℝ (EuclideanPoint n)))) x := by
    intro j
    have hl : HasFDerivAt (fun v : ℝ × EuclideanPoint n => v.2 j)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j).comp
          (ContinuousLinearMap.snd ℝ ℝ (EuclideanPoint n))) x :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j).comp
        (ContinuousLinearMap.snd ℝ ℝ (EuclideanPoint n))).hasFDerivAt
    have := hl.pow 2
    convert this using 1
    ext v <;> simp [mul_comm]
  have h := (h1.add (HasFDerivAt.fun_sum (u := Finset.univ) fun j _ => h2 j)).sub_const 1
  convert h using 1
  · funext v; simp [ckEuclidNormSq]
  · rw [smul_add, Finset.smul_sum]
    congr 1
    · rw [smul_smul]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_smul]

/-- `∇(|x|² − 1) = 2x`. -/
theorem ckCoordGradient_ckEuclidNormSq_sub_one (x : ℝ × EuclideanPoint n) :
    ckCoordGradient (fun v : ℝ × EuclideanPoint n => ckEuclidNormSq v - 1) x = (2 : ℝ) • x := by
  rw [ckCoordGradient, (hasFDerivAt_ckEuclidNormSq_sub_one x).fderiv]
  refine Prod.ext ?_ ?_
  · simp
  · funext i
    simp [Pi.single_apply]

theorem ckEuclidNormSq_smul (c : ℝ) (x : ℝ × EuclideanPoint n) :
    ckEuclidNormSq (c • x) = c ^ 2 * ckEuclidNormSq x := by
  simp only [ckEuclidNormSq, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_pow]
  rw [mul_add, Finset.mul_sum]

/-- **The unit sphere is an analytic surface** with unit normal `N(x) = x`. -/
theorem isAnalyticSurface_ckUnitSphere : IsAnalyticSurface (ckUnitSphere n) id := by
  intro p hp
  set φ := fun v : ℝ × EuclideanPoint n => ckEuclidNormSq v - 1
  have hcont : Continuous (ckEuclidNormSq (n := n)) := by
    unfold ckEuclidNormSq; fun_prop
  refine ⟨{x | 0 < ckEuclidNormSq x}, isOpen_lt continuous_const hcont, ?_, φ, ?_, ?_, ?_, ?_⟩
  · change 0 < ckEuclidNormSq p
    rw [show ckEuclidNormSq p = 1 from hp]; exact one_pos
  · intro x _
    have : AnalyticAt ℝ (fun v : ℝ × EuclideanPoint n => v.1 ^ 2 + ∑ j, v.2 j ^ 2 - 1) x :=
      ((analyticAt_fst.pow 2).add (Finset.analyticAt_fun_sum _ fun j _ =>
        (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j).analyticAt _).comp
          analyticAt_snd).pow 2)).sub analyticAt_const
    exact this
  · intro x hx h0
    have h := congrArg (fun ℓ : (ℝ × EuclideanPoint n) →L[ℝ] ℝ => ℓ x) h0
    rw [(hasFDerivAt_ckEuclidNormSq_sub_one x).fderiv] at h
    simp at h
    have : ckEuclidNormSq x = 0 := by
      simp only [ckEuclidNormSq, sq]
      linarith
    exact (show 0 < ckEuclidNormSq x from hx).ne' this
  · ext x
    simp only [mem_inter_iff, mem_ofPred_eq, ckUnitSphere, φ, sub_eq_zero]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h2, h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨h2, h1⟩
  · rintro x ⟨hx, -⟩
    have hx' : ckEuclidNormSq x = 1 := hx
    rw [unitNormalOf, ckCoordGradient_ckEuclidNormSq_sub_one, ckEuclidNormSq_smul, hx',
      show (2 : ℝ) ^ 2 * 1 = 2 * 2 by norm_num, Real.sqrt_mul_self (by norm_num), smul_smul,
      inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_smul, id]

/-- **The unit sphere has no normal neighbourhood as printed** ([BDS84, Definition 5 (i), p. 64]):
the point `(1 + ε, 0)` is `p + ε N(p)` and `q − (2 + ε) N(q)` for `p = (1, 0)`, `q = −p`. -/
theorem not_isNormalNhdPrinted_ckUnitSphere :
    ¬ ∃ Ω, IsNormalNhdPrinted (ckUnitSphere n) id Ω := by
  rintro ⟨Ω, hΩ⟩
  set p : ℝ × EuclideanPoint n := (1, 0)
  have hp : p ∈ ckUnitSphere n := by simp [ckUnitSphere, ckEuclidNormSq, p]
  have hq : -p ∈ ckUnitSphere n := by simp [ckUnitSphere, ckEuclidNormSq, p]
  obtain ⟨r, hr, hrΩ⟩ := Metric.isOpen_iff.1 hΩ.1 p (hΩ.2.1 hp)
  set x : ℝ × EuclideanPoint n := (1 + r / 2, 0)
  have hx : x ∈ Ω := hrΩ (by
    rw [mem_ball, dist_eq_norm, Prod.norm_def]
    simp [x, p, abs_of_pos hr]
    linarith)
  have hpq : p ≠ -p := by
    intro h
    have := congrArg Prod.fst h
    simp [p] at this
    linarith
  refine not_mem_of_isNormalNhdPrinted hΩ hp hq hpq (t := r / 2) (s := -(2 + r / 2)) ?_ ?_ hx
  · simp [x, p]
  · ext
    · simp [x, p]; ring
    · simp [x, p]

end ClassicalAnalysis
