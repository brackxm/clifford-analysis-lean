/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.ConjugateHarmonic
public import CliffordAnalysis.FunctionTheory.RealPolyharmonic

/-!
# Harmonic primitives in `x₀` and polyharmonic functions as polynomials in `x₀`

On `ℝ^{m+1} = EuclideanSpace ℝ (Fin (m + 1))`, `m ≥ 2`, with `x₀ = y 0` and `∂₀ = ∂/∂x₀`:

* `exists_harmonic_fderiv_eq` — **[BDDeSS12, Lemma 1, p. 6]**: a real harmonic `h` on `ℝ^{m+1}` is
  `∂₀h₀` for a real harmonic `h₀`: the potential `∫_{x₀*}^{x₀} h(t, x) dt + α(x)` of [BDS02, Corollary 1]
  (`ckTimePotential_real`), with `Δₘα = −∂₀h(x₀*, ·)` solved on `ℝᵐ`
  (`exists_smoothLaplacian_eq_of_cliffordSmoothOn`).
* `laplacian_timePotential`, `laplacian_timePotential_eq`, `laplacian_timePotential_eq_zero_iff` —
  **[BDDeSS12, (8) and (9), p. 6]**: `h₀ = ∫_{x₀*}^{x₀} h(t, x) dt + α(x)` has
  `Δh₀ = ∂₀h(x₀*, x) + Δₘα(x) = ∂₀h + ∫_{x₀*}^{x₀} Δₘh(t, ·)(x) dt + Δₘα(x)`, harmonic iff
  `Δₘα = −∂₀h(x₀*, ·)`; the printed (8), with `∂₀h₀` for `∂₀h`, fails
  (`laplacian_timePotential_eq_printed`); `Δ = ∂₀² + Δₘ`
  (`laplacian_eq_fderiv_fderiv_add_laplacian_slice`).
* `exists_laplacian_sum_coord_pow_mul` — `∑_{i<p} x₀ⁱuᵢ`, `uᵢ` harmonic, is `Δ(∑_{l<p} x₀^{l+1}vₗ)` with
  `vₗ` harmonic: from the top coefficient down, `Δ(x₀^{l+1}w) = 2(l + 1)x₀ˡ∂₀w + (l + 1)l x₀^{l−1}w`
  and Lemma 1.
* `exists_eq_add_sum_coord_pow_mul` — **[BDDeSS12, Lemma 6, p. 9]** (Lemma 4, p. 8, at `p = 2`): a
  `(p)`-polyharmonic `h` on `ℝ^{m+1}` is `g + x₀h₁ + ⋯ + x₀^{p−1}h_{p−1}` with `g`, `hᵢ` harmonic. The
  paper peels the coefficients of `Δh` one by one; here the whole of `Δh` is matched at once.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology InnerProductSpace Laplacian
open scoped ContDiff

namespace CliffordAnalysis

open ClassicalAnalysis

variable {m : ℕ}

/-! ### Lemma 1 -/

/-- The line `t ↦ y + t e₀` through `y` in the `x₀`-direction, read in `ℝ × ℝᵐ`. -/
theorem ckSpaceEquiv_add_smul_single_zero (y : EuclideanSpace ℝ (Fin (m + 1))) (t : ℝ) :
    ckSpaceEquiv m (y + t • EuclideanSpace.single 0 1) =
      ((ckSpaceEquiv m y).1 + t, (ckSpaceEquiv m y).2) := by
  rw [map_add, map_smul, ckSpaceEquiv_single_zero]
  ext <;> simp

/-- **[BDDeSS12, Lemma 1, p. 6]**, `m ≥ 2`: every real harmonic `h` on `ℝ^{m+1}` is `∂₀h₀` for a real
harmonic `h₀` on `ℝ^{m+1}`: `h₀(x₀, x) = ∫₀^{x₀} h(t, x) dt + α(x)` with `Δₘα = −∂₀h(0, ·)`, harmonic by
[BDS02, Corollary 1] (`ckTimePotential_real`), `α` from the surjectivity of `Δₘ` on `C^∞(ℝᵐ)`
(`exists_smoothLaplacian_eq_of_cliffordSmoothOn`). -/
theorem exists_harmonic_fderiv_eq (hm : 2 ≤ m) {h : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hh : HarmonicOnNhd h univ) :
    ∃ h₀ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ, HarmonicOnNhd h₀ univ ∧
      ∀ y, fderiv ℝ h₀ y (EuclideanSpace.single 0 1) = h y := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  set c₁ := euclideanCliffordCoordinateEquiv (k + 1) (1 : EuclideanCliffordAlgebra (k + 1))
  set L : ℝ →L[ℝ] EuclideanCliffordCoordinates (k + 1) := (ContinuousLinearMap.id ℝ ℝ).smulRight c₁
  set P : EuclideanCliffordCoordinates (k + 1) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Finset (Fin (k + 1)) => ℝ) ∅
  have hc₁ : c₁ ∅ = 1 := by simp [c₁, euclideanCliffordCoordinateEquiv_one]
  set u : ℝ × EuclideanPoint (k + 1) → ℝ := fun p => h ((ckSpaceEquiv (k + 1)).symm p) with hu
  have hs : ContDiff ℝ ∞ h := contDiffOn_univ.1 (contDiffOn_of_harmonicOnNhd (by omega) hh)
  have hus : ContDiff ℝ ∞ u := hs.comp (ckSpaceEquiv (k + 1)).symm.contDiff
  have huH : HarmonicOnNhd (ckCoordinates (fun p => u p • (1 : EuclideanCliffordAlgebra (k + 1))) ∘
      ckSpaceEquiv (k + 1)) (ckSpaceEquiv (k + 1) ⁻¹' univ) := by
    have h1 := hh.comp_CLM L
    rw [preimage_univ]
    convert h1 using 1
    funext y
    simp only [Function.comp_apply, ckCoordinates, u, ContinuousLinearEquiv.symm_apply_apply,
      map_smul]
    simp [L, c₁]
  -- `α` with `Δₘα = ∂₀u(0, ·)`, in the sign convention of `ckTimePotential_real`
  set d : EuclideanPoint (k + 1) → ℝ := fun x =>
    fderiv ℝ h ((ckSpaceEquiv (k + 1)).symm (0, x)) (EuclideanSpace.single 0 1) with hd
  have hds : ContDiff ℝ ∞ d :=
    ((hs.fderiv_right (m := ∞) (by simp)).comp ((ckSpaceEquiv (k + 1)).symm.contDiff.comp
      (contDiff_const.prodMk contDiff_id))).clm_apply contDiff_const
  have hdu : ∀ x : EuclideanPoint (k + 1), deriv (fun t => u (t, x)) 0 = d x := fun x => by
    have hline : ∀ t : ℝ, (ckSpaceEquiv (k + 1)).symm (t, x) =
        (ckSpaceEquiv (k + 1)).symm (0, x) + t • EuclideanSpace.single 0 1 := fun t => by
      apply (ckSpaceEquiv (k + 1)).injective
      rw [ckSpaceEquiv_add_smul_single_zero]
      simp
    have hD : HasDerivAt (fun t => u (t, x)) (d x) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => (ckSpaceEquiv (k + 1)).symm (0, x) +
          t • EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
          (EuclideanSpace.single (0 : Fin (k + 2)) (1 : ℝ))).const_add ((ckSpaceEquiv (k + 1)).symm (0, x))
      have h2 := ((hs.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
      simp only [zero_smul, add_zero] at h2
      convert h2 using 1
      funext t
      show h ((ckSpaceEquiv (k + 1)).symm (t, x)) = h ((ckSpaceEquiv (k + 1)).symm (0, x) + t • EuclideanSpace.single 0 1)
      rw [hline t]
    exact hD.deriv
  have hg : CliffordSmoothOn (fun x => d x • (1 : EuclideanCliffordAlgebra (k + 1))) univ := by
    rw [cliffordSmoothOn_iff]
    have : ContDiffOn ℝ ∞ (fun x => d x • c₁) univ := hds.contDiffOn.smul contDiffOn_const
    exact this.congr fun x _ => by simp [cliffordCoordinates_apply, c₁]
  obtain ⟨W, hW, hWΔ⟩ := exists_smoothLaplacian_eq_of_cliffordSmoothOn (by omega) hg
  set α : EuclideanPoint (k + 1) → ℝ := fun x => cliffordScalarCoord (k + 1) (W x) with hα
  have hαs : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) α (Prod.snd '' (univ : Set (ℝ × EuclideanPoint (k + 1)))) := by
    have : ContDiffOn ℝ ∞ (fun x => P (cliffordCoordinates W x)) univ :=
      P.contDiff.comp_contDiffOn hW
    exact (this.congr fun x _ => rfl).mono (subset_univ _)
  have hΔα : ∀ x ∈ Prod.snd '' (univ : Set (ℝ × EuclideanPoint (k + 1))),
      smoothLaplacian (fun y => α y • (1 : EuclideanCliffordAlgebra (k + 1))) x =
        smoothCKTimeDerivative (fun q => u q • (1 : EuclideanCliffordAlgebra (k + 1))) (0, x) :=
    fun x _ => by
      have hWc : ContDiffAt ℝ 2 (cliffordCoordinatesL2 W) ((euclideanSpaceEquiv (k + 1)).symm x) :=
        (((show ContDiffOn ℝ ∞ (cliffordCoordinates W) univ from hW).contDiffAt
          Filter.univ_mem).comp _ (euclideanSpaceEquiv (k + 1)).contDiff.contDiffAt).of_le
            (by norm_cast)
      rw [smoothLaplacian_cliffordScalarCoord_smul_one hWc, hWΔ]
      apply (euclideanCliffordCoordinateEquiv (k + 1)).injective
      funext s
      rw [euclideanCliffordCoordinateEquiv_smoothCKTimeDerivative_smul_one, hdu]
      simp only [map_smul, euclideanCliffordCoordinateEquiv_one, Pi.smul_apply, Pi.single_apply,
        smul_eq_mul, mul_ite, mul_one, mul_zero]
      congr 1
      simp
  obtain ⟨hH, -⟩ := ckTimePotential_real (by omega) isOpen_univ (x₀s := 0)
    (fun x _ => ⟨by simpa using isPreconnected_univ, mem_univ _⟩) huH hαs hΔα
  set Φ : ℝ × EuclideanPoint (k + 1) → ℝ := fun p => (∫ t in (0 : ℝ)..p.1, u (t, p.2)) - α p.2
  refine ⟨fun y => Φ (ckSpaceEquiv (k + 1) y), ?_, fun y => ?_⟩
  · have h1 := hH.comp_CLM P
    rw [preimage_univ] at h1
    convert h1 using 1
    funext y
    simp [ckCoordinates, P, Φ, hc₁, c₁]
  · -- `∂₀h₀ = h` by the fundamental theorem of calculus along `t ↦ y + t e₀`
    have hH0 : HarmonicOnNhd (fun y => Φ (ckSpaceEquiv (k + 1) y)) univ := by
      have h1 := hH.comp_CLM P
      rw [preimage_univ] at h1
      convert h1 using 1
      funext y
      simp [ckCoordinates, P, Φ, hc₁, c₁]
    have hdiff : DifferentiableAt ℝ (fun y => Φ (ckSpaceEquiv (k + 1) y)) y :=
      ((contDiffOn_of_harmonicOnNhd (by omega) hH0).contDiffAt Filter.univ_mem).differentiableAt
        (by simp)
    have h1 : HasDerivAt (fun t : ℝ => y + t • EuclideanSpace.single 0 1)
        (EuclideanSpace.single 0 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
        (EuclideanSpace.single (0 : Fin (k + 2)) (1 : ℝ))).const_add y
    have h2 := hdiff.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) h1 (by simp)
    have hcont : Continuous fun t => u (t, (ckSpaceEquiv (k + 1) y).2) :=
      hus.continuous.comp (continuous_id.prodMk continuous_const)
    have h3 : HasDerivAt (fun t : ℝ => Φ (ckSpaceEquiv (k + 1) (y + t • EuclideanSpace.single 0 1)))
        (h y) 0 := by
      simp only [ckSpaceEquiv_add_smul_single_zero, Φ]
      have hI := intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 _)
        hcont.aestronglyMeasurable.stronglyMeasurableAtFilter hcont.continuousAt
        (a := 0) (b := (ckSpaceEquiv (k + 1) y).1)
      have hI' := hI.comp_of_eq (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add (ckSpaceEquiv (k + 1) y).1)
        (by simp)
      simp only [mul_one, Function.comp_def, id] at hI'
      convert hI'.sub_const (α (ckSpaceEquiv (k + 1) y).2) using 1
      simp only [u, Prod.mk.eta, ContinuousLinearEquiv.symm_apply_apply]
    have := h2.unique (by simpa [Function.comp_def] using h3)
    simpa using this

/-! ### Lemma 6 -/

/-- `y₀ = ⟨e₀, y⟩`. -/
theorem coord_zero_eq_inner (y : EuclideanSpace ℝ (Fin (m + 1))) :
    y 0 = inner ℝ (EuclideanSpace.single 0 1) y := by
  simp [EuclideanSpace.inner_single_left]

/-- `Δ(x₀^{l+1}w) = 2(l + 1)x₀ˡ∂₀w + (l + 1)l x₀^{l−1}w` for `w` harmonic. -/
theorem laplacian_coord_pow_succ_mul_of_harmonic {w : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hw : HarmonicOnNhd w univ) (l : ℕ) (y : EuclideanSpace ℝ (Fin (m + 1))) :
    Δ (fun z => z 0 ^ (l + 1) * w z) y =
      2 * (l + 1) * y 0 ^ l * fderiv ℝ w y (EuclideanSpace.single 0 1) +
        (l + 1) * l * y 0 ^ (l - 1) * w y := by
  have hw2 : ContDiffAt ℝ 2 w y := (hw y (mem_univ y)).1
  have h := laplacian_inner_pow_mul (e := EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ))
    (by simp) (l + 1) hw2
  simp only [← coord_zero_eq_inner] at h
  rw [h, (hw y (mem_univ y)).2.self_of_nhds]
  simp only [Pi.zero_apply, mul_zero, zero_add, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one,
    show l + 1 - 2 = l - 1 by omega]

/-- Smoothness of a harmonic function on `ℝ^{m+1}`, `m ≥ 1`. -/
theorem contDiff_of_harmonicOnNhd_univ (hm : 1 ≤ m) {w : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hw : HarmonicOnNhd w univ) : ContDiff ℝ ∞ w :=
  contDiffOn_univ.1 (contDiffOn_of_harmonicOnNhd (by omega) hw)

/-- `∑_{i<p} x₀ⁱuᵢ`, `uᵢ` harmonic, is `Δ(∑_{l<p} x₀^{l+1}vₗ)` with every `vₗ` harmonic, `m ≥ 2`: from
the top coefficient down, `Δ(x₀^{p}w) = x₀^{p−1}u_{p−1} + p(p − 1)x₀^{p−2}w` for `∂₀w = u_{p−1}/(2p)`
(`exists_harmonic_fderiv_eq`). -/
theorem exists_laplacian_sum_coord_pow_mul (hm : 2 ≤ m) (p : ℕ)
    {u : ℕ → EuclideanSpace ℝ (Fin (m + 1)) → ℝ} (hu : ∀ i < p, HarmonicOnNhd (u i) univ) :
    ∃ v : ℕ → EuclideanSpace ℝ (Fin (m + 1)) → ℝ, (∀ i, HarmonicOnNhd (v i) univ) ∧
      ∀ y, Δ (fun z => ∑ l ∈ Finset.range p, z 0 ^ (l + 1) * v l z) y =
        ∑ i ∈ Finset.range p, y 0 ^ i * u i y := by
  induction p generalizing u with
  | zero => exact ⟨fun _ _ => 0, fun _ => harmonicOnNhd_const 0, fun y => by
      simp [laplacian_eq_sum_fderiv_fderiv (EuclideanSpace.basisFun (Fin (m + 1)) ℝ)]⟩
  | succ p ih =>
    obtain ⟨w₀, hw₀, hw₀d⟩ := exists_harmonic_fderiv_eq hm (hu p (by omega))
    set w : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun z => (2 * (p + 1) : ℝ)⁻¹ * w₀ z with hw
    have hwH : HarmonicOnNhd w univ := hw₀.const_smul (c := (2 * (p + 1) : ℝ)⁻¹)
    have hwd : ∀ y, fderiv ℝ w y (EuclideanSpace.single 0 1) = (2 * (p + 1) : ℝ)⁻¹ * u p y :=
      fun y => by
        rw [show w = (2 * (p + 1) : ℝ)⁻¹ • w₀ from rfl, fderiv_const_smul
          ((contDiff_of_harmonicOnNhd_univ (by omega) hw₀).differentiable (by simp) y)]
        simp [hw₀d]
    set u' : ℕ → EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun i z =>
      if i + 1 = p then u i z - ((p + 1) * p : ℝ) * w z else u i z with hu'
    have hu'H : ∀ i < p, HarmonicOnNhd (u' i) univ := fun i hi => by
      by_cases hip : i + 1 = p
      · simp only [hu', hip, ↓reduceIte]
        exact (hu i (by omega)).sub (hwH.const_smul (c := ((p + 1) * p : ℝ)))
      · simpa [hu', hip] using hu i (by omega)
    obtain ⟨v', hv'H, hv'Δ⟩ := ih hu'H
    refine ⟨fun i => if i = p then w else v' i, fun i => ?_, fun y => ?_⟩
    · by_cases hi : i = p
      · simpa [hi] using hwH
      · simpa [hi] using hv'H i
    · have hsmooth : ∀ l, ContDiff ℝ ∞ (fun z : EuclideanSpace ℝ (Fin (m + 1)) =>
          z 0 ^ (l + 1) * v' l z) := fun l =>
        (((EuclideanSpace.proj (0 : Fin (m + 1))).contDiff).pow (l + 1)).mul
          (contDiff_of_harmonicOnNhd_univ (by omega) (hv'H l))
      have hS : ContDiffAt ℝ 2 (fun z => ∑ l ∈ Finset.range p, z 0 ^ (l + 1) * v' l z) y :=
        (ContDiff.sum fun l _ => hsmooth l).contDiffAt.of_le (by norm_cast)
      have hT : ContDiffAt ℝ 2 (fun z : EuclideanSpace ℝ (Fin (m + 1)) => z 0 ^ (p + 1) * w z) y :=
        ((((EuclideanSpace.proj (0 : Fin (m + 1))).contDiff).pow (p + 1)).mul
          (contDiff_of_harmonicOnNhd_univ (by omega) hwH)).contDiffAt.of_le (by norm_cast)
      have hsplit : (fun z => ∑ l ∈ Finset.range (p + 1), z 0 ^ (l + 1) *
          (if l = p then w else v' l) z) =
          (fun z => ∑ l ∈ Finset.range p, z 0 ^ (l + 1) * v' l z) +
            fun z => z 0 ^ (p + 1) * w z := by
        funext z
        rw [Finset.sum_range_succ, Pi.add_apply]
        simp only [↓reduceIte]
        congr 1
        refine Finset.sum_congr rfl fun l hl => ?_
        simp [(Finset.mem_range.1 hl).ne]
      rw [hsplit, hS.laplacian_add hT, hv'Δ y,
        laplacian_coord_pow_succ_mul_of_harmonic hwH p y, hwd, Finset.sum_range_succ]
      rcases p with _ | q
      · simp
      · rw [Finset.sum_range_succ, Finset.sum_range_succ (fun i => y 0 ^ i * u i y)]
        have hlast : u' q y = u q y - ((q + 1 + 1) * (q + 1) : ℝ) * w y := by
          simp [hu']
        rw [hlast, Finset.sum_congr rfl fun i hi => show y 0 ^ i * u' i y = y 0 ^ i * u i y by
          have : i ≠ q := by have := Finset.mem_range.1 hi; omega
          simp [hu', this]]
        simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
        field_simp
        ring

/-- A real `(p)`-polyharmonic `h` on `ℝ^{m+1}`, `m ≥ 2`, is `∑_{i<p} x₀ⁱvᵢ` with every `vᵢ` real
harmonic on `ℝ^{m+1}`: `Δh` is `(p − 1)`-polyharmonic, hence such a sum, hence `Δ` of `∑ x₀^{l+1}vₗ`
(`exists_laplacian_sum_coord_pow_mul`), and `h − ∑ x₀^{l+1}vₗ` is harmonic. -/
theorem exists_eq_sum_coord_pow_mul (hm : 2 ≤ m) {p : ℕ} {h : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hp : PolyharmonicOn p h univ) :
    ∃ v : ℕ → EuclideanSpace ℝ (Fin (m + 1)) → ℝ, (∀ i, HarmonicOnNhd (v i) univ) ∧
      ∀ y, h y = ∑ i ∈ Finset.range p, y 0 ^ i * v i y := by
  induction p generalizing h with
  | zero => exact ⟨fun _ _ => 0, fun _ => harmonicOnNhd_const 0, fun y => by simpa using hp.2 y trivial⟩
  | succ p ih =>
    have hs : ContDiffOn ℝ ∞ h univ := contDiffOn_of_polyharmonicOn (by omega) isOpen_univ hp
    obtain ⟨u, huH, huΔ⟩ := ih (h := Δ h) (polyharmonicOn_of_contDiffOn
      (contDiffOn_laplacian_of_isOpen isOpen_univ hs)
      fun y _ => by rw [← Function.iterate_succ_apply]; exact hp.2 y trivial)
    obtain ⟨v, hvH, hvΔ⟩ := exists_laplacian_sum_coord_pow_mul hm p (u := u) fun i _ => huH i
    set F : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun z => ∑ l ∈ Finset.range p,
      z 0 ^ (l + 1) * v l z with hF
    have hFs : ContDiff ℝ ∞ F := ContDiff.sum fun l _ =>
      (((EuclideanSpace.proj (0 : Fin (m + 1))).contDiff).pow (l + 1)).mul
        (contDiff_of_harmonicOnNhd_univ (by omega) (hvH l))
    have hgH : HarmonicOnNhd (h - F) univ := fun y _ => by
      refine ⟨(hs.contDiffAt Filter.univ_mem).of_le (by norm_cast) |>.sub
        (hFs.contDiffAt.of_le (by norm_cast)), Filter.Eventually.of_forall fun z => ?_⟩
      rw [((hs.contDiffAt Filter.univ_mem).of_le (by norm_cast)).laplacian_sub
        (hFs.contDiffAt.of_le (by norm_cast)), hvΔ z, ← huΔ z, sub_self]
      rfl
    refine ⟨fun i => if i = 0 then h - F else v (i - 1), fun i => ?_, fun y => ?_⟩
    · by_cases hi : i = 0
      · simpa [hi] using hgH
      · simpa [hi] using hvH (i - 1)
    · rw [Finset.sum_range_succ']
      simp only [pow_zero, one_mul, ↓reduceIte, Pi.sub_apply, Nat.add_sub_cancel,
        Nat.succ_ne_zero]
      rw [hF]
      ring

/-- **[BDDeSS12, Lemma 6, p. 9]**, `m ≥ 2`: a real `(p)`-polyharmonic `h` on `ℝ^{m+1}` is
`g + x₀h₁ + x₀²h₂ + ⋯ + x₀^{p−1}h_{p−1}` with `g`, `h₁, …, h_{p−1}` real harmonic on `ℝ^{m+1}`
(`exists_eq_sum_coord_pow_mul`, `g = v₀`). -/
theorem exists_eq_add_sum_coord_pow_mul (hm : 2 ≤ m) {p : ℕ}
    {h : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} (hp : PolyharmonicOn p h univ) :
    ∃ (g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) (v : ℕ → EuclideanSpace ℝ (Fin (m + 1)) → ℝ),
      HarmonicOnNhd g univ ∧ (∀ i, HarmonicOnNhd (v i) univ) ∧
        ∀ y, h y = g y + ∑ k ∈ Finset.Ico 1 p, y 0 ^ k * v k y := by
  obtain ⟨v, hvH, hv⟩ := exists_eq_sum_coord_pow_mul hm hp
  rcases p with _ | p
  · exact ⟨fun _ => 0, v, harmonicOnNhd_const 0, hvH, fun y => by simpa using hv y⟩
  · refine ⟨v 0, v, hvH 0, hvH, fun y => ?_⟩
    rw [hv y, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos p), pow_zero, one_mul]

/-- **[BDDeSS12, Lemma 4, p. 8]**, `m ≥ 2`: a real biharmonic `h⁽²⁾` on `ℝ^{m+1}` is `g + x₀h` with
`g`, `h` real harmonic on `ℝ^{m+1}` (`exists_eq_add_sum_coord_pow_mul` at `p = 2`). -/
theorem exists_eq_add_coord_mul (hm : 2 ≤ m) {h : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hp : PolyharmonicOn 2 h univ) :
    ∃ g h₁ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ, HarmonicOnNhd g univ ∧ HarmonicOnNhd h₁ univ ∧
      ∀ y, h y = g y + y 0 * h₁ y := by
  obtain ⟨g, v, hg, hv, heq⟩ := exists_eq_add_sum_coord_pow_mul hm hp
  exact ⟨g, v 1, hg, hv 1, fun y => by simpa using heq y⟩

/-! ### The equations (8) and (9) of the proof of Lemma 1 -/

/-- The spatial part `x̲ ∈ ℝᵐ` of `y ∈ ℝ^{m+1}`, as a continuous linear map. -/
def spatialPartCLM (m : ℕ) : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  ((euclideanSpaceEquiv m).symm : EuclideanPoint m →L[ℝ] EuclideanSpace ℝ (Fin m)).comp
    ((ContinuousLinearMap.snd ℝ ℝ (EuclideanPoint m)).comp
      (ckSpaceEquiv m : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ × EuclideanPoint m))

theorem spatialPartCLM_apply (y : EuclideanSpace ℝ (Fin (m + 1))) :
    spatialPartCLM m y = (euclideanSpaceEquiv m).symm (ckSpaceEquiv m y).2 :=
  rfl

/-- The embedding `x̲ ↦ (0, x̲)` of `ℝᵐ` in `ℝ^{m+1}`. -/
def spatialEmbeddingCLM (m : ℕ) : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
  ((ckSpaceEquiv m).symm : ℝ × EuclideanPoint m →L[ℝ] EuclideanSpace ℝ (Fin (m + 1))).comp
    ((ContinuousLinearMap.inr ℝ ℝ (EuclideanPoint m)).comp
      (euclideanSpaceEquiv m : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanPoint m))

theorem spatialPartCLM_single_zero :
    spatialPartCLM m (EuclideanSpace.single 0 1) = 0 := by
  rw [spatialPartCLM_apply, ckSpaceEquiv_single_zero]
  simp

theorem spatialPartCLM_single_succ (j : Fin m) :
    spatialPartCLM m (EuclideanSpace.single j.succ 1) = EuclideanSpace.single j 1 := by
  rw [spatialPartCLM_apply, ckSpaceEquiv_single_succ]
  rfl

theorem spatialEmbeddingCLM_single (j : Fin m) :
    spatialEmbeddingCLM m (EuclideanSpace.single j 1) = EuclideanSpace.single j.succ 1 := by
  simp only [spatialEmbeddingCLM, ContinuousLinearMap.coe_comp, ContinuousLinearEquiv.coe_coe,
    Function.comp_apply, ContinuousLinearMap.inr_apply]
  rw [ContinuousLinearEquiv.symm_apply_eq, ckSpaceEquiv_single_succ]
  rfl

/-- `(t, x̲) = (0, x̲) + t e₀`. -/
theorem ckSpaceEquiv_symm_eq_spatialEmbeddingCLM_add (t : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    (ckSpaceEquiv m).symm (t, euclideanSpaceEquiv m x) =
      spatialEmbeddingCLM m x + t • EuclideanSpace.single 0 1 := by
  apply (ckSpaceEquiv m).injective
  rw [map_add, map_smul, ckSpaceEquiv_single_zero]
  simp [spatialEmbeddingCLM]

/-- **`Δ` of a function of `x̲` alone** is `Δₘ` of it. -/
theorem laplacian_comp_spatialPartCLM {β : EuclideanSpace ℝ (Fin m) → ℝ} (hβ : ContDiff ℝ 2 β)
    (y : EuclideanSpace ℝ (Fin (m + 1))) :
    Δ (fun y => β (spatialPartCLM m y)) y = Δ β (spatialPartCLM m y) := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin (m + 1)) ℝ),
    laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin m) ℝ)]
  beta_reduce
  rw [Fin.sum_univ_succ]
  have h := ContinuousLinearMap.iteratedFDeriv_comp_right (spatialPartCLM m) hβ y (i := 2) le_rfl
  simp only [Function.comp_def] at h
  simp only [h, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    EuclideanSpace.basisFun_apply]
  rw [ContinuousMultilinearMap.map_coord_zero _ (0 : Fin 2) (by simp [spatialPartCLM_single_zero]),
    zero_add]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  funext k; fin_cases k <;> simp [spatialPartCLM_single_succ]

/-- **`Δ = ∂₀² + Δₘ`**: the Laplacian of `ℝ^{m+1}` splits into the second `x₀`-derivative and the
Laplacian of the slice `x̲ ↦ h(x₀, x̲)`. -/
theorem laplacian_eq_fderiv_fderiv_add_laplacian_slice {h : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hh : ContDiff ℝ 2 h) (y : EuclideanSpace ℝ (Fin (m + 1))) :
    Δ h y = fderiv ℝ (fderiv ℝ h) y (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) +
      Δ (fun x => h ((ckSpaceEquiv m).symm (y 0, euclideanSpaceEquiv m x))) (spatialPartCLM m y) := by
  set c : EuclideanSpace ℝ (Fin (m + 1)) := y 0 • EuclideanSpace.single 0 1
  have hslice : (fun x => h ((ckSpaceEquiv m).symm (y 0, euclideanSpaceEquiv m x))) =
      (fun z => h (z + c)) ∘ spatialEmbeddingCLM m := by
    funext x; simp [ckSpaceEquiv_symm_eq_spatialEmbeddingCLM_add, c]
  have hc : ContDiff ℝ 2 (fun z => h (z + c)) := hh.comp (contDiff_id.add contDiff_const)
  have hy : spatialEmbeddingCLM m (spatialPartCLM m y) + c = y := by
    apply (ckSpaceEquiv m).injective
    rw [map_add, map_smul, ckSpaceEquiv_single_zero]
    simp [spatialEmbeddingCLM, spatialPartCLM]
  rw [hslice, laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin (m + 1)) ℝ),
    laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin m) ℝ)]
  beta_reduce
  rw [Fin.sum_univ_succ]
  have h2 := ContinuousLinearMap.iteratedFDeriv_comp_right (spatialEmbeddingCLM m) hc
    (spatialPartCLM m y) (i := 2) le_rfl
  rw [h2]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, EuclideanSpace.basisFun_apply,
    iteratedFDeriv_comp_add_right', hy]
  congr 1
  · simp [iteratedFDeriv_two_apply]
  · refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    funext k; fin_cases k <;> simp [spatialEmbeddingCLM_single]


/-- The `x₀`-derivative of a real function along the line through `(t₀, x)`. -/
theorem hasDerivAt_comp_ckSpaceEquiv_symm {h : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hd : Differentiable ℝ h) (x : EuclideanPoint m) (t₀ : ℝ) :
    HasDerivAt (fun t => h ((ckSpaceEquiv m).symm (t, x)))
      (fderiv ℝ h ((ckSpaceEquiv m).symm (t₀, x)) (EuclideanSpace.single 0 1)) t₀ := by
  have hline : HasDerivAt (fun t : ℝ => (ckSpaceEquiv m).symm (t, x)) (EuclideanSpace.single 0 1) t₀ := by
    have h1 : HasDerivAt (fun t : ℝ => (t, x)) ((1 : ℝ), (0 : EuclideanPoint m)) t₀ :=
      (hasDerivAt_id t₀).prodMk (hasDerivAt_const t₀ x)
    have h2 := (ckSpaceEquiv m).symm.hasFDerivAt.comp_hasDerivAt t₀ h1
    rwa [ContinuousLinearEquiv.coe_coe, show (ckSpaceEquiv m).symm ((1 : ℝ), (0 : EuclideanPoint m)) =
      EuclideanSpace.single 0 1 by rw [ContinuousLinearEquiv.symm_apply_eq, ckSpaceEquiv_single_zero]] at h2
  exact (hd _).hasFDerivAt.comp_hasDerivAt t₀ hline

/-- **The Laplacian of the potential of [BDDeSS12, Lemma 1]**, `m ≥ 2`: for `h` harmonic on
`ℝ^{m+1}` and `α` smooth on `ℝᵐ`, `h₀(x₀, x) = ∫_{x₀*}^{x₀} h(t, x) dt + α(x)` has
`Δh₀ = ∂₀h(x₀*, x) + Δₘα(x)`: for the solution `α₁` of `Δₘα₁ = −∂₀h(x₀*, ·)` the potential is harmonic
([BDS02, Corollary 1], `ckTimePotential_real`), and the two potentials differ by `α − α₁`. -/
theorem laplacian_timePotential (hm : 2 ≤ m) {h : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hh : HarmonicOnNhd h univ) (x₀s : ℝ) {α : EuclideanSpace ℝ (Fin m) → ℝ} (hα : ContDiff ℝ ∞ α)
    (y : EuclideanSpace ℝ (Fin (m + 1))) :
    Δ (fun y => (∫ t in x₀s..y 0, h ((ckSpaceEquiv m).symm (t, (ckSpaceEquiv m y).2))) +
        α (spatialPartCLM m y)) y =
      fderiv ℝ h ((ckSpaceEquiv m).symm (x₀s, (ckSpaceEquiv m y).2)) (EuclideanSpace.single 0 1) +
        Δ α (spatialPartCLM m y) := by
  have hs : ContDiff ℝ ∞ h := contDiff_of_harmonicOnNhd_univ (by omega) hh
  have hd : Differentiable ℝ h := hs.differentiable (by simp)
  set f : EuclideanSpace ℝ (Fin m) → ℝ := fun x =>
    -fderiv ℝ h ((ckSpaceEquiv m).symm (x₀s, euclideanSpaceEquiv m x)) (EuclideanSpace.single 0 1)
  have hfs : ContDiff ℝ ∞ f :=
    (((hs.fderiv_right (m := ∞) (by simp)).comp ((ckSpaceEquiv m).symm.contDiff.comp
      (contDiff_const.prodMk (euclideanSpaceEquiv m).contDiff))).clm_apply contDiff_const).neg
  obtain ⟨α₁, hα₁, hα₁Δ⟩ := exists_laplacian_eqOn hm isOpen_univ hfs.contDiffOn
  have hα₁s : ContDiff ℝ ∞ α₁ := contDiffOn_univ.1 hα₁
  set c₁ := euclideanCliffordCoordinateEquiv m (1 : EuclideanCliffordAlgebra m)
  set u : ℝ × EuclideanPoint m → ℝ := fun p => h ((ckSpaceEquiv m).symm p)
  have huH : HarmonicOnNhd (ckCoordinates (fun p => u p • (1 : EuclideanCliffordAlgebra m)) ∘
      ckSpaceEquiv m) (ckSpaceEquiv m ⁻¹' univ) := by
    have h1 := hh.comp_CLM ((ContinuousLinearMap.id ℝ ℝ).smulRight c₁)
    rw [preimage_univ]
    convert h1 using 1
    funext y
    simp only [Function.comp_apply, ckCoordinates, u, ContinuousLinearEquiv.symm_apply_apply, map_smul]
    simp [c₁]
  set α' : EuclideanPoint m → ℝ := fun x => -α₁ ((euclideanSpaceEquiv m).symm x)
  have hα's : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) α'
      (Prod.snd '' (univ : Set (ℝ × EuclideanPoint m))) :=
    (hα₁s.comp (euclideanSpaceEquiv m).symm.contDiff).neg.contDiffOn
  have hΔα' : ∀ x ∈ Prod.snd '' (univ : Set (ℝ × EuclideanPoint m)),
      smoothLaplacian (fun y => α' y • (1 : EuclideanCliffordAlgebra m)) x =
        smoothCKTimeDerivative (fun q => u q • (1 : EuclideanCliffordAlgebra m)) (x₀s, x) := fun x _ => by
    have hq : ContDiffAt ℝ 2 (fun z => -α₁ z) ((euclideanSpaceEquiv m).symm x) :=
      hα₁s.neg.contDiffAt.of_le (by norm_cast)
    have h1 := smoothLaplacian_algebraMap_comp_symm hq
    simp only [Algebra.algebraMap_eq_smul_one] at h1
    rw [h1, show (fun z => -α₁ z) = -α₁ from rfl, laplacian_neg, Pi.neg_apply, hα₁Δ _ (mem_univ _)]
    apply (euclideanCliffordCoordinateEquiv m).injective
    funext s
    rw [euclideanCliffordCoordinateEquiv_smoothCKTimeDerivative_smul_one,
      (hasDerivAt_comp_ckSpaceEquiv_symm hd x x₀s).deriv]
    simp only [f, neg_neg, map_smul, euclideanCliffordCoordinateEquiv_one, Pi.smul_apply,
      Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, ContinuousLinearEquiv.apply_symm_apply]
  obtain ⟨hH, -⟩ := ckTimePotential_real (by omega) isOpen_univ (x₀s := x₀s)
    (fun x _ => ⟨by simpa using isPreconnected_univ, mem_univ _⟩) huH hα's hΔα'
  set Φ : ℝ × EuclideanPoint m → ℝ := fun p => (∫ t in x₀s..p.1, u (t, p.2)) - α' p.2
  have hH1 : HarmonicOnNhd (fun y => Φ (ckSpaceEquiv m y)) univ := by
    have h1 := hH.comp_CLM (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Finset (Fin m) => ℝ) ∅)
    rw [preimage_univ] at h1
    convert h1 using 1
    funext y
    simp [ckCoordinates, Φ, euclideanCliffordCoordinateEquiv_one]
  have hsplit : (fun y => (∫ t in x₀s..y 0, h ((ckSpaceEquiv m).symm (t, (ckSpaceEquiv m y).2))) +
      α (spatialPartCLM m y)) = (fun y => Φ (ckSpaceEquiv m y)) +
        fun y => (α - α₁) (spatialPartCLM m y) := by
    funext y
    simp only [Pi.add_apply, Pi.sub_apply, Φ, α', u, spatialPartCLM_apply, ckSpaceEquiv_apply]
    ring
  have hβ : ContDiff ℝ ∞ (α - α₁) := hα.sub hα₁s
  have hH1y : ContDiffAt ℝ 2 (fun y => Φ (ckSpaceEquiv m y)) y := (hH1 y (mem_univ y)).1
  have hβy : ContDiffAt ℝ 2 (fun y => (α - α₁) (spatialPartCLM m y)) y :=
    (hβ.comp (spatialPartCLM m).contDiff).contDiffAt.of_le (by norm_cast)
  rw [hsplit, hH1y.laplacian_add hβy, (hH1 y (mem_univ y)).2.self_of_nhds,
    laplacian_comp_spatialPartCLM (hβ.of_le (by norm_cast)),
    (hα.contDiffAt.of_le (by norm_cast)).laplacian_sub (hα₁s.contDiffAt.of_le (by norm_cast)),
    hα₁Δ _ (mem_univ _)]
  simp only [Pi.zero_apply, zero_add, f, spatialPartCLM_apply, ContinuousLinearEquiv.apply_symm_apply]
  ring

/-- **[BDDeSS12, (9), p. 6]**, `m ≥ 2`: the potential `h₀ = ∫_{x₀*}^{x₀} h(t, x) dt + α(x)` of a harmonic
`h` on `ℝ^{m+1}` is harmonic iff `Δₘα(x) = −∂₀h(x₀*, x)` on `ℝᵐ` (`laplacian_timePotential`). -/
theorem laplacian_timePotential_eq_zero_iff (hm : 2 ≤ m) {h : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hh : HarmonicOnNhd h univ) (x₀s : ℝ) {α : EuclideanSpace ℝ (Fin m) → ℝ} (hα : ContDiff ℝ ∞ α) :
    (∀ y, Δ (fun y => (∫ t in x₀s..y 0, h ((ckSpaceEquiv m).symm (t, (ckSpaceEquiv m y).2))) +
        α (spatialPartCLM m y)) y = 0) ↔
      ∀ x, Δ α x = -fderiv ℝ h ((ckSpaceEquiv m).symm (x₀s, euclideanSpaceEquiv m x))
        (EuclideanSpace.single 0 1) := by
  simp only [laplacian_timePotential hm hh x₀s hα]
  constructor
  · intro H x
    have h1 := H ((ckSpaceEquiv m).symm (0, euclideanSpaceEquiv m x))
    simp only [ContinuousLinearEquiv.apply_symm_apply, spatialPartCLM_apply,
      ContinuousLinearEquiv.symm_apply_apply] at h1
    linarith
  · intro H y
    rw [H, spatialPartCLM_apply, ContinuousLinearEquiv.apply_symm_apply]
    ring

/-- `∫_{x₀*}^{x₀} Δₘh(t, ·)(x) dt = ∂₀h(x₀*, x) − ∂₀h(x₀, x)` for `h` harmonic on `ℝ^{m+1}`, `m ≥ 1`:
`Δₘh(t, ·) = −∂₀²h(t, ·)` (`laplacian_eq_fderiv_fderiv_add_laplacian_slice`). -/
theorem integral_laplacian_slice (hm : 1 ≤ m) {h : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hh : HarmonicOnNhd h univ) (x₀s : ℝ) (y : EuclideanSpace ℝ (Fin (m + 1))) :
    ∫ t in x₀s..y 0, Δ (fun x => h ((ckSpaceEquiv m).symm (t, euclideanSpaceEquiv m x)))
        (spatialPartCLM m y) =
      fderiv ℝ h ((ckSpaceEquiv m).symm (x₀s, (ckSpaceEquiv m y).2)) (EuclideanSpace.single 0 1) -
        fderiv ℝ h y (EuclideanSpace.single 0 1) := by
  have hs : ContDiff ℝ ∞ h := contDiff_of_harmonicOnNhd_univ hm hh
  set e₀ : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single 0 1
  set z : ℝ → EuclideanSpace ℝ (Fin (m + 1)) := fun t => (ckSpaceEquiv m).symm (t, (ckSpaceEquiv m y).2)
  have hz0 : ∀ t, z t 0 = t := fun t => by simp [z, ckSpaceEquiv_symm_apply]
  have hzP : ∀ t, spatialPartCLM m (z t) = spatialPartCLM m y := fun t => by
    simp [z, spatialPartCLM_apply]
  have hzx : ∀ t, (ckSpaceEquiv m).symm (t, euclideanSpaceEquiv m (spatialPartCLM m y)) = z t :=
    fun t => by simp [z, spatialPartCLM_apply]
  -- the integrand is `−∂₀²h(t, x)`
  have hint : ∀ t, Δ (fun x => h ((ckSpaceEquiv m).symm (t, euclideanSpaceEquiv m x)))
      (spatialPartCLM m y) = -fderiv ℝ (fderiv ℝ h) (z t) e₀ e₀ := fun t => by
    have h1 := laplacian_eq_fderiv_fderiv_add_laplacian_slice (hs.of_le (by norm_cast)) (z t)
    rw [(hh (z t) (mem_univ _)).2.self_of_nhds, hz0, hzP] at h1
    simp only [Pi.zero_apply] at h1
    linarith
  -- `t ↦ ∂₀h(t, x)` has derivative `∂₀²h(t, x)`
  have hline : ∀ t, HasDerivAt z e₀ t := fun t => by
    have h1 : HasDerivAt (fun t : ℝ => (t, (ckSpaceEquiv m y).2)) ((1 : ℝ), (0 : EuclideanPoint m)) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t _)
    have h2 := (ckSpaceEquiv m).symm.hasFDerivAt.comp_hasDerivAt t h1
    rwa [ContinuousLinearEquiv.coe_coe, show (ckSpaceEquiv m).symm ((1 : ℝ), (0 : EuclideanPoint m)) =
      e₀ by rw [ContinuousLinearEquiv.symm_apply_eq, ckSpaceEquiv_single_zero]] at h2
  have hdd : Differentiable ℝ (fderiv ℝ h) := (hs.fderiv_right (m := 1) (by simp)).differentiable
    (by simp)
  have hD : ∀ t, HasDerivAt (fun t => fderiv ℝ h (z t) e₀) (fderiv ℝ (fderiv ℝ h) (z t) e₀ e₀) t :=
    fun t => by
      have h1 := ((hdd (z t)).hasFDerivAt.comp_hasDerivAt t (hline t))
      exact h1.clm_apply (hasDerivAt_const t e₀) |>.congr_deriv (by simp)
  have hcont : Continuous fun t => fderiv ℝ (fderiv ℝ h) (z t) e₀ e₀ :=
    (((hs.fderiv_right (m := 1) (by simp)).fderiv_right (m := 0) (by simp)).continuous.comp
      (continuous_iff_continuousAt.2 fun t => (hline t).continuousAt)).clm_apply continuous_const
      |>.clm_apply continuous_const
  rw [intervalIntegral.integral_congr (g := fun t => -fderiv ℝ (fderiv ℝ h) (z t) e₀ e₀)
    fun t _ => hint t, intervalIntegral.integral_neg,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hD t) (hcont.intervalIntegrable _ _)]
  have hzy : z (y 0) = y := by
    apply (ckSpaceEquiv m).injective
    simp [z]
  rw [hzy]
  ring

/-- **[BDDeSS12, (8), p. 6]**, corrected, `m ≥ 2`: for `h` harmonic on `ℝ^{m+1}` and `α` smooth on
`ℝᵐ`, `h₀(x₀, x) = ∫_{x₀*}^{x₀} h(t, x) dt + α(x)` has
`Δh₀ = ∂_{x₀}h − ∫_{x₀*}^{x₀} ∂ₓ²h(t, x) dt − ∂ₓ²α`, `∂ₓ² = −Δₘ`. -/
theorem laplacian_timePotential_eq (hm : 2 ≤ m) {h : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hh : HarmonicOnNhd h univ) (x₀s : ℝ) {α : EuclideanSpace ℝ (Fin m) → ℝ} (hα : ContDiff ℝ ∞ α)
    (y : EuclideanSpace ℝ (Fin (m + 1))) :
    Δ (fun y => (∫ t in x₀s..y 0, h ((ckSpaceEquiv m).symm (t, (ckSpaceEquiv m y).2))) +
        α (spatialPartCLM m y)) y =
      fderiv ℝ h y (EuclideanSpace.single 0 1) +
        (∫ t in x₀s..y 0, Δ (fun x => h ((ckSpaceEquiv m).symm (t, euclideanSpaceEquiv m x)))
          (spatialPartCLM m y)) + Δ α (spatialPartCLM m y) := by
  rw [laplacian_timePotential hm hh x₀s hα, integral_laplacian_slice (by omega) hh x₀s y]
  ring

/-- **[BDDeSS12, (8), p. 6]**, as printed: `Δh₀ = ∂_{x₀}h₀ − ∫ ∂ₓ²h(t, x) dt − ∂ₓ²α` fails: for
`h = x₀`, `x₀* = 0` and `α = 0` the potential is `h₀ = x₀²/2`, `Δh₀ = 1`, while the printed right side
is `∂_{x₀}h₀ = x₀`, `0` at the origin; the printed `∂_{x₀}h₀` stands for `∂_{x₀}h = ∂²_{x₀}h₀`. -/
theorem laplacian_timePotential_eq_printed (hm : 2 ≤ m) :
    ¬ ∀ (h : EuclideanSpace ℝ (Fin (m + 1)) → ℝ), HarmonicOnNhd h univ → ∀ (x₀s : ℝ)
      (α : EuclideanSpace ℝ (Fin m) → ℝ), ContDiff ℝ ∞ α → ∀ y,
        Δ (fun y => (∫ t in x₀s..y 0, h ((ckSpaceEquiv m).symm (t, (ckSpaceEquiv m y).2))) +
            α (spatialPartCLM m y)) y =
          fderiv ℝ (fun y => (∫ t in x₀s..y 0, h ((ckSpaceEquiv m).symm (t, (ckSpaceEquiv m y).2))) +
              α (spatialPartCLM m y)) y (EuclideanSpace.single 0 1) +
            (∫ t in x₀s..y 0, Δ (fun x => h ((ckSpaceEquiv m).symm (t, euclideanSpaceEquiv m x)))
              (spatialPartCLM m y)) + Δ α (spatialPartCLM m y) := by
  intro H
  set h : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun y => y 0 with hdef
  have hL : h = fun y => inner ℝ (EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)) y := by
    funext y; simp [hdef, EuclideanSpace.inner_single_left]
  have hhH : HarmonicOnNhd h univ := fun y _ => by
    refine ⟨by rw [hL]; exact (innerSL ℝ _).contDiff.contDiffAt, Filter.Eventually.of_forall
      fun z => ?_⟩
    have := laplacian_inner_pow (EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)) 1 z
    simp only [pow_one, Nat.cast_one, Nat.sub_self, Nat.cast_zero, mul_zero, zero_mul] at this
    rw [hL, this]; rfl
  have h1 := H h hhH 0 (fun _ => 0) contDiff_const 0
  have hcorr := laplacian_timePotential_eq hm hhH 0 (α := fun _ => 0) contDiff_const 0
  -- the potential is `x₀²/2`
  have hpot : (fun y : EuclideanSpace ℝ (Fin (m + 1)) =>
      (∫ t in (0 : ℝ)..y 0, h ((ckSpaceEquiv m).symm (t, (ckSpaceEquiv m y).2))) +
        (fun _ : EuclideanSpace ℝ (Fin m) => (0 : ℝ)) (spatialPartCLM m y)) =
      fun y => (1 / 2 : ℝ) * inner ℝ (EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)) y ^ 2 := by
    funext y
    simp [hdef, ckSpaceEquiv_symm_apply, integral_id, EuclideanSpace.inner_single_left]
    ring
  have hd0 : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin (m + 1)) => (1 / 2 : ℝ) *
      inner ℝ (EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)) y ^ 2) 0 = 0 := by
    have := ((hasFDerivAt_inner_pow (EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)) 2 0).const_mul
      (1 / 2 : ℝ)).fderiv
    rw [this]
    simp
  rw [hpot, hd0, ← hpot, hcorr] at h1
  simp only [hdef] at h1
  have hfd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin (m + 1)) => y 0)
      (innerSL ℝ (EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ))) 0 := by
    have := (innerSL ℝ (EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ))).hasFDerivAt (x := 0)
    convert this using 1
    funext y; simp [EuclideanSpace.inner_single_left]
  rw [hfd.fderiv] at h1
  simp at h1

end CliffordAnalysis
