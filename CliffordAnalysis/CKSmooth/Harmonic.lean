/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Harmonic.UniqueContinuation
public import CliffordAnalysis.Axial.FueterSceLocal
public import CliffordAnalysis.Axial.RealizationIntertwining
public import CliffordAnalysis.CK.Extension
public import CliffordAnalysis.CK.LinearEquivalence

/-!
# Monogenic functions of `(x₀, x)` are harmonic; uniqueness of CK extensions

The smooth CK model (`Axial/Basic.lean`) works on `ℝ × ℝⁿ` with `∂₀ + D`.  Read on mathlib's
`EuclideanSpace ℝ (Fin (n + 1))` through `y ↦ (y₀, (y_{j+1})ⱼ)` (`ckSpaceEquiv`), the coordinates
of a smooth function with `(∂₀ + D) F = 0` on an open set are harmonic there
(`harmonicOnNhd_ckCoordinatesL2`).

## The argument

In coordinates `(∂₀ + D) F = ∂₀G + ∑ⱼ Mⱼ ∂ⱼG`, with `G` the coordinates of `F` and `Mⱼ` left
multiplication by `eⱼ` (`euclideanCliffordCoordinateEquiv_smoothCKDirac`).  Differentiating the
identity `∂₀G + ∑ⱼ Mⱼ ∂ⱼG = 0` along `∂₀` and along each `∂ₖ` and combining with the conjugate
operator `∂₀ − ∑ₖ Mₖ ∂ₖ`, the mixed terms cancel by the symmetry of second derivatives and
`MⱼMₖ + MₖMⱼ = −2δⱼₖ`, leaving `∂₀²G + ∑ₖ ∂ₖ²G = 0`.

So harmonic unique continuation applies: a solution vanishing on a piece of `{x₀ = 0}` vanishes
(`eqOn_zero_of_smoothCKMonogenicOnNhd`), two solutions agreeing near a point agree
(`eqOn_of_smoothCKMonogenicOnNhd_of_eventuallyEq`), and the CK extension is the unique smooth
solution with its data (`eqOn_ckRealize_ckExtension`) [DSS92, II.0.2.4, Remark (2), p. 152].
The source derives this uniqueness from real analyticity; here it is harmonic unique continuation
from a hyperplane.  With the convergence of harmonic
functions and their derivatives, Weierstrass' theorem holds in this model
(`smoothCKMonogenicOnNhd_of_tendstoLocallyUniformlyOn`,
`tendstoLocallyUniformlyOn_iteratedDirDeriv_smoothCKMonogenicOnNhd`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Metric InnerProductSpace Laplacian
open scoped ContDiff

namespace CliffordAnalysis

variable {n : ℕ}

/-! ## `ℝ^{n+1}` as `ℝ × ℝⁿ` -/

/-- `ℝ^{n+1}`, mathlib's Euclidean space, as `ℝ × ℝⁿ`: `y ↦ (y₀, (y_{j+1})ⱼ)`. -/
def ckSpaceEquiv (n : ℕ) : EuclideanSpace ℝ (Fin (n + 1)) ≃L[ℝ] ℝ × EuclideanPoint n :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun y => (y 0, fun j => y j.succ)
      invFun := fun p => WithLp.toLp 2 (Fin.cons p.1 p.2 : Fin (n + 1) → ℝ)
      map_add' := fun y z => by ext <;> simp
      map_smul' := fun c y => by ext <;> simp
      left_inv := fun y => by
        ext i
        refine Fin.cases ?_ (fun j => ?_) i <;> simp
      right_inv := fun p => by ext <;> simp }

@[simp]
theorem ckSpaceEquiv_apply (y : EuclideanSpace ℝ (Fin (n + 1))) :
    ckSpaceEquiv n y = (y 0, fun j => y j.succ) :=
  rfl

theorem ckSpaceEquiv_single_zero :
    ckSpaceEquiv n (EuclideanSpace.single 0 1) = ((1 : ℝ), (0 : EuclideanPoint n)) := by
  ext j
  · simp
  · simp [Fin.succ_ne_zero]

theorem ckSpaceEquiv_single_succ (j : Fin n) :
    ckSpaceEquiv n (EuclideanSpace.single j.succ 1) = ((0 : ℝ), standardBasisVector j) := by
  ext k
  · simp [(Fin.succ_ne_zero j).symm]
  · by_cases hk : k = j
    · subst hk; simp [standardBasisVector]
    · simp [standardBasisVector, hk, Fin.succ_inj]

/-! ## `∂₀ + D` in coordinates -/

/-- `D` in coordinates at a point where the coordinates are differentiable:
`D g(x) = ∑ᵢ Mᵢ ∂ᵢ g(x)`. -/
theorem euclideanCliffordCoordinateEquiv_smoothDirac_eq_sum_fderiv
    {g : EuclideanPoint n → EuclideanCliffordAlgebra n} {x : EuclideanPoint n}
    (hg : DifferentiableAt ℝ (cliffordCoordinates g) x) :
    euclideanCliffordCoordinateEquiv n (smoothDirac g x) =
      ∑ i, cliffordCoordinateMulι i (fderiv ℝ (cliffordCoordinates g) x (standardBasisVector i)) := by
  simp only [smoothDirac, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← cliffordCoordinates_smoothPartial_apply i g x hg, cliffordCoordinates_apply]
  simp [cliffordCoordinateMulι, smul_eq_mul]

/-- **`∂₀ + D` in coordinates**: at a point where the coordinates `G` of `F` are differentiable,
`(∂₀ + D) F = ∂₀G + ∑ⱼ Mⱼ ∂ⱼG`, the partials read as `DG(p)(1, 0)` and `DG(p)(0, eⱼ)`. -/
theorem euclideanCliffordCoordinateEquiv_smoothCKDirac
    {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} {p : ℝ × EuclideanPoint n}
    (hG : DifferentiableAt ℝ (ckCoordinates F) p) :
    euclideanCliffordCoordinateEquiv n (smoothCKDirac F p) =
      fderiv ℝ (ckCoordinates F) p ((1 : ℝ), (0 : EuclideanPoint n)) +
        ∑ j, cliffordCoordinateMulι j
          (fderiv ℝ (ckCoordinates F) p ((0 : ℝ), standardBasisVector j)) := by
  rw [smoothCKDirac, map_add]
  congr 1
  · -- the time derivative
    have hG' : HasFDerivAt (ckCoordinates F) (fderiv ℝ (ckCoordinates F) p) (p.1, p.2) :=
      hG.hasFDerivAt
    have hl : HasDerivAt (fun t : ℝ => (t, p.2)) ((1 : ℝ), (0 : EuclideanPoint n)) p.1 :=
      (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
    have hc := hG'.comp_hasDerivAt p.1 hl
    rw [smoothCKTimeDerivative, LinearEquiv.apply_symm_apply]
    funext s
    exact (hasDerivAt_pi.1 hc s).deriv
  · -- the spatial Dirac operator
    have hG' : HasFDerivAt (ckCoordinates F) (fderiv ℝ (ckCoordinates F) p) (p.1, p.2) :=
      hG.hasFDerivAt
    have hr : HasFDerivAt (fun x : EuclideanPoint n => (p.1, x))
        (ContinuousLinearMap.inr ℝ ℝ (EuclideanPoint n)) p.2 := hasFDerivAt_prodMk_right p.1 p.2
    have hc := hG'.comp p.2 hr
    have hd : DifferentiableAt ℝ (cliffordCoordinates fun x => F (p.1, x)) p.2 :=
      hc.differentiableAt
    rw [smoothCKSpatialDirac, euclideanCliffordCoordinateEquiv_smoothDirac_eq_sum_fderiv hd]
    refine Finset.sum_congr rfl fun j _ => ?_
    have : fderiv ℝ (cliffordCoordinates fun x => F (p.1, x)) p.2 =
        (fderiv ℝ (ckCoordinates F) p).comp (ContinuousLinearMap.inr ℝ ℝ (EuclideanPoint n)) :=
      hc.fderiv
    rw [this]
    rfl

/-! ## The Laplacian -/

/-- `MⱼMₖ + MₖMⱼ = −2δⱼₖ` for left multiplication by the generators, in coordinates. -/
theorem cliffordCoordinateMulι_add_swap (j k : Fin n) (c : EuclideanCliffordCoordinates n) :
    cliffordCoordinateMulι j (cliffordCoordinateMulι k c) +
        cliffordCoordinateMulι k (cliffordCoordinateMulι j c) =
      if j = k then (-2 : ℝ) • c else 0 := by
  have hmul : ∀ i (c : EuclideanCliffordCoordinates n), cliffordCoordinateMulι i c =
      euclideanCliffordCoordinateEquiv n (CliffordAlgebra.ι (euclideanQuadraticForm n)
        (standardBasisVector i) * (euclideanCliffordCoordinateEquiv n).symm c) := fun i c => by
    simp [cliffordCoordinateMulι]
  simp only [hmul, LinearEquiv.symm_apply_apply, ← map_add, ← mul_assoc, ← add_mul]
  split_ifs with hjk
  · subst hjk
    have h := (standardCliffordFrame n).gen_sq j
    simp only [standardCliffordFrame_vec] at h
    rw [h, show (-1 + -1 : EuclideanCliffordAlgebra n) =
        algebraMap ℝ (EuclideanCliffordAlgebra n) (-2) by rw [map_neg, map_ofNat]; norm_num,
      ← Algebra.smul_def, map_smul, LinearEquiv.apply_symm_apply]
  · have h := (standardCliffordFrame n).gen_anticommute hjk
    simp only [standardCliffordFrame_vec] at h
    rw [h, zero_mul, map_zero]

/-- The double sum `∑ₖ ∑ⱼ MₖMⱼ Cₖⱼ` against a symmetric `C` is `−∑ₖ Cₖₖ`. -/
theorem sum_sum_cliffordCoordinateMulι_of_symm (C : Fin n → Fin n → EuclideanCliffordCoordinates n)
    (hC : ∀ j k, C j k = C k j) :
    ∑ k, ∑ j, cliffordCoordinateMulι k (cliffordCoordinateMulι j (C k j)) = -∑ k, C k k := by
  set T := ∑ k, ∑ j, cliffordCoordinateMulι k (cliffordCoordinateMulι j (C k j))
  have hT : T = ∑ k, ∑ j, cliffordCoordinateMulι j (cliffordCoordinateMulι k (C k j)) := by
    simp only [T]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hC]
  have h2 : T + T = (-2 : ℝ) • ∑ k, C k k := by
    conv_lhs => arg 2; rw [hT]
    simp only [T, ← Finset.sum_add_distrib, cliffordCoordinateMulι_add_swap, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_ite_eq]
    simp
  have : (2 : ℝ) • T = (2 : ℝ) • -∑ k, C k k := by
    rw [two_smul, h2, smul_neg, neg_smul]
  exact smul_right_injective _ two_ne_zero this

/-- The combination of the differentiated monogenicity identities: with
`S(d₀, d₀) + ∑ⱼ Mⱼ S(d₀, dⱼ) = 0` and `S(dₖ, d₀) + ∑ⱼ Mⱼ S(dₖ, dⱼ) = 0` for a symmetric `S`,
`S(d₀, d₀) + ∑ₖ S(dₖ, dₖ) = 0`. -/
theorem ck_laplacian_eq_zero_of_symm {A : EuclideanCliffordCoordinates n}
    {B : Fin n → EuclideanCliffordCoordinates n} {C : Fin n → Fin n → EuclideanCliffordCoordinates n}
    (hC : ∀ j k, C j k = C k j) (h0 : A + ∑ j, cliffordCoordinateMulι j (B j) = 0)
    (hk : ∀ k, B k + ∑ j, cliffordCoordinateMulι j (C k j) = 0) :
    A + ∑ k, C k k = 0 := by
  have h1 : ∑ k, cliffordCoordinateMulι k (B k + ∑ j, cliffordCoordinateMulι j (C k j)) = 0 := by
    simp [hk]
  simp only [map_add, map_sum, Finset.sum_add_distrib,
    sum_sum_cliffordCoordinateMulι_of_symm C hC] at h1
  calc A + ∑ k, C k k = (A + ∑ j, cliffordCoordinateMulι j (B j)) -
      (∑ k, cliffordCoordinateMulι k (B k) + -∑ k, C k k) := by abel
    _ = 0 := by rw [h0, h1, sub_zero]

/-- The Laplacian of `G ∘ ckSpaceEquiv` in the coordinates of `ℝ × ℝⁿ`: `∂₀²G + ∑ⱼ ∂ⱼ²G`. -/
theorem laplacian_comp_ckSpaceEquiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : ℝ × EuclideanPoint n → E) (y : EuclideanSpace ℝ (Fin (n + 1))) :
    Δ (G ∘ ckSpaceEquiv n) y =
      fderiv ℝ (fderiv ℝ G) (ckSpaceEquiv n y) ((1 : ℝ), (0 : EuclideanPoint n))
          ((1 : ℝ), (0 : EuclideanPoint n)) +
        ∑ j, fderiv ℝ (fderiv ℝ G) (ckSpaceEquiv n y) ((0 : ℝ), standardBasisVector j)
          ((0 : ℝ), standardBasisVector j) := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis (G ∘ ckSpaceEquiv n)
    (EuclideanSpace.basisFun (Fin (n + 1)) ℝ)]
  have h := (ckSpaceEquiv n).iteratedFDerivWithin_comp_right G uniqueDiffOn_univ
    (Set.mem_univ (ckSpaceEquiv n y)) 2
  simp only [Set.preimage_univ, iteratedFDerivWithin_univ] at h
  simp only [h, ContinuousMultilinearMap.compContinuousLinearMap_apply]
  rw [Fin.sum_univ_succ]
  have hv : ∀ i : Fin (n + 1), (fun k : Fin 2 => (ckSpaceEquiv n : _ →L[ℝ] _)
      (![EuclideanSpace.basisFun (Fin (n + 1)) ℝ i, EuclideanSpace.basisFun (Fin (n + 1)) ℝ i] k)) =
      ![ckSpaceEquiv n (EuclideanSpace.single i 1), ckSpaceEquiv n (EuclideanSpace.single i 1)] := by
    intro i
    funext k
    fin_cases k <;> simp [EuclideanSpace.basisFun_apply]
  simp only [hv, iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    ckSpaceEquiv_single_zero, ckSpaceEquiv_single_succ]

/-- **The differentiated monogenicity identity**: if the coordinates `G` of `F` are smooth and
`(∂₀ + D) F = 0` on an open `Ω`, then at `p ∈ Ω`, for every direction `w`,
`D²G(p)(w, d₀) + ∑ⱼ Mⱼ D²G(p)(w, dⱼ) = 0`. -/
theorem fderiv_fderiv_ckCoordinates_identity {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    {Ω : Set (ℝ × EuclideanPoint n)} (hΩ : IsOpen Ω) (hsm : ContDiffOn ℝ ∞ (ckCoordinates F) Ω)
    (hD : Set.EqOn (smoothCKDirac F) 0 Ω) {p : ℝ × EuclideanPoint n} (hp : p ∈ Ω)
    (w : ℝ × EuclideanPoint n) :
    fderiv ℝ (fderiv ℝ (ckCoordinates F)) p w ((1 : ℝ), (0 : EuclideanPoint n)) +
      ∑ j, cliffordCoordinateMulι j
        (fderiv ℝ (fderiv ℝ (ckCoordinates F)) p w ((0 : ℝ), standardBasisVector j)) = 0 := by
  set G := ckCoordinates F
  set d₀ : ℝ × EuclideanPoint n := ((1 : ℝ), (0 : EuclideanPoint n))
  set d : Fin n → ℝ × EuclideanPoint n := fun j => ((0 : ℝ), standardBasisVector j)
  have hΦ : ∀ q ∈ Ω, fderiv ℝ G q d₀ + ∑ j, cliffordCoordinateMulι j (fderiv ℝ G q (d j)) = 0 :=
    fun q hq => by
      rw [← euclideanCliffordCoordinateEquiv_smoothCKDirac
        ((hsm.contDiffAt (hΩ.mem_nhds hq)).differentiableAt (by simp)), hD hq, Pi.zero_apply,
        map_zero]
  have hG : ContDiffAt ℝ ∞ G p := hsm.contDiffAt (hΩ.mem_nhds hp)
  have hS : HasFDerivAt (fderiv ℝ G) (fderiv ℝ (fderiv ℝ G) p) p :=
    ((hG.fderiv_right (m := 1) (by norm_cast)).differentiableAt (by simp)).hasFDerivAt
  have hap : ∀ v, HasFDerivAt (fun q => fderiv ℝ G q v)
      ((ContinuousLinearMap.apply ℝ (EuclideanCliffordCoordinates n) v).comp
        (fderiv ℝ (fderiv ℝ G) p)) p := fun v =>
    (ContinuousLinearMap.apply ℝ (EuclideanCliffordCoordinates n) v).hasFDerivAt.comp p hS
  have hsum := (hap d₀).add (HasFDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) =>
    (cliffordCoordinateMulι j).hasFDerivAt.comp p (hap (d j)))
  have hzero : HasFDerivAt (fun q => fderiv ℝ G q d₀ +
      ∑ j, cliffordCoordinateMulι j (fderiv ℝ G q (d j))) (0 : _ →L[ℝ] _) p :=
    (hasFDerivAt_const (0 : EuclideanCliffordCoordinates n) p).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hΩ.mem_nhds hp) hΦ)
  have h := congrArg (fun L : (ℝ × EuclideanPoint n) →L[ℝ] EuclideanCliffordCoordinates n => L w)
    (hsum.unique hzero)
  simpa using h

/-- **Monogenic functions of `(x₀, x)` are harmonic**: if `F` is smooth with `(∂₀ + D) F = 0` on an
open `Ω ⊆ ℝ × ℝⁿ`, its coordinates, read on mathlib's `ℝ^{n+1}`, are harmonic on the copy of `Ω`. -/
theorem harmonicOnNhd_ckCoordinates_comp {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    {Ω : Set (ℝ × EuclideanPoint n)} (hΩ : IsOpen Ω) (hF : SmoothCKMonogenicOnNhd F Ω) :
    HarmonicOnNhd (ckCoordinates F ∘ ckSpaceEquiv n) (ckSpaceEquiv n ⁻¹' Ω) := by
  obtain ⟨hsm, hD⟩ := (smoothCKMonogenicOnNhd_iff_of_isOpen hΩ).1 hF
  have hΩ' : IsOpen (ckSpaceEquiv n ⁻¹' Ω) := hΩ.preimage (ckSpaceEquiv n).continuous
  intro y hy
  refine ⟨((hsm.contDiffAt (hΩ.mem_nhds hy)).comp y
    (ckSpaceEquiv n).contDiff.contDiffAt).of_le (by norm_cast), ?_⟩
  filter_upwards [hΩ'.mem_nhds hy] with z hz
  rw [laplacian_comp_ckSpaceEquiv, Pi.zero_apply]
  have hsymm := (hsm.contDiffAt (hΩ.mem_nhds hz)).isSymmSndFDerivAt (by simp)
  refine ck_laplacian_eq_zero_of_symm
    (C := fun k j => fderiv ℝ (fderiv ℝ (ckCoordinates F)) (ckSpaceEquiv n z)
      ((0 : ℝ), standardBasisVector k) ((0 : ℝ), standardBasisVector j))
    (fun j k => hsymm _ _) (fderiv_fderiv_ckCoordinates_identity hΩ hsm hD hz _) fun k => ?_
  rw [hsymm]
  exact fderiv_fderiv_ckCoordinates_identity hΩ hsm hD hz _

/-! ## Uniqueness -/

/-- **A monogenic function of `(x₀, x)` vanishing on a piece of `{x₀ = 0}` vanishes**, `n ≥ 1`:
`F` smooth with `(∂₀ + D) F = 0` on a connected open `Ω`, zero on `W ∩ {x₀ = 0}` for an open
`W ⊆ Ω` meeting `{x₀ = 0}`, is zero on `Ω`.  On the piece the spatial derivatives vanish, so
`∂₀F = −DF` does too; the harmonic coordinates have zero Cauchy data. -/
theorem eqOn_zero_of_smoothCKMonogenicOnNhd (hn : 1 ≤ n)
    {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω W : Set (ℝ × EuclideanPoint n)}
    (hΩ : IsOpen Ω) (hΩc : IsPreconnected Ω) (hF : SmoothCKMonogenicOnNhd F Ω) (hW : IsOpen W)
    (hWΩ : W ⊆ Ω) {p₀ : ℝ × EuclideanPoint n} (hp₀W : p₀ ∈ W) (hp₀ : p₀.1 = 0)
    (h0 : ∀ p ∈ W, p.1 = 0 → F p = 0) : Set.EqOn F 0 Ω := by
  obtain ⟨hsm, hD⟩ := (smoothCKMonogenicOnNhd_iff_of_isOpen hΩ).1 hF
  set φ := ckSpaceEquiv n
  set G := ckCoordinates F
  set v : EuclideanSpace ℝ (Fin (n + 1)) := EuclideanSpace.single 0 1
  have hinner : ∀ y, inner ℝ v y = (φ y).1 := fun y => by
    simp [v, φ, EuclideanSpace.inner_single_left]
  set y₀ := φ.symm p₀
  have hy₀ : inner ℝ v y₀ = 0 := by rw [hinner]; simpa [y₀] using hp₀
  obtain ⟨ε, hε, hεW⟩ := Metric.isOpen_iff.1 (hW.preimage φ.continuous) y₀ (by simpa [y₀] using hp₀W)
  have hΩ' : IsOpen (φ ⁻¹' Ω) := hΩ.preimage φ.continuous
  have hΩc' : IsPreconnected (φ ⁻¹' Ω) := φ.toHomeomorph.isPreconnected_preimage.2 hΩc
  have hB : ball y₀ ε ⊆ φ ⁻¹' Ω := fun y hy => hWΩ (hεW hy)
  have hH := harmonicOnNhd_ckCoordinates_comp hΩ hF
  -- the normal derivative vanishes on the piece
  have hnormal : ∀ y ∈ ball y₀ ε, inner ℝ v y = 0 → fderiv ℝ (G ∘ φ) y v = 0 := by
    intro y hy hyv
    set p := φ y
    have hpW : p ∈ W := hεW hy
    have hp0 : p.1 = 0 := by rw [← hinner]; exact hyv
    have hGd : DifferentiableAt ℝ G p :=
      (hsm.contDiffAt (hΩ.mem_nhds (hWΩ hpW))).differentiableAt (by simp)
    have htan : ∀ j, fderiv ℝ G p ((0 : ℝ), standardBasisVector j) = 0 := by
      intro j
      set w : ℝ × EuclideanPoint n := ((0 : ℝ), standardBasisVector j)
      have hl : HasDerivAt (fun t : ℝ => p + t • w) w 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add p
      have hG' : HasFDerivAt G (fderiv ℝ G p) (p + (0 : ℝ) • w) := by simpa using hGd.hasFDerivAt
      have hc := hG'.comp_hasDerivAt (0 : ℝ) hl
      have hev : (G ∘ fun t : ℝ => p + t • w) =ᶠ[𝓝 0] fun _ => 0 := by
        have hmem : ∀ᶠ t in 𝓝 (0 : ℝ), p + t • w ∈ W :=
          (by fun_prop : Continuous fun t : ℝ => p + t • w).continuousAt.preimage_mem_nhds
            (by simpa using hW.mem_nhds hpW)
        filter_upwards [hmem] with t ht
        simp only [Function.comp_apply, G, ckCoordinates]
        rw [h0 _ ht (by simp [w, hp0]), map_zero]
      exact hc.unique ((hasDerivAt_const (0 : ℝ) (0 : EuclideanCliffordCoordinates n)).congr_of_eventuallyEq hev)
    have hid := euclideanCliffordCoordinateEquiv_smoothCKDirac hGd
    rw [hD (hWΩ hpW), Pi.zero_apply, map_zero] at hid
    simp only [G] at htan
    simp only [htan, map_zero, Finset.sum_const_zero, add_zero] at hid
    have hcomp : fderiv ℝ (G ∘ φ) y = (fderiv ℝ G p).comp (φ : _ →L[ℝ] _) :=
      φ.comp_right_fderiv
    rw [hcomp, ContinuousLinearMap.comp_apply]
    simp only [v, ContinuousLinearEquiv.coe_coe, φ, ckSpaceEquiv_single_zero]
    exact hid.symm
  intro p hp
  have hs : ∀ s, (G ∘ φ) (φ.symm p) s = 0 := fun s => by
    set pr := (ContinuousLinearMap.proj s : (Finset (Fin n) → ℝ) →L[ℝ] ℝ)
    refine eqOn_zero_of_hyperplane (by omega) (v := v) (by simp [v]) hy₀ hΩ' hΩc'
      (hH.comp_CLM pr) hε hB (fun y hy hyv => ?_) (fun y hy hyv => ?_)
      (show φ.symm p ∈ φ ⁻¹' Ω by simpa using hp)
    · simp only [Function.comp_apply, ckCoordinates, pr, ContinuousLinearMap.proj_apply]
      rw [h0 _ (hεW hy) (by rw [← hinner]; exact hyv), map_zero, Pi.zero_apply]
    · have hd : DifferentiableAt ℝ (G ∘ φ) y := (hH y (hB hy)).1.differentiableAt (by norm_num)
      have := (pr.hasFDerivAt.comp y hd.hasFDerivAt).fderiv
      change fderiv ℝ (pr ∘ (G ∘ φ)) y v = 0
      rw [this, ContinuousLinearMap.comp_apply, hnormal y hy hyv, map_zero]
  have hGp : G p = 0 := by
    funext s
    simpa [φ] using hs s
  have := congrArg (euclideanCliffordCoordinateEquiv n).symm hGp
  simpa [G, ckCoordinates] using this

/-- Differences of monogenic functions of `(x₀, x)` on an open set are monogenic. -/
theorem SmoothCKMonogenicOnNhd.sub {F₁ F₂ : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    {Ω : Set (ℝ × EuclideanPoint n)} (hΩ : IsOpen Ω) (h₁ : SmoothCKMonogenicOnNhd F₁ Ω)
    (h₂ : SmoothCKMonogenicOnNhd F₂ Ω) : SmoothCKMonogenicOnNhd (fun p => F₁ p - F₂ p) Ω := by
  obtain ⟨hs₁, hD₁⟩ := (smoothCKMonogenicOnNhd_iff_of_isOpen hΩ).1 h₁
  obtain ⟨hs₂, hD₂⟩ := (smoothCKMonogenicOnNhd_iff_of_isOpen hΩ).1 h₂
  have hc : ckCoordinates (fun p => F₁ p - F₂ p) = ckCoordinates F₁ - ckCoordinates F₂ := by
    funext p; simp [ckCoordinates]
  refine (smoothCKMonogenicOnNhd_iff_of_isOpen hΩ).2 ⟨by rw [hc]; exact hs₁.sub hs₂, fun p hp => ?_⟩
  have hd₁ : DifferentiableAt ℝ (ckCoordinates F₁) p :=
    (hs₁.contDiffAt (hΩ.mem_nhds hp)).differentiableAt (by simp)
  have hd₂ : DifferentiableAt ℝ (ckCoordinates F₂) p :=
    (hs₂.contDiffAt (hΩ.mem_nhds hp)).differentiableAt (by simp)
  have hd : DifferentiableAt ℝ (ckCoordinates fun p => F₁ p - F₂ p) p := by
    rw [hc]; exact hd₁.sub hd₂
  apply (euclideanCliffordCoordinateEquiv n).injective
  have e₁ := euclideanCliffordCoordinateEquiv_smoothCKDirac hd₁
  have e₂ := euclideanCliffordCoordinateEquiv_smoothCKDirac hd₂
  rw [hD₁ hp, Pi.zero_apply, map_zero] at e₁
  rw [hD₂ hp, Pi.zero_apply, map_zero] at e₂
  rw [euclideanCliffordCoordinateEquiv_smoothCKDirac hd, hc, fderiv_sub hd₁ hd₂, Pi.zero_apply,
    map_zero]
  simp only [sub_apply, map_sub, Finset.sum_sub_distrib]
  rw [sub_add_sub_comm, ← e₁, ← e₂, sub_self]

/-- The zero function solves `(∂₀ + D) F = 0`. -/
theorem smoothCKMonogenicOnNhd_zero {Ω : Set (ℝ × EuclideanPoint n)} :
    SmoothCKMonogenicOnNhd (fun _ => (0 : EuclideanCliffordAlgebra n)) Ω := by
  have hc : ckCoordinates (fun _ : ℝ × EuclideanPoint n => (0 : EuclideanCliffordAlgebra n)) = 0 := by
    funext p; simp [ckCoordinates]
  intro p _
  refine ⟨by rw [hc]; exact contDiffAt_const, ?_⟩
  apply (euclideanCliffordCoordinateEquiv n).injective
  rw [euclideanCliffordCoordinateEquiv_smoothCKDirac (by rw [hc]; exact differentiableAt_const _),
    hc]
  simp

/-- Solutions of `(∂₀ + D) F = 0` on an open set are closed under addition. -/
theorem SmoothCKMonogenicOnNhd.add {F₁ F₂ : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    {Ω : Set (ℝ × EuclideanPoint n)} (hΩ : IsOpen Ω) (h₁ : SmoothCKMonogenicOnNhd F₁ Ω)
    (h₂ : SmoothCKMonogenicOnNhd F₂ Ω) : SmoothCKMonogenicOnNhd (fun p => F₁ p + F₂ p) Ω := by
  have h := h₁.sub hΩ ((smoothCKMonogenicOnNhd_zero (Ω := Ω)).sub hΩ h₂)
  simpa only [zero_sub, sub_neg_eq_add] using h

/-- Solutions of `(∂₀ + D) F = 0` on an open set are closed under finite sums. -/
theorem smoothCKMonogenicOnNhd_finset_sum {ι : Type*} (t : Finset ι)
    {F : ι → ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (ℝ × EuclideanPoint n)}
    (hΩ : IsOpen Ω) (hF : ∀ i ∈ t, SmoothCKMonogenicOnNhd (F i) Ω) :
    SmoothCKMonogenicOnNhd (fun p => ∑ i ∈ t, F i p) Ω := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using smoothCKMonogenicOnNhd_zero
  | insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hF i (Finset.mem_insert_self i t)).add hΩ
      (ih fun j hj => hF j (Finset.mem_insert_of_mem hj))

/-- **Uniqueness for monogenic functions of `(x₀, x)`**, `n ≥ 1`: two smooth functions with
`(∂₀ + D) F = 0` on a connected open `Ω` that agree on `W ∩ {x₀ = 0}`, `W ⊆ Ω` open and meeting
`{x₀ = 0}`, agree on `Ω`. -/
theorem eqOn_of_smoothCKMonogenicOnNhd (hn : 1 ≤ n)
    {F₁ F₂ : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω W : Set (ℝ × EuclideanPoint n)}
    (hΩ : IsOpen Ω) (hΩc : IsPreconnected Ω) (h₁ : SmoothCKMonogenicOnNhd F₁ Ω)
    (h₂ : SmoothCKMonogenicOnNhd F₂ Ω) (hW : IsOpen W) (hWΩ : W ⊆ Ω) {p₀ : ℝ × EuclideanPoint n}
    (hp₀W : p₀ ∈ W) (hp₀ : p₀.1 = 0) (h : ∀ p ∈ W, p.1 = 0 → F₁ p = F₂ p) : Set.EqOn F₁ F₂ Ω :=
  fun _ hp => sub_eq_zero.1 (eqOn_zero_of_smoothCKMonogenicOnNhd hn hΩ hΩc (h₁.sub hΩ h₂) hW hWΩ
    hp₀W hp₀ (fun q hq hq0 => sub_eq_zero.2 (h q hq hq0)) hp)

/-- **The identity theorem for monogenic functions of `(x₀, x)`**, `n ≥ 1`: two smooth solutions of
`(∂₀ + D) F = 0` on a connected open `Ω` that agree near one of its points agree on `Ω`; their
coordinates on `ℝ^{n+1}` are harmonic, hence analytic. -/
theorem eqOn_of_smoothCKMonogenicOnNhd_of_eventuallyEq (hn : 1 ≤ n)
    {F₁ F₂ : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (ℝ × EuclideanPoint n)}
    (hΩ : IsOpen Ω) (hΩc : IsPreconnected Ω) (h₁ : SmoothCKMonogenicOnNhd F₁ Ω)
    (h₂ : SmoothCKMonogenicOnNhd F₂ Ω) {p₀ : ℝ × EuclideanPoint n} (hp₀ : p₀ ∈ Ω)
    (h : F₁ =ᶠ[𝓝 p₀] F₂) : Set.EqOn F₁ F₂ Ω := by
  set φ := ckSpaceEquiv n
  have hA := analyticOnNhd_of_harmonicOnNhd_pi (by omega) (hΩ.preimage φ.continuous)
    (harmonicOnNhd_ckCoordinates_comp hΩ (h₁.sub hΩ h₂))
  have hp₀' : φ.symm p₀ ∈ φ ⁻¹' Ω := by simpa using hp₀
  have hev : (ckCoordinates (fun p => F₁ p - F₂ p) ∘ φ) =ᶠ[𝓝 (φ.symm p₀)] 0 := by
    have h' : ∀ᶠ p in 𝓝 (φ (φ.symm p₀)), F₁ p = F₂ p := by rw [φ.apply_symm_apply]; exact h
    filter_upwards [φ.continuous.continuousAt.preimage_mem_nhds h'] with y hy
    simp [ckCoordinates, show F₁ (φ y) = F₂ (φ y) from hy]
  have hz := hA.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (φ.toHomeomorph.isPreconnected_preimage.2 hΩc) hp₀' hev
  intro p hp
  have := hz (show φ.symm p ∈ φ ⁻¹' Ω by simpa using hp)
  simp only [Function.comp_apply, ckCoordinates, Pi.zero_apply, map_sub, sub_eq_zero] at this
  exact (euclideanCliffordCoordinateEquiv n).injective this

/-! ## The CK extension is unique -/

/-- On the boundary `x₀ = 0` a realized CK polynomial is the realization of its boundary value. -/
theorem ckRealize_zero_fst (F : CKPolynomial n) (x : EuclideanPoint n) :
    ckRealize n F (0, x) = cliffordPolynomialRealize n (ckBoundaryEval F) x := by
  induction F using TensorProduct.inductionOn with
  | tmul c q =>
    have hq : MvPolynomial.eval x (ckBoundaryScalarEval n q) =
        MvPolynomial.eval (ckEvalPoint ((0 : ℝ), x)) q := by
      change MvPolynomial.eval x (MvPolynomial.aeval (ckBoundaryScalarAssignment n) q) = _
      induction q using MvPolynomial.induction_on with
      | C r => simp
      | add q r hq hr => simp [map_add, hq, hr]
      | mul_X q o hq =>
        rw [map_mul, MvPolynomial.eval_mul, MvPolynomial.eval_mul, hq, MvPolynomial.aeval_X]
        congr 1
        cases o <;> simp [ckBoundaryScalarAssignment, ckEvalPoint]
    have h1 := ckRealize_tmul c q ((0 : ℝ), x)
    have h2 := ckBoundaryEval_tmul c q
    simp only [CKPolynomial.tmul] at h1 h2
    rw [h1, h2, cliffordPolynomialRealize_tmul, hq]
  | add F G hF hG => simp [map_add, hF, hG]

/-- **The CK extension is the unique monogenic extension** of polynomial boundary data, `n ≥ 1`: a
smooth `F` with `(∂₀ + D) F = 0` on a connected open `Ω`, equal to the polynomial `f` on
`W ∩ {x₀ = 0}` (`W ⊆ Ω` open, meeting `{x₀ = 0}`), is the realized CK extension `CK[f]` on `Ω`
[DSS92, II.0.2.4, Remark (2), p. 152].  The source's uniqueness follows from real analyticity; here
it is harmonic unique continuation from a hyperplane (`eqOn_of_smoothCKMonogenicOnNhd`). -/
theorem eqOn_ckRealize_ckExtension (hn : 1 ≤ n) {f : CliffordPolynomial n}
    {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω W : Set (ℝ × EuclideanPoint n)}
    (hΩ : IsOpen Ω) (hΩc : IsPreconnected Ω) (hF : SmoothCKMonogenicOnNhd F Ω) (hW : IsOpen W)
    (hWΩ : W ⊆ Ω) {p₀ : ℝ × EuclideanPoint n} (hp₀W : p₀ ∈ W) (hp₀ : p₀.1 = 0)
    (h : ∀ p ∈ W, p.1 = 0 → F p = cliffordPolynomialRealize n f p.2) :
    Set.EqOn F (ckRealize n (ckExtension f)) Ω := by
  have hCK : SmoothCKMonogenicOnNhd (ckRealize n (ckExtension f)) Ω :=
    ((smoothCKMonogenicOnNhd_univ_ckRealize_iff _).2
      (mem_ckMonogenicSubmodule.2 (ckDirac_ckExtension f))).mono (Set.subset_univ _)
  refine eqOn_of_smoothCKMonogenicOnNhd hn hΩ hΩc hF hCK hW hWΩ hp₀W hp₀ fun p hp hp0 => ?_
  rw [h p hp hp0, show p = ((0 : ℝ), p.2) from Prod.ext hp0 rfl, ckRealize_zero_fst,
    ckBoundaryEval_ckExtension]

/-! ## Weierstrass' theorem -/

/-- **Weierstrass' theorem for monogenic functions of `(x₀, x)`** [DSS92, II.0.2.2, Theorem 2 (i),
p. 149], `n ≥ 1`: a locally uniform limit, in coordinates, of smooth solutions of `(∂₀ + D) F = 0`
on an open `Ω` is a smooth solution.  The limit's coordinates on `ℝ^{n+1}` are harmonic, and the
first derivatives converge. -/
theorem smoothCKMonogenicOnNhd_of_tendstoLocallyUniformlyOn (hn : 1 ≤ n) {ι : Type*}
    {l : Filter ι} [l.NeBot] {F : ι → ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    {f : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (ℝ × EuclideanPoint n)}
    (hΩ : IsOpen Ω) (hF : ∀ᶠ k in l, SmoothCKMonogenicOnNhd (F k) Ω)
    (hlim : TendstoLocallyUniformlyOn (fun k => ckCoordinates (F k)) (ckCoordinates f) l Ω) :
    SmoothCKMonogenicOnNhd f Ω := by
  set φ := ckSpaceEquiv n
  have hΩ' : IsOpen (φ ⁻¹' Ω) := hΩ.preimage φ.continuous
  have hlim' : TendstoLocallyUniformlyOn (fun k => ckCoordinates (F k) ∘ φ) (ckCoordinates f ∘ φ) l
      (φ ⁻¹' Ω) := hlim.comp φ (fun y hy => hy) φ.continuous.continuousOn
  have hHk : ∀ᶠ k in l, HarmonicOnNhd (ckCoordinates (F k) ∘ φ) (φ ⁻¹' Ω) :=
    hF.mono fun _ hk => harmonicOnNhd_ckCoordinates_comp hΩ hk
  have hH := harmonicOnNhd_of_tendstoLocallyUniformlyOn_pi (by omega) hΩ' hHk hlim'
  have hcomp : ∀ g : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n,
      ckCoordinates g = (ckCoordinates g ∘ φ) ∘ φ.symm := fun g => by
    funext p; simp
  have hmaps : Set.MapsTo φ.symm Ω (φ ⁻¹' Ω) := fun p hp => by simpa using hp
  have hsm : ContDiffOn ℝ ∞ (ckCoordinates f) Ω := by
    rw [hcomp f]
    have hL : ContDiffOn ℝ ∞ (ckCoordinates f ∘ φ) (φ ⁻¹' Ω) := fun y hy =>
      (contDiffAt_of_harmonicAt_pi (by omega) (hH y hy)).contDiffWithinAt
    exact hL.comp φ.symm.contDiff.contDiffOn hmaps
  refine (smoothCKMonogenicOnNhd_iff_of_isOpen hΩ).2 ⟨hsm, fun p hp => ?_⟩
  set y := φ.symm p
  have hy : y ∈ φ ⁻¹' Ω := hmaps hp
  -- `(∂₀ + D)` in the `ℝ^{n+1}` coordinates
  have hform : ∀ g : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n,
      HarmonicOnNhd (ckCoordinates g ∘ φ) (φ ⁻¹' Ω) →
        euclideanCliffordCoordinateEquiv n (smoothCKDirac g p) =
          fderiv ℝ (ckCoordinates g ∘ φ) y (φ.symm ((1 : ℝ), (0 : EuclideanPoint n))) +
            ∑ j, cliffordCoordinateMulι j
              (fderiv ℝ (ckCoordinates g ∘ φ) y (φ.symm ((0 : ℝ), standardBasisVector j))) := by
    intro g hg
    have hd : DifferentiableAt ℝ (ckCoordinates g) p := by
      rw [hcomp g]
      exact ((hg y hy).1.differentiableAt (by norm_num)).comp p φ.symm.differentiableAt
    have hc : fderiv ℝ (ckCoordinates g ∘ φ) y = (fderiv ℝ (ckCoordinates g) (φ y)).comp
        (φ : _ →L[ℝ] _) := φ.comp_right_fderiv
    rw [euclideanCliffordCoordinateEquiv_smoothCKDirac hd, hc]
    simp [y]
  -- first derivatives converge
  have hpart : ∀ w, Tendsto (fun k => fderiv ℝ (ckCoordinates (F k) ∘ φ) y w) l
      (𝓝 (fderiv ℝ (ckCoordinates f ∘ φ) y w)) := by
    intro w
    refine tendsto_pi_nhds.2 fun s => ?_
    have hs := tendsto_fderiv_of_tendstoLocallyUniformlyOn (by omega) hΩ'
      (hHk.mono fun _ hk =>
        hk.comp_CLM (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Finset (Fin n) => ℝ) s))
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Finset (Fin n) => ℝ)
        s).uniformContinuous.comp_tendstoLocallyUniformlyOn hlim') hy w
    rw [fderiv_apply_apply_of_differentiableAt ((hH _ hy).1.differentiableAt (by norm_num))]
    refine hs.congr' ?_
    filter_upwards [hHk] with k hk
    exact (fderiv_apply_apply_of_differentiableAt
      ((hk _ hy).1.differentiableAt (by norm_num)) w s).symm
  have hlimD : Tendsto (fun k => euclideanCliffordCoordinateEquiv n (smoothCKDirac (F k) p)) l
      (𝓝 (euclideanCliffordCoordinateEquiv n (smoothCKDirac f p))) := by
    rw [hform f hH]
    refine ((hpart _).add (tendsto_finsetSum _ fun j _ =>
      ((cliffordCoordinateMulι j).continuous.tendsto _).comp (hpart _))).congr' ?_
    filter_upwards [hHk] with k hk
    exact (hform (F k) hk).symm
  have h0 : Tendsto (fun k => euclideanCliffordCoordinateEquiv n (smoothCKDirac (F k) p)) l (𝓝 0) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [hF] with k hk
      rw [(hk p hp).2, map_zero])
  have := tendsto_nhds_unique hlimD h0
  rw [Pi.zero_apply]
  exact (euclideanCliffordCoordinateEquiv n).injective (by rw [this, map_zero])

/-- **Weierstrass' theorem in the `∂₀ + D` model, the derivatives** [DSS92, II.0.2.2, Theorem 2 (ii),
p. 149], `n ≥ 1`: under the hypotheses of `smoothCKMonogenicOnNhd_of_tendstoLocallyUniformlyOn`,
every iterated directional derivative of every coordinate, read on `ℝ^{n+1}`, converges locally
uniformly. -/
theorem tendstoLocallyUniformlyOn_iteratedDirDeriv_smoothCKMonogenicOnNhd (hn : 1 ≤ n) {ι : Type*}
    {l : Filter ι} [l.NeBot] {F : ι → ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    {f : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (ℝ × EuclideanPoint n)}
    (hΩ : IsOpen Ω) (hF : ∀ᶠ k in l, SmoothCKMonogenicOnNhd (F k) Ω)
    (hlim : TendstoLocallyUniformlyOn (fun k => ckCoordinates (F k)) (ckCoordinates f) l Ω)
    (s : Finset (Fin n)) (vs : List (EuclideanSpace ℝ (Fin (n + 1)))) :
    TendstoLocallyUniformlyOn
      (fun k => iteratedDirDeriv vs (fun y => (ckCoordinates (F k) ∘ ckSpaceEquiv n) y s))
      (iteratedDirDeriv vs (fun y => (ckCoordinates f ∘ ckSpaceEquiv n) y s)) l
      (ckSpaceEquiv n ⁻¹' Ω) := by
  set φ := ckSpaceEquiv n
  set pr := (ContinuousLinearMap.proj s : (Finset (Fin n) → ℝ) →L[ℝ] ℝ)
  have hlim' : TendstoLocallyUniformlyOn (fun k => ckCoordinates (F k) ∘ φ) (ckCoordinates f ∘ φ) l
      (φ ⁻¹' Ω) := hlim.comp φ (fun y hy => hy) φ.continuous.continuousOn
  exact tendstoLocallyUniformlyOn_iteratedDirDeriv (by omega) (hΩ.preimage φ.continuous)
    (hF.mono fun _ hk => (harmonicOnNhd_ckCoordinates_comp hΩ hk).comp_CLM pr)
    (pr.uniformContinuous.comp_tendstoLocallyUniformlyOn hlim') vs

/-- **Series of monogenic functions of `(x₀, x)`** [DSS92, II.0.2.2, Corollary 1, p. 149], `n ≥ 1`:
if the partial sums of smooth solutions `Fₖ` of `(∂₀ + D) Fₖ = 0` on an open `Ω` converge locally
uniformly to `f`, then `f` is a smooth solution, and on `ℝ^{n+1}` every iterated directional
derivative of each coordinate of `f` is the locally uniformly convergent series of those of the
`Fₖ`. -/
theorem smoothCKMonogenicOnNhd_of_tendstoLocallyUniformlyOn_sum (hn : 1 ≤ n)
    {F : ℕ → ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    {f : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (ℝ × EuclideanPoint n)}
    (hΩ : IsOpen Ω) (hF : ∀ k, SmoothCKMonogenicOnNhd (F k) Ω)
    (hlim : TendstoLocallyUniformlyOn
      (fun N => ckCoordinates (fun p => ∑ k ∈ Finset.range N, F k p)) (ckCoordinates f) atTop Ω) :
    SmoothCKMonogenicOnNhd f Ω ∧
      ∀ (s : Finset (Fin n)) (vs : List (EuclideanSpace ℝ (Fin (n + 1)))), TendstoLocallyUniformlyOn
        (fun N y => ∑ k ∈ Finset.range N,
          iteratedDirDeriv vs (fun z => (ckCoordinates (F k) ∘ ckSpaceEquiv n) z s) y)
        (iteratedDirDeriv vs (fun y => (ckCoordinates f ∘ ckSpaceEquiv n) y s)) atTop
        (ckSpaceEquiv n ⁻¹' Ω) := by
  have hS : ∀ᶠ N in atTop, SmoothCKMonogenicOnNhd (fun p => ∑ k ∈ Finset.range N, F k p) Ω :=
    Eventually.of_forall fun N => smoothCKMonogenicOnNhd_finset_sum _ hΩ fun k _ => hF k
  refine ⟨smoothCKMonogenicOnNhd_of_tendstoLocallyUniformlyOn hn hΩ hS hlim, fun s vs => ?_⟩
  refine (tendstoLocallyUniformlyOn_iteratedDirDeriv_smoothCKMonogenicOnNhd hn hΩ hS hlim s
    vs).congr fun N y hy => ?_
  have hsum : (fun z => (ckCoordinates (fun p => ∑ k ∈ Finset.range N, F k p) ∘ ckSpaceEquiv n) z s) =
      fun z => ∑ k ∈ Finset.range N, (ckCoordinates (F k) ∘ ckSpaceEquiv n) z s := by
    funext z
    simp [ckCoordinates]
  rw [hsum]
  exact iteratedDirDeriv_finset_sum_eqOn (by omega) _ (hΩ.preimage (ckSpaceEquiv n).continuous)
    (fun k _ => (harmonicOnNhd_ckCoordinates_comp hΩ (hF k)).comp_CLM
      (ContinuousLinearMap.proj s : (Finset (Fin n) → ℝ) →L[ℝ] ℝ)) vs hy

end CliffordAnalysis
