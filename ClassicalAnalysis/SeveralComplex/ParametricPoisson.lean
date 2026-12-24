/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.SeveralComplex.SmoothFamilies
public import ClassicalAnalysis.PotentialTheory.LogFundamental

/-!
# Poisson's equation in `z̃` with a holomorphic parameter

The fourth step of the `∂̄`-problem. On `ℂ^{n+1}`, `n ≥ 1`, write `z = (z̃, z_n)`,
`z̃ = (z₀, …, z_{n−1})`. For `f` smooth on an open polydisc `D` and a smaller polydisc `D'`, there
is a `u` smooth on `ℂ^{n+1}` with `∑_{j<n} ∂ⱼ∂̄ⱼu = ¼Δ_{z̃}u = f` on `D'`, and `u` is holomorphic
(antiholomorphic) in the parameter `z_n` on `D'` whenever `f` is on `D`.

The solution is the Newton potential in `z̃` alone, `u(z) = ∫_{ℝ^{2n}} K(t) g(z − ι t) dt`, of a
cutoff `g = 4χf`, `ι t = (t̃, 0)` the slice `z_n = 0` read in the real coordinates
`ℝ^{2n} ≅ ℂⁿ` (`realEquiv`), `K` Newton's kernel of `ℝ^{2n}` (`integral_newtonKernel_mul_laplacian`)
for `n ≥ 2`, the logarithmic kernel (`fundamental_even_dim_m`) for `n = 1`. Every derivative of
`u` is the potential of the derivative of `g` (mathlib's convolution calculus with parameters), the
derivatives of `g` in `z_n` vanish on the whole slice of a point of `D'` where `f` is holomorphic in
`z_n`, since the product cutoff `χ` is constant in `z_n` there; Hörmander, *An Introduction to
Complex Analysis in Several Variables*, proof of Theorem 2.3.3 for the same device with the Cauchy
transform.

* `realLinearEquiv`, `realEquiv` — the real coordinates `ℝ^{2n} ≅ ℂⁿ`, `x ↦ (x_j + i x_{n+j})_j`;
  `laplacian_comp_realEquiv` — the Laplacian of `ℝ^{2n}` in these coordinates.
* `exists_poisson_param` — **Poisson's equation `∑_{j<n} ∂ⱼ∂̄ⱼu = f` on `D'`, with `∂̄_n u = 0`
  (`∂_n u = 0`) on `D'` where `∂̄_n f = 0` (`∂_n f = 0`) on `D`**.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Metric Set Complex InnerProductSpace Laplacian Module
open scoped ContDiff Convolution SchwartzMap

namespace ClassicalAnalysis.SeveralComplex

variable {n : ℕ}

/-! ## The real coordinates `ℝ^{2n} ≅ ℂⁿ` -/

/-- The real coordinates `ℝ^{2n} → ℂⁿ`, `x ↦ (x_j + i x_{n+j})_j`. -/
def realLinearEquiv (n : ℕ) : (Fin (n + n) → ℝ) ≃ₗ[ℝ] (Fin n → ℂ) where
  toFun x j := (x (Fin.castAdd n j) : ℂ) + (x (Fin.natAdd n j) : ℂ) * I
  invFun z i := realCoord i z
  map_add' x y := funext fun j => by simp; ring
  map_smul' c x := funext fun j => by simp; ring
  left_inv x := funext fun i => by
    induction i using Fin.addCases with
    | left a =>
      change realCoord (Fin.castAdd n a) (fun j => (x (Fin.castAdd n j) : ℂ) +
        (x (Fin.natAdd n j) : ℂ) * I) = _
      rw [realCoord_castAdd]; simp
    | right a =>
      change realCoord (Fin.natAdd n a) (fun j => (x (Fin.castAdd n j) : ℂ) +
        (x (Fin.natAdd n j) : ℂ) * I) = _
      rw [realCoord_natAdd]; simp
  right_inv z := funext fun j => by
    change (realCoord (Fin.castAdd n j) z : ℂ) + (realCoord (Fin.natAdd n j) z : ℂ) * I = z j
    rw [realCoord_castAdd, realCoord_natAdd]
    exact re_add_im _

/-- **The coordinates `ℝ^{2n} ≅ ℂⁿ`** on the Euclidean space. -/
def realEquiv (n : ℕ) : EuclideanSpace ℝ (Fin (n + n)) ≃L[ℝ] (Fin n → ℂ) :=
  (EuclideanSpace.equiv (Fin (n + n)) ℝ).trans (realLinearEquiv n).toContinuousLinearEquiv

private theorem realEquiv_single (i : Fin (n + n)) :
    realEquiv n (EuclideanSpace.single i 1) = realDir i := by
  funext j
  change ((EuclideanSpace.single i (1 : ℝ) (Fin.castAdd n j) : ℝ) : ℂ) +
    ((EuclideanSpace.single i (1 : ℝ) (Fin.natAdd n j) : ℝ) : ℂ) * I = _
  induction i using Fin.addCases with
  | left a =>
    rw [realDir_castAdd]
    have h : Fin.natAdd n j ≠ Fin.castAdd n a := by simp [Fin.ext_iff]; omega
    rw [PiLp.single_apply, PiLp.single_apply, ite_eq_right h]
    by_cases hj : j = a
    · subst hj; simp
    · simp [hj]
  | right a =>
    rw [realDir_natAdd]
    have h : Fin.castAdd n j ≠ Fin.natAdd n a := by simp [Fin.ext_iff]; omega
    rw [PiLp.single_apply, PiLp.single_apply, ite_eq_right h]
    by_cases hj : j = a
    · subst hj; simp
    · simp [hj]

/-- **The Laplacian in the coordinates `ℂⁿ`**: `Δ(g ∘ e)(x) = ∑ᵢ D²g(e x)(vᵢ, vᵢ)`, the `vᵢ` the
real directions `eⱼ`, `i eⱼ`. -/
theorem laplacian_comp_realEquiv (g : (Fin n → ℂ) → ℂ) (x : EuclideanSpace ℝ (Fin (n + n))) :
    Δ (g ∘ realEquiv n) x =
      ∑ i, fderiv ℝ (fderiv ℝ g) (realEquiv n x) (realDir i) (realDir i) := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis (g ∘ realEquiv n)
    (EuclideanSpace.basisFun (Fin (n + n)) ℝ)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := (realEquiv n).iteratedFDerivWithin_comp_right g uniqueDiffOn_univ
    (Set.mem_univ (realEquiv n x)) 2
  simp only [Set.preimage_univ, iteratedFDerivWithin_univ] at h
  rw [h]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, iteratedFDeriv_two_apply]
  simp [EuclideanSpace.basisFun_apply, realEquiv_single]

/-! ## The slice `z_n = 0` -/

/-- The inclusion `ℂⁿ → ℂ^{n+1}`, `ζ ↦ (ζ, 0)`. -/
private def snocZero (n : ℕ) : (Fin n → ℂ) →L[ℝ] (Fin (n + 1) → ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun ζ => Fin.snoc (α := fun _ => ℂ) ζ 0
      map_add' := fun a b => funext fun i => by
        induction i using Fin.lastCases with
        | last => simp
        | cast j => simp
      map_smul' := fun c a => funext fun i => by
        induction i using Fin.lastCases with
        | last => simp
        | cast j => simp }

private theorem snocZero_castSucc (ζ : Fin n → ℂ) (j : Fin n) :
    snocZero n ζ j.castSucc = ζ j := by
  simp [snocZero]

private theorem snocZero_last (ζ : Fin n → ℂ) : snocZero n ζ (Fin.last n) = 0 := by
  simp [snocZero]

private theorem snocZero_single (j : Fin n) (c : ℂ) :
    snocZero n (Pi.single j c) = Pi.single j.castSucc c := by
  funext i
  induction i using Fin.lastCases with
  | last =>
    rw [snocZero_last, Pi.single_eq_of_ne (Fin.castSucc_lt_last j).ne']
  | cast k =>
    rw [snocZero_castSucc]
    by_cases h : k = j
    · subst h; simp
    · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne (fun h' => h (Fin.castSucc_inj.1 h'))]

private theorem norm_le_norm_snocZero (ζ : Fin n → ℂ) : ‖ζ‖ ≤ ‖snocZero n ζ‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => by
    rw [← snocZero_castSucc ζ j]
    exact norm_le_pi_norm (snocZero n ζ) j.castSucc

/-- The slice `t ↦ (realEquiv n t, 0)` of `ℂ^{n+1}`. -/
private def sliceMap (n : ℕ) : EuclideanSpace ℝ (Fin (n + n)) →L[ℝ] (Fin (n + 1) → ℂ) :=
  (snocZero n).comp (realEquiv n).toContinuousLinearMap

private theorem sliceMap_last (t : EuclideanSpace ℝ (Fin (n + n))) :
    sliceMap n t (Fin.last n) = 0 :=
  snocZero_last _

private theorem sliceMap_single (i : Fin (n + n)) :
    sliceMap n (EuclideanSpace.single i 1) = snocZero n (realDir i) := by
  simp [sliceMap, realEquiv_single]

private theorem norm_le_norm_sliceMap (t : EuclideanSpace ℝ (Fin (n + n))) :
    ‖t‖ ≤ ‖((realEquiv n).symm : (Fin n → ℂ) →L[ℝ] EuclideanSpace ℝ (Fin (n + n)))‖ *
      ‖sliceMap n t‖ := by
  set e := realEquiv n
  calc ‖t‖ = ‖(e.symm : (Fin n → ℂ) →L[ℝ] EuclideanSpace ℝ (Fin (n + n))) (e t)‖ := by simp
    _ ≤ _ * ‖e t‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ _ * ‖sliceMap n t‖ := mul_le_mul_of_nonneg_left (norm_le_norm_snocZero (e t))
        (norm_nonneg _)

/-! ## The potential in the slice variables -/

variable {d m : ℕ}

/-- `(p, t) ↦ p + A t`. -/
private def sliceLine (A : EuclideanSpace ℝ (Fin d) →L[ℝ] (Fin m → ℂ)) :
    (Fin m → ℂ) × EuclideanSpace ℝ (Fin d) →L[ℝ] (Fin m → ℂ) :=
  ContinuousLinearMap.fst ℝ _ _ + A.comp (ContinuousLinearMap.snd ℝ _ _)

private theorem sliceLine_apply (A : EuclideanSpace ℝ (Fin d) →L[ℝ] (Fin m → ℂ))
    (q : (Fin m → ℂ) × EuclideanSpace ℝ (Fin d)) : sliceLine A q = q.1 + A q.2 := rfl

/-- The potential `S g(z) = ∫ K(t) g(z − A t) dt` along the range of `A`. -/
private def sliceT (K : EuclideanSpace ℝ (Fin d) → ℂ)
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] (Fin m → ℂ)) (g : (Fin m → ℂ) → ℂ) (z : Fin m → ℂ) : ℂ :=
  ∫ t, K t * g (z - A t)

private theorem sliceT_eq_convolution (K : EuclideanSpace ℝ (Fin d) → ℂ)
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] (Fin m → ℂ)) (g : (Fin m → ℂ) → ℂ) (z : Fin m → ℂ) :
    sliceT K A g z =
      (K ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] fun t => g (sliceLine A (z, t))) 0 := by
  rw [sliceT, convolution_def]
  simp [sliceLine_apply, sub_eq_add_neg]

section Potential

variable {K : EuclideanSpace ℝ (Fin d) → ℂ} {A : EuclideanSpace ℝ (Fin d) →L[ℝ] (Fin m → ℂ)}
  {C : ℝ}

/-- The support of `t ↦ g(p + A t)` stays in a fixed ball for `p` near `z₀`. -/
private theorem exists_slice_support (hA : ∀ t, ‖t‖ ≤ C * ‖A t‖) (hC : 0 ≤ C) {E : Type*}
    [Zero E] {g : (Fin m → ℂ) → E} (hc : HasCompactSupport g) (z₀ : Fin m → ℂ) :
    ∃ R, ∀ p t, p ∈ ball z₀ 1 → t ∉ closedBall (0 : EuclideanSpace ℝ (Fin d)) R →
      g (sliceLine A (p, t)) = 0 := by
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall 0
  refine ⟨C * (R + ‖z₀‖ + 1), fun p t hp ht => ?_⟩
  by_contra h
  have h1 : ‖p + A t‖ ≤ R := by
    simpa [sliceLine_apply] using hR (subset_tsupport _ h)
  have h2 : ‖p‖ ≤ ‖z₀‖ + 1 := by
    have := norm_le_norm_add_norm_sub' p z₀
    rw [mem_ball, dist_eq_norm] at hp
    linarith
  have h3 : ‖A t‖ ≤ R + ‖z₀‖ + 1 := by
    have := norm_le_norm_add_norm_sub' (A t) (p + A t)
    rw [show A t - (p + A t) = -p by abel, norm_neg] at this
    linarith
  apply ht
  rw [mem_closedBall, dist_zero_right]
  exact (hA t).trans (mul_le_mul_of_nonneg_left h3 hC)

private theorem hasCompactSupport_slice (hA : ∀ t, ‖t‖ ≤ C * ‖A t‖) (hC : 0 ≤ C) {E : Type*}
    [Zero E] {g : (Fin m → ℂ) → E} (hc : HasCompactSupport g) (z : Fin m → ℂ) :
    HasCompactSupport fun t => g (sliceLine A (z, t)) := by
  obtain ⟨R, hR⟩ := exists_slice_support hA hC hc z
  exact HasCompactSupport.intro (isCompact_closedBall 0 R) fun t ht =>
    hR z t (mem_ball_self one_pos) ht

/-- **`S g` is as smooth as `g`**, for `g` with compact support. -/
private theorem contDiff_sliceT (hK : LocallyIntegrable K) (hA : ∀ t, ‖t‖ ≤ C * ‖A t‖)
    (hC : 0 ≤ C) {k : ℕ∞} {g : (Fin m → ℂ) → ℂ} (hg : ContDiff ℝ k g)
    (hc : HasCompactSupport g) : ContDiff ℝ k (sliceT K A g) := by
  refine contDiff_iff_contDiffAt.2 fun z₀ => ?_
  obtain ⟨R, hR⟩ := exists_slice_support hA hC hc z₀
  have h := contDiffOn_convolution_right_with_param_comp (μ := volume)
    (ContinuousLinearMap.mul ℝ ℂ) (v := fun _ : Fin m → ℂ => (0 : EuclideanSpace ℝ (Fin d)))
    contDiffOn_const (g := fun p t => g (sliceLine A (p, t))) isOpen_ball
    (isCompact_closedBall 0 R) hR hK (hg.comp (sliceLine A).contDiff).contDiffOn
  have h' : ContDiffOn ℝ k (sliceT K A g) (ball z₀ 1) :=
    h.congr fun p _ => sliceT_eq_convolution K A g p
  exact h'.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))

private theorem integrable_sliceT (hK : LocallyIntegrable K) (hA : ∀ t, ‖t‖ ≤ C * ‖A t‖)
    (hC : 0 ≤ C) {a : (Fin m → ℂ) → ℂ} (ha : Continuous a) (hc : HasCompactSupport a)
    (z : Fin m → ℂ) : Integrable (fun t => K t * a (z - A t)) := by
  have h := (hasCompactSupport_slice hA hC hc z).convolutionExists_right
    (ContinuousLinearMap.mul ℝ ℂ) hK
    (ha.comp ((sliceLine A).continuous.comp (continuous_const.prodMk continuous_id))) 0
  have e : (fun t => K t * a (z - A t)) = fun t =>
      ContinuousLinearMap.mul ℝ ℂ (K t) ((fun t => a (sliceLine A (z, t))) (0 - t)) := by
    funext t; simp [sliceLine_apply, sub_eq_add_neg]
  rw [e]
  exact h

/-- **Derivatives under the integral**: `D(S g)(z)v = S(Dg(·)v)(z)` for `g` of class `C¹` with
compact support. -/
private theorem fderiv_sliceT (hK : LocallyIntegrable K) (hA : ∀ t, ‖t‖ ≤ C * ‖A t‖)
    (hC : 0 ≤ C) {g : (Fin m → ℂ) → ℂ} (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g)
    (z v : Fin m → ℂ) :
    fderiv ℝ (sliceT K A g) z v = sliceT K A (fun y => fderiv ℝ g y v) z := by
  obtain ⟨R, hR⟩ := exists_slice_support hA hC hc z
  have hD := hasFDerivAt_convolution_right_with_param (μ := volume)
    (ContinuousLinearMap.mul ℝ ℂ) (g := fun p t => g (sliceLine A (p, t))) isOpen_ball
    (isCompact_closedBall 0 R) hR hK (hg.comp (sliceLine A).contDiff).contDiffOn (z, 0)
    (mem_ball_self one_pos)
  have hι : HasFDerivAt (fun p : Fin m → ℂ => (p, (0 : EuclideanSpace ℝ (Fin d))))
      ((ContinuousLinearMap.id ℝ (Fin m → ℂ)).prod 0) z :=
    (hasFDerivAt_id z).prodMk (hasFDerivAt_const 0 z)
  have hcomp := hD.comp z hι
  have hfun : ((fun q : (Fin m → ℂ) × EuclideanSpace ℝ (Fin d) =>
      (K ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] fun t => g (sliceLine A (q.1, t))) q.2) ∘
        fun p => (p, (0 : EuclideanSpace ℝ (Fin d)))) = sliceT K A g := by
    funext p; exact (sliceT_eq_convolution K A g p).symm
  rw [hfun] at hcomp
  rw [hcomp.fderiv]
  have hF : ∀ t, fderiv ℝ (↿fun p t => g (sliceLine A (p, t))) (z, t) =
      (fderiv ℝ g (sliceLine A (z, t))).comp (sliceLine A) := fun t => by
    have := fderiv_comp (g := g) (f := sliceLine A) (z, t) (hg.differentiable one_ne_zero _)
      (sliceLine A).differentiableAt
    rw [(sliceLine A).fderiv] at this
    exact this
  simp only [hF]
  rw [convolution_def]
  have hcD : HasCompactSupport fun t =>
      (fderiv ℝ g (sliceLine A (z, t))).comp (sliceLine A) :=
    (hasCompactSupport_slice hA hC (hc.fderiv ℝ) z).mono fun x hx h => hx (by simp [h])
  have hcont : Continuous fun t =>
      (fderiv ℝ g (sliceLine A (z, t))).comp (sliceLine A) :=
    ((hg.continuous_fderiv one_ne_zero).comp ((sliceLine A).continuous.comp
      (continuous_const.prodMk continuous_id))).clm_comp continuous_const
  have hint := hcD.convolutionExists_right
    ((ContinuousLinearMap.mul ℝ ℂ).precompR ((Fin m → ℂ) × EuclideanSpace ℝ (Fin d))) hK hcont 0
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.integral_apply hint, sliceT]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  simp [sliceLine_apply, sub_eq_add_neg]

private theorem sliceT_const_mul (c : ℂ) (a : (Fin m → ℂ) → ℂ) (z : Fin m → ℂ) :
    sliceT K A (fun y => c * a y) z = c * sliceT K A a z := by
  simp only [sliceT]
  rw [← integral_const_mul]
  congr 1
  funext t
  ring

private theorem sliceT_add_mul (hK : LocallyIntegrable K) (hA : ∀ t, ‖t‖ ≤ C * ‖A t‖)
    (hC : 0 ≤ C) {a b : (Fin m → ℂ) → ℂ} (ha : Continuous a) (hca : HasCompactSupport a)
    (hb : Continuous b) (hcb : HasCompactSupport b) (c : ℂ) (z : Fin m → ℂ) :
    sliceT K A (fun y => a y + c * b y) z = sliceT K A a z + c * sliceT K A b z := by
  simp only [sliceT]
  rw [← integral_const_mul, ← integral_add (integrable_sliceT hK hA hC ha hca z)
    ((integrable_sliceT hK hA hC hb hcb z).const_mul c)]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  simp only
  ring

private theorem sliceT_sub_mul (hK : LocallyIntegrable K) (hA : ∀ t, ‖t‖ ≤ C * ‖A t‖)
    (hC : 0 ≤ C) {a b : (Fin m → ℂ) → ℂ} (ha : Continuous a) (hca : HasCompactSupport a)
    (hb : Continuous b) (hcb : HasCompactSupport b) (c : ℂ) (z : Fin m → ℂ) :
    sliceT K A (fun y => a y - c * b y) z = sliceT K A a z - c * sliceT K A b z := by
  simp only [sliceT]
  rw [← integral_const_mul, ← integral_sub (integrable_sliceT hK hA hC ha hca z)
    ((integrable_sliceT hK hA hC hb hcb z).const_mul c)]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  simp only
  ring

private theorem sliceT_sum (hK : LocallyIntegrable K) (hA : ∀ t, ‖t‖ ≤ C * ‖A t‖)
    (hC : 0 ≤ C) {ι : Type*} (s : Finset ι) {a : ι → (Fin m → ℂ) → ℂ}
    (ha : ∀ i, Continuous (a i)) (hc : ∀ i, HasCompactSupport (a i)) (z : Fin m → ℂ) :
    sliceT K A (fun y => ∑ i ∈ s, a i y) z = ∑ i ∈ s, sliceT K A (a i) z := by
  simp only [sliceT, Finset.mul_sum]
  exact integral_finsetSum s fun i _ => integrable_sliceT hK hA hC (ha i) (hc i) z

private theorem continuous_fderiv_apply {g : (Fin m → ℂ) → ℂ} (hg : ContDiff ℝ 1 g)
    (v : Fin m → ℂ) : Continuous fun y => fderiv ℝ g y v :=
  (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const

private theorem hasCompactSupport_fderiv_apply {g : (Fin m → ℂ) → ℂ} (hc : HasCompactSupport g)
    (v : Fin m → ℂ) : HasCompactSupport fun y => fderiv ℝ g y v :=
  (hc.fderiv ℝ).mono fun y hy h => hy (by simp [h])

/-- `∂̄ₖS g = S ∂̄ₖg`. -/
private theorem partialDbar_sliceT (hK : LocallyIntegrable K) (hA : ∀ t, ‖t‖ ≤ C * ‖A t‖)
    (hC : 0 ≤ C) {g : (Fin m → ℂ) → ℂ} (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g)
    (k : Fin m) (z : Fin m → ℂ) :
    partialDbar (sliceT K A g) k z = sliceT K A (fun y => partialDbar g k y) z := by
  rw [partialDbar, fderiv_sliceT hK hA hC hg hc, fderiv_sliceT hK hA hC hg hc,
    ← sliceT_add_mul hK hA hC (continuous_fderiv_apply hg _) (hasCompactSupport_fderiv_apply hc _)
      (continuous_fderiv_apply hg _) (hasCompactSupport_fderiv_apply hc _),
    ← sliceT_const_mul]
  rfl

/-- `∂ₖS g = S ∂ₖg`. -/
private theorem partialDel_sliceT (hK : LocallyIntegrable K) (hA : ∀ t, ‖t‖ ≤ C * ‖A t‖)
    (hC : 0 ≤ C) {g : (Fin m → ℂ) → ℂ} (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g)
    (k : Fin m) (z : Fin m → ℂ) :
    partialDel (sliceT K A g) k z = sliceT K A (fun y => partialDel g k y) z := by
  rw [partialDel, fderiv_sliceT hK hA hC hg hc, fderiv_sliceT hK hA hC hg hc,
    ← sliceT_sub_mul hK hA hC (continuous_fderiv_apply hg _) (hasCompactSupport_fderiv_apply hc _)
      (continuous_fderiv_apply hg _) (hasCompactSupport_fderiv_apply hc _),
    ← sliceT_const_mul]
  rfl

/-- The Laplacian of `t ↦ g(z + B t)`. -/
private theorem laplacian_comp_affine {g : (Fin m → ℂ) → ℂ} (hg : ContDiff ℝ 2 g)
    (B : EuclideanSpace ℝ (Fin d) →L[ℝ] (Fin m → ℂ)) (z : Fin m → ℂ)
    (t : EuclideanSpace ℝ (Fin d)) :
    Δ (fun s => g (z + B s)) t = ∑ i, fderiv ℝ (fderiv ℝ g) (z + B t)
      (B (EuclideanSpace.single i 1)) (B (EuclideanSpace.single i 1)) := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin d) ℝ)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hgz : ContDiff ℝ 2 (fun y => g (z + y)) := hg.comp (contDiff_const.add contDiff_id)
  have h := B.iteratedFDeriv_comp_right hgz t (i := 2) (by simp)
  rw [show (fun s => g (z + B s)) = (fun y => g (z + y)) ∘ B from rfl, h,
    ContinuousMultilinearMap.compContinuousLinearMap_apply, iteratedFDeriv_comp_add_left,
    iteratedFDeriv_two_apply]
  simp [EuclideanSpace.basisFun_apply]

/-- **`S` inverts the Laplacian along the range of `A`**: for a fundamental solution `K` of the
Laplacian of `ℝᵈ`, `S(∑ᵢ D²g(·)(A eᵢ, A eᵢ)) = g`. -/
private theorem sliceT_laplacian
    (hKΔ : ∀ φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ), ∫ y, K y * Δ (⇑φ) y = φ 0)
    (hA : ∀ t, ‖t‖ ≤ C * ‖A t‖) (hC : 0 ≤ C) {g : (Fin m → ℂ) → ℂ} (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport g) (z : Fin m → ℂ) :
    sliceT K A (fun q => ∑ i, fderiv ℝ (fderiv ℝ g) q
      (A (EuclideanSpace.single i 1)) (A (EuclideanSpace.single i 1))) z = g z := by
  set h : EuclideanSpace ℝ (Fin d) → ℂ := fun s => g (z + (-A) s)
  have hh : ContDiff ℝ ∞ h := hg.comp (contDiff_const.add (-A).contDiff)
  have hA' : ∀ t, ‖t‖ ≤ C * ‖(-A) t‖ := fun t => by simpa using hA t
  have hhc : HasCompactSupport h := by
    simpa [sliceLine_apply, h] using hasCompactSupport_slice hA' hC hc z
  have key := hKΔ (hhc.toSchwartzMap hh)
  rw [show ⇑(hhc.toSchwartzMap hh) = h from rfl] at key
  rw [sliceT, show g z = h 0 by simp [h], ← key]
  congr 1
  funext y
  rw [laplacian_comp_affine (hg.of_le (by simp)) (-A) z y]
  simp [sub_eq_add_neg]

end Potential

/-! ## The Wirtinger derivatives -/

/-- **`∂ₖ∂̄ₖg = ¼(D²g(eₖ, eₖ) + D²g(ieₖ, ieₖ))`** for `g` of class `C²`. -/
private theorem partialDel_partialDbar {g : (Fin m → ℂ) → ℂ} (hg : ContDiff ℝ 2 g) (k : Fin m)
    (q : Fin m → ℂ) :
    partialDel (fun w => partialDbar g k w) k q =
      4⁻¹ * (fderiv ℝ (fderiv ℝ g) q (Pi.single k 1) (Pi.single k 1) +
        fderiv ℝ (fderiv ℝ g) q (Pi.single k I) (Pi.single k I)) := by
  have hD : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) q) q :=
    ((hg.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero q).hasFDerivAt
  have h1 := hD.clm_apply (hasFDerivAt_const (𝕜 := ℝ) (Pi.single k (1 : ℂ) : Fin m → ℂ) q)
  have h2 := hD.clm_apply (hasFDerivAt_const (𝕜 := ℝ) (Pi.single k I : Fin m → ℂ) q)
  have h := (h1.add (h2.const_mul I)).const_mul (2⁻¹ : ℂ)
  have hsym := (hg.contDiffAt (x := q)).isSymmSndFDerivAt (by simp) (Pi.single k 1)
    (Pi.single k I)
  rw [partialDel, show fderiv ℝ (fun w => partialDbar g k w) q = _ from h.fderiv]
  simp only [smul_apply, add_apply, ContinuousLinearMap.comp_zero, zero_add,
    ContinuousLinearMap.flip_apply, smul_eq_mul]
  rw [hsym]
  linear_combination (-4⁻¹ * fderiv ℝ (fderiv ℝ g) q (Pi.single k I) (Pi.single k I)) * I_sq

private theorem contDiff_partialDbar {g : (Fin m → ℂ) → ℂ} (hg : ContDiff ℝ ∞ g) (k : Fin m) :
    ContDiff ℝ ∞ fun w => partialDbar g k w := by
  have hD : ContDiff ℝ ∞ (fderiv ℝ g) := hg.fderiv_right (by simp)
  unfold partialDbar
  exact contDiff_const.mul ((hD.clm_apply contDiff_const).add
    (contDiff_const.mul (hD.clm_apply contDiff_const)))

private theorem contDiff_partialDel {g : (Fin m → ℂ) → ℂ} (hg : ContDiff ℝ ∞ g) (k : Fin m) :
    ContDiff ℝ ∞ fun w => partialDel g k w := by
  have hD : ContDiff ℝ ∞ (fderiv ℝ g) := hg.fderiv_right (by simp)
  unfold partialDel
  exact contDiff_const.mul ((hD.clm_apply contDiff_const).sub
    (contDiff_const.mul (hD.clm_apply contDiff_const)))

private theorem hasCompactSupport_partialDbar {g : (Fin m → ℂ) → ℂ} (hc : HasCompactSupport g)
    (k : Fin m) : HasCompactSupport fun w => partialDbar g k w :=
  (hc.fderiv ℝ).mono fun y hy h => hy (by simp [partialDbar, h])

private theorem hasCompactSupport_partialDel {g : (Fin m → ℂ) → ℂ} (hc : HasCompactSupport g)
    (k : Fin m) : HasCompactSupport fun w => partialDel g k w :=
  (hc.fderiv ℝ).mono fun y hy h => hy (by simp [partialDel, h])

/-- The product cutoff is constant in `zⱼ` where `zⱼ` is in the inner disc. -/
theorem fderiv_polydiscCutoff_single (c : Fin m → ℂ) (φ : ∀ j, ContDiffBump (c j))
    {z : Fin m → ℂ} {j : Fin m} (hz : z j ∈ ball (c j) (φ j).rIn) (v : ℂ) :
    fderiv ℝ (polydiscCutoff c φ) z (Pi.single j v) = 0 := by
  have hd : DifferentiableAt ℝ (polydiscCutoff c φ) (z + (0 : ℂ) • Pi.single j (1 : ℂ)) :=
    (contDiff_polydiscCutoff c φ).differentiable (by simp) _
  have hℓ : HasFDerivAt (fun x : ℂ => z + x • Pi.single j (1 : ℂ))
      ((ContinuousLinearMap.id ℝ ℂ).smulRight (Pi.single j (1 : ℂ))) 0 :=
    ((hasFDerivAt_id (𝕜 := ℝ) (0 : ℂ)).smul_const (Pi.single j (1 : ℂ) : Fin m → ℂ)).const_add z
  have hev : (fun x : ℂ => polydiscCutoff c φ (z + x • Pi.single j (1 : ℂ))) =ᶠ[𝓝 0]
      fun _ => polydiscCutoff c φ z := by
    have hU : {x : ℂ | z j + x ∈ ball (c j) (φ j).rIn} ∈ 𝓝 (0 : ℂ) :=
      (isOpen_ball.preimage (continuous_const.add continuous_id)).mem_nhds (by simpa using hz)
    filter_upwards [hU] with x hx
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hij : i = j
    · subst hij
      simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
      rw [(φ i).one_of_mem_closedBall (ball_subset_closedBall hx),
        (φ i).one_of_mem_closedBall (ball_subset_closedBall hz)]
    · simp [hij]
  have h3 := ((hd.hasFDerivAt.comp (0 : ℂ) hℓ).congr_of_eventuallyEq hev.symm).unique
    (hasFDerivAt_const _ _)
  have h4 := congrArg (fun T => T v) h3
  simpa [smul_single_one] using h4

/-! ## Poisson's equation with a parameter -/

/-- A fundamental solution of the Laplacian of `ℝ^{2n}`, `n ≥ 1`: Newton's kernel for `n ≥ 2`, the
logarithmic kernel for `n = 1`. -/
private theorem exists_fundamental (hn : 1 ≤ n) :
    ∃ K : EuclideanSpace ℝ (Fin (n + n)) → ℂ, LocallyIntegrable K ∧
      ∀ φ : 𝓢(EuclideanSpace ℝ (Fin (n + n)), ℂ), ∫ y, K y * Δ (⇑φ) y = φ 0 := by
  set V := EuclideanSpace ℝ (Fin (n + n))
  rcases eq_or_lt_of_le hn with rfl | hn2
  · set c : ℂ := -1 / (2 ^ (finrank ℝ V - 1) * (Real.pi : ℂ) ^ ((finrank ℝ V : ℂ) / 2) *
      Complex.Gamma ((finrank ℝ V : ℂ) / 2))
    have hV : finrank ℝ V = 2 := by simp [V]
    refine ⟨fun y => -c * Complex.log ‖y‖, ?_, fun φ => ?_⟩
    · have h1 : LocallyIntegrable (fun y : V => ‖y‖ ^ (1 / 2 : ℝ)) :=
        (continuous_norm.rpow_const fun _ => Or.inr (by norm_num)).locallyIntegrable
      have h2 : LocallyIntegrable (fun y : V => ‖y‖ ^ (-(1 / 2 : ℝ))) := by
        refine locallyIntegrable_of_norm_le_rpow (C := 1) (α := 1 / 2) (by omega)
          (by rw [hV]; norm_num) (Eventually.of_forall fun y => ?_)
          (measurable_norm.pow_const _).aestronglyMeasurable
        rw [Real.norm_of_nonneg (by positivity), one_mul]
      have hL : LocallyIntegrable (fun y : V => Complex.log ‖y‖) := by
        refine ((h1.add h2).smul (2 : ℝ)).mono
          (Complex.measurable_ofReal.comp measurable_norm).clog.aestronglyMeasurable
          (Eventually.of_forall fun y => ?_)
        simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
        rw [Real.norm_of_nonneg (by positivity), ← Complex.ofReal_log (norm_nonneg _),
          Complex.norm_real, Real.norm_eq_abs]
        rcases eq_or_ne y 0 with rfl | hy
        · simp only [norm_zero, Real.log_zero, abs_zero]; positivity
        · have := abs_log_le_rpow_add_rpow_neg (norm_pos_iff.2 hy) (δ := 1 / 2) (by norm_num)
          linarith
      simpa only [Pi.smul_def, smul_eq_mul] using hL.smul (-c)
    · have h := fundamental_even_dim_m (V := V) (j := 0) (by simp [V]) φ
      simp only [zero_add, Function.iterate_one] at h
      rw [← h, ← integral_const_mul]
      congr 1
      funext y
      rw [neg_apply, SchwartzMap.laplacian_apply]
      ring
  · have hd : 2 < finrank ℝ V := by simp [V]; omega
    refine ⟨fun y => (-(Complex.Gamma ((finrank ℝ V : ℂ) / 2 - 1) /
      (4 * (Real.pi : ℂ) ^ ((finrank ℝ V : ℂ) / 2)))) * (‖y‖ : ℂ) ^ (2 - (finrank ℝ V : ℂ)),
      ?_, fun φ => ?_⟩
    · have hre : (2 - (finrank ℝ V : ℂ)).re ≠ 0 := by
        simp only [sub_re, re_ofNat, natCast_re]
        have : (2 : ℝ) < finrank ℝ V := by exact_mod_cast hd
        linarith
      have hP : LocallyIntegrable (fun y : V => (‖y‖ : ℂ) ^ (2 - (finrank ℝ V : ℂ))) := by
        refine locallyIntegrable_of_norm_le_rpow (C := 1) (α := finrank ℝ V - 2)
          (by omega) (by linarith) (Eventually.of_forall fun y => ?_) ?_
        · rw [Complex.norm_cpow_eq_rpow_re_of_nonneg (norm_nonneg y) hre, one_mul]
          simp
        · exact ((Complex.continuous_ofReal.comp continuous_norm).measurable.pow_const
            _).aestronglyMeasurable
      simpa only [Pi.smul_def, smul_eq_mul] using hP.smul
        (-(Complex.Gamma ((finrank ℝ V : ℂ) / 2 - 1) /
          (4 * (Real.pi : ℂ) ^ ((finrank ℝ V : ℂ) / 2))))
    · have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
      have h := integral_newtonKernel_mul_laplacian (V := V) hd φ
      simp only [SchwartzMap.laplacian_apply] at h
      exact h

/-- **Poisson's equation in `z̃` with a holomorphic parameter.** On `ℂ^{n+1}`, `n ≥ 1`, for `f`
smooth on the open polydisc `D = ∏ⱼ B(cⱼ, Rⱼ)` and radii `0 < R'ⱼ < Rⱼ` there is a `u` smooth on
`ℂ^{n+1}` with `∑_{j<n} ∂ⱼ∂̄ⱼu = f` on `D' = ∏ⱼ B(cⱼ, R'ⱼ)`; if `∂̄_n f = 0` on `D` then
`∂̄_n u = 0` on `D'`, and if `∂_n f = 0` on `D` then `∂_n u = 0` on `D'`. -/
theorem exists_poisson_param {n : ℕ} (hn : 1 ≤ n) {c : Fin (n + 1) → ℂ} {R R' : Fin (n + 1) → ℝ}
    (hR' : ∀ i, 0 < R' i) (hRR : ∀ i, R' i < R i) {f : (Fin (n + 1) → ℂ) → ℂ}
    (hf : ContDiffOn ℝ ∞ f (openPolydisc c R)) :
    ∃ u : (Fin (n + 1) → ℂ) → ℂ, ContDiff ℝ ∞ u ∧
      (∀ z ∈ openPolydisc c R', ∑ j : Fin n,
        partialDel (fun w => partialDbar u j.castSucc w) j.castSucc z = f z) ∧
      ((∀ z ∈ openPolydisc c R, partialDbar f (Fin.last n) z = 0) →
        ∀ z ∈ openPolydisc c R', partialDbar u (Fin.last n) z = 0) ∧
      ((∀ z ∈ openPolydisc c R, partialDel f (Fin.last n) z = 0) →
        ∀ z ∈ openPolydisc c R', partialDel u (Fin.last n) z = 0) := by
  obtain ⟨K, hK, hKΔ⟩ := exists_fundamental hn
  set A := sliceMap n
  set C := ‖((realEquiv n).symm : (Fin n → ℂ) →L[ℝ] EuclideanSpace ℝ (Fin (n + n)))‖
  have hA : ∀ t, ‖t‖ ≤ C * ‖A t‖ := norm_le_norm_sliceMap
  have hC : 0 ≤ C := norm_nonneg _
  -- the cutoff
  set Rm : Fin (n + 1) → ℝ := fun i => (R i + R' i) / 2
  set Ro : Fin (n + 1) → ℝ := fun i => (R i + Rm i) / 2
  have hRm' : ∀ i, R' i < Rm i := fun i => by simp only [Rm]; linarith [hRR i]
  have hRmo : ∀ i, Rm i < Ro i := fun i => by simp only [Ro, Rm]; linarith [hRR i]
  have hRoR : ∀ i, Ro i < R i := fun i => by simp only [Ro, Rm]; linarith [hRR i]
  have hRm0 : ∀ i, 0 < Rm i := fun i => (hR' i).trans (hRm' i)
  set φ : ∀ j, ContDiffBump (c j) := fun j => ⟨Rm j, Ro j, hRm0 j, hRmo j⟩
  set χ := polydiscCutoff c φ
  have hχ : ContDiff ℝ ∞ χ := contDiff_polydiscCutoff c φ
  have hχ1 : ∀ z ∈ openPolydisc c Rm, χ z = 1 := fun z hz =>
    polydiscCutoff_eq_one c φ fun j => ball_subset_closedBall (mem_openPolydisc.1 hz j)
  have hD := isOpen_openPolydisc c R
  set Cl : Set (Fin (n + 1) → ℂ) := univ.pi fun j => closedBall (c j) (Ro j)
  have hCl : IsClosed Cl := isClosed_set_pi fun j _ => isClosed_closedBall
  have hχC : ∀ y ∉ Cl, χ y = 0 := fun y hy => by
    simp only [Cl, mem_univ_pi, not_forall, mem_closedBall, not_le] at hy
    obtain ⟨j, hj⟩ := hy
    exact polydiscCutoff_eq_zero c φ hj.le
  have hClD : Cl ⊆ openPolydisc c R := fun y hy => mem_openPolydisc.2 fun j =>
    closedBall_subset_ball (hRoR j) (hy j (mem_univ j))
  set g : (Fin (n + 1) → ℂ) → ℂ := fun y => 4 * (χ y * f y)
  have hg : ContDiff ℝ ∞ g := contDiff_iff_contDiffAt.2 fun y => by
    by_cases hy : y ∈ openPolydisc c R
    · exact contDiffAt_const.mul (hχ.contDiffAt.mul (hf.contDiffAt (hD.mem_nhds hy)))
    · have hyC : y ∈ Clᶜ := fun h => hy (hClD h)
      exact contDiffAt_const.congr_of_eventuallyEq (show g =ᶠ[𝓝 y] fun _ => (0 : ℂ) from
        eventually_of_mem (hCl.isOpen_compl.mem_nhds hyC) fun x hx => by simp [g, hχC x hx])
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by simp)
  have hgc : HasCompactSupport g := (hasCompactSupport_polydiscCutoff c φ).mul_right.mul_left
  -- the derivatives of `g` in the parameter
  have hgL : ∀ w : Fin (n + 1) → ℂ, w (Fin.last n) ∈ ball (c (Fin.last n)) (Rm (Fin.last n)) →
      ∀ v : ℂ, fderiv ℝ g w (Pi.single (Fin.last n) v) =
        4 * χ w * fderiv ℝ f w (Pi.single (Fin.last n) v) := fun w hw v => by
    by_cases hwD : w ∈ openPolydisc c R
    · have hfw : DifferentiableAt ℝ f w :=
        (hf.contDiffAt (hD.mem_nhds hwD)).differentiableAt (by simp)
      have hχw : DifferentiableAt ℝ χ w := hχ.differentiable (by simp) w
      have hgw := (hχw.hasFDerivAt.mul hfw.hasFDerivAt).const_mul (4 : ℂ)
      rw [show fderiv ℝ g w = _ from hgw.fderiv]
      have h0 : fderiv ℝ χ w (Pi.single (Fin.last n) v) = 0 :=
        fderiv_polydiscCutoff_single c φ hw v
      simp only [smul_apply, add_apply, smul_eq_mul, h0]
      ring
    · have hwC : w ∈ Clᶜ := fun h => hwD (hClD h)
      have hev : g =ᶠ[𝓝 w] fun _ => (0 : ℂ) :=
        eventually_of_mem (hCl.isOpen_compl.mem_nhds hwC) fun x hx => by simp [g, hχC x hx]
      rw [hev.fderiv_eq, hχC w hwC]
      simp
  have hslice : ∀ z ∈ openPolydisc c R', ∀ t,
      (z - A t) (Fin.last n) ∈ ball (c (Fin.last n)) (Rm (Fin.last n)) := fun z hz t => by
    rw [Pi.sub_apply, sliceMap_last, sub_zero]
    exact ball_subset_ball (hRm' _).le (mem_openPolydisc.1 hz _)
  refine ⟨sliceT K A g, contDiff_sliceT hK hA hC hg hgc, fun z hz => ?_, fun hdb z hz => ?_,
    fun hdl z hz => ?_⟩
  · -- Poisson's equation
    have hdb : ∀ k, (fun w => partialDbar (sliceT K A g) k w) =
        sliceT K A (fun y => partialDbar g k y) := fun k => funext fun w =>
      partialDbar_sliceT hK hA hC hg1 hgc k w
    simp only [hdb]
    have hDb := fun k => contDiff_partialDbar hg k
    have hDbc := fun k => hasCompactSupport_partialDbar hgc k
    simp only [fun j : Fin n => partialDel_sliceT hK hA hC ((hDb j.castSucc).of_le (by simp))
      (hDbc j.castSucc) j.castSucc z]
    rw [← sliceT_sum hK hA hC _
      (fun j => (contDiff_partialDel (hDb _) _).continuous)
      (fun j => hasCompactSupport_partialDel (hDbc _) _)]
    have hsum : (fun y => ∑ j : Fin n, partialDel (fun w => partialDbar g j.castSucc w)
        j.castSucc y) = fun y => 4⁻¹ * ∑ i, fderiv ℝ (fderiv ℝ g) y
          (A (EuclideanSpace.single i 1)) (A (EuclideanSpace.single i 1)) := by
      funext y
      rw [Fin.sum_univ_add, mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [partialDel_partialDbar (hg.of_le (by simp))]
      simp only [A, sliceMap_single, realDir_castAdd, realDir_natAdd, snocZero_single]
      ring
    rw [hsum, sliceT_const_mul, sliceT_laplacian hKΔ hA hC hg hgc]
    simp only [g, hχ1 z (openPolydisc_mono (fun j => (hRm' j).le) hz)]
    ring
  · -- `∂̄_n u = 0`
    rw [partialDbar_sliceT hK hA hC hg1 hgc, sliceT]
    refine (integral_congr_ae (Eventually.of_forall fun t => ?_)).trans (integral_zero _ _)
    have hw := hslice z hz t
    change K t * partialDbar g (Fin.last n) (z - A t) = 0
    rw [partialDbar, hgL _ hw, hgL _ hw]
    by_cases hwD : z - A t ∈ openPolydisc c R
    · have h0 := hdb _ hwD
      rw [partialDbar] at h0
      linear_combination (K t * 4 * χ (z - A t)) * h0
    · rw [hχC _ fun h => hwD (hClD h)]
      ring
  · -- `∂_n u = 0`
    rw [partialDel_sliceT hK hA hC hg1 hgc, sliceT]
    refine (integral_congr_ae (Eventually.of_forall fun t => ?_)).trans (integral_zero _ _)
    have hw := hslice z hz t
    change K t * partialDel g (Fin.last n) (z - A t) = 0
    rw [partialDel, hgL _ hw, hgL _ hw]
    by_cases hwD : z - A t ∈ openPolydisc c R
    · have h0 := hdl _ hwD
      rw [partialDel] at h0
      linear_combination (K t * 4 * χ (z - A t)) * h0
    · rw [hχC _ fun h => hwD (hClD h)]
      ring

end ClassicalAnalysis.SeveralComplex
