/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Axial.Sommen
public import ClassicalAnalysis.Sphere.AxialDomain

/-!
# The Fueter–Sce and Sommen theorems on axially symmetric open sets

`Axial/FueterSce.lean` and `Axial/Sommen.lean` prove the Fueter–Sce theorem and Sommen's
generalization on all of `ℝ^{n+1}`, for coefficients `a`, `b` smooth on `ℝ × ℝ` satisfying the
axial Cauchy–Riemann equations everywhere.  [DDG23, Theorem 3.2, p. 8] states the theorem on an
axially symmetric slice domain `Ω = {(x₀, x) : (x₀, |x|) ∈ Ω₂}`, for `α + iβ` holomorphic on
`Ω₂` only.  This file proves both theorems on

`axialDomain n U = {(x₀, x) : (x₀, |x|²) ∈ U}`

for an open set `U` of the coefficient plane `(x₀, s)`, `s = |x|²`, with `a`, `b` smooth on `U`
and the Cauchy–Riemann equations on `U` only:

* `smoothCKMonogenicOnNhd_smoothCKLaplacian_iterate_smoothAxial` — **Fueter–Sce on an axially
  symmetric open set**: `Δ_{n+1}ᵐ (a(x₀, |x|²) + x b(x₀, |x|²))` is monogenic on
  `axialDomain n U`, `n = 2m + 1`;
* `smoothCKMonogenicOnNhd_smoothCKLaplacian_iterate_smoothAxialMul_polynomial` — **Sommen's
  theorem** [Som00, Theorem 1, p. 900] there: `Δ_{n+1}^{k+m} [(a + x b) Pₖ]` is monogenic on
  `axialDomain n U`;
* both with the closed forms of the global files, now as equalities on `axialDomain n U`
  (`smoothCKLaplacian_iterate_smoothAxial_eqOn_odd`,
  `smoothCKLaplacian_iterate_smoothAxialMul_eqOn_odd`), the first the case `Pₖ = 1` of the
  second: the constant `1` is monogenic and homogeneous of degree `0`
  (`smoothMonogenic_one`, `smoothEuler_one`).

`axialDomain n U` is open and invariant under the rotations of `x`, and meets the axis exactly
where `U` meets `s = 0`; `U` may avoid the axis altogether.  Every open set `Ω` invariant under
the rotations of `x` is of this form, with `U` the preimage of `Ω` under the continuous map
`(u, s) ↦ (u, √(max s 0) e₁)`; `ClassicalAnalysis/Sphere/AxialDomain.lean` defines `axialDomain` and
proves it, and `Axial/Domain.lean` restates the theorems.

## Local monogenicity in `ℝ^{n+1}`

`Smooth/Local.lean` formalizes local monogenicity for the spatial Dirac operator on
`ℝⁿ`: `SmoothMonogenicAt f x` is `CliffordSmoothAt f x ∧ smoothDirac f x = 0`, and
`SmoothMonogenicOnNhd f Ω` asks it at every point of `Ω`.  The Fueter–Sce functions live on
`ℝ^{n+1} = ℝ × ℝⁿ` and are monogenic for `∂₀ + D` (`smoothCKDirac`), so this file transposes
the two definitions verbatim to that model: `SmoothCKMonogenicAt F p` is
`ContDiffAt ℝ ∞ (ckCoordinates F) p ∧ smoothCKDirac F p = 0`, and `SmoothCKMonogenicOnNhd F Ω`
asks it at every point of `Ω`.  The design notes of `Smooth/Local.lean` apply unchanged: both
conjuncts are germ conditions, on an open set the predicate is "smooth on `Ω` with
`(∂₀ + D) F = 0` on `Ω`" (`smoothCKMonogenicOnNhd_iff_of_isOpen`), and on `Set.univ` it is
`CKSmooth F ∧ smoothCKDirac F = 0` (`smoothCKMonogenicOnNhd_univ`).

## The argument

The algebra is that of the global files; only the smoothness bookkeeping is local.

* The CK operators only see germs (`smoothCKLaplacian_congr_of_eventuallyEq`,
  `smoothCKDirac_congr_of_eventuallyEq`), and so do `∂₀`, `∂_s` and the radial Laplacians on the
  coefficients (`axialRadialLaplacian_eventuallyEq`).
* A function smooth on an open `U ⊆ ℝ²` agrees near each point of `U` with a globally smooth one
  (`exists_contDiff_eventuallyEq_of_contDiffOn`, the bump-function cut-off of
  `exists_contDiff_cliffordCoordinates_eventuallyEq`).  With it, the Vekua-type formulas of
  `Axial/Sommen.lean` hold on `axialDomain n U` for coefficients smooth on `U`
  (`smoothCKLaplacian_smoothAxialMul_eqOn`, `smoothCKDirac_smoothAxialMul_eqOn`), and iterate
  there (`smoothCKLaplacian_iterate_smoothAxialMul_eqOn`).
* The Cauchy–Riemann system cannot be extended off `U`, so Sce's recursion on the coefficients is
  rerun on `U` (`AxialCauchyRiemannOn`, `AxialCauchyRiemannOn.radialShift`,
  `axialRadialLaplacian_iterate_fst_eqOn`, `axialRadialLaplacian_iterate_snd_eqOn`), with Clairaut
  at each point of `U` in place of Clairaut on `ℝ²`.

The Fueter–Sce theorem is the case `k = 0`, `Q = 1` of the Sommen theorem for a smooth
monogenic right factor `Q` with `E Q = k Q`
(`smoothCKMonogenicOnNhd_smoothCKLaplacian_iterate_smoothAxialMul`).

## Scope

`Q` is smooth on all of `ℝⁿ`.  The entry point from `α + iβ` itself on a complex domain `Ω₂`
(Whitney, as in `Axial/FueterSce.lean`) is not formalized, nor is the even-dimensional case.
-/

@[expose] public section

open scoped BigOperators ContDiff Topology

noncomputable section

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

/-! ### Local monogenicity in `ℝ^{n+1}` -/

/-- A Clifford-valued function on `ℝ^{n+1}` is **monogenic at `p`** when its coordinate
representation is `C^∞` at `p` and `(∂₀ + D) F` vanishes at `p`: `SmoothMonogenicAt` for the
operator `smoothCKDirac`.  The smoothness conjunct is load-bearing, `smoothCKDirac` being total. -/
def SmoothCKMonogenicAt (F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n)
    (p : ℝ × EuclideanPoint n) : Prop :=
  ContDiffAt ℝ ∞ (ckCoordinates F) p ∧ smoothCKDirac F p = 0

/-- A Clifford-valued function on `ℝ^{n+1}` is **monogenic on a neighbourhood of `Ω`** when it
is monogenic at every point of `Ω`: `SmoothMonogenicOnNhd` for `smoothCKDirac`. -/
def SmoothCKMonogenicOnNhd (F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n)
    (Ω : Set (ℝ × EuclideanPoint n)) : Prop :=
  ∀ p ∈ Ω, SmoothCKMonogenicAt F p

/-- On an open set, monogenicity on a neighbourhood is "smooth on `Ω`, with `(∂₀ + D) F = 0` on
`Ω`". -/
theorem smoothCKMonogenicOnNhd_iff_of_isOpen {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    {Ω : Set (ℝ × EuclideanPoint n)} (hΩ : IsOpen Ω) :
    SmoothCKMonogenicOnNhd F Ω ↔
      ContDiffOn ℝ ∞ (ckCoordinates F) Ω ∧ Set.EqOn (smoothCKDirac F) 0 Ω := by
  rw [hΩ.contDiffOn_iff]
  exact ⟨fun h => ⟨fun p hp => (h p hp).1, fun p hp => (h p hp).2⟩,
    fun h p hp => ⟨h.1 hp, h.2 hp⟩⟩

/-- **Local monogenicity on `Set.univ` is global**: `CKSmooth F` and `(∂₀ + D) F = 0`. -/
theorem smoothCKMonogenicOnNhd_univ {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} :
    SmoothCKMonogenicOnNhd F Set.univ ↔ CKSmooth F ∧ smoothCKDirac F = 0 := by
  rw [smoothCKMonogenicOnNhd_iff_of_isOpen isOpen_univ, contDiffOn_univ, Set.eqOn_univ]
  rfl

/-- Monogenicity on a neighbourhood is monotone in the set. -/
theorem SmoothCKMonogenicOnNhd.mono {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    {Ω Ω' : Set (ℝ × EuclideanPoint n)} (hF : SmoothCKMonogenicOnNhd F Ω) (h : Ω' ⊆ Ω) :
    SmoothCKMonogenicOnNhd F Ω' :=
  fun p hp => hF p (h hp)

/-! ### Translation in `x₀` -/

/-- `∂₀` commutes with the translation `x₀ ↦ x₀ + c`. -/
theorem smoothCKTimeDerivative_comp_add_const
    (F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n) (c : ℝ) (p : ℝ × EuclideanPoint n) :
    smoothCKTimeDerivative (fun q => F (q.1 + c, q.2)) p =
      smoothCKTimeDerivative F (p.1 + c, p.2) := by
  simp only [smoothCKTimeDerivative]
  congr 1
  funext s
  exact deriv_comp_add_const
    (f := fun t => euclideanCliffordCoordinateEquiv n (F (t, p.2)) s) c p.1

/-- `D` commutes with the translation `x₀ ↦ x₀ + c`. -/
theorem smoothCKDirac_comp_add_const
    (F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n) (c : ℝ) (p : ℝ × EuclideanPoint n) :
    smoothCKDirac (fun q => F (q.1 + c, q.2)) p = smoothCKDirac F (p.1 + c, p.2) := by
  simp only [smoothCKDirac]
  rw [smoothCKTimeDerivative_comp_add_const]
  rfl

/-- **Translation in `x₀` preserves monogenicity**: if `F` is monogenic at `(x₀ + c, x)`, then
`F(· + c, ·)` is monogenic at `(x₀, x)`. -/
theorem SmoothCKMonogenicAt.comp_add_const
    {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} {c : ℝ} {p : ℝ × EuclideanPoint n}
    (hF : SmoothCKMonogenicAt F (p.1 + c, p.2)) :
    SmoothCKMonogenicAt (fun q => F (q.1 + c, q.2)) p := by
  refine ⟨?_, by rw [smoothCKDirac_comp_add_const]; exact hF.2⟩
  have hc : ckCoordinates (fun q => F (q.1 + c, q.2)) =
      ckCoordinates F ∘ fun q : ℝ × EuclideanPoint n => (q.1 + c, q.2) := rfl
  rw [hc]
  exact hF.1.comp p (by fun_prop)

/-! ### Axially symmetric open sets -/

/-! ### The CK operators are local -/

section Locality

variable {F G : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} {p : ℝ × EuclideanPoint n}

/-- `∂₀` only sees the germ of its argument. -/
theorem smoothCKTimeDerivative_congr_of_eventuallyEq (h : F =ᶠ[𝓝 p] G) :
    smoothCKTimeDerivative F p = smoothCKTimeDerivative G p := by
  obtain ⟨t, x⟩ := p
  have ht : Filter.Tendsto (fun t' : ℝ => (t', x)) (𝓝 t) (𝓝 (t, x)) :=
    (continuous_id.prodMk continuous_const).tendsto t
  simp only [smoothCKTimeDerivative]
  congr 1
  funext s
  refine Filter.EventuallyEq.deriv_eq ?_
  filter_upwards [ht.eventually h] with t' ht'
  rw [ht']

/-- `∂₀` preserves germ equality. -/
theorem smoothCKTimeDerivative_eventuallyEq (h : F =ᶠ[𝓝 p] G) :
    smoothCKTimeDerivative F =ᶠ[𝓝 p] smoothCKTimeDerivative G := by
  filter_upwards [h.eventuallyEq_nhds] with p' hp'
  exact smoothCKTimeDerivative_congr_of_eventuallyEq hp'

/-- The slice of a germ is a germ. -/
private theorem slice_eventuallyEq (h : F =ᶠ[𝓝 p] G) :
    (fun y => F (p.1, y)) =ᶠ[𝓝 p.2] fun y => G (p.1, y) := by
  obtain ⟨t, x⟩ := p
  have hx : Filter.Tendsto (fun y : EuclideanPoint n => (t, y)) (𝓝 x) (𝓝 (t, x)) :=
    (continuous_const.prodMk continuous_id).tendsto x
  exact hx.eventually h

/-- The spatial Dirac operator only sees the germ of its argument. -/
theorem smoothCKSpatialDirac_congr_of_eventuallyEq (h : F =ᶠ[𝓝 p] G) :
    smoothCKSpatialDirac F p = smoothCKSpatialDirac G p :=
  smoothDirac_congr_of_eventuallyEq (slice_eventuallyEq h)

/-- `∂₀ + D` only sees the germ of its argument. -/
theorem smoothCKDirac_congr_of_eventuallyEq (h : F =ᶠ[𝓝 p] G) :
    smoothCKDirac F p = smoothCKDirac G p := by
  rw [smoothCKDirac, smoothCKDirac, smoothCKTimeDerivative_congr_of_eventuallyEq h,
    smoothCKSpatialDirac_congr_of_eventuallyEq h]

/-- `Δ_{n+1}` only sees the germ of its argument. -/
theorem smoothCKLaplacian_congr_of_eventuallyEq (h : F =ᶠ[𝓝 p] G) :
    smoothCKLaplacian F p = smoothCKLaplacian G p := by
  rw [smoothCKLaplacian, smoothCKLaplacian,
    smoothCKTimeDerivative_congr_of_eventuallyEq (smoothCKTimeDerivative_eventuallyEq h),
    smoothLaplacian_congr_of_eventuallyEq (slice_eventuallyEq h)]

/-- `∂₀` anticommutes with the reflection `(x₀, x) ↦ (−x₀, x)`. -/
theorem smoothCKTimeDerivative_comp_neg
    (F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n) (p : ℝ × EuclideanPoint n) :
    smoothCKTimeDerivative (fun q => F (-q.1, q.2)) p =
      -smoothCKTimeDerivative F (-p.1, p.2) := by
  simp only [smoothCKTimeDerivative]
  rw [← map_neg]
  congr 1
  funext s
  rw [Pi.neg_apply]
  exact deriv_comp_neg (f := fun t => euclideanCliffordCoordinateEquiv n (F (t, p.2)) s) p.1

/-- The reflection `(x₀, x) ↦ (−x₀, x)` keeps differentiability. -/
theorem differentiableAt_reflect {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    {p : ℝ × EuclideanPoint n} (hF : DifferentiableAt ℝ (ckCoordinates F) (-p.1, p.2)) :
    DifferentiableAt ℝ (ckCoordinates fun q => F (-q.1, q.2)) p := by
  have h1 : DifferentiableAt ℝ (fun q : ℝ × EuclideanPoint n => ((-q.1, q.2) : ℝ × EuclideanPoint n))
      p := (differentiableAt_fst.neg).prodMk differentiableAt_snd
  exact DifferentiableAt.comp (g := ckCoordinates F) p hF h1

end Locality

/-! ### Coefficients smooth on an open set -/

section Coefficients

variable {U : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ} {q : ℝ × ℝ}

/-- **A coefficient `C^k` on an open set agrees near each of its points with a global `C^k`
one**, every order `k`: the bump-function cut-off of
`exists_contDiff_cliffordCoordinates_eventuallyEq`, on the coefficient plane. -/
theorem exists_contDiff_eventuallyEq_of_contDiffOn {k : ℕ∞} (hg : ContDiffOn ℝ k g U)
    (hU : IsOpen U) (hq : q ∈ U) : ∃ g' : ℝ × ℝ → ℝ, ContDiff ℝ k g' ∧ g =ᶠ[𝓝 q] g' := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hU q hq
  set φ : ContDiffBump q :=
    { rIn := r / 4
      rOut := r / 2
      rIn_pos := by linarith
      rIn_lt_rOut := by linarith } with hφ
  set G : ℝ × ℝ → ℝ := Set.indicator U (fun y => φ y * g y) with hG
  have hGsmooth : ContDiff ℝ k G := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ U
    · have hlocal : G =ᶠ[𝓝 y] fun z => φ z * g z :=
        Filter.eventuallyEq_of_mem (hU.mem_nhds hy) fun z hz => Set.indicator_of_mem hz _
      exact ContDiffAt.congr_of_eventuallyEq
        (φ.contDiff.contDiffAt.mul (hg.contDiffAt (hU.mem_nhds hy))) hlocal
    · have hout : ∀ z ∉ Metric.closedBall q φ.rOut, G z = 0 := by
        intro z hz
        have hdist : φ.rOut ≤ dist z q := by
          simp only [Metric.mem_closedBall, not_le] at hz
          exact hz.le
        have hzφ : φ z = 0 := φ.zero_of_le_dist hdist
        by_cases hzU : z ∈ U
        · rw [hG, Set.indicator_of_mem hzU, hzφ, zero_mul]
        · rw [hG, Set.indicator_of_notMem hzU]
      have hlt : φ.rOut < r := by
        rw [hφ]
        linarith
      have hy' : y ∉ Metric.closedBall q φ.rOut := fun hmem =>
        hy (hball (Metric.closedBall_subset_ball hlt hmem))
      have hlocal : G =ᶠ[𝓝 y] fun _ => (0 : ℝ) :=
        Filter.eventuallyEq_of_mem (Metric.isClosed_closedBall.isOpen_compl.mem_nhds hy') hout
      exact ContDiffAt.congr_of_eventuallyEq contDiffAt_const hlocal
  refine ⟨G, hGsmooth, ?_⟩
  filter_upwards [φ.eventuallyEq_one, hU.mem_nhds hq] with y hy1 hyU
  simp [hG, Set.indicator_of_mem hyU, hy1]

/-- `∂₀` preserves germ equality. -/
theorem axialTimeDeriv_eventuallyEq (h : f =ᶠ[𝓝 q] g) :
    axialTimeDeriv f =ᶠ[𝓝 q] axialTimeDeriv g := by
  filter_upwards [h.fderiv (𝕜 := ℝ)] with q' hq'
  simp only [axialTimeDeriv, hq']

/-- `∂_s` preserves germ equality. -/
theorem axialRadialDeriv_eventuallyEq (h : f =ᶠ[𝓝 q] g) :
    axialRadialDeriv f =ᶠ[𝓝 q] axialRadialDeriv g := by
  filter_upwards [h.fderiv (𝕜 := ℝ)] with q' hq'
  simp only [axialRadialDeriv, hq']

/-- `L_ν` preserves germ equality. -/
theorem axialRadialLaplacian_eventuallyEq (ν : ℝ) (h : f =ᶠ[𝓝 q] g) :
    axialRadialLaplacian ν f =ᶠ[𝓝 q] axialRadialLaplacian ν g := by
  filter_upwards [axialTimeDeriv_eventuallyEq (axialTimeDeriv_eventuallyEq h),
    axialRadialDeriv_eventuallyEq h,
    axialRadialDeriv_eventuallyEq (axialRadialDeriv_eventuallyEq h)] with q' h1 h2 h3
  simp only [axialRadialLaplacian, h1, h2, h3]

/-- Equality on an open set is a germ equality at each of its points. -/
private theorem eventuallyEq_of_eqOn (hU : IsOpen U) (h : Set.EqOn f g U) (hq : q ∈ U) :
    f =ᶠ[𝓝 q] g :=
  h.eventuallyEq_of_mem (hU.mem_nhds hq)

/-- `∂₀` preserves equality on an open set. -/
theorem axialTimeDeriv_eqOn (hU : IsOpen U) (h : Set.EqOn f g U) :
    Set.EqOn (axialTimeDeriv f) (axialTimeDeriv g) U :=
  fun _ hq => (axialTimeDeriv_eventuallyEq (eventuallyEq_of_eqOn hU h hq)).eq_of_nhds

/-- `∂_s` preserves equality on an open set. -/
theorem axialRadialDeriv_eqOn (hU : IsOpen U) (h : Set.EqOn f g U) :
    Set.EqOn (axialRadialDeriv f) (axialRadialDeriv g) U :=
  fun _ hq => (axialRadialDeriv_eventuallyEq (eventuallyEq_of_eqOn hU h hq)).eq_of_nhds

/-- `L_ν` preserves equality on an open set. -/
theorem axialRadialLaplacian_eqOn (ν : ℝ) (hU : IsOpen U) (h : Set.EqOn f g U) :
    Set.EqOn (axialRadialLaplacian ν f) (axialRadialLaplacian ν g) U :=
  fun _ hq => (axialRadialLaplacian_eventuallyEq ν (eventuallyEq_of_eqOn hU h hq)).eq_of_nhds

/-- `∂₀` keeps coefficients smooth on an open set. -/
theorem contDiffOn_axialTimeDeriv_of_isOpen (hg : ContDiffOn ℝ ∞ g U) (hU : IsOpen U) :
    ContDiffOn ℝ ∞ (axialTimeDeriv g) U :=
  (hg.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const

/-- `∂_s` keeps coefficients smooth on an open set. -/
theorem contDiffOn_axialRadialDeriv_of_isOpen (hg : ContDiffOn ℝ ∞ g U) (hU : IsOpen U) :
    ContDiffOn ℝ ∞ (axialRadialDeriv g) U :=
  (hg.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const

/-- `∂_sʲ` keeps coefficients smooth on an open set. -/
theorem contDiffOn_axialRadialDeriv_iterate_of_isOpen (hg : ContDiffOn ℝ ∞ g U)
    (hU : IsOpen U) (j : ℕ) : ContDiffOn ℝ ∞ (axialRadialDeriv^[j] g) U := by
  induction j with
  | zero => exact hg
  | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact contDiffOn_axialRadialDeriv_of_isOpen ih hU

/-- `L_ν` keeps coefficients smooth on an open set. -/
theorem contDiffOn_axialRadialLaplacian_of_isOpen (hg : ContDiffOn ℝ ∞ g U) (hU : IsOpen U)
    (ν : ℝ) : ContDiffOn ℝ ∞ (axialRadialLaplacian ν g) U :=
  ((contDiffOn_axialTimeDeriv_of_isOpen (contDiffOn_axialTimeDeriv_of_isOpen hg hU) hU).add
    (contDiffOn_const.mul (contDiffOn_axialRadialDeriv_of_isOpen hg hU))).add
    ((contDiffOn_const.mul contDiffOn_snd).mul
      (contDiffOn_axialRadialDeriv_of_isOpen (contDiffOn_axialRadialDeriv_of_isOpen hg hU) hU))

/-- `L_νʲ` keeps coefficients smooth on an open set. -/
theorem contDiffOn_axialRadialLaplacian_iterate_of_isOpen (hg : ContDiffOn ℝ ∞ g U)
    (hU : IsOpen U) (ν : ℝ) (j : ℕ) : ContDiffOn ℝ ∞ ((axialRadialLaplacian ν)^[j] g) U := by
  induction j with
  | zero => exact hg
  | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact contDiffOn_axialRadialLaplacian_of_isOpen ih hU ν

private theorem differentiableAt_of_contDiffOn_isOpen (hg : ContDiffOn ℝ ∞ g U) (hU : IsOpen U)
    (hq : q ∈ U) : DifferentiableAt ℝ g q :=
  (hg.contDiffAt (hU.mem_nhds hq)).differentiableAt (by simp)

/-- `∂₀(K g) = K ∂₀g` at a point of differentiability. -/
theorem axialTimeDeriv_const_mul_apply (hg : DifferentiableAt ℝ g q) (K : ℝ) :
    axialTimeDeriv (fun q => K * g q) q = K * axialTimeDeriv g q := by
  obtain ⟨t, s⟩ := q
  exact axialTimeDeriv_eq_of_hasDerivAt (hg.const_mul K)
    ((hasDerivAt_axialTimeDeriv hg).const_mul K)

/-- `∂_s(K g) = K ∂_s g` at a point of differentiability. -/
theorem axialRadialDeriv_const_mul_apply (hg : DifferentiableAt ℝ g q) (K : ℝ) :
    axialRadialDeriv (fun q => K * g q) q = K * axialRadialDeriv g q := by
  obtain ⟨t, s⟩ := q
  exact axialRadialDeriv_eq_of_hasDerivAt (hg.const_mul K)
    ((hasDerivAt_axialRadialDeriv hg).const_mul K)

private theorem differentiableAt_weighted (hf : DifferentiableAt ℝ f q)
    (hg : DifferentiableAt ℝ g q) (ν : ℝ) :
    DifferentiableAt ℝ (fun q : ℝ × ℝ => ν * f q + 2 * q.2 * g q) q :=
  ((differentiableAt_const _).mul hf).add
    (((differentiableAt_const _).mul differentiableAt_snd).mul hg)

/-- `∂₀(ν f + 2s g) = ν ∂₀f + 2s ∂₀g` at a point of differentiability. -/
theorem axialTimeDeriv_weighted_apply (hf : DifferentiableAt ℝ f q)
    (hg : DifferentiableAt ℝ g q) (ν : ℝ) :
    axialTimeDeriv (fun q => ν * f q + 2 * q.2 * g q) q =
      ν * axialTimeDeriv f q + 2 * q.2 * axialTimeDeriv g q := by
  obtain ⟨t, s⟩ := q
  exact axialTimeDeriv_eq_of_hasDerivAt (differentiableAt_weighted hf hg ν)
    (((hasDerivAt_axialTimeDeriv hf).const_mul ν).add
      ((hasDerivAt_axialTimeDeriv hg).const_mul (2 * s)))

/-- `∂_s(ν f + 2s g) = ν ∂_s f + 2g + 2s ∂_s g` at a point of differentiability. -/
theorem axialRadialDeriv_weighted_apply (hf : DifferentiableAt ℝ f q)
    (hg : DifferentiableAt ℝ g q) (ν : ℝ) :
    axialRadialDeriv (fun q => ν * f q + 2 * q.2 * g q) q =
      ν * axialRadialDeriv f q + 2 * g q + 2 * q.2 * axialRadialDeriv g q := by
  obtain ⟨t, s⟩ := q
  refine axialRadialDeriv_eq_of_hasDerivAt (differentiableAt_weighted hf hg ν) ?_
  have h := ((hasDerivAt_axialRadialDeriv hf).const_mul ν).add
    (((hasDerivAt_id s).const_mul (2 : ℝ)).mul (hasDerivAt_axialRadialDeriv hg))
  refine h.congr_deriv ?_
  simp only [id]
  ring

/-- **Clairaut at a point**: `∂₀ ∂_s g = ∂_s ∂₀ g` where `g` is `C²`. -/
theorem axialTimeDeriv_axialRadialDeriv_apply_of_contDiffAt (hg : ContDiffAt ℝ 2 g q) :
    axialTimeDeriv (axialRadialDeriv g) q = axialRadialDeriv (axialTimeDeriv g) q := by
  have hd : DifferentiableAt ℝ (fderiv ℝ g) q :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h1 : axialTimeDeriv (axialRadialDeriv g) q = fderiv ℝ (fderiv ℝ g) q (1, 0) (0, 1) := by
    unfold axialTimeDeriv axialRadialDeriv
    rw [fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  have h2 : axialRadialDeriv (axialTimeDeriv g) q = fderiv ℝ (fderiv ℝ g) q (0, 1) (1, 0) := by
    unfold axialTimeDeriv axialRadialDeriv
    rw [fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  rw [h1, h2]
  exact (hg.isSymmSndFDerivAt (by simp)).eq _ _

/-- `L_ν (K g) = K L_ν g` on an open set where `g` is smooth. -/
theorem axialRadialLaplacian_const_mul_eqOn (hg : ContDiffOn ℝ ∞ g U) (hU : IsOpen U) (ν K : ℝ) :
    Set.EqOn (axialRadialLaplacian ν (fun q => K * g q))
      (fun q => K * axialRadialLaplacian ν g q) U := by
  have hT : Set.EqOn (axialTimeDeriv fun q => K * g q) (fun q => K * axialTimeDeriv g q) U :=
    fun q hq => axialTimeDeriv_const_mul_apply (differentiableAt_of_contDiffOn_isOpen hg hU hq) K
  have hR : Set.EqOn (axialRadialDeriv fun q => K * g q) (fun q => K * axialRadialDeriv g q) U :=
    fun q hq => axialRadialDeriv_const_mul_apply (differentiableAt_of_contDiffOn_isOpen hg hU hq) K
  intro q hq
  simp only [axialRadialLaplacian]
  rw [axialTimeDeriv_eqOn hU hT hq, axialRadialDeriv_eqOn hU hR hq, hR hq,
    axialTimeDeriv_const_mul_apply
      (differentiableAt_of_contDiffOn_isOpen (contDiffOn_axialTimeDeriv_of_isOpen hg hU) hU hq) K,
    axialRadialDeriv_const_mul_apply
      (differentiableAt_of_contDiffOn_isOpen (contDiffOn_axialRadialDeriv_of_isOpen hg hU) hU hq) K]
  ring

end Coefficients

/-! ### The axial Cauchy–Riemann system on an open set -/

/-- **The axial Cauchy–Riemann system of weight `ν` on `U`**: `AxialCauchyRiemann` at the points
of `U` only. -/
def AxialCauchyRiemannOn (ν : ℝ) (a b : ℝ × ℝ → ℝ) (U : Set (ℝ × ℝ)) : Prop :=
  (∀ q ∈ U, axialTimeDeriv a q = ν * b q + 2 * q.2 * axialRadialDeriv b q) ∧
    ∀ q ∈ U, axialTimeDeriv b q = -(2 * axialRadialDeriv a q)

/-- The global system holds on every set. -/
theorem AxialCauchyRiemann.axialCauchyRiemannOn {ν : ℝ} {a b : ℝ × ℝ → ℝ}
    (h : AxialCauchyRiemann ν a b) (U : Set (ℝ × ℝ)) : AxialCauchyRiemannOn ν a b U :=
  ⟨fun q _ => h.1 q, fun q _ => h.2 q⟩

section CauchyRiemannOn

variable {U : Set (ℝ × ℝ)} {a b : ℝ × ℝ → ℝ}

/-- The system on `U` is linear. -/
theorem AxialCauchyRiemannOn.const_mul {ν : ℝ} (h : AxialCauchyRiemannOn ν a b U)
    (hU : IsOpen U) (ha : ContDiffOn ℝ ∞ a U) (hb : ContDiffOn ℝ ∞ b U) (K : ℝ) :
    AxialCauchyRiemannOn ν (fun q => K * a q) (fun q => K * b q) U := by
  refine ⟨fun q hq => ?_, fun q hq => ?_⟩
  · rw [axialTimeDeriv_const_mul_apply (differentiableAt_of_contDiffOn_isOpen ha hU hq),
      axialRadialDeriv_const_mul_apply (differentiableAt_of_contDiffOn_isOpen hb hU hq), h.1 q hq]
    ring
  · rw [axialTimeDeriv_const_mul_apply (differentiableAt_of_contDiffOn_isOpen hb hU hq),
      axialRadialDeriv_const_mul_apply (differentiableAt_of_contDiffOn_isOpen ha hU hq), h.2 q hq]
    ring

/-- **The weight shift on `U`**: if `(a, b)` has weight `ν` on the open set `U`, then
`(∂_s a, ∂_s b)` has weight `ν + 2` there — `AxialCauchyRiemann.radialShift` with Clairaut at
each point of `U`. -/
theorem AxialCauchyRiemannOn.radialShift {ν : ℝ} (h : AxialCauchyRiemannOn ν a b U)
    (hU : IsOpen U) (ha : ContDiffOn ℝ ∞ a U) (hb : ContDiffOn ℝ ∞ b U) :
    AxialCauchyRiemannOn (ν + 2) (axialRadialDeriv a) (axialRadialDeriv b) U := by
  have hTa : Set.EqOn (axialTimeDeriv a) (fun q => ν * b q + 2 * q.2 * axialRadialDeriv b q) U :=
    fun q hq => h.1 q hq
  have hTb : Set.EqOn (axialTimeDeriv b) (fun q => -2 * axialRadialDeriv a q) U :=
    fun q hq => by rw [h.2 q hq]; ring
  refine ⟨fun q hq => ?_, fun q hq => ?_⟩
  · rw [axialTimeDeriv_axialRadialDeriv_apply_of_contDiffAt
        ((ha.contDiffAt (hU.mem_nhds hq)).of_le (by simp)),
      axialRadialDeriv_eqOn hU hTa hq,
      axialRadialDeriv_weighted_apply (differentiableAt_of_contDiffOn_isOpen hb hU hq)
        (differentiableAt_of_contDiffOn_isOpen (contDiffOn_axialRadialDeriv_of_isOpen hb hU) hU hq)]
    ring
  · rw [axialTimeDeriv_axialRadialDeriv_apply_of_contDiffAt
        ((hb.contDiffAt (hU.mem_nhds hq)).of_le (by simp)),
      axialRadialDeriv_eqOn hU hTb hq,
      axialRadialDeriv_const_mul_apply
        (differentiableAt_of_contDiffOn_isOpen (contDiffOn_axialRadialDeriv_of_isOpen ha hU) hU hq)]
    ring

/-- `(∂_sʲ a, ∂_sʲ b)` has weight `ν + 2j` on `U`. -/
theorem AxialCauchyRiemannOn.radialShift_iterate {ν : ℝ} (h : AxialCauchyRiemannOn ν a b U)
    (hU : IsOpen U) (ha : ContDiffOn ℝ ∞ a U) (hb : ContDiffOn ℝ ∞ b U) (j : ℕ) :
    AxialCauchyRiemannOn (ν + 2 * j) (axialRadialDeriv^[j] a) (axialRadialDeriv^[j] b) U := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      have h' := ih.radialShift hU (contDiffOn_axialRadialDeriv_iterate_of_isOpen ha hU j)
        (contDiffOn_axialRadialDeriv_iterate_of_isOpen hb hU j)
      convert h' using 1
      push_cast
      ring

/-- **`L_ν a = 2(ν − c) ∂_s a` on `U`** for a pair of weight `c` on `U`. -/
theorem axialRadialLaplacian_fst_eqOn {c : ℝ} (h : AxialCauchyRiemannOn c a b U) (hU : IsOpen U)
    (ha : ContDiffOn ℝ ∞ a U) (hb : ContDiffOn ℝ ∞ b U) (ν : ℝ) :
    Set.EqOn (axialRadialLaplacian ν a) (fun q => 2 * (ν - c) * axialRadialDeriv a q) U := by
  have hTa : Set.EqOn (axialTimeDeriv a) (fun q => c * b q + 2 * q.2 * axialRadialDeriv b q) U :=
    fun q hq => h.1 q hq
  have h' := h.radialShift hU ha hb
  intro q hq
  simp only [axialRadialLaplacian]
  rw [axialTimeDeriv_eqOn hU hTa hq,
    axialTimeDeriv_weighted_apply (differentiableAt_of_contDiffOn_isOpen hb hU hq)
      (differentiableAt_of_contDiffOn_isOpen (contDiffOn_axialRadialDeriv_of_isOpen hb hU) hU hq),
    h.2 q hq, h'.2 q hq]
  ring

/-- **`L_ν b = 2(ν − c − 2) ∂_s b` on `U`** for a pair of weight `c` on `U`. -/
theorem axialRadialLaplacian_snd_eqOn {c : ℝ} (h : AxialCauchyRiemannOn c a b U) (hU : IsOpen U)
    (ha : ContDiffOn ℝ ∞ a U) (hb : ContDiffOn ℝ ∞ b U) (ν : ℝ) :
    Set.EqOn (axialRadialLaplacian ν b) (fun q => 2 * (ν - c - 2) * axialRadialDeriv b q) U := by
  have hTb : Set.EqOn (axialTimeDeriv b) (fun q => -2 * axialRadialDeriv a q) U :=
    fun q hq => by rw [h.2 q hq]; ring
  have h' := h.radialShift hU ha hb
  intro q hq
  simp only [axialRadialLaplacian]
  rw [axialTimeDeriv_eqOn hU hTb hq,
    axialTimeDeriv_const_mul_apply
      (differentiableAt_of_contDiffOn_isOpen (contDiffOn_axialRadialDeriv_of_isOpen ha hU) hU hq),
    h'.1 q hq]
  ring

/-- **Sce's recursion on the first coefficient, on `U`**:
`L_νʲ a = ∏_{t<j} 2(ν − c − 2t) · ∂_sʲ a` on `U`. -/
theorem axialRadialLaplacian_iterate_fst_eqOn {c : ℝ} (h : AxialCauchyRiemannOn c a b U)
    (hU : IsOpen U) (ha : ContDiffOn ℝ ∞ a U) (hb : ContDiffOn ℝ ∞ b U) (ν : ℝ) (j : ℕ) :
    Set.EqOn ((axialRadialLaplacian ν)^[j] a)
      (fun q => (∏ t ∈ Finset.range j, 2 * (ν - c - 2 * t)) * axialRadialDeriv^[j] a q) U := by
  induction j with
  | zero => intro q _; simp
  | succ j ih =>
      have hA := contDiffOn_axialRadialDeriv_iterate_of_isOpen ha hU j
      have hB := contDiffOn_axialRadialDeriv_iterate_of_isOpen hb hU j
      intro q hq
      rw [Function.iterate_succ_apply', axialRadialLaplacian_eqOn ν hU ih hq,
        axialRadialLaplacian_const_mul_eqOn hA hU ν _ hq]
      beta_reduce
      rw [        axialRadialLaplacian_fst_eqOn (h.radialShift_iterate hU ha hb j) hU hA hB ν hq,
        Function.iterate_succ_apply', Finset.prod_range_succ]
      ring

/-- **Sce's recursion on the second coefficient, on `U`**:
`L_νʲ b = ∏_{t<j} 2(ν − c − 2 − 2t) · ∂_sʲ b` on `U`. -/
theorem axialRadialLaplacian_iterate_snd_eqOn {c : ℝ} (h : AxialCauchyRiemannOn c a b U)
    (hU : IsOpen U) (ha : ContDiffOn ℝ ∞ a U) (hb : ContDiffOn ℝ ∞ b U) (ν : ℝ) (j : ℕ) :
    Set.EqOn ((axialRadialLaplacian ν)^[j] b)
      (fun q => (∏ t ∈ Finset.range j, 2 * (ν - c - 2 - 2 * t)) * axialRadialDeriv^[j] b q) U := by
  induction j with
  | zero => intro q _; simp
  | succ j ih =>
      have hA := contDiffOn_axialRadialDeriv_iterate_of_isOpen ha hU j
      have hB := contDiffOn_axialRadialDeriv_iterate_of_isOpen hb hU j
      intro q hq
      rw [Function.iterate_succ_apply', axialRadialLaplacian_eqOn ν hU ih hq,
        axialRadialLaplacian_const_mul_eqOn hB hU ν _ hq]
      beta_reduce
      rw [        axialRadialLaplacian_snd_eqOn (h.radialShift_iterate hU ha hb j) hU hA hB ν hq,
        Function.iterate_succ_apply', Finset.prod_range_succ]
      ring

end CauchyRiemannOn

/-! ### The Vekua-type formulas on `axialDomain n U` -/

section Formulas

variable {U : Set (ℝ × ℝ)} {a b : ℝ × ℝ → ℝ} {lam : ℝ}
  {Q : EuclideanPoint n → EuclideanCliffordAlgebra n}

/-- `(a + x b) Q` is `C^k` on `axialDomain n U` when `a`, `b` are `C^k` on `U`. -/
theorem contDiffOn_ckCoordinates_smoothAxialMul {k : ℕ∞} (ha : ContDiffOn ℝ k a U)
    (hb : ContDiffOn ℝ k b U) (hQ : CliffordSmooth Q) :
    ContDiffOn ℝ k (ckCoordinates (smoothAxialMul n a b Q)) (axialDomain n U) := by
  have hmaps : Set.MapsTo (fun p : ℝ × EuclideanPoint n => (p.1, euclideanNormSq p.2))
      (axialDomain n U) U := fun _ hp => hp
  have hπ := ((contDiff_axialPoint (n := n)).contDiffOn (s := axialDomain n U)).of_le
    (WithTop.coe_le_coe.2 (le_top : k ≤ ⊤))
  have hu : ContDiffOn ℝ k (fun p : ℝ × EuclideanPoint n =>
      euclideanCliffordCoordinateEquiv n (smoothAxial n a b p)) (axialDomain n U) := by
    have hfun : (fun p : ℝ × EuclideanPoint n =>
        euclideanCliffordCoordinateEquiv n (smoothAxial n a b p)) = fun p =>
        a (p.1, euclideanNormSq p.2) • euclideanCliffordCoordinateEquiv n 1 +
          b (p.1, euclideanNormSq p.2) •
            cliffordCoordinates (fun y => CliffordAlgebra.ι (euclideanQuadraticForm n) y) p.2 := by
      funext p
      simp [smoothAxial, map_add, map_smul]
    have hι : ContDiff ℝ k fun p : ℝ × EuclideanPoint n =>
        cliffordCoordinates (fun y => CliffordAlgebra.ι (euclideanQuadraticForm n) y) p.2 :=
      ((contDiff_cliffordCoordinates_linearMap
        (CliffordAlgebra.ι (euclideanQuadraticForm n))).comp contDiff_snd).of_le
          (WithTop.coe_le_coe.2 (le_top : k ≤ ⊤))
    rw [hfun]
    exact ((ha.comp hπ hmaps).smul contDiffOn_const).add ((hb.comp hπ hmaps).smul hι.contDiffOn)
  exact contDiffOn_euclideanCliffordCoordinateEquiv_mul hu
    (((hQ.comp contDiff_snd).of_le (WithTop.coe_le_coe.2 (le_top : k ≤ ⊤))).contDiffOn)

/-- Coefficients agreeing near `(x₀, |x|²)` give germ-equal functions `(a + x b) Q` near
`(x₀, x)`. -/
theorem smoothAxialMul_eventuallyEq_of_eventuallyEq {a' b' : ℝ × ℝ → ℝ}
    {p : ℝ × EuclideanPoint n} (ha : a =ᶠ[𝓝 (p.1, euclideanNormSq p.2)] a')
    (hb : b =ᶠ[𝓝 (p.1, euclideanNormSq p.2)] b') :
    smoothAxialMul n a b Q =ᶠ[𝓝 p] smoothAxialMul n a' b' Q := by
  have ht : Filter.Tendsto (fun p : ℝ × EuclideanPoint n => (p.1, euclideanNormSq p.2)) (𝓝 p)
      (𝓝 (p.1, euclideanNormSq p.2)) :=
    (contDiff_axialPoint (n := n)).continuous.tendsto p
  filter_upwards [ht.eventually ha, ht.eventually hb] with p' h1 h2
  exact smoothAxialMul_congr_apply Q h1 h2

/-- **`Δ_{n+1}(F Q) = (L_{n+2λ} a + x L_{n+2λ+2} b) Q` on `axialDomain n U`** for coefficients
smooth on `U`: `smoothCKLaplacian_smoothAxialMul`, localized. -/
theorem smoothCKLaplacian_smoothAxialMul_eqOn (hU : IsOpen U) (ha : ContDiffOn ℝ ∞ a U)
    (hb : ContDiffOn ℝ ∞ b U) (hQ : SmoothMonogenic Q) (hE : ∀ x, smoothEuler Q x = lam • Q x) :
    Set.EqOn (smoothCKLaplacian (smoothAxialMul n a b Q))
      (smoothAxialMul n (axialRadialLaplacian ((n : ℝ) + 2 * lam) a)
        (axialRadialLaplacian ((n : ℝ) + 2 * lam + 2) b) Q) (axialDomain n U) := by
  intro p hp
  obtain ⟨a', ha', haa'⟩ := exists_contDiff_eventuallyEq_of_contDiffOn ha hU hp
  obtain ⟨b', hb', hbb'⟩ := exists_contDiff_eventuallyEq_of_contDiffOn hb hU hp
  rw [smoothCKLaplacian_congr_of_eventuallyEq (smoothAxialMul_eventuallyEq_of_eventuallyEq haa' hbb'),
    smoothCKLaplacian_smoothAxialMul (ha'.of_le (by simp)) (hb'.of_le (by simp)) hQ hE]
  exact smoothAxialMul_congr_apply Q (axialRadialLaplacian_eventuallyEq _ haa').eq_of_nhds.symm
    (axialRadialLaplacian_eventuallyEq _ hbb').eq_of_nhds.symm

/-- **`(∂₀ + D)(F Q) = (ν − n − 2λ) b Q` on `axialDomain n U`** for coefficients smooth on `U`
of weight `ν` on `U`. -/
theorem smoothCKDirac_smoothAxialMul_eqOn {ν : ℝ} (h : AxialCauchyRiemannOn ν a b U)
    (hU : IsOpen U) (ha : ContDiffOn ℝ ∞ a U) (hb : ContDiffOn ℝ ∞ b U) (hQ : SmoothMonogenic Q)
    (hE : ∀ x, smoothEuler Q x = lam • Q x) :
    Set.EqOn (smoothCKDirac (smoothAxialMul n a b Q))
      (smoothAxialMul n (fun q => (ν - (n + 2 * lam)) * b q) (fun _ => 0) Q) (axialDomain n U) := by
  intro p hp
  obtain ⟨a', ha', haa'⟩ := exists_contDiff_eventuallyEq_of_contDiffOn ha hU hp
  obtain ⟨b', hb', hbb'⟩ := exists_contDiff_eventuallyEq_of_contDiffOn hb hU hp
  rw [smoothCKDirac_congr_of_eventuallyEq (smoothAxialMul_eventuallyEq_of_eventuallyEq haa' hbb'),
    smoothCKDirac_smoothAxialMul (ha'.of_le (by simp)) (hb'.of_le (by simp)) hQ hE]
  have hq : (p.1, euclideanNormSq p.2) ∈ U := hp
  refine smoothAxialMul_congr_apply Q ?_ ?_
  · rw [← (axialTimeDeriv_eventuallyEq haa').eq_of_nhds, ← hbb'.eq_of_nhds,
      ← (axialRadialDeriv_eventuallyEq hbb').eq_of_nhds, h.1 _ hq]
    ring
  · rw [← (axialTimeDeriv_eventuallyEq hbb').eq_of_nhds,
      ← (axialRadialDeriv_eventuallyEq haa').eq_of_nhds, h.2 _ hq]
    ring

/-- **Weight `n + 2λ` on `U` is monogenicity of `F Q` on `axialDomain n U`.** -/
theorem smoothCKMonogenicOnNhd_smoothAxialMul (h : AxialCauchyRiemannOn ((n : ℝ) + 2 * lam) a b U)
    (hU : IsOpen U) (ha : ContDiffOn ℝ ∞ a U) (hb : ContDiffOn ℝ ∞ b U) (hQ : SmoothMonogenic Q)
    (hE : ∀ x, smoothEuler Q x = lam • Q x) :
    SmoothCKMonogenicOnNhd (smoothAxialMul n a b Q) (axialDomain n U) := by
  rw [smoothCKMonogenicOnNhd_iff_of_isOpen (isOpen_axialDomain hU)]
  refine ⟨contDiffOn_ckCoordinates_smoothAxialMul ha hb hQ.1, fun p hp => ?_⟩
  rw [smoothCKDirac_smoothAxialMul_eqOn h hU ha hb hQ hE hp]
  simp [smoothAxialMul_apply]

/-- **`Δ_{n+1}ʲ (F Q) = (L_{n+2λ}ʲ a + x L_{n+2λ+2}ʲ b) Q` on `axialDomain n U`.** -/
theorem smoothCKLaplacian_iterate_smoothAxialMul_eqOn (hU : IsOpen U) (ha : ContDiffOn ℝ ∞ a U)
    (hb : ContDiffOn ℝ ∞ b U) (hQ : SmoothMonogenic Q) (hE : ∀ x, smoothEuler Q x = lam • Q x)
    (j : ℕ) :
    Set.EqOn (smoothCKLaplacian^[j] (smoothAxialMul n a b Q))
      (smoothAxialMul n ((axialRadialLaplacian ((n : ℝ) + 2 * lam))^[j] a)
        ((axialRadialLaplacian ((n : ℝ) + 2 * lam + 2))^[j] b) Q) (axialDomain n U) := by
  induction j with
  | zero => intro p _; rfl
  | succ j ih =>
      intro p hp
      rw [Function.iterate_succ_apply',
        smoothCKLaplacian_congr_of_eventuallyEq
          (ih.eventuallyEq_of_mem ((isOpen_axialDomain hU).mem_nhds hp)),
        smoothCKLaplacian_smoothAxialMul_eqOn hU
          (contDiffOn_axialRadialLaplacian_iterate_of_isOpen ha hU _ j)
          (contDiffOn_axialRadialLaplacian_iterate_of_isOpen hb hU _ j) hQ hE hp,
        Function.iterate_succ_apply', Function.iterate_succ_apply']

/-- **`Δ_{n+1}ʲ (F Q) = ∏_{t<j} 2(n + 2λ − c − 2t) · (∂_sʲ a + x ∂_sʲ b) Q` on `axialDomain n U`**
for a pair of weight `c` on `U`. -/
theorem smoothCKLaplacian_iterate_smoothAxialMul_eqOn_of_axialCauchyRiemannOn {c : ℝ}
    (h : AxialCauchyRiemannOn c a b U) (hU : IsOpen U) (ha : ContDiffOn ℝ ∞ a U)
    (hb : ContDiffOn ℝ ∞ b U) (hQ : SmoothMonogenic Q) (hE : ∀ x, smoothEuler Q x = lam • Q x)
    (j : ℕ) :
    Set.EqOn (smoothCKLaplacian^[j] (smoothAxialMul n a b Q))
      (smoothAxialMul n
        (fun q => (∏ t ∈ Finset.range j, 2 * ((n : ℝ) + 2 * lam - c - 2 * t)) *
          axialRadialDeriv^[j] a q)
        (fun q => (∏ t ∈ Finset.range j, 2 * ((n : ℝ) + 2 * lam - c - 2 * t)) *
          axialRadialDeriv^[j] b q) Q) (axialDomain n U) := by
  intro p hp
  have hq : (p.1, euclideanNormSq p.2) ∈ U := hp
  rw [smoothCKLaplacian_iterate_smoothAxialMul_eqOn hU ha hb hQ hE j hp]
  refine smoothAxialMul_congr_apply Q
    (axialRadialLaplacian_iterate_fst_eqOn h hU ha hb _ j hq)
    ((axialRadialLaplacian_iterate_snd_eqOn h hU ha hb _ j hq).trans ?_)
  have hprod : ∏ t ∈ Finset.range j, 2 * ((n : ℝ) + 2 * lam + 2 - c - 2 - 2 * t) =
      ∏ t ∈ Finset.range j, 2 * ((n : ℝ) + 2 * lam - c - 2 * t) :=
    Finset.prod_congr rfl fun t _ => by ring
  rw [hprod]

end Formulas

/-! ### Sommen's theorem on axially symmetric open sets -/

section Sommen

variable {U : Set (ℝ × ℝ)} {a b : ℝ × ℝ → ℝ}

/-- **Sommen's function in closed form on `axialDomain n U`**: for `n = 2m + 1`, `α + iβ`
holomorphic over `U` and `Q` smooth monogenic with `E Q = k Q`,
`Δ_{n+1}^{k+m} [(a + x b) Q] = 4^{k+m} (k+m)! (∂_s^{k+m} a + x ∂_s^{k+m} b) Q` there. -/
theorem smoothCKLaplacian_iterate_smoothAxialMul_eqOn_odd (m k : ℕ) (hU : IsOpen U)
    (ha : ContDiffOn ℝ ∞ a U) (hb : ContDiffOn ℝ ∞ b U)
    (h₀ : ∀ q ∈ U, axialTimeDeriv a q = b q + 2 * q.2 * axialRadialDeriv b q)
    (h₁ : ∀ q ∈ U, axialTimeDeriv b q = -(2 * axialRadialDeriv a q))
    {Q : EuclideanPoint (2 * m + 1) → EuclideanCliffordAlgebra (2 * m + 1)}
    (hQ : SmoothMonogenic Q) (hE : ∀ x, smoothEuler Q x = (k : ℝ) • Q x) :
    Set.EqOn (smoothCKLaplacian^[k + m] (smoothAxialMul (2 * m + 1) a b Q))
      (smoothAxialMul (2 * m + 1)
        (fun q => 4 ^ (k + m) * (k + m).factorial * axialRadialDeriv^[k + m] a q)
        (fun q => 4 ^ (k + m) * (k + m).factorial * axialRadialDeriv^[k + m] b q) Q)
      (axialDomain (2 * m + 1) U) := by
  have h : AxialCauchyRiemannOn 1 a b U := ⟨fun q hq => by rw [h₀ q hq, one_mul], h₁⟩
  have heq := smoothCKLaplacian_iterate_smoothAxialMul_eqOn_of_axialCauchyRiemannOn h hU ha hb hQ
    hE (k + m)
  rwa [prod_range_two_mul_sommen] at heq

/-- **Sommen's theorem on an axially symmetric open set, for a smooth right factor**: for odd
`n = 2m + 1`, `a`, `b` smooth on the open set `U` and satisfying the axial Cauchy–Riemann
equations of `axial_cauchyRiemann` on `U`, and `Q` smooth monogenic with `E Q = k Q`,
`Δ_{n+1}^{k+m} [(a(x₀, |x|²) + x b(x₀, |x|²)) Q(x)]` is monogenic on `axialDomain n U`. -/
theorem smoothCKMonogenicOnNhd_smoothCKLaplacian_iterate_smoothAxialMul (m k : ℕ)
    (hU : IsOpen U) (ha : ContDiffOn ℝ ∞ a U) (hb : ContDiffOn ℝ ∞ b U)
    (h₀ : ∀ q ∈ U, axialTimeDeriv a q = b q + 2 * q.2 * axialRadialDeriv b q)
    (h₁ : ∀ q ∈ U, axialTimeDeriv b q = -(2 * axialRadialDeriv a q))
    {Q : EuclideanPoint (2 * m + 1) → EuclideanCliffordAlgebra (2 * m + 1)}
    (hQ : SmoothMonogenic Q) (hE : ∀ x, smoothEuler Q x = (k : ℝ) • Q x) :
    SmoothCKMonogenicOnNhd (smoothCKLaplacian^[k + m] (smoothAxialMul (2 * m + 1) a b Q))
      (axialDomain (2 * m + 1) U) := by
  have h : AxialCauchyRiemannOn 1 a b U := ⟨fun q hq => by rw [h₀ q hq, one_mul], h₁⟩
  set K : ℝ := 4 ^ (k + m) * (k + m).factorial
  have hA := contDiffOn_axialRadialDeriv_iterate_of_isOpen ha hU (k + m)
  have hB := contDiffOn_axialRadialDeriv_iterate_of_isOpen hb hU (k + m)
  have hKA : ContDiffOn ℝ ∞ (fun q => K * axialRadialDeriv^[k + m] a q) U :=
    contDiffOn_const.mul hA
  have hKB : ContDiffOn ℝ ∞ (fun q => K * axialRadialDeriv^[k + m] b q) U :=
    contDiffOn_const.mul hB
  have hw : AxialCauchyRiemannOn (((2 * m + 1 : ℕ) : ℝ) + 2 * (k : ℝ))
      (fun q => K * axialRadialDeriv^[k + m] a q)
      (fun q => K * axialRadialDeriv^[k + m] b q) U := by
    have h' := (h.radialShift_iterate hU ha hb (k + m)).const_mul hU hA hB K
    convert h' using 1
    push_cast
    ring
  have hmono := smoothCKMonogenicOnNhd_smoothAxialMul hw hU hKA hKB hQ hE
  have heq := smoothCKLaplacian_iterate_smoothAxialMul_eqOn_odd m k hU ha hb h₀ h₁ hQ hE
  intro p hp
  have hev := heq.eventuallyEq_of_mem ((isOpen_axialDomain hU).mem_nhds hp)
  have hckev : ckCoordinates (smoothCKLaplacian^[k + m] (smoothAxialMul (2 * m + 1) a b Q)) =ᶠ[𝓝 p]
      ckCoordinates (smoothAxialMul (2 * m + 1) (fun q => K * axialRadialDeriv^[k + m] a q)
        (fun q => K * axialRadialDeriv^[k + m] b q) Q) := by
    filter_upwards [hev] with p' hp'
    simp only [ckCoordinates, hp', K]
  exact ⟨(hmono p hp).1.congr_of_eventuallyEq hckev,
    (smoothCKDirac_congr_of_eventuallyEq hev).trans (hmono p hp).2⟩

/-- **Sommen's theorem on an axially symmetric open set** [Som00, Theorem 1, p. 900], for odd
`n = 2m + 1` and `Pₖ` a homogeneous monogenic polynomial of degree `k`: if `a`, `b` are smooth
on the open set `U` of the `(x₀, s)`-plane and satisfy the axial Cauchy–Riemann equations of
`axial_cauchyRiemann` on `U`, then `Δ_{n+1}^{k+m} [(a(x₀, |x|²) + x b(x₀, |x|²)) Pₖ(x)]` is
monogenic on `axialDomain n U = {(x₀, x) : (x₀, |x|²) ∈ U}`. -/
theorem smoothCKMonogenicOnNhd_smoothCKLaplacian_iterate_smoothAxialMul_polynomial (m : ℕ)
    {k : ℕ} (hU : IsOpen U) (ha : ContDiffOn ℝ ∞ a U) (hb : ContDiffOn ℝ ∞ b U)
    (h₀ : ∀ q ∈ U, axialTimeDeriv a q = b q + 2 * q.2 * axialRadialDeriv b q)
    (h₁ : ∀ q ∈ U, axialTimeDeriv b q = -(2 * axialRadialDeriv a q))
    {P : CliffordPolynomial (2 * m + 1)} (hP : P ∈ homogeneousCliffordSubmodule (2 * m + 1) k)
    (hmono : PolynomialMonogenic P) :
    SmoothCKMonogenicOnNhd (smoothCKLaplacian^[k + m]
      (smoothAxialMul (2 * m + 1) a b (cliffordPolynomialRealize (2 * m + 1) P)))
      (axialDomain (2 * m + 1) U) :=
  smoothCKMonogenicOnNhd_smoothCKLaplacian_iterate_smoothAxialMul m k hU ha hb h₀ h₁
    (polynomialMonogenic_realize_smoothMonogenic hmono)
    (smoothEuler_cliffordPolynomialRealize_of_mem_homogeneous hP)

/-- The global Sommen theorem with its smoothness: `Δ_{n+1}^{k+m} [(a + x b) Pₖ]` is `CKSmooth`
and monogenic on `ℝ^{n+1}` — `smoothCKDirac_smoothCKLaplacian_iterate_smoothAxialMul_polynomial`
with the smoothness conjunct, as the case `U = Set.univ`. -/
theorem smoothCKMonogenicOnNhd_univ_smoothCKLaplacian_iterate_smoothAxialMul_polynomial (m : ℕ)
    {k : ℕ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (h₀ : ∀ q, axialTimeDeriv a q = b q + 2 * q.2 * axialRadialDeriv b q)
    (h₁ : ∀ q, axialTimeDeriv b q = -(2 * axialRadialDeriv a q))
    {P : CliffordPolynomial (2 * m + 1)} (hP : P ∈ homogeneousCliffordSubmodule (2 * m + 1) k)
    (hmono : PolynomialMonogenic P) :
    CKSmooth (smoothCKLaplacian^[k + m]
        (smoothAxialMul (2 * m + 1) a b (cliffordPolynomialRealize (2 * m + 1) P))) ∧
      smoothCKDirac (smoothCKLaplacian^[k + m]
        (smoothAxialMul (2 * m + 1) a b (cliffordPolynomialRealize (2 * m + 1) P))) = 0 := by
  rw [← smoothCKMonogenicOnNhd_univ, ← axialDomain_univ]
  exact smoothCKMonogenicOnNhd_smoothCKLaplacian_iterate_smoothAxialMul_polynomial m isOpen_univ
    ha.contDiffOn hb.contDiffOn (fun q _ => h₀ q) (fun q _ => h₁ q) hP hmono

end Sommen

/-! ### The Fueter–Sce theorem on axially symmetric open sets -/

section FueterSce

variable {U : Set (ℝ × ℝ)} {a b : ℝ × ℝ → ℝ}

/-- The constant `1` is smooth monogenic, homogeneous of degree `0`. -/
theorem smoothMonogenic_one : SmoothMonogenic (fun _ : EuclideanPoint n =>
    (1 : EuclideanCliffordAlgebra n)) :=
  ⟨cliffordSmooth_const _, by funext x; simp [smoothDirac, smoothPartial_const]⟩

/-- The constant `1` is homogeneous of degree `0`: its Euler operator vanishes. -/
theorem smoothEuler_one (x : EuclideanPoint n) :
    smoothEuler (fun _ : EuclideanPoint n => (1 : EuclideanCliffordAlgebra n)) x =
      ((0 : ℕ) : ℝ) • (1 : EuclideanCliffordAlgebra n) := by
  simp [smoothEuler, smoothPartial_const]

/-- **The Fueter–Sce function in closed form on `axialDomain n U`**: for `n = 2m + 1` and
`α + iβ` holomorphic over the open set `U`,
`Δ_{n+1}ᵐ (a + x b) = 4ᵐ m! (∂_sᵐ a + x ∂_sᵐ b)` on `axialDomain n U`. -/
theorem smoothCKLaplacian_iterate_smoothAxial_eqOn_odd (m : ℕ) (hU : IsOpen U)
    (ha : ContDiffOn ℝ ∞ a U) (hb : ContDiffOn ℝ ∞ b U)
    (h₀ : ∀ q ∈ U, axialTimeDeriv a q = b q + 2 * q.2 * axialRadialDeriv b q)
    (h₁ : ∀ q ∈ U, axialTimeDeriv b q = -(2 * axialRadialDeriv a q)) :
    Set.EqOn (smoothCKLaplacian^[m] (smoothAxial (2 * m + 1) a b))
      (smoothAxial (2 * m + 1) (fun q => 4 ^ m * m.factorial * axialRadialDeriv^[m] a q)
        (fun q => 4 ^ m * m.factorial * axialRadialDeriv^[m] b q))
      (axialDomain (2 * m + 1) U) := by
  have h := smoothCKLaplacian_iterate_smoothAxialMul_eqOn_odd m 0 hU ha hb h₀ h₁ smoothMonogenic_one
    smoothEuler_one
  simpa only [smoothAxialMul_one, zero_add] using h

/-- **The Fueter–Sce theorem on an axially symmetric open set** [DDG23, Theorem 3.2, p. 8], for
odd `n = 2m + 1`: if `a`, `b` are smooth on the open set `U` of the `(x₀, s)`-plane and satisfy
the axial Cauchy–Riemann equations of `axial_cauchyRiemann` on `U` — `α(x₀, r) + iβ(x₀, r) =
a(x₀, r²) + i r b(x₀, r²)` is holomorphic in `x₀ + ir` where `(x₀, r²) ∈ U` — then
`Δ_{n+1}ᵐ (a(x₀, |x|²) + x b(x₀, |x|²))`, off the axis `Δ_{n+1}^{(n−1)/2} (α + ωβ)`, is monogenic
on `axialDomain n U = {(x₀, x) : (x₀, |x|²) ∈ U}`.  At `U = Set.univ` it is
`smoothCKDirac_smoothCKLaplacian_iterate_smoothAxial` with its smoothness. -/
theorem smoothCKMonogenicOnNhd_smoothCKLaplacian_iterate_smoothAxial (m : ℕ) (hU : IsOpen U)
    (ha : ContDiffOn ℝ ∞ a U) (hb : ContDiffOn ℝ ∞ b U)
    (h₀ : ∀ q ∈ U, axialTimeDeriv a q = b q + 2 * q.2 * axialRadialDeriv b q)
    (h₁ : ∀ q ∈ U, axialTimeDeriv b q = -(2 * axialRadialDeriv a q)) :
    SmoothCKMonogenicOnNhd (smoothCKLaplacian^[m] (smoothAxial (2 * m + 1) a b))
      (axialDomain (2 * m + 1) U) := by
  have h := smoothCKMonogenicOnNhd_smoothCKLaplacian_iterate_smoothAxialMul m 0 hU ha hb h₀ h₁
    smoothMonogenic_one smoothEuler_one
  simpa only [smoothAxialMul_one, zero_add] using h

end FueterSce

open Set in
/-- `∂₀` iterated only sees the germ: functions equal on an open set have equal iterated
derivatives there. -/
theorem iterate_smoothCKTimeDerivative_congr_of_eqOn {n : ℕ}
    {F G : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} {U : Set (ℝ × EuclideanPoint n)}
    (hU : IsOpen U) (h : EqOn F G U) (j : ℕ) :
    EqOn (smoothCKTimeDerivative^[j] F) (smoothCKTimeDerivative^[j] G) U := by
  induction j with
  | zero => exact h
  | succ j ih =>
    intro p hp
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact smoothCKTimeDerivative_congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (hU.mem_nhds hp) ih)

end CliffordAnalysis
