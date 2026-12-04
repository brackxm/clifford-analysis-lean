/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Polyaxial.Block.BlockLaurent
public import CliffordAnalysis.Spherical.Polyaxial.PolyaxialSignLaurent

/-!
# `Γ_{ω_j}` and the Laurent equations for the pieces of a monogenic function on a ball

For `ℝ^m = ℝ^{m_1} × ⋯ × ℝ^{m_N}`, `m_j ≥ 1`, `m ≥ 2`, and `f` monogenic on an open set
containing `B(0, R)`, the pieces `x^σ A^σ_{(k)}` (`polySignComponent`) of the components
`Π_{(k)} f = ∑_σ x^σ A^σ_{(k)}` satisfy, on all of `B(0, R)`, the relations of
[DSS92, II.2.3.4, (2.7)–(2.9), pp. 238–239]: each is an eigenfunction of `Γ_{ω_j}`, the spherical
Dirac operator of the block `j` on functions (`smoothBlockAngular`), and the Laurent equations
`∑_j ∂_{x_j}(x^{τ ± e_j} A^{τ ± e_j}_{(k)}) = 0` hold for every `τ`.

* `tendsto_euclideanCliffordCoordinateEquiv_linearMap`,
  `euclideanCliffordCoordinateEquiv_smoothPartial_apply`,
  `tendsto_smoothPartial_of_tendstoLocallyUniformlyOn` — for functions with harmonic coordinates
  converging locally uniformly, the first derivatives converge at every point (Weierstrass,
  `tendstoLocallyUniformlyOn_fderiv_apply`), and so do real-linear combinations of them.
* `blockAngularCoeff`, `smoothBlockAngular_apply_eq_sum`, `smoothBlockDirac_apply_eq_sum` —
  `Γ_S f(x)` and `∂_{x_S} f(x)` are real-linear combinations of the `∂ᵢ f(x)`, `i ∈ S`.
* `smoothDirac_eq_sum_smoothBlockDirac` — `∂ₓ = ∑_j ∂_{x_j}` on functions.
* `harmonicOnNhd_cliffordCoordinatesL2_realize`, `polynomialMonogenic_sum_taylorPolynomial`,
  `polynomialLaplacian_eq_zero_of_polynomialMonogenic` — the partial sums
  `∑_{d<L} Π^σ_{(k)} f_d` are harmonic: the Taylor sums are monogenic, hence harmonic, and
  `Π^σ_{(k)}` commutes with the Laplacian (`polyaxialSignProjection_polynomialLaplacian`).
* `tendsto_polySignComponent` — the partial sums and their first derivatives converge at every
  point of the ball. A single piece is not monogenic, so this goes through the harmonic
  estimates rather than the monogenic ones.
* `smoothBlockAngular_polySignComponent` — **(2.7)**:
  `Γ_{ω_j}(x^σ A^σ_{(k)}) = ((−1)^{σ_j+1} k_j + σ_j (m_j − 1)) x^σ A^σ_{(k)}` on `B(0, R)`.
* `sum_smoothBlockDirac_polySignComponent_blockFlip` — **the Laurent equations (2.8)–(2.9)**:
  `∑_j ∂_{x_j}(x^{τ ± e_j} A^{τ ± e_j}_{(k)}) = 0` on `B(0, R)`.

## Deviations from the source

The domain is a ball about the origin. The operators are written in the Cartesian form
`Γ_{ω_j} = −x_j ∂_{x_j} − E_j`, which is polynomial in `x`, so (2.7) holds on the whole ball,
block axes included. The Laurent equations are stated as the vanishing of the `τ`-pieces of
`∂ₓ Π_{(k)} f`, not in the source's radial form (2.8), whose coefficients
`(∂_{r_j} + (1/r_j)(…))` act on the radial profiles `r_j^{σ_j + k_j} G(r_j²)` and are singular on
the axes; the radial form for polynomials is `polyaxialLaurentPoly`
(`Polynomial/PolyaxialLaurent.lean`), and for the components off the axes
`Polyaxial/Block/BlockLaurentRadial.lean`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Metric

open ClassicalAnalysis

namespace CliffordAnalysis

/-! ## Passing first-order operators to the limit -/

section Limits

variable {n : ℕ}

/-- A real-linear map of `Cl_{0,n}` preserves convergence, read in coordinates. -/
theorem tendsto_euclideanCliffordCoordinateEquiv_linearMap
    (T : EuclideanCliffordAlgebra n →ₗ[ℝ] EuclideanCliffordAlgebra n) {ι : Type*} {l : Filter ι}
    {a : ι → EuclideanCliffordAlgebra n} {b : EuclideanCliffordAlgebra n}
    (h : Tendsto (fun L => euclideanCliffordCoordinateEquiv n (a L)) l
      (𝓝 (euclideanCliffordCoordinateEquiv n b))) :
    Tendsto (fun L => euclideanCliffordCoordinateEquiv n (T (a L))) l
      (𝓝 (euclideanCliffordCoordinateEquiv n (T b))) := by
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : EuclideanCliffordCoordinates n →ₗ[ℝ] EuclideanCliffordCoordinates n,
      Φ = (euclideanCliffordCoordinateEquiv n).toLinearMap ∘ₗ T ∘ₗ
        (euclideanCliffordCoordinateEquiv n).symm.toLinearMap := ⟨_, rfl⟩
  have hΦa : ∀ c, Φ (euclideanCliffordCoordinateEquiv n c) =
      euclideanCliffordCoordinateEquiv n (T c) := fun c => by simp [hΦ]
  have := (Φ.continuous_of_finiteDimensional.tendsto _).comp h
  simpa only [Function.comp_def, hΦa] using this

/-- **A partial derivative of the coordinates**: if the coordinates of `g` are differentiable at
`y`, the coordinate `s` of `∂ᵢ g` at `y` is the derivative of the coordinate `s` of `g` along
`eᵢ`. -/
theorem euclideanCliffordCoordinateEquiv_smoothPartial_apply
    (g : EuclideanPoint n → EuclideanCliffordAlgebra n) {y : EuclideanSpace ℝ (Fin n)}
    (hd : DifferentiableAt ℝ (cliffordCoordinatesL2 g) y) (i : Fin n) (s : Finset (Fin n)) :
    euclideanCliffordCoordinateEquiv n (smoothPartial i g (euclideanSpaceEquiv n y)) s =
      fderiv ℝ (fun z => cliffordCoordinatesL2 g z s) y
        ((euclideanSpaceEquiv n).symm (standardBasisVector i)) := by
  obtain ⟨e, he⟩ : ∃ e, e = euclideanSpaceEquiv n := ⟨_, rfl⟩
  have hc : cliffordCoordinates g = cliffordCoordinatesL2 g ∘ e.symm := by
    funext x; simp [he, cliffordCoordinatesL2]
  have hdc : DifferentiableAt ℝ (cliffordCoordinates g) (e y) := by
    rw [hc]
    exact (by simpa using hd : DifferentiableAt ℝ (cliffordCoordinatesL2 g) (e.symm (e y))).comp
      _ e.symm.differentiableAt
  have h1 := cliffordCoordinates_smoothPartial_apply i g (e y) hdc
  have h2 : fderiv ℝ (cliffordCoordinates g) (e y) =
      (fderiv ℝ (cliffordCoordinatesL2 g) y).comp (e.symm : EuclideanPoint n →L[ℝ] _) := by
    rw [hc, e.symm.comp_right_fderiv, e.symm_apply_apply]
  have h3 : HasFDerivAt (fun z => cliffordCoordinatesL2 g z s)
      ((ContinuousLinearMap.proj s).comp (fderiv ℝ (cliffordCoordinatesL2 g) y)) y :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Finset (Fin n) => ℝ) s).hasFDerivAt.comp y
      hd.hasFDerivAt
  rw [h3.fderiv, ← he]
  change cliffordCoordinates (smoothPartial i g) (e y) s = _
  rw [h1, h2]
  rfl

/-- **First derivatives pass to the limit** ([DSS92, II.0.2.2, Theorem 2 (ii)], for harmonic
functions), `n ≥ 2`: if the coordinates of `F_L` are harmonic on an open `U` and converge
locally uniformly to those of `G`, then `∂ᵢ F_L(x) → ∂ᵢ G(x)` at every `x ∈ U`, in coordinates. -/
theorem tendsto_smoothPartial_of_tendstoLocallyUniformlyOn (hn : 2 ≤ n)
    {F : ℕ → EuclideanPoint n → EuclideanCliffordAlgebra n}
    {G : EuclideanPoint n → EuclideanCliffordAlgebra n} {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsOpen U) (hF : ∀ L, InnerProductSpace.HarmonicOnNhd (cliffordCoordinatesL2 (F L)) U)
    (hlim : TendstoLocallyUniformlyOn (fun L => cliffordCoordinatesL2 (F L))
      (cliffordCoordinatesL2 G) atTop U) {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ U)
    (i : Fin n) :
    Tendsto (fun L => euclideanCliffordCoordinateEquiv n
        (smoothPartial i (F L) (euclideanSpaceEquiv n y))) atTop
      (𝓝 (euclideanCliffordCoordinateEquiv n (smoothPartial i G (euclideanSpaceEquiv n y)))) := by
  have hFs : ∀ (s : Finset (Fin n)) L,
      InnerProductSpace.HarmonicOnNhd (fun z => cliffordCoordinatesL2 (F L) z s) U :=
    fun s L => (hF L).comp_CLM
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Finset (Fin n) => ℝ) s)
  have hlims : ∀ s : Finset (Fin n), TendstoLocallyUniformlyOn
      (fun L z => cliffordCoordinatesL2 (F L) z s) (fun z => cliffordCoordinatesL2 G z s) atTop U :=
    fun s => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Finset (Fin n) => ℝ)
      s).uniformContinuous.comp_tendstoLocallyUniformlyOn hlim
  have hGs : ∀ s : Finset (Fin n),
      InnerProductSpace.HarmonicOnNhd (fun z => cliffordCoordinatesL2 G z s) U := fun s =>
    harmonicOnNhd_of_tendstoLocallyUniformlyOn hn hU (Eventually.of_forall (hFs s)) (hlims s)
  have hdF : ∀ L, DifferentiableAt ℝ (cliffordCoordinatesL2 (F L)) y := fun L =>
    differentiableAt_pi.2 fun s => ((hFs s L) y hy).1.differentiableAt (by norm_num)
  have hdG : DifferentiableAt ℝ (cliffordCoordinatesL2 G) y :=
    differentiableAt_pi.2 fun s => ((hGs s) y hy).1.differentiableAt (by norm_num)
  refine tendsto_pi_nhds.2 fun s => ?_
  simp only [euclideanCliffordCoordinateEquiv_smoothPartial_apply _ (hdF _),
    euclideanCliffordCoordinateEquiv_smoothPartial_apply _ hdG]
  exact (tendstoLocallyUniformlyOn_fderiv_apply hn hU (Eventually.of_forall (hFs s)) (hlims s)
    _).tendsto_at hy

/-- The coefficient of `∂ᵢ f` in `Γ_S f` at `x`: `v ↦ −∑_{l ∈ S} x_l e_l eᵢ v − xᵢ v`. -/
def blockAngularCoeff (S : Finset (Fin n)) (x : EuclideanPoint n) (i : Fin n) :
    EuclideanCliffordAlgebra n →ₗ[ℝ] EuclideanCliffordAlgebra n :=
  -(∑ l ∈ S, x l •
      LinearMap.mulLeft ℝ (euclideanCliffordGenerator l * euclideanCliffordGenerator i)) -
    x i • LinearMap.id

/-- `Γ_S f(x) = ∑_{i ∈ S} (−x_S eᵢ − xᵢ) ∂ᵢ f(x)`. -/
theorem smoothBlockAngular_apply_eq_sum (S : Finset (Fin n))
    (g : EuclideanPoint n → EuclideanCliffordAlgebra n) (x : EuclideanPoint n) :
    smoothBlockAngular S g x = ∑ i ∈ S, blockAngularCoeff S x i (smoothPartial i g x) := by
  simp only [smoothBlockAngular, smoothBlockPosition, smoothBlockDirac, smoothBlockEuler,
    blockAngularCoeff, LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, LinearMap.mulLeft_apply, LinearMap.id_apply, Finset.sum_sub_distrib,
    Finset.sum_neg_distrib, Finset.mul_sum, Finset.smul_sum, mul_assoc]
  rw [Finset.sum_comm]

/-- `∂_{x_S} f(x) = ∑_{i ∈ S} eᵢ ∂ᵢ f(x)`, with real-linear coefficients. -/
theorem smoothBlockDirac_apply_eq_sum (S : Finset (Fin n))
    (g : EuclideanPoint n → EuclideanCliffordAlgebra n) (x : EuclideanPoint n) :
    smoothBlockDirac S g x =
      ∑ i ∈ S, LinearMap.mulLeft ℝ (euclideanCliffordGenerator i) (smoothPartial i g x) :=
  rfl

/-- Realized polynomials with vanishing Laplacian have harmonic coordinates. -/
theorem harmonicOnNhd_cliffordCoordinatesL2_realize {Q : CliffordPolynomial n}
    (hQ : polynomialLaplacian Q = 0) :
    InnerProductSpace.HarmonicOnNhd (cliffordCoordinatesL2 (cliffordPolynomialRealize n Q))
      Set.univ := fun _ _ =>
  harmonicAt_of_smoothLaplacian_eqOn_zero (Ω := Set.univ)
    ((cliffordPolynomialRealize_smooth Q).cliffordContDiff 2).contDiffOn isOpen_univ
    (fun x _ => by rw [smoothLaplacian_cliffordPolynomialRealize, hQ, map_zero])
    (Set.mem_univ _)

end Limits

/-! ## The pieces `x^σ A^σ_{(k)}` on the ball -/

section Pieces

variable {N : ℕ} {m : Fin N → ℕ}

/-- **`∂ₓ = ∑_j ∂_{x_j}`** on functions, the blocks `M_j` covering the coordinates. -/
theorem smoothDirac_eq_sum_smoothBlockDirac
    (F : EuclideanPoint (polyDim m) → EuclideanCliffordAlgebra (polyDim m))
    (x : EuclideanPoint (polyDim m)) :
    smoothDirac F x = ∑ j, smoothBlockDirac (polyBlock m j) F x := by
  simp only [smoothDirac, smoothBlockDirac, smul_eq_mul, euclideanCliffordGenerator]
  exact sum_eq_sum_blocks (polyBlock m) (polyBlock_disjoint m) polyBlock_cover _

/-- The Taylor sums `∑_{d<L} f_d` of a monogenic function are monogenic. -/
theorem polynomialMonogenic_sum_taylorPolynomial (hn : 2 ≤ polyDim m)
    {f : EuclideanPoint (polyDim m) → EuclideanCliffordAlgebra (polyDim m)}
    {Ω : Set (EuclideanPoint (polyDim m))} (hΩ : IsOpen Ω) (hf : CliffordContDiffOn 2 f Ω)
    (hD : Set.EqOn (smoothDirac f) 0 Ω) (h0 : euclideanSpaceEquiv (polyDim m) 0 ∈ Ω) (L : ℕ) :
    PolynomialMonogenic (∑ d ∈ Finset.range L, taylorPolynomial f 0 d) := by
  induction L with
  | zero => exact polynomialDirac_zero
  | succ L ih =>
      rw [Finset.sum_range_succ, PolynomialMonogenic, polynomialDirac_add, ih,
        ((mem_homogeneousMonogenicSubmodule _).1 (taylorPolynomial_spec hn hΩ hf hD h0 L).1).2,
        add_zero]

/-- A monogenic polynomial has vanishing Laplacian. -/
theorem polynomialLaplacian_eq_zero_of_polynomialMonogenic {n : ℕ} {Q : CliffordPolynomial n}
    (hQ : PolynomialMonogenic Q) : polynomialLaplacian Q = 0 := by
  have h := polynomialDirac_sq Q
  rw [hQ, polynomialDirac_zero, eq_comm, neg_eq_zero] at h
  exact h

section Expansion

variable (hm : ∀ j, 0 < m j) (hn : 2 ≤ polyDim m)
  {f : EuclideanPoint (polyDim m) → EuclideanCliffordAlgebra (polyDim m)}
  {Ω : Set (EuclideanPoint (polyDim m))} (hΩ : IsOpen Ω) (hf : CliffordContDiffOn 2 f Ω)
  (hD : Set.EqOn (smoothDirac f) 0 Ω) {R : ℝ}
  (hB : ball (0 : EuclideanSpace ℝ (Fin (polyDim m))) R ⊆ euclideanSpaceEquiv (polyDim m) ⁻¹' Ω)
include hm hn hΩ hf hD hB

/-- The partial sums `∑_{d<L} Π^σ_{(k)} f_d` converge to `x^σ A^σ_{(k)}` locally uniformly on
`B(0, R)`, with their first derivatives at every point of the ball, in coordinates: the partial
sums are harmonic, since `Π^σ_{(k)}` commutes with the Laplacian
(`polyaxialSignProjection_polynomialLaplacian`). -/
theorem tendsto_polySignComponent (σ : Fin N → Bool) (k : Fin N → ℕ)
    {x : EuclideanPoint (polyDim m)}
    (hx : (euclideanSpaceEquiv (polyDim m)).symm x ∈ ball 0 R) :
    Tendsto (fun L => euclideanCliffordCoordinateEquiv (polyDim m)
        (cliffordPolynomialRealize (polyDim m) (polyaxialSignProjection (polyBlock m) σ k
          (∑ d ∈ Finset.range L, taylorPolynomial f 0 d)) x)) atTop
      (𝓝 (euclideanCliffordCoordinateEquiv (polyDim m) (polySignComponent m f σ k x))) ∧
    ∀ i, Tendsto (fun L => euclideanCliffordCoordinateEquiv (polyDim m)
        (smoothPartial i (cliffordPolynomialRealize (polyDim m) (polyaxialSignProjection
          (polyBlock m) σ k (∑ d ∈ Finset.range L, taylorPolynomial f 0 d))) x)) atTop
      (𝓝 (euclideanCliffordCoordinateEquiv (polyDim m)
        (smoothPartial i (polySignComponent m f σ k) x))) := by
  have hR : 0 < R := (norm_nonneg _).trans_lt (mem_ball_zero_iff.1 hx)
  have h0 : euclideanSpaceEquiv (polyDim m) 0 ∈ Ω := hB (mem_ball_self hR)
  obtain ⟨F, hFdef⟩ : ∃ F : ℕ → EuclideanPoint (polyDim m) → EuclideanCliffordAlgebra (polyDim m),
      F = fun L => cliffordPolynomialRealize (polyDim m) (polyaxialSignProjection (polyBlock m) σ k
        (∑ d ∈ Finset.range L, taylorPolynomial f 0 d)) := ⟨_, rfl⟩
  have hharm : ∀ L, InnerProductSpace.HarmonicOnNhd (cliffordCoordinatesL2 (F L)) (ball 0 R) :=
    fun L => by
      simp only [hFdef]
      refine (harmonicOnNhd_cliffordCoordinatesL2_realize ?_).mono (Set.subset_univ _)
      rw [← polyaxialSignProjection_polynomialLaplacian (polyBlock_disjoint m)
        (polyBlock_nonempty hm) polyBlock_cover, polynomialLaplacian_eq_zero_of_polynomialMonogenic
        (polynomialMonogenic_sum_taylorPolynomial hn hΩ hf hD h0 L), map_zero]
  have hlim : TendstoLocallyUniformlyOn (fun L => cliffordCoordinatesL2 (F L))
      (cliffordCoordinatesL2 (polySignComponent m f σ k)) atTop (ball 0 R) :=
    (tendstoLocallyUniformlyOn_polySignComponent hm hn hΩ hf hD hB σ k).congr fun L v _ => by
      simp [hFdef, cliffordCoordinatesL2, cliffordCoordinates, map_sum]
  have hxe : euclideanSpaceEquiv (polyDim m) ((euclideanSpaceEquiv (polyDim m)).symm x) = x := by
    simp
  refine ⟨?_, fun i => ?_⟩
  · have h := hlim.tendsto_at hx
    simpa only [hFdef, cliffordCoordinatesL2, cliffordCoordinates, hxe] using h
  · have h := tendsto_smoothPartial_of_tendstoLocallyUniformlyOn hn isOpen_ball hharm hlim hx i
    simpa only [hFdef, hxe] using h

/-- **(2.7) on the ball** ([DSS92, II.2.3.4, (2.7), p. 238]), `m_j ≥ 1`, `m ≥ 2`: the piece
`x^σ A^σ_{(k)}` of `Π_{(k)} f` is an eigenfunction of `Γ_{ω_j}` on `B(0, R)`, with eigenvalue
`−k_j` if `σ_j = 0` and `k_j + m_j − 1` if `σ_j = 1`. The partial sums are eigenfunctions
(`blockAngular_polyaxialSignProjection`), and `Γ_{ω_j}` involves only first derivatives, which
converge (`tendsto_polySignComponent`). -/
theorem smoothBlockAngular_polySignComponent (σ : Fin N → Bool) (k : Fin N → ℕ) (j : Fin N)
    {x : EuclideanPoint (polyDim m)}
    (hx : (euclideanSpaceEquiv (polyDim m)).symm x ∈ ball 0 R) :
    smoothBlockAngular (polyBlock m j) (polySignComponent m f σ k) x =
      ((-1 : ℝ) ^ ((σ j).toNat + 1) * k j + (σ j).toNat * ((m j : ℝ) - 1)) •
        polySignComponent m f σ k x := by
  obtain ⟨hval, hpart⟩ := tendsto_polySignComponent hm hn hΩ hf hD hB σ k hx
  have hcard : ((polyBlock m j).card : ℝ) = m j := by simp [polyBlock]
  have hΓ := tendsto_finsetSum (polyBlock m j) fun i _ =>
    tendsto_euclideanCliffordCoordinateEquiv_linearMap (blockAngularCoeff (polyBlock m j) x i)
      (hpart i)
  simp only [← map_sum, ← smoothBlockAngular_apply_eq_sum,
    smoothBlockAngular_cliffordPolynomialRealize,
    blockAngular_polyaxialSignProjection (polyBlock_disjoint m) (polyBlock_nonempty hm), hcard,
    map_smul, Pi.smul_apply] at hΓ
  apply (euclideanCliffordCoordinateEquiv (polyDim m)).injective
  rw [map_smul]
  exact tendsto_nhds_unique hΓ (hval.const_smul _)

/-- **The Laurent equations on the ball** ([DSS92, II.2.3.4, (2.8)–(2.9), pp. 238–239]),
`m_j ≥ 1`, `m ≥ 2`: for every `τ ∈ {0, 1}ᴺ`, `∑_j ∂_{x_j}(x^{τ ± e_j} A^{τ ± e_j}_{(k)}) = 0` on
`B(0, R)` — the `τ`-piece of `∂ₓ Π_{(k)} f = 0`. The partial sums satisfy it
(`sum_blockDirac_polyaxialSignProjection_blockFlip_eq_zero`, the Taylor sums being monogenic),
and the first derivatives converge (`tendsto_polySignComponent`). -/
theorem sum_smoothBlockDirac_polySignComponent_blockFlip (τ : Fin N → Bool) (k : Fin N → ℕ)
    {x : EuclideanPoint (polyDim m)}
    (hx : (euclideanSpaceEquiv (polyDim m)).symm x ∈ ball 0 R) :
    ∑ j, smoothBlockDirac (polyBlock m j) (polySignComponent m f (blockFlip j τ) k) x = 0 := by
  have hR : 0 < R := (norm_nonneg _).trans_lt (mem_ball_zero_iff.1 hx)
  have h0 : euclideanSpaceEquiv (polyDim m) 0 ∈ Ω := hB (mem_ball_self hR)
  have hT := tendsto_finsetSum (Finset.univ : Finset (Fin N)) fun j _ =>
    tendsto_finsetSum (polyBlock m j) fun i _ =>
      tendsto_euclideanCliffordCoordinateEquiv_linearMap
        (LinearMap.mulLeft ℝ (euclideanCliffordGenerator i))
        ((tendsto_polySignComponent hm hn hΩ hf hD hB (blockFlip j τ) k hx).2 i)
  simp only [← map_sum, ← smoothBlockDirac_apply_eq_sum,
    smoothBlockDirac_cliffordPolynomialRealize, ← Finset.sum_apply,
    sum_blockDirac_polyaxialSignProjection_blockFlip_eq_zero (polyBlock_disjoint m)
      (polyBlock_nonempty hm) polyBlock_cover τ k
      (polynomialMonogenic_sum_taylorPolynomial hn hΩ hf hD h0 _), map_zero,
    Pi.zero_apply] at hT
  apply (euclideanCliffordCoordinateEquiv (polyDim m)).injective
  rw [map_zero, ← Finset.sum_apply]
  exact tendsto_nhds_unique hT tendsto_const_nhds

end Expansion

end Pieces

end CliffordAnalysis
