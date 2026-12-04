/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Polyaxial.Block.BlockLaurentEquations

/-!
# Separately monogenic functions in polyaxially symmetric balls

For `ℝ^m = ℝ^{m_1} × ⋯ × ℝ^{m_N}`, `m_j ≥ 1`, `m ≥ 2`, and `f` separately monogenic
(`∂_{x_j} f = 0` for every block `j`) on an open set containing the ball `B(0, R)`, `f` is
monogenic, so it has the polyaxial expansion `f = ∑_{(k)} Π_{(k)} f` of
`Polyaxial/Block/BlockExpansion.lean`, and every component `Π_{(k)} f` is again separately monogenic on
`B(0, R)`: `Π_{(k)}` commutes with each `∂_{x_j}`, so `∂_{x_j} Π_{(k)} f = Π_{(k)} ∂_{x_j} f = 0`
— [DSS92, II.3.4.1, p. 248], on a ball about the origin, for any number of blocks.

* `IsPolyBlockSeparatelyMonogenicOn` — `f` is `C²` on `Ω` and `∂_{x_j} f = 0` there for every
  block `j` (`smoothBlockDirac`).
* `IsPolyBlockSeparatelyMonogenicOn.smoothDirac_eqOn_zero` — `∂ₓ = ∑_j ∂_{x_j}`
  (`smoothDirac_eq_sum_smoothBlockDirac`), so a separately monogenic function is monogenic
  ([DSS92, II.3.4.1, p. 248]).
* `euclideanCliffordCoordinateEquiv_smoothBlockDirac`, `smoothBlockDirac_cliffordTaylorTerm_succ`
  — `∂_{x_S}` of the Taylor term `D^{d+1} f(y₀)(h, …, h)` is `(d + 1) D^d(∂_{x_S} f)(y₀)(h, …, h)`,
  the block form of `smoothDirac_cliffordTaylorTerm_succ`.
* `blockDirac_taylorPolynomial_eq_zero` — if `∂_{x_S} f = 0` near `y₀`, every Taylor polynomial
  `f_d` of `f` at `y₀` has `∂_{x_S} f_d = 0`; so the Taylor polynomials of a separately monogenic
  function are separately monogenic (`blockDirac_taylorPolynomial_polyBlock_eq_zero`).
* `blockDirac_polyaxialProjection_taylorPolynomial_eq_zero` — `∂_{x_j} Π_{(k)} f_d =
  Π_{(k)} ∂_{x_j} f_d = 0` (`polyaxialProjection_blockDirac`).
* `polyBlockComponent_isPolyBlockSeparatelyMonogenicOn` — **`Π_{(k)} f` is separately monogenic
  on `B(0, R)`**: the partial sums `∑_{d<L} Π_{(k)} f_d` converge locally uniformly with harmonic
  coordinates, so their first derivatives converge at every point of the ball
  (`tendsto_smoothPartial_of_tendstoLocallyUniformlyOn`).
* `hasSum_polyBlockComponent_of_separatelyMonogenic`,
  `tendstoLocallyUniformlyOn_sum_polyBlockComponent_of_separatelyMonogenic` — **the expansion of a
  separately monogenic `f` into the separately monogenic `Π_{(k)} f`**, pointwise and uniformly on
  compact subsets of `B(0, R)`.

## Deviations from the source

The source works on a domain invariant under `Spin(m_1) × ⋯ × Spin(m_N)`; here the domain is a
ball about the origin, as in `Polyaxial/Block/BlockExpansion.lean`. "Separately monogenic" is read on
functions jointly `C²` on `Ω` with `∂_{x_j} f = 0` for all `j`
(`IsPolyBlockSeparatelyMonogenicOn`), the setting of the polyaxial expansion; the source's
Definition 3.1.1 asks only for `C¹` in each block variable. The two-block notion
`IsSeparatelyMonogenicPairOn` (`Harmonic/Polyaxial/SeparatelyMonogenicCauchy.lean`) lives on
`ℝ^{m_1} × ℝ^{m_2}` with values in a module over the block algebras, not on `ℝ^m` with values in
`Cl_{0,m}`, and is not connected here. The source's radial system (3.4) for the pieces `A^σ_{(k)}`
is not treated.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Metric

open scoped ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis

/-! ## The block Dirac operator on Taylor terms -/

section Taylor

variable {n : ℕ}

/-- **The block Dirac operator in coordinates**: at a point where the coordinates of `g` are
differentiable, the coordinates of `∂_{x_S} g(x)` are `∑_{i ∈ S} eᵢ · ∂ᵢ g`, the partials read on
`EuclideanSpace ℝ (Fin n)`. -/
theorem euclideanCliffordCoordinateEquiv_smoothBlockDirac (S : Finset (Fin n))
    {g : EuclideanPoint n → EuclideanCliffordAlgebra n} {x : EuclideanPoint n}
    (hg : DifferentiableAt ℝ (cliffordCoordinates g) x) :
    euclideanCliffordCoordinateEquiv n (smoothBlockDirac S g x) =
      ∑ i ∈ S, cliffordCoordinateMulι i (fderiv ℝ (cliffordCoordinatesL2 g)
        ((euclideanSpaceEquiv n).symm x)
        ((euclideanSpaceEquiv n).symm (standardBasisVector i))) := by
  simp only [smoothBlockDirac, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : fderiv ℝ (cliffordCoordinatesL2 g) ((euclideanSpaceEquiv n).symm x)
      ((euclideanSpaceEquiv n).symm (standardBasisVector i)) =
      euclideanCliffordCoordinateEquiv n (smoothPartial i g x) := by
    have hy : euclideanSpaceEquiv n ((euclideanSpaceEquiv n).symm x) = x := by simp
    have hg' : HasFDerivAt (cliffordCoordinates g) (fderiv ℝ (cliffordCoordinates g) x)
        (euclideanSpaceEquiv n ((euclideanSpaceEquiv n).symm x)) := by
      rw [hy]; exact hg.hasFDerivAt
    have hd := hg'.comp ((euclideanSpaceEquiv n).symm x)
      (euclideanSpaceEquiv n).hasFDerivAt
    rw [show cliffordCoordinatesL2 g = cliffordCoordinates g ∘ euclideanSpaceEquiv n from rfl,
      hd.fderiv]
    simp only [ContinuousLinearMap.coe_comp, ContinuousLinearEquiv.coe_coe, Function.comp_apply,
      ContinuousLinearEquiv.apply_symm_apply]
    rw [← cliffordCoordinates_smoothPartial_apply i g x hg, cliffordCoordinates_apply]
  rw [h1]
  simp [cliffordCoordinateMulι, euclideanCliffordGenerator]

/-- **`∂_{x_S}` of a Taylor term is the Taylor term of `∂_{x_S}`**: for `f` with analytic
coordinates at `y₀`, `∂_{x_S}(D^{k+1} f(y₀)(h, …, h)) = (k + 1) D^k(∂_{x_S} f)(y₀)(h, …, h)`, by
symmetry of the iterated derivative; the block form of `smoothDirac_cliffordTaylorTerm_succ`. -/
theorem smoothBlockDirac_cliffordTaylorTerm_succ (S : Finset (Fin n))
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} {y₀ : EuclideanSpace ℝ (Fin n)}
    (hω : ContDiffAt ℝ ω (cliffordCoordinatesL2 f) y₀) (k : ℕ) :
    smoothBlockDirac S (cliffordTaylorTerm f y₀ (k + 1)) =
      ((k + 1 : ℕ) : ℝ) • cliffordTaylorTerm (smoothBlockDirac S f) y₀ k := by
  classical
  obtain ⟨e, he⟩ : ∃ e, e = euclideanSpaceEquiv n := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, u = cliffordCoordinatesL2 f := ⟨_, rfl⟩
  rw [← hu] at hω
  funext x
  apply (euclideanCliffordCoordinateEquiv n).injective
  have hdiff : DifferentiableAt ℝ (cliffordCoordinates (cliffordTaylorTerm f y₀ (k + 1))) x :=
    (contDiff_cliffordTaylorTerm f y₀ (k + 1)).differentiable (by simp) x
  rw [euclideanCliffordCoordinateEquiv_smoothBlockDirac S hdiff,
    cliffordCoordinatesL2_cliffordTaylorTerm, Pi.smul_apply, map_smul, ← he, ← hu]
  obtain ⟨A, hA⟩ : ∃ A, A = iteratedFDeriv ℝ (k + 1) u y₀ := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = iteratedFDeriv ℝ k (fun y => fderiv ℝ u y) y₀ := ⟨_, rfl⟩
  rw [← hA]
  have hsymm : ∀ (v : Fin (k + 1) → EuclideanSpace ℝ (Fin n)) (σ : Equiv.Perm (Fin (k + 1))),
      A (v ∘ σ) = A v := fun v σ => hA ▸ hω.iteratedFDeriv_comp_perm v σ
  have hstep : ∀ (h v : EuclideanSpace ℝ (Fin n)),
      fderiv ℝ (fun h => A (fun _ => h)) h v = (k + 1) • B (fun _ => h) v := by
    intro h v
    rw [hasFDerivAt_diagonal_of_symm A hsymm h v, hA, hB, iteratedFDeriv_succ_apply_right,
      Fin.init_update_last, Function.update_self]
    rfl
  obtain ⟨Λ, hΛdef⟩ : ∃ Λ : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanCliffordCoordinates n) →L[ℝ]
      EuclideanCliffordCoordinates n, Λ = ∑ i ∈ S, (cliffordCoordinateMulι i).comp
        (ContinuousLinearMap.apply ℝ _ (e.symm (standardBasisVector i))) := ⟨_, rfl⟩
  have hΛ : ∀ L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanCliffordCoordinates n,
      Λ L = ∑ i ∈ S, cliffordCoordinateMulι i (L (e.symm (standardBasisVector i))) := fun L => by
    simp [hΛdef]
  have hcoordD : (fun y => Λ (fderiv ℝ u y)) =ᶠ[𝓝 y₀]
      cliffordCoordinatesL2 (smoothBlockDirac S f) := by
    filter_upwards [hω.eventually (by simp)] with y hy
    have hdy : DifferentiableAt ℝ (cliffordCoordinates f) (e y) := by
      have h1 : DifferentiableAt ℝ u y := hy.differentiableAt (by simp)
      have h2 : cliffordCoordinates f = u ∘ e.symm := by
        funext z; simp [hu, cliffordCoordinatesL2, he]
      rw [h2]
      exact (by simpa using h1 : DifferentiableAt ℝ u (e.symm (e y))).comp _
        e.symm.differentiableAt
    have h := euclideanCliffordCoordinateEquiv_smoothBlockDirac S hdy
    rw [hΛ]
    simp only [cliffordCoordinatesL2, cliffordCoordinates_apply]
    rw [← he, h]
    subst he hu
    simp
  have hBΛ : ∀ w, Λ (B w) =
      iteratedFDeriv ℝ k (cliffordCoordinatesL2 (smoothBlockDirac S f)) y₀ w := fun w => by
    have h1 := Λ.iteratedFDeriv_comp_left (hω.fderiv_right (m := ω) (by simp)) (i := k)
      (by simp)
    have h2 := (hcoordD.iteratedFDeriv ℝ k).eq_of_nhds
    simp only [Function.comp_def] at h1
    rw [h2] at h1
    have h3 := congrArg (fun L => L w) h1
    simpa [hB] using h3.symm
  have hterm : ∀ i, cliffordCoordinateMulι i (fderiv ℝ (fun h => A (fun _ => h)) (e.symm x)
      (e.symm (standardBasisVector i))) = (k + 1) • cliffordCoordinateMulι i
        (B (fun _ => e.symm x) (e.symm (standardBasisVector i))) := fun i => by
    rw [hstep, map_nsmul]
  rw [Finset.sum_congr rfl fun i _ => hterm i, ← Finset.smul_sum, ← hΛ, hBΛ, cliffordTaylorTerm,
    LinearEquiv.apply_symm_apply, Nat.cast_smul_eq_nsmul, he]

/-- `∂_{x_S}` kills constant functions. -/
theorem smoothBlockDirac_const (S : Finset (Fin n)) (a : EuclideanCliffordAlgebra n) :
    smoothBlockDirac S (fun _ : EuclideanPoint n => a) = 0 := by
  funext x
  simp [smoothBlockDirac, smoothPartial_const]

/-- **The Taylor polynomials of a function with `∂_{x_S} f = 0` near `y₀`**: if the coordinates
of `f` are analytic at `y₀` and those of `∂_{x_S} f` vanish near `y₀`, every Taylor polynomial
`f_d = D^d f(y₀)(x, …, x)/d!` has `∂_{x_S} f_d = 0` (`smoothBlockDirac_cliffordTaylorTerm_succ`). -/
theorem blockDirac_taylorPolynomial_eq_zero (S : Finset (Fin n))
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} {y₀ : EuclideanSpace ℝ (Fin n)}
    (hω : ContDiffAt ℝ ω (cliffordCoordinatesL2 f) y₀)
    (hS : cliffordCoordinatesL2 (smoothBlockDirac S f) =ᶠ[𝓝 y₀] 0) (d : ℕ) :
    blockDirac S (taylorPolynomial f y₀ d) = 0 := by
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = (exists_homogeneous_realize_eq_cliffordTaylorTerm f y₀ d).choose :=
    ⟨_, rfl⟩
  have hQr : cliffordPolynomialRealize n Q = cliffordTaylorTerm f y₀ d :=
    hQ ▸ (exists_homogeneous_realize_eq_cliffordTaylorTerm f y₀ d).choose_spec.2
  have hT : taylorPolynomial f y₀ d = ((d.factorial : ℝ)⁻¹ : ℝ) • Q := by
    rw [hQ]; rfl
  rw [hT, map_smul]
  suffices h : blockDirac S Q = 0 by rw [h, smul_zero]
  apply cliffordPolynomialRealize_injective n
  rw [← smoothBlockDirac_cliffordPolynomialRealize, hQr, map_zero]
  cases d with
  | zero =>
      have hc : cliffordTaylorTerm f y₀ 0 = fun _ =>
          (euclideanCliffordCoordinateEquiv n).symm (cliffordCoordinatesL2 f y₀) := by
        funext x
        simp [cliffordTaylorTerm]
      rw [hc, smoothBlockDirac_const]
  | succ d =>
      have h0 : cliffordTaylorTerm (smoothBlockDirac S f) y₀ d = 0 := by
        funext x
        simp only [cliffordTaylorTerm, (hS.iteratedFDeriv ℝ d).eq_of_nhds]
        simp
      rw [smoothBlockDirac_cliffordTaylorTerm_succ S hω, h0, smul_zero]

end Taylor

/-! ## Separately monogenic functions for `N` blocks -/

section Blocks

variable {N : ℕ} {m : Fin N → ℕ}

/-- **Separately monogenic functions** on `Ω ⊆ ℝ^{m_1} × ⋯ × ℝ^{m_N}` ([DSS92, II.3.1,
Definition 3.1.1, p. 243], for `N` blocks): `f` is `C²` on `Ω` and `∂_{x_j} f = 0` there for
every block `j`. -/
def IsPolyBlockSeparatelyMonogenicOn (m : Fin N → ℕ)
    (f : EuclideanPoint (polyDim m) → EuclideanCliffordAlgebra (polyDim m))
    (Ω : Set (EuclideanPoint (polyDim m))) : Prop :=
  CliffordContDiffOn 2 f Ω ∧ ∀ j, Set.EqOn (smoothBlockDirac (polyBlock m j) f) 0 Ω

/-- **A separately monogenic function is monogenic** ([DSS92, II.3.4.1, p. 248]):
`∂ₓ f = ∑_j ∂_{x_j} f = 0`. -/
theorem IsPolyBlockSeparatelyMonogenicOn.smoothDirac_eqOn_zero
    {f : EuclideanPoint (polyDim m) → EuclideanCliffordAlgebra (polyDim m)}
    {Ω : Set (EuclideanPoint (polyDim m))} (hf : IsPolyBlockSeparatelyMonogenicOn m f Ω) :
    Set.EqOn (smoothDirac f) 0 Ω := fun x hx => by
  rw [smoothDirac_eq_sum_smoothBlockDirac, Pi.zero_apply]
  exact Finset.sum_eq_zero fun j _ => hf.2 j hx

/-- **The Taylor polynomials of a separately monogenic function are separately monogenic**,
`m ≥ 2`: `∂_{x_j} f_d = 0` for every block `j` and degree `d`, `f_d` the Taylor polynomials at
`0`. -/
theorem blockDirac_taylorPolynomial_polyBlock_eq_zero (hn : 2 ≤ polyDim m)
    {f : EuclideanPoint (polyDim m) → EuclideanCliffordAlgebra (polyDim m)}
    {Ω : Set (EuclideanPoint (polyDim m))} (hΩ : IsOpen Ω)
    (hf : IsPolyBlockSeparatelyMonogenicOn m f Ω) (h0 : euclideanSpaceEquiv (polyDim m) 0 ∈ Ω)
    (j : Fin N) (d : ℕ) :
    blockDirac (polyBlock m j) (taylorPolynomial f 0 d) = 0 := by
  have hω : ContDiffAt ℝ ω (cliffordCoordinatesL2 f) 0 :=
    (analyticOnNhd_cliffordCoordinatesL2_of_smoothDirac hn hΩ hf.1 hf.smoothDirac_eqOn_zero 0
      h0).contDiffAt
  refine blockDirac_taylorPolynomial_eq_zero _ hω ?_ d
  have hU : euclideanSpaceEquiv (polyDim m) ⁻¹' Ω ∈ 𝓝 (0 : EuclideanSpace ℝ (Fin (polyDim m))) :=
    (hΩ.preimage (euclideanSpaceEquiv (polyDim m)).continuous).mem_nhds h0
  filter_upwards [hU] with y hy
  simp [cliffordCoordinatesL2, cliffordCoordinates, hf.2 j hy]

/-- **`∂_{x_j} Π_{(k)} f_d = 0`**, `m_j ≥ 1`, `m ≥ 2`, for `f` separately monogenic:
`∂_{x_j} Π_{(k)} f_d = Π_{(k)} ∂_{x_j} f_d` ([DSS92, II.3.4.1, p. 248], through
`polyaxialProjection_blockDirac`). -/
theorem blockDirac_polyaxialProjection_taylorPolynomial_eq_zero (hm : ∀ j, 0 < m j)
    (hn : 2 ≤ polyDim m)
    {f : EuclideanPoint (polyDim m) → EuclideanCliffordAlgebra (polyDim m)}
    {Ω : Set (EuclideanPoint (polyDim m))} (hΩ : IsOpen Ω)
    (hf : IsPolyBlockSeparatelyMonogenicOn m f Ω) (h0 : euclideanSpaceEquiv (polyDim m) 0 ∈ Ω)
    (k : Fin N → ℕ) (j : Fin N) (d : ℕ) :
    blockDirac (polyBlock m j) (polyaxialProjection (polyBlock m) k (taylorPolynomial f 0 d)) =
      0 := by
  rw [← polyaxialProjection_blockDirac (polyBlock_disjoint m) (polyBlock_nonempty hm),
    blockDirac_taylorPolynomial_polyBlock_eq_zero hn hΩ hf h0, map_zero]

section Expansion

variable (hm : ∀ j, 0 < m j) (hn : 2 ≤ polyDim m)
  {f : EuclideanPoint (polyDim m) → EuclideanCliffordAlgebra (polyDim m)}
  {Ω : Set (EuclideanPoint (polyDim m))} (hΩ : IsOpen Ω)
  (hf : IsPolyBlockSeparatelyMonogenicOn m f Ω) {R : ℝ}
  (hB : ball (0 : EuclideanSpace ℝ (Fin (polyDim m))) R ⊆ euclideanSpaceEquiv (polyDim m) ⁻¹' Ω)
include hm hn hΩ hf hB

/-- **`Π_{(k)} f` is separately monogenic on `B(0, R)`** ([DSS92, II.3.4.1, p. 248]),
`m_j ≥ 1`, `m ≥ 2`, for `f` separately monogenic on an open set containing `B(0, R)`: it is
monogenic (`polyBlockComponent_monogenic`), and `∂_{x_j} Π_{(k)} f` is the limit of
`∂_{x_j} ∑_{d<L} Π_{(k)} f_d = 0` (`blockDirac_polyaxialProjection_taylorPolynomial_eq_zero`), the
first derivatives of the partial sums converging at every point of the ball. -/
theorem polyBlockComponent_isPolyBlockSeparatelyMonogenicOn (k : Fin N → ℕ) :
    IsPolyBlockSeparatelyMonogenicOn m (polyBlockComponent m f k)
      ((euclideanSpaceEquiv (polyDim m)).symm ⁻¹' ball 0 R) := by
  have hD := hf.smoothDirac_eqOn_zero
  refine ⟨(polyBlockComponent_monogenic hm hn hΩ hf.1 hD hB k).1, fun j x hx => ?_⟩
  have hR : 0 < R := (norm_nonneg _).trans_lt (mem_ball_zero_iff.1 hx)
  have h0 : euclideanSpaceEquiv (polyDim m) 0 ∈ Ω := hB (mem_ball_self hR)
  obtain ⟨F, hFdef⟩ : ∃ F : ℕ → EuclideanPoint (polyDim m) → EuclideanCliffordAlgebra (polyDim m),
      F = fun L => cliffordPolynomialRealize (polyDim m) (polyaxialProjection (polyBlock m) k
        (∑ d ∈ Finset.range L, taylorPolynomial f 0 d)) := ⟨_, rfl⟩
  have hharm : ∀ L, InnerProductSpace.HarmonicOnNhd (cliffordCoordinatesL2 (F L)) (ball 0 R) :=
    fun L => by
      simp only [hFdef]
      refine (harmonicOnNhd_cliffordCoordinatesL2_realize ?_).mono (Set.subset_univ _)
      exact polynomialLaplacian_eq_zero_of_polynomialMonogenic
        (polynomialMonogenic_polyaxialProjection (polyBlock_disjoint m) (polyBlock_nonempty hm)
          polyBlock_cover k (polynomialMonogenic_sum_taylorPolynomial hn hΩ hf.1 hD h0 L))
  have hlim : TendstoLocallyUniformlyOn (fun L => cliffordCoordinatesL2 (F L))
      (cliffordCoordinatesL2 (polyBlockComponent m f k)) atTop (ball 0 R) :=
    (tendstoLocallyUniformlyOn_polyBlockComponent hm hn hΩ hf.1 hD hB k).congr fun L v _ => by
      simp [hFdef, cliffordCoordinatesL2, cliffordCoordinates, map_sum]
  have hxe : euclideanSpaceEquiv (polyDim m) ((euclideanSpaceEquiv (polyDim m)).symm x) = x := by
    simp
  have hT := tendsto_finsetSum (polyBlock m j) fun i _ =>
    tendsto_euclideanCliffordCoordinateEquiv_linearMap
      (LinearMap.mulLeft ℝ (euclideanCliffordGenerator i))
      (by simpa only [hxe] using
        tendsto_smoothPartial_of_tendstoLocallyUniformlyOn hn isOpen_ball hharm hlim hx i)
  have hzero : ∀ L, blockDirac (polyBlock m j) (polyaxialProjection (polyBlock m) k
      (∑ d ∈ Finset.range L, taylorPolynomial f 0 d)) = 0 := fun L => by
    simp only [map_sum]
    exact Finset.sum_eq_zero fun d _ =>
      blockDirac_polyaxialProjection_taylorPolynomial_eq_zero hm hn hΩ hf h0 k j d
  simp only [← map_sum, ← smoothBlockDirac_apply_eq_sum, hFdef,
    smoothBlockDirac_cliffordPolynomialRealize, hzero, map_zero, Pi.zero_apply] at hT
  apply (euclideanCliffordCoordinateEquiv (polyDim m)).injective
  rw [Pi.zero_apply, map_zero]
  exact tendsto_nhds_unique hT tendsto_const_nhds

/-- **The expansion of a separately monogenic function** ([DSS92, II.3.4.1, p. 248]), `m_j ≥ 1`,
`m ≥ 2`: for `f` separately monogenic on an open set containing `B(0, R)`, `f = ∑_{(k)} Π_{(k)} f`
pointwise on `B(0, R)`, in coordinates, with every `Π_{(k)} f` separately monogenic there. -/
theorem hasSum_polyBlockComponent_of_separatelyMonogenic :
    (∀ k, IsPolyBlockSeparatelyMonogenicOn m (polyBlockComponent m f k)
      ((euclideanSpaceEquiv (polyDim m)).symm ⁻¹' ball 0 R)) ∧
    ∀ v ∈ ball (0 : EuclideanSpace ℝ (Fin (polyDim m))) R,
      HasSum (fun k => cliffordCoordinatesL2 (polyBlockComponent m f k) v)
        (cliffordCoordinatesL2 f v) :=
  ⟨polyBlockComponent_isPolyBlockSeparatelyMonogenicOn hm hn hΩ hf hB, fun _ hv =>
    hasSum_polyBlockComponent hm hn hΩ hf.1 hf.smoothDirac_eqOn_zero hB hv⟩

/-- **The expansion of a separately monogenic function converges locally uniformly**
([DSS92, II.3.4.1, p. 248]): the partial sums `∑_{(k) ∈ s} Π_{(k)} f` of separately monogenic
functions converge to `f` uniformly on every compact subset of `B(0, R)`, along finite sets `s`
of indices. -/
theorem tendstoLocallyUniformlyOn_sum_polyBlockComponent_of_separatelyMonogenic :
    TendstoLocallyUniformlyOn
      (fun s : Finset (Fin N → ℕ) => fun v =>
        ∑ k ∈ s, cliffordCoordinatesL2 (polyBlockComponent m f k) v)
      (cliffordCoordinatesL2 f) atTop (ball 0 R) :=
  tendstoLocallyUniformlyOn_sum_polyBlockComponent hm hn hΩ hf.1 hf.smoothDirac_eqOn_zero hB

end Expansion

end Blocks

end CliffordAnalysis
