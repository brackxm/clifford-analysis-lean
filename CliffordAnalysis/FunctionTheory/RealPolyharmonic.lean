/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.DiracSolvabilityOpen
public import CliffordAnalysis.Harmonic.PolymonogenicRegularity
public import ClassicalAnalysis.PotentialTheory.PolyharmonicOperators
public import ClassicalAnalysis.Calculus.PlanarHarmonic

/-!
# Real polyharmonic functions on open sets

For real functions on `ℝⁿ = EuclideanSpace ℝ (Fin n)`, `n ≥ 2`, read in `Cl_{0,n}` as scalars:

* `exists_laplacian_eqOn` — **Poisson's equation `Δw = f` is solvable in smooth functions on every
  open set**, the scalar part of the Clifford solution (`exists_smoothLaplacian_eqOn_of_cliffordSmoothOn`,
  [BDS82, 19.2]); on `ℝⁿ` it is the surjectivity of `Δ` on `C^∞(ℝⁿ)` [BDDeSS12, p. 7].
* `contDiffOn_of_laplacian_eqOn`, `contDiffOn_of_polyharmonicOn` — **a `C^{2p}` function with
  `Δᵖu = 0` on an open set is smooth there** [BDDeSS12, §3, p. 4]: a `C²` solution of `Δu = v` with `v`
  smooth differs from a smooth one by a harmonic function, smooth by `contDiffOn_of_harmonicOnNhd`.
* `polyharmonicOn_coord_pow_mul`, `polyharmonicOn_euler`, `polyharmonicOn_normSq_pow_mul` —
  **[BDDeSS12, Propositions 1–3, pp. 4–5]** for `(p)`-polyharmonic functions in the paper's sense
  (`PolyharmonicOn`): `x₀ʲh` is `(p + j)`-polyharmonic, `E h` is `(p)`-polyharmonic, `ρ^{2k}h` is
  `(p + k)`-polyharmonic.
* `exists_almansi_real` — **Almansi's decomposition** [BDDeSS12, Theorem 1, p. 6], for real
  functions on an open set star-like about `0`: `h = ∑_{i<p} ρ^{2i}hᵢ` with `hᵢ` harmonic and unique,
  read off the Clifford form `exists_eq_almansiSum`, `eqOn_zero_of_almansiSum`.
* `contDiffOn_of_planarLaplacian`, `contDiffOn_of_antiCauchyRiemann_planarLaplacian_iterate` — in
  the plane: a `C²` function with `Δ_z u` smooth is smooth, and **a solution of
  `∂_z Δ_zᵘ w = 0` of class `C^{2μ+1}` is smooth** ([PSS17, (2)]): `Δ_zᵘ w̄` is holomorphic, and
  `Δ_z^{μ−j} w` is smooth by downward induction on `j`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology InnerProductSpace Laplacian
open scoped ContDiff

namespace CliffordAnalysis

open ClassicalAnalysis

variable {n : ℕ}

/-! ### Real functions read in the Clifford algebra -/

/-- The coordinates of a real function read as a scalar of `Cl_{0,n}`. -/
theorem cliffordCoordinates_algebraMap_comp_symm (v : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanPoint n) :
    cliffordCoordinates (fun x => algebraMap ℝ (EuclideanCliffordAlgebra n)
        (v ((euclideanSpaceEquiv n).symm x))) x =
      v ((euclideanSpaceEquiv n).symm x) • euclideanCliffordCoordinateEquiv n 1 := by
  simp [cliffordCoordinates_apply, Algebra.algebraMap_eq_smul_one]

/-- A real function smooth on `Ω` is smooth as a scalar of `Cl_{0,n}`. -/
theorem cliffordSmoothOn_algebraMap_comp_symm {v : EuclideanSpace ℝ (Fin n) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hv : ContDiffOn ℝ ∞ v Ω) :
    CliffordSmoothOn (fun x => algebraMap ℝ (EuclideanCliffordAlgebra n)
      (v ((euclideanSpaceEquiv n).symm x))) ((euclideanSpaceEquiv n).symm ⁻¹' Ω) := by
  rw [cliffordSmoothOn_iff]
  have : ContDiffOn ℝ ∞ (fun x => v ((euclideanSpaceEquiv n).symm x) •
      euclideanCliffordCoordinateEquiv n 1) ((euclideanSpaceEquiv n).symm ⁻¹' Ω) :=
    (hv.comp (euclideanSpaceEquiv n).symm.contDiff.contDiffOn fun _ hx => hx).smul contDiffOn_const
  exact this.congr fun x _ => cliffordCoordinates_algebraMap_comp_symm v x

/-- `Δᵏ` of a real function smooth on an open `Ω`, read as a scalar of `Cl_{0,n}`. -/
theorem smoothLaplacian_iterate_algebraMap_comp_symm {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) {v : EuclideanSpace ℝ (Fin n) → ℝ} (hv : ContDiffOn ℝ ∞ v Ω) (k : ℕ) :
    ∀ x ∈ (euclideanSpaceEquiv n).symm ⁻¹' Ω,
      (smoothLaplacian^[k] fun x => algebraMap ℝ (EuclideanCliffordAlgebra n)
        (v ((euclideanSpaceEquiv n).symm x))) x =
        algebraMap ℝ (EuclideanCliffordAlgebra n) ((laplacian^[k] v) ((euclideanSpaceEquiv n).symm x)) := by
  have hΩ' : IsOpen ((euclideanSpaceEquiv n).symm ⁻¹' Ω) :=
    hΩ.preimage (euclideanSpaceEquiv n).symm.continuous
  induction k generalizing v with
  | zero => intro x _; rfl
  | succ k ih =>
    intro x hx
    have h1 : EqOn (smoothLaplacian fun x => algebraMap ℝ (EuclideanCliffordAlgebra n)
        (v ((euclideanSpaceEquiv n).symm x)))
        (fun x => algebraMap ℝ (EuclideanCliffordAlgebra n) (Δ v ((euclideanSpaceEquiv n).symm x)))
        ((euclideanSpaceEquiv n).symm ⁻¹' Ω) := fun z hz =>
      smoothLaplacian_algebraMap_comp_symm ((hv.contDiffAt (hΩ.mem_nhds hz)).of_le (by norm_cast))
    rw [Function.iterate_succ_apply, smoothLaplacian_iterate_eqOn_of_eqOn hΩ' h1 k hx,
      ih (contDiffOn_laplacian_of_isOpen hΩ hv) x hx, Function.iterate_succ_apply]

/-- The scalar part of a Clifford-valued function, read on `EuclideanSpace`, as a projection of its
coordinates. -/
theorem cliffordScalarCoord_comp_eq (W : EuclideanPoint n → EuclideanCliffordAlgebra n) :
    (fun z => cliffordScalarCoord n (W (euclideanSpaceEquiv n z))) =
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Finset (Fin n) => ℝ) ∅) ∘
        cliffordCoordinatesL2 W :=
  rfl

/-- **The scalar part commutes with the Laplacian**: `Δ[W]₀ = [ΔW]₀` where `W` is `C²`. -/
theorem laplacian_cliffordScalarCoord_comp {W : EuclideanPoint n → EuclideanCliffordAlgebra n}
    {y : EuclideanSpace ℝ (Fin n)} (hW : ContDiffAt ℝ 2 (cliffordCoordinatesL2 W) y) :
    Δ (fun z => cliffordScalarCoord n (W (euclideanSpaceEquiv n z))) y =
      cliffordScalarCoord n (smoothLaplacian W (euclideanSpaceEquiv n y)) := by
  rw [cliffordScalarCoord_comp_eq, hW.laplacian_CLM_comp_left, smoothLaplacian,
    ContinuousLinearEquiv.symm_apply_apply]
  show _ = euclideanCliffordCoordinateEquiv n ((euclideanCliffordCoordinateEquiv n).symm _) ∅
  rw [LinearEquiv.apply_symm_apply]
  rfl

/-- The scalar part of a Clifford-valued function smooth on `𝔢(Ω)` is smooth on `Ω`. -/
theorem contDiffOn_cliffordScalarCoord_comp {W : EuclideanPoint n → EuclideanCliffordAlgebra n}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hW : CliffordSmoothOn W ((euclideanSpaceEquiv n).symm ⁻¹' Ω)) :
    ContDiffOn ℝ ∞ (fun z => cliffordScalarCoord n (W (euclideanSpaceEquiv n z))) Ω := by
  rw [cliffordScalarCoord_comp_eq]
  refine (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Finset (Fin n) => ℝ) ∅).contDiff.comp_contDiffOn
    ?_
  exact (show ContDiffOn ℝ ∞ (cliffordCoordinates W) _ from hW).comp
    (euclideanSpaceEquiv n).contDiff.contDiffOn fun z hz => by simpa using hz

/-! ### Poisson's equation and regularity -/

/-- **Poisson's equation is solvable in smooth real functions on an open set**, `n ≥ 2`: the scalar
part of the Clifford solution of `ΔW = f` (`exists_smoothLaplacian_eqOn_of_cliffordSmoothOn`); on
`Ω = ℝⁿ` the surjectivity of `Δ` on `C^∞(ℝⁿ)` [BDDeSS12, Lemma 1, p. 7]. -/
theorem exists_laplacian_eqOn (hn : 2 ≤ n) {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiffOn ℝ ∞ f Ω) :
    ∃ w : EuclideanSpace ℝ (Fin n) → ℝ, ContDiffOn ℝ ∞ w Ω ∧ ∀ y ∈ Ω, Δ w y = f y := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hΩ' : IsOpen ((euclideanSpaceEquiv (k + 1)).symm ⁻¹' Ω) :=
    hΩ.preimage (euclideanSpaceEquiv (k + 1)).symm.continuous
  obtain ⟨W, hW, hWΔ⟩ :=
    exists_smoothLaplacian_eqOn_of_cliffordSmoothOn hn hΩ' (cliffordSmoothOn_algebraMap_comp_symm hf)
  refine ⟨fun z => cliffordScalarCoord (k + 1) (W (euclideanSpaceEquiv (k + 1) z)),
    contDiffOn_cliffordScalarCoord_comp hW, fun y hy => ?_⟩
  have hy' : euclideanSpaceEquiv (k + 1) y ∈ (euclideanSpaceEquiv (k + 1)).symm ⁻¹' Ω := by
    simpa using hy
  have hc : ContDiffAt ℝ 2 (cliffordCoordinatesL2 W) y := by
    have h1 := (show ContDiffOn ℝ ∞ (cliffordCoordinates W) _ from hW).contDiffAt (hΩ'.mem_nhds hy')
    exact (h1.comp y (euclideanSpaceEquiv (k + 1)).contDiff.contDiffAt).of_le (by norm_cast)
  rw [laplacian_cliffordScalarCoord_comp hc, hWΔ hy']
  simp [Algebra.algebraMap_eq_smul_one]

/-- **A `C²` solution of `Δu = v` with `v` smooth is smooth**, on an open set, `n ≥ 2`: `u − w` is
harmonic for the smooth solution `w` of `exists_laplacian_eqOn`. -/
theorem contDiffOn_of_laplacian_eqOn (hn : 2 ≤ n) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) {u v : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiffOn ℝ 2 u Ω)
    (hv : ContDiffOn ℝ ∞ v Ω) (hΔ : ∀ y ∈ Ω, Δ u y = v y) : ContDiffOn ℝ ∞ u Ω := by
  obtain ⟨w, hw, hwΔ⟩ := exists_laplacian_eqOn hn hΩ hv
  have hH : HarmonicOnNhd (u - w) Ω := fun y hy => by
    refine ⟨(hu.contDiffAt (hΩ.mem_nhds hy)).sub
      ((hw.contDiffAt (hΩ.mem_nhds hy)).of_le (by norm_cast)), ?_⟩
    filter_upwards [hΩ.mem_nhds hy] with z hz
    rw [(hu.contDiffAt (hΩ.mem_nhds hz)).laplacian_sub
      ((hw.contDiffAt (hΩ.mem_nhds hz)).of_le (by norm_cast)), hΔ z hz, hwΔ z hz, sub_self]
    rfl
  exact ((contDiffOn_of_harmonicOnNhd hn hH).add hw).congr fun y _ => by simp

/-- **Polyharmonic functions are smooth** [BDDeSS12, §3, p. 4], `n ≥ 2`: a `(p)`-polyharmonic
function on an open set is `C^∞` there, by induction on `p` through `contDiffOn_of_laplacian_eqOn`. -/
theorem contDiffOn_of_polyharmonicOn (hn : 2 ≤ n) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) {p : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ} (h : PolyharmonicOn p u Ω) :
    ContDiffOn ℝ ∞ u Ω := by
  induction p generalizing u with
  | zero => exact contDiffOn_const.congr fun y hy => by simpa using h.2 y hy
  | succ p ih =>
    have hu2 : ContDiffOn ℝ (2 * p + 2 : ℕ) u Ω := by simpa [mul_add] using h.1
    have hΔ : ContDiffOn ℝ ∞ (Δ u) Ω := ih ⟨contDiffOn_laplacian_of_contDiffOn hΩ hu2,
      fun y hy => by rw [← Function.iterate_succ_apply]; exact h.2 y hy⟩
    exact contDiffOn_of_laplacian_eqOn hn hΩ (hu2.of_le (by norm_cast; omega)) hΔ fun _ _ => rfl

/-! ### Propositions 1–3 -/

/-- **[BDDeSS12, Proposition 1, p. 4]**: if `h` is `(p)`-polyharmonic in an open `Ω ⊆ ℝ^{n+1}`,
`n ≥ 1`, then `x₀ʲh` is `(p + j)`-polyharmonic in `Ω`. -/
theorem polyharmonicOn_coord_pow_mul (hn : 1 ≤ n) {Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hΩ : IsOpen Ω) {p : ℕ} {u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (h : PolyharmonicOn p u Ω)
    (j : ℕ) : PolyharmonicOn (p + j) (fun y => y 0 ^ j * u y) Ω := by
  have hs := contDiffOn_of_polyharmonicOn (by omega) hΩ h
  have he : (fun y : EuclideanSpace ℝ (Fin (n + 1)) => y 0 ^ j * u y) =
      fun y => inner ℝ (EuclideanSpace.single 0 1) y ^ j * u y := by
    funext y; simp [EuclideanSpace.inner_single_left]
  rw [he]
  exact polyharmonicOn_of_contDiffOn (contDiffOn_inner_pow_mul _ j hs)
    (laplacian_iterate_inner_pow_mul_eqOn_zero hΩ _ p j hs h.2)

/-- **[BDDeSS12, Proposition 2, p. 5]**: if `h` is `(p)`-polyharmonic in an open `Ω ⊆ ℝⁿ`, `n ≥ 2`,
so is `E h`, `E h(x) = Dh(x)x = ∑ᵢ xᵢ∂ᵢh` the Euler operator. -/
theorem polyharmonicOn_euler (hn : 2 ≤ n) {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {p : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ} (h : PolyharmonicOn p u Ω) :
    PolyharmonicOn p (fun y => fderiv ℝ u y y) Ω := by
  have hs := contDiffOn_of_polyharmonicOn hn hΩ h
  exact polyharmonicOn_of_contDiffOn (contDiffOn_euler hΩ hs)
    (laplacian_iterate_euler_eqOn_zero hΩ p hs h.2)

/-- **[BDDeSS12, Proposition 3, p. 5]**: if `h` is `(p)`-polyharmonic in an open `Ω ⊆ ℝⁿ`, `n ≥ 2`,
then `ρ^{2k}h` is `(p + k)`-polyharmonic in `Ω`, `ρ² = |x|²`. -/
theorem polyharmonicOn_normSq_pow_mul (hn : 2 ≤ n) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) {p : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ} (h : PolyharmonicOn p u Ω) (k : ℕ) :
    PolyharmonicOn (p + k) (fun y => (‖y‖ ^ 2) ^ k * u y) Ω := by
  have hs := contDiffOn_of_polyharmonicOn hn hΩ h
  exact polyharmonicOn_of_contDiffOn (contDiffOn_normSq_pow_mul k hs)
    (laplacian_iterate_normSq_pow_mul_eqOn_zero hΩ p k hs h.2)

/-! ### Almansi's decomposition -/

/-- A real harmonic function on `Ω`, read as a scalar of `Cl_{0,n}` on `𝔢(Ω)`: smooth with vanishing
Laplacian there, `n ≥ 2`. -/
theorem harmonicOnNhd_algebraMap_comp_symm (hn : 2 ≤ n) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) {v : EuclideanSpace ℝ (Fin n) → ℝ} (hv : HarmonicOnNhd v Ω) :
    CliffordSmoothOn (fun x => algebraMap ℝ (EuclideanCliffordAlgebra n)
        (v ((euclideanSpaceEquiv n).symm x))) ((euclideanSpaceEquiv n).symm ⁻¹' Ω) ∧
      ∀ x ∈ (euclideanSpaceEquiv n).symm ⁻¹' Ω, smoothLaplacian (fun x =>
        algebraMap ℝ (EuclideanCliffordAlgebra n) (v ((euclideanSpaceEquiv n).symm x))) x = 0 := by
  have hs := contDiffOn_of_harmonicOnNhd hn hv
  refine ⟨cliffordSmoothOn_algebraMap_comp_symm hs, fun x hx => ?_⟩
  have h := smoothLaplacian_iterate_algebraMap_comp_symm hΩ hs 1 x hx
  simp only [Function.iterate_one] at h
  rw [h, (hv _ hx).2.self_of_nhds, Pi.zero_apply, map_zero]

/-- The scalar part of a Clifford-valued function harmonic on `𝔢(Ω)` is harmonic on `Ω`. -/
theorem harmonicOnNhd_cliffordScalarCoord_comp {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) {W : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hW : CliffordSmoothOn W ((euclideanSpaceEquiv n).symm ⁻¹' Ω))
    (hWΔ : ∀ x ∈ (euclideanSpaceEquiv n).symm ⁻¹' Ω, smoothLaplacian W x = 0) :
    HarmonicOnNhd (fun z => cliffordScalarCoord n (W (euclideanSpaceEquiv n z))) Ω := by
  have hmem : ∀ y ∈ Ω, euclideanSpaceEquiv n y ∈ (euclideanSpaceEquiv n).symm ⁻¹' Ω :=
    fun y hy => by simpa using hy
  have hcL : ContDiffOn ℝ ∞ (cliffordCoordinatesL2 W) Ω :=
    (show ContDiffOn ℝ ∞ (cliffordCoordinates W) _ from hW).comp
      (euclideanSpaceEquiv n).contDiff.contDiffOn hmem
  intro y hy
  refine ⟨((contDiffOn_cliffordScalarCoord_comp hW).contDiffAt (hΩ.mem_nhds hy)).of_le
    (by norm_cast), ?_⟩
  filter_upwards [hΩ.mem_nhds hy] with z hz
  rw [laplacian_cliffordScalarCoord_comp ((hcL.contDiffAt (hΩ.mem_nhds hz)).of_le
    (by norm_cast)), hWΔ _ (hmem z hz), map_zero]
  rfl

/-- **Almansi's decomposition** [BDDeSS12, Theorem 1, p. 6] ([MR02, (7)]): on an open `Ω ⊆ ℝⁿ`,
`n ≥ 2`, star-like with centre `0`, a `(p)`-polyharmonic `h` is `h₀ + ρ²h₁ + ⋯ + ρ^{2p−2}h_{p−1}` with
`hᵢ` harmonic in `Ω`, and the `hᵢ` are unique: the scalar part of the Clifford decomposition
`exists_eq_almansiSum`, uniqueness by `eqOn_zero_of_almansiSum`. -/
theorem exists_almansi_real (hn : 2 ≤ n) {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    (hstar : StarConvex ℝ 0 Ω) {p : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : PolyharmonicOn p u Ω) :
    ∃ v : ℕ → EuclideanSpace ℝ (Fin n) → ℝ, (∀ i < p, HarmonicOnNhd (v i) Ω) ∧
      (∀ y ∈ Ω, u y = ∑ i ∈ Finset.range p, (‖y‖ ^ 2) ^ i * v i y) ∧
      ∀ w : ℕ → EuclideanSpace ℝ (Fin n) → ℝ, (∀ i < p, HarmonicOnNhd (w i) Ω) →
        (∀ y ∈ Ω, u y = ∑ i ∈ Finset.range p, (‖y‖ ^ 2) ^ i * w i y) →
          ∀ i < p, ∀ y ∈ Ω, w i y = v i y := by
  have hΩ' : IsOpen ((euclideanSpaceEquiv n).symm ⁻¹' Ω) :=
    hΩ.preimage (euclideanSpaceEquiv n).symm.continuous
  have hstar' : StarConvex ℝ 0 ((euclideanSpaceEquiv n).symm ⁻¹' Ω) :=
    StarConvex.linear_preimage (x := 0)
      ((euclideanSpaceEquiv n).symm : EuclideanPoint n →L[ℝ] EuclideanSpace ℝ (Fin n)).toLinearMap
      (by rw [map_zero]; exact hstar)
  have hmem : ∀ y ∈ Ω, euclideanSpaceEquiv n y ∈ (euclideanSpaceEquiv n).symm ⁻¹' Ω :=
    fun y hy => by simpa using hy
  have hs := contDiffOn_of_polyharmonicOn hn hΩ h
  have hF : ∀ x ∈ (euclideanSpaceEquiv n).symm ⁻¹' Ω,
      (smoothLaplacian^[p] fun x => algebraMap ℝ (EuclideanCliffordAlgebra n)
        (u ((euclideanSpaceEquiv n).symm x))) x = 0 := fun x hx => by
    rw [smoothLaplacian_iterate_algebraMap_comp_symm hΩ hs p x hx, h.2 _ hx, map_zero]
  obtain ⟨U, hU, hUeq⟩ :=
    exists_eq_almansiSum (by omega) hΩ' hstar' p (cliffordSmoothOn_algebraMap_comp_symm hs) hF
  set v : ℕ → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun i z => (-1) ^ i * cliffordScalarCoord n (U i (euclideanSpaceEquiv n z)) with hv
  have hvH : ∀ i < p, HarmonicOnNhd (v i) Ω := fun i hi =>
    (harmonicOnNhd_cliffordScalarCoord_comp hΩ (hU i hi).1 (hU i hi).2).const_smul
      (c := ((-1 : ℝ) ^ i))
  have hdec : ∀ y ∈ Ω, u y = ∑ i ∈ Finset.range p, (‖y‖ ^ 2) ^ i * v i y := fun y hy => by
    have h1 := congrArg (cliffordScalarCoord n) (hUeq _ (hmem y hy))
    simp only [ContinuousLinearEquiv.symm_apply_apply, Algebra.algebraMap_eq_smul_one, map_smul,
      cliffordScalarCoord_one, smul_eq_mul, mul_one, almansiSum, map_sum] at h1
    rw [h1]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [euclideanNormSq_euclideanSpaceEquiv_apply, neg_pow, hv]
    ring
  refine ⟨v, hvH, hdec, fun w hw hwu i hi y hy => ?_⟩
  -- uniqueness: the difference is an Almansi sum of zero
  set D : ℕ → EuclideanSpace ℝ (Fin n) → ℝ := fun i z => (-1) ^ i * (w i z - v i z) with hD
  have hDH : ∀ i < p, HarmonicOnNhd (D i) Ω := fun i hi =>
    ((hw i hi).sub (hvH i hi)).const_smul (c := ((-1 : ℝ) ^ i))
  have hU'H : ∀ i < p, CliffordSmoothOn (fun x => algebraMap ℝ (EuclideanCliffordAlgebra n)
      (D i ((euclideanSpaceEquiv n).symm x))) ((euclideanSpaceEquiv n).symm ⁻¹' Ω) ∧
      ∀ x ∈ (euclideanSpaceEquiv n).symm ⁻¹' Ω, smoothLaplacian (fun x =>
        algebraMap ℝ (EuclideanCliffordAlgebra n) (D i ((euclideanSpaceEquiv n).symm x))) x = 0 :=
    fun i hi => harmonicOnNhd_algebraMap_comp_symm hn hΩ (hDH i hi)
  have h0 : ∀ x ∈ (euclideanSpaceEquiv n).symm ⁻¹' Ω, almansiSum p (fun i x =>
      algebraMap ℝ (EuclideanCliffordAlgebra n) (D i ((euclideanSpaceEquiv n).symm x))) x = 0 :=
    fun x hx => by
      have hsum : ∑ i ∈ Finset.range p, (-euclideanNormSq x) ^ i *
          D i ((euclideanSpaceEquiv n).symm x) = 0 := by
        have h1 := hwu _ hx
        rw [hdec _ hx, ← sub_eq_zero, ← Finset.sum_sub_distrib] at h1
        rw [← neg_eq_zero, ← h1, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hD, ← euclideanNormSq_euclideanSpaceEquiv_apply, ContinuousLinearEquiv.apply_symm_apply,
          neg_pow]
        ring_nf
        rw [show (-1 : ℝ) ^ (i * 2) = 1 by rw [pow_mul']; norm_num]
        ring
      simp only [almansiSum, Algebra.smul_def, ← map_mul, ← map_sum, hsum, map_zero]
  have hz := eqOn_zero_of_almansiSum (by omega) hΩ' hstar' p hU'H h0 i hi _ (hmem y hy)
  rw [ContinuousLinearEquiv.symm_apply_apply, map_eq_zero_iff _ (algebraMap ℝ _).injective, hD,
    mul_eq_zero, sub_eq_zero] at hz
  exact hz.resolve_left (pow_ne_zero _ (by norm_num))

/-! ### The plane -/

/-- **Planar Poisson regularity**: a `C²` function `u` on an open `Ξ ⊆ ℝ²` whose `Δ_z u`
(`planarLaplacian`) is smooth there is smooth there (`contDiffOn_of_laplacian_eqOn`, `n = 2`). -/
theorem contDiffOn_of_planarLaplacian {Ξ : Set (Fin 2 → ℝ)} (hΞ : IsOpen Ξ)
    {u : (Fin 2 → ℝ) → ℝ} (hu : ContDiffOn ℝ 2 u Ξ) (hΔ : ContDiffOn ℝ ∞ (planarLaplacian u) Ξ) :
    ContDiffOn ℝ ∞ u Ξ := by
  set e := euclideanSpaceEquiv 2
  have hΩ : IsOpen (e ⁻¹' Ξ) := hΞ.preimage e.continuous
  have h := contDiffOn_of_laplacian_eqOn le_rfl hΩ (u := u ∘ e) (v := planarLaplacian u ∘ e)
    (hu.comp e.contDiff.contDiffOn fun _ h => h) (hΔ.comp e.contDiff.contDiffOn fun _ h => h)
    fun y hy => by
      have h2 : ContDiffAt ℝ 2 u (e y) := hu.contDiffAt (hΞ.mem_nhds hy)
      rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin 2) ℝ),
        Function.comp_apply, planarLaplacian_eq_sum_iteratedFDeriv h2]
      refine Finset.sum_congr rfl fun i _ => ?_
      have key := e.iteratedFDerivWithin_comp_right u uniqueDiffOn_univ (mem_univ (e y)) 2
      simp only [iteratedFDerivWithin_univ, preimage_univ] at key
      rw [key, ContinuousMultilinearMap.compContinuousLinearMap_apply]
      congr 1
      funext j
      fin_cases j <;> exact euclideanSpaceEquiv_basisFun i
  exact (h.comp e.symm.contDiff.contDiffOn fun x hx => by simpa using hx).congr
    fun x _ => by simp

/-- **A solution of `∂_z Δ_zᵘ w = 0` of class `C^{2μ+1}` is smooth**: for `u`, `v` of class
`C^{2μ+1}` on an open `Ξ ⊆ ℝ²` with `∂ₜ₁Δ_zᵘu + ∂ₜ₂Δ_zᵘv = 0`, `∂ₜ₁Δ_zᵘv − ∂ₜ₂Δ_zᵘu = 0` there,
`u` and `v` are `C^∞` there: `Δ_zᵘu − iΔ_zᵘv` is holomorphic (`contDiffOn_of_antiCauchyRiemann`),
and `Δ_z^{μ−j}u` is smooth by downward induction on `μ − j` (`contDiffOn_of_planarLaplacian`). -/
theorem contDiffOn_of_antiCauchyRiemann_planarLaplacian_iterate {Ξ : Set (Fin 2 → ℝ)}
    (hΞ : IsOpen Ξ) {μ : ℕ} {u v : (Fin 2 → ℝ) → ℝ} (hu : ContDiffOn ℝ (2 * μ + 1 : ℕ) u Ξ)
    (hv : ContDiffOn ℝ (2 * μ + 1 : ℕ) v Ξ)
    (h₁ : ∀ s ∈ Ξ, coordDeriv 0 (planarLaplacian^[μ] u) s +
      coordDeriv 1 (planarLaplacian^[μ] v) s = 0)
    (h₂ : ∀ s ∈ Ξ, coordDeriv 0 (planarLaplacian^[μ] v) s -
      coordDeriv 1 (planarLaplacian^[μ] u) s = 0) :
    ContDiffOn ℝ ∞ u Ξ ∧ ContDiffOn ℝ ∞ v Ξ := by
  obtain ⟨hU, hV⟩ := contDiffOn_of_antiCauchyRiemann hΞ
    (contDiffOn_planarLaplacian_iterate hΞ μ 1 hu) (contDiffOn_planarLaplacian_iterate hΞ μ 1 hv)
    h₁ h₂
  -- `Δ_z^{μ−j}` of a function of class `C^{2μ+1}` with `Δ_zᵘ` of it smooth is smooth
  have step : ∀ {g : (Fin 2 → ℝ) → ℝ}, ContDiffOn ℝ (2 * μ + 1 : ℕ) g Ξ →
      ContDiffOn ℝ ∞ (planarLaplacian^[μ] g) Ξ → ∀ j ≤ μ,
        ContDiffOn ℝ ∞ (planarLaplacian^[μ - j] g) Ξ := by
    intro g hg hgμ j hj
    induction j with
    | zero => simpa using hgμ
    | succ j ih =>
      refine contDiffOn_of_planarLaplacian hΞ
        (contDiffOn_planarLaplacian_iterate hΞ (μ - (j + 1)) 2 (hg.of_le (by norm_cast; omega))) ?_
      rw [← Function.iterate_succ_apply' planarLaplacian,
        show (μ - (j + 1)).succ = μ - j by omega]
      exact ih (by omega)
  exact ⟨by simpa using step hu hU μ le_rfl, by simpa using step hv hV μ le_rfl⟩

end CliffordAnalysis
