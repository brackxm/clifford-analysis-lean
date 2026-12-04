/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Harmonic.Polyaxial.PolySphereSignKernel

/-!
# The integral form of `P^σ_{(k)}` and `Π_{(k)}` on all of `L₂(S; V)`

[DSS92, II.2.2, (2.2)–(2.3), p. 232] defines the projections of `L₂(S; V)`,
`S = S^{m_1−1} × ⋯ × S^{m_n−1}`, onto `M^σ_{(k)}` and `M_{(k)}` by their integral form,
`P^σ_{(k)} f(ω) = ω^σ ∫_S K_{(k)}(ω, η) η̄^σ f(η) dΣ(η)` and `Π_{(k)} = ∑_σ P^σ_{(k)}`.
`Harmonic/Polyaxial/PolySphereSignKernel.lean` proves these on restrictions of polynomials; this file
extends them to every `f ∈ L₂(S; Cl_{0,m})`, almost everywhere, as
`Spherical/ProjectionKernel.lean` does for one sphere.

The kernel is **separable** (`IsSeparableKernel`): `K_k(ω, η) = ∑ᵢ Yᵢ(η) Aᵢ(ω)` with `Yᵢ` an
orthonormal basis of `H_k` (`exists_sphericalMonogenicKernel_eq_sum`), and separable kernels are
closed under products and sums, so `ω^σ K_{(k)}(ω, η) η̄^σ = ∑ᵢ wᵢ(η) bᵢ(ω)` with `wᵢ` real
continuous (`isSeparableKernel_polySphereSignKernel`). The operator
`f ↦ (ω ↦ ∑ᵢ bᵢ(ω) ∫_S wᵢ f dΣ)` is then continuous and of finite rank on `L₂(S; V)`
(`IsSeparableKernel.exists_L2`), the weighted integrals `∫ wᵢ f` being inner products with
`wᵢ e_t` (`polySphereWeightL2`). It agrees with the orthogonal projection on the dense
restrictions of polynomials, hence everywhere.

* `IsSeparableKernel`, `IsSeparableKernel.mul`, `IsSeparableKernel.add`, `isSeparableKernel_sum`,
  `isSeparableKernel_left`, `isSeparableKernel_right`, `isSeparableKernel_ofFn_prod` — separable
  kernels and their closure properties.
* `exists_sphericalMonogenicKernel_eq_sum`, `isSeparableKernel_polySphereMonogenicKernel`,
  `isSeparableKernel_polySphereSignKernel` — `K_k`, `K_{(k)}` and `ω^σ K_{(k)} η̄^σ` are separable.
* `polySphereL2Clifford`, `polySphereWeightL2`, `IsSeparableKernel.exists_L2` — a separable
  kernel `G` gives a continuous `T` with `T f(ω) = ∫_S G(ω, η) f(η) dΣ(η)` a.e.
* `starProjection_polySpherePieceL2_ae_eq` — **(2.2) on `L₂`**: the orthogonal projection of `f`
  onto `M^σ_{(k)}` is `ω ↦ ω^σ ∫_S K_{(k)}(ω, η) η̄^σ f(η) dΣ(η)` a.e.
* `starProjection_polySphereMonogenicL2_ae_eq` — **(2.3) on `L₂`**: the orthogonal projection onto
  `M_{(k)}` is `ω ↦ ∑_σ ω^σ ∫_S K_{(k)}(ω, η) η̄^σ f(η) dΣ(η)` a.e.
* `polyaxialSignProjection_polySphereRadialPoint_ae_eq` — **(2.4)–(2.5) for polynomials**: at
  radii `ρ_j`, `(Π^σ_{(k)} f)(ρ_1ω_1, …, ρ_Nω_N) =
  ω^σ ∫_S K_{(k)}(ω, η) η̄^σ f(ρ_1η_1, …) dΣ(η)` a.e.

## Deviations from the source

As in `Harmonic/Polyaxial/PolySphereMonogenicKernel.lean`: `V = Cl_{0,m}`, `m_j ≥ 1`, the kernels `K_k`
include `σ(S^{m_j−1})⁻¹`, and `2k_j + m_j − 2 ≠ 0`. The source's (2.4)–(2.5) concern
`f ∈ L₂(Ω; V)` on a `Spin(m_1) × ⋯ × Spin(m_n)`-invariant domain `Ω`, fibred over the radii; that
setting (II.2.3.1) is `Harmonic/Polyaxial/PolyaxialDomainL2.lean`, and (2.4)–(2.5) are stated here for
polynomials at fixed radii, the case `f` continuous on a product of spheres of radii `ρ_j` being
the `L₂` statement applied to `ω ↦ f(ρ_1ω_1, …, ρ_Nω_N)`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory

open ClassicalAnalysis

namespace CliffordAnalysis

/-! ## Separable kernels -/

section Separable

variable {M : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- **A separable kernel** `G(x, y) = ∑ᵢ wᵢ(y) bᵢ(x)`, a finite sum with `wᵢ` real continuous and
`bᵢ` Clifford-valued with continuous coordinates. -/
def IsSeparableKernel (G : X → Y → EuclideanCliffordAlgebra M) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (w : ι → Y → ℝ) (b : ι → X → EuclideanCliffordAlgebra M),
    (∀ i, Continuous (w i)) ∧
      (∀ i, Continuous fun x => euclideanCliffordCoordinateEquiv M (b i x)) ∧
      ∀ x y, G x y = ∑ i, w i y • b i x

/-- Products of separable kernels are separable. -/
theorem IsSeparableKernel.mul {G H : X → Y → EuclideanCliffordAlgebra M} (hG : IsSeparableKernel G)
    (hH : IsSeparableKernel H) : IsSeparableKernel fun x y => G x y * H x y := by
  obtain ⟨ι, _, w, b, hw, hb, hGe⟩ := hG
  obtain ⟨κ, _, w', b', hw', hb', hHe⟩ := hH
  refine ⟨ι × κ, inferInstance, fun p y => w p.1 y * w' p.2 y, fun p x => b p.1 x * b' p.2 x,
    fun p => (hw p.1).mul (hw' p.2), fun p => continuous_coord_mul (hb p.1) (hb' p.2),
    fun x y => ?_⟩
  beta_reduce
  rw [hGe, hHe, Fintype.sum_mul_sum, Fintype.sum_prod_type]
  simp only [smul_mul_smul_comm]

/-- Sums of two separable kernels are separable. -/
theorem IsSeparableKernel.add {G H : X → Y → EuclideanCliffordAlgebra M} (hG : IsSeparableKernel G)
    (hH : IsSeparableKernel H) : IsSeparableKernel fun x y => G x y + H x y := by
  obtain ⟨ι, _, w, b, hw, hb, hGe⟩ := hG
  obtain ⟨κ, _, w', b', hw', hb', hHe⟩ := hH
  refine ⟨ι ⊕ κ, inferInstance, Sum.elim w w', Sum.elim b b', fun p => ?_, fun p => ?_,
    fun x y => ?_⟩
  · cases p <;> simp [hw, hw']
  · cases p <;> simp [hb, hb']
  · beta_reduce
    rw [hGe, hHe, Fintype.sum_sum_type]
    simp

/-- The zero kernel is separable. -/
theorem isSeparableKernel_zero : IsSeparableKernel fun (_ : X) (_ : Y) =>
    (0 : EuclideanCliffordAlgebra M) :=
  ⟨Empty, inferInstance, fun _ _ => 0, fun _ _ => 0, fun _ => continuous_const,
    fun e => e.elim, fun _ _ => by simp⟩

/-- Finite sums of separable kernels are separable. -/
theorem isSeparableKernel_sum {κ : Type*} (t : Finset κ)
    {G : κ → X → Y → EuclideanCliffordAlgebra M}
    (hG : ∀ s, IsSeparableKernel (G s)) : IsSeparableKernel fun x y => ∑ s ∈ t, G s x y := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using isSeparableKernel_zero
  | insert a t ha ih => simpa only [Finset.sum_insert ha] using (hG a).add ih

/-- A function of the first variable alone is separable. -/
theorem isSeparableKernel_left {c : X → EuclideanCliffordAlgebra M}
    (hc : Continuous fun x => euclideanCliffordCoordinateEquiv M (c x)) :
    IsSeparableKernel fun x (_ : Y) => c x :=
  ⟨Unit, inferInstance, fun _ _ => 1, fun _ => c, fun _ => continuous_const, fun _ => hc,
    fun x y => by simp⟩

/-- A function of the second variable alone is separable: its coordinates are the weights. -/
theorem isSeparableKernel_right {d : Y → EuclideanCliffordAlgebra M}
    (hd : Continuous fun y => euclideanCliffordCoordinateEquiv M (d y)) :
    IsSeparableKernel fun (_ : X) y => d y := by
  refine ⟨Finset (Fin M), inferInstance, fun B y => euclideanCliffordCoordinateEquiv M (d y) B,
    fun B _ => euclideanCliffordBasis M B, fun B => (continuous_apply B).comp hd,
    fun _ => continuous_const, fun x y => ?_⟩
  beta_reduce
  conv_lhs => rw [← (euclideanCliffordBasis M).sum_repr (d y)]
  simp [euclideanCliffordCoordinateEquiv]

/-- Ordered products `G_1(x, y) ⋯ G_N(x, y)` of separable kernels are separable. -/
theorem isSeparableKernel_ofFn_prod : ∀ {N : ℕ} (G : Fin N → X → Y → EuclideanCliffordAlgebra M),
    (∀ j, IsSeparableKernel (G j)) →
    IsSeparableKernel fun x y => (List.ofFn fun j => G j x y).prod
  | 0, _, _ => by
      simpa using isSeparableKernel_left (X := X) (Y := Y) (c := fun _ => 1)
        continuous_const
  | _ + 1, G, hG => by
      simp only [List.ofFn_succ, List.prod_cons]
      exact (hG 0).mul (isSeparableKernel_ofFn_prod (fun j => G j.succ) fun j => hG j.succ)

end Separable

/-- **The expansion of `K_k`**: `K_k(ω, η) = ∑ᵢ Yᵢ(η) Aᵢ(ω)` with `Yᵢ` real continuous and
`Aᵢ` restrictions of polynomials, from an orthonormal basis of `H_k`
(`sphericalMonogenicKernel_eq_sum`). -/
theorem exists_sphericalMonogenicKernel_eq_sum (n k : ℕ) :
    ∃ (ι : Type) (_ : Fintype ι) (Y : ι → unitSphere n → ℝ) (A : ι → CliffordPolynomial n),
      (∀ i, Continuous (Y i)) ∧
        ∀ ω η, sphericalMonogenicKernel n k ω η = ∑ i, Y i η • sphereRestrict n (A i) ω := by
  classical
  set a : ℝ := k + n - 2
  set c : ℝ := 2 * k + n - 2
  obtain ⟨b⟩ : Nonempty (OrthonormalBasis (Fin (Module.finrank ℝ (sphericalHarmonicLp n k))) ℝ
      (sphericalHarmonicLp n k)) := ⟨stdOrthonormalBasis ℝ _⟩
  choose q hq hqY using fun i => exists_sphericalHarmonicEval_eq k (b i)
  set Y := fun i η => sphericalHarmonicEval n k η (b i)
  set P := fun i => CliffordPolynomial.ofMvPolynomial (q i)
  have hYc : ∀ i, Continuous (Y i) := fun i => continuous_sphericalHarmonicEval k (b i)
  have hPY : ∀ i η, sphereRestrict n (P i) η = algebraMap ℝ _ (Y i η) := fun i η => by
    rw [sphereRestrict_ofMvPolynomial, ← hqY]
  refine ⟨Fin (Module.finrank ℝ (sphericalHarmonicLp n k)), inferInstance, fun i η => c⁻¹ * Y i η,
    fun i => polynomialAngularShift n a (P i), fun i => continuous_const.mul (hYc i),
    fun ω η => ?_⟩
  rw [sphericalMonogenicKernel_eq_sum b hPY, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => smul_smul _ _ _

section PolySphere

variable {N : ℕ} {m : Fin N → ℕ}

/-- `(ω, η) ↦ ι_j(K_k(ω_j, η_j))` is separable on `S × S`. -/
theorem isSeparableKernel_polyBlockMap_sphericalMonogenicKernel (j : Fin N) (k : ℕ) :
    IsSeparableKernel fun (ω η : PolySphere m) =>
      polyBlockMap m j (sphericalMonogenicKernel (m j) k (ω j) (η j)) := by
  obtain ⟨ι, _, Y, A, hY, hK⟩ := exists_sphericalMonogenicKernel_eq_sum (m j) k
  refine ⟨ι, inferInstance, fun i η => Y i (η j), fun i ω => polyBlockMap m j
    (sphereRestrict (m j) (A i) (ω j)), fun i => (hY i).comp (continuous_apply j),
    fun i => (continuous_coord_polyBlockMap
      (continuous_sphereCoordinates_sphereRestrict (A i))).comp
      (continuous_apply j), fun ω η => ?_⟩
  beta_reduce
  rw [hK, map_sum]
  simp only [map_smul]

/-- `K_{(k)}` is separable. -/
theorem isSeparableKernel_polySphereMonogenicKernel (k : Fin N → ℕ) :
    IsSeparableKernel (polySphereMonogenicKernel m k) :=
  isSeparableKernel_ofFn_prod _ fun j => isSeparableKernel_polyBlockMap_sphericalMonogenicKernel j _

/-- The kernel `ω^σ K_{(k)}(ω, η) η̄^σ` of `P^σ_{(k)}` is separable. -/
theorem isSeparableKernel_polySphereSignKernel (k : Fin N → ℕ) (σ : Fin N → Bool) :
    IsSeparableKernel fun (ω η : PolySphere m) => polySphereSign m σ ω *
      (polySphereMonogenicKernel m k ω η * cliffordConj (polySphereSign m σ η)) :=
  (isSeparableKernel_left (continuous_coord_polySphereSign σ)).mul
    ((isSeparableKernel_polySphereMonogenicKernel k).mul
      (isSeparableKernel_right (continuous_coord_cliffordConj (continuous_coord_polySphereSign σ))))

end PolySphere

/-! ## Integral operators with separable kernels on `L₂(S; V)` -/

section L2

variable {N : ℕ} {m : Fin N → ℕ}

/-- The integral does not see null sets. -/
theorem cliffordCoordIntegral_congr_ae {M : ℕ} {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {F G : X → EuclideanCliffordAlgebra M} (h : F =ᵐ[μ] G) :
    cliffordCoordIntegral μ F = cliffordCoordIntegral μ G := by
  rw [cliffordCoordIntegral, cliffordCoordIntegral]
  congr 1
  exact integral_congr_ae (h.mono fun η hη => by simp only [hη])

/-- The integral of `g F` does not see null sets of `F`. -/
theorem cliffordCoordIntegral_mul_congr_ae {M : ℕ} {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {F F' : X → EuclideanCliffordAlgebra M} (h : F =ᵐ[μ] F')
    (g : X → EuclideanCliffordAlgebra M) :
    cliffordCoordIntegral μ (fun η => g η * F η) = cliffordCoordIntegral μ (fun η => g η * F' η) :=
  cliffordCoordIntegral_congr_ae (h.mono fun η hη => by simp only [hη])

/-- A class of `L₂(S; V)` read as a Clifford-valued function. -/
def polySphereL2Clifford (f : PolySphereL2 m) :
    PolySphere m → EuclideanCliffordAlgebra (polyDim m) :=
  fun η => (euclideanCliffordCoordinateEquiv (polyDim m)).symm
    ((cliffordCoordinatesEuclideanEquiv (polyDim m)).symm (f η))

theorem coord_polySphereL2Clifford (f : PolySphereL2 m) (η : PolySphere m) :
    euclideanCliffordCoordinateEquiv (polyDim m) (polySphereL2Clifford f η) =
      (cliffordCoordinatesEuclideanEquiv (polyDim m)).symm (f η) := by
  simp [polySphereL2Clifford]

/-- An `L₂` class is integrable, the measure being finite. -/
theorem integrable_coord_polySphereL2Clifford (f : PolySphereL2 m) :
    Integrable (fun η => euclideanCliffordCoordinateEquiv (polyDim m) (polySphereL2Clifford f η))
      (polySphereMeasure m) := by
  simp only [coord_polySphereL2Clifford]
  exact (cliffordCoordinatesEuclideanEquiv (polyDim m)).symm.toContinuousLinearMap.integrable_comp
    ((Lp.memLp f).integrable one_le_two)

/-- A continuous real function times an `L₂` class is integrable. -/
theorem integrable_coord_smul_polySphereL2Clifford {w : PolySphere m → ℝ} (hw : Continuous w)
    (f : PolySphereL2 m) :
    Integrable (fun η => euclideanCliffordCoordinateEquiv (polyDim m)
      (w η • polySphereL2Clifford f η)) (polySphereMeasure m) := by
  simp only [map_smul]
  exact (integrable_coord_polySphereL2Clifford f).bdd_smul ‖(⟨w, hw⟩ : C(PolySphere m, ℝ))‖
    hw.aestronglyMeasurable
    (Filter.Eventually.of_forall fun η => (⟨w, hw⟩ : C(PolySphere m, ℝ)).norm_coe_le_norm η)

/-- A continuous Clifford-valued function times an `L₂` class is integrable. -/
theorem integrable_coord_mul_polySphereL2Clifford
    {g : PolySphere m → EuclideanCliffordAlgebra (polyDim m)}
    (hg : Continuous fun η => euclideanCliffordCoordinateEquiv (polyDim m) (g η))
    (f : PolySphereL2 m) :
    Integrable (fun η => euclideanCliffordCoordinateEquiv (polyDim m)
      (g η * polySphereL2Clifford f η)) (polySphereMeasure m) := by
  have h : ∀ η, g η * polySphereL2Clifford f η = ∑ B, euclideanCliffordBasis (polyDim m) B *
      (euclideanCliffordCoordinateEquiv (polyDim m) (g η) B • polySphereL2Clifford f η) := by
    intro η
    conv_lhs => rw [← (euclideanCliffordBasis (polyDim m)).sum_repr (g η)]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun B _ => ?_
    rw [smul_mul_assoc, mul_smul_comm]
    rfl
  simp only [h, map_sum]
  exact integrable_finsetSum _ fun B _ => integrable_coord_linearMap
    (LinearMap.mulLeft ℝ (euclideanCliffordBasis (polyDim m) B))
    (integrable_coord_smul_polySphereL2Clifford ((continuous_apply B).comp hg) f)

/-- The test function `η ↦ w(η) e_t`. -/
def polySphereWeightTest (w : C(PolySphere m, ℝ)) (t : Finset (Fin (polyDim m))) :
    C(PolySphere m, EuclideanCliffordCoordinates (polyDim m)) :=
  ⟨fun η => w η • Pi.single t 1, w.continuous.smul continuous_const⟩

/-- **The weighted integral on `L₂`**, `f ↦ ∫ w f dΣ`: its `t`-th coordinate is the inner product
with `w e_t`. -/
def polySphereWeightL2 (w : C(PolySphere m, ℝ)) :
    PolySphereL2 m →L[ℝ] EuclideanCliffordCoordinates (polyDim m) :=
  ∑ t, (innerSL ℝ (polySphereContinuousL2 m (polySphereWeightTest w t))).smulRight
    (Pi.single t (1 : ℝ))

theorem polySphereWeightL2_apply (w : C(PolySphere m, ℝ)) (f : PolySphereL2 m) :
    polySphereWeightL2 w f = ∫ η, w η • (cliffordCoordinatesEuclideanEquiv (polyDim m)).symm (f η)
      ∂polySphereMeasure m := by
  have hint := integrable_coord_smul_polySphereL2Clifford w.continuous f
  simp only [map_smul, coord_polySphereL2Clifford] at hint
  funext s
  have hs := (ContinuousLinearMap.proj (R := ℝ)
    (φ := fun _ : Finset (Fin (polyDim m)) => ℝ) s).integral_comp_comm hint
  simp only [ContinuousLinearMap.proj_apply] at hs
  rw [← hs]
  simp only [polySphereWeightL2, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, Pi.smul_apply, Pi.single_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [polySphereContinuousL2_ae_eq (polySphereWeightTest w s)] with η h
  rw [h]
  simp [polySphereWeightTest, cliffordCoordinatesEuclideanEquiv, PiLp.inner_apply, mul_comm]

/-- `c ↦ (ω ↦ b(ω) c)`, a linear map into the continuous functions. -/
def polySphereMulCoord (b : PolySphere m → EuclideanCliffordAlgebra (polyDim m))
    (hb : Continuous fun ω => euclideanCliffordCoordinateEquiv (polyDim m) (b ω)) :
    EuclideanCliffordCoordinates (polyDim m) →ₗ[ℝ]
      C(PolySphere m, EuclideanCliffordCoordinates (polyDim m)) where
  toFun c := ⟨fun ω => euclideanCliffordCoordinateEquiv (polyDim m)
      (b ω * (euclideanCliffordCoordinateEquiv (polyDim m)).symm c),
    continuous_coord_mul hb (by simpa using continuous_const)⟩
  map_add' c c' := ContinuousMap.ext fun ω => by simp [mul_add]
  map_smul' r c := ContinuousMap.ext fun ω => by simp

/-- **A separable kernel defines a continuous (finite-rank) operator on `L₂(S; V)`**: for
`G(ω, η) = ∑ᵢ wᵢ(η) bᵢ(ω)` there is `T` with `T f(ω) = ∫_S G(ω, η) f(η) dΣ(η)` almost everywhere. -/
theorem IsSeparableKernel.exists_L2
    {G : PolySphere m → PolySphere m → EuclideanCliffordAlgebra (polyDim m)}
    (hG : IsSeparableKernel G) :
    ∃ T : PolySphereL2 m →L[ℝ] PolySphereL2 m, ∀ f, T f =ᵐ[polySphereMeasure m] fun ω =>
      cliffordCoordinatesEuclideanEquiv (polyDim m) (euclideanCliffordCoordinateEquiv (polyDim m)
        (cliffordCoordIntegral (polySphereMeasure m) fun η =>
          G ω η * polySphereL2Clifford f η)) := by
  obtain ⟨ι, _, w, b, hw, hb, hGe⟩ := hG
  refine ⟨(polySphereContinuousL2 m).comp (∑ i, (LinearMap.toContinuousLinearMap
    (polySphereMulCoord (b i) (hb i))).comp (polySphereWeightL2 ⟨w i, hw i⟩)), fun f => ?_⟩
  filter_upwards [polySphereContinuousL2_ae_eq ((∑ i, (LinearMap.toContinuousLinearMap
    (polySphereMulCoord (b i) (hb i))).comp (polySphereWeightL2 ⟨w i, hw i⟩)) f)] with ω h
  rw [ContinuousLinearMap.comp_apply, h]
  congr 1
  have hfun : (fun η => G ω η * polySphereL2Clifford f η) = fun η => ∑ i,
      b i ω * (w i η • polySphereL2Clifford f η) := by
    funext η
    rw [hGe, Finset.sum_mul]
    simp only [smul_mul_assoc, mul_smul_comm]
  rw [hfun, cliffordCoordIntegral_finset_sum
    (F := fun i η => b i ω * (w i η • polySphereL2Clifford f η)) _
    fun i _ => integrable_coord_linearMap
    (LinearMap.mulLeft ℝ (b i ω)) (integrable_coord_smul_polySphereL2Clifford (hw i) f), map_sum]
  simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.coe_comp,
    Function.comp_apply, ContinuousMap.coe_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [cliffordCoordIntegral_mul_left _ (integrable_coord_smul_polySphereL2Clifford (hw i) f)]
  simp only [LinearMap.coe_toContinuousLinearMap', polySphereMulCoord, LinearMap.coe_mk,
    AddHom.coe_mk, ContinuousMap.coe_mk, polySphereWeightL2_apply, ContinuousMap.coe_mk]
  congr 2
  simp [cliffordCoordIntegral, coord_polySphereL2Clifford]

end L2

/-! ## `P^σ_{(k)}` and `Π_{(k)}` on `L₂(S; V)` -/

section Projection

variable {N : ℕ} {m : Fin N → ℕ}

/-- The class of `P|_S`, read back as a function, is `P|_S` almost everywhere. -/
theorem polySphereL2Clifford_polySphereRestrictL2 (P : CliffordPolynomial (polyDim m)) :
    polySphereL2Clifford (polySphereRestrictL2 m P) =ᵐ[polySphereMeasure m]
      polySphereRestrict P := by
  change polySphereL2Clifford (polySphereContinuousL2 m (polySphereRestrictCoord m P)) =ᵐ[_] _
  filter_upwards [polySphereContinuousL2_ae_eq (polySphereRestrictCoord m P)] with η h
  simp [polySphereL2Clifford, h, polySphereRestrictCoord_apply]

/-- The coordinates of `η ↦ ω^σ K_{(k)}(ω, η) η̄^σ` are continuous. -/
theorem continuous_coord_polySphereSignKernel (k : Fin N → ℕ) (σ : Fin N → Bool)
    (ω : PolySphere m) :
    Continuous fun η => euclideanCliffordCoordinateEquiv (polyDim m) (polySphereSign m σ ω *
      (polySphereMonogenicKernel m k ω η * cliffordConj (polySphereSign m σ η))) :=
  continuous_coord_mul continuous_const (continuous_coord_mul
    (continuous_coord_polySphereMonogenicKernel k ω)
    (continuous_coord_cliffordConj (continuous_coord_polySphereSign σ)))

/-- `∫ ω^σ K_{(k)}(ω, η) η̄^σ F(η) dΣ(η) = ω^σ ∫ K_{(k)}(ω, η) η̄^σ F(η) dΣ(η)`. -/
theorem cliffordCoordIntegral_polySphereSignKernel_mul (k : Fin N → ℕ) (σ : Fin N → Bool)
    {F : PolySphere m → EuclideanCliffordAlgebra (polyDim m)}
    (hF : ∀ g : PolySphere m → EuclideanCliffordAlgebra (polyDim m),
      (Continuous fun η => euclideanCliffordCoordinateEquiv (polyDim m) (g η)) →
        Integrable (fun η => euclideanCliffordCoordinateEquiv (polyDim m) (g η * F η))
          (polySphereMeasure m)) (ω : PolySphere m) :
    cliffordCoordIntegral (polySphereMeasure m) (fun η => polySphereSign m σ ω *
        (polySphereMonogenicKernel m k ω η * cliffordConj (polySphereSign m σ η)) * F η) =
      polySphereSign m σ ω * cliffordCoordIntegral (polySphereMeasure m) (fun η =>
        polySphereMonogenicKernel m k ω η * (cliffordConj (polySphereSign m σ η) * F η)) := by
  simpa only [mul_assoc] using cliffordCoordIntegral_mul_left (polySphereSign m σ ω)
    (hF _ (continuous_coord_mul (continuous_coord_polySphereMonogenicKernel k ω)
      (continuous_coord_cliffordConj (continuous_coord_polySphereSign σ))))

/-- **The integral form of `P^σ_{(k)}` on `L₂(S; V)`** ([DSS92, II.2.2, (2.2), p. 232]),
`m_j ≥ 1`, `2k_j + m_j − 2 ≠ 0`: for every `f ∈ L₂(S; V)`, the orthogonal projection of `f` onto
`M^σ_{(k)}` is `ω ↦ ω^σ ∫_S K_{(k)}(ω, η) η̄^σ f(η) dΣ(η)` almost everywhere. The kernel is
separable, so the right side is a finite-rank continuous operator; it agrees with the projection
on the dense restrictions of polynomials
(`polySphereSign_mul_cliffordCoordIntegral_polySphereMonogenicKernel`). -/
theorem starProjection_polySpherePieceL2_ae_eq (hm : ∀ j, 0 < m j) {k : Fin N → ℕ}
    (hc : ∀ j, (2 * k j + m j - 2 : ℝ) ≠ 0) (σ : Fin N → Bool) (f : PolySphereL2 m) :
    (polySpherePieceL2 m σ k).starProjection f =ᵐ[polySphereMeasure m] fun ω =>
      cliffordCoordinatesEuclideanEquiv (polyDim m) (euclideanCliffordCoordinateEquiv (polyDim m)
        (polySphereSign m σ ω * cliffordCoordIntegral (polySphereMeasure m) fun η =>
          polySphereMonogenicKernel m k ω η *
            (cliffordConj (polySphereSign m σ η) * polySphereL2Clifford f η))) := by
  obtain ⟨T, hT⟩ := (isSeparableKernel_polySphereSignKernel (m := m) k σ).exists_L2
  have hP : ∀ P, T (polySphereRestrictL2 m P) =
      (polySpherePieceL2 m σ k).starProjection (polySphereRestrictL2 m P) := by
    intro P
    have h2 := starProjection_polySpherePieceL2_polySphereRadialRestrictL2 hm (fun _ => 1) σ k P
    rw [polySphereRadialRestrictL2_one] at h2
    rw [h2]
    change T _ = polySphereContinuousL2 m (polySphereRestrictCoord m _)
    refine Lp.ext ((hT _).trans ?_)
    filter_upwards [polySphereContinuousL2_ae_eq
      (polySphereRestrictCoord m (polyaxialSignProjection (polyBlock m) σ k P))] with ω h
    rw [h, polySphereRestrictCoord_apply,
      cliffordCoordIntegral_mul_congr_ae (polySphereL2Clifford_polySphereRestrictL2 P),
      cliffordCoordIntegral_polySphereSignKernel_mul k σ (fun g hg =>
        (continuous_coord_mul hg
          (continuous_coord_polySphereRestrict P)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)),
      polySphereSign_mul_cliffordCoordIntegral_polySphereMonogenicKernel hm hc σ P ω]
  have hTeq : (T : PolySphereL2 m → PolySphereL2 m) = (polySpherePieceL2 m σ k).starProjection :=
    denseRange_polySphereRestrictL2.equalizer T.continuous
      (polySpherePieceL2 m σ k).starProjection.continuous (funext hP)
  rw [← congrFun hTeq f]
  filter_upwards [hT f] with ω h
  rw [h, cliffordCoordIntegral_polySphereSignKernel_mul k σ
    (fun g hg => integrable_coord_mul_polySphereL2Clifford hg f)]

/-- **The integral form of `Π_{(k)}` on `L₂(S; V)`** ([DSS92, II.2.2, (2.3), p. 232]),
`m_j ≥ 1`, `2k_j + m_j − 2 ≠ 0`: for every `f ∈ L₂(S; V)`, the orthogonal projection of `f` onto
`M_{(k)}` is `ω ↦ ∑_σ ω^σ ∫_S K_{(k)}(ω, η) η̄^σ f(η) dΣ(η)` almost everywhere. -/
theorem starProjection_polySphereMonogenicL2_ae_eq (hm : ∀ j, 0 < m j) {k : Fin N → ℕ}
    (hc : ∀ j, (2 * k j + m j - 2 : ℝ) ≠ 0) (f : PolySphereL2 m) :
    (polySphereMonogenicL2 m k).starProjection f =ᵐ[polySphereMeasure m] fun ω =>
      cliffordCoordinatesEuclideanEquiv (polyDim m) (euclideanCliffordCoordinateEquiv (polyDim m)
        (∑ σ, polySphereSign m σ ω * cliffordCoordIntegral (polySphereMeasure m) fun η =>
          polySphereMonogenicKernel m k ω η *
            (cliffordConj (polySphereSign m σ η) * polySphereL2Clifford f η))) := by
  obtain ⟨T, hT⟩ := (isSeparableKernel_sum (X := PolySphere m) (Y := PolySphere m)
    Finset.univ fun σ => isSeparableKernel_polySphereSignKernel (m := m) k σ).exists_L2
  -- the integral against the summed kernel, for any `F` with the integrability property
  have hsum : ∀ {F : PolySphere m → EuclideanCliffordAlgebra (polyDim m)},
      (∀ g : PolySphere m → EuclideanCliffordAlgebra (polyDim m),
        (Continuous fun η => euclideanCliffordCoordinateEquiv (polyDim m) (g η)) →
          Integrable (fun η => euclideanCliffordCoordinateEquiv (polyDim m) (g η * F η))
            (polySphereMeasure m)) → ∀ ω,
      cliffordCoordIntegral (polySphereMeasure m) (fun η => (∑ σ ∈ Finset.univ,
          polySphereSign m σ ω *
            (polySphereMonogenicKernel m k ω η * cliffordConj (polySphereSign m σ η))) * F η) =
        ∑ σ, polySphereSign m σ ω * cliffordCoordIntegral (polySphereMeasure m) fun η =>
          polySphereMonogenicKernel m k ω η * (cliffordConj (polySphereSign m σ η) * F η) := by
    intro F hF ω
    simp only [Finset.sum_mul]
    rw [cliffordCoordIntegral_finset_sum _ fun σ _ =>
      hF _ (continuous_coord_polySphereSignKernel k σ ω)]
    exact Finset.sum_congr rfl fun σ _ => cliffordCoordIntegral_polySphereSignKernel_mul k σ hF ω
  have hP : ∀ P, T (polySphereRestrictL2 m P) =
      (polySphereMonogenicL2 m k).starProjection (polySphereRestrictL2 m P) := by
    intro P
    rw [starProjection_polySphereRestrictL2 hm k P]
    change T _ = polySphereContinuousL2 m (polySphereRestrictCoord m _)
    refine Lp.ext ((hT _).trans ?_)
    filter_upwards [polySphereContinuousL2_ae_eq
      (polySphereRestrictCoord m (polyaxialProjection (polyBlock m) k P))] with ω h
    rw [h, polySphereRestrictCoord_apply,
      cliffordCoordIntegral_mul_congr_ae (polySphereL2Clifford_polySphereRestrictL2 P),
      hsum (fun g hg =>
        (continuous_coord_mul hg
          (continuous_coord_polySphereRestrict P)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)),
      (sum_polySphereSign_mul_cliffordCoordIntegral_polySphereMonogenicKernel hm hc P).1 ω]
  have hTeq : (T : PolySphereL2 m → PolySphereL2 m) = (polySphereMonogenicL2 m k).starProjection :=
    denseRange_polySphereRestrictL2.equalizer T.continuous
      (polySphereMonogenicL2 m k).starProjection.continuous (funext hP)
  rw [← congrFun hTeq f]
  filter_upwards [hT f] with ω h
  rw [h, hsum (fun g hg => integrable_coord_mul_polySphereL2Clifford hg f)]

/-- **(2.4)–(2.5) at fixed radii, for polynomials** ([DSS92, II.2.3.2, (2.4)–(2.5), p. 236]),
`m_j ≥ 1`, `2k_j + m_j − 2 ≠ 0`: for radii `ρ_j` and every polynomial `f`,
`(Π^σ_{(k)} f)(ρ_1ω_1, …, ρ_Nω_N) = ω^σ ∫_S K_{(k)}(ω, η) η̄^σ f(ρ_1η_1, …, ρ_Nη_N) dΣ(η)` for
almost every `ω ∈ S`: the projection at fixed radii
(`starProjection_polySpherePieceL2_polySphereRadialRestrictL2`) read through
`starProjection_polySpherePieceL2_ae_eq`. -/
theorem polyaxialSignProjection_polySphereRadialPoint_ae_eq (hm : ∀ j, 0 < m j)
    {k : Fin N → ℕ} (hc : ∀ j, (2 * k j + m j - 2 : ℝ) ≠ 0) (σ : Fin N → Bool)
    (ρ : Fin N → ℝ) (f : CliffordPolynomial (polyDim m)) :
    (fun ω => cliffordPolynomialRealize (polyDim m) (polyaxialSignProjection (polyBlock m) σ k f)
        (polySphereRadialPoint m ρ ω)) =ᵐ[polySphereMeasure m] fun ω =>
      polySphereSign m σ ω * cliffordCoordIntegral (polySphereMeasure m) fun η =>
        polySphereMonogenicKernel m k ω η * (cliffordConj (polySphereSign m σ η) *
          cliffordPolynomialRealize (polyDim m) f (polySphereRadialPoint m ρ η)) := by
  have h := starProjection_polySpherePieceL2_ae_eq hm hc σ (polySphereRadialRestrictL2 m ρ f)
  rw [starProjection_polySpherePieceL2_polySphereRadialRestrictL2 hm ρ σ k f] at h
  have hf : polySphereL2Clifford (polySphereRadialRestrictL2 m ρ f) =ᵐ[polySphereMeasure m]
      fun η => cliffordPolynomialRealize (polyDim m) f (polySphereRadialPoint m ρ η) := by
    change polySphereL2Clifford (polySphereContinuousL2 m (polySphereRadialRestrictCoord m ρ f))
      =ᵐ[_] _
    filter_upwards [polySphereContinuousL2_ae_eq (polySphereRadialRestrictCoord m ρ f)] with η h
    simp only [polySphereL2Clifford, h]
    simp [polySphereRadialRestrictCoord]
  change (polySphereContinuousL2 m (polySphereRadialRestrictCoord m ρ _) : _) =ᵐ[_] _ at h
  filter_upwards [h, polySphereContinuousL2_ae_eq (polySphereRadialRestrictCoord m ρ
    (polyaxialSignProjection (polyBlock m) σ k f))] with ω h₁ h₂
  rw [h₂] at h₁
  have h₃ := (euclideanCliffordCoordinateEquiv (polyDim m)).injective
    ((cliffordCoordinatesEuclideanEquiv (polyDim m)).injective h₁)
  rw [cliffordCoordIntegral_congr_ae (G := fun η => polySphereMonogenicKernel m k ω η *
    (cliffordConj (polySphereSign m σ η) *
      cliffordPolynomialRealize (polyDim m) f (polySphereRadialPoint m ρ η)))
    (hf.mono fun η hη => by simp only [hη])] at h₃
  simpa [polySphereRadialRestrictCoord] using h₃

end Projection

end CliffordAnalysis
