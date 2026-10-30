/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Polyaxial.Block.BlockLaurentEquations
public import CliffordAnalysis.Spherical.Polyaxial.PolyaxialLaurentConverse
public import CliffordAnalysis.Harmonic.HarmonicRegularity

/-!
# The radial profiles of the pieces `x^σ A^σ_{(k)}` of a monogenic function on a ball

For `ℝ^m = ℝ^{m_1} × ⋯ × ℝ^{m_N}`, `m_j ≥ 1`, `m ≥ 2`, and `f` monogenic on an open set
containing `B(0, R)`, [DSS92, II.2.3.4, (2.6), p. 238] writes the piece `ω^σ A^σ_{(k)}` of
`Π_{(k)} f` at fixed radii `(r_1, …, r_N)` as `ω^σ` times an element of `M_{(k)}`. Fixing a basis
`P_1, …, P_D` of `M⁺_{(k)}`, this file makes the coordinates of that element functions of the
radii: `x^σ A^σ_{(k)}(ρ_1ω_1, …, ρ_Nω_N) = ∑_i A_{σ,i}(ρ) ω^σ P_i(ω)` on `S`, with real profiles
`A_{σ,i}` that are `C^∞` in `ρ` on `∑_j ρ_j² < R²`.

* `exists_finset_leftInverse` — a linearly independent finite family of functions on a set `X`
  is already independent on a finite subset of `X`, with a linear left inverse.
* `eq_zero_of_polySphereRestrict_eq_zero` — a polynomial homogeneous in each block that vanishes
  on `S` is `0` (the Gaussian pairing is definite and a multiple of the pairing on `S`).
* `polySignBasis`, `polySignFrame`, `polySignFrame_injective` — the basis `P_i` of `M⁺_{(k)}` and
  the injective map `c ↦ ∑_i c_i ω^σ P_i(ω)` into functions on `S`.
* `harmonicOnNhd_polySignComponent`, `contDiffOn_polySignComponent` — the coordinates of
  `x^σ A^σ_{(k)}` are harmonic, hence `C^∞`, on `B(0, R)`.
* `polySignProfile`, `polySignComponent_polySphereRadialPoint_eq_frame`,
  `polySignProfile_eq_of_frame` — **(2.6) in coordinates**: at radii `ρ`, `√(∑_j ρ_j²) < R`,
  `x^σ A^σ_{(k)}(ρω) = ∑_i A_{σ,i}(ρ) ω^σ P_i(ω)`, and the `A_{σ,i}(ρ)` are unique.
* `contDiffOn_polySignProfile` — the profiles `A_{σ,i}` are `C^∞` on `√(∑_j ρ_j²) < R`: they are
  a fixed linear combination of values of `x^σ A^σ_{(k)}` at finitely many points `ρω_l`.

The radial relations (2.8)–(2.9) between the profiles are
`Polyaxial/Block/BlockLaurentRadial.lean`.

## Deviations from the source

The source takes `A^σ_{(k)}(r_1ω_1, …, r_Nω_N) ∈ M_{(k)}` as an element of a function space; here
it is read through a basis of `M⁺_{(k)}`, so the profiles are real functions. They are defined for
all real `ρ` in the ball, signs included, and are `C^∞` there; the source's radii are the
positive ones.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Metric
open scoped ContDiff

namespace CliffordAnalysis

/-! ## Finite independence sets -/

section LinearAlgebra

variable {ι X W : Type*} [Fintype ι] [AddCommGroup W] [Module ℝ W]

/-- The restriction `c ↦ (Φ c x)_{x ∈ F}` of a family of functions to a finite set `F`. -/
def finsetRestrictMap (Φ : (ι → ℝ) →ₗ[ℝ] X → W) (F : Finset X) : (ι → ℝ) →ₗ[ℝ] F → W :=
  LinearMap.pi fun x : F => LinearMap.proj (R := ℝ) (φ := fun _ : X => W) (x : X) ∘ₗ Φ

omit [Fintype ι] in
/-- `(Φ c x)_{x ∈ F}`, unfolding the definition. -/
theorem finsetRestrictMap_apply (Φ : (ι → ℝ) →ₗ[ℝ] X → W) (F : Finset X) (c : ι → ℝ)
    (x : F) : finsetRestrictMap Φ F c x = Φ c x := rfl

/-- **Independence on a finite set**: if `c ↦ ∑_i c_i φ_i` is injective into functions on `X`,
`ι` finite, then it is injective already on some finite `F ⊆ X`, with a linear left inverse
`(Φ c x)_{x ∈ F} ↦ c`. -/
theorem exists_finset_leftInverse (Φ : (ι → ℝ) →ₗ[ℝ] X → W) (hΦ : Function.Injective Φ) :
    ∃ (F : Finset X) (L : (F → W) →ₗ[ℝ] ι → ℝ), ∀ c, L (fun x : F => Φ c x) = c := by
  classical
  obtain ⟨F, -, hF⟩ := (measure fun F : Finset X =>
    Module.finrank ℝ (LinearMap.ker (finsetRestrictMap Φ F))).wf.has_min Set.univ ⟨∅, trivial⟩
  have hker : LinearMap.ker (finsetRestrictMap Φ F) = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun c hc => ?_
    by_contra hc0
    obtain ⟨x, hx⟩ : ∃ x, Φ c x ≠ 0 := by
      by_contra h
      exact hc0 (hΦ (by rw [map_zero]; exact funext fun x => of_not_not (not_exists.1 h x)))
    have hle : LinearMap.ker (finsetRestrictMap Φ (insert x F)) ≤
        LinearMap.ker (finsetRestrictMap Φ F) := by
      intro d hd
      rw [LinearMap.mem_ker] at hd ⊢
      funext y
      exact congrFun hd ⟨y, Finset.mem_insert_of_mem y.2⟩
    have hlt : LinearMap.ker (finsetRestrictMap Φ (insert x F)) <
        LinearMap.ker (finsetRestrictMap Φ F) := by
      refine lt_of_le_of_ne hle fun h => ?_
      have hc' : c ∈ LinearMap.ker (finsetRestrictMap Φ (insert x F)) := h ▸ hc
      exact hx (congrFun (LinearMap.mem_ker.1 hc') ⟨x, Finset.mem_insert_self x F⟩)
    exact hF (insert x F) trivial (Submodule.finrank_lt_finrank_of_lt hlt)
  obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective _ hker
  exact ⟨F, L, fun c => LinearMap.congr_fun hL c⟩

end LinearAlgebra

/-! ## The frame `c ↦ ∑_i c_i ω^σ P_i(ω)` on the product of spheres -/

section Frame

variable {N : ℕ} {m : Fin N → ℕ}

/-- **A polynomial homogeneous in each block vanishing on `S` is `0`**, `m_j ≥ 1`: its Gaussian
pairing with itself is a multiple of its pairing on `S` (`hermiteInner_eq_smul_polySphereInner`),
which vanishes, and the Gaussian pairing is definite. -/
theorem eq_zero_of_polySphereRestrict_eq_zero (hm : ∀ j, 0 < m j)
    {F : CliffordPolynomial (polyDim m)} {d : Fin N → ℕ}
    (hE : ∀ j, blockEuler (polyBlock m j) F = (d j : ℝ) • F)
    (h0 : ∀ q : PolySphere m, cliffordPolynomialRealize (polyDim m) F (polySpherePoint m q) = 0) :
    F = 0 := by
  refine eq_zero_of_cliffordScalarCoord_hermiteInner_self ?_
  have hr : polySphereRestrict F = 0 := funext h0
  rw [hermiteInner_eq_smul_polySphereInner hm hE hE, hr]
  simp [polySphereInner]

/-- The piece `r^{2·0} x^σ P` is `x^σ P`. -/
theorem polyaxialFischerPiece_zero {n : ℕ} (M : Fin N → Finset (Fin n)) (σ : Fin N → Bool)
    (P : CliffordPolynomial n) :
    polyaxialFischerPiece M 0 σ P = blockPositionMonomial M σ P := by
  rw [polyaxialFischerPiece_apply, ← MvPolynomial.C_apply, blockRadial, MvPolynomial.aeval_C,
    map_one, polynomialScalarMul_one]

/-- The dimension `D` of `M⁺_{(k)}`. -/
abbrev polySignDim (m : Fin N → ℕ) (k : Fin N → ℕ) : ℕ :=
  Module.finrank ℝ (blockMonogenicSubmodule (polyBlock m) k)

/-- **A basis `P_1, …, P_D` of `M⁺_{(k)}`** ([DSS92, II.2.2, p. 231]), fixed once for all. -/
def polySignBasis (m : Fin N → ℕ) (k : Fin N → ℕ) :
    Module.Basis (Fin (polySignDim m k)) ℝ (blockMonogenicSubmodule (polyBlock m) k) := by
  haveI := Module.Free.of_divisionRing ℝ (blockMonogenicSubmodule (polyBlock m) k)
  exact Module.finBasis ℝ _

/-- The polynomial `x^σ P_i`. -/
def polySignPoly (m : Fin N → ℕ) (σ : Fin N → Bool) (k : Fin N → ℕ) (i : Fin (polySignDim m k)) :
    CliffordPolynomial (polyDim m) :=
  blockPositionMonomial (polyBlock m) σ (polySignBasis m k i)

/-- `x^σ P_i` is homogeneous of degree `k_j + σ_j` in the block `j`. -/
theorem blockEuler_polySignPoly (σ : Fin N → Bool) (k : Fin N → ℕ) (i : Fin (polySignDim m k))
    (j : Fin N) :
    blockEuler (polyBlock m j) (polySignPoly m σ k i) =
      ((k j + (σ j).toNat : ℕ) : ℝ) • polySignPoly m σ k i :=
  blockEuler_blockPositionMonomial _ (polyBlock_disjoint m) k
    (fun j => ((polySignBasis m k i).2 j).2) σ j

/-- **The frame** `c ↦ (ω ↦ ∑_i c_i ω^σ P_i(ω))` into functions on `S`. -/
def polySignFrame (m : Fin N → ℕ) (σ : Fin N → Bool) (k : Fin N → ℕ) :
    (Fin (polySignDim m k) → ℝ) →ₗ[ℝ] PolySphere m → EuclideanCliffordAlgebra (polyDim m) :=
  (LinearMap.pi fun q => LinearMap.proj (R := ℝ)
      (φ := fun _ : EuclideanPoint (polyDim m) => EuclideanCliffordAlgebra (polyDim m))
      (polySpherePoint m q) ∘ₗ cliffordPolynomialRealize (polyDim m)) ∘ₗ
    polyaxialFischerPiece (polyBlock m) 0 σ ∘ₗ
      (blockMonogenicSubmodule (polyBlock m) k).subtype ∘ₗ
        (polySignBasis m k).equivFun.symm.toLinearMap

/-- The frame at `c` is `x^σ (∑_i c_i P_i)` on `S`. -/
theorem polySignFrame_apply (σ : Fin N → Bool) (k : Fin N → ℕ) (c : Fin (polySignDim m k) → ℝ)
    (q : PolySphere m) :
    polySignFrame m σ k c q = cliffordPolynomialRealize (polyDim m)
      (blockPositionMonomial (polyBlock m) σ ((polySignBasis m k).equivFun.symm c))
        (polySpherePoint m q) := by
  change cliffordPolynomialRealize (polyDim m) (polyaxialFischerPiece (polyBlock m) 0 σ
    ((polySignBasis m k).equivFun.symm c : CliffordPolynomial (polyDim m)))
      (polySpherePoint m q) = _
  rw [polyaxialFischerPiece_zero]

/-- The frame at `c` is `∑_i c_i ω^σ P_i(ω)`. -/
theorem polySignFrame_apply_eq_sum (σ : Fin N → Bool) (k : Fin N → ℕ)
    (c : Fin (polySignDim m k) → ℝ) (q : PolySphere m) :
    polySignFrame m σ k c q = ∑ i, c i • cliffordPolynomialRealize (polyDim m)
      (polySignPoly m σ k i) (polySpherePoint m q) := by
  simp only [polySignFrame, LinearMap.coe_comp, Function.comp_apply,
    Module.Basis.equivFun_symm_apply, LinearEquiv.coe_coe, Submodule.coe_subtype,
    Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul, LinearMap.pi_apply,
    LinearMap.proj_apply, polyaxialFischerPiece_zero,
    polySignPoly]

/-- **The frame is injective**, `m_j ≥ 1`: `ω^σ P(ω) = 0` on `S` with `P ∈ M⁺_{(k)}` forces
`x^σ P = 0`, hence `P = 0`. -/
theorem polySignFrame_injective (hm : ∀ j, 0 < m j) (σ : Fin N → Bool) (k : Fin N → ℕ) :
    Function.Injective (polySignFrame m σ k) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro c hc
  obtain ⟨P, hP⟩ : ∃ P, P = (polySignBasis m k).equivFun.symm c := ⟨_, rfl⟩
  have hQ : blockPositionMonomial (polyBlock m) σ (P : CliffordPolynomial (polyDim m)) = 0 :=
    eq_zero_of_polySphereRestrict_eq_zero hm (blockEuler_blockPositionMonomial _
      (polyBlock_disjoint m) k (fun j => (P.2 j).2) σ) fun q => by
        rw [hP, ← polySignFrame_apply]
        exact congrFun (LinearMap.mem_ker.1 hc) q
  rw [blockPositionMonomial_eq_zero_iff _ (polyBlock_disjoint m) (polyBlock_nonempty hm),
    ZeroMemClass.coe_eq_zero, hP] at hQ
  have h := congrArg (polySignBasis m k).equivFun hQ
  rwa [LinearEquiv.apply_symm_apply, map_zero] at h

end Frame

/-! ## The profiles -/

section Profile

variable {N : ℕ} {m : Fin N → ℕ}

/-- The point `(ρ_1ω_1, …, ρ_Nω_N)` has norm `√(∑_j ρ_j²)`. -/
theorem norm_symm_polySphereRadialPoint (ρ : Fin N → ℝ) (q : PolySphere m) :
    ‖(euclideanSpaceEquiv (polyDim m)).symm (polySphereRadialPoint m ρ q)‖ =
      Real.sqrt (∑ j, ρ j ^ 2) := by
  rw [eq_comm, Real.sqrt_eq_iff_eq_sq (Finset.sum_nonneg fun j _ => sq_nonneg _) (norm_nonneg _),
    polySphereRadialPoint, norm_sq_symm_polyFlattenEquiv]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : ‖((q j : unitSphere (m j)) : EuclideanSpace ℝ (Fin (m j)))‖ = 1 := by simp
  rw [← map_smul, ContinuousLinearEquiv.symm_apply_apply, norm_smul, h1]
  simp

/-- The coordinate `polyIndex m j r` of `(ρ_1ω_1, …, ρ_Nω_N)` is `ρ_j` times that of `ω`. -/
theorem polySphereRadialPoint_polyIndex (ρ : Fin N → ℝ) (q : PolySphere m) (j : Fin N)
    (r : Fin (m j)) :
    polySphereRadialPoint m ρ q (polyIndex m j r) =
      ρ j * polySpherePoint m q (polyIndex m j r) := by
  simp [polySphereRadialPoint, polySpherePoint, polyFlattenEquiv_polyIndex]

/-- `ρ ↦ (ρ_1ω_1, …, ρ_Nω_N)` is `C^∞` (it is linear). -/
theorem contDiff_polySphereRadialPoint (q : PolySphere m) :
    ContDiff ℝ ∞ fun ρ : Fin N → ℝ =>
      (euclideanSpaceEquiv (polyDim m)).symm (polySphereRadialPoint m ρ q) := by
  refine (euclideanSpaceEquiv (polyDim m)).symm.contDiff.comp (contDiff_pi.2 fun i => ?_)
  obtain ⟨j, r, rfl⟩ := exists_polyIndex_eq m i
  simp only [polySphereRadialPoint_polyIndex]
  exact (contDiff_apply ℝ (fun _ => ℝ) j).mul contDiff_const

section Expansion

variable (hm : ∀ j, 0 < m j) (hn : 2 ≤ polyDim m)
  {f : EuclideanPoint (polyDim m) → EuclideanCliffordAlgebra (polyDim m)}
  {Ω : Set (EuclideanPoint (polyDim m))} (hΩ : IsOpen Ω) (hf : CliffordContDiffOn 2 f Ω)
  (hD : Set.EqOn (smoothDirac f) 0 Ω) {R : ℝ}
  (hB : ball (0 : EuclideanSpace ℝ (Fin (polyDim m))) R ⊆ euclideanSpaceEquiv (polyDim m) ⁻¹' Ω)
include hm hn hΩ hf hD hB

/-- **The pieces are harmonic** on `B(0, R)`, coordinatewise: they are locally uniform limits of
the harmonic partial sums `∑_{d<L} Π^σ_{(k)} f_d`. -/
theorem harmonicOnNhd_polySignComponent (σ : Fin N → Bool) (k : Fin N → ℕ) :
    InnerProductSpace.HarmonicOnNhd (cliffordCoordinatesL2 (polySignComponent m f σ k))
      (ball 0 R) := by
  by_cases hR : R ≤ 0
  · intro x hx
    exact absurd (mem_ball_zero_iff.1 hx) (not_lt.2 ((hR.trans (norm_nonneg x))))
  have h0 : euclideanSpaceEquiv (polyDim m) 0 ∈ Ω := hB (mem_ball_self (not_le.1 hR))
  refine harmonicOnNhd_of_tendstoLocallyUniformlyOn_pi hn isOpen_ball
    (Eventually.of_forall fun L => ?_)
    (tendstoLocallyUniformlyOn_polySignComponent hm hn hΩ hf hD hB σ k)
  have hL : InnerProductSpace.HarmonicOnNhd (cliffordCoordinatesL2 (cliffordPolynomialRealize
      (polyDim m) (polyaxialSignProjection (polyBlock m) σ k
        (∑ d ∈ Finset.range L, taylorPolynomial f 0 d)))) (ball 0 R) := by
    refine (harmonicOnNhd_cliffordCoordinatesL2_realize ?_).mono (Set.subset_univ _)
    rw [← polyaxialSignProjection_polynomialLaplacian (polyBlock_disjoint m)
      (polyBlock_nonempty hm) polyBlock_cover, polynomialLaplacian_eq_zero_of_polynomialMonogenic
      (polynomialMonogenic_sum_taylorPolynomial hn hΩ hf hD h0 L), map_zero]
  convert hL using 1
  funext v
  simp [cliffordCoordinatesL2, cliffordCoordinates, map_sum]

/-- The coordinates of the pieces are `C^∞` on `B(0, R)`. -/
theorem contDiffOn_polySignComponent (σ : Fin N → Bool) (k : Fin N → ℕ) :
    ContDiffOn ℝ ∞ (cliffordCoordinatesL2 (polySignComponent m f σ k)) (ball 0 R) :=
  fun x hx => (contDiffAt_of_harmonicAt_pi hn
    (harmonicOnNhd_polySignComponent hm hn hΩ hf hD hB σ k x hx)).contDiffWithinAt

omit hm hn hΩ hf hD hB in
open Classical in
/-- **The radial profiles** `A_{σ,i}(ρ)` of the piece `x^σ A^σ_{(k)}`: the coordinates in the
basis `P_i` of `M⁺_{(k)}` of the element of `M_{(k)}` that the piece is at radii `ρ`
([DSS92, II.2.3.4, (2.6), p. 238]), and `0` where it is not of that form. -/
def polySignProfile (m : Fin N → ℕ)
    (f : EuclideanPoint (polyDim m) → EuclideanCliffordAlgebra (polyDim m)) (σ : Fin N → Bool)
    (k : Fin N → ℕ) (ρ : Fin N → ℝ) : Fin (polySignDim m k) → ℝ :=
  if h : ∃ c, ∀ q, polySignComponent m f σ k (polySphereRadialPoint m ρ q) =
      polySignFrame m σ k c q then h.choose else 0

/-- **(2.6) in coordinates** ([DSS92, II.2.3.4, (2.6), p. 238]), `m_j ≥ 1`, `m ≥ 2`: at radii
`ρ` with `√(∑_j ρ_j²) < R`, `x^σ A^σ_{(k)}(ρω) = ∑_i A_{σ,i}(ρ) ω^σ P_i(ω)` on `S`
(`polySignFrame_apply_eq_sum`). -/
theorem polySignComponent_polySphereRadialPoint_eq_frame (σ : Fin N → Bool) (k : Fin N → ℕ)
    {ρ : Fin N → ℝ} (hρ : Real.sqrt (∑ j, ρ j ^ 2) < R) (q : PolySphere m) :
    polySignComponent m f σ k (polySphereRadialPoint m ρ q) =
      polySignFrame m σ k (polySignProfile m f σ k ρ) q := by
  have hex : ∃ c, ∀ q, polySignComponent m f σ k (polySphereRadialPoint m ρ q) =
      polySignFrame m σ k c q := by
    obtain ⟨P, hP, hval⟩ :=
      exists_polySignComponent_polySphereRadialPoint hm hn hΩ hf hD hB σ k ρ hρ
    refine ⟨(polySignBasis m k).equivFun ⟨P, hP⟩, fun q => ?_⟩
    rw [hval, polySignFrame_apply, LinearEquiv.symm_apply_apply]
  simp only [polySignProfile, hex, ↓reduceDIte]
  exact hex.choose_spec q

/-- **The profiles are unique**: if `x^σ A^σ_{(k)}(ρω) = ∑_i c_i ω^σ P_i(ω)` on `S`, then
`c = A_σ(ρ)`. -/
theorem polySignProfile_eq_of_frame (σ : Fin N → Bool) (k : Fin N → ℕ) {ρ : Fin N → ℝ}
    (hρ : Real.sqrt (∑ j, ρ j ^ 2) < R) {c : Fin (polySignDim m k) → ℝ}
    (hc : ∀ q, polySignComponent m f σ k (polySphereRadialPoint m ρ q) =
      polySignFrame m σ k c q) :
    polySignProfile m f σ k ρ = c :=
  polySignFrame_injective hm σ k (funext fun q => by
    rw [← hc, polySignComponent_polySphereRadialPoint_eq_frame hm hn hΩ hf hD hB σ k hρ])

/-- **The profiles are `C^∞`** on `√(∑_j ρ_j²) < R`: by `exists_finset_leftInverse` there are
finitely many `ω_l ∈ S` and a linear map `L` with `A_σ(ρ) = L((x^σ A^σ_{(k)}(ρω_l))_l)`, and the
piece is `C^∞` on the ball (`contDiffOn_polySignComponent`). -/
theorem contDiffOn_polySignProfile (σ : Fin N → Bool) (k : Fin N → ℕ) :
    ContDiffOn ℝ ∞ (polySignProfile m f σ k) {ρ | Real.sqrt (∑ j, ρ j ^ 2) < R} := by
  obtain ⟨F, L, hL⟩ := exists_finset_leftInverse _ (polySignFrame_injective hm σ k)
  obtain ⟨L', hL'⟩ : ∃ L' : (F → EuclideanCliffordCoordinates (polyDim m)) →ₗ[ℝ]
      Fin (polySignDim m k) → ℝ, L' = L ∘ₗ LinearMap.pi fun x : F =>
        (euclideanCliffordCoordinateEquiv (polyDim m)).symm.toLinearMap ∘ₗ LinearMap.proj x :=
    ⟨_, rfl⟩
  have heq : ∀ ρ ∈ {ρ : Fin N → ℝ | Real.sqrt (∑ j, ρ j ^ 2) < R},
      polySignProfile m f σ k ρ = L' fun x : F => cliffordCoordinatesL2
        (polySignComponent m f σ k)
        ((euclideanSpaceEquiv (polyDim m)).symm (polySphereRadialPoint m ρ x)) := by
    intro ρ hρ
    rw [← hL (polySignProfile m f σ k ρ), hL']
    simp only [LinearMap.coe_comp, Function.comp_apply, cliffordCoordinatesL2, cliffordCoordinates,
      ContinuousLinearEquiv.apply_symm_apply]
    congr 1
    funext x
    rw [LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply]
    exact (polySignComponent_polySphereRadialPoint_eq_frame hm hn hΩ hf hD hB σ k hρ x).symm
  have hc : ContDiffOn ℝ ∞ (fun ρ : Fin N → ℝ => fun x : F => cliffordCoordinatesL2
      (polySignComponent m f σ k)
      ((euclideanSpaceEquiv (polyDim m)).symm (polySphereRadialPoint m ρ x)))
      {ρ | Real.sqrt (∑ j, ρ j ^ 2) < R} :=
    contDiffOn_pi.2 fun x => (contDiffOn_polySignComponent hm hn hΩ hf hD hB σ k).comp
      (contDiff_polySphereRadialPoint (x : PolySphere m)).contDiffOn fun ρ hρ => by
        rw [mem_ball_zero_iff, norm_symm_polySphereRadialPoint]
        exact hρ
  exact ((LinearMap.toContinuousLinearMap L').contDiff.comp_contDiffOn hc).congr heq
end Expansion

end Profile

end CliffordAnalysis
