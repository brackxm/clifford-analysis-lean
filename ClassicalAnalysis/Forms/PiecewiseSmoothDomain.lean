/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Forms.CubeReparam
public import ClassicalAnalysis.Forms.CubeUnion

/-!
# Piecewise-smooth domains

Plan item 7, stage 1: the class of piecewise-smooth domains
of `ℝ^{n+1}` as one structure, in place of the hypotheses repeated in
`ClassicalAnalysis/Forms/CubeDivergence.lean` and `CubeUnion.lean`.

* `PiecewiseSmoothDomain n` — finitely many singular `(n + 1)`-cubes `φₖ`, each injective on
  `I^{n+1}` with `det Dφₖ > 0` there, their images meeting in null sets, and **the face gluing**: a
  cubical `n`-chain `boundary`, the outer boundary, differing from `∂(∑ₖ φₖ)` by a
  reparametrization-null chain (`ClassicalAnalysis/Forms/CubeReparam.lean`), so that interior faces
  glued through different parametrizations are dropped, with its faces in the domain;
  `carrier = ⋃ₖ φₖ(I^{n+1})`, the closed domain;
* `PiecewiseSmoothDomain.ofCubes` — the domain whose outer boundary is `∂(∑ₖ φₖ)` itself;
* `PiecewiseSmoothDomain.ofSigned` — **cubes of either orientation**: for `φₖ` with
  `det Dφₖ` of the sign `oₖ = ±1`, the boundary `∂(∑ₖ oₖ φₖ)`, the negative cubes reflected;
* `PiecewiseSmoothDomain.withBoundary` — the same cubes with another outer boundary chain `c`,
  differing from `∂Ω` by a reparametrization-null chain, with its faces in the domain;
* `boxCube a b`, the box `[a, b]` as an affine cube, and `PiecewiseSmoothDomain.box`;
* `PiecewiseSmoothDomain.setIntegral_familyDiv` — **the divergence theorem**
  `∫_Ω div V = ∫_{∂Ω} ι_V dx`, and `setIntegral_iUnion_familyDiv_signed` for signed cubes;
* `familyGradient`, `familyDiv_mul_familyGradient` — `div(u ∇v) = ⟨∇u, ∇v⟩ + u Δv`, `Δv` being
  `div ∇v`; `PiecewiseSmoothDomain.setIntegral_green_first`, `setIntegral_green_second` —
  **Green's identities** `∫_Ω (⟨∇u, ∇v⟩ + u Δv) = ∫_{∂Ω} ι_{u∇v} dx` and
  `∫_Ω (u Δv − v Δu) = ∫_{∂Ω} ι_{u∇v − v∇u} dx`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Finset

namespace ClassicalAnalysis

variable {n : ℕ}

/-- **A piecewise-smooth domain** of `ℝ^{n+1}`: finitely many singular `(n + 1)`-cubes, each
injective on `I^{n+1}` with positive Jacobian there, their images meeting in null sets, and an
outer boundary chain differing from `∂(∑ₖ φₖ)` by a reparametrization-null chain, with its faces in
`⋃ₖ φₖ(I^{n+1})`. -/
structure PiecewiseSmoothDomain (n : ℕ) where
  /-- The number of cubes. -/
  N : ℕ
  /-- The cubes `φₖ`. -/
  cube : Fin N → SingularCube (Fin (n + 1) → ℝ) (n + 1)
  injOn : ∀ k, InjOn (cube k).1 (cubeSet (n + 1))
  det_pos : ∀ k, ∀ u ∈ cubeSet (n + 1), 0 < (fderiv ℝ (cube k).1 u).det
  aedisjoint : Pairwise fun k l =>
    AEDisjoint volume ((cube k).1 '' cubeSet (n + 1)) ((cube l).1 '' cubeSet (n + 1))
  /-- The outer boundary chain. -/
  boundary : CubeChain (Fin (n + 1) → ℝ) n
  boundary_sub_mem : cubeChainBoundary (∑ k, Finsupp.single (cube k) 1) - boundary ∈
    cubeReparamNull (Fin (n + 1) → ℝ) n
  boundary_subset : ∀ τ ∈ boundary.support, τ.1 '' cubeSet n ⊆ ⋃ k, (cube k).1 '' cubeSet (n + 1)

namespace PiecewiseSmoothDomain

variable (D : PiecewiseSmoothDomain n)

/-- The closed domain `⋃ₖ φₖ(I^{n+1})`. -/
def carrier : Set (Fin (n + 1) → ℝ) := ⋃ k, (D.cube k).1 '' cubeSet (n + 1)

theorem isCompact_carrier : IsCompact D.carrier := isCompact_cubeUnion D.cube

theorem measurableSet_carrier : MeasurableSet D.carrier :=
  D.isCompact_carrier.isClosed.measurableSet

theorem interior_ae_eq_carrier : interior D.carrier =ᵐ[volume] D.carrier :=
  interior_ae_eq_cubeUnion D.cube D.det_pos

theorem mapsTo_cube {U : Set (Fin (n + 1) → ℝ)} (hK : D.carrier ⊆ U) (k : Fin D.N) :
    MapsTo (D.cube k).1 (cubeSet (n + 1)) U :=
  fun _ hu => hK (mem_iUnion.2 ⟨k, mem_image_of_mem _ hu⟩)

/-- The integral over `∂(∑ₖ φₖ)` is the integral over the outer boundary. -/
theorem cubeChainIntegral_boundary {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (ω : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) [⋀^Fin n]→L[ℝ] F) :
    cubeChainIntegral (cubeChainBoundary (∑ k, Finsupp.single (D.cube k) 1)) ω =
      cubeChainIntegral D.boundary ω :=
  cubeChainIntegral_congr_of_sub_mem D.boundary_sub_mem ω

/-- **The divergence theorem on a piecewise-smooth domain**: `∫_Ω div V = ∫_{∂Ω} ι_V dx` for `V`
of class `C¹` on an open `U ⊇ Ω`. -/
theorem setIntegral_familyDiv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {V : Fin (n + 1) → (Fin (n + 1) → ℝ) → F}
    {U : Set (Fin (n + 1) → ℝ)} (hU : IsOpen U) (hK : D.carrier ⊆ U)
    (hV : ∀ j, ContDiffOn ℝ 1 (V j) U) :
    ∫ x in D.carrier, familyDiv V x = cubeChainIntegral D.boundary (fluxForm V) := by
  rw [carrier, setIntegral_iUnion_familyDiv D.cube D.injOn D.det_pos D.aedisjoint hU hV
    (D.mapsTo_cube hK), cubeChainIntegral_boundary]

end PiecewiseSmoothDomain

/-- The faces of `∂c` lie in `⋃ₖ φₖ(I^{n+1})` when every cube of `c` is some `φₖ`. -/
private theorem image_subset_of_mem_support_boundary {ι : Type*}
    (φ : ι → SingularCube (Fin (n + 1) → ℝ) (n + 1)) {c : CubeChain (Fin (n + 1) → ℝ) (n + 1)}
    (hc : ∀ σ ∈ c.support, ∃ k, σ = φ k) {τ : SingularCube (Fin (n + 1) → ℝ) n}
    (hτ : τ ∈ (cubeChainBoundary c).support) :
    τ.1 '' cubeSet n ⊆ ⋃ k, (φ k).1 '' cubeSet (n + 1) := by
  obtain ⟨σ, hσ, i, t, ht, rfl⟩ := exists_face_of_mem_support_cubeChainBoundary hτ
  obtain ⟨k, rfl⟩ := hc σ hσ
  have ht' : t ∈ Icc (0 : ℝ) 1 := by
    rcases ht with rfl | rfl
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨zero_le_one, le_rfl⟩
  rintro _ ⟨u, hu, rfl⟩
  exact mem_iUnion.2 ⟨k, _, cubeFace_mem_cubeSet i ht' hu, rfl⟩

private theorem exists_eq_of_mem_support_sum {ι : Type*} [Fintype ι]
    (φ : ι → SingularCube (Fin (n + 1) → ℝ) (n + 1)) (o : ι → ℤ) {σ}
    (hσ : σ ∈ (∑ k, Finsupp.single (φ k) (o k)).support) : ∃ k, σ = φ k := by
  classical
  by_contra hne
  simp only [not_exists] at hne
  refine Finsupp.mem_support_iff.1 hσ ?_
  rw [Finset.sum_apply']
  exact Finset.sum_eq_zero fun k _ => Finsupp.single_eq_of_ne (hne k)

namespace PiecewiseSmoothDomain

/-- **The piecewise-smooth domain of finitely many glued cubes**, with boundary `∂(∑ₖ φₖ)`. -/
def ofCubes {N : ℕ} (φ : Fin N → SingularCube (Fin (n + 1) → ℝ) (n + 1))
    (hinj : ∀ k, InjOn (φ k).1 (cubeSet (n + 1)))
    (hdet : ∀ k, ∀ u ∈ cubeSet (n + 1), 0 < (fderiv ℝ (φ k).1 u).det)
    (hdisj : Pairwise fun k l =>
      AEDisjoint volume ((φ k).1 '' cubeSet (n + 1)) ((φ l).1 '' cubeSet (n + 1))) :
    PiecewiseSmoothDomain n where
  N := N
  cube := φ
  injOn := hinj
  det_pos := hdet
  aedisjoint := hdisj
  boundary := cubeChainBoundary (∑ k, Finsupp.single (φ k) 1)
  boundary_sub_mem := by rw [sub_self]; exact zero_mem _
  boundary_subset _ hτ := image_subset_cubeUnion_of_mem_support φ hτ

/-- The `k`-th cube of `ofSigned`: `φₖ`, reflected when `oₖ ≠ 1`. -/
def signedCube {N : ℕ} (φ : Fin N → SingularCube (Fin (n + 1) → ℝ) (n + 1)) (o : Fin N → ℤ)
    (k : Fin N) : SingularCube (Fin (n + 1) → ℝ) (n + 1) :=
  if o k = 1 then φ k else (φ k).reflect 0

theorem image_signedCube {N : ℕ} (φ : Fin N → SingularCube (Fin (n + 1) → ℝ) (n + 1))
    (o : Fin N → ℤ) (k : Fin N) :
    (signedCube φ o k).1 '' cubeSet (n + 1) = (φ k).1 '' cubeSet (n + 1) := by
  unfold signedCube
  split_ifs
  · rfl
  · exact (φ k).image_reflect 0

/-- **A piecewise-smooth domain from cubes of either orientation**: `det Dφₖ` has the sign
`oₖ = ±1` on `I^{n+1}`; the boundary is `∂(∑ₖ oₖ φₖ)`. -/
def ofSigned {N : ℕ} (φ : Fin N → SingularCube (Fin (n + 1) → ℝ) (n + 1)) (o : Fin N → ℤ)
    (hinj : ∀ k, InjOn (φ k).1 (cubeSet (n + 1)))
    (hdet : ∀ k, (o k = 1 ∧ ∀ u ∈ cubeSet (n + 1), 0 < (fderiv ℝ (φ k).1 u).det) ∨
      (o k = -1 ∧ ∀ u ∈ cubeSet (n + 1), (fderiv ℝ (φ k).1 u).det < 0))
    (hdisj : Pairwise fun k l =>
      AEDisjoint volume ((φ k).1 '' cubeSet (n + 1)) ((φ l).1 '' cubeSet (n + 1))) :
    PiecewiseSmoothDomain n where
  N := N
  cube := signedCube φ o
  injOn k := by
    unfold signedCube
    split_ifs
    · exact hinj k
    · exact injOn_reflect 0 (hinj k)
  det_pos k u hu := by
    unfold signedCube
    split_ifs with h
    · rcases hdet k with ⟨-, h'⟩ | ⟨h1, -⟩
      · exact h' u hu
      · rw [h1] at h; exact absurd h (by decide)
    · rcases hdet k with ⟨h1, -⟩ | ⟨-, h'⟩
      · exact absurd h1 h
      · exact det_fderiv_reflect_pos 0 (h' _ (cubeReflect_mem_cubeSet 0 hu))
  aedisjoint k l hkl := by
    show AEDisjoint volume ((signedCube φ o k).1 '' cubeSet (n + 1))
      ((signedCube φ o l).1 '' cubeSet (n + 1))
    rw [image_signedCube, image_signedCube]
    exact hdisj hkl
  boundary := cubeChainBoundary (∑ k, Finsupp.single (φ k) (o k))
  boundary_sub_mem := by
    rw [map_sum, map_sum, ← Finset.sum_sub_distrib]
    refine AddSubgroup.sum_mem _ fun k _ => ?_
    unfold signedCube
    split_ifs with h
    · rw [h, sub_self]; exact zero_mem _
    · rcases hdet k with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact absurd h1 h
      · rw [h1, show Finsupp.single (φ k) (-1 : ℤ) = -Finsupp.single (φ k) 1 from
          (Finsupp.single_neg _ _), map_neg, sub_neg_eq_add]
        exact cubeChainBoundary_reflect_add_mem (φ k) 0
  boundary_subset τ hτ := by
    have h := image_subset_of_mem_support_boundary φ
      (fun σ hσ => exists_eq_of_mem_support_sum φ o hσ) hτ
    simpa only [image_signedCube] using h

theorem carrier_ofSigned {N : ℕ} (φ : Fin N → SingularCube (Fin (n + 1) → ℝ) (n + 1))
    (o : Fin N → ℤ) (hinj : ∀ k, InjOn (φ k).1 (cubeSet (n + 1)))
    (hdet : ∀ k, (o k = 1 ∧ ∀ u ∈ cubeSet (n + 1), 0 < (fderiv ℝ (φ k).1 u).det) ∨
      (o k = -1 ∧ ∀ u ∈ cubeSet (n + 1), (fderiv ℝ (φ k).1 u).det < 0))
    (hdisj : Pairwise fun k l =>
      AEDisjoint volume ((φ k).1 '' cubeSet (n + 1)) ((φ l).1 '' cubeSet (n + 1))) :
    (ofSigned φ o hinj hdet hdisj).carrier = ⋃ k, (φ k).1 '' cubeSet (n + 1) := by
  show ⋃ k, (signedCube φ o k).1 '' cubeSet (n + 1) = _
  simp only [image_signedCube]

/-- **A piecewise-smooth domain with another outer boundary chain**: the same cubes, the boundary
replaced by a chain `c` differing from `∂Ω` by a reparametrization-null chain, with its faces in
the domain; for instance `∂(∑ₖ oₖ φₖ)` with its cancelling interior faces dropped. -/
def withBoundary (D : PiecewiseSmoothDomain n) (c : CubeChain (Fin (n + 1) → ℝ) n)
    (hc : D.boundary - c ∈ cubeReparamNull (Fin (n + 1) → ℝ) n)
    (hsub : ∀ τ ∈ c.support, τ.1 '' cubeSet n ⊆ D.carrier) : PiecewiseSmoothDomain n where
  N := D.N
  cube := D.cube
  injOn := D.injOn
  det_pos := D.det_pos
  aedisjoint := D.aedisjoint
  boundary := c
  boundary_sub_mem := by
    rw [← sub_add_sub_cancel _ D.boundary c]
    exact add_mem D.boundary_sub_mem hc
  boundary_subset := hsub

@[simp] theorem carrier_withBoundary (D : PiecewiseSmoothDomain n)
    (c : CubeChain (Fin (n + 1) → ℝ) n) (hc : D.boundary - c ∈ cubeReparamNull (Fin (n + 1) → ℝ) n)
    (hsub : ∀ τ ∈ c.support, τ.1 '' cubeSet n ⊆ D.carrier) :
    (D.withBoundary c hc hsub).carrier = D.carrier :=
  rfl

@[simp] theorem boundary_withBoundary (D : PiecewiseSmoothDomain n)
    (c : CubeChain (Fin (n + 1) → ℝ) n) (hc : D.boundary - c ∈ cubeReparamNull (Fin (n + 1) → ℝ) n)
    (hsub : ∀ τ ∈ c.support, τ.1 '' cubeSet n ⊆ D.carrier) :
    (D.withBoundary c hc hsub).boundary = c :=
  rfl

end PiecewiseSmoothDomain

/-- **The divergence theorem on a union of cube images of either orientation**: for `φₖ`
injective on `I^{n+1}` with `det Dφₖ` of the sign `oₖ = ±1` there, the images meeting in null sets,
`∫_{⋃ φₖ(I^{n+1})} div V = ∫_{∂(∑ₖ oₖ φₖ)} ι_V dx`. -/
theorem setIntegral_iUnion_familyDiv_signed {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {N : ℕ} (φ : Fin N → SingularCube (Fin (n + 1) → ℝ) (n + 1))
    (o : Fin N → ℤ) (hinj : ∀ k, InjOn (φ k).1 (cubeSet (n + 1)))
    (hdet : ∀ k, (o k = 1 ∧ ∀ u ∈ cubeSet (n + 1), 0 < (fderiv ℝ (φ k).1 u).det) ∨
      (o k = -1 ∧ ∀ u ∈ cubeSet (n + 1), (fderiv ℝ (φ k).1 u).det < 0))
    (hdisj : Pairwise fun k l =>
      AEDisjoint volume ((φ k).1 '' cubeSet (n + 1)) ((φ l).1 '' cubeSet (n + 1)))
    {V : Fin (n + 1) → (Fin (n + 1) → ℝ) → F} {U : Set (Fin (n + 1) → ℝ)} (hU : IsOpen U)
    (hV : ∀ j, ContDiffOn ℝ 1 (V j) U) (hφU : ∀ k, MapsTo (φ k).1 (cubeSet (n + 1)) U) :
    ∫ x in ⋃ k, (φ k).1 '' cubeSet (n + 1), familyDiv V x =
      cubeChainIntegral (cubeChainBoundary (∑ k, Finsupp.single (φ k) (o k))) (fluxForm V) := by
  have h := (PiecewiseSmoothDomain.ofSigned φ o hinj hdet hdisj).setIntegral_familyDiv hU
    (by rw [PiecewiseSmoothDomain.carrier_ofSigned]; exact iUnion_subset fun k =>
      (hφU k).image_subset) hV
  rwa [PiecewiseSmoothDomain.carrier_ofSigned] at h


/-! ## Boxes -/

/-- The linear part `u ↦ (b − a) ⊙ u` of the affine parametrization of a box. -/
def boxCubeLinear {p : ℕ} (a b : Fin p → ℝ) : (Fin p → ℝ) →L[ℝ] Fin p → ℝ :=
  LinearMap.toContinuousLinearMap (Matrix.toLin' (Matrix.diagonal (b - a)))

theorem boxCubeLinear_apply {p : ℕ} (a b u : Fin p → ℝ) (i : Fin p) :
    boxCubeLinear a b u i = (b i - a i) * u i := by
  simp [boxCubeLinear, Matrix.mulVec_diagonal]

/-- **The box `[a, b]` as a singular cube**, `u ↦ a + (b − a) ⊙ u`. -/
def boxCube {p : ℕ} (a b : Fin p → ℝ) : SingularCube (Fin p → ℝ) p :=
  ⟨fun u => a + boxCubeLinear a b u, contDiff_const.add (boxCubeLinear a b).contDiff⟩

theorem fderiv_boxCube {p : ℕ} (a b u : Fin p → ℝ) :
    fderiv ℝ (boxCube a b).1 u = boxCubeLinear a b :=
  ((boxCubeLinear a b).hasFDerivAt.const_add a).fderiv

theorem det_fderiv_boxCube_pos {p : ℕ} {a b : Fin p → ℝ} (hab : ∀ i, a i < b i)
    (u : Fin p → ℝ) : 0 < (fderiv ℝ (boxCube a b).1 u).det := by
  rw [fderiv_boxCube]
  change 0 < LinearMap.det (Matrix.toLin' (Matrix.diagonal (b - a)))
  rw [LinearMap.det_toLin', Matrix.det_diagonal]
  exact Finset.prod_pos fun i _ => sub_pos.2 (hab i)

theorem injective_boxCube {p : ℕ} {a b : Fin p → ℝ} (hab : ∀ i, a i < b i) :
    Function.Injective (boxCube a b).1 := fun u v h => funext fun i => by
  have := congrFun h i
  simp only [boxCube, Pi.add_apply, boxCubeLinear_apply, add_right_inj] at this
  exact mul_left_cancel₀ (sub_pos.2 (hab i)).ne' this

theorem image_boxCube {p : ℕ} {a b : Fin p → ℝ} (hab : ∀ i, a i < b i) :
    (boxCube a b).1 '' cubeSet p = Icc a b := by
  ext y
  simp only [mem_image, boxCube, cubeSet, Set.mem_Icc]
  constructor
  · rintro ⟨u, ⟨hu0, hu1⟩, rfl⟩
    refine ⟨fun i => ?_, fun i => ?_⟩ <;>
      simp only [Pi.add_apply, boxCubeLinear_apply] <;>
      nlinarith [hu0 i, hu1 i, hab i, show (0 : Fin p → ℝ) i = 0 from rfl,
        show (1 : Fin p → ℝ) i = 1 from rfl]
  · rintro ⟨h0, h1⟩
    refine ⟨fun i => (y i - a i) / (b i - a i), ⟨fun i => ?_, fun i => ?_⟩, funext fun i => ?_⟩
    · exact div_nonneg (sub_nonneg.2 (h0 i)) (sub_pos.2 (hab i)).le
    · exact (div_le_one (sub_pos.2 (hab i))).2 (by linarith [h1 i])
    · simp only [Pi.add_apply, boxCubeLinear_apply]
      field_simp [(sub_pos.2 (hab i)).ne']
      ring

namespace PiecewiseSmoothDomain

/-- **The box `[a, b]` as a piecewise-smooth domain**, one affine cube. -/
def box (a b : Fin (n + 1) → ℝ) (hab : ∀ i, a i < b i) : PiecewiseSmoothDomain n :=
  ofCubes (fun _ : Fin 1 => boxCube a b) (fun _ => (injective_boxCube hab).injOn)
    (fun _ u _ => det_fderiv_boxCube_pos hab u) (fun k l hkl => absurd (Subsingleton.elim k l) hkl)

theorem carrier_box (a b : Fin (n + 1) → ℝ) (hab : ∀ i, a i < b i) :
    (box a b hab).carrier = Icc a b := by
  show ⋃ _ : Fin 1, (boxCube a b).1 '' cubeSet (n + 1) = _
  rw [iUnion_const, image_boxCube hab]

end PiecewiseSmoothDomain

/-! ## Green's identities -/

/-- The gradient `∇u = (∂ⱼu)ⱼ` as a family; `Δu = div ∇u = familyDiv (familyGradient u)`. -/
def familyGradient {m : ℕ} (u : (Fin m → ℝ) → ℝ) (j : Fin m) (x : Fin m → ℝ) : ℝ :=
  fderiv ℝ u x (Pi.single j 1)

/-- **`div(u ∇v) = ⟨∇u, ∇v⟩ + u Δv`.** -/
theorem familyDiv_mul_familyGradient {m : ℕ} {u v : (Fin m → ℝ) → ℝ} {x : Fin m → ℝ}
    (hu : DifferentiableAt ℝ u x) (hv : ∀ j, DifferentiableAt ℝ (familyGradient v j) x) :
    familyDiv (fun j y => u y * familyGradient v j y) x =
      ∑ j, familyGradient u j x * familyGradient v j x + u x * familyDiv (familyGradient v) x := by
  simp only [familyDiv, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [fderiv_fun_mul hu (hv j)]
  simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    familyGradient]
  ring

/-- `∇v` is of class `C¹` for `v` of class `C²` on an open set. -/
theorem contDiffOn_familyGradient {m : ℕ} {v : (Fin m → ℝ) → ℝ} {U : Set (Fin m → ℝ)}
    (hU : IsOpen U) (hv : ContDiffOn ℝ 2 v U) (j : Fin m) :
    ContDiffOn ℝ 1 (familyGradient v j) U :=
  (hv.fderiv_of_isOpen hU (by norm_num)).clm_apply contDiffOn_const

/-- `u ∇v` is of class `C¹` for `u` of class `C¹` and `v` of class `C²` on an open set. -/
theorem contDiffOn_mul_familyGradient {m : ℕ} {u v : (Fin m → ℝ) → ℝ}
    {U : Set (Fin m → ℝ)} (hU : IsOpen U) (hu : ContDiffOn ℝ 1 u U) (hv : ContDiffOn ℝ 2 v U)
    (j : Fin m) : ContDiffOn ℝ 1 (fun y => u y * familyGradient v j y) U :=
  hu.mul (contDiffOn_familyGradient hU hv j)

/-- `div(u ∇v) = ⟨∇u, ∇v⟩ + u Δv` at the points of an open set where `u` is `C¹` and `v` is
`C²`. -/
theorem familyDiv_green_eq {m : ℕ} {u v : (Fin m → ℝ) → ℝ} {U : Set (Fin m → ℝ)}
    (hU : IsOpen U) (hu : ContDiffOn ℝ 1 u U) (hv : ContDiffOn ℝ 2 v U) {x : Fin m → ℝ}
    (hx : x ∈ U) :
    familyDiv (fun j y => u y * familyGradient v j y) x =
      ∑ j, familyGradient u j x * familyGradient v j x + u x * familyDiv (familyGradient v) x :=
  familyDiv_mul_familyGradient ((hu.contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero)
    fun j => ((contDiffOn_familyGradient hU hv j).contDiffAt (hU.mem_nhds hx)).differentiableAt
      one_ne_zero

/-- `div V` is continuous for `V` of class `C¹` on an open set. -/
theorem continuousOn_familyDiv {m : ℕ} {V : Fin m → (Fin m → ℝ) → ℝ}
    {U : Set (Fin m → ℝ)} (hU : IsOpen U) (hV : ∀ j, ContDiffOn ℝ 1 (V j) U) :
    ContinuousOn (familyDiv V) U :=
  continuousOn_finsetSum _ fun j _ =>
    ((hV j).continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const

namespace PiecewiseSmoothDomain

variable (D : PiecewiseSmoothDomain n)

/-- **Green's first identity on a piecewise-smooth domain**:
`∫_Ω (⟨∇u, ∇v⟩ + u Δv) = ∫_{∂Ω} ι_{u∇v} dx`, `u` of class `C¹` and `v` of class `C²` near `Ω`. -/
theorem setIntegral_green_first {u v : (Fin (n + 1) → ℝ) → ℝ} {U : Set (Fin (n + 1) → ℝ)}
    (hU : IsOpen U) (hK : D.carrier ⊆ U) (hu : ContDiffOn ℝ 1 u U) (hv : ContDiffOn ℝ 2 v U) :
    ∫ x in D.carrier, (∑ j, familyGradient u j x * familyGradient v j x +
        u x * familyDiv (familyGradient v) x) =
      cubeChainIntegral D.boundary (fluxForm fun j y => u y * familyGradient v j y) := by
  rw [← D.setIntegral_familyDiv hU hK (contDiffOn_mul_familyGradient hU hu hv)]
  exact setIntegral_congr_fun D.measurableSet_carrier fun x hx =>
    (familyDiv_green_eq hU hu hv (hK hx)).symm

/-- **Green's second identity on a piecewise-smooth domain**:
`∫_Ω (u Δv − v Δu) = ∫_{∂Ω} ι_{u∇v} dx − ∫_{∂Ω} ι_{v∇u} dx`, `u`, `v` of class `C²` near `Ω`. -/
theorem setIntegral_green_second {u v : (Fin (n + 1) → ℝ) → ℝ} {U : Set (Fin (n + 1) → ℝ)}
    (hU : IsOpen U) (hK : D.carrier ⊆ U) (hu : ContDiffOn ℝ 2 u U) (hv : ContDiffOn ℝ 2 v U) :
    ∫ x in D.carrier, (u x * familyDiv (familyGradient v) x - v x * familyDiv (familyGradient u) x) =
      cubeChainIntegral D.boundary (fluxForm fun j y => u y * familyGradient v j y) -
        cubeChainIntegral D.boundary (fluxForm fun j y => v y * familyGradient u j y) := by
  have hu1 : ContDiffOn ℝ 1 u U := hu.of_le (by norm_num)
  have hv1 : ContDiffOn ℝ 1 v U := hv.of_le (by norm_num)
  have hint : ∀ {a b : (Fin (n + 1) → ℝ) → ℝ}, ContDiffOn ℝ 1 a U → ContDiffOn ℝ 2 b U →
      IntegrableOn (familyDiv fun j y => a y * familyGradient b j y) D.carrier := fun ha hb =>
    ((continuousOn_familyDiv hU (contDiffOn_mul_familyGradient hU ha hb)).mono
      hK).integrableOn_compact D.isCompact_carrier
  rw [← D.setIntegral_familyDiv hU hK (contDiffOn_mul_familyGradient hU hu1 hv),
    ← D.setIntegral_familyDiv hU hK (contDiffOn_mul_familyGradient hU hv1 hu),
    ← integral_sub (hint hu1 hv) (hint hv1 hu)]
  refine setIntegral_congr_fun D.measurableSet_carrier fun x hx => ?_
  rw [familyDiv_green_eq hU hu1 hv (hK hx), familyDiv_green_eq hU hv1 hu (hK hx)]
  simp only [mul_comm (familyGradient u _ x)]
  ring

end PiecewiseSmoothDomain

/-! ## Continuity of the flux in a parameter, and continuous linear maps of the flux -/

/-- **A continuous linear equivalence commutes with the flux through a cubical chain**:
`∫_b ι_{L ∘ V} dx = L (∫_b ι_V dx)`. -/
theorem cubeChainIntegral_fluxForm_comp {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (b : CubeChain (Fin (n + 1) → ℝ) n) (L : F ≃L[ℝ] G)
    (V : Fin (n + 1) → (Fin (n + 1) → ℝ) → F) :
    cubeChainIntegral b (fluxForm fun j x => L (V j x)) = L (cubeChainIntegral b (fluxForm V)) := by
  simp only [cubeChainIntegral, Finsupp.sum, map_sum, map_smul, singularCubeIntegral_fluxForm]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [← L.integral_comp_comm]
  simp only [map_sum, map_smul]

/-- The clamp of `ℝᵖ` onto `Iᵖ`. -/
private def faceClamp (p : ℕ) (u : Fin p → ℝ) : Fin p → ℝ := fun k => max 0 (min 1 (u k))

private theorem continuous_faceClamp (p : ℕ) : Continuous (faceClamp p) :=
  continuous_pi fun k => continuous_const.max (continuous_const.min (continuous_apply k))

private theorem faceClamp_mem (p : ℕ) (u : Fin p → ℝ) : faceClamp p u ∈ cubeSet p :=
  ⟨fun _ => le_max_left _ _, fun _ => max_le zero_le_one (min_le_left _ _)⟩

private theorem faceClamp_of_mem {p : ℕ} {u : Fin p → ℝ} (hu : u ∈ cubeSet p) :
    faceClamp p u = u := by
  funext k
  have h1 : u k ≤ 1 := hu.2 k
  have h0 : 0 ≤ u k := hu.1 k
  rw [faceClamp, min_eq_right h1, max_eq_right h0]

/-- **The flux through a singular cube is continuous in a parameter**: if `(ε, y) ↦ V ε j y` is
continuous on `ℝ × τ(Iⁿ)`, then `ε ↦ ∫_τ ι_{V ε} dx` is continuous. -/
theorem continuous_singularCubeIntegral_fluxForm {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {τ : SingularCube (Fin (n + 1) → ℝ) n}
    {V : ℝ → Fin (n + 1) → (Fin (n + 1) → ℝ) → F}
    (hV : ∀ j, ContinuousOn (fun q : ℝ × (Fin (n + 1) → ℝ) => V q.1 j q.2)
      (univ ×ˢ (τ.1 '' cubeSet n))) :
    Continuous fun ε => singularCubeIntegral τ (fluxForm (V ε)) := by
  simp only [singularCubeIntegral_fluxForm]
  set ψ : (Fin n → ℝ) → Fin (n + 1) → ℝ := fun u => τ.1 (faceClamp n u)
  have hψ : Continuous ψ := τ.2.continuous.comp (continuous_faceClamp n)
  have hψI : ∀ u, ψ u ∈ τ.1 '' cubeSet n := fun u => ⟨_, faceClamp_mem n u, rfl⟩
  have hD : Continuous (fderiv ℝ τ.1) := τ.2.continuous_fderiv (by norm_num)
  have hN : ∀ j, Continuous fun u => faceNormal τ.1 (faceClamp n u) j := fun j => by
    unfold faceNormal
    have hDc : Continuous fun u => fderiv ℝ τ.1 (faceClamp n u) :=
      hD.comp (continuous_faceClamp n)
    refine continuous_const.mul (Continuous.matrix_det (continuous_matrix fun k l => ?_))
    simp only [Matrix.of_apply]
    exact (continuous_apply _).comp (hDc.clm_apply continuous_const)
  have heq : ∀ ε, (∫ u in cubeSet n, ∑ j, faceNormal τ.1 u j • V ε j (τ.1 u)) =
      ∫ u in cubeSet n, ∑ j, faceNormal τ.1 (faceClamp n u) j • V ε j (ψ u) := fun ε =>
    setIntegral_congr_fun (measurableSet_cubeSet n) fun u hu => by
      simp only [ψ, faceClamp_of_mem hu]
  simp only [heq]
  refine continuous_parametric_integral_of_continuous ?_ (isCompact_cubeSet n)
  refine continuous_finsetSum _ fun j _ => ((hN j).comp continuous_snd).smul ?_
  exact (hV j).comp_continuous (continuous_fst.prodMk (hψ.comp continuous_snd))
    fun q => ⟨trivial, hψI q.2⟩

namespace PiecewiseSmoothDomain

variable (D : PiecewiseSmoothDomain n)

/-- **The flux through the outer boundary is continuous in a parameter** when the family is
jointly continuous on `ℝ × τ(Iⁿ)` for every outer face `τ`. -/
theorem continuous_cubeChainIntegral_fluxForm {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {V : ℝ → Fin (n + 1) → (Fin (n + 1) → ℝ) → F}
    (hV : ∀ τ ∈ D.boundary.support, ∀ j,
      ContinuousOn (fun q : ℝ × (Fin (n + 1) → ℝ) => V q.1 j q.2) (univ ×ˢ (τ.1 '' cubeSet n))) :
    Continuous fun ε => cubeChainIntegral D.boundary (fluxForm (V ε)) := by
  simp only [cubeChainIntegral, Finsupp.sum]
  exact continuous_finsetSum _ fun τ hτ => (continuous_const_smul ((D.boundary τ : ℤ) : ℝ)).comp
    (continuous_singularCubeIntegral_fluxForm (hV τ hτ))

end PiecewiseSmoothDomain

end ClassicalAnalysis
