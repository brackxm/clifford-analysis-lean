/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hermitian.BallSobolevCalculus
public import CliffordAnalysis.Hardy.SzegoDiagonals.Geometry.SphereTransport
public import CliffordAnalysis.Hermitian.HolderMatrixCauchy

/-!
# The Hilbert transform of the ball calculus is the matrix Hilbert transform of [BDKDeS08]

The operator calculus of [ABBDeSMS14] on the unit ball `B` of `ℝ^{2n}`
(`ballSobolevDirichletCalculus`, `Hermitian/BallSobolevCalculus.lean`) reads the Hilbert transform
through the Plemelj formula, `H = 2c⁻¹ tr C − I` (`ballHV`), and the exterior trace of the Cauchy
integral as `trExt = c(−½ + ½H)` (`ballTrExtV`). The paper's `𝐇` is the matrix Hermitean Hilbert
transform of [BDKDeS08, §5] (`matrixHilbertData`, `Hermitian/MatrixHilbertTransform.lean`)
`𝐇 = ½[[H + H|, −H + H|], [−H + H|, H + H|]]` on the circulant matrices of
`L²(∂B; ℂ_{2n})` (`HermMatL2`), with `H` the `L²` principal value
`H[f](ξ) = lim_{ε→0+} 2∫_{|ζ − ξ| > ε} E(ζ − ξ) ν(ζ) f(ζ) dS(ζ)` on the sphere
(`tendsto_hypersurfaceHilbertTruncL2`) and `H|` its rotation by the spin element of the complex
structure (the rotated principal value, `rotHilbertData_H_boundaryL2`). Here the two are identified:

* `sphL2Coord`, `matL2Coord` — the real coordinates of a class of `L²(∂B)` read on the sphere
  (the boundary of the smooth domain `B` and the sphere of the polar coordinates carry the same
  measure, `sphereInclusion_measurePreserving`); `norm_sq_eq_sum_matL2Coord` — **Parseval**,
  `‖G‖² = ∑_ξ ‖G_ξ‖²`;
* `matToSph` — **a circulant matrix of `L²(∂B; ℂ_{2n})` as a matrix function on the sphere of the
  calculus** (`SphereMatDist n`, `h ↦ ∫_S h G`), additive and complex-linear (`matToSph_msmul`),
  injective (`matToSph_injective`), onto every trace scale `W₂^{k−½}(S)` of the calculus
  (`exists_matToSph_eq`); the boundary values of the polynomial core go to the traces of the core
  (`matToSph_hermBoundaryMat`);
* `matPPlus_hermBoundaryMat` — **the interior boundary value of the Cauchy integral of a
  polynomial trace**, `P⁺ tr u = tr C tr u`: the paper's boundary value
  (`hasInnerBoundaryValue_matrixCauchyL2`) is the restriction of the polynomial `C tr u` to the
  sphere, the normal boundary values being unique;
* `matToSph_matrixHilbert_hermBoundaryMat` — **`H = 𝐇` on the polynomial core**, and
  `matToSph_matrixHilbert` — **`H = 𝐇` on all of `W₂^{½}(S)`** by density: the traces of the core
  approximate in `W₂^{½}(S)`, hence in `L²(S)`, `𝐇` is bounded on `L²(∂B)`, and the trace of the
  Cauchy integral of the calculus is the `W₂^{½}(S)` limit of the core traces;
* `ballTrExtV_matToSph` — **`trExt` is the exterior boundary value of the Cauchy integral**: for
  `G ∈ W₂^{½}(S)`, `trExt G = −P⁻G`, the exterior normal boundary value of the matrix Cauchy
  integral of `G` (Plemelj–Sokhotski from outside, `hasOuterBoundaryValue_matrixCauchyL2`); and
  `ballMatTr_ballCV_matToSph` — **`tr C G = P⁺G`**, its interior normal boundary value.

Part of [ABBDeSMS14] on the ball; see the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set ClassicalAnalysis

open scoped TensorProduct

namespace CliffordAnalysis

open SzegoDiagonals.ExistingSphereTransport

variable {n : ℕ}

local notation "ℛ" => EuclideanCliffordAlgebra (n + 1 + n + 1)
local notation "𝔸" => ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + 1 + n + 1)
local notation "𝔼" => EuclideanPoint (n + 1 + n + 1)
local notation "𝔢" => euclideanSpaceEquiv (n + 1 + n + 1)
local notation "𝔈" => euclideanCliffordCoordinateEquiv (n + 1 + n + 1)
local notation "κ" => cliffordEuclideanCoord (n + 1 + n + 1)
local notation "𝔹" => unitBallDomain (n + 1 + n + 1)
local notation "Ix" => Finset (Fin (n + 1 + n + 1))
local notation "L2S" => Lp ℝ 2 (sphereMeasure (n + 1 + n + 1))
local notation "Ξ" => Bool × Bool × Finset (Fin (n + 1 + n + 1))
local notation "ℜ" => cliffordPolynomialRealize (n + 1 + n + 1)

/-! ## The real coordinates of `L²(∂B)` on the sphere -/

variable (n) in
/-- **The `e_A` coordinate of a class of `L²(∂B; ℝ_{0,2n})`, read on the sphere** (the boundary
of the smooth domain `B` carried to the sphere by the measure-preserving inclusion,
`unitBallToSphereL2`). -/
def sphL2Coord (A : Ix) : HypersurfaceL2 𝔹 →L[ℝ] L2S :=
  (EuclideanSpace.proj A : EuclideanSpace ℝ Ix →L[ℝ] ℝ).compLpL 2 (sphereMeasure _) ∘L
    (unitBallToSphereL2 (n + 1 + n + 1) (by omega)).toContinuousLinearMap

private theorem sphL2Coord_apply (A : Ix) (f : HypersurfaceL2 𝔹) :
    sphL2Coord n A f = (EuclideanSpace.proj A : EuclideanSpace ℝ Ix →L[ℝ] ℝ).compLpL 2
      (sphereMeasure _) (unitBallToSphereL2 (n + 1 + n + 1) (by omega) f) := rfl

/-- **Parseval for the coordinates**: `‖f‖² = ∑_A ‖f_A‖²`. -/
theorem norm_sq_eq_sum_sphL2Coord (f : HypersurfaceL2 𝔹) :
    ‖f‖ ^ 2 = ∑ A, ‖sphL2Coord n A f‖ ^ 2 := by
  have hg : ‖f‖ = ‖unitBallToSphereL2 (n + 1 + n + 1) (by omega) f‖ :=
    (LinearIsometry.norm_map _ f).symm
  simp only [hg, sphL2Coord_apply, ← real_inner_self_eq_norm_sq, L2.inner_def]
  rw [← integral_finsetSum _ fun A _ => L2.integrable_inner _ _]
  refine integral_congr_ae ?_
  have h : ∀ᵐ x ∂sphereMeasure (n + 1 + n + 1), ∀ A : Ix,
      ((EuclideanSpace.proj A : EuclideanSpace ℝ Ix →L[ℝ] ℝ).compLpL 2 (sphereMeasure _)
        (unitBallToSphereL2 (n + 1 + n + 1) (by omega) f)) x =
        (unitBallToSphereL2 (n + 1 + n + 1) (by omega) f) x A :=
    ae_all_iff.2 fun A => ContinuousLinearMap.coeFn_compLpL _ _
  filter_upwards [h] with x hx
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun A _ => by rw [hx A]

/-- **The coordinates can be prescribed.** -/
private theorem exists_sphL2Coord_eq (F : Ix → L2S) : ∃ f : HypersurfaceL2 𝔹, ∀ A, sphL2Coord n A f = F A := by
  set E : Ix → ℝ →L[ℝ] EuclideanSpace ℝ Ix := fun A =>
    (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single A (1 : ℝ))
  obtain ⟨f, hf⟩ := unitBallToSphereL2_surjective (n + 1 + n + 1) (by omega)
    (∑ A, (E A).compLpL 2 (sphereMeasure _) (F A))
  refine ⟨f, fun B => ?_⟩
  rw [sphL2Coord_apply, hf, map_sum]
  have e : ∀ A, (EuclideanSpace.proj B : EuclideanSpace ℝ Ix →L[ℝ] ℝ).compLpL 2 (sphereMeasure _)
      ((E A).compLpL 2 (sphereMeasure _) (F A)) = if A = B then F A else 0 := fun A => by
    refine Lp.ext ?_
    filter_upwards [ContinuousLinearMap.coeFn_compLpL (p := 2) (μ := sphereMeasure _)
      (EuclideanSpace.proj B : EuclideanSpace ℝ Ix →L[ℝ] ℝ) ((E A).compLpL 2 (sphereMeasure _) (F A)),
      ContinuousLinearMap.coeFn_compLpL (p := 2) (μ := sphereMeasure _) (E A) (F A),
      Lp.coeFn_zero ℝ 2 (sphereMeasure (n + 1 + n + 1))] with x h1 h2 h3
    rw [h1, h2]
    split_ifs with hAB
    · subst hAB; simp [E]
    · rw [h3]; simp [E, Ne.symm hAB]
  simp only [e, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-! ## Circulant matrices of `L²(∂B; ℂ_{2n})` as matrix functions on the sphere -/

/-- **The real coordinates of a circulant matrix of `L²(∂B; ℂ_{2n})`**, on the sphere: entry
`ξ.1`, real or imaginary part `ξ.2.1`, Clifford coordinate `ξ.2.2`. -/
def matL2Coord (G : HermMatL2 𝔹) (ξ : Ξ) : L2S :=
  sphL2Coord n ξ.2.2 (cond ξ.2.1 (pairOf (cond ξ.1 (pairOf G).2 (pairOf G).1)).2
    (pairOf (cond ξ.1 (pairOf G).2 (pairOf G).1)).1)

private theorem matL2Coord_add (G K : HermMatL2 𝔹) : matL2Coord (G + K) = matL2Coord G + matL2Coord K := by
  funext ⟨i, b, A⟩
  cases i <;> cases b <;> simp [matL2Coord, pairOf]

private theorem matL2Coord_sub (G K : HermMatL2 𝔹) : matL2Coord (G - K) = matL2Coord G - matL2Coord K := by
  funext ⟨i, b, A⟩
  cases i <;> cases b <;> simp [matL2Coord, pairOf]

private theorem matL2Coord_msmul (c : ℂ) (G : HermMatL2 𝔹) :
    matL2Coord (msmul c G) = cmix c (matL2Coord G) := by
  funext ⟨i, b, A⟩
  cases i <;> cases b <;> simp [matL2Coord, pairOf, msmul, hsmul, cmix] <;> abel

private theorem matL2Coord_smul (r : ℝ) (G : HermMatL2 𝔹) :
    matL2Coord (r • G) = cmix (r : ℂ) (matL2Coord G) := by
  funext ⟨i, b, A⟩
  cases i <;> cases b <;> simp [matL2Coord, pairOf, cmix]

/-- **Parseval**: `‖G‖² = ∑_ξ ‖G_ξ‖²`. -/
theorem norm_sq_eq_sum_matL2Coord (G : HermMatL2 𝔹) : ‖G‖ ^ 2 = ∑ ξ, ‖matL2Coord G ξ‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
  simp only [norm_sq_eq_sum_sphL2Coord, Fintype.sum_prod_type, Fintype.sum_bool, matL2Coord,
    Bool.cond_true, Bool.cond_false, pairOf, WithLp.ofLp_fst, WithLp.ofLp_snd]
  ring

private theorem norm_matL2Coord_le (G : HermMatL2 𝔹) (ξ : Ξ) : ‖matL2Coord G ξ‖ ≤ ‖G‖ := by
  have h : ‖matL2Coord G ξ‖ ^ 2 ≤ ‖G‖ ^ 2 := by
    rw [norm_sq_eq_sum_matL2Coord]
    exact Finset.single_le_sum (f := fun ξ => ‖matL2Coord G ξ‖ ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ ξ)
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

private theorem eq_zero_of_matL2Coord_eq_zero {G : HermMatL2 𝔹} (h : matL2Coord G = 0) : G = 0 := by
  have h2 := norm_sq_eq_sum_matL2Coord G
  simp only [h, Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, Finset.sum_const_zero, pow_eq_zero_iff, norm_eq_zero] at h2
  exact h2

/-- **The coordinates can be prescribed.** -/
private theorem exists_matL2Coord_eq (F : Ξ → L2S) : ∃ G : HermMatL2 𝔹, matL2Coord G = F := by
  choose f hf using fun i b => exists_sphL2Coord_eq (n := n) fun A => F (i, b, A)
  refine ⟨WithLp.toLp 2 (WithLp.toLp 2 (f false false, f false true),
    WithLp.toLp 2 (f true false, f true true)), funext fun ⟨i, b, A⟩ => ?_⟩
  cases i <;> cases b <;> exact hf _ _ A

variable (n) in
/-- **A circulant matrix of `L²(∂B; ℂ_{2n})` as a circulant matrix function on the sphere** of
the calculus (`SphereMatDist n`, `h ↦ ∫_S h G`), through its real coordinates. -/
def matToSph (G : HermMatL2 𝔹) : SphereMatDist n := sphAssemble (matL2Coord G)

private theorem sphCoord_matToSph (G : HermMatL2 𝔹) : sphCoord (matToSph n G) = matL2Coord G :=
  sphCoord_sphAssemble _

private theorem matToSph_add (G K : HermMatL2 𝔹) : matToSph n (G + K) = matToSph n G + matToSph n K := by
  rw [matToSph, matL2Coord_add, sphAssemble_add]
  rfl

private theorem matToSph_sub (G K : HermMatL2 𝔹) : matToSph n (G - K) = matToSph n G - matToSph n K := by
  rw [eq_sub_iff_add_eq, ← matToSph_add, sub_add_cancel]

/-- **`matToSph` is complex-linear.** -/
theorem matToSph_msmul (c : ℂ) (G : HermMatL2 𝔹) : matToSph n (msmul c G) = c • matToSph n G := by
  rw [matToSph, matL2Coord_msmul, sphAssemble_cmix]
  rfl

private theorem matToSph_smul (r : ℝ) (G : HermMatL2 𝔹) : matToSph n (r • G) = (r : ℂ) • matToSph n G := by
  rw [matToSph, matL2Coord_smul, sphAssemble_cmix]
  rfl

private theorem matToSph_neg (G : HermMatL2 𝔹) : matToSph n (-G) = -matToSph n G := by
  have h0 : matToSph n (0 : HermMatL2 𝔹) = 0 := by
    have := matToSph_add (n := n) (0 : HermMatL2 𝔹) 0
    rw [add_zero] at this
    simpa using this
  rw [eq_neg_iff_add_eq_zero, ← matToSph_add, neg_add_cancel, h0]

/-- **`matToSph` is injective.** -/
theorem matToSph_injective : Function.Injective (matToSph n) := fun G K h => by
  have h' := congrArg sphCoord h
  rw [sphCoord_matToSph, sphCoord_matToSph] at h'
  rw [← sub_eq_zero]
  exact eq_zero_of_matL2Coord_eq_zero (by rw [matL2Coord_sub, h', sub_self])

/-- **`matToSph` is onto every trace scale `W₂^{k−½}(S)` of the calculus.** -/
theorem exists_matToSph_eq {k : ℕ} {X : SphereMatDist n} (hX : X ∈ sphereMatSobolev n k) :
    ∃ G : HermMatL2 𝔹, matToSph n G = X := by
  obtain ⟨G, hG⟩ := exists_matL2Coord_eq (sphCoord X)
  exact ⟨G, by rw [matToSph, hG, sphAssemble_sphCoord hX]⟩

/-! ## The polynomial core -/

/-- The coordinate polynomials evaluate to the coordinates of the values. -/
private theorem eval_ballPolyCoord (u : BallPoly n) (b : Bool) (A : Ix) (y : 𝔼) :
    MvPolynomial.eval y (ballPolyCoord u b A) =
      𝔈 (cond b (imF (u : 𝔼 → 𝔸)) (reF (u : 𝔼 → 𝔸)) y) A := by
  have e : cond b (imF (u : 𝔼 → 𝔸)) (reF (u : 𝔼 → 𝔸)) =
      ℜ (polyEquiv.symm (cond b (imP u) (reP u))) := by
    rw [show ℜ (polyEquiv.symm (cond b (imP u) (reP u))) =
      ((polyEquiv (polyEquiv.symm (cond b (imP u) (reP u))) : realPolyFun n) : 𝔼 → ℛ) from rfl,
      LinearEquiv.apply_symm_apply]
    cases b <;> rfl
  rw [e, cliffordPolynomialRealize_eq_sum, map_sum]
  simp only [map_smul, Finset.sum_apply, Pi.smul_apply, euclideanCliffordCoordinateEquiv_basis_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rfl

private theorem continuous_coord_cond (u : BallPoly n) (b : Bool) :
    Continuous fun y => 𝔈 (cond b (imF (u : 𝔼 → 𝔸)) (reF (u : 𝔼 → 𝔸)) y) := by
  cases b
  · exact (cliffordSmooth_of_mem_realPolyFun u.2.1).continuous
  · exact (cliffordSmooth_of_mem_realPolyFun u.2.2).continuous

private theorem memLp_coord_cond (u : BallPoly n) (b : Bool) :
    MemLp (fun ζ => κ (cond b (imF (u : 𝔼 → 𝔸)) (reF (u : 𝔼 → 𝔸)) (𝔢 ζ))) 2 (𝔹).surfaceMeasure :=
  memLp_of_continuousOn ((continuous_coord_cond u b).comp (𝔢).continuous).continuousOn

/-- **The boundary values of a polynomial, read on the sphere, are its restrictions.** -/
private theorem sphL2Coord_boundaryL2 (u : BallPoly n) (b : Bool) (A : Ix) :
    sphL2Coord n A (boundaryL2 𝔹 fun ζ => cond b (imF (u : 𝔼 → 𝔸)) (reF (u : 𝔼 → 𝔸)) (𝔢 ζ)) =
      sphereRestrictLp _ (ballPolyCoord u b A) := by
  set φ : EuclideanSpace ℝ (Fin (n + 1 + n + 1)) → ℛ :=
    fun ζ => cond b (imF (u : 𝔼 → 𝔸)) (reF (u : 𝔼 → 𝔸)) (𝔢 ζ)
  have hmp := sphereInclusion_measurePreserving (n + 1 + n + 1) (by omega)
  have h1 := boundaryL2_ae_eq (memLp_coord_cond u b)
  have h2 : (boundaryL2 𝔹 φ) ∘ Subtype.val =ᵐ[sphereMeasure _] (fun ζ => κ (φ ζ)) ∘ Subtype.val :=
    ae_eq_comp hmp.measurable.aemeasurable (by rw [hmp.map_eq]; exact h1)
  refine Lp.ext ?_
  filter_upwards [ContinuousLinearMap.coeFn_compLpL (p := 2) (μ := sphereMeasure _)
      (EuclideanSpace.proj A : EuclideanSpace ℝ Ix →L[ℝ] ℝ)
      (unitBallToSphereL2 (n + 1 + n + 1) (by omega) (boundaryL2 𝔹 φ)),
    Lp.coeFn_compMeasurePreserving (boundaryL2 𝔹 φ) hmp, h2,
    sphereRestrictLp_ae_eq (ballPolyCoord u b A)] with x e1 e2 e3 e4
  rw [sphL2Coord_apply, e1, e4, scalarSphereRestrict_apply, eval_ballPolyCoord]
  change (EuclideanSpace.proj A) ((Lp.compMeasurePreserving Subtype.val hmp (boundaryL2 𝔹 φ)) x) = _
  rw [e2, Function.comp_apply, Function.comp_apply] at *
  rw [e3]
  rfl

private theorem matL2Coord_hermBoundaryMat (u : BallV n) :
    matL2Coord (hermBoundaryMat 𝔹 (u.1 : 𝔼 → 𝔸) u.2) =
      fun ξ => sphereRestrictLp _ (ballVCoord u ξ) := by
  funext ⟨i, b, A⟩
  cases i <;> cases b
  · exact sphL2Coord_boundaryL2 u.1 false A
  · exact sphL2Coord_boundaryL2 u.1 true A
  · exact sphL2Coord_boundaryL2 u.2 false A
  · exact sphL2Coord_boundaryL2 u.2 true A

/-- **The boundary values of the polynomial core are the traces of the core.** -/
theorem matToSph_hermBoundaryMat (u : BallV n) :
    matToSph n (hermBoundaryMat 𝔹 (u.1 : 𝔼 → 𝔸) u.2) = ballSphEmb n u := by
  rw [matToSph, matL2Coord_hermBoundaryMat, ballSphEmb_eq_sphAssemble]

private theorem hermRep_hermBoundary (u : BallPoly n) :
    hermRep (hermBoundary 𝔹 (u : 𝔼 → 𝔸)) =ᵐ[(𝔹).surfaceMeasure] fun ζ => (u : 𝔼 → 𝔸) (𝔢 ζ) := by
  filter_upwards [boundaryL2_ae_eq (memLp_coord_cond u false),
    boundaryL2_ae_eq (memLp_coord_cond u true)] with ζ h1 h2
  simp only [Bool.cond_false, Bool.cond_true] at h1 h2
  simp only [hermRep, hermBoundary, pairOf]
  rw [h1, h2]
  simp only [LinearEquiv.symm_apply_apply, reF, imF]
  exact cplx_re_im _

/-- **The paper's Cauchy integral of the boundary values of a polynomial** is the Cauchy integral
of the polynomial. -/
theorem matrixCauchyL2_hermBoundaryMat (u : BallV n) (Y : 𝔼) :
    matrixCauchyL2 𝔹 (hermBoundaryMat 𝔹 (u.1 : 𝔼 → 𝔸) u.2) Y =
      matrixCauchy 𝔹 (fun ζ => (u.1 : 𝔼 → 𝔸) (𝔢 ζ)) (fun ζ => (u.2 : 𝔼 → 𝔸) (𝔢 ζ)) Y := by
  unfold matrixCauchyL2 matrixCauchy
  refine Prod.ext (hIntegral_congr_ae ?_) (hIntegral_congr_ae ?_) <;>
  · filter_upwards [hermRep_hermBoundary u.1, hermRep_hermBoundary u.2] with ζ h1 h2
    simp only [hermBoundaryMat, pairOf] at h1 h2 ⊢
    rw [h1, h2]

/-- A polynomial has its restriction as interior normal boundary value. -/
private theorem hasInnerBoundaryValueC_poly (u : BallPoly n) :
    HasInnerBoundaryValueC (D := 𝔹) (u : 𝔼 → 𝔸) (hermBoundary 𝔹 (u : 𝔼 → 𝔸)) :=
  ⟨tendsto_boundaryL2_innerTrace_of_continuous (D := 𝔹) (continuous_coord_cond u false),
    tendsto_boundaryL2_innerTrace_of_continuous (D := 𝔹) (continuous_coord_cond u true)⟩

/-- **The interior boundary value of the Cauchy integral of a polynomial trace**:
`P⁺ tr u = tr C tr u`. -/
theorem matPPlus_hermBoundaryMat (u : BallV n) :
    matPPlus 𝔹 (hermBoundaryMat 𝔹 (u.1 : 𝔼 → 𝔸) u.2) =
      hermBoundaryMat 𝔹 ((ballC (ballTr u)).1 : 𝔼 → 𝔸) (ballC (ballTr u)).2 := by
  set v := ballC (ballTr u)
  have h := hasInnerBoundaryValue_matrixCauchyL2 (hermBoundaryMat 𝔹 (u.1 : 𝔼 → 𝔸) u.2)
  rw [← (matPPlus_boundaryValue _).1, ← (matPPlus_boundaryValue _).2] at h
  have e : ∀ Y ∈ domainInner 𝔹, matrixCauchyL2 𝔹 (hermBoundaryMat 𝔹 (u.1 : 𝔼 → 𝔸) u.2) Y =
      ((v.1 : 𝔼 → 𝔸) Y, (v.2 : 𝔼 → 𝔸) Y) := fun Y hY => by
    rw [matrixCauchyL2_hermBoundaryMat, ballC_spec u hY]
  have h1 := hasInnerBoundaryValueC_poly v.1
  have h2 := hasInnerBoundaryValueC_poly v.2
  refine circL_ext (Prod.ext (circL_ext (Prod.ext ?_ ?_)) (circL_ext (Prod.ext ?_ ?_)))
  · exact (h.1.1.congr fun Y hY => by simp only [reF, e Y hY]).unique h1.1
  · exact (h.1.2.congr fun Y hY => by simp only [imF, e Y hY]).unique h1.2
  · exact (h.2.1.congr fun Y hY => by simp only [reF, e Y hY]).unique h2.1
  · exact (h.2.2.congr fun Y hY => by simp only [imF, e Y hY]).unique h2.2

/-- `H` on the traces of the core: `H tr u = 2c⁻¹ tr C tr u − tr u`. -/
theorem ballHV_ballSphEmb (u : BallV n) :
    ballHV n (ballSphEmb n u) =
      (2 / hermConst n) • ballSphEmb n (ballC (ballTr u)) - ballSphEmb n u := by
  simp only [ballHV, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    LinearMap.id_apply, ballCV_ballSphEmb, ballMatTr_ballEmb]

/-- **[BDKDeS08, §5] and [ABBDeSMS14, Theorem 4] on the polynomial core**: the Hilbert transform
`H = 2c⁻¹ tr C − I` of the calculus on the ball is the matrix Hermitean Hilbert transform `𝐇`. -/
theorem matToSph_matrixHilbert_hermBoundaryMat (u : BallV n) :
    matToSph n ((matrixHilbertData 𝔹).H (hermBoundaryMat 𝔹 (u.1 : 𝔼 → 𝔸) u.2)) =
      ballHV n (matToSph n (hermBoundaryMat 𝔹 (u.1 : 𝔼 → 𝔸) u.2)) := by
  have hc := hermConst_ne_zero (n := n)
  have h := congrArg (matToSph n) (matPPlus_hermBoundaryMat u)
  rw [matPPlus, matToSph_msmul, matToSph_smul, matToSph_add, matToSph_hermBoundaryMat,
    matToSph_hermBoundaryMat] at h
  rw [matToSph_hermBoundaryMat, ballHV_ballSphEmb, ← h, smul_smul, smul_smul,
    show 2 / hermConst n * hermConst n * ((1 / 2 : ℝ) : ℂ) = 1 by push_cast; field_simp,
    one_smul, add_sub_cancel_left]

/-! ## `H = 𝐇` on `W₂^{½}(S)` -/

/-- Approximation in `W₂^{½}(S)` gives convergence in `L²(S)`. -/
private theorem IsBApprox.tendsto_L2 {G : Ξ → L2S} {w : ℕ → BallV n} (h : IsBApprox 1 G w) (ξ : Ξ) :
    Tendsto (fun m => sphereRestrictLp _ (ballVCoord (w m) ξ)) atTop (𝓝 (G ξ)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hb : ∀ m, ‖sphereRestrictLp _ (ballVCoord (w m) ξ) - G ξ‖ ≤
      Real.sqrt (sphereSobolevNormSq 1 (G ξ - sphereRestrictLp _ (ballVCoord (w m) ξ))) := fun m => by
    rw [norm_sub_rev]
    refine Real.le_sqrt_of_sq_le ?_
    exact norm_sq_le_sphereSobolevNormSq (k := 0)
      (sub_mem (h.mem ξ) (sphereRestrictLp_mem_sphereSobolev (by omega) 1 _))
  have := (h.tendsto ξ).sqrt
  rw [Real.sqrt_zero] at this
  exact squeeze_zero (fun _ => norm_nonneg _) hb this

private theorem tendsto_cmix (c : ℂ) {F : ℕ → Ξ → L2S} {F₀ : Ξ → L2S}
    (h : ∀ ξ, Tendsto (fun m => F m ξ) atTop (𝓝 (F₀ ξ))) (ξ : Ξ) :
    Tendsto (fun m => cmix c (F m) ξ) atTop (𝓝 (cmix c F₀ ξ)) := by
  obtain ⟨i, b, A⟩ := ξ
  cases b
  · simp only [cmix_false]
    exact ((h _).const_smul _).sub ((h _).const_smul _)
  · simp only [cmix_true]
    exact ((h _).const_smul _).add ((h _).const_smul _)

private theorem sphCoord_sub {k : ℕ} {F G : SphereMatDist n} (hF : F ∈ sphereMatSobolev n k)
    (hG : G ∈ sphereMatSobolev n k) : sphCoord (F - G) = sphCoord F - sphCoord G := by
  rw [eq_sub_iff_add_eq, ← sphCoord_add (sub_mem hF hG) hG, sub_add_cancel]

/-- **`H` maps `W₂^{k+½}(S)` into itself.** -/
theorem ballHV_mem {k : ℕ} {X : SphereMatDist n} (hX : X ∈ sphereMatSobolev n (k + 1)) :
    ballHV n X ∈ sphereMatSobolev n (k + 1) :=
  sub_mem (Submodule.smul_mem _ _ (ballMatTr_mem (ballCV_mem hX))) hX

/-- **The boundary values of a core approximation in `W₂^{½}(S)` converge in `L²(∂B)`**
(Parseval, and `W₂^{½}(S)` dominating `L²(S)`). -/
private theorem tendsto_hermBoundaryMat_of_isBApprox {G : HermMatL2 𝔹} {w : ℕ → BallV n}
    (hw : IsBApprox 1 (sphCoord (matToSph n G)) w) :
    Tendsto (fun m => hermBoundaryMat 𝔹 ((w m).1 : 𝔼 → 𝔸) (w m).2) atTop (𝓝 G) := by
  set K : ℕ → HermMatL2 𝔹 := fun m => hermBoundaryMat 𝔹 ((w m).1 : 𝔼 → 𝔸) (w m).2
  have hKc : ∀ m ξ, matL2Coord (K m) ξ = sphereRestrictLp _ (ballVCoord (w m) ξ) := fun m ξ =>
    congrFun (matL2Coord_hermBoundaryMat (w m)) ξ
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hs : Tendsto (fun m => ∑ ξ, ‖matL2Coord (K m) ξ - matL2Coord G ξ‖ ^ 2) atTop (𝓝 0) := by
    have hc : ∀ ξ, Tendsto (fun m => matL2Coord (K m) ξ) atTop (𝓝 (matL2Coord G ξ)) :=
      fun ξ => by
        simp only [hKc]
        rw [← sphCoord_matToSph]
        exact hw.tendsto_L2 ξ
    have := tendsto_finsetSum (Finset.univ : Finset Ξ) fun ξ _ =>
      (tendsto_iff_norm_sub_tendsto_zero.1 (hc ξ)).pow 2
    simpa using this
  have e : ∀ m, ‖K m - G‖ = Real.sqrt (∑ ξ, ‖matL2Coord (K m) ξ - matL2Coord G ξ‖ ^ 2) :=
    fun m => by
      rw [← Real.sqrt_sq (norm_nonneg (K m - G)), norm_sq_eq_sum_matL2Coord, matL2Coord_sub]
      rfl
  simp_rw [e]
  simpa using hs.sqrt

/-- **[BDKDeS08, §5] and [ABBDeSMS14, §3 (iii)] on `W₂^{½}(S)`: the Hilbert transform
`H = 2c⁻¹ tr C − I` of the calculus on the ball is the matrix Hermitean Hilbert transform `𝐇`**
`= ½[[H + H|, −H + H|], [−H + H|, H + H|]]` of `L²(∂B; ℂ_{2n})`, `H`, `H|` the principal values
on the sphere: `H (matToSph G) = matToSph (𝐇 G)` whenever `matToSph G ∈ W₂^{½}(S)`. By density
of the traces of the polynomial core (`matToSph_matrixHilbert_hermBoundaryMat`). -/
theorem matToSph_matrixHilbert {G : HermMatL2 𝔹} (hG : matToSph n G ∈ sphereMatSobolev n 1) :
    matToSph n ((matrixHilbertData 𝔹).H G) = ballHV n (matToSph n G) := by
  set X := matToSph n G
  set H := (matrixHilbertData 𝔹).H
  obtain ⟨w, hw⟩ := exists_isBApprox hG
  set K : ℕ → HermMatL2 𝔹 := fun m => hermBoundaryMat 𝔹 ((w m).1 : 𝔼 → 𝔸) (w m).2
  -- the boundary values of the core converge in `L²(∂B)`
  have hK : Tendsto K atTop (𝓝 G) := tendsto_hermBoundaryMat_of_isBApprox hw
  have hH : ∀ ξ, Tendsto (fun m => matL2Coord (H (K m)) ξ) atTop (𝓝 (matL2Coord (H G) ξ)) :=
    fun ξ => by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) (fun m => ?_)
        (tendsto_iff_norm_sub_tendsto_zero.1 ((H.continuous.tendsto G).comp hK))
      calc ‖matL2Coord (H (K m)) ξ - matL2Coord (H G) ξ‖ = ‖matL2Coord (H (K m) - H G) ξ‖ := by
            rw [matL2Coord_sub]; rfl
        _ ≤ ‖H (K m) - H G‖ := norm_matL2Coord_le _ ξ
  -- the core identity
  have hcore : ∀ m, matL2Coord (H (K m)) = sphCoord (ballHV n (ballSphEmb n (w m))) := fun m => by
    rw [← sphCoord_matToSph, matToSph_matrixHilbert_hermBoundaryMat, matToSph_hermBoundaryMat]
  -- the trace of the Cauchy integral is the limit of the traces of the core
  set T := ballMatTr n (ballCV n X)
  have hU : ballCV n X ∈ ballMatSobolev n 1 := ballCV_mem (k := 0) hG
  have hT : T ∈ sphereMatSobolev n 1 := ballMatTr_mem (k := 0) hU
  have hCV : IsVApprox 1 (matCoord (ballCV n X)) fun m => ballC (ballTr (w m)) := by
    rw [ballCV_eq le_rfl hG hw, matCoord_matAssemble]
    exact hw.map
  have hTb := hCV.isBApprox_ballMatTr hU
  have hR : ∀ m, sphCoord (ballHV n (ballSphEmb n (w m))) =
      cmix (2 / hermConst n) (fun ξ => sphereRestrictLp _ (ballVCoord (ballC (ballTr (w m))) ξ)) -
        fun ξ => sphereRestrictLp _ (ballVCoord (w m) ξ) := fun m => by
    rw [ballHV_ballSphEmb, sphCoord_sub (k := 1) (Submodule.smul_mem _ _ (ballSphEmb_mem 1 _))
      (ballSphEmb_mem 1 _), sphCoord_smul _ (ballSphEmb_mem 1 _), ballSphEmb_eq_sphAssemble,
      ballSphEmb_eq_sphAssemble, sphCoord_sphAssemble, sphCoord_sphAssemble]
  have hY : sphCoord (ballHV n X) = cmix (2 / hermConst n) (sphCoord T) - sphCoord X := by
    rw [ballHV, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.id_apply,
      sphCoord_sub (Submodule.smul_mem _ _ hT) hG, sphCoord_smul _ hT]
  have hlim : ∀ ξ, Tendsto (fun m => matL2Coord (H (K m)) ξ) atTop
      (𝓝 (sphCoord (ballHV n X) ξ)) := fun ξ => by
    simp only [hcore, hR, hY, Pi.sub_apply]
    exact (tendsto_cmix _ hTb.tendsto_L2 ξ).sub (hw.tendsto_L2 ξ)
  have hcoord : matL2Coord (H G) = sphCoord (ballHV n X) :=
    funext fun ξ => tendsto_nhds_unique (hH ξ) (hlim ξ)
  rw [matToSph, hcoord, sphAssemble_sphCoord (ballHV_mem (k := 0) hG)]

/-- **[ABBDeSMS14, Theorem 4] (Plemelj–Sokhotski) on the ball, the interior trace**: for
`matToSph G ∈ W₂^{½}(S)`, the trace of the Cauchy integral of the calculus is the interior normal
boundary value `P⁺G = c(½I + ½𝐇)G` of the paper's Cauchy integral of `G`
(`hasInnerBoundaryValue_matrixCauchyL2`). -/
theorem ballMatTr_ballCV_matToSph {G : HermMatL2 𝔹} (hG : matToSph n G ∈ sphereMatSobolev n 1) :
    ballMatTr n (ballCV n (matToSph n G)) = matToSph n (matPPlus 𝔹 G) := by
  rw [ballMatTr_ballCV, matPPlus, matToSph_msmul, matToSph_smul, matToSph_add,
    matToSph_matrixHilbert hG, ← smul_add]
  congr 1
  push_cast
  rw [smul_add]

/-- **[ABBDeSMS14, Theorem 4] (Plemelj–Sokhotski) on the ball, the exterior trace**: for
`matToSph G ∈ W₂^{½}(S)`, the exterior trace `trExt = c(−½ + ½H)` of the calculus is the exterior
normal boundary value `−P⁻G = c(−½I + ½𝐇)G` of the paper's Cauchy integral of `G`
(`hasOuterBoundaryValue_matrixCauchyL2`). -/
theorem ballTrExtV_matToSph {G : HermMatL2 𝔹} (hG : matToSph n G ∈ sphereMatSobolev n 1) :
    ballTrExtV n (matToSph n G) = matToSph n (-matPMinus 𝔹 G) := by
  rw [ballTrExtV_apply, matPMinus, matToSph_neg, matToSph_msmul, matToSph_smul, matToSph_sub,
    matToSph_matrixHilbert hG]
  push_cast
  module

/-! ## The Cauchy integral of the calculus is the paper's Cauchy integral in `B` -/

/-- An `L²` limit is the pointwise limit of the representatives, almost everywhere. -/
private theorem ae_eq_of_tendsto_L2 {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {F : ℕ → Lp ℝ 2 μ} {f : Lp ℝ 2 μ} {g : ℕ → α → ℝ} {g₀ : α → ℝ}
    (hF : Tendsto F atTop (𝓝 f)) (hg : ∀ m, F m =ᵐ[μ] g m)
    (h₀ : ∀ᵐ x ∂μ, Tendsto (fun m => g m x) atTop (𝓝 (g₀ x))) : f =ᵐ[μ] g₀ := by
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hF).exists_seq_tendsto_ae
  filter_upwards [hae, h₀, ae_all_iff.2 hg] with x h1 h2 h3
  exact tendsto_nhds_unique h1 ((h2.comp hns.tendsto_atTop).congr fun k => (h3 (ns k)).symm)

/-- The `L²` Cauchy integral at a point off `∂B` is continuous in the density, in coordinates. -/
private theorem tendsto_coord_hypersurfaceCauchyL2 {Y : 𝔼} (hY : Y ∉ domainBoundary 𝔹)
    {f : ℕ → HypersurfaceL2 𝔹} {f₀ : HypersurfaceL2 𝔹} (h : Tendsto f atTop (𝓝 f₀)) :
    Tendsto (fun m => 𝔈 (hypersurfaceCauchyL2 𝔹 (f m) Y)) atTop
      (𝓝 (𝔈 (hypersurfaceCauchyL2 𝔹 f₀ Y))) := by
  have := ((hypersurfaceCauchyEvalL2 𝔹 hY).continuous.tendsto f₀).comp h
  simp only [Function.comp_def, hypersurfaceCauchyEvalL2_apply] at this
  exact this

/-- The rotated `L²` Cauchy integral at a point off `∂B` is continuous in the density. -/
private theorem tendsto_coord_rotCauchyL2 {Y : 𝔼} (hY : Y ∉ domainBoundary 𝔹)
    {f : ℕ → HypersurfaceL2 𝔹} {f₀ : HypersurfaceL2 𝔹} (h : Tendsto f atTop (𝓝 f₀)) :
    Tendsto (fun m => 𝔈 (rotCauchyL2 𝔹 (sJSpin n) (f m) Y)) atTop
      (𝓝 (𝔈 (rotCauchyL2 𝔹 (sJSpin n) f₀ Y))) := by
  set L := (𝔈).toLinearMap ∘ₗ spinAd (sJSpin n) ∘ₗ (𝔈).symm.toLinearMap
  have e : ∀ g, 𝔈 (rotCauchyL2 𝔹 (sJSpin n) g Y) =
      L (𝔈 (hypersurfaceCauchyL2 𝔹 (spinAdL2 𝔹 (star (sJSpin n)) g) Y)) := fun g => by
    simp [L, rotCauchyL2_eq]
  simp only [e]
  exact (L.continuous_of_finiteDimensional.tendsto _).comp
    (tendsto_coord_hypersurfaceCauchyL2 hY (((spinAdL2 𝔹 _).continuous.tendsto _).comp h))

private theorem tendstoC_cCauchyL2 {Y : 𝔼} (hY : Y ∉ domainBoundary 𝔹) {g : ℕ → HermL2 𝔹}
    {g₀ : HermL2 𝔹} (h : Tendsto g atTop (𝓝 g₀)) :
    TendstoC (fun m => cCauchyL2 (g m) Y) atTop (cCauchyL2 g₀ Y) :=
  tendstoC_cplx
    (tendsto_coord_hypersurfaceCauchyL2 hY
      (((continuous_fst.comp (WithLp.prod_continuous_ofLp _ _ _)).tendsto g₀).comp h))
    (tendsto_coord_hypersurfaceCauchyL2 hY
      (((continuous_snd.comp (WithLp.prod_continuous_ofLp _ _ _)).tendsto g₀).comp h))

private theorem tendstoC_cTwistedCauchyL2 {Y : 𝔼} (hY : Y ∉ domainBoundary 𝔹)
    {g : ℕ → HermL2 𝔹} {g₀ : HermL2 𝔹} (h : Tendsto g atTop (𝓝 g₀)) :
    TendstoC (fun m => cTwistedCauchyL2 (g m) Y) atTop (cTwistedCauchyL2 g₀ Y) :=
  tendstoC_cplx
    (tendsto_coord_rotCauchyL2 hY
      (((continuous_fst.comp (WithLp.prod_continuous_ofLp _ _ _)).tendsto g₀).comp h))
    (tendsto_coord_rotCauchyL2 hY
      (((continuous_snd.comp (WithLp.prod_continuous_ofLp _ _ _)).tendsto g₀).comp h))

/-- **The paper's Cauchy integral at a point off `∂B` is continuous in the density**, entrywise. -/
private theorem tendstoC_matrixCauchyL2 {Y : 𝔼} (hY : Y ∉ domainBoundary 𝔹)
    {K : ℕ → HermMatL2 𝔹} {G : HermMatL2 𝔹} (h : Tendsto K atTop (𝓝 G)) (i : Bool) :
    TendstoC (fun m => cond i (matrixCauchyL2 𝔹 (K m) Y).2 (matrixCauchyL2 𝔹 (K m) Y).1) atTop
      (cond i (matrixCauchyL2 𝔹 G Y).2 (matrixCauchyL2 𝔹 G Y).1) := by
  have hp : Tendsto (fun m => pairOf (K m)) atTop (𝓝 (pairOf G)) :=
    ((WithLp.prod_continuous_ofLp _ _ _).tendsto G).comp h
  have h1 := (continuous_fst.tendsto _).comp hp
  have h2 := (continuous_snd.tendsto _).comp hp
  have hA := tendstoC_cCauchyL2 hY (h1.sub h2)
  have hB := tendstoC_cTwistedCauchyL2 hY (h1.add h2)
  simp only [matrixCauchyL2_eq _ hY]
  cases i
  · exact (hA.add hB).const_smul _
  · exact (hA.neg.add hB).const_smul _

variable (n) in
/-- **The real coordinates of the paper's Cauchy integral**, as functions on `ℝ^{2n}`: entry
`ξ.1`, real or imaginary part `ξ.2.1`, Clifford coordinate `ξ.2.2` of `C_{∂B}G(x)`
(`matrixCauchyL2`). -/
def matCauchyCoord (G : HermMatL2 𝔹) (ξ : Ξ) (x : EuclideanSpace ℝ (Fin (n + 1 + n + 1))) : ℝ :=
  𝔈 (cond ξ.2.1
    (complexifyIm (cond ξ.1 (matrixCauchyL2 𝔹 G (𝔢 x)).2 (matrixCauchyL2 𝔹 G (𝔢 x)).1))
    (complexifyRe (cond ξ.1 (matrixCauchyL2 𝔹 G (𝔢 x)).2 (matrixCauchyL2 𝔹 G (𝔢 x)).1))) ξ.2.2

private theorem mem_domainInner_of_mem_ball {x : EuclideanSpace ℝ (Fin (n + 1 + n + 1))}
    (hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1 + n + 1))) 1) : 𝔢 x ∈ domainInner 𝔹 := by
  change ‖(𝔢).symm (𝔢 x)‖ ^ 2 - 1 < 0
  rw [ContinuousLinearEquiv.symm_apply_apply]
  have h := mem_ball_zero_iff.1 hx
  nlinarith [norm_nonneg x]

/-- **[ABBDeSMS14, §3 (i)] on the ball: the Cauchy integral of the calculus is the paper's
Cauchy integral in `B`.** For `matToSph G ∈ W₂^{½}(S)`, the `L²(B)` coordinates of
`C_{∂B}(matToSph G)` (`ballCV`) are, almost everywhere in `B`, the coordinates of the matrix
Cauchy integral `C_{∂B}G` (`matrixCauchyL2`): the Cauchy integrals `C tr w_m` of a core
approximation converge to the first in `L²(B)` and to the second at every point of `B` (the
boundary values `tr w_m → G` in `L²(∂B)`, and the Cauchy integral at a point of `B` is continuous
in the density). -/
theorem matCoord_ballCV_matToSph {G : HermMatL2 𝔹} (hG : matToSph n G ∈ sphereMatSobolev n 1)
    (ξ : Ξ) :
    matCoord (ballCV n (matToSph n G)) ξ =ᵐ[volume.restrict (Metric.ball 0 1)] matCauchyCoord n G ξ := by
  obtain ⟨w, hw⟩ := exists_isBApprox hG
  have hCV : IsVApprox 1 (matCoord (ballCV n (matToSph n G))) fun m => ballC (ballTr (w m)) := by
    rw [ballCV_eq le_rfl hG hw, matCoord_matAssemble]
    exact hw.map
  have hK := tendsto_hermBoundaryMat_of_isBApprox hw
  refine ae_eq_of_tendsto_L2 (hCV.tendsto ξ) (fun m => ballPolyLp_ae_eq _) ?_
  refine (ae_restrict_iff' measurableSet_ball).2 (Eventually.of_forall fun x hx => ?_)
  have hY := mem_domainInner_of_mem_ball hx
  have hC := tendstoC_matrixCauchyL2 (notMem_domainBoundary_of_mem_domainInner _ hY) hK ξ.1
  have e : ∀ m, matrixCauchyL2 𝔹 (hermBoundaryMat 𝔹 ((w m).1 : 𝔼 → 𝔸) (w m).2) (𝔢 x) =
      (((ballC (ballTr (w m))).1 : 𝔼 → 𝔸) (𝔢 x), ((ballC (ballTr (w m))).2 : 𝔼 → 𝔸) (𝔢 x)) :=
    fun m => by rw [matrixCauchyL2_hermBoundaryMat, ballC_spec (w m) hY]
  simp only [e] at hC
  obtain ⟨i, b, A⟩ := ξ
  have hA := (continuous_apply (A := fun _ : Ix => ℝ) A).tendsto
  cases i <;> cases b
  · simpa [matCauchyCoord, ballPoly, ballVCoord, eval_ballPolyCoord, reF, Function.comp_def] using
      (hA _).comp hC.1
  · simpa [matCauchyCoord, ballPoly, ballVCoord, eval_ballPolyCoord, imF, Function.comp_def] using
      (hA _).comp hC.2
  · simpa [matCauchyCoord, ballPoly, ballVCoord, eval_ballPolyCoord, reF, Function.comp_def] using
      (hA _).comp hC.1
  · simpa [matCauchyCoord, ballPoly, ballVCoord, eval_ballPolyCoord, imF, Function.comp_def] using
      (hA _).comp hC.2

/-- The coordinates of the paper's Cauchy integral are square integrable on `B`. -/
theorem memLp_matCauchyCoord {G : HermMatL2 𝔹} (hG : matToSph n G ∈ sphereMatSobolev n 1)
    (ξ : Ξ) : MemLp (matCauchyCoord n G ξ) 2 (volume.restrict (Metric.ball 0 1)) :=
  (Lp.memLp _).ae_eq (matCoord_ballCV_matToSph hG ξ)

/-- **[ABBDeSMS14, §3 (i)] on the ball, as matrix distributions**: for `matToSph G ∈ W₂^{½}(S)`,
`C_{∂B}(matToSph G)` is the circulant matrix distribution in `B` whose `L²(B)` coordinates are those
of the paper's Cauchy integral `C_{∂B}G`. -/
theorem ballCV_matToSph {G : HermMatL2 𝔹} (hG : matToSph n G ∈ sphereMatSobolev n 1) :
    ballCV n (matToSph n G) = matAssemble fun ξ => (memLp_matCauchyCoord hG ξ).toLp _ := by
  conv_lhs => rw [← matAssemble_matCoord (ballCV_mem (k := 0) hG)]
  congr 1
  funext ξ
  exact Lp.ext ((matCoord_ballCV_matToSph hG ξ).trans (MemLp.coeFn_toLp _).symm)

end CliffordAnalysis
