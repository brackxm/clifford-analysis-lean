/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hardy.HypersurfacePlemelj
public import ClassicalAnalysis.Operator.HilbertInvolutionAlgebra

/-!
# The Hilbert transform on `L²(∂Ω)` of a smooth closed hypersurface

[BDeS08, §§5–7]. For a smooth domain `Ω⁺ = {ρ < 0}` of `ℝ^{n+1}` (`ClassicalAnalysis.SmoothDomain`,
`n + 1 ≥ 2`) with surface measure `σ`, unit normal `ν` and the principal-value Hilbert transform
`H[u]` of Lipschitz densities (`CliffordAnalysis/Hardy/HypersurfacePlemelj.lean`):

* **`L²(∂Ω; Cl_{0,n+1})`** (`HypersurfaceL2`): square-integrable functions with values in the
  monomial coordinates with the Euclidean norm, so that `⟪f, g⟫ = ∫ [f̄ g]₀ dσ`
  (`inner_boundaryL2`); the classes `boundaryL2 u` of functions; the Clifford-valued inner product
  `⟨f, g⟩ = ∫ f̄ g dσ` (`cliffordInnerL2`) with `[⟨f, g⟩]₀ = ⟪f, g⟫`
  (`cliffordScalarCoord_cliffordInnerL2`) and components `⟨f, g⟩_T = ⟪f e_T, g⟫`
  (`coord_cliffordInnerL2`); right multiplication by constants (`mulRightL2`), unitary for the
  basis monomials (`mulRightMonomialL2`);
* **multiplication by the normal** (`normalMul`): an isometry with `ν² = −1` and `ν* = −ν`
  (`normalMul_normalMul`, `adjoint_normalMul`);
* **the adjoint identity** `⟪H[u], v⟫ = ⟪u, ν H[ν v]⟫` for Lipschitz `u`, `v`
  (`inner_boundaryL2_hypersurfaceHilbert`): exact symmetry of the truncated Cauchy integrals by
  Fubini on `∂Ω × ∂Ω` (`integral_inner_hypersurfaceCauchyTrunc_symm`), and dominated convergence
  with the uniform bound of the truncations;
* **the Kerzman–Stein kernel** `A(ξ, ζ) = E(ζ − ξ) ν(ζ) + ν(ξ) E(ζ − ξ)` (`kerzmanSteinKernel`) in
  both printed forms (`kerzmanSteinKernel_eq`, `kerzmanSteinKernel_eq_vectorInner_add_vectorOuter`),
  weakly singular, `|A(ξ, ζ)| ≤ C |ξ − ζ|^{1−n}` (`exists_norm_coord_kerzmanSteinKernel_le`),
  hence a bounded operator on `L²(∂Ω)` by the Schur test (`kerzmanSteinOp`), equal to
  `½(H[u] − ν H[ν u])` on Lipschitz densities (`kerzmanSteinOp_boundaryL2`) and to `½(H − H*)`
  (`kerzmanSteinOp_eq_ks`);
* **the dense class** `span {E(· − x) a : x ∉ ∂Ω}` (`cauchyClass`, `denseRange_cauchyClassL2`):
  `h ⊥ E(· − x) a` for all `a` gives `∫ E(ζ − x) h dσ = 0`, and pairing with the representation
  `φ = ∫ (φ D_r)(y) E(· − y) dy` of a test function, Fubini and `vol(∂Ω) = 0` give `∫ φ h dσ = 0`;
  on it `H = 1` for poles in `Ω⁻` and `H = −1` for poles in `Ω⁺`
  (`hypersurfaceHilbert_cauchyGenerator_of_mem_domainOuter`, `…_of_mem_domainInner`, from the Cauchy
  formulas and the Plemelj–Sokhotzki formulas: `hypersurfaceHilbert_of_monogenic_inner`,
  `hypersurfaceHilbert_of_monogenic_outer`);
* **the Hilbert transform on `L²(∂Ω)`** (`hypersurfaceHilbertL2`): from
  `‖H u‖² = ‖u‖² − 2⟪u, A H u⟫` on the dense class, `‖H u‖ ≤ (‖A‖ + √(‖A‖² + 1)) ‖u‖`
  (`norm_hypersurfaceHilbertClassL2_le`), the extension by continuity, with `H² = 1`, `H* = ν H ν`,
  and `H [u] = [H u]` for every Lipschitz `u` (`hypersurfaceHilbertL2_boundaryL2`); packaged as
  `ClassicalAnalysis.HilbertInvolutionData` (`hypersurfaceHilbertData`), so that all of §§5–8 of
  `ClassicalAnalysis/Operator/HilbertInvolutionAlgebra.lean` applies;
* **the Hardy spaces** `H₂^±(∂Ω)` as closures of the boundary values of `M∞(Ω^±)`
  (`hardyPlusBoundary`, `hardyMinusBoundary`) are the eigenspaces of `H` for `±1`
  (`hardyPlusBoundary_eq`, `hardyMinusBoundary_eq`); Theorem 5.1 (ii)–(vi)
  (`cauchyPlus_mem_hardyPlusBoundary`, `hypersurfaceHilbertL2_surjective`,
  `hypersurfaceHilbertL2_comp_self`, `adjoint_hypersurfaceHilbertL2`,
  `adjoint_hypersurfaceHilbertL2_comp_self`, `mem_hardyPlusBoundary_iff`, …);
* **the examples of p. 9**: `H[1] = 1`, `1 ∈ H₂⁺(∂Ω)`, `⟨1, 1⟩ = σ(∂Ω)`; for `0 ∈ Ω⁺`,
  `ζ/|ζ|^{n+1} ∈ H₂⁻(∂Ω)` with `H[ζ/|ζ|^{n+1}] = −ζ/|ζ|^{n+1}`, `C[ζ/|ζ|^{n+1}] = 0` in `Ω⁺` and
  `C[ζ/|ζ|^{n+1}](x) = −x/|x|^{n+1}` in `Ω⁻`, the printed `+x/|x|^m` being refuted
  (`not_forall_hypersurfaceCauchy_positionKernel_eq`); for `0 ∈ Ω⁻` instead
  `ζ/|ζ|^{n+1} ∈ H₂⁺(∂Ω)` and `H[ζ/|ζ|^{n+1}] = +ζ/|ζ|^{n+1}`.

Departure: `M∞(Ω^±)` (`monogenicInner`, `monogenicOuter`) are taken globally smooth rather than
`C^∞` on `closure Ω^±`; their boundary values are the same space up to closure (the kernels
`E(· − x) a`, cut off near the pole, are in both,
`exists_cliffordSmooth_eq_fundamentalSolution_sub_mul`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Metric Set InnerProductSpace
open scoped ContDiff NNReal ENNReal

namespace CliffordAnalysis

open ClassicalAnalysis

/-! ## Clifford algebra in the Euclidean coordinates -/

section Pointwise

variable {m : ℕ}

/-- The Clifford product in the Euclidean coordinates `EuclideanSpace ℝ (Finset (Fin m))`, as a
continuous bilinear map. -/
def cliffordMulE2 (m : ℕ) : EuclideanSpace ℝ (Finset (Fin m)) →L[ℝ]
    EuclideanSpace ℝ (Finset (Fin m)) →L[ℝ] EuclideanSpace ℝ (Finset (Fin m)) :=
  LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ
    (((LinearMap.mul ℝ (EuclideanCliffordAlgebra m)).compl₁₂
      (cliffordEuclideanCoord m).symm.toLinearMap
      (cliffordEuclideanCoord m).symm.toLinearMap).compr₂
      (cliffordEuclideanCoord m).toLinearMap))

/-- `cliffordMulE2` is the Clifford product. -/
theorem cliffordMulE2_apply (a b : EuclideanCliffordAlgebra m) :
    cliffordMulE2 m (cliffordEuclideanCoord m a) (cliffordEuclideanCoord m b) =
      cliffordEuclideanCoord m (a * b) := by
  simp [cliffordMulE2]

/-- `cliffordMulE2` on arbitrary coordinate vectors. -/
theorem cliffordMulE2_eq (v w : EuclideanSpace ℝ (Finset (Fin m))) :
    cliffordMulE2 m v w = cliffordEuclideanCoord m
      ((cliffordEuclideanCoord m).symm v * (cliffordEuclideanCoord m).symm w) := by
  simp [cliffordMulE2]

/-- The inner product of coordinates is symmetric under conjugation of both factors. -/
theorem inner_cliffordEuclideanCoord_mul_left (p a : EuclideanCliffordAlgebra m)
    (v : EuclideanSpace ℝ (Finset (Fin m))) :
    ⟪cliffordEuclideanCoord m (p * a), v⟫_ℝ =
      ⟪cliffordEuclideanCoord m a,
        cliffordMulE2 m (cliffordEuclideanCoord m (cliffordConj p)) v⟫_ℝ := by
  obtain ⟨b, rfl⟩ := (cliffordEuclideanCoord m).surjective v
  rw [cliffordMulE2_apply, inner_cliffordEuclideanCoord, inner_cliffordEuclideanCoord,
    cliffordConj_mul, mul_assoc]

/-- Right multiplication moves across the pairing: `[(a p)‾ b]₀ = [ā (b p̄)]₀`. -/
theorem inner_cliffordEuclideanCoord_mul_right (a p b : EuclideanCliffordAlgebra m) :
    ⟪cliffordEuclideanCoord m (a * p), cliffordEuclideanCoord m b⟫_ℝ =
      ⟪cliffordEuclideanCoord m a, cliffordEuclideanCoord m (b * cliffordConj p)⟫_ℝ := by
  rw [inner_cliffordEuclideanCoord, inner_cliffordEuclideanCoord, cliffordConj_mul, mul_assoc,
    cliffordScalarCoord_mul_comm, ← mul_assoc]

end Pointwise

/-! ## The space `L²(∂Ω; Cl_{0,m})` -/

section L2

variable {m : ℕ} (D : SmoothDomain m)

/-- **`L²(∂Ω; Cl_{0,m})`** for the surface measure `σ` of a smooth domain: square-integrable
functions with values in the monomial coordinates of `Cl_{0,m}`, with the Euclidean norm, so that
the inner product is the real pairing `∫ [f̄ g]₀ dσ` (`inner_boundaryL2`); modelled on
`CliffordSphereL2`. -/
abbrev HypersurfaceL2 := Lp (EuclideanSpace ℝ (Finset (Fin m))) 2 D.surfaceMeasure

open Classical in
/-- The class in `L²(∂Ω)` of a Clifford-valued function, `0` if it is not square integrable. -/
def boundaryL2 (u : EuclideanSpace ℝ (Fin m) → EuclideanCliffordAlgebra m) : HypersurfaceL2 D :=
  if h : MemLp (fun ζ => cliffordEuclideanCoord m (u ζ)) 2 D.surfaceMeasure then h.toLp _ else 0

variable {D}

/-- The class `boundaryL2 u` is represented by `u`, in the Euclidean coordinates. -/
theorem boundaryL2_ae_eq {u : EuclideanSpace ℝ (Fin m) → EuclideanCliffordAlgebra m}
    (hu : MemLp (fun ζ => cliffordEuclideanCoord m (u ζ)) 2 D.surfaceMeasure) :
    boundaryL2 D u =ᵐ[D.surfaceMeasure] fun ζ => cliffordEuclideanCoord m (u ζ) := by
  simp only [boundaryL2, hu, ↓reduceDIte]
  exact hu.coeFn_toLp

/-- Functions equal `σ`-a.e. have the same class. -/
theorem boundaryL2_congr_ae {u v : EuclideanSpace ℝ (Fin m) → EuclideanCliffordAlgebra m}
    (h : ∀ᵐ ζ ∂D.surfaceMeasure, u ζ = v ζ) : boundaryL2 D u = boundaryL2 D v := by
  have h' : (fun ζ => cliffordEuclideanCoord m (u ζ)) =ᵐ[D.surfaceMeasure]
      fun ζ => cliffordEuclideanCoord m (v ζ) := h.mono fun ζ hζ => by simp only [hζ]
  by_cases hu : MemLp (fun ζ => cliffordEuclideanCoord m (u ζ)) 2 D.surfaceMeasure
  · have hv := (memLp_congr_ae h').1 hu
    simp only [boundaryL2, hu, hv, ↓reduceDIte]
    exact MemLp.toLp_congr _ _ h'
  · have hv : ¬MemLp (fun ζ => cliffordEuclideanCoord m (v ζ)) 2 D.surfaceMeasure :=
      fun hv => hu ((memLp_congr_ae h').2 hv)
    simp only [boundaryL2, hu, hv, ↓reduceDIte]

/-- Functions equal on the boundary have the same class. -/
theorem boundaryL2_congr {u v : EuclideanSpace ℝ (Fin m) → EuclideanCliffordAlgebra m}
    (h : ∀ ζ ∈ D.boundary, u ζ = v ζ) : boundaryL2 D u = boundaryL2 D v :=
  boundaryL2_congr_ae (D.ae_mem_boundary.mono h)

/-- The class of a sum. -/
theorem boundaryL2_add {u v : EuclideanSpace ℝ (Fin m) → EuclideanCliffordAlgebra m}
    (hu : MemLp (fun ζ => cliffordEuclideanCoord m (u ζ)) 2 D.surfaceMeasure)
    (hv : MemLp (fun ζ => cliffordEuclideanCoord m (v ζ)) 2 D.surfaceMeasure) :
    boundaryL2 D (fun ζ => u ζ + v ζ) = boundaryL2 D u + boundaryL2 D v := by
  have huv : MemLp (fun ζ => cliffordEuclideanCoord m (u ζ + v ζ)) 2 D.surfaceMeasure := by
    exact (hu.add hv).ae_eq (Eventually.of_forall fun ζ => by simp [map_add])
  refine Lp.ext ?_
  filter_upwards [boundaryL2_ae_eq huv, Lp.coeFn_add (boundaryL2 D u) (boundaryL2 D v),
    boundaryL2_ae_eq hu, boundaryL2_ae_eq hv] with ζ h1 h2 h3 h4
  rw [h1, h2, Pi.add_apply, h3, h4, map_add]

/-- The class of a real multiple. -/
theorem boundaryL2_smul (c : ℝ) {u : EuclideanSpace ℝ (Fin m) → EuclideanCliffordAlgebra m}
    (hu : MemLp (fun ζ => cliffordEuclideanCoord m (u ζ)) 2 D.surfaceMeasure) :
    boundaryL2 D (fun ζ => c • u ζ) = c • boundaryL2 D u := by
  have hcu : MemLp (fun ζ => cliffordEuclideanCoord m (c • u ζ)) 2 D.surfaceMeasure := by
    exact (hu.const_smul c).ae_eq (Eventually.of_forall fun ζ => by simp)
  refine Lp.ext ?_
  filter_upwards [boundaryL2_ae_eq hcu, Lp.coeFn_smul c (boundaryL2 D u),
    boundaryL2_ae_eq hu] with ζ h1 h2 h3
  rw [h1, h2, Pi.smul_apply, h3, map_smul]

/-- The class of a difference. -/
theorem boundaryL2_sub {u v : EuclideanSpace ℝ (Fin m) → EuclideanCliffordAlgebra m}
    (hu : MemLp (fun ζ => cliffordEuclideanCoord m (u ζ)) 2 D.surfaceMeasure)
    (hv : MemLp (fun ζ => cliffordEuclideanCoord m (v ζ)) 2 D.surfaceMeasure) :
    boundaryL2 D (fun ζ => u ζ - v ζ) = boundaryL2 D u - boundaryL2 D v := by
  have hv' : MemLp (fun ζ => cliffordEuclideanCoord m ((-1 : ℝ) • v ζ)) 2 D.surfaceMeasure := by
    exact (hv.const_smul (-1 : ℝ)).ae_eq (Eventually.of_forall fun ζ => by simp)
  rw [show (fun ζ => u ζ - v ζ) = fun ζ => u ζ + (-1 : ℝ) • v ζ from
    funext fun ζ => by rw [neg_one_smul, sub_eq_add_neg], boundaryL2_add hu hv',
    boundaryL2_smul _ hv, neg_one_smul, sub_eq_add_neg]

/-- **Functions continuous on the boundary are square integrable** (`σ` is finite and
concentrated on the compact boundary). -/
theorem memLp_of_continuousOn {u : EuclideanSpace ℝ (Fin m) → EuclideanCliffordAlgebra m}
    (hu : ContinuousOn (fun ζ => euclideanCliffordCoordinateEquiv m (u ζ)) D.boundary) :
    MemLp (fun ζ => cliffordEuclideanCoord m (u ζ)) 2 D.surfaceMeasure := by
  have hc : ContinuousOn (fun ζ => cliffordEuclideanCoord m (u ζ)) D.boundary :=
    (cliffordCoordinatesEuclideanEquiv m).continuous.comp_continuousOn hu
  obtain ⟨C, hC⟩ := D.isCompact_boundary.exists_bound_of_continuousOn hc
  exact MemLp.of_bound (SmoothDomain.aestronglyMeasurable_of_continuousOn hc) C
    (D.ae_mem_boundary.mono fun ζ hζ => hC ζ hζ)

/-- **The inner product of `L²(∂Ω)` is the real pairing** `⟪u, v⟫ = ∫ [ū v]₀ dσ`. -/
theorem inner_boundaryL2 {u v : EuclideanSpace ℝ (Fin m) → EuclideanCliffordAlgebra m}
    (hu : MemLp (fun ζ => cliffordEuclideanCoord m (u ζ)) 2 D.surfaceMeasure)
    (hv : MemLp (fun ζ => cliffordEuclideanCoord m (v ζ)) 2 D.surfaceMeasure) :
    ⟪boundaryL2 D u, boundaryL2 D v⟫_ℝ =
      ∫ ζ, cliffordScalarCoord m (cliffordConj (u ζ) * v ζ) ∂D.surfaceMeasure := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [boundaryL2_ae_eq hu, boundaryL2_ae_eq hv] with ζ h1 h2
  rw [h1, h2, inner_cliffordEuclideanCoord]

/-- The inner product against a class, as an integral of the coordinates. -/
theorem inner_boundaryL2_left {u : EuclideanSpace ℝ (Fin m) → EuclideanCliffordAlgebra m}
    (hu : MemLp (fun ζ => cliffordEuclideanCoord m (u ζ)) 2 D.surfaceMeasure)
    (h : HypersurfaceL2 D) :
    ⟪boundaryL2 D u, h⟫_ℝ = ∫ ζ, ⟪cliffordEuclideanCoord m (u ζ), h ζ⟫_ℝ ∂D.surfaceMeasure := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [boundaryL2_ae_eq hu] with ζ h1
  rw [h1]

/-- A product `B(f, g)` of two square-integrable functions under a continuous bilinear map is
integrable. -/
theorem integrable_bilin_of_memLp_two {α V W Y : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (B : V →L[ℝ] W →L[ℝ] Y) {f : α → V} {g : α → W}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) : Integrable (fun x => B (f x) (g x)) μ := by
  have hfg : Integrable (fun x => ‖f x‖ * ‖g x‖) μ :=
    MemLp.integrable_mul (p := 2) (q := 2) hf.norm hg.norm
  refine (hfg.const_mul ‖B‖).mono'
    (B.aestronglyMeasurable_comp₂ hf.aestronglyMeasurable hg.aestronglyMeasurable)
    (Eventually.of_forall fun x => ?_)
  rw [← mul_assoc]
  exact B.le_opNorm₂ _ _

end L2

/-! ## The Clifford-valued inner product and right multiplication -/

section CliffordInner

variable {m : ℕ} (D : SmoothDomain m)

/-- Clifford conjugation in the Euclidean coordinates. -/
def cliffordConjE2 (m : ℕ) :
    EuclideanSpace ℝ (Finset (Fin m)) →L[ℝ] EuclideanSpace ℝ (Finset (Fin m)) :=
  LinearMap.toContinuousLinearMap ((cliffordEuclideanCoord m).toLinearMap ∘ₗ cliffordConj ∘ₗ
    (cliffordEuclideanCoord m).symm.toLinearMap)

/-- `cliffordConjE2` is the conjugation. -/
theorem cliffordConjE2_apply (a : EuclideanCliffordAlgebra m) :
    cliffordConjE2 m (cliffordEuclideanCoord m a) = cliffordEuclideanCoord m (cliffordConj a) := by
  simp [cliffordConjE2]

/-- **The Clifford-valued inner product** `⟨f, g⟩ = ∫_{∂Ω} f̄ g dσ` of `L²(∂Ω; Cl_{0,m})`. -/
def cliffordInnerL2 (f g : HypersurfaceL2 D) : EuclideanCliffordAlgebra m :=
  (cliffordEuclideanCoord m).symm
    (∫ ζ, cliffordMulE2 m (cliffordConjE2 m (f ζ)) (g ζ) ∂D.surfaceMeasure)

/-- Right multiplication `v ↦ v a` in the Euclidean coordinates. -/
def mulRightE2 (a : EuclideanCliffordAlgebra m) :
    EuclideanSpace ℝ (Finset (Fin m)) →L[ℝ] EuclideanSpace ℝ (Finset (Fin m)) :=
  (cliffordMulE2 m).flip (cliffordEuclideanCoord m a)

/-- `mulRightE2 a` is right multiplication by `a`. -/
theorem mulRightE2_apply (a b : EuclideanCliffordAlgebra m) :
    mulRightE2 a (cliffordEuclideanCoord m b) = cliffordEuclideanCoord m (b * a) := by
  rw [mulRightE2, ContinuousLinearMap.flip_apply, cliffordMulE2_apply]

/-- **Right multiplication `f ↦ f a` by a constant** on `L²(∂Ω)`. -/
def mulRightL2 (a : EuclideanCliffordAlgebra m) : HypersurfaceL2 D →L[ℝ] HypersurfaceL2 D :=
  (mulRightE2 a).compLpL 2 D.surfaceMeasure

/-- The class `f a` is represented by `f a`. -/
theorem mulRightL2_ae_eq (a : EuclideanCliffordAlgebra m) (f : HypersurfaceL2 D) :
    mulRightL2 D a f =ᵐ[D.surfaceMeasure] fun ζ => mulRightE2 a (f ζ) :=
  (mulRightE2 a).coeFn_compLpL f

variable {D}

/-- Right multiplication on classes of functions. -/
theorem mulRightL2_boundaryL2 (a : EuclideanCliffordAlgebra m)
    {u : EuclideanSpace ℝ (Fin m) → EuclideanCliffordAlgebra m}
    (hu : MemLp (fun ζ => cliffordEuclideanCoord m (u ζ)) 2 D.surfaceMeasure) :
    mulRightL2 D a (boundaryL2 D u) = boundaryL2 D (fun ζ => u ζ * a) := by
  have hua : MemLp (fun ζ => cliffordEuclideanCoord m (u ζ * a)) 2 D.surfaceMeasure := by
    exact ((mulRightE2 a).comp_memLp' hu).ae_eq
      (Eventually.of_forall fun ζ => by simp only [Function.comp_apply, mulRightE2_apply])
  refine Lp.ext ?_
  filter_upwards [mulRightL2_ae_eq D a (boundaryL2 D u), boundaryL2_ae_eq hu,
    boundaryL2_ae_eq hua] with ζ h1 h2 h3
  rw [h1, h3, h2, mulRightE2_apply]

/-- The integrand `f̄ g` of the Clifford inner product is integrable. -/
theorem integrable_cliffordConj_mul_of_memLp (f g : HypersurfaceL2 D) :
    Integrable (fun ζ => cliffordMulE2 m (cliffordConjE2 m (f ζ)) (g ζ)) D.surfaceMeasure :=
  integrable_bilin_of_memLp_two (f := fun ζ => cliffordConjE2 m (f ζ)) _
    ((cliffordConjE2 m).comp_memLp' (Lp.memLp f)) (Lp.memLp g)

/-- **The scalar part of the Clifford inner product is the real inner product**:
`[⟨f, g⟩]₀ = ⟪f, g⟫`. -/
theorem cliffordScalarCoord_cliffordInnerL2 (f g : HypersurfaceL2 D) :
    cliffordScalarCoord m (cliffordInnerL2 D f g) = ⟪f, g⟫_ℝ := by
  have hsc : ∀ v, cliffordScalarCoord m ((cliffordEuclideanCoord m).symm v) =
      ⟪cliffordEuclideanCoord m 1, v⟫_ℝ := fun v => by
    obtain ⟨b, rfl⟩ := (cliffordEuclideanCoord m).surjective v
    rw [LinearEquiv.symm_apply_apply, inner_cliffordEuclideanCoord, cliffordConj_one, one_mul]
  rw [cliffordInnerL2, hsc, ← integral_inner (integrable_cliffordConj_mul_of_memLp f g),
    L2.inner_def]
  refine integral_congr_ae (Eventually.of_forall fun ζ => ?_)
  obtain ⟨a, ha⟩ := (cliffordEuclideanCoord m).surjective (f ζ)
  obtain ⟨b, hb⟩ := (cliffordEuclideanCoord m).surjective (g ζ)
  simp only [← ha, ← hb, cliffordConjE2_apply, cliffordMulE2_apply,
    inner_cliffordEuclideanCoord, cliffordConj_one, one_mul]

/-- **The components of the Clifford inner product** are real inner products with right
translates: `⟨f, g⟩_T = ⟪f e_T, g⟫`. -/
theorem coord_cliffordInnerL2 (f g : HypersurfaceL2 D) (T : Finset (Fin m)) :
    euclideanCliffordCoordinateEquiv m (cliffordInnerL2 D f g) T =
      ⟪mulRightL2 D (euclideanCliffordMonomial m T) f, g⟫_ℝ := by
  have hsc : ∀ v, cliffordScalarCoord m (cliffordConj (euclideanCliffordMonomial m T) *
      (cliffordEuclideanCoord m).symm v) =
      ⟪cliffordEuclideanCoord m (euclideanCliffordMonomial m T), v⟫_ℝ := fun v => by
    obtain ⟨b, rfl⟩ := (cliffordEuclideanCoord m).surjective v
    rw [LinearEquiv.symm_apply_apply, inner_cliffordEuclideanCoord]
  rw [euclideanCliffordCoordinateEquiv_apply_eq_cliffordScalarCoord, cliffordInnerL2, hsc,
    ← integral_inner (integrable_cliffordConj_mul_of_memLp f g), L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [mulRightL2_ae_eq D (euclideanCliffordMonomial m T) f] with ζ hζ
  obtain ⟨a, ha⟩ := (cliffordEuclideanCoord m).surjective (f ζ)
  obtain ⟨b, hb⟩ := (cliffordEuclideanCoord m).surjective (g ζ)
  rw [hζ]
  simp only [← ha, ← hb, cliffordConjE2_apply, cliffordMulE2_apply, mulRightE2_apply,
    inner_cliffordEuclideanCoord, cliffordConj_mul, mul_assoc]

/-- The Clifford inner product of classes of functions. -/
theorem cliffordInnerL2_boundaryL2 {u v : EuclideanSpace ℝ (Fin m) → EuclideanCliffordAlgebra m}
    (hu : MemLp (fun ζ => cliffordEuclideanCoord m (u ζ)) 2 D.surfaceMeasure)
    (hv : MemLp (fun ζ => cliffordEuclideanCoord m (v ζ)) 2 D.surfaceMeasure) :
    cliffordInnerL2 D (boundaryL2 D u) (boundaryL2 D v) = (cliffordEuclideanCoord m).symm
      (∫ ζ, cliffordEuclideanCoord m (cliffordConj (u ζ) * v ζ) ∂D.surfaceMeasure) := by
  rw [cliffordInnerL2]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [boundaryL2_ae_eq hu, boundaryL2_ae_eq hv] with ζ h1 h2
  rw [h1, h2, cliffordConjE2_apply, cliffordMulE2_apply]

variable (D) in
/-- **Right multiplication by a basis monomial** `f ↦ f e_T` is a unitary operator of `L²(∂Ω)`. -/
def mulRightMonomialL2 (T : Finset (Fin m)) : HypersurfaceL2 D ≃ₗᵢ[ℝ] HypersurfaceL2 D :=
  lpCompLinearIsometryEquiv (cliffordMulRightIsometry (monomialUnitary T))

/-- `mulRightMonomialL2 T` is right multiplication by `e_T`. -/
theorem mulRightMonomialL2_apply (T : Finset (Fin m)) (f : HypersurfaceL2 D) :
    mulRightMonomialL2 D T f = mulRightL2 D (euclideanCliffordMonomial m T) f := by
  refine Lp.ext ?_
  filter_upwards [lpCompLinearIsometryEquiv_ae_eq (μ := D.surfaceMeasure)
    (cliffordMulRightIsometry (monomialUnitary T)) f,
    mulRightL2_ae_eq D (euclideanCliffordMonomial m T) f] with ζ h1 h2
  rw [mulRightMonomialL2, h1, h2]
  obtain ⟨a, ha⟩ := (cliffordEuclideanCoord m).surjective (f ζ)
  rw [← ha, cliffordMulRightIsometry_cliffordEuclideanCoord, mulRightE2_apply,
    coe_monomialUnitary]

end CliffordInner

/-! ## Multiplication by the unit normal -/

section NormalMul

variable {m : ℕ} (D : SmoothDomain m)

/-- **`ν(ζ)² = −1`** on the boundary. -/
theorem cliffordNormal_mul_self {ζ : EuclideanSpace ℝ (Fin m)} (hζ : ζ ∈ D.boundary) :
    cliffordNormal D ζ * cliffordNormal D ζ = -1 := by
  rw [cliffordNormal, ι_mul_ι_self_eq_neg_sq_euclideanNorm, euclideanNorm_euclideanSpaceEquiv,
    D.norm_normal_of_mem_boundary hζ]
  simp

/-- `ν̄ = −ν`. -/
theorem cliffordConj_cliffordNormal (ζ : EuclideanSpace ℝ (Fin m)) :
    cliffordConj (cliffordNormal D ζ) = -cliffordNormal D ζ :=
  cliffordConj_ι _

/-- The coordinates of the normal through the continuous linear map `ζ ↦ ∑ ζⱼ eⱼ`. -/
def normalCoordMap (m : ℕ) : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanCliffordCoordinates m :=
  (cliffordVectorCoord m).comp (euclideanSpaceEquiv m).toContinuousLinearMap

/-- `𝔈(ν(ζ)) = normalCoordMap (ν ζ)`; true by `rfl`. -/
theorem coord_cliffordNormal (ζ : EuclideanSpace ℝ (Fin m)) :
    euclideanCliffordCoordinateEquiv m (cliffordNormal D ζ) = normalCoordMap m (D.normal ζ) :=
  rfl

/-- The normal is continuous on the boundary, in coordinates. -/
theorem continuousOn_coord_cliffordNormal :
    ContinuousOn (fun ζ => euclideanCliffordCoordinateEquiv m (cliffordNormal D ζ))
      D.boundary :=
  (normalCoordMap m).continuous.comp_continuousOn
    (D.continuousOn_normal.mono fun ζ hζ => D.gradient_ne_zero ζ hζ)

/-- The normal is `σ`-a.e. strongly measurable, in the Euclidean coordinates. -/
theorem aestronglyMeasurable_cliffordNormal :
    AEStronglyMeasurable (fun ζ => cliffordEuclideanCoord m (cliffordNormal D ζ))
      D.surfaceMeasure :=
  SmoothDomain.aestronglyMeasurable_of_continuousOn
    ((cliffordCoordinatesEuclideanEquiv m).continuous.comp_continuousOn
      (continuousOn_coord_cliffordNormal D))

/-- Left multiplication by `ν(ζ)` in the Euclidean coordinates. -/
def normalMulE2 (ζ : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Finset (Fin m)) →L[ℝ] EuclideanSpace ℝ (Finset (Fin m)) :=
  cliffordMulE2 m (cliffordEuclideanCoord m (cliffordNormal D ζ))

/-- `normalMulE2 ζ` is left multiplication by `ν(ζ)`. -/
theorem normalMulE2_apply (ζ : EuclideanSpace ℝ (Fin m)) (a : EuclideanCliffordAlgebra m) :
    normalMulE2 D ζ (cliffordEuclideanCoord m a) =
      cliffordEuclideanCoord m (cliffordNormal D ζ * a) :=
  cliffordMulE2_apply _ _

/-- Left multiplication by a unit vector `ν` is an isometry: `[(νa)‾ νb]₀ = [ā b]₀`. -/
theorem inner_normalMulE2 {ζ : EuclideanSpace ℝ (Fin m)} (hζ : ζ ∈ D.boundary)
    (v w : EuclideanSpace ℝ (Finset (Fin m))) :
    ⟪normalMulE2 D ζ v, normalMulE2 D ζ w⟫_ℝ = ⟪v, w⟫_ℝ := by
  obtain ⟨a, rfl⟩ := (cliffordEuclideanCoord m).surjective v
  obtain ⟨b, rfl⟩ := (cliffordEuclideanCoord m).surjective w
  rw [normalMulE2_apply, normalMulE2_apply, inner_cliffordEuclideanCoord,
    inner_cliffordEuclideanCoord, cliffordConj_mul, cliffordConj_cliffordNormal, mul_assoc,
    ← mul_assoc (-cliffordNormal D ζ), neg_mul, cliffordNormal_mul_self D hζ, neg_neg, one_mul]

/-- `‖ν(ζ) v‖ = ‖v‖` on the boundary. -/
theorem norm_normalMulE2 {ζ : EuclideanSpace ℝ (Fin m)} (hζ : ζ ∈ D.boundary)
    (v : EuclideanSpace ℝ (Finset (Fin m))) : ‖normalMulE2 D ζ v‖ = ‖v‖ := by
  have h := inner_normalMulE2 D hζ v v
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

/-- `ν(ζ)(ν(ζ) v) = −v` on the boundary. -/
theorem normalMulE2_normalMulE2 {ζ : EuclideanSpace ℝ (Fin m)} (hζ : ζ ∈ D.boundary)
    (v : EuclideanSpace ℝ (Finset (Fin m))) : normalMulE2 D ζ (normalMulE2 D ζ v) = -v := by
  obtain ⟨a, rfl⟩ := (cliffordEuclideanCoord m).surjective v
  rw [normalMulE2_apply, normalMulE2_apply, ← mul_assoc, cliffordNormal_mul_self D hζ, neg_one_mul,
    map_neg]

/-- `[(νa)‾ b]₀ = −[ā (νb)]₀`. -/
theorem inner_normalMulE2_left (ζ : EuclideanSpace ℝ (Fin m))
    (v w : EuclideanSpace ℝ (Finset (Fin m))) :
    ⟪normalMulE2 D ζ v, w⟫_ℝ = -⟪v, normalMulE2 D ζ w⟫_ℝ := by
  obtain ⟨a, rfl⟩ := (cliffordEuclideanCoord m).surjective v
  obtain ⟨b, rfl⟩ := (cliffordEuclideanCoord m).surjective w
  rw [normalMulE2_apply, normalMulE2_apply, inner_cliffordEuclideanCoord,
    inner_cliffordEuclideanCoord, cliffordConj_mul, cliffordConj_cliffordNormal, mul_neg,
    neg_mul, map_neg, mul_assoc]

variable {D} in
/-- The pointwise product with the normal of a square-integrable function is square integrable. -/
theorem memLp_normalMulE2 {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Finset (Fin m))}
    (hf : MemLp f 2 D.surfaceMeasure) :
    MemLp (fun ζ => normalMulE2 D ζ (f ζ)) 2 D.surfaceMeasure :=
  hf.of_le ((cliffordMulE2 m).aestronglyMeasurable_comp₂ (aestronglyMeasurable_cliffordNormal D)
    hf.aestronglyMeasurable) (D.ae_mem_boundary.mono fun _ hζ => (norm_normalMulE2 D hζ _).le)

/-- Multiplication by the normal as a linear isometry of `L²(∂Ω)`. -/
def normalMulIsometry : HypersurfaceL2 D →ₗᵢ[ℝ] HypersurfaceL2 D where
  toFun f := (memLp_normalMulE2 (D := D) (Lp.memLp f)).toLp _
  map_add' f g := by
    rw [← MemLp.toLp_add]
    refine MemLp.toLp_congr _ _ ?_
    filter_upwards [Lp.coeFn_add f g] with ζ h
    simp only [h, Pi.add_apply, map_add]
  map_smul' c f := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    refine MemLp.toLp_congr _ _ ?_
    filter_upwards [Lp.coeFn_smul c f] with ζ h
    simp only [h, Pi.smul_apply, map_smul]
  norm_map' f := by
    change ‖(memLp_normalMulE2 (D := D) (Lp.memLp f)).toLp _‖ = ‖f‖
    rw [Lp.norm_toLp, Lp.norm_def, eLpNorm_congr_norm_ae
      (memLp_normalMulE2 (D := D) (Lp.memLp f)).aestronglyMeasurable (Lp.aestronglyMeasurable f) ?_]
    filter_upwards [D.ae_mem_boundary] with ζ hζ
    exact norm_normalMulE2 D hζ _

/-- **Multiplication by the unit normal** `f ↦ ν f` on `L²(∂Ω)`. -/
def normalMul : HypersurfaceL2 D →L[ℝ] HypersurfaceL2 D :=
  (normalMulIsometry D).toContinuousLinearMap

/-- The class `ν f` is represented by `ν f`. -/
theorem normalMul_ae_eq (f : HypersurfaceL2 D) :
    normalMul D f =ᵐ[D.surfaceMeasure] fun ζ => normalMulE2 D ζ (f ζ) :=
  MemLp.coeFn_toLp (memLp_normalMulE2 (D := D) (Lp.memLp f))

/-- `‖ν f‖ = ‖f‖`. -/
theorem norm_normalMul (f : HypersurfaceL2 D) : ‖normalMul D f‖ = ‖f‖ :=
  (normalMulIsometry D).norm_map f

/-- **`ν² = −1`** on `L²(∂Ω)`. -/
theorem normalMul_normalMul (f : HypersurfaceL2 D) : normalMul D (normalMul D f) = -f := by
  refine Lp.ext ?_
  filter_upwards [normalMul_ae_eq D (normalMul D f), normalMul_ae_eq D f, Lp.coeFn_neg f,
    D.ae_mem_boundary] with ζ h1 h2 h3 hζ
  rw [h1, h2, h3, Pi.neg_apply, normalMulE2_normalMulE2 D hζ]

/-- `⟪ν f, g⟫ = −⟪f, ν g⟫`. -/
theorem inner_normalMul_left (f g : HypersurfaceL2 D) :
    ⟪normalMul D f, g⟫_ℝ = -⟪f, normalMul D g⟫_ℝ := by
  rw [L2.inner_def, L2.inner_def, ← integral_neg]
  refine integral_congr_ae ?_
  filter_upwards [normalMul_ae_eq D f, normalMul_ae_eq D g] with ζ h1 h2
  rw [h1, h2, inner_normalMulE2_left]

/-- **`ν* = −ν`**: multiplication by the normal is skew-adjoint. -/
theorem adjoint_normalMul : ContinuousLinearMap.adjoint (normalMul D) = -normalMul D := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun f g => ?_).symm
  rw [show (-normalMul D) f = -(normalMul D f) from rfl, inner_neg_left, inner_normalMul_left,
    neg_neg]

variable {D} in
/-- Multiplication by the normal on classes of functions. -/
theorem normalMul_boundaryL2 {u : EuclideanSpace ℝ (Fin m) → EuclideanCliffordAlgebra m}
    (hu : MemLp (fun ζ => cliffordEuclideanCoord m (u ζ)) 2 D.surfaceMeasure) :
    normalMul D (boundaryL2 D u) = boundaryL2 D (fun ζ => cliffordNormal D ζ * u ζ) := by
  have hνu : MemLp (fun ζ => cliffordEuclideanCoord m (cliffordNormal D ζ * u ζ)) 2
      D.surfaceMeasure :=
    (memLp_normalMulE2 hu).ae_eq (Eventually.of_forall fun ζ => normalMulE2_apply D ζ (u ζ))
  refine Lp.ext ?_
  filter_upwards [normalMul_ae_eq D (boundaryL2 D u), boundaryL2_ae_eq hu,
    boundaryL2_ae_eq hνu] with ζ h1 h2 h3
  rw [h1, h3, h2, normalMulE2_apply]

end NormalMul

/-! ## Densities Lipschitz on the boundary -/

section Lipschitz

/-- A function equal on `s` to a Lipschitz one is Lipschitz on `s`. -/
theorem LipschitzOnWith.congr_of_eqOn {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    {K : ℝ≥0} {f g : X → Y} {s : Set X} (hf : LipschitzOnWith K f s) (h : ∀ x ∈ s, f x = g x) :
    LipschitzOnWith K g s := fun x hx y hy => by
  rw [← h x hx, ← h y hy]
  exact hf hx hy

/-- A product `B(f, g)` of bounded Lipschitz functions is Lipschitz. -/
theorem exists_lipschitzOnWith_bilin {X V W Y : Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (B : V →L[ℝ] W →L[ℝ] Y) {f : X → V} {g : X → W}
    {s : Set X} {Lf Lg : ℝ≥0} {Mf Mg : ℝ} (hf : LipschitzOnWith Lf f s)
    (hg : LipschitzOnWith Lg g s) (hfM : ∀ x ∈ s, ‖f x‖ ≤ Mf) (hgM : ∀ x ∈ s, ‖g x‖ ≤ Mg) :
    ∃ L, LipschitzOnWith L (fun x => B (f x) (g x)) s := by
  refine ⟨Real.toNNReal (‖B‖ * (Lf * Mg + Mf * Lg)),
    LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_⟩
  rw [dist_eq_norm]
  have hsplit : B (f x) (g x) - B (f y) (g y) = B (f x - f y) (g x) + B (f y) (g x - g y) := by
    simp only [map_sub, sub_apply]
    abel
  have h1 : ‖f x - f y‖ ≤ Lf * dist x y := by rw [← dist_eq_norm]; exact hf.dist_le_mul x hx y hy
  have h2 : ‖g x - g y‖ ≤ Lg * dist x y := by rw [← dist_eq_norm]; exact hg.dist_le_mul x hx y hy
  have hMf : ‖f y‖ ≤ Mf := hfM y hy
  have hMg : ‖g x‖ ≤ Mg := hgM x hx
  calc ‖B (f x) (g x) - B (f y) (g y)‖
      ≤ ‖B (f x - f y) (g x)‖ + ‖B (f y) (g x - g y)‖ := by rw [hsplit]; exact norm_add_le _ _
    _ ≤ ‖B‖ * ‖f x - f y‖ * ‖g x‖ + ‖B‖ * ‖f y‖ * ‖g x - g y‖ :=
        add_le_add (B.le_opNorm₂ _ _) (B.le_opNorm₂ _ _)
    _ ≤ ‖B‖ * (Lf * dist x y) * Mg + ‖B‖ * Mf * (Lg * dist x y) := by
        have hd : 0 ≤ dist x y := dist_nonneg
        have hMf0 : 0 ≤ Mf := (norm_nonneg _).trans hMf
        exact add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left h1 B.opNorm_nonneg) hMg
          (norm_nonneg _) (by positivity))
          (mul_le_mul (mul_le_mul_of_nonneg_left hMf B.opNorm_nonneg) h2 (norm_nonneg _)
            (by positivity))
    _ = ‖B‖ * (Lf * Mg + Mf * Lg) * dist x y := by ring
    _ ≤ Real.toNNReal (‖B‖ * (Lf * Mg + Mf * Lg)) * dist x y := by
        gcongr
        exact Real.le_coe_toNNReal _

variable {m : ℕ} (D : SmoothDomain m)

/-- **The densities Lipschitz on the boundary** (in coordinates), a submodule of the
Clifford-valued functions. -/
def lipschitzSubmodule : Submodule ℝ (EuclideanSpace ℝ (Fin m) → EuclideanCliffordAlgebra m) where
  carrier := {u | ∃ L, LipschitzOnWith L (fun ζ => euclideanCliffordCoordinateEquiv m (u ζ))
    D.boundary}
  zero_mem' := ⟨0, by
    simp only [Pi.zero_apply, map_zero]
    exact (LipschitzWith.const _).lipschitzOnWith⟩
  add_mem' := by
    rintro u v ⟨L₁, h₁⟩ ⟨L₂, h₂⟩
    refine ⟨L₁ + L₂, ?_⟩
    simp only [Pi.add_apply, map_add]
    exact h₁.add h₂
  smul_mem' := by
    rintro c u ⟨L, h⟩
    refine ⟨‖c‖₊ * L, ?_⟩
    simp only [Pi.smul_apply, map_smul]
    exact (lipschitzWith_smul c).comp_lipschitzOnWith h

variable {D}

/-- Membership in `lipschitzSubmodule`. -/
theorem mem_lipschitzSubmodule {u : EuclideanSpace ℝ (Fin m) → EuclideanCliffordAlgebra m} :
    u ∈ lipschitzSubmodule D ↔
      ∃ L, LipschitzOnWith L (fun ζ => euclideanCliffordCoordinateEquiv m (u ζ)) D.boundary :=
  Iff.rfl

/-- A Lipschitz density is continuous on the boundary. -/
theorem continuousOn_of_mem_lipschitzSubmodule
    {u : EuclideanSpace ℝ (Fin m) → EuclideanCliffordAlgebra m} (hu : u ∈ lipschitzSubmodule D) :
    ContinuousOn (fun ζ => euclideanCliffordCoordinateEquiv m (u ζ)) D.boundary := by
  obtain ⟨L, hL⟩ := hu
  exact hL.continuousOn

/-- A Lipschitz density is square integrable. -/
theorem memLp_of_mem_lipschitzSubmodule
    {u : EuclideanSpace ℝ (Fin m) → EuclideanCliffordAlgebra m} (hu : u ∈ lipschitzSubmodule D) :
    MemLp (fun ζ => cliffordEuclideanCoord m (u ζ)) 2 D.surfaceMeasure :=
  memLp_of_continuousOn (continuousOn_of_mem_lipschitzSubmodule hu)

/-- A Lipschitz density is bounded on the boundary. -/
theorem exists_bound_of_mem_lipschitzSubmodule
    {u : EuclideanSpace ℝ (Fin m) → EuclideanCliffordAlgebra m} (hu : u ∈ lipschitzSubmodule D) :
    ∃ M, 0 ≤ M ∧ ∀ ζ ∈ D.boundary, ‖euclideanCliffordCoordinateEquiv m (u ζ)‖ ≤ M := by
  obtain ⟨M, hM⟩ := D.isCompact_boundary.exists_bound_of_continuousOn
    (continuousOn_of_mem_lipschitzSubmodule hu)
  exact ⟨max M 0, le_max_right _ _, fun ζ hζ => (hM ζ hζ).trans (le_max_left _ _)⟩

/-- Right multiplication by a constant preserves the Lipschitz densities. -/
theorem mul_const_mem_lipschitzSubmodule
    {u : EuclideanSpace ℝ (Fin m) → EuclideanCliffordAlgebra m} (hu : u ∈ lipschitzSubmodule D)
    (a : EuclideanCliffordAlgebra m) : (fun ζ => u ζ * a) ∈ lipschitzSubmodule D := by
  obtain ⟨L, hL⟩ := hu
  have h : (fun ζ => euclideanCliffordCoordinateEquiv m (u ζ * a)) = fun ζ =>
      (cliffordMulCoord m).flip (euclideanCliffordCoordinateEquiv m a)
        (euclideanCliffordCoordinateEquiv m (u ζ)) := funext fun ζ => by
    rw [ContinuousLinearMap.flip_apply, cliffordMulCoord_apply]
  exact ⟨_, by rw [h]; exact ((cliffordMulCoord m).flip _).lipschitzWith.comp_lipschitzOnWith hL⟩

/-- Changing a density off the boundary keeps it Lipschitz. -/
theorem mem_lipschitzSubmodule_congr
    {u v : EuclideanSpace ℝ (Fin m) → EuclideanCliffordAlgebra m} (hu : u ∈ lipschitzSubmodule D)
    (h : ∀ ζ ∈ D.boundary, u ζ = v ζ) : v ∈ lipschitzSubmodule D := by
  obtain ⟨L, hL⟩ := hu
  exact ⟨L, LipschitzOnWith.congr_of_eqOn hL fun ζ hζ => by simp only [h ζ hζ]⟩

variable (D) in
/-- The normal is Lipschitz and bounded on the boundary, in coordinates. -/
theorem exists_lipschitzOnWith_coord_cliffordNormal :
    ∃ L, LipschitzOnWith L (fun ζ => euclideanCliffordCoordinateEquiv m (cliffordNormal D ζ))
      D.boundary := by
  obtain ⟨L, -, hL⟩ := D.exists_normal_lipschitz
  have hν : LipschitzOnWith (Real.toNNReal L) D.normal D.boundary :=
    LipschitzOnWith.of_dist_le_mul fun ξ hξ ζ hζ => by
      rw [dist_eq_norm, dist_eq_norm]
      exact (hL ξ hξ ζ hζ).trans (by gcongr; exact Real.le_coe_toNNReal _)
  exact ⟨_, (normalCoordMap m).lipschitzWith.comp_lipschitzOnWith hν⟩

/-- Left multiplication by the normal preserves the Lipschitz densities. -/
theorem normal_mul_mem_lipschitzSubmodule
    {u : EuclideanSpace ℝ (Fin m) → EuclideanCliffordAlgebra m} (hu : u ∈ lipschitzSubmodule D) :
    (fun ζ => cliffordNormal D ζ * u ζ) ∈ lipschitzSubmodule D := by
  obtain ⟨Lν, hLν⟩ := exists_lipschitzOnWith_coord_cliffordNormal D
  obtain ⟨M, -, hM⟩ := exists_bound_of_mem_lipschitzSubmodule hu
  obtain ⟨L, hL⟩ := hu
  have hνM : ∀ ζ ∈ D.boundary,
      ‖euclideanCliffordCoordinateEquiv m (cliffordNormal D ζ)‖ ≤ ‖normalCoordMap m‖ :=
    fun ζ hζ => by
      rw [coord_cliffordNormal]
      refine ((normalCoordMap m).le_opNorm _).trans ?_
      rw [D.norm_normal_of_mem_boundary hζ, mul_one]
  obtain ⟨K, hK⟩ := exists_lipschitzOnWith_bilin (cliffordMulCoord m) hLν hL hνM hM
  refine ⟨K, LipschitzOnWith.congr_of_eqOn hK fun ζ _ => ?_⟩
  simp only [cliffordMulCoord_apply]

end Lipschitz

/-! ## The principal-value Hilbert transform on Lipschitz densities -/

section HilbertLipschitz

variable {n : ℕ} (D : SmoothDomain (n + 1))

local notation "𝕄" => cliffordMulCoord (n + 1)
local notation "𝔈" => euclideanCliffordCoordinateEquiv (n + 1)
local notation "𝔢" => euclideanSpaceEquiv (n + 1)
local notation "κ" => cliffordEuclideanCoord (n + 1)

variable {D}

/-- The integrand of the Hilbert transform of a Lipschitz density is integrable at boundary
points. -/
theorem integrable_hypersurfaceHilbert_integrand (hn : 2 ≤ n + 1)
    {u : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanCliffordAlgebra (n + 1)}
    (hu : u ∈ lipschitzSubmodule D) {ξ : EuclideanSpace ℝ (Fin (n + 1))} (hξ : ξ ∈ D.boundary) :
    Integrable (fun ζ => 𝔈 (fundamentalSolution (n + 1) (𝔢 ζ - 𝔢 ξ) * cliffordNormal D ζ *
      (u ζ - u ξ))) D.surfaceMeasure := by
  obtain ⟨L, hL⟩ := hu
  refine (integrable_kernel_apply_sub hn (isBoundaryKernel_hypersurfaceCauchyKernel D) hL
    (B := 𝕄) (mk_self_mem_boundaryPairs hξ)).congr (Eventually.of_forall fun ζ => ?_)
  simp only [coord_fundamentalSolution_mul_mul, map_sub]

/-- **The Hilbert transform is additive** on Lipschitz densities, at boundary points. -/
theorem hypersurfaceHilbert_add (hn : 2 ≤ n + 1)
    {u v : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanCliffordAlgebra (n + 1)}
    (hu : u ∈ lipschitzSubmodule D) (hv : v ∈ lipschitzSubmodule D)
    {ξ : EuclideanSpace ℝ (Fin (n + 1))} (hξ : ξ ∈ D.boundary) :
    hypersurfaceHilbert D (fun ζ => u ζ + v ζ) ξ =
      hypersurfaceHilbert D u ξ + hypersurfaceHilbert D v ξ := by
  have h : (fun ζ => 𝔈 (fundamentalSolution (n + 1) (𝔢 ζ - 𝔢 ξ) * cliffordNormal D ζ *
      (u ζ + v ζ - (u ξ + v ξ)))) = fun ζ =>
      𝔈 (fundamentalSolution (n + 1) (𝔢 ζ - 𝔢 ξ) * cliffordNormal D ζ * (u ζ - u ξ)) +
      𝔈 (fundamentalSolution (n + 1) (𝔢 ζ - 𝔢 ξ) * cliffordNormal D ζ * (v ζ - v ξ)) :=
    funext fun ζ => by rw [add_sub_add_comm, mul_add, map_add]
  rw [hypersurfaceHilbert, hypersurfaceHilbert, hypersurfaceHilbert, h,
    integral_add (integrable_hypersurfaceHilbert_integrand hn hu hξ)
      (integrable_hypersurfaceHilbert_integrand hn hv hξ), map_add, smul_add]
  abel

/-- **The Hilbert transform is homogeneous.** -/
theorem hypersurfaceHilbert_smul (c : ℝ)
    (u : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanCliffordAlgebra (n + 1))
    (ξ : EuclideanSpace ℝ (Fin (n + 1))) :
    hypersurfaceHilbert D (fun ζ => c • u ζ) ξ = c • hypersurfaceHilbert D u ξ := by
  have h : (fun ζ => 𝔈 (fundamentalSolution (n + 1) (𝔢 ζ - 𝔢 ξ) * cliffordNormal D ζ *
      (c • u ζ - c • u ξ))) = fun ζ =>
      c • 𝔈 (fundamentalSolution (n + 1) (𝔢 ζ - 𝔢 ξ) * cliffordNormal D ζ * (u ζ - u ξ)) :=
    funext fun ζ => by rw [← smul_sub, mul_smul_comm, map_smul]
  rw [hypersurfaceHilbert, hypersurfaceHilbert, h, integral_smul, map_smul, smul_add,
    smul_comm (2 : ℝ) c]

/-- **The Hilbert transform commutes with right multiplication by constants.** -/
theorem hypersurfaceHilbert_mul_const (hn : 2 ≤ n + 1)
    {u : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanCliffordAlgebra (n + 1)}
    (hu : u ∈ lipschitzSubmodule D) {ξ : EuclideanSpace ℝ (Fin (n + 1))} (hξ : ξ ∈ D.boundary)
    (a : EuclideanCliffordAlgebra (n + 1)) :
    hypersurfaceHilbert D (fun ζ => u ζ * a) ξ = hypersurfaceHilbert D u ξ * a := by
  have h : (fun ζ => 𝔈 (fundamentalSolution (n + 1) (𝔢 ζ - 𝔢 ξ) * cliffordNormal D ζ *
      (u ζ * a - u ξ * a))) = fun ζ => ((𝕄).flip (𝔈 a))
      (𝔈 (fundamentalSolution (n + 1) (𝔢 ζ - 𝔢 ξ) * cliffordNormal D ζ * (u ζ - u ξ))) :=
    funext fun ζ => by rw [ContinuousLinearMap.flip_apply, cliffordMulCoord_apply, ← sub_mul,
      ← mul_assoc]
  rw [hypersurfaceHilbert, hypersurfaceHilbert, h, ((𝕄).flip (𝔈 a)).integral_comp_comm
    (integrable_hypersurfaceHilbert_integrand hn hu hξ), add_mul, smul_mul_assoc]
  congr 2
  generalize ∫ ζ, 𝔈 (fundamentalSolution (n + 1) (𝔢 ζ - 𝔢 ξ) * cliffordNormal D ζ *
    (u ζ - u ξ)) ∂D.surfaceMeasure = I
  obtain ⟨b, rfl⟩ := (𝔈).surjective I
  rw [ContinuousLinearMap.flip_apply, cliffordMulCoord_apply, LinearEquiv.symm_apply_apply,
    LinearEquiv.symm_apply_apply]

/-- **The Hilbert transform at a boundary point only depends on the boundary values.** -/
theorem hypersurfaceHilbert_congr
    {u v : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanCliffordAlgebra (n + 1)}
    (h : ∀ ζ ∈ D.boundary, u ζ = v ζ) {ξ : EuclideanSpace ℝ (Fin (n + 1))}
    (hξ : ξ ∈ D.boundary) : hypersurfaceHilbert D u ξ = hypersurfaceHilbert D v ξ := by
  rw [hypersurfaceHilbert, hypersurfaceHilbert, h ξ hξ]
  congr 3
  refine integral_congr_ae (D.ae_mem_boundary.mono fun ζ hζ => ?_)
  simp only [h ζ hζ]

/-- The Hilbert transform of a difference. -/
theorem hypersurfaceHilbert_sub (hn : 2 ≤ n + 1)
    {u v : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanCliffordAlgebra (n + 1)}
    (hu : u ∈ lipschitzSubmodule D) (hv : v ∈ lipschitzSubmodule D)
    {ξ : EuclideanSpace ℝ (Fin (n + 1))} (hξ : ξ ∈ D.boundary) :
    hypersurfaceHilbert D (fun ζ => u ζ - v ζ) ξ =
      hypersurfaceHilbert D u ξ - hypersurfaceHilbert D v ξ := by
  have h : (fun ζ => 𝔈 (fundamentalSolution (n + 1) (𝔢 ζ - 𝔢 ξ) * cliffordNormal D ζ *
      (u ζ - v ζ - (u ξ - v ξ)))) = fun ζ =>
      𝔈 (fundamentalSolution (n + 1) (𝔢 ζ - 𝔢 ξ) * cliffordNormal D ζ * (u ζ - u ξ)) -
      𝔈 (fundamentalSolution (n + 1) (𝔢 ζ - 𝔢 ξ) * cliffordNormal D ζ * (v ζ - v ξ)) :=
    funext fun ζ => by rw [sub_sub_sub_comm, mul_sub, map_sub]
  rw [hypersurfaceHilbert, hypersurfaceHilbert, hypersurfaceHilbert, h,
    integral_sub (integrable_hypersurfaceHilbert_integrand hn hu hξ)
      (integrable_hypersurfaceHilbert_integrand hn hv hξ), map_sub, smul_sub]
  abel

/-- **The Hilbert transform of a Lipschitz density is square integrable.** -/
theorem memLp_hypersurfaceHilbert (hn : 2 ≤ n + 1)
    {u : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanCliffordAlgebra (n + 1)}
    (hu : u ∈ lipschitzSubmodule D) :
    MemLp (fun ξ => κ (hypersurfaceHilbert D u ξ)) 2 D.surfaceMeasure := by
  obtain ⟨L, hL⟩ := hu
  exact memLp_of_continuousOn (continuousOn_coord_hypersurfaceHilbert D hn hL)

variable (D) in
/-- The Cauchy kernel is measurable in both variables. -/
theorem measurable_hypersurfaceCauchyKernel :
    Measurable fun p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) =>
      hypersurfaceCauchyKernel D (𝔢 p.1) p.2 := by
  unfold hypersurfaceCauchyKernel
  have hν : Measurable D.normal :=
    (D.continuous_gradient.measurable.norm.inv).smul D.continuous_gradient.measurable
  have h1 : Measurable fun p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) =>
      𝔈 (fundamentalSolution (n + 1) (𝔢 p.2 - 𝔢 p.1)) :=
    measurable_cliffordCoordinates_fundamentalSolution.comp
      (((𝔢).continuous.measurable.comp measurable_snd).sub
        ((𝔢).continuous.measurable.comp measurable_fst))
  have h2 : Measurable fun p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) =>
      cliffordVectorCoord (n + 1) (𝔢 (D.normal p.2)) :=
    (((cliffordVectorCoord (n + 1)).continuous.measurable.comp
      (𝔢).continuous.measurable).comp hν).comp measurable_snd
  exact Continuous.measurable2 (c := fun a b => 𝕄 a b) (𝕄).continuous₂ h1 h2

end HilbertLipschitz

/-! ## The adjoint identity `⟪H u, v⟫ = ⟪u, ν H(ν v)⟫` -/

section Adjoint

variable {n : ℕ} {D : SmoothDomain (n + 1)}

local notation "𝕄" => cliffordMulCoord (n + 1)
local notation "𝔈" => euclideanCliffordCoordinateEquiv (n + 1)
local notation "𝔢" => euclideanSpaceEquiv (n + 1)
local notation "κ" => cliffordEuclideanCoord (n + 1)
local notation "𝔠" => cliffordCoordinatesEuclideanEquiv (n + 1)

/-- The Euclidean coordinates of a product `E(ζ − ξ) ν(ζ) a`, through the kernel. -/
theorem cliffordEuclideanCoord_fundamentalSolution_mul_mul (ξ ζ : EuclideanSpace ℝ (Fin (n + 1)))
    (a : EuclideanCliffordAlgebra (n + 1)) :
    κ (fundamentalSolution (n + 1) (𝔢 ζ - 𝔢 ξ) * cliffordNormal D ζ * a) =
      𝔠 (𝕄 (hypersurfaceCauchyKernel D (𝔢 ξ) ζ) (𝔈 a)) := by
  rw [cliffordEuclideanCoord_apply, coord_fundamentalSolution_mul_mul]

/-- The truncated kernel `1_{|ζ − ξ| > ε} E(ζ − ξ) ν(ζ)` is bounded by `A ε^{1−m}`. -/
theorem norm_hypersurfaceCauchyKernel_le_of_lt {ε : ℝ} (hε : 0 < ε)
    {ξ ζ : EuclideanSpace ℝ (Fin (n + 1))} (h : ε < ‖ζ - ξ‖) :
    ‖hypersurfaceCauchyKernel D (𝔢 ξ) ζ‖ ≤ cauchyKernelConst n * ε ^ (1 - ((n + 1 : ℕ) : ℝ)) := by
  have hK := isBoundaryKernel_hypersurfaceCauchyKernel D
  have hne : ζ ≠ ξ := fun h' => by rw [h', sub_self, norm_zero] at h; linarith
  refine (hK.norm_le ξ ζ hne).trans (mul_le_mul_of_nonneg_left ?_ hK.nonneg)
  have hm' : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
  exact Real.rpow_le_rpow_of_nonpos hε h.le (by linarith)

/-- The truncated integrand `(ξ, ζ) ↦ 1_{|ζ − ξ| > ε} κ(E(ζ − ξ) ν(ζ) u(ζ))` is a.e. strongly
measurable on `∂Ω × ∂Ω`. -/
theorem aestronglyMeasurable_trunc_integrand
    {u : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanCliffordAlgebra (n + 1)}
    (hu : AEStronglyMeasurable (fun ζ => 𝔈 (u ζ)) D.surfaceMeasure) (ε : ℝ) :
    AEStronglyMeasurable (fun p : EuclideanSpace ℝ (Fin (n + 1)) ×
        EuclideanSpace ℝ (Fin (n + 1)) => {q : EuclideanSpace ℝ (Fin (n + 1)) ×
        EuclideanSpace ℝ (Fin (n + 1)) | ε < ‖q.2 - q.1‖}.indicator
        (fun q => κ (fundamentalSolution (n + 1) (𝔢 q.2 - 𝔢 q.1) * cliffordNormal D q.2 *
          u q.2)) p) (D.surfaceMeasure.prod D.surfaceMeasure) := by
  have hS : MeasurableSet {q : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) |
      ε < ‖q.2 - q.1‖} :=
    (isOpen_lt continuous_const (continuous_snd.sub continuous_fst).norm).measurableSet
  refine AEStronglyMeasurable.indicator ?_ hS
  simp only [cliffordEuclideanCoord_fundamentalSolution_mul_mul]
  exact (𝔠).continuous.comp_aestronglyMeasurable ((𝕄).aestronglyMeasurable_comp₂
    (measurable_hypersurfaceCauchyKernel D).aestronglyMeasurable hu.comp_snd)

/-- The truncated Cauchy integral in the Euclidean coordinates, as an integral over `∂Ω` of an
indicator. -/
theorem cliffordEuclideanCoord_hypersurfaceCauchyTrunc
    (u : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanCliffordAlgebra (n + 1))
    (ξ : EuclideanSpace ℝ (Fin (n + 1))) (ε : ℝ) :
    κ (hypersurfaceCauchyTrunc D u ξ ε) = ∫ ζ, {ζ : EuclideanSpace ℝ (Fin (n + 1)) |
      ε < ‖ζ - ξ‖}.indicator (fun ζ => κ (fundamentalSolution (n + 1) (𝔢 ζ - 𝔢 ξ) *
        cliffordNormal D ζ * u ζ)) ζ ∂D.surfaceMeasure := by
  rw [integral_indicator (measurableSet_lt_norm_sub ξ ε), cliffordEuclideanCoord_apply,
    coord_hypersurfaceCauchyTrunc, ← (𝔠).integral_comp_comm]
  rfl

/-- The truncated Cauchy integral is `σ`-a.e. strongly measurable in its centre. -/
theorem aestronglyMeasurable_hypersurfaceCauchyTrunc
    {u : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanCliffordAlgebra (n + 1)}
    (hu : AEStronglyMeasurable (fun ζ => 𝔈 (u ζ)) D.surfaceMeasure) (ε : ℝ) :
    AEStronglyMeasurable (fun ξ => κ (hypersurfaceCauchyTrunc D u ξ ε)) D.surfaceMeasure := by
  simp only [cliffordEuclideanCoord_hypersurfaceCauchyTrunc]
  exact (aestronglyMeasurable_trunc_integrand hu ε).integral_prod_right'

/-- The truncated integrand is integrable on `{|ζ − ξ| > ε}` for a bounded density. -/
theorem integrable_trunc_integrand {u : EuclideanSpace ℝ (Fin (n + 1)) →
    EuclideanCliffordAlgebra (n + 1)}
    (hu : AEStronglyMeasurable (fun ζ => 𝔈 (u ζ)) D.surfaceMeasure) {M : ℝ}
    (hM : ∀ ζ ∈ D.boundary, ‖𝔈 (u ζ)‖ ≤ M) {ε : ℝ} (hε : 0 < ε)
    (ξ : EuclideanSpace ℝ (Fin (n + 1))) :
    Integrable ({ζ : EuclideanSpace ℝ (Fin (n + 1)) | ε < ‖ζ - ξ‖}.indicator
      (fun ζ => κ (fundamentalSolution (n + 1) (𝔢 ζ - 𝔢 ξ) * cliffordNormal D ζ * u ζ)))
      D.surfaceMeasure := by
  have hS := measurableSet_lt_norm_sub ξ ε
  have hA := cauchyKernelConst_nonneg n
  refine Integrable.mono' (integrable_const (Real.sqrt (2 ^ (n + 1)) * (‖𝕄‖ *
      (cauchyKernelConst n * ε ^ (1 - ((n + 1 : ℕ) : ℝ))) * M))) ?_ ?_
  · have he : (fun ζ => κ (fundamentalSolution (n + 1) (𝔢 ζ - 𝔢 ξ) * cliffordNormal D ζ *
        u ζ)) = fun ζ => 𝔠 (𝕄 (hypersurfaceCauchyKernel D (𝔢 ξ) ζ) (𝔈 (u ζ))) :=
      funext fun ζ => cliffordEuclideanCoord_fundamentalSolution_mul_mul ξ ζ (u ζ)
    rw [he]
    exact ((𝔠).continuous.comp_aestronglyMeasurable ((𝕄).aestronglyMeasurable_comp₂
      (aestronglyMeasurable_hypersurfaceCauchyKernel D (𝔢 ξ) _) hu)).indicator hS
  · filter_upwards [D.ae_mem_boundary] with ζ hζ
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM ζ hζ)
    by_cases h : ζ ∈ {ζ : EuclideanSpace ℝ (Fin (n + 1)) | ε < ‖ζ - ξ‖}
    · rw [indicator_of_mem h, cliffordEuclideanCoord_fundamentalSolution_mul_mul]
      refine (norm_cliffordCoordinatesEuclideanEquiv_le _).trans
        (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
      refine ((𝕄).le_opNorm₂ _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left
        (norm_hypersurfaceCauchyKernel_le_of_lt hε h) (𝕄).opNorm_nonneg) (hM ζ hζ)
        (norm_nonneg _) (mul_nonneg (𝕄).opNorm_nonneg (by positivity)))
    · rw [indicator_of_notMem h, norm_zero]
      positivity

/-- The pairing of a truncated Cauchy integral with a constant, as an integral. -/
theorem inner_hypersurfaceCauchyTrunc_eq
    {u : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanCliffordAlgebra (n + 1)}
    (hu : AEStronglyMeasurable (fun ζ => 𝔈 (u ζ)) D.surfaceMeasure) {M : ℝ}
    (hM : ∀ ζ ∈ D.boundary, ‖𝔈 (u ζ)‖ ≤ M) {ε : ℝ} (hε : 0 < ε)
    (ξ : EuclideanSpace ℝ (Fin (n + 1))) (c : EuclideanSpace ℝ (Finset (Fin (n + 1)))) :
    ⟪κ (hypersurfaceCauchyTrunc D u ξ ε), c⟫_ℝ = ∫ ζ, {ζ : EuclideanSpace ℝ (Fin (n + 1)) |
      ε < ‖ζ - ξ‖}.indicator (fun ζ => ⟪κ (fundamentalSolution (n + 1) (𝔢 ζ - 𝔢 ξ) *
        cliffordNormal D ζ * u ζ), c⟫_ℝ) ζ ∂D.surfaceMeasure := by
  rw [cliffordEuclideanCoord_hypersurfaceCauchyTrunc, real_inner_comm,
    ← integral_inner (integrable_trunc_integrand hu hM hε ξ)]
  refine integral_congr_ae (Eventually.of_forall fun ζ => ?_)
  by_cases h : ζ ∈ {ζ : EuclideanSpace ℝ (Fin (n + 1)) | ε < ‖ζ - ξ‖}
  · simp only [indicator_of_mem h, real_inner_comm]
  · simp only [indicator_of_notMem h, inner_zero_right]

/-- Almost every pair of points of `σ × σ` lies on `∂Ω × ∂Ω`. -/
theorem ae_prod_mem_boundary :
    ∀ᵐ p ∂(D.surfaceMeasure.prod D.surfaceMeasure), p.1 ∈ D.boundary ∧ p.2 ∈ D.boundary :=
  (Measure.quasiMeasurePreserving_fst.ae D.ae_mem_boundary).and
    (Measure.quasiMeasurePreserving_snd.ae D.ae_mem_boundary)

/-- **The truncated pairing is integrable on `∂Ω × ∂Ω`**: the kernel is bounded off the
`ε`-neighbourhood of the diagonal. -/
theorem integrable_trunc_pairing
    {u w : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanCliffordAlgebra (n + 1)}
    (hu : AEStronglyMeasurable (fun ζ => 𝔈 (u ζ)) D.surfaceMeasure) {M : ℝ}
    (hM : ∀ ζ ∈ D.boundary, ‖𝔈 (u ζ)‖ ≤ M)
    (hw : AEStronglyMeasurable (fun ζ => 𝔈 (w ζ)) D.surfaceMeasure) {Mw : ℝ}
    (hMw : ∀ ζ ∈ D.boundary, ‖𝔈 (w ζ)‖ ≤ Mw) {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) =>
      {q : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) |
        ε < ‖q.2 - q.1‖}.indicator (fun q => ⟪κ (fundamentalSolution (n + 1) (𝔢 q.2 - 𝔢 q.1) *
          cliffordNormal D q.2 * u q.2), κ (w q.1)⟫_ℝ) p)
      (D.surfaceMeasure.prod D.surfaceMeasure) := by
  have hS : MeasurableSet {q : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) |
      ε < ‖q.2 - q.1‖} :=
    (isOpen_lt continuous_const (continuous_snd.sub continuous_fst).norm).measurableSet
  have hA := cauchyKernelConst_nonneg n
  have hw' : AEStronglyMeasurable (fun ζ => κ (w ζ)) D.surfaceMeasure :=
    (𝔠).continuous.comp_aestronglyMeasurable hw
  set B := Real.sqrt (2 ^ (n + 1)) * (‖𝕄‖ * (cauchyKernelConst n *
    ε ^ (1 - ((n + 1 : ℕ) : ℝ))) * M) * (Real.sqrt (2 ^ (n + 1)) * Mw)
  refine Integrable.mono' (integrable_const B) ?_ ?_
  · have he : (fun q : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) =>
        ⟪κ (fundamentalSolution (n + 1) (𝔢 q.2 - 𝔢 q.1) * cliffordNormal D q.2 * u q.2),
          κ (w q.1)⟫_ℝ) = fun q => ⟪𝔠 (𝕄 (hypersurfaceCauchyKernel D (𝔢 q.1) q.2)
            (𝔈 (u q.2))), κ (w q.1)⟫_ℝ :=
      funext fun q => by rw [cliffordEuclideanCoord_fundamentalSolution_mul_mul]
    rw [he]
    exact (((𝔠).continuous.comp_aestronglyMeasurable ((𝕄).aestronglyMeasurable_comp₂
      (measurable_hypersurfaceCauchyKernel D).aestronglyMeasurable hu.comp_snd)).inner
        hw'.comp_fst).indicator hS
  · filter_upwards [ae_prod_mem_boundary] with p hp
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM _ hp.2)
    have hMw0 : 0 ≤ Mw := (norm_nonneg _).trans (hMw _ hp.1)
    by_cases h : p ∈ {q : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) |
      ε < ‖q.2 - q.1‖}
    · rw [indicator_of_mem h, cliffordEuclideanCoord_fundamentalSolution_mul_mul]
      refine (norm_inner_le_norm _ _).trans (mul_le_mul ?_ ?_ (norm_nonneg _) (by positivity))
      · refine (norm_cliffordCoordinatesEuclideanEquiv_le _).trans
          (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
        exact ((𝕄).le_opNorm₂ _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left
          (norm_hypersurfaceCauchyKernel_le_of_lt hε h) (𝕄).opNorm_nonneg) (hM _ hp.2)
          (norm_nonneg _) (mul_nonneg (𝕄).opNorm_nonneg (by positivity)))
      · rw [cliffordEuclideanCoord_apply]
        exact (norm_cliffordCoordinatesEuclideanEquiv_le _).trans
          (mul_le_mul_of_nonneg_left (hMw _ hp.1) (Real.sqrt_nonneg _))
    · rw [indicator_of_notMem h, norm_zero]
      positivity

/-- `E(−z) = −E(z)`. -/
theorem fundamentalSolution_neg (z : EuclideanPoint (n + 1)) :
    fundamentalSolution (n + 1) (-z) = -fundamentalSolution (n + 1) z := by
  rw [fundamentalSolution, fundamentalSolution, cauchyKernel_neg, smul_neg]

/-- The pointwise symmetry behind the adjoint identity: for `ξ ∈ ∂Ω`,
`[(E(ζ − ξ) ν(ζ) a)‾ b]₀ = −[(E(ξ − ζ) ν(ξ) ν(ξ) b)‾ ν(ζ) a]₀`. -/
theorem inner_trunc_symm_pointwise {ξ : EuclideanSpace ℝ (Fin (n + 1))} (hξ : ξ ∈ D.boundary)
    (ζ : EuclideanSpace ℝ (Fin (n + 1))) (a b : EuclideanCliffordAlgebra (n + 1)) :
    ⟪κ (fundamentalSolution (n + 1) (𝔢 ζ - 𝔢 ξ) * cliffordNormal D ζ * a), κ b⟫_ℝ =
      -⟪κ (fundamentalSolution (n + 1) (𝔢 ξ - 𝔢 ζ) * cliffordNormal D ξ *
        (cliffordNormal D ξ * b)), κ (cliffordNormal D ζ * a)⟫_ℝ := by
  have hX : fundamentalSolution (n + 1) (𝔢 ξ - 𝔢 ζ) * cliffordNormal D ξ *
      (cliffordNormal D ξ * b) = fundamentalSolution (n + 1) (𝔢 ζ - 𝔢 ξ) * b := by
    rw [mul_assoc, ← mul_assoc (cliffordNormal D ξ), cliffordNormal_mul_self D hξ, neg_one_mul,
      mul_neg, ← neg_sub, fundamentalSolution_neg, neg_mul, neg_neg]
  rw [hX, inner_cliffordEuclideanCoord, inner_cliffordEuclideanCoord,
    ← cliffordScalarCoord_cliffordConj (cliffordConj _ * b), cliffordConj_mul,
    cliffordConj_cliffordConj, cliffordConj_mul, cliffordConj_fundamentalSolution]
  simp only [mul_assoc, neg_mul, mul_neg, map_neg, neg_neg]

/-- **The truncated adjoint identity**: for bounded densities `u`, `v` and `ε > 0`,
`∫ [(T_ε u)‾ v]₀ dσ = −∫ [(T_ε(ν v))‾ ν u]₀ dσ`, `T_ε` the truncated Cauchy integral; by
Fubini on `∂Ω × ∂Ω` and `inner_trunc_symm_pointwise`. -/
theorem integral_inner_hypersurfaceCauchyTrunc_symm
    {u v : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanCliffordAlgebra (n + 1)}
    (hu : AEStronglyMeasurable (fun ζ => 𝔈 (u ζ)) D.surfaceMeasure) {M : ℝ}
    (hM : ∀ ζ ∈ D.boundary, ‖𝔈 (u ζ)‖ ≤ M)
    (hv : AEStronglyMeasurable (fun ζ => 𝔈 (v ζ)) D.surfaceMeasure) {Mv : ℝ}
    (hMv : ∀ ζ ∈ D.boundary, ‖𝔈 (v ζ)‖ ≤ Mv) {ε : ℝ} (hε : 0 < ε) :
    ∫ ξ, ⟪κ (hypersurfaceCauchyTrunc D u ξ ε), κ (v ξ)⟫_ℝ ∂D.surfaceMeasure =
      -∫ ζ, ⟪κ (hypersurfaceCauchyTrunc D (fun ξ => cliffordNormal D ξ * v ξ) ζ ε),
        κ (cliffordNormal D ζ * u ζ)⟫_ℝ ∂D.surfaceMeasure := by
  -- the normal multiples are bounded and measurable
  have hνm : AEStronglyMeasurable (fun ζ => 𝔈 (cliffordNormal D ζ)) D.surfaceMeasure :=
    SmoothDomain.aestronglyMeasurable_of_continuousOn (continuousOn_coord_cliffordNormal D)
  have hνb : ∀ ζ ∈ D.boundary, ‖𝔈 (cliffordNormal D ζ)‖ ≤ ‖normalCoordMap (n + 1)‖ :=
    fun ζ hζ => by
      rw [coord_cliffordNormal]
      refine ((normalCoordMap (n + 1)).le_opNorm _).trans ?_
      rw [D.norm_normal_of_mem_boundary hζ, mul_one]
  have hmulm : ∀ {f : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanCliffordAlgebra (n + 1)},
      AEStronglyMeasurable (fun ζ => 𝔈 (f ζ)) D.surfaceMeasure →
      AEStronglyMeasurable (fun ζ => 𝔈 (cliffordNormal D ζ * f ζ)) D.surfaceMeasure :=
    fun {f} hf => ((𝕄).aestronglyMeasurable_comp₂ hνm hf).congr
      (Eventually.of_forall fun ζ => by simp only [cliffordMulCoord_apply])
  have hmulb : ∀ {f : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanCliffordAlgebra (n + 1)} {K : ℝ},
      (∀ ζ ∈ D.boundary, ‖𝔈 (f ζ)‖ ≤ K) →
      ∀ ζ ∈ D.boundary, ‖𝔈 (cliffordNormal D ζ * f ζ)‖ ≤ ‖𝕄‖ * ‖normalCoordMap (n + 1)‖ * K :=
    fun {f K} hf ζ hζ => by
      rw [← cliffordMulCoord_apply]
      exact ((𝕄).le_opNorm₂ _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left (hνb ζ hζ)
        (𝕄).opNorm_nonneg) (hf ζ hζ) (norm_nonneg _) (by positivity))
  -- both sides as iterated integrals of the same function
  have hL : ∫ ξ, ⟪κ (hypersurfaceCauchyTrunc D u ξ ε), κ (v ξ)⟫_ℝ ∂D.surfaceMeasure =
      ∫ ξ, ∫ ζ, {q : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) |
        ε < ‖q.2 - q.1‖}.indicator (fun q => ⟪κ (fundamentalSolution (n + 1)
          (𝔢 q.2 - 𝔢 q.1) * cliffordNormal D q.2 * u q.2), κ (v q.1)⟫_ℝ) (ξ, ζ)
          ∂D.surfaceMeasure ∂D.surfaceMeasure := by
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    dsimp only
    rw [inner_hypersurfaceCauchyTrunc_eq hu hM hε]
    rfl
  have hR : ∫ ζ, ⟪κ (hypersurfaceCauchyTrunc D (fun ξ => cliffordNormal D ξ * v ξ) ζ ε),
      κ (cliffordNormal D ζ * u ζ)⟫_ℝ ∂D.surfaceMeasure =
      -∫ ζ, ∫ ξ, {q : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) |
        ε < ‖q.2 - q.1‖}.indicator (fun q => ⟪κ (fundamentalSolution (n + 1)
          (𝔢 q.2 - 𝔢 q.1) * cliffordNormal D q.2 * u q.2), κ (v q.1)⟫_ℝ) (ξ, ζ)
          ∂D.surfaceMeasure ∂D.surfaceMeasure := by
    rw [← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun ζ => ?_)
    dsimp only
    rw [inner_hypersurfaceCauchyTrunc_eq (hmulm hv) (hmulb hMv) hε, ← integral_neg]
    refine integral_congr_ae (D.ae_mem_boundary.mono fun ξ hξ => ?_)
    have hsym : (ξ, ζ) ∈ {q : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) |
        ε < ‖q.2 - q.1‖} ↔ ξ ∈ {ξ : EuclideanSpace ℝ (Fin (n + 1)) | ε < ‖ξ - ζ‖} := by
      show ε < ‖ζ - ξ‖ ↔ ε < ‖ξ - ζ‖
      rw [norm_sub_rev]
    by_cases h : ξ ∈ {ξ : EuclideanSpace ℝ (Fin (n + 1)) | ε < ‖ξ - ζ‖}
    · simp only [indicator_of_mem h, indicator_of_mem (hsym.2 h)]
      rw [inner_trunc_symm_pointwise hξ, neg_neg]
    · simp only [indicator_of_notMem h, indicator_of_notMem (fun h' => h (hsym.1 h')), neg_zero]
  rw [hL, hR, neg_neg]
  exact integral_integral_swap (integrable_trunc_pairing hu hM hv hMv hε)

/-- The truncations converge to half the Hilbert transform, in the Euclidean coordinates. -/
theorem tendsto_cliffordEuclideanCoord_hypersurfaceCauchyTrunc (hn : 2 ≤ n + 1)
    {u : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanCliffordAlgebra (n + 1)}
    (hu : u ∈ lipschitzSubmodule D) {ξ : EuclideanSpace ℝ (Fin (n + 1))} (hξ : ξ ∈ D.boundary) :
    Tendsto (fun ε => κ (hypersurfaceCauchyTrunc D u ξ ε)) (𝓝[>] 0)
      (𝓝 (κ ((2 : ℝ)⁻¹ • hypersurfaceHilbert D u ξ))) := by
  obtain ⟨L, hL⟩ := hu
  have h := (tendsto_two_smul_hypersurfaceCauchyTrunc D hn hL hξ).const_smul ((2 : ℝ)⁻¹)
  have h2 : Tendsto (fun ε => 𝔈 (hypersurfaceCauchyTrunc D u ξ ε)) (𝓝[>] 0)
      (𝓝 (𝔈 ((2 : ℝ)⁻¹ • hypersurfaceHilbert D u ξ))) := by
    rw [map_smul]
    refine h.congr fun ε => ?_
    rw [smul_smul, inv_mul_cancel₀ (two_ne_zero), one_smul]
  simp only [cliffordEuclideanCoord_apply]
  exact ((𝔠).continuous.tendsto _).comp h2

/-- **The truncated pairings converge**: for `u` Lipschitz and `w` bounded,
`∫ [(T_ε u)‾ w]₀ dσ → ∫ [(½ H[u])‾ w]₀ dσ` as `ε → 0+`, by dominated convergence with the
uniform bound of the truncations (`exists_norm_hypersurfaceCauchyTrunc_le`). -/
theorem tendsto_integral_inner_hypersurfaceCauchyTrunc (hn : 2 ≤ n + 1)
    {u : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanCliffordAlgebra (n + 1)}
    (hu : u ∈ lipschitzSubmodule D)
    {w : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanCliffordAlgebra (n + 1)}
    (hw : AEStronglyMeasurable (fun ζ => 𝔈 (w ζ)) D.surfaceMeasure) {Mw : ℝ}
    (hMw : ∀ ζ ∈ D.boundary, ‖𝔈 (w ζ)‖ ≤ Mw) :
    Tendsto (fun ε => ∫ ξ, ⟪κ (hypersurfaceCauchyTrunc D u ξ ε), κ (w ξ)⟫_ℝ ∂D.surfaceMeasure)
      (𝓝[>] 0) (𝓝 (∫ ξ, ⟪κ ((2 : ℝ)⁻¹ • hypersurfaceHilbert D u ξ), κ (w ξ)⟫_ℝ
        ∂D.surfaceMeasure)) := by
  obtain ⟨M, hM0, hM⟩ := exists_bound_of_mem_lipschitzSubmodule hu
  obtain ⟨L, hL⟩ := id hu
  obtain ⟨C, hC0, hC⟩ := exists_norm_hypersurfaceCauchyTrunc_le D hn
  have hum : AEStronglyMeasurable (fun ζ => 𝔈 (u ζ)) D.surfaceMeasure :=
    SmoothDomain.aestronglyMeasurable_of_continuousOn hL.continuousOn
  have hw' : AEStronglyMeasurable (fun ζ => κ (w ζ)) D.surfaceMeasure :=
    (𝔠).continuous.comp_aestronglyMeasurable hw
  refine tendsto_integral_filter_of_dominated_convergence
    (fun _ => Real.sqrt (2 ^ (n + 1)) * (C * (M + L)) * (Real.sqrt (2 ^ (n + 1)) * Mw))
    (Eventually.of_forall fun ε => (aestronglyMeasurable_hypersurfaceCauchyTrunc hum ε).inner hw')
    ?_ (integrable_const _) ?_
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    filter_upwards [D.ae_mem_boundary] with ξ hξ
    refine (norm_inner_le_norm _ _).trans (mul_le_mul ?_ ?_ (norm_nonneg _)
      (mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg hC0 (add_nonneg hM0 L.2))))
    · rw [cliffordEuclideanCoord_apply]
      exact (norm_cliffordCoordinatesEuclideanEquiv_le _).trans
        (mul_le_mul_of_nonneg_left (hC u L M hL hM ξ hξ ε hε) (Real.sqrt_nonneg _))
    · rw [cliffordEuclideanCoord_apply]
      exact (norm_cliffordCoordinatesEuclideanEquiv_le _).trans
        (mul_le_mul_of_nonneg_left (hMw ξ hξ) (Real.sqrt_nonneg _))
  · filter_upwards [D.ae_mem_boundary] with ξ hξ
    exact (tendsto_cliffordEuclideanCoord_hypersurfaceCauchyTrunc hn hu hξ).inner
      tendsto_const_nhds

/-- **The adjoint identity for the principal-value Hilbert transform** on Lipschitz densities:
`∫ [H[u]‾ v]₀ dσ = −∫ [H[ν v]‾ ν u]₀ dσ`, the limit of
`integral_inner_hypersurfaceCauchyTrunc_symm`. -/
theorem integral_inner_hypersurfaceHilbert_symm (hn : 2 ≤ n + 1)
    {u v : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanCliffordAlgebra (n + 1)}
    (hu : u ∈ lipschitzSubmodule D) (hv : v ∈ lipschitzSubmodule D) :
    ∫ ξ, ⟪κ (hypersurfaceHilbert D u ξ), κ (v ξ)⟫_ℝ ∂D.surfaceMeasure =
      -∫ ζ, ⟪κ (hypersurfaceHilbert D (fun ξ => cliffordNormal D ξ * v ξ) ζ),
        κ (cliffordNormal D ζ * u ζ)⟫_ℝ ∂D.surfaceMeasure := by
  have hνv := normal_mul_mem_lipschitzSubmodule hv
  have hνu := normal_mul_mem_lipschitzSubmodule hu
  obtain ⟨Mu, -, hMu⟩ := exists_bound_of_mem_lipschitzSubmodule hu
  obtain ⟨Mv, -, hMv⟩ := exists_bound_of_mem_lipschitzSubmodule hv
  obtain ⟨Mνu, -, hMνu⟩ := exists_bound_of_mem_lipschitzSubmodule hνu
  have hm : ∀ {f : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanCliffordAlgebra (n + 1)},
      f ∈ lipschitzSubmodule D → AEStronglyMeasurable (fun ζ => 𝔈 (f ζ)) D.surfaceMeasure :=
    fun hf => SmoothDomain.aestronglyMeasurable_of_continuousOn
      (continuousOn_of_mem_lipschitzSubmodule hf)
  have h1 := tendsto_integral_inner_hypersurfaceCauchyTrunc hn hu (hm hv) hMv
  have h2 := (tendsto_integral_inner_hypersurfaceCauchyTrunc hn hνv (hm hνu) hMνu).neg
  have h3 : Tendsto (fun ε => ∫ ξ, ⟪κ (hypersurfaceCauchyTrunc D u ξ ε), κ (v ξ)⟫_ℝ
      ∂D.surfaceMeasure) (𝓝[>] 0) _ :=
    h2.congr' (eventually_nhdsWithin_of_forall fun ε hε =>
      (integral_inner_hypersurfaceCauchyTrunc_symm (hm hu) hMu (hm hv) hMv hε).symm)
  have heq := tendsto_nhds_unique h1 h3
  simp only [map_smul, real_inner_smul_left, integral_const_mul] at heq
  linarith

/-- **The adjoint identity in `L²(∂Ω)`**: `⟪H[u], v⟫ = ⟪u, ν H[ν v]⟫` for Lipschitz densities
`u`, `v` [BDeS08, §5]. -/
theorem inner_boundaryL2_hypersurfaceHilbert (hn : 2 ≤ n + 1)
    {u v : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanCliffordAlgebra (n + 1)}
    (hu : u ∈ lipschitzSubmodule D) (hv : v ∈ lipschitzSubmodule D) :
    ⟪boundaryL2 D (hypersurfaceHilbert D u), boundaryL2 D v⟫_ℝ =
      ⟪boundaryL2 D u, normalMul D
        (boundaryL2 D (hypersurfaceHilbert D (fun ξ => cliffordNormal D ξ * v ξ)))⟫_ℝ := by
  have hνv := normal_mul_mem_lipschitzSubmodule hv
  rw [← neg_neg ⟪boundaryL2 D u, _⟫_ℝ, ← inner_normalMul_left,
    normalMul_boundaryL2 (memLp_of_mem_lipschitzSubmodule hu),
    inner_boundaryL2 (memLp_hypersurfaceHilbert hn hu) (memLp_of_mem_lipschitzSubmodule hv),
    inner_boundaryL2 (memLp_of_mem_lipschitzSubmodule (normal_mul_mem_lipschitzSubmodule hu))
      (memLp_hypersurfaceHilbert hn hνv)]
  have h := integral_inner_hypersurfaceHilbert_symm hn hu hv
  simp only [inner_cliffordEuclideanCoord] at h
  rw [h]
  exact congrArg Neg.neg (integral_congr_ae (Eventually.of_forall fun ζ =>
    cliffordScalarCoord_cliffordConj_mul_comm _ _))

end Adjoint

/-! ## The Kerzman–Stein kernel -/

section KerzmanStein

variable {n : ℕ} (D : SmoothDomain (n + 1))

local notation "𝕄" => cliffordMulCoord (n + 1)
local notation "𝔈" => euclideanCliffordCoordinateEquiv (n + 1)
local notation "𝔢" => euclideanSpaceEquiv (n + 1)
local notation "κ" => cliffordEuclideanCoord (n + 1)
local notation "𝔠" => cliffordCoordinatesEuclideanEquiv (n + 1)
local notation "ι" => CliffordAlgebra.ι (euclideanQuadraticForm (n + 1))

/-- **The Kerzman–Stein kernel** `E(ζ − ξ) ν(ζ) + ν(ξ) E(ζ − ξ)` of `A = ½(H − H*)` [BDeS08,
§7, p. 15]. -/
def kerzmanSteinKernel (ξ ζ : EuclideanSpace ℝ (Fin (n + 1))) : EuclideanCliffordAlgebra (n + 1) :=
  fundamentalSolution (n + 1) (𝔢 ζ - 𝔢 ξ) * cliffordNormal D ζ +
    cliffordNormal D ξ * fundamentalSolution (n + 1) (𝔢 ζ - 𝔢 ξ)

/-- `E(ζ − ξ) = σ(Sⁿ)⁻¹ (ξ − ζ)/|ξ − ζ|^{n+1}`. -/
theorem fundamentalSolution_euclideanSpaceEquiv_sub (ξ ζ : EuclideanSpace ℝ (Fin (n + 1))) :
    fundamentalSolution (n + 1) (𝔢 ζ - 𝔢 ξ) =
      (((sphereMeasure (n + 1)).real univ)⁻¹ * ‖ξ - ζ‖ ^ (-((n + 1 : ℕ) : ℝ))) • ι (𝔢 (ξ - ζ)) := by
  have hN : euclideanNormSq (𝔢 (ζ - ξ)) = ‖ξ - ζ‖ ^ 2 := by
    rw [← norm_sq_euclideanSpaceEquiv_symm, ContinuousLinearEquiv.symm_apply_apply, norm_sub_rev]
  have hpow : (‖ξ - ζ‖ ^ 2) ^ (-((n + 1 : ℕ) : ℝ) / 2) = ‖ξ - ζ‖ ^ (-((n + 1 : ℕ) : ℝ)) := by
    rw [← Real.rpow_natCast_mul (norm_nonneg _)]
    congr 1; push_cast; ring
  have hxz : 𝔢 (ζ - ξ) = -𝔢 (ξ - ζ) := by rw [← map_neg, neg_sub]
  rw [← map_sub, fundamentalSolution, cauchyKernel_eq_smul_ι, hN, hpow, hxz, map_neg]
  simp only [smul_neg, smul_smul, neg_mul, neg_smul, neg_neg]

/-- **The Kerzman–Stein kernel, first form** (p. 15):
`σ(Sⁿ)⁻¹ ((ξ − ζ) ν(ζ) + ν(ξ) (ξ − ζ))/|ξ − ζ|^{n+1}`. -/
theorem kerzmanSteinKernel_eq (ξ ζ : EuclideanSpace ℝ (Fin (n + 1))) :
    kerzmanSteinKernel D ξ ζ =
      (((sphereMeasure (n + 1)).real univ)⁻¹ * ‖ξ - ζ‖ ^ (-((n + 1 : ℕ) : ℝ))) •
        (ι (𝔢 (ξ - ζ)) * cliffordNormal D ζ + cliffordNormal D ξ * ι (𝔢 (ξ - ζ))) := by
  rw [kerzmanSteinKernel, fundamentalSolution_euclideanSpaceEquiv_sub, smul_mul_assoc,
    mul_smul_comm, smul_add]

/-- **The Kerzman–Stein kernel, second form** (p. 15): `σ(Sⁿ)⁻¹ ((ξ − ζ) ∘ (ν(ζ) + ν(ξ)) +
(ξ − ζ) ∧ (ν(ζ) − ν(ξ)))/|ξ − ζ|^{n+1}`, with `x ∘ a = ½(x a − â x)` (`vectorInner`) and
`x ∧ a = ½(x a + â x)` (`vectorOuter`). -/
theorem kerzmanSteinKernel_eq_vectorInner_add_vectorOuter (ξ ζ : EuclideanSpace ℝ (Fin (n + 1))) :
    kerzmanSteinKernel D ξ ζ =
      (((sphereMeasure (n + 1)).real univ)⁻¹ * ‖ξ - ζ‖ ^ (-((n + 1 : ℕ) : ℝ))) •
        (vectorInner (𝔢 (ξ - ζ)) (cliffordNormal D ζ + cliffordNormal D ξ) +
          vectorOuter (𝔢 (ξ - ζ)) (cliffordNormal D ζ - cliffordNormal D ξ)) := by
  rw [kerzmanSteinKernel_eq]
  congr 1
  simp only [vectorInner, vectorOuter, cliffordNormal, map_add, map_sub,
    CliffordAlgebra.involute_ι, mul_add, mul_sub, add_mul, sub_mul, neg_mul]
  module

/-- `x y + y x = −2 ⟪x, y⟫` for vectors. -/
theorem ι_mul_ι_add_ι_mul_ι_euclideanSpace (x y : EuclideanSpace ℝ (Fin (n + 1))) :
    ι (𝔢 x) * ι (𝔢 y) + ι (𝔢 y) * ι (𝔢 x) =
      (-2 * ⟪x, y⟫_ℝ) • (1 : EuclideanCliffordAlgebra (n + 1)) := by
  have h := vectorInner_ι (𝔢 x) (𝔢 y)
  rw [vectorInner, CliffordAlgebra.involute_ι, neg_mul, sub_neg_eq_add] at h
  have hsum : ∑ i, 𝔢 x i * 𝔢 y i = ⟪x, y⟫_ℝ := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [euclideanSpaceEquiv, mul_comm]
  rw [hsum] at h
  calc ι (𝔢 x) * ι (𝔢 y) + ι (𝔢 y) * ι (𝔢 x) = (2 : ℝ) • ((2⁻¹ : ℝ) •
        (ι (𝔢 x) * ι (𝔢 y) + ι (𝔢 y) * ι (𝔢 x))) := by
          rw [smul_smul]; norm_num
    _ = _ := by rw [h, smul_smul]; congr 1; ring

/-- **The Kerzman–Stein kernel is weakly singular**: `|A(ξ, ζ)| ≤ C |ξ − ζ|^{1−n}` on
`∂Ω × ∂Ω` (`m = n + 1`), from `|⟪ν(ζ), ξ − ζ⟫| ≤ C |ξ − ζ|²` and the Lipschitz normal:
`(ξ − ζ) ν(ζ) + ν(ξ)(ξ − ζ) = −2 ⟪ξ − ζ, ν(ζ)⟫ + (ν(ξ) − ν(ζ))(ξ − ζ)`. -/
theorem exists_norm_coord_kerzmanSteinKernel_le : ∃ C, 0 ≤ C ∧ ∀ ξ ∈ D.boundary,
    ∀ ζ ∈ D.boundary, ξ ≠ ζ →
      ‖𝔈 (kerzmanSteinKernel D ξ ζ)‖ ≤ C * ‖ξ - ζ‖ ^ (-((n : ℝ) - 1)) := by
  obtain ⟨C₁, hC₁, hin⟩ := D.exists_abs_inner_normal_le
  obtain ⟨L, hL, hlip⟩ := D.exists_normal_lipschitz
  set Φ := normalCoordMap (n + 1)
  set a := ((sphereMeasure (n + 1)).real univ)⁻¹
  have ha : 0 ≤ a := inv_nonneg.2 measureReal_nonneg
  set K := 2 * C₁ * ‖𝔈 1‖ + ‖𝕄‖ * ‖Φ‖ * L * ‖Φ‖
  refine ⟨a * K, by positivity, fun ξ hξ ζ hζ hne => ?_⟩
  have hd : 0 < ‖ξ - ζ‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  -- the bracket is `O(|ξ − ζ|²)`
  have hsplit : ι (𝔢 (ξ - ζ)) * cliffordNormal D ζ + cliffordNormal D ξ * ι (𝔢 (ξ - ζ)) =
      (-2 * ⟪ξ - ζ, D.normal ζ⟫_ℝ) • 1 + ι (𝔢 (D.normal ξ - D.normal ζ)) * ι (𝔢 (ξ - ζ)) := by
    have hν : ι (𝔢 (D.normal ξ - D.normal ζ)) = cliffordNormal D ξ - cliffordNormal D ζ := by
      rw [map_sub, map_sub]; rfl
    rw [← ι_mul_ι_add_ι_mul_ι_euclideanSpace, hν, sub_mul]
    simp only [cliffordNormal]
    abel
  have hbr : ‖𝔈 (ι (𝔢 (ξ - ζ)) * cliffordNormal D ζ + cliffordNormal D ξ * ι (𝔢 (ξ - ζ)))‖ ≤
      K * ‖ξ - ζ‖ ^ 2 := by
    rw [hsplit, map_add, map_smul]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, ← cliffordMulCoord_apply]
    have h1 : ‖-2 * ⟪ξ - ζ, D.normal ζ⟫_ℝ‖ ≤ 2 * C₁ * ‖ξ - ζ‖ ^ 2 := by
      rw [Real.norm_eq_abs, abs_mul, real_inner_comm]
      have := hin ξ hξ ζ hζ
      norm_num
      linarith
    have h2 : ‖𝕄 (𝔈 (ι (𝔢 (D.normal ξ - D.normal ζ)))) (𝔈 (ι (𝔢 (ξ - ζ))))‖ ≤
        ‖𝕄‖ * ‖Φ‖ * L * ‖Φ‖ * ‖ξ - ζ‖ ^ 2 := by
      refine ((𝕄).le_opNorm₂ _ _).trans ?_
      have e1 : ‖𝔈 (ι (𝔢 (D.normal ξ - D.normal ζ)))‖ ≤ ‖Φ‖ * (L * ‖ξ - ζ‖) :=
        (Φ.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hlip ξ hξ ζ hζ) (norm_nonneg _))
      have e2 : ‖𝔈 (ι (𝔢 (ξ - ζ)))‖ ≤ ‖Φ‖ * ‖ξ - ζ‖ := Φ.le_opNorm _
      calc ‖𝕄‖ * ‖𝔈 (ι (𝔢 (D.normal ξ - D.normal ζ)))‖ * ‖𝔈 (ι (𝔢 (ξ - ζ)))‖
          ≤ ‖𝕄‖ * (‖Φ‖ * (L * ‖ξ - ζ‖)) * (‖Φ‖ * ‖ξ - ζ‖) := by gcongr
        _ = _ := by ring
    calc ‖-2 * ⟪ξ - ζ, D.normal ζ⟫_ℝ‖ * ‖𝔈 1‖ +
          ‖𝕄 (𝔈 (ι (𝔢 (D.normal ξ - D.normal ζ)))) (𝔈 (ι (𝔢 (ξ - ζ))))‖
        ≤ 2 * C₁ * ‖ξ - ζ‖ ^ 2 * ‖𝔈 1‖ + ‖𝕄‖ * ‖Φ‖ * L * ‖Φ‖ * ‖ξ - ζ‖ ^ 2 := by gcongr
      _ = K * ‖ξ - ζ‖ ^ 2 := by ring
  rw [kerzmanSteinKernel_eq, map_smul, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]
  have hpow : ‖ξ - ζ‖ ^ (-((n + 1 : ℕ) : ℝ)) * ‖ξ - ζ‖ ^ 2 = ‖ξ - ζ‖ ^ (-((n : ℝ) - 1)) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_add hd]
    congr 1; push_cast; ring
  calc a * ‖ξ - ζ‖ ^ (-((n + 1 : ℕ) : ℝ)) *
        ‖𝔈 (ι (𝔢 (ξ - ζ)) * cliffordNormal D ζ + cliffordNormal D ξ * ι (𝔢 (ξ - ζ)))‖
      ≤ a * ‖ξ - ζ‖ ^ (-((n + 1 : ℕ) : ℝ)) * (K * ‖ξ - ζ‖ ^ 2) := by gcongr
    _ = a * K * (‖ξ - ζ‖ ^ (-((n + 1 : ℕ) : ℝ)) * ‖ξ - ζ‖ ^ 2) := by ring
    _ = a * K * ‖ξ - ζ‖ ^ (-((n : ℝ) - 1)) := by rw [hpow]

/-- The operator-valued Kerzman–Stein kernel `v ↦ A(ξ, ζ) v` on `∂Ω × ∂Ω` (`0` elsewhere), in
the Euclidean coordinates. -/
def kerzmanSteinKernelCLM (ξ ζ : EuclideanSpace ℝ (Fin (n + 1))) :
    EuclideanSpace ℝ (Finset (Fin (n + 1))) →L[ℝ] EuclideanSpace ℝ (Finset (Fin (n + 1))) :=
  (D.boundary ×ˢ D.boundary).indicator
    (fun p => cliffordMulE2 (n + 1) (κ (kerzmanSteinKernel D p.1 p.2))) (ξ, ζ)

/-- On `∂Ω × ∂Ω` the operator kernel is left multiplication by `A(ξ, ζ)`. -/
theorem kerzmanSteinKernelCLM_apply {ξ ζ : EuclideanSpace ℝ (Fin (n + 1))} (hξ : ξ ∈ D.boundary)
    (hζ : ζ ∈ D.boundary) (a : EuclideanCliffordAlgebra (n + 1)) :
    kerzmanSteinKernelCLM D ξ ζ (κ a) = κ (kerzmanSteinKernel D ξ ζ * a) := by
  rw [kerzmanSteinKernelCLM, indicator_of_mem (mk_mem_prod hξ hζ), cliffordMulE2_apply]

/-- The bound of the operator kernel. -/
theorem exists_norm_kerzmanSteinKernelCLM_le : ∃ C, 0 ≤ C ∧
    ∀ ξ ζ, ξ ≠ ζ → ‖kerzmanSteinKernelCLM D ξ ζ‖ ≤ C * ‖ξ - ζ‖ ^ (-((n : ℝ) - 1)) := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_coord_kerzmanSteinKernel_le D
  refine ⟨‖cliffordMulE2 (n + 1)‖ * Real.sqrt (2 ^ (n + 1)) * C, by positivity,
    fun ξ ζ hne => ?_⟩
  by_cases h : (ξ, ζ) ∈ D.boundary ×ˢ D.boundary
  · rw [kerzmanSteinKernelCLM, indicator_of_mem h]
    refine ((cliffordMulE2 (n + 1)).le_opNorm _).trans ?_
    rw [cliffordEuclideanCoord_apply, mul_assoc, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    refine (norm_cliffordCoordinatesEuclideanEquiv_le _).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left (hC ξ h.1 ζ h.2 hne) (Real.sqrt_nonneg _) |>.trans_eq
      (by ring)
  · rw [kerzmanSteinKernelCLM, indicator_of_notMem h, norm_zero]
    positivity

/-- The operator kernel is measurable. -/
theorem measurable_kerzmanSteinKernelCLM :
    Measurable (Function.uncurry (kerzmanSteinKernelCLM D)) := by
  have hν : Measurable D.normal :=
    (D.continuous_gradient.measurable.norm.inv).smul D.continuous_gradient.measurable
  have hE : Measurable fun p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) =>
      𝔈 (fundamentalSolution (n + 1) (𝔢 p.2 - 𝔢 p.1)) :=
    measurable_cliffordCoordinates_fundamentalSolution.comp
      (((𝔢).continuous.measurable.comp measurable_snd).sub
        ((𝔢).continuous.measurable.comp measurable_fst))
  have hν1 : Measurable fun p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) =>
      𝔈 (cliffordNormal D p.1) :=
    ((normalCoordMap (n + 1)).continuous.measurable.comp hν).comp measurable_fst
  have hν2 : Measurable fun p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) =>
      𝔈 (cliffordNormal D p.2) :=
    ((normalCoordMap (n + 1)).continuous.measurable.comp hν).comp measurable_snd
  have hk : Measurable fun p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) =>
      𝔈 (kerzmanSteinKernel D p.1 p.2) := by
    have he : (fun p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) =>
        𝔈 (kerzmanSteinKernel D p.1 p.2)) = fun p =>
        𝕄 (𝔈 (fundamentalSolution (n + 1) (𝔢 p.2 - 𝔢 p.1))) (𝔈 (cliffordNormal D p.2)) +
        𝕄 (𝔈 (cliffordNormal D p.1)) (𝔈 (fundamentalSolution (n + 1) (𝔢 p.2 - 𝔢 p.1))) :=
      funext fun p => by rw [kerzmanSteinKernel, map_add, cliffordMulCoord_apply,
        cliffordMulCoord_apply]
    rw [he]
    exact (Continuous.measurable2 (c := fun a b => 𝕄 a b) (𝕄).continuous₂ hE hν2).add
      (Continuous.measurable2 (c := fun a b => 𝕄 a b) (𝕄).continuous₂ hν1 hE)
  have hS : MeasurableSet (D.boundary ×ˢ D.boundary) :=
    D.isClosed_boundary.measurableSet.prod D.isClosed_boundary.measurableSet
  have hf : Measurable fun p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) =>
      cliffordMulE2 (n + 1) (κ (kerzmanSteinKernel D p.1 p.2)) :=
    (cliffordMulE2 (n + 1)).continuous.measurable.comp ((𝔠).continuous.measurable.comp hk)
  exact hf.indicator hS

/-- The operator kernel is a.e. strongly measurable on `σ × σ`. -/
theorem aestronglyMeasurable_kerzmanSteinKernelCLM :
    AEStronglyMeasurable (Function.uncurry (kerzmanSteinKernelCLM D))
      (D.surfaceMeasure.prod D.surfaceMeasure) :=
  (measurable_kerzmanSteinKernelCLM D).aestronglyMeasurable

/-- The Schur bounds of the Kerzman–Stein kernel. -/
theorem exists_schur_bounds_kerzmanSteinKernelCLM (hn : 2 ≤ n + 1) : ∃ A : ℝ≥0,
    (∀ ξ, ∫⁻ ζ, ‖kerzmanSteinKernelCLM D ξ ζ‖ₑ ∂D.surfaceMeasure ≤ A) ∧
      ∀ ζ, ∫⁻ ξ, ‖kerzmanSteinKernelCLM D ξ ζ‖ₑ ∂D.surfaceMeasure ≤ A := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_kerzmanSteinKernelCLM_le D
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  exact D.exists_schur_bounds_of_norm_le_rpow (Nat.succ_pos n) hC0 (by linarith)
    (by push_cast; linarith) hC

/-- **The Kerzman–Stein operator** `A f(ξ) = ∫_{∂Ω} A(ξ, ζ) f(ζ) dσ(ζ)` as a bounded operator on
`L²(∂Ω)`, by the Schur test for the weakly singular kernel (`n + 1 ≥ 2`). -/
def kerzmanSteinOp (hn : 2 ≤ n + 1) : HypersurfaceL2 D →L[ℝ] HypersurfaceL2 D :=
  schurOperator (aestronglyMeasurable_kerzmanSteinKernelCLM D)
    (exists_schur_bounds_kerzmanSteinKernelCLM D hn).choose_spec.1
    (exists_schur_bounds_kerzmanSteinKernelCLM D hn).choose_spec.2

/-- The Kerzman–Stein operator is the kernel integral almost everywhere. -/
theorem kerzmanSteinOp_ae_eq (hn : 2 ≤ n + 1) (f : HypersurfaceL2 D) :
    kerzmanSteinOp D hn f =ᵐ[D.surfaceMeasure]
      fun ξ => ∫ ζ, kerzmanSteinKernelCLM D ξ ζ (f ζ) ∂D.surfaceMeasure :=
  schurOperator_apply _ _ _ f

/-- The truncated Cauchy integral in the Euclidean coordinates, as a set integral. -/
theorem cliffordEuclideanCoord_hypersurfaceCauchyTrunc_eq_setIntegral
    (u : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanCliffordAlgebra (n + 1))
    (ξ : EuclideanSpace ℝ (Fin (n + 1))) (ε : ℝ) :
    κ (hypersurfaceCauchyTrunc D u ξ ε) = ∫ ζ in {ζ : EuclideanSpace ℝ (Fin (n + 1)) |
      ε < ‖ζ - ξ‖}, κ (fundamentalSolution (n + 1) (𝔢 ζ - 𝔢 ξ) * cliffordNormal D ζ * u ζ)
        ∂D.surfaceMeasure := by
  rw [cliffordEuclideanCoord_apply, coord_hypersurfaceCauchyTrunc, ← (𝔠).integral_comp_comm]
  rfl

/-- **The Kerzman–Stein operator on Lipschitz densities** [BDeS08, §7, p. 15]: for `ξ ∈ ∂Ω`,
`∫ A(ξ, ζ) u(ζ) dσ(ζ) = ½ (H[u](ξ) − ν(ξ) H[ν u](ξ))`, the kernel being absolutely integrable
while each principal value is a limit of truncations. -/
theorem integral_kerzmanSteinKernelCLM_eq (hn : 2 ≤ n + 1)
    {u : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanCliffordAlgebra (n + 1)}
    (hu : u ∈ lipschitzSubmodule D) {ξ : EuclideanSpace ℝ (Fin (n + 1))} (hξ : ξ ∈ D.boundary) :
    ∫ ζ, kerzmanSteinKernelCLM D ξ ζ (κ (u ζ)) ∂D.surfaceMeasure =
      κ ((2 : ℝ)⁻¹ • (hypersurfaceHilbert D u ξ -
        cliffordNormal D ξ * hypersurfaceHilbert D (fun ζ => cliffordNormal D ζ * u ζ) ξ)) := by
  have hνu := normal_mul_mem_lipschitzSubmodule hu
  obtain ⟨M, hM0, hM⟩ := exists_bound_of_mem_lipschitzSubmodule hu
  obtain ⟨Mν, -, hMν⟩ := exists_bound_of_mem_lipschitzSubmodule hνu
  have hum : AEStronglyMeasurable (fun ζ => 𝔈 (u ζ)) D.surfaceMeasure :=
    SmoothDomain.aestronglyMeasurable_of_continuousOn
      (continuousOn_of_mem_lipschitzSubmodule hu)
  have hνum : AEStronglyMeasurable (fun ζ => 𝔈 (cliffordNormal D ζ * u ζ)) D.surfaceMeasure :=
    SmoothDomain.aestronglyMeasurable_of_continuousOn
      (continuousOn_of_mem_lipschitzSubmodule hνu)
  -- the kernel integrand is integrable
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  obtain ⟨C, hC0, hC⟩ := exists_norm_kerzmanSteinKernelCLM_le D
  obtain ⟨I, -, hI⟩ := D.exists_integral_rpow_neg_le (Nat.succ_pos n) (α := (n : ℝ) - 1)
    (by linarith) (by push_cast; linarith)
  have hint : Integrable (fun ζ => kerzmanSteinKernelCLM D ξ ζ (κ (u ζ))) D.surfaceMeasure := by
    have hkm : AEStronglyMeasurable (fun ζ => kerzmanSteinKernelCLM D ξ ζ) D.surfaceMeasure :=
      (measurable_kerzmanSteinKernelCLM D).of_uncurry_left.aestronglyMeasurable
    have hu' : AEStronglyMeasurable (fun ζ => κ (u ζ)) D.surfaceMeasure :=
      (𝔠).continuous.comp_aestronglyMeasurable hum
    refine Integrable.mono' (((hI ξ).1.const_mul C).mul_const (Real.sqrt (2 ^ (n + 1)) * M))
      ((continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable (hkm.prodMk hu')) ?_
    have hae : ∀ᵐ ζ ∂D.surfaceMeasure, ζ ≠ ξ :=
      measure_eq_zero_iff_ae_notMem.1 (D.surfaceMeasure_singleton hn ξ)
    filter_upwards [hae, D.ae_mem_boundary] with ζ hne hζ
    refine ((kerzmanSteinKernelCLM D ξ ζ).le_opNorm _).trans ?_
    rw [norm_sub_rev ζ ξ]
    refine mul_le_mul (hC ξ ζ (Ne.symm hne)) ?_ (norm_nonneg _) (by positivity)
    rw [cliffordEuclideanCoord_apply]
    exact (norm_cliffordCoordinatesEuclideanEquiv_le _).trans
      (mul_le_mul_of_nonneg_left (hM ζ hζ) (Real.sqrt_nonneg _))
  -- the truncations of the kernel integral are differences of truncated Cauchy integrals
  have htr : ∀ ε, 0 < ε → ∫ ζ in {ζ : EuclideanSpace ℝ (Fin (n + 1)) | ε < ‖ζ - ξ‖},
      kerzmanSteinKernelCLM D ξ ζ (κ (u ζ)) ∂D.surfaceMeasure =
      κ (hypersurfaceCauchyTrunc D u ξ ε) - normalMulE2 D ξ
        (κ (hypersurfaceCauchyTrunc D (fun ζ => cliffordNormal D ζ * u ζ) ξ ε)) := by
    intro ε hε
    have hS := measurableSet_lt_norm_sub ξ ε
    have h1 := (integrable_indicator_iff hS).1 (integrable_trunc_integrand hum hM hε ξ)
    have h2 := (integrable_indicator_iff hS).1 (integrable_trunc_integrand hνum hMν hε ξ)
    rw [cliffordEuclideanCoord_hypersurfaceCauchyTrunc_eq_setIntegral,
      cliffordEuclideanCoord_hypersurfaceCauchyTrunc_eq_setIntegral,
      ← (normalMulE2 D ξ).integral_comp_comm h2,
      ← integral_sub h1 ((normalMulE2 D ξ).integrable_comp h2)]
    refine setIntegral_congr_ae hS (D.ae_mem_boundary.mono fun ζ hζ _ => ?_)
    have hνν : fundamentalSolution (n + 1) (𝔢 ζ - 𝔢 ξ) * cliffordNormal D ζ *
        (cliffordNormal D ζ * u ζ) = -(fundamentalSolution (n + 1) (𝔢 ζ - 𝔢 ξ) * u ζ) := by
      rw [mul_assoc, ← mul_assoc (cliffordNormal D ζ), cliffordNormal_mul_self D hζ, neg_one_mul,
        mul_neg]
    rw [kerzmanSteinKernelCLM_apply D hξ hζ, normalMulE2_apply, ← map_sub, kerzmanSteinKernel,
      hνν]
    congr 1
    noncomm_ring
  -- pass to the limit
  have hlim1 := tendsto_setIntegral_lt_norm_sub hn hint ξ
  have hlim2 := (tendsto_cliffordEuclideanCoord_hypersurfaceCauchyTrunc hn hu hξ).sub
    (((normalMulE2 D ξ).continuous.tendsto _).comp
      (tendsto_cliffordEuclideanCoord_hypersurfaceCauchyTrunc hn hνu hξ))
  have heq := tendsto_nhds_unique hlim1 (hlim2.congr' (eventually_nhdsWithin_of_forall
    fun ε hε => (htr ε hε).symm))
  rw [heq, normalMulE2_apply, ← map_sub, mul_smul_comm, ← smul_sub]

/-- **The Kerzman–Stein operator on Lipschitz densities, in `L²(∂Ω)`**:
`A[u] = ½ (H[u] − ν H[ν u])`. -/
theorem kerzmanSteinOp_boundaryL2 (hn : 2 ≤ n + 1)
    {u : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanCliffordAlgebra (n + 1)}
    (hu : u ∈ lipschitzSubmodule D) :
    kerzmanSteinOp D hn (boundaryL2 D u) = boundaryL2 D (fun ξ => (2 : ℝ)⁻¹ •
      (hypersurfaceHilbert D u ξ -
        cliffordNormal D ξ * hypersurfaceHilbert D (fun ζ => cliffordNormal D ζ * u ζ) ξ)) := by
  have hνu := normal_mul_mem_lipschitzSubmodule hu
  obtain ⟨L, hL⟩ := hu
  obtain ⟨Lν, hLν⟩ := hνu
  have hc : ContinuousOn (fun ξ => 𝔈 ((2 : ℝ)⁻¹ • (hypersurfaceHilbert D u ξ -
      cliffordNormal D ξ * hypersurfaceHilbert D (fun ζ => cliffordNormal D ζ * u ζ) ξ)))
      D.boundary := by
    have he : (fun ξ => 𝔈 ((2 : ℝ)⁻¹ • (hypersurfaceHilbert D u ξ -
        cliffordNormal D ξ * hypersurfaceHilbert D (fun ζ => cliffordNormal D ζ * u ζ) ξ))) =
        fun ξ => (2 : ℝ)⁻¹ • (𝔈 (hypersurfaceHilbert D u ξ) - 𝕄 (𝔈 (cliffordNormal D ξ))
          (𝔈 (hypersurfaceHilbert D (fun ζ => cliffordNormal D ζ * u ζ) ξ))) :=
      funext fun ξ => by rw [map_smul, map_sub, cliffordMulCoord_apply]
    rw [he]
    exact ((continuousOn_coord_hypersurfaceHilbert D hn hL).sub
      ((𝕄).continuous₂.comp_continuousOn ((continuousOn_coord_cliffordNormal D).prodMk
        (continuousOn_coord_hypersurfaceHilbert D hn hLν)))).const_smul ((2 : ℝ)⁻¹)
  have hm := memLp_of_continuousOn hc
  refine Lp.ext ?_
  filter_upwards [kerzmanSteinOp_ae_eq D hn (boundaryL2 D u), boundaryL2_ae_eq hm,
    D.ae_mem_boundary] with ξ h1 h2 hξ
  rw [h1, h2, ← integral_kerzmanSteinKernelCLM_eq D hn ⟨L, hL⟩ hξ]
  refine integral_congr_ae ?_
  filter_upwards [boundaryL2_ae_eq (memLp_of_mem_lipschitzSubmodule ⟨L, hL⟩)] with ζ hζ
  rw [hζ]

/-- **`ν H ν w = H w − 2 A w`** on Lipschitz densities, in `L²(∂Ω)`. -/
theorem normalMul_boundaryL2_hypersurfaceHilbert_normal (hn : 2 ≤ n + 1)
    {w : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanCliffordAlgebra (n + 1)}
    (hw : w ∈ lipschitzSubmodule D) :
    normalMul D (boundaryL2 D (hypersurfaceHilbert D (fun ζ => cliffordNormal D ζ * w ζ))) =
      boundaryL2 D (hypersurfaceHilbert D w) - (2 : ℝ) • kerzmanSteinOp D hn (boundaryL2 D w) := by
  have hνw := normal_mul_mem_lipschitzSubmodule hw
  have h1 := memLp_hypersurfaceHilbert hn hw
  have h2 := memLp_hypersurfaceHilbert hn hνw
  rw [kerzmanSteinOp_boundaryL2 D hn hw, boundaryL2_smul _ (by
      simpa only [map_sub] using (h1.sub ((memLp_normalMulE2 h2).ae_eq
        (Eventually.of_forall fun ξ => normalMulE2_apply D ξ _))) |>.ae_eq
        (Eventually.of_forall fun ξ => by simp)),
    boundaryL2_sub h1 ((memLp_normalMulE2 h2).ae_eq
      (Eventually.of_forall fun ξ => normalMulE2_apply D ξ _)),
    normalMul_boundaryL2 h2, smul_smul]
  norm_num

end KerzmanStein

/-! ## The Hilbert transform of boundary values of monogenic functions -/

section MonogenicBoundary

variable {n : ℕ} {D : SmoothDomain (n + 1)}

local notation "𝕄" => cliffordMulCoord (n + 1)
local notation "𝔈" => euclideanCliffordCoordinateEquiv (n + 1)
local notation "𝔢" => euclideanSpaceEquiv (n + 1)

/-- **A function of class `C¹` near the boundary is Lipschitz on it.** -/
theorem mem_lipschitzSubmodule_of_cliffordContDiffOn
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U) (hsub : domainBoundary D ⊆ U)
    (hf : CliffordContDiffOn 1 f U) : (fun ζ => f (𝔢 ζ)) ∈ lipschitzSubmodule D := by
  have hg : ContDiffOn ℝ 1 (fun ζ => cliffordCoordinates f (𝔢 ζ)) ((𝔢) ⁻¹' U) :=
    (show ContDiffOn ℝ 1 (cliffordCoordinates f) U from hf).comp (𝔢).contDiff.contDiffOn
      fun _ h => h
  have hU' : IsOpen ((𝔢) ⁻¹' U) := hU.preimage (𝔢).continuous
  refine LocallyLipschitzOn.exists_lipschitzOnWith_of_compact D.isCompact_boundary
    fun ζ hζ => ?_
  have hζU : ζ ∈ (𝔢) ⁻¹' U := hsub ((mem_domainBoundary_euclideanSpaceEquiv D).2 hζ)
  obtain ⟨K, t, ht, hK⟩ := (hg.contDiffAt (hU'.mem_nhds hζU)).exists_lipschitzOnWith
  exact ⟨K, t, mem_nhdsWithin_of_mem_nhds ht, hK⟩

/-- From `½ a + ½ b = a` to `b = a`. -/
theorem eq_of_half_smul_add_half_smul_eq {V : Type*} [AddCommGroup V] [Module ℝ V] {a b : V}
    (h : (2 : ℝ)⁻¹ • a + (2 : ℝ)⁻¹ • b = a) : b = a := by
  have h2 := congrArg (fun x => (2 : ℝ) • x) h
  simp only [smul_add, smul_smul, mul_inv_cancel₀ (two_ne_zero' ℝ), one_smul, two_smul] at h2
  exact add_left_cancel h2

/-- **The Hilbert transform of the boundary values of a monogenic function in `Ω⁺` is the
identity**: for `f` of class `C¹` near `closure Ω⁺` and monogenic in `Ω⁺`, `H[f] = f` on `∂Ω`
(Cauchy's formula `C[f] = f` in `Ω⁺` and the Plemelj–Sokhotzki formula from inside). -/
theorem hypersurfaceHilbert_of_monogenic_inner (hn : 2 ≤ n + 1)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U) (hsub : closure (domainInner D) ⊆ U)
    (hf : CliffordContDiffOn 1 f U) (hD : EqOn (smoothDirac f) 0 (domainInner D))
    {ξ : EuclideanSpace ℝ (Fin (n + 1))} (hξ : ξ ∈ D.boundary) :
    hypersurfaceHilbert D (fun ζ => f (𝔢 ζ)) ξ = f (𝔢 ξ) := by
  have hbU : domainBoundary D ⊆ U := (domainBoundary_subset_closure_domainInner D).trans hsub
  obtain ⟨L, hL⟩ := mem_lipschitzSubmodule_of_cliffordContDiffOn hU hbU hf
  have hξb : 𝔢 ξ ∈ domainBoundary D := (mem_domainBoundary_euclideanSpaceEquiv D).2 hξ
  have : (𝓝[domainInner D] (𝔢 ξ)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.1 (domainBoundary_subset_closure_domainInner D hξb)
  have h1 := tendsto_hypersurfaceCauchy_domainInner D hn hL hξ
  have h2 : Tendsto (cliffordCoordinates (hypersurfaceCauchy D fun ζ => f (𝔢 ζ)))
      (𝓝[domainInner D] (𝔢 ξ)) (𝓝 (𝔈 (f (𝔢 ξ)))) := by
    have hc : ContinuousAt (cliffordCoordinates f) (𝔢 ξ) :=
      ((show ContDiffOn ℝ 1 (cliffordCoordinates f) U from hf).continuousOn).continuousAt
        (hU.mem_nhds (hbU hξb))
    refine (hc.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    rw [cliffordCoordinates_apply, cliffordCoordinates_apply,
      hypersurfaceCauchy_of_mem_domainInner D hy hU hsub hf hD]
  exact eq_of_half_smul_add_half_smul_eq ((𝔈).injective (tendsto_nhds_unique h1 h2))

/-- **The Hilbert transform of the boundary values of a monogenic function in `Ω⁻` vanishing at
infinity is minus the identity**: `H[f] = −f` on `∂Ω` (the exterior Cauchy formula `C[f] = −f` in
`Ω⁻` and the Plemelj–Sokhotzki formula from outside). -/
theorem hypersurfaceHilbert_of_monogenic_outer (hn : 2 ≤ n + 1)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U) (hsub : closure (domainOuter D) ⊆ U)
    (hf : CliffordContDiffOn 1 f U) (hD : EqOn (smoothDirac f) 0 (domainOuter D))
    (hlim : Tendsto (cliffordCoordinates f) (cocompact _) (𝓝 0))
    {ξ : EuclideanSpace ℝ (Fin (n + 1))} (hξ : ξ ∈ D.boundary) :
    hypersurfaceHilbert D (fun ζ => f (𝔢 ζ)) ξ = -f (𝔢 ξ) := by
  have hbU : domainBoundary D ⊆ U := (domainBoundary_subset_closure_domainOuter D).trans hsub
  obtain ⟨L, hL⟩ := mem_lipschitzSubmodule_of_cliffordContDiffOn hU hbU hf
  have hξb : 𝔢 ξ ∈ domainBoundary D := (mem_domainBoundary_euclideanSpaceEquiv D).2 hξ
  have : (𝓝[domainOuter D] (𝔢 ξ)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.1 (domainBoundary_subset_closure_domainOuter D hξb)
  have h1 := tendsto_hypersurfaceCauchy_domainOuter D hn hL hξ
  have h2 : Tendsto (cliffordCoordinates (hypersurfaceCauchy D fun ζ => f (𝔢 ζ)))
      (𝓝[domainOuter D] (𝔢 ξ)) (𝓝 (𝔈 (-f (𝔢 ξ)))) := by
    have hc : ContinuousAt (cliffordCoordinates f) (𝔢 ξ) :=
      ((show ContDiffOn ℝ 1 (cliffordCoordinates f) U from hf).continuousOn).continuousAt
        (hU.mem_nhds (hbU hξb))
    rw [map_neg]
    refine (hc.tendsto.neg.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    rw [cliffordCoordinates_apply, cliffordCoordinates_apply,
      hypersurfaceCauchy_of_mem_domainOuter_of_tendsto D hy hU hsub hf hD hlim, map_neg]
  have h := (𝔈).injective (tendsto_nhds_unique h1 h2)
  have h' : (2 : ℝ)⁻¹ • (-f (𝔢 ξ)) + (2 : ℝ)⁻¹ • hypersurfaceHilbert D (fun ζ => f (𝔢 ζ)) ξ =
      -f (𝔢 ξ) := by rw [smul_neg]; exact h
  exact eq_of_half_smul_add_half_smul_eq h'

/-! ### The Cauchy kernels `ζ ↦ E(ζ − x) a` -/

/-- **The dense class** [BDeS08, §5]: the Cauchy kernel `ζ ↦ E(ζ − x) a` with pole `x` and
constant `a`. -/
def cauchyGenerator (x : EuclideanPoint (n + 1)) (a : EuclideanCliffordAlgebra (n + 1)) :
    EuclideanSpace ℝ (Fin (n + 1)) → EuclideanCliffordAlgebra (n + 1) :=
  fun ζ => fundamentalSolution (n + 1) (𝔢 ζ - x) * a

/-- `y ↦ E(y − x) a` through the Cauchy kernel. -/
theorem fundamentalSolution_sub_mul_eq (x y : EuclideanPoint (n + 1))
    (a : EuclideanCliffordAlgebra (n + 1)) :
    fundamentalSolution (n + 1) (y - x) * a =
      cauchyKernel (n + 1) (y - x) * ((-((sphereMeasure (n + 1)).real univ)⁻¹) • a) := by
  rw [fundamentalSolution, smul_mul_assoc, mul_smul_comm]

/-- `y ↦ E(y − x) a` is of class `C¹` off `x`. -/
theorem cliffordContDiffOn_fundamentalSolution_sub_mul (x : EuclideanPoint (n + 1))
    (a : EuclideanCliffordAlgebra (n + 1)) :
    CliffordContDiffOn 1 (fun y => fundamentalSolution (n + 1) (y - x) * a) {x}ᶜ := by
  simp only [fundamentalSolution_sub_mul_eq]
  exact cliffordContDiffOn_cauchyKernel_sub_mul x _

/-- `y ↦ E(y − x) a` is left monogenic off `x`. -/
theorem smoothDirac_fundamentalSolution_sub_mul (x : EuclideanPoint (n + 1))
    (a : EuclideanCliffordAlgebra (n + 1)) :
    EqOn (smoothDirac fun y => fundamentalSolution (n + 1) (y - x) * a) 0 {x}ᶜ := by
  simp only [fundamentalSolution_sub_mul_eq]
  exact smoothDirac_cauchyKernel_sub_mul x _

/-- `y ↦ E(y − x) a` vanishes at infinity (`n + 1 ≥ 2`). -/
theorem tendsto_fundamentalSolution_sub_mul_cocompact (hn : 2 ≤ n + 1)
    (x : EuclideanPoint (n + 1)) (a : EuclideanCliffordAlgebra (n + 1)) :
    Tendsto (cliffordCoordinates fun y => fundamentalSolution (n + 1) (y - x) * a)
      (cocompact _) (𝓝 0) := by
  have h1 := (tendsto_cliffordCoordinates_fundamentalSolution_cocompact hn).comp
    (Homeomorph.subRight x).isClosedEmbedding.tendsto_cocompact
  have h2 := (((𝕄).flip (𝔈 a)).continuous.tendsto 0).comp h1
  rw [map_zero] at h2
  refine h2.congr fun y => ?_
  simp [cliffordCoordinates_apply, cliffordMulCoord_apply]

/-- **`H[E(· − x) a] = E(· − x) a` for a pole `x ∈ Ω⁻`.** -/
theorem hypersurfaceHilbert_cauchyGenerator_of_mem_domainOuter (hn : 2 ≤ n + 1)
    {x : EuclideanPoint (n + 1)} (hx : x ∈ domainOuter D) (a : EuclideanCliffordAlgebra (n + 1))
    {ξ : EuclideanSpace ℝ (Fin (n + 1))} (hξ : ξ ∈ D.boundary) :
    hypersurfaceHilbert D (cauchyGenerator x a) ξ = cauchyGenerator x a ξ :=
  hypersurfaceHilbert_of_monogenic_inner (f := fun y => fundamentalSolution (n + 1) (y - x) * a)
    hn isOpen_compl_singleton
    (fun y hy (h : y = x) => notMem_closure_domainInner_of_mem_domainOuter D hx (h ▸ hy))
    (cliffordContDiffOn_fundamentalSolution_sub_mul x a)
    (fun y hy => smoothDirac_fundamentalSolution_sub_mul x a fun (h : y = x) =>
      notMem_closure_domainInner_of_mem_domainOuter D hx (h ▸ subset_closure hy)) hξ

/-- **`H[E(· − x) a] = −E(· − x) a` for a pole `x ∈ Ω⁺`.** -/
theorem hypersurfaceHilbert_cauchyGenerator_of_mem_domainInner (hn : 2 ≤ n + 1)
    {x : EuclideanPoint (n + 1)} (hx : x ∈ domainInner D) (a : EuclideanCliffordAlgebra (n + 1))
    {ξ : EuclideanSpace ℝ (Fin (n + 1))} (hξ : ξ ∈ D.boundary) :
    hypersurfaceHilbert D (cauchyGenerator x a) ξ = -cauchyGenerator x a ξ :=
  hypersurfaceHilbert_of_monogenic_outer (f := fun y => fundamentalSolution (n + 1) (y - x) * a)
    hn isOpen_compl_singleton
    (fun y hy (h : y = x) => notMem_closure_domainOuter_of_mem_domainInner D hx (h ▸ hy))
    (cliffordContDiffOn_fundamentalSolution_sub_mul x a)
    (fun y hy => smoothDirac_fundamentalSolution_sub_mul x a fun (h : y = x) =>
      notMem_closure_domainOuter_of_mem_domainInner D hx (h ▸ subset_closure hy))
    (tendsto_fundamentalSolution_sub_mul_cocompact hn x a) hξ

/-- The Cauchy kernel with pole off the boundary is a Lipschitz density. -/
theorem cauchyGenerator_mem_lipschitzSubmodule {x : EuclideanPoint (n + 1)}
    (hx : x ∉ domainBoundary D) (a : EuclideanCliffordAlgebra (n + 1)) :
    cauchyGenerator x a ∈ lipschitzSubmodule D :=
  mem_lipschitzSubmodule_of_cliffordContDiffOn
    (f := fun y => fundamentalSolution (n + 1) (y - x) * a) isOpen_compl_singleton
    (fun y hy (h : y = x) => hx (h ▸ hy)) (cliffordContDiffOn_fundamentalSolution_sub_mul x a)

end MonogenicBoundary

/-! ## The dense class -/

section DenseClass

variable {n : ℕ} (D : SmoothDomain (n + 1))

local notation "𝕄" => cliffordMulCoord (n + 1)
local notation "𝔈" => euclideanCliffordCoordinateEquiv (n + 1)
local notation "𝔢" => euclideanSpaceEquiv (n + 1)
local notation "κ" => cliffordEuclideanCoord (n + 1)
local notation "𝔠" => cliffordCoordinatesEuclideanEquiv (n + 1)
local notation "𝕞" => cliffordMulE2 (n + 1)

/-- The span of the Cauchy kernels `E(· − x) a` with poles `x ∈ Ω⁻`. -/
def cauchyClassOuter : Submodule ℝ (EuclideanSpace ℝ (Fin (n + 1)) →
    EuclideanCliffordAlgebra (n + 1)) :=
  Submodule.span ℝ {u | ∃ x ∈ domainOuter D, ∃ a, u = cauchyGenerator x a}

/-- The span of the Cauchy kernels `E(· − x) a` with poles `x ∈ Ω⁺`. -/
def cauchyClassInner : Submodule ℝ (EuclideanSpace ℝ (Fin (n + 1)) →
    EuclideanCliffordAlgebra (n + 1)) :=
  Submodule.span ℝ {u | ∃ x ∈ domainInner D, ∃ a, u = cauchyGenerator x a}

/-- **The dense class** `span {E(· − x) a : x ∉ ∂Ω, a ∈ Cl_{0,m}}` [BDeS08, §5]. -/
def cauchyClass : Submodule ℝ (EuclideanSpace ℝ (Fin (n + 1)) →
    EuclideanCliffordAlgebra (n + 1)) :=
  cauchyClassOuter D ⊔ cauchyClassInner D

variable {D}

/-- A point off the boundary is inside or outside. -/
theorem mem_domainInner_or_mem_domainOuter {x : EuclideanPoint (n + 1)}
    (hx : x ∉ domainBoundary D) : x ∈ domainInner D ∨ x ∈ domainOuter D := by
  rcases lt_trichotomy (D.ρ ((𝔢).symm x)) 0 with h | h | h
  · exact Or.inl h
  · exact absurd h hx
  · exact Or.inr h

/-- Every Cauchy kernel with pole off the boundary is in the dense class. -/
theorem cauchyGenerator_mem_cauchyClass {x : EuclideanPoint (n + 1)} (hx : x ∉ domainBoundary D)
    (a : EuclideanCliffordAlgebra (n + 1)) : cauchyGenerator x a ∈ cauchyClass D := by
  rcases mem_domainInner_or_mem_domainOuter hx with h | h
  · exact Submodule.mem_sup_right (Submodule.subset_span ⟨x, h, a, rfl⟩)
  · exact Submodule.mem_sup_left (Submodule.subset_span ⟨x, h, a, rfl⟩)

/-- Poles in `Ω⁻` give Lipschitz densities. -/
theorem cauchyClassOuter_le_lipschitzSubmodule : cauchyClassOuter D ≤ lipschitzSubmodule D :=
  Submodule.span_le.2 fun _ ⟨_, hx, a, h⟩ =>
    h ▸ cauchyGenerator_mem_lipschitzSubmodule (notMem_domainBoundary_of_mem_domainOuter D hx) a

/-- Poles in `Ω⁺` give Lipschitz densities. -/
theorem cauchyClassInner_le_lipschitzSubmodule : cauchyClassInner D ≤ lipschitzSubmodule D :=
  Submodule.span_le.2 fun _ ⟨_, hx, a, h⟩ =>
    h ▸ cauchyGenerator_mem_lipschitzSubmodule (notMem_domainBoundary_of_mem_domainInner D hx) a

/-- The dense class consists of Lipschitz densities. -/
theorem cauchyClass_le_lipschitzSubmodule : cauchyClass D ≤ lipschitzSubmodule D :=
  sup_le cauchyClassOuter_le_lipschitzSubmodule cauchyClassInner_le_lipschitzSubmodule

/-- **`H u = u` on the span of the kernels with poles in `Ω⁻`.** -/
theorem hypersurfaceHilbert_of_mem_cauchyClassOuter (hn : 2 ≤ n + 1)
    {u : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanCliffordAlgebra (n + 1)}
    (hu : u ∈ cauchyClassOuter D) : ∀ ξ ∈ D.boundary, hypersurfaceHilbert D u ξ = u ξ := by
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨x, hx, a, rfl⟩ := hu
    exact fun ξ hξ => hypersurfaceHilbert_cauchyGenerator_of_mem_domainOuter hn hx a hξ
  | zero =>
    intro ξ _
    simp [hypersurfaceHilbert]
  | add u v hu hv ihu ihv =>
    intro ξ hξ
    exact (hypersurfaceHilbert_add hn (cauchyClassOuter_le_lipschitzSubmodule hu)
      (cauchyClassOuter_le_lipschitzSubmodule hv) hξ).trans (by rw [ihu ξ hξ, ihv ξ hξ]; rfl)
  | smul c u hu ihu =>
    intro ξ hξ
    exact (hypersurfaceHilbert_smul c u ξ).trans (by rw [ihu ξ hξ]; rfl)

/-- **`H u = −u` on the span of the kernels with poles in `Ω⁺`.** -/
theorem hypersurfaceHilbert_of_mem_cauchyClassInner (hn : 2 ≤ n + 1)
    {u : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanCliffordAlgebra (n + 1)}
    (hu : u ∈ cauchyClassInner D) : ∀ ξ ∈ D.boundary, hypersurfaceHilbert D u ξ = -u ξ := by
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨x, hx, a, rfl⟩ := hu
    exact fun ξ hξ => hypersurfaceHilbert_cauchyGenerator_of_mem_domainInner hn hx a hξ
  | zero =>
    intro ξ _
    simp [hypersurfaceHilbert]
  | add u v hu hv ihu ihv =>
    intro ξ hξ
    exact (hypersurfaceHilbert_add hn (cauchyClassInner_le_lipschitzSubmodule hu)
      (cauchyClassInner_le_lipschitzSubmodule hv) hξ).trans
        (by rw [ihu ξ hξ, ihv ξ hξ, Pi.add_apply, neg_add])
  | smul c u hu ihu =>
    intro ξ hξ
    exact (hypersurfaceHilbert_smul c u ξ).trans (by rw [ihu ξ hξ, smul_neg]; rfl)

/-- **The Hilbert transform maps the dense class into itself and is an involution on it**: for
`u = p + q` (poles of `p` in `Ω⁻`, of `q` in `Ω⁺`), `H u = p − q` on `∂Ω`. -/
theorem exists_hypersurfaceHilbert_eq_of_mem_cauchyClass (hn : 2 ≤ n + 1)
    {u : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanCliffordAlgebra (n + 1)}
    (hu : u ∈ cauchyClass D) : ∃ w ∈ cauchyClass D, (∀ ξ ∈ D.boundary,
      hypersurfaceHilbert D u ξ = w ξ) ∧ ∀ ξ ∈ D.boundary, hypersurfaceHilbert D w ξ = u ξ := by
  obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.1 hu
  have hpl := cauchyClassOuter_le_lipschitzSubmodule hp
  have hql := cauchyClassInner_le_lipschitzSubmodule hq
  refine ⟨p - q, Submodule.sub_mem _ (Submodule.mem_sup_left hp) (Submodule.mem_sup_right hq),
    fun ξ hξ => ?_, fun ξ hξ => ?_⟩
  · rw [show p + q = fun ζ => p ζ + q ζ from rfl, hypersurfaceHilbert_add hn hpl hql hξ,
      hypersurfaceHilbert_of_mem_cauchyClassOuter hn hp ξ hξ,
      hypersurfaceHilbert_of_mem_cauchyClassInner hn hq ξ hξ, Pi.sub_apply, sub_eq_add_neg]
  · rw [show p - q = fun ζ => p ζ - q ζ from rfl, hypersurfaceHilbert_sub hn hpl hql hξ,
      hypersurfaceHilbert_of_mem_cauchyClassOuter hn hp ξ hξ,
      hypersurfaceHilbert_of_mem_cauchyClassInner hn hq ξ hξ, sub_neg_eq_add]
    rfl

variable (D) in
/-- The classes in `L²(∂Ω)` of the dense class, as a linear map. -/
def cauchyClassL2 : cauchyClass D →ₗ[ℝ] HypersurfaceL2 D where
  toFun u := boundaryL2 D u
  map_add' u v := boundaryL2_add (memLp_of_mem_lipschitzSubmodule
    (cauchyClass_le_lipschitzSubmodule u.2)) (memLp_of_mem_lipschitzSubmodule
      (cauchyClass_le_lipschitzSubmodule v.2))
  map_smul' c u := boundaryL2_smul c (memLp_of_mem_lipschitzSubmodule
    (cauchyClass_le_lipschitzSubmodule u.2))

/-- `cauchyClassL2 u` is the class of `u`; true by `rfl`. -/
theorem cauchyClassL2_apply (u : cauchyClass D) : cauchyClassL2 D u = boundaryL2 D u := rfl

/-- The Clifford product in coordinates is associative. -/
theorem cliffordMulE2_assoc (a b c : EuclideanSpace ℝ (Finset (Fin (n + 1)))) :
    𝕞 (𝕞 a b) c = 𝕞 a (𝕞 b c) := by
  obtain ⟨a, rfl⟩ := (κ).surjective a
  obtain ⟨b, rfl⟩ := (κ).surjective b
  obtain ⟨c, rfl⟩ := (κ).surjective c
  simp only [cliffordMulE2_apply, mul_assoc]

/-- `κ(E(z))` is measurable. -/
theorem measurable_cliffordEuclideanCoord_fundamentalSolution :
    Measurable fun z : EuclideanPoint (n + 1) => κ (fundamentalSolution (n + 1) z) :=
  (𝔠).continuous.measurable.comp measurable_cliffordCoordinates_fundamentalSolution

/-- **Orthogonality to the Cauchy kernels with one pole**: if `h ⊥ E(· − x) a` for every `a`,
then `∫ E(ζ − x) h(ζ) dσ(ζ) = 0` (`Ē = −E`, and `⟪(E a)‾ h⟫₀ = ⟪ā, Ē h⟫₀`). -/
theorem integral_fundamentalSolution_mul_eq_zero_of_inner {h : HypersurfaceL2 D}
    {x : EuclideanPoint (n + 1)} (hx : x ∉ domainBoundary D)
    (hh : ∀ a, ⟪boundaryL2 D (cauchyGenerator x a), h⟫_ℝ = 0) :
    Integrable (fun ζ => 𝕞 (κ (fundamentalSolution (n + 1) (𝔢 ζ - x))) (h ζ))
      D.surfaceMeasure ∧
    ∫ ζ, 𝕞 (κ (fundamentalSolution (n + 1) (𝔢 ζ - x))) (h ζ) ∂D.surfaceMeasure = 0 := by
  have hE : ContinuousOn (fun ζ => κ (fundamentalSolution (n + 1) (𝔢 ζ - x))) D.boundary :=
    (𝔠).continuous.comp_continuousOn
      (continuousOn_compl_zero_cliffordCoordinates_fundamentalSolution.comp
        (show Continuous fun ζ : EuclideanSpace ℝ (Fin (n + 1)) => 𝔢 ζ - x by fun_prop).continuousOn
          fun ζ hζ h0 =>
          hx (by rw [← sub_eq_zero.1 h0]; exact (mem_domainBoundary_euclideanSpaceEquiv D).2 hζ))
  obtain ⟨B, hB⟩ := D.isCompact_boundary.exists_bound_of_continuousOn hE
  have hint : Integrable (fun ζ => 𝕞 (κ (fundamentalSolution (n + 1) (𝔢 ζ - x))) (h ζ))
      D.surfaceMeasure := by
    refine Integrable.mono' (((Lp.memLp h).integrable (by norm_num)).norm.const_mul (‖𝕞‖ * B))
      ((𝕞).aestronglyMeasurable_comp₂ (SmoothDomain.aestronglyMeasurable_of_continuousOn hE)
        (Lp.aestronglyMeasurable h)) ?_
    filter_upwards [D.ae_mem_boundary] with ζ hζ
    refine ((𝕞).le_opNorm₂ _ _).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hB ζ hζ) (𝕞).opNorm_nonneg)
      (norm_nonneg _)
  refine ⟨hint, ?_⟩
  have key : ∀ v, ⟪v, ∫ ζ, 𝕞 (κ (fundamentalSolution (n + 1) (𝔢 ζ - x))) (h ζ)
      ∂D.surfaceMeasure⟫_ℝ = 0 := fun v => by
    obtain ⟨a, rfl⟩ := (κ).surjective v
    have hg := memLp_of_mem_lipschitzSubmodule
      (cauchyGenerator_mem_lipschitzSubmodule (D := D) hx a)
    rw [← integral_inner hint, ← neg_eq_zero, ← integral_neg, ← hh a, inner_boundaryL2_left hg]
    refine integral_congr_ae (Eventually.of_forall fun ζ => ?_)
    simp only [cauchyGenerator]
    rw [inner_cliffordEuclideanCoord_mul_left, cliffordConj_fundamentalSolution, map_neg, map_neg]
    simp only [neg_apply, inner_neg_right]
  exact inner_self_eq_zero.1 (key _)

/-- **Orthogonality to the dense class kills the pairings with test functions**: if
`∫ E(ζ − x) h(ζ) dσ(ζ) = 0` for every `x ∉ ∂Ω`, then `∫ φ h dσ = 0` for every smooth `φ` of
compact support: `φ = ∫ (φ D_r)(y) E(· − y) dy` (the representation formula), Fubini on
`ℝ^{n+1} × ∂Ω`, and `vol(∂Ω) = 0`. -/
theorem integral_smul_eq_zero_of_inner_cauchyGenerator {h : HypersurfaceL2 D}
    (hh : ∀ x, x ∉ domainBoundary D → ∀ a, ⟪boundaryL2 D (cauchyGenerator x a), h⟫_ℝ = 0)
    {φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφs : HasCompactSupport φ) :
    ∫ ζ, φ ζ • h ζ ∂D.surfaceMeasure = 0 := by
  -- the test function on `EuclideanPoint (n + 1)`, as a Clifford-valued function
  set φ' : EuclideanPoint (n + 1) → ℝ := fun y => φ ((𝔢).symm y) with hφ'def
  have hφ' : ContDiff ℝ ∞ φ' := hφ.comp (𝔢).symm.contDiff
  have hφ's : HasCompactSupport φ' := hφs.comp_homeomorph (𝔢).symm.toHomeomorph
  set Φ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1) :=
    fun y => φ' y • (1 : EuclideanCliffordAlgebra (n + 1)) with hΦdef
  have hΦcoord : cliffordCoordinates Φ = fun y => φ' y • 𝔈 1 := by
    funext y; rw [hΦdef, cliffordCoordinates_apply, map_smul]
  have hΦc : ContDiff ℝ 1 (cliffordCoordinates Φ) := by
    rw [hΦcoord]; exact (hφ'.of_le (by norm_cast)).smul contDiff_const
  have hΦs : HasCompactSupport Φ := hφ's.mono fun y hy => by
    simp only [Function.mem_support, hΦdef] at hy ⊢
    exact fun h0 => hy (by rw [h0, zero_smul])
  -- its right Dirac derivative
  set Ψ : EuclideanPoint (n + 1) → EuclideanSpace ℝ (Finset (Fin (n + 1))) :=
    fun y => κ (smoothRightDirac Φ y) with hΨdef
  have hΨeq : (fun y => 𝔈 (smoothRightDirac Φ y)) = fun y =>
      ∑ i, 𝕄 (fderiv ℝ (cliffordCoordinates Φ) y (standardBasisVector i))
        (𝔈 (CliffordAlgebra.ι (euclideanQuadraticForm (n + 1)) (standardBasisVector i))) := by
    funext y
    simp only [smoothRightDirac, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← cliffordMulCoord_apply, ← cliffordCoordinates_apply,
      cliffordCoordinates_smoothPartial_apply i Φ y (hΦc.differentiable one_ne_zero y)]
  have hΨc' : Continuous fun y => 𝔈 (smoothRightDirac Φ y) := by
    rw [hΨeq]
    exact continuous_finsetSum _ fun i _ =>
      ((𝕄).continuous.comp ((hΦc.continuous_fderiv one_ne_zero).clm_apply
        continuous_const)).clm_apply continuous_const
  have hΨc : Continuous Ψ := (𝔠).continuous.comp hΨc'
  have hΨ0 : ∀ y, y ∉ tsupport φ' → Ψ y = 0 := fun y hy => by
    have hev : cliffordCoordinates Φ =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hy] with z hz
      rw [hΦcoord]; simp only [hz, Pi.zero_apply, zero_smul]
    have h0 : 𝔈 (smoothRightDirac Φ y) = 0 := by
      rw [congrFun hΨeq y]
      simp only [hev.fderiv_eq]
      simp
    rw [hΨdef]
    dsimp only
    rw [cliffordEuclideanCoord_apply, h0, map_zero]
  -- the representation formula `Φ(x) = ∫ (Φ D_r)(y) E(x − y) dy`
  have hrep : ∀ x, κ (Φ x) = ∫ y, 𝕞 (Ψ y) (κ (fundamentalSolution (n + 1) (x - y))) := by
    intro x
    rw [cliffordEuclideanCoord_apply, ← cliffordCoordinates_apply,
      cliffordCoordinates_eq_integral_smoothRightDirac_mul_fundamentalSolution hΦc.contDiffOn hΦs x,
      ← (𝔠).integral_comp_comm]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    rw [hΨdef]
    dsimp only
    rw [cliffordCoordinates_apply, ← cliffordEuclideanCoord_apply, cliffordMulE2_apply]
  -- bounds and supports
  obtain ⟨CΨ₀, hCΨ₀⟩ := hφ's.isCompact.exists_bound_of_continuousOn hΨc.continuousOn
  set CΨ := max CΨ₀ 0
  have hCΨ0 : 0 ≤ CΨ := le_max_right _ _
  have hCΨ : ∀ y, ‖Ψ y‖ ≤ CΨ := fun y => by
    by_cases hy : y ∈ tsupport φ'
    · exact (hCΨ₀ y hy).trans (le_max_left _ _)
    · rw [hΨ0 y hy, norm_zero]; exact hCΨ0
  obtain ⟨R₁, hR₁⟩ := hφ's.isCompact.isBounded.subset_closedBall 0
  obtain ⟨R₂, hR₂⟩ := (D.isCompact_boundary.image (𝔢).continuous).isBounded.subset_closedBall 0
  set R := R₁ + R₂
  have hyx : ∀ y ∈ tsupport φ', ∀ ζ ∈ D.boundary,
      𝔢 ζ - y ∈ closedBall (0 : EuclideanPoint (n + 1)) R := fun y hy ζ hζ => by
    rw [mem_closedBall_zero_iff]
    have h1 := mem_closedBall_zero_iff.1 (hR₁ hy)
    have h2 := mem_closedBall_zero_iff.1 (hR₂ (mem_image_of_mem _ hζ))
    calc ‖𝔢 ζ - y‖ ≤ ‖𝔢 ζ‖ + ‖y‖ := norm_sub_le _ _
      _ ≤ R := by linarith
  -- the dominating kernel
  set g₀ : EuclideanPoint (n + 1) → ℝ := (closedBall (0 : EuclideanPoint (n + 1)) R).indicator
    fun z => ‖κ (fundamentalSolution (n + 1) z)‖ with hg₀def
  have hg₀i : Integrable g₀ := by
    rw [hg₀def]
    refine IntegrableOn.integrable_indicator ?_ measurableSet_closedBall
    have hK := (locallyIntegrable_cliffordCoordinates_fundamentalSolution
      (n := n + 1)).integrableOn_isCompact (isCompact_closedBall (0 : EuclideanPoint (n + 1)) R)
    refine (hK.norm.const_mul (Real.sqrt (2 ^ (n + 1)))).mono'
      measurable_cliffordEuclideanCoord_fundamentalSolution.norm.aestronglyMeasurable
      (Eventually.of_forall fun z => ?_)
    rw [norm_norm]
    exact norm_cliffordCoordinatesEuclideanEquiv_le _
  have hg₀0 : ∀ z, 0 ≤ g₀ z := fun z => indicator_nonneg (fun _ _ => norm_nonneg _) z
  have hg₀m : Measurable g₀ :=
    (measurable_cliffordEuclideanCoord_fundamentalSolution.norm).indicator measurableSet_closedBall
  -- the integrand on `∂Ω × ℝ^{n+1}`
  obtain ⟨F, hFdef⟩ : ∃ F : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanPoint (n + 1) →
      EuclideanSpace ℝ (Finset (Fin (n + 1))), F = fun p =>
        𝕞 (Ψ p.2) (𝕞 (κ (fundamentalSolution (n + 1) (𝔢 p.1 - p.2))) (h p.1)) := ⟨_, rfl⟩
  have hEm : Measurable fun p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanPoint (n + 1) =>
      κ (fundamentalSolution (n + 1) (𝔢 p.1 - p.2)) :=
    measurable_cliffordEuclideanCoord_fundamentalSolution.comp
      (((𝔢).continuous.measurable.comp measurable_fst).sub measurable_snd)
  have hFm : AEStronglyMeasurable F (D.surfaceMeasure.prod volume) := hFdef ▸
    (𝕞).aestronglyMeasurable_comp₂ (hΨc.comp continuous_snd).aestronglyMeasurable
      ((𝕞).aestronglyMeasurable_comp₂ hEm.aestronglyMeasurable
        (Lp.aestronglyMeasurable h).comp_fst)
  obtain ⟨c, hc⟩ : ∃ c, c = ‖𝕞‖ * CΨ * ‖𝕞‖ := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := hc ▸ mul_nonneg (mul_nonneg (𝕞).opNorm_nonneg hCΨ0) (𝕞).opNorm_nonneg
  have hFb : ∀ ζ ∈ D.boundary, ∀ y, ‖F (ζ, y)‖ ≤ c * (‖h ζ‖ * g₀ (𝔢 ζ - y)) := by
    intro ζ hζ y
    by_cases hy : y ∈ tsupport φ'
    · have hg : g₀ (𝔢 ζ - y) = ‖κ (fundamentalSolution (n + 1) (𝔢 ζ - y))‖ := by
        rw [hg₀def, indicator_of_mem (hyx y hy ζ hζ)]
      rw [hg, hFdef]
      refine ((𝕞).le_opNorm₂ _ _).trans ?_
      calc ‖𝕞‖ * ‖Ψ y‖ * ‖𝕞 (κ (fundamentalSolution (n + 1) (𝔢 ζ - y))) (h ζ)‖
          ≤ ‖𝕞‖ * CΨ * (‖𝕞‖ * ‖κ (fundamentalSolution (n + 1) (𝔢 ζ - y))‖ * ‖h ζ‖) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hCΨ y) (𝕞).opNorm_nonneg)
              ((𝕞).le_opNorm₂ _ _) (norm_nonneg _)
              (mul_nonneg (𝕞).opNorm_nonneg hCΨ0)
        _ = c * (‖h ζ‖ * ‖κ (fundamentalSolution (n + 1) (𝔢 ζ - y))‖) := by rw [hc]; ring
    · rw [hFdef]
      dsimp only
      rw [hΨ0 y hy, map_zero, zero_apply, norm_zero]
      exact mul_nonneg hc0 (mul_nonneg (norm_nonneg _) (hg₀0 _))
  have hdom : Integrable (fun p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanPoint (n + 1) =>
      c * (‖h p.1‖ * g₀ (𝔢 p.1 - p.2))) (D.surfaceMeasure.prod volume) := by
    have hm : AEStronglyMeasurable (fun p : EuclideanSpace ℝ (Fin (n + 1)) ×
        EuclideanPoint (n + 1) => c * (‖h p.1‖ * g₀ (𝔢 p.1 - p.2)))
        (D.surfaceMeasure.prod volume) :=
      (((Lp.aestronglyMeasurable h).norm.comp_fst).mul
        (hg₀m.comp (((𝔢).continuous.measurable.comp measurable_fst).sub
          measurable_snd)).aestronglyMeasurable).const_mul c
    refine (integrable_prod_iff hm).2 ⟨Eventually.of_forall fun ζ => ?_, ?_⟩
    · exact ((hg₀i.comp_sub_left (𝔢 ζ)).const_mul ‖h ζ‖).const_mul c
    · refine ((((Lp.memLp h).integrable (by norm_num)).norm.const_mul
        (c * ∫ z, g₀ z)).congr (Eventually.of_forall fun ζ => ?_))
      dsimp only
      rw [show (fun y => ‖c * (‖h ζ‖ * g₀ (𝔢 ζ - y))‖) = fun y => c * ‖h ζ‖ * g₀ (𝔢 ζ - y) from
        funext fun y => by
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hc0 (mul_nonneg (norm_nonneg _)
            (hg₀0 _))), mul_assoc],
        integral_const_mul, integral_sub_left_eq_self g₀ volume (𝔢 ζ)]
      ring
  have hFi : Integrable F (D.surfaceMeasure.prod volume) := by
    refine hdom.mono' hFm ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae D.ae_mem_boundary] with p hp
    have := hFb p.1 hp p.2
    rwa [Prod.mk.eta] at this
  -- the inner integrals in `y` reproduce `φ h`
  have hyint : ∀ ζ ∈ D.boundary,
      Integrable (fun y => 𝕞 (Ψ y) (κ (fundamentalSolution (n + 1) (𝔢 ζ - y)))) := by
    intro ζ hζ
    refine Integrable.mono' ((hg₀i.comp_sub_left (𝔢 ζ)).const_mul (‖𝕞‖ * CΨ))
      ((𝕞).aestronglyMeasurable_comp₂ hΨc.aestronglyMeasurable
        (measurable_cliffordEuclideanCoord_fundamentalSolution.comp
          (measurable_const.sub measurable_id)).aestronglyMeasurable) ?_
    refine Eventually.of_forall fun y => ?_
    by_cases hy : y ∈ tsupport φ'
    · refine ((𝕞).le_opNorm₂ _ _).trans ?_
      rw [hg₀def, indicator_of_mem (hyx y hy ζ hζ)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hCΨ y) (𝕞).opNorm_nonneg)
        (norm_nonneg _)
    · rw [hΨ0 y hy, map_zero, zero_apply, norm_zero]
      exact mul_nonneg (mul_nonneg (𝕞).opNorm_nonneg hCΨ0) (hg₀0 _)
  have hleft : ∫ ζ, φ ζ • h ζ ∂D.surfaceMeasure =
      ∫ ζ, ∫ y, F (ζ, y) ∂volume ∂D.surfaceMeasure := by
    refine integral_congr_ae (D.ae_mem_boundary.mono fun ζ hζ => ?_)
    dsimp only
    have hφζ : φ ζ • h ζ = 𝕞 (κ (Φ (𝔢 ζ))) (h ζ) := by
      obtain ⟨b, hb⟩ := (κ).surjective (h ζ)
      rw [← hb, hΦdef]
      dsimp only
      rw [hφ'def]
      dsimp only
      rw [ContinuousLinearEquiv.symm_apply_apply, map_smul, map_smul,
        smul_apply, cliffordMulE2_apply, one_mul]
    have hcomm := ((𝕞).flip (h ζ)).integral_comp_comm (hyint ζ hζ)
    simp only [ContinuousLinearMap.flip_apply] at hcomm
    rw [hφζ, hrep, ← hcomm]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    rw [hFdef]
    dsimp only
    rw [cliffordMulE2_assoc]
  -- the inner integrals in `ζ` vanish off the boundary
  have hvol : ∀ᵐ y ∂(volume : Measure (EuclideanPoint (n + 1))), y ∉ domainBoundary D := by
    have h0 : volume (domainBoundary D) = 0 := by
      show volume ((𝔢).symm ⁻¹' D.boundary) = 0
      rw [(measurePreserving_euclideanSpaceEquiv_symm (n := n + 1)).measure_preimage
        D.isClosed_boundary.measurableSet.nullMeasurableSet, D.volume_boundary]
    exact measure_eq_zero_iff_ae_notMem.1 h0
  have hFi' : Integrable (Function.uncurry fun ζ y => F (ζ, y)) (D.surfaceMeasure.prod volume) :=
    hFi
  rw [hleft, integral_integral_swap hFi']
  refine integral_eq_zero_of_ae (hvol.mono fun y hy => ?_)
  obtain ⟨hint, hzero⟩ := integral_fundamentalSolution_mul_eq_zero_of_inner hy (hh y hy)
  rw [Pi.zero_apply, hFdef]
  dsimp only
  rw [(𝕞 (Ψ y)).integral_comp_comm hint, hzero, map_zero]

variable (D) in
/-- **The dense class is dense in `L²(∂Ω)`** [BDeS08, §5]: a function orthogonal to every
`E(· − x) a`, `x ∉ ∂Ω`, has vanishing pairings with all test functions
(`integral_smul_eq_zero_of_inner_cauchyGenerator`), hence vanishes. -/
theorem denseRange_cauchyClassL2 : DenseRange (cauchyClassL2 D) := by
  have hK : (LinearMap.range (cauchyClassL2 D))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro h hh
    have hgen : ∀ x, x ∉ domainBoundary D → ∀ a,
        ⟪boundaryL2 D (cauchyGenerator x a), h⟫_ℝ = 0 := fun x hx a =>
      Submodule.inner_right_of_mem_orthogonal (LinearMap.mem_range_self (cauchyClassL2 D)
        ⟨_, cauchyGenerator_mem_cauchyClass hx a⟩) hh
    have hae : ∀ᵐ ζ ∂D.surfaceMeasure, h ζ = 0 :=
      ae_eq_zero_of_integral_contDiff_smul_eq_zero
        ((Lp.memLp h).integrable (by norm_num)).locallyIntegrable
        fun φ hφ hφs => integral_smul_eq_zero_of_inner_cauchyGenerator hgen hφ hφs
    refine Lp.ext ?_
    filter_upwards [hae, Lp.coeFn_zero (EuclideanSpace ℝ (Finset (Fin (n + 1)))) 2
      D.surfaceMeasure] with ζ h1 h2
    rw [h1, h2]
    rfl
  have h := Submodule.topologicalClosure_eq_top_iff.2 hK
  rw [← Submodule.dense_iff_topologicalClosure_eq_top, LinearMap.coe_range] at h
  exact h

/-- A vector orthogonal to the dense class vanishes. -/
theorem eq_zero_of_forall_inner_cauchyClassL2 {f : HypersurfaceL2 D}
    (hf : ∀ u, ⟪cauchyClassL2 D u, f⟫_ℝ = 0) : f = 0 := by
  have h : ∀ g, ⟪g, f⟫_ℝ = 0 := fun g =>
    (denseRange_cauchyClassL2 D).induction_on g (isClosed_eq (continuous_id.inner continuous_const)
      continuous_const) hf
  exact inner_self_eq_zero.1 (h f)

end DenseClass

/-! ## The Hilbert transform on `L²(∂Ω)` -/

section HilbertL2

variable {n : ℕ} (D : SmoothDomain (n + 1))

local notation "𝔈" => euclideanCliffordCoordinateEquiv (n + 1)
local notation "𝔢" => euclideanSpaceEquiv (n + 1)

/-- `t² ≤ s² + 2 a s t` implies `t ≤ (a + √(a² + 1)) s` for nonnegative `a`, `s`, `t`. -/
theorem le_mul_of_sq_le_sq_add {a s t : ℝ} (hs : 0 ≤ s)
    (h : t ^ 2 ≤ s ^ 2 + 2 * a * s * t) : t ≤ (a + Real.sqrt (a ^ 2 + 1)) * s := by
  set r := Real.sqrt (a ^ 2 + 1)
  have hr : r ^ 2 = a ^ 2 + 1 := Real.sq_sqrt (by positivity)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have har : a ≤ r := Real.le_sqrt_of_sq_le (by linarith)
  by_contra hlt
  replace hlt := not_le.1 hlt
  have h1 : 0 < t - (a + r) * s := by linarith
  have h2 : 0 < t - (a - r) * s := by nlinarith
  nlinarith [mul_pos h1 h2]

variable {D}

/-- The principal-value Hilbert transform on the dense class, as a linear map into `L²(∂Ω)`. -/
def hypersurfaceHilbertClassL2 (hn : 2 ≤ n + 1) : cauchyClass D →ₗ[ℝ] HypersurfaceL2 D where
  toFun u := boundaryL2 D (hypersurfaceHilbert D u.1)
  map_add' u v := by
    have hu := cauchyClass_le_lipschitzSubmodule u.2
    have hv := cauchyClass_le_lipschitzSubmodule v.2
    rw [← boundaryL2_add (memLp_hypersurfaceHilbert hn hu) (memLp_hypersurfaceHilbert hn hv)]
    exact boundaryL2_congr fun ξ hξ => hypersurfaceHilbert_add hn hu hv hξ
  map_smul' c u := by
    have hu := cauchyClass_le_lipschitzSubmodule u.2
    rw [RingHom.id_apply, ← boundaryL2_smul c (memLp_hypersurfaceHilbert hn hu)]
    exact congrArg (boundaryL2 D) (funext fun ξ => hypersurfaceHilbert_smul c u.1 ξ)

/-- `hypersurfaceHilbertClassL2 u` is the class of `H[u]`; true by `rfl`. -/
theorem hypersurfaceHilbertClassL2_apply (hn : 2 ≤ n + 1) (u : cauchyClass D) :
    hypersurfaceHilbertClassL2 hn u = boundaryL2 D (hypersurfaceHilbert D u.1) := rfl

/-- **The `L²` estimate on the dense class** [BDeS08, §5]: `‖H u‖² = ‖u‖² − 2⟪u, A H u⟫`, so
`‖H u‖ ≤ (‖A‖ + √(‖A‖² + 1)) ‖u‖`, `A` the Kerzman–Stein operator. -/
theorem norm_hypersurfaceHilbertClassL2_le (hn : 2 ≤ n + 1) (u : cauchyClass D) :
    ‖hypersurfaceHilbertClassL2 hn u‖ ≤
      (‖kerzmanSteinOp D hn‖ + Real.sqrt (‖kerzmanSteinOp D hn‖ ^ 2 + 1)) *
        ‖cauchyClassL2 D u‖ := by
  have hu := cauchyClass_le_lipschitzSubmodule u.2
  obtain ⟨w, hw, hHu, hHw⟩ := exists_hypersurfaceHilbert_eq_of_mem_cauchyClass hn u.2
  have hwl := cauchyClass_le_lipschitzSubmodule hw
  have e1 : boundaryL2 D (hypersurfaceHilbert D u) = boundaryL2 D w := boundaryL2_congr hHu
  have e2 : boundaryL2 D (hypersurfaceHilbert D w) = boundaryL2 D u := boundaryL2_congr hHw
  set A := kerzmanSteinOp D hn
  rw [hypersurfaceHilbertClassL2_apply, cauchyClassL2_apply]
  set s := ‖boundaryL2 D (u : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanCliffordAlgebra (n + 1))‖
  set t := ‖boundaryL2 D (hypersurfaceHilbert D u)‖
  have hid : t ^ 2 = s ^ 2 - 2 * ⟪boundaryL2 D (u : EuclideanSpace ℝ (Fin (n + 1)) →
      EuclideanCliffordAlgebra (n + 1)), A (boundaryL2 D (hypersurfaceHilbert D u))⟫_ℝ := by
    have h := inner_boundaryL2_hypersurfaceHilbert hn hu hwl
    rw [normalMul_boundaryL2_hypersurfaceHilbert_normal D hn hwl, e2, ← e1,
      inner_sub_right, inner_smul_right] at h
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, h]
  have hle : t ^ 2 ≤ s ^ 2 + 2 * ‖A‖ * s * t := by
    rw [hid]
    have hb := (abs_real_inner_le_norm (boundaryL2 D (u : EuclideanSpace ℝ (Fin (n + 1)) →
      EuclideanCliffordAlgebra (n + 1))) (A (boundaryL2 D (hypersurfaceHilbert D u)))).trans
      (mul_le_mul_of_nonneg_left (A.le_opNorm _) (norm_nonneg _))
    have := neg_abs_le ⟪boundaryL2 D (u : EuclideanSpace ℝ (Fin (n + 1)) →
      EuclideanCliffordAlgebra (n + 1)), A (boundaryL2 D (hypersurfaceHilbert D u))⟫_ℝ
    nlinarith
  exact le_mul_of_sq_le_sq_add (norm_nonneg _) hle

/-- The constant `‖A‖ + √(‖A‖² + 1)` of the `L²` estimate. -/
def hypersurfaceHilbertBound (hn : 2 ≤ n + 1) : ℝ :=
  ‖kerzmanSteinOp D hn‖ + Real.sqrt (‖kerzmanSteinOp D hn‖ ^ 2 + 1)

variable (D) in
/-- **The Hilbert transform on `L²(∂Ω)`** [BDeS08, Theorem 5.1 (iii)]: the extension by
continuity of the principal-value transform from the dense class, bounded by
`‖A‖ + √(‖A‖² + 1)`; it is the principal value on every Lipschitz density
(`hypersurfaceHilbertL2_boundaryL2`). -/
def hypersurfaceHilbertL2 (hn : 2 ≤ n + 1) : HypersurfaceL2 D →L[ℝ] HypersurfaceL2 D :=
  (hypersurfaceHilbertClassL2 hn).extendOfNorm (cauchyClassL2 D)

/-- The extension agrees with the principal value on the dense class. -/
theorem hypersurfaceHilbertL2_cauchyClassL2 (hn : 2 ≤ n + 1) (u : cauchyClass D) :
    hypersurfaceHilbertL2 D hn (cauchyClassL2 D u) = hypersurfaceHilbertClassL2 hn u :=
  LinearMap.extendOfNorm_eq (denseRange_cauchyClassL2 D)
    ⟨_, norm_hypersurfaceHilbertClassL2_le hn⟩ u

/-- **The Hilbert transform is bounded**: `‖H f‖ ≤ (‖A‖ + √(‖A‖² + 1)) ‖f‖`. -/
theorem norm_hypersurfaceHilbertL2_apply_le (hn : 2 ≤ n + 1) (f : HypersurfaceL2 D) :
    ‖hypersurfaceHilbertL2 D hn f‖ ≤ hypersurfaceHilbertBound (D := D) hn * ‖f‖ :=
  LinearMap.norm_extendOfNorm_apply_le (denseRange_cauchyClassL2 D) _
    (norm_hypersurfaceHilbertClassL2_le hn) f

/-- **`H² = 1`** on `L²(∂Ω)` [BDeS08, Theorem 5.1 (iv)]. -/
theorem hypersurfaceHilbertL2_hypersurfaceHilbertL2 (hn : 2 ≤ n + 1) (f : HypersurfaceL2 D) :
    hypersurfaceHilbertL2 D hn (hypersurfaceHilbertL2 D hn f) = f := by
  have h := (denseRange_cauchyClassL2 D).equalizer
    ((hypersurfaceHilbertL2 D hn).continuous.comp (hypersurfaceHilbertL2 D hn).continuous)
    continuous_id (g := fun f => hypersurfaceHilbertL2 D hn (hypersurfaceHilbertL2 D hn f))
    (funext fun u => ?_)
  · exact congrFun h f
  obtain ⟨w, hw, hHu, hHw⟩ := exists_hypersurfaceHilbert_eq_of_mem_cauchyClass hn u.2
  simp only [Function.comp_apply, id]
  rw [hypersurfaceHilbertL2_cauchyClassL2, hypersurfaceHilbertClassL2_apply,
    boundaryL2_congr hHu, show boundaryL2 D w = cauchyClassL2 D ⟨w, hw⟩ from rfl,
    hypersurfaceHilbertL2_cauchyClassL2, hypersurfaceHilbertClassL2_apply,
    cauchyClassL2_apply]
  exact boundaryL2_congr hHw

/-- `ν H ν w` reproduces `H w` through the adjoint: for Lipschitz `w`,
`ν [H w] = −H*(ν w)` in `L²(∂Ω)`, by the adjoint identity tested on the dense class. -/
theorem normalMul_boundaryL2_hypersurfaceHilbert_eq (hn : 2 ≤ n + 1)
    {w : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanCliffordAlgebra (n + 1)}
    (hw : w ∈ lipschitzSubmodule D) :
    normalMul D (boundaryL2 D (hypersurfaceHilbert D w)) =
      -ContinuousLinearMap.adjoint (hypersurfaceHilbertL2 D hn)
        (normalMul D (boundaryL2 D w)) := by
  have hνw := normal_mul_mem_lipschitzSubmodule hw
  have hwm := memLp_of_mem_lipschitzSubmodule hw
  rw [← sub_eq_zero, sub_neg_eq_add]
  refine eq_zero_of_forall_inner_cauchyClassL2 fun u => ?_
  have hu := cauchyClass_le_lipschitzSubmodule u.2
  rw [inner_add_right, ContinuousLinearMap.adjoint_inner_right,
    hypersurfaceHilbertL2_cauchyClassL2, hypersurfaceHilbertClassL2_apply,
    normalMul_boundaryL2 hwm, inner_boundaryL2_hypersurfaceHilbert hn hu hνw, cauchyClassL2_apply]
  have hνν : boundaryL2 D (hypersurfaceHilbert D fun ξ =>
      cliffordNormal D ξ * (cliffordNormal D ξ * w ξ)) =
      -boundaryL2 D (hypersurfaceHilbert D w) := by
    rw [← neg_one_smul ℝ (boundaryL2 D (hypersurfaceHilbert D w)),
      ← boundaryL2_smul _ (memLp_hypersurfaceHilbert hn hw)]
    refine boundaryL2_congr fun ξ hξ => ?_
    rw [← hypersurfaceHilbert_smul]
    refine hypersurfaceHilbert_congr (fun ζ hζ => ?_) hξ
    rw [← mul_assoc, cliffordNormal_mul_self D hζ, neg_one_mul, neg_one_smul]
  rw [hνν, map_neg, inner_neg_right, add_neg_cancel]

/-- `ν H* ν [w] = [H w]` for Lipschitz densities `w`. -/
theorem normalMul_adjoint_normalMul_boundaryL2 (hn : 2 ≤ n + 1)
    {w : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanCliffordAlgebra (n + 1)}
    (hw : w ∈ lipschitzSubmodule D) :
    normalMul D (ContinuousLinearMap.adjoint (hypersurfaceHilbertL2 D hn)
      (normalMul D (boundaryL2 D w))) = boundaryL2 D (hypersurfaceHilbert D w) := by
  have h := congrArg (normalMul D) (normalMul_boundaryL2_hypersurfaceHilbert_eq hn hw)
  rw [normalMul_normalMul, map_neg] at h
  exact (neg_inj.1 h).symm

/-- **`H = ν H* ν`** on `L²(∂Ω)`: both extend `[u] ↦ [H u]` from the dense class. -/
theorem hypersurfaceHilbertL2_apply_eq (hn : 2 ≤ n + 1) (f : HypersurfaceL2 D) :
    hypersurfaceHilbertL2 D hn f = normalMul D (ContinuousLinearMap.adjoint
      (hypersurfaceHilbertL2 D hn) (normalMul D f)) := by
  have hc : Continuous fun f => normalMul D (ContinuousLinearMap.adjoint
      (hypersurfaceHilbertL2 D hn) (normalMul D f)) :=
    (normalMul D).continuous.comp ((ContinuousLinearMap.adjoint
      (hypersurfaceHilbertL2 D hn)).continuous.comp (normalMul D).continuous)
  have h := (denseRange_cauchyClassL2 D).equalizer (hypersurfaceHilbertL2 D hn).continuous hc
    (funext fun v => ?_)
  · exact congrFun h f
  simp only [Function.comp_apply]
  rw [hypersurfaceHilbertL2_cauchyClassL2, hypersurfaceHilbertClassL2_apply, cauchyClassL2_apply,
    normalMul_adjoint_normalMul_boundaryL2 hn (cauchyClass_le_lipschitzSubmodule v.2)]

/-- **The Hilbert transform on `L²(∂Ω)` is the principal value on Lipschitz densities**:
`H [u] = [H u]`. -/
theorem hypersurfaceHilbertL2_boundaryL2 (hn : 2 ≤ n + 1)
    {u : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanCliffordAlgebra (n + 1)}
    (hu : u ∈ lipschitzSubmodule D) :
    hypersurfaceHilbertL2 D hn (boundaryL2 D u) = boundaryL2 D (hypersurfaceHilbert D u) := by
  rw [hypersurfaceHilbertL2_apply_eq, normalMul_adjoint_normalMul_boundaryL2 hn hu]

/-- **`H* = ν H ν`** [BDeS08, Theorem 5.1 (v)]. -/
theorem adjoint_hypersurfaceHilbertL2 (hn : 2 ≤ n + 1) :
    ContinuousLinearMap.adjoint (hypersurfaceHilbertL2 D hn) =
      normalMul D ∘L hypersurfaceHilbertL2 D hn ∘L normalMul D := by
  refine ContinuousLinearMap.ext fun f => ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    hypersurfaceHilbertL2_apply_eq, normalMul_normalMul, normalMul_normalMul, map_neg, neg_neg]

variable (D) in
/-- **The Hilbert transform of `L²(∂Ω; Cl_{0,m})` as abstract involution data**
[BDeS08, §5]: `H² = 1`, `ν² = −1`, `ν* = −ν`, `H* = ν H ν`; all of §§5–8 of
`ClassicalAnalysis/Operator/HilbertInvolutionAlgebra.lean` applies. -/
def hypersurfaceHilbertData (hn : 2 ≤ n + 1) :
    ClassicalAnalysis.HilbertInvolutionData (HypersurfaceL2 D) where
  H := hypersurfaceHilbertL2 D hn
  ν := normalMul D
  H_H := hypersurfaceHilbertL2_hypersurfaceHilbertL2 hn
  ν_ν := normalMul_normalMul D
  adjoint_ν := adjoint_normalMul D
  adjoint_H := adjoint_hypersurfaceHilbertL2 hn

/-- **The Kerzman–Stein operator is `½(H − H*)`** [BDeS08, §7]: the Schur operator of the weakly
singular kernel `A(ξ, ζ)` is the abstract `A` of the involution data. -/
theorem kerzmanSteinOp_eq_ks (hn : 2 ≤ n + 1) :
    kerzmanSteinOp D hn = (hypersurfaceHilbertData D hn).ks := by
  have h := (denseRange_cauchyClassL2 D).equalizer (kerzmanSteinOp D hn).continuous
    (hypersurfaceHilbertData D hn).ks.continuous (funext fun u => ?_)
  · exact ContinuousLinearMap.ext (congrFun h)
  have hu := cauchyClass_le_lipschitzSubmodule u.2
  have hνu := normal_mul_mem_lipschitzSubmodule hu
  have hum := memLp_of_mem_lipschitzSubmodule hu
  have hH := memLp_hypersurfaceHilbert hn hu
  have hνH := memLp_normalMulE2 (D := D) (memLp_hypersurfaceHilbert hn hνu)
  simp only [Function.comp_apply]
  rw [ClassicalAnalysis.HilbertInvolutionData.ks_apply,
    ClassicalAnalysis.HilbertInvolutionData.Hstar_apply, cauchyClassL2_apply,
    kerzmanSteinOp_boundaryL2 D hn hu]
  show _ = (1 / 2 : ℝ) • (hypersurfaceHilbertL2 D hn (boundaryL2 D u) -
    normalMul D (hypersurfaceHilbertL2 D hn (normalMul D (boundaryL2 D u))))
  rw [normalMul_boundaryL2 hum, hypersurfaceHilbertL2_boundaryL2 hn hνu,
    hypersurfaceHilbertL2_boundaryL2 hn hu,
    normalMul_boundaryL2 (memLp_hypersurfaceHilbert hn hνu),
    ← boundaryL2_sub hH (hνH.ae_eq (Eventually.of_forall fun ξ => normalMulE2_apply D ξ _)),
    ← boundaryL2_smul _ (by
      exact (hH.sub (hνH.ae_eq (Eventually.of_forall fun ξ => normalMulE2_apply D ξ _))).ae_eq
        (Eventually.of_forall fun ξ => by simp)), one_div]

end HilbertL2

/-! ## The Hardy spaces `H₂^±(∂Ω)` -/

section Hardy

variable {n : ℕ} (D : SmoothDomain (n + 1))

local notation "𝕄" => cliffordMulCoord (n + 1)
local notation "𝔈" => euclideanCliffordCoordinateEquiv (n + 1)
local notation "𝔢" => euclideanSpaceEquiv (n + 1)

/-- **`M∞(Ω⁺)`**: smooth functions on `ℝ^{n+1}`, left monogenic in `Ω⁺` (the paper asks for
`C^∞` on `closure Ω⁺`; global smoothness gives the same boundary values, every such function
extending smoothly from a neighbourhood of `closure Ω⁺`). -/
def monogenicInner : Submodule ℝ (EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)) where
  carrier := {g | CliffordSmooth g ∧ EqOn (smoothDirac g) 0 (domainInner D)}
  zero_mem' := ⟨by
    show ContDiff ℝ ∞ fun x => 𝔈 ((0 : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)) x)
    simp only [Pi.zero_apply, map_zero]
    exact contDiff_const, fun y _ => congrFun (smoothDirac_const (n := n) 0) y⟩
  add_mem' := by
    rintro f g ⟨hf, hfD⟩ ⟨hg, hgD⟩
    refine ⟨by
      show ContDiff ℝ ∞ fun x => 𝔈 ((f + g) x)
      simp only [Pi.add_apply, map_add]
      exact ContDiff.add hf hg, fun y hy => ?_⟩
    rw [show f + g = fun y => f y + g y from rfl,
      smoothDirac_add_apply (ContDiff.differentiable hf (by simp) y)
        (ContDiff.differentiable hg (by simp) y),
      hfD hy, hgD hy, Pi.zero_apply, add_zero]
  smul_mem' := by
    rintro c f ⟨hf, hfD⟩
    refine ⟨by
      show ContDiff ℝ ∞ fun x => 𝔈 ((c • f) x)
      simp only [Pi.smul_apply, map_smul]
      exact ContDiff.const_smul c hf, fun y hy => ?_⟩
    rw [show c • f = fun y => c • f y from rfl,
      smoothDirac_const_smul_apply (ContDiff.differentiable hf (by simp) y), hfD hy, Pi.zero_apply,
      smul_zero]

/-- **`M∞(Ω⁻)`**: smooth functions on `ℝ^{n+1}`, left monogenic in `Ω⁻` and vanishing at
infinity. -/
def monogenicOuter : Submodule ℝ (EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)) where
  carrier := {g | CliffordSmooth g ∧ EqOn (smoothDirac g) 0 (domainOuter D) ∧
    Tendsto (cliffordCoordinates g) (cocompact _) (𝓝 0)}
  zero_mem' := ⟨by
    show ContDiff ℝ ∞ fun x => 𝔈 ((0 : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)) x)
    simp only [Pi.zero_apply, map_zero]
    exact contDiff_const, fun y _ => congrFun (smoothDirac_const (n := n) 0) y,
    tendsto_const_nhds.congr fun y => by simp [cliffordCoordinates]⟩
  add_mem' := by
    rintro f g ⟨hf, hfD, hfl⟩ ⟨hg, hgD, hgl⟩
    refine ⟨by
      show ContDiff ℝ ∞ fun x => 𝔈 ((f + g) x)
      simp only [Pi.add_apply, map_add]
      exact ContDiff.add hf hg, fun y hy => ?_,
      by simpa using (hfl.add hgl).congr fun y => by simp [cliffordCoordinates]⟩
    rw [show f + g = fun y => f y + g y from rfl,
      smoothDirac_add_apply (ContDiff.differentiable hf (by simp) y)
        (ContDiff.differentiable hg (by simp) y),
      hfD hy, hgD hy, Pi.zero_apply, add_zero]
  smul_mem' := by
    rintro c f ⟨hf, hfD, hfl⟩
    refine ⟨by
      show ContDiff ℝ ∞ fun x => 𝔈 ((c • f) x)
      simp only [Pi.smul_apply, map_smul]
      exact ContDiff.const_smul c hf, fun y hy => ?_,
      by simpa using (hfl.const_smul c).congr fun y => by simp [cliffordCoordinates]⟩
    rw [show c • f = fun y => c • f y from rfl,
      smoothDirac_const_smul_apply (ContDiff.differentiable hf (by simp) y), hfD hy, Pi.zero_apply,
      smul_zero]

variable {D}

/-- The boundary values of a smooth function are square integrable. -/
theorem memLp_boundary_of_cliffordSmooth
    {g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} (hg : CliffordSmooth g) :
    MemLp (fun ζ => cliffordEuclideanCoord (n + 1) (g (𝔢 ζ))) 2 D.surfaceMeasure :=
  memLp_of_continuousOn ((hg.continuous.comp (𝔢).continuous).continuousOn)

variable (D) in
/-- The boundary values in `L²(∂Ω)` of a submodule of smooth functions, as a linear map. -/
def boundaryTraceL2 (W : Submodule ℝ (EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)))
    (hW : ∀ g ∈ W, CliffordSmooth g) : W →ₗ[ℝ] HypersurfaceL2 D where
  toFun g := boundaryL2 D fun ζ => g.1 (𝔢 ζ)
  map_add' f g := boundaryL2_add (memLp_boundary_of_cliffordSmooth (hW _ f.2))
    (memLp_boundary_of_cliffordSmooth (hW _ g.2))
  map_smul' c f := boundaryL2_smul c (memLp_boundary_of_cliffordSmooth (hW _ f.2))

variable (D) in
/-- **The Hardy space `H₂⁺(∂Ω)`** [BDeS08, §5]: the closure in `L²(∂Ω)` of the boundary values
of `M∞(Ω⁺)`. -/
def hardyPlusBoundary : Submodule ℝ (HypersurfaceL2 D) :=
  (LinearMap.range (boundaryTraceL2 D (monogenicInner D) fun _ hg => hg.1)).topologicalClosure

variable (D) in
/-- **The Hardy space `H₂⁻(∂Ω)`** [BDeS08, §5]: the closure in `L²(∂Ω)` of the boundary values
of `M∞(Ω⁻)`. -/
def hardyMinusBoundary : Submodule ℝ (HypersurfaceL2 D) :=
  (LinearMap.range (boundaryTraceL2 D (monogenicOuter D) fun _ hg => hg.1)).topologicalClosure

/-- `y ↦ E(y − x) a` is smooth off `x`. -/
theorem contDiffAt_fundamentalSolution_sub_mul {x y : EuclideanPoint (n + 1)} (hy : y ≠ x)
    (a : EuclideanCliffordAlgebra (n + 1)) :
    ContDiffAt ℝ ∞ (cliffordCoordinates fun y => fundamentalSolution (n + 1) (y - x) * a) y := by
  have h : cliffordCoordinates (fun y => fundamentalSolution (n + 1) (y - x) * a) = fun y =>
      ((𝕄).flip (𝔈 ((-((sphereMeasure (n + 1)).real univ)⁻¹) • a)))
        (cliffordCoordinates (cauchyKernel (n + 1)) (y - x)) := by
    funext y
    rw [cliffordCoordinates_apply, fundamentalSolution_sub_mul_eq, ContinuousLinearMap.flip_apply,
      cliffordCoordinates_apply, cliffordMulCoord_apply]
  have hk : ContDiffAt ℝ ∞ (fun z => cliffordCoordinates (cauchyKernel (n + 1)) (z - x)) y :=
    ContDiffAt.comp (g := cliffordCoordinates (cauchyKernel (n + 1))) (f := fun z => z - x) y
      (cliffordSmoothAt_iff.1 (cliffordSmoothAt_cauchyKernel (sub_ne_zero.2 hy)))
      (contDiffAt_id.sub contDiffAt_const)
  rw [h]
  exact ((𝕄).flip _).contDiff.contDiffAt.comp y hk

/-- **A smooth cut-off of the Cauchy kernel**: for a closed set `S` not containing `x`, there is
a smooth `g` equal to `E(· − x) a` on an open neighbourhood `U` of `S` containing the complement
of a compact set. -/
theorem exists_cliffordSmooth_eq_fundamentalSolution_sub_mul {S : Set (EuclideanPoint (n + 1))}
    (hS : IsClosed S) {x : EuclideanPoint (n + 1)} (hx : x ∉ S)
    (a : EuclideanCliffordAlgebra (n + 1)) : ∃ g : EuclideanPoint (n + 1) →
      EuclideanCliffordAlgebra (n + 1), CliffordSmooth g ∧ ∃ U, IsOpen U ∧ S ⊆ U ∧
        (∃ K, IsCompact K ∧ Kᶜ ⊆ U) ∧ x ∉ U ∧
        ∀ y ∈ U, g y = fundamentalSolution (n + 1) (y - x) * a := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hS.isOpen_compl x hx
  let b : ContDiffBump x := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  refine ⟨fun y => (1 - b y) • (fundamentalSolution (n + 1) (y - x) * a), ?_,
    (closedBall x (ε / 2))ᶜ, isClosed_closedBall.isOpen_compl, fun y hy hyb => ?_,
    ⟨closedBall x (ε / 2), isCompact_closedBall x _, subset_rfl⟩,
    fun h => h (mem_closedBall_self (by positivity)), fun y hy => ?_⟩
  · refine contDiff_iff_contDiffAt.2 fun y => ?_
    have hcoord : (fun z => 𝔈 ((1 - b z) • (fundamentalSolution (n + 1) (z - x) * a))) =
        fun z => (1 - b z) • cliffordCoordinates
          (fun y => fundamentalSolution (n + 1) (y - x) * a) z :=
      funext fun z => by rw [map_smul, cliffordCoordinates_apply]
    show ContDiffAt ℝ ∞ (fun z => 𝔈 ((1 - b z) • (fundamentalSolution (n + 1) (z - x) * a))) y
    rw [hcoord]
    by_cases hy : dist y x < ε / 4
    · refine (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ => (0 : EuclideanCliffordCoordinates
        (n + 1))) y).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ball.mem_nhds (mem_ball.2 hy)] with z hz
      rw [b.one_of_mem_closedBall (ball_subset_closedBall hz), sub_self, zero_smul]
    · have hyx : y ≠ x := fun h => hy (by rw [h, dist_self]; positivity)
      exact (contDiffAt_const.sub b.contDiff.contDiffAt).smul
        (contDiffAt_fundamentalSolution_sub_mul hyx a)
  · exact hball (closedBall_subset_ball (by linarith) hyb) hy
  · have hb : b y = 0 := b.zero_of_le_dist (le_of_lt (not_le.1 fun h => hy (mem_closedBall.2 h)))
    simp only [hb, sub_zero, one_smul]

/-- The cut-off kernels with poles in `Ω⁻` are in `M∞(Ω⁺)`, with the right boundary values. -/
theorem exists_mem_monogenicInner_eq_cauchyGenerator {x : EuclideanPoint (n + 1)}
    (hx : x ∈ domainOuter D) (a : EuclideanCliffordAlgebra (n + 1)) :
    ∃ g ∈ monogenicInner D, ∀ ζ ∈ D.boundary, g (𝔢 ζ) = cauchyGenerator x a ζ := by
  obtain ⟨g, hg, U, hU, hSU, -, hxU, hgU⟩ := exists_cliffordSmooth_eq_fundamentalSolution_sub_mul
    isClosed_closure (notMem_closure_domainInner_of_mem_domainOuter D hx) a
  refine ⟨g, ⟨hg, fun y hy => ?_⟩, fun ζ hζ => hgU _ (hSU (domainBoundary_subset_closure_domainInner
    D ((mem_domainBoundary_euclideanSpaceEquiv D).2 hζ)))⟩
  have hyU : y ∈ U := hSU (subset_closure hy)
  rw [smoothDirac_congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (hU.mem_nhds hyU) hgU)]
  exact smoothDirac_fundamentalSolution_sub_mul x a fun h => hxU (h ▸ hyU)

/-- The cut-off kernels with poles in `Ω⁺` are in `M∞(Ω⁻)`, with the right boundary values. -/
theorem exists_mem_monogenicOuter_eq_cauchyGenerator (hn : 2 ≤ n + 1) {x : EuclideanPoint (n + 1)}
    (hx : x ∈ domainInner D) (a : EuclideanCliffordAlgebra (n + 1)) :
    ∃ g ∈ monogenicOuter D, ∀ ζ ∈ D.boundary, g (𝔢 ζ) = cauchyGenerator x a ζ := by
  obtain ⟨g, hg, U, hU, hSU, ⟨K, hK, hKU⟩, hxU, hgU⟩ :=
    exists_cliffordSmooth_eq_fundamentalSolution_sub_mul isClosed_closure
      (notMem_closure_domainOuter_of_mem_domainInner D hx) a
  refine ⟨g, ⟨hg, fun y hy => ?_, ?_⟩, fun ζ hζ => hgU _
    (hSU (domainBoundary_subset_closure_domainOuter D
      ((mem_domainBoundary_euclideanSpaceEquiv D).2 hζ)))⟩
  · have hyU : y ∈ U := hSU (subset_closure hy)
    rw [smoothDirac_congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (hU.mem_nhds hyU) hgU)]
    exact smoothDirac_fundamentalSolution_sub_mul x a fun h => hxU (h ▸ hyU)
  · refine (tendsto_fundamentalSolution_sub_mul_cocompact hn x a).congr' ?_
    filter_upwards [hK.compl_mem_cocompact] with y hy
    rw [cliffordCoordinates_apply, cliffordCoordinates_apply, hgU y (hKU hy)]

/-- The class of the zero function. -/
theorem boundaryL2_zero_fun :
    boundaryL2 D (0 : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanCliffordAlgebra (n + 1)) = 0 := by
  have h0 : MemLp (fun ζ => cliffordEuclideanCoord (n + 1)
      ((0 : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanCliffordAlgebra (n + 1)) ζ)) 2
      D.surfaceMeasure :=
    memLp_of_continuousOn (by simpa using continuousOn_const)
  have h := boundaryL2_smul (D := D) 0 h0
  simp only [zero_smul] at h
  exact h

/-- The boundary values of the span of the kernels with poles in `Ω⁻` are boundary values of
`M∞(Ω⁺)`. -/
theorem boundaryL2_mem_range_of_mem_cauchyClassOuter
    {p : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanCliffordAlgebra (n + 1)}
    (hp : p ∈ cauchyClassOuter D) : boundaryL2 D p ∈
      LinearMap.range (boundaryTraceL2 D (monogenicInner D) fun _ hg => hg.1) := by
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨x, hx, a, rfl⟩ := hp
    obtain ⟨g, hg, hgb⟩ := exists_mem_monogenicInner_eq_cauchyGenerator hx a
    exact ⟨⟨g, hg⟩, boundaryL2_congr hgb⟩
  | zero => rw [boundaryL2_zero_fun]; exact Submodule.zero_mem _
  | add p q hp hq ihp ihq =>
    rw [show p + q = fun ζ => p ζ + q ζ from rfl,
      boundaryL2_add (memLp_of_mem_lipschitzSubmodule (cauchyClassOuter_le_lipschitzSubmodule hp))
        (memLp_of_mem_lipschitzSubmodule (cauchyClassOuter_le_lipschitzSubmodule hq))]
    exact Submodule.add_mem _ ihp ihq
  | smul c p hp ihp =>
    rw [show c • p = fun ζ => c • p ζ from rfl, boundaryL2_smul c
      (memLp_of_mem_lipschitzSubmodule (cauchyClassOuter_le_lipschitzSubmodule hp))]
    exact Submodule.smul_mem _ c ihp

/-- The boundary values of the span of the kernels with poles in `Ω⁺` are boundary values of
`M∞(Ω⁻)`. -/
theorem boundaryL2_mem_range_of_mem_cauchyClassInner (hn : 2 ≤ n + 1)
    {q : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanCliffordAlgebra (n + 1)}
    (hq : q ∈ cauchyClassInner D) : boundaryL2 D q ∈
      LinearMap.range (boundaryTraceL2 D (monogenicOuter D) fun _ hg => hg.1) := by
  induction hq using Submodule.span_induction with
  | mem q hq =>
    obtain ⟨x, hx, a, rfl⟩ := hq
    obtain ⟨g, hg, hgb⟩ := exists_mem_monogenicOuter_eq_cauchyGenerator hn hx a
    exact ⟨⟨g, hg⟩, boundaryL2_congr hgb⟩
  | zero => rw [boundaryL2_zero_fun]; exact Submodule.zero_mem _
  | add p q hp hq ihp ihq =>
    rw [show p + q = fun ζ => p ζ + q ζ from rfl,
      boundaryL2_add (memLp_of_mem_lipschitzSubmodule (cauchyClassInner_le_lipschitzSubmodule hp))
        (memLp_of_mem_lipschitzSubmodule (cauchyClassInner_le_lipschitzSubmodule hq))]
    exact Submodule.add_mem _ ihp ihq
  | smul c p hp ihp =>
    rw [show c • p = fun ζ => c • p ζ from rfl, boundaryL2_smul c
      (memLp_of_mem_lipschitzSubmodule (cauchyClassInner_le_lipschitzSubmodule hp))]
    exact Submodule.smul_mem _ c ihp

/-- **The Cauchy transforms on the dense class**: for `u = p + q` (poles of `p` in `Ω⁻`, of `q`
in `Ω⁺`), `C⁺[u] = p` and `C⁻[u] = −q` in `L²(∂Ω)`. -/
theorem exists_cauchyPlus_cauchyMinus_cauchyClassL2 (hn : 2 ≤ n + 1) (u : cauchyClass D) :
    ∃ p ∈ cauchyClassOuter D, ∃ q ∈ cauchyClassInner D,
      (hypersurfaceHilbertData D hn).cauchyPlus (cauchyClassL2 D u) = boundaryL2 D p ∧
      (hypersurfaceHilbertData D hn).cauchyMinus (cauchyClassL2 D u) = -boundaryL2 D q := by
  obtain ⟨p, hp, q, hq, hpq⟩ := Submodule.mem_sup.1 u.2
  have hpl := cauchyClassOuter_le_lipschitzSubmodule hp
  have hql := cauchyClassInner_le_lipschitzSubmodule hq
  have hpm := memLp_of_mem_lipschitzSubmodule hpl
  have hqm := memLp_of_mem_lipschitzSubmodule hql
  have hu : cauchyClassL2 D u = boundaryL2 D p + boundaryL2 D q := by
    rw [cauchyClassL2_apply, ← hpq, ← boundaryL2_add hpm hqm]
    rfl
  have hHu : (hypersurfaceHilbertData D hn).H (cauchyClassL2 D u) =
      boundaryL2 D p - boundaryL2 D q := by
    show hypersurfaceHilbertL2 D hn (cauchyClassL2 D u) = _
    rw [hypersurfaceHilbertL2_cauchyClassL2, hypersurfaceHilbertClassL2_apply,
      ← boundaryL2_sub hpm hqm]
    refine boundaryL2_congr fun ξ hξ => ?_
    rw [← hpq, show p + q = fun ζ => p ζ + q ζ from rfl, hypersurfaceHilbert_add hn hpl hql hξ,
      hypersurfaceHilbert_of_mem_cauchyClassOuter hn hp ξ hξ,
      hypersurfaceHilbert_of_mem_cauchyClassInner hn hq ξ hξ, sub_eq_add_neg]
  refine ⟨p, hp, q, hq, ?_, ?_⟩
  · rw [ClassicalAnalysis.HilbertInvolutionData.cauchyPlus_apply, hHu, hu]
    rw [show boundaryL2 D p + boundaryL2 D q + (boundaryL2 D p - boundaryL2 D q) =
      (2 : ℝ) • boundaryL2 D p by rw [two_smul]; abel, smul_smul]
    norm_num
  · rw [ClassicalAnalysis.HilbertInvolutionData.cauchyMinus_apply, hHu, hu]
    rw [show -(boundaryL2 D p + boundaryL2 D q) + (boundaryL2 D p - boundaryL2 D q) =
      (2 : ℝ) • -boundaryL2 D q by rw [two_smul]; abel, smul_smul]
    norm_num

/-- **`H₂⁺(∂Ω)` is the `+1` eigenspace of the Hilbert transform** [BDeS08, Theorem 5.1 (vi)]:
the closure of the boundary values of `M∞(Ω⁺)` is `ker(H − 1)`; `⊆` by Cauchy's formula and the
Plemelj–Sokhotzki formula, `⊇` since `C⁺` maps the dense class into those boundary values. -/
theorem hardyPlusBoundary_eq (hn : 2 ≤ n + 1) :
    hardyPlusBoundary D = (hypersurfaceHilbertData D hn).hardyPlus := by
  refine le_antisymm (Submodule.topologicalClosure_minimal _ ?_
    (hypersurfaceHilbertData D hn).isClosed_hardyPlus) fun f hf => ?_
  · rintro _ ⟨g, rfl⟩
    rw [ClassicalAnalysis.HilbertInvolutionData.mem_hardyPlus_iff]
    have hC1 : CliffordContDiffOn 1 g.1 univ :=
      (ContDiff.of_le g.2.1 (by exact_mod_cast le_top)).contDiffOn
    show hypersurfaceHilbertL2 D hn (boundaryL2 D fun ζ => g.1 (𝔢 ζ)) =
      boundaryL2 D fun ζ => g.1 (𝔢 ζ)
    rw [hypersurfaceHilbertL2_boundaryL2 hn
      (mem_lipschitzSubmodule_of_cliffordContDiffOn isOpen_univ (subset_univ _) hC1)]
    exact boundaryL2_congr fun ξ hξ =>
      hypersurfaceHilbert_of_monogenic_inner hn isOpen_univ (subset_univ _) hC1 g.2.2 hξ
  · have h : ∀ f, (hypersurfaceHilbertData D hn).cauchyPlus f ∈ hardyPlusBoundary D := by
      intro f
      refine (denseRange_cauchyClassL2 D).induction_on f
        ((show IsClosed (hardyPlusBoundary D : Set (HypersurfaceL2 D)) from
          Submodule.isClosed_topologicalClosure _).preimage
            (hypersurfaceHilbertData D hn).cauchyPlus.continuous) fun u => ?_
      obtain ⟨p, hp, -, -, hP, -⟩ := exists_cauchyPlus_cauchyMinus_cauchyClassL2 hn u
      rw [hP]
      exact Submodule.le_topologicalClosure _ (boundaryL2_mem_range_of_mem_cauchyClassOuter hp)
    rw [← ((hypersurfaceHilbertData D hn).mem_hardyPlus_iff_cauchyPlus).1 hf]
    exact h f

/-- **`H₂⁻(∂Ω)` is the `−1` eigenspace of the Hilbert transform** [BDeS08, Theorem 5.1 (vi)]:
the closure of the boundary values of `M∞(Ω⁻)` is `ker(H + 1)`. -/
theorem hardyMinusBoundary_eq (hn : 2 ≤ n + 1) :
    hardyMinusBoundary D = (hypersurfaceHilbertData D hn).hardyMinus := by
  refine le_antisymm (Submodule.topologicalClosure_minimal _ ?_
    (hypersurfaceHilbertData D hn).isClosed_hardyMinus) fun f hf => ?_
  · rintro _ ⟨g, rfl⟩
    rw [ClassicalAnalysis.HilbertInvolutionData.mem_hardyMinus_iff]
    have hC1 : CliffordContDiffOn 1 g.1 univ :=
      (ContDiff.of_le g.2.1 (by exact_mod_cast le_top)).contDiffOn
    show hypersurfaceHilbertL2 D hn (boundaryL2 D fun ζ => g.1 (𝔢 ζ)) =
      -boundaryL2 D fun ζ => g.1 (𝔢 ζ)
    rw [hypersurfaceHilbertL2_boundaryL2 hn
      (mem_lipschitzSubmodule_of_cliffordContDiffOn isOpen_univ (subset_univ _) hC1),
      ← neg_one_smul ℝ (boundaryL2 D fun ζ => g.1 (𝔢 ζ)),
      ← boundaryL2_smul _ (memLp_boundary_of_cliffordSmooth g.2.1)]
    refine boundaryL2_congr fun ξ hξ => ?_
    rw [hypersurfaceHilbert_of_monogenic_outer hn isOpen_univ (subset_univ _) hC1 g.2.2.1 g.2.2.2
      hξ, neg_one_smul]
  · have h : ∀ f, -(hypersurfaceHilbertData D hn).cauchyMinus f ∈ hardyMinusBoundary D := by
      intro f
      refine (denseRange_cauchyClassL2 D).induction_on f
        ((show IsClosed (hardyMinusBoundary D : Set (HypersurfaceL2 D)) from
          Submodule.isClosed_topologicalClosure _).preimage
            (hypersurfaceHilbertData D hn).cauchyMinus.continuous.neg) fun u => ?_
      obtain ⟨-, -, q, hq, -, hM⟩ := exists_cauchyPlus_cauchyMinus_cauchyClassL2 hn u
      rw [hM, neg_neg]
      exact Submodule.le_topologicalClosure _ (boundaryL2_mem_range_of_mem_cauchyClassInner hn hq)
    have hf' := ((hypersurfaceHilbertData D hn).mem_hardyMinus_iff_cauchyMinus).1 hf
    rw [← neg_neg f, ← hf']
    exact h f

end Hardy

/-! ## Theorem 5.1 and the examples of §5 -/

section Theorem51

variable {n : ℕ} {D : SmoothDomain (n + 1)}

local notation "𝔈" => euclideanCliffordCoordinateEquiv (n + 1)
local notation "𝔢" => euclideanSpaceEquiv (n + 1)
local notation "κ" => cliffordEuclideanCoord (n + 1)
local notation "ι" => CliffordAlgebra.ι (euclideanQuadraticForm (n + 1))

/-- **Theorem 5.1 (ii)**: `C⁺` maps `L²(∂Ω)` into `H₂⁺(∂Ω)`. -/
theorem cauchyPlus_mem_hardyPlusBoundary (hn : 2 ≤ n + 1) (f : HypersurfaceL2 D) :
    (hypersurfaceHilbertData D hn).cauchyPlus f ∈ hardyPlusBoundary D := by
  rw [hardyPlusBoundary_eq hn]
  exact (hypersurfaceHilbertData D hn).cauchyPlus_mem_hardyPlus f

/-- **Theorem 5.1 (ii)**: `C⁻` maps `L²(∂Ω)` into `H₂⁻(∂Ω)`. -/
theorem cauchyMinus_mem_hardyMinusBoundary (hn : 2 ≤ n + 1) (f : HypersurfaceL2 D) :
    (hypersurfaceHilbertData D hn).cauchyMinus f ∈ hardyMinusBoundary D := by
  rw [hardyMinusBoundary_eq hn]
  exact (hypersurfaceHilbertData D hn).cauchyMinus_mem_hardyMinus f

/-- **Theorem 5.1 (iii)**: the Hilbert transform maps `L²(∂Ω)` onto `L²(∂Ω)`. -/
theorem hypersurfaceHilbertL2_surjective (hn : 2 ≤ n + 1) :
    Function.Surjective (hypersurfaceHilbertL2 D hn) :=
  (hypersurfaceHilbertData D hn).H_surjective

/-- **Theorem 5.1 (iv)**: `H² = 1`. -/
theorem hypersurfaceHilbertL2_comp_self (hn : 2 ≤ n + 1) :
    hypersurfaceHilbertL2 D hn ∘L hypersurfaceHilbertL2 D hn = 1 :=
  (hypersurfaceHilbertData D hn).H_comp_H

/-- **Theorem 5.1 (v)**: `H*² = 1`. -/
theorem adjoint_hypersurfaceHilbertL2_comp_self (hn : 2 ≤ n + 1) :
    ContinuousLinearMap.adjoint (hypersurfaceHilbertL2 D hn) ∘L
      ContinuousLinearMap.adjoint (hypersurfaceHilbertL2 D hn) = 1 :=
  (hypersurfaceHilbertData D hn).Hstar_comp_Hstar

/-- **Theorem 5.1 (vi)**: `H₂⁺(∂Ω)` is the eigenspace of `H` for the eigenvalue `1`. -/
theorem mem_hardyPlusBoundary_iff (hn : 2 ≤ n + 1) {f : HypersurfaceL2 D} :
    f ∈ hardyPlusBoundary D ↔ hypersurfaceHilbertL2 D hn f = f := by
  rw [hardyPlusBoundary_eq hn]
  exact (hypersurfaceHilbertData D hn).mem_hardyPlus_iff

/-- **Theorem 5.1 (vi)**: `H₂⁻(∂Ω)` is the eigenspace of `H` for the eigenvalue `−1`. -/
theorem mem_hardyMinusBoundary_iff (hn : 2 ≤ n + 1) {f : HypersurfaceL2 D} :
    f ∈ hardyMinusBoundary D ↔ hypersurfaceHilbertL2 D hn f = -f := by
  rw [hardyMinusBoundary_eq hn]
  exact (hypersurfaceHilbertData D hn).mem_hardyMinus_iff

/-- **The skew decomposition** `L²(∂Ω) = H₂⁺(∂Ω) ⊕ H₂⁻(∂Ω)` [BDeS08, §5, p. 8]. -/
theorem isCompl_hardyPlusBoundary_hardyMinusBoundary (hn : 2 ≤ n + 1) :
    IsCompl (hardyPlusBoundary D) (hardyMinusBoundary D) := by
  rw [hardyPlusBoundary_eq hn, hardyMinusBoundary_eq hn]
  exact (hypersurfaceHilbertData D hn).isCompl_hardyPlus_hardyMinus

/-! ### The examples of p. 9 -/

/-- The constant `1` is a Lipschitz density. -/
theorem one_mem_lipschitzSubmodule :
    (fun _ => (1 : EuclideanCliffordAlgebra (n + 1))) ∈ lipschitzSubmodule D :=
  ⟨0, (LipschitzWith.const _).lipschitzOnWith⟩

/-- **`H[1] = 1`** in `L²(∂Ω)` [BDeS08, p. 9]. -/
theorem hypersurfaceHilbertL2_one (hn : 2 ≤ n + 1) :
    hypersurfaceHilbertL2 D hn (boundaryL2 D fun _ => 1) = boundaryL2 D fun _ => 1 := by
  rw [hypersurfaceHilbertL2_boundaryL2 hn one_mem_lipschitzSubmodule]
  exact congrArg (boundaryL2 D) (funext fun ξ => hypersurfaceHilbert_one D ξ)

/-- **`1 ∈ H₂⁺(∂Ω)`** [BDeS08, p. 9]. -/
theorem one_mem_hardyPlusBoundary (hn : 2 ≤ n + 1) :
    (boundaryL2 D fun _ => (1 : EuclideanCliffordAlgebra (n + 1))) ∈ hardyPlusBoundary D :=
  (mem_hardyPlusBoundary_iff hn).2 (hypersurfaceHilbertL2_one hn)

/-- **`⟨1, 1⟩ = σ(∂Ω)`** [BDeS08, p. 9], for the Clifford-valued inner product. -/
theorem cliffordInnerL2_one_one :
    cliffordInnerL2 D (boundaryL2 D fun _ => 1) (boundaryL2 D fun _ => 1) =
      D.surfaceMeasure.real D.boundary • (1 : EuclideanCliffordAlgebra (n + 1)) := by
  have h1 := memLp_of_mem_lipschitzSubmodule (one_mem_lipschitzSubmodule (D := D))
  have hσ : D.surfaceMeasure.real univ = D.surfaceMeasure.real D.boundary := by
    simp only [measureReal_def]
    rw [measure_congr (ae_eq_univ.2 D.surfaceMeasure_compl_boundary).symm]
  rw [cliffordInnerL2_boundaryL2 h1 h1]
  simp only [cliffordConj_one, one_mul, integral_const]
  rw [← map_smul, LinearEquiv.symm_apply_apply, hσ]

/-- **The kernel `x/|x|^{n+1}`**, left monogenic off `0` and vanishing at infinity. -/
def positionKernel (x : EuclideanPoint (n + 1)) : EuclideanCliffordAlgebra (n + 1) :=
  euclideanNorm x ^ (-((n + 1 : ℕ) : ℝ)) • ι x

/-- `x/|x|^{n+1} = −σ(Sⁿ) E(x)`: the kernel is a Cauchy kernel with pole `0`. -/
theorem positionKernel_eq (x : EuclideanPoint (n + 1)) :
    positionKernel x = fundamentalSolution (n + 1) (x - 0) *
      ((-(sphereMeasure (n + 1)).real univ) • (1 : EuclideanCliffordAlgebra (n + 1))) := by
  have hσ : (sphereMeasure (n + 1)).real univ ≠ 0 :=
    (sphereMeasure_real_univ_pos (Nat.succ_pos n)).ne'
  have hpow : euclideanNormSq x ^ (-((n + 1 : ℕ) : ℝ) / 2) =
      euclideanNorm x ^ (-((n + 1 : ℕ) : ℝ)) := by
    rw [← sq_euclideanNorm, ← Real.rpow_natCast, ← Real.rpow_mul (euclideanNorm_nonneg x)]
    congr 1; push_cast; ring
  rw [sub_zero, mul_smul_comm, mul_one, fundamentalSolution, cauchyKernel_eq_smul_ι, hpow,
    smul_smul, smul_smul, positionKernel]
  congr 1
  field_simp

/-- The boundary density `ζ/|ζ|^{n+1}` is the Cauchy kernel with pole `0`. -/
theorem positionKernel_comp_eq :
    (fun ζ => positionKernel (𝔢 ζ)) =
      cauchyGenerator 0 ((-(sphereMeasure (n + 1)).real univ) • 1) :=
  funext fun ζ => positionKernel_eq (𝔢 ζ)

/-- `x/|x|^{n+1} ≠ 0` for `x ≠ 0`. -/
theorem positionKernel_ne_zero {x : EuclideanPoint (n + 1)} (hx : x ≠ 0) :
    positionKernel x ≠ 0 := by
  have hr : 0 < euclideanNorm x := euclideanNorm_pos_of_ne_zero hx
  intro h
  have h2 := congrArg (fun a => a * a) h
  simp only [positionKernel, smul_mul_smul, ι_mul_ι_self_eq_neg_sq_euclideanNorm, mul_zero,
    smul_smul] at h2
  have h1 : (1 : EuclideanCliffordAlgebra (n + 1)) ≠ 0 := fun h1 => by
    have := congrArg (fun a => euclideanCliffordCoordinateEquiv (n + 1) a ∅) h1
    simp only [coord_one_empty, map_zero, Pi.zero_apply] at this
    exact one_ne_zero this
  have hc : euclideanNorm x ^ (-((n + 1 : ℕ) : ℝ)) * euclideanNorm x ^ (-((n + 1 : ℕ) : ℝ)) *
      -euclideanNorm x ^ 2 ≠ 0 := by
    have h' : euclideanNorm x ^ (-((n + 1 : ℕ) : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hr _).ne'
    exact mul_ne_zero (mul_ne_zero h' h') (neg_ne_zero.2 (pow_ne_zero 2 hr.ne'))
  exact h1 ((smul_eq_zero.1 h2).resolve_left hc)

/-- **For `0 ∈ Ω⁺`, `H[ζ/|ζ|^{n+1}] = −ζ/|ζ|^{n+1}`** on `∂Ω` [BDeS08, p. 9]. -/
theorem hypersurfaceHilbert_positionKernel_of_mem_domainInner (hn : 2 ≤ n + 1)
    (h0 : (0 : EuclideanPoint (n + 1)) ∈ domainInner D) {ξ : EuclideanSpace ℝ (Fin (n + 1))}
    (hξ : ξ ∈ D.boundary) :
    hypersurfaceHilbert D (fun ζ => positionKernel (𝔢 ζ)) ξ = -positionKernel (𝔢 ξ) := by
  rw [positionKernel_comp_eq, hypersurfaceHilbert_cauchyGenerator_of_mem_domainInner hn h0 _ hξ,
    ← positionKernel_comp_eq]

/-- **For `0 ∈ Ω⁺`, `ζ/|ζ|^{n+1} ∈ H₂⁻(∂Ω)`** [BDeS08, p. 9]. -/
theorem positionKernel_mem_hardyMinusBoundary (hn : 2 ≤ n + 1)
    (h0 : (0 : EuclideanPoint (n + 1)) ∈ domainInner D) :
    (boundaryL2 D fun ζ => positionKernel (𝔢 ζ)) ∈ hardyMinusBoundary D := by
  have hl : (fun ζ => positionKernel (𝔢 ζ)) ∈ lipschitzSubmodule D := by
    rw [positionKernel_comp_eq]
    exact cauchyGenerator_mem_lipschitzSubmodule (notMem_domainBoundary_of_mem_domainInner D h0) _
  rw [mem_hardyMinusBoundary_iff hn, hypersurfaceHilbertL2_boundaryL2 hn hl,
    ← neg_one_smul ℝ (boundaryL2 D _), ← boundaryL2_smul _ (memLp_of_mem_lipschitzSubmodule hl)]
  refine boundaryL2_congr fun ξ hξ => ?_
  rw [hypersurfaceHilbert_positionKernel_of_mem_domainInner hn h0 hξ, neg_one_smul]

/-- **For `0 ∈ Ω⁺`, `C[ζ/|ζ|^{n+1}](x) = −x/|x|^{n+1}` in `Ω⁻`** (the exterior Cauchy formula);
the paper prints `+x/|x|^m` (p. 9), see `not_forall_hypersurfaceCauchy_positionKernel_eq`. -/
theorem hypersurfaceCauchy_positionKernel_of_mem_domainOuter (hn : 2 ≤ n + 1)
    (h0 : (0 : EuclideanPoint (n + 1)) ∈ domainInner D) {x : EuclideanPoint (n + 1)}
    (hx : x ∈ domainOuter D) :
    hypersurfaceCauchy D (fun ζ => positionKernel (𝔢 ζ)) x = -positionKernel x := by
  have hc := notMem_closure_domainOuter_of_mem_domainInner D h0
  have h := hypersurfaceCauchy_of_mem_domainOuter_of_tendsto D hx
    (f := fun y => fundamentalSolution (n + 1) (y - 0) *
      ((-(sphereMeasure (n + 1)).real univ) • 1)) isOpen_compl_singleton
    (fun y hy (h : y = 0) => hc (h ▸ hy)) (cliffordContDiffOn_fundamentalSolution_sub_mul 0 _)
    (fun y hy => smoothDirac_fundamentalSolution_sub_mul 0 _ fun (h : y = 0) =>
      hc (h ▸ subset_closure hy))
    (tendsto_fundamentalSolution_sub_mul_cocompact hn 0 _)
  simpa only [← positionKernel_eq] using h

/-- **For `0 ∈ Ω⁺`, `C[ζ/|ζ|^{n+1}] = 0` in `Ω⁺`** [BDeS08, p. 9]. -/
theorem hypersurfaceCauchy_positionKernel_eq_zero_of_mem_domainInner (hn : 2 ≤ n + 1)
    (h0 : (0 : EuclideanPoint (n + 1)) ∈ domainInner D) {x : EuclideanPoint (n + 1)}
    (hx : x ∈ domainInner D) :
    hypersurfaceCauchy D (fun ζ => positionKernel (𝔢 ζ)) x = 0 := by
  have hc := notMem_closure_domainOuter_of_mem_domainInner D h0
  have h := hypersurfaceCauchy_of_mem_domainInner_of_tendsto D hx
    (f := fun y => fundamentalSolution (n + 1) (y - 0) *
      ((-(sphereMeasure (n + 1)).real univ) • 1)) isOpen_compl_singleton
    (fun y hy (h : y = 0) => hc (h ▸ hy)) (cliffordContDiffOn_fundamentalSolution_sub_mul 0 _)
    (fun y hy => smoothDirac_fundamentalSolution_sub_mul 0 _ fun (h : y = 0) =>
      hc (h ▸ subset_closure hy))
    (tendsto_fundamentalSolution_sub_mul_cocompact hn 0 _)
  simpa only [← positionKernel_eq] using h

variable (D) in
/-- The exterior domain is not empty. -/
theorem exists_mem_domainOuter : ∃ x, x ∈ domainOuter D := by
  obtain ⟨x, hx⟩ := (Set.ne_univ_iff_exists_notMem _).1
    (isCompact_closure_domainInner D).ne_univ
  rw [closure_domainInner] at hx
  exact ⟨x, show 0 < D.ρ ((𝔢).symm x) from not_le.1 hx⟩

/-- **Erratum (p. 9)**: for `0 ∈ Ω⁺` the printed `C[ζ/|ζ|^m](x) = x/|x|^m` in `Ω⁻` is false; the
Cauchy integral is `−x/|x|^m` there (`hypersurfaceCauchy_positionKernel_of_mem_domainOuter`). -/
theorem not_forall_hypersurfaceCauchy_positionKernel_eq (hn : 2 ≤ n + 1)
    (h0 : (0 : EuclideanPoint (n + 1)) ∈ domainInner D) :
    ¬∀ x ∈ domainOuter D, hypersurfaceCauchy D (fun ζ => positionKernel (𝔢 ζ)) x =
      positionKernel x := by
  intro h
  obtain ⟨x, hx⟩ := exists_mem_domainOuter D
  have hx0 : x ≠ 0 := fun h' => by
    rw [h'] at hx
    have h1 : D.ρ ((𝔢).symm 0) < 0 := h0
    have h2 : 0 < D.ρ ((𝔢).symm 0) := hx
    linarith
  have h1 := h x hx
  rw [hypersurfaceCauchy_positionKernel_of_mem_domainOuter hn h0 hx] at h1
  have h2 : (2 : ℝ) • positionKernel x = 0 := by
    rw [two_smul]; nth_rewrite 1 [← h1]; exact neg_add_cancel _
  exact positionKernel_ne_zero hx0 ((smul_eq_zero.1 h2).resolve_left two_ne_zero)

/-- **For `0 ∈ Ω⁻`, `H[ζ/|ζ|^{n+1}] = +ζ/|ζ|^{n+1}`** on `∂Ω`. -/
theorem hypersurfaceHilbert_positionKernel_of_mem_domainOuter (hn : 2 ≤ n + 1)
    (h0 : (0 : EuclideanPoint (n + 1)) ∈ domainOuter D) {ξ : EuclideanSpace ℝ (Fin (n + 1))}
    (hξ : ξ ∈ D.boundary) :
    hypersurfaceHilbert D (fun ζ => positionKernel (𝔢 ζ)) ξ = positionKernel (𝔢 ξ) := by
  rw [positionKernel_comp_eq, hypersurfaceHilbert_cauchyGenerator_of_mem_domainOuter hn h0 _ hξ,
    ← positionKernel_comp_eq]

/-- **For `0 ∈ Ω⁻`, `ζ/|ζ|^{n+1} ∈ H₂⁺(∂Ω)`.** -/
theorem positionKernel_mem_hardyPlusBoundary (hn : 2 ≤ n + 1)
    (h0 : (0 : EuclideanPoint (n + 1)) ∈ domainOuter D) :
    (boundaryL2 D fun ζ => positionKernel (𝔢 ζ)) ∈ hardyPlusBoundary D := by
  have hl : (fun ζ => positionKernel (𝔢 ζ)) ∈ lipschitzSubmodule D := by
    rw [positionKernel_comp_eq]
    exact cauchyGenerator_mem_lipschitzSubmodule (notMem_domainBoundary_of_mem_domainOuter D h0) _
  rw [mem_hardyPlusBoundary_iff hn, hypersurfaceHilbertL2_boundaryL2 hn hl]
  exact boundaryL2_congr fun ξ hξ => hypersurfaceHilbert_positionKernel_of_mem_domainOuter hn h0 hξ

/-- **For `0 ∈ Ω⁻` the printed `H[ζ/|ζ|^m] = −ζ/|ζ|^m` fails at every boundary point.** -/
theorem hypersurfaceHilbert_positionKernel_ne_neg (hn : 2 ≤ n + 1)
    (h0 : (0 : EuclideanPoint (n + 1)) ∈ domainOuter D) {ξ : EuclideanSpace ℝ (Fin (n + 1))}
    (hξ : ξ ∈ D.boundary) :
    hypersurfaceHilbert D (fun ζ => positionKernel (𝔢 ζ)) ξ ≠ -positionKernel (𝔢 ξ) := by
  rw [hypersurfaceHilbert_positionKernel_of_mem_domainOuter hn h0 hξ]
  intro h
  have hne : 𝔢 ξ ≠ 0 := fun h' => notMem_domainBoundary_of_mem_domainOuter D h0
    (h' ▸ (mem_domainBoundary_euclideanSpaceEquiv D).2 hξ)
  have h2 : (2 : ℝ) • positionKernel (𝔢 ξ) = 0 := by
    rw [two_smul]; nth_rewrite 2 [h]; exact add_neg_cancel _
  exact positionKernel_ne_zero hne ((smul_eq_zero.1 h2).resolve_left two_ne_zero)

/-- **For `0 ∈ Ω⁻`, `C[ζ/|ζ|^{n+1}](x) = x/|x|^{n+1}` in `Ω⁺`** (Cauchy's formula). -/
theorem hypersurfaceCauchy_positionKernel_eq_self_of_mem_domainInner
    (h0 : (0 : EuclideanPoint (n + 1)) ∈ domainOuter D) {x : EuclideanPoint (n + 1)}
    (hx : x ∈ domainInner D) :
    hypersurfaceCauchy D (fun ζ => positionKernel (𝔢 ζ)) x = positionKernel x := by
  have hc := notMem_closure_domainInner_of_mem_domainOuter D h0
  have h := hypersurfaceCauchy_of_mem_domainInner D hx
    (f := fun y => fundamentalSolution (n + 1) (y - 0) *
      ((-(sphereMeasure (n + 1)).real univ) • 1)) isOpen_compl_singleton
    (fun y hy (h : y = 0) => hc (h ▸ hy)) (cliffordContDiffOn_fundamentalSolution_sub_mul 0 _)
    (fun y hy => smoothDirac_fundamentalSolution_sub_mul 0 _ fun (h : y = 0) =>
      hc (h ▸ subset_closure hy))
  simpa only [← positionKernel_eq] using h

end Theorem51

end CliffordAnalysis
