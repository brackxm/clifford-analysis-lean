/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.FunctionTheory.PolymonogenicFundamentalSolution
public import CliffordAnalysis.Harmonic.CauchyBall

/-!
# Stokes, Green and Cauchy for `Dᵏ` on balls

[Bra76a, §§2, 4] for the CK operator `D = ∂₀ + ∑ eᵢ∂ᵢ` on `ℝ^{n+1}` and `Cl_{0,n}`-valued functions,
on the ball `|y − c| < R`, with the flux
`∫_{|y−c|=R} g dσ f = R^n ∫_{Sⁿ} g(c + Rω) ω̃ f(c + Rω) dσ(ω)`, `ω̃ = ω₀ + ∑ ωᵢ₊₁eᵢ` (`ckBallFlux`),
and `g_{k+1}(x) = (x₀ᵏ/k!) x̄/(σ(Sⁿ)|x|^{n+1})` (`ckPolyFundamentalSolution n k`,
`FunctionTheory/PolymonogenicFundamentalSolution.lean`). The source works on `ℍ`, `n = 3`, for
4-chains and compact manifolds-with-boundary; here the domain is a ball.

## Main results

* `ckPointDirac`, `ckPointRightDirac` — `Df = ∂₀f + ∑ eᵢ∂ᵢf` and `fD = ∂₀f + ∑ (∂ᵢf)eᵢ`.
* `ckBallFlux_eq_integral` — **Stokes' theorem** [Bra76a, Theorem 2.1],
  `∫_{|y−c|=R} g dσ f = ∫_{|y−c|<R} ((gD)f + g(Df))`, `g`, `f` of class `C¹`.
* `sum_ckBallFlux_eq_integral` — **Green's identity** [Bra76a, Theorem 2.2],
  `∑_{j≤k} (−1)ʲ ∫ gD^{k−j} dσ Dʲf = ∫ ((gD^{k+1})f + (−1)ᵏ g(D^{k+1}f))`, and
  `sum_ckBallFlux_eq_zero`, its Corollary 2.2.
* `ckCoords_eq_ckBallFlux_sub` — the Cauchy–Pompeiu formula for `D`,
  `f(x) = ∫ g₁(y − x) dσ_y f(y) − ∫ g₁(y − x) Df(y) dy`.
* `ckCoords_eq_sum_ckBallFlux_add` — **the Cauchy–Pompeiu formula for `D^{k+1}`**,
  `f(x) = ∑_{j≤k} (−1)ʲ ∫ g_{j+1}(y − x) dσ_y Dʲf(y) + (−1)^{k+1} ∫ g_{k+1}(y − x) D^{k+1}f(y) dy`.
* `ckCoords_eq_sum_ckBallFlux` — **Cauchy's formula for (k)-monogenic functions**
  [Bra76a, Theorem 4.1], `f(x) = ∑_{j≤k} (−1)ʲ ∫ g_{j+1}(y − x) dσ_y Dʲf(y)` when `D^{k+1}f = 0`.

## The proofs

Stokes' theorem and the Cauchy–Pompeiu formula for `D` are transported from `ℝ^{n+1}`
(`Harmonic/CauchyBall.lean`) through `θ : eᵢ ↦ e₀eᵢ` and `Φ = −e₀θ`: `ι(v) ē₀ = θ(ṽ)`
(`ι_mul_neg_ckAxisGen`) gives `θ(g ṽ f) = θ(g) ι(v) Φ(f)`, so `θ` carries the CK flux of `g`, `f` to
the flux of `θg`, `Φf`; `D(Φf) = θ(Df)`, `((θg)D)(Φf) = θ((gD)f)` and `e₀E = θ(g₁)`, and `θ` and
left multiplication by `e₀` are one-to-one (`integral_comp_comm_of_injective`).

The source proves Theorem 4.1 by Green's identity on the ball less a small ball about `x`. Here
the singular kernels never meet Stokes' theorem: the Cauchy–Pompeiu formula for `D`, applied to
`((y₀ − x₀)^{k+1}/(k+1)!) h`, which vanishes at `x`, and the Leibniz rule
`D(((y₀ − x₀)^{k+1}/(k+1)!) h) = ((y₀ − x₀)ᵏ/k!) h + ((y₀ − x₀)^{k+1}/(k+1)!) Dh`
(`ckPointDirac_ckAxisMonomial_smul`) give
`∫ g_{k+1}(y − x) h = ∫ g_{k+2}(y − x) dσ h − ∫ g_{k+2}(y − x) Dh`
(`integral_ckPolyFundamentalSolution_sub_mul`), and induction on `k` does the rest. Green's
identity is Stokes' theorem for the pairs `(gD^{k−j}, Dʲf)`, summed with alternating signs.

The paper's own statements: `Literature/Bra76a.lean`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv
local notation "𝔢" => euclideanSpaceEquiv (n + 1)
local notation "ι'" => CliffordAlgebra.ι (euclideanQuadraticForm (n + 1))
local notation "ιₙ" => CliffordAlgebra.ι (euclideanQuadraticForm n)

/-! ## Integrals and one-to-one linear maps -/

/-- A one-to-one continuous linear map of finite-dimensional spaces commutes with the Bochner
integral, integrable or not: it has a continuous linear left inverse. -/
theorem integral_comp_comm_of_injective {E F α : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace α] {μ : Measure α} (L : E →L[ℝ] F) (hL : Function.Injective L)
    (φ : α → E) : ∫ a, L (φ a) ∂μ = L (∫ a, φ a ∂μ) := by
  by_cases hφ : Integrable φ μ
  · exact L.integral_comp_comm hφ
  obtain ⟨P, hP⟩ := LinearMap.exists_leftInverse_of_injective L.toLinearMap
    (LinearMap.ker_eq_bot.mpr hL)
  have hLφ : ¬Integrable (fun a => L (φ a)) μ := by
    intro h
    apply hφ
    have h' := (LinearMap.toContinuousLinearMap P).integrable_comp h
    refine h'.congr (.of_forall fun a => ?_)
    change P (L.toLinearMap (φ a)) = φ a
    rw [← LinearMap.comp_apply, hP, LinearMap.id_apply]
  rw [integral_undef hφ, integral_undef hLφ, map_zero]

/-! ## Derivatives of `Cl_{0,n}`-valued functions on `ℝ^{n+1}` -/

/-- The partial derivative `∂ⱼ f` of `f : ℝ^{n+1} → Cl_{0,n}`, through its coordinates. -/
def ckPartial (j : Fin (n + 1)) (f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n)
    (x : EuclideanPoint (n + 1)) : EuclideanCliffordAlgebra n :=
  (𝔈 n).symm (fderiv ℝ (fun y => 𝔈 n (f y)) x (standardBasisVector j))

/-- **The CK Dirac operator** `D f = ∂₀ f + ∑ eᵢ ∂ᵢ f` on `ℝ^{n+1}`. -/
def ckPointDirac (f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n)
    (x : EuclideanPoint (n + 1)) : EuclideanCliffordAlgebra n :=
  ckPartial 0 f x + ∑ i : Fin n, ιₙ (standardBasisVector i) * ckPartial i.succ f x

/-- **The right CK Dirac operator** `f D = ∂₀ f + ∑ (∂ᵢ f) eᵢ`. -/
def ckPointRightDirac (f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n)
    (x : EuclideanPoint (n + 1)) : EuclideanCliffordAlgebra n :=
  ckPartial 0 f x + ∑ i : Fin n, ckPartial i.succ f x * ιₙ (standardBasisVector i)

/-- A coefficient map passes through the partial derivatives. -/
theorem smoothPartial_ckLinearMap
    (L : EuclideanCliffordAlgebra n →ₗ[ℝ] EuclideanCliffordAlgebra (n + 1)) (j : Fin (n + 1))
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} {x : EuclideanPoint (n + 1)}
    (hf : DifferentiableAt ℝ (fun y => 𝔈 n (f y)) x) :
    smoothPartial j (fun y => L (f y)) x = L (ckPartial j f x) := by
  have hcomp : cliffordCoordinates (fun y => L (f y)) =
      fun y => ckCoordinateMap L (𝔈 n (f y)) := by
    funext y
    simp
  have hd : HasFDerivAt (cliffordCoordinates (fun y => L (f y)))
      ((ckCoordinateMap L).comp (fderiv ℝ (fun y => 𝔈 n (f y)) x)) x := by
    rw [hcomp]
    exact (ckCoordinateMap L).hasFDerivAt.comp x hf.hasFDerivAt
  apply (𝔈 (n + 1)).injective
  rw [← cliffordCoordinates_apply, cliffordCoordinates_smoothPartial_apply j _ x
    hd.differentiableAt, hd.fderiv, ContinuousLinearMap.comp_apply, ckPartial]
  obtain ⟨a, ha⟩ := (𝔈 n).surjective (fderiv ℝ (fun y => 𝔈 n (f y)) x (standardBasisVector j))
  rw [← ha, ckCoordinateMap_apply, LinearEquiv.symm_apply_apply]

/-! ## The paravector normal and the transport identities -/

/-- The paravector `v₀ + ∑ vᵢ₊₁ eᵢ` of a point of `ℝ^{n+1}`. -/
def ckParavectorPoint (v : EuclideanPoint (n + 1)) : EuclideanCliffordAlgebra n :=
  algebraMap ℝ _ (v 0) + ιₙ (Fin.tail v)

/-- `ι(v) ē₀ = θ(v₀ + ∑ vᵢ₊₁ eᵢ)`. -/
theorem ι_mul_neg_ckAxisGen (v : EuclideanPoint (n + 1)) :
    ι' v * -ckAxisGen n = ckVectorAlgHom n (ckParavectorPoint v) := by
  have hv : ι' v = v 0 • ckAxisGen n + ι' (Fin.cons 0 (Fin.tail v)) := by
    have := ι_ckVectorPoint (n := n) (v 0, Fin.tail v)
    rwa [ckVectorPoint_apply, Fin.cons_self_tail] at this
  rw [hv, ckParavectorPoint, map_add, AlgHom.commutes, ckVectorAlgHom_ι, add_mul, mul_neg,
    mul_neg, smul_mul_assoc, ckAxisGen_mul_self, ckAxisGen_mul_ι_cons,
    Algebra.algebraMap_eq_smul_one]
  simp

@[simp]
theorem ckParavectorPoint_standardBasisVector_zero :
    ckParavectorPoint (standardBasisVector (0 : Fin (n + 1))) = 1 := by
  have ht : Fin.tail (standardBasisVector (0 : Fin (n + 1))) = 0 := by
    funext i
    simp [Fin.tail, standardBasisVector, Fin.succ_ne_zero]
  rw [ckParavectorPoint, ht]
  simp [standardBasisVector]

@[simp]
theorem ckParavectorPoint_standardBasisVector_succ (i : Fin n) :
    ckParavectorPoint (standardBasisVector i.succ) = ιₙ (standardBasisVector i) := by
  rw [standardBasisVector_succ_eq_cons, ckParavectorPoint]
  simp

/-- `D(Φ f) = θ(D f)`, pointwise. -/
theorem smoothDirac_ckToVector {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    {x : EuclideanPoint (n + 1)} (hf : DifferentiableAt ℝ (fun y => 𝔈 n (f y)) x) :
    smoothDirac (fun y => ckToVector n (f y)) x = ckVectorAlgHom n (ckPointDirac f x) := by
  simp only [smoothDirac, smul_eq_mul, Fin.sum_univ_succ, smoothPartial_ckLinearMap _ _ hf,
    ckPointDirac, map_add, map_sum, ckVectorAlgHom_gen_mul, ← ckAxisGen_eq,
    ckAxisGen_mul_ckToVector]

/-- `θ(g) ι(v) Φ(f) = θ(g n f)`, `n` the paravector of `v`. -/
theorem ckVectorAlgHom_mul_ι_mul_ckToVector (a b : EuclideanCliffordAlgebra n)
    (v : EuclideanPoint (n + 1)) :
    ckVectorAlgHom n a * ι' v * ckToVector n b =
      ckVectorAlgHom n (a * ckParavectorPoint v * b) := by
  have h : ∀ A B C D : EuclideanCliffordAlgebra (n + 1),
      A * B * -(C * D) = A * (B * -C) * D := fun A B C D => by noncomm_ring
  rw [ckToVector_apply, h, ι_mul_neg_ckAxisGen, ← map_mul, ← map_mul]

/-- `((θ g) D)(Φ f) = θ((g D) f)`, pointwise. -/
theorem smoothRightDirac_ckVectorAlgHom_mul
    {g f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} {x : EuclideanPoint (n + 1)}
    (hg : DifferentiableAt ℝ (fun y => 𝔈 n (g y)) x) :
    smoothRightDirac (fun y => ckVectorAlgHom n (g y)) x * ckToVector n (f x) =
      ckVectorAlgHom n (ckPointRightDirac g x * f x) := by
  have hp : ∀ j, smoothPartial j (fun y => ckVectorAlgHom n (g y)) x =
      ckVectorAlgHom n (ckPartial j g x) := fun j =>
    smoothPartial_ckLinearMap (ckVectorAlgHom n).toLinearMap j hg
  rw [smoothRightDirac, Finset.sum_mul, Fin.sum_univ_succ]
  simp only [hp, ckVectorAlgHom_mul_ι_mul_ckToVector, ckParavectorPoint_standardBasisVector_zero,
    ckParavectorPoint_standardBasisVector_succ, mul_one, ckPointRightDirac, add_mul,
    Finset.sum_mul, map_add, map_sum]

/-! ## The flux and Stokes' theorem -/

theorem ckCoordinateMap_injective
    {L : EuclideanCliffordAlgebra n →ₗ[ℝ] EuclideanCliffordAlgebra (n + 1)}
    (hL : Function.Injective L) : Function.Injective (ckCoordinateMap L) := by
  intro u v h
  obtain ⟨a, rfl⟩ := (𝔈 n).surjective u
  obtain ⟨b, rfl⟩ := (𝔈 n).surjective v
  rw [ckCoordinateMap_apply, ckCoordinateMap_apply] at h
  rw [hL ((𝔈 (n + 1)).injective h)]

theorem ckVectorAlgHom_coordinateMap_injective :
    Function.Injective (ckCoordinateMap (ckVectorAlgHom n).toLinearMap) :=
  ckCoordinateMap_injective ckVectorAlgHom_injective

/-- `C^k` regularity passes through a coefficient map. -/
theorem cliffordContDiffOn_ckLinearMap
    (L : EuclideanCliffordAlgebra n →ₗ[ℝ] EuclideanCliffordAlgebra (n + 1)) {k : ℕ}
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} {U : Set (EuclideanPoint (n + 1))}
    (hf : ContDiffOn ℝ k (fun y => 𝔈 n (f y)) U) : CliffordContDiffOn k (fun y => L (f y)) U := by
  have hcomp : cliffordCoordinates (fun y => L (f y)) =
      fun y => ckCoordinateMap L (𝔈 n (f y)) := by
    funext y
    simp
  change ContDiffOn ℝ k (cliffordCoordinates (fun y => L (f y))) U
  rw [hcomp]
  exact (ckCoordinateMap L).contDiff.comp_contDiffOn hf

/-- **The flux** `∫_{|y − c| = R} g dσ f = R^n ∫_{Sⁿ} g(c + Rω) ω̃ f(c + Rω) dσ(ω)` of a pair of
`Cl_{0,n}`-valued functions on `ℝ^{n+1}`, `ω̃ = ω₀ + ∑ ωᵢ₊₁ eᵢ` the paravector of the normal
[Bra76a, §2]. -/
def ckBallFlux (c : EuclideanPoint (n + 1)) (R : ℝ)
    (g f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n) : EuclideanCliffordCoordinates n :=
  ∫ u, R ^ n • 𝔈 n (g (c + R • 𝔢 u) * ckParavectorPoint (𝔢 u) * f (c + R • 𝔢 u))
    ∂sphereMeasure (n + 1)

/-- `θ` carries the CK flux of `g`, `f` to the flux of `θ g`, `Φ f` in `ℝ^{n+1}`. -/
theorem ckCoordinateMap_ckBallFlux (c : EuclideanPoint (n + 1)) (R : ℝ)
    (g f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n) :
    ckCoordinateMap (ckVectorAlgHom n).toLinearMap (ckBallFlux c R g f) =
      ballFluxMul c R (fun y => ckVectorAlgHom n (g y)) (fun y => ckToVector n (f y)) := by
  rw [ckBallFlux, ← integral_comp_comm_of_injective _ ckVectorAlgHom_coordinateMap_injective,
    ballFluxMul]
  refine integral_congr_ae (.of_forall fun u => ?_)
  dsimp only
  rw [map_smul, ckCoordinateMap_apply, AlgHom.toLinearMap_apply, cliffordCoordinates_apply,
    ckVectorAlgHom_mul_ι_mul_ckToVector]

/-- **Stokes' theorem** [Bra76a, Theorem 2.1], on a ball:
`∫_{|y − c| = R} g dσ f = ∫_{|y − c| < R} ((g D) f + g (D f))` for `g`, `f` of class `C¹` near the
closed ball. -/
theorem ckBallFlux_eq_integral {c : EuclideanPoint (n + 1)} {R : ℝ} (hR : 0 < R)
    {g f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} {U : Set (EuclideanPoint (n + 1))}
    (hU : IsOpen U) (hsub : euclideanClosedBall c R ⊆ U)
    (hg : ContDiffOn ℝ 1 (fun y => 𝔈 n (g y)) U) (hf : ContDiffOn ℝ 1 (fun y => 𝔈 n (f y)) U) :
    ckBallFlux c R g f = ∫ y in euclideanBall c R,
      𝔈 n (ckPointRightDirac g y * f y + g y * ckPointDirac f y) := by
  apply ckVectorAlgHom_coordinateMap_injective
  have hg' : CliffordContDiffOn 1 (fun y => ckVectorAlgHom n (g y)) U :=
    cliffordContDiffOn_ckLinearMap (ckVectorAlgHom n).toLinearMap hg
  rw [ckCoordinateMap_ckBallFlux, ballFluxMul_eq_integral hR hU hsub hg'
    (cliffordContDiffOn_ckLinearMap (ckToVector n) hf),
    ← integral_comp_comm_of_injective _ ckVectorAlgHom_coordinateMap_injective]
  refine setIntegral_congr_fun (measurableSet_euclideanBall c R) fun y hy => ?_
  have hyU := hsub (euclideanBall_subset_euclideanClosedBall c R hy)
  have hgd := (hg.differentiableOn one_ne_zero y hyU).differentiableAt (hU.mem_nhds hyU)
  have hfd := (hf.differentiableOn one_ne_zero y hyU).differentiableAt (hU.mem_nhds hyU)
  rw [cliffordCoordinates_apply, ckCoordinateMap_apply, AlgHom.toLinearMap_apply,
    smoothRightDirac_ckVectorAlgHom_mul hgd, smoothDirac_ckToVector hfd, map_add (ckVectorAlgHom n),
    map_mul (ckVectorAlgHom n) (g y), map_add]

/-! ## The Cauchy–Pompeiu formula for `D` -/

theorem ckAxisGen_mul_injective :
    Function.Injective (cliffordCoordinateMap (n := n + 1) (LinearMap.mulLeft ℝ (ckAxisGen n))) := by
  intro u v h
  obtain ⟨a, rfl⟩ := (𝔈 (n + 1)).surjective u
  obtain ⟨b, rfl⟩ := (𝔈 (n + 1)).surjective v
  rw [cliffordCoordinateMap_apply, cliffordCoordinateMap_apply] at h
  have h' := congrArg (ckAxisGen n * ·) ((𝔈 (n + 1)).injective h)
  simp only [LinearMap.mulLeft_apply, ← mul_assoc, ckAxisGen_mul_self, neg_one_mul, neg_inj] at h'
  rw [h']

theorem cliffordCoordinateMap_mulLeft_ballFluxMul (a : EuclideanCliffordAlgebra (n + 1))
    (c : EuclideanPoint (n + 1)) (R : ℝ) (g f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)) :
    ∫ u, cliffordCoordinateMap (LinearMap.mulLeft ℝ a)
      (R ^ n • cliffordCoordinates (fun y => g y * ι' (𝔢 u) * f y) (c + R • 𝔢 u))
        ∂sphereMeasure (n + 1) =
      ballFluxMul c R (fun y => a * g y) f := by
  rw [ballFluxMul]
  refine integral_congr_ae (.of_forall fun u => ?_)
  dsimp only
  rw [map_smul, cliffordCoordinates_apply, cliffordCoordinateMap_apply, cliffordCoordinates_apply,
    LinearMap.mulLeft_apply, mul_assoc, mul_assoc, mul_assoc]

/-- `e₀ E = θ(g₁)`: the fundamental solution of `ℝ^{n+1}` and that of the CK model. -/
theorem ckAxisGen_mul_fundamentalSolution (z : EuclideanPoint (n + 1)) :
    ckAxisGen n * fundamentalSolution (n + 1) z = ckVectorAlgHom n (ckFundamentalSolution n z) := by
  rw [← ckAxisGen_mul_ckToVector, ckToVector_ckFundamentalSolution, fundamentalSolution]

/-- **The Cauchy–Pompeiu formula** for the CK operator on a ball:
`f(x) = ∫_{|y − c| = R} g₁(y − x) dσ_y f(y) − ∫_{|y − c| < R} g₁(y − x) D f(y) dy`. -/
theorem ckCoords_eq_ckBallFlux_sub {c x : EuclideanPoint (n + 1)} {R : ℝ}
    (hx : x ∈ euclideanBall c R) {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U) (hsub : euclideanClosedBall c R ⊆ U)
    (hf : ContDiffOn ℝ 1 (fun y => 𝔈 n (f y)) U) :
    𝔈 n (f x) = ckBallFlux c R (fun y => ckFundamentalSolution n (y - x)) f -
      ∫ y in euclideanBall c R, 𝔈 n (ckFundamentalSolution n (y - x) * ckPointDirac f y) := by
  apply ckVectorAlgHom_coordinateMap_injective
  have h := congrArg (cliffordCoordinateMap (LinearMap.mulLeft ℝ (ckAxisGen n)))
    (cliffordCoordinates_eq_ballFluxMul_fundamentalSolution_sub hx hU hsub
      (cliffordContDiffOn_ckLinearMap (ckToVector n) hf))
  rw [map_sub, ballFluxMul, ← integral_comp_comm_of_injective _ ckAxisGen_mul_injective,
    cliffordCoordinateMap_mulLeft_ballFluxMul,
    ← integral_comp_comm_of_injective _ ckAxisGen_mul_injective] at h
  simp only [ckAxisGen_mul_fundamentalSolution] at h
  rw [map_sub, ckCoordinateMap_ckBallFlux, ← integral_comp_comm_of_injective _
    ckVectorAlgHom_coordinateMap_injective]
  have hl : ckCoordinateMap (ckVectorAlgHom n).toLinearMap (𝔈 n (f x)) =
      cliffordCoordinateMap (LinearMap.mulLeft ℝ (ckAxisGen n))
        (cliffordCoordinates (fun y => ckToVector n (f y)) x) := by
    rw [cliffordCoordinates_apply, cliffordCoordinateMap_apply, LinearMap.mulLeft_apply,
      ckAxisGen_mul_ckToVector, ckCoordinateMap_apply, AlgHom.toLinearMap_apply]
  rw [hl, h]
  congr 1
  refine setIntegral_congr_fun (measurableSet_euclideanBall c R) fun a ha => ?_
  have haU := hsub (euclideanBall_subset_euclideanClosedBall c R ha)
  have hfd := (hf.differentiableOn one_ne_zero a haU).differentiableAt (hU.mem_nhds haU)
  rw [cliffordCoordinates_apply, cliffordCoordinateMap_apply, LinearMap.mulLeft_apply, ← mul_assoc,
    ckAxisGen_mul_fundamentalSolution, smoothDirac_ckToVector hfd, ← map_mul, ckCoordinateMap_apply,
    AlgHom.toLinearMap_apply]

/-! ## Integrability and regularity -/

theorem locallyIntegrable_comp_sub_right {E : Type*} [NormedAddCommGroup E]
    {f : EuclideanPoint (n + 1) → E} (hf : LocallyIntegrable f) (x : EuclideanPoint (n + 1)) :
    LocallyIntegrable (fun y => f (y - x)) := by
  intro y
  obtain ⟨s, hs, hint⟩ := hf (y - x)
  refine ⟨(· - x) ⁻¹' s, (continuous_id.sub continuous_const).continuousAt.preimage_mem_nhds hs, ?_⟩
  exact ((measurePreserving_sub_right volume x).integrableOn_comp_preimage
    (MeasurableEquiv.subRight x).measurableEmbedding).2 hint

/-- A bilinear image of an integrable function and a function continuous on a compact superset
is integrable. -/
theorem integrableOn_bilin_continuousOn {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (B : E →L[ℝ] F →L[ℝ] G) {u : EuclideanPoint (n + 1) → E} {v : EuclideanPoint (n + 1) → F}
    {A K : Set (EuclideanPoint (n + 1))} (hu : IntegrableOn u A) (hv : ContinuousOn v K)
    (hK : IsCompact K) (hA : MeasurableSet A) (hAK : A ⊆ K) :
    IntegrableOn (fun y => B (u y) (v y)) A := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hv
  refine Integrable.mono' (hu.norm.const_mul (‖B‖ * C)) ?_ ?_
  · exact B.continuous₂.comp_aestronglyMeasurable₂ hu.aestronglyMeasurable
      ((hv.mono hAK).aestronglyMeasurable hA)
  · refine ae_restrict_of_forall_mem hA fun y hy => ?_
    calc ‖B (u y) (v y)‖ ≤ ‖B‖ * ‖u y‖ * ‖v y‖ := B.le_opNorm₂ _ _
      _ ≤ ‖B‖ * ‖u y‖ * C := by gcongr; exact hC y (hAK hy)
      _ = ‖B‖ * C * ‖u y‖ := by ring

/-- `y ↦ g_{k+1}(y − x) h(y)` is integrable on a ball, `h` continuous on its closure. -/
theorem integrableOn_ckPolyFundamentalSolution_sub_mul (k : ℕ) {c x : EuclideanPoint (n + 1)}
    {R : ℝ} {h : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hh : ContinuousOn (fun y => 𝔈 n (h y)) (euclideanClosedBall c R)) :
    IntegrableOn (fun y => 𝔈 n (ckPolyFundamentalSolution n k (y - x) * h y))
      (euclideanBall c R) := by
  have hg := ((locallyIntegrable_comp_sub_right (locallyIntegrable_ckPolyFundamentalSolution k)
    x).integrableOn_isCompact (isCompact_euclideanClosedBall c R)).mono_set
    (euclideanBall_subset_euclideanClosedBall c R)
  have h := integrableOn_bilin_continuousOn (cliffordMulCoord n) hg hh (isCompact_euclideanClosedBall c R)
    (measurableSet_euclideanBall c R) (euclideanBall_subset_euclideanClosedBall c R)
  simpa only [cliffordMulCoord_apply] using h

/-- The coordinates of `∂ⱼ f` are those of the derivative. -/
theorem coords_ckPartial (j : Fin (n + 1)) (f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n)
    (x : EuclideanPoint (n + 1)) :
    𝔈 n (ckPartial j f x) = fderiv ℝ (fun y => 𝔈 n (f y)) x (standardBasisVector j) := by
  simp [ckPartial]

/-- `D` lowers the regularity by one. -/
theorem contDiffOn_ckPointDirac {m : ℕ} {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U)
    (hf : ContDiffOn ℝ (m + 1 : ℕ) (fun y => 𝔈 n (f y)) U) :
    ContDiffOn ℝ m (fun y => 𝔈 n (ckPointDirac f y)) U := by
  have hd : ∀ j : Fin (n + 1), ContDiffOn ℝ m (fun y => 𝔈 n (ckPartial j f y)) U := fun j => by
    simp only [coords_ckPartial]
    exact ((hf.fderiv_of_isOpen hU (by push_cast; exact le_rfl)).clm_apply contDiffOn_const)
  have hmul : ∀ (a : EuclideanCliffordAlgebra n) (j : Fin (n + 1)),
      ContDiffOn ℝ m (fun y => 𝔈 n (a * ckPartial j f y)) U := fun a j => by
    have : (fun y => 𝔈 n (a * ckPartial j f y)) =
        fun y => cliffordMulCoord n (𝔈 n a) (𝔈 n (ckPartial j f y)) := by
      funext y; rw [cliffordMulCoord_apply]
    rw [this]
    exact ((cliffordMulCoord n) (𝔈 n a)).contDiff.comp_contDiffOn (hd j)
  simp only [ckPointDirac, map_add, map_sum]
  exact (hd 0).add (ContDiffOn.sum fun i _ => hmul _ i.succ)

/-- `Dʲ` lowers the regularity by `j`. -/
theorem contDiffOn_ckPointDirac_iterate {m : ℕ} (j : ℕ)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} {U : Set (EuclideanPoint (n + 1))}
    (hU : IsOpen U) (hf : ContDiffOn ℝ (m + j : ℕ) (fun y => 𝔈 n (f y)) U) :
    ContDiffOn ℝ m (fun y => 𝔈 n (ckPointDirac^[j] f y)) U := by
  induction j generalizing f with
  | zero => simpa using hf
  | succ j ih =>
    rw [Function.iterate_succ_apply]
    exact ih (contDiffOn_ckPointDirac hU (by rwa [← add_assoc] at hf))

/-! ## The Leibniz rule for `(x₀ − a₀)ᵏ/k!` -/

/-- `∂ⱼ((y₀ − x₀)^{k+1}/(k+1)! h) = δ_{j0} ((y₀ − x₀)ᵏ/k!) h + ((y₀ − x₀)^{k+1}/(k+1)!) ∂ⱼh`. -/
theorem ckPartial_ckAxisMonomial_smul (k : ℕ) (x : EuclideanPoint (n + 1)) (j : Fin (n + 1))
    {h : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} {y : EuclideanPoint (n + 1)}
    (hh : DifferentiableAt ℝ (fun z => 𝔈 n (h z)) y) :
    ckPartial j (fun z => ckAxisMonomial (k + 1) (z - x) • h z) y =
      (ckAxisMonomial k (y - x) * standardBasisVector j 0) • h y +
        ckAxisMonomial (k + 1) (y - x) • ckPartial j h y := by
  have hp : HasFDerivAt (fun z => ckAxisMonomial (n := n) (k + 1) (z - x))
      (ckAxisMonomial k (y - x) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℝ) 0) y := by
    have := (hasFDerivAt_ckAxisMonomial_succ (n := n) k (y - x)).comp y
      ((hasFDerivAt_id y).sub_const x)
    rw [ContinuousLinearMap.comp_id] at this
    exact this
  have hfun : (fun z => 𝔈 n (ckAxisMonomial (k + 1) (z - x) • h z)) =
      fun z => ckAxisMonomial (k + 1) (z - x) • 𝔈 n (h z) := by
    funext z; rw [map_smul]
  have hd : HasFDerivAt (fun z => ckAxisMonomial (k + 1) (z - x) • 𝔈 n (h z)) _ y :=
    hp.smul hh.hasFDerivAt
  apply (𝔈 n).injective
  rw [coords_ckPartial, hfun, hd.fderiv, map_add, map_smul, map_smul, coords_ckPartial]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  rw [add_comm]

theorem standardBasisVector_succ_apply_zero (i : Fin n) :
    standardBasisVector i.succ (0 : Fin (n + 1)) = 0 :=
  Pi.single_eq_of_ne (Fin.succ_ne_zero i).symm _

/-- `D((y₀ − x₀)^{k+1}/(k+1)! h) = ((y₀ − x₀)ᵏ/k!) h + ((y₀ − x₀)^{k+1}/(k+1)!) D h`. -/
theorem ckPointDirac_ckAxisMonomial_smul (k : ℕ) (x : EuclideanPoint (n + 1))
    {h : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} {y : EuclideanPoint (n + 1)}
    (hh : DifferentiableAt ℝ (fun z => 𝔈 n (h z)) y) :
    ckPointDirac (fun z => ckAxisMonomial (k + 1) (z - x) • h z) y =
      ckAxisMonomial k (y - x) • h y + ckAxisMonomial (k + 1) (y - x) • ckPointDirac h y := by
  simp only [ckPointDirac, ckPartial_ckAxisMonomial_smul k x _ hh,
    standardBasisVector_succ_apply_zero, mul_zero, zero_smul, zero_add, mul_smul_comm,
    ← Finset.smul_sum]
  simp [standardBasisVector, smul_add, add_assoc]

/-- `((y₀ − x₀)^{k+1}/(k+1)! h) D = ((y₀ − x₀)ᵏ/k!) h + ((y₀ − x₀)^{k+1}/(k+1)!) h D`. -/
theorem ckPointRightDirac_ckAxisMonomial_smul (k : ℕ) (x : EuclideanPoint (n + 1))
    {h : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} {y : EuclideanPoint (n + 1)}
    (hh : DifferentiableAt ℝ (fun z => 𝔈 n (h z)) y) :
    ckPointRightDirac (fun z => ckAxisMonomial (k + 1) (z - x) • h z) y =
      ckAxisMonomial k (y - x) • h y + ckAxisMonomial (k + 1) (y - x) • ckPointRightDirac h y := by
  simp only [ckPointRightDirac, ckPartial_ckAxisMonomial_smul k x _ hh,
    standardBasisVector_succ_apply_zero, mul_zero, zero_smul, zero_add, smul_mul_assoc,
    ← Finset.smul_sum]
  simp [standardBasisVector, smul_add, add_assoc]

/-! ## The Cauchy–Pompeiu formula for `Dᵏ` -/

theorem ckPolyFundamentalSolution_succ_apply (k : ℕ) (z : EuclideanPoint (n + 1)) :
    ckPolyFundamentalSolution n (k + 1) z =
      ckAxisMonomial (k + 1) z • ckFundamentalSolution n z :=
  rfl

/-- **The step**: `∫ g_{k+1}(y − x) h(y) dy = ∫_{|y−c|=R} g_{k+2}(y − x) dσ_y h(y) − ∫ g_{k+2}(y − x) D h(y) dy`,
from the Cauchy–Pompeiu formula for `((y₀ − x₀)^{k+1}/(k+1)!) h`, which vanishes at `x`. -/
theorem integral_ckPolyFundamentalSolution_sub_mul {c x : EuclideanPoint (n + 1)} {R : ℝ}
    (hx : x ∈ euclideanBall c R) {h : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U) (hsub : euclideanClosedBall c R ⊆ U)
    (hh : ContDiffOn ℝ 1 (fun y => 𝔈 n (h y)) U) (k : ℕ) :
    ∫ y in euclideanBall c R, 𝔈 n (ckPolyFundamentalSolution n k (y - x) * h y) =
      ckBallFlux c R (fun y => ckPolyFundamentalSolution n (k + 1) (y - x)) h -
        ∫ y in euclideanBall c R,
          𝔈 n (ckPolyFundamentalSolution n (k + 1) (y - x) * ckPointDirac h y) := by
  have hp : ContDiff ℝ 1 (fun y => ckAxisMonomial (n := n) (k + 1) (y - x)) :=
    ((contDiff_ckAxisMonomial (k + 1)).of_le (by simp)).comp (contDiff_id.sub contDiff_const)
  have hH : ContDiffOn ℝ 1 (fun y => 𝔈 n (ckAxisMonomial (k + 1) (y - x) • h y)) U := by
    simp only [map_smul]
    exact hp.contDiffOn.smul hh
  have hCP := ckCoords_eq_ckBallFlux_sub hx hU hsub hH
  rw [sub_self, ckAxisMonomial_succ_apply_zero, zero_smul, map_zero] at hCP
  have hflux : ckBallFlux c R (fun y => ckFundamentalSolution n (y - x))
      (fun y => ckAxisMonomial (k + 1) (y - x) • h y) =
      ckBallFlux c R (fun y => ckPolyFundamentalSolution n (k + 1) (y - x)) h := by
    rw [ckBallFlux, ckBallFlux]
    refine integral_congr_ae (.of_forall fun u => ?_)
    dsimp only
    rw [ckPolyFundamentalSolution_succ_apply, mul_smul_comm, smul_mul_assoc, smul_mul_assoc]
  have hcont : ∀ {F : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n},
      ContDiffOn ℝ 0 (fun y => 𝔈 n (F y)) U →
      ContinuousOn (fun y => 𝔈 n (F y)) (euclideanClosedBall c R) := fun hF =>
    hF.continuousOn.mono hsub
  have hDh : ContDiffOn ℝ 0 (fun y => 𝔈 n (ckPointDirac h y)) U :=
    contDiffOn_ckPointDirac (m := 0) hU (by simpa using hh)
  have hvol : ∫ y in euclideanBall c R,
      𝔈 n (ckFundamentalSolution n (y - x) *
        ckPointDirac (fun z => ckAxisMonomial (k + 1) (z - x) • h z) y) =
      (∫ y in euclideanBall c R, 𝔈 n (ckPolyFundamentalSolution n k (y - x) * h y)) +
        ∫ y in euclideanBall c R,
          𝔈 n (ckPolyFundamentalSolution n (k + 1) (y - x) * ckPointDirac h y) := by
    rw [← integral_add (integrableOn_ckPolyFundamentalSolution_sub_mul k
        (hcont (hh.of_le (by norm_num))))
      (integrableOn_ckPolyFundamentalSolution_sub_mul (k + 1) (hcont hDh))]
    refine setIntegral_congr_fun (measurableSet_euclideanBall c R) fun y hy => ?_
    have hyU := hsub (euclideanBall_subset_euclideanClosedBall c R hy)
    have hhd := (hh.differentiableOn one_ne_zero y hyU).differentiableAt (hU.mem_nhds hyU)
    rw [ckPointDirac_ckAxisMonomial_smul k x hhd, mul_add, mul_smul_comm, mul_smul_comm, ← map_add,
      ckPolyFundamentalSolution, ckPolyFundamentalSolution_succ_apply, smul_mul_assoc,
      smul_mul_assoc]
  rw [hflux, hvol] at hCP
  rw [eq_comm, sub_eq_zero] at hCP
  rw [hCP]
  abel

/-- **The Cauchy–Pompeiu formula for `D^{k+1}`** on a ball:
`f(x) = ∑_{j ≤ k} (−1)ʲ ∫_{|y−c|=R} g_{j+1}(y − x) dσ_y Dʲf(y) + (−1)^{k+1} ∫_{|y−c|<R} g_{k+1}(y − x) D^{k+1}f(y) dy`
for `f` of class `C^{k+1}` near the closed ball; [Bra76a, Theorem 4.1] is its case `D^{k+1}f = 0`. -/
theorem ckCoords_eq_sum_ckBallFlux_add (k : ℕ) {c x : EuclideanPoint (n + 1)} {R : ℝ}
    (hx : x ∈ euclideanBall c R) {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U) (hsub : euclideanClosedBall c R ⊆ U)
    (hf : ContDiffOn ℝ (k + 1 : ℕ) (fun y => 𝔈 n (f y)) U) :
    𝔈 n (f x) = ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j •
        ckBallFlux c R (fun y => ckPolyFundamentalSolution n j (y - x)) (ckPointDirac^[j] f) +
      (-1 : ℝ) ^ (k + 1) • ∫ y in euclideanBall c R,
        𝔈 n (ckPolyFundamentalSolution n k (y - x) * ckPointDirac^[k + 1] f y) := by
  induction k with
  | zero =>
    rw [ckCoords_eq_ckBallFlux_sub hx hU hsub (by simpa using hf)]
    simp [ckPolyFundamentalSolution_zero, sub_eq_add_neg]
  | succ k ih =>
    have hh : ContDiffOn ℝ 1 (fun y => 𝔈 n (ckPointDirac^[k + 1] f y)) U :=
      contDiffOn_ckPointDirac_iterate (m := 1) (k + 1) hU
        (by rw [show 1 + (k + 1) = k + 1 + 1 by omega]; exact hf)
    rw [ih (hf.of_le (by exact_mod_cast Nat.le_succ _)),
      integral_ckPolyFundamentalSolution_sub_mul hx hU hsub hh k, Finset.sum_range_succ _ (k + 1),
      Function.iterate_succ' ckPointDirac (k + 1)]
    rw [smul_sub, pow_succ (-1 : ℝ) (k + 1), mul_neg_one, neg_smul, sub_eq_add_neg, add_assoc]
    rfl

/-- **Cauchy's formula for (k)-monogenic functions** [Bra76a, Theorem 4.1], on a ball: for
`D^{k+1}f = 0` near the closed ball,
`f(x) = ∑_{j ≤ k} (−1)ʲ ∫_{|y−c|=R} g_{j+1}(y − x) dσ_y Dʲf(y)`. -/
theorem ckCoords_eq_sum_ckBallFlux (k : ℕ) {c x : EuclideanPoint (n + 1)} {R : ℝ}
    (hx : x ∈ euclideanBall c R) {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U) (hsub : euclideanClosedBall c R ⊆ U)
    (hf : ContDiffOn ℝ (k + 1 : ℕ) (fun y => 𝔈 n (f y)) U)
    (hD : EqOn (ckPointDirac^[k + 1] f) 0 U) :
    𝔈 n (f x) = ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j •
        ckBallFlux c R (fun y => ckPolyFundamentalSolution n j (y - x)) (ckPointDirac^[j] f) := by
  rw [ckCoords_eq_sum_ckBallFlux_add k hx hU hsub hf,
    setIntegral_congr_fun (measurableSet_euclideanBall c R) (g := fun _ => 0) fun y hy => by
      simp [hD (hsub (euclideanBall_subset_euclideanClosedBall c R hy))]]
  simp

/-! ## Green's identity for `Dᵏ` -/

/-- The right operator lowers the regularity by one. -/
theorem contDiffOn_ckPointRightDirac {m : ℕ}
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} {U : Set (EuclideanPoint (n + 1))}
    (hU : IsOpen U) (hf : ContDiffOn ℝ (m + 1 : ℕ) (fun y => 𝔈 n (f y)) U) :
    ContDiffOn ℝ m (fun y => 𝔈 n (ckPointRightDirac f y)) U := by
  have hd : ∀ j : Fin (n + 1), ContDiffOn ℝ m (fun y => 𝔈 n (ckPartial j f y)) U := fun j => by
    simp only [coords_ckPartial]
    exact ((hf.fderiv_of_isOpen hU (by push_cast; exact le_rfl)).clm_apply contDiffOn_const)
  have hmul : ∀ (a : EuclideanCliffordAlgebra n) (j : Fin (n + 1)),
      ContDiffOn ℝ m (fun y => 𝔈 n (ckPartial j f y * a)) U := fun a j => by
    have : (fun y => 𝔈 n (ckPartial j f y * a)) =
        fun y => (cliffordMulCoord n).flip (𝔈 n a) (𝔈 n (ckPartial j f y)) := by
      funext y; rw [ContinuousLinearMap.flip_apply, cliffordMulCoord_apply]
    rw [this]
    exact ((cliffordMulCoord n).flip (𝔈 n a)).contDiff.comp_contDiffOn (hd j)
  simp only [ckPointRightDirac, map_add, map_sum]
  exact (hd 0).add (ContDiffOn.sum fun i _ => hmul _ i.succ)

theorem contDiffOn_ckPointRightDirac_iterate {m : ℕ} (j : ℕ)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} {U : Set (EuclideanPoint (n + 1))}
    (hU : IsOpen U) (hf : ContDiffOn ℝ (m + j : ℕ) (fun y => 𝔈 n (f y)) U) :
    ContDiffOn ℝ m (fun y => 𝔈 n (ckPointRightDirac^[j] f y)) U := by
  induction j generalizing f with
  | zero => simpa using hf
  | succ j ih =>
    rw [Function.iterate_succ_apply]
    exact ih (contDiffOn_ckPointRightDirac hU (by rwa [← add_assoc] at hf))

/-- A product of functions continuous near the closed ball is integrable on the ball. -/
theorem integrableOn_euclideanBall_mul {c : EuclideanPoint (n + 1)} {R : ℝ}
    {g f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hg : ContinuousOn (fun y => 𝔈 n (g y)) (euclideanClosedBall c R))
    (hf : ContinuousOn (fun y => 𝔈 n (f y)) (euclideanClosedBall c R)) :
    IntegrableOn (fun y => 𝔈 n (g y * f y)) (euclideanBall c R) := by
  have h := integrableOn_bilin_continuousOn (cliffordMulCoord n)
    (hg.integrableOn_compact (isCompact_euclideanClosedBall c R)) hf
    (isCompact_euclideanClosedBall c R) (isCompact_euclideanClosedBall c R).measurableSet le_rfl
  simpa only [cliffordMulCoord_apply] using
    h.mono_set (euclideanBall_subset_euclideanClosedBall c R)

theorem sum_range_neg_one_pow_smul_add {V : Type*} [AddCommGroup V] [Module ℝ V] (a : ℕ → V)
    (k : ℕ) : ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j • (a j + a (j + 1)) =
      a 0 + (-1 : ℝ) ^ k • a (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, pow_succ, smul_add, mul_neg_one, neg_smul]
    abel

/-- **Green's identity for `D^{k+1}`** [Bra76a, Theorem 2.2], on a ball:
`∑_{j ≤ k} (−1)ʲ ∫_{|y−c|=R} g D^{k−j} dσ Dʲf = ∫_{|y−c|<R} ((g D^{k+1}) f + (−1)ᵏ g (D^{k+1} f))`
for `g`, `f` of class `C^{k+1}` near the closed ball. -/
theorem sum_ckBallFlux_eq_integral (k : ℕ) {c : EuclideanPoint (n + 1)} {R : ℝ} (hR : 0 < R)
    {g f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} {U : Set (EuclideanPoint (n + 1))}
    (hU : IsOpen U) (hsub : euclideanClosedBall c R ⊆ U)
    (hg : ContDiffOn ℝ (k + 1 : ℕ) (fun y => 𝔈 n (g y)) U)
    (hf : ContDiffOn ℝ (k + 1 : ℕ) (fun y => 𝔈 n (f y)) U) :
    ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j •
        ckBallFlux c R (ckPointRightDirac^[k - j] g) (ckPointDirac^[j] f) =
      (∫ y in euclideanBall c R, 𝔈 n (ckPointRightDirac^[k + 1] g y * f y)) +
        (-1 : ℝ) ^ k • ∫ y in euclideanBall c R, 𝔈 n (g y * ckPointDirac^[k + 1] f y) := by
  set a : ℕ → EuclideanCliffordCoordinates n := fun j =>
    ∫ y in euclideanBall c R, 𝔈 n (ckPointRightDirac^[k + 1 - j] g y * ckPointDirac^[j] f y)
    with ha
  have hreg : ∀ {m j : ℕ}, m + j ≤ k + 1 →
      ContDiffOn ℝ m (fun y => 𝔈 n (ckPointRightDirac^[j] g y)) U ∧
        ContDiffOn ℝ m (fun y => 𝔈 n (ckPointDirac^[j] f y)) U := fun {m j} hmj =>
    ⟨contDiffOn_ckPointRightDirac_iterate j hU (hg.of_le (by exact_mod_cast hmj)),
      contDiffOn_ckPointDirac_iterate j hU (hf.of_le (by exact_mod_cast hmj))⟩
  have hcont : ∀ {F : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n},
      ContDiffOn ℝ 0 (fun y => 𝔈 n (F y)) U →
      ContinuousOn (fun y => 𝔈 n (F y)) (euclideanClosedBall c R) := fun hF =>
    hF.continuousOn.mono hsub
  have hterm : ∀ j ∈ Finset.range (k + 1),
      ckBallFlux c R (ckPointRightDirac^[k - j] g) (ckPointDirac^[j] f) = a j + a (j + 1) := by
    intro j hj
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have h1 : ContinuousOn (fun y => 𝔈 n (ckPointRightDirac (ckPointRightDirac^[k - j] g) y))
        (euclideanClosedBall c R) := by
      have := hcont (F := ckPointRightDirac^[k - j + 1] g) (hreg (m := 0) (by omega)).1
      rwa [Function.iterate_succ_apply'] at this
    have h2 : ContinuousOn (fun y => 𝔈 n (ckPointDirac (ckPointDirac^[j] f) y))
        (euclideanClosedBall c R) := by
      have := hcont (F := ckPointDirac^[j + 1] f) (hreg (m := 0) (by omega)).2
      rwa [Function.iterate_succ_apply'] at this
    rw [ckBallFlux_eq_integral hR hU hsub (hreg (m := 1) (by omega)).1
      (hreg (m := 1) (by omega)).2,
      setIntegral_congr_fun (measurableSet_euclideanBall c R) fun y _ => map_add (𝔈 n) _ _,
      integral_add (integrableOn_euclideanBall_mul h1 (hcont (hreg (m := 0) (by omega)).2))
        (integrableOn_euclideanBall_mul (hcont (hreg (m := 0) (by omega)).1) h2), ha]
    dsimp only
    rw [show k + 1 - j = k - j + 1 by omega, show k + 1 - (j + 1) = k - j by omega,
      Function.iterate_succ_apply', Function.iterate_succ_apply']
  rw [Finset.sum_congr rfl fun j hj => by rw [hterm j hj], sum_range_neg_one_pow_smul_add, ha]
  simp

/-- **Corollary 2.2** of [Bra76a], on a ball: for `g` right and `f` left `(k+1)`-monogenic near
the closed ball, `∑_{j ≤ k} (−1)ʲ ∫_{|y−c|=R} g D^{k−j} dσ Dʲf = 0`. -/
theorem sum_ckBallFlux_eq_zero (k : ℕ) {c : EuclideanPoint (n + 1)} {R : ℝ} (hR : 0 < R)
    {g f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} {U : Set (EuclideanPoint (n + 1))}
    (hU : IsOpen U) (hsub : euclideanClosedBall c R ⊆ U)
    (hg : ContDiffOn ℝ (k + 1 : ℕ) (fun y => 𝔈 n (g y)) U)
    (hf : ContDiffOn ℝ (k + 1 : ℕ) (fun y => 𝔈 n (f y)) U)
    (hgD : EqOn (ckPointRightDirac^[k + 1] g) 0 U) (hfD : EqOn (ckPointDirac^[k + 1] f) 0 U) :
    ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j •
        ckBallFlux c R (ckPointRightDirac^[k - j] g) (ckPointDirac^[j] f) = 0 := by
  rw [sum_ckBallFlux_eq_integral k hR hU hsub hg hf,
    setIntegral_congr_fun (measurableSet_euclideanBall c R) (g := fun _ => 0) fun y hy => by
      rw [hgD (hsub (euclideanBall_subset_euclideanClosedBall c R hy))]; simp,
    setIntegral_congr_fun (measurableSet_euclideanBall c R)
      (f := fun y => 𝔈 n (g y * ckPointDirac^[k + 1] f y)) (g := fun _ => 0) fun y hy => by
      dsimp only
      rw [hfD (hsub (euclideanBall_subset_euclideanClosedBall c R hy))]; simp]
  simp

end CliffordAnalysis
