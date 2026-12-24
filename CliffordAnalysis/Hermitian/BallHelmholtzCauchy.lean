/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hermitian.HelmholtzMatrixFunctions

/-!
# The Cauchy integrals of [ABBDeSS12b] on the ball as operators, and their boundary values

The Cauchy integrals and the boundary values of a concrete `ClassicalAnalysis.RiemannCalculus` for
R. Abreu Blaya, J. Bory Reyes, F. Brackx, H. De Schepper and F. Sommen, *Boundary value problems
associated to a Hermitian Helmholtz equation* [ABBDeSS12b], on the unit ball `B` of `ℝ^{2n}` (the
paper's `n` written `n + 1`), with boundary data in `C^{0,ν}(S)` (`SphereHolder n ν`), `0 < ν < 1`,
`n ≥ 2` (the library's `n ≥ 1`), `k ≠ 0`. The function spaces are `smoothMatFun Ω` of
`Hermitian/HelmholtzMatrixFunctions.lean` for `Ω = B` and `Ω = ℝ^{2n} ∖ B̄`.

* **Linearity and smoothness off `S`.** `C^K_Γ` and `C_Γ` are complex-linear in continuous
  densities off `∂Γ` (`helmMatrixCauchyOut_add_smul`, `matrixCauchy_add_smul`); `C_Γ[G₁₂]` is `C^∞`
  off `∂Γ` (`partsSmoothOn_matrixCauchy`: through [BDKDeS08, (4.4)] `C_Γ = ½c(C[g₁ − g₂] +
  C|[g₁ + g₂], …)`, the Euclidean Cauchy integral `C` being monogenic off `∂Γ` and `C|` its
  rotation), as `C^K_Γ[G₁₂]` is (`partsSmoothOn_helmMatrixCauchyOut`).
* **The operators.** `C^K_Γ` and `C_Γ` of `G₁₂ ∈ C^{0,ν}(S)` restricted to `B` and to the exterior,
  as linear maps into `smoothMatFun` (`ballCp`, `ballCm`, `ballC0p`, `ballC0m`, built with
  `smoothMatFun.ofFamily`); `C^K_Γ[G₁₂]` is a null solution of `𝒟^𝒦` (`matDiracK_ballCp`,
  `matDiracK_ballCm`).
* **Boundary values.** `u` has the boundary value `f ∈ C^{0,ν}(S)` from `Ω` when `u(Y) → f(U)` as
  `Y → U ∈ S` in `Ω` (`HasBallTrace`), unique from either side (`HasBallTrace.unique`); the
  functions with such a boundary value form a submodule (`traceSubmodule`), on which the boundary
  value is linear (`traceOn`), extended to `smoothMatFun Ω` along a complement (`ballBV`,
  `ballBV_eq`).
* **[ABBDeSS12b, Proposition 5] and Theorem 3 as boundary values.** `C^K_Γ[G₁₂]` has the boundary
  values `P^±_K G₁₂ = P^± G₁₂ + W G₁₂` (`hasBallTrace_ballCp`, `hasBallTrace_ballCm`), `C_Γ[G₁₂]` the
  values `P^± G₁₂` (`hasBallTrace_ballC0p`, `hasBallTrace_ballC0m`); so
  `[C_Γ G₁₂]^± = c(±½G₁₂ + ½H_Γ G₁₂)` and `[C^K_Γ G₁₂ − C_Γ G₁₂]^± = W G₁₂` (`ballBV_ballC0p`,
  `ballBV_ballC0m`, `ballBV_ballCp_sub`, `ballBV_ballCm_sub`): the fields `plemelj0_plus`,
  `plemelj0_minus`, `weak_plus`, `weak_minus` of the calculus.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology ClassicalAnalysis
open scoped TensorProduct NNReal

namespace CliffordAnalysis

variable {n : ℕ}

local notation "ℛ" => EuclideanCliffordAlgebra (n + 1 + n + 1)
local notation "𝔸" => ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + 1 + n + 1)
local notation "𝔼" => EuclideanPoint (n + 1 + n + 1)
local notation "𝔼₂" => EuclideanSpace ℝ (Fin (n + 1 + n + 1))
local notation "𝕍" => CircVal (n + 1 + n + 1)
local notation "𝔮" => CliffordOpAlg.equiv (n + 1 + n + 1)
local notation "𝔈" => euclideanCliffordCoordinateEquiv (n + 1 + n + 1)
local notation "𝔢" => euclideanSpaceEquiv (n + 1 + n + 1)
local notation "𝔹" => unitBallDomain (n + 1 + n + 1)
local notation "𝕊ₛ" => Metric.sphere (0 : 𝔼₂) 1

/-! ## Linearity and smoothness of the Cauchy integrals off `∂Γ` -/

section Linear

variable {D : SmoothDomain (n + 1 + n + 1)} {k : ℝ}

/-- **`C^K_Γ` is complex-linear in continuous densities** off `∂Γ`: `C^K_Γ = C_Γ + W`, both linear,
`n ≥ 2` (the library's `n ≥ 1`), `k ≠ 0`. -/
theorem helmMatrixCauchyOut_add_smul (hn : 1 ≤ n) (hk : k ≠ 0) {g₁ g₂ h₁ h₂ : 𝔼₂ → 𝔸}
    (hg₁ : CCont D.boundary g₁) (hg₂ : CCont D.boundary g₂) (hh₁ : CCont D.boundary h₁)
    (hh₂ : CCont D.boundary h₂) (z : ℂ) {Y : 𝔼} (hY : Y ∉ domainBoundary D) :
    helmMatrixCauchyOut n D k (fun ζ => g₁ ζ + z • h₁ ζ) (fun ζ => g₂ ζ + z • h₂ ζ) Y =
      helmMatrixCauchyOut n D k g₁ g₂ Y + z • helmMatrixCauchyOut n D k h₁ h₂ Y := by
  rw [helmMatrixCauchyOut_eq_add hn hk (hg₁.add (hh₁.smul z)) (hg₂.add (hh₂.smul z)) hY,
    helmMatrixCauchyOut_eq_add hn hk hg₁ hg₂ hY, helmMatrixCauchyOut_eq_add hn hk hh₁ hh₂ hY,
    matrixCauchy_add_smul hg₁ hg₂ hh₁ hh₂ z hY, helmWeakOut_add_smul hn hk hg₁ hg₂ hh₁ hh₂ z Y]
  module

private theorem partsSmoothOn_cplxCauchy {g : 𝔼₂ → 𝔸} (hg : CCont D.boundary g) :
    PartsSmoothOn (cplxCauchy D g) (domainBoundary D)ᶜ ∧
      PartsSmoothOn (cplxTwistedCauchy D g) (domainBoundary D)ᶜ := by
  have hU : IsOpen (domainBoundary D)ᶜ := (isClosed_domainBoundary D).isOpen_compl
  have hC : ∀ {f : 𝔼₂ → ℛ}, ContinuousOn (fun ζ => 𝔈 (f ζ)) D.boundary →
      CliffordSmoothOn (hypersurfaceCauchy D f) (domainBoundary D)ᶜ := fun hf =>
    ((smoothMonogenicOnNhd_iff_of_isOpen hU).1
      (smoothMonogenicOnNhd_hypersurfaceCauchy D (by omega) (D.integrable_of_continuousOn hf))).1
  have hR : ∀ {f : 𝔼₂ → ℛ}, ContinuousOn (fun ζ => 𝔈 (f ζ)) D.boundary →
      CliffordSmoothOn (rotCauchy D (sJSpin n) f) (domainBoundary D)ᶜ := fun {f} hf => by
    have h := cliffordSmoothOn_spinAd_comp (sJSpin n)
      (hC (f := fun ζ => spinAd (star (sJSpin n)) (f ζ)) (continuousOn_coord_spinAd _ hf))
    exact h.congr fun Y _ => (rotCauchy_eq _ _ _).symm
  refine ⟨⟨(hC hg.1).congr fun Y _ => ?_, (hC hg.2).congr fun Y _ => ?_⟩,
    ⟨(hR hg.1).congr fun Y _ => ?_, (hR hg.2).congr fun Y _ => ?_⟩⟩ <;>
    simp [reF, imF, cplxCauchy, cplxTwistedCauchy]

/-- **`C_Γ[G₁₂]` is `C^∞` off `∂Γ`**, for densities with continuous parts on `∂Γ`: through
[BDKDeS08, (4.4)], the Euclidean Cauchy integral being monogenic off `∂Γ` and `C|` its rotation. -/
theorem partsSmoothOn_matrixCauchy {g₁ g₂ : 𝔼₂ → 𝔸} (hg₁ : CCont D.boundary g₁)
    (hg₂ : CCont D.boundary g₂) :
    PartsSmoothOn (fun Y => (matrixCauchy D g₁ g₂ Y).1) (domainBoundary D)ᶜ ∧
      PartsSmoothOn (fun Y => (matrixCauchy D g₁ g₂ Y).2) (domainBoundary D)ᶜ := by
  obtain ⟨hA, -⟩ := partsSmoothOn_cplxCauchy (hg₁.sub hg₂)
  obtain ⟨-, hB⟩ := partsSmoothOn_cplxCauchy (hg₁.add hg₂)
  exact ⟨((hA.add hB).const_smul (hermConst n / 2)).congr fun Y hY => by
      rw [matrixCauchy_eq hg₁.1 hg₁.2 hg₂.1 hg₂.2 hY],
    ((hA.neg.add hB).const_smul (hermConst n / 2)).congr fun Y hY => by
      rw [matrixCauchy_eq hg₁.1 hg₁.2 hg₂.1 hg₂.2 hY]⟩

end Linear

/-! ## Convergence in `CircVal` -/

section Convergence

private theorem tendsto_equiv_of_tendstoC {α : Type*} {l : Filter α} {F : α → 𝔸} {v : 𝔸}
    (h : TendstoC F l v) : Tendsto (fun a => 𝔮 (F a)) l (𝓝 (𝔮 v)) := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_le_coord (n := n)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h₁ := (tendsto_iff_norm_sub_tendsto_zero.1 h.1)
  have h₂ := (tendsto_iff_norm_sub_tendsto_zero.1 h.2)
  refine squeeze_zero (fun _ => norm_nonneg _) (fun a => ?_)
    (by simpa using (h₁.add h₂).const_mul C)
  rw [← map_sub]
  refine (hC _).trans (le_of_eq ?_)
  simp only [map_sub]

/-- **Convergence of the diagonal coordinates** from the convergence of the coordinates of the
parts of both entries of the first row. -/
private theorem tendsto_circDiag_of_tendstoC {α : Type*} {l : Filter α} {F₁ F₂ : α → 𝔸} {v₁ v₂ : 𝔸}
    (h₁ : TendstoC F₁ l v₁) (h₂ : TendstoC F₂ l v₂) :
    Tendsto (fun a => circDiag (F₁ a, F₂ a)) l (𝓝 (circDiag (v₁, v₂))) :=
  (tendsto_equiv_of_tendstoC (h₁.add h₂)).prodMk_nhds
    (tendsto_equiv_of_tendstoC (by simpa only [sub_eq_add_neg] using h₁.add h₂.neg))

end Convergence

/-! ## Boundary values -/

section Trace

variable {ν : ℝ≥0} {Ω : Set (EuclideanPoint (n + 1 + n + 1))}

/-- **`u` has the boundary value `f ∈ C^{0,ν}(S)` from `Ω`**: `u(Y) → f(U)` as `Y → U ∈ S`,
`Y ∈ Ω`. -/
def HasBallTrace (Ω : Set 𝔼) (u : 𝔼 → 𝕍) (f : SphereHolder n ν) : Prop :=
  ∀ U : 𝕊ₛ, Tendsto u (𝓝[Ω] (𝔢 U)) (𝓝 (f U))

/-- The points of the sphere are limits of points of `Ω` (for `Ω = B` and `Ω = ℝ^{2n} ∖ B̄`). -/
def IsBallSide (Ω : Set 𝔼) : Prop := ∀ U : 𝕊ₛ, (𝓝[Ω] (𝔢 U)).NeBot

theorem isBallSide_inner : IsBallSide (domainInner 𝔹) := fun U => by
  rw [← mem_closure_iff_nhdsWithin_neBot, closure_domainInner_eq_union]
  refine Or.inr ((mem_domainBoundary_euclideanSpaceEquiv 𝔹).2 ?_)
  rw [boundary_unitBallDomain]; exact U.2

theorem isBallSide_outer : IsBallSide (domainOuter 𝔹) := fun U => by
  rw [← mem_closure_iff_nhdsWithin_neBot, closure_domainOuter_eq_union]
  refine Or.inr ((mem_domainBoundary_euclideanSpaceEquiv 𝔹).2 ?_)
  rw [boundary_unitBallDomain]; exact U.2

/-- The boundary value is unique. -/
theorem HasBallTrace.unique (hΩ : IsBallSide Ω) {u : 𝔼 → 𝕍} {f g : SphereHolder n ν}
    (hf : HasBallTrace Ω u f) (hg : HasBallTrace Ω u g) : f = g :=
  HolderSpace.ext fun U => haveI := hΩ U; tendsto_nhds_unique (hf U) (hg U)

theorem HasBallTrace.add {u v : 𝔼 → 𝕍} {f g : SphereHolder n ν} (hf : HasBallTrace Ω u f)
    (hg : HasBallTrace Ω v g) : HasBallTrace Ω (u + v) (f + g) := fun U => by
  rw [HolderSpace.add_apply]; exact (hf U).add (hg U)

theorem HasBallTrace.sub {u v : 𝔼 → 𝕍} {f g : SphereHolder n ν} (hf : HasBallTrace Ω u f)
    (hg : HasBallTrace Ω v g) : HasBallTrace Ω (u - v) (f - g) := fun U => by
  rw [HolderSpace.sub_apply]; exact (hf U).sub (hg U)

theorem HasBallTrace.const_smul {u : 𝔼 → 𝕍} {f : SphereHolder n ν} (hf : HasBallTrace Ω u f)
    (z : ℂ) : HasBallTrace Ω (z • u) (z • f) := fun U => by
  rw [HolderSpace.smul_apply]; exact (hf U).const_smul z

theorem HasBallTrace.congr {u v : 𝔼 → 𝕍} {f : SphereHolder n ν} (hf : HasBallTrace Ω u f)
    (h : ∀ x ∈ Ω, u x = v x) : HasBallTrace Ω v f := fun U =>
  (hf U).congr' (eventually_nhdsWithin_of_forall h)

/-- The constant circulant matrices act continuously on `CircVal`. -/
private theorem continuous_circVal_smul (a : ℂ × ℂ) : Continuous fun x : 𝕍 => a • x := by
  simp only [Algebra.smul_def]
  exact continuous_const.mul continuous_id

theorem HasBallTrace.smulA {u : 𝔼 → 𝕍} {f : SphereHolder n ν} (hf : HasBallTrace Ω u f)
    (a : ℂ × ℂ) : HasBallTrace Ω (a • u) (a • f) := fun U => by
  rw [HolderSpace.smul_apply]
  exact ((continuous_circVal_smul a).tendsto _).comp (hf U)

/-- **The functions with a boundary value in `C^{0,ν}(S)` from `Ω`**, a submodule of
`smoothMatFun Ω` over the constant circulant matrices. -/
def traceSubmoduleA (Ω : Set 𝔼) (ν : ℝ≥0) : Submodule (ℂ × ℂ) (smoothMatFun Ω) where
  carrier := {u | ∃ f : SphereHolder n ν, HasBallTrace Ω u f}
  add_mem' := fun ⟨f, hf⟩ ⟨g, hg⟩ => ⟨f + g, hf.add hg⟩
  zero_mem' := ⟨0, fun U => by rw [HolderSpace.zero_apply]; exact tendsto_const_nhds⟩
  smul_mem' a _ := fun ⟨f, hf⟩ => ⟨a • f, hf.smulA a⟩

/-- **The functions with a boundary value in `C^{0,ν}(S)` from `Ω`**, a complex subspace of
`smoothMatFun Ω`. -/
def traceSubmodule (Ω : Set 𝔼) (ν : ℝ≥0) : Submodule ℂ (smoothMatFun Ω) :=
  (traceSubmoduleA Ω ν).restrictScalars ℂ

/-- **The boundary value** on the functions that have one. -/
def traceOn (hΩ : IsBallSide Ω) : traceSubmoduleA Ω ν →ₗ[ℂ × ℂ] SphereHolder n ν where
  toFun u := u.2.choose
  map_add' u v := HasBallTrace.unique hΩ (u + v).2.choose_spec (u.2.choose_spec.add v.2.choose_spec)
  map_smul' a u := HasBallTrace.unique hΩ (a • u).2.choose_spec (u.2.choose_spec.smulA a)

private theorem traceOn_eq (hΩ : IsBallSide Ω) (u : traceSubmoduleA Ω ν) {f : SphereHolder n ν}
    (hf : HasBallTrace Ω u f) : traceOn hΩ u = f :=
  HasBallTrace.unique hΩ u.2.choose_spec hf

/-- The boundary value extended along a complement invariant under the constant circulant
matrices (`ℂ × ℂ` is semisimple). -/
def ballBVA (hΩ : IsBallSide Ω) : smoothMatFun Ω →ₗ[ℂ × ℂ] SphereHolder n ν :=
  traceOn hΩ ∘ₗ Submodule.projectionOnto (traceSubmoduleA Ω ν)
    (exists_isCompl (traceSubmoduleA Ω ν)).choose (exists_isCompl (traceSubmoduleA Ω ν)).choose_spec

variable (ν) in
/-- **The boundary value `[·]^±`** on `smoothMatFun Ω`: the boundary value on the functions that
have one, extended along a complement invariant under the constant circulant matrices. -/
def ballBV (hΩ : IsBallSide Ω) : smoothMatFun Ω →ₗ[ℂ] SphereHolder n ν :=
  (ballBVA hΩ).restrictScalars ℂ

/-- `ballBV` is the boundary value of every function that has one. -/
theorem ballBV_eq (hΩ : IsBallSide Ω) {u : smoothMatFun Ω} {f : SphereHolder n ν}
    (hf : HasBallTrace Ω u f) : ballBV ν hΩ u = f := by
  have hu : u ∈ traceSubmoduleA Ω ν := ⟨f, hf⟩
  rw [ballBV, LinearMap.restrictScalars_apply, ballBVA, LinearMap.comp_apply,
    Submodule.projectionOnto_apply_left _ ⟨u, hu⟩]
  exact traceOn_eq hΩ _ hf

/-- **The boundary value commutes with the constant circulant matrices** (the fields `bvp_smul`,
`bvm_smul`). -/
theorem ballBV_smul (hΩ : IsBallSide Ω) (a : ℂ × ℂ) (u : smoothMatFun Ω) :
    ballBV ν hΩ (a • u) = a • ballBV ν hΩ u :=
  (ballBVA hΩ).map_smul a u

end Trace

/-! ## The Cauchy integrals on the ball -/

section Ball

variable {k : ℝ} {ν : ℝ≥0}

variable (k) in
/-- `C^K_Γ[G₁₂]` on the ball for `G₁₂ ∈ C^{0,ν}(S)`, in diagonal coordinates. -/
def ballCauchyK (f : SphereHolder n ν) : 𝔼 → 𝕍 :=
  fun Y => circDiag (helmMatrixCauchyOut n 𝔹 k (sphereRow f).1 (sphereRow f).2 Y)

/-- `C_Γ[G₁₂]` on the ball for `G₁₂ ∈ C^{0,ν}(S)`, in diagonal coordinates. -/
def ballCauchy0 (f : SphereHolder n ν) : 𝔼 → 𝕍 :=
  fun Y => circDiag (matrixCauchy 𝔹 (sphereRow f).1 (sphereRow f).2 Y)

/-- The diagonal coordinates of a smooth first row are smooth. -/
theorem partsSmoothOn_diag_circDiag {g₁ g₂ : 𝔼 → 𝔸} {S : Set 𝔼} (h₁ : PartsSmoothOn g₁ S)
    (h₂ : PartsSmoothOn g₂ S) :
    PartsSmoothOn (diagFst fun Y => circDiag (g₁ Y, g₂ Y)) S ∧
      PartsSmoothOn (diagSnd fun Y => circDiag (g₁ Y, g₂ Y)) S := by
  rw [diagFst_circDiag, diagSnd_circDiag]
  exact ⟨h₁.add h₂, (h₁.add h₂.neg).congr fun Y _ => sub_eq_add_neg _ _⟩

theorem ballCauchyK_smooth (hk : k ≠ 0) (hν : 0 < ν) (f : SphereHolder n ν) :
    PartsSmoothOn (diagFst (ballCauchyK k f)) (domainBoundary 𝔹)ᶜ ∧
      PartsSmoothOn (diagSnd (ballCauchyK k f)) (domainBoundary 𝔹)ᶜ :=
  partsSmoothOn_diag_circDiag (partsSmoothOn_helmMatrixCauchyOut hk (cCont_sphereRow hν f).1
      (cCont_sphereRow hν f).2).1
    (partsSmoothOn_helmMatrixCauchyOut hk (cCont_sphereRow hν f).1 (cCont_sphereRow hν f).2).2

theorem ballCauchy0_smooth (hν : 0 < ν) (f : SphereHolder n ν) :
    PartsSmoothOn (diagFst (ballCauchy0 f)) (domainBoundary 𝔹)ᶜ ∧
      PartsSmoothOn (diagSnd (ballCauchy0 f)) (domainBoundary 𝔹)ᶜ :=
  partsSmoothOn_diag_circDiag (partsSmoothOn_matrixCauchy (cCont_sphereRow hν f).1 (cCont_sphereRow hν f).2).1
    (partsSmoothOn_matrixCauchy (cCont_sphereRow hν f).1 (cCont_sphereRow hν f).2).2

theorem ballCauchyK_add_smul (hn : 1 ≤ n) (hk : k ≠ 0) (hν : 0 < ν) (f g : SphereHolder n ν)
    (z : ℂ) {Y : 𝔼} (hY : Y ∉ domainBoundary 𝔹) :
    ballCauchyK k (f + z • g) Y = ballCauchyK k f Y + z • ballCauchyK k g Y := by
  obtain ⟨e₁, e₂⟩ := sphereRow_add_smul f g z
  simp only [ballCauchyK, e₁, e₂]
  rw [helmMatrixCauchyOut_add_smul hn hk (cCont_sphereRow hν f).1 (cCont_sphereRow hν f).2
    (cCont_sphereRow hν g).1 (cCont_sphereRow hν g).2 z hY, circDiag_add_smul]

theorem ballCauchy0_add_smul (hν : 0 < ν) (f g : SphereHolder n ν) (z : ℂ) {Y : 𝔼}
    (hY : Y ∉ domainBoundary 𝔹) :
    ballCauchy0 (f + z • g) Y = ballCauchy0 f Y + z • ballCauchy0 g Y := by
  obtain ⟨e₁, e₂⟩ := sphereRow_add_smul f g z
  simp only [ballCauchy0, e₁, e₂]
  rw [matrixCauchy_add_smul (cCont_sphereRow hν f).1 (cCont_sphereRow hν f).2
    (cCont_sphereRow hν g).1 (cCont_sphereRow hν g).2 z hY, circDiag_add_smul]

theorem domainInner_subset_compl_domainBoundary (D : SmoothDomain (n + 1 + n + 1)) :
    domainInner D ⊆ (domainBoundary D)ᶜ := fun _ h => notMem_domainBoundary_of_mem_domainInner D h

theorem domainOuter_subset_compl_domainBoundary (D : SmoothDomain (n + 1 + n + 1)) :
    domainOuter D ⊆ (domainBoundary D)ᶜ := fun _ h => notMem_domainBoundary_of_mem_domainOuter D h

variable (k ν) in
/-- **`C^K_Γ` in `B`**, `G₁₂ ↦ C^K_Γ[G₁₂]|_B` on `C^{0,ν}(S)`. -/
def ballCp (hn : 1 ≤ n) (hk : k ≠ 0) (hν : 0 < ν) :
    SphereHolder n ν →ₗ[ℂ] smoothMatFun (domainInner 𝔹) :=
  smoothMatFun.ofFamily (ballCauchyK k)
    (fun f => ⟨(ballCauchyK_smooth hk hν f).1.mono (domainInner_subset_compl_domainBoundary 𝔹),
      (ballCauchyK_smooth hk hν f).2.mono (domainInner_subset_compl_domainBoundary 𝔹)⟩)
    fun f g z _ hx => ballCauchyK_add_smul hn hk hν f g z ((domainInner_subset_compl_domainBoundary 𝔹) hx)

variable (k ν) in
/-- **`C^K_Γ` outside `B̄`**. -/
def ballCm (hn : 1 ≤ n) (hk : k ≠ 0) (hν : 0 < ν) :
    SphereHolder n ν →ₗ[ℂ] smoothMatFun (domainOuter 𝔹) :=
  smoothMatFun.ofFamily (ballCauchyK k)
    (fun f => ⟨(ballCauchyK_smooth hk hν f).1.mono (domainOuter_subset_compl_domainBoundary 𝔹),
      (ballCauchyK_smooth hk hν f).2.mono (domainOuter_subset_compl_domainBoundary 𝔹)⟩)
    fun f g z _ hx => ballCauchyK_add_smul hn hk hν f g z ((domainOuter_subset_compl_domainBoundary 𝔹) hx)

variable (ν) in
/-- **`C_Γ` in `B`**. -/
def ballC0p (hν : 0 < ν) : SphereHolder n ν →ₗ[ℂ] smoothMatFun (domainInner 𝔹) :=
  smoothMatFun.ofFamily ballCauchy0
    (fun f => ⟨(ballCauchy0_smooth hν f).1.mono (domainInner_subset_compl_domainBoundary 𝔹),
      (ballCauchy0_smooth hν f).2.mono (domainInner_subset_compl_domainBoundary 𝔹)⟩)
    fun f g z _ hx => ballCauchy0_add_smul hν f g z ((domainInner_subset_compl_domainBoundary 𝔹) hx)

variable (ν) in
/-- **`C_Γ` outside `B̄`**. -/
def ballC0m (hν : 0 < ν) : SphereHolder n ν →ₗ[ℂ] smoothMatFun (domainOuter 𝔹) :=
  smoothMatFun.ofFamily ballCauchy0
    (fun f => ⟨(ballCauchy0_smooth hν f).1.mono (domainOuter_subset_compl_domainBoundary 𝔹),
      (ballCauchy0_smooth hν f).2.mono (domainOuter_subset_compl_domainBoundary 𝔹)⟩)
    fun f g z _ hx => ballCauchy0_add_smul hν f g z ((domainOuter_subset_compl_domainBoundary 𝔹) hx)

/-- **A null solution of `𝒟^𝒦`** in diagonal coordinates: a function whose first row is smooth and
Helmholtz H-monogenic in an open `Ω` is annihilated by `matDiracK`. -/
private theorem matDiracK_eq_zero {Ω : Set (EuclideanPoint (n + 1 + n + 1))} (hΩ : IsOpen Ω)
    {g₁ g₂ : 𝔼 → 𝔸} (h₁ : PartsSmoothOn g₁ Ω) (h₂ : PartsSmoothOn g₂ Ω)
    (hmon : ∀ x ∈ Ω, IsHelmholtzHMonogenicAt k g₁ g₂ x) (u : smoothMatFun Ω)
    (hu : ∀ x ∈ Ω, (u : 𝔼 → 𝕍) x = circDiag (g₁ x, g₂ x)) : matDiracK hΩ k u = 0 := by
  have hp : ∀ x ∈ Ω, diagFst (u : 𝔼 → 𝕍) x = g₁ x + g₂ x := fun x hx => by
    simp only [diagFst, hu x hx, circDiag, AlgEquiv.symm_apply_apply]
  have hq : ∀ x ∈ Ω, diagSnd (u : 𝔼 → 𝕍) x = g₁ x - g₂ x := fun x hx => by
    simp only [diagSnd, hu x hx, circDiag, AlgEquiv.symm_apply_apply]
  refine Subtype.ext (funext fun x => ?_)
  by_cases hx : x ∈ Ω
  · have hev₁ : diagFst (u : 𝔼 → 𝕍) =ᶠ[𝓝 x] fun y => g₁ y + g₂ y :=
      Filter.eventually_of_mem (hΩ.mem_nhds hx) hp
    have hev₂ : diagSnd (u : 𝔼 → 𝕍) =ᶠ[𝓝 x] fun y => g₁ y - g₂ y :=
      Filter.eventually_of_mem (hΩ.mem_nhds hx) hq
    obtain ⟨d₁, d₂⟩ := diag_helmDiracRow k (h₁.partsDifferentiableAt hΩ hx)
      (h₂.partsDifferentiableAt hΩ hx)
    have hm := hmon x hx
    have hr : helmDiracRow n k g₁ g₂ x = 0 := Prod.ext hm.1 hm.2
    rw [hr] at d₁ d₂
    rw [← ofDiag_diagFst_diagSnd ((matDiracK hΩ k u : smoothMatFun Ω) : 𝔼 → 𝕍)]
    simp only [matDiracK, smoothMatFun.diagFst_op, smoothMatFun.diagSnd_op, indicator_of_mem hx,
      ofDiag, ZeroMemClass.coe_zero, Pi.zero_apply]
    rw [(isSmoothLocalOp_helmJ hΩ _ _).congr _ _ x hx hev₁,
      (isSmoothLocalOp_helmX hΩ _ _).congr _ _ x hx hev₂, ← d₁, ← d₂]
    simp
  · rw [(matDiracK hΩ k u).2.2.2 x hx]; rfl

/-- **[ABBDeSS12b, §4]: `C^K_Γ[G₁₂]` is a null solution of `𝒟^𝒦` in `B`.** -/
theorem matDiracK_ballCp (hn : 1 ≤ n) (hk : k ≠ 0) (hν : 0 < ν) (f : SphereHolder n ν) :
    matDiracK (isOpen_domainInner 𝔹) k (ballCp k ν hn hk hν f) = 0 := by
  obtain ⟨s₁, s₂⟩ := partsSmoothOn_helmMatrixCauchyOut hk (cCont_sphereRow hν f).1
    (cCont_sphereRow hν f).2
  exact matDiracK_eq_zero _ (s₁.mono (domainInner_subset_compl_domainBoundary 𝔹)) (s₂.mono (domainInner_subset_compl_domainBoundary 𝔹))
    (fun x hx => isHelmholtzHMonogenicAt_helmMatrixCauchyOut hk (cCont_sphereRow hν f).1
      (cCont_sphereRow hν f).2 ((domainInner_subset_compl_domainBoundary 𝔹) hx)) _ fun x hx => indicator_of_mem hx _

/-- **`C^K_Γ[G₁₂]` is a null solution of `𝒟^𝒦` outside `B̄`.** -/
theorem matDiracK_ballCm (hn : 1 ≤ n) (hk : k ≠ 0) (hν : 0 < ν) (f : SphereHolder n ν) :
    matDiracK (isOpen_domainOuter 𝔹) k (ballCm k ν hn hk hν f) = 0 := by
  obtain ⟨s₁, s₂⟩ := partsSmoothOn_helmMatrixCauchyOut hk (cCont_sphereRow hν f).1
    (cCont_sphereRow hν f).2
  exact matDiracK_eq_zero _ (s₁.mono (domainOuter_subset_compl_domainBoundary 𝔹)) (s₂.mono (domainOuter_subset_compl_domainBoundary 𝔹))
    (fun x hx => isHelmholtzHMonogenicAt_helmMatrixCauchyOut hk (cCont_sphereRow hν f).1
      (cCont_sphereRow hν f).2 ((domainOuter_subset_compl_domainBoundary 𝔹) hx)) _ fun x hx => indicator_of_mem hx _

/-! ### The boundary values of the Cauchy integrals -/

private theorem eq_circDiag (f : SphereHolder n ν) (U : 𝕊ₛ) :
    f U = circDiag (SphereHolder.row f U) := (circDiag_circRow _).symm

private theorem tendsto_indicator_circDiag {S : Set 𝔼} {F : 𝔼 → 𝔸 × 𝔸} {U : 𝕊ₛ} {v : 𝔸 × 𝔸}
    (h : TendstoC (fun Y => (F Y).1) (𝓝[S] (𝔢 U)) v.1 ∧
      TendstoC (fun Y => (F Y).2) (𝓝[S] (𝔢 U)) v.2) :
    Tendsto (S.indicator fun Y => circDiag (F Y)) (𝓝[S] (𝔢 U)) (𝓝 (circDiag v)) :=
  (tendsto_circDiag_of_tendstoC h.1 h.2).congr'
    (eventually_nhdsWithin_of_forall fun _ hY => (indicator_of_mem hY _).symm)

private theorem sphereHolder_add_apply_eq {P Q : SphereHolder n ν} (U : 𝕊ₛ) {a b : 𝔸 × 𝔸}
    (ha : SphereHolder.row P U = a) (hb : SphereHolder.row Q U = b) :
    (P + Q) U = circDiag (a + b) := by
  rw [HolderSpace.add_apply, eq_circDiag P, eq_circDiag Q, ha, hb, circDiag_add]

/-- **[ABBDeSS12b, Proposition 5] in `B`**: `C^K_Γ[G₁₂]` has the boundary value
`P⁺_K G₁₂ = P⁺ G₁₂ + W G₁₂` from `B`. -/
theorem hasBallTrace_ballCp (hn : 1 ≤ n) (hk : k ≠ 0) (hν : 0 < ν) (hν1 : ν < 1)
    (f : SphereHolder n ν) :
    HasBallTrace (domainInner 𝔹) (ballCp k ν hn hk hν f)
      (sphereHolderPPlus hν hν1 f + sphereHolderW k hn hk hν hν1 f) := fun U => by
  rw [sphereHolder_add_apply_eq U (row_sphereHolderPPlus hν hν1 f U)
    (row_sphereHolderW hn hk hν hν1 f U)]
  exact tendsto_indicator_circDiag (tendstoC_helmMatrixCauchyOut_sphereHolder hn hk hν hν1.le f U).2.1

/-- **[ABBDeSS12b, Proposition 5] outside `B̄`**: `C^K_Γ[G₁₂]` has the boundary value
`P⁻_K G₁₂ = P⁻ G₁₂ + W G₁₂` from the exterior. -/
theorem hasBallTrace_ballCm (hn : 1 ≤ n) (hk : k ≠ 0) (hν : 0 < ν) (hν1 : ν < 1)
    (f : SphereHolder n ν) :
    HasBallTrace (domainOuter 𝔹) (ballCm k ν hn hk hν f)
      (sphereHolderPMinus hν hν1 f + sphereHolderW k hn hk hν hν1 f) := fun U => by
  rw [sphereHolder_add_apply_eq U (row_sphereHolderPMinus hν hν1 f U)
    (row_sphereHolderW hn hk hν hν1 f U)]
  exact tendsto_indicator_circDiag
    (tendstoC_helmMatrixCauchyOut_sphereHolder hn hk hν hν1.le f U).2.2.1

/-- **[ABBDeSS12b, Theorem 3] in `B`**: `C_Γ[G₁₂]` has the boundary value `P⁺ G₁₂` from `B`. -/
theorem hasBallTrace_ballC0p (hν : 0 < ν) (hν1 : ν < 1) (f : SphereHolder n ν) :
    HasBallTrace (domainInner 𝔹) (ballC0p ν hν f) (sphereHolderPPlus hν hν1 f) := fun U => by
  rw [eq_circDiag (sphereHolderPPlus hν hν1 f), row_sphereHolderPPlus]
  exact tendsto_indicator_circDiag (tendstoC_matrixCauchy_sphereHolder hν hν1.le f U).1

/-- **[ABBDeSS12b, Theorem 3] outside `B̄`**: `C_Γ[G₁₂]` has the boundary value `P⁻ G₁₂`. -/
theorem hasBallTrace_ballC0m (hν : 0 < ν) (hν1 : ν < 1) (f : SphereHolder n ν) :
    HasBallTrace (domainOuter 𝔹) (ballC0m ν hν f) (sphereHolderPMinus hν hν1 f) := fun U => by
  rw [eq_circDiag (sphereHolderPMinus hν hν1 f), row_sphereHolderPMinus]
  exact tendsto_indicator_circDiag (tendstoC_matrixCauchy_sphereHolder hν hν1.le f U).2.1

/-- **The field `plemelj0_plus`**: `[C_Γ G₁₂]⁺ = c(½G₁₂ + ½H_Γ G₁₂)`. -/
theorem ballBV_ballC0p (hν : 0 < ν) (hν1 : ν < 1) (f : SphereHolder n ν) :
    ballBV ν isBallSide_inner (ballC0p ν hν f) =
      hermConst n • ((1 / 2 : ℂ) • f + (1 / 2 : ℂ) • sphereHolderHilbert hν hν1 f) := by
  rw [ballBV_eq isBallSide_inner (hasBallTrace_ballC0p hν hν1 f), (sphereHolderPPlus_eq hν hν1 f).1]

/-- **The field `plemelj0_minus`**: `[C_Γ G₁₂]⁻ = c(−½G₁₂ + ½H_Γ G₁₂)`. -/
theorem ballBV_ballC0m (hν : 0 < ν) (hν1 : ν < 1) (f : SphereHolder n ν) :
    ballBV ν isBallSide_outer (ballC0m ν hν f) =
      hermConst n • (-(1 / 2 : ℂ) • f + (1 / 2 : ℂ) • sphereHolderHilbert hν hν1 f) := by
  rw [ballBV_eq isBallSide_outer (hasBallTrace_ballC0m hν hν1 f),
    (sphereHolderPPlus_eq hν hν1 f).2]

/-- **The field `weak_plus`**: `[C^K_Γ G₁₂ − C_Γ G₁₂]⁺ = W G₁₂`. -/
theorem ballBV_ballCp_sub (hn : 1 ≤ n) (hk : k ≠ 0) (hν : 0 < ν) (hν1 : ν < 1)
    (f : SphereHolder n ν) :
    ballBV ν isBallSide_inner (ballCp k ν hn hk hν f - ballC0p ν hν f) =
      sphereHolderW k hn hk hν hν1 f := by
  rw [map_sub, ballBV_eq isBallSide_inner (hasBallTrace_ballCp hn hk hν hν1 f),
    ballBV_eq isBallSide_inner (hasBallTrace_ballC0p hν hν1 f), add_sub_cancel_left]

/-- **The field `weak_minus`**: `[C^K_Γ G₁₂ − C_Γ G₁₂]⁻ = W G₁₂`. -/
theorem ballBV_ballCm_sub (hn : 1 ≤ n) (hk : k ≠ 0) (hν : 0 < ν) (hν1 : ν < 1)
    (f : SphereHolder n ν) :
    ballBV ν isBallSide_outer (ballCm k ν hn hk hν f - ballC0m ν hν f) =
      sphereHolderW k hn hk hν hν1 f := by
  rw [map_sub, ballBV_eq isBallSide_outer (hasBallTrace_ballCm hn hk hν hν1 f),
    ballBV_eq isBallSide_outer (hasBallTrace_ballC0m hν hν1 f), add_sub_cancel_left]

end Ball

end CliffordAnalysis
