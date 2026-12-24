/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hermitian.HelmholtzRadiation

/-!
# The operator calculus of [ABBDeSS12b] on the unit ball

A concrete `ClassicalAnalysis.RiemannCalculus` for R. Abreu Blaya, J. Bory Reyes, F. Brackx,
H. De Schepper and F. Sommen, *Boundary value problems associated to a Hermitian Helmholtz equation*
[ABBDeSS12b], on the unit ball `B` of `ℝ^{2n}` (the paper's `n` written `n + 1`), `n ≥ 2` (the
library's `n ≥ 1`), `k ≠ 0`, with boundary data in `C^{0,ν}(S)`, `0 < ν < 1`
(`ballRiemannCalculus`): every field is a theorem.

* **The spaces** (`Hermitian/HelmholtzMatrixFunctions.lean`): `Vp`, `Vm` are the circulant matrix
  functions smooth in `B`, resp. outside `B̄` (`smoothMatFun`), in diagonal coordinates, with the
  constant complex circulant matrices `ℂ × ℂ` acting componentwise; `B = SphereHolder n ν`.
* **The classes**: `dom = C¹(B̄)` (`ballDom`), `domp` the functions with a boundary value in
  `C^{0,ν}(S)` from `B` (`traceSubmodule`), `domm` the functions with a boundary value in
  `C^{0,ν}(S)` from outside `B̄` that are radiating (`radiatingSubmodule`, `IsHelmRadiating`), the
  paper's exterior class; the exterior Cauchy integrals lie in it
  (`ballCm_mem_radiatingSubmodule`).
* **The Cauchy formula in `B`** (`ballCauchy_plus`, the field `cauchy_plus`): a null solution of
  `𝒟^𝒦` smooth in `B` with a boundary value `f ∈ C^{0,ν}(S)` is `c⁻¹C^K_Γ[f]` in `B`, and
  `C^K_Γ[f] = 0` outside `B̄` (`helmMatrixCauchyOut_eq_of_continuous` for its continuous extension,
  `extendFrom`); **the field `cauchy_minus`**: a radiating null solution outside `B̄` with a
  boundary value `f ∈ C^{0,ν}(S)` is `−c⁻¹C^K_Γ[f]` there and `C^K_Γ[f] = 0` in `B`
  (`ballCauchy_minus_of_radiating`, from `helmMatrixCauchyOut_eq_of_radiating`, Sommerfeld's
  argument); for the exterior Cauchy integrals also from the jump `P⁺_K − P⁻_K = c` and the Cauchy
  formula in `B` (`ballCauchy_minus`).
* **The constant circulant matrices** commute with `C^K_Γ` (`ballCp_smul`, `ballCm_smul`): in
  diagonal coordinates `C^K_Γ` acts componentwise, `C^K_Γ[G₁₂]` having `g₁ − g₂`-free sum and
  `g₁ + g₂`-free difference of its entries (`helmMatrixCauchyOut_diag`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory ClassicalAnalysis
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

/-! ## The constant circulant matrices and `C^K_Γ` -/

section Diagonal

variable {k : ℝ} {ν : ℝ≥0}

private theorem cInt_zero_of_ae {α : Type*} [MeasurableSpace α] {μ : Measure α} {F : α → 𝔸}
    (h : F =ᵐ[μ] 0) : cInt μ F = 0 := by
  rw [cInt_congr_ae h]; simp [cInt, reF, imF, cplx]

/-- **`C^K_Γ` in diagonal coordinates**: the difference of the entries of `C^K_Γ[G₁₂]` vanishes for
`g₁ = g₂` on `∂Γ`, the sum for `g₁ = −g₂`, off `∂Γ`, continuous densities, `k ≠ 0`. -/
theorem helmMatrixCauchyOut_diag (hk : k ≠ 0) {D : SmoothDomain (n + 1 + n + 1)}
    {g₁ g₂ : 𝔼₂ → 𝔸} (hg₁ : CCont D.boundary g₁) (hg₂ : CCont D.boundary g₂) {Y : 𝔼}
    (hY : Y ∉ domainBoundary D) :
    ((∀ ζ ∈ D.boundary, g₁ ζ = g₂ ζ) →
      (helmMatrixCauchyOut n D k g₁ g₂ Y).1 - (helmMatrixCauchyOut n D k g₁ g₂ Y).2 = 0) ∧
    ((∀ ζ ∈ D.boundary, g₁ ζ = -g₂ ζ) →
      (helmMatrixCauchyOut n D k g₁ g₂ Y).1 + (helmMatrixCauchyOut n D k g₁ g₂ Y).2 = 0) := by
  have hA : ∀ p, (∀ ζ ∈ D.boundary, g₁ ζ = g₂ ζ) →
      helmBoundaryC D k p (helmDensities D g₁ g₂).1 Y = 0 := fun p h => by
    simp only [helmBoundaryC, hIntegral_eq_cInt, helmDensities]
    exact cInt_zero_of_ae (D.ae_mem_boundary.mono fun ζ hζ => by simp [h ζ hζ])
  have hB : ∀ p, (∀ ζ ∈ D.boundary, g₁ ζ = -g₂ ζ) →
      helmBoundaryCJ D k p (helmDensities D g₁ g₂).2 Y = 0 := fun p h => by
    simp only [helmBoundaryCJ, hIntegral_eq_cInt, helmDensities]
    exact cInt_zero_of_ae (D.ae_mem_boundary.mono fun ζ hζ => by simp [h ζ hζ])
  have er := helmMatrixCauchyOf_eq (isHelmProfile_helmProfileRe (n := n) hk) hg₁ hg₂ hY
  have eri := helmMatrixCauchyOf_eq (isHelmProfile_helmProfileReIm (n := n) hk) hg₁ hg₂ hY
  rw [helmMatrixCauchyOut_eq_comb hk hg₁ hg₂ hY, er, eri]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, hA _ h]
    module
  · simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, hB _ h]
    module

private theorem ballCauchyK_zero (hn : 1 ≤ n) (hk : k ≠ 0) (hν : 0 < ν) {Y : 𝔼}
    (hY : Y ∉ domainBoundary 𝔹) : ballCauchyK k (0 : SphereHolder n ν) Y = 0 := by
  have h := ballCauchyK_add_smul hn hk hν (0 : SphereHolder n ν) 0 1 hY
  rw [one_smul, add_zero, one_smul] at h
  exact left_eq_add.1 h

private theorem ballCauchyK_smul (hn : 1 ≤ n) (hk : k ≠ 0) (hν : 0 < ν) (f : SphereHolder n ν)
    (z : ℂ) {Y : 𝔼} (hY : Y ∉ domainBoundary 𝔹) :
    ballCauchyK k (z • f) Y = z • ballCauchyK k f Y := by
  have h := ballCauchyK_add_smul hn hk hν 0 f z hY
  rwa [zero_add, ballCauchyK_zero hn hk hν hY, zero_add] at h

private theorem sphereHolder_smulA (a : ℂ × ℂ) (f : SphereHolder n ν) :
    a • f = a.1 • ((1, 0) : ℂ × ℂ) • f + a.2 • ((0, 1) : ℂ × ℂ) • f :=
  HolderSpace.ext fun U => by
    simp only [HolderSpace.add_apply, HolderSpace.smul_apply, circVal_smul_def]
    refine Prod.ext ?_ ?_ <;> simp [Algebra.smul_def]

private theorem row_eq_of_mem (f : SphereHolder n ν) {ζ : 𝔼₂}
    (hζ : ζ ∈ (unitBallDomain (n + 1 + n + 1)).boundary) :
    ((sphereRow f).1 ζ, (sphereRow f).2 ζ) =
      circRow (f ⟨ζ, by rwa [boundary_unitBallDomain] at hζ⟩) := by
  have hζ' : ζ ∈ Metric.sphere (0 : 𝔼₂) 1 := by rwa [boundary_unitBallDomain] at hζ
  simp only [sphereRow, sphereExtend_of_mem _ hζ', SphereHolder.row]

/-- **`C^K_Γ` commutes with the constant circulant matrices**, pointwise off `S`. -/
private theorem ballCauchyK_smulA (hn : 1 ≤ n) (hk : k ≠ 0) (hν : 0 < ν) (a : ℂ × ℂ)
    (f : SphereHolder n ν) {Y : 𝔼} (hY : Y ∉ domainBoundary 𝔹) :
    ballCauchyK k (a • f) Y = a • ballCauchyK k f Y := by
  set e₁ : SphereHolder n ν := ((1, 0) : ℂ × ℂ) • f
  set e₂ : SphereHolder n ν := ((0, 1) : ℂ × ℂ) • f
  have hf : f = e₁ + (1 : ℂ) • e₂ := by
    rw [one_smul]; refine HolderSpace.ext fun U => ?_
    simp only [e₁, e₂, HolderSpace.add_apply, HolderSpace.smul_apply, circVal_smul_def]
    refine Prod.ext ?_ ?_ <;> simp
  have h₁ : (ballCauchyK k e₁ Y).2 = 0 := by
    obtain ⟨c₁, c₂⟩ := cCont_sphereRow hν e₁
    have := (helmMatrixCauchyOut_diag hk c₁ c₂ hY).1 fun ζ hζ => by
      have e := row_eq_of_mem e₁ hζ
      simp only [e₁, HolderSpace.smul_apply, circVal_smul_def, circRow, Prod.mk.injEq] at e
      rw [e.1, e.2]; simp
    simp only [ballCauchyK, circDiag, this, map_zero]
  have h₂ : (ballCauchyK k e₂ Y).1 = 0 := by
    obtain ⟨c₁, c₂⟩ := cCont_sphereRow hν e₂
    have := (helmMatrixCauchyOut_diag hk c₁ c₂ hY).2 fun ζ hζ => by
      have e := row_eq_of_mem e₂ hζ
      simp only [e₂, HolderSpace.smul_apply, circVal_smul_def, circRow, Prod.mk.injEq] at e
      rw [e.1, e.2]; simp
    simp only [ballCauchyK, circDiag, this, map_zero]
  have hs : ballCauchyK k f Y = ballCauchyK k e₁ Y + ballCauchyK k e₂ Y := by
    conv_lhs => rw [hf]
    rw [ballCauchyK_add_smul hn hk hν _ _ _ hY, one_smul]
  have ha : ballCauchyK k (a • f) Y = a.1 • ballCauchyK k e₁ Y + a.2 • ballCauchyK k e₂ Y := by
    rw [sphereHolder_smulA, ← zero_add (a.1 • e₁), ballCauchyK_add_smul hn hk hν _ _ _ hY,
      ballCauchyK_add_smul hn hk hν _ _ _ hY, ballCauchyK_zero hn hk hν hY, zero_add]
  rw [ha, hs, circVal_smul_def]
  refine Prod.ext ?_ ?_
  · simp [h₂, Algebra.smul_def]
  · simp [h₁, Algebra.smul_def]

/-- **The field `Cp_smul`.** -/
theorem ballCp_smul (hn : 1 ≤ n) (hk : k ≠ 0) (hν : 0 < ν) (a : ℂ × ℂ) (f : SphereHolder n ν) :
    ballCp k ν hn hk hν (a • f) = a • ballCp k ν hn hk hν f :=
  Subtype.ext <| funext fun x => by
    simp only [ballCp, smoothMatFun.coe_ofFamily, Submodule.coe_smul, Pi.smul_apply]
    by_cases hx : x ∈ domainInner 𝔹
    · rw [indicator_of_mem hx, indicator_of_mem hx,
        ballCauchyK_smulA hn hk hν a f (domainInner_subset_compl_domainBoundary 𝔹 hx)]
    · rw [indicator_of_notMem hx, indicator_of_notMem hx, smul_zero]

/-- **The field `Cm_smul`.** -/
theorem ballCm_smul (hn : 1 ≤ n) (hk : k ≠ 0) (hν : 0 < ν) (a : ℂ × ℂ) (f : SphereHolder n ν) :
    ballCm k ν hn hk hν (a • f) = a • ballCm k ν hn hk hν f :=
  Subtype.ext <| funext fun x => by
    simp only [ballCm, smoothMatFun.coe_ofFamily, Submodule.coe_smul, Pi.smul_apply]
    by_cases hx : x ∈ domainOuter 𝔹
    · rw [indicator_of_mem hx, indicator_of_mem hx,
        ballCauchyK_smulA hn hk hν a f (domainOuter_subset_compl_domainBoundary 𝔹 hx)]
    · rw [indicator_of_notMem hx, indicator_of_notMem hx, smul_zero]

end Diagonal

/-! ## The Cauchy formulae -/

section Cauchy

variable {k : ℝ} {ν : ℝ≥0}

/-- The coordinates of the real part, a real-linear map on `ℂ_{2n}` with its norm. -/
private def coordReL : CliffordOpAlg (n + 1 + n + 1) →ₗ[ℝ]
    EuclideanCliffordCoordinates (n + 1 + n + 1) where
  toFun y := 𝔈 (complexifyRe ((𝔮).symm y))
  map_add' y z := by simp only [map_add]
  map_smul' r y := by
    rw [RingHom.id_apply, RCLike.real_smul_eq_coe_smul (K := ℂ), map_smul, complexifyRe_smul]
    simp

/-- The coordinates of the imaginary part. -/
private def coordImL : CliffordOpAlg (n + 1 + n + 1) →ₗ[ℝ]
    EuclideanCliffordCoordinates (n + 1 + n + 1) where
  toFun y := 𝔈 (complexifyIm ((𝔮).symm y))
  map_add' y z := by simp only [map_add]
  map_smul' r y := by
    rw [RingHom.id_apply, RCLike.real_smul_eq_coe_smul (K := ℂ), map_smul, complexifyIm_smul]
    simp

/-- The first row of a continuous matrix function has continuous parts. -/
private theorem cCont_rows {S : Set 𝔼} {w : 𝔼 → 𝕍} (hw : ContinuousOn w S) :
    CCont S (rowFst w) ∧ CCont S (rowSnd w) := by
  have cR := (coordReL (n := n)).continuous_of_finiteDimensional
  have cI := (coordImL (n := n)).continuous_of_finiteDimensional
  have p₁ : ContinuousOn (fun x => coordReL (w x).1) S := cR.comp_continuousOn (hw.fst)
  have p₂ : ContinuousOn (fun x => coordReL (w x).2) S := cR.comp_continuousOn (hw.snd)
  have q₁ : ContinuousOn (fun x => coordImL (w x).1) S := cI.comp_continuousOn (hw.fst)
  have q₂ : ContinuousOn (fun x => coordImL (w x).2) S := cI.comp_continuousOn (hw.snd)
  refine ⟨⟨((p₁.add p₂).const_smul (1 / 2 : ℝ)).congr fun x _ => ?_,
      ((q₁.add q₂).const_smul (1 / 2 : ℝ)).congr fun x _ => ?_⟩,
    ⟨((p₁.sub p₂).const_smul (1 / 2 : ℝ)).congr fun x _ => ?_,
      ((q₁.sub q₂).const_smul (1 / 2 : ℝ)).congr fun x _ => ?_⟩⟩ <;>
  simp [coordReL, coordImL, rowFst, rowSnd, circRow, reF, imF, complexifyRe_smul,
    complexifyIm_smul]

/-- A matrix function smooth on `Ω` is continuous there. -/
private theorem continuousOn_of_smoothMatFun {Ω : Set (EuclideanPoint (n + 1 + n + 1))}
    (u : smoothMatFun Ω) : ContinuousOn (u : 𝔼 → 𝕍) Ω := by
  let Φ := LinearMap.toContinuousLinearMap (coordInvL (n := n))
  have h : ∀ {p : 𝔼 → 𝔸}, PartsSmoothOn p Ω → ContinuousOn (fun x => 𝔮 (p x)) Ω :=
    fun {p} hp => (Φ.continuous.comp_continuousOn (hp.1.continuousOn.prodMk hp.2.continuousOn)).congr
      fun x _ => (coordInvL_coord (p x)).symm
  refine ((h u.2.1).prodMk (h u.2.2.1)).congr fun x _ => ?_
  rw [← ofDiag_diagFst_diagSnd (u : 𝔼 → 𝕍)]
  rfl

/-- **The Cauchy formula in `B`** (the field `cauchy_plus`): a null solution `G₁₂` of `𝒟^𝒦` smooth
in `B` with a boundary value `[G₁₂]⁺ ∈ C^{0,ν}(S)` is `c⁻¹C^K_Γ[[G₁₂]⁺]` in `B`, and
`C^K_Γ[[G₁₂]⁺] = 0` outside `B̄`. -/
theorem ballCauchy_plus (hn : 1 ≤ n) (hk : k ≠ 0) (hν : 0 < ν)
    {u : smoothMatFun (domainInner 𝔹)} (hu : u ∈ traceSubmodule (domainInner 𝔹) ν)
    (hD : matDiracK (isOpen_domainInner 𝔹) k u = 0) :
    ballCp k ν hn hk hν (ballBV ν isBallSide_inner u) = hermConst n • u ∧
      ballCm k ν hn hk hν (ballBV ν isBallSide_inner u) = 0 := by
  obtain ⟨f, hf⟩ := hu
  rw [ballBV_eq isBallSide_inner hf]
  obtain ⟨r₁, r₂⟩ := partsSmoothOn_rowFst u.2
  have hrow : ∀ x ∈ domainInner 𝔹, (u : 𝔼 → 𝕍) x = circDiag (rowFst (u : 𝔼 → 𝕍) x, rowSnd (u : 𝔼 → 𝕍) x) :=
    fun x _ => (circDiag_rowFst_rowSnd _ x).symm
  have hmon : ∀ x ∈ domainInner 𝔹, IsHelmholtzHMonogenicAt k (rowFst (u : 𝔼 → 𝕍)) (rowSnd (u : 𝔼 → 𝕍)) x :=
    fun x hx => by
      have h := matDiracK_apply_eq (isOpen_domainInner 𝔹) r₁ r₂ u hrow (k := k) hx
      rw [hD] at h
      have h0 : helmDiracRow n k (rowFst (u : 𝔼 → 𝕍)) (rowSnd (u : 𝔼 → 𝕍)) x = 0 := by
        rw [← circRow_circDiag (helmDiracRow n k _ _ x), ← h]
        simp [circRow]
      exact ⟨congrArg Prod.fst h0, congrArg Prod.snd h0⟩
  have hcu := continuousOn_of_smoothMatFun u
  set ū : 𝔼 → 𝕍 := extendFrom (domainInner 𝔹) (u : 𝔼 → 𝕍)
  have hS : ∀ V : 𝕊ₛ, 𝔢 V ∈ domainBoundary 𝔹 := fun V =>
    (mem_domainBoundary_euclideanSpaceEquiv 𝔹).2 (by rw [boundary_unitBallDomain]; exact V.2)
  have hlim : ∀ x ∈ closure (domainInner 𝔹), ∃ y, Tendsto (u : 𝔼 → 𝕍) (𝓝[domainInner 𝔹] x) (𝓝 y) := fun x hx => by
    rw [closure_domainInner_eq_union] at hx
    rcases hx with hx | hx
    · exact ⟨_, (hcu x hx).tendsto⟩
    · have hx' : (𝔢).symm x ∈ 𝕊ₛ := by
        have := (mem_domainBoundary_euclideanSpaceEquiv 𝔹).1 (by
          rwa [ContinuousLinearEquiv.apply_symm_apply])
        rwa [boundary_unitBallDomain] at this
      refine ⟨f ⟨_, hx'⟩, ?_⟩
      have := hf ⟨_, hx'⟩
      rwa [ContinuousLinearEquiv.apply_symm_apply] at this
  have hū : ContinuousOn ū (closure (domainInner 𝔹)) := continuousOn_extendFrom subset_rfl hlim
  have hūu : ∀ x ∈ domainInner 𝔹, ū x = (u : 𝔼 → 𝕍) x := fun x hx =>
    extendFrom_eq (subset_closure hx) (hcu x hx).tendsto
  have hūf : ∀ V : 𝕊ₛ, ū (𝔢 V) = f V := fun V => by
    refine extendFrom_eq ?_ (hf V)
    rw [closure_domainInner_eq_union]; exact Or.inr (hS V)
  obtain ⟨c₁, c₂⟩ := cCont_rows hū
  obtain ⟨Hi, Ho⟩ := helmMatrixCauchyOut_eq_of_continuous hk 𝔹 r₁.partsContDiffOn
    r₂.partsContDiffOn hmon c₁ c₂ (fun x hx => by simp only [rowFst, hūu x hx])
    (fun x hx => by simp only [rowSnd, hūu x hx])
  have hb₁ : ∀ ζ ∈ (unitBallDomain (n + 1 + n + 1)).boundary,
      (sphereRow f).1 ζ = rowFst ū (𝔢 ζ) := fun ζ hζ => by
    have hζ' : ζ ∈ 𝕊ₛ := by rwa [boundary_unitBallDomain] at hζ
    simp only [sphereRow, sphereExtend_of_mem _ hζ', SphereHolder.row, rowFst, hūf ⟨ζ, hζ'⟩]
  have hb₂ : ∀ ζ ∈ (unitBallDomain (n + 1 + n + 1)).boundary,
      (sphereRow f).2 ζ = rowSnd ū (𝔢 ζ) := fun ζ hζ => by
    have hζ' : ζ ∈ 𝕊ₛ := by rwa [boundary_unitBallDomain] at hζ
    simp only [sphereRow, sphereExtend_of_mem _ hζ', SphereHolder.row, rowSnd, hūf ⟨ζ, hζ'⟩]
  have hC : ∀ Y, ballCauchyK k f Y = circDiag (helmMatrixCauchyOut n 𝔹 k
      (fun ζ => rowFst ū (𝔢 ζ)) (fun ζ => rowSnd ū (𝔢 ζ)) Y) := fun Y => by
    rw [ballCauchyK, helmMatrixCauchyOut_congr 𝔹 hb₁ hb₂ Y]
  constructor
  · refine Subtype.ext (funext fun x => ?_)
    simp only [ballCp, smoothMatFun.coe_ofFamily, Submodule.coe_smul_of_tower, Pi.smul_apply]
    by_cases hx : x ∈ domainInner 𝔹
    · rw [indicator_of_mem hx, hC, Hi x hx, hrow x hx, ← circDiag_smul]; rfl
    · rw [indicator_of_notMem hx, u.2.2.2 x hx, smul_zero]
  · refine Subtype.ext (funext fun x => ?_)
    simp only [ballCm, smoothMatFun.coe_ofFamily]
    by_cases hx : x ∈ domainOuter 𝔹
    · rw [indicator_of_mem hx, hC, Ho x hx]; simp [circDiag]
    · rw [indicator_of_notMem hx]; rfl

/-- **The exterior Cauchy formula on the exterior Cauchy integrals** (the field `cauchy_minus`):
for `v = C^K_Γ[g]` outside `B̄`, `C^K_Γ[[v]⁻] = 0` in `B` and `−cv` outside `B̄`, from the jump
`[v]⁻ = [C^K_Γ g]⁺ − cg` and the Cauchy formula in `B`. -/
theorem ballCauchy_minus (hn : 1 ≤ n) (hk : k ≠ 0) (hν : 0 < ν) (hν1 : ν < 1)
    (g : SphereHolder n ν) :
    ballCp k ν hn hk hν (ballBV ν isBallSide_outer (ballCm k ν hn hk hν g)) = 0 ∧
      ballCm k ν hn hk hν (ballBV ν isBallSide_outer (ballCm k ν hn hk hν g)) =
        -(hermConst n • ballCm k ν hn hk hν g) := by
  have hp := ballBV_eq isBallSide_inner (hasBallTrace_ballCp hn hk hν hν1 g)
  have hm := ballBV_eq isBallSide_outer (hasBallTrace_ballCm hn hk hν hν1 g)
  have hj : ballBV ν isBallSide_outer (ballCm k ν hn hk hν g) =
      ballBV ν isBallSide_inner (ballCp k ν hn hk hν g) - hermConst n • g := by
    rw [hm, hp, ← sphereHolderPPlus_sub_sphereHolderPMinus hν hν1 g]; abel
  obtain ⟨c₁, c₂⟩ := ballCauchy_plus hn hk hν
    (u := ballCp k ν hn hk hν g) ⟨_, hasBallTrace_ballCp hn hk hν hν1 g⟩
    (matDiracK_ballCp hn hk hν g)
  rw [hj, map_sub, map_sub, map_smul, map_smul, c₁, c₂, sub_self, zero_sub]
  exact ⟨rfl, rfl⟩

end Cauchy

/-! ## The radiating functions outside `B̄` -/

section Radiating

variable {k : ℝ} {ν : ℝ≥0}

private theorem rowFst_zero' : rowFst (0 : 𝔼 → 𝕍) = fun _ => 0 := by
  funext x; simp [rowFst, circRow]

private theorem rowSnd_zero' : rowSnd (0 : 𝔼 → 𝕍) = fun _ => 0 := by
  funext x; simp [rowSnd, circRow]

private theorem isHelmRadiating_add_smul {u v : 𝔼 → 𝕍}
    (hu : IsHelmRadiating n (rowFst u) (rowSnd u)) (hv : IsHelmRadiating n (rowFst v) (rowSnd v))
    (z : ℂ) : IsHelmRadiating n (rowFst (u + z • v)) (rowSnd (u + z • v)) := by
  rw [rowFst_add_smul, rowSnd_add_smul]
  exact hu.add (hv.smul z)

variable (n) in
/-- **The radiating matrix functions** on `Ω` (`IsHelmRadiating` for the first row), a complex
subspace of `smoothMatFun Ω`. -/
def radiatingSubmodule (Ω : Set 𝔼) : Submodule ℂ (smoothMatFun Ω) where
  carrier := {u | IsHelmRadiating n (rowFst (u : 𝔼 → 𝕍)) (rowSnd (u : 𝔼 → 𝕍))}
  add_mem' {u v} hu hv := by
    have h := isHelmRadiating_add_smul hu hv 1
    rwa [one_smul] at h
  zero_mem' := by
    show IsHelmRadiating n (rowFst (0 : 𝔼 → 𝕍)) (rowSnd (0 : 𝔼 → 𝕍))
    rw [rowFst_zero', rowSnd_zero']
    exact isHelmRadiating_zero
  smul_mem' z u hu := by
    have h := isHelmRadiating_add_smul (u := 0) (v := (u : 𝔼 → 𝕍))
      (by rw [rowFst_zero', rowSnd_zero']; exact isHelmRadiating_zero) hu z
    rw [zero_add] at h
    show IsHelmRadiating n (rowFst ((z • u : smoothMatFun Ω) : 𝔼 → 𝕍)) _
    rwa [Submodule.coe_smul_of_tower]

private theorem mem_domainOuter_of_two_le {x : 𝔼} (hx : 2 ≤ euclideanNorm x) :
    x ∈ domainOuter 𝔹 := by
  show 0 < ‖(𝔢).symm x‖ ^ 2 - 1
  rw [← euclideanNorm_eq_norm]
  nlinarith

/-- **The exterior Cauchy integrals are radiating** (the field `Cm_mem`, radiation part). -/
theorem ballCm_mem_radiatingSubmodule (hn : 1 ≤ n) (hk : k ≠ 0) (hν : 0 < ν)
    (g : SphereHolder n ν) :
    ballCm k ν hn hk hν g ∈ radiatingSubmodule n (domainOuter 𝔹) := by
  obtain ⟨c₁, c₂⟩ := cCont_sphereRow hν g
  have hm : MapsTo (𝔢).symm (domainBoundary 𝔹) (unitBallDomain (n + 1 + n + 1)).boundary :=
    fun x hx => hx
  have h := isHelmRadiating_helmMatrixCauchyOut (k := k) hk 𝔹
    (c₁.comp' (𝔢).symm.continuous.continuousOn hm) (c₂.comp' (𝔢).symm.continuous.continuousOn hm)
    (fun ζ hζ => (mem_domainBoundary_euclideanSpaceEquiv 𝔹).2 hζ)
  simp only [ContinuousLinearEquiv.symm_apply_apply] at h
  refine h.congr (R₀ := 2) fun x hx => ?_
  have hx' := mem_domainOuter_of_two_le hx
  have e : (ballCm k ν hn hk hν g : 𝔼 → 𝕍) x = circDiag (helmMatrixCauchyOut n 𝔹 k
      (sphereRow g).1 (sphereRow g).2 x) := by
    simp only [ballCm, smoothMatFun.coe_ofFamily]
    rw [indicator_of_mem hx']
    rfl
  exact ⟨rowFst_of_eq e, rowSnd_of_eq e⟩

/-- **The exterior Cauchy formula on the ball** (the field `cauchy_minus`): a radiating null
solution `G₁₂` of `𝒟^𝒦` smooth outside `B̄` with a boundary value `[G₁₂]⁻ ∈ C^{0,ν}(S)` is
`−c⁻¹C^K_Γ[[G₁₂]⁻]` outside `B̄`, and `C^K_Γ[[G₁₂]⁻] = 0` in `B`. -/
theorem ballCauchy_minus_of_radiating (hn : 1 ≤ n) (hk : k ≠ 0) (hν : 0 < ν)
    {u : smoothMatFun (domainOuter 𝔹)} (hu : u ∈ traceSubmodule (domainOuter 𝔹) ν)
    (hrad : u ∈ radiatingSubmodule n (domainOuter 𝔹))
    (hD : matDiracK (isOpen_domainOuter 𝔹) k u = 0) :
    ballCp k ν hn hk hν (ballBV ν isBallSide_outer u) = 0 ∧
      ballCm k ν hn hk hν (ballBV ν isBallSide_outer u) = -(hermConst n • u) := by
  obtain ⟨f, hf⟩ := hu
  rw [ballBV_eq isBallSide_outer hf]
  obtain ⟨r₁, r₂⟩ := partsSmoothOn_rowFst u.2
  have hrow : ∀ x ∈ domainOuter 𝔹, (u : 𝔼 → 𝕍) x =
      circDiag (rowFst (u : 𝔼 → 𝕍) x, rowSnd (u : 𝔼 → 𝕍) x) :=
    fun x _ => (circDiag_rowFst_rowSnd _ x).symm
  have hmon : ∀ x ∈ domainOuter 𝔹,
      IsHelmholtzHMonogenicAt k (rowFst (u : 𝔼 → 𝕍)) (rowSnd (u : 𝔼 → 𝕍)) x := fun x hx => by
    have h := matDiracK_apply_eq (isOpen_domainOuter 𝔹) r₁ r₂ u hrow (k := k) hx
    rw [hD] at h
    have h0 : helmDiracRow n k (rowFst (u : 𝔼 → 𝕍)) (rowSnd (u : 𝔼 → 𝕍)) x = 0 := by
      rw [← circRow_circDiag (helmDiracRow n k _ _ x), ← h]
      simp [circRow]
    exact ⟨congrArg Prod.fst h0, congrArg Prod.snd h0⟩
  have hcu := continuousOn_of_smoothMatFun u
  set ū : 𝔼 → 𝕍 := extendFrom (domainOuter 𝔹) (u : 𝔼 → 𝕍)
  have hS : ∀ V : 𝕊ₛ, 𝔢 V ∈ domainBoundary 𝔹 := fun V =>
    (mem_domainBoundary_euclideanSpaceEquiv 𝔹).2 (by rw [boundary_unitBallDomain]; exact V.2)
  have hlim : ∀ x ∈ closure (domainOuter 𝔹),
      ∃ y, Tendsto (u : 𝔼 → 𝕍) (𝓝[domainOuter 𝔹] x) (𝓝 y) := fun x hx => by
    rw [closure_domainOuter_eq_union] at hx
    rcases hx with hx | hx
    · exact ⟨_, (hcu x hx).tendsto⟩
    · have hx' : (𝔢).symm x ∈ 𝕊ₛ := by
        have := (mem_domainBoundary_euclideanSpaceEquiv 𝔹).1 (by
          rwa [ContinuousLinearEquiv.apply_symm_apply])
        rwa [boundary_unitBallDomain] at this
      refine ⟨f ⟨_, hx'⟩, ?_⟩
      have := hf ⟨_, hx'⟩
      rwa [ContinuousLinearEquiv.apply_symm_apply] at this
  have hū : ContinuousOn ū (closure (domainOuter 𝔹)) := continuousOn_extendFrom subset_rfl hlim
  have hūu : ∀ x ∈ domainOuter 𝔹, ū x = (u : 𝔼 → 𝕍) x := fun x hx =>
    extendFrom_eq (subset_closure hx) (hcu x hx).tendsto
  have hūf : ∀ V : 𝕊ₛ, ū (𝔢 V) = f V := fun V => by
    refine extendFrom_eq ?_ (hf V)
    rw [closure_domainOuter_eq_union]; exact Or.inr (hS V)
  obtain ⟨c₁, c₂⟩ := cCont_rows hū
  obtain ⟨Ho, Hi⟩ := helmMatrixCauchyOut_eq_of_radiating hk 𝔹 r₁.partsContDiffOn
    r₂.partsContDiffOn hmon c₁ c₂ (fun x hx => by simp only [rowFst, hūu x hx])
    (fun x hx => by simp only [rowSnd, hūu x hx]) hrad
  have hb₁ : ∀ ζ ∈ (unitBallDomain (n + 1 + n + 1)).boundary,
      (sphereRow f).1 ζ = rowFst ū (𝔢 ζ) := fun ζ hζ => by
    have hζ' : ζ ∈ 𝕊ₛ := by rwa [boundary_unitBallDomain] at hζ
    simp only [sphereRow, sphereExtend_of_mem _ hζ', SphereHolder.row, rowFst, hūf ⟨ζ, hζ'⟩]
  have hb₂ : ∀ ζ ∈ (unitBallDomain (n + 1 + n + 1)).boundary,
      (sphereRow f).2 ζ = rowSnd ū (𝔢 ζ) := fun ζ hζ => by
    have hζ' : ζ ∈ 𝕊ₛ := by rwa [boundary_unitBallDomain] at hζ
    simp only [sphereRow, sphereExtend_of_mem _ hζ', SphereHolder.row, rowSnd, hūf ⟨ζ, hζ'⟩]
  have hC : ∀ Y, ballCauchyK k f Y = circDiag (helmMatrixCauchyOut n 𝔹 k
      (fun ζ => rowFst ū (𝔢 ζ)) (fun ζ => rowSnd ū (𝔢 ζ)) Y) := fun Y => by
    rw [ballCauchyK, helmMatrixCauchyOut_congr 𝔹 hb₁ hb₂ Y]
  have hneg : ∀ p : 𝔸 × 𝔸, circDiag (-p) = -circDiag p := fun p => by
    have := circDiag_smul (-1 : ℂ) p
    rwa [neg_one_smul, neg_one_smul] at this
  constructor
  · refine Subtype.ext (funext fun x => ?_)
    simp only [ballCp, smoothMatFun.coe_ofFamily]
    by_cases hx : x ∈ domainInner 𝔹
    · rw [indicator_of_mem hx, hC, Hi x hx]; simp [circDiag]
    · rw [indicator_of_notMem hx]; rfl
  · refine Subtype.ext (funext fun x => ?_)
    simp only [ballCm, smoothMatFun.coe_ofFamily, Submodule.coe_neg, Submodule.coe_smul_of_tower,
      Pi.neg_apply, Pi.smul_apply]
    by_cases hx : x ∈ domainOuter 𝔹
    · rw [indicator_of_mem hx, hC, Ho x hx, hneg, hrow x hx, ← circDiag_smul]; rfl
    · rw [indicator_of_notMem hx, u.2.2.2 x hx, smul_zero, neg_zero]

end Radiating

/-! ## The calculus -/

/-- **The operator calculus of [ABBDeSS12b] on the unit ball**: every field of
`ClassicalAnalysis.RiemannCalculus` is a theorem, for `n ≥ 2` (the library's `n ≥ 1`), `k ≠ 0`,
`0 < ν < 1`. -/
def ballRiemannCalculus (hn : 1 ≤ n) {k : ℝ} (hk : k ≠ 0) {ν : ℝ≥0} (hν : 0 < ν) (hν1 : ν < 1) :
    RiemannCalculus (ℂ × ℂ) (SphereHolder n ν) (smoothMatFun (domainInner 𝔹))
      (smoothMatFun (domainOuter 𝔹)) where
  Dp := matDiracK (isOpen_domainInner 𝔹) k
  D0p := matDirac0 (isOpen_domainInner 𝔹)
  Kp := matK (isOpen_domainInner 𝔹) k
  Dm := matDiracK (isOpen_domainOuter 𝔹) k
  Ddp := matDiracKDagger (isOpen_domainInner 𝔹) k
  Lp := matHelmholtz (isOpen_domainInner 𝔹) k
  bvp := ballBV ν isBallSide_inner
  bvm := ballBV ν isBallSide_outer
  Cp := ballCp k ν hn hk hν
  Cm := ballCm k ν hn hk hν
  C0p := ballC0p ν hν
  C0m := ballC0m ν hν
  H0 := sphereHolderHilbert hν hν1
  Wb := sphereHolderW k hn hk hν hν1
  Tp := ballTp n k hk
  Tm := ballTm n k hk
  dom := ballDom n
  domp := traceSubmodule (domainInner 𝔹) ν
  domm := traceSubmodule (domainOuter 𝔹) ν ⊓ radiatingSubmodule n (domainOuter 𝔹)
  c := hermConst n
  c_ne_zero := hermConst_ne_zero
  one_le_norm_c := one_le_norm_hermConst n
  Dp_eq := matDiracK_eq _ k
  four_Ddp_Dp u _ := four_matDiracKDagger_matDiracK _ k u
  Kp_mem _ hu := matK_mem_ballDom hu
  Cp_mem g := ⟨_, hasBallTrace_ballCp hn hk hν hν1 g⟩
  Cm_mem g := ⟨⟨_, hasBallTrace_ballCm hn hk hν hν1 g⟩, ballCm_mem_radiatingSubmodule hn hk hν g⟩
  Wb_compact := isCompactOperator_sphereHolderW hn hk hν hν1
  plemelj0_plus := ballBV_ballC0p hν hν1
  plemelj0_minus := ballBV_ballC0m hν hν1
  weak_plus := ballBV_ballCp_sub hn hk hν hν1
  weak_minus := ballBV_ballCm_sub hn hk hν hν1
  Dp_Cp := matDiracK_ballCp hn hk hν
  Dm_Cm := matDiracK_ballCm hn hk hν
  borelPompeiu_plus _ hu := (ballHelmBorelPompeiu hn hk hν hν1 hu).1
  borelPompeiu_minus _ hu := (ballHelmBorelPompeiu hn hk hν hν1 hu).2
  Dp_Tp _ hu := matDiracK_ballTp hk (ballDom_le_ballBdd hu)
  Dm_Tm _ hu := matDiracK_ballTm hk (ballDom_le_ballBdd hu)
  cauchy_plus _ hu hD := ballCauchy_plus hn hk hν hu hD
  cauchy_minus _ hu hD := ballCauchy_minus_of_radiating hn hk hν hu.1 hu.2 hD
  Dp_smul := smoothMatFun.op_smul _ _
  Dm_smul := smoothMatFun.op_smul _ _
  bvp_smul := ballBV_smul isBallSide_inner
  bvm_smul := ballBV_smul isBallSide_outer
  Cp_smul := ballCp_smul hn hk hν
  Cm_smul := ballCm_smul hn hk hν

end CliffordAnalysis
