/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hermitian.BallHelmholtzTeodorescu

/-!
# The classes and the Teodorescu transform of the calculus of [ABBDeSS12b] on the ball

The classes `dom`, `domp` and the Teodorescu transforms `Tp`, `Tm` of a concrete
`ClassicalAnalysis.RiemannCalculus` for R. Abreu Blaya, J. Bory Reyes, F. Brackx, H. De Schepper and
F. Sommen, *Boundary value problems associated to a Hermitian Helmholtz equation* [ABBDeSS12b], on
the unit ball `B` of `ℝ^{2n}` (the paper's `n` written `n + 1`), `k ≠ 0`, with the spaces
`smoothMatFun B`, `smoothMatFun (ℝ^{2n} ∖ B̄)` of `Hermitian/HelmholtzMatrixFunctions.lean`
(matrix functions smooth in `B`, resp. outside `B̄`) and the boundary values of
`Hermitian/BallHelmholtzCauchy.lean`.

* **The values of `𝒟^𝒦`** (`matDiracK_apply_eq`): on a matrix function with first row `(G₁, G₂)` in
  `Ω`, `𝒟^𝒦` is the first row `helmDiracRow` of [ABBDeSS12b, Definition 3].
* **`C¹(B̄)`** (`ballDom`): the matrix functions smooth in `B` that agree in `B` with a matrix function
  of class `C¹` on an open set containing `B̄`; they have the restriction to `S` as boundary value
  in `C^{0,ν}(S)` (`hasBallTrace_ballDom`, a `C¹` function being Lipschitz on the convex compact
  `B̄`), and `𝒦` preserves the class (`matK_mem_ballDom`).
* **`T^K_B`** (`ballTp`, `ballTm`): on the matrix functions smooth and bounded in `B`
  (`ballBdd`), `G₁₂ ↦ T^K_B[G₁₂]` restricted to `B` and to the exterior, `C^∞` there
  (`partsSmoothOn_helmMatTeodOut`), extended to `smoothMatFun B` along a complement of `ballBdd`.
* **The fields**: Proposition 3 on `C¹(B̄)` (`matDiracK_ballTp`, `matDiracK_ballTm`, the fields
  `Dp_Tp`, `Dm_Tm`) and Proposition 1 on `C¹(B̄)` (`ballHelmBorelPompeiu`,
  the fields `borelPompeiu_plus`, `borelPompeiu_minus`): `𝒟^𝒦 G₁₂` of `G₁₂ ∈ C¹(B̄)` is bounded in
  `B`, so `T^K_B` acts on it by the integral, and Proposition 1 with `T^K_Ω`
  (`helmMatrixCauchyOut_add_helmMatTeodOut`) applies.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory ClassicalAnalysis
open scoped TensorProduct NNReal ContDiff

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

/-! ## The values of `𝒟^𝒦` -/

section Values

variable {k : ℝ} {Ω : Set (EuclideanPoint (n + 1 + n + 1))}

/-- **`𝒟^𝒦` on a matrix function with first row `(G₁, G₂)`** in `Ω` is `helmDiracRow`, the first row
of [ABBDeSS12b, Definition 3]. -/
theorem matDiracK_apply_eq (hΩ : IsOpen Ω) {G₁ G₂ : 𝔼 → 𝔸} (h₁ : PartsSmoothOn G₁ Ω)
    (h₂ : PartsSmoothOn G₂ Ω) (u : smoothMatFun Ω) (hu : ∀ x ∈ Ω, (u : 𝔼 → 𝕍) x = circDiag (G₁ x, G₂ x))
    {x : 𝔼} (hx : x ∈ Ω) :
    (matDiracK hΩ k u : 𝔼 → 𝕍) x = circDiag (helmDiracRow n k G₁ G₂ x) := by
  have hp : ∀ x ∈ Ω, diagFst (u : 𝔼 → 𝕍) x = G₁ x + G₂ x := fun x hx => by
    simp only [diagFst, hu x hx, circDiag, AlgEquiv.symm_apply_apply]
  have hq : ∀ x ∈ Ω, diagSnd (u : 𝔼 → 𝕍) x = G₁ x - G₂ x := fun x hx => by
    simp only [diagSnd, hu x hx, circDiag, AlgEquiv.symm_apply_apply]
  have hev₁ : diagFst (u : 𝔼 → 𝕍) =ᶠ[𝓝 x] fun y => G₁ y + G₂ y :=
    Filter.eventually_of_mem (hΩ.mem_nhds hx) hp
  have hev₂ : diagSnd (u : 𝔼 → 𝕍) =ᶠ[𝓝 x] fun y => G₁ y - G₂ y :=
    Filter.eventually_of_mem (hΩ.mem_nhds hx) hq
  obtain ⟨d₁, d₂⟩ := diag_helmDiracRow k (h₁.partsDifferentiableAt hΩ hx)
    (h₂.partsDifferentiableAt hΩ hx)
  rw [← ofDiag_diagFst_diagSnd ((matDiracK hΩ k u : smoothMatFun Ω) : 𝔼 → 𝕍)]
  simp only [matDiracK, smoothMatFun.diagFst_op, smoothMatFun.diagSnd_op, indicator_of_mem hx,
    ofDiag]
  rw [(isSmoothLocalOp_helmJ hΩ _ _).congr _ _ x hx hev₁,
    (isSmoothLocalOp_helmX hΩ _ _).congr _ _ x hx hev₂, ← d₁, ← d₂]
  rfl

end Values

/-! ## Rows -/

section Rows

/-- The first entry `g₁` of the first row of a matrix function in diagonal coordinates. -/
def rowFst (u : 𝔼 → 𝕍) : 𝔼 → 𝔸 := fun x => (circRow (u x)).1

/-- The second entry `g₂` of the first row. -/
def rowSnd (u : 𝔼 → 𝕍) : 𝔼 → 𝔸 := fun x => (circRow (u x)).2

theorem circDiag_rowFst_rowSnd (u : 𝔼 → 𝕍) (x : 𝔼) :
    circDiag (rowFst u x, rowSnd u x) = u x := circDiag_circRow _

private theorem rowFst_eq (u : 𝔼 → 𝕍) :
    rowFst u = fun x => (1 / 2 : ℂ) • (diagFst u x + diagSnd u x) := rfl

private theorem rowSnd_eq (u : 𝔼 → 𝕍) :
    rowSnd u = fun x => (1 / 2 : ℂ) • (diagFst u x - diagSnd u x) := rfl

theorem rowFst_of_eq {u : 𝔼 → 𝕍} {x : 𝔼} {a : 𝔸 × 𝔸} (h : u x = circDiag a) :
    rowFst u x = a.1 := by rw [rowFst, h, circRow_circDiag]

theorem rowSnd_of_eq {u : 𝔼 → 𝕍} {x : 𝔼} {a : 𝔸 × 𝔸} (h : u x = circDiag a) :
    rowSnd u x = a.2 := by rw [rowSnd, h, circRow_circDiag]

theorem rowFst_add_smul (u v : 𝔼 → 𝕍) (z : ℂ) :
    rowFst (u + z • v) = fun x => rowFst u x + z • rowFst v x := by
  simp only [rowFst_eq, diagFst_add, diagSnd_add, diagFst_smul, diagSnd_smul]
  funext x; module

theorem rowSnd_add_smul (u v : 𝔼 → 𝕍) (z : ℂ) :
    rowSnd (u + z • v) = fun x => rowSnd u x + z • rowSnd v x := by
  simp only [rowSnd_eq, diagFst_add, diagSnd_add, diagFst_smul, diagSnd_smul]
  funext x; module

variable {Ω : Set (EuclideanPoint (n + 1 + n + 1))}

theorem partsSmoothOn_rowFst {u : 𝔼 → 𝕍} (hu : u ∈ smoothMatFun Ω) :
    PartsSmoothOn (rowFst u) Ω ∧ PartsSmoothOn (rowSnd u) Ω :=
  ⟨(hu.1.add hu.2.1).const_smul (1 / 2 : ℂ),
    ((hu.1.add hu.2.1.neg).const_smul (1 / 2 : ℂ)).congr fun x _ => by
      simp only [rowSnd_eq, sub_eq_add_neg]⟩

end Rows

/-! ## `C¹(B̄)` and the bounded functions -/

section Classes

variable {ν : ℝ≥0} {k : ℝ}

private theorem cliffordContDiffOn_add_smul {U : Set 𝔼} {a b c : 𝔼 → ℛ}
    (ha : CliffordContDiffOn 1 a U) (hb : CliffordContDiffOn 1 b U) (hc : CliffordContDiffOn 1 c U)
    (r s : ℝ) : CliffordContDiffOn 1 (fun y => a y + r • b y - s • c y) U := by
  unfold CliffordContDiffOn at *
  have e : cliffordCoordinates (fun y => a y + r • b y - s • c y) =
      fun y => cliffordCoordinates a y + r • cliffordCoordinates b y -
        s • cliffordCoordinates c y := funext fun y => by
    simp [cliffordCoordinates_apply, map_add, map_sub, map_smul]
  rw [e]
  exact (ha.add (hb.const_smul r)).sub (hc.const_smul s)

theorem PartsContDiffOn.add_smul {U : Set 𝔼} {g h : 𝔼 → 𝔸} (hg : PartsContDiffOn g U)
    (hh : PartsContDiffOn h U) (z : ℂ) : PartsContDiffOn (fun x => g x + z • h x) U := by
  refine ⟨(cliffordContDiffOn_add_smul hg.re hh.re hh.im z.re z.im).congr ?_,
    ((cliffordContDiffOn_add_smul hg.im hh.im hh.re z.re (-z.im))).congr ?_⟩ <;>
  · intro y _
    simp [reF, imF, complexifyRe_smul, complexifyIm_smul]
    abel

theorem PartsContDiffOn.mono {U V : Set 𝔼} {g : 𝔼 → 𝔸} (hg : PartsContDiffOn g U) (h : V ⊆ U) :
    PartsContDiffOn g V :=
  ⟨ContDiffOn.mono hg.re h, ContDiffOn.mono hg.im h⟩

variable (n) in
/-- **`C¹(B̄)`**: the matrix functions smooth in `B` whose first row agrees in `B` with one of class
`C¹` on an open set containing `B̄`. -/
def ballDom : Submodule ℂ (smoothMatFun (domainInner 𝔹)) where
  carrier := {u | ∃ U : Set 𝔼, IsOpen U ∧ closure (domainInner 𝔹) ⊆ U ∧ ∃ g₁ g₂ : 𝔼 → 𝔸,
    PartsContDiffOn g₁ U ∧ PartsContDiffOn g₂ U ∧
      ∀ x ∈ domainInner 𝔹, (u : 𝔼 → 𝕍) x = circDiag (g₁ x, g₂ x)}
  add_mem' := by
    rintro u v ⟨U, hU, hUs, g₁, g₂, hg₁, hg₂, hg⟩ ⟨V, hV, hVs, h₁, h₂, hh₁, hh₂, hh⟩
    refine ⟨U ∩ V, hU.inter hV, subset_inter hUs hVs, fun x => g₁ x + (1 : ℂ) • h₁ x,
      fun x => g₂ x + (1 : ℂ) • h₂ x, (hg₁.mono inter_subset_left).add_smul
        (hh₁.mono inter_subset_right) 1, (hg₂.mono inter_subset_left).add_smul
        (hh₂.mono inter_subset_right) 1, fun x hx => ?_⟩
    have h := circDiag_add_smul (g₁ x, g₂ x) (h₁ x, h₂ x) 1
    simp only [Prod.mk_add_mk, one_smul] at h ⊢
    rw [Submodule.coe_add, Pi.add_apply, hg x hx, hh x hx, ← h]
  zero_mem' := ⟨univ, isOpen_univ, subset_univ _, 0, 0, partsContDiffOn_const 0,
    partsContDiffOn_const 0, fun x _ => by simp [circDiag]; rfl⟩
  smul_mem' z u := by
    rintro ⟨U, hU, hUs, g₁, g₂, hg₁, hg₂, hg⟩
    refine ⟨U, hU, hUs, fun x => 0 + z • g₁ x, fun x => 0 + z • g₂ x,
      (partsContDiffOn_const 0).add_smul hg₁ z, (partsContDiffOn_const 0).add_smul hg₂ z,
      fun x hx => ?_⟩
    have h := circDiag_add_smul (0, 0) (g₁ x, g₂ x) z
    simp only [Prod.mk_add_mk, Prod.smul_mk] at h ⊢
    rw [Submodule.coe_smul_of_tower, Pi.smul_apply, hg x hx, h]
    simp [circDiag]

variable (n) in
/-- **The matrix functions smooth and bounded in `B`**, the class on which `T^K_B` acts by the
integral. -/
def ballBdd : Submodule ℂ (smoothMatFun (domainInner 𝔹)) where
  carrier := {u | ∃ M, PartsBoundedOn (rowFst (u : 𝔼 → 𝕍)) (domainInner 𝔹) M ∧
    PartsBoundedOn (rowSnd (u : 𝔼 → 𝕍)) (domainInner 𝔹) M}
  add_mem' := by
    rintro u v ⟨M, hM₁, hM₂⟩ ⟨N, hN₁, hN₂⟩
    refine ⟨max (M + (|(1 : ℂ).re| + |(1 : ℂ).im|) * N) (M + (|(1 : ℂ).re| + |(1 : ℂ).im|) * N),
      ?_, ?_⟩ <;> rw [max_self, Submodule.coe_add, ← one_smul ℂ (v : 𝔼 → 𝕍)]
    · rw [rowFst_add_smul]; exact hM₁.add_smul hN₁ 1
    · rw [rowSnd_add_smul]; exact hM₂.add_smul hN₂ 1
  zero_mem' := ⟨0, fun y _ => by simp [rowFst, circRow, reF, imF],
    fun y _ => by simp [rowSnd, circRow, reF, imF]⟩
  smul_mem' z u := by
    rintro ⟨M, hM₁, hM₂⟩
    have h0 : ∀ w : 𝔼 → 𝕍, z • w = 0 + z • w := fun w => (zero_add _).symm
    refine ⟨0 + (|z.re| + |z.im|) * M, ?_, ?_⟩ <;> rw [Submodule.coe_smul_of_tower, h0]
    · rw [rowFst_add_smul]
      have h0 : PartsBoundedOn (rowFst (0 : 𝔼 → 𝕍)) (domainInner 𝔹) 0 := fun y _ => by
        simp [rowFst, circRow, reF, imF]
      exact h0.add_smul hM₁ z
    · rw [rowSnd_add_smul]
      have h0 : PartsBoundedOn (rowSnd (0 : 𝔼 → 𝕍)) (domainInner 𝔹) 0 := fun y _ => by
        simp [rowSnd, circRow, reF, imF]
      exact h0.add_smul hM₂ z

end Classes

/-! ## Congruence -/

section Congr

variable {k : ℝ} {p : (ℝ → ℝ) × (ℝ → ℝ)}

/-- `cInt` depends only on the almost-everywhere class. -/
theorem cInt_congr_ae {α : Type*} [MeasurableSpace α] {μ : Measure α} {F G : α → 𝔸}
    (h : F =ᵐ[μ] G) : cInt μ F = cInt μ G := by
  have h₁ : (fun a => 𝔈 (reF F a)) =ᵐ[μ] fun a => 𝔈 (reF G a) :=
    h.mono fun x hx => by simp only [reF, hx]
  have h₂ : (fun a => 𝔈 (imF F a)) =ᵐ[μ] fun a => 𝔈 (imF G a) :=
    h.mono fun x hx => by simp only [imF, hx]
  simp only [cInt, integral_congr_ae h₁, integral_congr_ae h₂]

/-- `C^K_Γ` depends only on the densities on `∂Γ`. -/
theorem helmMatrixCauchyOut_congr (D : SmoothDomain (n + 1 + n + 1)) {g₁ g₂ h₁ h₂ : 𝔼₂ → 𝔸}
    (h₁₂ : ∀ ζ ∈ D.boundary, g₁ ζ = h₁ ζ) (h₂₂ : ∀ ζ ∈ D.boundary, g₂ ζ = h₂ ζ) (Y : 𝔼) :
    helmMatrixCauchyOut n D k g₁ g₂ Y = helmMatrixCauchyOut n D k h₁ h₂ Y := by
  simp only [helmMatrixCauchyOut, hIntegral_eq_cInt]
  refine Prod.ext ?_ ?_ <;> dsimp only <;>
    exact cInt_congr_ae (D.ae_mem_boundary.mono fun ζ hζ => by simp only [h₁₂ ζ hζ, h₂₂ ζ hζ])

/-- `T^K_Ω` depends only on the data on `Ω`. -/
private theorem helmMatTeodOf_congr {Ω : Set 𝔼} (hΩ : MeasurableSet Ω) {g₁ g₂ h₁ h₂ : 𝔼 → 𝔸}
    (e₁ : ∀ x ∈ Ω, g₁ x = h₁ x) (e₂ : ∀ x ∈ Ω, g₂ x = h₂ x) :
    helmMatTeodOf n k p Ω g₁ g₂ = helmMatTeodOf n k p Ω h₁ h₂ := by
  have hC : ∀ {u v : 𝔼 → 𝔸}, (∀ x ∈ Ω, u x = v x) →
      helmTeodCOf n k p Ω u = helmTeodCOf n k p Ω v ∧
        helmTeodCJOf n k p Ω u = helmTeodCJOf n k p Ω v := fun {u v} h =>
    ⟨funext fun Y => by
      rw [helmTeodCOf_eq hΩ, helmTeodCOf_eq hΩ]
      exact cInt_congr_ae ((ae_restrict_iff' hΩ).2 (.of_forall fun x hx => by simp only [h x hx])),
    funext fun Y => by
      rw [helmTeodCJOf_eq hΩ, helmTeodCJOf_eq hΩ]
      exact cInt_congr_ae ((ae_restrict_iff' hΩ).2 (.of_forall fun x hx => by simp only [h x hx]))⟩
  obtain ⟨c₁, j₁⟩ := hC e₁
  obtain ⟨c₂, j₂⟩ := hC e₂
  simp only [helmMatTeodOf, helmTeod₁Of, helmTeod₂Of, c₁, j₁, c₂, j₂]

private theorem helmMatTeodOut_congr {Ω : Set 𝔼} (hΩ : MeasurableSet Ω) {g₁ g₂ h₁ h₂ : 𝔼 → 𝔸}
    (e₁ : ∀ x ∈ Ω, g₁ x = h₁ x) (e₂ : ∀ x ∈ Ω, g₂ x = h₂ x) :
    helmMatTeodOut n k Ω g₁ g₂ = helmMatTeodOut n k Ω h₁ h₂ := by
  simp only [helmMatTeodOut, helmMatTeodOf_congr hΩ e₁ e₂]

/-- The diagonal coordinates are complex-homogeneous. -/
theorem circDiag_smul (c : ℂ) (a : 𝔸 × 𝔸) : circDiag (c • a) = c • circDiag a := by
  have h := circDiag_add_smul 0 a c
  rwa [zero_add, show circDiag (0 : 𝔸 × 𝔸) = 0 by simp [circDiag], zero_add] at h

end Congr

/-! ## The Teodorescu transform on the ball -/

section Teodorescu

variable {k : ℝ}

variable (k) in
/-- **`T^K_B[G₁₂]`** in diagonal coordinates, for the first row of `u`. -/
def ballTeodK (u : 𝔼 → 𝕍) : 𝔼 → 𝕍 := fun Y =>
  circDiag ((helmMatTeodOut n k (domainInner 𝔹) (rowFst u) (rowSnd u)).1 Y,
    (helmMatTeodOut n k (domainInner 𝔹) (rowFst u) (rowSnd u)).2 Y)

private theorem bdd_rows (u : ballBdd n) : ∃ M,
    PartsBoundedOn (rowFst ((u : smoothMatFun (domainInner 𝔹)) : 𝔼 → 𝕍)) (domainInner 𝔹) M ∧
      PartsBoundedOn (rowSnd ((u : smoothMatFun (domainInner 𝔹)) : 𝔼 → 𝕍)) (domainInner 𝔹) M :=
  u.2

theorem ballTeodK_smooth (hk : k ≠ 0) (u : ballBdd n) {S : Set 𝔼}
    (hS : S = domainInner 𝔹 ∨ S = (closure (domainInner 𝔹))ᶜ) :
    PartsSmoothOn (diagFst (ballTeodK k ((u : smoothMatFun (domainInner 𝔹)) : 𝔼 → 𝕍))) S ∧
      PartsSmoothOn (diagSnd (ballTeodK k ((u : smoothMatFun (domainInner 𝔹)) : 𝔼 → 𝕍))) S := by
  obtain ⟨L, hL⟩ := exists_euclideanNorm_le_of_domainInner 𝔹
  obtain ⟨M, hM₁, hM₂⟩ := bdd_rows u
  obtain ⟨s₁, s₂⟩ := partsSmoothOn_rowFst (u : smoothMatFun (domainInner 𝔹)).2
  obtain ⟨t₁, t₂⟩ := partsSmoothOn_helmMatTeodOut hk (isOpen_domainInner 𝔹) hL hS s₁ s₂ hM₁ hM₂
  exact partsSmoothOn_diag_circDiag t₁ t₂

theorem ballTeodK_add_smul (hk : k ≠ 0) (u v : ballBdd n) (z : ℂ) (Y : 𝔼) :
    ballTeodK k (((u + z • v : ballBdd n) : smoothMatFun (domainInner 𝔹)) : 𝔼 → 𝕍) Y =
      ballTeodK k ((u : smoothMatFun (domainInner 𝔹)) : 𝔼 → 𝕍) Y +
        z • ballTeodK k ((v : smoothMatFun (domainInner 𝔹)) : 𝔼 → 𝕍) Y := by
  obtain ⟨L, hL⟩ := exists_euclideanNorm_le_of_domainInner 𝔹
  obtain ⟨M, hM₁, hM₂⟩ := bdd_rows u
  obtain ⟨N, hN₁, hN₂⟩ := bdd_rows v
  obtain ⟨s₁, s₂⟩ := partsSmoothOn_rowFst (u : smoothMatFun (domainInner 𝔹)).2
  obtain ⟨t₁, t₂⟩ := partsSmoothOn_rowFst (v : smoothMatFun (domainInner 𝔹)).2
  have e : (((u + z • v : ballBdd n) : smoothMatFun (domainInner 𝔹)) : 𝔼 → 𝕍) =
      ((u : smoothMatFun (domainInner 𝔹)) : 𝔼 → 𝕍) + z • ((v : smoothMatFun (domainInner 𝔹)) :
        𝔼 → 𝕍) := rfl
  obtain ⟨a₁, a₂⟩ := helmMatTeodOut_add_smul hk (isOpen_domainInner 𝔹) hL s₁ s₂ t₁ t₂
    (hM₁.mono_bound (le_max_left M N)) (hM₂.mono_bound (le_max_left M N))
    (hN₁.mono_bound (le_max_right M N)) (hN₂.mono_bound (le_max_right M N)) z Y
  simp only [ballTeodK, e, rowFst_add_smul, rowSnd_add_smul, a₁, a₂]
  rw [← circDiag_add_smul]; rfl

/-- The exterior of the ball lies outside the closed ball. -/
theorem domainOuter_subset_compl_closure :
    domainOuter 𝔹 ⊆ (closure (domainInner 𝔹))ᶜ := fun x hx h => by
  rw [closure_domainInner] at h
  exact absurd (show (𝔹).ρ ((𝔢).symm x) ≤ 0 from h) (not_le.2 hx)

variable (n k) in
/-- `T^K_B` on the bounded smooth functions, restricted to `B`. -/
def ballTpBdd (hk : k ≠ 0) : ballBdd n →ₗ[ℂ] smoothMatFun (domainInner 𝔹) :=
  smoothMatFun.ofFamily (Ω := domainInner 𝔹) (X := ballBdd n)
    (fun u => ballTeodK k ((u : smoothMatFun (domainInner 𝔹)) : 𝔼 → 𝕍))
    (fun u => ballTeodK_smooth hk u (.inl rfl)) fun u v z x _ => ballTeodK_add_smul hk u v z x

variable (n k) in
/-- `T^K_B` on the bounded smooth functions, restricted to the exterior of `B̄`. -/
def ballTmBdd (hk : k ≠ 0) : ballBdd n →ₗ[ℂ] smoothMatFun (domainOuter 𝔹) :=
  smoothMatFun.ofFamily (Ω := domainOuter 𝔹) (X := ballBdd n)
    (fun u => ballTeodK k ((u : smoothMatFun (domainInner 𝔹)) : 𝔼 → 𝕍))
    (fun u => ⟨(ballTeodK_smooth hk u (.inr rfl)).1.mono fun _ hx => domainOuter_subset_compl_closure hx,
      (ballTeodK_smooth hk u (.inr rfl)).2.mono fun _ hx => domainOuter_subset_compl_closure hx⟩)
    fun u v z x _ => ballTeodK_add_smul hk u v z x

variable (n k) in
/-- **The Teodorescu transform `T^K_B` in `B`** (the field `Tp`): `T^K_B` on the bounded smooth
functions, extended along a complement. -/
def ballTp (hk : k ≠ 0) : smoothMatFun (domainInner 𝔹) →ₗ[ℂ] smoothMatFun (domainInner 𝔹) :=
  ballTpBdd n k hk ∘ₗ Submodule.projectionOnto (ballBdd n)
    (Submodule.exists_isCompl (ballBdd n)).choose (Submodule.exists_isCompl (ballBdd n)).choose_spec

variable (n k) in
/-- **The Teodorescu transform `T^K_B` outside `B̄`** (the field `Tm`). -/
def ballTm (hk : k ≠ 0) : smoothMatFun (domainInner 𝔹) →ₗ[ℂ] smoothMatFun (domainOuter 𝔹) :=
  ballTmBdd n k hk ∘ₗ Submodule.projectionOnto (ballBdd n)
    (Submodule.exists_isCompl (ballBdd n)).choose (Submodule.exists_isCompl (ballBdd n)).choose_spec

private theorem ballTp_apply (hk : k ≠ 0) {u : smoothMatFun (domainInner 𝔹)} (hu : u ∈ ballBdd n) :
    (ballTp n k hk u : 𝔼 → 𝕍) = (domainInner 𝔹).indicator (ballTeodK k (u : 𝔼 → 𝕍)) := by
  rw [ballTp, LinearMap.comp_apply, Submodule.projectionOnto_apply_left _ ⟨u, hu⟩]; rfl

private theorem ballTm_apply (hk : k ≠ 0) {u : smoothMatFun (domainInner 𝔹)} (hu : u ∈ ballBdd n) :
    (ballTm n k hk u : 𝔼 → 𝕍) = (domainOuter 𝔹).indicator (ballTeodK k (u : 𝔼 → 𝕍)) := by
  rw [ballTm, LinearMap.comp_apply, Submodule.projectionOnto_apply_left _ ⟨u, hu⟩]; rfl

/-- `C¹(B̄)` lies in the bounded smooth functions. -/
theorem ballDom_le_ballBdd : ballDom n ≤ ballBdd n := by
  rintro u ⟨U, hU, hUs, g₁, g₂, hg₁, hg₂, hg⟩
  obtain ⟨M, hM₁, hM₂⟩ := exists_partsBoundedOn (isCompact_closure_domainInner 𝔹)
    (hg₁.cCont.mono hUs) (hg₂.cCont.mono hUs)
  refine ⟨M, fun y hy => ?_, fun y hy => ?_⟩
  · show ‖𝔈 (complexifyRe (rowFst _ y))‖ ≤ M ∧ ‖𝔈 (complexifyIm (rowFst _ y))‖ ≤ M
    rw [rowFst_of_eq (hg y hy)]; exact hM₁ y (subset_closure hy)
  · show ‖𝔈 (complexifyRe (rowSnd _ y))‖ ≤ M ∧ ‖𝔈 (complexifyIm (rowSnd _ y))‖ ≤ M
    rw [rowSnd_of_eq (hg y hy)]; exact hM₂ y (subset_closure hy)

/-- **[ABBDeSS12b, Proposition 3] on `C¹(B̄)` in `B`** (the field `Dp_Tp`):
`𝒟^𝒦 T^K_B[G₁₂] = cG₁₂`. -/
theorem matDiracK_ballTp (hk : k ≠ 0) {u : smoothMatFun (domainInner 𝔹)} (hu : u ∈ ballBdd n) :
    matDiracK (isOpen_domainInner 𝔹) k (ballTp n k hk u) = hermConst n • u := by
  obtain ⟨L, hL⟩ := exists_euclideanNorm_le_of_domainInner 𝔹
  obtain ⟨M, hM₁, hM₂⟩ := hu
  obtain ⟨s₁, s₂⟩ := partsSmoothOn_rowFst u.2
  obtain ⟨t₁, t₂⟩ := partsSmoothOn_helmMatTeodOut hk (isOpen_domainInner 𝔹) hL (.inl rfl) s₁ s₂
    hM₁ hM₂
  refine Subtype.ext (funext fun x => ?_)
  by_cases hx : x ∈ domainInner 𝔹
  · rw [matDiracK_apply_eq (isOpen_domainInner 𝔹) t₁ t₂ _ (fun y hy => by
      rw [ballTp_apply hk ⟨M, hM₁, hM₂⟩, indicator_of_mem hy]; rfl) hx,
      helmMatTeodOut_spec hk (isOpen_domainInner 𝔹) hL s₁.partsContDiffOn s₂.partsContDiffOn hM₁
        hM₂ (.inl hx), indicator_of_mem hx, indicator_of_mem hx, Submodule.coe_smul_of_tower,
      Pi.smul_apply, ← circDiag_rowFst_rowSnd (u : 𝔼 → 𝕍) x, ← circDiag_smul]
    rfl
  · rw [(matDiracK (isOpen_domainInner 𝔹) k (ballTp n k hk u)).2.2.2 x hx,
      (hermConst n • u).2.2.2 x hx]

/-- **[ABBDeSS12b, Proposition 3] on `C¹(B̄)` outside `B̄`** (the field `Dm_Tm`):
`𝒟^𝒦 T^K_B[G₁₂] = 0`. -/
theorem matDiracK_ballTm (hk : k ≠ 0) {u : smoothMatFun (domainInner 𝔹)} (hu : u ∈ ballBdd n) :
    matDiracK (isOpen_domainOuter 𝔹) k (ballTm n k hk u) = 0 := by
  obtain ⟨L, hL⟩ := exists_euclideanNorm_le_of_domainInner 𝔹
  obtain ⟨M, hM₁, hM₂⟩ := hu
  obtain ⟨s₁, s₂⟩ := partsSmoothOn_rowFst u.2
  obtain ⟨t₁, t₂⟩ := partsSmoothOn_helmMatTeodOut hk (isOpen_domainInner 𝔹) hL (.inr rfl) s₁ s₂
    hM₁ hM₂
  have hsub : domainOuter 𝔹 ⊆ (closure (domainInner 𝔹))ᶜ := domainOuter_subset_compl_closure
  refine Subtype.ext (funext fun x => ?_)
  by_cases hx : x ∈ domainOuter 𝔹
  · rw [matDiracK_apply_eq (isOpen_domainOuter 𝔹) (t₁.mono hsub) (t₂.mono hsub) _ (fun y hy => by
      rw [ballTm_apply hk ⟨M, hM₁, hM₂⟩, indicator_of_mem hy]; rfl) hx,
      helmMatTeodOut_spec hk (isOpen_domainInner 𝔹) hL s₁.partsContDiffOn s₂.partsContDiffOn hM₁
        hM₂ (.inr (hsub hx)), indicator_of_notMem fun h => hsub hx (subset_closure h),
      indicator_of_notMem fun h => hsub hx (subset_closure h)]
    simp [circDiag]
  · rw [(matDiracK (isOpen_domainOuter 𝔹) k (ballTm n k hk u)).2.2.2 x hx]; rfl

end Teodorescu

/-! ## The boundary values of `C¹(B̄)` and the Borel–Pompeiu fields -/

section BorelPompeiu

variable {ν : ℝ≥0} {k : ℝ}

private theorem convex_closure_domainInner : Convex ℝ (closure (domainInner 𝔹)) := by
  have h : domainInner 𝔹 = ((𝔢).symm : 𝔼 →L[ℝ] 𝔼₂).toLinearMap ⁻¹' Metric.ball 0 1 := by
    ext x
    simp only [domainInner, SmoothDomain.inner, unitBallDomain, unitBallDefining, mem_preimage,
      mem_ofPred_eq, Metric.mem_ball, dist_zero_right, ContinuousLinearMap.coe_coe,
      ContinuousLinearEquiv.coe_coe]
    rw [sub_neg, sq_lt_one_iff₀ (norm_nonneg _)]
  rw [h]
  exact ((convex_ball 0 1).linear_preimage _).closure

/-- The diagonal coordinates of a matrix function of class `C¹` on `U`, as a `C¹` map into
`CircVal`. -/
private theorem contDiffOn_circDiag {U : Set 𝔼} {g₁ g₂ : 𝔼 → 𝔸} (hg₁ : PartsContDiffOn g₁ U)
    (hg₂ : PartsContDiffOn g₂ U) : ContDiffOn ℝ 1 (fun x => circDiag (g₁ x, g₂ x)) U := by
  let Φ := LinearMap.toContinuousLinearMap (coordInvL (n := n))
  have h : ∀ {g : 𝔼 → 𝔸}, PartsContDiffOn g U → ContDiffOn ℝ 1 (fun x => 𝔮 (g x)) U :=
    fun {g} hg => (Φ.contDiff.comp_contDiffOn (hg.re.prodMk hg.im)).congr fun x _ =>
      (coordInvL_coord (g x)).symm
  exact (h ((hg₁.add_smul hg₂ 1))).prodMk (h (hg₁.add_smul hg₂ (-1))) |>.congr fun x _ => by
    simp only [circDiag, one_smul, neg_one_smul, sub_eq_add_neg]

/-- **The boundary value of a function of `C¹(B̄)`**: the restriction of the `C¹` extension to `S`,
in `C^{0,ν}(S)` (a `C¹` function is Lipschitz on the convex compact `B̄`). -/
private theorem exists_hasBallTrace_of_contDiffOn (hν : 0 < ν) (hν1 : ν ≤ 1) {U : Set 𝔼} (hU : IsOpen U)
    (hUs : closure (domainInner 𝔹) ⊆ U) {g₁ g₂ : 𝔼 → 𝔸} (hg₁ : PartsContDiffOn g₁ U)
    (hg₂ : PartsContDiffOn g₂ U) :
    ∃ f : SphereHolder n ν, (∀ V : 𝕊ₛ, f V = circDiag (g₁ (𝔢 V), g₂ (𝔢 V))) ∧
      ∀ u : 𝔼 → 𝕍, (∀ x ∈ domainInner 𝔹, u x = circDiag (g₁ x, g₂ x)) →
        HasBallTrace (domainInner 𝔹) u f := by
  have hc := contDiffOn_circDiag hg₁ hg₂
  obtain ⟨K, hK⟩ := (hc.mono hUs).exists_lipschitzOnWith one_ne_zero convex_closure_domainInner
    (isCompact_closure_domainInner 𝔹)
  have hS : ∀ V : 𝕊ₛ, 𝔢 V ∈ closure (domainInner 𝔹) := fun V => by
    rw [closure_domainInner_eq_union]
    refine Or.inr ((mem_domainBoundary_euclideanSpaceEquiv 𝔹).2 ?_)
    rw [boundary_unitBallDomain]; exact V.2
  set W : 𝕊ₛ → 𝕍 := fun V => circDiag (g₁ (𝔢 V), g₂ (𝔢 V))
  have hW : LipschitzWith (K * ‖((𝔢 : 𝔼₂ ≃L[ℝ] 𝔼) : 𝔼₂ →L[ℝ] 𝔼)‖₊) W :=
    LipschitzWith.of_dist_le_mul fun V V' => by
      refine (hK.dist_le_mul _ (hS V) _ (hS V')).trans ?_
      have h := ((𝔢 : 𝔼₂ ≃L[ℝ] 𝔼) : 𝔼₂ →L[ℝ] 𝔼).le_opNorm ((V : 𝔼₂) - V')
      simp only [ContinuousLinearEquiv.coe_coe, map_sub] at h
      rw [NNReal.coe_mul, mul_assoc, Subtype.dist_eq, dist_eq_norm, dist_eq_norm, coe_nnNorm]
      exact mul_le_mul_of_nonneg_left h K.2
  have h2 : ∀ V V' : 𝕊ₛ, edist V V' ≤ 2 := fun V V' => by
    have hV : ‖(V : 𝔼₂)‖ = 1 := by simp
    have hV' : ‖(V' : 𝔼₂)‖ = 1 := by simp
    have := norm_sub_le (V : 𝔼₂) V'
    rw [edist_dist, Subtype.dist_eq, dist_eq_norm]
    calc ENNReal.ofReal ‖(V : 𝔼₂) - V'‖ ≤ ENNReal.ofReal 2 :=
          ENNReal.ofReal_le_ofReal (by linarith)
      _ = 2 := by norm_num
  have hH := (hW.holderWith).of_le h2 hν1
  refine ⟨HolderSpace.ofHolderWith hν W hH, fun V => rfl, fun u hu V => ?_⟩
  have hcont : ContinuousAt (fun x => circDiag (g₁ x, g₂ x)) (𝔢 V) :=
    (hc.continuousOn.continuousAt (hU.mem_nhds (hUs (hS V))))
  exact (hcont.tendsto.mono_left nhdsWithin_le_nhds).congr'
    (eventually_nhdsWithin_of_forall fun x hx => (hu x hx).symm)

/-- **`C¹(B̄)` has boundary values in `C^{0,ν}(S)`.** -/
private theorem ballDom_le_traceSubmodule (hν : 0 < ν) (hν1 : ν ≤ 1) :
    ballDom n ≤ traceSubmodule (domainInner 𝔹) ν := by
  rintro u ⟨U, hU, hUs, g₁, g₂, hg₁, hg₂, hg⟩
  obtain ⟨f, -, hf⟩ := exists_hasBallTrace_of_contDiffOn hν hν1 hU hUs hg₁ hg₂
  exact ⟨f, hf _ hg⟩

private theorem sphereRow_of_eq {f : SphereHolder n ν} {g₁ g₂ : 𝔼 → 𝔸}
    (hf : ∀ V : 𝕊ₛ, f V = circDiag (g₁ (𝔢 V), g₂ (𝔢 V))) (ζ : 𝔼₂) (hζ : ζ ∈ (unitBallDomain (n + 1 + n + 1)).boundary) :
    (sphereRow f).1 ζ = g₁ (𝔢 ζ) ∧ (sphereRow f).2 ζ = g₂ (𝔢 ζ) := by
  rw [boundary_unitBallDomain] at hζ
  refine ⟨?_, ?_⟩ <;> simp only [sphereRow, sphereExtend_of_mem _ hζ, SphereHolder.row, hf,
    circRow_circDiag]

/-- **[ABBDeSS12b, Proposition 1] on `C¹(B̄)`** (the fields `borelPompeiu_plus`,
`borelPompeiu_minus`): `C^K_Γ[[G₁₂]⁺] + T^K_B[𝒟^𝒦 G₁₂]` is `cG₁₂` in `B` and `0` outside `B̄`. -/
theorem ballHelmBorelPompeiu (hn : 1 ≤ n) (hk : k ≠ 0) (hν : 0 < ν) (hν1 : ν < 1)
    {u : smoothMatFun (domainInner 𝔹)} (hu : u ∈ ballDom n) :
    ballCp k ν hn hk hν (ballBV ν isBallSide_inner u) +
        ballTp n k hk (matDiracK (isOpen_domainInner 𝔹) k u) = hermConst n • u ∧
      ballCm k ν hn hk hν (ballBV ν isBallSide_inner u) +
        ballTm n k hk (matDiracK (isOpen_domainInner 𝔹) k u) = 0 := by
  obtain ⟨U, hU, hUs, g₁, g₂, hg₁, hg₂, hg⟩ := hu
  obtain ⟨f, hfV, hf⟩ := exists_hasBallTrace_of_contDiffOn hν hν1.le hU hUs hg₁ hg₂
  have hbv : ballBV ν isBallSide_inner u = f := ballBV_eq isBallSide_inner (hf _ hg)
  obtain ⟨r₁, r₂⟩ := partsSmoothOn_rowFst u.2
  have hs₁ : PartsSmoothOn g₁ (domainInner 𝔹) :=
    r₁.congr fun x hx => (rowFst_of_eq (hg x hx)).symm
  have hs₂ : PartsSmoothOn g₂ (domainInner 𝔹) :=
    r₂.congr fun x hx => (rowSnd_of_eq (hg x hx)).symm
  have hD : ∀ x ∈ domainInner 𝔹, (matDiracK (isOpen_domainInner 𝔹) k u : 𝔼 → 𝕍) x =
      circDiag (helmDiracRow n k g₁ g₂ x) := fun x hx =>
    matDiracK_apply_eq (isOpen_domainInner 𝔹) hs₁ hs₂ u hg hx
  obtain ⟨c₁, c₂⟩ := cCont_helmDiracRow (k := k) hU hg₁ hg₂
  obtain ⟨M, hM₁, hM₂⟩ := exists_partsBoundedOn (isCompact_closure_domainInner 𝔹)
    (c₁.mono hUs) (c₂.mono hUs)
  have hDb : matDiracK (isOpen_domainInner 𝔹) k u ∈ ballBdd n := ⟨M, fun y hy => by
      show ‖𝔈 (complexifyRe (rowFst _ y))‖ ≤ M ∧ ‖𝔈 (complexifyIm (rowFst _ y))‖ ≤ M
      rw [rowFst_of_eq (hD y hy)]; exact hM₁ y (subset_closure hy), fun y hy => by
      show ‖𝔈 (complexifyRe (rowSnd _ y))‖ ≤ M ∧ ‖𝔈 (complexifyIm (rowSnd _ y))‖ ≤ M
      rw [rowSnd_of_eq (hD y hy)]; exact hM₂ y (subset_closure hy)⟩
  have hT : ballTeodK k (matDiracK (isOpen_domainInner 𝔹) k u : 𝔼 → 𝕍) = fun Y =>
      circDiag ((helmMatTeodOut n k (domainInner 𝔹) (fun x => (helmDiracRow n k g₁ g₂ x).1)
          (fun x => (helmDiracRow n k g₁ g₂ x).2)).1 Y,
        (helmMatTeodOut n k (domainInner 𝔹) (fun x => (helmDiracRow n k g₁ g₂ x).1)
          (fun x => (helmDiracRow n k g₁ g₂ x).2)).2 Y) := by
    funext Y
    simp only [ballTeodK]
    rw [helmMatTeodOut_congr (isOpen_domainInner 𝔹).measurableSet
      (fun x hx => rowFst_of_eq (hD x hx)) (fun x hx => rowSnd_of_eq (hD x hx))]
  have hC : ∀ Y, ballCauchyK k f Y = circDiag (helmMatrixCauchyOut n 𝔹 k (fun ζ => g₁ (𝔢 ζ))
      (fun ζ => g₂ (𝔢 ζ)) Y) := fun Y => by
    simp only [ballCauchyK]
    rw [helmMatrixCauchyOut_congr 𝔹 (fun ζ hζ => (sphereRow_of_eq hfV ζ hζ).1)
      (fun ζ hζ => (sphereRow_of_eq hfV ζ hζ).2)]
  obtain ⟨BPi, BPo⟩ := helmMatrixCauchyOut_add_helmMatTeodOut 𝔹 hk hU hUs hg₁ hg₂ hs₁ hs₂
  have hcs : ∀ x, hermConst n • circDiag (g₁ x, g₂ x) =
      circDiag (hermConst n • g₁ x, hermConst n • g₂ x) := fun x => by
    rw [← circDiag_smul]; rfl
  constructor
  · refine Subtype.ext (funext fun x => ?_)
    rw [Submodule.coe_add, Pi.add_apply, hbv, ballTp_apply hk hDb, hT]
    by_cases hx : x ∈ domainInner 𝔹
    · simp only [ballCp, smoothMatFun.coe_ofFamily, indicator_of_mem hx, hC]
      rw [← circDiag_add, BPi x hx, Submodule.coe_smul_of_tower, Pi.smul_apply, hg x hx, hcs]
    · simp only [ballCp, smoothMatFun.coe_ofFamily, indicator_of_notMem hx, zero_add,
        Submodule.coe_smul_of_tower, Pi.smul_apply, u.2.2.2 x hx, smul_zero]
  · refine Subtype.ext (funext fun x => ?_)
    rw [Submodule.coe_add, Pi.add_apply, hbv, ballTm_apply hk hDb, hT]
    by_cases hx : x ∈ domainOuter 𝔹
    · simp only [ballCm, smoothMatFun.coe_ofFamily, indicator_of_mem hx, hC]
      rw [← circDiag_add, BPo x hx]
      simp [circDiag]
    · simp only [ballCm, smoothMatFun.coe_ofFamily, indicator_of_notMem hx, zero_add]
      rfl

/-- **`𝒦` preserves `C¹(B̄)`** (the field `Kp_mem`). -/
theorem matK_mem_ballDom {u : smoothMatFun (domainInner 𝔹)} (hu : u ∈ ballDom n) :
    matK (isOpen_domainInner 𝔹) k u ∈ ballDom n := by
  obtain ⟨U, hU, hUs, g₁, g₂, hg₁, hg₂, hg⟩ := hu
  refine ⟨U, hU, hUs, fun x => (0 + helmholtzK k • g₁ x) + (-helmholtzKDagger k) • g₂ x,
    fun x => (0 + (-helmholtzKDagger k) • g₁ x) + helmholtzK k • g₂ x,
    ((partsContDiffOn_const 0).add_smul hg₁ _).add_smul hg₂ _,
    ((partsContDiffOn_const 0).add_smul hg₁ _).add_smul hg₂ _, fun x hx => ?_⟩
  have hp : diagFst (u : 𝔼 → 𝕍) x = g₁ x + g₂ x := by
    simp only [diagFst, hg x hx, circDiag, AlgEquiv.symm_apply_apply]
  have hq : diagSnd (u : 𝔼 → 𝕍) x = g₁ x - g₂ x := by
    simp only [diagSnd, hg x hx, circDiag, AlgEquiv.symm_apply_apply]
  rw [← ofDiag_diagFst_diagSnd ((matK (isOpen_domainInner 𝔹) k u : smoothMatFun _) : 𝔼 → 𝕍)]
  simp only [matK, smoothMatFun.diagFst_op, smoothMatFun.diagSnd_op, indicator_of_mem hx, ofDiag,
    helmJ, helmX, hp, hq, circDiag, zero_smul, zero_add, helmholtzK, helmholtzKDagger]
  congr 1 <;> congr 1 <;> match_scalars <;> ring_nf

end BorelPompeiu

end CliffordAnalysis
