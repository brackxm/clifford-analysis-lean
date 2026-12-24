/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hermitian.HelmholtzWeakHolder

/-!
# Smooth circulant matrix functions on an open set and the operators of [ABBDeSS12b]

The function spaces `Vp`, `Vm` of a concrete `ClassicalAnalysis.RiemannCalculus` for
R. Abreu Blaya, J. Bory Reyes, F. Brackx, H. De Schepper and F. Sommen, *Boundary value problems
associated to a Hermitian Helmholtz equation* [ABBDeSS12b], on an open set `Ω` of `ℝ^{2n}` (the
paper's `n` written `n + 1`), with the perturbed Dirac operator `𝒟^𝒦`, its parts `𝒟_{(Z,Z†)}` and
`𝒦`, its conjugate `(𝒟^𝒦)†` and the Helmholtz operator `Δ + k²` as `ℂ`-linear maps that commute with
the constant circulant matrices.

* **Diagonal coordinates.** A circulant matrix function `[[g₁, g₂], [g₂, g₁]]` is stored by its
  diagonal coordinates `(g₁ + g₂, g₁ − g₂)` with values in `CircVal (2n)` (`diagFst`, `diagSnd`,
  `ofDiag`), so the constant complex circulant matrices `ℂ × ℂ` act componentwise and the
  circulant operators of the paper become diagonal: with `∂_Z + ∂_{Z†} = (i/2)∂_{X|}`,
  `∂_Z − ∂_{Z†} = −½∂_X`, `K − K† = ik/2`, `K + K† = −k/2`,
  `𝒟^𝒦 = ((i/2)(∂_{X|} + k), −½(∂_X + k))`, `𝒟_{(Z,Z†)} = ((i/2)∂_{X|}, −½∂_X)`,
  `𝒦 = (ik/2, −k/2)`, `(𝒟^𝒦)† = ((i/2)(∂_{X|} − k), ½(∂_X − k))`, `Δ + k² = (Δ + k², Δ + k²)`
  (`diag_helmDiracRow`: the diagonal coordinates of the first row `helmDiracRow` of `𝒟^𝒦 G₁₂`).
* **The space** `smoothMatFun Ω`: the matrix functions whose diagonal coordinates have smooth parts
  on `Ω` and which vanish off `Ω`, a `ℂ × ℂ`-module (so a `ℂ`-module).
* **The operators** (`smoothMatFun.op`): a pair of local operators on smooth functions, linear at
  the points of `Ω` and preserving smoothness (`IsSmoothLocalOp`), acting on the diagonal
  coordinates in `Ω`; they commute with `ℂ × ℂ` (`smoothMatFun.op_smul`). The first-order
  operators `a ∂_{X|} + b` and `a ∂_X + b` (`helmJ`, `helmX`) and `Δ + b` (`helmL`, `Δ` on both
  parts, `cLap`) are such; `∂_{X|}² = ∂_X² = −Δ` on smooth functions on an open set
  (`cDiracJ_cDiracJ_eq`, `cDirac_cDirac_eq`).
* **[ABBDeSS12b, (4)–(5)] pointwise**: `4(𝒟^𝒦)†𝒟^𝒦 = Δ + k²` on `smoothMatFun Ω`
  (`four_matDiracKDagger_matDiracK`), and `𝒟^𝒦 = 𝒟_{(Z,Z†)} + 𝒦` (`matDiracK_eq`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology ClassicalAnalysis
open scoped TensorProduct

namespace CliffordAnalysis

variable {n : ℕ}

local notation "ℛ" => EuclideanCliffordAlgebra (n + 1 + n + 1)
local notation "𝔸" => ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + 1 + n + 1)
local notation "𝔼" => EuclideanPoint (n + 1 + n + 1)
local notation "𝕍" => CircVal (n + 1 + n + 1)
local notation "𝔮" => CliffordOpAlg.equiv (n + 1 + n + 1)
local notation "𝔈" => euclideanCliffordCoordinateEquiv (n + 1 + n + 1)

/-! ## Diagonal coordinates -/

section Diagonal

/-- The first diagonal coordinate `g₁ + g₂` of a circulant matrix function. -/
def diagFst (u : 𝔼 → 𝕍) : 𝔼 → 𝔸 := fun x => (𝔮).symm (u x).1

/-- The second diagonal coordinate `g₁ − g₂` of a circulant matrix function. -/
def diagSnd (u : 𝔼 → 𝕍) : 𝔼 → 𝔸 := fun x => (𝔮).symm (u x).2

/-- The circulant matrix function with diagonal coordinates `(p, q)`. -/
def ofDiag (p q : 𝔼 → 𝔸) : 𝔼 → 𝕍 := fun x => (𝔮 (p x), 𝔮 (q x))

@[simp] theorem diagFst_ofDiag (p q : 𝔼 → 𝔸) : diagFst (ofDiag p q) = p :=
  funext fun x => by simp [diagFst, ofDiag]

@[simp] theorem diagSnd_ofDiag (p q : 𝔼 → 𝔸) : diagSnd (ofDiag p q) = q :=
  funext fun x => by simp [diagSnd, ofDiag]

theorem ofDiag_diagFst_diagSnd (u : 𝔼 → 𝕍) : ofDiag (diagFst u) (diagSnd u) = u :=
  funext fun x => by simp [ofDiag, diagFst, diagSnd]

theorem diagFst_add (u v : 𝔼 → 𝕍) : diagFst (u + v) = fun x => diagFst u x + diagFst v x :=
  funext fun x => by simp [diagFst]

theorem diagSnd_add (u v : 𝔼 → 𝕍) : diagSnd (u + v) = fun x => diagSnd u x + diagSnd v x :=
  funext fun x => by simp [diagSnd]

theorem diagFst_smul (z : ℂ) (u : 𝔼 → 𝕍) : diagFst (z • u) = fun x => z • diagFst u x :=
  funext fun x => by simp [diagFst]

theorem diagSnd_smul (z : ℂ) (u : 𝔼 → 𝕍) : diagSnd (z • u) = fun x => z • diagSnd u x :=
  funext fun x => by simp [diagSnd]

/-- The constant circulant matrix `(a₁, a₂)` (diagonal coordinates) multiplies the first diagonal
coordinate by `a₁`. -/
theorem diagFst_smulA (a : ℂ × ℂ) (u : 𝔼 → 𝕍) : diagFst (a • u) = fun x => a.1 • diagFst u x :=
  funext fun x => by
    simp only [diagFst, Pi.smul_apply, circVal_smul_def, ← Algebra.smul_def, map_smul]

/-- The constant circulant matrix `(a₁, a₂)` multiplies the second diagonal coordinate by `a₂`. -/
theorem diagSnd_smulA (a : ℂ × ℂ) (u : 𝔼 → 𝕍) : diagSnd (a • u) = fun x => a.2 • diagSnd u x :=
  funext fun x => by
    simp only [diagSnd, Pi.smul_apply, circVal_smul_def, ← Algebra.smul_def, map_smul]

private theorem diagFst_indicator (Ω : Set 𝔼) (u : 𝔼 → 𝕍) :
    diagFst (Ω.indicator u) = Ω.indicator (diagFst u) :=
  funext fun x => by by_cases h : x ∈ Ω <;> simp [diagFst, h]

private theorem diagSnd_indicator (Ω : Set 𝔼) (u : 𝔼 → 𝕍) :
    diagSnd (Ω.indicator u) = Ω.indicator (diagSnd u) :=
  funext fun x => by by_cases h : x ∈ Ω <;> simp [diagSnd, h]

/-- The diagonal coordinates of the circulant matrix function with first row `(g₁, g₂)`. -/
theorem diagFst_circDiag (g : 𝔼 → 𝔸 × 𝔸) :
    diagFst (fun x => circDiag (g x)) = fun x => (g x).1 + (g x).2 :=
  funext fun x => by simp [diagFst, circDiag]

theorem diagSnd_circDiag (g : 𝔼 → 𝔸 × 𝔸) :
    diagSnd (fun x => circDiag (g x)) = fun x => (g x).1 - (g x).2 :=
  funext fun x => by simp [diagSnd, circDiag]

end Diagonal

/-! ## Smoothness of the parts -/

section Smooth

variable {Ω : Set (EuclideanPoint (n + 1 + n + 1))}

/-- `f ↦ s f s̄` preserves smoothness. -/
theorem cliffordSmoothOn_spinAd_comp (s : spinGroup (euclideanQuadraticForm (n + 1 + n + 1)))
    {f : 𝔼 → ℛ} (h : CliffordSmoothOn f Ω) :
    CliffordSmoothOn (fun y => spinAd s (f y)) Ω := by
  unfold CliffordSmoothOn at *
  rw [cliffordCoordinates_spinAd]
  exact (spinAdCoord s).contDiff.comp_contDiffOn h

private theorem cliffordSmoothOn_rotDirac (s : spinGroup (euclideanQuadraticForm (n + 1 + n + 1)))
    {f : 𝔼 → ℛ} (h : CliffordSmoothOn f Ω) (hΩ : IsOpen Ω) :
    CliffordSmoothOn (rotDirac s f) Ω :=
  cliffordSmoothOn_spinAd_comp s ((cliffordSmoothOn_spinAd_comp (star s) h).smoothDirac hΩ)

theorem PartsSmoothOn.partsDifferentiableAt {F : 𝔼 → 𝔸} (hF : PartsSmoothOn F Ω)
    (hΩ : IsOpen Ω) {x : 𝔼} (hx : x ∈ Ω) : PartsDifferentiableAt F x :=
  ⟨(hF.1.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp),
    (hF.2.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp)⟩

theorem PartsSmoothOn.mono {F : 𝔼 → 𝔸} {T : Set 𝔼} (hF : PartsSmoothOn F Ω) (h : T ⊆ Ω) :
    PartsSmoothOn F T :=
  ⟨hF.1.mono h, hF.2.mono h⟩

theorem PartsSmoothOn.zero : PartsSmoothOn (0 : 𝔼 → 𝔸) Ω :=
  ⟨(cliffordSmoothOn_const 0 Ω).congr fun x _ => by simp [reF],
    (cliffordSmoothOn_const 0 Ω).congr fun x _ => by simp [imF]⟩

theorem PartsSmoothOn.add_smul {F G : 𝔼 → 𝔸} (hF : PartsSmoothOn F Ω) (hG : PartsSmoothOn G Ω)
    (z : ℂ) : PartsSmoothOn (fun y => F y + z • G y) Ω :=
  hF.add (hG.const_smul z)

/-- `∂_X` preserves smoothness on an open set. -/
theorem PartsSmoothOn.cDirac {F : 𝔼 → 𝔸} (hF : PartsSmoothOn F Ω) (hΩ : IsOpen Ω) :
    PartsSmoothOn (cDirac F) Ω :=
  ⟨(hF.1.smoothDirac hΩ).congr fun x _ => by simp [reF, CliffordAnalysis.cDirac],
    (hF.2.smoothDirac hΩ).congr fun x _ => by simp [imF, CliffordAnalysis.cDirac]⟩

/-- `∂_{X|}` preserves smoothness on an open set. -/
theorem PartsSmoothOn.cDiracJ {F : 𝔼 → 𝔸} (hF : PartsSmoothOn F Ω) (hΩ : IsOpen Ω) :
    PartsSmoothOn (cDiracJ F) Ω :=
  ⟨(cliffordSmoothOn_rotDirac (sJSpin n) hF.1 hΩ).congr fun x _ => by simp [reF, CliffordAnalysis.cDiracJ],
    (cliffordSmoothOn_rotDirac (sJSpin n) hF.2 hΩ).congr fun x _ => by
      simp [imF, CliffordAnalysis.cDiracJ]⟩

/-- **The Laplacian of `ℂ_{2n}`-valued functions**, on both parts. -/
def cLap (F : 𝔼 → 𝔸) (x : 𝔼) : 𝔸 := cplx (smoothLaplacian (reF F) x) (smoothLaplacian (imF F) x)

private theorem cplx_neg' (a b : ℛ) : cplx (-a) (-b) = -cplx a b := by
  simp [cplx, TensorProduct.tmul_neg]; abel

/-- **`∂_X² = −Δ`** on functions smooth on an open set. -/
theorem cDirac_cDirac_eq {F : 𝔼 → 𝔸} (hF : PartsSmoothOn F Ω) (hΩ : IsOpen Ω) {x : 𝔼}
    (hx : x ∈ Ω) : cDirac (cDirac F) x = -cLap F x := by
  rw [cDirac, reF_cDirac, imF_cDirac, hF.1.smoothDirac_smoothDirac_eqOn hΩ hx,
    hF.2.smoothDirac_smoothDirac_eqOn hΩ hx, cLap, Pi.neg_apply, Pi.neg_apply, cplx_neg']

/-- `Δ(T ∘ f) = T(Δ f)` for a real-linear `T` and `f` smooth on an open set. -/
private theorem smoothLaplacian_linearMap_apply {f : 𝔼 → ℛ} (hf : CliffordSmoothOn f Ω)
    (hΩ : IsOpen Ω) (T : ℛ →ₗ[ℝ] ℛ) {x : 𝔼} (hx : x ∈ Ω) :
    smoothLaplacian (fun y => T (f y)) x = T (smoothLaplacian f x) := by
  obtain ⟨g, hg, hfg⟩ := hf.exists_cliffordSmooth_eventuallyEq hΩ hx
  have hTg : (fun y => T (f y)) =ᶠ[𝓝 x] fun y => T (g y) := hfg.fun_comp T
  rw [smoothLaplacian_congr_of_eventuallyEq hTg, smoothLaplacian_congr_of_eventuallyEq hfg,
    smoothLaplacian_eq_sum (hg.comp_linearMap T), smoothLaplacian_eq_sum hg, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smoothPartial_comp_linearMap i hg T,
    smoothPartial_comp_linearMap i (hg.smoothPartial i) T]

/-- **`∂_{X|}² = −Δ`**: `(s ∂ s̄)² = s ∂² s̄ = −Δ` on functions smooth on an open set. -/
private theorem rotDirac_rotDirac_eq {f : 𝔼 → ℛ} (hf : CliffordSmoothOn f Ω) (hΩ : IsOpen Ω)
    {x : 𝔼} (hx : x ∈ Ω) :
    rotDirac (sJSpin n) (rotDirac (sJSpin n) f) x = -smoothLaplacian f x := by
  set s := sJSpin n
  have hh : CliffordSmoothOn (fun y => spinAd (star s) (f y)) Ω := cliffordSmoothOn_spinAd_comp _ hf
  have e : (fun y => spinAd (star s) (rotDirac s f y)) =
      smoothDirac (fun y => spinAd (star s) (f y)) :=
    funext fun y => by rw [rotDirac, spinAd_star_spinAd]
  rw [rotDirac, e, hh.smoothDirac_smoothDirac_eqOn hΩ hx, Pi.neg_apply, map_neg,
    smoothLaplacian_linearMap_apply hf hΩ (spinAd (star s)) hx, spinAd_spinAd_star]

/-- **`∂_{X|}² = −Δ`** on `ℂ_{2n}`-valued functions smooth on an open set. -/
theorem cDiracJ_cDiracJ_eq {F : 𝔼 → 𝔸} (hF : PartsSmoothOn F Ω) (hΩ : IsOpen Ω) {x : 𝔼}
    (hx : x ∈ Ω) : cDiracJ (cDiracJ F) x = -cLap F x := by
  rw [cDiracJ, reF_cDiracJ, imF_cDiracJ, rotDirac_rotDirac_eq hF.1 hΩ hx,
    rotDirac_rotDirac_eq hF.2 hΩ hx, cLap, cplx_neg']

/-- `Δ` preserves smoothness on an open set. -/
theorem PartsSmoothOn.cLap {F : 𝔼 → 𝔸} (hF : PartsSmoothOn F Ω) (hΩ : IsOpen Ω) :
    PartsSmoothOn (cLap F) Ω :=
  ((hF.cDirac hΩ).cDirac hΩ).neg.congr fun x hx => by
    rw [cDirac_cDirac_eq hF hΩ hx, neg_neg]

/-- `∂_X` is linear at the points of an open set on smooth functions. -/
theorem cDirac_add_smul {F G : 𝔼 → 𝔸} (hF : PartsSmoothOn F Ω) (hG : PartsSmoothOn G Ω)
    (hΩ : IsOpen Ω) (z : ℂ) {x : 𝔼} (hx : x ∈ Ω) :
    cDirac (fun y => F y + z • G y) x = cDirac F x + z • cDirac G x := by
  have h := cDirac_smul_add (hF.partsDifferentiableAt hΩ hx) (hG.partsDifferentiableAt hΩ hx) 1 z
  simpa only [one_smul] using h

/-- `∂_{X|}` is linear at the points of an open set on smooth functions. -/
theorem cDiracJ_add_smul {F G : 𝔼 → 𝔸} (hF : PartsSmoothOn F Ω) (hG : PartsSmoothOn G Ω)
    (hΩ : IsOpen Ω) (z : ℂ) {x : 𝔼} (hx : x ∈ Ω) :
    cDiracJ (fun y => F y + z • G y) x = cDiracJ F x + z • cDiracJ G x := by
  have h := cDiracJ_smul_add (hF.partsDifferentiableAt hΩ hx) (hG.partsDifferentiableAt hΩ hx) 1 z
  simpa only [one_smul] using h

/-- `Δ` is linear at the points of an open set on smooth functions. -/
private theorem cLap_add_smul {F G : 𝔼 → 𝔸} (hF : PartsSmoothOn F Ω) (hG : PartsSmoothOn G Ω)
    (hΩ : IsOpen Ω) (z : ℂ) {x : 𝔼} (hx : x ∈ Ω) :
    cLap (fun y => F y + z • G y) x = cLap F x + z • cLap G x := by
  have hFG := hF.add_smul hG z
  have hev : cDirac (fun y => F y + z • G y) =ᶠ[𝓝 x]
      fun y => cDirac F y + z • cDirac G y :=
    Filter.eventually_of_mem (hΩ.mem_nhds hx) fun y hy => cDirac_add_smul hF hG hΩ z hy
  rw [← neg_neg (cLap (fun y => F y + z • G y) x), ← cDirac_cDirac_eq hFG hΩ hx,
    (cDirac_congr hev).1, cDirac_add_smul (hF.cDirac hΩ) (hG.cDirac hΩ) hΩ z hx,
    cDirac_cDirac_eq hF hΩ hx, cDirac_cDirac_eq hG hΩ hx]
  module

end Smooth

/-! ## Local operators and the space of smooth matrix functions -/

section Space

variable {Ω : Set (EuclideanPoint (n + 1 + n + 1))}

/-- **A local operator on smooth functions**: it preserves smoothness on `Ω`, is linear at the
points of `Ω` and depends only on the germ of its argument there. -/
structure IsSmoothLocalOp (Ω : Set 𝔼) (P : (𝔼 → 𝔸) → 𝔼 → 𝔸) : Prop where
  smooth : ∀ F, PartsSmoothOn F Ω → PartsSmoothOn (P F) Ω
  add_smul : ∀ F G (z : ℂ), PartsSmoothOn F Ω → PartsSmoothOn G Ω → ∀ x ∈ Ω,
    P (fun y => F y + z • G y) x = P F x + z • P G x
  congr : ∀ F G, ∀ x ∈ Ω, F =ᶠ[𝓝 x] G → P F x = P G x

namespace IsSmoothLocalOp

variable {P : (EuclideanPoint (n + 1 + n + 1) → ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + 1 + n + 1)) →
  EuclideanPoint (n + 1 + n + 1) → ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + 1 + n + 1)}

theorem map_zero (hP : IsSmoothLocalOp Ω P) {x : 𝔼} (hx : x ∈ Ω) : P 0 x = 0 := by
  have h := hP.add_smul 0 0 1 PartsSmoothOn.zero PartsSmoothOn.zero x hx
  simp only [Pi.zero_apply, smul_zero, add_zero, one_smul] at h
  have h' : P (fun _ => 0) x = P 0 x := rfl
  rw [h'] at h
  exact left_eq_add.1 h

theorem smul (hP : IsSmoothLocalOp Ω P) {F : 𝔼 → 𝔸} (hF : PartsSmoothOn F Ω) (z : ℂ) {x : 𝔼}
    (hx : x ∈ Ω) : P (fun y => z • F y) x = z • P F x := by
  have h := hP.add_smul 0 F z PartsSmoothOn.zero hF x hx
  simp only [Pi.zero_apply, zero_add] at h
  rwa [hP.map_zero hx, zero_add] at h

theorem indicator (hP : IsSmoothLocalOp Ω P) (hΩ : IsOpen Ω) (F : 𝔼 → 𝔸) {x : 𝔼} (hx : x ∈ Ω) :
    P (Ω.indicator F) x = P F x :=
  hP.congr _ _ x hx (Filter.eventually_of_mem (hΩ.mem_nhds hx) fun _ hy => indicator_of_mem hy F)

end IsSmoothLocalOp

/-- **The matrix functions smooth on `Ω`**, in diagonal coordinates: both diagonal coordinates
have smooth parts on `Ω`, and the function vanishes off `Ω`. -/
def smoothMatFun (Ω : Set 𝔼) : Submodule (ℂ × ℂ) (𝔼 → 𝕍) where
  carrier := {u | PartsSmoothOn (diagFst u) Ω ∧ PartsSmoothOn (diagSnd u) Ω ∧ ∀ x ∉ Ω, u x = 0}
  add_mem' {u v} hu hv := by
    refine ⟨?_, ?_, fun x hx => ?_⟩
    · rw [diagFst_add]; exact hu.1.add hv.1
    · rw [diagSnd_add]; exact hu.2.1.add hv.2.1
    · simp [hu.2.2 x hx, hv.2.2 x hx]
  zero_mem' := ⟨PartsSmoothOn.zero.congr fun x _ => by simp [diagFst],
    PartsSmoothOn.zero.congr fun x _ => by simp [diagSnd], fun _ _ => rfl⟩
  smul_mem' a u hu := by
    refine ⟨?_, ?_, fun x hx => ?_⟩
    · rw [diagFst_smulA]; exact hu.1.const_smul _
    · rw [diagSnd_smulA]; exact hu.2.1.const_smul _
    · simp [hu.2.2 x hx]

namespace smoothMatFun

theorem mem_iff {u : 𝔼 → 𝕍} : u ∈ smoothMatFun Ω ↔
    PartsSmoothOn (diagFst u) Ω ∧ PartsSmoothOn (diagSnd u) Ω ∧ ∀ x ∉ Ω, u x = 0 := Iff.rfl

theorem indicator_ofDiag_mem {p q : 𝔼 → 𝔸} (hp : PartsSmoothOn p Ω) (hq : PartsSmoothOn q Ω) :
    Ω.indicator (ofDiag p q) ∈ smoothMatFun Ω :=
  ⟨by rw [diagFst_indicator, diagFst_ofDiag]; exact hp.congr fun x hx => indicator_of_mem hx _,
    by rw [diagSnd_indicator, diagSnd_ofDiag]; exact hq.congr fun x hx => indicator_of_mem hx _,
    fun x hx => indicator_of_notMem hx _⟩

private theorem eq_indicator (u : smoothMatFun Ω) : Ω.indicator (u : 𝔼 → 𝕍) = u :=
  funext fun x => by
    by_cases hx : x ∈ Ω
    · exact indicator_of_mem hx _
    · rw [indicator_of_notMem hx, u.2.2.2 x hx]

variable {P Q : (EuclideanPoint (n + 1 + n + 1) → ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + 1 + n + 1)) →
  EuclideanPoint (n + 1 + n + 1) → ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + 1 + n + 1)}

/-- The pointwise action of `(P, Q)` on the diagonal coordinates, in `Ω`. -/
def opFun (Ω : Set 𝔼) (P Q : (𝔼 → 𝔸) → 𝔼 → 𝔸) (u : 𝔼 → 𝕍) : 𝔼 → 𝕍 :=
  Ω.indicator (ofDiag (P (diagFst u)) (Q (diagSnd u)))

private theorem opFun_smul (hP : IsSmoothLocalOp Ω P) (hQ : IsSmoothLocalOp Ω Q) {w : 𝔼 → 𝕍}
    (hw : w ∈ smoothMatFun Ω) (z : ℂ) : opFun Ω P Q (z • w) = z • opFun Ω P Q w :=
  funext fun x => by
    by_cases hx : x ∈ Ω
    · rw [Pi.smul_apply, opFun, opFun, indicator_of_mem hx, indicator_of_mem hx, diagFst_smul,
        diagSnd_smul, ofDiag, ofDiag, hP.smul hw.1 z hx, hQ.smul hw.2.1 z hx, map_smul, map_smul,
        Prod.smul_mk]
    · simp [opFun, indicator_of_notMem hx]

private theorem opFun_smulA (hP : IsSmoothLocalOp Ω P) (hQ : IsSmoothLocalOp Ω Q) {w : 𝔼 → 𝕍}
    (hw : w ∈ smoothMatFun Ω) (a : ℂ × ℂ) : opFun Ω P Q (a • w) = a • opFun Ω P Q w :=
  funext fun x => by
    by_cases hx : x ∈ Ω
    · rw [Pi.smul_apply, opFun, opFun, indicator_of_mem hx, indicator_of_mem hx, diagFst_smulA,
        diagSnd_smulA, ofDiag, ofDiag, hP.smul hw.1 a.1 hx, hQ.smul hw.2.1 a.2 hx, map_smul,
        map_smul, circVal_smul_def, Algebra.smul_def, Algebra.smul_def]
    · simp [opFun, indicator_of_notMem hx]

/-- **The operator `(P, Q)` on the matrix functions smooth on `Ω`**, acting on the diagonal
coordinates. -/
def op (hP : IsSmoothLocalOp Ω P) (hQ : IsSmoothLocalOp Ω Q) :
    smoothMatFun Ω →ₗ[ℂ] smoothMatFun Ω where
  toFun u := ⟨opFun Ω P Q u, indicator_ofDiag_mem (hP.smooth _ u.2.1) (hQ.smooth _ u.2.2.1)⟩
  map_add' u v := Subtype.ext <| funext fun x => by
    by_cases hx : x ∈ Ω
    · have h₁ := hP.add_smul _ _ 1 u.2.1 v.2.1 x hx
      have h₂ := hQ.add_smul _ _ 1 u.2.2.1 v.2.2.1 x hx
      simp only [one_smul] at h₁ h₂
      simp only [Submodule.coe_add, opFun, Pi.add_apply, indicator_of_mem hx, diagFst_add,
        diagSnd_add, ofDiag, h₁, h₂, map_add, Prod.mk_add_mk]
    · simp [opFun, indicator_of_notMem hx]
  map_smul' z u := Subtype.ext <| by
    rw [RingHom.id_apply]
    change opFun Ω P Q ((z • u : smoothMatFun Ω) : 𝔼 → 𝕍) = z • opFun Ω P Q u
    rw [Submodule.coe_smul_of_tower]
    exact opFun_smul hP hQ u.2 z

private theorem op_apply (hP : IsSmoothLocalOp Ω P) (hQ : IsSmoothLocalOp Ω Q)
    (u : smoothMatFun Ω) : (op hP hQ u : 𝔼 → 𝕍) = opFun Ω P Q u := rfl

theorem diagFst_op (hP : IsSmoothLocalOp Ω P) (hQ : IsSmoothLocalOp Ω Q)
    (u : smoothMatFun Ω) : diagFst (op hP hQ u : 𝔼 → 𝕍) = Ω.indicator (P (diagFst u)) := by
  rw [op_apply, opFun, diagFst_indicator, diagFst_ofDiag]

theorem diagSnd_op (hP : IsSmoothLocalOp Ω P) (hQ : IsSmoothLocalOp Ω Q)
    (u : smoothMatFun Ω) : diagSnd (op hP hQ u : 𝔼 → 𝕍) = Ω.indicator (Q (diagSnd u)) := by
  rw [op_apply, opFun, diagSnd_indicator, diagSnd_ofDiag]

/-- **The operators commute with the constant circulant matrices**. -/
theorem op_smul (hP : IsSmoothLocalOp Ω P) (hQ : IsSmoothLocalOp Ω Q)
    (a : ℂ × ℂ) (u : smoothMatFun Ω) : op hP hQ (a • u) = a • op hP hQ u :=
  Subtype.ext <| by
    change opFun Ω P Q ((a • u : smoothMatFun Ω) : 𝔼 → 𝕍) = a • opFun Ω P Q u
    rw [Submodule.coe_smul]
    exact opFun_smulA hP hQ u.2 a

/-- **A family of matrix functions as an operator into `smoothMatFun Ω`**: for `F f` smooth on `Ω`
and linear in `f` at the points of `Ω`, `f ↦ 𝟏_Ω F f`. -/
def ofFamily {X : Type*} [AddCommGroup X] [Module ℂ X] (F : X → 𝔼 → 𝕍)
    (hs : ∀ f, PartsSmoothOn (diagFst (F f)) Ω ∧ PartsSmoothOn (diagSnd (F f)) Ω)
    (hl : ∀ f g (z : ℂ), ∀ x ∈ Ω, F (f + z • g) x = F f x + z • F g x) :
    X →ₗ[ℂ] smoothMatFun Ω where
  toFun f := ⟨Ω.indicator (F f), by
    rw [← ofDiag_diagFst_diagSnd (F f)]; exact indicator_ofDiag_mem (hs f).1 (hs f).2⟩
  map_add' f g := Subtype.ext <| funext fun x => by
    by_cases hx : x ∈ Ω
    · have h := hl f g 1 x hx
      simp only [one_smul] at h
      simp only [Submodule.coe_add, Pi.add_apply, indicator_of_mem hx, h]
    · simp [indicator_of_notMem hx]
  map_smul' z f := Subtype.ext <| funext fun x => by
    by_cases hx : x ∈ Ω
    · have h0 := hl 0 0 1 x hx
      simp only [one_smul, add_zero] at h0
      have h := hl 0 f z x hx
      rw [zero_add, left_eq_add.1 h0, zero_add] at h
      simp only [RingHom.id_apply, Submodule.coe_smul_of_tower, Pi.smul_apply,
        indicator_of_mem hx, h]
    · simp [indicator_of_notMem hx]

theorem coe_ofFamily {X : Type*} [AddCommGroup X] [Module ℂ X] (F : X → 𝔼 → 𝕍)
    (hs : ∀ f, PartsSmoothOn (diagFst (F f)) Ω ∧ PartsSmoothOn (diagSnd (F f)) Ω)
    (hl : ∀ f g (z : ℂ), ∀ x ∈ Ω, F (f + z • g) x = F f x + z • F g x) (f : X) :
    (ofFamily F hs hl f : 𝔼 → 𝕍) = Ω.indicator (F f) := rfl

/-- Two operators agree when their actions on the diagonal coordinates agree in `Ω`. -/
private theorem ext_of_diag {f g : smoothMatFun Ω →ₗ[ℂ] smoothMatFun Ω}
    (h₁ : ∀ u, ∀ x ∈ Ω, diagFst (f u : 𝔼 → 𝕍) x = diagFst (g u : 𝔼 → 𝕍) x)
    (h₂ : ∀ u, ∀ x ∈ Ω, diagSnd (f u : 𝔼 → 𝕍) x = diagSnd (g u : 𝔼 → 𝕍) x) : f = g :=
  LinearMap.ext fun u => Subtype.ext <| funext fun x => by
    by_cases hx : x ∈ Ω
    · rw [← ofDiag_diagFst_diagSnd (f u : 𝔼 → 𝕍), ← ofDiag_diagFst_diagSnd (g u : 𝔼 → 𝕍)]
      simp only [ofDiag, h₁ u x hx, h₂ u x hx]
    · rw [(f u).2.2.2 x hx, (g u).2.2.2 x hx]

end smoothMatFun

end Space

/-! ## The first-order operators and the Laplacian -/

section Operators

variable {Ω : Set (EuclideanPoint (n + 1 + n + 1))}

/-- `a ∂_{X|} + b` on `ℂ_{2n}`-valued functions. -/
def helmJ (a b : ℂ) (F : 𝔼 → 𝔸) (x : 𝔼) : 𝔸 := a • cDiracJ F x + b • F x

/-- `a ∂_X + b` on `ℂ_{2n}`-valued functions. -/
def helmX (a b : ℂ) (F : 𝔼 → 𝔸) (x : 𝔼) : 𝔸 := a • cDirac F x + b • F x

/-- `Δ + b` on `ℂ_{2n}`-valued functions. -/
def helmL (b : ℂ) (F : 𝔼 → 𝔸) (x : 𝔼) : 𝔸 := cLap F x + b • F x

theorem isSmoothLocalOp_helmJ (hΩ : IsOpen Ω) (a b : ℂ) : IsSmoothLocalOp Ω (helmJ a b) where
  smooth F hF := ((hF.cDiracJ hΩ).const_smul a).add (hF.const_smul b)
  add_smul F G z hF hG x hx := by
    simp only [helmJ, cDiracJ_add_smul hF hG hΩ z hx]; module
  congr F G x _ h := by simp only [helmJ, (cDirac_congr h).2.1, h.eq_of_nhds]

theorem isSmoothLocalOp_helmX (hΩ : IsOpen Ω) (a b : ℂ) : IsSmoothLocalOp Ω (helmX a b) where
  smooth F hF := ((hF.cDirac hΩ).const_smul a).add (hF.const_smul b)
  add_smul F G z hF hG x hx := by
    simp only [helmX, cDirac_add_smul hF hG hΩ z hx]; module
  congr F G x _ h := by simp only [helmX, (cDirac_congr h).1, h.eq_of_nhds]

private theorem cLap_congr {F G : 𝔼 → 𝔸} {x : 𝔼} (h : F =ᶠ[𝓝 x] G) : cLap F x = cLap G x := by
  have h₁ : reF F =ᶠ[𝓝 x] reF G := h.fun_comp complexifyRe
  have h₂ : imF F =ᶠ[𝓝 x] imF G := h.fun_comp complexifyIm
  rw [cLap, cLap, smoothLaplacian_congr_of_eventuallyEq h₁, smoothLaplacian_congr_of_eventuallyEq h₂]

theorem isSmoothLocalOp_helmL (hΩ : IsOpen Ω) (b : ℂ) : IsSmoothLocalOp Ω (helmL b) where
  smooth F hF := (hF.cLap hΩ).add (hF.const_smul b)
  add_smul F G z hF hG x hx := by
    simp only [helmL, cLap_add_smul hF hG hΩ z hx]; module
  congr F G x _ h := by simp only [helmL, cLap_congr h, h.eq_of_nhds]

end Operators

/-! ## The operators of [ABBDeSS12b] on `smoothMatFun Ω` -/

section Helmholtz

variable {Ω : Set (EuclideanPoint (n + 1 + n + 1))} (hΩ : IsOpen Ω) (k : ℝ)

/-- **The perturbed Hermitean Dirac operator** `𝒟^𝒦 = ((i/2)(∂_{X|} + k), −½(∂_X + k))` in diagonal
coordinates. -/
def matDiracK : smoothMatFun Ω →ₗ[ℂ] smoothMatFun Ω :=
  smoothMatFun.op (isSmoothLocalOp_helmJ hΩ (Complex.I / 2) (Complex.I * k / 2))
    (isSmoothLocalOp_helmX hΩ (-(1 / 2)) (-(k / 2)))

/-- **The Hermitean Dirac operator** `𝒟_{(Z,Z†)} = ((i/2)∂_{X|}, −½∂_X)`. -/
def matDirac0 : smoothMatFun Ω →ₗ[ℂ] smoothMatFun Ω :=
  smoothMatFun.op (isSmoothLocalOp_helmJ hΩ (Complex.I / 2) 0)
    (isSmoothLocalOp_helmX hΩ (-(1 / 2)) 0)

/-- **The multiplication by `𝒦 = [[K, −K†], [−K†, K]]`**, `(K − K†, K + K†) = (ik/2, −k/2)`. -/
def matK : smoothMatFun Ω →ₗ[ℂ] smoothMatFun Ω :=
  smoothMatFun.op (isSmoothLocalOp_helmJ hΩ 0 (Complex.I * k / 2))
    (isSmoothLocalOp_helmX hΩ 0 (-(k / 2)))

/-- **The conjugate** `(𝒟^𝒦)† = 𝒟† + 𝒦† = ((i/2)(∂_{X|} − k), ½(∂_X − k))`. -/
def matDiracKDagger : smoothMatFun Ω →ₗ[ℂ] smoothMatFun Ω :=
  smoothMatFun.op (isSmoothLocalOp_helmJ hΩ (Complex.I / 2) (-(Complex.I * k / 2)))
    (isSmoothLocalOp_helmX hΩ (1 / 2) (-(k / 2)))

/-- **The Helmholtz operator** `Δ + k²`, entrywise. -/
def matHelmholtz : smoothMatFun Ω →ₗ[ℂ] smoothMatFun Ω :=
  smoothMatFun.op (isSmoothLocalOp_helmL hΩ ((k : ℂ) ^ 2)) (isSmoothLocalOp_helmL hΩ ((k : ℂ) ^ 2))

/-- **`𝒟^𝒦 = 𝒟_{(Z,Z†)} + 𝒦`**. -/
theorem matDiracK_eq : matDiracK hΩ k = matDirac0 hΩ + matK hΩ k := by
  refine smoothMatFun.ext_of_diag (fun u x hx => ?_) fun u x hx => ?_
  · simp only [LinearMap.add_apply, Submodule.coe_add, diagFst_add, matDiracK, matDirac0, matK,
      smoothMatFun.diagFst_op, indicator_of_mem hx, helmJ]
    module
  · simp only [LinearMap.add_apply, Submodule.coe_add, diagSnd_add, matDiracK, matDirac0, matK,
      smoothMatFun.diagSnd_op, indicator_of_mem hx, helmX]
    module

/-- **[ABBDeSS12b, (4)–(5)] pointwise**: `4(𝒟^𝒦)†𝒟^𝒦 = Δ + k²` on the matrix functions smooth on
`Ω`: `4 · (i/2)(∂_{X|} − k)(i/2)(∂_{X|} + k) = −∂_{X|}² + k²` and `4 · ½(∂_X − k)(−½)(∂_X + k) =
−∂_X² + k²`, with `∂_{X|}² = ∂_X² = −Δ`. -/
theorem four_matDiracKDagger_matDiracK (u : smoothMatFun Ω) :
    (4 : ℂ) • matDiracKDagger hΩ k (matDiracK hΩ k u) = matHelmholtz hΩ k u := by
  have hp := u.2.1
  have hq := u.2.2.1
  refine Subtype.ext (funext fun x => ?_)
  by_cases hx : x ∈ Ω
  · rw [← ofDiag_diagFst_diagSnd (((4 : ℂ) • _ : smoothMatFun Ω) : 𝔼 → 𝕍),
      ← ofDiag_diagFst_diagSnd ((matHelmholtz hΩ k u : smoothMatFun Ω) : 𝔼 → 𝕍)]
    simp only [ofDiag, Submodule.coe_smul_of_tower, diagFst_smul, diagSnd_smul, matDiracKDagger,
      matDiracK, matHelmholtz, smoothMatFun.diagFst_op, smoothMatFun.diagSnd_op,
      indicator_of_mem hx]
    rw [(isSmoothLocalOp_helmJ hΩ _ _).indicator hΩ _ hx,
      (isSmoothLocalOp_helmX hΩ _ _).indicator hΩ _ hx]
    have eJ : helmJ (Complex.I / 2) (Complex.I * k / 2) (diagFst (u : 𝔼 → 𝕍)) =
        fun y => (Complex.I / 2) • cDiracJ (diagFst (u : 𝔼 → 𝕍)) y +
          (Complex.I * k / 2) • diagFst (u : 𝔼 → 𝕍) y := rfl
    have eX : helmX (-(1 / 2)) (-(k / 2)) (diagSnd (u : 𝔼 → 𝕍)) =
        fun y => (-(1 / 2) : ℂ) • cDirac (diagSnd (u : 𝔼 → 𝕍)) y +
          (-(k / 2) : ℂ) • diagSnd (u : 𝔼 → 𝕍) y := rfl
    have hJ := cDiracJ_smul_add ((hp.cDiracJ hΩ).partsDifferentiableAt hΩ hx)
      (hp.partsDifferentiableAt hΩ hx) (Complex.I / 2) (Complex.I * k / 2)
    have hX := cDirac_smul_add ((hq.cDirac hΩ).partsDifferentiableAt hΩ hx)
      (hq.partsDifferentiableAt hΩ hx) (-(1 / 2)) (-(k / 2))
    simp only [helmJ, helmX, helmL] at hJ hX ⊢
    rw [eJ, eX, hJ, hX, cDiracJ_cDiracJ_eq hp hΩ hx, cDirac_cDirac_eq hq hΩ hx]
    congr 2 <;> match_scalars <;> ring_nf <;> simp only [Complex.I_sq] <;> ring
  · rw [(((4 : ℂ) • matDiracKDagger hΩ k (matDiracK hΩ k u) : smoothMatFun Ω)).2.2.2 x hx,
      (matHelmholtz hΩ k u).2.2.2 x hx]

end Helmholtz

/-! ## The first row -/

/-- **The diagonal coordinates of `𝒟^𝒦 G₁₂`**: for `g₁`, `g₂` with parts differentiable at `x`, the
sum and the difference of the entries of the first row `helmDiracRow` of `𝒟^𝒦 G₁₂` are
`(i/2)(∂_{X|} + k)(g₁ + g₂)` and `−½(∂_X + k)(g₁ − g₂)`. -/
theorem diag_helmDiracRow (k : ℝ) {g₁ g₂ : 𝔼 → 𝔸} {x : 𝔼} (h₁ : PartsDifferentiableAt g₁ x)
    (h₂ : PartsDifferentiableAt g₂ x) :
    (helmDiracRow n k g₁ g₂ x).1 + (helmDiracRow n k g₁ g₂ x).2 =
        helmJ (Complex.I / 2) (Complex.I * k / 2) (fun y => g₁ y + g₂ y) x ∧
      (helmDiracRow n k g₁ g₂ x).1 - (helmDiracRow n k g₁ g₂ x).2 =
        helmX (-(1 / 2)) (-(k / 2)) (fun y => g₁ y - g₂ y) x := by
  have eJ := cDiracJ_smul_add h₁ h₂ 1 1
  have eX := cDirac_smul_add h₁ h₂ 1 (-1)
  simp only [one_smul, neg_one_smul, ← sub_eq_add_neg] at eJ eX
  simp only [helmDiracRow, hDiracZ, hDiracZDagger, helmholtzK, helmholtzKDagger, helmJ, helmX,
    eJ, eX]
  constructor <;> match_scalars <;> ring_nf

end CliffordAnalysis
