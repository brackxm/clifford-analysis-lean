/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hermitian.HermitianStokesPiecewiseSmooth
public import CliffordAnalysis.Harmonic.CauchyLipschitz
public import ClassicalAnalysis.Forms.LipschitzGreen

/-!
# The Hermitean Clifford–Stokes and Cauchy formulas on Lipschitz domains

Plan item 7, stage 2: the results of
`Hermitian/HermitianStokesPiecewiseSmooth.lean` [BDKDeSPS09, Theorems 3.1–4.5] restated on a Lipschitz
domain `Ω` of `ℝ^{2n}` (`D : LipschitzDomain (n + 1 + n)`,
`ClassicalAnalysis/Forms/LipschitzDomain.lean`, the paper's `n` being `n + 1`), the surface
integrals taken as boundary fluxes (`LipschitzDomain.fluxMul`, `Harmonic/CauchyLipschitz.lean`),
the volume integrals over `Ω`, the points inside at every `Y ∈ Ω` and outside at `Y ∉ Ω̄`:

* `LipschitzDomain.rotFluxMul D s g f = ∫_{∂Ω} g dσ_s f` — **the rotated flux**, the weights `eⱼ`
  replaced by `s eⱼ s̄`; `rotFluxMul_eq` — it is `s (∫_{∂Ω} (s̄ g s) dσ (s̄ f s)) s̄`;
  `rotFluxMul_eq_integral` — **the rotated Clifford–Stokes theorem**;
* `LipschitzDomain.cFlux`, `cFluxJ`, `hermFlux`, `hermFluxDagger` — `∫_{∂Ω} f dσ_X g`,
  `∫_{∂Ω} f dσ_{X|} g`, `∫_{∂Ω} f dσ_Z g` and `∫_{∂Ω} f dσ_{Z†} g` for `ℂ_{2n}`-valued `f`, `g`, by
  `complexifyFlux`;
* `LipschitzDomain.cFlux_eq_integral`, `cFluxJ_eq_integral`, `cFlux_eq_zero`, `cFluxJ_eq_zero` —
  **the Clifford–Stokes and Clifford–Cauchy theorems** [BDKDeSPS09, Theorems 3.1, 3.2,
  Corollary 3.1];
* `LipschitzDomain.hermFlux_eq_integral`, `hermFluxDagger_eq_integral`, `hermFlux_eq_zero` —
  **the Hermitean Clifford–Stokes and Clifford–Cauchy theorems** [BDKDeSPS09, Theorems 3.3, 3.4];
* `LipschitzDomain.matrixCauchy`, `matrixCauchy_eq` — the Hermitean Cauchy integral
  `∫_{∂Ω} 𝓔(Z − V) dΣ G₁₂` by first rows, and its expansion;
* `LipschitzDomain.cFlux_fundamentalSolution_sub_inner`, `_outer`,
  `cFluxJ_rotFundamentalSolution_sub_inner`, `_outer` — the Cauchy–Pompeiu formulas for `∂_X` and
  `∂_{X|}` on `ℂ_{2n}`-valued functions;
* `LipschitzDomain.hermCauchyPompeiu_inner`, `hermCauchyPompeiu_outer` — **the Hermitean
  Cauchy–Pompeiu formula** [BDKDeSPS09, Theorem 4.3];
* `LipschitzDomain.matrixCauchy_eq_of_isHMonogenicAt`, `matrixCauchy_eq_zero_of_isHMonogenicAt`,
  `matrixCauchy_eq_of_hMonogenic`, `matrixCauchy_eq_zero_of_hMonogenic` — **the Hermitean Cauchy
  integral formulas** [BDKDeSPS09, Theorems 4.4, 4.5].

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set ClassicalAnalysis
open scoped TensorProduct

namespace ClassicalAnalysis.LipschitzDomain

open CliffordAnalysis

variable {n : ℕ} (D : LipschitzDomain (n + 1 + n)) {U : Set (EuclideanPoint (n + 1 + n + 1))}

local notation "ℛ" => EuclideanCliffordAlgebra (n + 1 + n + 1)
local notation "𝔸" => ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + 1 + n + 1)
local notation "𝔼" => EuclideanPoint (n + 1 + n + 1)
local notation "𝒞" => EuclideanCliffordCoordinates (n + 1 + n + 1)
local notation "𝔈" => euclideanCliffordCoordinateEquiv (n + 1 + n + 1)
local notation "𝕊" => spinGroup (euclideanQuadraticForm (n + 1 + n + 1))
local notation "ιv" j =>
  CliffordAlgebra.ι (euclideanQuadraticForm (n + 1 + n + 1)) (standardBasisVector j)

/-! ## The rotated flux -/

/-- **The rotated flux `∫_{∂Ω} g dσ_s f`** through the boundary of a Lipschitz domain: the boundary
flux of `(g (s eⱼ s̄) f)ⱼ`, in coordinates. -/
def rotFluxMul (s : 𝕊) (g f : 𝔼 → ℛ) : 𝒞 :=
  D.flux fun j => cliffordCoordinates fun y => g y * spinAd s (ιv j) * f y

/-- **The rotated flux is the rotation of the flux**:
`∫_{∂Ω} g dσ_s f = s (∫_{∂Ω} (s̄ g s) dσ (s̄ f s)) s̄`. -/
theorem rotFluxMul_eq (s : 𝕊) (g f : 𝔼 → ℛ) :
    D.rotFluxMul s g f = spinAdCoord s
      (D.fluxMul (fun y => spinAd (star s) (g y)) fun y => spinAd (star s) (f y)) := by
  rw [fluxMul, ← flux_comp, rotFluxMul]
  refine congrArg D.flux (funext fun j => funext fun y => ?_)
  simp only [fluxMulField, cliffordCoordinates_apply, spinAdCoord_apply, spinAd_mul,
    spinAd_spinAd_star]

private theorem rotFluxMul_smul_left (s : 𝕊) (r : ℝ) (g f : 𝔼 → ℛ) :
    D.rotFluxMul s (fun y => r • g y) f = r • D.rotFluxMul s g f := by
  simp only [rotFluxMul_eq, map_smul, fluxMul_smul_left]

/-- **The rotated Clifford–Stokes theorem on a Lipschitz domain**:
`∫_{∂Ω} g dσ_s f = ∫_Ω ((g ∂_s) f + g (∂_s f))` for `g`, `f` of class `C¹` on an open `U ⊇ Ω̄`. -/
theorem rotFluxMul_eq_integral (s : 𝕊) (hU : IsOpen U) (hK : closure D.Ω ⊆ U) {g f : 𝔼 → ℛ}
    (hg : CliffordContDiffOn 1 g U) (hf : CliffordContDiffOn 1 f U) :
    D.rotFluxMul s g f = ∫ x in D.Ω, 𝔈 (rotRightDirac s g x * f x + g x * rotDirac s f x) := by
  rw [rotFluxMul_eq, D.fluxMul_eq_integral hU hK (cliffordContDiffOn_spinAd _ hg)
    (cliffordContDiffOn_spinAd _ hf), ← ContinuousLinearEquiv.integral_comp_comm]
  simp only [spinAdCoord_apply, cliffordCoordinates_apply, spinAd_mul, spinAd_spinAd_star,
    (spinAd s).map_add]
  rfl

/-! ## `ℂ_{2n}`-valued fluxes and the Clifford–Stokes theorems -/

/-- **`∫_{∂Ω} f dσ_X g`** for `ℂ_{2n}`-valued `f`, `g`, the Clifford flux on the parts. -/
def cFlux (f g : 𝔼 → 𝔸) : 𝔸 :=
  complexifyFlux (fun u v => D.fluxMul u v) f g

/-- **`∫_{∂Ω} f dσ_{X|} g`** for `ℂ_{2n}`-valued `f`, `g`: the flux with the weights
`e_{j|} = s_J eⱼ s̄_J`, on the parts. -/
def cFluxJ (f g : 𝔼 → 𝔸) : 𝔸 :=
  complexifyFlux (fun u v => D.rotFluxMul (sJSpin n) u v) f g

/-- **The Hermitean flux `∫_{∂Ω} f dσ_Z g`**,
`dσ_Z = −¼(−1)^{n(n+1)/2}(2i)ⁿ (dσ_X − i dσ_{X|})`. -/
def hermFlux (f g : 𝔼 → 𝔸) : 𝔸 :=
  (-(1 / 4 : ℂ) * hermConst n) • D.cFlux f g -
    (-(1 / 4 : ℂ) * hermConst n * Complex.I) • D.cFluxJ f g

/-- **`∫_{∂Ω} f dσ_{Z†} g`**, `dσ_{Z†} = −¼(−1)^{n(n+1)/2}(2i)ⁿ (dσ_X + i dσ_{X|})`. -/
def hermFluxDagger (f g : 𝔼 → 𝔸) : 𝔸 :=
  (-(1 / 4 : ℂ) * hermConst n) • D.cFlux f g +
    (-(1 / 4 : ℂ) * hermConst n * Complex.I) • D.cFluxJ f g

/-- **[BDKDeSPS09, Theorem 3.1] (Clifford–Stokes) on a Lipschitz domain**: for `ℂ_{2n}`-valued
`f`, `g` of class `C¹` on an open `U ⊇ Ω̄`, `∫_{∂Ω} f dσ_X g = ∫_Ω ((f∂_X)g + f(∂_X g)) dV`. -/
theorem cFlux_eq_integral (hU : IsOpen U) (hK : closure D.Ω ⊆ U) {f g : 𝔼 → 𝔸}
    (hf : PartsContDiffOn f U) (hg : PartsContDiffOn g U) :
    D.cFlux f g =
      cInt (volume.restrict D.Ω) (fun x => cRightDirac f x * g x + f x * cDirac g x) :=
  complexifyFlux_eq_of_real (L := smoothRightDirac) (R := smoothDirac)
    (P := fun u => CliffordContDiffOn 1 u U)
    (fun _ _ hg hf => (D.fluxMul_eq_integral hU hK hg hf).trans rfl)
    (fun _ _ hg hf => (integrableOn_stokes_of_isCompact D.isCompact_closure hU hK hg hf).mono_set
      subset_closure) hf.re hf.im hg.re hg.im

/-- **[BDKDeSPS09, Corollary 3.1] on a Lipschitz domain**:
`∫_{∂Ω} f dσ_{X|} g = ∫_Ω ((f∂_{X|})g + f(∂_{X|} g)) dV`, the rotation by `s_J` of Theorem 3.1. -/
theorem cFluxJ_eq_integral (hU : IsOpen U) (hK : closure D.Ω ⊆ U) {f g : 𝔼 → 𝔸}
    (hf : PartsContDiffOn f U) (hg : PartsContDiffOn g U) :
    D.cFluxJ f g =
      cInt (volume.restrict D.Ω) (fun x => cRightDiracJ f x * g x + f x * cDiracJ g x) :=
  complexifyFlux_eq_of_real (L := rotRightDirac (sJSpin n)) (R := rotDirac (sJSpin n))
    (P := fun u => CliffordContDiffOn 1 u U)
    (fun _ _ hg hf => D.rotFluxMul_eq_integral _ hU hK hg hf)
    (fun _ _ hg hf => (integrableOn_rotStokes_of_isCompact _ D.isCompact_closure hU hK hg hf).mono_set
      subset_closure) hf.re hf.im hg.re hg.im

/-- A function vanishing on `Ω` has integral zero over `Ω`. -/
private theorem cInt_eq_zero_of_forall {F : 𝔼 → 𝔸} (h : ∀ x ∈ D.Ω, F x = 0) :
    cInt (volume.restrict D.Ω) F = 0 :=
  cInt_eq_zero_of_ae ((ae_restrict_iff' D.isOpen_Ω.measurableSet).2 (Eventually.of_forall h))

/-- **[BDKDeSPS09, Theorem 3.2] (Clifford–Cauchy) on a Lipschitz domain**: `∫_{∂Ω} dσ_X g = 0` for
`g` of class `C¹` on an open `U ⊇ Ω̄` and `∂_X`-monogenic in `Ω`. -/
theorem cFlux_eq_zero (hU : IsOpen U) (hK : closure D.Ω ⊆ U) {g : 𝔼 → 𝔸}
    (hg : PartsContDiffOn g U) (hmon : ∀ x ∈ D.Ω, cDirac g x = 0) :
    D.cFlux (fun _ => 1) g = 0 := by
  rw [D.cFlux_eq_integral hU hK (partsContDiffOn_const 1) hg]
  exact D.cInt_eq_zero_of_forall fun x hx => by
    simp only [cRightDirac_const, zero_mul, zero_add, one_mul, hmon x hx]

/-- **[BDKDeSPS09, Corollary 3.1], second statement, on a Lipschitz domain**:
`∫_{∂Ω} dσ_{X|} g = 0` for `g` `∂_{X|}`-monogenic in `Ω`. -/
theorem cFluxJ_eq_zero (hU : IsOpen U) (hK : closure D.Ω ⊆ U) {g : 𝔼 → 𝔸}
    (hg : PartsContDiffOn g U) (hmon : ∀ x ∈ D.Ω, cDiracJ g x = 0) :
    D.cFluxJ (fun _ => 1) g = 0 := by
  rw [D.cFluxJ_eq_integral hU hK (partsContDiffOn_const 1) hg]
  exact D.cInt_eq_zero_of_forall fun x hx => by
    simp only [cRightDiracJ_const, zero_mul, zero_add, one_mul, hmon x hx]

/-! ## The Hermitean Clifford–Stokes theorems -/

private theorem cInt_Ω (hK : closure D.Ω ⊆ U) {F : 𝔼 → 𝔸} (hF : CCont U F) :
    CInt (volume.restrict D.Ω) F :=
  ⟨((hF.1.mono hK).integrableOn_compact D.isCompact_closure).mono_set subset_closure,
    ((hF.2.mono hK).integrableOn_compact D.isCompact_closure).mono_set subset_closure⟩

/-- **[BDKDeSPS09, Theorem 3.3], first formula (Hermitean Clifford–Stokes), on a Lipschitz
domain**: `∫_{∂Ω} f dσ_Z g = ∫_Ω ((f∂_Z)g + f(∂_Z g)) dW(Z, Z†)`,
`dW = (−1)^{n(n+1)/2}(2i)ⁿ dV`. -/
theorem hermFlux_eq_integral (hU : IsOpen U) (hK : closure D.Ω ⊆ U) {f g : 𝔼 → 𝔸}
    (hf : PartsContDiffOn f U) (hg : PartsContDiffOn g U) :
    D.hermFlux f g = hermConst n •
      cInt (volume.restrict D.Ω) (fun x => hRightDiracZ f x * g x + f x * hDiracZ g x) := by
  have hA' := D.cInt_Ω hK ((cCont_cRightDirac hU hf).mul hg.cCont |>.add
    (hf.cCont.mul (cCont_cDirac hU hg)))
  have hB' := D.cInt_Ω hK ((cCont_cRightDiracJ hU hf).mul hg.cCont |>.add
    (hf.cCont.mul (cCont_cDiracJ hU hg)))
  have e' : ∀ x, hRightDiracZ f x * g x + f x * hDiracZ g x =
      (-(1 / 4 : ℂ)) • (cRightDirac f x * g x + f x * cDirac g x) +
        (Complex.I / 4) • (cRightDiracJ f x * g x + f x * cDiracJ g x) := fun x => by
    simp only [hRightDiracZ, hDiracZ, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, smul_sub,
      smul_add, smul_smul]
    module
  rw [cInt_congr e', cInt_add (hA'.smul _) (hB'.smul _), cInt_smul _ hA', cInt_smul _ hB',
    hermFlux, D.cFlux_eq_integral hU hK hf hg, D.cFluxJ_eq_integral hU hK hf hg]
  simp only [smul_add, smul_smul]
  module

/-- **[BDKDeSPS09, Theorem 3.3], second formula, on a Lipschitz domain**:
`∫_{∂Ω} f (−dσ_{Z†}) g = ∫_Ω ((f∂_{Z†})g + f(∂_{Z†} g)) dW(Z, Z†)`. -/
theorem hermFluxDagger_eq_integral (hU : IsOpen U) (hK : closure D.Ω ⊆ U) {f g : 𝔼 → 𝔸}
    (hf : PartsContDiffOn f U) (hg : PartsContDiffOn g U) :
    -D.hermFluxDagger f g = hermConst n •
      cInt (volume.restrict D.Ω)
        (fun x => hRightDiracZDagger f x * g x + f x * hDiracZDagger g x) := by
  have hA' := D.cInt_Ω hK ((cCont_cRightDirac hU hf).mul hg.cCont |>.add
    (hf.cCont.mul (cCont_cDirac hU hg)))
  have hB' := D.cInt_Ω hK ((cCont_cRightDiracJ hU hf).mul hg.cCont |>.add
    (hf.cCont.mul (cCont_cDiracJ hU hg)))
  have e' : ∀ x, hRightDiracZDagger f x * g x + f x * hDiracZDagger g x =
      (1 / 4 : ℂ) • (cRightDirac f x * g x + f x * cDirac g x) +
        (Complex.I / 4) • (cRightDiracJ f x * g x + f x * cDiracJ g x) := fun x => by
    simp only [hRightDiracZDagger, hDiracZDagger, smul_mul_assoc, mul_smul_comm, add_mul, mul_add,
      smul_add, smul_smul]
    module
  rw [cInt_congr e', cInt_add (hA'.smul _) (hB'.smul _), cInt_smul _ hA', cInt_smul _ hB',
    hermFluxDagger, D.cFlux_eq_integral hU hK hf hg, D.cFluxJ_eq_integral hU hK hf hg]
  simp only [smul_add, smul_smul]
  module

/-- **[BDKDeSPS09, Theorem 3.4] (Hermitean Clifford–Cauchy) on a Lipschitz domain**: for `g` of
class `C¹` on an open `U ⊇ Ω̄` and h-monogenic in `Ω` (`∂_X g = 0 = ∂_{X|} g`),
`∫_{∂Ω} dσ_Z g = 0` and `∫_{∂Ω} dσ_{Z†} g = 0`. -/
theorem hermFlux_eq_zero (hU : IsOpen U) (hK : closure D.Ω ⊆ U) {g : 𝔼 → 𝔸}
    (hg : PartsContDiffOn g U) (hmon : ∀ x ∈ D.Ω, cDirac g x = 0 ∧ cDiracJ g x = 0) :
    D.hermFlux (fun _ => 1) g = 0 ∧ D.hermFluxDagger (fun _ => 1) g = 0 := by
  have h1 := D.cFlux_eq_zero hU hK hg fun x hx => (hmon x hx).1
  have h2 := D.cFluxJ_eq_zero hU hK hg fun x hx => (hmon x hx).2
  exact ⟨by rw [hermFlux, h1, h2, smul_zero, smul_zero, sub_zero],
    by rw [hermFluxDagger, h1, h2, smul_zero, smul_zero, add_zero]⟩

/-! ## The Hermitean Cauchy integral -/

/-- **The Hermitean Cauchy integral on a Lipschitz domain** `∫_{∂Ω} 𝓔(Z − V) dΣ(Z, Z†) G₁₂(X)` of
the circulant matrix `[[g₁, g₂], [g₂, g₁]]`, by its first row, as for `cubeChainMatrixCauchy`:
`dΣ = [[dσ_Z, −dσ_{Z†}], [−dσ_{Z†}, dσ_Z]]`. -/
def matrixCauchy (g₁ g₂ : 𝔼 → 𝔸) (Y : 𝔼) : 𝔸 × 𝔸 :=
  (D.hermFlux (fun y => hermKernel (y - Y)) g₁ -
      D.hermFluxDagger (fun y => hermKernelDagger (y - Y)) g₁ -
      D.hermFluxDagger (fun y => hermKernel (y - Y)) g₂ +
      D.hermFlux (fun y => hermKernelDagger (y - Y)) g₂,
    D.hermFlux (fun y => hermKernel (y - Y)) g₂ -
      D.hermFluxDagger (fun y => hermKernelDagger (y - Y)) g₂ -
      D.hermFluxDagger (fun y => hermKernel (y - Y)) g₁ +
      D.hermFlux (fun y => hermKernelDagger (y - Y)) g₁)

/-- **The Hermitean Cauchy integral on a Lipschitz domain, expanded** ([BDKDeS08, (4.4)], as
`cubeChainMatrixCauchy_eq`): its first row is
`½(−1)^{n(n+1)/2}(2i)ⁿ (∫_{∂Ω} E dσ_X (g₁ − g₂) + ∫_{∂Ω} E| dσ_{X|} (g₁ + g₂),
−∫_{∂Ω} E dσ_X (g₁ − g₂) + ∫_{∂Ω} E| dσ_{X|} (g₁ + g₂))`, `E = E(· − Y)`, `E| = E|(· − Y)`. -/
theorem matrixCauchy_eq (g₁ g₂ : 𝔼 → 𝔸) (Y : 𝔼) :
    D.matrixCauchy g₁ g₂ Y =
      ((hermConst n / 2) •
          ((D.cFlux (fun y => (1 : ℂ) ⊗ₜ fundamentalSolution _ (y - Y)) g₁ -
            D.cFlux (fun y => (1 : ℂ) ⊗ₜ fundamentalSolution _ (y - Y)) g₂) +
          (D.cFluxJ (fun y => (1 : ℂ) ⊗ₜ rotFundamentalSolution (sJSpin n) (y - Y)) g₁ +
            D.cFluxJ (fun y => (1 : ℂ) ⊗ₜ rotFundamentalSolution (sJSpin n) (y - Y)) g₂)),
        (hermConst n / 2) •
          (-(D.cFlux (fun y => (1 : ℂ) ⊗ₜ fundamentalSolution _ (y - Y)) g₁ -
            D.cFlux (fun y => (1 : ℂ) ⊗ₜ fundamentalSolution _ (y - Y)) g₂) +
          (D.cFluxJ (fun y => (1 : ℂ) ⊗ₜ rotFundamentalSolution (sJSpin n) (y - Y)) g₁ +
            D.cFluxJ (fun y => (1 : ℂ) ⊗ₜ rotFundamentalSolution (sJSpin n) (y - Y)) g₂))) := by
  have hP := fun g => complexifyFlux_hermKernel
    (Φ := fun u v => D.fluxMul u v) D.fluxMul_smul_left Y g
  have hPd := fun g => complexifyFlux_hermKernelDagger
    (Φ := fun u v => D.fluxMul u v) D.fluxMul_smul_left Y g
  have hR := fun g => complexifyFlux_hermKernel
    (Φ := fun u v => D.rotFluxMul (sJSpin n) u v) (D.rotFluxMul_smul_left (sJSpin n)) Y g
  have hRd := fun g => complexifyFlux_hermKernelDagger
    (Φ := fun u v => D.rotFluxMul (sJSpin n) u v) (D.rotFluxMul_smul_left (sJSpin n)) Y g
  simp only [matrixCauchy, hermFlux, hermFluxDagger, cFlux, cFluxJ, hP, hPd, hR, hRd,
    Prod.mk.injEq, smul_sub, smul_add, smul_neg, smul_smul]
  constructor <;> match_scalars <;> ring_nf <;> simp only [Complex.I_sq] <;> ring

/-! ## The Cauchy–Pompeiu formulae for `∂_X` and `∂_{X|}` -/

private theorem realCP_inner (hU : IsOpen U) (hK : closure D.Ω ⊆ U) {Y : 𝔼} (hY : Y ∈ D.Ω)
    {f : 𝔼 → ℛ} (hf : CliffordContDiffOn 1 f U) :
    D.fluxMul (fun y => fundamentalSolution _ (y - Y)) f -
      ∫ x in D.Ω, 𝔈 (fundamentalSolution _ (x - Y) * smoothDirac f x) = 𝔈 (f Y) :=
  (D.cliffordCoordinates_eq_fluxMul_fundamentalSolution_sub hU hK hf hY).symm

private theorem realCP_outer (hU : IsOpen U) (hK : closure D.Ω ⊆ U) {Y : 𝔼}
    (hY : Y ∉ closure D.Ω) {f : 𝔼 → ℛ} (hf : CliffordContDiffOn 1 f U) :
    D.fluxMul (fun y => fundamentalSolution _ (y - Y)) f -
      ∫ x in D.Ω, 𝔈 (fundamentalSolution _ (x - Y) * smoothDirac f x) = 0 :=
  D.fluxMul_fundamentalSolution_sub_of_notMem hU hK hf hY

private theorem rotCP_of (s : 𝕊) {Y : 𝔼} {f : 𝔼 → ℛ} {c : 𝒞}
    (h : D.fluxMul (fun y => fundamentalSolution _ (y - Y)) (fun y => spinAd (star s) (f y)) -
      ∫ x in D.Ω, 𝔈 (fundamentalSolution _ (x - Y) *
        smoothDirac (fun y => spinAd (star s) (f y)) x) = c) :
    D.rotFluxMul s (fun y => rotFundamentalSolution s (y - Y)) f -
      ∫ x in D.Ω, 𝔈 (rotFundamentalSolution s (x - Y) * rotDirac s f x) = spinAdCoord s c := by
  rw [← h, map_sub, ← ContinuousLinearEquiv.integral_comp_comm, rotFluxMul_eq]
  simp only [rotFundamentalSolution, spinAd_star_spinAd, spinAdCoord_apply, spinAd_mul]
  rfl

private theorem rotCP_inner (s : 𝕊) (hU : IsOpen U) (hK : closure D.Ω ⊆ U) {Y : 𝔼}
    (hY : Y ∈ D.Ω) {f : 𝔼 → ℛ} (hf : CliffordContDiffOn 1 f U) :
    D.rotFluxMul s (fun y => rotFundamentalSolution s (y - Y)) f -
      ∫ x in D.Ω, 𝔈 (rotFundamentalSolution s (x - Y) * rotDirac s f x) = 𝔈 (f Y) := by
  have h := D.realCP_inner hU hK hY (cliffordContDiffOn_spinAd (star s) hf)
  beta_reduce at h
  rw [D.rotCP_of s h, spinAdCoord_apply, spinAd_spinAd_star]

private theorem rotCP_outer (s : 𝕊) (hU : IsOpen U) (hK : closure D.Ω ⊆ U) {Y : 𝔼}
    (hY : Y ∉ closure D.Ω) {f : 𝔼 → ℛ} (hf : CliffordContDiffOn 1 f U) :
    D.rotFluxMul s (fun y => rotFundamentalSolution s (y - Y)) f -
      ∫ x in D.Ω, 𝔈 (rotFundamentalSolution s (x - Y) * rotDirac s f x) = 0 := by
  have h := D.realCP_outer hU hK hY (cliffordContDiffOn_spinAd (star s) hf)
  beta_reduce at h
  rw [D.rotCP_of s h, map_zero]

/-- **The Cauchy–Pompeiu formula for `∂_X` on `ℂ_{2n}`-valued functions on a Lipschitz domain**:
`∫_{∂Ω} E(Z − Y) dσ_X g − ∫_Ω E(X − Y) ∂_X g dV = g(Y)` for `g` of class `C¹` on an open
`U ⊇ Ω̄` and every `Y ∈ Ω`. -/
theorem cFlux_fundamentalSolution_sub_inner (hU : IsOpen U) (hK : closure D.Ω ⊆ U) {Y : 𝔼}
    (hY : Y ∈ D.Ω) {g : 𝔼 → 𝔸} (hg : PartsContDiffOn g U) :
    D.cFlux (fun y => (1 : ℂ) ⊗ₜ fundamentalSolution _ (y - Y)) g -
      cInt (volume.restrict D.Ω)
        (fun x => (1 : ℂ) ⊗ₜ fundamentalSolution _ (x - Y) * cDirac g x) = g Y := by
  have h := complexifyFlux_sub_cInt_of (Φ := fun u v => D.fluxMul u v)
    (P := smoothDirac) D.fluxMul_smul_left (D.realCP_inner hU hK hY hg.re)
    (D.realCP_inner hU hK hY hg.im)
  rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply] at h
  exact h.trans (cplx_re_im _)

/-- **The Cauchy–Pompeiu formula for `∂_X` outside a Lipschitz domain**: the same difference is `0`
for `Y ∉ Ω̄`. -/
theorem cFlux_fundamentalSolution_sub_outer (hU : IsOpen U) (hK : closure D.Ω ⊆ U) {Y : 𝔼}
    (hY : Y ∉ closure D.Ω) {g : 𝔼 → 𝔸} (hg : PartsContDiffOn g U) :
    D.cFlux (fun y => (1 : ℂ) ⊗ₜ fundamentalSolution _ (y - Y)) g -
      cInt (volume.restrict D.Ω)
        (fun x => (1 : ℂ) ⊗ₜ fundamentalSolution _ (x - Y) * cDirac g x) = 0 := by
  have h := complexifyFlux_sub_cInt_of (Φ := fun u v => D.fluxMul u v)
    (P := smoothDirac) D.fluxMul_smul_left (D.realCP_outer hU hK hY hg.re)
    (D.realCP_outer hU hK hY hg.im)
  rw [map_zero] at h
  exact h.trans (cplx_eq_zero_iff.2 ⟨rfl, rfl⟩)

/-- **The Cauchy–Pompeiu formula for `∂_{X|}` on a Lipschitz domain**:
`∫_{∂Ω} E|(Z − Y) dσ_{X|} g − ∫_Ω E|(X − Y) ∂_{X|} g dV = g(Y)` for every `Y ∈ Ω`,
`E| = s_J E s̄_J`. -/
theorem cFluxJ_rotFundamentalSolution_sub_inner (hU : IsOpen U) (hK : closure D.Ω ⊆ U) {Y : 𝔼}
    (hY : Y ∈ D.Ω) {g : 𝔼 → 𝔸} (hg : PartsContDiffOn g U) :
    D.cFluxJ (fun y => (1 : ℂ) ⊗ₜ rotFundamentalSolution (sJSpin n) (y - Y)) g -
      cInt (volume.restrict D.Ω)
        (fun x => (1 : ℂ) ⊗ₜ rotFundamentalSolution (sJSpin n) (x - Y) * cDiracJ g x) = g Y := by
  have h := complexifyFlux_sub_cInt_of
    (Φ := fun u v => D.rotFluxMul (sJSpin n) u v) (P := rotDirac (sJSpin n))
    (D.rotFluxMul_smul_left _) (D.rotCP_inner _ hU hK hY hg.re) (D.rotCP_inner _ hU hK hY hg.im)
  rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply] at h
  exact h.trans (cplx_re_im _)

/-- **The Cauchy–Pompeiu formula for `∂_{X|}` outside a Lipschitz domain**: the same difference is
`0` for `Y ∉ Ω̄`. -/
theorem cFluxJ_rotFundamentalSolution_sub_outer (hU : IsOpen U) (hK : closure D.Ω ⊆ U) {Y : 𝔼}
    (hY : Y ∉ closure D.Ω) {g : 𝔼 → 𝔸} (hg : PartsContDiffOn g U) :
    D.cFluxJ (fun y => (1 : ℂ) ⊗ₜ rotFundamentalSolution (sJSpin n) (y - Y)) g -
      cInt (volume.restrict D.Ω)
        (fun x => (1 : ℂ) ⊗ₜ rotFundamentalSolution (sJSpin n) (x - Y) * cDiracJ g x) = 0 := by
  have h := complexifyFlux_sub_cInt_of
    (Φ := fun u v => D.rotFluxMul (sJSpin n) u v) (P := rotDirac (sJSpin n))
    (D.rotFluxMul_smul_left _) (D.rotCP_outer _ hU hK hY hg.re) (D.rotCP_outer _ hU hK hY hg.im)
  rw [map_zero] at h
  exact h.trans (cplx_eq_zero_iff.2 ⟨rfl, rfl⟩)

/-! ## Integrability of the kernels -/

/-! ## The Hermitean Cauchy–Pompeiu formula and the Hermitean Cauchy integral formulas -/

private theorem hermCauchyPompeiu_core (hU : IsOpen U) (hK : closure D.Ω ⊆ U) {Y : 𝔼}
    {g₁ g₂ : 𝔼 → 𝔸} (hg₁ : PartsContDiffOn g₁ U) (hg₂ : PartsContDiffOn g₂ U) {c : ℂ}
    (hc : ∀ {g : 𝔼 → 𝔸}, PartsContDiffOn g U →
      D.cFlux (fun y => (1 : ℂ) ⊗ₜ fundamentalSolution _ (y - Y)) g -
        cInt (volume.restrict D.Ω)
          (fun x => (1 : ℂ) ⊗ₜ fundamentalSolution _ (x - Y) * cDirac g x) = c • g Y ∧
      D.cFluxJ (fun y => (1 : ℂ) ⊗ₜ rotFundamentalSolution (sJSpin n) (y - Y)) g -
        cInt (volume.restrict D.Ω)
          (fun x => (1 : ℂ) ⊗ₜ rotFundamentalSolution (sJSpin n) (x - Y) * cDiracJ g x) =
            c • g Y) :
    D.matrixCauchy g₁ g₂ Y -
      (hermConst n • cInt (volume.restrict D.Ω)
          (fun x => (circMul (hermKernel (x - Y), hermKernelDagger (x - Y))
            (hDiracZ g₁ x + hDiracZDagger g₂ x, hDiracZDagger g₁ x + hDiracZ g₂ x)).1),
        hermConst n • cInt (volume.restrict D.Ω)
          (fun x => (circMul (hermKernel (x - Y), hermKernelDagger (x - Y))
            (hDiracZ g₁ x + hDiracZDagger g₂ x, hDiracZDagger g₁ x + hDiracZ g₂ x)).2)) =
      (hermConst n • c • g₁ Y, hermConst n • c • g₂ Y) := by
  obtain ⟨h₁, h₃⟩ := hc hg₁
  obtain ⟨h₂, h₄⟩ := hc hg₂
  have vA₁ := (cInt_kernel_vol_of_isCompact (Y := Y) D.isCompact_closure hU hK hg₁).mono_set subset_closure
  have vA₂ := (cInt_kernel_vol_of_isCompact (Y := Y) D.isCompact_closure hU hK hg₂).mono_set subset_closure
  have vB₁ := (cInt_kernelJ_vol_of_isCompact (Y := Y) D.isCompact_closure hU hK hg₁).mono_set subset_closure
  have vB₂ := (cInt_kernelJ_vol_of_isCompact (Y := Y) D.isCompact_closure hU hK hg₂).mono_set subset_closure
  simp only [matrixCauchy_eq, hermVolIntegrand_eq, Prod.mk_sub_mk, Prod.mk.injEq]
  rw [cInt_smul _ ((vA₁.sub vA₂).add (vB₁.add vB₂)), cInt_add (vA₁.sub vA₂) (vB₁.add vB₂),
    cInt_sub vA₁ vA₂, cInt_add vB₁ vB₂, cInt_smul _ ((vA₁.sub vA₂).neg.add (vB₁.add vB₂)),
    cInt_add (vA₁.sub vA₂).neg (vB₁.add vB₂), cInt_neg, cInt_sub vA₁ vA₂, cInt_add vB₁ vB₂]
  constructor
  · linear_combination (norm := module) (hermConst n / 2) • h₁ - (hermConst n / 2) • h₂ +
      (hermConst n / 2) • h₃ + (hermConst n / 2) • h₄
  · linear_combination (norm := module) -(hermConst n / 2) • h₁ + (hermConst n / 2) • h₂ +
      (hermConst n / 2) • h₃ + (hermConst n / 2) • h₄

/-- **[BDKDeSPS09, Theorem 4.3] (Hermitean Cauchy–Pompeiu formula) on a Lipschitz domain**: for
`g₁`, `g₂` of class `C¹` on an open `U ⊇ Ω̄` and every `Y ∈ Ω`,
`∫_{∂Ω} 𝓔(Z − V) dΣ G₁₂(X) − ∫_Ω 𝓔(Z − V)[D_{(Z,Z†)} G₁₂(X)] dW(Z, Z†) =
(−1)^{n(n+1)/2}(2i)ⁿ G₁₂(Y)`, on first rows. -/
theorem hermCauchyPompeiu_inner (hU : IsOpen U) (hK : closure D.Ω ⊆ U) {Y : 𝔼} (hY : Y ∈ D.Ω)
    {g₁ g₂ : 𝔼 → 𝔸} (hg₁ : PartsContDiffOn g₁ U) (hg₂ : PartsContDiffOn g₂ U) :
    D.matrixCauchy g₁ g₂ Y -
      (hermConst n • cInt (volume.restrict D.Ω)
          (fun x => (circMul (hermKernel (x - Y), hermKernelDagger (x - Y))
            (hDiracZ g₁ x + hDiracZDagger g₂ x, hDiracZDagger g₁ x + hDiracZ g₂ x)).1),
        hermConst n • cInt (volume.restrict D.Ω)
          (fun x => (circMul (hermKernel (x - Y), hermKernelDagger (x - Y))
            (hDiracZ g₁ x + hDiracZDagger g₂ x, hDiracZDagger g₁ x + hDiracZ g₂ x)).2)) =
      (hermConst n • g₁ Y, hermConst n • g₂ Y) := by
  have h := D.hermCauchyPompeiu_core hU hK hg₁ hg₂ (c := 1) fun hg =>
    ⟨(D.cFlux_fundamentalSolution_sub_inner hU hK hY hg).trans (one_smul ℂ _).symm,
      (D.cFluxJ_rotFundamentalSolution_sub_inner hU hK hY hg).trans (one_smul ℂ _).symm⟩
  simpa only [one_smul] using h

/-- **[BDKDeSPS09, Theorem 4.3] outside a Lipschitz domain**: for `Y ∉ Ω̄` the same difference is
`O`. -/
theorem hermCauchyPompeiu_outer (hU : IsOpen U) (hK : closure D.Ω ⊆ U) {Y : 𝔼}
    (hY : Y ∉ closure D.Ω) {g₁ g₂ : 𝔼 → 𝔸} (hg₁ : PartsContDiffOn g₁ U)
    (hg₂ : PartsContDiffOn g₂ U) :
    D.matrixCauchy g₁ g₂ Y -
      (hermConst n • cInt (volume.restrict D.Ω)
          (fun x => (circMul (hermKernel (x - Y), hermKernelDagger (x - Y))
            (hDiracZ g₁ x + hDiracZDagger g₂ x, hDiracZDagger g₁ x + hDiracZ g₂ x)).1),
        hermConst n • cInt (volume.restrict D.Ω)
          (fun x => (circMul (hermKernel (x - Y), hermKernelDagger (x - Y))
            (hDiracZ g₁ x + hDiracZDagger g₂ x, hDiracZDagger g₁ x + hDiracZ g₂ x)).2)) = 0 := by
  have h := D.hermCauchyPompeiu_core hU hK hg₁ hg₂ (c := 0) fun hg =>
    ⟨(D.cFlux_fundamentalSolution_sub_outer hU hK hY hg).trans (zero_smul ℂ _).symm,
      (D.cFluxJ_rotFundamentalSolution_sub_outer hU hK hY hg).trans (zero_smul ℂ _).symm⟩
  simpa only [zero_smul, smul_zero, Prod.mk_zero_zero] using h

private theorem hermVolume_eq_zero {g₁ g₂ : 𝔼 → 𝔸} {Y : 𝔼}
    (hmon : ∀ x ∈ D.Ω, IsHMonogenicAt g₁ g₂ x) :
    (hermConst n • cInt (volume.restrict D.Ω)
          (fun x => (circMul (hermKernel (x - Y), hermKernelDagger (x - Y))
            (hDiracZ g₁ x + hDiracZDagger g₂ x, hDiracZDagger g₁ x + hDiracZ g₂ x)).1),
        hermConst n • cInt (volume.restrict D.Ω)
          (fun x => (circMul (hermKernel (x - Y), hermKernelDagger (x - Y))
            (hDiracZ g₁ x + hDiracZDagger g₂ x, hDiracZDagger g₁ x + hDiracZ g₂ x)).2)) = 0 := by
  rw [D.cInt_eq_zero_of_forall fun x hx => by rw [(hmon x hx).1, (hmon x hx).2]; simp [circMul],
    D.cInt_eq_zero_of_forall fun x hx => by rw [(hmon x hx).1, (hmon x hx).2]; simp [circMul],
    smul_zero, Prod.mk_zero_zero]

/-- **[BDKDeSPS09, Theorem 4.4] (Hermitean Cauchy integral formula) on a Lipschitz domain**: for
`G₁₂` h-monogenic in `Ω` and of class `C¹` on an open `U ⊇ Ω̄`,
`∫_{∂Ω} 𝓔(Z − V) dΣ G₁₂ = (−1)^{n(n+1)/2}(2i)ⁿ G₁₂(Y)` for every `Y ∈ Ω`. -/
theorem matrixCauchy_eq_of_isHMonogenicAt (hU : IsOpen U) (hK : closure D.Ω ⊆ U) {Y : 𝔼}
    (hY : Y ∈ D.Ω) {g₁ g₂ : 𝔼 → 𝔸} (hg₁ : PartsContDiffOn g₁ U) (hg₂ : PartsContDiffOn g₂ U)
    (hmon : ∀ x ∈ D.Ω, IsHMonogenicAt g₁ g₂ x) :
    D.matrixCauchy g₁ g₂ Y = (hermConst n • g₁ Y, hermConst n • g₂ Y) := by
  have h := D.hermCauchyPompeiu_inner hU hK hY hg₁ hg₂
  rwa [D.hermVolume_eq_zero hmon, sub_zero] at h

/-- **[BDKDeSPS09, Theorem 4.4] outside a Lipschitz domain**: for `G₁₂` h-monogenic in `Ω` and
`Y ∉ Ω̄`, `∫_{∂Ω} 𝓔(Z − V) dΣ G₁₂ = O`. -/
theorem matrixCauchy_eq_zero_of_isHMonogenicAt (hU : IsOpen U) (hK : closure D.Ω ⊆ U) {Y : 𝔼}
    (hY : Y ∉ closure D.Ω) {g₁ g₂ : 𝔼 → 𝔸} (hg₁ : PartsContDiffOn g₁ U)
    (hg₂ : PartsContDiffOn g₂ U) (hmon : ∀ x ∈ D.Ω, IsHMonogenicAt g₁ g₂ x) :
    D.matrixCauchy g₁ g₂ Y = 0 := by
  have h := D.hermCauchyPompeiu_outer hU hK hY hg₁ hg₂
  rwa [D.hermVolume_eq_zero hmon, sub_zero] at h

/-- **[BDKDeSPS09, Theorem 4.5, (4.11)] (Hermitean Cauchy integral formula II) on a Lipschitz
domain**: for `g` h-monogenic in `Ω` (`∂_X g = 0 = ∂_{X|} g`) and of class `C¹` on an open
`U ⊇ Ω̄`, `∫_{∂Ω} 𝓔(Z − V) dΣ G₀ = (−1)^{n(n+1)/2}(2i)ⁿ G₀(Y)` for every `Y ∈ Ω`,
`G₀ = diag(g, g)`, on first rows; Theorem 4.4 for `G₁₂ = (g, 0)`. -/
theorem matrixCauchy_eq_of_hMonogenic (hU : IsOpen U) (hK : closure D.Ω ⊆ U) {Y : 𝔼}
    (hY : Y ∈ D.Ω) {g : 𝔼 → 𝔸} (hg : PartsContDiffOn g U)
    (hmon : ∀ x ∈ D.Ω, cDirac g x = 0 ∧ cDiracJ g x = 0) :
    D.matrixCauchy g 0 Y = (hermConst n • g Y, 0) := by
  have h := D.matrixCauchy_eq_of_isHMonogenicAt (g₂ := 0) hU hK hY hg
    (partsContDiffOn_const 0) fun x hx => by
      simp only [IsHMonogenicAt, hDiracZ, hDiracZDagger, cDirac_zero, cDiracJ_zero,
        (hmon x hx).1, (hmon x hx).2, smul_zero, sub_zero, add_zero, and_self]
  simpa only [Pi.zero_apply, smul_zero] using h

/-- **[BDKDeSPS09, Theorem 4.5, (4.11)] outside a Lipschitz domain**: for `g` h-monogenic in `Ω`
and `Y ∉ Ω̄`, `∫_{∂Ω} 𝓔(Z − V) dΣ G₀ = O`. -/
theorem matrixCauchy_eq_zero_of_hMonogenic (hU : IsOpen U) (hK : closure D.Ω ⊆ U) {Y : 𝔼}
    (hY : Y ∉ closure D.Ω) {g : 𝔼 → 𝔸} (hg : PartsContDiffOn g U)
    (hmon : ∀ x ∈ D.Ω, cDirac g x = 0 ∧ cDiracJ g x = 0) :
    D.matrixCauchy g 0 Y = 0 :=
  D.matrixCauchy_eq_zero_of_isHMonogenicAt (g₂ := 0) hU hK hY hg (partsContDiffOn_const 0)
    fun x hx => by
      simp only [IsHMonogenicAt, hDiracZ, hDiracZDagger, cDirac_zero, cDiracJ_zero,
        (hmon x hx).1, (hmon x hx).2, smul_zero, sub_zero, add_zero, and_self]

end ClassicalAnalysis.LipschitzDomain
