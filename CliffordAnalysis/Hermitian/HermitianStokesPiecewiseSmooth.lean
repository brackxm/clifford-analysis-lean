/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hermitian.HermitianStokes
public import CliffordAnalysis.Harmonic.CauchyPiecewiseSmooth

/-!
# The Hermitean Clifford–Stokes theorems on piecewise-smooth domains

Plan item 7: the results of `Hermitian/HermitianStokes.lean` [BDKDeSPS09, §3], stated there on a
smooth domain, restated on a piecewise-smooth domain `Ω` of `ℝ^{2n}`
(`D : PiecewiseSmoothDomain (n + 1 + n)`, `ClassicalAnalysis/Forms/PiecewiseSmoothDomain.lean`,
the paper's `n` being `n + 1`), the surface integrals taken as fluxes through the outer boundary
chain `∂Ω` (`D.boundary`) and the volume integrals over `Ω = D.carrier`:

* `cubeChainRotFluxMul s b g f = ∫_b g dσ_s f` — **the rotated flux** of a pair of
  `ℝ_{0,2n}`-valued functions through a cubical chain, the weights `eⱼ` of `cubeChainFluxMul`
  replaced by `s eⱼ s̄`; `cubeChainRotFluxMul_eq` — it is `s (∫_b (s̄ g s) dσ (s̄ f s)) s̄`;
* `PiecewiseSmoothDomain.rotFluxMul_eq_integral` — **the rotated Clifford–Stokes theorem**
  `∫_{∂Ω} g dσ_s f = ∫_Ω ((g ∂_s) f + g (∂_s f))`;
* `complexifyFlux` — the extension of a real flux pairing to `ℂ_{2n}`-valued functions, on their
  parts; `cubeChainCFlux`, `cubeChainCFluxJ` — `∫_b f dσ_X g` and `∫_b f dσ_{X|} g`, and
  `cubeChainHermFlux`, `cubeChainHermFluxDagger` — `∫_b f dσ_Z g` and `∫_b f dσ_{Z†} g`, with
  `dσ_Z = −¼(−1)^{n(n+1)/2}(2i)ⁿ (dσ_X − i dσ_{X|})` and
  `dσ_{Z†} = −¼(−1)^{n(n+1)/2}(2i)ⁿ (dσ_X + i dσ_{X|})` as for `hermSurface`, `hermSurfaceDagger`;
* `PiecewiseSmoothDomain.cFlux_eq_integral`, `cFluxJ_eq_integral` — **the Clifford–Stokes
  theorems** [BDKDeSPS09, Theorem 3.1, Corollary 3.1]
  `∫_{∂Ω} f dσ_X g = ∫_Ω ((f∂_X)g + f(∂_X g)) dV` and its rotation by `s_J`; the Clifford–Cauchy
  theorems `cFlux_eq_zero`, `cFluxJ_eq_zero`;
* `PiecewiseSmoothDomain.hermFlux_eq_integral`, `hermFluxDagger_eq_integral` — **the Hermitean
  Clifford–Stokes theorems** [BDKDeSPS09, Theorem 3.3]
  `∫_{∂Ω} f dσ_Z g = ∫_Ω ((f∂_Z)g + f(∂_Z g)) dW` and
  `∫_{∂Ω} f (−dσ_{Z†}) g = ∫_Ω ((f∂_{Z†})g + f(∂_{Z†} g)) dW`, `dW = (−1)^{n(n+1)/2}(2i)ⁿ dV`;
  `hermFlux_eq_zero` — **the Hermitean Clifford–Cauchy theorem** [BDKDeSPS09, Theorem 3.4]
  `∫_{∂Ω} dσ_Z g = 0 = ∫_{∂Ω} dσ_{Z†} g` for `g` h-monogenic in the interior of `Ω`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set ClassicalAnalysis
open scoped TensorProduct

namespace CliffordAnalysis

variable {n : ℕ}

local notation "ℛ" => EuclideanCliffordAlgebra (n + 1 + n + 1)
local notation "𝔸" => ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + 1 + n + 1)
local notation "𝔼" => EuclideanPoint (n + 1 + n + 1)
local notation "𝒞" => EuclideanCliffordCoordinates (n + 1 + n + 1)
local notation "𝔈" => euclideanCliffordCoordinateEquiv (n + 1 + n + 1)
local notation "𝕊" => spinGroup (euclideanQuadraticForm (n + 1 + n + 1))
local notation "ιv" j =>
  CliffordAlgebra.ι (euclideanQuadraticForm (n + 1 + n + 1)) (standardBasisVector j)

/-! ## The rotated flux through a cubical chain -/

/-- **The rotated flux `∫_b g dσ_s f`** of a pair of `ℝ_{0,2n}`-valued functions through a cubical
chain `b`: the chain integral of the flux form of the field `(g (s eⱼ s̄) f)ⱼ`, in coordinates. -/
def cubeChainRotFluxMul (s : 𝕊) (b : CubeChain 𝔼 (n + 1 + n)) (g f : 𝔼 → ℛ) : 𝒞 :=
  cubeChainIntegral b
    (fluxForm fun j => cliffordCoordinates fun y => g y * spinAd s (ιv j) * f y)

/-- **The rotated flux is the rotation of the flux**:
`∫_b g dσ_s f = s (∫_b (s̄ g s) dσ (s̄ f s)) s̄`. -/
theorem cubeChainRotFluxMul_eq (s : 𝕊) (b : CubeChain 𝔼 (n + 1 + n)) (g f : 𝔼 → ℛ) :
    cubeChainRotFluxMul s b g f = spinAdCoord s
      (cubeChainFluxMul b (fun y => spinAd (star s) (g y)) fun y => spinAd (star s) (f y)) := by
  rw [cubeChainFluxMul, ← cubeChainIntegral_fluxForm_comp, cubeChainRotFluxMul]
  refine congrArg (fun V => cubeChainIntegral b (fluxForm V)) (funext fun j => funext fun y => ?_)
  simp only [fluxMulField, cliffordCoordinates_apply, spinAdCoord_apply, spinAd_mul,
    spinAd_spinAd_star]

/-! ## `ℂ_{2n}`-valued fluxes -/

/-- **The extension of a real flux pairing `Φ` to `ℂ_{2n}`-valued functions**, on their parts:
`Φ(a + ib, c + id) = (Φ(a, c) − Φ(b, d)) + i (Φ(a, d) + Φ(b, c))`. -/
def complexifyFlux (Φ : (𝔼 → ℛ) → (𝔼 → ℛ) → 𝒞) (f g : 𝔼 → 𝔸) : 𝔸 :=
  cplx ((𝔈).symm (Φ (reF f) (reF g) - Φ (imF f) (imF g)))
    ((𝔈).symm (Φ (reF f) (imF g) + Φ (imF f) (reF g)))

/-- **`∫_b f dσ_X g`** for `ℂ_{2n}`-valued `f`, `g`, the flux of `cubeChainFluxMul` on the parts. -/
def cubeChainCFlux (b : CubeChain 𝔼 (n + 1 + n)) (f g : 𝔼 → 𝔸) : 𝔸 :=
  complexifyFlux (fun u v => cubeChainFluxMul b u v) f g

/-- **`∫_b f dσ_{X|} g`** for `ℂ_{2n}`-valued `f`, `g`: the flux with the weights
`e_{j|} = s_J eⱼ s̄_J`, on the parts. -/
def cubeChainCFluxJ (b : CubeChain 𝔼 (n + 1 + n)) (f g : 𝔼 → 𝔸) : 𝔸 :=
  complexifyFlux (fun u v => cubeChainRotFluxMul (sJSpin n) b u v) f g

/-- **The Hermitean flux `∫_b f dσ_Z g`**, `dσ_Z = −¼(−1)^{n(n+1)/2}(2i)ⁿ (dσ_X − i dσ_{X|})`. -/
def cubeChainHermFlux (b : CubeChain 𝔼 (n + 1 + n)) (f g : 𝔼 → 𝔸) : 𝔸 :=
  (-(1 / 4 : ℂ) * hermConst n) • cubeChainCFlux b f g -
    (-(1 / 4 : ℂ) * hermConst n * Complex.I) • cubeChainCFluxJ b f g

/-- **`∫_b f dσ_{Z†} g`**, `dσ_{Z†} = −¼(−1)^{n(n+1)/2}(2i)ⁿ (dσ_X + i dσ_{X|})`. -/
def cubeChainHermFluxDagger (b : CubeChain 𝔼 (n + 1 + n)) (f g : 𝔼 → 𝔸) : 𝔸 :=
  (-(1 / 4 : ℂ) * hermConst n) • cubeChainCFlux b f g +
    (-(1 / 4 : ℂ) * hermConst n * Complex.I) • cubeChainCFluxJ b f g

/-- **A real Stokes identity gives the `ℂ_{2n}`-valued one**, on the parts. -/
theorem complexifyFlux_eq_of_real {Φ : (𝔼 → ℛ) → (𝔼 → ℛ) → 𝒞} {K : Set 𝔼}
    {L R : (𝔼 → ℛ) → 𝔼 → ℛ} {P : (𝔼 → ℛ) → Prop}
    (hS : ∀ g f, P g → P f → Φ g f = ∫ x in K, 𝔈 (L g x * f x + g x * R f x))
    (hIv : ∀ g f, P g → P f → IntegrableOn (fun x => 𝔈 (L g x * f x + g x * R f x)) K)
    {f g : 𝔼 → 𝔸} (hf₁ : P (reF f)) (hf₂ : P (imF f)) (hg₁ : P (reF g)) (hg₂ : P (imF g)) :
    complexifyFlux Φ f g =
      cInt (volume.restrict K) (fun x => cplx (L (reF f) x) (L (imF f) x) * g x +
        f x * cplx (R (reF g) x) (R (imF g) x)) := by
  have e2 : ∀ x, cplx (L (reF f) x) (L (imF f) x) * g x + f x * cplx (R (reF g) x) (R (imF g) x) =
      cplx ((L (reF f) x * reF g x + reF f x * R (reF g) x) -
          (L (imF f) x * imF g x + imF f x * R (imF g) x))
        ((L (reF f) x * imF g x + reF f x * R (imF g) x) +
          (L (imF f) x * reF g x + imF f x * R (reF g) x)) := fun x => by
    rw [eq_cplx (g x), eq_cplx (f x), cplx_mul, cplx_mul, cplx_add_cplx]
    simp only [reF, imF]
    congr 1 <;> abel
  rw [complexifyFlux, cInt_congr e2, cInt_cplx]
  simp only [map_sub, map_add]
  simp only [map_add] at hS hIv
  rw [integral_sub (hIv _ _ hf₁ hg₁) (hIv _ _ hf₂ hg₂),
    integral_add (hIv _ _ hf₁ hg₂) (hIv _ _ hf₂ hg₁), hS _ _ hf₁ hg₁, hS _ _ hf₂ hg₂,
    hS _ _ hf₁ hg₂, hS _ _ hf₂ hg₁, map_sub, map_add]

end CliffordAnalysis

/-! ## The Clifford–Stokes theorems on a piecewise-smooth domain -/

namespace ClassicalAnalysis.PiecewiseSmoothDomain

open CliffordAnalysis

variable {n : ℕ} (D : PiecewiseSmoothDomain (n + 1 + n))
  {U : Set (EuclideanPoint (n + 1 + n + 1))}

local notation "ℛ" => EuclideanCliffordAlgebra (n + 1 + n + 1)
local notation "𝔸" => ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + 1 + n + 1)
local notation "𝔼" => EuclideanPoint (n + 1 + n + 1)
local notation "𝔈" => euclideanCliffordCoordinateEquiv (n + 1 + n + 1)
local notation "𝕊" => spinGroup (euclideanQuadraticForm (n + 1 + n + 1))

/-- **The rotated Clifford–Stokes theorem on a piecewise-smooth domain**:
`∫_{∂Ω} g dσ_s f = ∫_Ω ((g ∂_s) f + g (∂_s f))` for `g`, `f` of class `C¹` on an open `U ⊇ Ω`. -/
theorem rotFluxMul_eq_integral (s : 𝕊) (hU : IsOpen U) (hK : D.carrier ⊆ U) {g f : 𝔼 → ℛ}
    (hg : CliffordContDiffOn 1 g U) (hf : CliffordContDiffOn 1 f U) :
    cubeChainRotFluxMul s D.boundary g f =
      ∫ x in D.carrier, 𝔈 (rotRightDirac s g x * f x + g x * rotDirac s f x) := by
  rw [cubeChainRotFluxMul_eq, D.fluxMul_eq_integral hU hK (cliffordContDiffOn_spinAd _ hg)
    (cliffordContDiffOn_spinAd _ hf), ← ContinuousLinearEquiv.integral_comp_comm]
  simp only [spinAdCoord_apply, cliffordCoordinates_apply, spinAd_mul, spinAd_spinAd_star,
    (spinAd s).map_add]
  rfl

/-- **[BDKDeSPS09, Theorem 3.1] (Clifford–Stokes) on a piecewise-smooth domain**: for
`ℂ_{2n}`-valued `f`, `g` of class `C¹` on an open `U ⊇ Ω`,
`∫_{∂Ω} f dσ_X g = ∫_Ω ((f∂_X)g + f(∂_X g)) dV`. -/
theorem cFlux_eq_integral (hU : IsOpen U) (hK : D.carrier ⊆ U) {f g : 𝔼 → 𝔸}
    (hf : PartsContDiffOn f U) (hg : PartsContDiffOn g U) :
    cubeChainCFlux D.boundary f g =
      cInt (volume.restrict D.carrier) (fun x => cRightDirac f x * g x + f x * cDirac g x) :=
  complexifyFlux_eq_of_real (L := smoothRightDirac) (R := smoothDirac)
    (P := fun u => CliffordContDiffOn 1 u U)
    (fun _ _ hg hf => D.fluxMul_eq_integral hU hK hg hf)
    (fun _ _ hg hf => integrableOn_stokes_of_isCompact D.isCompact_carrier hU hK hg hf) hf.re hf.im hg.re hg.im

/-- **[BDKDeSPS09, Corollary 3.1] on a piecewise-smooth domain**:
`∫_{∂Ω} f dσ_{X|} g = ∫_Ω ((f∂_{X|})g + f(∂_{X|} g)) dV`, the rotation by `s_J` of
Theorem 3.1. -/
theorem cFluxJ_eq_integral (hU : IsOpen U) (hK : D.carrier ⊆ U) {f g : 𝔼 → 𝔸}
    (hf : PartsContDiffOn f U) (hg : PartsContDiffOn g U) :
    cubeChainCFluxJ D.boundary f g =
      cInt (volume.restrict D.carrier) (fun x => cRightDiracJ f x * g x + f x * cDiracJ g x) :=
  complexifyFlux_eq_of_real (L := rotRightDirac (sJSpin n)) (R := rotDirac (sJSpin n))
    (P := fun u => CliffordContDiffOn 1 u U)
    (fun _ _ hg hf => D.rotFluxMul_eq_integral _ hU hK hg hf)
    (fun _ _ hg hf => integrableOn_rotStokes_of_isCompact _ D.isCompact_carrier hU hK hg hf) hf.re hf.im hg.re hg.im

/-- A function vanishing on the interior of `Ω` has integral zero over `Ω`. -/
private theorem cInt_eq_zero_of_interior {F : 𝔼 → 𝔸} (h : ∀ x ∈ interior D.carrier, F x = 0) :
    cInt (volume.restrict D.carrier) F = 0 := by
  rw [← Measure.restrict_congr_set D.interior_ae_eq_carrier]
  exact cInt_eq_zero_of_ae ((ae_restrict_iff' isOpen_interior.measurableSet).2
    (Eventually.of_forall h))

/-- **[BDKDeSPS09, Theorem 3.2] (Clifford–Cauchy) on a piecewise-smooth domain**:
`∫_{∂Ω} dσ_X g = 0` for `g` of class `C¹` on an open `U ⊇ Ω` and `∂_X`-monogenic in the interior
of `Ω`. -/
theorem cFlux_eq_zero (hU : IsOpen U) (hK : D.carrier ⊆ U) {g : 𝔼 → 𝔸}
    (hg : PartsContDiffOn g U) (hmon : ∀ x ∈ interior D.carrier, cDirac g x = 0) :
    cubeChainCFlux D.boundary (fun _ => 1) g = 0 := by
  rw [D.cFlux_eq_integral hU hK (partsContDiffOn_const 1) hg]
  exact D.cInt_eq_zero_of_interior fun x hx => by
    simp only [cRightDirac_const, zero_mul, zero_add, one_mul, hmon x hx]

/-- **[BDKDeSPS09, Corollary 3.1], second statement, on a piecewise-smooth domain**:
`∫_{∂Ω} dσ_{X|} g = 0` for `g` `∂_{X|}`-monogenic in the interior of `Ω`. -/
theorem cFluxJ_eq_zero (hU : IsOpen U) (hK : D.carrier ⊆ U) {g : 𝔼 → 𝔸}
    (hg : PartsContDiffOn g U) (hmon : ∀ x ∈ interior D.carrier, cDiracJ g x = 0) :
    cubeChainCFluxJ D.boundary (fun _ => 1) g = 0 := by
  rw [D.cFluxJ_eq_integral hU hK (partsContDiffOn_const 1) hg]
  exact D.cInt_eq_zero_of_interior fun x hx => by
    simp only [cRightDiracJ_const, zero_mul, zero_add, one_mul, hmon x hx]

/-! ## The Hermitean Clifford–Stokes theorems on a piecewise-smooth domain -/

private theorem cInt_carrier (hK : D.carrier ⊆ U) {F : 𝔼 → 𝔸} (hF : CCont U F) :
    CInt (volume.restrict D.carrier) F :=
  (hF.mono hK).cInt D.isCompact_carrier

/-- **[BDKDeSPS09, Theorem 3.3], first formula (Hermitean Clifford–Stokes), on a piecewise-smooth
domain**: `∫_{∂Ω} f dσ_Z g = ∫_Ω ((f∂_Z)g + f(∂_Z g)) dW(Z, Z†)`,
`dW = (−1)^{n(n+1)/2}(2i)ⁿ dV`. -/
theorem hermFlux_eq_integral (hU : IsOpen U) (hK : D.carrier ⊆ U) {f g : 𝔼 → 𝔸}
    (hf : PartsContDiffOn f U) (hg : PartsContDiffOn g U) :
    cubeChainHermFlux D.boundary f g = hermConst n •
      cInt (volume.restrict D.carrier) (fun x => hRightDiracZ f x * g x + f x * hDiracZ g x) := by
  have hA' := D.cInt_carrier hK ((cCont_cRightDirac hU hf).mul hg.cCont |>.add
    (hf.cCont.mul (cCont_cDirac hU hg)))
  have hB' := D.cInt_carrier hK ((cCont_cRightDiracJ hU hf).mul hg.cCont |>.add
    (hf.cCont.mul (cCont_cDiracJ hU hg)))
  have e' : ∀ x, hRightDiracZ f x * g x + f x * hDiracZ g x =
      (-(1 / 4 : ℂ)) • (cRightDirac f x * g x + f x * cDirac g x) +
        (Complex.I / 4) • (cRightDiracJ f x * g x + f x * cDiracJ g x) := fun x => by
    simp only [hRightDiracZ, hDiracZ, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, smul_sub,
      smul_add, smul_smul]
    module
  rw [cInt_congr e', cInt_add (hA'.smul _) (hB'.smul _), cInt_smul _ hA', cInt_smul _ hB',
    cubeChainHermFlux, D.cFlux_eq_integral hU hK hf hg, D.cFluxJ_eq_integral hU hK hf hg]
  simp only [smul_add, smul_smul]
  module

/-- **[BDKDeSPS09, Theorem 3.3], second formula, on a piecewise-smooth domain**:
`∫_{∂Ω} f (−dσ_{Z†}) g = ∫_Ω ((f∂_{Z†})g + f(∂_{Z†} g)) dW(Z, Z†)`. -/
theorem hermFluxDagger_eq_integral (hU : IsOpen U) (hK : D.carrier ⊆ U) {f g : 𝔼 → 𝔸}
    (hf : PartsContDiffOn f U) (hg : PartsContDiffOn g U) :
    -cubeChainHermFluxDagger D.boundary f g = hermConst n •
      cInt (volume.restrict D.carrier)
        (fun x => hRightDiracZDagger f x * g x + f x * hDiracZDagger g x) := by
  have hA' := D.cInt_carrier hK ((cCont_cRightDirac hU hf).mul hg.cCont |>.add
    (hf.cCont.mul (cCont_cDirac hU hg)))
  have hB' := D.cInt_carrier hK ((cCont_cRightDiracJ hU hf).mul hg.cCont |>.add
    (hf.cCont.mul (cCont_cDiracJ hU hg)))
  have e' : ∀ x, hRightDiracZDagger f x * g x + f x * hDiracZDagger g x =
      (1 / 4 : ℂ) • (cRightDirac f x * g x + f x * cDirac g x) +
        (Complex.I / 4) • (cRightDiracJ f x * g x + f x * cDiracJ g x) := fun x => by
    simp only [hRightDiracZDagger, hDiracZDagger, smul_mul_assoc, mul_smul_comm, add_mul, mul_add,
      smul_add, smul_smul]
    module
  rw [cInt_congr e', cInt_add (hA'.smul _) (hB'.smul _), cInt_smul _ hA', cInt_smul _ hB',
    cubeChainHermFluxDagger, D.cFlux_eq_integral hU hK hf hg, D.cFluxJ_eq_integral hU hK hf hg]
  simp only [smul_add, smul_smul]
  module

/-- **[BDKDeSPS09, Theorem 3.4] (Hermitean Clifford–Cauchy) on a piecewise-smooth domain**: for
`g` of class `C¹` on an open `U ⊇ Ω` and h-monogenic in the interior of `Ω`
(`∂_X g = 0 = ∂_{X|} g`), `∫_{∂Ω} dσ_Z g = 0` and `∫_{∂Ω} dσ_{Z†} g = 0`. -/
theorem hermFlux_eq_zero (hU : IsOpen U) (hK : D.carrier ⊆ U) {g : 𝔼 → 𝔸}
    (hg : PartsContDiffOn g U)
    (hmon : ∀ x ∈ interior D.carrier, cDirac g x = 0 ∧ cDiracJ g x = 0) :
    cubeChainHermFlux D.boundary (fun _ => 1) g = 0 ∧
      cubeChainHermFluxDagger D.boundary (fun _ => 1) g = 0 := by
  have h1 := D.cFlux_eq_zero hU hK hg fun x hx => (hmon x hx).1
  have h2 := D.cFluxJ_eq_zero hU hK hg fun x hx => (hmon x hx).2
  exact ⟨by rw [cubeChainHermFlux, h1, h2, smul_zero, smul_zero, sub_zero],
    by rw [cubeChainHermFluxDagger, h1, h2, smul_zero, smul_zero, add_zero]⟩

end ClassicalAnalysis.PiecewiseSmoothDomain

/-! ## The Hermitean Cauchy–Pompeiu formula on a piecewise-smooth domain

[BDKDeSPS09, Theorems 4.3, 4.4 and 4.5] on `D : PiecewiseSmoothDomain (n + 1 + n)`: the Hermitean
Cauchy integral `∫_{∂Ω} 𝓔(Z − V) dΣ(Z, Z†) G₁₂(X)` as fluxes through the outer boundary chain
(`cubeChainMatrixCauchy`, expanded by `cubeChainMatrixCauchy_eq` as `matrixIntegrand_eq'` does on a
smooth domain), the volume integral over `Ω = D.carrier`, the point `Y` interior to `Ω` and off the
faces of `∂Ω`, or outside `Ω`. The `∂_{X|}` formula is the plain one for `s̄_J f s_J` rotated by
`s_J`, as on a smooth domain. The diagonal case `G₀ = diag(g, g)` of Theorem 4.5
(`matrixCauchy_eq_of_hMonogenic`) is Theorem 4.4 for `G₁₂ = (g, 0)`. -/

namespace CliffordAnalysis

variable {n : ℕ}

local notation "ℛ" => EuclideanCliffordAlgebra (n + 1 + n + 1)
local notation "𝔸" => ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + 1 + n + 1)
local notation "𝔼" => EuclideanPoint (n + 1 + n + 1)
local notation "𝒞" => EuclideanCliffordCoordinates (n + 1 + n + 1)
local notation "𝔈" => euclideanCliffordCoordinateEquiv (n + 1 + n + 1)
local notation "𝕊" => spinGroup (euclideanQuadraticForm (n + 1 + n + 1))

/-- **The Hermitean Cauchy integral through a cubical chain** `∫_b 𝓔(Z − V) dΣ(Z, Z†) G₁₂(X)` of
the circulant matrix `[[g₁, g₂], [g₂, g₁]]`, by its first row, as for `matrixCauchy`:
`dΣ = [[dσ_Z, −dσ_{Z†}], [−dσ_{Z†}, dσ_Z]]`, so the entries are sums of the fluxes
`∫_b 𝓔 dσ_Z g`, `∫_b 𝓔† dσ_{Z†} g`, `∫_b 𝓔 dσ_{Z†} g` and `∫_b 𝓔† dσ_Z g`. -/
def cubeChainMatrixCauchy (b : CubeChain 𝔼 (n + 1 + n)) (g₁ g₂ : 𝔼 → 𝔸) (Y : 𝔼) : 𝔸 × 𝔸 :=
  (cubeChainHermFlux b (fun y => hermKernel (y - Y)) g₁ -
      cubeChainHermFluxDagger b (fun y => hermKernelDagger (y - Y)) g₁ -
      cubeChainHermFluxDagger b (fun y => hermKernel (y - Y)) g₂ +
      cubeChainHermFlux b (fun y => hermKernelDagger (y - Y)) g₂,
    cubeChainHermFlux b (fun y => hermKernel (y - Y)) g₂ -
      cubeChainHermFluxDagger b (fun y => hermKernelDagger (y - Y)) g₂ -
      cubeChainHermFluxDagger b (fun y => hermKernel (y - Y)) g₁ +
      cubeChainHermFlux b (fun y => hermKernelDagger (y - Y)) g₁)

private theorem cubeChainRotFluxMul_smul_left (s : 𝕊) (b : CubeChain 𝔼 (n + 1 + n)) (r : ℝ)
    (g f : 𝔼 → ℛ) :
    cubeChainRotFluxMul s b (fun y => r • g y) f = r • cubeChainRotFluxMul s b g f := by
  simp only [cubeChainRotFluxMul_eq, map_smul, cubeChainFluxMul_smul_left]

private theorem complexifyFlux_one_tmul {Φ : (𝔼 → ℛ) → (𝔼 → ℛ) → 𝒞}
    (hΦ : ∀ (r : ℝ) u v, Φ (fun y => r • u y) v = r • Φ u v) (k : 𝔼 → ℛ) (g : 𝔼 → 𝔸) :
    complexifyFlux Φ (fun y => (1 : ℂ) ⊗ₜ k y) g =
      cplx ((𝔈).symm (Φ k (reF g))) ((𝔈).symm (Φ k (imF g))) := by
  have h0 : ∀ v, Φ (fun _ => 0) v = 0 := fun v => by simpa using hΦ 0 (fun _ => 0) v
  have hre : reF (fun y => (1 : ℂ) ⊗ₜ[ℝ] k y) = k := funext fun y => by
    simp only [reF, one_tmul_eq_cplx, complexifyRe_cplx]
  have him : imF (fun y => (1 : ℂ) ⊗ₜ[ℝ] k y) = fun _ => 0 := funext fun y => by
    simp only [imF, one_tmul_eq_cplx, complexifyIm_cplx]
  rw [complexifyFlux, hre, him, h0, h0, sub_zero, add_zero]

private theorem complexifyFlux_neg_one_tmul {Φ : (𝔼 → ℛ) → (𝔼 → ℛ) → 𝒞}
    (hΦ : ∀ (r : ℝ) u v, Φ (fun y => r • u y) v = r • Φ u v) (k : 𝔼 → ℛ) (g : 𝔼 → 𝔸) :
    complexifyFlux Φ (fun y => (1 : ℂ) ⊗ₜ (-k y)) g =
      -complexifyFlux Φ (fun y => (1 : ℂ) ⊗ₜ k y) g := by
  have hn : ∀ v, Φ (fun y => -k y) v = -Φ k v := fun v => by
    simpa only [neg_one_smul] using hΦ (-1) k v
  rw [complexifyFlux_one_tmul hΦ, complexifyFlux_one_tmul hΦ, hn, hn, map_neg, map_neg, neg_cplx]

private theorem complexifyFlux_cplx_left {Φ : (𝔼 → ℛ) → (𝔼 → ℛ) → 𝒞}
    (hΦ : ∀ (r : ℝ) u v, Φ (fun y => r • u y) v = r • Φ u v) (a b : 𝔼 → ℛ) (g : 𝔼 → 𝔸) :
    complexifyFlux Φ (fun y => cplx (a y) (b y)) g =
      complexifyFlux Φ (fun y => (1 : ℂ) ⊗ₜ a y) g +
        Complex.I • complexifyFlux Φ (fun y => (1 : ℂ) ⊗ₜ b y) g := by
  have hre : reF (fun y => cplx (a y) (b y)) = a := funext fun y => complexifyRe_cplx _ _
  have him : imF (fun y => cplx (a y) (b y)) = b := funext fun y => complexifyIm_cplx _ _
  rw [complexifyFlux_one_tmul hΦ, complexifyFlux_one_tmul hΦ, complexifyFlux, hre, him,
    smul_cplx, cplx_add_cplx]
  simp only [Complex.I_re, Complex.I_im, zero_smul, one_smul, zero_add, map_neg,
    map_add, sub_eq_add_neg]

private theorem hermKernel_eq_cplx (x : 𝔼) :
    hermKernel x = cplx (-fundamentalSolution _ x) (-rotFundamentalSolution (sJSpin n) x) := by
  rw [hermKernel, cplx, TensorProduct.tmul_neg, TensorProduct.tmul_neg, smul_neg, neg_add]

private theorem hermKernelDagger_eq_cplx (x : 𝔼) :
    hermKernelDagger x = cplx (fundamentalSolution _ x) (-rotFundamentalSolution (sJSpin n) x) := by
  rw [hermKernelDagger, cplx, TensorProduct.tmul_neg, smul_neg, sub_eq_add_neg]

/-- The complexified flux pairing of the Hermitean kernel `𝓔(· − Y)`, by its parts
`−E(· − Y)` and `−E|(· − Y)`, for a pairing real-linear in its first argument. -/
theorem complexifyFlux_hermKernel {Φ : (𝔼 → ℛ) → (𝔼 → ℛ) → 𝒞}
    (hΦ : ∀ (r : ℝ) u v, Φ (fun y => r • u y) v = r • Φ u v) (Y : 𝔼) (g : 𝔼 → 𝔸) :
    complexifyFlux Φ (fun y => hermKernel (y - Y)) g =
      -complexifyFlux Φ (fun y => (1 : ℂ) ⊗ₜ fundamentalSolution _ (y - Y)) g -
        Complex.I • complexifyFlux Φ
          (fun y => (1 : ℂ) ⊗ₜ rotFundamentalSolution (sJSpin n) (y - Y)) g := by
  simp only [hermKernel_eq_cplx]
  rw [complexifyFlux_cplx_left hΦ, complexifyFlux_neg_one_tmul hΦ,
    complexifyFlux_neg_one_tmul hΦ, smul_neg, sub_eq_add_neg]

/-- The complexified flux pairing of `𝓔†(· − Y)`, by its parts `E(· − Y)` and `−E|(· − Y)`, for
a pairing real-linear in its first argument. -/
theorem complexifyFlux_hermKernelDagger {Φ : (𝔼 → ℛ) → (𝔼 → ℛ) → 𝒞}
    (hΦ : ∀ (r : ℝ) u v, Φ (fun y => r • u y) v = r • Φ u v) (Y : 𝔼) (g : 𝔼 → 𝔸) :
    complexifyFlux Φ (fun y => hermKernelDagger (y - Y)) g =
      complexifyFlux Φ (fun y => (1 : ℂ) ⊗ₜ fundamentalSolution _ (y - Y)) g -
        Complex.I • complexifyFlux Φ
          (fun y => (1 : ℂ) ⊗ₜ rotFundamentalSolution (sJSpin n) (y - Y)) g := by
  simp only [hermKernelDagger_eq_cplx]
  rw [complexifyFlux_cplx_left hΦ, complexifyFlux_neg_one_tmul hΦ, smul_neg, sub_eq_add_neg]

/-- **The Hermitean Cauchy integral through a cubical chain, expanded** ([BDKDeS08, (4.4)], as
`matrixIntegrand_eq'` on a smooth domain): its first row is
`½(−1)^{n(n+1)/2}(2i)ⁿ (∫_b E dσ_X (g₁ − g₂) + ∫_b E| dσ_{X|} (g₁ + g₂),
−∫_b E dσ_X (g₁ − g₂) + ∫_b E| dσ_{X|} (g₁ + g₂))`, `E = E(· − Y)`, `E| = E|(· − Y)`. -/
theorem cubeChainMatrixCauchy_eq (b : CubeChain 𝔼 (n + 1 + n)) (g₁ g₂ : 𝔼 → 𝔸) (Y : 𝔼) :
    cubeChainMatrixCauchy b g₁ g₂ Y =
      ((hermConst n / 2) •
          ((cubeChainCFlux b (fun y => (1 : ℂ) ⊗ₜ fundamentalSolution _ (y - Y)) g₁ -
            cubeChainCFlux b (fun y => (1 : ℂ) ⊗ₜ fundamentalSolution _ (y - Y)) g₂) +
          (cubeChainCFluxJ b (fun y => (1 : ℂ) ⊗ₜ rotFundamentalSolution (sJSpin n) (y - Y)) g₁ +
            cubeChainCFluxJ b
              (fun y => (1 : ℂ) ⊗ₜ rotFundamentalSolution (sJSpin n) (y - Y)) g₂)),
        (hermConst n / 2) •
          (-(cubeChainCFlux b (fun y => (1 : ℂ) ⊗ₜ fundamentalSolution _ (y - Y)) g₁ -
            cubeChainCFlux b (fun y => (1 : ℂ) ⊗ₜ fundamentalSolution _ (y - Y)) g₂) +
          (cubeChainCFluxJ b (fun y => (1 : ℂ) ⊗ₜ rotFundamentalSolution (sJSpin n) (y - Y)) g₁ +
            cubeChainCFluxJ b
              (fun y => (1 : ℂ) ⊗ₜ rotFundamentalSolution (sJSpin n) (y - Y)) g₂))) := by
  have hP := fun g => complexifyFlux_hermKernel
    (Φ := fun u v => cubeChainFluxMul b u v) (cubeChainFluxMul_smul_left b) Y g
  have hPd := fun g => complexifyFlux_hermKernelDagger
    (Φ := fun u v => cubeChainFluxMul b u v) (cubeChainFluxMul_smul_left b) Y g
  have hR := fun g => complexifyFlux_hermKernel
    (Φ := fun u v => cubeChainRotFluxMul (sJSpin n) b u v)
    (cubeChainRotFluxMul_smul_left (sJSpin n) b) Y g
  have hRd := fun g => complexifyFlux_hermKernelDagger
    (Φ := fun u v => cubeChainRotFluxMul (sJSpin n) b u v)
    (cubeChainRotFluxMul_smul_left (sJSpin n) b) Y g
  simp only [cubeChainMatrixCauchy, cubeChainHermFlux, cubeChainHermFluxDagger, cubeChainCFlux,
    cubeChainCFluxJ, hP, hPd, hR, hRd, Prod.mk.injEq, smul_sub, smul_add, smul_neg, smul_smul]
  constructor <;> match_scalars <;> ring_nf <;> simp only [Complex.I_sq] <;> ring

end CliffordAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

local notation "ℛ" => EuclideanCliffordAlgebra (n + 1 + n + 1)
local notation "𝔸" => ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + 1 + n + 1)
local notation "𝔼" => EuclideanPoint (n + 1 + n + 1)
local notation "𝒞" => EuclideanCliffordCoordinates (n + 1 + n + 1)
local notation "𝔈" => euclideanCliffordCoordinateEquiv (n + 1 + n + 1)

/-- A real Cauchy–Pompeiu identity on the parts gives the `ℂ_{2n}`-valued one, for a flux pairing
real-linear in its first argument. -/
theorem complexifyFlux_sub_cInt_of {Φ : (𝔼 → ℛ) → (𝔼 → ℛ) → 𝒞}
    (hΦ : ∀ (r : ℝ) u v, Φ (fun y => r • u y) v = r • Φ u v) {K : Set 𝔼} {k L : 𝔼 → ℛ}
    {P : (𝔼 → ℛ) → 𝔼 → ℛ} {g : 𝔼 → 𝔸} {a b : 𝒞}
    (h₁ : Φ k (reF g) - ∫ x in K, 𝔈 (L x * P (reF g) x) = a)
    (h₂ : Φ k (imF g) - ∫ x in K, 𝔈 (L x * P (imF g) x) = b) :
    complexifyFlux Φ (fun y => (1 : ℂ) ⊗ₜ k y) g -
      cInt (volume.restrict K) (fun x => (1 : ℂ) ⊗ₜ L x * cplx (P (reF g) x) (P (imF g) x)) =
        cplx ((𝔈).symm a) ((𝔈).symm b) := by
  rw [complexifyFlux_one_tmul hΦ, cInt_congr fun x => one_tmul_mul_eq_cplx _ _, cInt_cplx,
    cplx_sub_cplx, ← map_sub, ← map_sub]
  simp only [complexifyRe_cplx, complexifyIm_cplx]
  rw [← h₁, ← h₂]

end CliffordAnalysis

namespace ClassicalAnalysis.PiecewiseSmoothDomain

open CliffordAnalysis

variable {n : ℕ} (D : PiecewiseSmoothDomain (n + 1 + n))
  {U : Set (EuclideanPoint (n + 1 + n + 1))}

local notation "ℛ" => EuclideanCliffordAlgebra (n + 1 + n + 1)
local notation "𝔸" => ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + 1 + n + 1)
local notation "𝔼" => EuclideanPoint (n + 1 + n + 1)
local notation "𝒞" => EuclideanCliffordCoordinates (n + 1 + n + 1)
local notation "𝔈" => euclideanCliffordCoordinateEquiv (n + 1 + n + 1)
local notation "𝕊" => spinGroup (euclideanQuadraticForm (n + 1 + n + 1))

/-! ### The Cauchy–Pompeiu formulae for `∂_X` and `∂_{X|}` -/

private theorem realCP_inner (hU : IsOpen U) (hK : D.carrier ⊆ U) {Y : 𝔼}
    (hY : Y ∈ interior D.carrier)
    (hYb : ∀ τ ∈ D.boundary.support, Y ∉ τ.1 '' cubeSet (n + 1 + n)) {f : 𝔼 → ℛ}
    (hf : CliffordContDiffOn 1 f U) :
    cubeChainFluxMul D.boundary (fun y => fundamentalSolution _ (y - Y)) f -
      ∫ x in D.carrier, 𝔈 (fundamentalSolution _ (x - Y) * smoothDirac f x) = 𝔈 (f Y) :=
  (D.cliffordCoordinates_eq_fluxMul_fundamentalSolution_sub hU hK hf hY hYb).symm

private theorem realCP_outer (hU : IsOpen U) (hK : D.carrier ⊆ U) {Y : 𝔼} (hY : Y ∉ D.carrier)
    {f : 𝔼 → ℛ} (hf : CliffordContDiffOn 1 f U) :
    cubeChainFluxMul D.boundary (fun y => fundamentalSolution _ (y - Y)) f -
      ∫ x in D.carrier, 𝔈 (fundamentalSolution _ (x - Y) * smoothDirac f x) = 0 :=
  D.fluxMul_fundamentalSolution_sub_of_notMem hU hK hf hY

private theorem rotCP_of (s : 𝕊) {Y : 𝔼} {f : 𝔼 → ℛ} {c : 𝒞}
    (h : cubeChainFluxMul D.boundary (fun y => fundamentalSolution _ (y - Y))
        (fun y => spinAd (star s) (f y)) -
      ∫ x in D.carrier, 𝔈 (fundamentalSolution _ (x - Y) *
        smoothDirac (fun y => spinAd (star s) (f y)) x) = c) :
    cubeChainRotFluxMul s D.boundary (fun y => rotFundamentalSolution s (y - Y)) f -
      ∫ x in D.carrier, 𝔈 (rotFundamentalSolution s (x - Y) * rotDirac s f x) =
        spinAdCoord s c := by
  rw [← h, map_sub, ← ContinuousLinearEquiv.integral_comp_comm, cubeChainRotFluxMul_eq]
  simp only [rotFundamentalSolution, spinAd_star_spinAd, spinAdCoord_apply, spinAd_mul]
  rfl

private theorem rotCP_inner (s : 𝕊) (hU : IsOpen U) (hK : D.carrier ⊆ U) {Y : 𝔼}
    (hY : Y ∈ interior D.carrier)
    (hYb : ∀ τ ∈ D.boundary.support, Y ∉ τ.1 '' cubeSet (n + 1 + n)) {f : 𝔼 → ℛ}
    (hf : CliffordContDiffOn 1 f U) :
    cubeChainRotFluxMul s D.boundary (fun y => rotFundamentalSolution s (y - Y)) f -
      ∫ x in D.carrier, 𝔈 (rotFundamentalSolution s (x - Y) * rotDirac s f x) = 𝔈 (f Y) := by
  have h := D.realCP_inner hU hK hY hYb (cliffordContDiffOn_spinAd (star s) hf)
  beta_reduce at h
  rw [D.rotCP_of s h, spinAdCoord_apply, spinAd_spinAd_star]

private theorem rotCP_outer (s : 𝕊) (hU : IsOpen U) (hK : D.carrier ⊆ U) {Y : 𝔼}
    (hY : Y ∉ D.carrier) {f : 𝔼 → ℛ} (hf : CliffordContDiffOn 1 f U) :
    cubeChainRotFluxMul s D.boundary (fun y => rotFundamentalSolution s (y - Y)) f -
      ∫ x in D.carrier, 𝔈 (rotFundamentalSolution s (x - Y) * rotDirac s f x) = 0 := by
  have h := D.realCP_outer hU hK hY (cliffordContDiffOn_spinAd (star s) hf)
  beta_reduce at h
  rw [D.rotCP_of s h, map_zero]

/-- **The Cauchy–Pompeiu formula for `∂_X` on `ℂ_{2n}`-valued functions on a piecewise-smooth
domain**: `∫_{∂Ω} E(Z − Y) dσ_X g − ∫_Ω E(X − Y) ∂_X g dV = g(Y)` for `g` of class `C¹` on an open
`U ⊇ Ω` and `Y` interior to `Ω`, off the faces of `∂Ω`. -/
theorem cFlux_fundamentalSolution_sub_inner (hU : IsOpen U) (hK : D.carrier ⊆ U) {Y : 𝔼}
    (hY : Y ∈ interior D.carrier)
    (hYb : ∀ τ ∈ D.boundary.support, Y ∉ τ.1 '' cubeSet (n + 1 + n)) {g : 𝔼 → 𝔸}
    (hg : PartsContDiffOn g U) :
    cubeChainCFlux D.boundary (fun y => (1 : ℂ) ⊗ₜ fundamentalSolution _ (y - Y)) g -
      cInt (volume.restrict D.carrier)
        (fun x => (1 : ℂ) ⊗ₜ fundamentalSolution _ (x - Y) * cDirac g x) = g Y := by
  have h := complexifyFlux_sub_cInt_of (Φ := fun u v => cubeChainFluxMul D.boundary u v)
    (P := smoothDirac) (cubeChainFluxMul_smul_left _) (D.realCP_inner hU hK hY hYb hg.re)
    (D.realCP_inner hU hK hY hYb hg.im)
  rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply] at h
  exact h.trans (cplx_re_im _)

/-- **The Cauchy–Pompeiu formula for `∂_X` outside a piecewise-smooth domain**: the same
difference is `0` for `Y ∉ Ω`. -/
theorem cFlux_fundamentalSolution_sub_outer (hU : IsOpen U) (hK : D.carrier ⊆ U) {Y : 𝔼}
    (hY : Y ∉ D.carrier) {g : 𝔼 → 𝔸} (hg : PartsContDiffOn g U) :
    cubeChainCFlux D.boundary (fun y => (1 : ℂ) ⊗ₜ fundamentalSolution _ (y - Y)) g -
      cInt (volume.restrict D.carrier)
        (fun x => (1 : ℂ) ⊗ₜ fundamentalSolution _ (x - Y) * cDirac g x) = 0 := by
  have h := complexifyFlux_sub_cInt_of (Φ := fun u v => cubeChainFluxMul D.boundary u v)
    (P := smoothDirac) (cubeChainFluxMul_smul_left _) (D.realCP_outer hU hK hY hg.re)
    (D.realCP_outer hU hK hY hg.im)
  rw [map_zero] at h
  exact h.trans (cplx_eq_zero_iff.2 ⟨rfl, rfl⟩)

/-- **The Cauchy–Pompeiu formula for `∂_{X|}` on a piecewise-smooth domain**:
`∫_{∂Ω} E|(Z − Y) dσ_{X|} g − ∫_Ω E|(X − Y) ∂_{X|} g dV = g(Y)` for `Y` interior to `Ω`, off the
faces of `∂Ω`, `E| = s_J E s̄_J`. -/
theorem cFluxJ_rotFundamentalSolution_sub_inner (hU : IsOpen U) (hK : D.carrier ⊆ U) {Y : 𝔼}
    (hY : Y ∈ interior D.carrier)
    (hYb : ∀ τ ∈ D.boundary.support, Y ∉ τ.1 '' cubeSet (n + 1 + n)) {g : 𝔼 → 𝔸}
    (hg : PartsContDiffOn g U) :
    cubeChainCFluxJ D.boundary (fun y => (1 : ℂ) ⊗ₜ rotFundamentalSolution (sJSpin n) (y - Y)) g -
      cInt (volume.restrict D.carrier)
        (fun x => (1 : ℂ) ⊗ₜ rotFundamentalSolution (sJSpin n) (x - Y) * cDiracJ g x) = g Y := by
  have h := complexifyFlux_sub_cInt_of
    (Φ := fun u v => cubeChainRotFluxMul (sJSpin n) D.boundary u v) (P := rotDirac (sJSpin n))
    (cubeChainRotFluxMul_smul_left _ _) (D.rotCP_inner _ hU hK hY hYb hg.re)
    (D.rotCP_inner _ hU hK hY hYb hg.im)
  rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply] at h
  exact h.trans (cplx_re_im _)

/-- **The Cauchy–Pompeiu formula for `∂_{X|}` outside a piecewise-smooth domain**: the same
difference is `0` for `Y ∉ Ω`. -/
theorem cFluxJ_rotFundamentalSolution_sub_outer (hU : IsOpen U) (hK : D.carrier ⊆ U) {Y : 𝔼}
    (hY : Y ∉ D.carrier) {g : 𝔼 → 𝔸} (hg : PartsContDiffOn g U) :
    cubeChainCFluxJ D.boundary (fun y => (1 : ℂ) ⊗ₜ rotFundamentalSolution (sJSpin n) (y - Y)) g -
      cInt (volume.restrict D.carrier)
        (fun x => (1 : ℂ) ⊗ₜ rotFundamentalSolution (sJSpin n) (x - Y) * cDiracJ g x) = 0 := by
  have h := complexifyFlux_sub_cInt_of
    (Φ := fun u v => cubeChainRotFluxMul (sJSpin n) D.boundary u v) (P := rotDirac (sJSpin n))
    (cubeChainRotFluxMul_smul_left _ _) (D.rotCP_outer _ hU hK hY hg.re)
    (D.rotCP_outer _ hU hK hY hg.im)
  rw [map_zero] at h
  exact h.trans (cplx_eq_zero_iff.2 ⟨rfl, rfl⟩)

/-! ### Integrability of the kernels -/

private theorem integrableOn_carrier_kernel_mul (hK : D.carrier ⊆ U) {Y : 𝔼} {f : 𝔼 → ℛ}
    (hf : ContinuousOn (fun x => 𝔈 (f x)) U) :
    IntegrableOn (fun x => 𝔈 (fundamentalSolution (n + 1 + n + 1) (x - Y) * f x)) D.carrier :=
  integrableOn_fundamentalSolution_sub_mul (x := Y) D.isCompact_carrier (hf.mono hK)

private theorem integrableOn_carrier_kernelJ_mul (hU : IsOpen U) (hK : D.carrier ⊆ U) {Y : 𝔼}
    {f : 𝔼 → ℛ} (hf : CliffordContDiffOn 1 f U) :
    IntegrableOn
      (fun x => 𝔈 (rotFundamentalSolution (sJSpin n) (x - Y) * rotDirac (sJSpin n) f x))
      D.carrier := by
  refine ((spinAdCoord (sJSpin n)).toContinuousLinearMap.integrable_comp
    (D.integrableOn_carrier_kernel_mul (Y := Y) hK (continuousOn_coord_smoothDirac hU
      (cliffordContDiffOn_spinAd (star (sJSpin n)) hf)))).congr (Eventually.of_forall fun x => ?_)
  simp only [ContinuousLinearEquiv.coe_coe, spinAdCoord_apply, spinAd_mul]
  rfl

private theorem cInt_carrier_kernel_vol (hU : IsOpen U) (hK : D.carrier ⊆ U) {Y : 𝔼}
    {g : 𝔼 → 𝔸} (hg : PartsContDiffOn g U) :
    CInt (volume.restrict D.carrier)
      (fun x => (1 : ℂ) ⊗ₜ fundamentalSolution _ (x - Y) * cDirac g x) :=
  (cInt_cplx_of (D.integrableOn_carrier_kernel_mul hK (continuousOn_coord_smoothDirac hU hg.re))
    (D.integrableOn_carrier_kernel_mul hK (continuousOn_coord_smoothDirac hU hg.im))).congr
      fun x => by rw [one_tmul_mul_eq_cplx, cDirac, complexifyRe_cplx, complexifyIm_cplx]

private theorem cInt_carrier_kernelJ_vol (hU : IsOpen U) (hK : D.carrier ⊆ U) {Y : 𝔼}
    {g : 𝔼 → 𝔸} (hg : PartsContDiffOn g U) :
    CInt (volume.restrict D.carrier)
      (fun x => (1 : ℂ) ⊗ₜ rotFundamentalSolution (sJSpin n) (x - Y) * cDiracJ g x) :=
  (cInt_cplx_of (D.integrableOn_carrier_kernelJ_mul hU hK hg.re)
    (D.integrableOn_carrier_kernelJ_mul hU hK hg.im)).congr
      fun x => by rw [one_tmul_mul_eq_cplx, cDiracJ, complexifyRe_cplx, complexifyIm_cplx]

/-! ### The Hermitean Cauchy–Pompeiu formula and the Hermitean Cauchy integral formula -/

private theorem hermCauchyPompeiu_core (hU : IsOpen U) (hK : D.carrier ⊆ U) {Y : 𝔼}
    {g₁ g₂ : 𝔼 → 𝔸} (hg₁ : PartsContDiffOn g₁ U) (hg₂ : PartsContDiffOn g₂ U) {c : ℂ}
    (hc : ∀ {g : 𝔼 → 𝔸}, PartsContDiffOn g U →
      cubeChainCFlux D.boundary (fun y => (1 : ℂ) ⊗ₜ fundamentalSolution _ (y - Y)) g -
        cInt (volume.restrict D.carrier)
          (fun x => (1 : ℂ) ⊗ₜ fundamentalSolution _ (x - Y) * cDirac g x) = c • g Y ∧
      cubeChainCFluxJ D.boundary
          (fun y => (1 : ℂ) ⊗ₜ rotFundamentalSolution (sJSpin n) (y - Y)) g -
        cInt (volume.restrict D.carrier)
          (fun x => (1 : ℂ) ⊗ₜ rotFundamentalSolution (sJSpin n) (x - Y) * cDiracJ g x) =
            c • g Y) :
    cubeChainMatrixCauchy D.boundary g₁ g₂ Y -
      (hermConst n • cInt (volume.restrict D.carrier)
          (fun x => (circMul (hermKernel (x - Y), hermKernelDagger (x - Y))
            (hDiracZ g₁ x + hDiracZDagger g₂ x, hDiracZDagger g₁ x + hDiracZ g₂ x)).1),
        hermConst n • cInt (volume.restrict D.carrier)
          (fun x => (circMul (hermKernel (x - Y), hermKernelDagger (x - Y))
            (hDiracZ g₁ x + hDiracZDagger g₂ x, hDiracZDagger g₁ x + hDiracZ g₂ x)).2)) =
      (hermConst n • c • g₁ Y, hermConst n • c • g₂ Y) := by
  obtain ⟨h₁, h₃⟩ := hc hg₁
  obtain ⟨h₂, h₄⟩ := hc hg₂
  have vA₁ := D.cInt_carrier_kernel_vol (Y := Y) hU hK hg₁
  have vA₂ := D.cInt_carrier_kernel_vol (Y := Y) hU hK hg₂
  have vB₁ := D.cInt_carrier_kernelJ_vol (Y := Y) hU hK hg₁
  have vB₂ := D.cInt_carrier_kernelJ_vol (Y := Y) hU hK hg₂
  simp only [cubeChainMatrixCauchy_eq, hermVolIntegrand_eq, Prod.mk_sub_mk, Prod.mk.injEq]
  rw [cInt_smul _ ((vA₁.sub vA₂).add (vB₁.add vB₂)), cInt_add (vA₁.sub vA₂) (vB₁.add vB₂),
    cInt_sub vA₁ vA₂, cInt_add vB₁ vB₂, cInt_smul _ ((vA₁.sub vA₂).neg.add (vB₁.add vB₂)),
    cInt_add (vA₁.sub vA₂).neg (vB₁.add vB₂), cInt_neg, cInt_sub vA₁ vA₂, cInt_add vB₁ vB₂]
  constructor
  · linear_combination (norm := module) (hermConst n / 2) • h₁ - (hermConst n / 2) • h₂ +
      (hermConst n / 2) • h₃ + (hermConst n / 2) • h₄
  · linear_combination (norm := module) -(hermConst n / 2) • h₁ + (hermConst n / 2) • h₂ +
      (hermConst n / 2) • h₃ + (hermConst n / 2) • h₄

/-- **[BDKDeSPS09, Theorem 4.3] (Hermitean Cauchy–Pompeiu formula) on a piecewise-smooth
domain**: for `g₁`, `g₂` of class `C¹` on an open `U ⊇ Ω` and `Y` interior to `Ω`, off the faces of
`∂Ω`, `∫_{∂Ω} 𝓔(Z − V) dΣ G₁₂(X) − ∫_Ω 𝓔(Z − V)[D_{(Z,Z†)} G₁₂(X)] dW(Z, Z†) =
(−1)^{n(n+1)/2}(2i)ⁿ G₁₂(Y)`, on first rows. -/
theorem hermCauchyPompeiu_inner (hU : IsOpen U) (hK : D.carrier ⊆ U) {Y : 𝔼}
    (hY : Y ∈ interior D.carrier)
    (hYb : ∀ τ ∈ D.boundary.support, Y ∉ τ.1 '' cubeSet (n + 1 + n)) {g₁ g₂ : 𝔼 → 𝔸}
    (hg₁ : PartsContDiffOn g₁ U) (hg₂ : PartsContDiffOn g₂ U) :
    cubeChainMatrixCauchy D.boundary g₁ g₂ Y -
      (hermConst n • cInt (volume.restrict D.carrier)
          (fun x => (circMul (hermKernel (x - Y), hermKernelDagger (x - Y))
            (hDiracZ g₁ x + hDiracZDagger g₂ x, hDiracZDagger g₁ x + hDiracZ g₂ x)).1),
        hermConst n • cInt (volume.restrict D.carrier)
          (fun x => (circMul (hermKernel (x - Y), hermKernelDagger (x - Y))
            (hDiracZ g₁ x + hDiracZDagger g₂ x, hDiracZDagger g₁ x + hDiracZ g₂ x)).2)) =
      (hermConst n • g₁ Y, hermConst n • g₂ Y) := by
  have h := D.hermCauchyPompeiu_core hU hK hg₁ hg₂ (c := 1) fun hg =>
    ⟨(D.cFlux_fundamentalSolution_sub_inner hU hK hY hYb hg).trans (one_smul ℂ _).symm,
      (D.cFluxJ_rotFundamentalSolution_sub_inner hU hK hY hYb hg).trans (one_smul ℂ _).symm⟩
  simpa only [one_smul] using h

/-- **[BDKDeSPS09, Theorem 4.3] outside a piecewise-smooth domain**: for `Y ∉ Ω` the same
difference is `O`. -/
theorem hermCauchyPompeiu_outer (hU : IsOpen U) (hK : D.carrier ⊆ U) {Y : 𝔼}
    (hY : Y ∉ D.carrier) {g₁ g₂ : 𝔼 → 𝔸} (hg₁ : PartsContDiffOn g₁ U)
    (hg₂ : PartsContDiffOn g₂ U) :
    cubeChainMatrixCauchy D.boundary g₁ g₂ Y -
      (hermConst n • cInt (volume.restrict D.carrier)
          (fun x => (circMul (hermKernel (x - Y), hermKernelDagger (x - Y))
            (hDiracZ g₁ x + hDiracZDagger g₂ x, hDiracZDagger g₁ x + hDiracZ g₂ x)).1),
        hermConst n • cInt (volume.restrict D.carrier)
          (fun x => (circMul (hermKernel (x - Y), hermKernelDagger (x - Y))
            (hDiracZ g₁ x + hDiracZDagger g₂ x, hDiracZDagger g₁ x + hDiracZ g₂ x)).2)) = 0 := by
  have h := D.hermCauchyPompeiu_core hU hK hg₁ hg₂ (c := 0) fun hg =>
    ⟨(D.cFlux_fundamentalSolution_sub_outer hU hK hY hg).trans (zero_smul ℂ _).symm,
      (D.cFluxJ_rotFundamentalSolution_sub_outer hU hK hY hg).trans (zero_smul ℂ _).symm⟩
  simpa only [zero_smul, smul_zero, Prod.mk_zero_zero] using h

private theorem hermVolume_eq_zero {g₁ g₂ : 𝔼 → 𝔸} {Y : 𝔼}
    (hmon : ∀ x ∈ interior D.carrier, IsHMonogenicAt g₁ g₂ x) :
    (hermConst n • cInt (volume.restrict D.carrier)
          (fun x => (circMul (hermKernel (x - Y), hermKernelDagger (x - Y))
            (hDiracZ g₁ x + hDiracZDagger g₂ x, hDiracZDagger g₁ x + hDiracZ g₂ x)).1),
        hermConst n • cInt (volume.restrict D.carrier)
          (fun x => (circMul (hermKernel (x - Y), hermKernelDagger (x - Y))
            (hDiracZ g₁ x + hDiracZDagger g₂ x, hDiracZDagger g₁ x + hDiracZ g₂ x)).2)) = 0 := by
  rw [D.cInt_eq_zero_of_interior fun x hx => by rw [(hmon x hx).1, (hmon x hx).2]; simp [circMul],
    D.cInt_eq_zero_of_interior fun x hx => by rw [(hmon x hx).1, (hmon x hx).2]; simp [circMul],
    smul_zero, Prod.mk_zero_zero]

/-- **[BDKDeSPS09, Theorem 4.4] (Hermitean Cauchy integral formula) on a piecewise-smooth
domain**: for `G₁₂` h-monogenic in the interior of `Ω` and of class `C¹` on an open `U ⊇ Ω`,
`∫_{∂Ω} 𝓔(Z − V) dΣ G₁₂ = (−1)^{n(n+1)/2}(2i)ⁿ G₁₂(Y)` for `Y` interior to `Ω`, off the faces of
`∂Ω`. -/
theorem matrixCauchy_eq_of_isHMonogenicAt (hU : IsOpen U) (hK : D.carrier ⊆ U) {Y : 𝔼}
    (hY : Y ∈ interior D.carrier)
    (hYb : ∀ τ ∈ D.boundary.support, Y ∉ τ.1 '' cubeSet (n + 1 + n)) {g₁ g₂ : 𝔼 → 𝔸}
    (hg₁ : PartsContDiffOn g₁ U) (hg₂ : PartsContDiffOn g₂ U)
    (hmon : ∀ x ∈ interior D.carrier, IsHMonogenicAt g₁ g₂ x) :
    cubeChainMatrixCauchy D.boundary g₁ g₂ Y = (hermConst n • g₁ Y, hermConst n • g₂ Y) := by
  have h := D.hermCauchyPompeiu_inner hU hK hY hYb hg₁ hg₂
  rwa [D.hermVolume_eq_zero hmon, sub_zero] at h

/-- **[BDKDeSPS09, Theorem 4.4] outside a piecewise-smooth domain**: for `G₁₂` h-monogenic in the
interior of `Ω` and `Y ∉ Ω`, `∫_{∂Ω} 𝓔(Z − V) dΣ G₁₂ = O`. -/
theorem matrixCauchy_eq_zero_of_isHMonogenicAt (hU : IsOpen U) (hK : D.carrier ⊆ U) {Y : 𝔼}
    (hY : Y ∉ D.carrier) {g₁ g₂ : 𝔼 → 𝔸} (hg₁ : PartsContDiffOn g₁ U)
    (hg₂ : PartsContDiffOn g₂ U) (hmon : ∀ x ∈ interior D.carrier, IsHMonogenicAt g₁ g₂ x) :
    cubeChainMatrixCauchy D.boundary g₁ g₂ Y = 0 := by
  have h := D.hermCauchyPompeiu_outer hU hK hY hg₁ hg₂
  rwa [D.hermVolume_eq_zero hmon, sub_zero] at h

/-- **[BDKDeSPS09, Theorem 4.5, (4.11)] (Hermitean Cauchy integral formula II) on a
piecewise-smooth domain**: for `g` h-monogenic in the interior of `Ω` (`∂_X g = 0 = ∂_{X|} g`) and
of class `C¹` on an open `U ⊇ Ω`, `∫_{∂Ω} 𝓔(Z − V) dΣ G₀ = (−1)^{n(n+1)/2}(2i)ⁿ G₀(Y)` for `Y`
interior to `Ω`, off the faces of `∂Ω`, `G₀ = diag(g, g)`, on first rows; Theorem 4.4 for
`G₁₂ = (g, 0)`. -/
theorem matrixCauchy_eq_of_hMonogenic (hU : IsOpen U) (hK : D.carrier ⊆ U) {Y : 𝔼}
    (hY : Y ∈ interior D.carrier)
    (hYb : ∀ τ ∈ D.boundary.support, Y ∉ τ.1 '' cubeSet (n + 1 + n)) {g : 𝔼 → 𝔸}
    (hg : PartsContDiffOn g U)
    (hmon : ∀ x ∈ interior D.carrier, cDirac g x = 0 ∧ cDiracJ g x = 0) :
    cubeChainMatrixCauchy D.boundary g 0 Y = (hermConst n • g Y, 0) := by
  have h := D.matrixCauchy_eq_of_isHMonogenicAt (g₂ := 0) hU hK hY hYb hg
    (partsContDiffOn_const 0) fun x hx => by
      simp only [IsHMonogenicAt, hDiracZ, hDiracZDagger, cDirac_zero, cDiracJ_zero,
        (hmon x hx).1, (hmon x hx).2, smul_zero, sub_zero, add_zero, and_self]
  simpa only [Pi.zero_apply, smul_zero] using h

/-- **[BDKDeSPS09, Theorem 4.5, (4.11)] outside a piecewise-smooth domain**: for `g` h-monogenic
in the interior of `Ω` and `Y ∉ Ω`, `∫_{∂Ω} 𝓔(Z − V) dΣ G₀ = O`. -/
theorem matrixCauchy_eq_zero_of_hMonogenic (hU : IsOpen U) (hK : D.carrier ⊆ U) {Y : 𝔼}
    (hY : Y ∉ D.carrier) {g : 𝔼 → 𝔸} (hg : PartsContDiffOn g U)
    (hmon : ∀ x ∈ interior D.carrier, cDirac g x = 0 ∧ cDiracJ g x = 0) :
    cubeChainMatrixCauchy D.boundary g 0 Y = 0 :=
  D.matrixCauchy_eq_zero_of_isHMonogenicAt (g₂ := 0) hU hK hY hg (partsContDiffOn_const 0)
    fun x hx => by
      simp only [IsHMonogenicAt, hDiracZ, hDiracZDagger, cDirac_zero, cDiracJ_zero,
        (hmon x hx).1, (hmon x hx).2, smul_zero, sub_zero, add_zero, and_self]

end ClassicalAnalysis.PiecewiseSmoothDomain
