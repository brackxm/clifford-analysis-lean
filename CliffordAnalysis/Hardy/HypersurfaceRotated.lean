/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hardy.HypersurfaceNormalExtension
public import CliffordAnalysis.Transform.SpinHRepresentation
public import ClassicalAnalysis.Operator.CirculantHilbertInvolution

/-!
# The Cauchy integral and Hilbert transform rotated by a spin element

[BDKDeS08, §3]. For `s ∈ Spin(m)` the automorphism `a ↦ s a s̄` of `ℝ_{0,m}` (`spinAd`) rotates
the vectors by the orthogonal map `x ↦ s x s̄`; it turns the Dirac operator into the rotated Dirac
operator `∂_s = s ∂ s̄ (·) s s̄` (`rotDirac`), the fundamental solution into `E_s = s E s̄`
(`rotFundamentalSolution`) and the normal into `ν_s = s ν s̄` (`rotNormal`). For the spin element
`s_J` of a complex structure `J`, `s_J a s̄_J = 𝒥[a]`, these are the twisted Dirac operator `∂_{X|}`,
the kernel `E|` and the twisted normal `ν|` of Hermitean Clifford analysis.

* the **rotated Cauchy integral** `C_s[u](x) = ∫_{∂Ω} E_s(ζ − x) ν_s(ζ) u(ζ) dS(ζ)`
  (`rotCauchy`) is `s C[s̄ u s] s̄` (`rotCauchy_eq`); it is `∂_s`-monogenic off `∂Ω`
  (`smoothMonogenicOnNhd_rotCauchy`), vanishes at infinity (`tendsto_rotCauchy_cocompact`), and
  reproduces `∂_s`-monogenic functions in `Ω⁺` (`rotCauchy_of_mem_domainInner`,
  `rotCauchy_of_mem_domainOuter`);
* the **rotated Hilbert transform** `H_s[u] = s H[s̄ u s] s̄` (`rotHilbert`) is the principal value
  `2 lim ∫_{|ζ − ξ| > ε} E_s(ζ − ξ) ν_s(ζ) u(ζ) dS(ζ)` (`tendsto_two_smul_rotCauchyTrunc`), and the
  **Plemelj–Sokhotzki formulae** `C_s[u] → ±½ u + ½ H_s[u]` hold, for `ν`-Hölder densities
  (`tendsto_rotCauchy_domainInner_of_holderOnWith`, `tendsto_rotCauchy_domainOuter_of_holderOnWith`;
  the Lipschitz statements their case `ν = 1`);
* on `L²(∂Ω)`: `s (·) s̄` is a unitary `spinAdL2` and `H_s = s H s̄ (·) s s̄` with `ν_s` gives the
  Hilbert involution `rotHilbertData` (bounded, `H_s² = 1`, `H_s* = ν_s H_s ν_s`), agreeing with the
  principal value on Lipschitz densities (`rotHilbertData_H_boundaryL2`), with the boundary values
  `C_s^±[f] = ±½ f + ½ H_s f` of the `L²` Cauchy integral (`hasInnerBoundaryValue_rotCauchyL2`,
  `hasOuterBoundaryValue_rotCauchyL2`); the boundary values of the Hardy space `H₂(Ω⁺)` of
  `∂_s`-monogenic functions (`rotHardyDomainInner`) are exactly the `+1` eigenspace of `H_s`
  (`setOf_hasInnerBoundaryValue_rotHardyDomainInner`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set

namespace CliffordAnalysis

open ClassicalAnalysis

variable {n : ℕ}

local notation "𝔸" => EuclideanCliffordAlgebra (n + 1)
local notation "𝔈" => euclideanCliffordCoordinateEquiv (n + 1)
local notation "κ" => cliffordEuclideanCoord (n + 1)
local notation "𝔢" => euclideanSpaceEquiv (n + 1)
local notation "𝕊" => spinGroup (euclideanQuadraticForm (n + 1))

/-! ## The automorphism `a ↦ s a s̄` -/

section SpinAd

/-- **`a ↦ s a s̄`** for `s ∈ Spin(m)`, a real-linear automorphism of `ℝ_{0,m}`. -/
def spinAd (s : 𝕊) : 𝔸 →ₗ[ℝ] 𝔸 where
  toFun a := (s : 𝔸) * a * star (s : 𝔸)
  map_add' a b := by rw [mul_add, add_mul]
  map_smul' c a := by rw [mul_smul_comm, smul_mul_assoc, RingHom.id_apply]

theorem spinAd_apply (s : 𝕊) (a : 𝔸) : spinAd s a = (s : 𝔸) * a * star (s : 𝔸) := rfl

theorem spinAd_mul (s : 𝕊) (a b : 𝔸) : spinAd s (a * b) = spinAd s a * spinAd s b := by
  simp only [spinAd_apply]
  calc (s : 𝔸) * (a * b) * star (s : 𝔸) = (s : 𝔸) * a * (star (s : 𝔸) * s) * b * star (s : 𝔸) := by
        rw [spinGroup.star_mul_self_of_mem s.2, mul_one]; simp only [mul_assoc]
    _ = _ := by simp only [mul_assoc]

theorem spinAd_one (s : 𝕊) : spinAd s 1 = 1 := by
  rw [spinAd_apply, mul_one, spinGroup.mul_star_self_of_mem s.2]

theorem spinAd_star_spinAd (s : 𝕊) (a : 𝔸) : spinAd (star s) (spinAd s a) = a := by
  simp only [spinAd_apply, spinGroup.coe_star, star_star]
  calc star (s : 𝔸) * (s * a * star (s : 𝔸)) * s = (star (s : 𝔸) * s) * a * (star (s : 𝔸) * s) := by
        simp only [mul_assoc]
    _ = a := by rw [spinGroup.star_mul_self_of_mem s.2, one_mul, mul_one]

theorem spinAd_spinAd_star (s : 𝕊) (a : 𝔸) : spinAd s (spinAd (star s) a) = a := by
  have := spinAd_star_spinAd (star s) a
  rwa [star_star] at this

/-- `s (·) s̄` in the coordinates `𝔈`, a continuous linear equivalence. -/
def spinAdCoord (s : 𝕊) : EuclideanCliffordCoordinates (n + 1) ≃L[ℝ] EuclideanCliffordCoordinates (n + 1) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v => 𝔈 (spinAd s ((𝔈).symm v))
      invFun := fun v => 𝔈 (spinAd (star s) ((𝔈).symm v))
      map_add' := fun v w => by simp
      map_smul' := fun c v => by simp
      left_inv := fun v => by simp [spinAd_star_spinAd]
      right_inv := fun v => by simp [spinAd_spinAd_star] }

theorem spinAdCoord_apply (s : 𝕊) (a : 𝔸) : spinAdCoord s (𝔈 a) = 𝔈 (spinAd s a) := by
  simp [spinAdCoord]

/-- `s (·) s̄` in the Euclidean coordinates `κ` is the isometry `spinConjIsometry`. -/
theorem spinConjIsometry_eq (s : 𝕊) (a : 𝔸) : spinConjIsometry s (κ a) = κ (spinAd s a) :=
  spinConjIsometry_cliffordEuclideanCoord s a

end SpinAd

/-! ## Rotated kernels and the rotated Cauchy integral -/

section RotCauchy

/-- **The rotated fundamental solution** `E_s(x) = s E(x) s̄`. -/
def rotFundamentalSolution (s : 𝕊) (x : EuclideanPoint (n + 1)) : 𝔸 :=
  spinAd s (fundamentalSolution (n + 1) x)

/-- **The rotated normal** `ν_s(ζ) = s ν(ζ) s̄`. -/
def rotNormal (D : SmoothDomain (n + 1)) (s : 𝕊) (ζ : EuclideanSpace ℝ (Fin (n + 1))) : 𝔸 := spinAd s (cliffordNormal D ζ)

/-- **The rotated Cauchy integral** `C_s[u](x) = ∫_{∂Ω} E_s(ζ − x) ν_s(ζ) u(ζ) dS(ζ)`. -/
def rotCauchy (D : SmoothDomain (n + 1)) (s : 𝕊) (u : EuclideanSpace ℝ (Fin (n + 1)) → 𝔸) (x : EuclideanPoint (n + 1)) : 𝔸 :=
  (𝔈).symm (∫ ζ, 𝔈 (rotFundamentalSolution s (𝔢 ζ - x) * rotNormal D s ζ * u ζ) ∂D.surfaceMeasure)

/-- **The truncated rotated Cauchy integral** over `|ζ − x| > ε`. -/
def rotCauchyTrunc (D : SmoothDomain (n + 1)) (s : 𝕊) (u : EuclideanSpace ℝ (Fin (n + 1)) → 𝔸) (x : EuclideanSpace ℝ (Fin (n + 1)))
    (ε : ℝ) : 𝔸 :=
  (𝔈).symm (∫ ζ in {ζ | ε < ‖ζ - x‖},
    𝔈 (rotFundamentalSolution s (𝔢 ζ - 𝔢 x) * rotNormal D s ζ * u ζ) ∂D.surfaceMeasure)

/-- **The rotated Hilbert transform** `H_s[u] = s H[s̄ u s] s̄`. -/
def rotHilbert (D : SmoothDomain (n + 1)) (s : 𝕊) (u : EuclideanSpace ℝ (Fin (n + 1)) → 𝔸) (ξ : EuclideanSpace ℝ (Fin (n + 1))) : 𝔸 :=
  spinAd s (hypersurfaceHilbert D (fun ζ => spinAd (star s) (u ζ)) ξ)

/-- **The rotated Dirac operator** `∂_s f = s ∂[s̄ f s] s̄`. -/
def rotDirac (s : 𝕊) (f : EuclideanPoint (n + 1) → 𝔸) (x : EuclideanPoint (n + 1)) : 𝔸 :=
  spinAd s (smoothDirac (fun y => spinAd (star s) (f y)) x)

theorem rotKernel_eq {D : SmoothDomain (n + 1)} (s : 𝕊) (x : EuclideanPoint (n + 1)) (ζ : EuclideanSpace ℝ (Fin (n + 1))) (a : 𝔸) :
    rotFundamentalSolution s x * rotNormal D s ζ * a =
      spinAd s (fundamentalSolution (n + 1) x * cliffordNormal D ζ * spinAd (star s) a) := by
  rw [rotFundamentalSolution, rotNormal, spinAd_mul, spinAd_mul, spinAd_spinAd_star]

/-- **`C_s[u] = s C[s̄ u s] s̄`**. -/
theorem rotCauchy_eq {D : SmoothDomain (n + 1)} (s : 𝕊) (u : EuclideanSpace ℝ (Fin (n + 1)) → 𝔸) (x : EuclideanPoint (n + 1)) :
    rotCauchy D s u x = spinAd s (hypersurfaceCauchy D (fun ζ => spinAd (star s) (u ζ)) x) := by
  rw [rotCauchy, hypersurfaceCauchy]
  simp_rw [rotKernel_eq, ← spinAdCoord_apply]
  rw [(spinAdCoord s).integral_comp_comm]
  simp [spinAdCoord]

private theorem rotCauchyTrunc_eq {D : SmoothDomain (n + 1)} (s : 𝕊) (u : EuclideanSpace ℝ (Fin (n + 1)) → 𝔸) (x : EuclideanSpace ℝ (Fin (n + 1)))
    (ε : ℝ) : rotCauchyTrunc D s u x ε =
      spinAd s (hypersurfaceCauchyTrunc D (fun ζ => spinAd (star s) (u ζ)) x ε) := by
  rw [rotCauchyTrunc, hypersurfaceCauchyTrunc]
  simp_rw [rotKernel_eq, ← spinAdCoord_apply]
  rw [(spinAdCoord s).integral_comp_comm]
  simp [spinAdCoord]

/-- `𝔈 ∘ s̄ u s` is Lipschitz when `𝔈 ∘ u` is. -/
theorem lipschitzOnWith_spinAd (s : 𝕊) {L : NNReal} {u : EuclideanSpace ℝ (Fin (n + 1)) → 𝔸}
    {S : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hu : LipschitzOnWith L (fun ζ => 𝔈 (u ζ)) S) :
    LipschitzOnWith (‖(spinAdCoord s).toContinuousLinearMap‖₊ * L)
      (fun ζ => 𝔈 (spinAd s (u ζ))) S := by
  have := (spinAdCoord s).toContinuousLinearMap.lipschitzWith.comp_lipschitzOnWith hu
  simpa [Function.comp_def, spinAdCoord_apply] using this

/-- **The rotated principal value**: `2 ∫_{|ζ − ξ| > ε} E_s(ζ − ξ) ν_s(ζ) u(ζ) dS(ζ) → H_s[u](ξ)`. -/
theorem tendsto_two_smul_rotCauchyTrunc {D : SmoothDomain (n + 1)} (s : 𝕊) (hn : 2 ≤ n + 1) {L : NNReal}
    {u : EuclideanSpace ℝ (Fin (n + 1)) → 𝔸} (hu : LipschitzOnWith L (fun ζ => 𝔈 (u ζ)) D.boundary)
    {ξ : EuclideanSpace ℝ (Fin (n + 1))} (hξ : ξ ∈ D.boundary) :
    Tendsto (fun ε => (2 : ℝ) • 𝔈 (rotCauchyTrunc D s u ξ ε)) (𝓝[>] 0)
      (𝓝 (𝔈 (rotHilbert D s u ξ))) := by
  have h := ((spinAdCoord s).continuous.tendsto _).comp
    (tendsto_two_smul_hypersurfaceCauchyTrunc D hn (lipschitzOnWith_spinAd (star s) hu) hξ)
  refine (h.congr fun ε => ?_).trans (by rw [rotHilbert, spinAdCoord_apply])
  simp only [Function.comp_apply, map_smul, spinAdCoord_apply, rotCauchyTrunc_eq]

/-- `𝔈 ∘ s̄ u s` is `ν`-Hölder when `𝔈 ∘ u` is. -/
theorem holderOnWith_spinAd (s : 𝕊) {L ν : NNReal} {u : EuclideanSpace ℝ (Fin (n + 1)) → 𝔸}
    {S : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hu : HolderOnWith L ν (fun ζ => 𝔈 (u ζ)) S) :
    HolderOnWith (‖(spinAdCoord s).toContinuousLinearMap‖₊ * L ^ (1 : ℝ)) ν
      (fun ζ => 𝔈 (spinAd s (u ζ))) S := by
  have := (holderWith_one.2 (spinAdCoord s).toContinuousLinearMap.lipschitzWith).comp_holderOnWith hu
  simpa [Function.comp_def, spinAdCoord_apply] using this

/-- **The Plemelj–Sokhotzki formula from inside** (3.3) for a `ν`-Hölder density, `0 < ν ≤ 1`:
`C_s[u](x) → ½u(ξ) + ½H_s[u](ξ)`. -/
theorem tendsto_rotCauchy_domainInner_of_holderOnWith {D : SmoothDomain (n + 1)} (s : 𝕊)
    (hn : 2 ≤ n + 1) {L ν : NNReal} (hν : 0 < ν) (hν1 : ν ≤ 1)
    {u : EuclideanSpace ℝ (Fin (n + 1)) → 𝔸} (hu : HolderOnWith L ν (fun ζ => 𝔈 (u ζ)) D.boundary)
    {ξ : EuclideanSpace ℝ (Fin (n + 1))} (hξ : ξ ∈ D.boundary) :
    Tendsto (cliffordCoordinates (rotCauchy D s u)) (𝓝[domainInner D] (𝔢 ξ))
      (𝓝 (𝔈 ((2 : ℝ)⁻¹ • u ξ + (2 : ℝ)⁻¹ • rotHilbert D s u ξ))) := by
  have h := ((spinAdCoord s).continuous.tendsto _).comp
    (tendsto_hypersurfaceCauchy_domainInner_of_holderOnWith D hn hν hν1
      (holderOnWith_spinAd (star s) hu) hξ)
  convert h using 1
  · funext x
    simp [cliffordCoordinates_apply, rotCauchy_eq, spinAdCoord_apply]
  · simp only [spinAdCoord_apply, map_add, map_smul, spinAd_spinAd_star, rotHilbert]

/-- **The Plemelj–Sokhotzki formula from inside** (3.3): `C_s[u](x) → ½u(ξ) + ½H_s[u](ξ)`
(the case `ν = 1` of `tendsto_rotCauchy_domainInner_of_holderOnWith`). -/
theorem tendsto_rotCauchy_domainInner {D : SmoothDomain (n + 1)} (s : 𝕊) (hn : 2 ≤ n + 1) {L : NNReal}
    {u : EuclideanSpace ℝ (Fin (n + 1)) → 𝔸} (hu : LipschitzOnWith L (fun ζ => 𝔈 (u ζ)) D.boundary)
    {ξ : EuclideanSpace ℝ (Fin (n + 1))} (hξ : ξ ∈ D.boundary) :
    Tendsto (cliffordCoordinates (rotCauchy D s u)) (𝓝[domainInner D] (𝔢 ξ))
      (𝓝 (𝔈 ((2 : ℝ)⁻¹ • u ξ + (2 : ℝ)⁻¹ • rotHilbert D s u ξ))) :=
  tendsto_rotCauchy_domainInner_of_holderOnWith s hn one_pos le_rfl (holderOnWith_one.2 hu) hξ

/-- **The Plemelj–Sokhotzki formula from outside** (3.3) for a `ν`-Hölder density, `0 < ν ≤ 1`:
`C_s[u](x) → −½u(ξ) + ½H_s[u](ξ)`. -/
theorem tendsto_rotCauchy_domainOuter_of_holderOnWith {D : SmoothDomain (n + 1)} (s : 𝕊)
    (hn : 2 ≤ n + 1) {L ν : NNReal} (hν : 0 < ν) (hν1 : ν ≤ 1)
    {u : EuclideanSpace ℝ (Fin (n + 1)) → 𝔸} (hu : HolderOnWith L ν (fun ζ => 𝔈 (u ζ)) D.boundary)
    {ξ : EuclideanSpace ℝ (Fin (n + 1))} (hξ : ξ ∈ D.boundary) :
    Tendsto (cliffordCoordinates (rotCauchy D s u)) (𝓝[domainOuter D] (𝔢 ξ))
      (𝓝 (𝔈 (-((2 : ℝ)⁻¹ • u ξ) + (2 : ℝ)⁻¹ • rotHilbert D s u ξ))) := by
  have h := ((spinAdCoord s).continuous.tendsto _).comp
    (tendsto_hypersurfaceCauchy_domainOuter_of_holderOnWith D hn hν hν1
      (holderOnWith_spinAd (star s) hu) hξ)
  convert h using 1
  · funext x
    simp [cliffordCoordinates_apply, rotCauchy_eq, spinAdCoord_apply]
  · simp only [spinAdCoord_apply, map_add, map_neg, map_smul, spinAd_spinAd_star, rotHilbert]

/-- **The Plemelj–Sokhotzki formula from outside** (3.3): `C_s[u](x) → −½u(ξ) + ½H_s[u](ξ)`
(the case `ν = 1` of `tendsto_rotCauchy_domainOuter_of_holderOnWith`). -/
theorem tendsto_rotCauchy_domainOuter {D : SmoothDomain (n + 1)} (s : 𝕊) (hn : 2 ≤ n + 1) {L : NNReal}
    {u : EuclideanSpace ℝ (Fin (n + 1)) → 𝔸} (hu : LipschitzOnWith L (fun ζ => 𝔈 (u ζ)) D.boundary)
    {ξ : EuclideanSpace ℝ (Fin (n + 1))} (hξ : ξ ∈ D.boundary) :
    Tendsto (cliffordCoordinates (rotCauchy D s u)) (𝓝[domainOuter D] (𝔢 ξ))
      (𝓝 (𝔈 (-((2 : ℝ)⁻¹ • u ξ) + (2 : ℝ)⁻¹ • rotHilbert D s u ξ))) :=
  tendsto_rotCauchy_domainOuter_of_holderOnWith s hn one_pos le_rfl (holderOnWith_one.2 hu) hξ

/-- **The rotated Cauchy formula**: `C_s[f|∂Ω] = f` in `Ω⁺` for `f` of class `C¹` near
`closure Ω⁺` and `∂_s`-monogenic in `Ω⁺` (that is, `s̄ f s` monogenic). -/
theorem rotCauchy_of_mem_domainInner {D : SmoothDomain (n + 1)} (s : 𝕊) {x : EuclideanPoint (n + 1)} (hx : x ∈ domainInner D)
    {f : EuclideanPoint (n + 1) → 𝔸} {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U)
    (hsub : closure (domainInner D) ⊆ U)
    (hf : CliffordContDiffOn 1 (fun y => spinAd (star s) (f y)) U)
    (hD : EqOn (rotDirac s f) 0 (domainInner D)) :
    rotCauchy D s (fun ζ => f (𝔢 ζ)) x = f x := by
  have hD' : EqOn (smoothDirac fun y => spinAd (star s) (f y)) 0 (domainInner D) := fun y hy => by
    have := congrArg (spinAd (star s)) (hD hy)
    rwa [rotDirac, spinAd_star_spinAd, Pi.zero_apply, map_zero] at this
  rw [rotCauchy_eq, hypersurfaceCauchy_of_mem_domainInner D hx hU hsub hf hD', spinAd_spinAd_star]

/-- `C_s[f|∂Ω] = 0` in `Ω⁻` for `f` of class `C¹` near `closure Ω⁺`, `∂_s`-monogenic in `Ω⁺`. -/
theorem rotCauchy_of_mem_domainOuter {D : SmoothDomain (n + 1)} (s : 𝕊) {x : EuclideanPoint (n + 1)} (hx : x ∈ domainOuter D)
    {f : EuclideanPoint (n + 1) → 𝔸} {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U)
    (hsub : closure (domainInner D) ⊆ U)
    (hf : CliffordContDiffOn 1 (fun y => spinAd (star s) (f y)) U)
    (hD : EqOn (rotDirac s f) 0 (domainInner D)) :
    rotCauchy D s (fun ζ => f (𝔢 ζ)) x = 0 := by
  have hD' : EqOn (smoothDirac fun y => spinAd (star s) (f y)) 0 (domainInner D) := fun y hy => by
    have := congrArg (spinAd (star s)) (hD hy)
    rwa [rotDirac, spinAd_star_spinAd, Pi.zero_apply, map_zero] at this
  rw [rotCauchy_eq, hypersurfaceCauchy_of_mem_domainOuter D hx hU hsub hf hD', map_zero]

end RotCauchy

/-! ## `L²(∂Ω)` -/

section RotL2

/-- **`f ↦ s f s̄` on `L²(∂Ω)`**, a linear isometry equivalence. -/
def spinAdL2 (D : SmoothDomain (n + 1)) (s : 𝕊) : HypersurfaceL2 D ≃ₗᵢ[ℝ] HypersurfaceL2 D :=
  lpCompLinearIsometryEquiv (spinConjIsometry s)

theorem spinAdL2_ae_eq {D : SmoothDomain (n + 1)} (s : 𝕊) (f : HypersurfaceL2 D) :
    spinAdL2 D s f =ᵐ[D.surfaceMeasure] fun ζ => κ (spinAd s ((κ).symm (f ζ))) := by
  change lpCompLinearIsometryEquiv (spinConjIsometry s) f =ᵐ[_] _
  filter_upwards [lpCompLinearIsometryEquiv_ae_eq (spinConjIsometry s) f] with ζ h
  rw [h, ← spinConjIsometry_eq, LinearEquiv.apply_symm_apply]

theorem spinAdL2_symm {D : SmoothDomain (n + 1)} (s : 𝕊) : (spinAdL2 D s).symm = spinAdL2 D (star s) := by
  refine LinearIsometryEquiv.ext fun f => ?_
  apply (spinAdL2 D s).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  refine (Lp.ext ?_).symm
  filter_upwards [spinAdL2_ae_eq s (spinAdL2 D (star s) f), spinAdL2_ae_eq (star s) f] with ζ h1 h2
  rw [h1, h2, LinearEquiv.symm_apply_apply, spinAd_spinAd_star, LinearEquiv.apply_symm_apply]

/-- `s [u] s̄ = [s u s̄]` for classes of functions. -/
private theorem spinAdL2_boundaryL2 {D : SmoothDomain (n + 1)} (s : 𝕊) (u : EuclideanSpace ℝ (Fin (n + 1)) → 𝔸) :
    spinAdL2 D s (boundaryL2 D u) = boundaryL2 D fun ζ => spinAd s (u ζ) := by
  by_cases hu : MemLp (fun ζ => κ (u ζ)) 2 D.surfaceMeasure
  · have hu' : MemLp (fun ζ => κ (spinAd s (u ζ))) 2 D.surfaceMeasure := by
      have := (spinConjIsometry s).toContinuousLinearEquiv.toContinuousLinearMap.comp_memLp' hu
      exact this.ae_eq (Eventually.of_forall fun ζ => by simp [spinConjIsometry_eq])
    refine Lp.ext ?_
    filter_upwards [spinAdL2_ae_eq s (boundaryL2 D u), boundaryL2_ae_eq hu, boundaryL2_ae_eq hu']
      with ζ h1 h2 h3
    rw [h1, h2, h3, LinearEquiv.symm_apply_apply]
  · have hu' : ¬ MemLp (fun ζ => κ (spinAd s (u ζ))) 2 D.surfaceMeasure := fun h => by
      have := (spinConjIsometry (star s)).toContinuousLinearEquiv.toContinuousLinearMap.comp_memLp' h
      exact hu (this.ae_eq (Eventually.of_forall fun ζ => by
        simp [spinConjIsometry_eq, spinAd_star_spinAd]))
    simp only [boundaryL2, hu, hu', ↓reduceDIte, map_zero]

/-- **The rotated Hilbert transform on `L²(∂Ω)`** as a Hilbert involution: `H_s = s H[s̄ (·) s] s̄`,
`ν_s = s ν s̄ (·) s s̄` (`H_s² = 1`, `ν_s² = −1`, `ν_s* = −ν_s`, `H_s* = ν_s H_s ν_s`). -/
def rotHilbertData (D : SmoothDomain (n + 1)) (s : 𝕊) (hn : 2 ≤ n + 1) : HilbertInvolutionData (HypersurfaceL2 D) :=
  (hypersurfaceHilbertData D hn).conj (spinAdL2 D s)

private theorem rotHilbertData_H_apply {D : SmoothDomain (n + 1)} (s : 𝕊) (hn : 2 ≤ n + 1) (f : HypersurfaceL2 D) :
    (rotHilbertData D s hn).H f = spinAdL2 D s (hypersurfaceHilbertL2 D hn (spinAdL2 D (star s) f)) := by
  rw [rotHilbertData, HilbertInvolutionData.conj_H_apply, spinAdL2_symm]
  rfl

/-- **On Lipschitz densities `H_s` on `L²(∂Ω)` is the principal value**: `H_s[u] = [H_s u]`. -/
theorem rotHilbertData_H_boundaryL2 {D : SmoothDomain (n + 1)} (s : 𝕊) (hn : 2 ≤ n + 1) {u : EuclideanSpace ℝ (Fin (n + 1)) → 𝔸}
    {L : NNReal} (hu : LipschitzOnWith L (fun ζ => 𝔈 (u ζ)) D.boundary) :
    (rotHilbertData D s hn).H (boundaryL2 D u) = boundaryL2 D (rotHilbert D s u) := by
  rw [rotHilbertData_H_apply, spinAdL2_boundaryL2, hypersurfaceHilbertL2_boundaryL2 hn
    ⟨_, lipschitzOnWith_spinAd (star s) hu⟩,
    spinAdL2_boundaryL2]
  rfl

/-- **`ν_s` on `L²(∂Ω)` is the multiplication by `s ν s̄`**. -/
theorem rotHilbertData_ν_ae_eq {D : SmoothDomain (n + 1)} (s : 𝕊) (hn : 2 ≤ n + 1) (f : HypersurfaceL2 D) :
    (rotHilbertData D s hn).ν f =ᵐ[D.surfaceMeasure]
      fun ζ => κ (rotNormal D s ζ * (κ).symm (f ζ)) := by
  rw [rotHilbertData, HilbertInvolutionData.conj_ν_apply]
  change spinAdL2 D s (normalMul D ((spinAdL2 D s).symm f)) =ᵐ[_] _
  rw [spinAdL2_symm]
  filter_upwards [spinAdL2_ae_eq s (normalMul D (spinAdL2 D (star s) f)),
    normalMul_ae_eq D (spinAdL2 D (star s) f), spinAdL2_ae_eq (star s) f] with ζ h1 h2 h3
  rw [h1, h2, h3, normalMulE2_apply, LinearEquiv.symm_apply_apply, rotNormal, spinAd_mul,
    spinAd_spinAd_star]

/-- **The `L²` rotated Cauchy integral** `C_s[f] = s C[s̄ f s] s̄`. -/
def rotCauchyL2 (D : SmoothDomain (n + 1)) (s : 𝕊) (f : HypersurfaceL2 D) (x : EuclideanPoint (n + 1)) : 𝔸 :=
  rotCauchy D s (fun ζ => (κ).symm (f ζ)) x

theorem rotCauchyL2_eq {D : SmoothDomain (n + 1)} (s : 𝕊) (f : HypersurfaceL2 D) (x : EuclideanPoint (n + 1)) :
    rotCauchyL2 D s f x = spinAd s (hypersurfaceCauchyL2 D (spinAdL2 D (star s) f) x) := by
  rw [rotCauchyL2, rotCauchy_eq, hypersurfaceCauchyL2]
  congr 1
  unfold hypersurfaceCauchy
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [spinAdL2_ae_eq (star s) f] with ζ h
  rw [h, LinearEquiv.symm_apply_apply]

/-- Normal boundary values are carried by `s (·) s̄`. -/
theorem HasInnerBoundaryValue.spinAd {D : SmoothDomain (n + 1)} (s : 𝕊) {F : EuclideanPoint (n + 1) → 𝔸} {h : HypersurfaceL2 D}
    (hF : HasInnerBoundaryValue D F h) :
    HasInnerBoundaryValue D (fun x => spinAd s (F x)) (spinAdL2 D s h) := by
  have := ((spinAdL2 D s).continuous.tendsto h).comp hF
  refine this.congr fun t => ?_
  simp only [Function.comp_apply, spinAdL2_boundaryL2]
  rfl

theorem HasOuterBoundaryValue.spinAd {D : SmoothDomain (n + 1)} (s : 𝕊) {F : EuclideanPoint (n + 1) → 𝔸} {h : HypersurfaceL2 D}
    (hF : HasOuterBoundaryValue D F h) :
    HasOuterBoundaryValue D (fun x => spinAd s (F x)) (spinAdL2 D s h) := by
  have := ((spinAdL2 D s).continuous.tendsto h).comp hF
  refine this.congr fun t => ?_
  simp only [Function.comp_apply, spinAdL2_boundaryL2]
  rfl

/-- **The interior boundary value of `C_s[f]`** is `C_s⁺[f] = ½ f + ½ H_s f` (3.3). -/
theorem hasInnerBoundaryValue_rotCauchyL2 {D : SmoothDomain (n + 1)} (s : 𝕊) (hn : 2 ≤ n + 1) (f : HypersurfaceL2 D) :
    HasInnerBoundaryValue D (rotCauchyL2 D s f) ((rotHilbertData D s hn).cauchyPlus f) := by
  have h := (hasInnerBoundaryValue_hypersurfaceCauchyL2 hn (spinAdL2 D (star s) f)).spinAd s
  have e : spinAdL2 D s ((hypersurfaceHilbertData D hn).cauchyPlus (spinAdL2 D (star s) f)) =
      (rotHilbertData D s hn).cauchyPlus f := by
    rw [HilbertInvolutionData.cauchyPlus_apply, HilbertInvolutionData.cauchyPlus_apply,
      rotHilbertData_H_apply, map_smul, map_add, ← spinAdL2_symm, LinearIsometryEquiv.apply_symm_apply]
    rfl
  rw [← e]
  exact h.congr fun x _ => (rotCauchyL2_eq s f x).symm

/-- **The exterior boundary value of `C_s[f]`** is `C_s⁻[f] = −½ f + ½ H_s f` (3.3). -/
theorem hasOuterBoundaryValue_rotCauchyL2 {D : SmoothDomain (n + 1)} (s : 𝕊) (hn : 2 ≤ n + 1) (f : HypersurfaceL2 D) :
    HasOuterBoundaryValue D (rotCauchyL2 D s f) ((rotHilbertData D s hn).cauchyMinus f) := by
  have h := (hasOuterBoundaryValue_hypersurfaceCauchyL2 hn (spinAdL2 D (star s) f)).spinAd s
  have e : spinAdL2 D s ((hypersurfaceHilbertData D hn).cauchyMinus (spinAdL2 D (star s) f)) =
      (rotHilbertData D s hn).cauchyMinus f := by
    rw [HilbertInvolutionData.cauchyMinus_apply, HilbertInvolutionData.cauchyMinus_apply,
      rotHilbertData_H_apply, map_smul, map_add, map_neg, ← spinAdL2_symm,
      LinearIsometryEquiv.apply_symm_apply]
    rfl
  rw [← e]
  exact h.congr fun x _ => (rotCauchyL2_eq s f x).symm

/-- **The Hardy space `H₂(Ω⁺)` of `∂_s`-monogenic functions**: `s̄ F s` monogenic in `Ω⁺`
(`∂_s F = 0`), with an interior normal boundary value in `L²(∂Ω)`. -/
def rotHardyDomainInner (D : SmoothDomain (n + 1)) (s : 𝕊) : Submodule ℝ (EuclideanPoint (n + 1) → 𝔸) :=
  (hardyDomainInner D).comap ((spinAd (star s)).compLeft (EuclideanPoint (n + 1)))

theorem mem_rotHardyDomainInner {D : SmoothDomain (n + 1)} (s : 𝕊) {F : EuclideanPoint (n + 1) → 𝔸} :
    F ∈ rotHardyDomainInner D s ↔ (fun x => spinAd (star s) (F x)) ∈ hardyDomainInner D :=
  Iff.rfl

/-- **The boundary values of the rotated Hardy space are the `+1` eigenspace of `H_s`**. -/
theorem setOf_hasInnerBoundaryValue_rotHardyDomainInner {D : SmoothDomain (n + 1)} (s : 𝕊) (hn : 2 ≤ n + 1) :
    {h | ∃ F ∈ rotHardyDomainInner D s, HasInnerBoundaryValue D F h} =
      (rotHilbertData D s hn).hardyPlus := by
  rw [rotHilbertData, HilbertInvolutionData.conj_hardyPlus, ← hardyPlusBoundary_eq hn]
  ext h
  constructor
  · rintro ⟨F, hF, hh⟩
    have h1 := hh.spinAd (star s)
    have h2 : spinAdL2 D (star s) h ∈ hardyPlusBoundary D := by
      rw [← SetLike.mem_coe, ← setOf_hasInnerBoundaryValue_hardyDomainInner hn]
      exact ⟨_, hF, h1⟩
    refine ⟨_, h2, ?_⟩
    change spinAdL2 D s (spinAdL2 D (star s) h) = h
    rw [← spinAdL2_symm, LinearIsometryEquiv.apply_symm_apply]
  · rintro ⟨g, hg, rfl⟩
    rw [← setOf_hasInnerBoundaryValue_hardyDomainInner hn] at hg
    obtain ⟨G, hG, hgG⟩ := hg
    refine ⟨fun x => spinAd s (G x), ?_, hgG.spinAd s⟩
    rw [mem_rotHardyDomainInner]
    simpa only [spinAd_star_spinAd] using hG

end RotL2

end CliffordAnalysis
