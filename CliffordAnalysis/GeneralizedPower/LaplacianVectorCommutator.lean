/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedPower.PolyanalyticFueterSce
public import CliffordAnalysis.FunctionTheory.ConjugateHarmonic

/-!
# The commutator `[Δᵏ, x] = 2k ∂ₓ Δ^{k−1}`

In the proof of Lemma 4.4 of [ADW21, p. 16] the authors use, "by induction", that for every
`k ∈ ℕ` the `k`-th power of the Laplacian `Δ = Δ_{n+1}` of `ℝ^{n+1}` and left multiplication by
the vector variable `x = ∑ⱼ eⱼ xⱼ` satisfy

`[Δᵏ, x] = 2k ∂ₓ Δ^{k−1}`,

with `∂ₓ = ∑ⱼ eⱼ ∂_{xⱼ}` the spatial Dirac operator.  In the smooth CK model on `ℝ × ℝⁿ`
(`Axial/Basic.lean`) `Δ` is `smoothCKLaplacian`, `∂ₓ` is `smoothCKSpatialDirac`, and `x` is
`p ↦ ι p.2`.  For `F` with smooth coordinates on an open `Ω`:

* `Δ(xF) = xΔF + 2∂ₓF` (`smoothCKLaplacian_ι_mul_eqOn`), the case `k = 1`;
* `Δ∂ₓF = ∂ₓΔF` (`smoothCKLaplacian_smoothCKSpatialDirac_eqOn`), by the symmetry of third
  derivatives;
* `Δᵏ(xF) = xΔᵏF + 2k ∂ₓΔ^{k−1}F` for every `k ∈ ℕ` (`smoothCKLaplacian_iterate_ι_mul_eqOn`),
  the statement of [ADW21, proof of Lemma 4.4, p. 16]; for `k = 0` the right-hand term is `0`,
  whatever `Δ^{−1}` is read as (here `Δ^{0 − 1} = Δ⁰` with natural subtraction).

The computation is done on the coordinates `Φ` of `F`, with `Δ` the sum of the second
directional derivatives along `d₀ = (1, 0)` and `dⱼ = (0, eⱼ)`, `x` the sum `∑ⱼ xⱼ Mⱼ` of the
left multiplications `Mⱼ` by `eⱼ`, and `∂ₓ = ∑ⱼ Mⱼ ∂_{dⱼ}`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Set
open scoped ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis

/-! ## Directional derivatives -/

section Calculus

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V]
  [NormedSpace ℝ V] {Ω : Set E}

/-- The directional derivative `∂_w f`. -/
private def dd (w : E) (f : E → V) : E → V := fun r => fderiv ℝ f r w

private theorem contDiffOn_dd (hΩ : IsOpen Ω) {f : E → V} (hf : ContDiffOn ℝ ∞ f Ω) (w : E) :
    ContDiffOn ℝ ∞ (dd w f) Ω :=
  (hf.fderiv_of_isOpen hΩ (by simp)).clm_apply contDiffOn_const

private theorem differentiableAt_of_contDiffOn (hΩ : IsOpen Ω) {f : E → V}
    (hf : ContDiffOn ℝ ∞ f Ω) {r : E} (hr : r ∈ Ω) : DifferentiableAt ℝ f r :=
  (hf.contDiffAt (hΩ.mem_nhds hr)).differentiableAt (by simp)

private theorem dd_congr (hΩ : IsOpen Ω) {f g : E → V} (h : EqOn f g Ω) (w : E) :
    EqOn (dd w f) (dd w g) Ω := fun r hr => by
  simp only [dd]
  rw [Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem (hΩ.mem_nhds hr) h)]

private theorem dd_add {f g : E → V} {r : E} (hf : DifferentiableAt ℝ f r)
    (hg : DifferentiableAt ℝ g r) (w : E) :
    dd w (fun q => f q + g q) r = dd w f r + dd w g r := by
  have h : HasFDerivAt (fun q => f q + g q) _ r := hf.hasFDerivAt.add hg.hasFDerivAt
  simp only [dd]
  rw [h.fderiv]
  rfl

private theorem dd_smul_const {f : E → V} {r : E} (hf : DifferentiableAt ℝ f r) (c : ℝ)
    (w : E) : dd w (fun q => c • f q) r = c • dd w f r := by
  have h : HasFDerivAt (fun q => c • f q) _ r := hf.hasFDerivAt.const_smul c
  simp only [dd]
  rw [h.fderiv]
  rfl

private theorem dd_clm (L : V →L[ℝ] V) {f : E → V} {r : E} (hf : DifferentiableAt ℝ f r)
    (w : E) : dd w (fun q => L (f q)) r = L (dd w f r) := by
  have h : HasFDerivAt (fun q => L (f q)) _ r := L.hasFDerivAt.comp r hf.hasFDerivAt
  simp only [dd]
  rw [h.fderiv]
  rfl

private theorem dd_sum {ι : Type*} [Fintype ι] {f : ι → E → V} {r : E}
    (hf : ∀ j, DifferentiableAt ℝ (f j) r) (w : E) :
    dd w (fun q => ∑ j, f j q) r = ∑ j, dd w (f j) r := by
  have h : HasFDerivAt (fun q => ∑ j, f j q) _ r :=
    HasFDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) => (hf j).hasFDerivAt
  simp only [dd]
  rw [h.fderiv]
  simp

/-- The product rule against a linear functional `a`. -/
private theorem dd_smul_clm (a : E →L[ℝ] ℝ) {f : E → V} {r : E} (hf : DifferentiableAt ℝ f r)
    (w : E) : dd w (fun q => a q • f q) r = a w • f r + a r • dd w f r := by
  have h : HasFDerivAt (fun q => a q • f q) _ r := a.hasFDerivAt.smul hf.hasFDerivAt
  simp only [dd]
  rw [h.fderiv]
  simp [add_comm]

/-- `∂_w ∂_v f = D²f(w, v)`. -/
private theorem dd_dd_eq {f : E → V} {r : E} (h : DifferentiableAt ℝ (fderiv ℝ f) r) (v w : E) :
    dd w (dd v f) r = fderiv ℝ (fderiv ℝ f) r w v := by
  show fderiv ℝ (fun q => fderiv ℝ f q v) r w = _
  rw [show (fun q => fderiv ℝ f q v) = (ContinuousLinearMap.apply ℝ V v) ∘ fderiv ℝ f from rfl,
    ((ContinuousLinearMap.apply ℝ V v).hasFDerivAt.comp r h.hasFDerivAt).fderiv]
  rfl

/-- Directional derivatives commute on `C²` functions. -/
private theorem dd_comm {f : E → V} {r : E} (hf : ContDiffAt ℝ 2 f r) (v w : E) :
    dd w (dd v f) r = dd v (dd w f) r := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) r :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  rw [dd_dd_eq hd, dd_dd_eq hd]
  exact hf.isSymmSndFDerivAt (by simp) w v

/-- `∂_w ∂_w ∂_v f = ∂_v ∂_w ∂_w f` on an open set where `f` is smooth. -/
private theorem dd_dd_dd_comm (hΩ : IsOpen Ω) {f : E → V} (hf : ContDiffOn ℝ ∞ f Ω) {r : E}
    (hr : r ∈ Ω) (v w : E) : dd w (dd w (dd v f)) r = dd v (dd w (dd w f)) r := by
  have h1 : EqOn (dd w (dd v f)) (dd v (dd w f)) Ω := fun q hq =>
    dd_comm ((hf.contDiffAt (hΩ.mem_nhds hq)).of_le (by simp)) v w
  rw [dd_congr hΩ h1 w hr]
  exact dd_comm (((contDiffOn_dd hΩ hf w).contDiffAt (hΩ.mem_nhds hr)).of_le (by simp)) v w

/-- `∂_w ∑ⱼ Lⱼ fⱼ = ∑ⱼ Lⱼ ∂_w fⱼ` on an open set where the `fⱼ` are smooth. -/
private theorem dd_sum_clm_eqOn (hΩ : IsOpen Ω) {ι : Type*} [Fintype ι] (L : ι → V →L[ℝ] V)
    {f : ι → E → V} (hf : ∀ j, ContDiffOn ℝ ∞ (f j) Ω) (w : E) :
    EqOn (dd w (fun q => ∑ j, L j (f j q))) (fun q => ∑ j, L j (dd w (f j) q)) Ω :=
  fun r hr => by
    rw [dd_sum (f := fun j q => L j (f j q)) (fun j => (L j).differentiableAt.comp r
      (differentiableAt_of_contDiffOn hΩ (hf j) hr)) w]
    exact Finset.sum_congr rfl fun j _ =>
      dd_clm (L j) (differentiableAt_of_contDiffOn hΩ (hf j) hr) w

/-- `∂_w (f + c g) = ∂_w f + c ∂_w g` on an open set where `f, g` are smooth. -/
private theorem dd_add_smul_eqOn (hΩ : IsOpen Ω) {f g : E → V} (hf : ContDiffOn ℝ ∞ f Ω)
    (hg : ContDiffOn ℝ ∞ g Ω) (c : ℝ) (w : E) :
    EqOn (dd w (fun q => f q + c • g q)) (fun q => dd w f q + c • dd w g q) Ω := fun r hr => by
  have hgr := differentiableAt_of_contDiffOn hΩ hg hr
  rw [dd_add (g := fun q => c • g q) (differentiableAt_of_contDiffOn hΩ hf hr)
    (hgr.const_smul c), dd_smul_const hgr]

/-- `∂_w ∂_w (a · L f) = 2 a(w) L ∂_w f + a L ∂_w ∂_w f` for a linear functional `a`. -/
private theorem dd_dd_smul_clm (hΩ : IsOpen Ω) (a : E →L[ℝ] ℝ) (L : V →L[ℝ] V) {f : E → V}
    (hf : ContDiffOn ℝ ∞ f Ω) {r : E} (hr : r ∈ Ω) (w : E) :
    dd w (dd w (fun q => a q • L (f q))) r =
      (2 * a w) • L (dd w f r) + a r • L (dd w (dd w f) r) := by
  have hLf : ContDiffOn ℝ ∞ (fun q => L (f q)) Ω := L.contDiff.comp_contDiffOn hf
  have h1 : EqOn (dd w (fun q => a q • L (f q))) (fun q => a w • L (f q) + a q • L (dd w f q))
      Ω := fun q hq => by
    rw [dd_smul_clm a (differentiableAt_of_contDiffOn hΩ hLf hq),
      dd_clm L (differentiableAt_of_contDiffOn hΩ hf hq)]
  have hdf := contDiffOn_dd hΩ hf w
  have hLdf : ContDiffOn ℝ ∞ (fun q => L (dd w f q)) Ω := L.contDiff.comp_contDiffOn hdf
  rw [dd_congr hΩ h1 w hr,
    dd_add (f := fun q => a w • L (f q)) (g := fun q => a q • L (dd w f q))
      ((differentiableAt_of_contDiffOn hΩ hLf hr).const_smul _)
      (a.differentiableAt.smul (differentiableAt_of_contDiffOn hΩ hLdf hr)),
    dd_smul_const (f := fun q => L (f q)) (differentiableAt_of_contDiffOn hΩ hLf hr),
    dd_smul_clm a (f := fun q => L (dd w f q)) (differentiableAt_of_contDiffOn hΩ hLdf hr),
    dd_clm L (differentiableAt_of_contDiffOn hΩ hf hr),
    dd_clm L (differentiableAt_of_contDiffOn hΩ hdf hr)]
  module

end Calculus

/-! ## The Laplacian of `ℝ × ℝⁿ` in directional derivatives -/

section Hessian

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {Ω : Set (ℝ × EuclideanPoint n)}

local notation "d₀" => ((1 : ℝ), (0 : EuclideanPoint n))
local notation "dᵢ" j => ((0 : ℝ), standardBasisVector (n := n) j)

/-- `∂₀² Φ + ∑ⱼ ∂ⱼ² Φ`. -/
private def ckHess (Φ : ℝ × EuclideanPoint n → V) : ℝ × EuclideanPoint n → V :=
  fun r => dd d₀ (dd d₀ Φ) r + ∑ j, dd (dᵢ j) (dd (dᵢ j) Φ) r

private theorem contDiffOn_ckHess (hΩ : IsOpen Ω) {Φ : ℝ × EuclideanPoint n → V}
    (hΦ : ContDiffOn ℝ ∞ Φ Ω) : ContDiffOn ℝ ∞ (ckHess Φ) Ω :=
  (contDiffOn_dd hΩ (contDiffOn_dd hΩ hΦ _) _).add
    (ContDiffOn.sum fun _ _ => contDiffOn_dd hΩ (contDiffOn_dd hΩ hΦ _) _)

private theorem ckHess_congr (hΩ : IsOpen Ω) {Φ Ψ : ℝ × EuclideanPoint n → V} (h : EqOn Φ Ψ Ω) :
    EqOn (ckHess Φ) (ckHess Ψ) Ω := fun r hr => by
  simp only [ckHess]
  rw [dd_congr hΩ (dd_congr hΩ h _) _ hr]
  exact congrArg _ (Finset.sum_congr rfl fun j _ => dd_congr hΩ (dd_congr hΩ h _) _ hr)

private theorem ckHess_sum_clm (hΩ : IsOpen Ω) {ι : Type*} [Fintype ι] (L : ι → V →L[ℝ] V)
    {f : ι → ℝ × EuclideanPoint n → V} (hf : ∀ j, ContDiffOn ℝ ∞ (f j) Ω) :
    EqOn (ckHess fun q => ∑ j, L j (f j q)) (fun r => ∑ j, L j (ckHess (f j) r)) Ω :=
  fun r hr => by
    have h2 : ∀ w, dd w (dd w fun q => ∑ j, L j (f j q)) r =
        ∑ j, L j (dd w (dd w (f j)) r) := fun w => by
      rw [dd_congr hΩ (dd_sum_clm_eqOn hΩ L hf w) w hr]
      exact dd_sum_clm_eqOn hΩ L (fun j => contDiffOn_dd hΩ (hf j) w) w hr
    simp only [ckHess, h2, map_add, map_sum, Finset.sum_add_distrib]
    rw [Finset.sum_comm]

private theorem ckHess_sum (hΩ : IsOpen Ω) {ι : Type*} [Fintype ι]
    {f : ι → ℝ × EuclideanPoint n → V} (hf : ∀ j, ContDiffOn ℝ ∞ (f j) Ω) :
    EqOn (ckHess fun q => ∑ j, f j q) (fun r => ∑ j, ckHess (f j) r) Ω := by
  simpa using ckHess_sum_clm hΩ (fun _ => ContinuousLinearMap.id ℝ V) hf

private theorem ckHess_add_smul (hΩ : IsOpen Ω) {Φ Ψ : ℝ × EuclideanPoint n → V}
    (hΦ : ContDiffOn ℝ ∞ Φ Ω) (hΨ : ContDiffOn ℝ ∞ Ψ Ω) (c : ℝ) :
    EqOn (ckHess fun q => Φ q + c • Ψ q) (fun r => ckHess Φ r + c • ckHess Ψ r) Ω :=
  fun r hr => by
    have h2 : ∀ w, dd w (dd w fun q => Φ q + c • Ψ q) r =
        dd w (dd w Φ) r + c • dd w (dd w Ψ) r := fun w => by
      rw [dd_congr hΩ (dd_add_smul_eqOn hΩ hΦ hΨ c w) w hr]
      exact dd_add_smul_eqOn hΩ (contDiffOn_dd hΩ hΦ w) (contDiffOn_dd hΩ hΨ w) c w hr
    simp only [ckHess, h2, smul_add, Finset.smul_sum, Finset.sum_add_distrib]
    abel

/-- `∂_v` commutes with `∂₀² + ∑ⱼ ∂ⱼ²` on smooth functions. -/
private theorem ckHess_dd_comm (hΩ : IsOpen Ω) {Φ : ℝ × EuclideanPoint n → V}
    (hΦ : ContDiffOn ℝ ∞ Φ Ω) (v : ℝ × EuclideanPoint n) :
    EqOn (ckHess (dd v Φ)) (dd v (ckHess Φ)) Ω := fun r hr => by
  have hdd : ∀ w, ContDiffOn ℝ ∞ (dd w (dd w Φ)) Ω := fun w =>
    contDiffOn_dd hΩ (contDiffOn_dd hΩ hΦ w) w
  show _ = dd v (fun q => dd d₀ (dd d₀ Φ) q + ∑ j, dd (dᵢ j) (dd (dᵢ j) Φ) q) r
  simp only [ckHess]
  rw [dd_add (f := dd d₀ (dd d₀ Φ)) (g := fun q => ∑ j, dd (dᵢ j) (dd (dᵢ j) Φ) q)
      (differentiableAt_of_contDiffOn hΩ (hdd _) hr)
      (DifferentiableAt.fun_sum fun j _ => differentiableAt_of_contDiffOn hΩ (hdd _) hr),
    dd_sum (f := fun j => dd (dᵢ j) (dd (dᵢ j) Φ))
      (fun j => differentiableAt_of_contDiffOn hΩ (hdd _) hr),
    dd_dd_dd_comm hΩ hΦ hr]
  exact congrArg _ (Finset.sum_congr rfl fun j _ => dd_dd_dd_comm hΩ hΦ hr _ _)

end Hessian

/-! ## The operators in coordinates -/

variable {n : ℕ} {Ω : Set (ℝ × EuclideanPoint n)}

local notation "𝔈" => euclideanCliffordCoordinateEquiv n
local notation "ιₙ" => CliffordAlgebra.ι (euclideanQuadraticForm n)
local notation "d₀" => ((1 : ℝ), (0 : EuclideanPoint n))
local notation "dᵢ" j => ((0 : ℝ), standardBasisVector (n := n) j)

/-- The coordinate functional `(x₀, x) ↦ xⱼ`. -/
private def spatialCoord (j : Fin n) : (ℝ × EuclideanPoint n) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj j).comp (ContinuousLinearMap.snd ℝ ℝ (EuclideanPoint n))

private theorem coord_ι_mul (x : EuclideanPoint n) (A : EuclideanCliffordAlgebra n) :
    𝔈 (ιₙ x * A) = ∑ j, x j • cliffordCoordinateMulι j (𝔈 A) := by
  rw [ι_eq_sum_smul_generator, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [cliffordCoordinateMulι]

private theorem ckCoordinates_ι_mul (F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n) :
    ckCoordinates (fun q => ιₙ q.2 * F q) =
      fun q => ∑ j, spatialCoord j q • cliffordCoordinateMulι j (ckCoordinates F q) :=
  funext fun q => coord_ι_mul q.2 (F q)

private theorem contDiffOn_ckCoordinates_ι_mul
    {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hF : ContDiffOn ℝ ∞ (ckCoordinates F) Ω) :
    ContDiffOn ℝ ∞ (ckCoordinates fun q => ιₙ q.2 * F q) Ω := by
  rw [ckCoordinates_ι_mul]
  exact ContDiffOn.sum fun j _ => (spatialCoord j).contDiff.contDiffOn.smul
    ((cliffordCoordinateMulι j).contDiff.comp_contDiffOn hF)

private theorem ckCoordinates_smoothCKLaplacian_eqOn (hΩ : IsOpen Ω)
    {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hF : ContDiffOn ℝ ∞ (ckCoordinates F) Ω) :
    EqOn (ckCoordinates (smoothCKLaplacian F)) (ckHess (ckCoordinates F)) Ω := fun r hr => by
  have hc := hF.contDiffAt (hΩ.mem_nhds hr)
  have hd : DifferentiableAt ℝ (fderiv ℝ (ckCoordinates F)) r :=
    (hc.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  simp only [ckHess, dd_dd_eq hd]
  exact euclideanCliffordCoordinateEquiv_smoothCKLaplacian (hc.of_le (by simp))

private theorem ckCoordinates_smoothCKSpatialDirac_eqOn (hΩ : IsOpen Ω)
    {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hF : ContDiffOn ℝ ∞ (ckCoordinates F) Ω) :
    EqOn (ckCoordinates (smoothCKSpatialDirac F))
      (fun q => ∑ j, cliffordCoordinateMulι j (dd (dᵢ j) (ckCoordinates F) q)) Ω := fun _ hr =>
  euclideanCliffordCoordinateEquiv_smoothCKSpatialDirac (differentiableAt_of_contDiffOn hΩ hF hr)

/-- `∂ₓ` keeps smoothness on open sets. -/
private theorem contDiffOn_ckCoordinates_smoothCKSpatialDirac' (hΩ : IsOpen Ω)
    {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hF : ContDiffOn ℝ ∞ (ckCoordinates F) Ω) :
    ContDiffOn ℝ ∞ (ckCoordinates (smoothCKSpatialDirac F)) Ω :=
  (ContDiffOn.sum fun j _ => (cliffordCoordinateMulι j).contDiff.comp_contDiffOn
    (contDiffOn_dd hΩ hF _)).congr (ckCoordinates_smoothCKSpatialDirac_eqOn hΩ hF)

/-- `∂₀² + ∑ᵢ ∂ᵢ²` of `xⱼ Mⱼ Φ` is `xⱼ Mⱼ (∂₀² + ∑ᵢ ∂ᵢ²) Φ + 2 Mⱼ ∂ⱼ Φ`. -/
private theorem ckHess_spatialCoord_smul (hΩ : IsOpen Ω)
    {Φ : ℝ × EuclideanPoint n → EuclideanCliffordCoordinates n} (hΦ : ContDiffOn ℝ ∞ Φ Ω)
    (j : Fin n) {r : ℝ × EuclideanPoint n} (hr : r ∈ Ω) :
    ckHess (fun q => spatialCoord j q • cliffordCoordinateMulι j (Φ q)) r =
      r.2 j • cliffordCoordinateMulι j (ckHess Φ r) +
        (2 : ℝ) • cliffordCoordinateMulι j (dd (dᵢ j) Φ r) := by
  have h0 : spatialCoord j d₀ = 0 := by simp [spatialCoord]
  have hi : ∀ i, spatialCoord j (dᵢ i) = if j = i then 1 else 0 := fun i => by
    simp [spatialCoord, standardBasisVector, Pi.single_apply]
  have hrj : spatialCoord j r = r.2 j := rfl
  simp only [ckHess]
  rw [dd_dd_smul_clm hΩ _ _ hΦ hr,
    Finset.sum_congr rfl fun i _ => dd_dd_smul_clm hΩ _ _ hΦ hr (dᵢ i)]
  simp only [h0, hi, hrj, mul_zero, zero_smul, zero_add, Finset.sum_add_distrib, mul_ite,
    mul_one, ite_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, map_add, map_sum, smul_add,
    Finset.smul_sum]
  abel

/-! ## The commutator -/

/-- **`Δ(xF) = xΔF + 2∂ₓF`** [ADW21, proof of Lemma 4.4, p. 16], the case `k = 1` of
`[Δᵏ, x] = 2k ∂ₓ Δ^{k−1}`: on an open `Ω` where the coordinates of `F` are smooth,
`Δ_{n+1}(x F) = x Δ_{n+1} F + 2 ∂ₓ F`, `x = ι p.2` the vector variable. -/
theorem smoothCKLaplacian_ι_mul_eqOn (hΩ : IsOpen Ω)
    {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hF : ContDiffOn ℝ ∞ (ckCoordinates F) Ω) :
    EqOn (smoothCKLaplacian fun q => ιₙ q.2 * F q)
      (fun q => ιₙ q.2 * smoothCKLaplacian F q + (2 : ℝ) • smoothCKSpatialDirac F q) Ω :=
  fun r hr => by
    apply (euclideanCliffordCoordinateEquiv n).injective
    have h1 := ckCoordinates_smoothCKLaplacian_eqOn hΩ (contDiffOn_ckCoordinates_ι_mul hF) hr
    simp only [ckCoordinates] at h1
    rw [h1, ckCoordinates_ι_mul, map_add, map_smul, coord_ι_mul,
      ckHess_sum (f := fun j q => spatialCoord j q • cliffordCoordinateMulι j (ckCoordinates F q))
        hΩ (fun j => (spatialCoord j).contDiff.contDiffOn.smul
          ((cliffordCoordinateMulι j).contDiff.comp_contDiffOn hF)) hr]
    have h2 := ckCoordinates_smoothCKLaplacian_eqOn hΩ hF hr
    have h3 := ckCoordinates_smoothCKSpatialDirac_eqOn hΩ hF hr
    simp only [ckCoordinates] at h2 h3
    rw [h2, h3, Finset.smul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => ckHess_spatialCoord_smul hΩ hF j hr

/-- **`Δ ∂ₓ = ∂ₓ Δ`** on an open `Ω` where the coordinates of `F` are smooth: the Laplacian
`Δ_{n+1}` commutes with the spatial Dirac operator. -/
theorem smoothCKLaplacian_smoothCKSpatialDirac_eqOn (hΩ : IsOpen Ω)
    {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hF : ContDiffOn ℝ ∞ (ckCoordinates F) Ω) :
    EqOn (smoothCKLaplacian (smoothCKSpatialDirac F))
      (smoothCKSpatialDirac (smoothCKLaplacian F)) Ω := fun r hr => by
  apply (euclideanCliffordCoordinateEquiv n).injective
  have hL := contDiffOn_ckCoordinates_smoothCKLaplacian hΩ hF
  have h1 := ckCoordinates_smoothCKLaplacian_eqOn hΩ
    (contDiffOn_ckCoordinates_smoothCKSpatialDirac' hΩ hF) hr
  have h2 := ckCoordinates_smoothCKSpatialDirac_eqOn hΩ hL hr
  simp only [ckCoordinates] at h1 h2
  rw [h1, h2, ckHess_congr hΩ (ckCoordinates_smoothCKSpatialDirac_eqOn hΩ hF) hr,
    ckHess_sum_clm hΩ _ (fun j => contDiffOn_dd hΩ hF _) hr]
  refine Finset.sum_congr rfl fun j _ => congrArg _ ?_
  rw [ckHess_dd_comm hΩ hF _ hr]
  exact (dd_congr hΩ (ckCoordinates_smoothCKLaplacian_eqOn hΩ hF) _ hr).symm

/-- `Δ (A + c B) = ΔA + c ΔB` on an open set where `A, B` have smooth coordinates. -/
private theorem smoothCKLaplacian_add_smul_eqOn (hΩ : IsOpen Ω)
    {A B : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hA : ContDiffOn ℝ ∞ (ckCoordinates A) Ω) (hB : ContDiffOn ℝ ∞ (ckCoordinates B) Ω) (c : ℝ) :
    EqOn (smoothCKLaplacian fun q => A q + c • B q)
      (fun q => smoothCKLaplacian A q + c • smoothCKLaplacian B q) Ω := fun r hr => by
  have hc : ckCoordinates (fun q => A q + c • B q) =
      fun q => ckCoordinates A q + c • ckCoordinates B q := funext fun q => by
    simp [ckCoordinates]
  have hsm : ContDiffOn ℝ ∞ (ckCoordinates fun q => A q + c • B q) Ω := by
    rw [hc]; exact hA.add (hB.const_smul c)
  apply (euclideanCliffordCoordinateEquiv n).injective
  have h1 := ckCoordinates_smoothCKLaplacian_eqOn hΩ hsm hr
  have h2 := ckCoordinates_smoothCKLaplacian_eqOn hΩ hA hr
  have h3 := ckCoordinates_smoothCKLaplacian_eqOn hΩ hB hr
  simp only [ckCoordinates] at h1 h2 h3
  rw [h1, map_add, map_smul, h2, h3, hc]
  exact ckHess_add_smul hΩ hA hB c hr

/-- `[Δᵏ⁺¹, x] = 2(k + 1) ∂ₓ Δᵏ` on an open `Ω` where the coordinates of `F` are smooth. -/
theorem smoothCKLaplacian_iterate_succ_ι_mul_eqOn (hΩ : IsOpen Ω)
    {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hF : ContDiffOn ℝ ∞ (ckCoordinates F) Ω) (k : ℕ) :
    EqOn (smoothCKLaplacian^[k + 1] fun q => ιₙ q.2 * F q)
      (fun q => ιₙ q.2 * smoothCKLaplacian^[k + 1] F q +
        (2 * (k + 1 : ℝ)) • smoothCKSpatialDirac (smoothCKLaplacian^[k] F) q) Ω := by
  induction k with
  | zero => simpa using smoothCKLaplacian_ι_mul_eqOn hΩ hF
  | succ k ih =>
    intro r hr
    have hk := contDiffOn_ckCoordinates_smoothCKLaplacian_iterate hΩ hF
    rw [Function.iterate_succ_apply' _ (k + 1),
      smoothCKLaplacian_congr_of_eventuallyEq (Filter.eventually_of_mem (hΩ.mem_nhds hr) ih),
      smoothCKLaplacian_add_smul_eqOn hΩ (contDiffOn_ckCoordinates_ι_mul (hk (k + 1)))
        (contDiffOn_ckCoordinates_smoothCKSpatialDirac' hΩ (hk k)) _ hr]
    dsimp only
    rw [smoothCKLaplacian_ι_mul_eqOn hΩ (hk (k + 1)) hr,
      smoothCKLaplacian_smoothCKSpatialDirac_eqOn hΩ (hk k) hr,
      ← Function.iterate_succ_apply' smoothCKLaplacian (k + 1),
      ← Function.iterate_succ_apply' smoothCKLaplacian k]
    push_cast
    rw [add_assoc, ← add_smul]
    congr 3
    ring

/-- **`[Δᵏ, x] = 2k ∂ₓ Δ^{k−1}`** [ADW21, proof of Lemma 4.4, p. 16]: for every `k ∈ ℕ`, on
an open `Ω` where the coordinates of `F` are smooth,
`Δ_{n+1}ᵏ (x F) = x Δ_{n+1}ᵏ F + 2k ∂ₓ Δ_{n+1}^{k−1} F`, with `x = ι p.2` the vector variable and
`∂ₓ` the spatial Dirac operator.  For `k = 0` the last term vanishes (`k − 1` is natural
subtraction). -/
theorem smoothCKLaplacian_iterate_ι_mul_eqOn (hΩ : IsOpen Ω)
    {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hF : ContDiffOn ℝ ∞ (ckCoordinates F) Ω) (k : ℕ) :
    EqOn (smoothCKLaplacian^[k] fun q => ιₙ q.2 * F q)
      (fun q => ιₙ q.2 * smoothCKLaplacian^[k] F q +
        (2 * k : ℝ) • smoothCKSpatialDirac (smoothCKLaplacian^[k - 1] F) q) Ω := by
  rcases k with _ | k
  · intro r _
    simp
  · simpa using smoothCKLaplacian_iterate_succ_ι_mul_eqOn hΩ hF k

end CliffordAnalysis
