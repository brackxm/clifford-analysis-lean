/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedTaylor.DomainSeries

/-!
# `f = ∑_k f_k` locally uniformly on the invariant domain

For `ℝ^{a+b} = ℝ^a × ℝ^b` and `f` monogenic on an open `Ω` whose spheres `{(|x|ω, y)}` stay in
it: the generalized Taylor series `∑_k f_k` converges to `f` uniformly on compact subsets of `Ω`
([DSS92, II.5.2, Theorem 5.2.2 (i), p. 269]). Off the axis, the decay constant of
`D(k) f(ρ ·, y)` is the `L₂` norm on the sphere of one smooth function on `ℝ^{a+b}`, so it is
continuous in `(ρ, y)` and bounded near every sphere; the Weierstrass test then gives uniform
convergence near every point.

* `xAngularField`, `fullGamma`, `fullCasimir` — `Γ_x` and `Γ_x (Γ_x − (a − 1))` on functions of
  `(x, y)`; `contDiffOn_fullGamma`, `contDiffOn_fullCasimir_iterate` — they keep `C^∞`.
* `sliceGamma_comp_xSlice`, `sliceCasimir_iterate_comp_xSlice` — on every slice `y` fixed they
  restrict to the operators of `GeneralizedTaylor/SphereDecay.lean`.
* `norm_xSphereDegreeProjection_mul_le_fullCasimir` — the decay
  `‖D(k) f(ρ ·, y)‖ (k (k + a − 1))^s ≤ ‖[((Γ_x (Γ_x − (a − 1)))^s f)(ρ ·, y)]‖`.
* `exists_tendstoUniformlyOn_offAxis` — uniform convergence near every point off the axis.
* `tendstoLocallyUniformlyOn_sum_generalizedTaylorFunctionDomain_of_mem` — **`f = ∑_k f_k`
  uniformly on compact subsets of `Ω`**.

## Deviations from the source

None in substance: the source's statement in `Ω`, here in coordinates, with the one `f_k` of
`GeneralizedTaylor/InvariantDomain.lean`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Metric MeasureTheory

open ClassicalAnalysis

namespace CliffordAnalysis

variable {a b : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv (a + b)

local notation "𝔐" l => cliffordCoordMulLeft (euclideanCliffordGenerator (Fin.castAdd b l))

/-! ## `Γ_x` on functions of `(x, y)` -/

theorem contDiff_axialXPart :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (axialXPart (a := a) (b := b)) := by
  have h : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun z : EuclideanPoint (a + b) => fun i : Fin a => z (Fin.castAdd b i)) :=
    contDiff_pi.2 fun i => contDiff_apply ℝ (fun _ => ℝ) (Fin.castAdd b i)
  exact (euclideanSpaceEquiv a).symm.contDiff.comp h

/-- The rotation field `L_{ij}` of the block `x`, on `ℝ^{a+b}`. -/
def xAngularField (i j : Fin a) (w : EuclideanPoint (a + b)) : EuclideanPoint (a + b) :=
  xEmbed a b (angularField i j (axialXPart w))

theorem contDiff_xAngularField (i j : Fin a) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (xAngularField (b := b) i j) := by
  have hA : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (angularField (n := a) i j) := by
    unfold angularField; fun_prop
  exact (xEmbed a b).contDiff.comp (hA.comp contDiff_axialXPart)

/-- `Γ_x H = −½ ∑_{i,j} eᵢ e_j L_{ij} H` on functions of `(x, y)`. -/
def fullGamma (H : EuclideanPoint (a + b) → EuclideanCliffordCoordinates (a + b))
    (w : EuclideanPoint (a + b)) : EuclideanCliffordCoordinates (a + b) :=
  -((1 : ℝ) / 2) • ∑ i : Fin a, ∑ j : Fin a,
    (𝔐 i) ((𝔐 j) (fderiv ℝ H w (xAngularField i j w)))

/-- `Γ_x (Γ_x − (a − 1))` on functions of `(x, y)`. -/
def fullCasimir (H : EuclideanPoint (a + b) → EuclideanCliffordCoordinates (a + b)) :
    EuclideanPoint (a + b) → EuclideanCliffordCoordinates (a + b) :=
  fun w => fullGamma (fullGamma H) w - ((a : ℝ) - 1) • fullGamma H w

theorem contDiffOn_fullGamma {V : Set (EuclideanPoint (a + b))} (hV : IsOpen V)
    {H : EuclideanPoint (a + b) → EuclideanCliffordCoordinates (a + b)}
    (hH : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) H V) :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fullGamma H) V := by
  have hd : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fderiv ℝ H) V :=
    hH.fderiv_of_isOpen hV (by simp)
  unfold fullGamma
  apply ContDiffOn.const_smul
  apply ContDiffOn.sum
  intro i _
  apply ContDiffOn.sum
  intro j _
  exact ((𝔐 i).contDiff.comp_contDiffOn ((𝔐 j).contDiff.comp_contDiffOn
    (hd.clm_apply (contDiff_xAngularField i j).contDiffOn)))

theorem contDiffOn_fullCasimir_iterate {V : Set (EuclideanPoint (a + b))} (hV : IsOpen V)
    {H : EuclideanPoint (a + b) → EuclideanCliffordCoordinates (a + b)}
    (hH : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) H V) (s : ℕ) :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fullCasimir^[s] H) V := by
  induction s with
  | zero => exact hH
  | succ s ih =>
    rw [Function.iterate_succ_apply']
    exact (contDiffOn_fullGamma hV (contDiffOn_fullGamma hV ih)).sub
      ((contDiffOn_fullGamma hV ih).const_smul _)

/-- On a slice, `Γ_x` of `H(·, y)` is `(Γ_x H)(·, y)`. -/
theorem sliceGamma_comp_xSlice {H : EuclideanPoint (a + b) → EuclideanCliffordCoordinates (a + b)}
    (y : EuclideanPoint b) {x : EuclideanSpace ℝ (Fin a)}
    (hH : DifferentiableAt ℝ H (xSlice y x)) :
    sliceGamma (H ∘ xSlice y) x = fullGamma H (xSlice y x) := by
  have h := hH.hasFDerivAt.comp x (hasFDerivAt_xSlice y x)
  simp only [sliceGamma, fullGamma, h.fderiv, ContinuousLinearMap.comp_apply, xAngularField,
    axialXPart_xSlice]

theorem sliceGamma_congr {U : Set (EuclideanSpace ℝ (Fin a))} (hU : IsOpen U)
    {g₁ g₂ : EuclideanSpace ℝ (Fin a) → EuclideanCliffordCoordinates (a + b)}
    (h : Set.EqOn g₁ g₂ U) : Set.EqOn (sliceGamma g₁) (sliceGamma g₂) U := fun x hx => by
  have he : g₁ =ᶠ[𝓝 x] g₂ := Filter.eventually_of_mem (hU.mem_nhds hx) h
  simp only [sliceGamma, he.fderiv_eq]

/-- **On a slice, `(Γ_x (Γ_x − (a − 1)))^s` of `H(·, y)` is
`((Γ_x (Γ_x − (a − 1)))^s H)(·, y)`.** -/
theorem sliceCasimir_iterate_comp_xSlice {V : Set (EuclideanPoint (a + b))} (hV : IsOpen V)
    {H : EuclideanPoint (a + b) → EuclideanCliffordCoordinates (a + b)}
    (hH : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) H V) (y : EuclideanPoint b) (s : ℕ) :
    Set.EqOn (sliceCasimir^[s] (H ∘ xSlice y)) ((fullCasimir^[s] H) ∘ xSlice y)
      (xSlice y ⁻¹' V) := by
  have hU : IsOpen (xSlice (a := a) y ⁻¹' V) := hV.preimage (contDiff_xSlice y).continuous
  have hdiff : ∀ G : EuclideanPoint (a + b) → EuclideanCliffordCoordinates (a + b),
      ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G V → ∀ x ∈ xSlice (a := a) y ⁻¹' V,
      DifferentiableAt ℝ G (xSlice y x) := fun G hG x hx =>
    (hG.contDiffAt (hV.mem_nhds hx)).differentiableAt (by simp)
  have hG1 : ∀ G : EuclideanPoint (a + b) → EuclideanCliffordCoordinates (a + b),
      ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G V →
      Set.EqOn (sliceGamma (G ∘ xSlice y)) (fullGamma G ∘ xSlice y) (xSlice (a := a) y ⁻¹' V) :=
    fun G hG x hx => sliceGamma_comp_xSlice y (hdiff G hG x hx)
  induction s with
  | zero => intro x _; rfl
  | succ s ih =>
    intro x hx
    obtain ⟨G, hG⟩ : ∃ G, fullCasimir^[s] H = G := ⟨_, rfl⟩
    have hGs := contDiffOn_fullCasimir_iterate hV hH s
    rw [hG] at hGs ih
    have e1 := sliceGamma_congr hU ih
    have e2 : Set.EqOn (sliceGamma (sliceCasimir^[s] (H ∘ xSlice y))) (fullGamma G ∘ xSlice y)
        (xSlice (a := a) y ⁻¹' V) := fun x hx => (e1 hx).trans (hG1 G hGs hx)
    have e3 := sliceGamma_congr hU e2
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hG]
    simp only [sliceCasimir, fullCasimir, Function.comp_apply]
    rw [e3 hx, e2 hx, hG1 _ (contDiffOn_fullGamma hV hGs) hx]
    simp only [Function.comp_apply]

/-! ## The decay with a constant continuous in `(ρ, y)` -/

/-- **The decay of `D(k)` with the constant of a function on `ℝ^{a+b}`**: for `f` smooth on an
open `V` and a sphere `{(ρω, y)}` of `V`, `ρ ≠ 0`,
`‖D(k) f(ρ ·, y)‖ (k (k + a − 1))^s ≤ ‖[((Γ_x (Γ_x − (a − 1)))^s f)(ρ ·, y)]‖`. -/
theorem norm_xSphereDegreeProjection_mul_le_fullCasimir (ha : 0 < a) (hb : 0 < b)
    {f : EuclideanPoint (a + b) → EuclideanCliffordAlgebra (a + b)}
    {V : Set (EuclideanPoint (a + b))} (hV : IsOpen V)
    (hf : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (cliffordCoordinates f) V) {ρ : ℝ} (hρ : ρ ≠ 0)
    {y : EuclideanPoint b} (hS : (ρ, y) ∈ xSphereParams a V) (s k : ℕ) :
    ‖xSphereDegreeProjection k (xSphereFunctionL2 f ρ y)‖ * ((k : ℝ) * (k + a - 1)) ^ s ≤
      ‖xSphereFunctionL2 (fun w => (euclideanCliffordCoordinateEquiv (a + b)).symm
        ((fullCasimir^[s] (cliffordCoordinates f)) w)) ρ y‖ := by
  set U := xSlice (a := a) y ⁻¹' V with hUdef
  have hU : IsOpen U := hV.preimage (contDiff_xSlice y).continuous
  have hg : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (cliffordCoordinates f ∘ xSlice y) U :=
    hf.comp (contDiff_xSlice y).contDiffOn fun x hx => hx
  have hSU : ∀ ω : unitSphere a, ρ • (ω : EuclideanSpace ℝ (Fin a)) ∈ U := fun ω => by
    rw [hUdef, Set.mem_preimage, xSlice_smul]; exact hS ω
  have hsc : Continuous fun ω : unitSphere a => ρ • (ω : EuclideanSpace ℝ (Fin a)) := by
    fun_prop
  have cG : Continuous fun ω : unitSphere a =>
      (cliffordCoordinates f ∘ xSlice y) (ρ • (ω : EuclideanSpace ℝ (Fin a))) :=
    hg.continuousOn.comp_continuous hsc hSU
  have cG' : Continuous fun ω : unitSphere a =>
      (sliceCasimir^[s] (cliffordCoordinates f ∘ xSlice y)) (ρ • (ω : EuclideanSpace ℝ (Fin a))) :=
    (contDiffOn_sliceCasimir_iterate hU hg s).continuousOn.comp_continuous hsc hSU
  have h := norm_xSphereDegreeProjection_mul_le ha hb k hU hg hρ y hSU s
    (G := ⟨_, cG⟩) (G' := ⟨_, cG'⟩) (fun _ => rfl) (fun _ => rfl)
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : EuclideanPoint (a + b) → EuclideanCliffordAlgebra (a + b),
      Φ = fun w => (euclideanCliffordCoordinateEquiv (a + b)).symm
        ((fullCasimir^[s] (cliffordCoordinates f)) w) := ⟨_, rfl⟩
  rw [← hΦ]
  have hpt : ∀ ω : unitSphere a, 𝔈 (Φ (xSpherePoint ρ y ω)) =
      (sliceCasimir^[s] (cliffordCoordinates f ∘ xSlice y))
        (ρ • (ω : EuclideanSpace ℝ (Fin a))) := fun ω => by
    rw [hΦ, LinearEquiv.apply_symm_apply,
      sliceCasimir_iterate_comp_xSlice hV hf y s (hSU ω), Function.comp_apply, xSlice_smul]
  have hc1 : Continuous fun ω : unitSphere a => 𝔈 (f (xSpherePoint ρ y ω)) :=
    cG.congr fun ω => by simp [xSlice_smul, cliffordCoordinates_apply]
  have hc2 : Continuous fun ω : unitSphere a => 𝔈 (Φ (xSpherePoint ρ y ω)) :=
    cG'.congr fun ω => (hpt ω).symm
  have e1 : xSphereFunctionL2 f ρ y = xSphereContinuousL2 a b ⟨_, cG⟩ := by
    rw [xSphereFunctionL2_of_continuous hc1]
    congr 1
  have e2 : xSphereFunctionL2 Φ ρ y = xSphereContinuousL2 a b ⟨_, cG'⟩ := by
    rw [xSphereFunctionL2_of_continuous hc2]
    congr 1
    ext1 ω
    exact hpt ω
  rw [e1, e2]
  exact h

/-! ## Locally uniform convergence on `Ω` -/

section Domain

variable (ha : 0 < a) (hb : 0 < b)
  {f : EuclideanPoint (a + b) → EuclideanCliffordAlgebra (a + b)}
  {Ω : Set (EuclideanPoint (a + b))} (hΩ : IsOpen Ω) (hf : CliffordContDiffOn 2 f Ω)
  (hD : Set.EqOn (smoothDirac f) 0 Ω)
  (hsym : ∀ z ∈ Ω, ∀ ω : unitSphere a, xSpherePoint ‖axialXPart z‖ (axialYPart z) ω ∈ Ω)
include ha hb hΩ hf hD hsym

/-- **Off the axis, `f = ∑_k f_k` uniformly near every point**: on the points of `Ω` whose
`(|x|, y)` lie in a compact set of parameters of spheres of `Ω`, `|f_k| ≤ M/(k + 1)²`, the
constants of the decay depending continuously on `(|x|, y)`. -/
theorem exists_tendstoUniformlyOn_offAxis {z : EuclideanPoint (a + b)} (hz : z ∈ Ω)
    (hx : ‖axialXPart z‖ ≠ 0) :
    ∃ t ∈ 𝓝[Ω] z, TendstoUniformlyOn
      (fun N w => ∑ k ∈ Finset.range N,
        cliffordCoordinates (generalizedTaylorFunctionDomain ha hb Ω f k) w)
      (cliffordCoordinates f) atTop t := by
  have hf' := contDiffOn_cliffordCoordinates_of_monogenic (by omega) hΩ hf hD
  obtain ⟨Ω', hΩ'def⟩ : ∃ Ω' : Set (EuclideanPoint (a + b)),
      Ω' = {w | w ∈ Ω ∧ ‖axialXPart w‖ ≠ 0} := ⟨_, rfl⟩
  have hΩ' : IsOpen Ω' := by
    rw [hΩ'def]
    exact hΩ.inter (isOpen_ne_fun continuous_axialXPart.norm continuous_const)
  have hfΩ' : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (cliffordCoordinates f) Ω' :=
    hf'.mono fun w hw => by rw [hΩ'def] at hw; exact hw.1
  -- the parameters
  set ψ : EuclideanPoint (a + b) → ℝ × EuclideanPoint b :=
    fun w => (‖axialXPart w‖, axialYPart w) with hψ
  have hψc : Continuous ψ := continuous_axialXPart.norm.prodMk continuous_axialYPart
  obtain ⟨P, hPdef⟩ : ∃ P : Set (ℝ × EuclideanPoint b),
      P = {p | 0 < p.1 ∧ p ∈ xSphereParams a Ω} := ⟨_, rfl⟩
  have hP : IsOpen P := by
    rw [hPdef]
    exact (isOpen_Ioi.preimage continuous_fst).inter (isOpen_xSphereParams hΩ)
  have hzP : ψ z ∈ P := by
    rw [hPdef]; exact ⟨lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx), hsym z hz⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hP (ψ z) hzP
  set K := closedBall (ψ z) (ε / 2) with hKdef
  have hK : IsCompact K := isCompact_closedBall _ _
  have hKP : K ⊆ P := (closedBall_subset_ball (half_lt_self hε)).trans hball
  have hKΩ' : ∀ p ∈ K, ∀ ω : unitSphere a, xSpherePoint p.1 p.2 ω ∈ Ω' := fun p hp ω => by
    have h := hKP hp
    rw [hPdef] at h
    rw [hΩ'def]
    exact ⟨h.2 ω, by rw [norm_axialXPart_xSpherePoint h.1]; exact h.1.ne'⟩
  have hKΩ'' : ∀ p ∈ K, (p.1, p.2) ∈ xSphereParams a Ω' := fun p hp ω => hKΩ' p hp ω
  -- the constants
  set Φ : EuclideanPoint (a + b) → EuclideanCliffordAlgebra (a + b) := fun w =>
    (euclideanCliffordCoordinateEquiv (a + b)).symm
      ((fullCasimir^[a + 1] (cliffordCoordinates f)) w) with hΦ
  have hΦc : ContinuousOn (cliffordCoordinates Φ) Ω' := by
    have h : cliffordCoordinates Φ = fullCasimir^[a + 1] (cliffordCoordinates f) := by
      funext w; simp [hΦ, cliffordCoordinates_apply]
    rw [h]
    exact (contDiffOn_fullCasimir_iterate hΩ' hfΩ' (a + 1)).continuousOn
  set c : ℝ × EuclideanPoint b → ℝ := fun p =>
    max (4 ^ (a + 1) * ‖xSphereFunctionL2 Φ p.1 p.2‖) ‖xSphereFunctionL2 f p.1 p.2‖ with hc
  have hcc : ContinuousOn c K :=
    ContinuousOn.sup ((continuousOn_const (c := (4 : ℝ) ^ (a + 1))).mul
      (continuousOn_xSphereFunctionL2 hΦc hKΩ').norm)
      (continuousOn_xSphereFunctionL2 hfΩ'.continuousOn hKΩ').norm
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hcc
  set σa := Real.sqrt ((sphereMeasure a).real Set.univ) with hσa
  set ub : ℕ → ℝ := fun k => (2 * 2 ^ a / σa * M) / ((k : ℝ) + 1) ^ 2 with hub
  have hsummable : Summable ub := by
    have h := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
    refine (h.mul_left (2 * 2 ^ a / σa * M)).congr fun k => ?_
    simp only [hub]
    push_cast
    ring
  -- the neighbourhood
  refine ⟨Ω ∩ ψ ⁻¹' K, inter_mem_nhdsWithin _
    (hψc.continuousAt.preimage_mem_nhds (closedBall_mem_nhds _ (half_pos hε))), ?_⟩
  have hbound : ∀ k, ∀ w ∈ Ω ∩ ψ ⁻¹' K,
      ‖cliffordCoordinates (generalizedTaylorFunctionDomain ha hb Ω f k) w‖ ≤ ub k := by
    intro k w hw
    have hwP := hKP hw.2
    rw [hPdef] at hwP
    have hρ : 0 < ‖axialXPart w‖ := hwP.1
    have hxw : ‖axialXPart w‖ ≠ 0 := hρ.ne'
    have hS' : (‖axialXPart w‖, axialYPart w) ∈ xSphereParams a Ω' := hKΩ'' _ hw.2
    have hdec := fun k => norm_xSphereDegreeProjection_mul_le_fullCasimir ha hb hΩ' hfΩ' hρ.ne'
      hS' (a + 1) k
    have hrep := norm_xSphereDegreeRep_le ha hb _ hdec k
    have h1 : ‖c (ψ w)‖ ≤ M := hM _ hw.2
    have hcw : c (ψ w) ≤ M := (Real.le_norm_self _).trans h1
    have hval : cliffordCoordinates (generalizedTaylorFunctionDomain ha hb Ω f k) w =
        xSphereDegreeRep ha hb k (xSphereFunctionL2 f ‖axialXPart w‖ (axialYPart w))
          ⟨‖axialXPart w‖⁻¹ • axialXPart w, mem_sphere_zero_iff_norm.2
            (norm_inv_smul_axialXPart hxw)⟩ := by
      rw [cliffordCoordinates_apply,
        generalizedTaylorFunctionDomain_eq_offAxis ha hb hΩ hf hD k hxw]
      conv_lhs => rw [← xSpherePoint_axialXPart hxw]
      rw [offAxisGeneralizedTaylorFunction_xSpherePoint ha hb f k hρ]
    rw [hval]
    refine (ContinuousMap.norm_coe_le_norm _ _).trans (hrep.trans ?_)
    have hσpos : 0 ≤ σa := Real.sqrt_nonneg _
    have hk : (0 : ℝ) < ((k : ℝ) + 1) ^ 2 := by positivity
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcw (by positivity)) hk.le
  have hT := tendstoUniformlyOn_tsum_nat hsummable hbound
  refine hT.congr_right fun w hw => ?_
  exact (hasSum_generalizedTaylorFunctionDomain_of_mem ha hb hΩ hf hD hsym hw.1).tsum_eq

/-- **`f = ∑_k f_k` uniformly on compact subsets of `Ω`** ([DSS92, II.5.2, Theorem 5.2.2 (i),
p. 269]): for `f` monogenic on an open `Ω` whose spheres `{(|x|ω, y)}` stay in it, the partial
sums of the generalized Taylor series converge locally uniformly on `Ω`, in coordinates; on the
axis region by the axis balls, off the axis by the decay of `D(k)` on the spheres with constants
continuous in `(|x|, y)`. -/
theorem tendstoLocallyUniformlyOn_sum_generalizedTaylorFunctionDomain_of_mem :
    TendstoLocallyUniformlyOn
      (fun N w => ∑ k ∈ Finset.range N,
        cliffordCoordinates (generalizedTaylorFunctionDomain ha hb Ω f k) w)
      (cliffordCoordinates f) atTop Ω := by
  intro u hu z hz
  rcases mem_axisBallRegion_or_offAxis hΩ hz with h | h
  · have hL := tendstoLocallyUniformlyOn_sum_generalizedTaylorFunctionDomain ha hb hΩ hf hD
    obtain ⟨t', ht', hev⟩ := hL u hu _ h
    rw [(isOpen_axisBallRegion Ω).nhdsWithin_eq h] at ht'
    refine ⟨(euclideanSpaceEquiv (a + b)).symm ⁻¹' t', mem_nhdsWithin_of_mem_nhds
      ((euclideanSpaceEquiv (a + b)).symm.continuous.continuousAt.preimage_mem_nhds ht'), ?_⟩
    refine hev.mono fun n hn w hw => ?_
    have := hn _ hw
    simpa [cliffordCoordinatesL2] using this
  · obtain ⟨t, ht, hT⟩ := exists_tendstoUniformlyOn_offAxis ha hb hΩ hf hD hsym hz h
    exact ⟨t, ht, hT u hu⟩

end Domain

end CliffordAnalysis
