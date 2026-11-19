/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Harmonic.MonogenicSpace
public import Mathlib.MeasureTheory.Constructions.UnitInterval

/-!
# Almansi's theorem for `D^k` on star-like domains

[MR02, Theorem 2.1, p. 1544]: on an open set `Ω ⊆ ℝⁿ`, `n ≥ 1`, star-like with centre `0`, a smooth
`f` satisfies `D^k f = 0` iff `f = g_0 + x g_1 + ⋯ + x^{k−1} g_{k−1}` with `g_j` monogenic, and the
`g_j` are unique (`smoothDirac_iterate_eqOn_zero_iff`, `exists_eq_sum_posPow`,
`eqOn_zero_of_sum_posPow`). For polynomials this is the Fischer decomposition
(`Polynomial/Almansi.lean`); here no polynomial structure is used.

## The argument

The source's operator `I_s f(x) = ∫₀¹ f(t x) t^{s−1} dt` appears as the ray integral
`J_p f(x) = ∫₀¹ 2uᵖ f(u² x) du`, `s = (p + 1)/2` (`rayIntegral`): after `t = u²` the weight is
continuous for every `s ∈ ½ℕ`, `s > 0`, which `s = n/2` needs at `n = 1`. Over the compact unit
interval it is smooth (`CliffordSmoothOn.rayIntegral`, `contDiffOn_integral_of_contDiffOn`) and
differentiated under the integral (`hasFDerivAt_rayIntegral`), so

* `∂ᵢ J_p = J_{p+2} ∂ᵢ`, `D J_p = J_{p+2} D` and `E J_p = J_p E` (`smoothPartial_rayIntegral`,
  `smoothDirac_rayIntegral`, `smoothEuler_rayIntegral`; [MR02, Lemma 3.2 and (14)]);
* `J_p (s + E) f = f` by the fundamental theorem of calculus for `u ↦ u^{p+1} f(u² x)`, and hence
  `(s + E) J_p f = f` (`rayIntegral_smul_add_smoothEuler`, `smul_rayIntegral_add_smoothEuler`;
  [MR02, Lemma 3.1]).

These need only `f ∈ C¹(Ω)` (the `_of_cliffordContDiffOn` forms), and only the segment `[0, x]`
in `Ω`: on the open star-like set `{y : [0, y] ⊆ Ω}` (`isOpen_setOf_segment_subset`, the tube
lemma) they give [MR02, Lemma 3.1 and (14)] at `x` as the source states them
(`rayIntegral_smul_add_smoothEuler_of_segment_subset`, `rayIntegral_smoothDirac_of_segment_subset`).
[MR02, Lemma 3.2], `D R_s = R_{s+1} D` for `R_s = s + E`, is `[E, D] = −D` for `f ∈ C²(Ω)`
(`smoothDirac_smul_add_smoothEuler`).

For `h` monogenic, `D x + x D = −2E − n` and `[E, x] = x` give `D(x^{2m} h) = −2m x^{2m−1} h` and
`D(x^{2m+1} h) = −x^{2m}(n + 2m + 2E) h` (`smoothDirac_posPow_succ`). The source inverts
`D^k x^k` on monogenic functions at once, `D^k x^k Q_k = I` with `Q_k` a product of `I_s`
[MR02, Lemma 3.3]; here one power is peeled at a time: every `xʲ g`, `g` monogenic, is
`D(x^{j+1} h)` with `h = −g/(j + 1)` or `h = J_{n+j−1}(−g/2)` (`exists_monogenic_smoothDirac_posPow`),
which gives existence by induction on `k`. Uniqueness: `D` of `∑ xʲ g_j` is
`−∑ xʲ(α_j g_{j+1} + β_j E g_{j+1})` with monogenic coefficients, and `(s + E) g = 0` forces
`g = J_p 0 = 0`. The source's `Q_k` and formulas (4) are in `Harmonic/AlmansiFormulas.lean`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ContDiff unitInterval

namespace CliffordAnalysis

open ClassicalAnalysis

variable {n : ℕ}

local notation "ιₙ" => CliffordAlgebra.ι (euclideanQuadraticForm n)

/-! ### The ray integral -/

/-- `∫ u : I, g u = ∫₀¹ g`. -/
theorem integral_unitInterval_eq_intervalIntegral {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (g : ℝ → V) : ∫ u : I, g u = ∫ u in (0 : ℝ)..1, g u := by
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
    ← integral_subtype_comap measurableSet_Icc]
  rfl

/-- **The ray integral** `J_p f(x) = ∫₀¹ 2uᵖ f(u² x) du`: the operator `I_s f(x) = ∫₀¹ f(t x) t^{s−1} dt` of
[MR02, (1), p. 1544] with `s = (p + 1)/2`, after `t = u²`, which makes the weight continuous for every
`s ∈ ½ℕ`, `s > 0`. -/
def rayIntegral (p : ℕ) (f : EuclideanPoint n → EuclideanCliffordAlgebra n) (x : EuclideanPoint n) :
    EuclideanCliffordAlgebra n :=
  (euclideanCliffordCoordinateEquiv n).symm
    (∫ u : I, (2 * (u : ℝ) ^ p) • cliffordCoordinates f ((u : ℝ) ^ 2 • x))

theorem cliffordCoordinates_rayIntegral (p : ℕ) (f : EuclideanPoint n → EuclideanCliffordAlgebra n)
    (x : EuclideanPoint n) :
    cliffordCoordinates (rayIntegral p f) x =
      ∫ u : I, (2 * (u : ℝ) ^ p) • cliffordCoordinates f ((u : ℝ) ^ 2 • x) := by
  rw [cliffordCoordinates_apply, rayIntegral, LinearEquiv.apply_symm_apply]

variable {Ω : Set (EuclideanPoint n)}

theorem starConvex_sq_smul_mem (hΩ : StarConvex ℝ 0 Ω) {x : EuclideanPoint n} (hx : x ∈ Ω)
    (u : I) : (u : ℝ) ^ 2 • x ∈ Ω :=
  hΩ.smul_mem hx (sq_nonneg _) (pow_le_one₀ u.2.1 u.2.2)

theorem continuous_rayIntegrand (hΩ : StarConvex ℝ 0 Ω)
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} (hf : ContinuousOn (cliffordCoordinates f) Ω)
    (p : ℕ) {x : EuclideanPoint n} (hx : x ∈ Ω) :
    Continuous fun u : I => (2 * (u : ℝ) ^ p) • cliffordCoordinates f ((u : ℝ) ^ 2 • x) :=
  (by fun_prop : Continuous fun u : I => 2 * (u : ℝ) ^ p).smul
    (hf.comp_continuous (by fun_prop) fun u => starConvex_sq_smul_mem hΩ hx u)

theorem integrable_rayIntegrand (hΩ : StarConvex ℝ 0 Ω)
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} (hf : ContinuousOn (cliffordCoordinates f) Ω)
    (p : ℕ) {x : EuclideanPoint n} (hx : x ∈ Ω) :
    Integrable fun u : I => (2 * (u : ℝ) ^ p) • cliffordCoordinates f ((u : ℝ) ^ 2 • x) :=
  (continuous_rayIntegrand hΩ hf p hx).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- `J_p f` is smooth on a star-like open set where `f` is. -/
theorem CliffordSmoothOn.rayIntegral (hΩo : IsOpen Ω) (hΩ : StarConvex ℝ 0 Ω)
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} (hf : CliffordSmoothOn f Ω) (p : ℕ) :
    CliffordSmoothOn (CliffordAnalysis.rayIntegral p f) Ω := by
  rw [cliffordSmoothOn_iff, contDiffOn_pi]
  intro s
  obtain ⟨K, hKdef⟩ : ∃ K : EuclideanPoint n × ℝ → ℝ,
      K = fun q => 2 * q.2 ^ p * cliffordCoordinates f (q.2 ^ 2 • q.1) s := ⟨_, rfl⟩
  have hm : ContDiff ℝ ∞ fun q : EuclideanPoint n × ℝ => q.2 ^ 2 • q.1 := by fun_prop
  have hW : IsOpen {q : EuclideanPoint n × ℝ | q.2 ^ 2 • q.1 ∈ Ω} := hΩo.preimage hm.continuous
  have hK : ContDiffOn ℝ ∞ K {q : EuclideanPoint n × ℝ | q.2 ^ 2 • q.1 ∈ Ω} := by
    rw [hKdef]
    have h2 : ContDiffOn ℝ ∞ (fun q : EuclideanPoint n × ℝ => cliffordCoordinates f (q.2 ^ 2 • q.1) s)
        {q : EuclideanPoint n × ℝ | q.2 ^ 2 • q.1 ∈ Ω} :=
      (ContinuousLinearMap.proj s : EuclideanCliffordCoordinates n →L[ℝ] ℝ).contDiff.comp_contDiffOn
        (hf.comp hm.contDiffOn fun q hq => hq)
    exact ((by fun_prop : ContDiff ℝ ∞ fun q : EuclideanPoint n × ℝ => 2 * q.2 ^ p).contDiffOn).mul h2
  have h := contDiffOn_integral_of_contDiffOn (μ := (volume : Measure I)) hW hK (j := Subtype.val)
    continuous_subtype_val (c := fun _ => (1 : ℝ)) continuous_const hΩo
    (fun x hx u => starConvex_sq_smul_mem hΩ hx u)
  refine h.congr fun x hx => ?_
  rw [cliffordCoordinates_rayIntegral]
  have := (ContinuousLinearMap.proj s : EuclideanCliffordCoordinates n →L[ℝ] ℝ).integral_comp_comm
    (integrable_rayIntegrand hΩ hf.continuousOn p hx)
  simp only [ContinuousLinearMap.proj_apply] at this
  rw [← this]
  simp [hKdef]

/-- **Differentiation under the ray integral**: `d(J_p f)(x) = ∫ 2uᵖ df(u² x) ∘ (u² ·) du`. -/
theorem hasFDerivAt_rayIntegral (hΩo : IsOpen Ω) (hΩ : StarConvex ℝ 0 Ω)
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} (hf : CliffordContDiffOn 1 f Ω) (p : ℕ)
    {x : EuclideanPoint n} (hx : x ∈ Ω) :
    HasFDerivAt (cliffordCoordinates (rayIntegral p f))
      (∫ u : I, (2 * (u : ℝ) ^ p) • ((fderiv ℝ (cliffordCoordinates f) ((u : ℝ) ^ 2 • x)).comp
        (((u : ℝ) ^ 2) • ContinuousLinearMap.id ℝ (EuclideanPoint n)))) x := by
  have heq : cliffordCoordinates (rayIntegral p f) = fun y =>
      ∫ u : I, (2 * (u : ℝ) ^ p) • cliffordCoordinates f ((u : ℝ) ^ 2 • y) :=
    funext (cliffordCoordinates_rayIntegral p f)
  rw [heq]
  have hdf : ContinuousOn (fderiv ℝ (cliffordCoordinates f)) Ω :=
    hf.continuousOn_fderiv_of_isOpen hΩo (by simp)
  refine hasFDerivAt_integral_of_continuousOn (μ := (volume : Measure I)) (U := Ω)
    (F' := fun y (u : I) => (2 * (u : ℝ) ^ p) • ((fderiv ℝ (cliffordCoordinates f) ((u : ℝ) ^ 2 • y)).comp
      (((u : ℝ) ^ 2) • ContinuousLinearMap.id ℝ (EuclideanPoint n)))) hΩo
    (fun y hy => continuous_rayIntegrand hΩ hf.continuousOn p hy) ?_ ?_ hx
  · refine ((by fun_prop : Continuous fun q : EuclideanPoint n × I =>
      2 * (q.2 : ℝ) ^ p).continuousOn).smul ?_
    refine (hdf.comp (by fun_prop : Continuous fun q : EuclideanPoint n × I =>
      (q.2 : ℝ) ^ 2 • q.1).continuousOn
        fun q hq => starConvex_sq_smul_mem hΩ (Set.mem_prod.1 hq).1 q.2).clm_comp ?_
    exact (by fun_prop : Continuous fun q : EuclideanPoint n × I =>
      ((q.2 : ℝ) ^ 2) • ContinuousLinearMap.id ℝ (EuclideanPoint n)).continuousOn
  · intro y hy u
    have hmem := starConvex_sq_smul_mem hΩ hy u
    have h1 : HasFDerivAt (cliffordCoordinates f)
        (fderiv ℝ (cliffordCoordinates f) ((u : ℝ) ^ 2 • y)) ((u : ℝ) ^ 2 • y) :=
      ((hf.contDiffAt (hΩo.mem_nhds hmem)).differentiableAt (by simp)).hasFDerivAt
    have h2 : HasFDerivAt (fun y : EuclideanPoint n => (u : ℝ) ^ 2 • y)
        (((u : ℝ) ^ 2) • ContinuousLinearMap.id ℝ (EuclideanPoint n)) y :=
      ((ContinuousLinearMap.id ℝ (EuclideanPoint n)).hasFDerivAt.const_smul ((u : ℝ) ^ 2))
    exact (h1.comp y h2).const_smul (2 * (u : ℝ) ^ p)

theorem differentiableAt_rayIntegral (hΩo : IsOpen Ω) (hΩ : StarConvex ℝ 0 Ω)
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} (hf : CliffordContDiffOn 1 f Ω) (p : ℕ)
    {x : EuclideanPoint n} (hx : x ∈ Ω) :
    DifferentiableAt ℝ (cliffordCoordinates (rayIntegral p f)) x :=
  (hasFDerivAt_rayIntegral hΩo hΩ hf p hx).differentiableAt

theorem integrable_rayIntegral_fderiv (hΩo : IsOpen Ω) (hΩ : StarConvex ℝ 0 Ω)
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} (hf : CliffordContDiffOn 1 f Ω) (p : ℕ)
    {x : EuclideanPoint n} (hx : x ∈ Ω) :
    Integrable fun u : I => (2 * (u : ℝ) ^ p) •
      ((fderiv ℝ (cliffordCoordinates f) ((u : ℝ) ^ 2 • x)).comp
        (((u : ℝ) ^ 2) • ContinuousLinearMap.id ℝ (EuclideanPoint n))) := by
  have hdf : ContinuousOn (fderiv ℝ (cliffordCoordinates f)) Ω :=
    hf.continuousOn_fderiv_of_isOpen hΩo (by simp)
  refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)
  refine (by fun_prop : Continuous fun u : I => 2 * (u : ℝ) ^ p).smul ?_
  exact (hdf.comp_continuous (by fun_prop) fun u => starConvex_sq_smul_mem hΩ hx u).clm_comp (by fun_prop)

/-- **`∂ᵢ J_p f = J_{p+2} ∂ᵢ f`**. -/
theorem smoothPartial_rayIntegral_of_cliffordContDiffOn (hΩo : IsOpen Ω) (hΩ : StarConvex ℝ 0 Ω)
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} (hf : CliffordContDiffOn 1 f Ω) (p : ℕ)
    (i : Fin n) {x : EuclideanPoint n} (hx : x ∈ Ω) :
    smoothPartial i (rayIntegral p f) x = rayIntegral (p + 2) (smoothPartial i f) x := by
  apply (euclideanCliffordCoordinateEquiv n).injective
  rw [← cliffordCoordinates_apply, cliffordCoordinates_smoothPartial_apply i _ x
      (differentiableAt_rayIntegral hΩo hΩ hf p hx), (hasFDerivAt_rayIntegral hΩo hΩ hf p hx).fderiv,
    ContinuousLinearMap.integral_apply (integrable_rayIntegral_fderiv hΩo hΩ hf p hx),
    ← cliffordCoordinates_apply, cliffordCoordinates_rayIntegral]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  dsimp only
  have hmem := starConvex_sq_smul_mem hΩ hx u
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, map_smul, smul_smul]
  rw [cliffordCoordinates_smoothPartial_apply i f _
    ((hf.contDiffAt (hΩo.mem_nhds hmem)).differentiableAt (by simp)), pow_add]
  congr 1
  ring

/-- **`E J_p f = J_p E f`**. -/
theorem smoothEuler_rayIntegral_of_cliffordContDiffOn (hΩo : IsOpen Ω) (hΩ : StarConvex ℝ 0 Ω)
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} (hf : CliffordContDiffOn 1 f Ω) (p : ℕ)
    {x : EuclideanPoint n} (hx : x ∈ Ω) :
    smoothEuler (rayIntegral p f) x = rayIntegral p (smoothEuler f) x := by
  apply (euclideanCliffordCoordinateEquiv n).injective
  rw [cliffordCoordinates_smoothEuler_apply (differentiableAt_rayIntegral hΩo hΩ hf p hx),
    (hasFDerivAt_rayIntegral hΩo hΩ hf p hx).fderiv,
    ContinuousLinearMap.integral_apply (integrable_rayIntegral_fderiv hΩo hΩ hf p hx),
    ← cliffordCoordinates_apply, cliffordCoordinates_rayIntegral]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  dsimp only
  have hmem := starConvex_sq_smul_mem hΩ hx u
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply]
  rw [cliffordCoordinates_apply (smoothEuler f), cliffordCoordinates_smoothEuler_apply
    ((hf.contDiffAt (hΩo.mem_nhds hmem)).differentiableAt (by simp))]

/-- `J_p` is real-linear. -/
theorem rayIntegral_smul_add (hΩ : StarConvex ℝ 0 Ω)
    {f g : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hf : ContinuousOn (cliffordCoordinates f) Ω) (hg : ContinuousOn (cliffordCoordinates g) Ω)
    (c : ℝ) (p : ℕ) {x : EuclideanPoint n} (hx : x ∈ Ω) :
    rayIntegral p (fun y => c • f y + g y) x = c • rayIntegral p f x + rayIntegral p g x := by
  apply (euclideanCliffordCoordinateEquiv n).injective
  have h1 : Integrable fun u : I => c • ((2 * (u : ℝ) ^ p) • cliffordCoordinates f ((u : ℝ) ^ 2 • x)) :=
    (integrable_rayIntegrand hΩ hf p hx).smul c
  rw [map_add, map_smul, ← cliffordCoordinates_apply, ← cliffordCoordinates_apply,
    ← cliffordCoordinates_apply, cliffordCoordinates_rayIntegral, cliffordCoordinates_rayIntegral,
    cliffordCoordinates_rayIntegral, ← integral_smul, ← integral_add h1 (integrable_rayIntegrand hΩ hg p hx)]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only [cliffordCoordinates_apply, map_add, map_smul, smul_add]
  rw [smul_comm]

/-- `J_p (c f) = c J_p f`, at every point. -/
theorem rayIntegral_const_smul (c : ℝ) (p : ℕ) (f : EuclideanPoint n → EuclideanCliffordAlgebra n)
    (x : EuclideanPoint n) : rayIntegral p (fun y => c • f y) x = c • rayIntegral p f x := by
  unfold rayIntegral
  rw [← LinearEquiv.map_smul, ← integral_smul]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only [cliffordCoordinates_apply, map_smul]
  exact smul_comm _ _ _

/-- `J_p` commutes with the pointwise real-linear maps. -/
theorem rayIntegral_comp_linearMap (hΩ : StarConvex ℝ 0 Ω)
    (L : EuclideanCliffordAlgebra n →ₗ[ℝ] EuclideanCliffordAlgebra n)
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hf : ContinuousOn (cliffordCoordinates f) Ω) (p : ℕ) {x : EuclideanPoint n} (hx : x ∈ Ω) :
    rayIntegral p (fun y => L (f y)) x = L (rayIntegral p f x) := by
  apply (euclideanCliffordCoordinateEquiv n).injective
  rw [← cliffordCoordinates_apply, cliffordCoordinates_rayIntegral, cliffordCoordinates_comp_linearMap]
  have h := (cliffordCoordinateMap L).integral_comp_comm (integrable_rayIntegrand hΩ hf p hx)
  simp only [map_smul] at h
  rw [h, ← cliffordCoordinates_rayIntegral]
  simp [cliffordCoordinateMap, cliffordCoordinates_apply]

/-- `J_p` commutes with left multiplications. -/
theorem rayIntegral_sum_clifford_smul (hΩ : StarConvex ℝ 0 Ω) {ι : Type*} (t : Finset ι)
    (a : ι → EuclideanCliffordAlgebra n) {g : ι → EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hg : ∀ i, ContinuousOn (cliffordCoordinates (g i)) Ω) (p : ℕ) {x : EuclideanPoint n}
    (hx : x ∈ Ω) :
    rayIntegral p (fun y => ∑ i ∈ t, a i • g i y) x = ∑ i ∈ t, a i • rayIntegral p (g i) x := by
  apply (euclideanCliffordCoordinateEquiv n).injective
  set L : ι → EuclideanCliffordCoordinates n →L[ℝ] EuclideanCliffordCoordinates n :=
    fun i => cliffordCoordinateMap (LinearMap.mulLeft ℝ (a i)) with hLdef
  have hL : ∀ i (v : EuclideanCliffordAlgebra n), euclideanCliffordCoordinateEquiv n (a i • v) =
      L i (euclideanCliffordCoordinateEquiv n v) :=
    fun i v => by rw [hLdef, cliffordCoordinateMap_apply]; rfl
  have hint : ∀ i ∈ t, Integrable fun u : I =>
      L i ((2 * (u : ℝ) ^ p) • cliffordCoordinates (g i) ((u : ℝ) ^ 2 • x)) :=
    fun i _ => (L i).integrable_comp (integrable_rayIntegrand hΩ (hg i) p hx)
  calc euclideanCliffordCoordinateEquiv n (rayIntegral p (fun y => ∑ i ∈ t, a i • g i y) x)
      = ∫ u : I, ∑ i ∈ t, L i ((2 * (u : ℝ) ^ p) • cliffordCoordinates (g i) ((u : ℝ) ^ 2 • x)) := by
        rw [← cliffordCoordinates_apply, cliffordCoordinates_rayIntegral]
        refine integral_congr_ae (Eventually.of_forall fun u => ?_)
        simp only [cliffordCoordinates_apply, map_sum, hL, Finset.smul_sum, map_smul]
    _ = ∑ i ∈ t, ∫ u : I, L i ((2 * (u : ℝ) ^ p) • cliffordCoordinates (g i) ((u : ℝ) ^ 2 • x)) :=
        integral_finsetSum _ hint
    _ = _ := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hL, ← cliffordCoordinates_apply, cliffordCoordinates_rayIntegral,
          ContinuousLinearMap.integral_comp_comm _ (integrable_rayIntegrand hΩ (hg i) p hx)]

/-- The coordinate derivatives of a `C¹` function on an open set are continuous there. -/
theorem continuousOn_smoothPartial_of_cliffordContDiffOn (hΩo : IsOpen Ω)
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} (hf : CliffordContDiffOn 1 f Ω) (i : Fin n) :
    ContinuousOn (cliffordCoordinates (smoothPartial i f)) Ω := by
  have hdf : ContinuousOn (fderiv ℝ (cliffordCoordinates f)) Ω :=
    hf.continuousOn_fderiv_of_isOpen hΩo (by simp)
  refine (hdf.clm_apply (continuousOn_const (c := standardBasisVector i))).congr fun y hy => ?_
  exact cliffordCoordinates_smoothPartial_apply i f y
    ((hf.contDiffAt (hΩo.mem_nhds hy)).differentiableAt (by simp))

/-- **`D J_p f = J_{p+2} D f`**: the Dirac operator passes through the ray integral, raising the
weight ([MR02, (14), p. 1547], `I_{s+1} D = D I_s`). -/
theorem smoothDirac_rayIntegral_of_cliffordContDiffOn (hΩo : IsOpen Ω) (hΩ : StarConvex ℝ 0 Ω)
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} (hf : CliffordContDiffOn 1 f Ω) (p : ℕ)
    {x : EuclideanPoint n} (hx : x ∈ Ω) :
    smoothDirac (rayIntegral p f) x = rayIntegral (p + 2) (smoothDirac f) x := by
  rw [show smoothDirac f = fun y => ∑ i, ιₙ (standardBasisVector i) • smoothPartial i f y from rfl,
    show smoothDirac (rayIntegral p f) x =
      ∑ i, ιₙ (standardBasisVector i) • smoothPartial i (rayIntegral p f) x from rfl,
    rayIntegral_sum_clifford_smul hΩ _ _
    (fun i => continuousOn_smoothPartial_of_cliffordContDiffOn hΩo hf i) _ hx]
  exact Finset.sum_congr rfl fun i _ => by
    rw [smoothPartial_rayIntegral_of_cliffordContDiffOn hΩo hΩ hf p i hx]

/-- The Euler operator of a function `C¹` on an open set is continuous there. -/
theorem continuousOn_smoothEuler (hΩo : IsOpen Ω) {f : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hf : CliffordContDiffOn 1 f Ω) : ContinuousOn (cliffordCoordinates (smoothEuler f)) Ω := by
  have hdf : ContinuousOn (fderiv ℝ (cliffordCoordinates f)) Ω :=
    hf.continuousOn_fderiv_of_isOpen hΩo (by simp)
  refine (hdf.clm_apply continuousOn_id).congr fun y hy => ?_
  rw [cliffordCoordinates_apply, cliffordCoordinates_smoothEuler_apply
    ((hf.contDiffAt (hΩo.mem_nhds hy)).differentiableAt (by simp))]
  rfl

/-- **`J_p (s + E) f = f`**, `s = (p + 1)/2`: the fundamental theorem of calculus for
`u ↦ u^{p+1} f(u² x)` ([MR02, Lemma 3.1, p. 1546], `I_s R_s = I`). -/
theorem rayIntegral_smul_add_smoothEuler_of_cliffordContDiffOn (hΩo : IsOpen Ω) (hΩ : StarConvex ℝ 0 Ω)
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} (hf : CliffordContDiffOn 1 f Ω) (p : ℕ)
    {x : EuclideanPoint n} (hx : x ∈ Ω) :
    rayIntegral p (fun y => (((p : ℝ) + 1) / 2) • f y + smoothEuler f y) x = f x := by
  apply (euclideanCliffordCoordinateEquiv n).injective
  have hcg : ContinuousOn (cliffordCoordinates fun y => (((p : ℝ) + 1) / 2) • f y + smoothEuler f y)
      Ω := by
    have h : cliffordCoordinates (fun y => (((p : ℝ) + 1) / 2) • f y + smoothEuler f y) =
        fun y => (((p : ℝ) + 1) / 2) • cliffordCoordinates f y +
          cliffordCoordinates (smoothEuler f) y := by
      funext y; simp [cliffordCoordinates_apply]
    rw [h]
    exact (hf.continuousOn.const_smul (((p : ℝ) + 1) / 2)).add (continuousOn_smoothEuler hΩo hf)
  have hmem : ∀ u ∈ uIcc (0 : ℝ) 1, u ^ 2 • x ∈ Ω := fun u hu => by
    rw [uIcc_of_le zero_le_one] at hu
    exact hΩ.smul_mem hx (sq_nonneg _) (pow_le_one₀ hu.1 hu.2)
  rw [← cliffordCoordinates_apply, cliffordCoordinates_rayIntegral,
    integral_unitInterval_eq_intervalIntegral (fun u => (2 * u ^ p) •
      cliffordCoordinates (fun y => (((p : ℝ) + 1) / 2) • f y + smoothEuler f y) (u ^ 2 • x))]
  have hderiv : ∀ u ∈ uIcc (0 : ℝ) 1, HasDerivAt
      (fun u : ℝ => u ^ (p + 1) • cliffordCoordinates f (u ^ 2 • x))
      ((2 * u ^ p) •
        cliffordCoordinates (fun y => (((p : ℝ) + 1) / 2) • f y + smoothEuler f y) (u ^ 2 • x)) u := by
    intro u hu
    have hd := (hf.contDiffAt (hΩo.mem_nhds (hmem u hu))).differentiableAt (by simp)
    have h1 := hd.hasFDerivAt
    have h2 : HasDerivAt (fun u : ℝ => u ^ 2 • x) ((2 * u) • x) u := by
      simpa using (hasDerivAt_pow 2 u).smul_const x
    have h4 := (hasDerivAt_pow (p + 1) u).smul (h1.comp_hasDerivAt u h2)
    refine h4.congr_deriv ?_
    simp only [cliffordCoordinates_apply, map_add, map_smul]
    rw [← cliffordCoordinates_apply, cliffordCoordinates_smoothEuler_apply hd, map_smul]
    simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, Function.comp_apply]
    module
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((((continuous_const.mul (continuous_pow p)).continuousOn).smul
      (hcg.comp ((continuous_pow 2).smul continuous_const).continuousOn hmem)).intervalIntegrable)]
  simp [cliffordCoordinates_apply]

/-- **`(s + E) J_p f = f`**, `s = (p + 1)/2` ([MR02, Lemma 3.1, p. 1546], `R_s I_s = I`). -/
theorem smul_rayIntegral_add_smoothEuler_of_cliffordContDiffOn (hΩo : IsOpen Ω) (hΩ : StarConvex ℝ 0 Ω)
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} (hf : CliffordContDiffOn 1 f Ω) (p : ℕ)
    {x : EuclideanPoint n} (hx : x ∈ Ω) :
    (((p : ℝ) + 1) / 2) • rayIntegral p f x + smoothEuler (rayIntegral p f) x = f x := by
  rw [smoothEuler_rayIntegral_of_cliffordContDiffOn hΩo hΩ hf p hx, ← rayIntegral_smul_add hΩ
    hf.continuousOn (continuousOn_smoothEuler hΩo hf) _ p hx,
    rayIntegral_smul_add_smoothEuler_of_cliffordContDiffOn hΩo hΩ hf p hx]

/-- `∂ᵢ J_p f = J_{p+2} ∂ᵢ f`, `f` smooth. -/
theorem smoothPartial_rayIntegral (hΩo : IsOpen Ω) (hΩ : StarConvex ℝ 0 Ω)
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} (hf : CliffordSmoothOn f Ω) (p : ℕ)
    (i : Fin n) {x : EuclideanPoint n} (hx : x ∈ Ω) :
    smoothPartial i (rayIntegral p f) x = rayIntegral (p + 2) (smoothPartial i f) x :=
  smoothPartial_rayIntegral_of_cliffordContDiffOn hΩo hΩ (hf.cliffordContDiffOn 1) p i hx

/-- `E J_p f = J_p E f`, `f` smooth. -/
theorem smoothEuler_rayIntegral (hΩo : IsOpen Ω) (hΩ : StarConvex ℝ 0 Ω)
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} (hf : CliffordSmoothOn f Ω) (p : ℕ)
    {x : EuclideanPoint n} (hx : x ∈ Ω) :
    smoothEuler (rayIntegral p f) x = rayIntegral p (smoothEuler f) x :=
  smoothEuler_rayIntegral_of_cliffordContDiffOn hΩo hΩ (hf.cliffordContDiffOn 1) p hx

/-- `D J_p f = J_{p+2} D f`, `f` smooth ([MR02, (14), p. 1547]). -/
theorem smoothDirac_rayIntegral (hΩo : IsOpen Ω) (hΩ : StarConvex ℝ 0 Ω)
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} (hf : CliffordSmoothOn f Ω) (p : ℕ)
    {x : EuclideanPoint n} (hx : x ∈ Ω) :
    smoothDirac (rayIntegral p f) x = rayIntegral (p + 2) (smoothDirac f) x :=
  smoothDirac_rayIntegral_of_cliffordContDiffOn hΩo hΩ (hf.cliffordContDiffOn 1) p hx

/-- `J_p (s + E) f = f`, `f` smooth ([MR02, Lemma 3.1, p. 1546]). -/
theorem rayIntegral_smul_add_smoothEuler (hΩo : IsOpen Ω) (hΩ : StarConvex ℝ 0 Ω)
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} (hf : CliffordSmoothOn f Ω) (p : ℕ)
    {x : EuclideanPoint n} (hx : x ∈ Ω) :
    rayIntegral p (fun y => (((p : ℝ) + 1) / 2) • f y + smoothEuler f y) x = f x :=
  rayIntegral_smul_add_smoothEuler_of_cliffordContDiffOn hΩo hΩ (hf.cliffordContDiffOn 1) p hx

/-- `(s + E) J_p f = f`, `f` smooth ([MR02, Lemma 3.1, p. 1546]). -/
theorem smul_rayIntegral_add_smoothEuler (hΩo : IsOpen Ω) (hΩ : StarConvex ℝ 0 Ω)
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} (hf : CliffordSmoothOn f Ω) (p : ℕ)
    {x : EuclideanPoint n} (hx : x ∈ Ω) :
    (((p : ℝ) + 1) / 2) • rayIntegral p f x + smoothEuler (rayIntegral p f) x = f x :=
  smul_rayIntegral_add_smoothEuler_of_cliffordContDiffOn hΩo hΩ (hf.cliffordContDiffOn 1) p hx

/-! ### Along one segment, at `C¹` and `C²`: [MR02, Lemmas 3.1–3.2 and (14)] -/

/-- `[0, y] ⊆ Ω` iff `t y ∈ Ω` for `t ∈ [0, 1]`. -/
theorem segment_zero_subset_iff {y : EuclideanPoint n} :
    segment ℝ 0 y ⊆ Ω ↔ ∀ t ∈ Icc (0 : ℝ) 1, t • y ∈ Ω := by
  simp only [segment_eq_image, smul_zero, zero_add, image_subset_iff]
  exact Iff.rfl

/-- The points `y` with `[0, y] ⊆ Ω` form an open set when `Ω` is open: the tube lemma over the
compact `[0, 1]`. -/
theorem isOpen_setOf_segment_subset (hΩo : IsOpen Ω) :
    IsOpen {y : EuclideanPoint n | segment ℝ 0 y ⊆ Ω} := by
  simp_rw [segment_zero_subset_iff]
  refine isOpen_iff_mem_nhds.2 fun y hy => ?_
  exact isCompact_Icc.eventually_forall_of_forall_eventually fun t ht =>
    ((continuous_snd.smul continuous_fst).continuousAt (x := (y, t))).preimage_mem_nhds
      (hΩo.mem_nhds (hy t ht))

/-- The points `y` with `[0, y] ⊆ Ω` form a set star-like with centre `0`. -/
theorem starConvex_setOf_segment_subset :
    StarConvex ℝ 0 {y : EuclideanPoint n | segment ℝ 0 y ⊆ Ω} := by
  intro y hy a b ha hb hab
  simp only [mem_ofPred_eq, smul_zero, zero_add, segment_zero_subset_iff] at hy ⊢
  intro t ht
  rw [smul_smul]
  exact hy _ ⟨mul_nonneg ht.1 hb, by nlinarith [ht.1, ht.2]⟩

theorem setOf_segment_subset_subset : {y : EuclideanPoint n | segment ℝ 0 y ⊆ Ω} ⊆ Ω :=
  fun y hy => hy (right_mem_segment ℝ 0 y)

/-- **[MR02, Lemma 3.1], p. 1546**, for `s = (p + 1)/2`: if `Ω ⊇ [0, x]` is open and `f ∈ C¹(Ω)`,
then `f(x) = I_s R_s f(x) = R_s I_s f(x)`, `R_s = s + E`: the lemmas on the star-like
`{y : [0, y] ⊆ Ω}`. -/
theorem rayIntegral_smul_add_smoothEuler_of_segment_subset (hΩo : IsOpen Ω) {x : EuclideanPoint n}
    (hx : segment ℝ 0 x ⊆ Ω) {f : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hf : CliffordContDiffOn 1 f Ω) (p : ℕ) :
    rayIntegral p (fun y => (((p : ℝ) + 1) / 2) • f y + smoothEuler f y) x = f x ∧
      (((p : ℝ) + 1) / 2) • rayIntegral p f x + smoothEuler (rayIntegral p f) x = f x :=
  ⟨rayIntegral_smul_add_smoothEuler_of_cliffordContDiffOn (isOpen_setOf_segment_subset hΩo)
      starConvex_setOf_segment_subset (hf.mono setOf_segment_subset_subset) p hx,
    smul_rayIntegral_add_smoothEuler_of_cliffordContDiffOn (isOpen_setOf_segment_subset hΩo)
      starConvex_setOf_segment_subset (hf.mono setOf_segment_subset_subset) p hx⟩

/-- **[MR02, (14)], p. 1547**, for `s = (p + 1)/2`: if `Ω ⊇ [0, x]` is open and `f ∈ C¹(Ω)`, then
`I_{s+1} D f(x) = D I_s f(x)`. -/
theorem rayIntegral_smoothDirac_of_segment_subset (hΩo : IsOpen Ω) {x : EuclideanPoint n}
    (hx : segment ℝ 0 x ⊆ Ω) {f : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hf : CliffordContDiffOn 1 f Ω) (p : ℕ) :
    rayIntegral (p + 2) (smoothDirac f) x = smoothDirac (rayIntegral p f) x :=
  (smoothDirac_rayIntegral_of_cliffordContDiffOn (isOpen_setOf_segment_subset hΩo)
    starConvex_setOf_segment_subset (hf.mono setOf_segment_subset_subset) p hx).symm

/-- **[MR02, Lemma 3.2, (13)], p. 1547**: `D R_s f = R_{s+1} D f`, `R_s = s + E`, for `f` `C²` on an
open `Ω` — from `[E, D] = −D` (`CliffordContDiffOn.smoothEuler_smoothDirac_eqOn`). -/
theorem smoothDirac_smul_add_smoothEuler (hΩo : IsOpen Ω)
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} (hf : CliffordContDiffOn 2 f Ω) (s : ℝ)
    {x : EuclideanPoint n} (hx : x ∈ Ω) :
    smoothDirac (fun y => s • f y + smoothEuler f y) x =
      (s + 1) • smoothDirac f x + smoothEuler (smoothDirac f) x := by
  obtain ⟨g, hg, hfg⟩ := hf.exists_cliffordContDiff_eventuallyEq hΩo hx
  have hR : (fun y => s • f y + smoothEuler f y) =ᶠ[𝓝 x] fun y => s • g y + smoothEuler g y := by
    filter_upwards [Filter.Eventually.eventually_nhds hfg] with y hy
    rw [Filter.EventuallyEq.eq_of_nhds hy, smoothEuler_congr_of_eventuallyEq hy]
  have hD : smoothDirac f =ᶠ[𝓝 x] smoothDirac g := by
    filter_upwards [Filter.Eventually.eventually_nhds hfg] with y hy
    exact smoothDirac_congr_of_eventuallyEq hy
  have hg1 : DifferentiableAt ℝ (cliffordCoordinates g) x :=
    (show ContDiff ℝ 2 (cliffordCoordinates g) from hg).differentiable (by simp) x
  have hE1 : DifferentiableAt ℝ (cliffordCoordinates (smoothEuler g)) x :=
    (show ContDiff ℝ 1 (cliffordCoordinates (smoothEuler g)) from
      CliffordContDiff.smoothEuler (k := 1) hg).differentiable (by simp) x
  have hsg : DifferentiableAt ℝ (cliffordCoordinates fun y => s • g y) x := by
    have : cliffordCoordinates (fun y => s • g y) = s • cliffordCoordinates g := by
      funext y; simp [cliffordCoordinates_apply]
    rw [this]; exact hg1.const_smul s
  rw [smoothDirac_congr_of_eventuallyEq hR, smoothDirac_add_apply hsg hE1,
    smoothDirac_const_smul_apply hg1, smoothEuler_congr_of_eventuallyEq hD,
    smoothDirac_congr_of_eventuallyEq hfg, smoothEuler_smoothDirac_of_cliffordContDiff hg x]
  module

/-! ### `D` on `xʲ h`, `h` monogenic -/

/-- `xʲ h`. -/
def posPow (j : ℕ) (h : EuclideanPoint n → EuclideanCliffordAlgebra n) :
    EuclideanPoint n → EuclideanCliffordAlgebra n :=
  fun y => ιₙ y ^ j * h y

theorem posPow_zero (h : EuclideanPoint n → EuclideanCliffordAlgebra n) : posPow 0 h = h := by
  funext y; simp [posPow]

theorem posPow_succ (j : ℕ) (h : EuclideanPoint n → EuclideanCliffordAlgebra n) :
    posPow (j + 1) h = smoothPosition (posPow j h) := by
  funext y; simp only [posPow, smoothPosition, pow_succ', mul_assoc]

theorem CliffordSmoothOn.posPow {h : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hh : CliffordSmoothOn h Ω) (j : ℕ) : CliffordSmoothOn (CliffordAnalysis.posPow j h) Ω := by
  induction j with
  | zero => rwa [posPow_zero]
  | succ j ih => rw [posPow_succ]; exact cliffordSmoothOn_smoothPosition ih

/-- `E(xʲ h) = j xʲ h + xʲ E h`. -/
theorem smoothEuler_posPow (hΩo : IsOpen Ω) {h : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hh : CliffordSmoothOn h Ω) (j : ℕ) {y : EuclideanPoint n} (hy : y ∈ Ω) :
    smoothEuler (posPow j h) y = (j : ℝ) • posPow j h y + ιₙ y ^ j * smoothEuler h y := by
  induction j with
  | zero => simp [posPow_zero, posPow]
  | succ j ih =>
    rw [posPow_succ, (hh.posPow j).smoothEuler_smoothPosition_eqOn hΩo hy]
    dsimp only
    rw [ih, ← posPow_succ]
    simp only [posPow, mul_add, mul_smul_comm, ← mul_assoc, ← pow_succ', Nat.cast_succ]
    module

/-- The constants of `D(x^{j+1} h) = −xʲ(α_j h + β_j E h)`: `(n + j, 2)` for even `j`,
`(j + 1, 0)` for odd `j`. -/
def posPowDiracCoeff (n j : ℕ) : ℝ × ℝ :=
  if Even j then ((n : ℝ) + j, 2) else ((j : ℝ) + 1, 0)

/-- **`D(x^{j+1} h) = −xʲ(α_j h + β_j E h)`** for `h` monogenic on `Ω`: `D(x^{2m} h) = −2m x^{2m−1} h`
and `D(x^{2m+1} h) = −x^{2m}(n + 2m + 2E) h` ([MR02, (19)–(20), p. 1548], in the proof of Lemma 3.3), by
`D x + x D = −2E − n` and `[E, x] = x`. -/
theorem smoothDirac_posPow_succ (hΩo : IsOpen Ω) {h : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hh : CliffordSmoothOn h Ω) (hD : ∀ y ∈ Ω, smoothDirac h y = 0) (j : ℕ) {y : EuclideanPoint n}
    (hy : y ∈ Ω) :
    smoothDirac (posPow (j + 1) h) y = -(ιₙ y ^ j * ((posPowDiracCoeff n j).1 • h y +
      (posPowDiracCoeff n j).2 • smoothEuler h y)) := by
  induction j with
  | zero =>
    have h0 := hh.smoothDirac_smoothPosition_add_eqOn hΩo hy
    simp only [hD y hy, mul_zero, add_zero] at h0
    rw [posPow_succ, posPow_zero, h0]
    have he0 : Even 0 := ⟨0, rfl⟩
    simp only [posPowDiracCoeff, he0, ite_true, pow_zero, one_mul, Nat.cast_zero, add_zero]
    module
  | succ j ih =>
    have h0 := (hh.posPow (j + 1)).smoothDirac_smoothPosition_add_eqOn hΩo hy
    simp only at h0
    rw [ih, smoothEuler_posPow hΩo hh _ hy] at h0
    rw [posPow_succ, eq_sub_of_add_eq h0]
    simp only [posPow, mul_add, mul_neg, mul_smul_comm, ← mul_assoc, ← pow_succ', Nat.cast_succ]
    rcases Nat.even_or_odd j with hj | hj
    · have hj' : ¬Even (j + 1) := Nat.not_even_iff_odd.2 hj.add_one
      simp only [posPowDiracCoeff, hj, hj', ite_true, ite_false]
      module
    · have hj' : Even (j + 1) := hj.add_one
      have hj'' : ¬Even j := Nat.not_even_iff_odd.2 hj
      simp only [posPowDiracCoeff, hj', hj'', ite_true, ite_false]
      module

/-! ### Almansi's decomposition -/

theorem rayIntegral_eq_zero {g : EuclideanPoint n → EuclideanCliffordAlgebra n} (hΩ : StarConvex ℝ 0 Ω)
    (hg : ∀ y ∈ Ω, g y = 0) (p : ℕ) {x : EuclideanPoint n} (hx : x ∈ Ω) : rayIntegral p g x = 0 := by
  rw [rayIntegral]
  have h : (fun u : I => (2 * (u : ℝ) ^ p) • cliffordCoordinates g ((u : ℝ) ^ 2 • x)) = fun _ => 0 := by
    funext u
    simp [cliffordCoordinates_apply, hg _ (starConvex_sq_smul_mem hΩ hx u)]
  rw [h, integral_zero, map_zero]

/-- The Euler operator keeps smoothness on an open set. -/
theorem cliffordSmoothOn_smoothEuler (hΩo : IsOpen Ω) {f : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hf : CliffordSmoothOn f Ω) : CliffordSmoothOn (smoothEuler f) Ω := by
  rw [cliffordSmoothOn_iff]
  have h : cliffordCoordinates (smoothEuler f) =
      fun y => ∑ i, y i • cliffordCoordinates (smoothPartial i f) y := by
    funext y; simp [smoothEuler, cliffordCoordinates_apply, map_sum, map_smul]
  rw [h]
  exact ContDiffOn.sum fun i _ => ((contDiff_apply ℝ (fun _ => ℝ) i).contDiffOn).smul (hf.smoothPartial hΩo i)

/-- A function vanishing on an open set has `D` and `E` vanishing there. -/
theorem smoothDirac_eq_zero_of_eqOn_zero (hΩo : IsOpen Ω)
    {g : EuclideanPoint n → EuclideanCliffordAlgebra n} (hg : ∀ y ∈ Ω, g y = 0) {y : EuclideanPoint n}
    (hy : y ∈ Ω) : smoothDirac g y = 0 ∧ smoothEuler g y = 0 := by
  have hev : g =ᶠ[𝓝 y] fun _ => 0 := Filter.eventually_of_mem (hΩo.mem_nhds hy) fun z hz => hg z hz
  rw [smoothDirac_congr_of_eventuallyEq hev, smoothEuler_congr_of_eventuallyEq hev]
  have hz : (euclideanCliffordCoordinateEquiv n).symm (fun _ => 0) = 0 := by
    rw [← Pi.zero_def, map_zero]
  simp [smoothDirac, smoothEuler, smoothPartial, hz]

/-- **Solving `D(x^{j+1} h) = xʲ g`** with `h` monogenic, for `g` monogenic on a star-like `Ω`,
`n ≥ 1`: `h = −g/(j + 1)` for odd `j`, and for even `j`, `h = J_{n+j−1}(−g/2)`, the solution of
`(n + j)/2 · h + E h = −g/2` ([MR02, Lemma 3.3, p. 1547], one step at a time). -/
theorem exists_monogenic_smoothDirac_posPow (hn : 0 < n) (hΩo : IsOpen Ω) (hΩ : StarConvex ℝ 0 Ω)
    {g : EuclideanPoint n → EuclideanCliffordAlgebra n} (hg : CliffordSmoothOn g Ω)
    (hgD : ∀ y ∈ Ω, smoothDirac g y = 0) (j : ℕ) :
    ∃ h : EuclideanPoint n → EuclideanCliffordAlgebra n, CliffordSmoothOn h Ω ∧
      (∀ y ∈ Ω, smoothDirac h y = 0) ∧ ∀ y ∈ Ω, smoothDirac (posPow (j + 1) h) y = posPow j g y := by
  have hcD : ∀ c : ℝ, ∀ y ∈ Ω, smoothDirac (fun z => c • g z) y = 0 := fun c y hy => by
    rw [smoothDirac_const_smul_apply (hg.differentiableAt hΩo hy), hgD y hy, smul_zero]
  rcases Nat.even_or_odd j with hj | hj
  · set p := n + j - 1
    have hp : (p : ℝ) + 1 = n + j := by
      have : 1 ≤ n + j := by omega
      simp only [p]; push_cast [Nat.cast_sub this]; ring
    have hsm := (hg.real_smul (-1 / 2 : ℝ)).rayIntegral hΩo hΩ p
    have hmono : ∀ y ∈ Ω, smoothDirac (rayIntegral p fun z => (-1 / 2 : ℝ) • g z) y = 0 :=
      fun y hy => by
        rw [smoothDirac_rayIntegral hΩo hΩ (hg.real_smul _) p hy]
        exact rayIntegral_eq_zero hΩ (hcD _) _ hy
    refine ⟨_, hsm, hmono, fun y hy => ?_⟩
    have hE := smul_rayIntegral_add_smoothEuler hΩo hΩ (hg.real_smul (-1 / 2 : ℝ)) p hy
    rw [hp] at hE
    rw [smoothDirac_posPow_succ hΩo hsm hmono j hy]
    simp only [posPowDiracCoeff, hj, ite_true, posPow]
    have h2 : ((n : ℝ) + j) • rayIntegral p (fun z => (-1 / 2 : ℝ) • g z) y +
        (2 : ℝ) • smoothEuler (rayIntegral p fun z => (-1 / 2 : ℝ) • g z) y = -g y := by
      rw [show ((n : ℝ) + j) • rayIntegral p (fun z => (-1 / 2 : ℝ) • g z) y +
          (2 : ℝ) • smoothEuler (rayIntegral p fun z => (-1 / 2 : ℝ) • g z) y =
          (2 : ℝ) • ((((n : ℝ) + j) / 2) • rayIntegral p (fun z => (-1 / 2 : ℝ) • g z) y +
            smoothEuler (rayIntegral p fun z => (-1 / 2 : ℝ) • g z) y) by module, hE]
      module
    rw [h2, mul_neg, neg_neg]
  · have hj' : ¬Even j := Nat.not_even_iff_odd.2 hj
    have hsm := hg.real_smul (-1 / ((j : ℝ) + 1))
    refine ⟨_, hsm, hcD _, fun y hy => ?_⟩
    rw [smoothDirac_posPow_succ hΩo hsm (hcD _) j hy]
    simp only [posPowDiracCoeff, hj', ite_false, posPow, zero_smul, add_zero, smul_smul]
    have hj1 : (j : ℝ) + 1 ≠ 0 := by positivity
    rw [show ((j : ℝ) + 1) * (-1 / ((j : ℝ) + 1)) = -1 by field_simp, neg_one_smul, mul_neg, neg_neg]

/-- **Almansi's theorem for `D^k`, existence** [MR02, Theorem 2.1, p. 1544]: on a star-like open
`Ω ⊆ ℝⁿ`, `n ≥ 1`, a smooth `f` with `D^k f = 0` is `∑_{j<k} xʲ g_j` with `g_j` monogenic. By
induction on `k`: `D f = ∑_{j<k−1} xʲ g'_j`, each `xʲ g'_j = D(x^{j+1} h_j)`
(`exists_monogenic_smoothDirac_posPow`), and `f − ∑ x^{j+1} h_j` is monogenic. -/
theorem exists_eq_sum_posPow (hn : 0 < n) (hΩo : IsOpen Ω) (hΩ : StarConvex ℝ 0 Ω) (k : ℕ)
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} (hf : CliffordSmoothOn f Ω)
    (hk : ∀ y ∈ Ω, (smoothDirac^[k] f) y = 0) :
    ∃ g : ℕ → EuclideanPoint n → EuclideanCliffordAlgebra n,
      (∀ j < k, CliffordSmoothOn (g j) Ω ∧ ∀ y ∈ Ω, smoothDirac (g j) y = 0) ∧
      ∀ y ∈ Ω, f y = ∑ j ∈ Finset.range k, posPow j (g j) y := by
  induction k generalizing f with
  | zero => exact ⟨fun _ => 0, fun j hj => absurd hj (Nat.not_lt_zero _), fun y hy => by simpa using hk y hy⟩
  | succ k ih =>
    obtain ⟨g, hg, hDf⟩ := ih (hf.smoothDirac hΩo) (fun y hy => by
      rw [← Function.iterate_succ_apply]; exact hk y hy)
    have hsol : ∀ j, ∃ h : EuclideanPoint n → EuclideanCliffordAlgebra n,
        j < k → CliffordSmoothOn h Ω ∧ (∀ y ∈ Ω, smoothDirac h y = 0) ∧
          ∀ y ∈ Ω, smoothDirac (posPow (j + 1) h) y = posPow j (g j) y := fun j => by
      by_cases hj : j < k
      · obtain ⟨h, h1, h2, h3⟩ := exists_monogenic_smoothDirac_posPow hn hΩo hΩ (hg j hj).1 (hg j hj).2 j
        exact ⟨h, fun _ => ⟨h1, h2, h3⟩⟩
      · exact ⟨0, fun h' => absurd h' hj⟩
    choose h hh using hsol
    set S : EuclideanPoint n → EuclideanCliffordAlgebra n :=
      fun y => ∑ j ∈ Finset.range k, posPow (j + 1) (h j) y with hS
    have hSsm : ∀ j ∈ Finset.range k, CliffordSmoothOn (posPow (j + 1) (h j)) Ω := fun j hj =>
      ((hh j (Finset.mem_range.1 hj)).1).posPow _
    have hSs : CliffordSmoothOn S Ω := by
      rw [hS, cliffordSmoothOn_iff, show cliffordCoordinates (fun y => ∑ j ∈ Finset.range k,
          posPow (j + 1) (h j) y) = fun y => ∑ j ∈ Finset.range k,
            cliffordCoordinates (posPow (j + 1) (h j)) y by
        funext y; simp [cliffordCoordinates_apply, map_sum]]
      exact ContDiffOn.sum fun j hj => hSsm j hj
    set r : EuclideanPoint n → EuclideanCliffordAlgebra n := fun y => f y + (-1 : ℝ) • S y with hr
    have hrs : CliffordSmoothOn r Ω := hf.add (hSs.real_smul _)
    have hrD : ∀ y ∈ Ω, smoothDirac r y = 0 := fun y hy => by
      rw [hr, smoothDirac_add_apply (hf.differentiableAt hΩo hy)
        ((hSs.real_smul _).differentiableAt hΩo hy), smoothDirac_const_smul_apply
        (hSs.differentiableAt hΩo hy), hS, smoothDirac_finset_sum_apply _ hΩo
        (fun j hj => (hSsm j hj).cliffordContDiffOn 1) hy, hDf y hy]
      rw [Finset.sum_congr rfl fun j hj => (hh j (Finset.mem_range.1 hj)).2.2 y hy]
      module
    refine ⟨fun j => if j = 0 then r else h (j - 1), fun j hj => ?_, fun y hy => ?_⟩
    · rcases j with _ | j
      · simpa using ⟨hrs, hrD⟩
      · simpa using ⟨(hh j (by omega)).1, (hh j (by omega)).2.1⟩
    · rw [Finset.sum_range_succ']
      simp only [Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel, ite_true, posPow_zero]
      rw [hr]
      simp only [hS]
      module

/-- **Almansi's theorem for `D^k`, uniqueness** [MR02, Theorem 2.1, p. 1544]: if `∑_{j<k} xʲ g_j = 0`
on a star-like open `Ω`, `n ≥ 1`, with `g_j` monogenic, every `g_j` vanishes. `D` of the sum is
`−∑ xʲ(α_j g_{j+1} + β_j E g_{j+1})`, with monogenic coefficients; by induction they vanish, and
`(n + j)/2 · g + E g = 0` forces `g = J_{n+j−1}(0) = 0`. -/
theorem eqOn_zero_of_sum_posPow (hn : 0 < n) (hΩo : IsOpen Ω) (hΩ : StarConvex ℝ 0 Ω) (k : ℕ)
    {g : ℕ → EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hg : ∀ j < k, CliffordSmoothOn (g j) Ω ∧ ∀ y ∈ Ω, smoothDirac (g j) y = 0)
    (h0 : ∀ y ∈ Ω, ∑ j ∈ Finset.range k, posPow j (g j) y = 0) :
    ∀ j < k, ∀ y ∈ Ω, g j y = 0 := by
  induction k generalizing g with
  | zero => exact fun j hj => absurd hj (Nat.not_lt_zero _)
  | succ k ih =>
    set c : ℕ → EuclideanPoint n → EuclideanCliffordAlgebra n := fun j y =>
      (posPowDiracCoeff n j).1 • g (j + 1) y + (posPowDiracCoeff n j).2 • smoothEuler (g (j + 1)) y
      with hc
    have hcs : ∀ j < k, CliffordSmoothOn (c j) Ω := fun j hj =>
      ((hg (j + 1) (by omega)).1.real_smul _).add
        ((cliffordSmoothOn_smoothEuler hΩo (hg (j + 1) (by omega)).1).real_smul _)
    have hcD : ∀ j < k, ∀ y ∈ Ω, smoothDirac (c j) y = 0 := fun j hj y hy => by
      obtain ⟨hgs, hgD⟩ := hg (j + 1) (by omega)
      have hDE : smoothDirac (smoothEuler (g (j + 1))) y = 0 := by
        have h1 := hgs.smoothEuler_smoothDirac_eqOn hΩo hy
        simp only at h1
        rw [(smoothDirac_eq_zero_of_eqOn_zero hΩo hgD hy).2, hgD y hy, sub_zero] at h1
        exact h1.symm
      rw [hc, smoothDirac_add_apply ((hgs.real_smul _).differentiableAt hΩo hy)
        (((cliffordSmoothOn_smoothEuler hΩo hgs).real_smul _).differentiableAt hΩo hy),
        smoothDirac_const_smul_apply (hgs.differentiableAt hΩo hy),
        smoothDirac_const_smul_apply ((cliffordSmoothOn_smoothEuler hΩo hgs).differentiableAt hΩo hy), hgD y hy, hDE]
      simp
    have hterms : ∀ j ∈ Finset.range (k + 1), CliffordContDiffOn 1 (posPow j (g j)) Ω := fun j hj =>
      ((hg j (Finset.mem_range.1 hj)).1.posPow j).cliffordContDiffOn 1
    have hcsum : ∀ y ∈ Ω, ∑ j ∈ Finset.range k, posPow j (c j) y = 0 := fun y hy => by
      have hD := (smoothDirac_eq_zero_of_eqOn_zero hΩo h0 hy).1
      rw [smoothDirac_finset_sum_apply _ hΩo hterms hy, Finset.sum_range_succ',
        posPow_zero, (hg 0 (by omega)).2 y hy, add_zero] at hD
      rw [Finset.sum_congr rfl fun j hj => smoothDirac_posPow_succ hΩo (hg (j + 1) (by
        simp at hj; omega)).1 (hg (j + 1) (by simp at hj; omega)).2 j hy] at hD
      rw [← neg_eq_zero, ← Finset.sum_neg_distrib, ← hD]
      rfl
    have hczero := ih (fun j hj => ⟨hcs j hj, hcD j hj⟩) hcsum
    have hsucc : ∀ j < k, ∀ y ∈ Ω, g (j + 1) y = 0 := fun j hj y hy => by
      have hcj := hczero j hj y hy
      simp only [hc, posPowDiracCoeff] at hcj
      rcases Nat.even_or_odd j with hje | hjo
      · simp only [hje, ite_true] at hcj
        set p := n + j - 1
        have hp : (p : ℝ) + 1 = n + j := by
          have : 1 ≤ n + j := by omega
          simp only [p]; push_cast [Nat.cast_sub this]; ring
        have hz : ∀ z ∈ Ω, (((p : ℝ) + 1) / 2) • g (j + 1) z + smoothEuler (g (j + 1)) z = 0 :=
          fun z hz => by
            have := hczero j hj z hz
            simp only [hc, posPowDiracCoeff, hje, ite_true] at this
            rw [hp, show (((n : ℝ) + j) / 2) • g (j + 1) z + smoothEuler (g (j + 1)) z =
              (1 / 2 : ℝ) • (((n : ℝ) + j) • g (j + 1) z + (2 : ℝ) • smoothEuler (g (j + 1)) z)
              by module, this, smul_zero]
        rw [← rayIntegral_smul_add_smoothEuler hΩo hΩ (hg (j + 1) (by omega)).1 p hy]
        exact rayIntegral_eq_zero hΩ hz p hy
      · have hj' : ¬Even j := Nat.not_even_iff_odd.2 hjo
        simp only [hj', ite_false, zero_smul, add_zero] at hcj
        have hj1 : (j : ℝ) + 1 ≠ 0 := by positivity
        exact (smul_eq_zero.1 hcj).resolve_left hj1
    intro j hj y hy
    rcases j with _ | j
    · have := h0 y hy
      rw [Finset.sum_range_succ', posPow_zero, Finset.sum_eq_zero fun i hi => by
        simp only [posPow, hsucc i (Finset.mem_range.1 hi) y hy, mul_zero], zero_add] at this
      exact this
    · exact hsucc j (by omega) y hy

/-- `a g + b E g` is monogenic with `g`. -/
theorem smoothDirac_smul_add_smoothEuler_eq_zero (hΩo : IsOpen Ω)
    {g : EuclideanPoint n → EuclideanCliffordAlgebra n} (hgs : CliffordSmoothOn g Ω)
    (hgD : ∀ y ∈ Ω, smoothDirac g y = 0) (a b : ℝ) {y : EuclideanPoint n} (hy : y ∈ Ω) :
    smoothDirac (fun z => a • g z + b • smoothEuler g z) y = 0 := by
  have hDE : smoothDirac (smoothEuler g) y = 0 := by
    have h1 := hgs.smoothEuler_smoothDirac_eqOn hΩo hy
    simp only at h1
    rw [(smoothDirac_eq_zero_of_eqOn_zero hΩo hgD hy).2, hgD y hy, sub_zero] at h1
    exact h1.symm
  rw [smoothDirac_add_apply ((hgs.real_smul _).differentiableAt hΩo hy)
    (((cliffordSmoothOn_smoothEuler hΩo hgs).real_smul _).differentiableAt hΩo hy),
    smoothDirac_const_smul_apply (hgs.differentiableAt hΩo hy),
    smoothDirac_const_smul_apply ((cliffordSmoothOn_smoothEuler hΩo hgs).differentiableAt hΩo hy),
    hgD y hy, hDE]
  simp

/-- Iterates of `D` see only the values on an open set. -/
theorem smoothDirac_iterate_eqOn (hΩo : IsOpen Ω) {F G : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (h : EqOn F G Ω) (m : ℕ) : EqOn (smoothDirac^[m] F) (smoothDirac^[m] G) Ω := by
  induction m with
  | zero => simpa using h
  | succ m ih =>
    intro y hy
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact smoothDirac_congr_of_eventuallyEq
      (Filter.eventually_of_mem (hΩo.mem_nhds hy) fun z hz => ih hz)

theorem CliffordSmoothOn.smoothDirac_iterate (hΩo : IsOpen Ω)
    {F : EuclideanPoint n → EuclideanCliffordAlgebra n} (hF : CliffordSmoothOn F Ω) (m : ℕ) :
    CliffordSmoothOn (CliffordAnalysis.smoothDirac^[m] F) Ω := by
  induction m with
  | zero => simpa using hF
  | succ m ih => rw [Function.iterate_succ_apply']; exact ih.smoothDirac hΩo

/-- `D^{j+1}(xʲ g) = 0` for `g` monogenic. -/
theorem smoothDirac_iterate_posPow (hΩo : IsOpen Ω) (j : ℕ)
    {g : EuclideanPoint n → EuclideanCliffordAlgebra n} (hgs : CliffordSmoothOn g Ω)
    (hgD : ∀ y ∈ Ω, smoothDirac g y = 0) : ∀ y ∈ Ω, (smoothDirac^[j + 1] (posPow j g)) y = 0 := by
  induction j generalizing g with
  | zero => simpa [posPow_zero] using hgD
  | succ j ih =>
    intro y hy
    set g' : EuclideanPoint n → EuclideanCliffordAlgebra n := fun z =>
      (-(posPowDiracCoeff n j).1) • g z + (-(posPowDiracCoeff n j).2) • smoothEuler g z
    have hg's : CliffordSmoothOn g' Ω :=
      (hgs.real_smul _).add ((cliffordSmoothOn_smoothEuler hΩo hgs).real_smul _)
    have hg'D : ∀ z ∈ Ω, smoothDirac g' z = 0 := fun z hz =>
      smoothDirac_smul_add_smoothEuler_eq_zero hΩo hgs hgD _ _ hz
    have heq : EqOn (smoothDirac (posPow (j + 1) g)) (posPow j g') Ω := fun z hz => by
      rw [smoothDirac_posPow_succ hΩo hgs hgD j hz]
      simp only [posPow, g', neg_smul]
      rw [← neg_add, mul_neg]
    rw [Function.iterate_succ_apply, smoothDirac_iterate_eqOn hΩo heq (j + 1) hy]
    exact ih hg's hg'D y hy

/-- `D^m` of a finite sum of smooth functions is the sum of the `D^m`s, on an open set. -/
theorem smoothDirac_iterate_sum (hΩo : IsOpen Ω) {ι : Type*} (t : Finset ι)
    {F : ι → EuclideanPoint n → EuclideanCliffordAlgebra n} (hF : ∀ i ∈ t, CliffordSmoothOn (F i) Ω)
    (m : ℕ) :
    EqOn (smoothDirac^[m] fun y => ∑ i ∈ t, F i y) (fun y => ∑ i ∈ t, (smoothDirac^[m] (F i)) y) Ω := by
  induction m with
  | zero => intro y _; simp
  | succ m ih =>
    intro y hy
    rw [Function.iterate_succ_apply', smoothDirac_congr_of_eventuallyEq
      (Filter.eventually_of_mem (hΩo.mem_nhds hy) fun z hz => ih hz),
      smoothDirac_finset_sum_apply _ hΩo (fun i hi => ((hF i hi).smoothDirac_iterate hΩo m).cliffordContDiffOn 1) hy]
    exact Finset.sum_congr rfl fun i _ => by rw [Function.iterate_succ_apply']

/-- `D^m 0 = 0`. -/
theorem smoothDirac_iterate_const_zero (m : ℕ) :
    (smoothDirac^[m] fun _ : EuclideanPoint n => (0 : EuclideanCliffordAlgebra n)) =
      fun _ => 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih]
    funext y
    exact (smoothDirac_eq_zero_of_eqOn_zero isOpen_univ (fun _ _ => rfl) (mem_univ y)).1

/-- **Almansi's theorem for `D^k` on star-like domains** [MR02, Theorem 2.1, p. 1544]: on a star-like
open `Ω ⊆ ℝⁿ`, `n ≥ 1`, a smooth `f` satisfies `D^k f = 0` iff `f = ∑_{j<k} xʲ g_j` with `g_j`
monogenic; the `g_j` are unique (`eqOn_zero_of_sum_posPow`). -/
theorem smoothDirac_iterate_eqOn_zero_iff (hn : 0 < n) (hΩo : IsOpen Ω) (hΩ : StarConvex ℝ 0 Ω) (k : ℕ)
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} (hf : CliffordSmoothOn f Ω) :
    (∀ y ∈ Ω, (smoothDirac^[k] f) y = 0) ↔
      ∃ g : ℕ → EuclideanPoint n → EuclideanCliffordAlgebra n,
        (∀ j < k, CliffordSmoothOn (g j) Ω ∧ ∀ y ∈ Ω, smoothDirac (g j) y = 0) ∧
        ∀ y ∈ Ω, f y = ∑ j ∈ Finset.range k, posPow j (g j) y := by
  refine ⟨exists_eq_sum_posPow hn hΩo hΩ k hf, ?_⟩
  rintro ⟨g, hg, hfg⟩ y hy
  have hterm : ∀ j ∈ Finset.range k, CliffordSmoothOn (posPow j (g j)) Ω := fun j hj =>
    (hg j (Finset.mem_range.1 hj)).1.posPow j
  rw [smoothDirac_iterate_eqOn hΩo hfg k hy, smoothDirac_iterate_sum hΩo _ hterm k hy]
  refine Finset.sum_eq_zero fun j hj => ?_
  have hjk : j + 1 ≤ k := Finset.mem_range.1 hj
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hjk
  rw [add_comm, Function.iterate_add_apply]
  have hz : EqOn (smoothDirac^[j + 1] (posPow j (g j))) (fun _ => (0 : EuclideanCliffordAlgebra n)) Ω :=
    smoothDirac_iterate_posPow hΩo j (hg j (by omega)).1 (hg j (by omega)).2
  rw [smoothDirac_iterate_eqOn hΩo hz m hy, smoothDirac_iterate_const_zero]

end CliffordAnalysis
