/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.ConjugateHarmonic
public import CliffordAnalysis.Smooth.NormalConjugatedDirac

/-!
# The monogenic primitive on a normal domain and the conjugate Teodorescu transform

[BDeSLS13, §1, Theorem 2 and Lemma 2, p. 3]. In `ℝ^{m+1}` with `D = ē₀∂ = ∂_{X₀} + ē₀∂̲` and
`D̄ = −∂e₀ = ∂_{X₀} − ē₀∂̲`:

* **the monogenic primitive** (`smoothCKMonogenicOnNhd_ckPrimitive`, in the CK model of
  `CK/ConjugatePotential.lean`, `ē₀∂̲` read as the spatial `D`): on an open `Ω` normal with respect
  to the `e₀`-direction with `X₀*`, for `f` monogenic and `g` smooth on `Ω̃` with
  `Δg = f(X₀*, ·)`, `F = ½ ∫_{X₀*}^{X₀} f dt + ½ D g` has `(∂₀ + D) F = 0` and `(∂₀ − D) F = f`.
  The proof translates `X₀*` to `0` (`SmoothCKMonogenicAt.comp_add_const`) and reads off
  `smoothCKMonogenicOnNhd_integral_add` with `ψ = ½ D g`, `D ψ = −½Δg`;
* **the conjugate Teodorescu transform** (`conjugateTeodorescu`, in `Cl_{0,m+1}` on `ℝ^{m+1}`):
  `F̃(X) = ∫_{Ω₀} E(X − Y) f(Y) dV_Y` with `E(X) = (X₀ + ē₀X̲)/(a_{m+1}|X|^{m+1}) = e₀ E_∂(X)`,
  `E_∂` the fundamental solution of `∂` (`fundamentalSolution`), is `e₀` times the Teodorescu
  transform `T`, so `D̄F̃ = −∂(e₀e₀T) = ∂T = f` and `ΔF̃ = e₀ΔT = −e₀∂f = 0` on `Ω₀`
  (`conjugateTeodorescu_spec`); with the printed kernel `E(Y − X) = −E(X − Y)`, `D̄F̃ = −f`
  (`conjugateTeodorescuPrinted_eq_neg`, `not_forall_conjugateTeodorescu_printed`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Metric Set InnerProductSpace
open scoped ContDiff

namespace CliffordAnalysis

open ClassicalAnalysis

variable {n : ℕ}

/-! ## The monogenic primitive on a normal domain -/

section Primitive

local notation "𝔈" => euclideanCliffordCoordinateEquiv (n + 1)

/-- **The monogenic primitive** [BDeSLS13, Theorem 2]: on an open `Ω ⊆ ℝ × ℝ^{n+1}` normal with
respect to the time direction with `x₀*`, for `f` monogenic on `Ω` and `g` smooth on `Ω̃` with
`Δg = f(x₀*, ·)`, `F = ½ ∫_{x₀*}^{x₀} f dt + ½ D g` is monogenic on `Ω` and `(∂₀ − D) F = f`. -/
theorem smoothCKMonogenicOnNhd_ckPrimitive {Ω : Set (ℝ × EuclideanPoint (n + 1))} (hΩ : IsOpen Ω)
    {x₀s : ℝ} (hnormal : ∀ x ∈ Prod.snd '' Ω, IsPreconnected {t : ℝ | (t, x) ∈ Ω} ∧ (x₀s, x) ∈ Ω)
    {f : ℝ × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf : SmoothCKMonogenicOnNhd f Ω) {g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hg : CliffordSmoothOn g (Prod.snd '' Ω))
    (hΔ : ∀ x ∈ Prod.snd '' Ω, smoothLaplacian g x = f (x₀s, x)) :
    SmoothCKMonogenicOnNhd (fun p => (1 / 2 : ℝ) • ((𝔈).symm
        (∫ t in x₀s..p.1, ckCoordinates f (t, p.2)) + smoothDirac g p.2)) Ω ∧
      ∀ p ∈ Ω, smoothCKConjugateDirac (fun p => (1 / 2 : ℝ) • ((𝔈).symm
        (∫ t in x₀s..p.1, ckCoordinates f (t, p.2)) + smoothDirac g p.2)) p = f p := by
  -- the translated domain and data
  set Ω' : Set (ℝ × EuclideanPoint (n + 1)) := {q | (q.1 + x₀s, q.2) ∈ Ω} with hΩ'
  have hΩ'o : IsOpen Ω' := hΩ.preimage (by fun_prop)
  set G : ℝ × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1) :=
    fun q => (1 / 2 : ℝ) • f (q.1 + x₀s, q.2) with hG
  have hGm : SmoothCKMonogenicOnNhd G Ω' :=
    SmoothCKMonogenicOnNhd.const_smul hΩ'o (fun q hq => (hf _ hq).comp_add_const)
      (1 / 2)
  have hseg : ∀ q ∈ Ω', ∀ s ∈ uIcc (0 : ℝ) q.1, (s, q.2) ∈ Ω' := fun q hq s hs => by
    show (s + x₀s, q.2) ∈ Ω
    refine mem_of_mem_uIcc_of_normal hnormal (p := (q.1 + x₀s, q.2)) hq ?_
    rw [mem_uIcc] at hs ⊢
    rcases hs with h | h
    · exact Or.inl ⟨by linarith [h.1], by linarith [h.2]⟩
    · exact Or.inr ⟨by linarith [h.1], by linarith [h.2]⟩
  have hslice : (fun x => ((0 : ℝ), x)) ⁻¹' Ω' = Prod.snd '' Ω := by
    ext x
    simp only [mem_preimage, hΩ', Set.mem_ofPred_eq, zero_add]
    exact ⟨fun h => ⟨_, h, rfl⟩, fun h => (hnormal x h).2⟩
  -- `ψ = ½ D g`, `D ψ = −½ Δ g`
  have hΩ₂ : IsOpen (Prod.snd '' Ω) := isOpenMap_snd Ω hΩ
  have hψs : CliffordSmoothOn (fun x => (1 / 2 : ℝ) • smoothDirac g x) ((fun x => ((0 : ℝ), x)) ⁻¹' Ω') := by
    rw [hslice]
    have h := hg.smoothDirac hΩ₂
    have he : cliffordCoordinates (fun x => (1 / 2 : ℝ) • smoothDirac g x) =
        (1 / 2 : ℝ) • cliffordCoordinates (smoothDirac g) := by
      funext x; simp only [cliffordCoordinates_apply, map_smul, Pi.smul_apply]
    rw [CliffordSmoothOn, he]
    exact h.const_smul (1 / 2 : ℝ)
  have hψD : ∀ x ∈ (fun x => ((0 : ℝ), x)) ⁻¹' Ω',
      smoothDirac (fun x => (1 / 2 : ℝ) • smoothDirac g x) x = -G ((0 : ℝ), x) := by
    rw [hslice]
    intro x hx
    have hd : DifferentiableAt ℝ (cliffordCoordinates (smoothDirac g)) x :=
      ((hg.smoothDirac hΩ₂).contDiffAt (hΩ₂.mem_nhds hx)).differentiableAt (by simp)
    rw [smoothDirac_const_smul_apply hd, (hg.cliffordContDiffOn 2).smoothDirac_smoothDirac_eqOn hΩ₂ hx, Pi.neg_apply, hΔ x hx, hG]
    simp only [zero_add, smul_neg]
  obtain ⟨hFm, hFt⟩ := smoothCKMonogenicOnNhd_integral_add hΩ'o hseg hGm hψs hψD
  -- back to `Ω`
  set F' := fun p : ℝ × EuclideanPoint (n + 1) => (𝔈).symm ((∫ s in (0 : ℝ)..p.1, ckCoordinates G (s, p.2)) +
    cliffordCoordinates (fun x => (1 / 2 : ℝ) • smoothDirac g x) p.2) with hF'
  have hFF : (fun p => (1 / 2 : ℝ) • ((𝔈).symm (∫ t in x₀s..p.1, ckCoordinates f (t, p.2)) +
      smoothDirac g p.2)) = fun p : ℝ × EuclideanPoint (n + 1) => F' (p.1 + -x₀s, p.2) := by
    funext p
    have hc : ∀ s, ckCoordinates G (s, p.2) = (1 / 2 : ℝ) • ckCoordinates f (s + x₀s, p.2) :=
      fun s => by simp only [ckCoordinates, hG, map_smul]
    have h1 : (∫ s in (0 : ℝ)..p.1 + -x₀s, ckCoordinates G (s, p.2)) =
        (1 / 2 : ℝ) • ∫ t in x₀s..p.1, ckCoordinates f (t, p.2) := by
      simp_rw [hc, intervalIntegral.integral_smul,
        intervalIntegral.integral_comp_add_right (fun t => ckCoordinates f (t, p.2))]
      simp
    simp only [hF', h1, cliffordCoordinates_apply, map_smul, map_add, LinearEquiv.symm_apply_apply,
      smul_add]
  rw [hFF]
  have hm : SmoothCKMonogenicOnNhd (fun p : ℝ × EuclideanPoint (n + 1) => F' (p.1 + -x₀s, p.2)) Ω := fun p hp =>
    (hFm _ (by simpa [hΩ'] using hp)).comp_add_const
  refine ⟨hm, fun p hp => ?_⟩
  have h0 := (hm p hp).2
  rw [smoothCKDirac] at h0
  have ht : smoothCKTimeDerivative (fun p : ℝ × EuclideanPoint (n + 1) => F' (p.1 + -x₀s, p.2)) p = G (p.1 + -x₀s, p.2) := by
    rw [smoothCKTimeDerivative_comp_add_const]
    exact hFt _ (by simpa [hΩ'] using hp)
  rw [smoothCKConjugateDirac, eq_neg_of_add_eq_zero_right h0, sub_neg_eq_add, ht, hG]
  simp only [neg_add_cancel_right]
  rw [← add_smul]
  norm_num

end Primitive

/-! ## The conjugate Teodorescu transform -/

section Teodorescu

local notation "𝔈" => euclideanCliffordCoordinateEquiv (n + 1)
local notation "e₀" =>
  CliffordAlgebra.ι (euclideanQuadraticForm (n + 1)) (standardBasisVector (0 : Fin (n + 1)))

/-- The Teodorescu transform `T[f](x) = ∫_{Ω₀} E(x − y) f(y) dV_y`, `E` the fundamental solution of
`∂`. -/
def teodorescuOn (Ω₀ : Set (EuclideanPoint (n + 1)))
    (f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)) (x : EuclideanPoint (n + 1)) :
    EuclideanCliffordAlgebra (n + 1) :=
  (𝔈).symm (∫ y, cliffordCoordinates
    (fun y => fundamentalSolution (n + 1) (x - y) * Ω₀.indicator f y) y)

/-- **The conjugate Teodorescu transform** `F̃(X) = ∫_{Ω₀} E(X − Y) f(Y) dV_Y` of [BDeSLS13,
Lemma 2], `E(X) = (X₀ + ē₀X̲)/(a_{m+1}|X|^{m+1}) = e₀ E_∂(X)`, `E_∂` the fundamental solution of
`∂`. -/
def conjugateTeodorescu (Ω₀ : Set (EuclideanPoint (n + 1)))
    (f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)) (x : EuclideanPoint (n + 1)) :
    EuclideanCliffordAlgebra (n + 1) :=
  (𝔈).symm (∫ y, cliffordCoordinates
    (fun y => e₀ * fundamentalSolution (n + 1) (x - y) * Ω₀.indicator f y) y)

/-- The conjugate Teodorescu transform with the kernel as printed, `E(Y − X)`. -/
def conjugateTeodorescuPrinted (Ω₀ : Set (EuclideanPoint (n + 1)))
    (f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)) (x : EuclideanPoint (n + 1)) :
    EuclideanCliffordAlgebra (n + 1) :=
  (𝔈).symm (∫ y, cliffordCoordinates
    (fun y => e₀ * fundamentalSolution (n + 1) (y - x) * Ω₀.indicator f y) y)

theorem cliffordCoordinateMulι_apply' (j : Fin (n + 1)) (c : EuclideanCliffordCoordinates (n + 1)) :
    cliffordCoordinateMulι j c =
      𝔈 (CliffordAlgebra.ι (euclideanQuadraticForm (n + 1)) (standardBasisVector j) * (𝔈).symm c) :=
  rfl

/-- The integral commutes with the left multiplication by `eⱼ`, integrable or not. -/
theorem integral_cliffordCoordinateMulι {P : Type*} [MeasurableSpace P] {μ : Measure P}
    (j : Fin (n + 1)) (φ : P → EuclideanCliffordCoordinates (n + 1)) :
    ∫ y, cliffordCoordinateMulι j (φ y) ∂μ = cliffordCoordinateMulι j (∫ y, φ y ∂μ) := by
  by_cases hφ : Integrable φ μ
  · exact (cliffordCoordinateMulι j).integral_comp_comm hφ
  · have hL : ∀ c, cliffordCoordinateMulι j (cliffordCoordinateMulι j c) = -c := fun c => by
      rw [cliffordCoordinateMulι_apply', cliffordCoordinateMulι_apply', LinearEquiv.symm_apply_apply,
        ← mul_assoc, CliffordAlgebra.ι_sq_scalar, euclideanQuadraticForm_standardBasisVector, map_neg,
        map_one, neg_one_mul, map_neg, LinearEquiv.apply_symm_apply]
    have h2 : ¬ Integrable (fun y => cliffordCoordinateMulι j (φ y)) μ := fun h => hφ (by
      have h3 := ((cliffordCoordinateMulι j).integrable_comp h).neg
      simpa [hL] using h3)
    rw [integral_undef h2, integral_undef hφ, map_zero]

theorem conjugateTeodorescu_eq (Ω₀ : Set (EuclideanPoint (n + 1)))
    (f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)) (x : EuclideanPoint (n + 1)) :
    conjugateTeodorescu Ω₀ f x = e₀ * teodorescuOn Ω₀ f x := by
  have h : (fun y => cliffordCoordinates
      (fun y => e₀ * fundamentalSolution (n + 1) (x - y) * Ω₀.indicator f y) y) =
      fun y => cliffordCoordinateMulι 0 (cliffordCoordinates
        (fun y => fundamentalSolution (n + 1) (x - y) * Ω₀.indicator f y) y) := by
    funext y
    rw [cliffordCoordinateMulι_apply', cliffordCoordinates_apply, cliffordCoordinates_apply,
      LinearEquiv.symm_apply_apply, mul_assoc]
  rw [conjugateTeodorescu, h, integral_cliffordCoordinateMulι, cliffordCoordinateMulι_apply',
    LinearEquiv.symm_apply_apply, teodorescuOn]

/-- With the printed kernel `E(Y − X) = −E(X − Y)`, `F̃` changes sign. -/
private theorem conjugateTeodorescuPrinted_eq (Ω₀ : Set (EuclideanPoint (n + 1)))
    (f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)) (x : EuclideanPoint (n + 1)) :
    conjugateTeodorescuPrinted Ω₀ f x = -conjugateTeodorescu Ω₀ f x := by
  have h : (fun y => cliffordCoordinates
      (fun y => e₀ * fundamentalSolution (n + 1) (y - x) * Ω₀.indicator f y) y) =
      fun y => -cliffordCoordinates
        (fun y => e₀ * fundamentalSolution (n + 1) (x - y) * Ω₀.indicator f y) y := by
    funext y
    rw [cliffordCoordinates_apply, cliffordCoordinates_apply, ← neg_sub x y, fundamentalSolution,
      fundamentalSolution, cauchyKernel_neg, smul_neg, mul_neg, neg_mul, map_neg]
  rw [conjugateTeodorescuPrinted, h, integral_neg, map_neg, conjugateTeodorescu]

/-- **[BDeSLS13, Lemma 2], corrected**, `n + 1 ≥ 2`: for `f` monogenic on an open `Ω` and a bounded
open `Ω₀` with compact closure in `Ω`, the conjugate Teodorescu transform `F̃` is smooth and
harmonic in `Ω₀`, with `D̄F̃ = −∂(e₀F̃) = f` there: `F̃ = e₀T[f]`, `∂T[f] = f`. -/
theorem conjugateTeodorescu_spec (hn : 2 ≤ n + 1) {Ω Ω₀ : Set (EuclideanPoint (n + 1))}
    (hΩ : IsOpen Ω) (hΩ₀ : IsOpen Ω₀) (hc : IsCompact (closure Ω₀)) (hsub : closure Ω₀ ⊆ Ω)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf : SmoothMonogenicOnNhd f Ω) :
    CliffordSmoothOn (conjugateTeodorescu Ω₀ f) Ω₀ ∧
      HarmonicOnNhd (cliffordCoordinatesL2 (conjugateTeodorescu Ω₀ f))
        (euclideanSpaceEquiv (n + 1) ⁻¹' Ω₀) ∧
      ∀ x ∈ Ω₀, -smoothDirac (fun y => e₀ * conjugateTeodorescu Ω₀ f y) x = f x := by
  obtain ⟨hfs, hfD⟩ := (smoothMonogenicOnNhd_iff_of_isOpen hΩ).1 hf
  have hfΩ₀ : CliffordSmoothOn f Ω₀ := hfs.mono (subset_closure.trans hsub)
  have hgi : Integrable (Ω₀.indicator (cliffordCoordinates f)) := by
    rw [integrable_indicator_iff hΩ₀.measurableSet]
    exact ((hfs.continuousOn.mono hsub).integrableOn_compact hc).mono_set subset_closure
  obtain ⟨hreg, hD⟩ :=
    smoothDirac_integral_fundamentalSolution_mul_indicator_regular hn hΩ₀ (hfΩ₀.cliffordContDiffOn 1) hgi
  have hTs : CliffordSmoothOn (teodorescuOn Ω₀ f) Ω₀ := by
    rw [CliffordSmoothOn, contDiffOn_infty]
    exact fun k => hreg k (hfΩ₀.cliffordContDiffOn k)
  have hcoord : cliffordCoordinates (conjugateTeodorescu Ω₀ f) =
      cliffordCoordinateMulι 0 ∘ cliffordCoordinates (teodorescuOn Ω₀ f) := by
    funext y
    rw [Function.comp_apply, cliffordCoordinates_apply, cliffordCoordinates_apply,
      conjugateTeodorescu_eq, cliffordCoordinateMulι_apply', LinearEquiv.symm_apply_apply]
  have hlap : ∀ x ∈ Ω₀, smoothLaplacian (teodorescuOn Ω₀ f) x = 0 := fun x hx => by
    have h1 := (hTs.cliffordContDiffOn 2).smoothDirac_smoothDirac_eqOn hΩ₀ hx
    have h2 : smoothDirac (smoothDirac (teodorescuOn Ω₀ f)) x = smoothDirac f x :=
      smoothDirac_congr_of_eventuallyEq (Filter.eventually_of_mem (hΩ₀.mem_nhds hx) hD)
    rw [h2, hfD (subset_closure.trans hsub hx), Pi.neg_apply, Pi.zero_apply] at h1
    exact neg_eq_zero.1 h1.symm
  refine ⟨?_, fun z hz => ?_, fun x hx => ?_⟩
  · rw [CliffordSmoothOn, hcoord]
    exact (cliffordCoordinateMulι 0).contDiff.comp_contDiffOn hTs
  · have hO : IsOpen (euclideanSpaceEquiv (n + 1) ⁻¹' Ω₀) :=
      hΩ₀.preimage (euclideanSpaceEquiv (n + 1)).continuous
    have hgC : ∀ w ∈ euclideanSpaceEquiv (n + 1) ⁻¹' Ω₀,
        ContDiffAt ℝ 2 (cliffordCoordinatesL2 (teodorescuOn Ω₀ f)) w := fun w hw =>
      ((hTs.contDiffAt (hΩ₀.mem_nhds hw)).comp w
        (euclideanSpaceEquiv (n + 1)).contDiff.contDiffAt).of_le (by norm_cast)
    have hL2 : cliffordCoordinatesL2 (conjugateTeodorescu Ω₀ f) =
        cliffordCoordinateMulι 0 ∘ cliffordCoordinatesL2 (teodorescuOn Ω₀ f) := by
      funext w
      exact congrFun hcoord _
    rw [hL2]
    refine ⟨(cliffordCoordinateMulι 0).contDiff.contDiffAt.comp z (hgC z hz), ?_⟩
    filter_upwards [hO.mem_nhds hz] with w hw
    rw [(hgC w hw).laplacian_CLM_comp_left, Function.comp_apply, Pi.zero_apply]
    have h3 : Laplacian.laplacian (cliffordCoordinatesL2 (teodorescuOn Ω₀ f)) w =
        𝔈 (smoothLaplacian (teodorescuOn Ω₀ f) (euclideanSpaceEquiv (n + 1) w)) := by
      rw [smoothLaplacian, LinearEquiv.apply_symm_apply, ContinuousLinearEquiv.symm_apply_apply]
    rw [h3, hlap _ hw, map_zero, map_zero]
  · have h : (fun y => e₀ * conjugateTeodorescu Ω₀ f y) = fun y => -teodorescuOn Ω₀ f y := by
      funext y
      rw [conjugateTeodorescu_eq, ← mul_assoc,
        show e₀ * e₀ = -1 from euclideanCliffordGenerator_sq 0, neg_one_mul]
    rw [h, smoothDirac_fun_neg, Pi.neg_apply, neg_neg]
    exact hD x hx

/-- **[BDeSLS13, Lemma 2] as printed**: with the kernel `E(Y − X)`, `D̄F̃ = −f`. -/
theorem conjugateTeodorescuPrinted_spec (hn : 2 ≤ n + 1) {Ω Ω₀ : Set (EuclideanPoint (n + 1))}
    (hΩ : IsOpen Ω) (hΩ₀ : IsOpen Ω₀) (hc : IsCompact (closure Ω₀)) (hsub : closure Ω₀ ⊆ Ω)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf : SmoothMonogenicOnNhd f Ω) {x : EuclideanPoint (n + 1)} (hx : x ∈ Ω₀) :
    -smoothDirac (fun y => e₀ * conjugateTeodorescuPrinted Ω₀ f y) x = -f x := by
  have h : (fun y => e₀ * conjugateTeodorescuPrinted Ω₀ f y) =
      fun y => -(e₀ * conjugateTeodorescu Ω₀ f y) := by
    funext y
    rw [conjugateTeodorescuPrinted_eq, mul_neg]
  rw [h, smoothDirac_fun_neg, Pi.neg_apply, neg_neg, ← neg_neg (smoothDirac _ x),
    (conjugateTeodorescu_spec hn hΩ hΩ₀ hc hsub hf).2.2 x hx]

/-- The printed Lemma 2 fails: for `f = 1` on `Ω = ℝ^{n+1}` and `Ω₀` the unit ball, `D̄F̃ = −1` at `0`. -/
theorem not_forall_conjugateTeodorescu_printed (hn : 2 ≤ n + 1) :
    ¬ ∀ (Ω Ω₀ : Set (EuclideanPoint (n + 1))) (f : EuclideanPoint (n + 1) →
        EuclideanCliffordAlgebra (n + 1)), IsOpen Ω → IsOpen Ω₀ → IsCompact (closure Ω₀) →
        closure Ω₀ ⊆ Ω → SmoothMonogenicOnNhd f Ω →
        ∀ x ∈ Ω₀, -smoothDirac (fun y => e₀ * conjugateTeodorescuPrinted Ω₀ f y) x = f x := by
  intro h
  have hf : SmoothMonogenicOnNhd (fun _ : EuclideanPoint (n + 1) => (1 : EuclideanCliffordAlgebra (n + 1)))
      univ := by
    rw [smoothMonogenicOnNhd_iff_of_isOpen isOpen_univ]
    refine ⟨?_, fun x _ => ?_⟩
    · rw [CliffordSmoothOn]
      exact contDiffOn_const
    · simp [smoothDirac, smoothPartial, ← Pi.zero_def]
  have hc : IsCompact (closure (ball (0 : EuclideanPoint (n + 1)) 1)) :=
    (isCompact_closedBall 0 1).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall
  have h1 := h univ (ball 0 1) _ isOpen_univ isOpen_ball hc (subset_univ _) hf 0 (mem_ball_self one_pos)
  rw [conjugateTeodorescuPrinted_spec hn isOpen_univ isOpen_ball hc (subset_univ _) hf
    (mem_ball_self one_pos)] at h1
  have h2 : (2 : ℝ) • (1 : EuclideanCliffordAlgebra (n + 1)) = 0 := by
    rw [two_smul]
    nth_rewrite 1 [← h1]
    exact neg_add_cancel _
  exact euclideanClifford_one_ne_zero ((smul_eq_zero.1 h2).resolve_left two_ne_zero)

end Teodorescu

end CliffordAnalysis
