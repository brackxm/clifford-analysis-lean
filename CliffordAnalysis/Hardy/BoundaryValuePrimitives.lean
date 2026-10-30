/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.CKPrimitive
public import CliffordAnalysis.GeneralizedPower.FueterSceGlobal
public import CliffordAnalysis.Analysis.HarmonicConstructions

/-!
# Iterated `x₀`-primitives and the reflected difference

The classical layer of [BDS82, §26, pp. 203–209], distributional boundary values of monogenic
functions. In the CK model `ℝ^{m+1} = ℝ × ℝᵐ` with `D = ∂₀ + ∑ⱼ eⱼ ∂ⱼ`, two constructions carry
the section's proofs.

**Iterated primitives** [BDS82, 26.2, proof of (iii) ⇒ (i), pp. 204–205; 26.8, proof,
pp. 208–209]. For `f` monogenic on `K̊ × ]0, ε_K[` the source puts
`h_l(x₀, x) = ∫_{ε_K}^{x₀} f_{l−1}(x + s) ds`, chooses `g_l` with `D₀ g_l = −f_{l−1}(ε_K + x)`,
`D₀` the Dirac operator of `ℝᵐ` (19.2), and gets `f_l = h_l + g_l` monogenic with
`∂₀ f_l = f_{l−1}`, so that `f = ∂₀^{l} f_l = (−∑ⱼ eⱼ ∂ⱼ)^{l} f_l`. Here: on an open
`Ω ⊆ ℝ × ℝᵐ`, `m ≥ 2`, containing with each `(x₀, x)` the segment to `(c, x)`, a monogenic
`f` has for every `l` a monogenic `F` with `∂₀^l F = f` and `(−D_x)^l F = f` on `Ω`
(`exists_smoothCKMonogenicOnNhd_eqOn_iterate`). The base point `c` is the source's `ε_K`
(`b/2` in 26.8): 20.3 (`exists_smoothCKMonogenicOnNhd_smoothCKTimeDerivative_eq`) moved to `c`
by the translation `x₀ ↦ x₀ + c`, which preserves monogenicity
(`SmoothCKMonogenicAt.comp_add_const`). Along the way, `∂₀` and `D_x` are local on open sets
(`smoothCKTimeDerivative_congr_of_eqOn`, `smoothCKSpatialDirac_congr_of_eqOn`), and on a
monogenic function `∂₀ʲ = (−D_x)ʲ` (`eqOn_iterate_smoothCKTimeDerivative`).

**The reflected difference** [BDS82, 26.6, p. 207]. For `f` monogenic on `Ω`, put
`Ω* = {x : x ∈ Ω, −x̄ ∈ Ω}`, `−x̄ = (−x₀, x)`, and `h(x₀, x) = f(x + x₀) − f(x − x₀)`. Then
`h` is harmonic in `Ω*` (`harmonicOnNhd_ckCoordinates_sub_comp_neg`), and there

`D̄ h = 2 ∂f/∂x₀`   (`smoothCKConjugateDirac_sub_comp_neg`),

which is monogenic (`smoothCKMonogenicOnNhd_smoothCKConjugateDirac_sub_comp_neg`). The reflection
turns `D` into `−D̄`: `D̄ [f(−x₀, x)] = −(D f)(−x₀, x)` (`smoothCKConjugateDirac_comp_neg`), so
`f(x − x₀)` is annihilated by `D̄` where `f` is monogenic.

## Scope

The source states these on `Ω₊` and `Ω*₊ = Ω* ∩ {x₀ > 0}`; the identities are pointwise, so
they are stated on `Ω` and `Ω*`, and restrict. The distributional statements of §26 (the
boundary values `∂±f` in `𝒟*_{(1)s}(Ω̃; A)`, 26.2, 26.4–26.10) are not formalized: the library's
distributions live on all of `ℝⁿ` (`Distribution/Basic.lean`), not on open subsets. Their growth
forms are `Hardy/BoundaryValueContinuity.lean` (the continuity of `f_{l₀}` up to `x₀ = 0` under 26.2
(iii)), `Hardy/ReflectedDifferenceGrowth.lean` (26.6), `Hardy/BoundaryValueTempered.lean` (26.8) and
`Harmonic/CanonicalExtension.lean` (26.4–26.5). Theorem 26.11 (`M(ℝ^{m+1}) ∩ 𝒮*_{(1)} = 𝒫`,
printed "Theorem 8", p. 210) is `Harmonic/MonogenicSlowGrowth.lean`, through
`Harmonic/InteriorEstimates.lean`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology InnerProductSpace

namespace CliffordAnalysis

variable {n : ℕ}

/-! ## Locality and translation in `x₀` -/

/-- **`∂₀` is local on open sets**: functions equal on an open `Ω` have equal `∂₀` there. -/
theorem smoothCKTimeDerivative_congr_of_eqOn
    {F G : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (ℝ × EuclideanPoint n)}
    (hΩ : IsOpen Ω) (h : EqOn F G Ω) :
    EqOn (smoothCKTimeDerivative F) (smoothCKTimeDerivative G) Ω := by
  intro p hp
  have ht : Tendsto (fun t : ℝ => (t, p.2)) (𝓝 p.1) (𝓝 (p.1, p.2)) :=
    (continuous_id.prodMk continuous_const).tendsto p.1
  have hev : ∀ᶠ t in 𝓝 p.1, (t, p.2) ∈ Ω := ht.eventually (hΩ.mem_nhds hp)
  simp only [smoothCKTimeDerivative]
  congr 1
  funext s
  apply Filter.EventuallyEq.deriv_eq
  filter_upwards [hev] with t ht
  rw [h ht]

/-- **`D_x = ∑ⱼ eⱼ ∂ⱼ` is local on open sets.** -/
theorem smoothCKSpatialDirac_congr_of_eqOn
    {F G : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (ℝ × EuclideanPoint n)}
    (hΩ : IsOpen Ω) (h : EqOn F G Ω) :
    EqOn (smoothCKSpatialDirac F) (smoothCKSpatialDirac G) Ω := by
  intro p hp
  have ht : Tendsto (fun x : EuclideanPoint n => (p.1, x)) (𝓝 p.2) (𝓝 (p.1, p.2)) :=
    (continuous_const.prodMk continuous_id).tendsto p.2
  have hev : ∀ᶠ x in 𝓝 p.2, (p.1, x) ∈ Ω := ht.eventually (hΩ.mem_nhds hp)
  show smoothDirac (fun x => F (p.1, x)) p.2 = smoothDirac (fun x => G (p.1, x)) p.2
  exact smoothDirac_congr_of_eventuallyEq (hev.mono fun x hx => h hx)

/-- `∂₀` commutes with the translation `x₀ ↦ x₀ + c`. -/
theorem smoothCKTimeDerivative_comp_add_const
    (F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n) (c : ℝ) (p : ℝ × EuclideanPoint n) :
    smoothCKTimeDerivative (fun q => F (q.1 + c, q.2)) p =
      smoothCKTimeDerivative F (p.1 + c, p.2) := by
  simp only [smoothCKTimeDerivative]
  congr 1
  funext s
  exact deriv_comp_add_const
    (f := fun t => euclideanCliffordCoordinateEquiv n (F (t, p.2)) s) c p.1

/-- `D` commutes with the translation `x₀ ↦ x₀ + c`. -/
theorem smoothCKDirac_comp_add_const
    (F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n) (c : ℝ) (p : ℝ × EuclideanPoint n) :
    smoothCKDirac (fun q => F (q.1 + c, q.2)) p = smoothCKDirac F (p.1 + c, p.2) := by
  simp only [smoothCKDirac]
  rw [smoothCKTimeDerivative_comp_add_const]
  rfl

/-- **Translation in `x₀` preserves monogenicity**: if `F` is monogenic at `(x₀ + c, x)`, then
`F(· + c, ·)` is monogenic at `(x₀, x)`. -/
theorem SmoothCKMonogenicAt.comp_add_const
    {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} {c : ℝ} {p : ℝ × EuclideanPoint n}
    (hF : SmoothCKMonogenicAt F (p.1 + c, p.2)) :
    SmoothCKMonogenicAt (fun q => F (q.1 + c, q.2)) p := by
  refine ⟨?_, by rw [smoothCKDirac_comp_add_const]; exact hF.2⟩
  have hc : ckCoordinates (fun q => F (q.1 + c, q.2)) =
      ckCoordinates F ∘ fun q : ℝ × EuclideanPoint n => (q.1 + c, q.2) := rfl
  rw [hc]
  exact hF.1.comp p (by fun_prop)

/-! ## Iterated primitives [BDS82, 26.2, 26.8] -/

/-- **A monogenic `x₀`-primitive based at `x₀ = c`** [BDS82, 26.2, proof, p. 204; 20.3, p. 166],
`m ≥ 2`: for `Ω` open, containing with each `(x₀, x)` the segment to `(c, x)`, and `G`
monogenic on `Ω`, some `F` monogenic on `Ω` has `∂₀ F = G`; the source's
`f₁ = ∫_{ε_K}^{x₀} f(x + s) ds + g₁`, `c = ε_K`. -/
theorem exists_smoothCKMonogenicOnNhd_smoothCKTimeDerivative_eq_of_base (hn : 2 ≤ n + 1)
    {Ω : Set (ℝ × EuclideanPoint (n + 1))} (hΩ : IsOpen Ω) (c : ℝ)
    (hseg : ∀ p ∈ Ω, ∀ s ∈ uIcc c p.1, (s, p.2) ∈ Ω)
    {G : ℝ × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hG : SmoothCKMonogenicOnNhd G Ω) :
    ∃ F : ℝ × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      SmoothCKMonogenicOnNhd F Ω ∧ ∀ p ∈ Ω, smoothCKTimeDerivative F p = G p := by
  set Ω' : Set (ℝ × EuclideanPoint (n + 1)) := (fun q => (q.1 + c, q.2)) ⁻¹' Ω
  have hΩ' : IsOpen Ω' := hΩ.preimage (by fun_prop)
  have hseg' : ∀ q ∈ Ω', ∀ s ∈ uIcc (0 : ℝ) q.1, (s, q.2) ∈ Ω' := by
    intro q hq s hs
    refine hseg (q.1 + c, q.2) hq (s + c) ?_
    rcases mem_uIcc.1 hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact mem_uIcc.2 (Or.inl ⟨by linarith, by simp only; linarith⟩)
    · exact mem_uIcc.2 (Or.inr ⟨by simp only; linarith, by linarith⟩)
  have hG' : SmoothCKMonogenicOnNhd (fun q => G (q.1 + c, q.2)) Ω' :=
    fun q hq => (hG (q.1 + c, q.2) hq).comp_add_const
  obtain ⟨F', hF', hT'⟩ :=
    exists_smoothCKMonogenicOnNhd_smoothCKTimeDerivative_eq hn hΩ' hseg' hG'
  have hmem : ∀ p ∈ Ω, (p.1 + -c, p.2) ∈ Ω' := fun p hp => by
    show (p.1 + -c + c, p.2) ∈ Ω
    simpa using hp
  refine ⟨fun p => F' (p.1 + -c, p.2), fun p hp => ?_, fun p hp => ?_⟩
  · exact SmoothCKMonogenicAt.comp_add_const (hF' _ (hmem p hp))
  · rw [smoothCKTimeDerivative_comp_add_const, hT' _ (hmem p hp)]
    simp

/-- On a monogenic function `∂₀ʲ = (−D_x)ʲ`, `D_x = ∑ⱼ eⱼ ∂ⱼ`, on an open set, `m ≥ 1`
[BDS82, 26.2, proof, p. 205]. -/
theorem eqOn_iterate_smoothCKTimeDerivative (hn : n ≠ 0)
    {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (ℝ × EuclideanPoint n)}
    (hΩ : IsOpen Ω) (hF : SmoothCKMonogenicOnNhd F Ω) (j : ℕ) :
    EqOn (smoothCKTimeDerivative^[j] F) ((fun G q => -smoothCKSpatialDirac G q)^[j] F) Ω := by
  induction j with
  | zero => exact fun _ _ => rfl
  | succ j ih =>
    intro p hp
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have h0 := ((hF.iterate_smoothCKTimeDerivative hn hΩ j) p hp).2
    rw [smoothCKDirac] at h0
    rw [eq_neg_of_add_eq_zero_left h0]
    exact congrArg Neg.neg (smoothCKSpatialDirac_congr_of_eqOn hΩ ih hp)

/-- **Iterated monogenic primitives** [BDS82, 26.2, proof of (iii) ⇒ (i), pp. 204–205; 26.8,
proof, pp. 208–209], `m ≥ 2`: for `Ω` open, containing with each `(x₀, x)` the segment to
`(c, x)`, and `f` monogenic on `Ω`, for every `l` some `F` monogenic on `Ω` has

`f = ∂₀^l F = (−∑ⱼ eⱼ ∂ⱼ)^l F`   on `Ω`,

the source's `f = ∂_{x₀}^{l₀} f_{l₀} = (−∑ⱼ eⱼ ∂/∂xⱼ)^{l₀} f_{l₀}`, `F = f_l`, `c = ε_K`. -/
theorem exists_smoothCKMonogenicOnNhd_eqOn_iterate (hn : 2 ≤ n + 1)
    {Ω : Set (ℝ × EuclideanPoint (n + 1))} (hΩ : IsOpen Ω) (c : ℝ)
    (hseg : ∀ p ∈ Ω, ∀ s ∈ uIcc c p.1, (s, p.2) ∈ Ω)
    {f : ℝ × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf : SmoothCKMonogenicOnNhd f Ω) (l : ℕ) :
    ∃ F : ℝ × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      SmoothCKMonogenicOnNhd F Ω ∧ EqOn (smoothCKTimeDerivative^[l] F) f Ω ∧
        EqOn ((fun G q => -smoothCKSpatialDirac G q)^[l] F) f Ω := by
  have key : ∃ F : ℝ × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      SmoothCKMonogenicOnNhd F Ω ∧ EqOn (smoothCKTimeDerivative^[l] F) f Ω := by
    induction l with
    | zero => exact ⟨f, hf, fun _ _ => rfl⟩
    | succ l ih =>
      obtain ⟨Fl, hFl, hEq⟩ := ih
      obtain ⟨F, hF, hT⟩ :=
        exists_smoothCKMonogenicOnNhd_smoothCKTimeDerivative_eq_of_base hn hΩ c hseg hFl
      refine ⟨F, hF, fun p hp => ?_⟩
      rw [Function.iterate_succ_apply,
        iterate_smoothCKTimeDerivative_congr_of_eqOn hΩ (fun q hq => hT q hq) l hp]
      exact hEq hp
  obtain ⟨F, hF, hEq⟩ := key
  refine ⟨F, hF, hEq, fun p hp => ?_⟩
  rw [← eqOn_iterate_smoothCKTimeDerivative (by omega) hΩ hF l hp]
  exact hEq hp

/-! ## The reflected difference [BDS82, 26.6] -/

/-- `∂₀` anticommutes with the reflection `(x₀, x) ↦ (−x₀, x)`. -/
theorem smoothCKTimeDerivative_comp_neg
    (F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n) (p : ℝ × EuclideanPoint n) :
    smoothCKTimeDerivative (fun q => F (-q.1, q.2)) p =
      -smoothCKTimeDerivative F (-p.1, p.2) := by
  simp only [smoothCKTimeDerivative]
  rw [← map_neg]
  congr 1
  funext s
  rw [Pi.neg_apply]
  exact deriv_comp_neg (f := fun t => euclideanCliffordCoordinateEquiv n (F (t, p.2)) s) p.1

/-- **The reflection turns `D` into `−D̄`** [BDS82, 26.6, p. 207]:
`D̄ [F(−x₀, x)] = −(D F)(−x₀, x)`, `−x̄ = (−x₀, x)`. -/
theorem smoothCKConjugateDirac_comp_neg
    (F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n) (p : ℝ × EuclideanPoint n) :
    smoothCKConjugateDirac (fun q => F (-q.1, q.2)) p = -smoothCKDirac F (-p.1, p.2) := by
  simp only [smoothCKConjugateDirac, smoothCKDirac]
  rw [smoothCKTimeDerivative_comp_neg]
  have hs : smoothCKSpatialDirac (fun q => F (-q.1, q.2)) p =
      smoothCKSpatialDirac F (-p.1, p.2) := rfl
  rw [hs]
  abel

/-- `D̄` is additive at a point where both coordinate maps are differentiable. -/
theorem smoothCKConjugateDirac_sub
    {F₁ F₂ : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} {p : ℝ × EuclideanPoint n}
    (h₁ : DifferentiableAt ℝ (ckCoordinates F₁) p) (h₂ : DifferentiableAt ℝ (ckCoordinates F₂) p) :
    smoothCKConjugateDirac (fun q => F₁ q - F₂ q) p =
      smoothCKConjugateDirac F₁ p - smoothCKConjugateDirac F₂ p := by
  have hc : ckCoordinates (fun q => F₁ q - F₂ q) = ckCoordinates F₁ - ckCoordinates F₂ := by
    funext q; simp [ckCoordinates]
  have hd : DifferentiableAt ℝ (ckCoordinates fun q => F₁ q - F₂ q) p := by
    rw [hc]; exact h₁.sub h₂
  apply (euclideanCliffordCoordinateEquiv n).injective
  rw [map_sub, euclideanCliffordCoordinateEquiv_smoothCKConjugateDirac hd,
    euclideanCliffordCoordinateEquiv_smoothCKConjugateDirac h₁,
    euclideanCliffordCoordinateEquiv_smoothCKConjugateDirac h₂, hc, fderiv_sub h₁ h₂]
  simp only [sub_apply, map_sub, Finset.sum_sub_distrib]
  abel

/-- **`D̄ h = 2 ∂f/∂x₀`** [BDS82, 26.6, p. 207]: for `f` monogenic on an open `Ω` and
`h(x₀, x) = f(x + x₀) − f(x − x₀)`, at every `x ∈ Ω* = {x ∈ Ω : −x̄ ∈ Ω}`,
`−x̄ = (−x₀, x)`, `D̄ h(x) = 2 ∂₀ f(x)`. The source states it on `Ω*₊`. -/
theorem smoothCKConjugateDirac_sub_comp_neg
    {f : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (ℝ × EuclideanPoint n)}
    (hΩ : IsOpen Ω) (hf : SmoothCKMonogenicOnNhd f Ω) {p : ℝ × EuclideanPoint n}
    (hp : p ∈ Ω) (hp' : (-p.1, p.2) ∈ Ω) :
    smoothCKConjugateDirac (fun q => f q - f (-q.1, q.2)) p =
      (2 : ℝ) • smoothCKTimeDerivative f p := by
  obtain ⟨hs, hD⟩ := (smoothCKMonogenicOnNhd_iff_of_isOpen hΩ).1 hf
  have h₁ : DifferentiableAt ℝ (ckCoordinates f) p :=
    (hs.contDiffAt (hΩ.mem_nhds hp)).differentiableAt (by simp)
  have h₂' : DifferentiableAt ℝ (ckCoordinates f) (-p.1, p.2) :=
    (hs.contDiffAt (hΩ.mem_nhds hp')).differentiableAt (by simp)
  have h₂ : DifferentiableAt ℝ (ckCoordinates fun q => f (-q.1, q.2)) p := by
    have hc : ckCoordinates (fun q => f (-q.1, q.2)) =
        ckCoordinates f ∘ fun q : ℝ × EuclideanPoint n => (-q.1, q.2) := rfl
    rw [hc]
    exact h₂'.comp p (by fun_prop)
  have hD' := hD hp'
  rw [Pi.zero_apply] at hD'
  rw [smoothCKConjugateDirac_sub h₁ h₂, smoothCKConjugateDirac_comp_neg, hD', neg_zero,
    sub_zero]
  have h0 := hD hp
  rw [Pi.zero_apply, smoothCKDirac] at h0
  rw [smoothCKConjugateDirac, eq_neg_of_add_eq_zero_right h0, sub_neg_eq_add, two_smul]

/-- **`D̄ h` is monogenic** [BDS82, 26.6, p. 207], `m ≥ 1`: for `f` monogenic on an open `Ω`
and `h(x₀, x) = f(x + x₀) − f(x − x₀)`, `D̄ h = 2 ∂₀ f` is monogenic on
`Ω* = {x ∈ Ω : −x̄ ∈ Ω}`. -/
theorem smoothCKMonogenicOnNhd_smoothCKConjugateDirac_sub_comp_neg (hn : n ≠ 0)
    {f : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (ℝ × EuclideanPoint n)}
    (hΩ : IsOpen Ω) (hf : SmoothCKMonogenicOnNhd f Ω) :
    SmoothCKMonogenicOnNhd (smoothCKConjugateDirac fun q => f q - f (-q.1, q.2))
      (Ω ∩ {q | (-q.1, q.2) ∈ Ω}) := by
  have hΩs : IsOpen (Ω ∩ {q : ℝ × EuclideanPoint n | (-q.1, q.2) ∈ Ω}) :=
    hΩ.inter (hΩ.preimage (by fun_prop))
  have hm := (hf.smoothCKTimeDerivative hn hΩ).const_smul hΩ 2
  intro p hp
  refine (hm p hp.1).congr_of_eventuallyEq ?_
  filter_upwards [hΩs.mem_nhds hp] with q hq
  exact (smoothCKConjugateDirac_sub_comp_neg hΩ hf hq.1 hq.2).symm

/-- The reflection `y ↦ (−y₀, y₁, …, y_m)` of `ℝ^{m+1}`, a linear isometry: `(x₀, x) ↦ (−x₀, x)`
read through `ckSpaceEquiv`. -/
def ckReflection (n : ℕ) :
    EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) where
  toLinearEquiv := (ckSpaceEquiv n).toLinearEquiv.trans
    (((LinearEquiv.neg ℝ).prodCongr (LinearEquiv.refl ℝ (EuclideanPoint n))).trans
      (ckSpaceEquiv n).symm.toLinearEquiv)
  norm_map' y := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp [ckSpaceEquiv]

theorem ckSpaceEquiv_ckReflection (y : EuclideanSpace ℝ (Fin (n + 1))) :
    ckSpaceEquiv n (ckReflection n y) = (-(ckSpaceEquiv n y).1, (ckSpaceEquiv n y).2) :=
  (ckSpaceEquiv n).apply_symm_apply _

/-- **`h` is harmonic in `Ω*`** [BDS82, 26.6, p. 207]: for `f` monogenic on an open `Ω`,
`h(x₀, x) = f(x + x₀) − f(x − x₀)` has harmonic coordinates on
`Ω* = {x ∈ Ω : −x̄ ∈ Ω}`. The source states it on `Ω*₊`. -/
theorem harmonicOnNhd_ckCoordinates_sub_comp_neg
    {f : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (ℝ × EuclideanPoint n)}
    (hΩ : IsOpen Ω) (hf : SmoothCKMonogenicOnNhd f Ω) :
    HarmonicOnNhd (ckCoordinates (fun q => f q - f (-q.1, q.2)) ∘ ckSpaceEquiv n)
      (ckSpaceEquiv n ⁻¹' (Ω ∩ {q | (-q.1, q.2) ∈ Ω})) := by
  have hH := harmonicOnNhd_ckCoordinates_comp hΩ hf
  have hfun : ckCoordinates (fun q => f q - f (-q.1, q.2)) ∘ ckSpaceEquiv n =
      (ckCoordinates f ∘ ckSpaceEquiv n) - (ckCoordinates f ∘ ckSpaceEquiv n) ∘ ckReflection n := by
    funext y
    simp only [Function.comp, Pi.sub_apply, ckCoordinates, map_sub, ckSpaceEquiv_ckReflection]
  rw [hfun]
  intro y hy
  refine (hH y hy.1).sub (harmonicAt_comp_linearIsometryEquiv _ (hH _ ?_))
  show ckSpaceEquiv n (ckReflection n y) ∈ Ω
  rw [ckSpaceEquiv_ckReflection]
  exact hy.2

end CliffordAnalysis
