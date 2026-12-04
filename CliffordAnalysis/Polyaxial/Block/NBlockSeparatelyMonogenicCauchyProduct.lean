/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Polyaxial.Block.NBlockSeparatelyMonogenicTaylor

/-!
# Cauchy's integral formula on products of `N` balls as one integral over the product of spheres

**Theorem 3.2.2** of [DSS92, II.3.2, pp. 244–245] for `ℝ^m = ℝ^{a₀+1} × ⋯ × ℝ^{a_{N−1}+1}`, in the
source's form: one integral over the product `∏ⱼ ∂Σⱼ` of the spheres,
`f(x) = ∫_{∏ⱼ S^{a_j}} (∏ⱼ R_j^{a_j} ρⱼ(Eⱼ(yⱼ − xⱼ) ωⱼ)) f(y) dσ(ω₀) ⋯ dσ(ω_{N−1})`,
`yⱼ = cⱼ + Rⱼ ωⱼ`, the operators composed in the order of the blocks. The iterated form is
`iteratedActFlux_fundamentalSolution_sub` (`Harmonic/Polyaxial/PolySeparatelyMonogenicCauchy.lean`); two
blocks are `eq_integral_prod_fundamentalSolution_sub`.

* `measurePreserving_finCons` — `(ω₀, ω') ↦ (ω₀, ω'₀, …)` carries `μ₀ × ∏ⱼ μⱼ₊₁` to `∏ⱼ μⱼ`
  (`measurePreserving_piFinSuccAbove` at `0`), hence `integral_pi_eq_integral_prod_finCons`.
* `polyCauchyKernel ρ c R x ω` — the operator `∏ⱼ R_j^{a_j} ρⱼ(Eⱼ(cⱼ + Rⱼωⱼ − xⱼ) ωⱼ)` on `W`,
  continuous in `ω` off the spheres through `x` (`continuous_polyCauchyKernel`).
* `iteratedActFlux_eq_integral_pi` — for `f` continuous on the product of the spheres, the
  iterated flux is the integral over the product with `Measure.pi`; by induction on `N`, Fubini
  (`integral_prod`) after splitting off the first sphere.
* `eq_integral_pi_fundamentalSolution_sub` — **Theorem 3.2.2**: for `f` separately monogenic on
  an open `Ω ⊇ ∏ⱼ B̄(cⱼ, Rⱼ)` and continuous on the closed product, and `x` in the open product,
  `f(x) = ∫ polyCauchyKernel ρ c R x ω (f(c + R ω)) d(∏ⱼ σⱼ)(ω)`.

## Deviations from the source

The domains `Σⱼ` are balls; `f` is `C¹` in each block and, for the single integral, continuous on
the closed product (the source obtains real analyticity from Siciak's theorem). The surface
element `dσ_{yⱼ} = ωⱼ Rⱼ^{a_j} dσ(ωⱼ)` is the parametrization of `actFlux`, and the product of the
`Cl_{0,a_j+1}`-valued kernels acts on `V = W` through the `ρⱼ`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set

open ClassicalAnalysis

namespace CliffordAnalysis

/-- Splitting off the first factor of a product measure on `∀ j : Fin (N + 1), α j`:
`(p₀, p') ↦ Fin.cons p₀ p'` carries `μ₀ × ∏ⱼ μⱼ₊₁` to `∏ⱼ μⱼ`. -/
theorem measurePreserving_finCons {N : ℕ} {α : Fin (N + 1) → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i)) [∀ i, SigmaFinite (μ i)] :
    MeasurePreserving (fun p : α 0 × (∀ j : Fin N, α j.succ) => (Fin.cons p.1 p.2 : ∀ j, α j))
      ((μ 0).prod (Measure.pi fun j : Fin N => μ j.succ)) (Measure.pi μ) := by
  have h := (measurePreserving_piFinSuccAbove μ 0).symm
  have e : ⇑(MeasurableEquiv.piFinSuccAbove α 0).symm =
      fun p : α 0 × (∀ j : Fin N, α j.succ) => (Fin.cons p.1 p.2 : ∀ j, α j) := by
    funext p j
    refine Fin.cases ?_ (fun i => ?_) j
    · exact Fin.insertNth_apply_same (α := α) 0 p.1 p.2
    · exact Fin.insertNth_apply_succAbove 0 p.1 p.2 i
  rw [e] at h
  exact h

/-- Fubini's splitting of an integral over `∏ⱼ μⱼ`, `j : Fin (N + 1)`:
`∫ g d(∏ⱼ μⱼ) = ∫ g(p₀, p') d(μ₀ × ∏ⱼ μⱼ₊₁)`. -/
theorem integral_pi_eq_integral_prod_finCons {N : ℕ} {α : Fin (N + 1) → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i)) [∀ i, SigmaFinite (μ i)]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : (∀ j, α j) → E) :
    ∫ u, g u ∂Measure.pi μ =
      ∫ p : α 0 × (∀ j : Fin N, α j.succ), g (Fin.cons p.1 p.2)
        ∂(μ 0).prod (Measure.pi fun j : Fin N => μ j.succ) := by
  have h := ((measurePreserving_piFinSuccAbove μ 0).symm).integral_comp' g
  have e : ∀ p : α 0 × (∀ j : Fin N, α j.succ),
      (MeasurableEquiv.piFinSuccAbove α 0).symm p = (Fin.cons p.1 p.2 : ∀ j, α j) := by
    intro p
    funext j
    refine Fin.cases ?_ (fun i => ?_) j
    · exact Fin.insertNth_apply_same (α := α) 0 p.1 p.2
    · exact Fin.insertNth_apply_succAbove 0 p.1 p.2 i
  rw [← h]
  congr 1
  funext p
  exact congrArg g (e p)

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- **The product of the Cauchy kernels**
`∏ⱼ R_j^{a_j} ρⱼ(Eⱼ(cⱼ + Rⱼ ωⱼ − xⱼ) ωⱼ)`, composed in the order of the blocks, as an operator on
`W`. -/
def polyCauchyKernel : {N : ℕ} → {a : Fin N → ℕ} →
    (∀ j, EuclideanCliffordAlgebra (a j + 1) →ₐ[ℝ] Module.End ℝ W) →
    (∀ j, EuclideanPoint (a j + 1)) → (Fin N → ℝ) → (∀ j, EuclideanPoint (a j + 1)) →
    (∀ j, unitSphere (a j + 1)) → W →L[ℝ] W
  | 0, _, _, _, _, _, _ => ContinuousLinearMap.id ℝ W
  | _ + 1, a, ρ, c, R, x, u =>
    (R 0 ^ a 0 • actCoordCLM (ρ 0) (euclideanCliffordCoordinateEquiv (a 0 + 1)
      (fundamentalSolution (a 0 + 1) (c 0 + R 0 • euclideanSpaceEquiv (a 0 + 1) (u 0) - x 0) *
        CliffordAlgebra.ι (euclideanQuadraticForm (a 0 + 1))
          (euclideanSpaceEquiv (a 0 + 1) (u 0))))).comp
      (polyCauchyKernel (fun j => ρ j.succ) (fun j => c j.succ) (fun j => R j.succ)
        (fun j => x j.succ) fun j => u j.succ)

-- the definitional unfolding at `N + 1` is deep
set_option maxRecDepth 20000 in
/-- The recursion of `polyCauchyKernel`: the first block's kernel, then the others. -/
theorem polyCauchyKernel_succ {N : ℕ} {a : Fin (N + 1) → ℕ}
    (ρ : ∀ j, EuclideanCliffordAlgebra (a j + 1) →ₐ[ℝ] Module.End ℝ W)
    (c : ∀ j, EuclideanPoint (a j + 1)) (R : Fin (N + 1) → ℝ) (x : ∀ j, EuclideanPoint (a j + 1))
    (u : ∀ j, unitSphere (a j + 1)) :
    polyCauchyKernel ρ c R x u =
      (R 0 ^ a 0 • actCoordCLM (ρ 0) (euclideanCliffordCoordinateEquiv (a 0 + 1)
        (fundamentalSolution (a 0 + 1) (c 0 + R 0 • euclideanSpaceEquiv (a 0 + 1) (u 0) - x 0) *
          CliffordAlgebra.ι (euclideanQuadraticForm (a 0 + 1))
            (euclideanSpaceEquiv (a 0 + 1) (u 0))))).comp
        (polyCauchyKernel (fun j => ρ j.succ) (fun j => c j.succ) (fun j => R j.succ)
          (fun j => x j.succ) fun j => u j.succ) := by
  rfl

/-- The product of the kernels is continuous on the product of the spheres when no `xⱼ` lies on
its sphere. -/
theorem continuous_polyCauchyKernel : ∀ {N : ℕ} {a : Fin N → ℕ}
    (ρ : ∀ j, EuclideanCliffordAlgebra (a j + 1) →ₐ[ℝ] Module.End ℝ W)
    {c x : ∀ j, EuclideanPoint (a j + 1)} {R : Fin N → ℝ}, (∀ j, 0 ≤ R j) →
    (∀ j, euclideanNorm (x j - c j) ≠ R j) → Continuous (polyCauchyKernel ρ c R x)
  | 0, _, _, _, _, _, _, _ => continuous_const
  | N + 1, a, ρ, c, x, R, hR, hx => by
    have h0' : Continuous fun u : unitSphere (a 0 + 1) => actCoordCLM (ρ 0)
        (euclideanCliffordCoordinateEquiv (a 0 + 1)
          (fundamentalSolution (a 0 + 1) (c 0 + R 0 • euclideanSpaceEquiv (a 0 + 1) u - x 0) *
            CliffordAlgebra.ι (euclideanQuadraticForm (a 0 + 1))
              (euclideanSpaceEquiv (a 0 + 1) u))) :=
      (actCoordCLM (ρ 0)).continuous.comp (continuous_fundamentalSolution_sub_mul_ι (hR 0) (hx 0))
    have h0 := h0'.const_smul (R 0 ^ a 0)
    have h' := continuous_polyCauchyKernel (fun j => ρ j.succ) (c := fun j => c j.succ)
      (x := fun j => x j.succ) (R := fun j => R j.succ) (fun j => hR _) fun j => hx _
    rw [show polyCauchyKernel ρ c R x = _ from funext (polyCauchyKernel_succ ρ c R x)]
    exact (h0.comp (continuous_apply 0)).clm_comp
      (h'.comp (continuous_pi fun j => continuous_apply j.succ))

/-- **The iterated flux is the integral over the product of the spheres**: for `f` continuous
on `∏ⱼ {|yⱼ − cⱼ| = Rⱼ}` and no `xⱼ` on its sphere,
`∫ E₀ dσ₀ ⋯ ∫ E_{N−1} dσ_{N−1} f = ∫ polyCauchyKernel ρ c R x ω (f(c + R ω)) d(∏ⱼ σⱼ)(ω)`, by
Fubini over `Measure.pi`. -/
theorem iteratedActFlux_eq_integral_pi : ∀ {N : ℕ} {a : Fin N → ℕ}
    (ρ : ∀ j, EuclideanCliffordAlgebra (a j + 1) →ₐ[ℝ] Module.End ℝ W)
    {c x : ∀ j, EuclideanPoint (a j + 1)} {R : Fin N → ℝ}, (∀ j, 0 ≤ R j) →
    (∀ j, euclideanNorm (x j - c j) ≠ R j) → ∀ {f : (∀ j, EuclideanPoint (a j + 1)) → W},
    Continuous (fun u => f (sphereProdPoint c R u)) →
    iteratedActFlux ρ c R (fun j y => fundamentalSolution (a j + 1) (y - x j)) f =
      ∫ u, polyCauchyKernel ρ c R x u (f (sphereProdPoint c R u))
        ∂Measure.pi fun j => sphereMeasure (a j + 1)
  | 0, a, ρ, c, x, R, _, _, f, _ => by
    obtain ⟨u, -⟩ : ∃ u : ∀ j, unitSphere (a j + 1), True := ⟨fun j => Fin.elim0 j, trivial⟩
    have h : (fun v : ∀ j, unitSphere (a j + 1) =>
        polyCauchyKernel ρ c R x v (f (sphereProdPoint c R v))) =
        fun _ => f (sphereProdPoint c R u) :=
      funext fun v => by
        rw [Subsingleton.elim v u]
        rfl
    rw [h, integral_const, iteratedActFlux_zero ρ c R _ f (sphereProdPoint c R u)]
    rw [Measure.pi_of_empty]
    simp
  | N + 1, a, ρ, c, x, R, hR, hx, f, hf => by
    have hK := continuous_polyCauchyKernel ρ hR hx
    have hG : Continuous fun u : ∀ j, unitSphere (a j + 1) =>
        polyCauchyKernel ρ c R x u (f (sphereProdPoint c R u)) := hK.clm_apply hf
    have hint : Integrable (fun p : unitSphere (a 0 + 1) ×
        (∀ j : Fin N, unitSphere (a j.succ + 1)) =>
        polyCauchyKernel ρ c R x (Fin.cons p.1 p.2)
          (f (sphereProdPoint c R (Fin.cons p.1 p.2 : ∀ j, unitSphere (a j + 1)))))
        ((sphereMeasure (a 0 + 1)).prod
          (Measure.pi fun j : Fin N => sphereMeasure (a j.succ + 1))) :=
      (hG.comp (continuous_fst.finCons continuous_snd)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [integral_pi_eq_integral_prod_finCons, integral_prod _ hint, iteratedActFlux_succ]
    unfold actFlux
    refine integral_congr_ae (Eventually.of_forall fun u₀ => ?_)
    have hg : Continuous fun u' : ∀ j : Fin N, unitSphere (a j.succ + 1) =>
        f (Fin.cons (c 0 + R 0 • euclideanSpaceEquiv (a 0 + 1) u₀)
          (sphereProdPoint (fun j => c j.succ) (fun j => R j.succ) u')) := by
      have h := hf.comp ((continuous_const (y := u₀)).finCons continuous_id)
      refine h.congr fun u' => ?_
      simp only [Function.comp_apply, sphereProdPoint_cons, id]
    have ih := iteratedActFlux_eq_integral_pi (fun j => ρ j.succ) (c := fun j => c j.succ)
      (x := fun j => x j.succ) (R := fun j => R j.succ) (fun j => hR _) (fun j => hx _)
      (f := fun x' => f (Fin.cons (c 0 + R 0 • euclideanSpaceEquiv (a 0 + 1) u₀) x')) hg
    beta_reduce
    rw [ih]
    have hK' := continuous_polyCauchyKernel (fun j => ρ j.succ) (c := fun j => c j.succ)
      (x := fun j => x j.succ) (R := fun j => R j.succ) (fun j => hR _) fun j => hx _
    have hint' := (hK'.clm_apply hg).integrable_of_hasCompactSupport
      (μ := Measure.pi fun j : Fin N => sphereMeasure (a j.succ + 1))
      (HasCompactSupport.of_compactSpace _)
    obtain ⟨A, hA⟩ : ∃ A : W →L[ℝ] W, A = R 0 ^ a 0 • actCoordCLM (ρ 0)
        (euclideanCliffordCoordinateEquiv (a 0 + 1)
          (fundamentalSolution (a 0 + 1) (c 0 + R 0 • euclideanSpaceEquiv (a 0 + 1) u₀ - x 0) *
            CliffordAlgebra.ι (euclideanQuadraticForm (a 0 + 1))
              (euclideanSpaceEquiv (a 0 + 1) u₀))) := ⟨_, rfl⟩
    have hAw : ∀ w, R 0 ^ a 0 • ρ 0 (fundamentalSolution (a 0 + 1)
        (c 0 + R 0 • euclideanSpaceEquiv (a 0 + 1) u₀ - x 0) *
          CliffordAlgebra.ι (euclideanQuadraticForm (a 0 + 1))
            (euclideanSpaceEquiv (a 0 + 1) u₀)) w = A w := fun w => by
      rw [hA, smul_apply, actCoordCLM_apply]
    rw [hAw, ← A.integral_comp_comm hint']
    refine integral_congr_ae (Eventually.of_forall fun u' => ?_)
    simp only [polyCauchyKernel_succ, Fin.cons_zero, Fin.cons_succ, sphereProdPoint_cons,
      ContinuousLinearMap.comp_apply, hA]

/-- **Cauchy's integral formula on a product of `N` balls** [DSS92, II.3.2, Theorem 3.2.2,
pp. 244–245], as one integral over the product of the spheres: for `f` separately monogenic on an
open `Ω ⊇ ∏ⱼ B̄(cⱼ, Rⱼ)` and continuous on the closed product, and `x` in the open product,
`f(x) = ∫_{∏ⱼ S^{a_j}} (∏ⱼ R_j^{a_j} ρⱼ(Eⱼ(cⱼ + Rⱼωⱼ − xⱼ) ωⱼ)) f(c + R ω) d(∏ⱼ σⱼ)(ω)`. -/
theorem eq_integral_pi_fundamentalSolution_sub {N : ℕ} {a : Fin N → ℕ}
    (ρ : ∀ j, EuclideanCliffordAlgebra (a j + 1) →ₐ[ℝ] Module.End ℝ W)
    {c x : ∀ j, EuclideanPoint (a j + 1)} {R : Fin N → ℝ}
    (hx : ∀ j, x j ∈ euclideanBall (c j) (R j)) {f : (∀ j, EuclideanPoint (a j + 1)) → W}
    {Ω : Set (∀ j, EuclideanPoint (a j + 1))} (hΩ : IsOpen Ω)
    (hsub : Set.pi univ (fun j => euclideanClosedBall (c j) (R j)) ⊆ Ω)
    (hf : IsPolySeparatelyMonogenicOn ρ f Ω)
    (hc : ContinuousOn f (Set.pi univ fun j => euclideanClosedBall (c j) (R j))) :
    f x = ∫ u, polyCauchyKernel ρ c R x u (f (sphereProdPoint c R u))
      ∂Measure.pi fun j => sphereMeasure (a j + 1) := by
  have hR : ∀ j, 0 ≤ R j := fun j => (euclideanNorm_nonneg _).trans (hx j).le
  have hne : ∀ j, euclideanNorm (x j - c j) ≠ R j := fun j => (hx j).ne
  rw [← iteratedActFlux_eq_integral_pi ρ hR hne
      (hc.comp_continuous (continuous_sphereProdPoint c R) (sphereProdPoint_mem c hR)),
    iteratedActFlux_fundamentalSolution_sub ρ hx hΩ hsub hf]

end CliffordAnalysis
