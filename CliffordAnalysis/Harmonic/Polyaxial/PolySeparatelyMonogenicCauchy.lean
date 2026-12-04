/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Harmonic.Polyaxial.SeparatelyMonogenicCauchy

/-!
# Cauchy's integral formula on products of `N` balls

**Theorem 3.2.2** of [DSS92, II.3.2, pp. 244–245] for `ℝ^m = ℝ^{a₀+1} × ⋯ × ℝ^{a_{N−1}+1}`: a
function `f` separately monogenic near the closed product `∏ⱼ B̄(cⱼ, Rⱼ)` is, at every `x` of
the open product, `f(x) = ∫_{∂Σ₀} E₀(y₀ − x₀) dσ₀ ⋯ ∫_{∂Σ_{N−1}} E_{N−1}(y_{N−1} − x_{N−1})
dσ_{N−1} f(y)`, obtained, as in the source, "by applying Cauchy's Integral Formula repeatedly".
Values are in a finite-dimensional real normed space `W` on which block `j` acts through
`ρⱼ : Cl_{0,a_j+1} → End W`, as in `Harmonic/Polyaxial/SeparatelyMonogenicCauchy.lean` (two blocks).

* `IsPolySeparatelyMonogenicOn ρ f Ω` — on every slice in block `j`, `f` is `C¹` in `x_j` and
  `∂_{x_j} f = 0` at the points of `Ω`, `e` acting through `ρⱼ` [DSS92, II.3.1, Definition 3.1.1,
  p. 243]; it passes to the slices `x' ↦ f(y₀, x')` of the remaining blocks
  (`IsPolySeparatelyMonogenicOn.cons`).
* `iteratedActFlux ρ c R K f` — the iterated flux
  `∫_{|y₀−c₀|=R₀} K₀(y₀) dσ₀ ⋯ ∫_{|y_{N−1}−c_{N−1}|=R_{N−1}} K_{N−1}(y_{N−1}) dσ_{N−1} f(y)`, the
  first block outermost, by recursion on `N` (`actFlux` in each block).
* `iteratedActFlux_fundamentalSolution_sub` — **Theorem 3.2.2**: for `f` separately monogenic on
  an open `Ω ⊇ ∏ⱼ B̄(cⱼ, Rⱼ)` and `xⱼ ∈ B(cⱼ, Rⱼ)`,
  `iteratedActFlux ρ c R (fun j y => Eⱼ(y − xⱼ)) f = f(x)`, by induction on `N`: the one-block
  formula `actFlux_fundamentalSolution_sub` in `x₀` at `x' = (x₁, …)`, the induction hypothesis
  for `x' ↦ f(y₀, x')` at every `y₀` of the first sphere.

## Deviations from the source

The domains `Σⱼ` are balls rather than compact oriented manifolds with boundary, and `f` is
assumed `C¹` in each block separately (the source obtains real analyticity from Siciak's theorem,
its Theorem 3.2.1, not formalized); no joint regularity is needed for the iterated form. The
source's `V` is any finite-dimensional real normed space with the block actions `ρⱼ`;
`E(x) = x̄/(A_m |x|^m)` is `fundamentalSolution` and `dσ_y = ω R^{m−1} dσ(ω)` the parametrization
of `actFlux`. The surface integral over the product `∏ⱼ ∂Σⱼ` is read iterated.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set

open ClassicalAnalysis

namespace CliffordAnalysis

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- `f` is separately monogenic on `Ω ⊆ ℝ^{a₀+1} × ⋯ × ℝ^{a_{N−1}+1}` [DSS92, II.3.1,
Definition 3.1.1, p. 243]: on every slice in block `j` it is `C¹` in `x_j`, and `∂_{x_j} f = 0`
at the points of `Ω`, the block Dirac operator acting through `ρⱼ`. -/
def IsPolySeparatelyMonogenicOn {N : ℕ} {a : Fin N → ℕ}
    (ρ : ∀ j, EuclideanCliffordAlgebra (a j + 1) →ₐ[ℝ] Module.End ℝ W)
    (f : (∀ j, EuclideanPoint (a j + 1)) → W) (Ω : Set (∀ j, EuclideanPoint (a j + 1))) : Prop :=
  ∀ j, (∀ x, ContDiffOn ℝ 1 (fun y => f (Function.update x j y))
      {y | Function.update x j y ∈ Ω}) ∧
    ∀ x ∈ Ω, actDirac (ρ j) (fun y => f (Function.update x j y)) (x j) = 0

/-- The slices `x' ↦ f(y₀, x')` of a separately monogenic function are separately monogenic in
the remaining blocks. -/
theorem IsPolySeparatelyMonogenicOn.cons {N : ℕ} {a : Fin (N + 1) → ℕ}
    {ρ : ∀ j, EuclideanCliffordAlgebra (a j + 1) →ₐ[ℝ] Module.End ℝ W}
    {f : (∀ j, EuclideanPoint (a j + 1)) → W} {Ω : Set (∀ j, EuclideanPoint (a j + 1))}
    (hf : IsPolySeparatelyMonogenicOn ρ f Ω) (y₀ : EuclideanPoint (a 0 + 1)) :
    IsPolySeparatelyMonogenicOn (fun j => ρ j.succ) (fun x' => f (Fin.cons y₀ x'))
      {x' | Fin.cons y₀ x' ∈ Ω} := by
  intro j
  refine ⟨fun x' => ?_, fun x' hx' => ?_⟩
  · have := (hf j.succ).1 (Fin.cons y₀ x')
    simpa only [Fin.cons_update, Set.mem_ofPred_eq] using this
  · have := (hf j.succ).2 (Fin.cons y₀ x') hx'
    simpa only [Fin.cons_update, Fin.cons_succ] using this

/-- In the first block, `y₀ ↦ f(y₀, x')` is `C¹` on the slice of `Ω`. -/
theorem IsPolySeparatelyMonogenicOn.contDiffOn_cons {N : ℕ} {a : Fin (N + 1) → ℕ}
    {ρ : ∀ j, EuclideanCliffordAlgebra (a j + 1) →ₐ[ℝ] Module.End ℝ W}
    {f : (∀ j, EuclideanPoint (a j + 1)) → W} {Ω : Set (∀ j, EuclideanPoint (a j + 1))}
    (hf : IsPolySeparatelyMonogenicOn ρ f Ω) (x' : ∀ j : Fin N, EuclideanPoint (a j.succ + 1)) :
    ContDiffOn ℝ 1 (fun y₀ => f (Fin.cons y₀ x')) {y₀ | Fin.cons y₀ x' ∈ Ω} := by
  have := (hf 0).1 (Fin.cons 0 x')
  simpa only [Fin.update_cons_zero] using this

/-- In the first block, `∂_{x₀} f(·, x') = 0` on the slice of `Ω`. -/
theorem IsPolySeparatelyMonogenicOn.actDirac_cons {N : ℕ} {a : Fin (N + 1) → ℕ}
    {ρ : ∀ j, EuclideanCliffordAlgebra (a j + 1) →ₐ[ℝ] Module.End ℝ W}
    {f : (∀ j, EuclideanPoint (a j + 1)) → W} {Ω : Set (∀ j, EuclideanPoint (a j + 1))}
    (hf : IsPolySeparatelyMonogenicOn ρ f Ω) (x' : ∀ j : Fin N, EuclideanPoint (a j.succ + 1))
    (y₀ : EuclideanPoint (a 0 + 1)) (hy₀ : Fin.cons y₀ x' ∈ Ω) :
    actDirac (ρ 0) (fun y => f (Fin.cons y x')) y₀ = 0 := by
  have := (hf 0).2 (Fin.cons y₀ x') hy₀
  simpa only [Fin.update_cons_zero, Fin.cons_zero] using this

/-- **The iterated flux** `∫_{|y₀−c₀|=R₀} K₀(y₀) dσ₀ ⋯ ∫_{|y_{N−1}−c_{N−1}|=R_{N−1}}
K_{N−1}(y_{N−1}) dσ_{N−1} f(y)` through the product of the spheres, the first block outermost;
for `N = 0` the value of `f` at the unique point. -/
def iteratedActFlux : {N : ℕ} → {a : Fin N → ℕ} →
    (∀ j, EuclideanCliffordAlgebra (a j + 1) →ₐ[ℝ] Module.End ℝ W) →
    (∀ j, EuclideanPoint (a j + 1)) → (Fin N → ℝ) →
    (∀ j, EuclideanPoint (a j + 1) → EuclideanCliffordAlgebra (a j + 1)) →
    ((∀ j, EuclideanPoint (a j + 1)) → W) → W
  | 0, _, _, _, _, _, f => f fun j => Fin.elim0 j
  | _ + 1, _, ρ, c, R, K, f => actFlux (ρ 0) (c 0) (R 0) (K 0) fun y₀ =>
      iteratedActFlux (fun j => ρ j.succ) (fun j => c j.succ) (fun j => R j.succ)
        (fun j => K j.succ) fun x' => f (Fin.cons y₀ x')

theorem iteratedActFlux_zero {a : Fin 0 → ℕ}
    (ρ : ∀ j, EuclideanCliffordAlgebra (a j + 1) →ₐ[ℝ] Module.End ℝ W)
    (c : ∀ j, EuclideanPoint (a j + 1)) (R : Fin 0 → ℝ)
    (K : ∀ j, EuclideanPoint (a j + 1) → EuclideanCliffordAlgebra (a j + 1))
    (f : (∀ j, EuclideanPoint (a j + 1)) → W) (x : ∀ j, EuclideanPoint (a j + 1)) :
    iteratedActFlux ρ c R K f = f x := by
  show f _ = f x
  congr 1
  exact Subsingleton.elim _ _

theorem iteratedActFlux_succ {N : ℕ} {a : Fin (N + 1) → ℕ}
    (ρ : ∀ j, EuclideanCliffordAlgebra (a j + 1) →ₐ[ℝ] Module.End ℝ W)
    (c : ∀ j, EuclideanPoint (a j + 1)) (R : Fin (N + 1) → ℝ)
    (K : ∀ j, EuclideanPoint (a j + 1) → EuclideanCliffordAlgebra (a j + 1))
    (f : (∀ j, EuclideanPoint (a j + 1)) → W) :
    iteratedActFlux ρ c R K f = actFlux (ρ 0) (c 0) (R 0) (K 0) fun y₀ =>
      iteratedActFlux (fun j => ρ j.succ) (fun j => c j.succ) (fun j => R j.succ)
        (fun j => K j.succ) fun x' => f (Fin.cons y₀ x') :=
  rfl

/-- **Cauchy's integral formula on a product of `N` balls** [DSS92, II.3.2, Theorem 3.2.2,
pp. 244–245], iterated: for `f` separately monogenic on an open `Ω ⊇ ∏ⱼ B̄(cⱼ, Rⱼ)` and `x` in
the open product,
`f(x) = ∫_{|y₀−c₀|=R₀} E₀(y₀ − x₀) dσ₀ ⋯ ∫_{|y_{N−1}−c_{N−1}|=R_{N−1}} E_{N−1}(y_{N−1} − x_{N−1})
dσ_{N−1} f(y)`. -/
theorem iteratedActFlux_fundamentalSolution_sub [FiniteDimensional ℝ W] :
    ∀ {N : ℕ} {a : Fin N → ℕ} (ρ : ∀ j, EuclideanCliffordAlgebra (a j + 1) →ₐ[ℝ] Module.End ℝ W)
      {c x : ∀ j, EuclideanPoint (a j + 1)} {R : Fin N → ℝ},
      (∀ j, x j ∈ euclideanBall (c j) (R j)) →
      ∀ {f : (∀ j, EuclideanPoint (a j + 1)) → W} {Ω : Set (∀ j, EuclideanPoint (a j + 1))},
      IsOpen Ω → Set.pi univ (fun j => euclideanClosedBall (c j) (R j)) ⊆ Ω →
      IsPolySeparatelyMonogenicOn ρ f Ω →
      iteratedActFlux ρ c R (fun j y => fundamentalSolution (a j + 1) (y - x j)) f = f x
  | 0, _, ρ, c, x, R, _, f, Ω, _, _, _ => iteratedActFlux_zero ρ c R _ f x
  | N + 1, a, ρ, c, x, R, hx, f, Ω, hΩ, hsub, hf => by
    have hR₀ : 0 ≤ R 0 := (euclideanNorm_nonneg _).trans (hx 0).le
    have hcont₀ : Continuous fun y₀ : EuclideanPoint (a 0 + 1) =>
        (Fin.cons y₀ (fun j => x j.succ) : ∀ j, EuclideanPoint (a j + 1)) := by fun_prop
    have hcons : ∀ (y₀ : EuclideanPoint (a 0 + 1))
        (x' : ∀ j : Fin N, EuclideanPoint (a j.succ + 1)),
        y₀ ∈ euclideanClosedBall (c 0) (R 0) →
        x' ∈ Set.pi univ (fun j : Fin N => euclideanClosedBall (c j.succ) (R j.succ)) →
        (Fin.cons y₀ x' : ∀ j, EuclideanPoint (a j + 1)) ∈ Ω := fun y₀ x' hy₀ hx' =>
      hsub fun j _ => by
        refine Fin.cases ?_ (fun i => ?_) j
        · simpa only [Fin.cons_zero] using hy₀
        · simpa only [Fin.cons_succ] using hx' i trivial
    have hx' : (fun j : Fin N => x j.succ) ∈ Set.pi univ
        (fun j : Fin N => euclideanClosedBall (c j.succ) (R j.succ)) := fun j _ =>
      euclideanBall_subset_euclideanClosedBall _ _ (hx j.succ)
    -- the induction hypothesis at every point of the first sphere
    have hinner : ∀ y₀ ∈ euclideanClosedBall (c 0) (R 0),
        iteratedActFlux (fun j => ρ j.succ) (fun j => c j.succ) (fun j => R j.succ)
          (fun j y => fundamentalSolution (a j.succ + 1) (y - x j.succ))
          (fun x' => f (Fin.cons y₀ x')) = f (Fin.cons y₀ fun j => x j.succ) := fun y₀ hy₀ =>
      iteratedActFlux_fundamentalSolution_sub (fun j => ρ j.succ) (fun j => hx j.succ)
        (hΩ.preimage (by fun_prop)) (fun x' hx' => hcons y₀ x' hy₀ hx') (hf.cons y₀)
    -- the one-block formula in the first block
    have hU : IsOpen {y₀ | (Fin.cons y₀ (fun j => x j.succ) : ∀ j, EuclideanPoint (a j + 1)) ∈ Ω} :=
      hΩ.preimage hcont₀
    have h₀ := actFlux_fundamentalSolution_sub (ρ 0) (hx 0) hU
      (fun y₀ hy₀ => hcons y₀ _ hy₀ hx') (hf.contDiffOn_cons _)
      (fun y₀ hy₀ => hf.actDirac_cons _ y₀ hy₀)
    have hxeq : (Fin.cons (x 0) (fun j => x j.succ) : ∀ j, EuclideanPoint (a j + 1)) = x :=
      Fin.cons_self_tail x
    rw [hxeq] at h₀
    rw [iteratedActFlux_succ, ← h₀]
    unfold actFlux
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    simp only
    rw [hinner _ (sphere_point_mem_euclideanClosedBall (c 0) hR₀ u)]

end CliffordAnalysis
