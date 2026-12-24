/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.FunctionTheory.CK.CKTaylorFueter
public import CliffordAnalysis.FunctionTheory.CK.CKSzegoModule
public import CliffordAnalysis.Polynomial.CliffordReproducingKernel
public import CliffordAnalysis.Polynomial.CliffordRightFunctionals

/-!
# The comparator challenge: [DB78]

Generated from `CliffordAnalysis/Literature/DelangheBrackx1978HilbertModules.lean`, not written by hand:
its statements, word for word, with `sorry`, importing what it imports.
-/

public section

open MeasureTheory Set Filter Topology

open scoped ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis.Comparator.DB78

local notation "𝔈" => euclideanCliffordCoordinateEquiv

variable {n : ℕ}

/-! ## §1 -/

/-- **[DB78, Proposition 1.1], p. 548**: let `X` be a right `A`-module and `T` a right `A`-linear
functional on `X`; then `τ_e T` is a real linear functional on `X` and `T = 0` iff `τ_e T = 0`. -/
theorem proposition_1_1 {X : Type*} [AddCommGroup X] [Module ℝ X]
    [Module (EuclideanCliffordAlgebra n)ᵐᵒᵖ X] [IsScalarTower ℝ (EuclideanCliffordAlgebra n)ᵐᵒᵖ X]
    (T : X →ₗ[(EuclideanCliffordAlgebra n)ᵐᵒᵖ] EuclideanCliffordAlgebra n) :
    T = 0 ↔ cliffordRightTraceFunctional T = 0 := sorry

/-- **[DB78, Proposition 1.2], p. 549**: `A` is a (finite-dimensional) `H*`-algebra:
`(xy, z)₀ = (y, x̄z)₀` and `(yx, z)₀ = (y, zx̄)₀`. -/
theorem proposition_1_2 (x y z : EuclideanCliffordAlgebra n) :
    cliffordInnerZero n (x * y) z = cliffordInnerZero n y (cliffordConj x * z) ∧
      cliffordInnerZero n (y * x) z = cliffordInnerZero n y (z * cliffordConj x) := sorry

section HilbertModule

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [Module (EuclideanCliffordAlgebra n) X] [IsScalarTower ℝ (EuclideanCliffordAlgebra n) X]
  {c : X → X → EuclideanCliffordAlgebra n}

omit [CompleteSpace X] [IsScalarTower ℝ (EuclideanCliffordAlgebra n) X] in
/-- **[DB78, Proposition 1.3], p. 551** (Bessel's inequality): if `(fᵢ)` is an orthonormal family
in `X`, then for any `f ∈ X`, `∑ᵢ |(fᵢ, f)|₀² ≤ ‖f‖²`. -/
theorem proposition_1_3 (hc : IsCliffordInner c) (hs : ∀ f g, c g f = cliffordConj (c f g))
    (hv : ∀ (a : EuclideanCliffordAlgebra n) (f : X),
      inner ℝ (a • f) (a • f) ≤ cliffordInnerZero n a a * inner ℝ f f)
    {ι : Type*} (s : Finset ι) (e : ι → X) (h1 : ∀ i ∈ s, inner ℝ (e i) (e i) = (1 : ℝ))
    (h0 : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → c (e i) (e j) = 0) (f : X) :
    ∑ i ∈ s, cliffordInnerZero n (c f (e i)) (c f (e i)) ≤ ‖f‖ ^ 2 := sorry

omit [CompleteSpace X] in
/-- **[DB78, Proposition 1.3, Corollary 1], p. 551** (Cauchy–Schwarz): `|(f, g)|₀ ≤ ‖f‖ ‖g‖`. -/
theorem corollary_1_3 (hc : IsCliffordInner c) (hs : ∀ f g, c g f = cliffordConj (c f g))
    (hv : ∀ (a : EuclideanCliffordAlgebra n) (f : X),
      inner ℝ (a • f) (a • f) ≤ cliffordInnerZero n a a * inner ℝ f f) (f g : X) :
    cliffordInnerZero n (c f g) (c f g) ≤ (‖f‖ * ‖g‖) ^ 2 := sorry

/-- **[DB78, Theorem 1.1], p. 551** (Riesz representation theorem): an `A`-linear functional `T`
on the Hilbert `A`-module `X` is bounded iff there exists an element `g ∈ X` with `T(f) = (f, g)`
for all `f ∈ X`. -/
theorem theorem_1_1 (hc : IsCliffordInner c)
    (T : X →ₗ[EuclideanCliffordAlgebra n] EuclideanCliffordAlgebra n) :
    Continuous (traceFunctional ∅ T) ↔ ∃ g, ∀ f, T f = c f g := sorry

omit [CompleteSpace X] [IsScalarTower ℝ (EuclideanCliffordAlgebra n) X] in
/-- **[DB78, Theorem 1.1], p. 551**: the element `g` is unique. -/
theorem theorem_1_1_unique (hc : IsCliffordInner c) {g g' : X} (h : ∀ f, c f g = c f g') :
    g = g' := sorry

/-- **[DB78, Proposition 1.4], p. 552**: if `E ≠ X` is a closed submodule of `X`, there exists a
non-zero element `f ∈ X` with `f ⊥ E`. -/
theorem proposition_1_4 (hc : IsCliffordInner c) (E : Submodule (EuclideanCliffordAlgebra n) X)
    (hE : IsClosed (E : Set X)) (hne : E ≠ ⊤) : ∃ f ≠ 0, ∀ h ∈ E, c h f = 0 := sorry

/-- **[DB78, Proposition 1.4, Corollary 1], p. 552**: a submodule `E` is total iff `f ⊥ E`
implies `f = 0`. -/
theorem corollary_1_4 (hc : IsCliffordInner c) (E : Submodule (EuclideanCliffordAlgebra n) X) :
    (E.restrictScalars ℝ).topologicalClosure = ⊤ ↔ ∀ f, (∀ h ∈ E, c h f = 0) → f = 0 := sorry

/-- **[DB78, Proposition 1.5 (i)], p. 553**: for `E` a closed submodule, `E = E^⊥⊥`. -/
theorem proposition_1_5_i (hc : IsCliffordInner c) (hs : ∀ f g, c g f = cliffordConj (c f g))
    (E : Submodule (EuclideanCliffordAlgebra n) X) (hE : IsClosed (E : Set X)) :
    cliffordOrthogonal hc hs (cliffordOrthogonal hc hs E) = E := sorry

/-- **[DB78, Proposition 1.5 (ii)], p. 553**: `E + F` is a closed submodule if `E ⊥ F`. -/
theorem proposition_1_5_ii (hc : IsCliffordInner c) (E F : Submodule (EuclideanCliffordAlgebra n) X)
    (hE : IsClosed (E : Set X)) (hF : IsClosed (F : Set X)) (hEF : ∀ f ∈ E, ∀ g ∈ F, c f g = 0) :
    IsClosed ((E ⊔ F : Submodule (EuclideanCliffordAlgebra n) X) : Set X) := sorry

/-- **[DB78, Theorem 1.2], p. 553** (projection theorem): `X = E ⊕ E^⊥` for `E` closed. -/
theorem theorem_1_2 (hc : IsCliffordInner c) (hs : ∀ f g, c g f = cliffordConj (c f g))
    (E : Submodule (EuclideanCliffordAlgebra n) X) (hE : IsClosed (E : Set X)) :
    IsCompl E (cliffordOrthogonal hc hs E) := sorry

/-- **[DB78, Theorem 1.3], p. 554** (Aronszajn–Bergman): `X` is a Hilbert module with reproducing
kernel iff for any `t ∈ E` there exists a constant `C(t) > 0` with `|f(t)|₀ ≤ C(t) ‖f‖`. -/
theorem theorem_1_3 (hc : IsCliffordInner c) (hs : ∀ f g, c g f = cliffordConj (c f g))
    (hv : ∀ (a : EuclideanCliffordAlgebra n) (f : X),
      inner ℝ (a • f) (a • f) ≤ cliffordInnerZero n a a * inner ℝ f f)
    {E : Type*} (T : E → X →ₗ[EuclideanCliffordAlgebra n] EuclideanCliffordAlgebra n) :
    (∃ k : E → X, ∀ t f, T t f = c f (k t)) ↔
      ∀ t, ∃ C : ℝ, ∀ f, cliffordInnerZero n (T t f) (T t f) ≤ (C * ‖f‖) ^ 2 := sorry

omit [CompleteSpace X] [IsScalarTower ℝ (EuclideanCliffordAlgebra n) X] in
/-- **[DB78, Proposition 1.6], p. 555**: if `X` admits a reproducing kernel, it is unique. -/
theorem proposition_1_6 (hc : IsCliffordInner c) {E : Type*}
    (T : E → X →ₗ[EuclideanCliffordAlgebra n] EuclideanCliffordAlgebra n) {k k' : E → X}
    (hk : ∀ t f, T t f = c f (k t)) (hk' : ∀ t f, T t f = c f (k' t)) : k = k' := sorry

end HilbertModule

/-- **[DB78, §1.2.2], pp. 553–554**: `L₂(Ω; A)` is a Hilbert `A`-module with `(f, g) = ∫ f ḡ`. -/
theorem section_1_2_2 (Ω : Set (EuclideanPoint (n + 1))) :
    IsCliffordInner (cliffordL2Inner (n := n) (volume.restrict Ω)) ∧
      ∀ f g : CliffordL2 (volume.restrict Ω) n,
        cliffordL2Inner _ g f = cliffordConj (cliffordL2Inner _ f g) := sorry

/-! ## §2 -/

/-- **[DB78, Proposition 2.1], p. 557** (Stokes), on a ball: for `f`, `g ∈ C₁(Ω; A)`,
`∫_{∂C} f dσ g = ∫_C (fD·g + f·Dg) dx^{m+1}`. -/
theorem proposition_2_1 {c : EuclideanPoint (n + 1)} {R : ℝ} (hR : 0 < R)
    {f g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} {Ω : Set (EuclideanPoint (n + 1))}
    (hΩ : IsOpen Ω) (hsub : euclideanClosedBall c R ⊆ Ω)
    (hf : ContDiffOn ℝ 1 (fun y => 𝔈 n (f y)) Ω) (hg : ContDiffOn ℝ 1 (fun y => 𝔈 n (g y)) Ω) :
    ckBallFlux c R f g = ∫ y in euclideanBall c R,
      𝔈 n (ckPointRightDirac f y * g y + f y * ckPointDirac g y) := sorry

/-- **[DB78, Proposition 2.2], p. 557** (Green's identity), on a ball: for `f`, `g ∈ C_k(Ω; A)`,
`∫_{∂C} ∑_{j<k} (−1)ʲ fD^{k−1−j} dσ Dʲg = ∫_C (fDᵏ·g + (−1)^{k−1} f·Dᵏg) dx^{m+1}`. -/
theorem proposition_2_2 (k : ℕ) {c : EuclideanPoint (n + 1)} {R : ℝ} (hR : 0 < R)
    {f g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} {Ω : Set (EuclideanPoint (n + 1))}
    (hΩ : IsOpen Ω) (hsub : euclideanClosedBall c R ⊆ Ω)
    (hf : ContDiffOn ℝ (k + 1 : ℕ) (fun y => 𝔈 n (f y)) Ω)
    (hg : ContDiffOn ℝ (k + 1 : ℕ) (fun y => 𝔈 n (g y)) Ω) :
    ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j •
        ckBallFlux c R (ckPointRightDirac^[k - j] f) (ckPointDirac^[j] g) =
      (∫ y in euclideanBall c R, 𝔈 n (ckPointRightDirac^[k + 1] f y * g y)) +
        (-1 : ℝ) ^ k • ∫ y in euclideanBall c R, 𝔈 n (f y * ckPointDirac^[k + 1] g y) := sorry

/-- **[DB78, Proposition 2.2, Corollary 1], p. 558**: if `f` is right and `g` left `k`-monogenic
in `Ω`, `∫_{∂C} ∑_{j<k} (−1)ʲ fD^{k−1−j} dσ Dʲg = 0`. -/
theorem corollary_2_2 (k : ℕ) {c : EuclideanPoint (n + 1)} {R : ℝ} (hR : 0 < R)
    {f g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} {Ω : Set (EuclideanPoint (n + 1))}
    (hΩ : IsOpen Ω) (hsub : euclideanClosedBall c R ⊆ Ω)
    (hf : ContDiffOn ℝ (k + 1 : ℕ) (fun y => 𝔈 n (f y)) Ω)
    (hg : ContDiffOn ℝ (k + 1 : ℕ) (fun y => 𝔈 n (g y)) Ω)
    (hfD : EqOn (ckPointRightDirac^[k + 1] f) 0 Ω) (hgD : EqOn (ckPointDirac^[k + 1] g) 0 Ω) :
    ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j •
        ckBallFlux c R (ckPointRightDirac^[k - j] f) (ckPointDirac^[j] g) = 0 := sorry

/-- **[DB78, §2.2], p. 558**: `g_k ∈ C_∞(ℝ^{m+1} ∖ {0})`. -/
theorem section_2_2_smooth (k : ℕ) :
    ContDiffOn ℝ ∞ (fun y => 𝔈 n (ckPolyFundamentalSolution n k y)) {y | y ≠ 0} := sorry

/-- **[DB78, §2.2], p. 558**: `Dʲg_k = g_{k−j}` and `Dᵏg_k = 0` in `ℝ^{m+1} ∖ {0}`. -/
theorem section_2_2_left (k j : ℕ) {x : EuclideanPoint (n + 1)} (hx : x ≠ 0) :
    (ckPointDirac^[j] (ckPolyFundamentalSolution n (k + j))) x =
        ckPolyFundamentalSolution n k x ∧
      (ckPointDirac^[k + 1] (ckPolyFundamentalSolution n k)) x = 0 := sorry

/-- **[DB78, §2.2], p. 558**: `g_kDʲ = g_{k−j}` and `g_kDᵏ = 0` in `ℝ^{m+1} ∖ {0}`. -/
theorem section_2_2_right (k j : ℕ) {x : EuclideanPoint (n + 1)} (hx : x ≠ 0) :
    (ckPointRightDirac^[j] (ckPolyFundamentalSolution n (k + j))) x =
        ckPolyFundamentalSolution n k x ∧
      (ckPointRightDirac^[k + 1] (ckPolyFundamentalSolution n k)) x = 0 := sorry

/-- **[DB78, Theorem 2.1], p. 558** (Cauchy's formula), on a ball: for `f` left `k`-monogenic in
`Ω` and `x ∈ S̊`, `f(x) = ∫_{∂S} ∑_{j<k} (−1)ʲ g_{j+1}(u − x) dσ_u Dʲf(u)`. -/
theorem theorem_2_1 (k : ℕ) {c x : EuclideanPoint (n + 1)} {R : ℝ}
    (hx : x ∈ euclideanBall c R) {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    {Ω : Set (EuclideanPoint (n + 1))} (hΩ : IsOpen Ω) (hsub : euclideanClosedBall c R ⊆ Ω)
    (hf : ContDiffOn ℝ (k + 1 : ℕ) (fun y => 𝔈 n (f y)) Ω)
    (hD : EqOn (ckPointDirac^[k + 1] f) 0 Ω) :
    𝔈 n (f x) = ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j •
        ckBallFlux c R (fun y => ckPolyFundamentalSolution n j (y - x)) (ckPointDirac^[j] f) := sorry

/-- **[DB78, Theorem 2.1, Corollary 1], p. 559** (mean value theorem): if `f` is left
`k`-monogenic in `Ω` and `B̄(a, t) ⊆ Ω`,
`f(a) = (1/(t^{m+1}V_{m+1})) ∫_{B(a,t)} ∑_{j<k} (−1)ʲ ((u₀ − a₀)ʲ/j!) Dʲf(u) du^{m+1}`. -/
theorem corollary_2_1 (k : ℕ) {a : EuclideanPoint (n + 1)} {t : ℝ} (ht : 0 < t)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} {Ω : Set (EuclideanPoint (n + 1))}
    (hΩ : IsOpen Ω) (hsub : euclideanClosedBall a t ⊆ Ω)
    (hf : ContDiffOn ℝ (k + 1 : ℕ) (fun y => 𝔈 n (f y)) Ω)
    (hD : EqOn (ckPointDirac^[k + 1] f) 0 Ω) :
    𝔈 n (f a) = (volume.real (euclideanBall a t))⁻¹ • ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j •
      ∫ u in euclideanBall a t, 𝔈 n (ckAxisMonomial j (u - a) • ckPointDirac^[j] f u) := sorry

/-- **[DB78, Proposition 2.3], p. 560**: let `Q_p` be a homogeneous polynomial of degree `p`. Then
for any `x ∈ ℝ^{m+1}`, `Q_p(x) = ∑_{j=0}^p ∑_{(l₁,…,l_{p−j})} (x₀ʲ/j!) V_{l₁…l_{p−j}}(x)
∂^{p−j}DʲQ_p/∂x_{l₁}⋯∂x_{l_{p−j}}`, where the second sum is taken over all combinations of
`(p − j)` of `1, 2, …, m`, repetitions being allowed. -/
theorem proposition_2_3 {p : ℕ} {Q : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hQ : ContDiff ℝ ∞ (fun y => 𝔈 n (Q y))) (hh : CKHomogeneous p Q) (x : EuclideanPoint (n + 1)) :
    Q x = ∑ j ∈ Finset.range (p + 1),
      ∑ c ∈ Finset.univ.filter (fun c : Fin (p - j) → Fin n => Monotone c),
        (x 0 ^ j / j.factorial) •
          (ckFueterV c x * ckPartialWord (Fin.succ ∘ c) (ckPointDirac^[j] Q) x) := sorry

/-- **[DB78, Proposition 2.3, Corollary 1], p. 561**: if the homogeneous polynomial `Q_p` of degree
`p` is left `k`-monogenic (`k ≤ p`), then for any `x ∈ ℝ^{m+1}`,
`Q_p(x) = ∑_{j=0}^{k−1} ∑_{(l₁,…,l_{p−j})} (x₀ʲ/j!) V_{l₁…l_{p−j}}(x)
∂^{p−j}DʲQ_p/∂x_{l₁}⋯∂x_{l_{p−j}}`. -/
theorem corollary_proposition_2_3 {p k : ℕ} (hk : k ≤ p)
    {Q : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hQ : ContDiff ℝ ∞ (fun y => 𝔈 n (Q y))) (hh : CKHomogeneous p Q)
    (hD : ∀ x, (ckPointDirac^[k] Q) x = 0) (x : EuclideanPoint (n + 1)) :
    Q x = ∑ j ∈ Finset.range k,
      ∑ c ∈ Finset.univ.filter (fun c : Fin (p - j) → Fin n => Monotone c),
        (x 0 ^ j / j.factorial) •
          (ckFueterV c x * ckPartialWord (Fin.succ ∘ c) (ckPointDirac^[j] Q) x) := sorry

/-- **[DB78, Proposition 2.4], p. 561**: the polynomials `(x₀ʲ/j!) V_{l₁…l_{p−j}}`, where
`(l₁, …, l_{p−j}) ∈ {1, 2, …, m}^{p−j}`, are both left and right `(j+1)`-monogenic in `ℝ^{m+1}`. -/
theorem proposition_2_4 {p j : ℕ} (l : Fin (p - j) → Fin n) :
    (∀ x, (ckPointDirac^[j + 1] fun y => (y 0 ^ j / j.factorial) • ckFueterV l y) x = 0) ∧
      ∀ x, (ckPointRightDirac^[j + 1] fun y => (y 0 ^ j / j.factorial) • ckFueterV l y) x = 0 := sorry

/-- **[DB78, Theorem 2.2 (i)], p. 563**: a left `k`-monogenic `f` in `Ω` is analytic in `Ω`. -/
theorem theorem_2_2_i (hn : 1 ≤ n) {Ω : Set (EuclideanPoint (n + 1))} (hΩ : IsOpen Ω) {k : ℕ}
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : ContDiffOn ℝ ∞ (fun y => 𝔈 n (f y)) Ω) (hD : EqOn (ckPointDirac^[k] f) 0 Ω) :
    AnalyticOnNhd ℝ (fun y => 𝔈 n (f y)) Ω := sorry

/-- **[DB78, Theorem 2.2 (ii)], p. 563**: let `f` be left `k`-monogenic in `Ω`; then for each
`a ∈ Ω` there exists an open neighbourhood `Ω_a` of `a` with `Ω_a ⊆ Ω` such that in `Ω_a`
`f(x) = ∑_{p=0}^∞ ∑_{j=0}^{inf(p,k−1)} 1/(j!(p−j)!) ∑_{l₁,…,l_{p−j}=1}^m (x₀ − a₀)ʲ
(z_{l₁} − a'_{l₁}) ⋯ (z_{l_{p−j}} − a'_{l_{p−j}}) ∂^{p−j}Dʲf/∂x_{l₁}⋯∂x_{l_{p−j}}|_{x=a}`, where
`a'_l = a_l e₀ − a₀ e_l`. -/
theorem theorem_2_2_ii (hn : 1 ≤ n) {Ω : Set (EuclideanPoint (n + 1))} (hΩ : IsOpen Ω) {k : ℕ}
    (hk : 1 ≤ k) {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : ContDiffOn ℝ k (fun y => 𝔈 n (f y)) Ω) (hD : EqOn (ckPointDirac^[k] f) 0 Ω)
    {a : EuclideanPoint (n + 1)} (ha : a ∈ Ω) :
    ∃ Ωa : Set (EuclideanPoint (n + 1)), IsOpen Ωa ∧ a ∈ Ωa ∧ Ωa ⊆ Ω ∧ ∀ x ∈ Ωa,
      HasSum (fun p => 𝔈 n (∑ j ∈ Finset.range (min p (k - 1) + 1), ∑ s : Fin (p - j) → Fin n,
        ((j.factorial : ℝ) * (p - j).factorial)⁻¹ • ((x 0 - a 0) ^ j •
          ((List.ofFn fun i => ckFueterZ (s i) x - ckFueterZ (s i) a).prod *
            ckPartialWord (Fin.succ ∘ s) (ckPointDirac^[j] f) a)))) (𝔈 n (f x)) := sorry

/-! ## §3 -/

/-- **[DB78, Theorem 3.1], p. 564**: `(M_k(Ω; A), 𝒫)` is a right Fréchet `A`-module: a Cauchy
sequence for compact convergence converges, in `M_k(Ω; A)`, with all `Dʲfᵢ → Dʲf`. -/
theorem theorem_3_1 (hn : 1 ≤ n) {k : ℕ} {Ω : Set (EuclideanPoint (n + 1))} (hΩ : IsOpen Ω)
    {F : ℕ → EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hF : ∀ i, ContDiffOn ℝ k (fun y => 𝔈 n (F i y)) Ω ∧ EqOn (ckPointDirac^[k] (F i)) 0 Ω)
    (hC : ∀ K ⊆ Ω, IsCompact K → UniformCauchySeqOn (fun i y => 𝔈 n (F i y)) atTop K) :
    ∃ f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n,
      (ContDiffOn ℝ k (fun y => 𝔈 n (f y)) Ω ∧ EqOn (ckPointDirac^[k] f) 0 Ω) ∧
      ∀ j, TendstoLocallyUniformlyOn (fun i y => 𝔈 n ((ckPointDirac^[j] (F i)) y))
        (fun y => 𝔈 n ((ckPointDirac^[j] f) y)) atTop Ω := sorry

/-- **[DB78, §3.2], p. 565**: `ML²_k(Ω; A) = {f ∈ M_k(Ω; A) : Dʲf ∈ L₂(Ω; A), j < k}`. -/
theorem section_3_2 (k : ℕ) (Ω : Set (EuclideanPoint (n + 1)))
    (f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n) :
    IsCKBergman k Ω f ↔ ContDiffOn ℝ k (fun y => 𝔈 n (f y)) Ω ∧
      EqOn (ckPointDirac^[k] f) 0 Ω ∧
        ∀ j < k, Integrable (fun x => ‖ckSelf f j x‖ ^ 2) (volume.restrict Ω) := sorry

/-- **[DB78, §3.2], p. 565**: `( , )_k` is an inner product on `ML²_k(Ω; A)` in the sense of
Definition 1.1. -/
theorem section_3_2_inner {k : ℕ} (hn : 1 ≤ n) {Ω : Set (EuclideanPoint (n + 1))} (hΩ : IsOpen Ω)
    [Fact (0 < k)] :
    IsCliffordInner (CKBergmanSpace.cliffordInner (k := k) (hn := hn) (hΩ := hΩ)) ∧
      ∀ f g : CKBergmanSpace k hn hΩ, CKBergmanSpace.cliffordInner g f =
        cliffordConj (CKBergmanSpace.cliffordInner f g) := sorry

/-- **[DB78, Theorem 3.2], p. 565**: let `t ∈ Ω` be fixed; then there exists a constant `C > 0`
with `|f(t)|₀ ≤ C(t) ‖f‖_k` for all `f ∈ ML²_k(Ω; A)`. -/
theorem theorem_3_2 {k : ℕ} (hk : 0 < k) (hn : 1 ≤ n) {Ω : Set (EuclideanPoint (n + 1))}
    (hΩ : IsOpen Ω) {r : ℝ} (hr : 0 < r) :
    ∃ C : ℝ, ∀ {t : EuclideanPoint (n + 1)}, euclideanClosedBall t r ⊆ Ω →
      ∀ {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}, IsCKBergman k Ω f →
        ‖CliffordSelf.ofCl (f t)‖ ≤ C * ckBergmanNorm k Ω f := sorry

/-- **[DB78, Theorem 3.2, Corollary 1], p. 566**: the seminorms `𝒫` of `M_k(Ω; A)` induced on
`ML²_k(Ω; A)` are weaker than `‖·‖_k`. -/
theorem corollary_3_2 {k : ℕ} (hk : 0 < k) (hn : 1 ≤ n) {Ω : Set (EuclideanPoint (n + 1))}
    (hΩ : IsOpen Ω) {K : Set (EuclideanPoint (n + 1))} (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ C : ℝ, ∀ f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n, IsCKBergman k Ω f →
      ∀ t ∈ K, ‖CliffordSelf.ofCl (f t)‖ ≤ C * ckBergmanNorm k Ω f := sorry

/-- **[DB78, Theorem 3.3], p. 566**: `ML²_k(Ω; A)` is a right Hilbert `A`-module: complete. -/
theorem theorem_3_3_complete {k : ℕ} (hk : 0 < k) (hn : 1 ≤ n) {Ω : Set (EuclideanPoint (n + 1))}
    (hΩ : IsOpen Ω) {F : ℕ → EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hF : ∀ i, IsCKBergman k Ω (F i))
    (hC : ∀ ε > 0, ∃ N, ∀ r ≥ N, ∀ s ≥ N, ckBergmanNorm k Ω (fun x => F r x - F s x) < ε) :
    ∃ f, IsCKBergman k Ω f ∧
      Tendsto (fun i => ckBergmanNorm k Ω (fun x => f x - F i x)) atTop (𝓝 0) := sorry

/-- **[DB78, Theorem 3.3], p. 566**: `ML²_k(Ω; A)` has a reproducing kernel `K_k`:
`f(t) = ∫_Ω ∑_{j<k} \overline{DʲK_k(x, t)} Dʲf(x) dx^{m+1}`. -/
theorem theorem_3_3_kernel {k : ℕ} (hk : 0 < k) (hn : 1 ≤ n) {Ω : Set (EuclideanPoint (n + 1))}
    (hΩ : IsOpen Ω) :
    ∃ K : EuclideanPoint (n + 1) → EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n,
      (∀ t ∈ Ω, IsCKBergman k Ω (fun x => K x t)) ∧
      ∀ f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n, IsCKBergman k Ω f → ∀ t ∈ Ω,
        f t = ckBergmanInner k Ω (fun x => K x t) f := sorry

/-- **[DB78, Theorem 3.4], p. 567**: `ML²_k(Ω; A)` is separable. -/
theorem theorem_3_4 {k : ℕ} (hn : 1 ≤ n) {Ω : Set (EuclideanPoint (n + 1))} (hΩ : IsOpen Ω)
    [Fact (0 < k)] : TopologicalSpace.SeparableSpace (CKBergmanSpace k hn hΩ) := sorry

/-- **[DB78, Proposition 3.1], p. 571**: if `i ≤ k`, then `ML²_i(Ω; A)` is a closed submodule of
`ML²_k(Ω; A)`. -/
theorem proposition_3_1 {i k : ℕ} (hik : i < k) (hn : 1 ≤ n) {Ω : Set (EuclideanPoint (n + 1))}
    (hΩ : IsOpen Ω) :
    (∀ f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n, IsCKBergman i Ω f →
      IsCKBergman k Ω f ∧ ckBergmanNorm k Ω f = ckBergmanNorm i Ω f) ∧
    ∀ (F : ℕ → EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n)
      (f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n),
      (∀ m, IsCKBergman i Ω (F m)) → IsCKBergman k Ω f →
      Tendsto (fun m => ckBergmanNorm k Ω (fun x => f x - F m x)) atTop (𝓝 0) →
      IsCKBergman i Ω f := sorry

/-- **[DB78, Definition 3.1, Remark], p. 568**: for all `i ∈ ℕ`, `0 ∉ G_i^{(k)}(Ω)` and
`G_i^{(k)}(Ω) ≠ ∅`. -/
theorem definition_3_1_remark {Ω : Set (EuclideanPoint (n + 1))} (hb : Bornology.IsBounded Ω)
    (t : EuclideanPoint (n + 1)) (e : ℕ ≃ (Fin n → ℕ)) (k i : ℕ) :
    (fun _ => (0 : EuclideanCliffordAlgebra n)) ∉ ckBergmanG e k Ω t i ∧
      (ckBergmanG e k Ω t i).Nonempty := sorry

/-- **[DB78, Lemma 3.1], p. 569**: for all `i`, `G_i^{(k)}(Ω)` is a closed convex subset of
`ML²_k(Ω; A)`, and it contains a unique element of minimal norm. -/
theorem lemma_3_1 (hn : 1 ≤ n) {Ω : Set (EuclideanPoint (n + 1))} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) {t : EuclideanPoint (n + 1)} (ht : t ∈ Ω)
    (e : ℕ ≃ (Fin n → ℕ)) (k i : ℕ) :
    Convex ℝ (ckBergmanG e k Ω t i) ∧
    (∀ (F : ℕ → EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n) f,
      (∀ m, F m ∈ ckBergmanG e k Ω t i) → IsCKBergman (k + 1) Ω f →
      Tendsto (fun m => ckBergmanNorm (k + 1) Ω (fun x => f x - F m x)) atTop (𝓝 0) →
      f ∈ ckBergmanG e k Ω t i) ∧
    ∃ g ∈ ckBergmanG e k Ω t i, IsMinOn (ckBergmanNorm (k + 1) Ω) (ckBergmanG e k Ω t i) g ∧
      ∀ g' ∈ ckBergmanG e k Ω t i, IsMinOn (ckBergmanNorm (k + 1) Ω) (ckBergmanG e k Ω t i) g' →
        EqOn g' g Ω := sorry

/-- **[DB78, Lemma 3.2], p. 569**: let `f ∈ ML²_k(Ω; A)`, `t ∈ Ω` and `(D^{k−1}f)^{(αⱼ)}(t) = 0`
for `j ≤ i`; then `(g_i^{(k)}, f)_k = 0`. -/
theorem lemma_3_2 (hn : 1 ≤ n) {Ω : Set (EuclideanPoint (n + 1))} (hΩ : IsOpen Ω)
    {t : EuclideanPoint (n + 1)} (ht : t ∈ Ω)
    {e : ℕ ≃ (Fin n → ℕ)} {k : ℕ} {g : ℕ → EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hg : IsCKBergmanMinimalFamily e k Ω t g) {i : ℕ}
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} (hf : IsCKBergman (k + 1) Ω f)
    (h0 : ∀ j ≤ i, ckSpatialDeriv (e j) (ckPointDirac^[k] f) t = 0) :
    ckBergmanInner (k + 1) Ω (g i) f = 0 := sorry

/-- **[DB78, Lemma 3.2, Corollary 1], p. 570**: if `i ≠ j`, then `(g_i^{(k)}, g_j^{(k)})_k = 0`;
so `(ψ_i^{(k)})` is an orthonormal sequence. -/
theorem corollary_lemma_3_2 (hn : 1 ≤ n) {Ω : Set (EuclideanPoint (n + 1))} (hΩ : IsOpen Ω)
    {t : EuclideanPoint (n + 1)} (ht : t ∈ Ω)
    {e : ℕ ≃ (Fin n → ℕ)} {k : ℕ} {g : ℕ → EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hg : IsCKBergmanMinimalFamily e k Ω t g) {i j : ℕ} (hij : i ≠ j) :
    ckBergmanInner (k + 1) Ω (g i) (g j) = 0 := sorry

/-- **[DB78, Lemma 3.3], p. 570**: for any `i`, `(ψ_i^{(k)}, ψ_i^{(k)})_k` is invertible in `A`. -/
theorem lemma_3_3 (hn : 1 ≤ n) {Ω : Set (EuclideanPoint (n + 1))} (hΩ : IsOpen Ω)
    {t : EuclideanPoint (n + 1)} (ht : t ∈ Ω)
    {e : ℕ ≃ (Fin n → ℕ)} {k : ℕ} {g : ℕ → EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hg : IsCKBergmanMinimalFamily e k Ω t g) (i : ℕ) :
    IsUnit (ckBergmanInner (k + 1) Ω (g i) (g i)) := sorry

/-- **[DB78, Lemma 3.4], p. 570**: if `f ∈ ML²_k(Ω; A)` is orthogonal to `{ψ_j^{(k)}, j ≤ i}`,
then `(D^{k−1}f)^{(αⱼ)}(t) = 0` for all `j ≤ i`. -/
theorem lemma_3_4 (hn : 1 ≤ n) {Ω : Set (EuclideanPoint (n + 1))} (hΩ : IsOpen Ω)
    {t : EuclideanPoint (n + 1)} (ht : t ∈ Ω)
    {e : ℕ ≃ (Fin n → ℕ)} {k : ℕ} {g : ℕ → EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hg : IsCKBergmanMinimalFamily e k Ω t g) {i : ℕ}
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} (hf : IsCKBergman (k + 1) Ω f)
    (h0 : ∀ j ≤ i, ckBergmanInner (k + 1) Ω (g j) f = 0) :
    ∀ j ≤ i, ckSpatialDeriv (e j) (ckPointDirac^[k] f) t = 0 := sorry

/-- **[DB78, Theorem 3.5], p. 571**: if `f ∈ ML²_k(Ω; A)` is orthogonal to `(ψ_i^{(k)})`, then
`f ∈ ML²_{k−1}(Ω; A)`. -/
theorem theorem_3_5 (hn : 1 ≤ n) {Ω : Set (EuclideanPoint (n + 1))} (hΩ : IsOpen Ω)
    (hc : IsConnected Ω) {t : EuclideanPoint (n + 1)} (ht : t ∈ Ω)
    {e : ℕ ≃ (Fin n → ℕ)} {k : ℕ} {g : ℕ → EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hg : IsCKBergmanMinimalFamily e k Ω t g)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} (hf : IsCKBergman (k + 1) Ω f)
    (h0 : ∀ i, ckBergmanInner (k + 1) Ω (g i) f = 0) : IsCKBergman k Ω f := sorry

/-- **[DB78, Theorem 3.6], p. 571**: if `f ∈ ML²_{k−1}(Ω; A)`, then `f` is orthogonal to
`(ψ_i^{(k)})`. -/
theorem theorem_3_6 (hn : 1 ≤ n) {Ω : Set (EuclideanPoint (n + 1))} (hΩ : IsOpen Ω)
    {t : EuclideanPoint (n + 1)} (ht : t ∈ Ω)
    {e : ℕ ≃ (Fin n → ℕ)} {k : ℕ} {g : ℕ → EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hg : IsCKBergmanMinimalFamily e k Ω t g)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} (hf : IsCKBergman k Ω f) (i : ℕ) :
    ckBergmanInner (k + 1) Ω (g i) f = 0 := sorry

/-- **[DB78, Theorem 3.7], p. 571**: `ML²_k(Ω; A) = ML²_{k−1}(Ω; A) ⊕ c(sp_A(ψ_i^{(k)}))`: every
`f ∈ ML²_k(Ω; A)` is `h + φ` with `h ∈ ML²_{k−1}(Ω; A)` and `φ` a `‖·‖_k`-limit of finite right
`A`-combinations of the `ψ_i^{(k)}`. -/
theorem theorem_3_7 (hn : 1 ≤ n) {Ω : Set (EuclideanPoint (n + 1))} (hΩ : IsOpen Ω)
    (hc : IsConnected Ω) {t : EuclideanPoint (n + 1)} (ht : t ∈ Ω)
    {e : ℕ ≃ (Fin n → ℕ)} {k : ℕ} {g : ℕ → EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hg : IsCKBergmanMinimalFamily e k Ω t g)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} (hf : IsCKBergman (k + 1) Ω f) :
    ∃ h, IsCKBergman k Ω h ∧ ∃ (N : ℕ → ℕ) (a : ℕ → ℕ → EuclideanCliffordAlgebra n),
      Tendsto (fun m => ckBergmanNorm (k + 1) Ω
        (fun x => f x - h x - ∑ i ∈ Finset.range (N m), g i x * a m i)) atTop (𝓝 0) := sorry

/-- **[DB78, Theorem 3.7, Corollary 1], p. 571**: `ML²_k(Ω; A) = ∑_{j=1}^k ⊕ c(sp_A(ψ_i^{(j)}))`:
every `f ∈ ML²_k(Ω; A)` is a `‖·‖_k`-limit of finite right `A`-combinations of the `ψ_i^{(j)}`,
`j ≤ k`. -/
theorem corollary_3_7 (hn : 1 ≤ n) {Ω : Set (EuclideanPoint (n + 1))} (hΩ : IsOpen Ω)
    (hc : IsConnected Ω) {t : EuclideanPoint (n + 1)} (ht : t ∈ Ω)
    {e : ℕ ≃ (Fin n → ℕ)} {k : ℕ}
    {g : ℕ → ℕ → EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hg : ∀ j, IsCKBergmanMinimalFamily e j Ω t (g j))
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} (hf : IsCKBergman k Ω f) :
    ∃ (N : ℕ → ℕ) (a : ℕ → ℕ → ℕ → EuclideanCliffordAlgebra n),
      Tendsto (fun m => ckBergmanNorm k Ω (fun x => f x - ∑ j ∈ Finset.range k,
        ∑ i ∈ Finset.range (N m), g j i x * a m j i)) atTop (𝓝 0) := sorry

/-! ## §4 -/

/-- **[DB78, Lemma 4.1], p. 572**: if `f ∈ M₁(B_R; A)` and `0 < r₁ ≤ r₂ < R`, then
`∫_{∂B_{r₁}} |f|₀² dS ≤ ∫_{∂B_{r₂}} |f|₀² dS`. -/
theorem lemma_4_1 (hn : 1 ≤ n) {R : ℝ} {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : IsCKMonogenicBall R f) {r₁ r₂ : ℝ} (h₁ : 0 < r₁) (h₁₂ : r₁ ≤ r₂) (h₂ : r₂ < R) :
    ckBallSphereNormSq f r₁ ≤ ckBallSphereNormSq f r₂ := sorry

/-- **[DB78, Theorem 4.1], p. 573**: if `t ∈ B_R`, there exists `C(t) > 0` with
`|f(t)|₀ ≤ C(t) ‖f‖_{2,R}` for all `f ∈ ML²(∂B_R; A)`. -/
theorem theorem_4_1 (hn : 1 ≤ n) {R : ℝ} {t : EuclideanPoint (n + 1)}
    (ht : t ∈ euclideanBall 0 R) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n), IsCKSzego R f →
      ‖CliffordSelf.ofCl (f t)‖ ≤ C * √(ckSzegoNormSq R f) := sorry

/-- **[DB78, Theorem 4.2], p. 574**: (i) `ML²(∂B_R; A)` is a right `A`-module; (ii) for any `f`,
`g ∈ ML²(∂B_R; A)`, `(f, g)_{2,R} = lim_{r → R} ∫_{∂B_r} f̄ g dS` exists; (iii) `τ_{e₀}(f, f)_{2,R}
= ‖f‖_{2,R}²`, which vanishes iff `f = 0`. -/
theorem theorem_4_2 (hn : 1 ≤ n) {R : ℝ} (hR : 0 < R) :
    (∀ (f g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n), IsCKSzego R f → IsCKSzego R g →
      ∀ a : EuclideanCliffordAlgebra n,
      IsCKSzego R (fun x => f x + g x * a)) ∧
    (∀ (f g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n), IsCKSzego R f → IsCKSzego R g →
      ∃ L, Tendsto (ckBallSphereInner f g) (𝓝[<] R) (𝓝 L)) ∧
    (∀ (f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n), IsCKSzego R f →
      Tendsto (fun r => cliffordTrace n ((𝔈 n).symm (ckBallSphereInner f f r))) (𝓝[<] R)
        (𝓝 (ckSzegoNormSq R f)) ∧
      (ckSzegoNormSq R f = 0 ↔ EqOn f 0 (euclideanBall 0 R))) := sorry

/-- **[DB78, Theorem 4.2, Corollary 1], p. 575**: the seminorms `𝒫` of `M₁(B_R; A)` induced on
`ML²(∂B_R; A)` are weaker than `‖·‖_{2,R}`. -/
theorem corollary_4_2 (hn : 1 ≤ n) {R : ℝ} {K : Set (EuclideanPoint (n + 1))} (hK : IsCompact K)
    (hKB : K ⊆ euclideanBall 0 R) :
    ∃ C : ℝ, ∀ (f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n), IsCKSzego R f → ∀ t ∈ K,
      ‖CliffordSelf.ofCl (f t)‖ ≤ C * √(ckSzegoNormSq R f) := sorry

/-- **[DB78, Theorem 4.3], p. 575**: `ML²(∂B_R; A)` is a right Hilbert `A`-module with reproducing
kernel: it is complete, and there is `K(·, t) ∈ ML²(∂B_R; A)` with `f(t) = (K(·, t), f)_{2,R}`. -/
theorem theorem_4_3 (hn : 1 ≤ n) {R : ℝ} (hR : 0 < R) :
    (∀ F : ℕ → EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n, (∀ i, IsCKSzego R (F i)) →
      (∀ ε > 0, ∃ N, ∀ r ≥ N, ∀ s ≥ N, ckSzegoNormSq R (fun x => F r x - F s x) < ε) →
      ∃ f, IsCKSzego R f ∧
        Tendsto (fun i => ckSzegoNormSq R (fun x => f x - F i x)) atTop (𝓝 0)) ∧
    ∃ K : EuclideanPoint (n + 1) → EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n,
      (∀ t ∈ euclideanBall 0 R, IsCKSzego R (fun x => K x t)) ∧
      ∀ (f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n), IsCKSzego R f →
        ∀ t ∈ euclideanBall 0 R,
        Tendsto (ckBallSphereInner (fun x => K x t) f) (𝓝[<] R) (𝓝 (𝔈 n (f t))) := sorry

end CliffordAnalysis.Comparator.DB78
