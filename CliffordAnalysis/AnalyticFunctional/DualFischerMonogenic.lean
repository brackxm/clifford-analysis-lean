/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.AnalyticFunctional.DualFischerSeries
public import CliffordAnalysis.FunctionTheory.Quaternion.QuaternionTaylorUnique

/-!
# The summed Fischer exponentials and Fourier–Borel transforms are monogenic

`AnalyticFunctional/DualFischerSeries.lean` sums [Som08]'s series in the degree; this file proves
that the sums are monogenic functions, by Weierstrass' theorem for locally uniform limits of `C¹`
monogenic functions (`smoothMonogenicOnNhd_of_tendstoLocallyUniformlyOn_C1`, `m ≥ 2`): every term is
the realization of a homogeneous (left or right) monogenic polynomial, and the series converges
uniformly on balls.

* `smoothMonogenic_of_hasSum_realize`, `smoothRightMonogenicOnNhd_of_hasSum_realize` — a series of
  realizations of (left, right) monogenic polynomials, bounded on every ball by a summable
  sequence, sums to a (left, right) monogenic function on `ℝ^m`;
* `smoothMonogenic_fischerExpSeries`, `smoothRightMonogenicOnNhd_fischerExpSeries` —
  **`∂ₓEₖ(x, u) = Eₖ(x, u)∂ᵤ = 0`** for the summed `Eₖ = ∑ₙ E_{n,k}`;
* `fischerFourierBorel`, `smoothMonogenic_fischerFourierBorel` — **`∂ₓ G_u[E(x, u)] = 0`** for `G`
  of exponential type, `G_u[E(x, u)] = ∑_d G_u[E_d(x, u)]`, with `|G_u[E(x, u)]| ≤ C e^{R|x|}`.

## Monogenic functionals and left monogenic functions

A functional of exponential type is determined on the right monogenics by the monogenic Fischer
component `N_d(G)` of its representer `F_d(G)` (`monogenicTransformPolynomial`):
`G[f] = ⟨f̄, N_d(G)⟩` there (`apply_rightMonogenic_eq`) and `G_u[E_d(x, u)] = N_d(G)(x)`
(`apply_fischerExpKernel_eq`). Conversely `g ∈ M_d` represents the monogenic functional
`⟨·‾, g⟩` (`fischerFunctional_polynomialRightPosition`) with transform `g`
(`fischerFunctional_fischerExpKernel`).

* `sqrt_fischerScalarForm_monogenicTransformPolynomial_le` — **the converse estimate**: a bound
  `C Rᵈ ‖f‖/√d!` on the right monogenics gives `‖N_d(G)‖ ≤ C Rᵈ/√d!`;
* `exists_monogenic_extension` — a functional on the right monogenics of exponential type `R`
  extends to a monogenic functional on all polynomials of exponential type `R`, the constant
  multiplied by `c_m` only (the restriction map is open);
* `hasSum_fischerFourierBorel_monogenicTransform`, `fischerFourierBorel_fischerFunctional`,
  `forall_rightMonogenic_eq_zero_of_fischerFourierBorel_eq_zero` — the transform
  `G ↦ G_u[E(x, u)]` maps the monogenic functionals of exponential type `R` onto the left
  monogenic series `∑_d g_d` with `‖g_d‖ ≤ C Rᵈ/√d!`, injectively modulo `∂ᵤ𝒜'`.
-/

@[expose] public section

noncomputable section

open Finset Filter Topology

namespace CliffordAnalysis

open ClassicalAnalysis

variable {m : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv m

/-! ## Weierstrass for series of monogenic polynomials -/

private theorem tendstoLocallyUniformlyOn_univ_of_hasSum
    {F : ℕ → EuclideanPoint m → EuclideanCliffordCoordinates m}
    {f : EuclideanPoint m → EuclideanCliffordCoordinates m}
    (hb : ∀ r, ∃ a : ℕ → ℝ, Summable a ∧ ∀ d x, euclideanNorm x ≤ r → ‖F d x‖ ≤ a d)
    (hf : ∀ x, HasSum (fun d => F d x) (f x)) :
    TendstoLocallyUniformlyOn (fun N x => ∑ d ∈ range N, F d x) f atTop Set.univ := by
  refine (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ).2 fun K _ hK => ?_
  obtain ⟨r, hr⟩ := hK.bddAbove_image continuous_euclideanNorm.continuousOn
  obtain ⟨a, ha, hFa⟩ := hb r
  have h := tendstoUniformlyOn_tsum_nat ha (s := K) fun d x hx => hFa d x (hr ⟨x, hx, rfl⟩)
  exact h.congr_right fun x _ => (hf x).tsum_eq

/-- **Weierstrass for series of monogenic polynomials**, `m ≥ 2`: if `P_d` are left monogenic
polynomials whose realizations are bounded on every ball by a summable sequence, then
`f = ∑_d P_d` is a monogenic function on `ℝ^m`. -/
theorem smoothMonogenic_of_hasSum_realize (hm : 2 ≤ m) {P : ℕ → CliffordPolynomial m}
    (hP : ∀ d, PolynomialMonogenic (P d)) {f : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hb : ∀ r, ∃ a : ℕ → ℝ, Summable a ∧
      ∀ d x, euclideanNorm x ≤ r → ‖𝔈 (cliffordPolynomialRealize m (P d) x)‖ ≤ a d)
    (hf : ∀ x, HasSum (fun d => 𝔈 (cliffordPolynomialRealize m (P d) x)) (𝔈 (f x))) :
    SmoothMonogenic f := by
  refine smoothMonogenicOnNhd_univ.mp (smoothMonogenicOnNhd_of_tendstoLocallyUniformlyOn_C1 hm
    isOpen_univ (F := fun N => cliffordPolynomialRealize m (∑ d ∈ range N, P d))
    (fun N => ?_) ?_)
  · have hmono : PolynomialMonogenic (∑ d ∈ range N, P d) := by
      rw [PolynomialMonogenic, ← polynomialDiracLinearMap_apply, map_sum]
      exact Finset.sum_eq_zero fun d _ => by rw [polynomialDiracLinearMap_apply]; exact hP d
    have h := polynomialMonogenic_realize_smoothMonogenic hmono
    exact ⟨(h.1.cliffordSmoothOn Set.univ).cliffordContDiffOn 1, fun x _ => congrFun h.2 x⟩
  · refine (tendstoLocallyUniformlyOn_univ_of_hasSum hb hf).congr fun N x _ => ?_
    simp only [cliffordCoordinates_apply, map_sum, Finset.sum_apply]

private theorem coord_reverse_eq (a : EuclideanCliffordAlgebra m) :
    𝔈 (CliffordAlgebra.reverse a) =
      LinearMap.toContinuousLinearMap ((𝔈).toLinearMap ∘ₗ
        (CliffordAlgebra.reverse (Q := euclideanQuadraticForm m)) ∘ₗ
          (𝔈).symm.toLinearMap) (𝔈 a) := by
  simp

/-- **Weierstrass for series of right monogenic polynomials**, `m ≥ 2`, through reversion. -/
theorem smoothRightMonogenicOnNhd_of_hasSum_realize (hm : 2 ≤ m) {P : ℕ → CliffordPolynomial m}
    (hP : ∀ d, PolynomialRightMonogenic (P d)) {f : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hb : ∀ r, ∃ a : ℕ → ℝ, Summable a ∧
      ∀ d x, euclideanNorm x ≤ r → ‖𝔈 (cliffordPolynomialRealize m (P d) x)‖ ≤ a d)
    (hf : ∀ x, HasSum (fun d => 𝔈 (cliffordPolynomialRealize m (P d) x)) (𝔈 (f x))) :
    SmoothRightMonogenicOnNhd f Set.univ := by
  set L := LinearMap.toContinuousLinearMap ((𝔈).toLinearMap ∘ₗ
    (CliffordAlgebra.reverse (Q := euclideanQuadraticForm m)) ∘ₗ (𝔈).symm.toLinearMap)
  have hrev : ∀ d x, 𝔈 (cliffordPolynomialRealize m (polynomialReverse (P d)) x) =
      L (𝔈 (cliffordPolynomialRealize m (P d) x)) := fun d x => by
    rw [← coord_reverse_eq, ← smoothReverse_cliffordPolynomialRealize]
    rfl
  refine smoothRightMonogenicOnNhd_iff_smoothMonogenicOnNhd_smoothReverse.mpr
    (smoothMonogenicOnNhd_univ.mpr (smoothMonogenic_of_hasSum_realize hm
      (P := fun d => polynomialReverse (P d)) (fun d => ?_) (fun r => ?_) fun x => ?_))
  · have h := hP d
    rw [PolynomialRightMonogenic, polynomialRightDirac_eq_reverse_conj] at h
    have h' := congrArg polynomialReverse h
    rwa [polynomialReverse_polynomialReverse, map_zero] at h'
  · obtain ⟨a, ha, hFa⟩ := hb r
    exact ⟨fun d => ‖L‖ * a d, ha.mul_left _, fun d x hx => by
      rw [hrev]
      exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hFa d x hx) (norm_nonneg _))⟩
  · simp only [hrev]
    rw [show 𝔈 (smoothReverse f x) = L (𝔈 (f x)) from coord_reverse_eq _]
    exact L.hasSum (hf x)

/-! ## The Fischer exponentials -/

/-- **[Som08, (ii)], p. 695, `∂ₓEₖ(x, u) = 0`**: for every `u`, the summed `k`-th Fischer
exponential `x ↦ Eₖ(x, u) = ∑ₙ E_{n,k}(x, u)` is monogenic on `ℝ^m`, `m ≥ 2`. -/
theorem smoothMonogenic_fischerExpSeries (hm : 2 ≤ m) (k : ℕ) (u : EuclideanPoint m) :
    SmoothMonogenic fun x => fischerExpSeries m k x u := by
  have hm0 : 0 < m := by omega
  choose P hP hPr using fun j => (fischerExpComponent_bimonogenic hm0 (k + j) k (0 : Fin m → ℝ) u).1
  have hPr' : ∀ j x, cliffordPolynomialRealize m (P j) x = fischerExpComponent m (k + j) k x u :=
    fun j x => (congrFun (hPr j) x).symm
  refine smoothMonogenic_of_hasSum_realize hm
    (fun j => ((mem_homogeneousMonogenicSubmodule _).mp (hP j)).2) (fun r => ?_)
    fun x => by simpa only [hPr'] using hasSum_fischerExpSeries hm0 k x u
  refine ⟨fun j => (r * euclideanNorm u) ^ j / j.factorial / k.factorial,
    (Real.summable_pow_div_factorial _).div_const _, fun j x hx => ?_⟩
  rw [hPr']
  refine (norm_fischerExpComponent_le hm0 (k + j) k x u).trans ?_
  rw [Nat.add_sub_cancel_left, ← div_div]
  dsimp only
  gcongr

/-- **[Som08, (ii)], p. 695, `Eₖ(x, u)∂ᵤ = 0`**: for every `x`, the summed `k`-th Fischer
exponential `u ↦ Eₖ(x, u)` is right monogenic on `ℝ^m`, `m ≥ 2`. -/
theorem smoothRightMonogenicOnNhd_fischerExpSeries (hm : 2 ≤ m) (k : ℕ) (x : EuclideanPoint m) :
    SmoothRightMonogenicOnNhd (fun u => fischerExpSeries m k x u) Set.univ := by
  have hm0 : 0 < m := by omega
  choose P hP hPr using fun j => (fischerExpComponent_bimonogenic hm0 (k + j) k x (0 : Fin m → ℝ)).2
  have hPr' : ∀ j u, cliffordPolynomialRealize m (P j) u = fischerExpComponent m (k + j) k x u :=
    fun j u => (congrFun (hPr j) u).symm
  refine smoothRightMonogenicOnNhd_of_hasSum_realize hm
    (fun j => ((mem_homogeneousRightMonogenicSubmodule _).mp (hP j)).2) (fun r => ?_)
    fun u => by simpa only [hPr'] using hasSum_fischerExpSeries hm0 k x u
  refine ⟨fun j => (euclideanNorm x * r) ^ j / j.factorial / k.factorial,
    (Real.summable_pow_div_factorial _).div_const _, fun j u hu => ?_⟩
  rw [hPr']
  refine (norm_fischerExpComponent_le hm0 (k + j) k x u).trans ?_
  rw [Nat.add_sub_cancel_left, ← div_div]
  dsimp only
  gcongr

/-! ## The Fourier–Borel transform of a functional of exponential type -/

/-- **The Fourier–Borel transform** `x ↦ G_u[E(x, u)] = ∑_d G_u[E_d(x, u)]`, summed in the Clifford
coordinates. -/
def fischerFourierBorel
    (G : ℕ → CliffordPolynomial m →ₗ[EuclideanCliffordAlgebra m] EuclideanCliffordAlgebra m)
    (x : EuclideanPoint m) : EuclideanCliffordAlgebra m :=
  (euclideanCliffordCoordinateEquiv m).symm
    (∑' d, euclideanCliffordCoordinateEquiv m
      (G d (polynomialCliffordConj (fischerExpKernel m d x))))

variable {G : ℕ → CliffordPolynomial m →ₗ[EuclideanCliffordAlgebra m] EuclideanCliffordAlgebra m}
  {R C : ℝ}

/-- `G_u[E(x, u)] = ∑_d G_u[E_d(x, u)]` converges, with `|G_u[E(x, u)]| ≤ C e^{R|x|}`. -/
theorem hasSum_fischerFourierBorel (hm : 0 < m) (hG : IsFischerExpType R C G) (hC : 0 ≤ C)
    (hR : 0 ≤ R) (x : EuclideanPoint m) :
    HasSum (fun d => 𝔈 (G d (polynomialCliffordConj (fischerExpKernel m d x))))
        (𝔈 (fischerFourierBorel G x)) ∧
      ‖𝔈 (fischerFourierBorel G x)‖ ≤ C * Real.exp (R * euclideanNorm x) := by
  rw [fischerFourierBorel, LinearEquiv.apply_symm_apply]
  exact ⟨(summable_apply_fischerExp hm hG hC hR x).1.hasSum,
    (summable_apply_fischerExp hm hG hC hR x).2⟩

/-- **[Som08], p. 696, `∂ₓ G_u[E(x, u)] = 0`**: the Fourier–Borel transform of a functional of
exponential type is a monogenic function on `ℝ^m`, `m ≥ 2`. -/
theorem smoothMonogenic_fischerFourierBorel (hm : 2 ≤ m) (hG : IsFischerExpType R C G)
    (hC : 0 ≤ C) (hR : 0 ≤ R) : SmoothMonogenic (fischerFourierBorel G) := by
  have hm0 : 0 < m := by omega
  choose P hP hPr using fun d => exists_monogenic_apply_fischerExp hm0 (G d) d
  refine smoothMonogenic_of_hasSum_realize hm
    (fun d => ((mem_homogeneousMonogenicSubmodule _).mp (hP d)).2) (fun r => ?_)
    fun x => by simpa only [hPr] using (hasSum_fischerFourierBorel hm0 hG hC hR x).1
  refine ⟨fun d => C * ((R * r) ^ d / d.factorial),
    (Real.summable_pow_div_factorial _).mul_left _, fun d x hx => ?_⟩
  rw [← hPr]
  refine (norm_apply_fischerExp_le hm0 hG hC hR d x).trans ?_
  dsimp only
  gcongr

/-! ## Monogenic functionals and left monogenic functions -/

/-- A functional `f ↦ ⟨f̄, g⟩` represented by a left monogenic `g` is **monogenic**: it vanishes
on all `f(u)u`. -/
theorem fischerFunctional_polynomialRightPosition {g : CliffordPolynomial m}
    (hg : PolynomialMonogenic g) (f : CliffordPolynomial m) :
    fischerFunctional g (polynomialRightPosition f) = 0 := by
  rw [fischerFunctional_apply, polynomialCliffordConj_polynomialRightPosition,
    cliffordFischerInner_neg_left, cliffordFischerInner_polynomialPosition_eq_zero_of_monogenic hg,
    neg_zero]

/-- **The transform of the functional represented by `g ∈ M_d` is `g`**:
`⟨(Q̄_x)‾, g⟩ = ⟨Q_x, g⟩ = g(x)`. -/
theorem fischerFunctional_fischerExpKernel (hm : 0 < m) {d : ℕ} {g : CliffordPolynomial m}
    (hg : g ∈ homogeneousMonogenicSubmodule m d) (x : EuclideanPoint m) :
    fischerFunctional g (polynomialCliffordConj (fischerExpKernel m d x)) =
      cliffordPolynomialRealize m g x := by
  rw [fischerFunctional_apply, polynomialCliffordConj_polynomialCliffordConj,
    cliffordFischerInner_fischerExpKernel hm hg]

/-- **The represented functionals are of exponential type**: `‖g_d‖ ≤ C Rᵈ/√d!` gives
`|⟨p̄, g_d⟩| ≤ c_m C Rᵈ ‖p‖/√d!`. -/
theorem isFischerExpType_fischerFunctional {g : ℕ → CliffordPolynomial m}
    (hg : ∀ d, √(fischerScalarForm m (g d) (g d)) ≤ C * (R ^ d / √(d.factorial : ℝ))) :
    IsFischerExpType R (fischerPairingConst m * C) fun d => fischerFunctional (g d) :=
  fun d p _ => by
    rw [fischerFunctional_apply]
    refine (norm_cliffordFischerInner_le _ _).trans ?_
    rw [fischerScalarForm_polynomialCliffordConj]
    calc fischerPairingConst m * (√(fischerScalarForm m p p) * √(fischerScalarForm m (g d) (g d)))
        ≤ fischerPairingConst m * (√(fischerScalarForm m p p) *
            (C * (R ^ d / √(d.factorial : ℝ)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hg d) (Real.sqrt_nonneg _))
            fischerPairingConst_nonneg
      _ = _ := by ring

/-- The **monogenic transform polynomial** `N_d(G)`: the monogenic Fischer component of `F_d(G)`,
`F_d(G) = ∑ₖ xᵏ Nₖ`, `k = 0`; `G_u[E_d(x, u)] = N_d(G)(x)`. -/
def monogenicTransformPolynomial
    (G : CliffordPolynomial m →ₗ[EuclideanCliffordAlgebra m] EuclideanCliffordAlgebra m)
    (d : ℕ) : CliffordPolynomial m :=
  fischerComponents m d (fourierBorelPolynomial G d) 0

/-- `N_d(G) ∈ M_d`. -/
theorem monogenicTransformPolynomial_mem (hm : 0 < m)
    (G : CliffordPolynomial m →ₗ[EuclideanCliffordAlgebra m] EuclideanCliffordAlgebra m) (d : ℕ) :
    monogenicTransformPolynomial G d ∈ homogeneousMonogenicSubmodule m d := by
  simpa [monogenicTransformPolynomial] using
    (fischerComponents_spec hm (fourierBorelPolynomial_mem G d)).1 0

private theorem cliffordFischerInner_fourierBorelPolynomial_eq (hm : 0 < m)
    (G : CliffordPolynomial m →ₗ[EuclideanCliffordAlgebra m] EuclideanCliffordAlgebra m) {d : ℕ}
    {f : CliffordPolynomial m} (hf : PolynomialMonogenic f) :
    cliffordFischerInner f (fourierBorelPolynomial G d) =
      cliffordFischerInner f (monogenicTransformPolynomial G d) := by
  conv_lhs => rw [(fischerComponents_spec hm (fourierBorelPolynomial_mem G d)).2]
  rw [cliffordFischerInner_sum_right, Finset.sum_range_succ', Finset.sum_eq_zero fun k _ => by
      rw [polynomialPositionPower_succ,
        cliffordFischerInner_monogenic_polynomialPosition_eq_zero hf],
    zero_add, polynomialPositionPower_zero, monogenicTransformPolynomial]

/-- **`G_u[E_d(x, u)] = N_d(G)(x)`**. -/
theorem apply_fischerExpKernel_eq (hm : 0 < m)
    (G : CliffordPolynomial m →ₗ[EuclideanCliffordAlgebra m] EuclideanCliffordAlgebra m) (d : ℕ)
    (x : EuclideanPoint m) :
    G (polynomialCliffordConj (fischerExpKernel m d x)) =
      cliffordPolynomialRealize m (monogenicTransformPolynomial G d) x := by
  have hQ := (mem_homogeneousMonogenicSubmodule _).mp (fischerExpKernel_mem hm d x)
  rw [apply_eq_cliffordFischerInner_fourierBorelPolynomial G
      (polynomialCliffordConj_mem_homogeneous hQ.1), polynomialCliffordConj_polynomialCliffordConj,
    cliffordFischerInner_fourierBorelPolynomial_eq hm G hQ.2,
    cliffordFischerInner_fischerExpKernel hm (monogenicTransformPolynomial_mem hm G d)]

private theorem polynomialMonogenic_conj_of_rightMonogenic {d : ℕ} {f : CliffordPolynomial m}
    (hf : f ∈ homogeneousRightMonogenicSubmodule m d) :
    PolynomialMonogenic (polynomialCliffordConj f) := by
  have h := polynomialCliffordConj_polynomialRightDirac f
  rw [show polynomialRightDirac f = 0 from ((mem_homogeneousRightMonogenicSubmodule f).mp hf).2,
    map_zero, eq_comm, neg_eq_zero] at h
  exact h

/-- On the right monogenics, `G[f] = ⟨f̄, N_d(G)⟩`. -/
theorem apply_rightMonogenic_eq (hm : 0 < m)
    (G : CliffordPolynomial m →ₗ[EuclideanCliffordAlgebra m] EuclideanCliffordAlgebra m) {d : ℕ}
    {f : CliffordPolynomial m} (hf : f ∈ homogeneousRightMonogenicSubmodule m d) :
    G f = fischerFunctional (monogenicTransformPolynomial G d) f := by
  rw [apply_eq_cliffordFischerInner_fourierBorelPolynomial G
      ((mem_homogeneousRightMonogenicSubmodule f).mp hf).1,
    cliffordFischerInner_fourierBorelPolynomial_eq hm G
      (polynomialMonogenic_conj_of_rightMonogenic hf), fischerFunctional_apply]

/-- **The converse estimate**: a functional bounded on the right monogenics of degree `d` by
`C Rᵈ ‖f‖/√d!` has `‖N_d(G)‖ ≤ C Rᵈ/√d!`. -/
theorem sqrt_fischerScalarForm_monogenicTransformPolynomial_le (hm : 0 < m)
    (hC : 0 ≤ C) (hR : 0 ≤ R)
    (G : CliffordPolynomial m →ₗ[EuclideanCliffordAlgebra m] EuclideanCliffordAlgebra m) {d : ℕ}
    (hG : ∀ f ∈ homogeneousRightMonogenicSubmodule m d,
      ‖𝔈 (G f)‖ ≤ C * (R ^ d * (√(fischerScalarForm m f f) / √(d.factorial : ℝ)))) :
    √(fischerScalarForm m (monogenicTransformPolynomial G d) (monogenicTransformPolynomial G d)) ≤
      C * (R ^ d / √(d.factorial : ℝ)) := by
  set N := monogenicTransformPolynomial G d
  have hN := monogenicTransformPolynomial_mem hm G d
  have h1 : fischerScalarForm m N N ≤ C * (R ^ d * (√(fischerScalarForm m N N) /
      √(d.factorial : ℝ))) := by
    have h := hG _ (polynomialCliffordConj_mem_homogeneousRightMonogenic hN)
    rw [apply_rightMonogenic_eq hm G (polynomialCliffordConj_mem_homogeneousRightMonogenic hN),
      fischerFunctional_apply, polynomialCliffordConj_polynomialCliffordConj,
      fischerScalarForm_polynomialCliffordConj] at h
    exact (cliffordScalarCoord_le _).trans h
  set s := √(fischerScalarForm m N N)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hss : s * s = fischerScalarForm m N N := Real.mul_self_sqrt (fischerScalarForm_self_nonneg N)
  have ha : 0 ≤ C * (R ^ d / √(d.factorial : ℝ)) := by positivity
  rw [← hss, show C * (R ^ d * (s / √(d.factorial : ℝ))) = C * (R ^ d / √(d.factorial : ℝ)) * s by
    ring] at h1
  nlinarith

/-- **[Som08], p. 696, the topological half of `M'_r(K) ≅ 𝒜'(K)/∂ᵤ𝒜'(K)`**: a functional `T` on
the right monogenic polynomials, of exponential type `R` there, extends to a monogenic functional
`G` (vanishing on all `f(u)u`; `G = T ∘` the right Fischer projection onto the right monogenic
component) of exponential type `R`, with the constant multiplied by `c_m` only: the restriction
map is open for the exponential-type norms. -/
theorem exists_monogenic_extension (hm : 0 < m) (hC : 0 ≤ C) (hR : 0 ≤ R)
    (T : ℕ → CliffordPolynomial m →ₗ[EuclideanCliffordAlgebra m] EuclideanCliffordAlgebra m)
    (hT : ∀ d, ∀ f ∈ homogeneousRightMonogenicSubmodule m d,
      ‖𝔈 (T d f)‖ ≤ C * (R ^ d * (√(fischerScalarForm m f f) / √(d.factorial : ℝ)))) :
    ∃ G : ℕ → CliffordPolynomial m →ₗ[EuclideanCliffordAlgebra m] EuclideanCliffordAlgebra m,
      IsFischerExpType R (fischerPairingConst m * C) G ∧
      (∀ d, ∀ f ∈ homogeneousRightMonogenicSubmodule m d, G d f = T d f) ∧
      ∀ d f, G d (polynomialRightPosition f) = 0 :=
  ⟨fun d => fischerFunctional (monogenicTransformPolynomial (T d) d),
    isFischerExpType_fischerFunctional fun d =>
      sqrt_fischerScalarForm_monogenicTransformPolynomial_le hm hC hR (T d) (hT d),
    fun d _ hf => (apply_rightMonogenic_eq hm (T d) hf).symm,
    fun d f => fischerFunctional_polynomialRightPosition
      ((mem_homogeneousMonogenicSubmodule _).mp (monogenicTransformPolynomial_mem hm (T d) d)).2 f⟩

/-- **[Som08], p. 696, the transform of a functional of exponential type**: `G_u[E(x, u)] =
∑_d N_d(G)(x)`, `N_d(G)` left monogenic of degree `d` with `‖N_d(G)‖ ≤ C Rᵈ/√d!`. -/
theorem hasSum_fischerFourierBorel_monogenicTransform (hm : 0 < m) (hG : IsFischerExpType R C G)
    (hC : 0 ≤ C) (hR : 0 ≤ R) (x : EuclideanPoint m) :
    HasSum (fun d => 𝔈 (cliffordPolynomialRealize m (monogenicTransformPolynomial (G d) d) x))
      (𝔈 (fischerFourierBorel G x)) ∧
    ∀ d, monogenicTransformPolynomial (G d) d ∈ homogeneousMonogenicSubmodule m d ∧
      √(fischerScalarForm m (monogenicTransformPolynomial (G d) d)
        (monogenicTransformPolynomial (G d) d)) ≤ C * (R ^ d / √(d.factorial : ℝ)) :=
  ⟨by simpa only [apply_fischerExpKernel_eq hm] using (hasSum_fischerFourierBorel hm hG hC hR x).1,
    fun d => ⟨monogenicTransformPolynomial_mem hm (G d) d,
      sqrt_fischerScalarForm_monogenicTransformPolynomial_le hm hC hR (G d) fun f hf =>
        hG d f ((mem_homogeneousRightMonogenicSubmodule f).mp hf).1⟩⟩

/-- **[Som08], p. 696, every left monogenic function of exponential type is a transform**: for
`g_d ∈ M_d` with `‖g_d‖ ≤ C Rᵈ/√d!`, the functional `G_d = ⟨·‾, g_d⟩` is monogenic, of
exponential type `R`, and `G_u[E(x, u)] = ∑_d g_d(x)`. -/
theorem fischerFourierBorel_fischerFunctional (hm : 0 < m) (hC : 0 ≤ C) (hR : 0 ≤ R)
    {g : ℕ → CliffordPolynomial m} (hg : ∀ d, g d ∈ homogeneousMonogenicSubmodule m d)
    (hgb : ∀ d, √(fischerScalarForm m (g d) (g d)) ≤ C * (R ^ d / √(d.factorial : ℝ)))
    (x : EuclideanPoint m) :
    IsFischerExpType R (fischerPairingConst m * C) (fun d => fischerFunctional (g d)) ∧
      (∀ d f, fischerFunctional (g d) (polynomialRightPosition f) = 0) ∧
      HasSum (fun d => 𝔈 (cliffordPolynomialRealize m (g d) x))
        (𝔈 (fischerFourierBorel (fun d => fischerFunctional (g d)) x)) := by
  have hG := isFischerExpType_fischerFunctional hgb
  refine ⟨hG, fun d f => fischerFunctional_polynomialRightPosition
    ((mem_homogeneousMonogenicSubmodule _).mp (hg d)).2 f, ?_⟩
  simpa only [fischerFunctional_fischerExpKernel hm (hg _)] using
    (hasSum_fischerFourierBorel hm hG (mul_nonneg fischerPairingConst_nonneg hC) hR x).1

/-- **[Som08], p. 696, the transform is injective on `M'_r`**: a functional of exponential type
whose transform `G_u[E(x, u)]` vanishes identically vanishes on the right monogenics, i.e. it is
`∂ᵤH` (`forall_rightMonogenic_eq_zero_iff`). -/
theorem forall_rightMonogenic_eq_zero_of_fischerFourierBorel_eq_zero (hm : 0 < m)
    (hG : IsFischerExpType R C G) (hC : 0 ≤ C) (hR : 0 ≤ R)
    (h0 : ∀ x, fischerFourierBorel G x = 0) :
    ∀ d, ∀ f ∈ homogeneousRightMonogenicSubmodule m d, G d f = 0 := by
  intro d f hf
  have hN : monogenicTransformPolynomial (G d) d = 0 := by
    refine cliffordPolynomialRealize_injective m (funext fun x => (𝔈).injective ?_)
    rw [map_zero, Pi.zero_apply, map_zero]
    refine eq_zero_of_hasSum_homogeneous
      (d := fun n x => 𝔈 (cliffordPolynomialRealize m (monogenicTransformPolynomial (G n) n) x))
      (fun n t y => ?_) one_pos (fun y _ => ?_) d x
    · rw [cliffordPolynomialRealize_smul_of_mem_homogeneous
        ((mem_homogeneousMonogenicSubmodule _).mp (monogenicTransformPolynomial_mem hm (G n) n)).1,
        map_smul]
    · simpa only [h0, map_zero] using
        (hasSum_fischerFourierBorel_monogenicTransform hm hG hC hR y).1
  rw [apply_rightMonogenic_eq hm (G d) hf, hN, fischerFunctional_apply,
    cliffordFischerInner_zero_right]

end CliffordAnalysis
