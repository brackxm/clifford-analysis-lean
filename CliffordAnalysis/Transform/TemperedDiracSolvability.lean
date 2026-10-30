/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Transform.TemperedFunctional
public import CliffordAnalysis.Harmonic.Morera
public import CliffordAnalysis.Harmonic.DiracSolvabilityGrowth

/-!
# `D S = T` for tempered Clifford functionals `T = ∂^α g`

[BDS82, 19.5, p. 163]: every tempered `T ∈ S*_(1)(ℝ^{m+1}; A)` is `D S` for some tempered `S`;
the source writes `T = ∂^α g` (5.4) with `g` continuous of slow growth, solves `D f = g` with `f`
of slow growth (19.4) and takes `S = ∂^α f`. Here, for `T = ∂^α g` on the tempered type of
`TemperedCliffordFunctional` (functionals on `IsRapidlyDecreasing` with the seminorms `p_k`):

* `lineDeriv_lineDeriv_comm`, `iterLineDeriv_append_singleton` — coordinate derivatives commute
  on `S`, `∂^{α ++ [i]} w = ∂ᵢ ∂^α w`;
* `symmCube`, `norm_integral_face_le` — face integrals over the cubes `[−R, R]^{n+1}` of a field
  bounded by `C (1 + |y|²)^{−(n+2)}` are `O((1 + R²)⁻¹)`;
* `integral_smoothRightDirac_mul_add_mul_smoothDirac_eq_zero_of_decay` — **integration by
  parts on `ℝ^{n+1}`**: `∫ (g D) f + g (D f) = 0` for `g`, `f` of class `C¹` with
  `g eᵢ f = O((1 + |y|²)^{−(n+2)})` and the integrand integrable, by Stokes on the cubes
  (`boxFluxMul_eq_integral`) and `R → ∞`;
* `cliffordCoordinates_smoothRightDirac_mul_add` — `(u D) f + u (D f)` in coordinates;
* `temperedDirac_cliffordDerivFunctional_of_smoothDirac` — **`D (∂^α f) = ∂^α (D f)`** as
  tempered functionals, for `f` of class `C¹` with `f` and `D f` continuous of slow growth;
* `one_add_euclideanNorm_pow_le`, `exists_temperedDirac_eq_cliffordDerivFunctional` —
  **19.5 on the tempered type**: for `g` of class `C¹` of slow growth (`n + 1 ≥ 2`) and every
  `α`, `∂^α g = D S` with `S = ∂^α f` tempered, `f` the solution of 19.4
  (`exists_smoothDirac_eq_of_norm_le`).

## Deviations from the source

* `T = ∂^α g` is assumed, not derived: Theorem 5.4 (every tempered `T` is of this form) is not
  formalized (see `TemperedCliffordFunctional`).
* `g` is of class `C¹`, the hypothesis of `exists_smoothDirac_eq_of_norm_le`, not merely
  continuous as in 5.4; the source's continuous `g` is not covered.
* The source differentiates `D ∂^α f = ∂^α D f` in the distribution sense without comment.
  Here no bounds on the separate derivatives `∂ᵢ f` of the 19.4 solution are proved or used:
  the identity is obtained by pairing the whole of `(u D) f + u (D f)`, `u = ∂^α w`, with
  Stokes on growing cubes, which needs only `f` and `D f = g` of slow growth.
* The companion on the library's distributions, for `g` smooth, is
  `exists_distributionalDirac_eq_distributionalIterDeriv_of_norm_le`; this module works on the
  tempered type.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace CliffordAnalysis

variable {n : ℕ}

/-! ## Coordinate derivatives commute -/

/-- **Schwarz for line derivatives**: `∂_w ∂_v h = ∂_v ∂_w h` for `h` smooth. -/
theorem lineDeriv_lineDeriv_comm {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h : EuclideanPoint n → E} (hh : ContDiff ℝ ∞ h) (v w x : EuclideanPoint n) :
    lineDeriv ℝ (fun y => lineDeriv ℝ h y v) x w =
      lineDeriv ℝ (fun y => lineDeriv ℝ h y w) x v := by
  have hd : Differentiable ℝ h := hh.differentiable (by simp)
  have hdd : Differentiable ℝ (fderiv ℝ h) :=
    (hh.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
  have e1 : ∀ u, (fun y => lineDeriv ℝ h y u) = fun y => fderiv ℝ h y u := fun u =>
    funext fun y => (hd y).lineDeriv_eq_fderiv
  rw [e1, e1]
  have hfd : ∀ u u' : EuclideanPoint n,
      lineDeriv ℝ (fun y => fderiv ℝ h y u) x u' = fderiv ℝ (fderiv ℝ h) x u' u := fun u u' => by
    have hdu : DifferentiableAt ℝ (fun y => fderiv ℝ h y u) x :=
      (hdd x).clm_apply (differentiableAt_const u)
    rw [hdu.lineDeriv_eq_fderiv, fderiv_clm_apply (hdd x) (differentiableAt_const u)]
    simp
  rw [hfd, hfd]
  exact (hh.contDiffAt.isSymmSndFDerivAt (by simp)) w v

/-- **A coordinate derivative moves to the front**: `∂^{α} ∂ᵢ w = ∂ᵢ ∂^α w` for `w` rapidly
decreasing. -/
theorem iterLineDeriv_append_singleton
    {w : EuclideanPoint n → EuclideanCliffordCoordinates n} (hw : IsRapidlyDecreasing w)
    (i : Fin n) : ∀ A : List (Fin n), iterLineDeriv (A ++ [i]) w = iterLineDeriv (i :: A) w
  | [] => rfl
  | a :: A => by
    have ih := iterLineDeriv_append_singleton hw i A
    rw [List.cons_append, iterLineDeriv_cons, ih, iterLineDeriv_cons, iterLineDeriv_cons]
    funext x
    rw [iterLineDeriv_cons]
    exact lineDeriv_lineDeriv_comm (hw.iterLineDeriv A).1 _ _ x

/-! ## Integration by parts on the whole space -/

/-- The cube `[−R, R]^m`. -/
abbrev symmCube (m : ℕ) (R : ℝ) : Set (EuclideanPoint m) := Icc (fun _ => -R) (fun _ => R)

/-- **A face integral is small**: if `‖h(y)‖ ≤ C (1 + |y|²)^{−(n+2)}`, the integral of `h` over
a face `yᵢ = c`, `c² = R²`, of the cube `[−R, R]^{n+1}` is at most `2ⁿ C (1 + R²)⁻¹`. -/
theorem norm_integral_face_le {h : EuclideanPoint (n + 1) → EuclideanCliffordCoordinates (n + 1)}
    {C : ℝ} (hC : 0 ≤ C) (hh : ∀ y, ‖h y‖ ≤ C * ((1 + ∑ j, y j ^ 2) ^ (n + 2))⁻¹)
    (i : Fin (n + 1)) {R c : ℝ} (hR : 0 ≤ R) (hc : c ^ 2 = R ^ 2) :
    ‖∫ x in symmCube n R, h (i.insertNth c x)‖ ≤ 2 ^ n * C * (1 + R ^ 2)⁻¹ := by
  have hR2 : 0 < 1 + R ^ 2 := by positivity
  have hface : ∀ x : EuclideanPoint n, ‖h (i.insertNth c x)‖ ≤ C * ((1 + R ^ 2) ^ (n + 2))⁻¹ :=
    fun x => by
      refine (hh _).trans ?_
      gcongr
      have : (i.insertNth c x : EuclideanPoint (n + 1)) i ^ 2 ≤ ∑ j, (i.insertNth c x) j ^ 2 :=
        Finset.single_le_sum (f := fun j => (i.insertNth c x : EuclideanPoint (n + 1)) j ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      rw [Fin.insertNth_apply_same, hc] at this
      linarith
  have hvol : volume.real (symmCube n R) = (2 * R) ^ n := by
    rw [Measure.real, Real.volume_Icc_pi_toReal (fun _ => by linarith)]
    simp [two_mul]
  refine (norm_setIntegral_le_of_norm_le_const (by
    rw [Real.volume_Icc_pi]; exact ENNReal.prod_lt_top fun _ _ => ENNReal.ofReal_lt_top)
    fun x _ => hface x).trans ?_
  rw [hvol]
  have hRle : 2 * R ≤ 2 * (1 + R ^ 2) := by nlinarith [sq_nonneg (R - 1)]
  calc C * ((1 + R ^ 2) ^ (n + 2))⁻¹ * (2 * R) ^ n
      ≤ C * ((1 + R ^ 2) ^ (n + 2))⁻¹ * (2 * (1 + R ^ 2)) ^ n := by
        gcongr
    _ = 2 ^ n * C * ((1 + R ^ 2) ^ 2)⁻¹ := by
        rw [mul_pow, pow_add]
        field_simp
    _ ≤ 2 ^ n * C * (1 + R ^ 2)⁻¹ := by
        gcongr
        nlinarith

/-- **Integration by parts on `ℝ^{n+1}`**: for `g`, `f` of class `C¹` with
`‖g(y) eᵢ f(y)‖ ≤ C (1 + |y|²)^{−(n+2)}` and `(g D) f + g (D f)` integrable,
`∫ (g D) f + g (D f) = 0`: Stokes on the cubes `[−R, R]^{n+1}` (`boxFluxMul_eq_integral`), the
fluxes `O((1 + R²)⁻¹)`, and `R → ∞`. -/
theorem integral_smoothRightDirac_mul_add_mul_smoothDirac_eq_zero_of_decay
    {g f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hg : CliffordContDiffOn 1 g univ) (hf : CliffordContDiffOn 1 f univ) {C : ℝ} (hC : 0 ≤ C)
    (hdecay : ∀ (i : Fin (n + 1)) (y : EuclideanPoint (n + 1)),
      ‖cliffordCoordinates (fun y => g y *
        CliffordAlgebra.ι (euclideanQuadraticForm (n + 1)) (standardBasisVector i) * f y) y‖ ≤
        C * ((1 + ∑ j, y j ^ 2) ^ (n + 2))⁻¹)
    (hint : Integrable (cliffordCoordinates
      (fun y => smoothRightDirac g y * f y + g y * smoothDirac f y))) :
    ∫ x, cliffordCoordinates (fun y => smoothRightDirac g y * f y + g y * smoothDirac f y) x =
      0 := by
  set H := cliffordCoordinates (fun y => smoothRightDirac g y * f y + g y * smoothDirac f y)
  set s : ℕ → Set (EuclideanPoint (n + 1)) := fun R => symmCube (n + 1) R
  have hmono : Monotone s := fun R R' hRR' => Icc_subset_Icc
    (fun _ => by simp only [neg_le_neg_iff, Nat.cast_le]; exact hRR')
    (fun _ => by simp only [Nat.cast_le]; exact hRR')
  have hU : ⋃ R, s R = univ := by
    refine eq_univ_of_forall fun x => mem_iUnion.2 ?_
    obtain ⟨R, hR⟩ := exists_nat_ge ‖x‖
    refine ⟨R, fun j => ?_, fun j => ?_⟩
    · have := (norm_le_pi_norm x j).trans hR
      rw [Real.norm_eq_abs] at this
      linarith [neg_abs_le (x j)]
    · have := (norm_le_pi_norm x j).trans hR
      rw [Real.norm_eq_abs] at this
      linarith [le_abs_self (x j)]
  have hlim := tendsto_setIntegral_of_monotone (μ := volume) (f := H)
    (fun R => measurableSet_Icc) hmono (by rw [hU]; exact hint.integrableOn)
  rw [hU, setIntegral_univ] at hlim
  have hbox : ∀ R : ℕ, ∫ x in s R, H x = boxFluxMul (fun _ => -(R : ℝ)) (fun _ => (R : ℝ)) g f :=
    fun R => (boxFluxMul_eq_integral (fun _ => by
      have : (0 : ℝ) ≤ R := R.cast_nonneg
      linarith) isOpen_univ (subset_univ _) hg hf).symm
  have hflux : ∀ R : ℕ, ‖boxFluxMul (fun _ => -(R : ℝ)) (fun _ => (R : ℝ)) g f‖ ≤
      (n + 1) * (2 * (2 ^ n * C)) * (1 + (R : ℝ) ^ 2)⁻¹ := fun R => by
    unfold boxFluxMul
    refine (norm_sum_le _ _).trans ?_
    have hR : (0 : ℝ) ≤ R := R.cast_nonneg
    have hface : ∀ (i : Fin (n + 1)) (c : ℝ), c ^ 2 = (R : ℝ) ^ 2 →
        ‖∫ x in symmCube n (R : ℝ), cliffordCoordinates (fun y => g y *
          CliffordAlgebra.ι (euclideanQuadraticForm (n + 1)) (standardBasisVector i) * f y)
            (i.insertNth c x)‖ ≤ 2 ^ n * C * (1 + (R : ℝ) ^ 2)⁻¹ := fun i c hc =>
      norm_integral_face_le hC (hdecay i) i hR hc
    calc ∑ i, ‖(∫ x in Icc ((fun _ => -(R : ℝ)) ∘ i.succAbove) ((fun _ => (R : ℝ)) ∘ i.succAbove),
          cliffordCoordinates (fun y => g y *
            CliffordAlgebra.ι (euclideanQuadraticForm (n + 1)) (standardBasisVector i) * f y)
            (i.insertNth ((fun _ => (R : ℝ)) i) x)) -
          ∫ x in Icc ((fun _ => -(R : ℝ)) ∘ i.succAbove) ((fun _ => (R : ℝ)) ∘ i.succAbove),
          cliffordCoordinates (fun y => g y *
            CliffordAlgebra.ι (euclideanQuadraticForm (n + 1)) (standardBasisVector i) * f y)
            (i.insertNth ((fun _ => -(R : ℝ)) i) x)‖
        ≤ ∑ _i : Fin (n + 1), (2 ^ n * C * (1 + (R : ℝ) ^ 2)⁻¹ + 2 ^ n * C * (1 + (R : ℝ) ^ 2)⁻¹) :=
          Finset.sum_le_sum fun i _ => (norm_sub_le _ _).trans
            (add_le_add (hface i R rfl) (hface i (-R) (by ring)))
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          ring
  have hzero : Tendsto (fun R : ℕ => boxFluxMul (fun _ => -(R : ℝ)) (fun _ => (R : ℝ)) g f)
      atTop (𝓝 0) := by
    refine squeeze_zero_norm hflux ?_
    rw [show (0 : ℝ) = (n + 1) * (2 * (2 ^ n * C)) * 0 by ring]
    refine Tendsto.const_mul _ ?_
    refine tendsto_inv_atTop_zero.comp ?_
    refine tendsto_atTop_add_const_left _ 1 ?_
    exact (tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop
  exact tendsto_nhds_unique (hlim.congr hbox) hzero

/-! ## `D (∂^α f) = ∂^α (D f)` on tempered functionals -/

section Bridge

local notation "𝔈" => euclideanCliffordCoordinateEquiv (n + 1)
local notation "𝕄" => cliffordMulCoord (n + 1)
local notation "ιv" i => CliffordAlgebra.ι (euclideanQuadraticForm (n + 1)) (standardBasisVector i)

/-- `(uD) f + u (Df)` in coordinates, `u` read as a Clifford-valued function. -/
theorem cliffordCoordinates_smoothRightDirac_mul_add
    {u : EuclideanPoint (n + 1) → EuclideanCliffordCoordinates (n + 1)}
    (hu : ContDiff ℝ ∞ u) (f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1))
    (x : EuclideanPoint (n + 1)) :
    cliffordCoordinates (fun y => smoothRightDirac (fun z => (𝔈).symm (u z)) y * f y +
      (𝔈).symm (u y) * smoothDirac f y) x =
      ∑ i, 𝕄 (iterLineDeriv [i] u x) (𝕄 (𝔈 (ιv i)) (cliffordCoordinates f x)) +
        𝕄 (u x) (cliffordCoordinates (smoothDirac f) x) := by
  have hcu : cliffordCoordinates (fun z => (𝔈).symm (u z)) = u := by
    funext z; simp [cliffordCoordinates_apply]
  have hdx : DifferentiableAt ℝ u x := (hu.differentiable (by simp)) x
  have hdu : DifferentiableAt ℝ (cliffordCoordinates (fun z => (𝔈).symm (u z))) x := by
    rw [hcu]; exact hdx
  have hP : ∀ i, smoothPartial i (fun z => (𝔈).symm (u z)) x =
      (𝔈).symm (iterLineDeriv [i] u x) := fun i => by
    apply (𝔈).injective
    rw [LinearEquiv.apply_symm_apply, ← cliffordCoordinates_apply,
      cliffordCoordinates_smoothPartial_apply i _ x hdu, hcu]
    change _ = lineDeriv ℝ u x (standardBasisVector i)
    rw [hdx.lineDeriv_eq_fderiv]
  simp only [cliffordCoordinates_apply, smoothRightDirac, hP, cliffordMulCoord_apply_coords,
    LinearEquiv.symm_apply_apply, Finset.sum_mul, map_add, map_sum, mul_assoc]

/-- **`D(∂^α f) = ∂^α (D f)` on tempered functionals**: for `f` of class `C¹` on `ℝ^{n+1}` with
`D f = g` continuous, both of slow growth, `⟨D ∂^α f, w⟩ = ⟨∂^α g, w⟩` for every rapidly
decreasing `w`; integration by parts against `u = ∂^α w`
(`integral_smoothRightDirac_mul_add_mul_smoothDirac_eq_zero_of_decay`), no bound on the separate
derivatives of `f` being needed. -/
theorem temperedDirac_cliffordDerivFunctional_of_smoothDirac (A : List (Fin (n + 1)))
    {f g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf : CliffordContDiffOn 1 f univ) (hg : Continuous (cliffordCoordinates g))
    (hfg : ∀ x, smoothDirac f x = g x) {c : ℝ} {l : ℕ}
    (hfb : ∀ x, ‖cliffordCoordinates f x‖ ≤ c * (1 + ∑ j, x j ^ 2) ^ l)
    (hgb : ∀ x, ‖cliffordCoordinates g x‖ ≤ c * (1 + ∑ j, x j ^ 2) ^ l)
    {w : EuclideanPoint (n + 1) → EuclideanCliffordCoordinates (n + 1)}
    (hw : IsRapidlyDecreasing w) :
    temperedDirac (cliffordDerivFunctional A (cliffordCoordinates f)) w =
      cliffordDerivFunctional A (cliffordCoordinates g) w := by
  set u := iterLineDeriv A w
  have hu : IsRapidlyDecreasing u := hw.iterLineDeriv A
  set F := cliffordCoordinates f
  set G := cliffordCoordinates g
  have hFc : Continuous F := continuousOn_univ.1 hf.continuousOn
  have hc : 0 ≤ c := by
    have := (norm_nonneg _).trans (hfb 0)
    have h1 : 0 < (1 + ∑ j, (0 : EuclideanPoint (n + 1)) j ^ 2) ^ l := by positivity
    exact nonneg_of_mul_nonneg_left this h1
  set K := l + n + 2
  set P := rapidlyDecreasingSeminorm K u
  have hP : 0 ≤ P := rapidlyDecreasingSeminorm_nonneg _ _
  set E := ∑ i, ‖𝔈 (ιv i)‖
  have hE : ∀ i, ‖𝔈 (ιv i)‖ ≤ E := fun i =>
    Finset.single_le_sum (f := fun i => ‖𝔈 (ιv i)‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
  have hE0 : 0 ≤ E := Finset.sum_nonneg fun _ _ => norm_nonneg _
  -- the weight
  set wt : EuclideanPoint (n + 1) → ℝ := fun y => ((1 + ∑ j, y j ^ 2) ^ (n + 2))⁻¹
  have hwtint : Integrable wt := by
    refine (integrable_inv_one_add_norm_sq_pow (n := n + 1)).mono'
      (by fun_prop) (Eventually.of_forall fun y => ?_)
    have hsq : ‖y‖ ^ 2 ≤ ∑ j, y j ^ 2 := by
      rw [← euclideanAbs_sq]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_euclideanAbs y) 2
    rw [Real.norm_of_nonneg (by positivity)]
    change ((1 + ∑ j, y j ^ 2) ^ (n + 2))⁻¹ ≤ _
    gcongr
  have hbu : ∀ (B : List (Fin (n + 1))), B.length ≤ K → ∀ y,
      ‖iterLineDeriv B u y‖ * (c * (1 + ∑ j, y j ^ 2) ^ l) ≤ c * P * wt y := fun B hB y => by
    have hq : 0 < 1 + ∑ j, y j ^ 2 := by positivity
    have h := hu.weight_mul_norm_iterLineDeriv_le hB y
    have hwt : wt y = (1 + ∑ j, y j ^ 2) ^ l / (1 + ∑ j, y j ^ 2) ^ K := by
      simp only [wt, K]
      rw [pow_add, pow_add, div_eq_mul_inv]
      field_simp
      ring
    rw [hwt]
    have h' : ‖iterLineDeriv B u y‖ ≤ P / (1 + ∑ j, y j ^ 2) ^ K := by
      rw [le_div_iff₀ (by positivity), mul_comm]; exact h
    calc ‖iterLineDeriv B u y‖ * (c * (1 + ∑ j, y j ^ 2) ^ l)
        ≤ P / (1 + ∑ j, y j ^ 2) ^ K * (c * (1 + ∑ j, y j ^ 2) ^ l) := by gcongr
      _ = c * P * ((1 + ∑ j, y j ^ 2) ^ l / (1 + ∑ j, y j ^ 2) ^ K) := by ring
  -- the terms
  have hT1 : ∀ (i : Fin (n + 1)) y, ‖𝕄 (iterLineDeriv [i] u y) (𝕄 (𝔈 (ιv i)) (F y))‖ ≤
      ‖𝕄‖ * ‖𝕄‖ * E * (c * P * wt y) := fun i y => by
    calc _ ≤ ‖𝕄‖ * ‖iterLineDeriv [i] u y‖ * ‖𝕄 (𝔈 (ιv i)) (F y)‖ := (𝕄).le_opNorm₂ _ _
      _ ≤ ‖𝕄‖ * ‖iterLineDeriv [i] u y‖ * (‖𝕄‖ * E * (c * (1 + ∑ j, y j ^ 2) ^ l)) := by
          gcongr
          refine ((𝕄).le_opNorm₂ _ _).trans ?_
          gcongr
          · exact hE i
          · exact hfb y
      _ = ‖𝕄‖ * ‖𝕄‖ * E * (‖iterLineDeriv [i] u y‖ * (c * (1 + ∑ j, y j ^ 2) ^ l)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hbu [i] (by simp [K]) y) (by positivity)
  have hT2 : ∀ y, ‖𝕄 (u y) (G y)‖ ≤ ‖𝕄‖ * (c * P * wt y) := fun y => by
    calc _ ≤ ‖𝕄‖ * ‖u y‖ * ‖G y‖ := (𝕄).le_opNorm₂ _ _
      _ ≤ ‖𝕄‖ * ‖u y‖ * (c * (1 + ∑ j, y j ^ 2) ^ l) := by gcongr; exact hgb y
      _ = ‖𝕄‖ * (‖iterLineDeriv [] u y‖ * (c * (1 + ∑ j, y j ^ 2) ^ l)) := by
          rw [mul_assoc]; rfl
      _ ≤ _ := mul_le_mul_of_nonneg_left (hbu [] (by simp) y) (by positivity)
  have hdu : ∀ i : Fin (n + 1), Continuous (iterLineDeriv [i] u) := fun i =>
    (hu.iterLineDeriv [i]).1.continuous
  have hI1 : ∀ i : Fin (n + 1), Integrable fun y =>
      𝕄 (iterLineDeriv [i] u y) (𝕄 (𝔈 (ιv i)) (F y)) := fun i =>
    (hwtint.const_mul (‖𝕄‖ * ‖𝕄‖ * E * (c * P))).mono'
      ((𝕄).continuous₂.comp ((hdu i).prodMk ((𝕄 _).continuous.comp hFc))).aestronglyMeasurable
      (Eventually.of_forall fun y => (hT1 i y).trans_eq (by ring))
  have hI2 : Integrable fun y => 𝕄 (u y) (G y) :=
    (hwtint.const_mul (‖𝕄‖ * (c * P))).mono'
      ((𝕄).continuous₂.comp (hu.1.continuous.prodMk hg)).aestronglyMeasurable
      (Eventually.of_forall fun y => (hT2 y).trans_eq (by ring))
  -- Stokes
  have hfG : cliffordCoordinates (smoothDirac f) = G := by
    funext x; simp only [cliffordCoordinates_apply, G, hfg]
  have hstar : cliffordCoordinates (fun y => smoothRightDirac (fun z => (𝔈).symm (u z)) y * f y +
      (fun z => (𝔈).symm (u z)) y * smoothDirac f y) = fun y =>
      ∑ i, 𝕄 (iterLineDeriv [i] u y) (𝕄 (𝔈 (ιv i)) (F y)) + 𝕄 (u y) (G y) := by
    funext y
    rw [cliffordCoordinates_smoothRightDirac_mul_add hu.1 f y, hfG]
  have hg' : CliffordContDiffOn 1 (fun z => (𝔈).symm (u z)) univ := by
    change ContDiffOn ℝ 1 (fun z => 𝔈 ((𝔈).symm (u z))) univ
    simp only [LinearEquiv.apply_symm_apply]
    exact (hu.1.of_le (by simp)).contDiffOn
  have hdecay : ∀ (i : Fin (n + 1)) (y : EuclideanPoint (n + 1)),
      ‖cliffordCoordinates (fun y => (fun z => (𝔈).symm (u z)) y * (ιv i) * f y) y‖ ≤
        (‖𝕄‖ * ‖𝕄‖ * E * c * P) * wt y := fun i y => by
    have heq : cliffordCoordinates (fun y => (fun z => (𝔈).symm (u z)) y * (ιv i) * f y) y =
        𝕄 (𝕄 (u y) (𝔈 (ιv i))) (F y) := by
      simp only [cliffordCoordinates_apply, F, cliffordMulCoord_apply_coords,
        LinearEquiv.symm_apply_apply]
    rw [heq]
    calc _ ≤ ‖𝕄‖ * ‖𝕄 (u y) (𝔈 (ιv i))‖ * ‖F y‖ := (𝕄).le_opNorm₂ _ _
      _ ≤ ‖𝕄‖ * (‖𝕄‖ * ‖u y‖ * E) * (c * (1 + ∑ j, y j ^ 2) ^ l) := by
          gcongr
          · refine ((𝕄).le_opNorm₂ _ _).trans ?_
            gcongr
            exact hE i
          · exact hfb y
      _ = ‖𝕄‖ * ‖𝕄‖ * E * (‖iterLineDeriv [] u y‖ * (c * (1 + ∑ j, y j ^ 2) ^ l)) := by
          change _ = ‖𝕄‖ * ‖𝕄‖ * E * (‖u y‖ * (c * (1 + ∑ j, y j ^ 2) ^ l))
          ring
      _ ≤ ‖𝕄‖ * ‖𝕄‖ * E * (c * P * wt y) :=
          mul_le_mul_of_nonneg_left (hbu [] (by simp) y) (by positivity)
      _ = _ := by ring
  have hint : Integrable (cliffordCoordinates (fun y =>
      smoothRightDirac (fun z => (𝔈).symm (u z)) y * f y +
        (fun z => (𝔈).symm (u z)) y * smoothDirac f y)) := by
    rw [hstar]
    exact (integrable_finsetSum _ fun i _ => hI1 i).add hI2
  have hzero := integral_smoothRightDirac_mul_add_mul_smoothDirac_eq_zero_of_decay hg' hf
    (by positivity) hdecay hint
  rw [hstar, integral_add (integrable_finsetSum _ fun i _ => hI1 i) hI2,
    integral_finsetSum _ fun i _ => hI1 i] at hzero
  -- conclusion
  rw [temperedDirac_cliffordDerivFunctional A F hw]
  unfold cliffordDerivFunctional
  have hterm : ∀ i : Fin (n + 1), ((-1 : ℝ) ^ (A ++ [i]).length) • ∫ x,
      𝕄 (iterLineDeriv (A ++ [i]) w x) (𝕄 (𝔈 (ιv i)) (F x)) =
      (-(-1 : ℝ) ^ A.length) • ∫ x, 𝕄 (iterLineDeriv [i] u x) (𝕄 (𝔈 (ιv i)) (F x)) := fun i => by
    rw [iterLineDeriv_append_singleton hw i A, List.length_append, List.length_singleton,
      pow_succ, mul_neg_one]
    rfl
  simp_rw [hterm]
  rw [← Finset.smul_sum, eq_neg_of_add_eq_zero_left hzero, neg_smul, smul_neg, neg_neg]

/-- `(1 + |x|)^m ≤ 2^m (1 + ∑ xᵢ²)^m`. -/
theorem one_add_euclideanNorm_pow_le (x : EuclideanPoint n) (m : ℕ) :
    (1 + euclideanNorm x) ^ m ≤ 2 ^ m * (1 + ∑ j, x j ^ 2) ^ m := by
  rw [← mul_pow]
  have h0 := euclideanNorm_nonneg x
  have h2 : euclideanNorm x ^ 2 = ∑ j, x j ^ 2 := sq_euclideanNorm x
  gcongr
  nlinarith [sq_nonneg (euclideanNorm x - 1)]

/-- **BDS82 19.5 on the tempered type**: for `g` of class `C¹` on `ℝ^{n+1}` (`n + 1 ≥ 2`) of
slow growth and every multi-index `α`, the tempered Clifford functional `T = ∂^α g` is `D S` for
the tempered Clifford functional `S = ∂^α f`, `f` the solution of `D f = g` of 19.4
(`exists_smoothDirac_eq_of_norm_le`). -/
theorem exists_temperedDirac_eq_cliffordDerivFunctional (hn : 2 ≤ n + 1) (A : List (Fin (n + 1)))
    {g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hg : CliffordContDiffOn 1 g univ) {c : ℝ} {l : ℕ}
    (hgb : ∀ x, ‖cliffordCoordinates g x‖ ≤ c * (1 + euclideanNorm x) ^ l) :
    ∃ f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      CliffordContDiffOn 1 f univ ∧ (∀ x, smoothDirac f x = g x) ∧
      (∃ k C, IsTemperedCliffordFunctional (cliffordDerivFunctional A (cliffordCoordinates f))
        k C) ∧
      ∀ w, IsRapidlyDecreasing w →
        temperedDirac (cliffordDerivFunctional A (cliffordCoordinates f)) w =
          cliffordDerivFunctional A (cliffordCoordinates g) w := by
  obtain ⟨f, hreg, hfg, C, hfb⟩ := exists_smoothDirac_eq_of_norm_le hn hg hgb
  have hc : 0 ≤ c := by
    have := (norm_nonneg _).trans (hgb 0)
    have h1 : 0 < (1 + euclideanNorm (0 : EuclideanPoint (n + 1))) ^ l := by
      have := euclideanNorm_nonneg (0 : EuclideanPoint (n + 1)); positivity
    exact nonneg_of_mul_nonneg_left this h1
  obtain ⟨L, hL⟩ : ∃ L, L = 2 * l + 4 := ⟨_, rfl⟩
  obtain ⟨c', hc'⟩ : ∃ c', c' = max c C * 2 ^ L := ⟨_, rfl⟩
  have hb : ∀ (a : ℝ) (m : ℕ), m ≤ L → ∀ x : EuclideanPoint (n + 1), a ≤ max c C →
      a * (1 + euclideanNorm x) ^ m ≤ c' * (1 + ∑ j, x j ^ 2) ^ L := fun a m hm x ha => by
    have h0 := euclideanNorm_nonneg x
    have h1 : (1 : ℝ) ≤ 1 + euclideanNorm x := le_add_of_nonneg_right h0
    have hM : 0 ≤ max c C := hc.trans (le_max_left _ _)
    calc a * (1 + euclideanNorm x) ^ m ≤ max c C * (1 + euclideanNorm x) ^ L := by
          gcongr
      _ ≤ max c C * (2 ^ L * (1 + ∑ j, x j ^ 2) ^ L) := by
          gcongr; exact one_add_euclideanNorm_pow_le x L
      _ = _ := by rw [hc']; ring
  have hf1 := hreg 1 hg
  have hfb' : ∀ x, ‖cliffordCoordinates f x‖ ≤ c' * (1 + ∑ j, x j ^ 2) ^ L := fun x =>
    (hfb x).trans (hb C _ hL.ge x (le_max_right _ _))
  have hgb' : ∀ x, ‖cliffordCoordinates g x‖ ≤ c' * (1 + ∑ j, x j ^ 2) ^ L := fun x =>
    (hgb x).trans (hb c l (by omega) x (le_max_left _ _))
  have hFc : Continuous (cliffordCoordinates f) := continuousOn_univ.1 hf1.continuousOn
  have hGc : Continuous (cliffordCoordinates g) := continuousOn_univ.1 hg.continuousOn
  obtain ⟨C', hT⟩ := isTemperedCliffordFunctional_cliffordDerivFunctional A hFc hfb'
  exact ⟨f, hf1, hfg, ⟨_, C', hT⟩, fun w hw =>
    temperedDirac_cliffordDerivFunctional_of_smoothDirac A hf1 hGc hfg hfb' hgb' hw⟩

end Bridge

end CliffordAnalysis
