/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.Polymonogenic.PolymonogenicRegularExtension
public import ClassicalAnalysis.DistributionTheory.IntegralExchange
public import CliffordAnalysis.FunctionTheory.Polymonogenic.PolymonogenicWeakRegularity

/-!
# Distributional solutions of `D^{k+1}u = f` on an open set

[BP82, §3]: on an open `Ω ⊆ ℝ^{n+1}`, the CK Dirac operator `D = ∂₀ + ∑ eᵢ∂ᵢ` of
`𝓓'(Ω; A)`, `A = Cl_{0,n}`, in coordinates (`ckDiracOn`), and its transpose on families of test
functions `ψ ↦ ψD` (`ckRightDiracFamily`): `⟨DU, ψ⟩ = −⟨U, ψD⟩` for the left `A`-distribution
`⟨U, ψ⟩ = ∑_A e_A U(ψ_A)` (`sum_mulLeft_ckDiracOn_iterate`, `ckLeftForm_ckDiracOn_iterate`).
A distributional solution of `D^{k+1}u = f`, `f ∈ L₁^{loc}(Ω; A)`, is `D^{k+1}U = f` in `𝓓'(Ω; A)`
(`IsCKDistributionalSolution`, [BP82, Definition 3.2 (i)]).

## Theorem 3.6

* The families of translates `x ↦ ⟨S, φ(· + x)⟩` of a distribution `S` on `ℝ^{n+1}` are carried by
  `·D` to those of `−SD` (`ckRightDiracFamily_iterate_apply`); with `S = α_εE_k`, `α_ε` a cut-off
  near `0`, `(α_εE_k)D^k = δ − H`, `H = ((1 − α_ε)E_k)D^k` a test function
  (`ckDistributionalRightDirac_iterate_ckOfFun_cutoff`).
* For `φ` supported in `Ω_ε` (`shrinkOpens`), `χ = φ ∗ (α_εE_k)ˇ` and `Θ = φ ∗ Ȟ` are test families in
  `Ω`; `⟨D^{k+1}U, χ⟩ = ⟨U, χ(−D)^{k+1}⟩ = ⟨U, φ⟩ − ⟨U, Θ⟩`, Fubini gives
  `⟨f, χ⟩ = ∫ φ (α_εE_k ∗ f)`, and the exchange lemma `⟨U, Θ⟩ = ∫ φ(y) ⟨U_x, H(y − x)⟩ dy`; so
  `⟨U, φ⟩ = ∫ φ u_ε`, `u_ε(y) = ⟨U_x, H(y − x)⟩ + α_εE_k ∗ f(y)` (`ckDistRepresentation_spec`).
* `u_ε` is locally integrable on `Ω_ε`, two of them agree a.e. where both are defined, and the
  function `u` glued from the `u_{1/(N+1)}` represents `U` on `Ω` (`ckDistSolution_spec`).
* A locally integrable `u` whose distribution solves `D^{k+1}u = f` is a weak solution, tested against
  `C^{k+1}` functions: `(ρ ⋆ ψ)D^{k+1} = ρ ⋆ ψD^{k+1}` and the mollified pairings converge
  (`isCKWeakSolution_of_ckDiracOn`); so `u ∈ L_{q₀}^{loc}` and the regularity of Corollary 3.7 follow
  from Theorem 3.8 (`exists_ckDistSolution`, `exists_contDiffOn_of_isCKDistributionalSolution`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology TopologicalSpace
open scoped ContDiff Distributions Pointwise Convolution

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv
local notation "𝔢" => euclideanCliffordBasis

/-! ## `D` on `𝓓'(Ω; A)` and `·D` on test families -/

section Dirac

variable (Ω : Opens (EuclideanPoint (n + 1)))

/-- **The CK Dirac operator on `𝓓'(Ω; A)`**, `DU = ∂₀U + ∑ eᵢ∂ᵢU`, in coordinates. -/
def ckDiracOn :
    𝓓'(Ω, EuclideanCliffordCoordinates n) →L[ℝ] 𝓓'(Ω, EuclideanCliffordCoordinates n) :=
  distributionalDiracWith standardBasisVector
    (Fin.cons (ContinuousLinearMap.id ℝ _) (cliffordGeneratorCoordinateMap n))

theorem ckDiracOn_apply (T : 𝓓'(Ω, EuclideanCliffordCoordinates n)) (φ : 𝓓(Ω, ℝ)) :
    ckDiracOn Ω T φ = ∑ i, cliffordCoordMulLeft (ckDiracCoeff n i)
      (-T (TestFunction.lineDerivCLM ℝ (standardBasisVector i) φ)) := by
  rw [ckDiracOn, distributionalDiracWith_apply]
  simp_rw [fin_cons_id_generator]

/-- **`ψ ↦ ψD`** on families `ψ = ∑_A ψ_A e_A` of test functions:
`(ψD)_C = ∑_{A,i} (e_A eᵢ)_C ∂ᵢψ_A`, `e₀ = 1`. -/
def ckRightDiracFamily (χ : Finset (Fin n) → 𝓓(Ω, ℝ)) : Finset (Fin n) → 𝓓(Ω, ℝ) :=
  fun C => ∑ A, ∑ i, 𝔈 n (𝔢 n A * ckDiracCoeff n i) C •
    TestFunction.lineDerivCLM ℝ (standardBasisVector i) (χ A)

/-- **`⟨DU, ψ⟩ = −⟨U, ψD⟩`** in coordinates. -/
theorem sum_mulLeft_ckDiracOn (T : 𝓓'(Ω, EuclideanCliffordCoordinates n))
    (χ : Finset (Fin n) → 𝓓(Ω, ℝ)) :
    ∑ A, cliffordCoordMulLeft (𝔢 n A) (ckDiracOn Ω T (χ A)) =
      -∑ C, cliffordCoordMulLeft (𝔢 n C) (T (ckRightDiracFamily Ω χ C)) := by
  have key : ∀ A i (w : EuclideanCliffordCoordinates n),
      cliffordCoordMulLeft (𝔢 n A) (cliffordCoordMulLeft (ckDiracCoeff n i) w) =
        ∑ C, 𝔈 n (𝔢 n A * ckDiracCoeff n i) C • cliffordCoordMulLeft (𝔢 n C) w := by
    intro A i w
    rw [← ContinuousLinearMap.comp_apply, cliffordCoordMulLeft_comp,
      ← sum_smul_cliffordCoordMulLeft (𝔢 n A * ckDiracCoeff n i)]
    simp
  simp only [ckDiracOn_apply, ckRightDiracFamily, map_sum, map_smul, map_neg, key,
    Finset.sum_neg_distrib]
  congr 1
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [Finset.sum_comm]

/-- **`⟨DʲU, ψ⟩ = (−1)ʲ ⟨U, ψDʲ⟩`** in coordinates. -/
theorem sum_mulLeft_ckDiracOn_iterate (j : ℕ) (T : 𝓓'(Ω, EuclideanCliffordCoordinates n))
    (χ : Finset (Fin n) → 𝓓(Ω, ℝ)) :
    ∑ A, cliffordCoordMulLeft (𝔢 n A) ((ckDiracOn Ω)^[j] T (χ A)) =
      (-1 : ℝ) ^ j • ∑ C, cliffordCoordMulLeft (𝔢 n C) (T ((ckRightDiracFamily Ω)^[j] χ C)) := by
  induction j generalizing T with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply, ih, Function.iterate_succ_apply',
      sum_mulLeft_ckDiracOn, smul_neg, pow_succ, mul_neg_one, neg_smul]

end Dirac

/-! ## `·D` on the families of translates -/

section Translates

/-- The derivative of `x ↦ ⟨S, φ(· + x)⟩`. -/
theorem fderiv_translateApply_ckDistCoord (S : CKDistribution n) (A : Finset (Fin n))
    (φ : 𝓓(euclideanOpens (n + 1), ℝ)) (x v : EuclideanPoint (n + 1)) :
    fderiv ℝ (translateApply (ckDistCoord A S : 𝓓(euclideanOpens (n + 1), ℝ) →ₗ[ℝ] ℝ) φ) x v =
      translateApply (ckDistCoord A S : 𝓓(euclideanOpens (n + 1), ℝ) →ₗ[ℝ] ℝ)
        (TestFunction.lineDerivCLM ℝ v φ) x :=
  fderiv_translateApply_apply _ (ckDistCoord A S).continuous φ x v

theorem cliffordCoordMulRight_apply_coord (c : EuclideanCliffordAlgebra n)
    (w : EuclideanCliffordCoordinates n) (C : Finset (Fin n)) :
    cliffordCoordMulRight c w C = ∑ A, w A * 𝔈 n (𝔢 n A * c) C := by
  obtain ⟨b, rfl⟩ := (𝔈 n).surjective w
  have hb : b = ∑ A, 𝔈 n b A • 𝔢 n A := by
    simpa [euclideanCliffordBasis_eq_monomial] using
      (sum_coord_smul_euclideanCliffordMonomial b).symm
  rw [cliffordCoordMulRight_apply]
  conv_lhs => rw [hb]
  simp [Finset.sum_mul, map_sum, Finset.sum_apply]

/-- **`·D` carries the translates of `S` to those of `−SD`**: if `χ_A(x) = c ⟨S_A, φ(· + x)⟩`, then
`(χD)_C(x) = −c ⟨(SD)_C, φ(· + x)⟩`. -/
theorem ckRightDiracFamily_apply_of_translate (Ω : Opens (EuclideanPoint (n + 1)))
    (S : CKDistribution n) (φ : 𝓓(euclideanOpens (n + 1), ℝ)) (c : ℝ)
    (χ : Finset (Fin n) → 𝓓(Ω, ℝ))
    (hχ : ∀ A x, χ A x = c * translateApply (ckDistCoord A S : 𝓓(euclideanOpens (n + 1), ℝ) →ₗ[ℝ] ℝ) φ x)
    (C : Finset (Fin n)) (x : EuclideanPoint (n + 1)) :
    ckRightDiracFamily Ω χ C x = -c * translateApply
      (ckDistCoord C (ckDistributionalRightDirac n S) : 𝓓(euclideanOpens (n + 1), ℝ) →ₗ[ℝ] ℝ)
        φ x := by
  have hfun : ∀ A, (χ A : EuclideanPoint (n + 1) → ℝ) = fun x =>
      c * translateApply (ckDistCoord A S : 𝓓(euclideanOpens (n + 1), ℝ) →ₗ[ℝ] ℝ) φ x :=
    fun A => funext (hχ A)
  have hdiff : ∀ A, Differentiable ℝ
      (translateApply (ckDistCoord A S : 𝓓(euclideanOpens (n + 1), ℝ) →ₗ[ℝ] ℝ) φ) := fun A =>
    (contDiff_translateApply _ (ckDistCoord A S).continuous φ).differentiable (by simp)
  have hsm : ∀ (a : ℝ) (ψ : 𝓓(Ω, ℝ)) y, (a • ψ) y = a * ψ y := fun _ _ _ => rfl
  simp only [ckRightDiracFamily, testFunction_finsetSum_apply, hsm, lineDerivCLM_apply_eq, hfun]
  have hd : ∀ A i, fderiv ℝ (fun x =>
      c * translateApply (ckDistCoord A S : 𝓓(euclideanOpens (n + 1), ℝ) →ₗ[ℝ] ℝ) φ x) x
        (standardBasisVector i) = c * translateApply
          (ckDistCoord A S : 𝓓(euclideanOpens (n + 1), ℝ) →ₗ[ℝ] ℝ)
          (TestFunction.lineDerivCLM ℝ (standardBasisVector i) φ) x := fun A i => by
    rw [fderiv_const_mul (hdiff A x), smul_apply,
      fderiv_translateApply_ckDistCoord, smul_eq_mul]
  simp_rw [hd]
  have hcd : ∀ (T : CKDistribution n) (B : Finset (Fin n)) (ψ : 𝓓(euclideanOpens (n + 1), ℝ)),
      (ckDistCoord B T : 𝓓(euclideanOpens (n + 1), ℝ) →ₗ[ℝ] ℝ) ψ = T ψ B := fun _ _ _ => rfl
  simp only [translateApply, hcd]
  rw [ckDistributionalRightDirac_eq_sum, sum_apply, Finset.sum_apply]
  simp only [Distribution.mapCLM_apply, Distribution.lineDerivCLM_apply, Pi.neg_apply,
    cliffordCoordMulRight_apply_coord, ← testTranslate_lineDeriv]
  rw [Finset.sum_comm, Finset.mul_sum]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun i _ => ?_
  ring

/-- **`·Dʲ` carries the translates of `S` to `(−1)ʲ` those of `SDʲ`.** -/
theorem ckRightDiracFamily_iterate_apply (Ω : Opens (EuclideanPoint (n + 1)))
    (S : CKDistribution n) (φ : 𝓓(euclideanOpens (n + 1), ℝ)) (j : ℕ)
    (χ : Finset (Fin n) → 𝓓(Ω, ℝ))
    (hχ : ∀ A x, χ A x = translateApply (ckDistCoord A S : 𝓓(euclideanOpens (n + 1), ℝ) →ₗ[ℝ] ℝ) φ x)
    (C : Finset (Fin n)) (x : EuclideanPoint (n + 1)) :
    (ckRightDiracFamily Ω)^[j] χ C x = (-1 : ℝ) ^ j * translateApply
      (ckDistCoord C ((ckDistributionalRightDirac n)^[j] S) :
        𝓓(euclideanOpens (n + 1), ℝ) →ₗ[ℝ] ℝ) φ x := by
  induction j generalizing C x with
  | zero => simpa using hχ C x
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      ckRightDiracFamily_apply_of_translate Ω _ φ _ _ (fun A y => ih A y), pow_succ]
    ring

end Translates

/-! ## `·D` of the distribution of a smooth function, and the cut-off kernel -/

section Cutoff

theorem ckPointRightDirac_eq_sum_ckDiracCoeff
    (g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n) (x : EuclideanPoint (n + 1)) :
    ckPointRightDirac g x = ∑ i, ckPartial i g x * ckDiracCoeff n i := by
  rw [ckPointRightDirac, Fin.sum_univ_succ]
  simp [ckDiracCoeff]

/-- **`·D` of the distribution of a `C¹` function is the distribution of its `·D`**. -/
theorem ckDistributionalRightDirac_ckOfFun
    {g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hg : ContDiff ℝ 1 (fun y => 𝔈 n (g y))) :
    ckDistributionalRightDirac n (ckOfFun g) = ckOfFun (ckPointRightDirac g) := by
  have hd : ∀ i : Fin (n + 1),
      Continuous fun x => fderiv ℝ (fun y => 𝔈 n (g y)) x (standardBasisVector i) := fun i =>
    (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hc : ∀ i, Continuous fun x => 𝔈 n (ckPartial i g x * ckDiracCoeff n i) := fun i => by
    simp_rw [← cliffordCoordMulRight_apply, coords_ckPartial]
    exact (cliffordCoordMulRight _).continuous.comp (hd i)
  have hterm : ∀ i, Distribution.mapCLM (cliffordCoordMulRight (ckDiracCoeff n i))
      (Distribution.lineDerivCLM (standardBasisVector i) (ckOfFun g) : CKDistribution n) =
      Distribution.ofFun (euclideanOpens (n + 1))
        (fun x => 𝔈 n (ckPartial i g x * ckDiracCoeff n i)) volume ⊤ := fun i => by
    rw [ckOfFun, lineDerivCLM_ofFun hg, mapCLM_ofFun_euclidean _ (hd i).locallyIntegrable]
    congr 1
  rw [ckDistributionalRightDirac_eq_sum]
  simp_rw [hterm]
  rw [← ofFun_finsetSum _ _ fun i => (hc i).locallyIntegrable, ckOfFun]
  congr 1
  funext x
  rw [ckPointRightDirac_eq_sum_ckDiracCoeff, map_sum]

/-- **`·Dʲ` of the distribution of a `Cʲ` function is the distribution of its `·Dʲ`**. -/
theorem ckDistributionalRightDirac_iterate_ckOfFun (j : ℕ)
    {g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hg : ContDiff ℝ j (fun y => 𝔈 n (g y))) :
    (ckDistributionalRightDirac n)^[j] (ckOfFun g) = ckOfFun (ckPointRightDirac^[j] g) := by
  induction j generalizing g with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      ckDistributionalRightDirac_ckOfFun (hg.of_le (by exact_mod_cast Nat.le_add_left 1 j))]
    exact ih (contDiffOn_univ.1 (contDiffOn_ckPointRightDirac (m := j) isOpen_univ
      (by simpa using hg.contDiffOn)))

theorem ckPointRightDirac_iterate_eventuallyEq (j : ℕ)
    {F G : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} {x : EuclideanPoint (n + 1)}
    (h : F =ᶠ[𝓝 x] G) : ckPointRightDirac^[j] F =ᶠ[𝓝 x] ckPointRightDirac^[j] G := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    filter_upwards [ih.eventuallyEq_nhds] with y hy
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      ckPointRightDirac_eq_of_eventuallyEq hy]

variable {ε : ℝ}

/-- The cut-off `α_ε`: `1` on `|x| ≤ ε/2`, `0` on `|x| ≥ ε`. -/
def ckCutoff (hε : 0 < ε) : ContDiffBump (0 : EuclideanPoint (n + 1)) :=
  ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩

/-- `α_ε E_k`. -/
def ckCutoffKernel (k : ℕ) (hε : 0 < ε) (z : EuclideanPoint (n + 1)) : EuclideanCliffordAlgebra n :=
  (ckCutoff hε z : ℝ) • ckPolyFundamentalSolution n k z

/-- `(1 − α_ε) E_k`, smooth. -/
def ckCutoffComplement (k : ℕ) (hε : 0 < ε) (z : EuclideanPoint (n + 1)) :
    EuclideanCliffordAlgebra n :=
  (1 - ckCutoff hε z : ℝ) • ckPolyFundamentalSolution n k z

/-- **`H = ((1 − α_ε)E_k)D^k`**. -/
def ckCutoffDirac (k : ℕ) (hε : 0 < ε) : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n :=
  ckPointRightDirac^[k + 1] (ckCutoffComplement k hε)

theorem ckCutoffComplement_eq_zero (k : ℕ) (hε : 0 < ε) {z : EuclideanPoint (n + 1)}
    (hz : z ∈ Metric.ball (0 : EuclideanPoint (n + 1)) (ε / 2)) :
    ckCutoffComplement k hε z = 0 := by
  have : ckCutoff (n := n) hε z = 1 :=
    (ckCutoff hε).one_of_mem_closedBall (Metric.ball_subset_closedBall hz)
  simp [ckCutoffComplement, this]

theorem contDiff_ckCutoffComplement (k : ℕ) (hε : 0 < ε) :
    ContDiff ℝ ∞ (fun z => 𝔈 n (ckCutoffComplement k hε z)) := by
  refine contDiff_iff_contDiffAt.2 fun z => ?_
  by_cases hz : z = 0
  · subst hz
    refine contDiffAt_const (c := (0 : EuclideanCliffordCoordinates n)).congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds (0 : EuclideanPoint (n + 1)) (half_pos hε)] with y hy
    simp [ckCutoffComplement_eq_zero k hε hy]
  · have hg : ContDiffAt ℝ ∞ (fun y => 𝔈 n (ckPolyFundamentalSolution n k y)) z :=
      (contDiffOn_ckPolyFundamentalSolution k).contDiffAt (isOpen_ne.mem_nhds hz)
    have : (fun y => 𝔈 n (ckCutoffComplement k hε y)) =
        fun y => (1 - ckCutoff (n := n) hε y : ℝ) • 𝔈 n (ckPolyFundamentalSolution n k y) := by
      funext y; simp [ckCutoffComplement, map_smul]
    rw [this]
    exact (contDiffAt_const.sub (ckCutoff hε).contDiff.contDiffAt).smul hg

theorem contDiff_ckCutoffDirac (k : ℕ) (hε : 0 < ε) :
    ContDiff ℝ ∞ (fun z => 𝔈 n (ckCutoffDirac k hε z)) := by
  refine contDiff_infty.2 fun m => contDiffOn_univ.1 ?_
  exact contDiffOn_ckPointRightDirac_iterate (m := m) (k + 1) isOpen_univ
    ((contDiff_ckCutoffComplement k hε).of_le (by exact_mod_cast le_top)).contDiffOn

/-- `H` vanishes off the closed ball of radius `ε`, `D^kE_k = 0` there. -/
theorem ckCutoffDirac_eq_zero (k : ℕ) (hε : 0 < ε) {z : EuclideanPoint (n + 1)} (hz : ε < ‖z‖) :
    ckCutoffDirac k hε z = 0 := by
  have hev : ckCutoffComplement k hε =ᶠ[𝓝 z] ckPolyFundamentalSolution n k := by
    filter_upwards [isOpen_lt continuous_const continuous_norm |>.mem_nhds hz] with y hy
    have : ckCutoff (n := n) hε y = 0 := (ckCutoff hε).zero_of_le_dist (by
      show ε ≤ dist y 0; simpa [dist_zero_right] using hy.le)
    simp [ckCutoffComplement, this]
  rw [ckCutoffDirac, (ckPointRightDirac_iterate_eventuallyEq (k + 1) hev).eq_of_nhds]
  exact ckPointRightDirac_iterate_ckPolyFundamentalSolution_self k
    (fun h => by rw [h, norm_zero] at hz; linarith)

theorem tsupport_ckCutoffDirac_subset (k : ℕ) (hε : 0 < ε) :
    tsupport (ckCutoffDirac (n := n) k hε) ⊆ Metric.closedBall 0 ε := by
  refine closure_minimal (fun z hz => ?_) Metric.isClosed_closedBall
  by_contra h
  exact hz (ckCutoffDirac_eq_zero k hε (by simpa using h))

/-- **`(α_εE_k)D^k = δ − H`** as distributions. -/
theorem ckDistributionalRightDirac_iterate_ckOfFun_cutoff (k : ℕ) (hε : 0 < ε) :
    (ckDistributionalRightDirac n)^[k + 1] (ckOfFun (ckCutoffKernel k hε)) =
      ckDelta n - ckOfFun (ckCutoffDirac k hε) := by
  have hsplit : ckOfFun (ckPolyFundamentalSolution n k) =
      ckOfFun (ckCutoffKernel k hε) + ckOfFun (ckCutoffComplement k hε) := by
    have hl : LocallyIntegrable (fun z => 𝔈 n (ckCutoffKernel k hε z)) := by
      have : (fun z => 𝔈 n (ckCutoffKernel k hε z)) =
          fun z => (ckCutoff (n := n) hε z : ℝ) • 𝔈 n (ckPolyFundamentalSolution n k z) := by
        funext z; simp [ckCutoffKernel, map_smul]
      rw [this]
      exact (locallyIntegrable_ckPolyFundamentalSolution k).continuous_smul
        (ckCutoff hε).continuous
    have hr : LocallyIntegrable (fun z => 𝔈 n (ckCutoffComplement k hε z)) :=
      (contDiff_ckCutoffComplement k hε).continuous.locallyIntegrable
    rw [ckOfFun, ckOfFun, ckOfFun, ← Distribution.ofFun_add (hl.locallyIntegrableOn _)
      (hr.locallyIntegrableOn _)]
    congr 1
    funext z
    simp only [Pi.add_apply, ← map_add, ckCutoffKernel, ckCutoffComplement, ← add_smul]
    simp
  rw [eq_sub_of_add_eq hsplit.symm, iterate_map_sub,
    ckDistributionalRightDirac_iterate_ckPolyFundamentalSolution,
    ckDistributionalRightDirac_iterate_ckOfFun (k + 1)
      ((contDiff_ckCutoffComplement k hε).of_le (by exact_mod_cast le_top))]
  rfl

end Cutoff

/-! ## The representation on `Ω_ε` -/

section Representation

variable {ε : ℝ}

theorem ckCutoffKernel_eq_zero (k : ℕ) (hε : 0 < ε) {z : EuclideanPoint (n + 1)} (hz : ε ≤ ‖z‖) :
    ckCutoffKernel k hε z = 0 := by
  have : ckCutoff (n := n) hε z = 0 := (ckCutoff hε).zero_of_le_dist (by
    show ε ≤ dist z 0; simpa [dist_zero_right] using hz)
  simp [ckCutoffKernel, this]

theorem locallyIntegrable_ckCutoffKernel (k : ℕ) (hε : 0 < ε) :
    LocallyIntegrable (fun z => 𝔈 n (ckCutoffKernel (n := n) k hε z)) := by
  have : (fun z => 𝔈 n (ckCutoffKernel (n := n) k hε z)) =
      fun z => (ckCutoff (n := n) hε z : ℝ) • 𝔈 n (ckPolyFundamentalSolution n k z) := by
    funext z; simp [ckCutoffKernel, map_smul]
  rw [this]
  exact (locallyIntegrable_ckPolyFundamentalSolution k).continuous_smul (ckCutoff hε).continuous

theorem tsupport_ckCutoffKernel_subset (k : ℕ) (hε : 0 < ε) :
    tsupport (fun z => 𝔈 n (ckCutoffKernel (n := n) k hε z)) ⊆ Metric.closedBall 0 ε := by
  refine closure_minimal (fun z hz => ?_) Metric.isClosed_closedBall
  by_contra h
  exact hz (show 𝔈 n (ckCutoffKernel k hε z) = 0 by
    rw [ckCutoffKernel_eq_zero k hε (by rw [Metric.mem_closedBall, dist_zero_right] at h; exact (not_le.1 h).le), map_zero])

theorem integrable_ckCutoffKernel (k : ℕ) (hε : 0 < ε) :
    Integrable (fun z => 𝔈 n (ckCutoffKernel (n := n) k hε z)) :=
  (integrableOn_iff_integrable_of_support_subset (subset_tsupport _)).1
    ((locallyIntegrable_ckCutoffKernel k hε).integrableOn_isCompact
      ((isCompact_closedBall 0 ε).of_isClosed_subset (isClosed_tsupport _)
        (tsupport_ckCutoffKernel_subset k hε)))

/-- The coordinate `H_C` of `H = ((1 − α_ε)E_k)D^k`. -/
def ckCutoffDiracCoord (k : ℕ) (hε : 0 < ε) (C : Finset (Fin n)) (z : EuclideanPoint (n + 1)) :
    ℝ :=
  𝔈 n (ckCutoffDirac k hε z) C

theorem contDiff_ckCutoffDiracCoord (k : ℕ) (hε : 0 < ε) (C : Finset (Fin n)) :
    ContDiff ℝ ∞ (ckCutoffDiracCoord (n := n) k hε C) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Finset (Fin n) => ℝ) C).contDiff.comp
    (contDiff_ckCutoffDirac k hε)

theorem tsupport_ckCutoffDiracCoord_subset (k : ℕ) (hε : 0 < ε) (C : Finset (Fin n)) :
    tsupport (ckCutoffDiracCoord (n := n) k hε C) ⊆ Metric.closedBall 0 ε := by
  refine closure_minimal (fun z hz => ?_) Metric.isClosed_closedBall
  by_contra h
  exact hz (by simp [ckCutoffDiracCoord, ckCutoffDirac_eq_zero k hε (by simpa using h)])

theorem hasCompactSupport_ckCutoffDiracCoord (k : ℕ) (hε : 0 < ε) (C : Finset (Fin n)) :
    HasCompactSupport (ckCutoffDiracCoord (n := n) k hε C) :=
  (isCompact_closedBall 0 ε).of_isClosed_subset (isClosed_tsupport _)
    (tsupport_ckCutoffDiracCoord_subset k hε C)

variable (Ω : Opens (EuclideanPoint (n + 1)))

/-- **`x ↦ H_C(y − x)`**, a test function on `Ω` for `y ∈ Ω_ε` [BP82, 3.4, p. 227]. -/
def ckKernelTest (k : ℕ) (hε : 0 < ε) (C : Finset (Fin n)) (y : EuclideanPoint (n + 1)) :
    𝓓(Ω, ℝ) :=
  reflectTest Ω (contDiff_ckCutoffDiracCoord k hε C) (hasCompactSupport_ckCutoffDiracCoord k hε C) y

theorem ckKernelTest_apply (k : ℕ) (hε : 0 < ε) (C : Finset (Fin n)) {y : EuclideanPoint (n + 1)}
    (hy : y ∈ shrinkOpens Ω ε) (x : EuclideanPoint (n + 1)) :
    ckKernelTest Ω k hε C y x = ckCutoffDiracCoord k hε C (y - x) := by
  refine reflectTest_apply Ω _ _ (fun x hx => ?_) x
  have := sub_mem_of_mem_shrinkOpens hy
    (by simpa using tsupport_ckCutoffDiracCoord_subset k hε C hx)
  simpa using this

/-- **[BP82, Theorem 3.6], the representation on `Ω_ε`**:
`u(y) = ⟨U_x, ((1 − α_ε)E_k(y − x))D_y^k⟩ + (α_εE_k ∗ f)(y)`. -/
def ckDistRepresentation (U : 𝓓'(Ω, EuclideanCliffordCoordinates n))
    (f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n) (k : ℕ) (hε : 0 < ε)
    (y : EuclideanPoint (n + 1)) : EuclideanCliffordAlgebra n :=
  ckLeftForm U (CliffordFamily.mk fun C => ckKernelTest Ω k hε C y) +
    (𝔈 n).symm (∫ x, 𝔈 n (ckCutoffKernel k hε (y - x) * f x))

theorem coords_ckLeftForm (U : 𝓓'(Ω, EuclideanCliffordCoordinates n))
    (ψ : Finset (Fin n) → 𝓓(Ω, ℝ)) :
    𝔈 n (ckLeftForm U (CliffordFamily.mk ψ)) = ∑ C, cliffordCoordMulLeft (𝔢 n C) (U (ψ C)) := by
  rw [ckLeftForm_apply, map_sum]
  refine Finset.sum_congr rfl fun C _ => ?_
  rw [← cliffordCoordMulLeft_apply, LinearEquiv.apply_symm_apply]
  rfl

theorem coords_ckDistRepresentation (U : 𝓓'(Ω, EuclideanCliffordCoordinates n))
    (f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n) (k : ℕ) (hε : 0 < ε)
    (y : EuclideanPoint (n + 1)) :
    𝔈 n (ckDistRepresentation Ω U f k hε y) =
      ∑ C, cliffordCoordMulLeft (𝔢 n C) (U (ckKernelTest Ω k hε C y)) +
        ∫ x, 𝔈 n (ckCutoffKernel k hε (y - x) * f x) := by
  rw [ckDistRepresentation, map_add, coords_ckLeftForm, LinearEquiv.apply_symm_apply]

theorem cliffordCoordMulLeft_one :
    cliffordCoordMulLeft (1 : EuclideanCliffordAlgebra n) = ContinuousLinearMap.id ℝ _ := by
  ext1 v
  obtain ⟨b, rfl⟩ := (𝔈 n).surjective v
  rw [cliffordCoordMulLeft_apply, one_mul]
  rfl

theorem sum_smul_cliffordCoordMulLeft_eq_cliffordMulCoord (c w : EuclideanCliffordCoordinates n) :
    ∑ A, c A • cliffordCoordMulLeft (𝔢 n A) w = cliffordMulCoord n c w := by
  obtain ⟨a, rfl⟩ := (𝔈 n).surjective c
  obtain ⟨b, rfl⟩ := (𝔈 n).surjective w
  rw [cliffordMulCoord_apply, ← cliffordCoordMulLeft_apply, ← sum_smul_cliffordCoordMulLeft a]
  simp

/-- `⟨S_A, φ(· + x)⟩ = ∫ φ(z + x) g_A(z) dz` for `S = g` locally integrable. -/
theorem translateApply_ckDistCoord_ckOfFun
    {g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hg : LocallyIntegrable (fun z => 𝔈 n (g z))) (A : Finset (Fin n))
    (φ : 𝓓(euclideanOpens (n + 1), ℝ)) (x : EuclideanPoint (n + 1)) :
    translateApply (ckDistCoord A (ckOfFun g) : 𝓓(euclideanOpens (n + 1), ℝ) →ₗ[ℝ] ℝ) φ x =
      ∫ z, φ (z + x) * 𝔈 n (g z) A := by
  show ckOfFun g (testTranslate x φ) A = _
  rw [ckOfFun_apply hg]
  have := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Finset (Fin n) => ℝ) A).integral_comp_comm
    ((testTranslate x φ).integrable_smul (hg.locallyIntegrableOn _))
  simpa using this.symm

theorem dsupport_ckDistCoord_ckOfFun_subset (A : Finset (Fin n))
    (g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n) :
    Distribution.dsupport (ckDistCoord A (ckOfFun g)) ⊆ tsupport (fun z => 𝔈 n (g z)) :=
  (dsupport_mapCLM_subset _ _).trans (dsupport_ofFun_subset volume _)

variable {Ω}

/-- **[BP82, Theorem 3.6, proof], pp. 228–229**: on `Ω_ε`, `⟨U, φ⟩ = ∫ φ u`, `u` the
representation `⟨U_x, ((1 − α_ε)E_k(y − x))D_y^k⟩ + (α_εE_k ∗ f)(y)`. -/
theorem ckDistRepresentation_spec (U : 𝓓'(Ω, EuclideanCliffordCoordinates n))
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : LocallyIntegrableOn (fun x => 𝔈 n (f x)) Ω) (k : ℕ) (hε : 0 < ε)
    (hU : (ckDiracOn Ω)^[k + 1] U = ckOfFunOn Ω f) (φ : 𝓓(Ω, ℝ))
    (hφ : tsupport φ ⊆ shrinkOpens Ω ε) :
    Integrable (fun y => φ y • 𝔈 n (ckDistRepresentation Ω U f k hε y)) ∧
      U φ = ∫ y, φ y • 𝔈 n (ckDistRepresentation Ω U f k hε y) := by
  set G := ckCutoffKernel (n := n) k hε with hGdef
  set H := ckCutoffDirac (n := n) k hε with hHdef
  set M := cliffordMulCoord n
  set F : EuclideanPoint (n + 1) → EuclideanCliffordCoordinates n := fun x => 𝔈 n (f x)
  set 𝔊 : EuclideanPoint (n + 1) → EuclideanCliffordCoordinates n := fun z => 𝔈 n (G z)
  set L : Finset (Fin n) → EuclideanCliffordCoordinates n →L[ℝ] EuclideanCliffordCoordinates n :=
    fun C => cliffordCoordMulLeft (𝔢 n C)
  -- the compact set `K = supp φ − B̄(0, ε) ⊆ Ω`
  set K := tsupport φ - Metric.closedBall (0 : EuclideanPoint (n + 1)) ε with hKdef
  have hKc : IsCompact K := isCompact_sub φ.hasCompactSupport (isCompact_closedBall 0 ε)
  have hKΩ : K ⊆ Ω := by
    rintro _ ⟨y, hy, z, hz, rfl⟩
    exact sub_mem_of_mem_shrinkOpens (hφ hy) (by simpa using hz)
  have hmemK : ∀ y ∈ tsupport φ, ∀ x, ‖y - x‖ ≤ ε → x ∈ K := fun y hy x hx =>
    ⟨y, hy, y - x, by simpa using hx, sub_sub_cancel y x⟩
  set φ0 : 𝓓(euclideanOpens (n + 1), ℝ) := ⟨φ, φ.contDiff, φ.hasCompactSupport, by simp⟩
  have hφ0 : ∀ x, φ0 x = φ x := fun _ => rfl
  -- the test families `χ = φ ∗ (α_εE_k)ˇ` and `Θ = φ ∗ Ȟ`
  have hGloc : LocallyIntegrable 𝔊 := locallyIntegrable_ckCutoffKernel k hε
  have hHloc : LocallyIntegrable (fun z => 𝔈 n (H z)) :=
    (contDiff_ckCutoffDirac k hε).continuous.locallyIntegrable
  have hHts : tsupport (fun z => 𝔈 n (H z)) ⊆ Metric.closedBall 0 ε :=
    (tsupport_comp_subset (map_zero (𝔈 n)) H).trans (tsupport_ckCutoffDirac_subset k hε)
  have hds : ∀ (g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n),
      tsupport (fun z => 𝔈 n (g z)) ⊆ Metric.closedBall 0 ε → ∀ A,
      IsCompact (Distribution.dsupport (ckDistCoord A (ckOfFun g))) ∧
      tsupport φ0 - Distribution.dsupport (ckDistCoord A (ckOfFun g)) ⊆ Ω := fun g hg A =>
    ⟨(isCompact_closedBall 0 ε).of_isClosed_subset Distribution.isClosed_dsupport
      ((dsupport_ckDistCoord_ckOfFun_subset A g).trans hg),
      (Set.sub_subset_sub_left ((dsupport_ckDistCoord_ckOfFun_subset A g).trans hg)).trans hKΩ⟩
  set χ : Finset (Fin n) → 𝓓(Ω, ℝ) := fun A =>
    translateTestOn (ckDistCoord A (ckOfFun G)) (hds G (tsupport_ckCutoffKernel_subset k hε) A).1 φ0
      (hds G (tsupport_ckCutoffKernel_subset k hε) A).2
  set Θ : Finset (Fin n) → 𝓓(Ω, ℝ) := fun A =>
    translateTestOn (ckDistCoord A (ckOfFun H)) (hds H hHts A).1 φ0 (hds H hHts A).2
  have hχ : ∀ A x, χ A x =
      translateApply (ckDistCoord A (ckOfFun G) : 𝓓(euclideanOpens (n + 1), ℝ) →ₗ[ℝ] ℝ) φ0 x :=
    fun _ _ => rfl
  have hΘ : ∀ C x, Θ C x = ∫ z, φ (z + x) * 𝔈 n (H z) C := fun C x =>
    translateApply_ckDistCoord_ckOfFun hHloc C φ0 x
  -- (1) `⟨DᵏU, χ⟩ = ⟨U, χ(−D)ᵏ⟩` and `(α_εE_k)Dᵏ = δ − H`
  have hR : ∀ C, (ckRightDiracFamily Ω)^[k + 1] χ C =
      (-1 : ℝ) ^ (k + 1) • ((𝔈 n 1 C) • φ - Θ C) := by
    intro C
    ext x
    rw [ckRightDiracFamily_iterate_apply Ω (ckOfFun G) φ0 (k + 1) χ hχ C x,
      ckDistributionalRightDirac_iterate_ckOfFun_cutoff]
    change (-1 : ℝ) ^ (k + 1) * (ckDelta n - ckOfFun H) (testTranslate x φ0) C =
      (-1 : ℝ) ^ (k + 1) * (𝔈 n 1 C * φ x - ckOfFun H (testTranslate x φ0) C)
    rw [sub_apply, ckDelta_apply, testTranslate_apply, zero_add, hφ0]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_comm (φ x)]
  have hone : ∑ C, (𝔈 n 1 C) • L C (U φ) = U φ := by
    have := congrArg (fun T => T (U φ)) (sum_smul_cliffordCoordMulLeft (1 : EuclideanCliffordAlgebra n))
    simpa [cliffordCoordMulLeft_one, sum_apply] using this
  have hsign : ((-1 : ℝ) ^ (k + 1)) * (-1 : ℝ) ^ (k + 1) = 1 := by
    rw [← mul_pow]; norm_num
  have key : ∑ A, L A (ckOfFunOn Ω f (χ A)) = U φ - ∑ C, L C (U (Θ C)) := by
    have h1 := sum_mulLeft_ckDiracOn_iterate Ω (k + 1) U χ
    rw [hU] at h1
    rw [h1]
    have : ∀ C, L C (U ((ckRightDiracFamily Ω)^[k + 1] χ C)) =
        (-1 : ℝ) ^ (k + 1) • ((𝔈 n 1 C) • L C (U φ) - L C (U (Θ C))) := fun C => by
      rw [hR, map_smul, map_sub, map_smul, map_smul, map_sub, map_smul]
    simp only [L] at this ⊢
    rw [Finset.sum_congr rfl fun C _ => this C, ← Finset.smul_sum, smul_smul, hsign, one_smul,
      Finset.sum_sub_distrib]
    simp only [L] at hone
    rw [hone]
  -- (2) Fubini: `⟨f, χ⟩ = ∫ φ (α_εE_k ∗ f)`
  set FK := K.indicator F
  have hFK : Integrable FK :=
    (integrable_indicator_iff hKc.measurableSet).2 (hf.integrableOn_compact_subset hKΩ hKc)
  obtain ⟨Cφ, hCφ⟩ := φ.continuous.bounded_above_of_compact_support φ.hasCompactSupport
  set P : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordCoordinates n :=
    fun p => φ p.1 • M.flip (FK p.2) (𝔊 (p.1 - p.2))
  have hconv := hFK.convolution_integrand M.flip (integrable_ckCutoffKernel k hε)
  have hP : Integrable P (volume.prod volume) := by
    exact hconv.bdd_smul Cφ (φ.continuous.measurable.comp measurable_fst).aestronglyMeasurable
      (.of_forall fun p => hCφ p.1)
  -- the integrand vanishes unless `x ∈ K`
  have hPeq : ∀ y x, φ y • M (𝔊 (y - x)) (F x) = P (y, x) := by
    intro y x
    by_cases hy : y ∈ tsupport φ
    · by_cases hx : ‖y - x‖ < ε
      · simp [P, FK, Set.indicator_of_mem (hmemK y hy x hx.le)]
      · have h0 : G (y - x) = 0 := ckCutoffKernel_eq_zero k hε (not_lt.1 hx)
        simp [P, 𝔊, h0]
    · simp [P, image_eq_zero_of_notMem_tsupport hy]
  have hVeq : ∀ y, φ y • ∫ x, 𝔈 n (G (y - x) * f x) = ∫ x, P (y, x) := by
    intro y
    rw [← integral_smul]
    refine integral_congr_ae (.of_forall fun x => ?_)
    show φ y • 𝔈 n (G (y - x) * f x) = P (y, x)
    rw [← hPeq, ← cliffordMulCoord_apply]
  have hχval : ∀ x, (fun A => χ A x) = ∫ z, φ (z + x) • 𝔊 z := by
    intro x
    funext A
    have hint' : Integrable (fun z => φ (z + x) • 𝔊 z) :=
      (testTranslate x φ0).integrable_smul (hGloc.locallyIntegrableOn _)
    rw [hχ, translateApply_ckDistCoord_ckOfFun hGloc, eval_integral (fun B => hint'.eval B)]
    rfl
  have hfun : ∀ x, ∑ A, L A (χ A x • F x) = ∫ y, P (y, x) := by
    intro x
    simp only [map_smul, L]
    have hint' : Integrable (fun z => φ (z + x) • 𝔊 z) :=
      (testTranslate x φ0).integrable_smul (hGloc.locallyIntegrableOn _)
    rw [sum_smul_cliffordCoordMulLeft_eq_cliffordMulCoord (fun A => χ A x), hχval,
      ← M.flip_apply, ← (M.flip (F x)).integral_comp_comm hint']
    simp only [map_smul, M.flip_apply, smul_apply]
    have := integral_add_right_eq_self (μ := volume) (fun y => φ y • M (𝔊 (y - x)) (F x)) x
    simp only [add_sub_cancel_right] at this
    rw [this]
    simp only [hPeq]
  have e2 : ∑ A, L A (ckOfFunOn Ω f (χ A)) = ∫ y, φ y • ∫ x, 𝔈 n (G (y - x) * f x) := by
    have hint : ∀ A, Integrable (fun x => χ A x • F x) := fun A => (χ A).integrable_smul hf
    have hof : ∀ A, ckOfFunOn Ω f (χ A) = ∫ x, χ A x • F x := fun A => Distribution.ofFun_apply hf
    simp only [hof]
    rw [Finset.sum_congr rfl fun A _ => ((L A).integral_comp_comm (hint A)).symm,
      ← integral_finsetSum _ fun A _ => (L A).integrable_comp (hint A)]
    simp_rw [hfun, hVeq]
    exact (integral_integral_swap (f := fun y x => P (y, x)) hP).symm
  have hVint : Integrable (fun y => φ y • ∫ x, 𝔈 n (G (y - x) * f x)) := by
    simp_rw [hVeq]; exact hP.integral_prod_left
  -- (3) the exchange lemma: `⟨U, Θ⟩ = ∫ φ(y) ⟨U_x, H(y − x)⟩ dy`
  have hexch : ∀ C, Integrable (fun y => φ y • U (ckKernelTest Ω k hε C y)) ∧
      U (Θ C) = ∫ y, φ y • U (ckKernelTest Ω k hε C y) := by
    intro C
    have hh : ContDiff ℝ ∞ (fun w => ckCutoffDiracCoord (n := n) k hε C (-w)) :=
      (contDiff_ckCutoffDiracCoord k hε C).comp contDiff_neg
    have hhc : HasCompactSupport (fun w => ckCutoffDiracCoord (n := n) k hε C (-w)) :=
      (hasCompactSupport_ckCutoffDiracCoord k hε C).comp_homeomorph (Homeomorph.neg _)
    have hΨ : ∀ y ∈ tsupport φ, ∀ x, ckKernelTest Ω k hε C y x =
        ckCutoffDiracCoord k hε C (-(x - y)) := fun y hy x => by
      rw [ckKernelTest_apply Ω k hε C (hφ hy), neg_sub]
    have hΦ : ∀ x, Θ C x = ∫ y, φ y * ckCutoffDiracCoord k hε C (-(x - y)) := fun x => by
      rw [hΘ, ← integral_add_right_eq_self (fun y => φ y * ckCutoffDiracCoord k hε C (-(x - y))) x]
      simp [ckCutoffDiracCoord, hHdef]
    have hB := fun B => apply_eq_integral_mul_apply (μ := volume)
      (Distribution.mapCLM (ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Finset (Fin n) => ℝ) B) U) φ.continuous φ.hasCompactSupport hh hhc
      (ckKernelTest Ω k hε C) hΨ (Θ C) hΦ
    have hBi : ∀ B, Integrable (fun y => (φ y • U (ckKernelTest Ω k hε C y)) B) := fun B => by
      simpa using (hB B).1
    refine ⟨Integrable.of_eval hBi, ?_⟩
    funext B
    rw [eval_integral hBi]
    simpa using (hB B).2
  have hWfun : (fun y => φ y • ∑ C, L C (U (ckKernelTest Ω k hε C y))) =
      fun y => ∑ C, L C (φ y • U (ckKernelTest Ω k hε C y)) := funext fun y => by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun C _ => ((L C).map_smul _ _).symm
  have hWint : Integrable (fun y => φ y • ∑ C, L C (U (ckKernelTest Ω k hε C y))) := by
    rw [hWfun]
    exact integrable_finsetSum _ fun C _ => (L C).integrable_comp (hexch C).1
  have e3 : ∑ C, L C (U (Θ C)) = ∫ y, φ y • ∑ C, L C (U (ckKernelTest Ω k hε C y)) := by
    rw [hWfun, integral_finsetSum _ fun C _ => (L C).integrable_comp (hexch C).1]
    refine Finset.sum_congr rfl fun C _ => ?_
    rw [(hexch C).2, (L C).integral_comp_comm (hexch C).1]
  -- assembly
  have hrep : ∀ y, φ y • 𝔈 n (ckDistRepresentation Ω U f k hε y) =
      φ y • ∑ C, L C (U (ckKernelTest Ω k hε C y)) +
        φ y • ∫ x, 𝔈 n (G (y - x) * f x) := fun y => by
    rw [coords_ckDistRepresentation, smul_add]
  simp_rw [hrep]
  refine ⟨hWint.add hVint, ?_⟩
  rw [integral_add hWint hVint, ← e3, ← e2, key]
  abel

/-- **The representation is locally integrable on `Ω_ε`.** -/
theorem locallyIntegrableOn_ckDistRepresentation (U : 𝓓'(Ω, EuclideanCliffordCoordinates n))
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : LocallyIntegrableOn (fun x => 𝔈 n (f x)) Ω) (k : ℕ) (hε : 0 < ε)
    (hU : (ckDiracOn Ω)^[k + 1] U = ckOfFunOn Ω f) :
    LocallyIntegrableOn (fun y => 𝔈 n (ckDistRepresentation Ω U f k hε y)) (shrinkOpens Ω ε) := by
  rw [locallyIntegrableOn_iff (shrinkOpens Ω ε).isOpen.isLocallyClosed]
  intro L hL hLc
  obtain ⟨χ, hχ, ⟨V, -, hLV, hχ1⟩, -⟩ := exists_testCutoff (Ω := Ω) hLc (shrinkOpens Ω ε).isOpen hL
    (shrinkOpens_subset hε.le)
  refine ((ckDistRepresentation_spec U hf k hε hU χ hχ).1.integrableOn).congr_fun
    (fun y hy => ?_) hLc.measurableSet
  simp [hχ1 y (hLV hy)]

/-- **Two representations agree a.e. where both are defined.** -/
theorem ckDistRepresentation_ae_eq (U : 𝓓'(Ω, EuclideanCliffordCoordinates n))
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : LocallyIntegrableOn (fun x => 𝔈 n (f x)) Ω) (k : ℕ) {ε' : ℝ} (hε : 0 < ε) (hε' : 0 < ε')
    (hU : (ckDiracOn Ω)^[k + 1] U = ckOfFunOn Ω f) :
    ∀ᵐ y, y ∈ (shrinkOpens Ω ε ⊓ shrinkOpens Ω ε' : Opens (EuclideanPoint (n + 1))) →
      ckDistRepresentation Ω U f k hε y = ckDistRepresentation Ω U f k hε' y := by
  set V : Opens (EuclideanPoint (n + 1)) := shrinkOpens Ω ε ⊓ shrinkOpens Ω ε'
  have hV : (V : Set (EuclideanPoint (n + 1))) ⊆ Ω :=
    inter_subset_left.trans (shrinkOpens_subset hε.le)
  have h1 := (locallyIntegrableOn_ckDistRepresentation U hf k hε hU).mono_set
    (inter_subset_left : (V : Set (EuclideanPoint (n + 1))) ⊆ _)
  have h2 := (locallyIntegrableOn_ckDistRepresentation U hf k hε' hU).mono_set
    (inter_subset_right : (V : Set (EuclideanPoint (n + 1))) ⊆ _)
  have heq : Distribution.ofFun V (fun y => 𝔈 n (ckDistRepresentation Ω U f k hε y)) volume ⊤ =
      Distribution.ofFun V (fun y => 𝔈 n (ckDistRepresentation Ω U f k hε' y)) volume ⊤ := by
    ext1 ψ
    rw [Distribution.ofFun_apply h1, Distribution.ofFun_apply h2]
    have hψ : tsupport ψ ⊆ Ω := ψ.tsupport_subset.trans hV
    exact (ckDistRepresentation_spec U hf k hε hU (testRestrict ψ hψ)
        (ψ.tsupport_subset.trans inter_subset_left)).2.symm.trans
      (ckDistRepresentation_spec U hf k hε' hU (testRestrict ψ hψ)
        (ψ.tsupport_subset.trans inter_subset_right)).2
  have := Distribution.ofFun_injective h1 h2 heq
  rw [Filter.EventuallyEq, ae_restrict_iff' V.isOpen.measurableSet] at this
  filter_upwards [this] with y hy hyV
  exact (𝔈 n).injective (hy hyV)

variable (Ω) in
/-- **[BP82, Theorem 3.6]: the function `u`**, glued from the representations on
`Ω_{1/(N+1)}`: `u(y) = u_{1/(N+1)}(y)` for the least `N` with `y ∈ Ω_{1/(N+1)}`. -/
def ckDistSolution (U : 𝓓'(Ω, EuclideanCliffordCoordinates n))
    (f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n) (k : ℕ)
    (y : EuclideanPoint (n + 1)) : EuclideanCliffordAlgebra n :=
  ckDistRepresentation Ω U f k (Nat.one_div_pos_of_nat (n := shrinkIndex Ω y)) y

/-- **`u = u_ε` a.e. on `Ω_ε`**, for every `ε > 0`. -/
theorem ckDistSolution_ae_eq (U : 𝓓'(Ω, EuclideanCliffordCoordinates n))
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : LocallyIntegrableOn (fun x => 𝔈 n (f x)) Ω) (k : ℕ) (hε : 0 < ε)
    (hU : (ckDiracOn Ω)^[k + 1] U = ckOfFunOn Ω f) :
    ckDistSolution Ω U f k =ᵐ[volume.restrict (shrinkOpens Ω ε)]
      ckDistRepresentation Ω U f k hε := by
  have hpos : ∀ N : ℕ, (0 : ℝ) < 1 / (N + 1) := fun N => Nat.one_div_pos_of_nat
  have hallε : ∀ᵐ y, ∀ M : ℕ,
      y ∈ (shrinkOpens Ω ε ⊓ shrinkOpens Ω (1 / (M + 1)) : Opens (EuclideanPoint (n + 1))) →
      ckDistRepresentation Ω U f k hε y = ckDistRepresentation Ω U f k (hpos M) y := by
    simp only [ae_all_iff]
    exact fun M => ckDistRepresentation_ae_eq U hf k hε (hpos M) hU
  rw [Filter.EventuallyEq, ae_restrict_iff' (shrinkOpens Ω ε).isOpen.measurableSet]
  filter_upwards [hallε] with y hyε hyΩε
  have hN := mem_shrinkOpens_shrinkIndex (shrinkOpens_subset hε.le hyΩε)
  exact (hyε _ ⟨hyΩε, hN⟩).symm

/-- **[BP82, Theorem 3.6]**: `u` is locally integrable in `Ω` and `⟨U, φ⟩ = ∫ φ u`. -/
theorem ckDistSolution_spec (U : 𝓓'(Ω, EuclideanCliffordCoordinates n))
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : LocallyIntegrableOn (fun x => 𝔈 n (f x)) Ω) (k : ℕ)
    (hU : (ckDiracOn Ω)^[k + 1] U = ckOfFunOn Ω f) :
    LocallyIntegrableOn (fun y => 𝔈 n (ckDistSolution Ω U f k y)) Ω ∧
      U = ckOfFunOn Ω (ckDistSolution Ω U f k) := by
  have hpos : ∀ N : ℕ, (0 : ℝ) < 1 / (N + 1) := fun N => Nat.one_div_pos_of_nat
  have hloc : LocallyIntegrableOn (fun y => 𝔈 n (ckDistSolution Ω U f k y)) Ω := by
    rw [locallyIntegrableOn_iff Ω.isOpen.isLocallyClosed]
    intro L hL hLc
    obtain ⟨M, hM⟩ := exists_subset_shrinkOpens hLc hL
    refine (((locallyIntegrableOn_ckDistRepresentation U hf k (hpos M) hU).integrableOn_compact_subset
      hM hLc).congr ?_)
    have := ae_restrict_of_ae_restrict_of_subset hM (ckDistSolution_ae_eq U hf k (hpos M) hU)
    filter_upwards [this] with y hy
    rw [hy]
  refine ⟨hloc, ?_⟩
  ext1 φ
  obtain ⟨M, hM⟩ := exists_subset_shrinkOpens φ.hasCompactSupport φ.tsupport_subset
  rw [(ckDistRepresentation_spec U hf k (hpos M) hU φ hM).2, ckOfFunOn,
    Distribution.ofFun_apply hloc]
  have := ckDistSolution_ae_eq U hf k (hpos M) hU
  rw [Filter.EventuallyEq, ae_restrict_iff' (shrinkOpens Ω _).isOpen.measurableSet] at this
  refine integral_congr_ae ?_
  filter_upwards [this] with y hy
  by_cases hyφ : y ∈ tsupport φ
  · rw [hy (hM hyφ)]
  · simp [image_eq_zero_of_notMem_tsupport hyφ]

end Representation

/-! ## A distributional solution in `L₁^{loc}` is a weak solution -/

section Weak

theorem coords_ckPointRightDirac_eq_sum (g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n)
    (x : EuclideanPoint (n + 1)) :
    𝔈 n (ckPointRightDirac g x) = ∑ i, cliffordCoordMulRight (ckDiracCoeff n i)
      (fderiv ℝ (fun y => 𝔈 n (g y)) x (standardBasisVector i)) := by
  rw [ckPointRightDirac_eq_sum_ckDiracCoeff, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← coords_ckPartial, cliffordCoordMulRight_apply]

/-- The mollification `ρ ⋆ ψ` of an `A`-valued function, in coordinates. -/
def ckMollify (ρ : EuclideanPoint (n + 1) → ℝ) (ψ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n)
    (y : EuclideanPoint (n + 1)) : EuclideanCliffordAlgebra n :=
  (𝔈 n).symm ((ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] fun z => 𝔈 n (ψ z)) y)

theorem coords_ckMollify (ρ : EuclideanPoint (n + 1) → ℝ)
    (ψ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n) (y : EuclideanPoint (n + 1)) :
    𝔈 n (ckMollify ρ ψ y) = (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] fun z => 𝔈 n (ψ z)) y :=
  LinearEquiv.apply_symm_apply _ _

/-- **`(ρ ⋆ ψ)D = ρ ⋆ (ψD)`** for `ψ` of class `C¹` with compact support. -/
theorem ckPointRightDirac_ckMollify {ρ : EuclideanPoint (n + 1) → ℝ} (hρ : LocallyIntegrable ρ)
    {ψ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hψ : ContDiff ℝ 1 (fun y => 𝔈 n (ψ y))) (hψc : HasCompactSupport ψ) :
    ckPointRightDirac (ckMollify ρ ψ) = ckMollify ρ (ckPointRightDirac ψ) := by
  funext x
  apply (𝔈 n).injective
  have hΨc : HasCompactSupport (fun y => 𝔈 n (ψ y)) := hψc.comp_left (map_zero _)
  have hd : ∀ i : Fin (n + 1), Continuous
      (fun y => fderiv ℝ (fun z => 𝔈 n (ψ z)) y (standardBasisVector i)) := fun i =>
    (hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hfun : (fun y => 𝔈 n (ckMollify ρ ψ y)) =
      (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] fun z => 𝔈 n (ψ z)) :=
    funext (coords_ckMollify ρ ψ)
  rw [coords_ckPointRightDirac_eq_sum, coords_ckMollify, hfun]
  simp_rw [coords_ckPointRightDirac_eq_sum]
  rw [convolution_finsetSum (g := fun i y => cliffordCoordMulRight (ckDiracCoeff n i)
      (fderiv ℝ (fun z => 𝔈 n (ψ z)) y (standardBasisVector i))) _
    fun i _ => HasCompactSupport.convolutionExists_right _
      ((hΨc.fderiv_apply (𝕜 := ℝ) _).comp_left (map_zero _)) hρ
      ((cliffordCoordMulRight _).continuous.comp (hd i)) x]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [fderiv_convolution_apply hρ hψ hΨc, map_convolution _
    (HasCompactSupport.convolutionExists_right _ (hΨc.fderiv_apply (𝕜 := ℝ) _) hρ (hd i) x)]

theorem hasCompactSupport_ckPointRightDirac {ψ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hψc : HasCompactSupport ψ) : HasCompactSupport (ckPointRightDirac ψ) :=
  hψc.mono' ((subset_tsupport _).trans (tsupport_ckPointRightDirac_iterate_subset 1 ψ))

/-- **`(ρ ⋆ ψ)Dʲ = ρ ⋆ (ψDʲ)`** for `ψ` of class `Cʲ` with compact support. -/
theorem ckPointRightDirac_iterate_ckMollify {ρ : EuclideanPoint (n + 1) → ℝ}
    (hρ : LocallyIntegrable ρ) (j : ℕ) :
    ∀ {ψ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n},
      ContDiff ℝ j (fun y => 𝔈 n (ψ y)) → HasCompactSupport ψ →
      ckPointRightDirac^[j] (ckMollify ρ ψ) = ckMollify ρ (ckPointRightDirac^[j] ψ) := by
  induction j with
  | zero => intro ψ _ _; rfl
  | succ j ih =>
    intro ψ hψ hψc
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      ckPointRightDirac_ckMollify hρ (hψ.of_le (by exact_mod_cast Nat.le_add_left 1 j)) hψc]
    exact ih (contDiffOn_univ.1 (contDiffOn_ckPointRightDirac (m := j) isOpen_univ
      (by simpa using hψ.contDiffOn))) (hasCompactSupport_ckPointRightDirac hψc)

variable {Ω : Opens (EuclideanPoint (n + 1))}

/-- The coordinates `ψ_A` of a smooth `ψ` with compact support in `Ω`, as test functions. -/
def ckCoordTest {ψ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hψ : ContDiff ℝ ∞ (fun y => 𝔈 n (ψ y))) (hψc : HasCompactSupport ψ) (hψΩ : tsupport ψ ⊆ Ω)
    (A : Finset (Fin n)) : 𝓓(Ω, ℝ) :=
  ⟨fun y => 𝔈 n (ψ y) A,
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Finset (Fin n) => ℝ) A).contDiff.comp hψ,
    hψc.comp_left (g := fun a => 𝔈 n a A) (by simp),
    (tsupport_comp_subset (g := fun a => 𝔈 n a A) (by simp) ψ).trans hψΩ⟩

@[simp]
theorem ckCoordTest_apply {ψ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hψ : ContDiff ℝ ∞ (fun y => 𝔈 n (ψ y))) (hψc : HasCompactSupport ψ) (hψΩ : tsupport ψ ⊆ Ω)
    (A : Finset (Fin n)) (x : EuclideanPoint (n + 1)) :
    ckCoordTest hψ hψc hψΩ A x = 𝔈 n (ψ x) A := rfl

/-- `·D` on the coordinate family of `ψ` is the coordinate family of `ψD`. -/
theorem ckRightDiracFamily_apply_of_coords
    {ψ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hψ : Differentiable ℝ (fun y => 𝔈 n (ψ y))) (χ : Finset (Fin n) → 𝓓(Ω, ℝ))
    (hχ : ∀ A x, χ A x = 𝔈 n (ψ x) A) (C : Finset (Fin n)) (x : EuclideanPoint (n + 1)) :
    ckRightDiracFamily Ω χ C x = 𝔈 n (ckPointRightDirac ψ x) C := by
  have hfun : ∀ A, (χ A : EuclideanPoint (n + 1) → ℝ) = fun y => 𝔈 n (ψ y) A :=
    fun A => funext (hχ A)
  have hsm : ∀ (a : ℝ) (φ : 𝓓(Ω, ℝ)) y, (a • φ) y = a * φ y := fun _ _ _ => rfl
  have hd : ∀ A v, fderiv ℝ (fun y => 𝔈 n (ψ y) A) x v = fderiv ℝ (fun y => 𝔈 n (ψ y)) x v A :=
    fun A v => by
      have := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Finset (Fin n) => ℝ) A).hasFDerivAt.comp
        x (hψ x).hasFDerivAt).fderiv
      exact congrArg (fun T => T v) this
  simp only [ckRightDiracFamily, testFunction_finsetSum_apply, hsm, lineDerivCLM_apply_eq, hfun,
    hd, coords_ckPointRightDirac_eq_sum, Finset.sum_apply, cliffordCoordMulRight_apply_coord]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun i _ => ?_
  ring

theorem ckRightDiracFamily_iterate_apply_of_coords (j : ℕ) :
    ∀ {ψ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n},
      ContDiff ℝ ∞ (fun y => 𝔈 n (ψ y)) → ∀ (χ : Finset (Fin n) → 𝓓(Ω, ℝ)),
      (∀ A x, χ A x = 𝔈 n (ψ x) A) → ∀ C x,
      (ckRightDiracFamily Ω)^[j] χ C x = 𝔈 n ((ckPointRightDirac^[j] ψ) x) C := by
  induction j with
  | zero => intro ψ _ χ hχ C x; exact hχ C x
  | succ j ih =>
    intro ψ hψ χ hχ C x
    have hψ' : ContDiff ℝ ∞ (fun y => 𝔈 n (ckPointRightDirac ψ y)) :=
      contDiff_infty.2 fun m => contDiffOn_univ.1 (contDiffOn_ckPointRightDirac (m := m)
        isOpen_univ (hψ.of_le (by exact_mod_cast le_top)).contDiffOn)
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    exact ih hψ' _ (ckRightDiracFamily_apply_of_coords (hψ.differentiable (by simp)) χ hχ) C x

/-- `∑_A e_A ⟨g, θ_A⟩ = ∫ θ g` for a family `θ` of test functions. -/
theorem sum_mulLeft_ckOfFunOn {g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hg : LocallyIntegrableOn (fun x => 𝔈 n (g x)) Ω) (θ : Finset (Fin n) → 𝓓(Ω, ℝ)) :
    ∑ A, cliffordCoordMulLeft (𝔢 n A) (ckOfFunOn Ω g (θ A)) =
      ∫ x, cliffordMulCoord n (fun A => θ A x) (𝔈 n (g x)) := by
  have hint : ∀ A, Integrable (fun x => θ A x • 𝔈 n (g x)) := fun A => (θ A).integrable_smul hg
  have hof : ∀ A, ckOfFunOn Ω g (θ A) = ∫ x, θ A x • 𝔈 n (g x) := fun A =>
    Distribution.ofFun_apply hg
  simp only [hof]
  rw [Finset.sum_congr rfl fun A _ => ((cliffordCoordMulLeft (𝔢 n A)).integral_comp_comm
      (hint A)).symm,
    ← integral_finsetSum _ fun A _ => (cliffordCoordMulLeft (𝔢 n A)).integrable_comp (hint A)]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [map_smul]
  exact sum_smul_cliffordCoordMulLeft_eq_cliffordMulCoord _ _

/-- **A distributional solution in `L₁^{loc}` satisfies the weak identity for smooth tests.** -/
theorem integral_ckPointRightDirac_iterate_mul_of_ckDiracOn (k : ℕ)
    {u f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hu : LocallyIntegrableOn (fun x => 𝔈 n (u x)) Ω)
    (hf : LocallyIntegrableOn (fun x => 𝔈 n (f x)) Ω)
    (hU : (ckDiracOn Ω)^[k + 1] (ckOfFunOn Ω u) = ckOfFunOn Ω f)
    {ψ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hψ : ContDiff ℝ ∞ (fun y => 𝔈 n (ψ y))) (hψc : HasCompactSupport ψ) (hψΩ : tsupport ψ ⊆ Ω) :
    ∫ x, 𝔈 n ((ckPointRightDirac^[k + 1] ψ) x * u x) =
      (-1 : ℝ) ^ (k + 1) • ∫ x, 𝔈 n (ψ x * f x) := by
  set χ := ckCoordTest hψ hψc hψΩ with hχdef
  have h1 := sum_mulLeft_ckDiracOn_iterate Ω (k + 1) (ckOfFunOn Ω u) χ
  rw [hU, sum_mulLeft_ckOfFunOn hf, sum_mulLeft_ckOfFunOn hu] at h1
  have hχ' : ∀ A x, χ A x = 𝔈 n (ψ x) A := fun A x => by rw [hχdef, ckCoordTest_apply]
  have hχ : ∀ x, (fun A => χ A x) = 𝔈 n (ψ x) := fun x => funext fun A => hχ' A x
  have e1 : ∀ x, cliffordMulCoord n (fun A => χ A x) (𝔈 n (f x)) = 𝔈 n (ψ x * f x) := fun x => by
    rw [← cliffordMulCoord_apply, hχ]
  have e2 : ∀ x, cliffordMulCoord n (fun A => (ckRightDiracFamily Ω)^[k + 1] χ A x) (𝔈 n (u x)) =
      𝔈 n ((ckPointRightDirac^[k + 1] ψ) x * u x) := fun x => by
    rw [← cliffordMulCoord_apply, show (fun A => (ckRightDiracFamily Ω)^[k + 1] χ A x) =
      𝔈 n ((ckPointRightDirac^[k + 1] ψ) x) from funext fun A =>
        ckRightDiracFamily_iterate_apply_of_coords (k + 1) hψ χ hχ' A x]
  simp_rw [e1, e2] at h1
  rw [h1, smul_smul, ← mul_pow]
  norm_num

/-- **[BP82, Theorem 3.6, proof] — the bridge**: a locally integrable `u` whose distribution solves
`D^{k+1}u = f` in `𝓓'(Ω; A)` is a weak solution (tested against `C^{k+1}` functions, by
mollification). -/
theorem isCKWeakSolution_of_ckDiracOn (k : ℕ)
    {u f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hu : LocallyIntegrableOn (fun x => 𝔈 n (u x)) Ω)
    (hf : LocallyIntegrableOn (fun x => 𝔈 n (f x)) Ω)
    (hU : (ckDiracOn Ω)^[k + 1] (ckOfFunOn Ω u) = ckOfFunOn Ω f) :
    IsCKWeakSolution k Ω u f := by
  intro ψ hψ hψc hψΩ
  obtain ⟨δ, hδ, hδΩ⟩ := hψc.exists_cthickening_subset_open Ω.isOpen hψΩ
  set K := Metric.cthickening δ (tsupport ψ)
  have hKc : IsCompact K := hψc.cthickening
  have hKm : MeasurableSet K := Metric.isClosed_cthickening.measurableSet
  let ρ : ℕ → ContDiffBump (0 : EuclideanPoint (n + 1)) := fun j =>
    ⟨δ / (2 * (j + 1)), δ / (j + 1), by positivity, by
      rw [div_lt_div_iff_of_pos_left hδ (by positivity) (by positivity)]; linarith⟩
  have hρ : Tendsto (fun j => (ρ j).rOut) atTop (𝓝 0) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul δ
    rw [mul_zero] at h
    refine h.congr fun j => ?_
    show δ * (1 / ((j : ℝ) + 1)) = δ / (j + 1)
    ring
  have hρδ : ∀ j, (ρ j).rOut ≤ δ := fun j => by
    show δ / (j + 1) ≤ δ
    exact div_le_self hδ.le (by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)])
  set Ψ := fun y => 𝔈 n (ψ y)
  have hΨc : HasCompactSupport Ψ := hψc.comp_left (map_zero _)
  set a := fun y => 𝔈 n ((ckPointRightDirac^[k + 1] ψ) y)
  have ha : Continuous a := continuousOn_univ.1 (contDiffOn_ckPointRightDirac_iterate (m := 0)
    (k + 1) isOpen_univ (by simpa using hψ.contDiffOn)).continuousOn
  have hasupp : tsupport a ⊆ tsupport ψ :=
    (tsupport_comp_subset (map_zero (𝔈 n)) _).trans (tsupport_ckPointRightDirac_iterate_subset _ ψ)
  have hac : HasCompactSupport a := hψc.of_isClosed_subset (isClosed_tsupport _) hasupp
  -- the mollified tests
  have hρi : ∀ j, LocallyIntegrable ((ρ j).normed volume) := fun j =>
    (ρ j).integrable_normed.locallyIntegrable
  have hψj : ∀ j, ContDiff ℝ ∞ (fun y => 𝔈 n (ckMollify ((ρ j).normed volume) ψ y)) := fun j => by
    simp_rw [coords_ckMollify]
    exact (ρ j).hasCompactSupport_normed.contDiff_convolution_left _ (ρ j).contDiff_normed
      (hψ.continuous.locallyIntegrable)
  have hψjs : ∀ j, tsupport (ckMollify ((ρ j).normed volume) ψ) ⊆ K := fun j => by
    refine closure_minimal (fun x hx => ?_) Metric.isClosed_cthickening
    have hx' : x ∈ Function.support
        ((ρ j).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Ψ) := by
      rw [Function.mem_support] at hx ⊢
      rwa [← coords_ckMollify, ne_eq, LinearEquiv.map_eq_zero_iff]
    obtain ⟨t, ht, y, hy, rfl⟩ := support_convolution_subset _ hx'
    rw [(ρ j).support_normed_eq, mem_ball_zero_iff] at ht
    refine Metric.mem_cthickening_of_dist_le _ y δ _
      ((tsupport_comp_subset (map_zero (𝔈 n)) ψ) (subset_tsupport _ hy)) ?_
    rw [dist_eq_norm, add_sub_cancel_right]
    exact ht.le.trans (hρδ j)
  have hid : ∀ j, ∫ x, cliffordMulCoord n
      (((ρ j).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] a) x) (𝔈 n (u x)) =
      (-1 : ℝ) ^ (k + 1) • ∫ x, cliffordMulCoord n
        (((ρ j).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Ψ) x) (𝔈 n (f x)) := by
    intro j
    have := integral_ckPointRightDirac_iterate_mul_of_ckDiracOn k hu hf hU (hψj j)
      (hKc.of_isClosed_subset (isClosed_tsupport _) (hψjs j)) ((hψjs j).trans hδΩ)
    rw [ckPointRightDirac_iterate_ckMollify (hρi j) (k + 1) hψ hψc] at this
    simp only [← cliffordMulCoord_apply, coords_ckMollify] at this
    exact this
  have hlimu := tendsto_integral_convolution_bilin ha hac hKm
    (hu.integrableOn_compact_subset hδΩ hKc) (Metric.cthickening_subset_of_subset δ hasupp)
    (cliffordMulCoord n) ρ hρ hρδ
  have hlimf := tendsto_integral_convolution_bilin hψ.continuous hΨc hKm
    (hf.integrableOn_compact_subset hδΩ hKc)
    (Metric.cthickening_subset_of_subset δ (tsupport_comp_subset (map_zero (𝔈 n)) ψ))
    (cliffordMulCoord n) ρ hρ hρδ
  simp_rw [hid] at hlimu
  have := tendsto_nhds_unique hlimu (hlimf.const_smul ((-1 : ℝ) ^ (k + 1)))
  have e : ∀ (g h : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n),
      ∫ x, cliffordMulCoord n (𝔈 n (g x)) (𝔈 n (h x)) = ∫ x, 𝔈 n (g x * h x) := fun g h =>
    integral_congr_ae (.of_forall fun x => cliffordMulCoord_apply _ _)
  rw [e, e] at this
  exact this

end Weak

/-! ## [BP82, Definition 3.2 (i), Theorem 3.6] -/

section Theorem36

variable {Ω : Opens (EuclideanPoint (n + 1))}

/-- **[BP82, Definition 3.2 (i)]**: `U ∈ 𝓓'(Ω; A)` is a distributional solution of
`D^{k+1}u = f` in `Ω` when `D^{k+1}U = f` in `𝓓'(Ω; A)`. -/
def IsCKDistributionalSolution (k : ℕ) (Ω : Opens (EuclideanPoint (n + 1)))
    (U : 𝓓'(Ω, EuclideanCliffordCoordinates n))
    (f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n) : Prop :=
  (ckDiracOn Ω)^[k + 1] U = ckOfFunOn Ω f

/-- **`⟨DʲU, ψ⟩ = (−1)ʲ ⟨U, ψDʲ⟩`** for the left `A`-linear functional. -/
theorem ckLeftForm_ckDiracOn_iterate (j : ℕ) (T : 𝓓'(Ω, EuclideanCliffordCoordinates n))
    (ψ : Finset (Fin n) → 𝓓(Ω, ℝ)) :
    ckLeftForm ((ckDiracOn Ω)^[j] T) (CliffordFamily.mk ψ) =
      (-1 : ℝ) ^ j • ckLeftForm T (CliffordFamily.mk ((ckRightDiracFamily Ω)^[j] ψ)) := by
  apply (𝔈 n).injective
  rw [map_smul, coords_ckLeftForm, coords_ckLeftForm]
  exact sum_mulLeft_ckDiracOn_iterate Ω j T ψ

/-- `⟨f, φ⟩ = ∫ φ f` for `f ∈ L₁^{loc}(Ω; A)`, `φ = ∑_A φ_A e_A`. -/
theorem ckLeftForm_ckOfFunOn_eq_integral {g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hg : LocallyIntegrableOn (fun x => 𝔈 n (g x)) Ω) (ψ : Finset (Fin n) → 𝓓(Ω, ℝ)) :
    ckLeftForm (ckOfFunOn Ω g) (CliffordFamily.mk ψ) =
      (𝔈 n).symm (∫ x, 𝔈 n ((∑ A, ψ A x • 𝔢 n A) * g x)) := by
  apply (𝔈 n).injective
  rw [coords_ckLeftForm, sum_mulLeft_ckOfFunOn hg, LinearEquiv.apply_symm_apply]
  refine integral_congr_ae (.of_forall fun x => ?_)
  show cliffordMulCoord n (fun A => ψ A x) (𝔈 n (g x)) = 𝔈 n ((∑ A, ψ A x • 𝔢 n A) * g x)
  rw [← euclideanCliffordCoordinateEquiv_symm_apply_eq_sum (fun A => ψ A x), ← cliffordMulCoord_apply,
    LinearEquiv.apply_symm_apply]

/-- **[BP82, Definition 3.2 (i)]**: `U` is a distributional solution iff
`⟨D^{k+1}U, φ⟩ = ∫ φ f` for every `φ = ∑_A φ_A e_A ∈ 𝓓(Ω; A)`. -/
theorem isCKDistributionalSolution_iff (k : ℕ) (U : 𝓓'(Ω, EuclideanCliffordCoordinates n))
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : LocallyIntegrableOn (fun x => 𝔈 n (f x)) Ω) :
    IsCKDistributionalSolution k Ω U f ↔ ∀ φ : Finset (Fin n) → 𝓓(Ω, ℝ),
      ckLeftForm ((ckDiracOn Ω)^[k + 1] U) (CliffordFamily.mk φ) =
        (𝔈 n).symm (∫ x, 𝔈 n ((∑ A, φ A x • 𝔢 n A) * f x)) := by
  refine ⟨fun h φ => by
    rw [show (ckDiracOn Ω)^[k + 1] U = ckOfFunOn Ω f from h, ckLeftForm_ckOfFunOn_eq_integral hf],
    fun h => ?_⟩
  refine ckLeftForm_injective (LinearMap.ext fun φ => ?_)
  exact (h fun A => CliffordFamily.comp φ A).trans
    (ckLeftForm_ckOfFunOn_eq_integral hf fun A => CliffordFamily.comp φ A).symm

/-- **[BP82, Theorem 3.6]**, `n ≥ 1`: a distributional solution `U` of `D^{k+1}u = f` in `Ω`,
`f ∈ L₁^{loc}(Ω; A)`, is a function `u ∈ L₁^{loc}(Ω; A)` with `|u|^q ∈ L₁^{loc}(Ω)` for `1 ≤ q`,
`q(n − k) < n + 1`, given a.e. in each `Ω_ε` by the representation, and a weak solution. -/
theorem exists_ckDistSolution (hn : 1 ≤ n) (k : ℕ) (U : 𝓓'(Ω, EuclideanCliffordCoordinates n))
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : LocallyIntegrableOn (fun x => 𝔈 n (f x)) Ω) (hU : IsCKDistributionalSolution k Ω U f) :
    ∃ u : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n,
      LocallyIntegrableOn (fun x => 𝔈 n (u x)) Ω ∧
      (∀ q : ℝ, 1 ≤ q → q * (n - k) < n + 1 → LocallyIntegrableOn (fun x => ‖𝔈 n (u x)‖ ^ q) Ω) ∧
      U = ckOfFunOn Ω u ∧
      (∀ (ε : ℝ) (hε : 0 < ε),
        u =ᵐ[volume.restrict (shrinkOpens Ω ε)] ckDistRepresentation Ω U f k hε) ∧
      IsCKWeakSolution k Ω u f := by
  obtain ⟨hloc, hUu⟩ := ckDistSolution_spec U hf k hU
  have hw : IsCKWeakSolution k Ω (ckDistSolution Ω U f k) f :=
    isCKWeakSolution_of_ckDiracOn k hloc hf (by rw [← hUu]; exact hU)
  exact ⟨ckDistSolution Ω U f k, hloc, fun q hq hqk =>
    locallyIntegrableOn_norm_rpow_of_isCKWeakSolution hn k Ω.isOpen hloc hf hw hq hqk, hUu,
    fun ε hε => ckDistSolution_ae_eq U hf k hε hU, hw⟩

/-- **[BP82, Corollary 3.7]**: a regularity property of the weak solutions passes to the
distributional ones, through the function `u` of Theorem 3.6. -/
theorem exists_contDiffOn_of_isCKDistributionalSolution (hn : 1 ≤ n) (k : ℕ)     {U : 𝓓'(Ω, EuclideanCliffordCoordinates n)} {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : LocallyIntegrableOn (fun x => 𝔈 n (f x)) Ω) (hU : IsCKDistributionalSolution k Ω U f)
    {m : WithTop ℕ∞}
    (hreg : ∀ u, LocallyIntegrableOn (fun x => 𝔈 n (u x)) Ω → IsCKWeakSolution k Ω u f →
      ∃ v : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n,
        ContDiffOn ℝ m (fun x => 𝔈 n (v x)) Ω ∧ u =ᵐ[volume.restrict Ω] v) :
    ∃ u : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n,
      ContDiffOn ℝ m (fun x => 𝔈 n (u x)) Ω ∧ ∀ φ : Finset (Fin n) → 𝓓(Ω, ℝ),
        ckLeftForm U (CliffordFamily.mk φ) = (𝔈 n).symm (∫ x, 𝔈 n ((∑ A, φ A x • 𝔢 n A) * u x)) := by
  obtain ⟨u, hloc, -, hUu, -, hw⟩ := exists_ckDistSolution hn k U hf hU
  obtain ⟨v, hv, hae⟩ := hreg u hloc hw
  have hvloc : LocallyIntegrableOn (fun x => 𝔈 n (v x)) Ω :=
    hv.continuousOn.locallyIntegrableOn Ω.isOpen.measurableSet
  refine ⟨v, hv, fun φ => ?_⟩
  rw [hUu, (ckLeftForm_ofFun_eq_iff hloc hvloc).2 hae, ckLeftForm_ckOfFunOn_eq_integral hvloc]

end Theorem36

end CliffordAnalysis
