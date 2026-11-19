/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.Polymonogenic.PolymonogenicCKConvergence
public import CliffordAnalysis.Polynomial.CliffordL2Module
public import CliffordAnalysis.FunctionTheory.Polymonogenic.PolymonogenicMeanValue

/-!
# The Hilbert modules `ML²_k(Ω; A)`

[DB78, §3.2] for the CK operator `D = ∂₀ + ∑ eᵢ∂ᵢ` on `ℝ^{n+1}` and `A = Cl_{0,n}`, `n ≥ 1`:
`ML²_k(Ω; A)` is the set of left `(k)`-monogenic `f` in `Ω` with `Dʲf ∈ L₂(Ω; A)`, `j < k`
(`IsCKBergman`), with the `A`-valued product `(f, g)_k = ∫_Ω ∑_{j<k} \overline{Dʲf} Dʲg`
(`ckBergmanInner`), whose trace is the real inner product `∫_Ω ∑_{j<k} (Dʲf, Dʲg)₀`
(`ckBergmanReal`), and the norm `‖f‖_k` (`ckBergmanNorm`).  The values of `Dʲf` are read in
`CliffordSelf n`, `A` with the inner product `(a, b)₀` (`Polynomial/CliffordL2Module.lean`).

`ML²_k` is a real vector space closed under right multiplication (`IsCKBergman.add`,
`IsCKBergman.mul_const`); `|f(t)|₀ ≤ C ‖f‖_k` for `B̄(t, r) ⊆ Ω` with `C` depending on `r` and `k`
(`norm_le_ckBergmanNorm`, [DB78, Theorem 3.2]) and uniformly on compact sets
(`exists_norm_le_ckBergmanNorm`, its Corollary); `‖·‖_k`-Cauchy sequences converge
(`exists_tendsto_ckBergmanNorm`, Theorem 3.3); `ML²_i ⊆ ML²_k`, `i ≤ k`, with the same norm, closed
(`IsCKBergman.mono`, `ckBergmanNorm_eq_of_le`, `isCKBergman_of_tendsto`, Proposition 3.1).  The
functions vanishing off `Ω` form `CKBergmanSpace k hn hΩ`, a real Hilbert space and a left
`A`-module through `a · f = f ā` (the construction `FunctionSubspace` of any space closed under
right multiplication, `IsMulConstClosed`, shared with the Szegő, Hardy and eigenfunction spaces,
with its evaluations and reproducing element `FunctionSubspace.exists_reproducing`), on which `(f, g)_k` is a Clifford inner product
(`CKBergmanSpace.isCliffordInner`); the Riesz theorem of `Polynomial/CliffordHilbertModule.lean`
then gives the reproducing kernel (`exists_ckBergmanKernel`, Theorem 3.3), and the kernels at a
countable dense set make the space separable (Theorem 3.4).  The objects of §§3.3.2 and 4, whose
results `Literature/DelangheBrackx1978HilbertModules.lean` states, close the file.

The paper's own statements: `Literature/DelangheBrackx1978HilbertModules.lean`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff
open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv
local notation "ιₙ" => CliffordAlgebra.ι (euclideanQuadraticForm n)

/-! ## Linearity of `D` -/

@[deprecated (since := "2026-11-18")] alias ckMulRightCoord := cliffordCoordMulRight
@[deprecated (since := "2026-11-18")] alias ckMulRightCoord_apply := cliffordCoordMulRight_apply

theorem ckPartial_add {f g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    {x : EuclideanPoint (n + 1)} (hf : DifferentiableAt ℝ (fun y => 𝔈 n (f y)) x)
    (hg : DifferentiableAt ℝ (fun y => 𝔈 n (g y)) x) (j : Fin (n + 1)) :
    ckPartial j (fun y => f y + g y) x = ckPartial j f x + ckPartial j g x := by
  have h : fderiv ℝ (fun y => 𝔈 n (f y) + 𝔈 n (g y)) x =
      fderiv ℝ (fun y => 𝔈 n (f y)) x + fderiv ℝ (fun y => 𝔈 n (g y)) x :=
    fderiv_fun_add hf hg
  simp only [ckPartial, map_add]
  rw [h, add_apply, map_add]

theorem ckPartial_mul_const {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    {x : EuclideanPoint (n + 1)} (hf : DifferentiableAt ℝ (fun y => 𝔈 n (f y)) x)
    (c : EuclideanCliffordAlgebra n) (j : Fin (n + 1)) :
    ckPartial j (fun y => f y * c) x = ckPartial j f x * c := by
  have h : (fun y => 𝔈 n (f y * c)) = fun y => cliffordCoordMulRight c (𝔈 n (f y)) :=
    funext fun y => (cliffordCoordMulRight_apply c (f y)).symm
  simp only [ckPartial, h]
  rw [show fderiv ℝ (fun y => cliffordCoordMulRight c (𝔈 n (f y))) x =
    (cliffordCoordMulRight c).comp (fderiv ℝ (fun y => 𝔈 n (f y)) x) from
    ((cliffordCoordMulRight c).hasFDerivAt.comp x hf.hasFDerivAt).fderiv]
  apply (𝔈 n).injective
  rw [LinearEquiv.apply_symm_apply, ContinuousLinearMap.comp_apply, ← cliffordCoordMulRight_apply,
    LinearEquiv.apply_symm_apply]

theorem ckPointDirac_add {f g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    {x : EuclideanPoint (n + 1)} (hf : DifferentiableAt ℝ (fun y => 𝔈 n (f y)) x)
    (hg : DifferentiableAt ℝ (fun y => 𝔈 n (g y)) x) :
    ckPointDirac (fun y => f y + g y) x = ckPointDirac f x + ckPointDirac g x := by
  simp only [ckPointDirac, ckPartial_add hf hg, mul_add, Finset.sum_add_distrib]
  abel

theorem ckPointDirac_mul_const {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    {x : EuclideanPoint (n + 1)} (hf : DifferentiableAt ℝ (fun y => 𝔈 n (f y)) x)
    (c : EuclideanCliffordAlgebra n) :
    ckPointDirac (fun y => f y * c) x = ckPointDirac f x * c := by
  simp only [ckPointDirac, ckPartial_mul_const hf, add_mul, Finset.sum_mul, mul_assoc]

theorem ckPointDirac_iterate_add_eqOn {W : Set (EuclideanPoint (n + 1))} (hW : IsOpen W)
    {F G : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hF : ContDiffOn ℝ ∞ (fun y => 𝔈 n (F y)) W) (hG : ContDiffOn ℝ ∞ (fun y => 𝔈 n (G y)) W) :
    ∀ j : ℕ, EqOn (ckPointDirac^[j] fun y => F y + G y)
      (fun y => (ckPointDirac^[j] F) y + (ckPointDirac^[j] G) y) W
  | 0 => fun _ _ => rfl
  | j + 1 => fun y hy => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
      ckPointDirac_eq_of_eventuallyEq (Filter.eventuallyEq_of_mem (hW.mem_nhds hy)
        (ckPointDirac_iterate_add_eqOn hW hF hG j))]
    have hd : ∀ H : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n,
        ContDiffOn ℝ ∞ (fun y => 𝔈 n (H y)) W →
        DifferentiableAt ℝ (fun y => 𝔈 n ((ckPointDirac^[j] H) y)) y := fun H hH =>
      ((contDiffOn_ckPointDirac_iterate (m := 1) j hW
        (hH.of_le (by exact_mod_cast le_top))).contDiffAt (hW.mem_nhds hy)).differentiableAt
        one_ne_zero
    exact ckPointDirac_add (hd F hF) (hd G hG)

theorem ckPointDirac_iterate_mul_const_eqOn {W : Set (EuclideanPoint (n + 1))} (hW : IsOpen W)
    {F : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hF : ContDiffOn ℝ ∞ (fun y => 𝔈 n (F y)) W) (c : EuclideanCliffordAlgebra n) :
    ∀ j : ℕ, EqOn (ckPointDirac^[j] fun y => F y * c) (fun y => (ckPointDirac^[j] F) y * c) W
  | 0 => fun _ _ => rfl
  | j + 1 => fun y hy => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      ckPointDirac_eq_of_eventuallyEq (Filter.eventuallyEq_of_mem (hW.mem_nhds hy)
        (ckPointDirac_iterate_mul_const_eqOn hW hF c j))]
    exact ckPointDirac_mul_const (((contDiffOn_ckPointDirac_iterate (m := 1) j hW
      (hF.of_le (by exact_mod_cast le_top))).contDiffAt (hW.mem_nhds hy)).differentiableAt
        one_ne_zero) c

/-! ## `ML²_k(Ω; A)` -/

/-- The coordinates `A ≃ CliffordSelf n`, continuous. -/
def cliffordSelfCoordEquiv (n : ℕ) : EuclideanCliffordCoordinates n ≃L[ℝ] CliffordSelf n :=
  LinearEquiv.toContinuousLinearEquiv (𝔈 n).symm

theorem cliffordSelfCoordEquiv_apply (u : EuclideanCliffordCoordinates n) :
    cliffordSelfCoordEquiv n u = CliffordSelf.ofCl ((𝔈 n).symm u) :=
  rfl

/-- Clifford conjugation on `CliffordSelf n`. -/
def cliffordSelfConj (n : ℕ) : CliffordSelf n →L[ℝ] CliffordSelf n :=
  LinearMap.toContinuousLinearMap (cliffordConj : CliffordSelf n →ₗ[ℝ] CliffordSelf n)

/-- `Dʲf(x)` in `CliffordSelf n`. -/
def ckSelf (f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n) (j : ℕ)
    (x : EuclideanPoint (n + 1)) : CliffordSelf n :=
  CliffordSelf.ofCl ((ckPointDirac^[j] f) x)

theorem ckSelf_eq (f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n) (j : ℕ)
    (x : EuclideanPoint (n + 1)) :
    ckSelf f j x = cliffordSelfCoordEquiv n (𝔈 n ((ckPointDirac^[j] f) x)) := by
  rw [cliffordSelfCoordEquiv_apply, LinearEquiv.symm_apply_apply]
  rfl

theorem norm_ckSelf_sq (f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n) (j : ℕ)
    (x : EuclideanPoint (n + 1)) :
    ‖ckSelf f j x‖ ^ 2 = cliffordInnerZero n ((ckPointDirac^[j] f) x) ((ckPointDirac^[j] f) x) := by
  rw [← real_inner_self_eq_norm_sq]
  rfl

variable {k : ℕ} {Ω : Set (EuclideanPoint (n + 1))}

/-- **`ML²_k(Ω; A)`** [DB78, §3.2]: `f` left `(k)`-monogenic in `Ω` with `Dʲf ∈ L₂(Ω; A)`,
`j < k`. -/
def IsCKBergman (k : ℕ) (Ω : Set (EuclideanPoint (n + 1)))
    (f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n) : Prop :=
  ContDiffOn ℝ k (fun y => 𝔈 n (f y)) Ω ∧ EqOn (ckPointDirac^[k] f) 0 Ω ∧
    ∀ j < k, Integrable (fun x => ‖ckSelf f j x‖ ^ 2) (volume.restrict Ω)

/-- **`τ_e (f, g)_k = ∫_Ω ∑_{j<k} (Dʲf, Dʲg)₀`**, the real inner product of `ML²_k(Ω; A)`. -/
def ckBergmanReal (k : ℕ) (Ω : Set (EuclideanPoint (n + 1)))
    (f g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n) : ℝ :=
  ∫ x in Ω, ∑ j ∈ Finset.range k, inner ℝ (ckSelf f j x) (ckSelf g j x)

/-- **`‖f‖_k = (τ_e (f, f)_k)^{1/2}`** [DB78, §3.2]. -/
def ckBergmanNorm (k : ℕ) (Ω : Set (EuclideanPoint (n + 1)))
    (f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n) : ℝ :=
  √(∫ x in Ω, ∑ j ∈ Finset.range k, ‖ckSelf f j x‖ ^ 2)

/-- **`(f, g)_k = ∫_Ω ∑_{j<k} \overline{Dʲf} Dʲg`** [DB78, §3.2]. -/
def ckBergmanInner (k : ℕ) (Ω : Set (EuclideanPoint (n + 1)))
    (f g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n) : EuclideanCliffordAlgebra n :=
  (∫ x in Ω, ∑ j ∈ Finset.range k,
    cliffordSelfConjMul (cliffordSelfConj n (ckSelf f j x)) (cliffordSelfConj n (ckSelf g j x)) :
      CliffordSelf n).toCl

theorem IsCKBergman.contDiffOn (hn : 1 ≤ n) (hΩ : IsOpen Ω)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} (hf : IsCKBergman k Ω f) :
    ContDiffOn ℝ ∞ (fun y => 𝔈 n (f y)) Ω :=
  contDiffOn_of_ckPointDirac_iterate_eqOn_zero hn hΩ hf.1 hf.2.1

theorem IsCKBergman.continuousOn (hn : 1 ≤ n) (hΩ : IsOpen Ω)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} (hf : IsCKBergman k Ω f) (j : ℕ) :
    ContinuousOn (ckSelf f j) Ω := by
  have h := (contDiffOn_ckPointDirac_iterate (m := 0) j hΩ
    ((hf.contDiffOn hn hΩ).of_le (by exact_mod_cast le_top))).continuousOn
  exact ((cliffordSelfCoordEquiv n).continuous.comp_continuousOn h).congr fun x _ =>
    ckSelf_eq f j x

theorem IsCKBergman.aestronglyMeasurable (hn : 1 ≤ n) (hΩ : IsOpen Ω)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} (hf : IsCKBergman k Ω f) (j : ℕ) :
    AEStronglyMeasurable (ckSelf f j) (volume.restrict Ω) :=
  (hf.continuousOn hn hΩ j).aestronglyMeasurable hΩ.measurableSet

theorem IsCKBergman.integrable_sum_sq {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : IsCKBergman k Ω f) :
    Integrable (fun x => ∑ j ∈ Finset.range k, ‖ckSelf f j x‖ ^ 2) (volume.restrict Ω) :=
  integrable_finsetSum _ fun j hj => hf.2.2 j (Finset.mem_range.1 hj)

theorem IsCKBergman.integrable_inner (hn : 1 ≤ n) (hΩ : IsOpen Ω)
    {f g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} (hf : IsCKBergman k Ω f)
    (hg : IsCKBergman k Ω g) {j : ℕ} (hj : j < k) :
    Integrable (fun x => inner ℝ (ckSelf f j x) (ckSelf g j x)) (volume.restrict Ω) := by
  refine (((hf.2.2 j hj).add (hg.2.2 j hj)).div_const 2).mono'
    (((hf.continuousOn hn hΩ j).inner (hg.continuousOn hn hΩ j)).aestronglyMeasurable
      hΩ.measurableSet) (.of_forall fun x => ?_)
  show ‖inner ℝ (ckSelf f j x) (ckSelf g j x)‖ ≤
    (‖ckSelf f j x‖ ^ 2 + ‖ckSelf g j x‖ ^ 2) / 2
  rw [Real.norm_eq_abs]
  refine (abs_real_inner_le_norm _ _).trans ?_
  nlinarith [sq_nonneg (‖ckSelf f j x‖ - ‖ckSelf g j x‖)]

theorem IsCKBergman.integrable_conjMul (hn : 1 ≤ n) (hΩ : IsOpen Ω)
    {f g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} (hf : IsCKBergman k Ω f)
    (hg : IsCKBergman k Ω g) {j : ℕ} (hj : j < k) :
    Integrable (fun x => cliffordSelfConjMul (cliffordSelfConj n (ckSelf f j x))
      (cliffordSelfConj n (ckSelf g j x))) (volume.restrict Ω) := by
  have hnc : ∀ a : CliffordSelf n, ‖cliffordSelfConj n a‖ = ‖a‖ := fun a => by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, inner_cliffordSelf, inner_cliffordSelf]
    exact cliffordInnerZero_cliffordConj _ _
  refine (((hf.2.2 j hj).add (hg.2.2 j hj)).div_const 2).mono'
    ((cliffordSelfConjMul.continuous₂.comp_continuousOn
      (((cliffordSelfConj n).continuous.comp_continuousOn (hf.continuousOn hn hΩ j)).prodMk
        ((cliffordSelfConj n).continuous.comp_continuousOn (hg.continuousOn hn hΩ j)))).aestronglyMeasurable
      hΩ.measurableSet) (.of_forall fun x => ?_)
  show ‖cliffordSelfConjMul (cliffordSelfConj n (ckSelf f j x)) (cliffordSelfConj n (ckSelf g j x))‖ ≤
    (‖ckSelf f j x‖ ^ 2 + ‖ckSelf g j x‖ ^ 2) / 2
  refine (norm_cliffordSelfConjMul_le _ _).trans ?_
  rw [hnc, hnc]
  nlinarith [sq_nonneg (‖ckSelf f j x‖ - ‖ckSelf g j x‖)]

/-- **The trace of `(f, g)_k` is the real inner product**: `τ_e (f, g)_k = ∫ ∑ (Dʲf, Dʲg)₀`. -/
theorem cliffordTrace_ckBergmanInner (hn : 1 ≤ n) (hΩ : IsOpen Ω)
    {f g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} (hf : IsCKBergman k Ω f)
    (hg : IsCKBergman k Ω g) :
    cliffordTrace n (ckBergmanInner k Ω f g) = ckBergmanReal k Ω f g := by
  have hint := integrable_finsetSum (Finset.range k) fun j hj =>
    hf.integrable_conjMul hn hΩ hg (Finset.mem_range.1 hj)
  have h1 : cliffordTrace n (ckBergmanInner k Ω f g) = cliffordSelfTrace (∫ x in Ω,
      ∑ j ∈ Finset.range k, cliffordSelfConjMul (cliffordSelfConj n (ckSelf f j x))
        (cliffordSelfConj n (ckSelf g j x))) := rfl
  rw [h1, ← cliffordSelfTrace.integral_comp_comm hint]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  show cliffordTrace n (cliffordConj ((ckPointDirac^[j] f) x) *
    cliffordConj (cliffordConj ((ckPointDirac^[j] g) x))) =
      cliffordInnerZero n ((ckPointDirac^[j] f) x) ((ckPointDirac^[j] g) x)
  rw [cliffordConj_cliffordConj, cliffordTrace_mul_eq_cliffordInnerZero, cliffordConj_cliffordConj,
    cliffordInnerZero_comm]

/-! ## Closure and the real inner product -/

theorem ckSelf_add_eqOn (hn : 1 ≤ n) (hΩ : IsOpen Ω)
    {f g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} (hf : IsCKBergman k Ω f)
    (hg : IsCKBergman k Ω g) (j : ℕ) :
    EqOn (ckSelf (fun x => f x + g x) j) (fun x => ckSelf f j x + ckSelf g j x) Ω := fun x hx => by
  simp only [ckSelf, ckPointDirac_iterate_add_eqOn hΩ (hf.contDiffOn hn hΩ) (hg.contDiffOn hn hΩ) j hx]
  rfl

theorem ckSelf_mul_const_eqOn (hn : 1 ≤ n) (hΩ : IsOpen Ω)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} (hf : IsCKBergman k Ω f)
    (c : EuclideanCliffordAlgebra n) (j : ℕ) :
    EqOn (ckSelf (fun x => f x * c) j) (fun x => CliffordSelf.ofCl ((ckPointDirac^[j] f) x * c)) Ω :=
  fun x hx => by
    simp only [ckSelf, ckPointDirac_iterate_mul_const_eqOn hΩ (hf.contDiffOn hn hΩ) c j hx]

theorem isCKBergman_zero : IsCKBergman k Ω (fun _ => (0 : EuclideanCliffordAlgebra n)) := by
  have h0 : ∀ j, ckPointDirac^[j] (fun _ : EuclideanPoint (n + 1) => (0 : EuclideanCliffordAlgebra n))
      = fun _ => 0 := fun j => Function.iterate_fixed (by
    funext x
    simp [ckPointDirac, ckPartial]) j
  refine ⟨by simpa using contDiffOn_const, fun _ _ => by rw [h0]; rfl, fun j _ => ?_⟩
  simp only [ckSelf, h0]
  exact (integrable_zero _ _ _).congr (.of_forall fun x => by
    show (0 : ℝ) = ‖(0 : CliffordSelf n)‖ ^ 2
    simp)

theorem IsCKBergman.add (hn : 1 ≤ n) (hΩ : IsOpen Ω)
    {f g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} (hf : IsCKBergman k Ω f)
    (hg : IsCKBergman k Ω g) : IsCKBergman k Ω (fun x => f x + g x) := by
  have hadd := ckPointDirac_iterate_add_eqOn hΩ (hf.contDiffOn hn hΩ) (hg.contDiffOn hn hΩ)
  have hs : ContDiffOn ℝ ∞ (fun y => 𝔈 n (f y + g y)) Ω := by
    simpa only [map_add] using (hf.contDiffOn hn hΩ).add (hg.contDiffOn hn hΩ)
  refine ⟨hs.of_le (by exact_mod_cast le_top), fun x hx => by
    rw [hadd k hx]; simp [hf.2.1 hx, hg.2.1 hx], fun j hj => ?_⟩
  have hm : AEStronglyMeasurable (ckSelf (fun x => f x + g x) j) (volume.restrict Ω) := by
    have h := (contDiffOn_ckPointDirac_iterate (m := 0) j hΩ
      (hs.of_le (by exact_mod_cast le_top))).continuousOn
    exact (((cliffordSelfCoordEquiv n).continuous.comp_continuousOn h).congr fun x _ =>
      ckSelf_eq _ j x).aestronglyMeasurable hΩ.measurableSet
  refine (((hf.2.2 j hj).add (hg.2.2 j hj)).const_mul 2).mono' (hm.norm.pow 2)
    ((ae_restrict_mem hΩ.measurableSet).mono fun x hx => ?_)
  show ‖‖ckSelf (fun x => f x + g x) j x‖ ^ 2‖ ≤ 2 * (‖ckSelf f j x‖ ^ 2 + ‖ckSelf g j x‖ ^ 2)
  rw [ckSelf_add_eqOn hn hΩ hf hg j hx, Real.norm_of_nonneg (by positivity)]
  nlinarith [norm_add_le (ckSelf f j x) (ckSelf g j x), norm_nonneg (ckSelf f j x),
    norm_nonneg (ckSelf g j x), norm_nonneg (ckSelf f j x + ckSelf g j x),
    sq_nonneg (‖ckSelf f j x‖ - ‖ckSelf g j x‖)]

theorem IsCKBergman.mul_const (hn : 1 ≤ n) (hΩ : IsOpen Ω)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} (hf : IsCKBergman k Ω f)
    (c : EuclideanCliffordAlgebra n) : IsCKBergman k Ω (fun x => f x * c) := by
  have hmul := ckPointDirac_iterate_mul_const_eqOn hΩ (hf.contDiffOn hn hΩ) c
  have hs : ContDiffOn ℝ ∞ (fun y => 𝔈 n (f y * c)) Ω := by
    have h := (cliffordCoordMulRight c).contDiff.comp_contDiffOn (hf.contDiffOn hn hΩ)
    exact h.congr fun y _ => (cliffordCoordMulRight_apply c (f y)).symm
  refine ⟨hs.of_le (by exact_mod_cast le_top), fun x hx => by
    rw [hmul k hx]; simp [hf.2.1 hx], fun j hj => ?_⟩
  have hm : AEStronglyMeasurable (ckSelf (fun x => f x * c) j) (volume.restrict Ω) := by
    have h := (contDiffOn_ckPointDirac_iterate (m := 0) j hΩ
      (hs.of_le (by exact_mod_cast le_top))).continuousOn
    exact (((cliffordSelfCoordEquiv n).continuous.comp_continuousOn h).congr fun x _ =>
      ckSelf_eq _ j x).aestronglyMeasurable hΩ.measurableSet
  refine ((hf.2.2 j hj).mul_const (cliffordInnerZero n c c)).mono' (hm.norm.pow 2)
    ((ae_restrict_mem hΩ.measurableSet).mono fun x hx => ?_)
  show ‖‖ckSelf (fun x => f x * c) j x‖ ^ 2‖ ≤ ‖ckSelf f j x‖ ^ 2 * cliffordInnerZero n c c
  rw [Real.norm_of_nonneg (by positivity), ckSelf_mul_const_eqOn hn hΩ hf c j hx,
    ← real_inner_self_eq_norm_sq, inner_cliffordSelf, norm_ckSelf_sq]
  exact cliffordInnerZero_mul_self_le _ _

theorem IsCKBergman.sub (hn : 1 ≤ n) (hΩ : IsOpen Ω)
    {f g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} (hf : IsCKBergman k Ω f)
    (hg : IsCKBergman k Ω g) : IsCKBergman k Ω (fun x => f x - g x) := by
  have h := hf.add hn hΩ (hg.mul_const hn hΩ (-1))
  simp only [mul_neg, mul_one, ← sub_eq_add_neg] at h
  exact h

theorem ckBergmanNorm_sq {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} :
    ckBergmanNorm k Ω f ^ 2 = ∫ x in Ω, ∑ j ∈ Finset.range k, ‖ckSelf f j x‖ ^ 2 :=
  Real.sq_sqrt (integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem ckBergmanNorm_nonneg (f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n) :
    0 ≤ ckBergmanNorm k Ω f :=
  Real.sqrt_nonneg _

theorem ckBergmanReal_self (f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n) :
    ckBergmanReal k Ω f f = ckBergmanNorm k Ω f ^ 2 := by
  rw [ckBergmanNorm_sq, ckBergmanReal]
  simp only [real_inner_self_eq_norm_sq]

/-- `‖f‖_k = 0` forces `f = 0` in `Ω`, `k ≥ 1`. -/
theorem eqOn_zero_of_ckBergmanNorm_eq_zero (hk : 0 < k) (hn : 1 ≤ n) (hΩ : IsOpen Ω)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} (hf : IsCKBergman k Ω f)
    (h : ckBergmanNorm k Ω f = 0) : EqOn f 0 Ω := by
  have h0 : ∫ x in Ω, ∑ j ∈ Finset.range k, ‖ckSelf f j x‖ ^ 2 = 0 := by
    rw [← ckBergmanNorm_sq, h, sq, mul_zero]
  have hae := (integral_eq_zero_iff_of_nonneg (fun x => Finset.sum_nonneg fun j _ =>
    sq_nonneg _) hf.integrable_sum_sq).1 h0
  have h1 : EqOn (ckSelf f 0) 0 Ω := Measure.eqOn_open_of_ae_eq (hae.mono fun x hx => by
      have h2 : ‖ckSelf f 0 x‖ ^ 2 ≤ ∑ j ∈ Finset.range k, ‖ckSelf f j x‖ ^ 2 :=
        Finset.single_le_sum (f := fun j => ‖ckSelf f j x‖ ^ 2) (fun j _ => sq_nonneg _)
          (Finset.mem_range.2 hk)
      have h3 : ‖ckSelf f 0 x‖ ^ 2 ≤ 0 := h2.trans (le_of_eq hx)
      simpa using h3) hΩ (hf.continuousOn hn hΩ 0) continuousOn_const
  exact fun x hx => h1 hx

/-! ## Cauchy–Schwarz and Fatou for real functions -/

/-- `∫ F G ≤ (∫ F²)^{1/2} (∫ G²)^{1/2}` for nonnegative `F`, `G` with `F²`, `G²` integrable. -/
theorem integral_mul_le_sqrt_mul_sqrt {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {F G : α → ℝ} (hF0 : ∀ a, 0 ≤ F a) (hG0 : ∀ a, 0 ≤ G a) (hFm : AEStronglyMeasurable F μ)
    (hGm : AEStronglyMeasurable G μ) (hF2 : Integrable (fun a => F a ^ 2) μ)
    (hG2 : Integrable (fun a => G a ^ 2) μ) :
    ∫ a, F a * G a ∂μ ≤ √(∫ a, F a ^ 2 ∂μ) * √(∫ a, G a ^ 2 ∂μ) := by
  have h2 : ENNReal.ofReal 2 = 2 := by norm_num
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two (.of_forall hF0)
    (.of_forall hG0) (by rw [h2]; exact (memLp_two_iff_integrable_sq hFm).2 hF2)
    (by rw [h2]; exact (memLp_two_iff_integrable_sq hGm).2 hG2)
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
  simpa only [Real.rpow_two, one_div] using h

/-- **Fatou** for nonnegative real functions: a pointwise limit of integrable `G_r ≥ 0` with
`∫ G_r ≤ c` eventually is integrable with `∫ H ≤ c`. -/
theorem integrable_and_integral_le_of_tendsto {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {G : ℕ → α → ℝ} {H : α → ℝ} (hG0 : ∀ r a, 0 ≤ G r a) (hGi : ∀ r, Integrable (G r) μ)
    (hHm : AEStronglyMeasurable H μ) (hlim : ∀ᵐ a ∂μ, Tendsto (fun r => G r a) atTop (𝓝 (H a)))
    {c : ℝ} (hc : ∀ᶠ r in atTop, ∫ a, G r a ∂μ ≤ c) : Integrable H μ ∧ ∫ a, H a ∂μ ≤ c := by
  have hH0 : 0 ≤ᵐ[μ] H := hlim.mono fun a ha => ge_of_tendsto' ha fun r => hG0 r a
  have hc0 : 0 ≤ c := by
    obtain ⟨r, hr⟩ := hc.exists
    exact (integral_nonneg (hG0 r)).trans hr
  have hlint : ∫⁻ a, ENNReal.ofReal (H a) ∂μ ≤ ENNReal.ofReal c := by
    calc ∫⁻ a, ENNReal.ofReal (H a) ∂μ
        = ∫⁻ a, liminf (fun r => ENNReal.ofReal (G r a)) atTop ∂μ :=
          lintegral_congr_ae (hlim.mono fun a ha =>
            ((ENNReal.continuous_ofReal.tendsto _).comp ha).liminf_eq.symm)
      _ ≤ liminf (fun r => ∫⁻ a, ENNReal.ofReal (G r a) ∂μ) atTop :=
          lintegral_liminf_le' fun r => (hGi r).aemeasurable.ennreal_ofReal
      _ ≤ ENNReal.ofReal c := liminf_le_of_frequently_le' (hc.mono fun r hr => by
          rw [← ofReal_integral_eq_lintegral_ofReal (hGi r) (.of_forall (hG0 r))]
          exact ENNReal.ofReal_le_ofReal hr).frequently
  have hint : Integrable H μ :=
    ⟨hHm, (hasFiniteIntegral_iff_ofReal hH0).2 (hlint.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hH0 hHm]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint).trans_eq (ENNReal.toReal_ofReal hc0)

/-! ## [DB78, Theorem 3.2 and Corollary 1] -/

/-- **[DB78, Theorem 3.2]**, with the radius: for a closed ball `B̄(t, r) ⊆ Ω`,
`|f(t)|₀ ≤ C ‖f‖_k` for every `f ∈ ML²_k(Ω; A)`, `C` depending on `r` and `k` only. -/
theorem norm_le_ckBergmanNorm (hk : 0 < k) (hn : 1 ≤ n) (hΩ : IsOpen Ω) {r : ℝ} (hr : 0 < r) :
    ∃ C : ℝ, ∀ {t : EuclideanPoint (n + 1)}, euclideanClosedBall t r ⊆ Ω →
      ∀ {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}, IsCKBergman k Ω f →
        ‖CliffordSelf.ofCl (f t)‖ ≤ C * ckBergmanNorm k Ω f := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  set V : ℝ := (sphereMeasure (n + 1)).real univ * r ^ (n + 1) / (n + 1 : ℕ)
  have hV : 0 < V := by
    have := sphereMeasure_real_univ_pos n.succ_pos
    positivity
  refine ⟨V⁻¹ * √V * ∑ j ∈ Finset.range (m + 1), r ^ j / j.factorial, fun {t} hsub {f} hf => ?_⟩
  have hvol : volume.real (euclideanBall t r) = V := volume_real_euclideanBall n.succ_pos t hr.le
  have hBΩ : euclideanBall t r ⊆ Ω := (euclideanBall_subset_euclideanClosedBall t r).trans hsub
  have hcB : ∀ j, ContinuousOn (ckSelf f j) (euclideanClosedBall t r) := fun j =>
    (hf.continuousOn hn hΩ j).mono hsub
  have hintB : ∀ j, IntegrableOn (fun u => ‖ckSelf f j u‖) (euclideanBall t r) := fun j =>
    ((hcB j).norm.integrableOn_compact (isCompact_euclideanClosedBall t r)).mono_set
      (euclideanBall_subset_euclideanClosedBall t r)
  -- the mean value theorem, in `CliffordSelf n`
  have hmv := ckCoords_eq_volume_inv_smul_sum m hr hΩ hsub hf.1 hf.2.1
  have hmv' : CliffordSelf.ofCl (f t) = V⁻¹ • ∑ j ∈ Finset.range (m + 1), (-1 : ℝ) ^ j •
      ∫ u in euclideanBall t r, ckAxisMonomial j (u - t) • ckSelf f j u := by
    have h := congrArg (cliffordSelfCoordEquiv n) hmv
    rw [cliffordSelfCoordEquiv_apply, LinearEquiv.symm_apply_apply, hvol, map_smul, map_sum] at h
    rw [h]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, ← (cliffordSelfCoordEquiv n).integral_comp_comm]
    congr 2
    funext u
    rw [map_smul, map_smul, cliffordSelfCoordEquiv_apply, LinearEquiv.symm_apply_apply]
    rfl
  -- each term
  have hterm : ∀ j ∈ Finset.range (m + 1),
      ‖(-1 : ℝ) ^ j • ∫ u in euclideanBall t r, ckAxisMonomial j (u - t) • ckSelf f j u‖ ≤
        r ^ j / j.factorial * (√V * ckBergmanNorm (m + 1) Ω f) := by
    intro j hj
    rw [norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    have hbound : ∀ u ∈ euclideanBall t r, ‖ckAxisMonomial j (u - t) • ckSelf f j u‖ ≤
        r ^ j / j.factorial * ‖ckSelf f j u‖ := fun u hu => by
      rw [norm_smul, ckAxisMonomial, Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast]
      have hu0 : |(u - t) 0| ≤ r :=
        (abs_apply_le_euclideanNorm (u - t) 0).trans (le_of_lt hu)
      gcongr
    calc _ ≤ ∫ u in euclideanBall t r, r ^ j / j.factorial * ‖ckSelf f j u‖ :=
          norm_integral_le_of_norm_le ((hintB j).const_mul _)
            ((ae_restrict_mem (measurableSet_euclideanBall t r)).mono hbound)
      _ = r ^ j / j.factorial * ∫ u in euclideanBall t r, ‖ckSelf f j u‖ := integral_const_mul _ _
      _ ≤ r ^ j / j.factorial * (√V * ckBergmanNorm (m + 1) Ω f) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have h2 : Integrable (fun x => ‖ckSelf f j x‖ ^ 2)
              (volume.restrict (euclideanBall t r)) :=
            (hf.2.2 j (Finset.mem_range.1 hj)).mono_measure (Measure.restrict_mono hBΩ le_rfl)
          have hfin : volume (euclideanBall t r) < ⊤ :=
            (measure_mono (euclideanBall_subset_euclideanClosedBall t r)).trans_lt
              (isCompact_euclideanClosedBall t r).measure_lt_top
          have hcs := integral_mul_le_sqrt_mul_sqrt (μ := volume.restrict (euclideanBall t r))
            (F := fun _ => (1 : ℝ)) (G := fun u => ‖ckSelf f j u‖) (fun _ => zero_le_one)
            (fun _ => norm_nonneg _) aestronglyMeasurable_const
            ((hcB j).norm.aestronglyMeasurable (isCompact_euclideanClosedBall t r).measurableSet |>.mono_measure
              (Measure.restrict_mono (euclideanBall_subset_euclideanClosedBall t r) le_rfl))
            (by
              have h1 : IntegrableOn (fun _ => (1 : ℝ)) (euclideanBall t r) volume :=
                integrableOn_const hfin.ne
              simp only [one_pow]
              exact h1) h2
          simp only [one_mul, one_pow, integral_const, smul_eq_mul, mul_one,
            measureReal_restrict_apply_univ, hvol] at hcs
          refine hcs.trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
          rw [ckBergmanNorm]
          refine Real.sqrt_le_sqrt ((setIntegral_mono_set (hf.2.2 j (Finset.mem_range.1 hj))
            (.of_forall fun _ => sq_nonneg _) (.of_forall hBΩ)).trans ?_)
          refine integral_mono (hf.2.2 j (Finset.mem_range.1 hj)) hf.integrable_sum_sq
            fun x => ?_
          exact Finset.single_le_sum (f := fun i => ‖ckSelf f i x‖ ^ 2) (fun i _ => sq_nonneg _) hj
  rw [hmv', norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hV.le)]
  calc V⁻¹ * ‖∑ j ∈ Finset.range (m + 1), (-1 : ℝ) ^ j •
        ∫ u in euclideanBall t r, ckAxisMonomial j (u - t) • ckSelf f j u‖
      ≤ V⁻¹ * ∑ j ∈ Finset.range (m + 1), r ^ j / j.factorial * (√V * ckBergmanNorm (m + 1) Ω f) :=
        mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum hterm))
          (inv_nonneg.2 hV.le)
    _ = _ := by rw [← Finset.sum_mul]; ring

/-- **[DB78, Theorem 3.2, Corollary 1]**: on a compact `K ⊆ Ω`, `sup_K |f|₀ ≤ C ‖f‖_k` for all
`f ∈ ML²_k(Ω; A)`. -/
theorem exists_norm_le_ckBergmanNorm (hk : 0 < k) (hn : 1 ≤ n) (hΩ : IsOpen Ω)
    {K : Set (EuclideanPoint (n + 1))} (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ C : ℝ, ∀ f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n, IsCKBergman k Ω f →
      ∀ t ∈ K, ‖CliffordSelf.ofCl (f t)‖ ≤ C * ckBergmanNorm k Ω f := by
  obtain ⟨δ, hδ, hδK⟩ := hK.exists_cthickening_subset_open hΩ hKΩ
  obtain ⟨C, hC⟩ := norm_le_ckBergmanNorm hk hn hΩ hδ
  refine ⟨C, fun f hf t ht => hC (fun y hy => hδK ?_) hf⟩
  refine Metric.mem_cthickening_of_dist_le y t δ K ht ?_
  rw [dist_eq_norm]
  refine (pi_norm_le_iff_of_nonneg hδ.le).2 fun i => ?_
  rw [Real.norm_eq_abs]
  exact (abs_apply_le_euclideanNorm (y - t) i).trans hy

/-! ## [DB78, Theorem 3.3]: completeness -/

theorem ckSelf_sub_eqOn (hn : 1 ≤ n) (hΩ : IsOpen Ω)
    {f g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} (hf : IsCKBergman k Ω f)
    (hg : IsCKBergman k Ω g) (j : ℕ) :
    EqOn (ckSelf (fun x => f x - g x) j) (fun x => ckSelf f j x - ckSelf g j x) Ω := fun x hx => by
  have h1 := ckSelf_add_eqOn hn hΩ hf (hg.mul_const hn hΩ (-1)) j hx
  have h2 := ckSelf_mul_const_eqOn hn hΩ hg (-1) j hx
  simp only [mul_neg, mul_one, ← sub_eq_add_neg] at h1 h2
  rw [h1, h2]
  show ckSelf f j x + CliffordSelf.ofCl (-(ckPointDirac^[j] g) x) = ckSelf f j x - ckSelf g j x
  rw [sub_eq_add_neg]
  rfl

theorem ckBergmanNorm_sub_sq (hn : 1 ≤ n) (hΩ : IsOpen Ω)
    {f g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} (hf : IsCKBergman k Ω f)
    (hg : IsCKBergman k Ω g) :
    ckBergmanNorm k Ω (fun x => f x - g x) ^ 2 =
      ∫ x in Ω, ∑ j ∈ Finset.range k, ‖ckSelf f j x - ckSelf g j x‖ ^ 2 := by
  rw [ckBergmanNorm_sq]
  exact setIntegral_congr_fun hΩ.measurableSet fun x hx => Finset.sum_congr rfl fun j _ => by
    rw [ckSelf_sub_eqOn hn hΩ hf hg j hx]

/-- **[DB78, Theorem 3.3]**, completeness: a Cauchy sequence of `ML²_k(Ω; A)` converges in
`‖·‖_k` to an element of `ML²_k(Ω; A)`. -/
theorem exists_tendsto_ckBergmanNorm (hk : 0 < k) (hn : 1 ≤ n) (hΩ : IsOpen Ω)
    {F : ℕ → EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} (hF : ∀ i, IsCKBergman k Ω (F i))
    (hC : ∀ ε > 0, ∃ N, ∀ r ≥ N, ∀ s ≥ N, ckBergmanNorm k Ω (fun x => F r x - F s x) < ε) :
    ∃ f, IsCKBergman k Ω f ∧
      Tendsto (fun i => ckBergmanNorm k Ω (fun x => f x - F i x)) atTop (𝓝 0) := by
  -- uniformly Cauchy on compacts, in coordinates
  have hU : ∀ K ⊆ Ω, IsCompact K → UniformCauchySeqOn (fun i y => 𝔈 n (F i y)) atTop K := by
    intro K hKΩ hK
    obtain ⟨C, hCK⟩ := exists_norm_le_ckBergmanNorm hk hn hΩ hK hKΩ
    obtain ⟨L, hL0, hL⟩ : ∃ L : ℝ, 0 ≤ L ∧
        ∀ a : CliffordSelf n, ‖(cliffordSelfCoordEquiv n).symm a‖ ≤ L * ‖a‖ :=
      ⟨_, norm_nonneg _, fun a => ((cliffordSelfCoordEquiv n).symm :
        CliffordSelf n →L[ℝ] EuclideanCliffordCoordinates n).le_opNorm a⟩
    refine Metric.uniformCauchySeqOn_iff.2 fun ε hε => ?_
    have hM : 0 < (|C| + 1) * (L + 1) := mul_pos (by positivity) (by linarith)
    obtain ⟨N, hN⟩ := hC (ε / ((|C| + 1) * (L + 1))) (div_pos hε hM)
    refine ⟨N, fun m hm p hp x hx => ?_⟩
    have h1 := hCK _ ((hF m).sub hn hΩ (hF p)) x hx
    have h2 := hN m hm p hp
    have h3 : 𝔈 n (F m x) - 𝔈 n (F p x) =
        (cliffordSelfCoordEquiv n).symm (CliffordSelf.ofCl (F m x - F p x)) := by
      rw [← map_sub]
      apply (cliffordSelfCoordEquiv n).injective
      rw [ContinuousLinearEquiv.apply_symm_apply, cliffordSelfCoordEquiv_apply,
        LinearEquiv.symm_apply_apply]
    rw [dist_eq_norm, h3]
    calc _ ≤ L * ‖CliffordSelf.ofCl (F m x - F p x)‖ := hL _
      _ ≤ (L + 1) * (|C| * ckBergmanNorm k Ω (fun x => F m x - F p x)) := by
          exact mul_le_mul (by linarith) (h1.trans (mul_le_mul_of_nonneg_right (le_abs_self C)
            (ckBergmanNorm_nonneg _))) (norm_nonneg _) (by linarith)
      _ ≤ (L + 1) * (|C| * (ε / ((|C| + 1) * (L + 1)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2.le (abs_nonneg C))
            (by linarith)
      _ < ε := by
          rw [show (L + 1) * (|C| * (ε / ((|C| + 1) * (L + 1)))) = ε * (|C| / (|C| + 1)) by
            field_simp]
          have : |C| / (|C| + 1) < 1 := by rw [div_lt_one (by positivity)]; linarith
          nlinarith
  obtain ⟨f, hf, hlim⟩ := exists_limit_of_uniformCauchySeqOn_ck hn hΩ
    (fun i => ⟨(hF i).1, (hF i).2.1⟩) hU
  have hfs : ContDiffOn ℝ ∞ (fun y => 𝔈 n (f y)) Ω :=
    contDiffOn_of_ckPointDirac_iterate_eqOn_zero hn hΩ hf.1 hf.2
  have hcf : ∀ j, ContinuousOn (ckSelf f j) Ω := fun j => by
    have h := (contDiffOn_ckPointDirac_iterate (m := 0) j hΩ
      (hfs.of_le (by exact_mod_cast le_top))).continuousOn
    exact ((cliffordSelfCoordEquiv n).continuous.comp_continuousOn h).congr fun x _ =>
      ckSelf_eq f j x
  have hpt : ∀ j, ∀ x ∈ Ω, Tendsto (fun i => ckSelf (F i) j x) atTop (𝓝 (ckSelf f j x)) :=
    fun j x hx => by
      have h := ((cliffordSelfCoordEquiv n).continuous.tendsto _).comp ((hlim j).tendsto_at hx)
      simp only [Function.comp_def] at h
      simp only [ckSelf_eq]
      exact h
  have hfatou : ∀ s, ∀ c : ℝ, (∀ᶠ r in atTop,
      ckBergmanNorm k Ω (fun x => F r x - F s x) ^ 2 ≤ c) →
      Integrable (fun x => ∑ j ∈ Finset.range k, ‖ckSelf f j x - ckSelf (F s) j x‖ ^ 2)
        (volume.restrict Ω) ∧
      ∫ x in Ω, ∑ j ∈ Finset.range k, ‖ckSelf f j x - ckSelf (F s) j x‖ ^ 2 ≤ c := by
    intro s c hc
    refine integrable_and_integral_le_of_tendsto (G := fun r x => ∑ j ∈ Finset.range k,
        ‖ckSelf (F r) j x - ckSelf (F s) j x‖ ^ 2)
      (fun r x => Finset.sum_nonneg fun j _ => sq_nonneg _) (fun r => ?_)
      (Finset.aestronglyMeasurable_fun_sum _ fun j _ =>
        (((hcf j).aestronglyMeasurable hΩ.measurableSet).sub
          ((hF s).aestronglyMeasurable hn hΩ j)).norm.pow 2)
      ((ae_restrict_mem hΩ.measurableSet).mono fun x hx =>
        tendsto_finsetSum _ fun j _ => (((hpt j x hx).sub tendsto_const_nhds).norm.pow 2))
      (hc.mono fun r hr => by rwa [← ckBergmanNorm_sub_sq hn hΩ (hF r) (hF s)])
    exact ((hF r).sub hn hΩ (hF s)).integrable_sum_sq.congr
      ((ae_restrict_mem hΩ.measurableSet).mono fun x hx => Finset.sum_congr rfl fun j _ => by
        rw [ckSelf_sub_eqOn hn hΩ (hF r) (hF s) j hx])
  obtain ⟨N₁, hN₁⟩ := hC 1 one_pos
  have hmem : IsCKBergman k Ω f := by
    refine ⟨hf.1, hf.2, fun j hj => ?_⟩
    obtain ⟨hint, -⟩ := hfatou N₁ 1 (eventually_atTop.2 ⟨N₁, fun r hr => by
      have := hN₁ r hr N₁ le_rfl
      nlinarith [ckBergmanNorm_nonneg (k := k) (Ω := Ω) (fun x => F r x - F N₁ x)]⟩)
    refine ((hint.const_mul 2).add (((hF N₁).2.2 j hj).const_mul 2)).mono'
      (((hcf j).aestronglyMeasurable hΩ.measurableSet).norm.pow 2) (.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have h1 : ‖ckSelf f j x - ckSelf (F N₁) j x‖ ^ 2 ≤
        ∑ i ∈ Finset.range k, ‖ckSelf f i x - ckSelf (F N₁) i x‖ ^ 2 :=
      Finset.single_le_sum (f := fun i => ‖ckSelf f i x - ckSelf (F N₁) i x‖ ^ 2)
        (fun i _ => sq_nonneg _) (Finset.mem_range.2 hj)
    have h2 := norm_le_insert' (ckSelf f j x) (ckSelf (F N₁) j x)
    show ‖ckSelf f j x‖ ^ 2 ≤ 2 * (∑ i ∈ Finset.range k, ‖ckSelf f i x - ckSelf (F N₁) i x‖ ^ 2) +
      2 * ‖ckSelf (F N₁) j x‖ ^ 2
    nlinarith [norm_nonneg (ckSelf f j x - ckSelf (F N₁) j x), norm_nonneg (ckSelf (F N₁) j x),
      norm_nonneg (ckSelf f j x), sq_nonneg (‖ckSelf f j x - ckSelf (F N₁) j x‖ -
        ‖ckSelf (F N₁) j x‖)]
  refine ⟨f, hmem, Metric.tendsto_atTop.2 fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := hC (ε / 2) (by positivity)
  refine ⟨N, fun s hs => ?_⟩
  obtain ⟨-, hle⟩ := hfatou s ((ε / 2) ^ 2) (eventually_atTop.2 ⟨N, fun r hr => by
    have := hN r hr s hs
    nlinarith [ckBergmanNorm_nonneg (k := k) (Ω := Ω) (fun x => F r x - F s x)]⟩)
  rw [← ckBergmanNorm_sub_sq hn hΩ hmem (hF s)] at hle
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (ckBergmanNorm_nonneg _)]
  nlinarith [ckBergmanNorm_nonneg (k := k) (Ω := Ω) (fun x => f x - F s x)]

/-! ## [DB78, Proposition 3.1]: `ML²_i(Ω; A)` a closed submodule of `ML²_k(Ω; A)` -/

theorem ckPointDirac_iterate_eqOn_zero_of_le {i j : ℕ} (hΩ : IsOpen Ω) (hij : i ≤ j)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : EqOn (ckPointDirac^[i] f) 0 Ω) : EqOn (ckPointDirac^[j] f) 0 Ω := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Nat.add_comm i m, Function.iterate_add]
  exact ckPointDirac_iterate_eqOn_zero_of_eqOn_zero hΩ hf m

/-- `ML²_i(Ω; A) ⊆ ML²_k(Ω; A)` for `i ≤ k`. -/
theorem IsCKBergman.mono {i : ℕ} (hn : 1 ≤ n) (hΩ : IsOpen Ω) (hik : i ≤ k)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} (hf : IsCKBergman i Ω f) :
    IsCKBergman k Ω f := by
  refine ⟨(hf.contDiffOn hn hΩ).of_le (by exact_mod_cast le_top),
    ckPointDirac_iterate_eqOn_zero_of_le hΩ hik hf.2.1, fun j hj => ?_⟩
  by_cases hji : j < i
  · exact hf.2.2 j hji
  · have h0 := ckPointDirac_iterate_eqOn_zero_of_le hΩ (not_lt.1 hji) hf.2.1
    exact (integrable_zero _ _ _).congr ((ae_restrict_mem hΩ.measurableSet).mono fun x hx => by
      show (0 : ℝ) = ‖CliffordSelf.ofCl ((ckPointDirac^[j] f) x)‖ ^ 2
      rw [h0 hx]
      exact (by simp : (0 : ℝ) = ‖(0 : CliffordSelf n)‖ ^ 2))

/-- On `ML²_i(Ω; A)`, the norm of `ML²_k(Ω; A)`, `i ≤ k`, is that of `ML²_i(Ω; A)`. -/
theorem ckBergmanNorm_eq_of_le {i : ℕ} (hΩ : IsOpen Ω) (hik : i ≤ k)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} (hf : IsCKBergman i Ω f) :
    ckBergmanNorm k Ω f = ckBergmanNorm i Ω f := by
  unfold ckBergmanNorm
  congr 1
  refine setIntegral_congr_fun hΩ.measurableSet fun x hx => ?_
  rw [← Finset.sum_range_add_sum_Ico _ hik]
  simp only [add_eq_left]
  refine Finset.sum_eq_zero fun j hj => ?_
  have h0 := ckPointDirac_iterate_eqOn_zero_of_le hΩ (Finset.mem_Ico.1 hj).1 hf.2.1 hx
  show ‖CliffordSelf.ofCl ((ckPointDirac^[j] f) x)‖ ^ 2 = 0
  rw [h0]
  simp only [Pi.zero_apply]
  exact (by simp : ‖(0 : CliffordSelf n)‖ ^ 2 = 0)

/-! ## Locality -/

theorem ckPointDirac_iterate_eventuallyEq (j : ℕ)
    {F G : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} {x : EuclideanPoint (n + 1)}
    (h : F =ᶠ[𝓝 x] G) : ckPointDirac^[j] F =ᶠ[𝓝 x] ckPointDirac^[j] G := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    filter_upwards [ih.eventuallyEq_nhds] with y hy
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      ckPointDirac_eq_of_eventuallyEq hy]

theorem ckSelf_eqOn_of_eqOn (hΩ : IsOpen Ω) {F G : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (h : EqOn F G Ω) (j : ℕ) : EqOn (ckSelf F j) (ckSelf G j) Ω := fun x hx => by
  simp only [ckSelf, (ckPointDirac_iterate_eventuallyEq j (Filter.eventually_of_mem
    (hΩ.mem_nhds hx) fun y hy => h hy)).eq_of_nhds]

theorem IsCKBergman.indicator (hΩ : IsOpen Ω)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} (hf : IsCKBergman k Ω f) :
    IsCKBergman k Ω (Ω.indicator f) := by
  have he : EqOn (Ω.indicator f) f Ω := fun y hy => indicator_of_mem hy f
  refine ⟨hf.1.congr fun y hy => by rw [he hy], fun x hx => ?_,
    fun j hj => (hf.2.2 j hj).congr ((ae_restrict_mem hΩ.measurableSet).mono fun x hx => by
      simp only [ckSelf_eqOn_of_eqOn hΩ he j hx])⟩
  rw [(ckPointDirac_iterate_eventuallyEq k (Filter.eventually_of_mem (hΩ.mem_nhds hx)
    fun y hy => he hy)).eq_of_nhds, hf.2.1 hx]

theorem ckBergmanInner_congr_right (hΩ : IsOpen Ω)
    (f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n)
    {g g' : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} (h : EqOn g g' Ω) :
    ckBergmanInner k Ω f g = ckBergmanInner k Ω f g' := by
  unfold ckBergmanInner
  congr 1
  refine setIntegral_congr_fun hΩ.measurableSet fun x hx => Finset.sum_congr rfl fun j _ => ?_
  rw [ckSelf_eqOn_of_eqOn hΩ h j hx]

theorem ckBergmanNorm_congr (hΩ : IsOpen Ω) {g g' : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (h : EqOn g g' Ω) : ckBergmanNorm k Ω g = ckBergmanNorm k Ω g' := by
  unfold ckBergmanNorm
  congr 1
  refine setIntegral_congr_fun hΩ.measurableSet fun x hx => Finset.sum_congr rfl fun j _ => ?_
  rw [ckSelf_eqOn_of_eqOn hΩ h j hx]

/-! ## Function spaces as left `A`-modules -/

/-- A real space of `Cl_{0,m}`-valued functions closed under right multiplication `f ↦ f a`. -/
class IsMulConstClosed {X : Type*} {m : ℕ}
    (S : Submodule ℝ (X → EuclideanCliffordAlgebra m)) : Prop where
  mul_const_mem : ∀ f ∈ S, ∀ a, (fun x => f x * a) ∈ S

namespace FunctionSubspace

open ClassicalAnalysis.FunctionSubspace

variable {X : Type*} {m : ℕ} {S : Submodule ℝ (X → EuclideanCliffordAlgebra m)}
  [IsMulConstClosed S]

/-- **The left `A`-action `a · f = f ā`**: a space closed under right multiplication is a right
`A`-module, read as a left one through the conjugation. -/
instance : SMul (EuclideanCliffordAlgebra m) (FunctionSubspace S) :=
  ⟨fun a f => mk (fun x => f.val x * cliffordConj a)
    (IsMulConstClosed.mul_const_mem _ f.val_mem _)⟩

theorem val_cliffordSmul (a : EuclideanCliffordAlgebra m) (f : FunctionSubspace S) :
    (a • f).val = fun x => f.val x * cliffordConj a :=
  rfl

instance : Module (EuclideanCliffordAlgebra m) (FunctionSubspace S) where
  one_smul f := val_injective (by rw [val_cliffordSmul, cliffordConj_one]; simp)
  mul_smul a b f := val_injective (by
    simp only [val_cliffordSmul, cliffordConj_mul, mul_assoc])
  smul_zero a := val_injective (by
    rw [val_cliffordSmul]; funext x; exact zero_mul _)
  smul_add a f g := val_injective (by
    simp only [val_cliffordSmul, val_add, add_mul])
  add_smul a b f := val_injective (by
    simp only [val_cliffordSmul, val_add, map_add, mul_add])
  zero_smul f := val_injective (by
    simp only [val_cliffordSmul, map_zero, mul_zero]; rfl)

instance : IsScalarTower ℝ (EuclideanCliffordAlgebra m) (FunctionSubspace S) where
  smul_assoc r a f := val_injective (by
    simp only [val_cliffordSmul, val_smul, map_smul]
    funext x
    rw [mul_smul_comm])

/-- `f ↦ \overline{f(t)}`, left `A`-linear for `a · f = f ā`. -/
def evalConj (t : X) :
    FunctionSubspace S →ₗ[EuclideanCliffordAlgebra m] EuclideanCliffordAlgebra m where
  toFun f := cliffordConj (f.val t)
  map_add' f g := by rw [val_add]; exact map_add _ _ _
  map_smul' a f := by
    rw [val_cliffordSmul, RingHom.id_apply, smul_eq_mul]
    show cliffordConj (f.val t * cliffordConj a) = a * cliffordConj (f.val t)
    rw [cliffordConj_mul, cliffordConj_cliffordConj]

variable [InnerProductSpace.Core ℝ (FunctionSubspace S)]

omit [IsMulConstClosed S] in
/-- Evaluation at `t`, bounded by a point bound `|f(t)|₀ ≤ C ‖f‖`. -/
def evalCLM (t : X) (h : ∃ C, ∀ f : FunctionSubspace S, ‖CliffordSelf.ofCl (f.val t)‖ ≤ C * ‖f‖) :
    FunctionSubspace S →L[ℝ] CliffordSelf m :=
  LinearMap.mkContinuousOfExistsBound
    { toFun := fun f => CliffordSelf.ofCl (f.val t)
      map_add' := fun f g => by rw [val_add]; rfl
      map_smul' := fun r f => by rw [val_smul, RingHom.id_apply]; rfl }
    h

omit [IsMulConstClosed S] in
theorem evalCLM_apply (t : X)
    (h : ∃ C, ∀ f : FunctionSubspace S, ‖CliffordSelf.ofCl (f.val t)‖ ≤ C * ‖f‖)
    (f : FunctionSubspace S) : evalCLM t h f = CliffordSelf.ofCl (f.val t) :=
  rfl

theorem continuous_traceFunctional_evalConj (t : X)
    (h : ∃ C, ∀ f : FunctionSubspace S, ‖CliffordSelf.ofCl (f.val t)‖ ≤ C * ‖f‖) :
    Continuous (traceFunctional ∅ (evalConj (S := S) t)) := by
  have e : (traceFunctional ∅ (evalConj (S := S) t) : FunctionSubspace S → ℝ) =
      fun f => cliffordSelfTrace (cliffordSelfConj m (evalCLM t h f)) :=
    funext fun f => by
      rw [traceFunctional_apply, euclideanCliffordMonomial_empty, one_mul]
      rfl
  rw [e]
  exact cliffordSelfTrace.continuous.comp ((cliffordSelfConj m).continuous.comp
    (evalCLM t h).continuous)

/-- **The reproducing element**: for a conjugate-symmetric Clifford inner product `c` and a point
bound at `t`, some `g_t` with `f(t) = c(g_t, f)`. -/
theorem exists_reproducing [CompleteSpace (FunctionSubspace S)]
    {c : FunctionSubspace S → FunctionSubspace S → EuclideanCliffordAlgebra m}
    (hc : IsCliffordInner c) (hs : ∀ f g, c g f = cliffordConj (c f g)) (t : X)
    (h : ∃ C, ∀ f : FunctionSubspace S, ‖CliffordSelf.ofCl (f.val t)‖ ≤ C * ‖f‖) :
    ∃ g : FunctionSubspace S, ∀ f, f.val t = c g f := by
  obtain ⟨g, hg⟩ := exists_eq_cliffordInner hc (evalConj t)
    (continuous_traceFunctional_evalConj t h)
  refine ⟨g, fun f => ?_⟩
  have h := hg f
  rw [hs f g, ← h]
  exact (cliffordConj_cliffordConj _).symm

end FunctionSubspace

/-! ## The type `ML²_k(Ω; A)` -/

/-- The functions of `ML²_k(Ω; A)` vanishing off `Ω`, a real vector space. -/
def ckBergmanSubmodule (k : ℕ) (hn : 1 ≤ n) (hΩ : IsOpen Ω) :
    Submodule ℝ (EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n) where
  carrier := {f | IsCKBergman k Ω f ∧ ∀ x ∉ Ω, f x = 0}
  zero_mem' := ⟨isCKBergman_zero, fun _ _ => rfl⟩
  add_mem' {f g} hf hg := ⟨hf.1.add hn hΩ hg.1, fun x hx => by simp [hf.2 x hx, hg.2 x hx]⟩
  smul_mem' r f hf := by
    have e : r • f = fun x => f x * algebraMap ℝ (EuclideanCliffordAlgebra n) r :=
      funext fun x => by rw [Pi.smul_apply, Algebra.smul_def, Algebra.commutes]
    rw [e]
    exact ⟨hf.1.mul_const hn hΩ _, fun x hx => by simp [hf.2 x hx]⟩

instance (k : ℕ) (hn : 1 ≤ n) (hΩ : IsOpen Ω) : IsMulConstClosed (ckBergmanSubmodule k hn hΩ) :=
  ⟨fun _ hf a => ⟨hf.1.mul_const hn hΩ a, fun x hx => by simp [hf.2 x hx]⟩⟩

/-- **`ML²_k(Ω; A)`** as a type: its functions vanishing off `Ω`, a left `A`-module through
`a · f = f ā` (`FunctionSubspace.val_cliffordSmul`): the paper's right `A`-module read as a left one
through the conjugation. -/
abbrev CKBergmanSpace (k : ℕ) (hn : 1 ≤ n) (hΩ : IsOpen Ω) : Type :=
  FunctionSubspace (ckBergmanSubmodule k hn hΩ)

namespace CKBergmanSpace

variable {hn : 1 ≤ n} {hΩ : IsOpen Ω}

theorem val_mem (f : CKBergmanSpace k hn hΩ) : IsCKBergman k Ω f.val :=
  (FunctionSubspace.val_mem f).1

theorem val_eq_zero (f : CKBergmanSpace k hn hΩ) {x : EuclideanPoint (n + 1)} (hx : x ∉ Ω) :
    f.val x = 0 :=
  (FunctionSubspace.val_mem f).2 x hx

@[deprecated (since := "2026-11-18")] alias val_injective := FunctionSubspace.val_injective
@[deprecated (since := "2026-11-18")] alias val_add := FunctionSubspace.val_add
@[deprecated (since := "2026-11-18")] alias val_sub := FunctionSubspace.val_sub
@[deprecated (since := "2026-11-18")] alias val_cliffordSmul := FunctionSubspace.val_cliffordSmul

theorem val_smul (r : ℝ) (f : CKBergmanSpace k hn hΩ) :
    (r • f).val = fun x => f.val x * algebraMap ℝ (EuclideanCliffordAlgebra n) r :=
  funext fun x => by
    show r • f.val x = _
    rw [Algebra.smul_def, Algebra.commutes]

/-- The element of a function of `ML²_k(Ω; A)` vanishing off `Ω`. -/
def mk (f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n) (hf : IsCKBergman k Ω f)
    (h0 : ∀ x ∉ Ω, f x = 0) : CKBergmanSpace k hn hΩ :=
  FunctionSubspace.mk f ⟨hf, h0⟩

theorem val_mk (f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n) (hf : IsCKBergman k Ω f)
    (h0 : ∀ x ∉ Ω, f x = 0) : (mk (hn := hn) (hΩ := hΩ) f hf h0).val = f :=
  rfl

/-- `τ_e (f, g)_k`, a real inner product. -/
instance instCore [hk : Fact (0 < k)] :
    InnerProductSpace.Core ℝ (CKBergmanSpace k hn hΩ) where
  inner f g := ckBergmanReal k Ω f.val g.val
  conj_inner_symm f g := by
    simp only [starRingEnd_apply, star_trivial, ckBergmanReal]
    exact integral_congr_ae (.of_forall fun x => Finset.sum_congr rfl fun j _ => real_inner_comm _ _)
  re_inner_nonneg f := by
    simp only [RCLike.re_to_real]
    rw [ckBergmanReal_self]
    positivity
  add_left f g h := by
    simp only [ckBergmanReal]
    rw [← integral_add (integrable_finsetSum _ fun j hj =>
        f.val_mem.integrable_inner hn hΩ h.val_mem (Finset.mem_range.1 hj))
      (integrable_finsetSum _ fun j hj =>
        g.val_mem.integrable_inner hn hΩ h.val_mem (Finset.mem_range.1 hj))]
    refine setIntegral_congr_fun hΩ.measurableSet fun x hx => ?_
    simp only [FunctionSubspace.val_add, ckSelf_add_eqOn hn hΩ f.val_mem g.val_mem _ hx,
      inner_add_left, Finset.sum_add_distrib]
  smul_left f g r := by
    simp only [starRingEnd_apply, star_trivial, ckBergmanReal]
    rw [← integral_const_mul]
    refine setIntegral_congr_fun hΩ.measurableSet fun x hx => ?_
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [val_smul, ckSelf_mul_const_eqOn hn hΩ f.val_mem _ j hx]
    have h : CliffordSelf.ofCl ((ckPointDirac^[j] f.val) x *
        algebraMap ℝ (EuclideanCliffordAlgebra n) r) = r • ckSelf f.val j x := by
      show _ = CliffordSelf.ofCl (r • (ckPointDirac^[j] f.val) x)
      rw [Algebra.smul_def, Algebra.commutes]
    simp only [h, inner_smul_left, starRingEnd_apply, star_trivial]
  definite f h := by
    have h1 : ckBergmanNorm k Ω f.val = 0 := by
      have h2 : ckBergmanReal k Ω f.val f.val = 0 := h
      rw [ckBergmanReal_self] at h2
      exact pow_eq_zero_iff two_ne_zero |>.1 h2
    have h3 := eqOn_zero_of_ckBergmanNorm_eq_zero hk.out hn hΩ f.val_mem h1
    refine FunctionSubspace.val_injective (funext fun x => ?_)
    by_cases hx : x ∈ Ω
    · exact h3 hx
    · exact f.val_eq_zero hx

variable [Fact (0 < k)]

theorem inner_eq (f g : CKBergmanSpace k hn hΩ) : inner ℝ f g = ckBergmanReal k Ω f.val g.val :=
  rfl

theorem norm_eq (f : CKBergmanSpace k hn hΩ) : ‖f‖ = ckBergmanNorm k Ω f.val := by
  rw [norm_eq_sqrt_real_inner, inner_eq, ckBergmanReal_self,
    Real.sqrt_sq (ckBergmanNorm_nonneg _)]

theorem ckBergmanNorm_sub_comm (f g : CKBergmanSpace k hn hΩ) :
    ckBergmanNorm k Ω (fun x => f.val x - g.val x) = ckBergmanNorm k Ω (fun x => g.val x - f.val x) := by
  rw [← FunctionSubspace.val_sub, ← FunctionSubspace.val_sub, ← norm_eq, ← norm_eq, norm_sub_rev]

/-- **[DB78, Theorem 3.3]**: `ML²_k(Ω; A)` is complete. -/
instance : CompleteSpace (CKBergmanSpace k hn hΩ) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  obtain ⟨f, hf, hlim⟩ := exists_tendsto_ckBergmanNorm (Fact.out : 0 < k) hn hΩ
    (F := fun i => (u i).val) (fun i => (u i).val_mem) fun ε hε => by
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hu ε hε
      refine ⟨N, fun r hr s hs => ?_⟩
      have := hN r hr s hs
      rwa [dist_eq_norm, norm_eq, FunctionSubspace.val_sub] at this
  set g : CKBergmanSpace k hn hΩ := mk (Ω.indicator f) (hf.indicator hΩ)
    fun x hx => indicator_of_notMem hx f
  refine ⟨g, tendsto_iff_norm_sub_tendsto_zero.2 ?_⟩
  refine hlim.congr fun i => ?_
  have h1 : ckBergmanNorm k Ω (fun x => f x - (u i).val x) =
      ckBergmanNorm k Ω (fun x => g.val x - (u i).val x) :=
    ckBergmanNorm_congr hΩ fun x hx => by simp [g, val_mk, indicator_of_mem hx]
  rw [h1, ckBergmanNorm_sub_comm, norm_eq, FunctionSubspace.val_sub]

/-- **`(f, g)_k`**, `A`-valued, left-linear for `a · f = f ā`. -/
def cliffordInner (f g : CKBergmanSpace k hn hΩ) : EuclideanCliffordAlgebra n :=
  ckBergmanInner k Ω f.val g.val

omit [Fact (0 < k)] in
theorem integrable_sum_conjMul (f g : CKBergmanSpace k hn hΩ) :
    Integrable (fun x => ∑ j ∈ Finset.range k, cliffordSelfConjMul
      (cliffordSelfConj n (ckSelf f.val j x)) (cliffordSelfConj n (ckSelf g.val j x)))
      (volume.restrict Ω) :=
  integrable_finsetSum _ fun _ hj => f.val_mem.integrable_conjMul hn hΩ g.val_mem
    (Finset.mem_range.1 hj)

/-- **`ML²_k(Ω; A)` is a Hilbert `A`-module** [DB78, Definition 1.1, §3.2]. -/
theorem isCliffordInner : IsCliffordInner (cliffordInner (k := k) (hn := hn) (hΩ := hΩ)) where
  add_left f f' g := by
    simp only [cliffordInner, ckBergmanInner]
    have e : (∫ x in Ω, ∑ j ∈ Finset.range k, cliffordSelfConjMul
        (cliffordSelfConj n (ckSelf (f + f').val j x)) (cliffordSelfConj n (ckSelf g.val j x))) =
        (∫ x in Ω, ∑ j ∈ Finset.range k, cliffordSelfConjMul
          (cliffordSelfConj n (ckSelf f.val j x)) (cliffordSelfConj n (ckSelf g.val j x))) +
        ∫ x in Ω, ∑ j ∈ Finset.range k, cliffordSelfConjMul
          (cliffordSelfConj n (ckSelf f'.val j x)) (cliffordSelfConj n (ckSelf g.val j x)) := by
      rw [← integral_add (integrable_sum_conjMul f g) (integrable_sum_conjMul f' g)]
      refine setIntegral_congr_fun hΩ.measurableSet fun x hx => ?_
      simp only [FunctionSubspace.val_add, ckSelf_add_eqOn hn hΩ f.val_mem f'.val_mem _ hx, map_add,
        add_apply, Finset.sum_add_distrib]
    rw [e]
    rfl
  smul_left a f g := by
    simp only [cliffordInner, ckBergmanInner]
    have e : (∫ x in Ω, ∑ j ∈ Finset.range k, cliffordSelfConjMul
        (cliffordSelfConj n (ckSelf (a • f).val j x)) (cliffordSelfConj n (ckSelf g.val j x))) =
        ∫ x in Ω, cliffordSelfLeftMul a (∑ j ∈ Finset.range k, cliffordSelfConjMul
          (cliffordSelfConj n (ckSelf f.val j x)) (cliffordSelfConj n (ckSelf g.val j x))) := by
      refine setIntegral_congr_fun hΩ.measurableSet fun x hx => ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [FunctionSubspace.val_cliffordSmul, ckSelf_mul_const_eqOn hn hΩ f.val_mem _ j hx]
      show CliffordSelf.ofCl (cliffordConj ((ckPointDirac^[j] f.val) x * cliffordConj a) *
        cliffordConj (cliffordConj ((ckPointDirac^[j] g.val) x))) =
        CliffordSelf.ofCl (a * (cliffordConj ((ckPointDirac^[j] f.val) x) *
          cliffordConj (cliffordConj ((ckPointDirac^[j] g.val) x))))
      rw [cliffordConj_mul, cliffordConj_cliffordConj, mul_assoc]
    rw [e, integral_cliffordSelfLeftMul _ a (integrable_sum_conjMul f g)]
    rfl
  trace_eq_inner f g := cliffordTrace_ckBergmanInner hn hΩ f.val_mem g.val_mem

omit [Fact (0 < k)] in
/-- **Conjugate symmetry** `(g, f)_k = \overline{(f, g)_k}`. -/
theorem cliffordInner_comm (f g : CKBergmanSpace k hn hΩ) :
    cliffordInner g f = cliffordConj (cliffordInner f g) := by
  have h1 : cliffordConj (cliffordInner f g) = cliffordSelfConj n (∫ x in Ω, ∑ j ∈ Finset.range k,
      cliffordSelfConjMul (cliffordSelfConj n (ckSelf f.val j x))
        (cliffordSelfConj n (ckSelf g.val j x))) := rfl
  rw [h1, ← (cliffordSelfConj n).integral_comp_comm (integrable_sum_conjMul f g)]
  simp only [cliffordInner, ckBergmanInner]
  congr 1
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  show CliffordSelf.ofCl (cliffordConj ((ckPointDirac^[j] g.val) x) *
      cliffordConj (cliffordConj ((ckPointDirac^[j] f.val) x))) =
    CliffordSelf.ofCl (cliffordConj (cliffordConj ((ckPointDirac^[j] f.val) x) *
      cliffordConj (cliffordConj ((ckPointDirac^[j] g.val) x))))
  rw [cliffordConj_mul, cliffordConj_cliffordConj, cliffordConj_cliffordConj]

end CKBergmanSpace


namespace CKBergmanSpace

variable {hn : 1 ≤ n} {hΩ : IsOpen Ω} [Fact (0 < k)]

/-- **[DB78, Theorem 3.2]**: `|f(t)|₀ ≤ C ‖f‖_k` at `t ∈ Ω`. -/
theorem exists_norm_val_le (t : EuclideanPoint (n + 1)) (ht : t ∈ Ω) :
    ∃ C, ∀ f : CKBergmanSpace k hn hΩ, ‖CliffordSelf.ofCl (f.val t)‖ ≤ C * ‖f‖ := by
  obtain ⟨C, hC⟩ := exists_norm_le_ckBergmanNorm (Fact.out : 0 < k) hn hΩ
    isCompact_singleton (singleton_subset_iff.2 ht)
  exact ⟨C, fun f => by rw [norm_eq]; exact hC f.val f.val_mem t rfl⟩

/-- Evaluation at `t ∈ Ω`, bounded by [DB78, Theorem 3.2]. -/
def evalCLM (t : EuclideanPoint (n + 1)) (ht : t ∈ Ω) :
    CKBergmanSpace k hn hΩ →L[ℝ] CliffordSelf n :=
  FunctionSubspace.evalCLM t (exists_norm_val_le t ht)

theorem evalCLM_apply (t : EuclideanPoint (n + 1)) (ht : t ∈ Ω) (f : CKBergmanSpace k hn hΩ) :
    evalCLM t ht f = CliffordSelf.ofCl (f.val t) :=
  rfl

@[deprecated (since := "2026-11-18")] alias evalConj := FunctionSubspace.evalConj

theorem continuous_traceFunctional_evalConj (t : EuclideanPoint (n + 1)) (ht : t ∈ Ω) :
    Continuous (traceFunctional ∅
      (FunctionSubspace.evalConj (S := ckBergmanSubmodule k hn hΩ) t)) :=
  FunctionSubspace.continuous_traceFunctional_evalConj t (exists_norm_val_le t ht)

/-- **The representer of `T_t`** [DB78, Theorem 1.3]: some `g_t` with `f(t) = (g_t, f)_k`. -/
theorem exists_reproducing (t : EuclideanPoint (n + 1)) (ht : t ∈ Ω) :
    ∃ g : CKBergmanSpace k hn hΩ, ∀ f : CKBergmanSpace k hn hΩ, f.val t = cliffordInner g f :=
  FunctionSubspace.exists_reproducing isCliffordInner cliffordInner_comm t (exists_norm_val_le t ht)

end CKBergmanSpace

/-- **[DB78, Theorem 3.3]**, the reproducing kernel: `ML²_k(Ω; A)` has a reproducing kernel
`K_k(x, t)`: `K_k(·, t) ∈ ML²_k(Ω; A)` and `f(t) = (K_k(x, t), f(x))_k` for all
`f ∈ ML²_k(Ω; A)` and `t ∈ Ω`, `k ≥ 1`, `n ≥ 1`. -/
theorem exists_ckBergmanKernel {k : ℕ} (hk : 0 < k) (hn : 1 ≤ n) {Ω : Set (EuclideanPoint (n + 1))}
    (hΩ : IsOpen Ω) :
    ∃ K : EuclideanPoint (n + 1) → EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n,
      (∀ t ∈ Ω, IsCKBergman k Ω (fun x => K x t)) ∧
      ∀ f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n, IsCKBergman k Ω f → ∀ t ∈ Ω,
        f t = ckBergmanInner k Ω (fun x => K x t) f := by
  have : Fact (0 < k) := ⟨hk⟩
  classical
  choose! g hg using fun t (ht : t ∈ Ω) =>
    CKBergmanSpace.exists_reproducing (k := k) (hn := hn) (hΩ := hΩ) t ht
  refine ⟨fun x t => (g t).val x, fun t _ => (g t).val_mem, fun f hf t ht => ?_⟩
  have h := hg t ht (CKBergmanSpace.mk (hn := hn) (hΩ := hΩ) (Ω.indicator f) (hf.indicator hΩ)
    fun x hx => indicator_of_notMem hx f)
  rw [CKBergmanSpace.val_mk, indicator_of_mem ht] at h
  rw [h]
  exact ckBergmanInner_congr_right hΩ _ fun x hx => by simp [CKBergmanSpace.val_mk, indicator_of_mem hx]


/-- `τ(e_A c) = 0` for every `A` forces `c = 0`. -/
theorem eq_zero_of_forall_cliffordTrace_monomial_mul_eq_zero {c : EuclideanCliffordAlgebra n}
    (h : ∀ s : Finset (Fin n), cliffordTrace n (euclideanCliffordMonomial n s * c) = 0) : c = 0 := by
  refine (euclideanCliffordBasis n).repr.injective (Finsupp.ext fun s => ?_)
  have h1 := h s
  rw [cliffordTrace_euclideanCliffordMonomial_mul] at h1
  simp only [map_zero, Finsupp.coe_zero, Pi.zero_apply]
  have h2 : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
  have h3 : ((-1 : ℝ) ^ (s.card * (s.card + 1) / 2)) ≠ 0 := pow_ne_zero _ (by norm_num)
  rcases mul_eq_zero.1 h1 with h4 | h4
  · exact absurd h4 h2
  · rcases mul_eq_zero.1 h4 with h5 | h5
    · exact absurd h5 h3
    · exact h5

namespace CKBergmanSpace

variable {hn : 1 ≤ n} {hΩ : IsOpen Ω} [Fact (0 < k)]

/-- **[DB78, Theorem 3.4]**: `ML²_k(Ω; A)` is separable: the `e_A K_k(·, y)`, `y` in a countable
dense subset of `Ω`, span a dense subspace, since `(K_k(·, y), f)_k = f(y)`. -/
instance : TopologicalSpace.SeparableSpace (CKBergmanSpace k hn hΩ) := by
  classical
  obtain ⟨D, hDΩ, hDc, hDcl⟩ :=
    (TopologicalSpace.IsSeparable.of_separableSpace Ω).exists_countable_dense_subset
  choose! g hg using fun t (ht : t ∈ Ω) =>
    exists_reproducing (k := k) (hn := hn) (hΩ := hΩ) t ht
  have : Countable D := hDc.to_subtype
  set T : Set (CKBergmanSpace k hn hΩ) :=
    range fun p : Finset (Fin n) × D => euclideanCliffordMonomial n p.1 • g p.2.1
  have hTc : T.Countable := countable_range _
  have hdense : (Submodule.span ℝ T).topologicalClosure = ⊤ := by
    rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
    intro f hf
    rw [Submodule.mem_orthogonal] at hf
    have h0 : ∀ y ∈ D, f.val y = 0 := fun y hy => by
      refine eq_zero_of_forall_cliffordTrace_monomial_mul_eq_zero fun s => ?_
      have h1 := hf _ (Submodule.subset_span ⟨(s, ⟨y, hy⟩), rfl⟩)
      rw [← isCliffordInner.trace_eq_inner, isCliffordInner.smul_left, ← hg y (hDΩ hy)] at h1
      exact h1
    have hcont : ContinuousOn (ckSelf f.val 0) Ω := f.val_mem.continuousOn hn hΩ 0
    have heq : EqOn (ckSelf f.val 0) 0 Ω :=
      Set.EqOn.of_subset_closure (fun y hy => by
        show CliffordSelf.ofCl (f.val y) = 0
        rw [h0 y hy]; rfl) hcont continuousOn_const hDΩ hDcl
    refine FunctionSubspace.val_injective (funext fun x => ?_)
    by_cases hx : x ∈ Ω
    · exact heq hx
    · exact f.val_eq_zero hx
  have hsep := (hTc.isSeparable.span (R := ℝ)).closure
  rw [← Submodule.topologicalClosure_coe, hdense, Submodule.top_coe] at hsep
  exact TopologicalSpace.isSeparable_univ_iff.1 hsep

end CKBergmanSpace


/-- **[DB78, Proposition 3.1]**, closedness: a `‖·‖_k`-limit in `ML²_k(Ω; A)` of functions of
`ML²_i(Ω; A)`, `i < k`, belongs to `ML²_i(Ω; A)`. -/
theorem isCKBergman_of_tendsto {i : ℕ} (hn : 1 ≤ n) (hik : i < k) (hΩ : IsOpen Ω)
    {F : ℕ → EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} (hF : ∀ m, IsCKBergman i Ω (F m))
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} (hf : IsCKBergman k Ω f)
    (hlim : Tendsto (fun m => ckBergmanNorm k Ω (fun x => f x - F m x)) atTop (𝓝 0)) :
    IsCKBergman i Ω f := by
  have hFk : ∀ m, IsCKBergman k Ω (F m) := fun m => (hF m).mono hn hΩ hik.le
  have hle : ∀ m, ∫ x in Ω, ‖ckSelf f i x‖ ^ 2 ≤
      ckBergmanNorm k Ω (fun x => f x - F m x) ^ 2 := fun m => by
    rw [ckBergmanNorm_sub_sq hn hΩ hf (hFk m)]
    refine setIntegral_mono_on (hf.2.2 i hik) ((hf.sub hn hΩ (hFk m)).integrable_sum_sq.congr
      ((ae_restrict_mem hΩ.measurableSet).mono fun x hx => Finset.sum_congr rfl fun j _ => by
        rw [ckSelf_sub_eqOn hn hΩ hf (hFk m) j hx]))
      hΩ.measurableSet fun x hx => ?_
    have h1 := Finset.single_le_sum (f := fun j => ‖ckSelf f j x - ckSelf (F m) j x‖ ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_range.2 hik)
    have h2 : ckSelf (F m) i x = 0 := by
      show CliffordSelf.ofCl ((ckPointDirac^[i] (F m)) x) = 0
      rw [(hF m).2.1 hx]; rfl
    simpa [h2] using h1
  have hzero : ∫ x in Ω, ‖ckSelf f i x‖ ^ 2 = 0 := by
    have h2 := hlim.pow 2
    rw [zero_pow two_ne_zero] at h2
    exact le_antisymm (ge_of_tendsto h2 (Eventually.of_forall hle))
      (integral_nonneg fun _ => sq_nonneg _)
  have hae := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) (hf.2.2 i hik)).1 hzero
  have hDi : EqOn (ckSelf f i) 0 Ω :=
    Measure.eqOn_open_of_ae_eq (hae.mono fun x hx => by simpa using hx) hΩ
      (hf.continuousOn hn hΩ i) continuousOn_const
  refine ⟨(hf.contDiffOn hn hΩ).of_le (by exact_mod_cast le_top), fun x hx => ?_,
    fun j hj => hf.2.2 j (hj.trans hik)⟩
  have := hDi hx
  exact this

/-! ### The objects of [DB78, §§3.3.2, 4]

Their results are stated in `Literature/DelangheBrackx1978HilbertModules.lean`. -/

/-- **`f^{(α)} = ∂^{|α|} f / ∂x₁^{α¹} ⋯ ∂x_m^{α^m}`** [DB78, §3.3.2], no `x₀`. -/
def ckSpatialDeriv (α : Fin n → ℕ) (f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n) :
    EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n :=
  (List.finRange n).foldr (fun i g => (ckPartial i.succ)^[α i] g) f

/-- **`G_i^{(k+1)}(Ω) = {f ∈ ML²_{k+1}(Ω; A) : (Dᵏf)^{(αⱼ)}(t) = e₀δᵢⱼ, j ≤ i}`** [DB78,
Definition 3.1], for an enumeration `e : ℕ ≃ ℕ^m` of the multi-indices. -/
def ckBergmanG (e : ℕ ≃ (Fin n → ℕ)) (k : ℕ) (Ω : Set (EuclideanPoint (n + 1)))
    (t : EuclideanPoint (n + 1)) (i : ℕ) :
    Set (EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n) :=
  {f | IsCKBergman (k + 1) Ω f ∧
    ∀ j ≤ i, ckSpatialDeriv (e j) (ckPointDirac^[k] f) t = if j = i then 1 else 0}

/-- `g` is a family of elements `g_i^{(k+1)}` of minimal norm in `G_i^{(k+1)}(Ω)` [DB78, §3.3.2]. -/
def IsCKBergmanMinimalFamily (e : ℕ ≃ (Fin n → ℕ)) (k : ℕ) (Ω : Set (EuclideanPoint (n + 1)))
    (t : EuclideanPoint (n + 1)) (g : ℕ → EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n) :
    Prop :=
  ∀ i, g i ∈ ckBergmanG e k Ω t i ∧
    IsMinOn (ckBergmanNorm (k + 1) Ω) (ckBergmanG e k Ω t i) (g i)

/-- **`‖f‖_{2,r}² = ∫_{∂B_r} |f|₀² dS`** [DB78, §4], on the sphere of radius `r` about `0`. -/
def ckBallSphereNormSq (f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n) (r : ℝ) : ℝ :=
  ∫ u, r ^ n * ‖CliffordSelf.ofCl (f (r • euclideanSpaceEquiv (n + 1) u))‖ ^ 2
    ∂sphereMeasure (n + 1)

/-- **`(f, g)_{2,r} = ∫_{∂B_r} f̄ g dS`** [DB78, §4], in coordinates. -/
def ckBallSphereInner (f g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n) (r : ℝ) :
    EuclideanCliffordCoordinates n :=
  ∫ u, r ^ n • 𝔈 n (cliffordConj (f (r • euclideanSpaceEquiv (n + 1) u)) *
    g (r • euclideanSpaceEquiv (n + 1) u)) ∂sphereMeasure (n + 1)

/-- **`M₁(B_R; A)`** [DB78, §4]: left monogenic in `B_R = B(0, R)`. -/
def IsCKMonogenicBall (R : ℝ) (f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n) : Prop :=
  ContDiffOn ℝ 1 (fun y => 𝔈 n (f y)) (euclideanBall 0 R) ∧
    EqOn (ckPointDirac f) 0 (euclideanBall 0 R)

/-- **`ML²(∂B_R; A)`** [DB78, Definition 4.1]: the `f ∈ M₁(B_R; A)` with
`lim_{r → R} ∫_{∂B_r} |f|₀² dS < +∞`. -/
def IsCKSzego (R : ℝ) (f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n) : Prop :=
  IsCKMonogenicBall R f ∧ BddAbove (ckBallSphereNormSq f '' Ioo 0 R)

/-- **`‖f‖_{2,R}² = lim_{r → R} ∫_{∂B_r} |f|₀² dS`** [DB78, Definition 4.1], the supremum. -/
def ckSzegoNormSq (R : ℝ) (f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n) : ℝ :=
  sSup (ckBallSphereNormSq f '' Ioo 0 R)

end CliffordAnalysis
