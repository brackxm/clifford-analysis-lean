/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.Polymonogenic.PolymonogenicADistribution
public import CliffordAnalysis.FunctionTheory.CK.CKRegularAtInfinityLimit

/-!
# Functions regular at infinity, through their extensions as `A`-distributions

[DB79, Definitions 3.2 (i) and 3.3, pp. 24–25]: a function `f`, left `(k+1)`-monogenic in an open
`Ω` with compact complement, is regular at infinity with respect to `g_{k+1}`
(`ckPolyFundamentalSolution n k`) iff `g_{k+1} ∗ D^{k+1}T = T` for each left `A`-distribution `T`
in `ℝ^{n+1}` extending `f` (`IsCKRegularAtInfinityADist`), `T` extending `f` when it coincides with
`f` off a compact set containing `∁Ω` (`IsCKExtensionAtInfinity`); `M̃_k(Ω; A)` is the set of these
functions (`ckRegularAtInfinitySet`).

* `ckDistributionalDirac_iterate_ckOfFun`: `D^j` of the distribution of a function of class `C^j`
  is the distribution of its pointwise `D^j`, by integration by parts
  (`ClassicalAnalysis.lineDerivCLM_ofFun`);
* `ckConvLeft_ckFundDist_ckOfFun`: `g_{k+1} ∗ h` is the Newtonian potential of `h` continuous with
  compact support, a continuous function;
* `isCKRegularAtInfinityDist_ckOfFun_iff`: for `g` of class `C^{k+1}` with `D^{k+1}g` of compact
  support, `g` is regular at infinity as an `A`-distribution exactly when `g = g_{k+1} ∗ D^{k+1}g`
  pointwise;
* `isCKRegularAtInfinityADist_iff`: **the two readings of Definition 3.2 (i) agree**: on the
  extensions as `A`-distributions and on the smooth extensions `ψf` (`IsCKRegularAtInfinity`), and
  with the extensions to `ℝ^{n+1}` coinciding with `f` in all of `Ω`, whenever one exists
  (`isCKRegularAtInfinityADist_iff_of_isCKExtensionOn`);
* `ckRegularAtInfinitySet`: `M̃_k(Ω; A)` contains `0` and is closed under sums and right
  multiplication by constants, a right `A`-submodule of `M_k(Ω; A)`
  (`ckRegularAtInfinitySet_rightSubmodule`); closed under locally uniform limits and complete
  ([DB79, Theorem 3.1], `mem_ckRegularAtInfinitySet_of_tendstoLocallyUniformlyOn`,
  `exists_limit_mem_ckRegularAtInfinitySet`); `M̃_k(ℝ^{n+1}; A) = {0}`
  (`ckRegularAtInfinitySet_univ`); the representation of Theorem 4.2 on `M̃_k(∁K; A)`
  (`ckCoords_eq_integral_of_mem_ckRegularAtInfinitySet_compl`);
* the Cauchy transforms `g_{k+1} ∗ μ` and `μ ∗ g_{k+1}` of an `A`-valued measure with compact
  support, as `A`-distributions, are regular at infinity ([DB79, p. 28],
  `isCKRegularAtInfinityDist_ckCauchyTransform`).

The paper's own statements: `Literature/DelangheBrackx1979RegularAtInfinity.lean`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology TopologicalSpace
open scoped Distributions ContDiff Pointwise

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv

/-! ## `D` on functions of class `C^j` -/

theorem ckPointDirac_eq_sum_ckDiracCoeff (g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n)
    (x : EuclideanPoint (n + 1)) :
    ckPointDirac g x = ∑ i, ckDiracCoeff n i * ckPartial i g x := by
  rw [ckPointDirac, Fin.sum_univ_succ]
  simp [ckDiracCoeff]

/-- **`D` of the distribution of a `C¹` function is the distribution of its `D`**. -/
theorem ckDistributionalDirac_ckOfFun {g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hg : ContDiff ℝ 1 (fun y => 𝔈 n (g y))) :
    ckDistributionalDirac n (ckOfFun g) = ckOfFun (ckPointDirac g) := by
  have hd : ∀ i : Fin (n + 1),
      Continuous fun x => fderiv ℝ (fun y => 𝔈 n (g y)) x (standardBasisVector i) := fun i =>
    (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hc : ∀ i, Continuous fun x => 𝔈 n (ckDiracCoeff n i * ckPartial i g x) := fun i => by
    simp_rw [← cliffordCoordMulLeft_apply, coords_ckPartial]
    exact (cliffordCoordMulLeft _).continuous.comp (hd i)
  have hterm : ∀ i, Distribution.mapCLM (cliffordCoordMulLeft (ckDiracCoeff n i))
      (Distribution.lineDerivCLM (standardBasisVector i) (ckOfFun g) : CKDistribution n) =
      Distribution.ofFun (euclideanOpens (n + 1))
        (fun x => 𝔈 n (ckDiracCoeff n i * ckPartial i g x)) volume ⊤ := fun i => by
    rw [ckOfFun, lineDerivCLM_ofFun hg, mapCLM_ofFun_euclidean _ (hd i).locallyIntegrable]
    congr 1
  rw [ckDistributionalDirac_eq_sum]
  simp_rw [hterm]
  rw [← ofFun_finsetSum _ _ fun i => (hc i).locallyIntegrable, ckOfFun]
  congr 1
  funext x
  rw [ckPointDirac_eq_sum_ckDiracCoeff, map_sum]

/-- **`Dʲ` of the distribution of a `Cʲ` function is the distribution of its `Dʲ`**. -/
theorem ckDistributionalDirac_iterate_ckOfFun (j : ℕ)
    {g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hg : ContDiff ℝ j (fun y => 𝔈 n (g y))) :
    (ckDistributionalDirac n)^[j] (ckOfFun g) = ckOfFun (ckPointDirac^[j] g) := by
  induction j generalizing g with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      ckDistributionalDirac_ckOfFun (hg.of_le (by exact_mod_cast Nat.le_add_left 1 j))]
    exact ih (contDiffOn_univ.1 (contDiffOn_ckPointDirac (m := j) isOpen_univ
      (by simpa using hg.contDiffOn)))

/-! ## `g_{k+1} ∗ h` -/

/-- The coordinates of `D^j g` of a `C^{j}` function are continuous. -/
theorem continuous_coords_ckPointDirac_iterate (j : ℕ)
    {g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hg : ContDiff ℝ j (fun y => 𝔈 n (g y))) :
    Continuous fun y => 𝔈 n ((ckPointDirac^[j] g) y) :=
  (contDiffOn_univ.1 (contDiffOn_ckPointDirac_iterate (m := 0) j isOpen_univ
    (by simpa using hg.contDiffOn))).continuous

/-- **`g_{k+1} ∗ h` is the Newtonian potential of `h`** for `h` continuous with compact support. -/
theorem ckConvLeft_ckFundDist_ckOfFun (k : ℕ)
    {h : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hh : Continuous (fun y => 𝔈 n (h y))) (hhc : HasCompactSupport h) :
    ckConvLeft (ckFundDist n k) (ckOfFun h) = ckOfFun (ckNewtonianPotential k h) := by
  rw [(ckConvLeft_ckOfFun (locallyIntegrable_ckPolyFundamentalSolution k)
    (hh.integrable_of_hasCompactSupport (hhc.comp_left (map_zero _))) hhc).2]
  congr 1
  funext x
  apply (𝔈 n).injective
  rw [coords_ckNewtonianPotential]
  have hexp : ∀ a b : EuclideanCliffordAlgebra n, 𝔈 n (a * b) = ∑ A, ∑ B,
      (𝔈 n a A * 𝔈 n b B) • 𝔈 n (euclideanCliffordBasis n A * euclideanCliffordBasis n B) := by
    intro a b
    conv_lhs => rw [← (𝔈 n).symm_apply_apply a, ← (𝔈 n).symm_apply_apply b,
      euclideanCliffordCoordinateEquiv_symm_apply_eq_sum, euclideanCliffordCoordinateEquiv_symm_apply_eq_sum]
    simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm, map_sum, map_smul]
    rw [Finset.sum_comm]
  have hint : ∀ A B, Integrable (fun y => 𝔈 n (ckPolyFundamentalSolution n k (x - y)) A *
      𝔈 n (h y) B) := by
    intro A B
    have hB : Continuous fun y => 𝔈 n (h y) B := (continuous_apply B).comp hh
    have hBc : HasCompactSupport fun y => 𝔈 n (h y) B :=
      hhc.comp_left (g := fun a => 𝔈 n a B) (by simp)
    obtain ⟨C, hC⟩ := hB.bounded_above_of_compact_support hBc
    simpa [smul_eq_mul] using
      ClassicalAnalysis.integrable_kernelConvolution (μ := volume)
        (B := ContinuousLinearMap.mul ℝ ℝ)
        (locallyIntegrable_clm_comp (ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : Finset (Fin n) => ℝ) A) (locallyIntegrable_ckPolyFundamentalSolution k))
        hB.aestronglyMeasurable (C := C) (Eventually.of_forall hC) hBc x
  have hfun : (fun y => 𝔈 n (ckPolyFundamentalSolution n k (x - y) * h y)) = fun y => ∑ A, ∑ B,
      (𝔈 n (ckPolyFundamentalSolution n k (x - y)) A * 𝔈 n (h y) B) •
        𝔈 n (euclideanCliffordBasis n A * euclideanCliffordBasis n B) :=
    funext fun y => hexp _ _
  rw [hfun]
  rw [integral_finsetSum _ fun A _ => integrable_finsetSum _ fun B _ =>
    (hint A B).smul_const _]
  simp only [map_sum, map_smul]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [integral_finsetSum _ fun B _ => (hint A B).smul_const _]
  refine Finset.sum_congr rfl fun B _ => ?_
  rw [integral_smul_const]

/-- The Newtonian potential of `h` continuous with compact support is continuous. -/
theorem continuous_coords_ckNewtonianPotential (k : ℕ)
    {h : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hh : Continuous (fun y => 𝔈 n (h y))) (hhc : HasCompactSupport h) :
    Continuous fun x => 𝔈 n (ckNewtonianPotential k h x) := by
  obtain ⟨C, hC⟩ := hh.bounded_above_of_compact_support (hhc.comp_left (map_zero _))
  rw [coords_ckNewtonianPotential_eq_kernelConvolution]
  exact ClassicalAnalysis.continuous_kernelConvolution (locallyIntegrable_ckPolyFundamentalSolution k)
    hh.aestronglyMeasurable (Eventually.of_forall hC) (hhc.comp_left (map_zero _))

/-- Two continuous functions with the same distribution are equal. -/
theorem eq_of_ckOfFun_eq {f g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : Continuous (fun y => 𝔈 n (f y))) (hg : Continuous (fun y => 𝔈 n (g y)))
    (h : ckOfFun f = ckOfFun g) : f = g := by
  have hae := Distribution.ofFun_injective (hf.locallyIntegrable.locallyIntegrableOn _)
    (hg.locallyIntegrable.locallyIntegrableOn _) h
  rw [Opens.coe_top, Measure.restrict_univ] at hae
  funext x
  exact (𝔈 n).injective (congrFun (hf.ae_eq_iff_eq volume hg |>.1 hae) x)

/-- **A function of class `C^{k+1}` with `D^{k+1}g` of compact support is regular at infinity as an
`A`-distribution iff `g = g_{k+1} ∗ D^{k+1}g` pointwise.** -/
theorem isCKRegularAtInfinityDist_ckOfFun_iff (k : ℕ)
    {g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hg : ContDiff ℝ (k + 1 : ℕ) (fun y => 𝔈 n (g y)))
    (hc : HasCompactSupport (ckPointDirac^[k + 1] g)) :
    IsCKRegularAtInfinityDist k (ckOfFun g) ↔ ∀ x, 𝔈 n (g x) =
      ∫ t, 𝔈 n (ckPolyFundamentalSolution n k (x - t) * ckPointDirac^[k + 1] g t) := by
  have hD := ckDistributionalDirac_iterate_ckOfFun (k + 1) hg
  have hh := continuous_coords_ckPointDirac_iterate (k + 1) hg
  have hcs : IsCompact (Distribution.dsupport (ckOfFun (ckPointDirac^[k + 1] g))) :=
    (hc.comp_left (g := 𝔈 n) (map_zero _)).isCompact.of_isClosed_subset
      Distribution.isClosed_dsupport (dsupport_ofFun_subset volume _)
  rw [IsCKRegularAtInfinityDist, hD, ckConvLeft_ckFundDist_ckOfFun k hh hc]
  simp only [hcs, true_and]
  constructor
  · intro h x
    have he := eq_of_ckOfFun_eq hg.continuous (continuous_coords_ckNewtonianPotential k hh hc) h.symm
    rw [← coords_ckNewtonianPotential]
    exact congrArg (𝔈 n) (congrFun he x)
  · intro h
    congr 1
    funext x
    exact (𝔈 n).injective (by rw [coords_ckNewtonianPotential, h x])

/-! ## Extensions -/

/-- `T` coincides with `f` on the open set `U`: `⟨T, φ⟩ = ∫ φ f` for the test functions supported
in `U`. -/
def IsCKExtensionOn (T : CKDistribution n) (f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n)
    (U : Set (EuclideanPoint (n + 1))) : Prop :=
  ∀ φ : 𝓓(euclideanOpens (n + 1), ℝ), tsupport φ ⊆ U → T φ = ∫ x, φ x • 𝔈 n (f x)

/-- `T`, a left `A`-distribution in `ℝ^{n+1}`, **extends `f`**, given on `Ω`: it coincides with `f`
off a compact set containing `∁Ω`. -/
def IsCKExtensionAtInfinity (T : CKDistribution n)
    (f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n) (Ω : Set (EuclideanPoint (n + 1))) :
    Prop :=
  ∃ K, IsCompact K ∧ Ωᶜ ⊆ K ∧ IsCKExtensionOn T f Kᶜ

/-- **[DB79, Definition 3.2 (i)], p. 24**: `f` is regular at infinity with respect to `g_{k+1}` iff
`g_{k+1} ∗ D^{k+1}T = T` for each left `A`-distribution `T` in `ℝ^{n+1}` extending `f`. -/
def IsCKRegularAtInfinityADist (k : ℕ) (f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n)
    (Ω : Set (EuclideanPoint (n + 1))) : Prop :=
  ∀ T : CKDistribution n, IsCKExtensionAtInfinity T f Ω → IsCKRegularAtInfinityDist k T

/-- Two extensions of `f` coincide off a compact set. -/
theorem IsCKExtensionAtInfinity.isVanishingOn_sub {T S : CKDistribution n}
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} {Ω : Set (EuclideanPoint (n + 1))}
    (hT : IsCKExtensionAtInfinity T f Ω) (hS : IsCKExtensionAtInfinity S f Ω) :
    ∃ K, IsCompact K ∧ Distribution.IsVanishingOn (T - S) Kᶜ := by
  obtain ⟨K₁, hK₁, -, h₁⟩ := hT
  obtain ⟨K₂, hK₂, -, h₂⟩ := hS
  refine ⟨K₁ ∪ K₂, hK₁.union hK₂, fun φ hφ => ?_⟩
  rw [compl_union] at hφ
  change T φ - S φ = 0
  rw [h₁ φ (hφ.trans inter_subset_left), h₂ φ (hφ.trans inter_subset_right), sub_self]

/-- One extension regular at infinity makes all of them regular. -/
theorem IsCKExtensionAtInfinity.isCKRegularAtInfinityADist {k : ℕ} {S : CKDistribution n}
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} {Ω : Set (EuclideanPoint (n + 1))}
    (hS : IsCKExtensionAtInfinity S f Ω) (hreg : IsCKRegularAtInfinityDist k S) :
    IsCKRegularAtInfinityADist k f Ω := fun _ hT => by
  obtain ⟨K, hK, hv⟩ := hS.isVanishingOn_sub hT
  exact hreg.of_isVanishingOn_sub hK hv

/-- A cut-off for the compact `K` inside the open `U`: `ψ` smooth, `0` near `K`, `1` off a compact
subset of `U`. -/
theorem exists_ckCutoff {K U : Set (EuclideanPoint (n + 1))} (hK : IsCompact K) (hU : IsOpen U)
    (hKU : K ⊆ U) :
    ∃ ψ : EuclideanPoint (n + 1) → ℝ, ContDiff ℝ ∞ ψ ∧ tsupport ψ ⊆ Kᶜ ∧
      HasCompactSupport (fun y => 1 - ψ y) ∧ tsupport (fun y => 1 - ψ y) ⊆ U := by
  obtain ⟨χ, hχU, ⟨V, hV, hKV, hχV⟩, -⟩ :=
    exists_testCutoff (Ω := euclideanOpens (n + 1)) hK hU hKU (subset_univ _)
  have h1 : (fun y => 1 - (1 - χ y)) = ⇑χ := funext fun y => by ring
  refine ⟨fun y => 1 - χ y, contDiff_const.sub χ.contDiff, ?_, by rw [h1]; exact χ.hasCompactSupport,
    by rw [h1]; exact hχU⟩
  refine (closure_minimal (fun y hy => ?_) hV.isClosed_compl).trans (compl_subset_compl.2 hKV)
  intro hyV
  exact hy (by simp [hχV y hyV])

/-- A smooth extension `ψf` of `f`, `ψ` vanishing near `∁Ω` and `1` off a compact set, is an
extension of `f` as an `A`-distribution. -/
theorem isCKExtensionAtInfinity_ckOfFun_smul {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    {Ω : Set (EuclideanPoint (n + 1))} {ψ : EuclideanPoint (n + 1) → ℝ}
    (hg : Continuous (fun y => 𝔈 n (ψ y • f y))) (hψΩ : tsupport ψ ⊆ Ω)
    (hψc : HasCompactSupport (fun y => 1 - ψ y)) :
    IsCKExtensionAtInfinity (ckOfFun fun y => ψ y • f y) f Ω := by
  refine ⟨tsupport (fun y => 1 - ψ y), hψc, fun y hy => subset_tsupport _ ?_, fun φ hφ => ?_⟩
  · have : ψ y = 0 := image_eq_zero_of_notMem_tsupport fun h => hy (hψΩ h)
    simp [this]
  · rw [ckOfFun_apply hg.locallyIntegrable]
    refine integral_congr_ae (.of_forall fun x => ?_)
    by_cases hx : x ∈ tsupport φ
    · have h1 : 1 - ψ x = 0 := image_eq_zero_of_notMem_tsupport (f := fun y => 1 - ψ y) (hφ hx)
      have : ψ x = 1 := by linarith
      simp [this]
    · simp [image_eq_zero_of_notMem_tsupport hx]

/-! ## The two readings of Definition 3.2 (i) -/

section Readings

variable {k : ℕ} {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
  {Ω : Set (EuclideanPoint (n + 1))}

/-- For `f` left `(k+1)`-monogenic in `Ω` and a smooth `ψ` vanishing near `∁Ω` and `1` off a compact
set, `ψf` is of class `C^{k+1}` and `D^{k+1}(ψf)` has compact support. -/
theorem contDiff_smul_and_hasCompactSupport (hΩ : IsOpen Ω)
    (hf : ContDiffOn ℝ (k + 1 : ℕ) (fun y => 𝔈 n (f y)) Ω) (hD : EqOn (ckPointDirac^[k + 1] f) 0 Ω)
    {ψ : EuclideanPoint (n + 1) → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψΩ : tsupport ψ ⊆ Ω)
    (hψc : HasCompactSupport (fun y => 1 - ψ y)) :
    ContDiff ℝ (k + 1 : ℕ) (fun y => 𝔈 n (ψ y • f y)) ∧
      HasCompactSupport (ckPointDirac^[k + 1] fun y => ψ y • f y) := by
  have hg : ContDiff ℝ (k + 1 : ℕ) (fun y => 𝔈 n (ψ y • f y)) := by
    simpa only [map_smul] using ClassicalAnalysis.contDiff_smul_of_tsupport_subset hΩ
      (hψ.of_le (by exact_mod_cast le_top)) hψΩ hf
  refine ⟨hg, ?_⟩
  exact HasCompactSupport.intro' (hψc.inter_left (isClosed_tsupport ψ))
    ((isClosed_tsupport ψ).inter (isClosed_tsupport _))
    fun t ht => ckPointDirac_iterate_smul_eq_zero hD hψΩ ht

/-- **The two readings of [DB79, Definition 3.2 (i)] agree**: for `f` left `(k+1)`-monogenic in the
open `Ω` with compact complement, `g_{k+1} ∗ D^{k+1}T = T` for every extension `T` of `f` as an
`A`-distribution iff `ψf = g_{k+1} ∗ D^{k+1}(ψf)` for every smooth extension `ψf`. -/
theorem isCKRegularAtInfinityADist_iff (hΩ : IsOpen Ω) (hΩc : IsCompact Ωᶜ)
    (hf : ContDiffOn ℝ (k + 1 : ℕ) (fun y => 𝔈 n (f y)) Ω) (hD : EqOn (ckPointDirac^[k + 1] f) 0 Ω) :
    IsCKRegularAtInfinityADist k f Ω ↔ IsCKRegularAtInfinity k f Ω := by
  constructor
  · intro h ψ hψ hψΩ hψc
    obtain ⟨hg, hgc⟩ := contDiff_smul_and_hasCompactSupport hΩ hf hD hψ hψΩ hψc
    exact (isCKRegularAtInfinityDist_ckOfFun_iff k hg hgc).1
      (h _ (isCKExtensionAtInfinity_ckOfFun_smul hg.continuous hψΩ hψc))
  · intro h
    obtain ⟨ψ, hψ, hψΩ, hψc, -⟩ := exists_ckCutoff hΩc isOpen_univ (subset_univ _)
    rw [compl_compl] at hψΩ
    obtain ⟨hg, hgc⟩ := contDiff_smul_and_hasCompactSupport hΩ hf hD hψ hψΩ hψc
    exact (isCKExtensionAtInfinity_ckOfFun_smul hg.continuous hψΩ hψc).isCKRegularAtInfinityADist
      ((isCKRegularAtInfinityDist_ckOfFun_iff k hg hgc).2 (h ψ hψ hψΩ hψc))

/-- With the extensions coinciding with `f` in all of `Ω`: when `f` has one such extension `T₀`,
`g_{k+1} ∗ D^{k+1}T = T` for all of them iff `f` is regular at infinity. -/
theorem isCKRegularAtInfinityADist_iff_of_isCKExtensionOn (hΩc : IsCompact Ωᶜ)
    {T₀ : CKDistribution n} (hT₀ : IsCKExtensionOn T₀ f Ω) :
    (∀ T : CKDistribution n, IsCKExtensionOn T f Ω → IsCKRegularAtInfinityDist k T) ↔
      IsCKRegularAtInfinityADist k f Ω := by
  have hext : ∀ T : CKDistribution n, IsCKExtensionOn T f Ω → IsCKExtensionAtInfinity T f Ω :=
    fun T hT => ⟨Ωᶜ, hΩc, subset_rfl, by rwa [compl_compl]⟩
  exact ⟨fun h => (hext T₀ hT₀).isCKRegularAtInfinityADist (h T₀ hT₀),
    fun h T hT => h T (hext T hT)⟩

end Readings

/-! ## `M̃_k(Ω; A)` -/

section Module

variable {k : ℕ} {Ω : Set (EuclideanPoint (n + 1))}

/-- **[DB79, Definition 3.3], p. 25**: `M̃_k(Ω; A)`, the left `(k+1)`-monogenic functions in `Ω`
(of class `C^{k+1}`) which are regular at infinity with respect to `g_{k+1}`. -/
def ckRegularAtInfinitySet (k : ℕ) (Ω : Set (EuclideanPoint (n + 1))) :
    Set (EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n) :=
  {f | ContDiffOn ℝ (k + 1 : ℕ) (fun y => 𝔈 n (f y)) Ω ∧ EqOn (ckPointDirac^[k + 1] f) 0 Ω ∧
    IsCKRegularAtInfinityADist k f Ω}

/-- A sum of `A`-distributions regular at infinity is regular at infinity. -/
theorem IsCKRegularAtInfinityDist.add {T₁ T₂ : CKDistribution n}
    (h₁ : IsCKRegularAtInfinityDist k T₁) (h₂ : IsCKRegularAtInfinityDist k T₂) :
    IsCKRegularAtInfinityDist k (T₁ + T₂) := by
  rw [IsCKRegularAtInfinityDist, iterate_map_add]
  exact ⟨(h₁.1.union h₂.1).of_isClosed_subset Distribution.isClosed_dsupport
    (dsupport_add_subset _ _), by rw [ckConvLeft_add_right h₁.1 h₂.1, h₁.2, h₂.2]⟩

/-- `D` commutes with the right multiplication by a constant. -/
theorem mapCLM_mulRight_ckDistributionalDirac_iterate (c : EuclideanCliffordAlgebra n) (j : ℕ)
    (T : CKDistribution n) :
    Distribution.mapCLM (cliffordCoordMulRight c) ((ckDistributionalDirac n)^[j] T) =
      (ckDistributionalDirac n)^[j] (Distribution.mapCLM (cliffordCoordMulRight c) T) := by
  refine mapCLM_distributionalDiracWith_iterate _ _ (fun i v => ?_) j T
  rw [fin_cons_id_generator, ← ContinuousLinearMap.comp_apply, ← cliffordCoordMulLeft_comp_right]
  rfl

/-- `S ∗ (T c) = (S ∗ T) c`, either factor with compact support. -/
theorem ckConvLeft_mapCLM_mulRight_right (c : EuclideanCliffordAlgebra n) {S T : CKDistribution n}
    (h : CKCompactFactor S T) :
    ckConvLeft S (Distribution.mapCLM (cliffordCoordMulRight c) T) =
      Distribution.mapCLM (cliffordCoordMulRight c) (ckConvLeft S T) := by
  rw [ckConvLeft_eq_sum_mapCLM' (h.imp id fun hT => isCompact_dsupport_mapCLM hT _),
    ckConvLeft_eq_sum_mapCLM' h, map_sum]
  refine Finset.sum_congr rfl fun B _ => ?_
  rw [distConv_mapCLM' _ (h.coord' B), mapCLM_mapCLM, mapCLM_mapCLM,
    cliffordCoordMulLeft_comp_right]

/-- `T c` is regular at infinity with `T`. -/
theorem IsCKRegularAtInfinityDist.mapCLM_mulRight {T : CKDistribution n}
    (h : IsCKRegularAtInfinityDist k T) (c : EuclideanCliffordAlgebra n) :
    IsCKRegularAtInfinityDist k (Distribution.mapCLM (cliffordCoordMulRight c) T) := by
  rw [IsCKRegularAtInfinityDist, ← mapCLM_mulRight_ckDistributionalDirac_iterate]
  exact ⟨isCompact_dsupport_mapCLM h.1 _, by
    rw [ckConvLeft_mapCLM_mulRight_right c (Or.inr h.1), h.2]⟩

/-- `D^j(f + g) = D^j f + D^j g` on an open set where `f`, `g` are of class `C^m`, `j ≤ m`. -/
theorem ckPointDirac_iterate_add_eqOn_of_le {W : Set (EuclideanPoint (n + 1))} (hW : IsOpen W)
    {m : ℕ} {F G : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hF : ContDiffOn ℝ m (fun y => 𝔈 n (F y)) W) (hG : ContDiffOn ℝ m (fun y => 𝔈 n (G y)) W) :
    ∀ j ≤ m, EqOn (ckPointDirac^[j] fun y => F y + G y)
      (fun y => (ckPointDirac^[j] F) y + (ckPointDirac^[j] G) y) W
  | 0, _ => fun _ _ => rfl
  | j + 1, hj => fun y hy => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
      ckPointDirac_eq_of_eventuallyEq (Filter.eventuallyEq_of_mem (hW.mem_nhds hy)
        (ckPointDirac_iterate_add_eqOn_of_le hW hF hG j (by omega)))]
    have hd : ∀ H : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n,
        ContDiffOn ℝ m (fun y => 𝔈 n (H y)) W →
        DifferentiableAt ℝ (fun y => 𝔈 n ((ckPointDirac^[j] H) y)) y := fun H hH =>
      ((contDiffOn_ckPointDirac_iterate (m := 1) j hW
        (hH.of_le (by exact_mod_cast (show 1 + j ≤ m by omega)))).contDiffAt
          (hW.mem_nhds hy)).differentiableAt one_ne_zero
    exact ckPointDirac_add (hd F hF) (hd G hG)

/-- `D^j(f c) = (D^j f) c` on an open set where `f` is of class `C^m`, `j ≤ m`. -/
theorem ckPointDirac_iterate_mul_const_eqOn_of_le {W : Set (EuclideanPoint (n + 1))}
    (hW : IsOpen W) {m : ℕ} {F : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hF : ContDiffOn ℝ m (fun y => 𝔈 n (F y)) W) (c : EuclideanCliffordAlgebra n) :
    ∀ j ≤ m, EqOn (ckPointDirac^[j] fun y => F y * c) (fun y => (ckPointDirac^[j] F) y * c) W
  | 0, _ => fun _ _ => rfl
  | j + 1, hj => fun y hy => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      ckPointDirac_eq_of_eventuallyEq (Filter.eventuallyEq_of_mem (hW.mem_nhds hy)
        (ckPointDirac_iterate_mul_const_eqOn_of_le hW hF c j (by omega)))]
    exact ckPointDirac_mul_const (((contDiffOn_ckPointDirac_iterate (m := 1) j hW
      (hF.of_le (by exact_mod_cast (show 1 + j ≤ m by omega)))).contDiffAt
        (hW.mem_nhds hy)).differentiableAt one_ne_zero) c

/-- `0 ∈ M̃_k(Ω; A)`. -/
theorem zero_mem_ckRegularAtInfinitySet (hΩc : IsCompact Ωᶜ) :
    (0 : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n) ∈ ckRegularAtInfinitySet k Ω := by
  have hD : ∀ j,
      (ckPointDirac^[j] (0 : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n)) = 0 := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih]
      funext x
      exact ckPointDirac_zero x
  refine ⟨by simpa using contDiffOn_const, by rw [hD]; exact fun _ _ => rfl, ?_⟩
  have h0 : IsCKExtensionAtInfinity (0 : CKDistribution n) 0 Ω :=
    ⟨Ωᶜ, hΩc, subset_rfl, fun φ _ => by simp⟩
  refine h0.isCKRegularAtInfinityADist ?_
  have hs : IsCompact (Distribution.dsupport (0 : CKDistribution n)) :=
    isCompact_empty.of_isClosed_subset Distribution.isClosed_dsupport
      (dsupport_subset_of_isVanishingOn isClosed_empty fun φ _ => rfl)
  exact (isCKSolutionOn_and_isCKRegularAtInfinityDist_of_isCompact k hs).2

/-- An admissible cut-off for `Ω` with compact complement. -/
theorem exists_ckCutoff_of_isCompact_compl (hΩc : IsCompact Ωᶜ) :
    ∃ ψ : EuclideanPoint (n + 1) → ℝ, ContDiff ℝ ∞ ψ ∧ tsupport ψ ⊆ Ω ∧
      HasCompactSupport (fun y => 1 - ψ y) := by
  obtain ⟨ψ, hψ, hψΩ, hψc, -⟩ := exists_ckCutoff hΩc isOpen_univ (subset_univ _)
  rw [compl_compl] at hψΩ
  exact ⟨ψ, hψ, hψΩ, hψc⟩

/-- The extension `ψf` of a function regular at infinity is regular at infinity. -/
theorem IsCKRegularAtInfinityADist.ckOfFun_smul
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hreg : IsCKRegularAtInfinityADist k f Ω) {ψ : EuclideanPoint (n + 1) → ℝ}
    (hg : Continuous (fun y => 𝔈 n (ψ y • f y))) (hψΩ : tsupport ψ ⊆ Ω)
    (hψc : HasCompactSupport (fun y => 1 - ψ y)) :
    IsCKRegularAtInfinityDist k (ckOfFun fun y => ψ y • f y) :=
  hreg _ (isCKExtensionAtInfinity_ckOfFun_smul hg hψΩ hψc)

/-- **[DB79, p. 25]: `M̃_k(Ω; A)` is closed under sums.** -/
theorem add_mem_ckRegularAtInfinitySet (hΩ : IsOpen Ω) (hΩc : IsCompact Ωᶜ)
    {f g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : f ∈ ckRegularAtInfinitySet k Ω) (hg : g ∈ ckRegularAtInfinitySet k Ω) :
    f + g ∈ ckRegularAtInfinitySet k Ω := by
  obtain ⟨ψ, hψ, hψΩ, hψc⟩ := exists_ckCutoff_of_isCompact_compl hΩc
  have hfg : ContDiffOn ℝ (k + 1 : ℕ) (fun y => 𝔈 n ((f + g) y)) Ω := by
    simpa only [Pi.add_apply, map_add] using hf.1.add hg.1
  have hD : EqOn (ckPointDirac^[k + 1] (f + g)) 0 Ω := fun y hy => by
    rw [show (f + g) = fun y => f y + g y from rfl,
      ckPointDirac_iterate_add_eqOn_of_le hΩ hf.1 hg.1 (k + 1) le_rfl hy]
    simp [hf.2.1 hy, hg.2.1 hy]
  refine ⟨hfg, hD, ?_⟩
  have cf := (contDiff_smul_and_hasCompactSupport hΩ hf.1 hf.2.1 hψ hψΩ hψc).1.continuous
  have cg := (contDiff_smul_and_hasCompactSupport hΩ hg.1 hg.2.1 hψ hψΩ hψc).1.continuous
  have cfg := (contDiff_smul_and_hasCompactSupport hΩ hfg hD hψ hψΩ hψc).1.continuous
  have hsum : ckOfFun (fun y => ψ y • f y) + ckOfFun (fun y => ψ y • g y) =
      ckOfFun fun y => ψ y • (f + g) y := by
    rw [ckOfFun, ckOfFun, ← Distribution.ofFun_add (cf.locallyIntegrable.locallyIntegrableOn _)
      (cg.locallyIntegrable.locallyIntegrableOn _), ckOfFun]
    congr 1
    funext y
    simp [smul_add]
  refine (isCKExtensionAtInfinity_ckOfFun_smul cfg hψΩ hψc).isCKRegularAtInfinityADist ?_
  rw [← hsum]
  exact (hf.2.2.ckOfFun_smul cf hψΩ hψc).add (hg.2.2.ckOfFun_smul cg hψΩ hψc)

/-- **[DB79, p. 25]: `M̃_k(Ω; A)` is closed under right multiplication by constants.** -/
theorem mul_const_mem_ckRegularAtInfinitySet (hΩ : IsOpen Ω) (hΩc : IsCompact Ωᶜ)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : f ∈ ckRegularAtInfinitySet k Ω) (c : EuclideanCliffordAlgebra n) :
    (fun y => f y * c) ∈ ckRegularAtInfinitySet k Ω := by
  obtain ⟨ψ, hψ, hψΩ, hψc⟩ := exists_ckCutoff_of_isCompact_compl hΩc
  have hfc : ContDiffOn ℝ (k + 1 : ℕ) (fun y => 𝔈 n (f y * c)) Ω := by
    have h := (cliffordCoordMulRight c).contDiff.comp_contDiffOn hf.1
    simpa only [Function.comp_def, cliffordCoordMulRight_apply] using h
  have hD : EqOn (ckPointDirac^[k + 1] fun y => f y * c) 0 Ω := fun y hy => by
    rw [ckPointDirac_iterate_mul_const_eqOn_of_le hΩ hf.1 c (k + 1) le_rfl hy]
    simp [hf.2.1 hy]
  refine ⟨hfc, hD, ?_⟩
  have cf := (contDiff_smul_and_hasCompactSupport hΩ hf.1 hf.2.1 hψ hψΩ hψc).1.continuous
  have cfc := (contDiff_smul_and_hasCompactSupport hΩ hfc hD hψ hψΩ hψc).1.continuous
  have hmap : Distribution.mapCLM (cliffordCoordMulRight c) (ckOfFun fun y => ψ y • f y) =
      ckOfFun fun y => ψ y • (f y * c) := by
    rw [ckOfFun, mapCLM_ofFun_euclidean _ cf.locallyIntegrable, ckOfFun]
    congr 1
    funext y
    rw [cliffordCoordMulRight_apply, smul_mul_assoc]
  refine (isCKExtensionAtInfinity_ckOfFun_smul cfc hψΩ hψc).isCKRegularAtInfinityADist ?_
  rw [← hmap]
  exact (hf.2.2.ckOfFun_smul cf hψΩ hψc).mapCLM_mulRight c

/-- **[DB79, Theorem 3.1], p. 25**: `M̃_k(Ω; A)` is closed in `M_k(Ω; A)`: a locally uniform limit of
elements of `M̃_k(Ω; A)`, left `(k+1)`-monogenic, is in `M̃_k(Ω; A)` (`n ≥ 1`). -/
theorem mem_ckRegularAtInfinitySet_of_tendstoLocallyUniformlyOn (hn : 1 ≤ n) (hΩ : IsOpen Ω)
    (hΩc : IsCompact Ωᶜ) {F : ℕ → EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hF : ∀ j, F j ∈ ckRegularAtInfinitySet k Ω)
    (hf : ContDiffOn ℝ (k + 1 : ℕ) (fun y => 𝔈 n (f y)) Ω ∧ EqOn (ckPointDirac^[k + 1] f) 0 Ω)
    (hlim : TendstoLocallyUniformlyOn (fun j y => 𝔈 n (F j y)) (fun y => 𝔈 n (f y)) atTop Ω) :
    f ∈ ckRegularAtInfinitySet k Ω :=
  ⟨hf.1, hf.2, (isCKRegularAtInfinityADist_iff hΩ hΩc hf.1 hf.2).2
    (isCKRegularAtInfinity_of_tendstoLocallyUniformlyOn hn hΩ (fun j => ⟨(hF j).1, (hF j).2.1,
      (isCKRegularAtInfinityADist_iff hΩ hΩc (hF j).1 (hF j).2.1).1 (hF j).2.2⟩) hf hlim)⟩

/-- **[DB79, p. 25]: `M̃_k(Ω; A)` is a right `A`-submodule of `M_k(Ω; A)`**: it lies in `M_k(Ω; A)`,
contains `0`, and is closed under sums and right multiplication by constants. -/
theorem ckRegularAtInfinitySet_rightSubmodule (hΩ : IsOpen Ω) (hΩc : IsCompact Ωᶜ) :
    ckRegularAtInfinitySet k Ω ⊆ {f | ContDiffOn ℝ (k + 1 : ℕ) (fun y => 𝔈 n (f y)) Ω ∧
      EqOn (ckPointDirac^[k + 1] f) 0 Ω} ∧ 0 ∈ ckRegularAtInfinitySet k Ω ∧
      (∀ f ∈ ckRegularAtInfinitySet k Ω, ∀ g ∈ ckRegularAtInfinitySet k Ω,
        f + g ∈ ckRegularAtInfinitySet k Ω) ∧
      ∀ f ∈ ckRegularAtInfinitySet k Ω, ∀ c : EuclideanCliffordAlgebra n,
        (fun y => f y * c) ∈ ckRegularAtInfinitySet k Ω :=
  ⟨fun _ hf => ⟨hf.1, hf.2.1⟩, zero_mem_ckRegularAtInfinitySet hΩc,
    fun _ hf _ hg => add_mem_ckRegularAtInfinitySet hΩ hΩc hf hg,
    fun _ hf c => mul_const_mem_ckRegularAtInfinitySet hΩ hΩc hf c⟩

/-- **[DB79, Theorem 3.1], p. 25**, completeness: a sequence in `M̃_k(Ω; A)`, uniformly Cauchy on
the compact subsets of `Ω`, converges uniformly on them to an element of `M̃_k(Ω; A)` (`n ≥ 1`). -/
theorem exists_limit_mem_ckRegularAtInfinitySet (hn : 1 ≤ n) (hΩ : IsOpen Ω) (hΩc : IsCompact Ωᶜ)
    {F : ℕ → EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hF : ∀ j, F j ∈ ckRegularAtInfinitySet k Ω)
    (hC : ∀ K ⊆ Ω, IsCompact K → UniformCauchySeqOn (fun j y => 𝔈 n (F j y)) atTop K) :
    ∃ f ∈ ckRegularAtInfinitySet k Ω,
      TendstoLocallyUniformlyOn (fun j y => 𝔈 n (F j y)) (fun y => 𝔈 n (f y)) atTop Ω := by
  obtain ⟨f, hf, hlim⟩ := exists_limit_of_uniformCauchySeqOn_ck (k := k + 1) hn hΩ
    (fun j => ⟨(hF j).1, (hF j).2.1⟩) hC
  exact ⟨f, mem_ckRegularAtInfinitySet_of_tendstoLocallyUniformlyOn hn hΩ hΩc hF hf (hlim 0),
    hlim 0⟩

/-- **[DB79, §3, Remark], p. 26**: `M̃_k(ℝ^{n+1}; A) = {0}`. -/
theorem ckRegularAtInfinitySet_univ :
    ckRegularAtInfinitySet k (univ : Set (EuclideanPoint (n + 1))) = {0} := by
  have hc : IsCompact (univ : Set (EuclideanPoint (n + 1)))ᶜ := by
    rw [compl_univ]; exact isCompact_empty
  refine Subset.antisymm (fun f hf => ?_) ?_
  · exact eq_zero_of_isCKRegularAtInfinity_univ (fun x => hf.2.1 (mem_univ x))
      ((isCKRegularAtInfinityADist_iff isOpen_univ hc hf.1 hf.2.1).1 hf.2.2)
  · rintro f rfl
    exact zero_mem_ckRegularAtInfinitySet hc

/-- **[DB79, Theorem 4.2], pp. 27–28**, for `f ∈ M̃_k(Ω; A)`:
`f(x) = ∫ g_{k+1}(x − t) D^{k+1}(fψ)(t) dt` wherever `ψ(x) = 1`, `ψ` smooth, vanishing near `∁Ω`
and `1` off a compact set. -/
theorem ckCoords_eq_integral_of_mem_ckRegularAtInfinitySet (hΩ : IsOpen Ω) (hΩc : IsCompact Ωᶜ)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} (hf : f ∈ ckRegularAtInfinitySet k Ω)
    {ψ : EuclideanPoint (n + 1) → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψΩ : tsupport ψ ⊆ Ω)
    (hψc : HasCompactSupport (fun y => 1 - ψ y)) {x : EuclideanPoint (n + 1)} (hx : ψ x = 1) :
    𝔈 n (f x) = ∫ t, 𝔈 n (ckPolyFundamentalSolution n k (x - t) *
      ckPointDirac^[k + 1] (fun y => ψ y • f y) t) :=
  ((isCKRegularAtInfinityADist_iff hΩ hΩc hf.1 hf.2.1).1 hf.2.2).ckCoords_eq_integral hψ hψΩ hψc hx

/-- **[DB79, Theorem 4.2], pp. 27–28**, as printed: for `K` compact, `f ∈ M̃_k(∁K; A)` and `ψ` smooth,
`0` in an open neighbourhood `ω` of `K` (`W`) and `1` off a compact `K₁`,
`f(x) = ∫ g_{k+1}(x − t) D^{k+1}(fψ)(t) dt` for `x ∉ K₁`. -/
theorem ckCoords_eq_integral_of_mem_ckRegularAtInfinitySet_compl
    {K K₁ W : Set (EuclideanPoint (n + 1))} (hK : IsCompact K)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} (hf : f ∈ ckRegularAtInfinitySet k Kᶜ)
    {ψ : EuclideanPoint (n + 1) → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hW : IsOpen W) (hKW : K ⊆ W)
    (hψW : EqOn ψ 0 W) (hK₁ : IsCompact K₁) (hψK₁ : EqOn ψ 1 K₁ᶜ) {x : EuclideanPoint (n + 1)}
    (hx : x ∈ K₁ᶜ) :
    𝔈 n (f x) = ∫ t, 𝔈 n (ckPolyFundamentalSolution n k (x - t) *
      ckPointDirac^[k + 1] (fun y => ψ y • f y) t) := by
  have hψK : tsupport ψ ⊆ Kᶜ :=
    (closure_minimal (s := Function.support ψ) (t := Wᶜ)
      (fun y hy hyW => (Function.mem_support.1 hy) (hψW hyW)) hW.isClosed_compl).trans
      (compl_subset_compl.2 hKW)
  have hψc : HasCompactSupport (fun y => 1 - ψ y) :=
    HasCompactSupport.intro hK₁ fun y hy => by simp [hψK₁ hy]
  exact ckCoords_eq_integral_of_mem_ckRegularAtInfinitySet hK.isClosed.isOpen_compl
    (by rwa [compl_compl]) hf hψ hψK hψc (hψK₁ hx)

end Module

/-! ## The Cauchy transforms of a measure with compact support -/

section Measures

variable {k : ℕ}

/-- An `A`-valued measure carried by a compact set has compact support as an `A`-distribution. -/
theorem isCompact_dsupport_ckOfMeasures
    (μp μm : Finset (Fin n) → Measure (EuclideanPoint (n + 1)))
    [∀ B, IsFiniteMeasure (μp B)] [∀ B, IsFiniteMeasure (μm B)]
    {K : Set (EuclideanPoint (n + 1))} (hK : IsCompact K) (hKs : ∀ B, μp B Kᶜ = 0 ∧ μm B Kᶜ = 0) :
    IsCompact (Distribution.dsupport (ckOfMeasures (euclideanOpens (n + 1)) μp μm)) := by
  have hz : ∀ (ρ : Measure (EuclideanPoint (n + 1))) [IsFiniteMeasure ρ], ρ Kᶜ = 0 →
      ∀ φ : 𝓓(euclideanOpens (n + 1), ℝ), tsupport φ ⊆ Kᶜ →
        Distribution.ofFun (euclideanOpens (n + 1)) (fun _ => (1 : ℝ)) ρ ⊤ φ = 0 := by
    intro ρ _ hρ φ hφ
    rw [Distribution.ofFun_apply (locallyIntegrableOn_const _)]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hρ] with x hx
    have : x ∈ K := not_not.1 hx
    simp [image_eq_zero_of_notMem_tsupport fun h => hφ h this]
  refine hK.of_isClosed_subset Distribution.isClosed_dsupport
    (dsupport_subset_of_isVanishingOn hK.isClosed fun φ hφ => ?_)
  rw [ckOfMeasures, sum_apply]
  refine Finset.sum_eq_zero fun B _ => ?_
  rw [Distribution.mapCLM_apply, sub_apply, hz _ (hKs B).1 φ hφ, hz _ (hKs B).2 φ hφ, sub_zero,
    map_zero]

/-- **[DB79, p. 28]**: for an `A`-valued measure `μ` with compact support, `E_k ∗ μ` and `μ ∗ E_k`,
as left and right `A`-distributions, are regular at infinity with respect to `g_{k+1}`, and
`E_k ∗ μ` is a solution of `D^{k+1}` in `∁[μ]`. -/
theorem isCKRegularAtInfinityDist_ckCauchyTransform (k : ℕ)
    (μp μm : Finset (Fin n) → Measure (EuclideanPoint (n + 1)))
    [∀ B, IsFiniteMeasure (μp B)] [∀ B, IsFiniteMeasure (μm B)]
    {K : Set (EuclideanPoint (n + 1))} (hK : IsCompact K) (hKs : ∀ B, μp B Kᶜ = 0 ∧ μm B Kᶜ = 0) :
    (IsCKSolutionOn k (ckConvLeft (ckFundDist n k) (ckOfMeasures (euclideanOpens (n + 1)) μp μm))
        (Distribution.dsupport (ckOfMeasures (euclideanOpens (n + 1)) μp μm))ᶜ ∧
      IsCKRegularAtInfinityDist k
        (ckConvLeft (ckFundDist n k) (ckOfMeasures (euclideanOpens (n + 1)) μp μm))) ∧
    IsCKRegularAtInfinityDistRight k
      (ckConvRight (ckOfMeasures (euclideanOpens (n + 1)) μp μm) (ckFundDist n k)) := by
  have hc := isCompact_dsupport_ckOfMeasures μp μm hK hKs
  refine ⟨isCKRegularAtInfinityDist_ckConvLeft_ckFundDist k hc, ?_⟩
  have hD : (ckDistributionalRightDirac n)^[k + 1]
      (ckConvRight (ckOfMeasures (euclideanOpens (n + 1)) μp μm) (ckFundDist n k)) =
      ckOfMeasures (euclideanOpens (n + 1)) μp μm := by
    rw [ckDistributionalRightDirac_iterate_ckConvRight _ (Or.inr hc),
      ckDistributionalRightDirac_iterate_ckPolyFundamentalSolution, (ckConv_delta _).2.2.1]
  exact ⟨by rw [hD]; exact hc, by rw [hD]⟩

end Measures

end CliffordAnalysis
