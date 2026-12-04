/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.Polymonogenic.PolymonogenicRepresentation
public import CliffordAnalysis.FunctionTheory.Polymonogenic.PolymonogenicMeanValue

/-!
# The Newtonian potential of `D^{k+1}`

[BP82] for the CK operator `D = ∂₀ + ∑ eᵢ∂ᵢ` on `ℝ^{n+1}` and `A = Cl_{0,n}`, with the fundamental
solution `g_{k+1}(z) = (σ(Sⁿ) |z|^{n+1})⁻¹ (z₀ᵏ/k!) z̄` (`ckPolyFundamentalSolution_eq`), the
paper's `E_{k+1}`.

* **Size** [BP82, 2.2]: `|g_{k+1}(z)| ≤ C |z|^{k−n}` (`exists_norm_ckPolyFundamentalSolution_le`),
  so `g_{k+1}` is bounded on bounded sets for `k ≥ n`
  (`exists_norm_ckPolyFundamentalSolution_le_of_le`) and `|g_{k+1}|^q` is locally integrable for
  `q (n − k) < n + 1` (`locallyIntegrable_norm_ckPolyFundamentalSolution_rpow`).
* **[BP82, Theorem 4.1] outside the ball** (`sum_ckBallFlux_eq_integral_of_notMem`): Green's
  identity with `g_{k+1}(· − x)`, whose right derivatives `g_{k+1} Dʲ` are translated
  (`ckPointRightDirac_iterate_comp_sub`); inside, it is the Cauchy–Pompeiu formula of
  `FunctionTheory/Polymonogenic/PolymonogenicCauchy.lean`.
* **The right-handed representation** `ψ = (ψ D^{k+1}) ∗ g_{k+1}` for `ψ ∈ C^{k+1}` with compact
  support (`ckCoords_eq_integral_right_of_hasCompactSupport`): the reversion carries `Df` to
  `rev(f) D` (`reverse_ckPointDirac`) and fixes `g_{k+1}`, so it is the reversion of [DB79]'s
  left-handed representation.
* **The Newtonian potential** `φ(x) = ∫ g_{k+1}(x − y) ρ(y) dy` (`ckNewtonianPotential`) of an
  integrable density vanishing off a compact set is a weak solution of `D^{k+1}u = ρ`
  (`IsCKWeakSolution`):
  `∫ (ψ(−D)^{k+1}) φ = ∫ ψ ρ` (`integral_ckPointRightDirac_iterate_mul_ckNewtonianPotential`,
  [BP82, Property 3]), by Fubini and the right-handed representation; on a bounded `Ω`, with the
  density extended by `0` ([BP82, 5.1]); and for `k < n`, `φ(x) → 0` at infinity
  (`tendsto_ckNewtonianPotential_cocompact`, [BP82, Property 1]).
* `|a^μ − b^μ| ≤ |a − b|^μ` for `0 ≤ μ ≤ 1` (`abs_rpow_sub_rpow_le`, [BP82, Lemma 4.15]).

The paper's own statements: `Literature/BrackxPincket1982NewtonianPotential.lean`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv
local notation "𝔢" => euclideanSpaceEquiv (n + 1)
local notation "ιₙ" => CliffordAlgebra.ι (euclideanQuadraticForm n)

/-! ## The size of `g_{k+1}` -/

/-- `g_{k+1}(z) = (σ(Sⁿ) |z|^{n+1})⁻¹ (z₀ᵏ/k!) z̄` off the origin. -/
theorem ckPolyFundamentalSolution_eq (k : ℕ) {z : EuclideanPoint (n + 1)} (hz : z ≠ 0) :
    ckPolyFundamentalSolution n k z =
      ((sphereMeasure (n + 1)).real univ * euclideanNorm z ^ (n + 1))⁻¹ •
        (ckAxisMonomial k z • ckParavectorConjLinear n z) := by
  have ht := euclideanNorm_pos_of_ne_zero hz
  rw [ckPolyFundamentalSolution, ckFundamentalSolution, ckCauchyKernelPoint,
    ckCauchyKernel_eq_smul_conj, ckNormSq_eq_euclideanNormSq,
    ContinuousLinearEquiv.symm_apply_apply, ← sq_euclideanNorm,
    sq_rpow_neg_succ_div_two ht, ckPointEquiv_apply, ckParavectorConjLinear_apply,
    ckParavectorConj, smul_smul, smul_smul, smul_comm _ (ckAxisMonomial k _), mul_inv, smul_smul,
    ← mul_assoc]

theorem ckPolyFundamentalSolution_zero_apply (k : ℕ) :
    ckPolyFundamentalSolution n k 0 = 0 := by
  simp [ckPolyFundamentalSolution, ckFundamentalSolution, ckCauchyKernelPoint,
    ckCauchyKernel_eq_smul_conj, ckParavectorConj, ckNormSq, -ckPointEquiv_apply]

/-- **`|g_{k+1}(z)| ≤ C |z|^{k−n}`** [BP82, 2.2]. -/
theorem exists_norm_ckPolyFundamentalSolution_le (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : EuclideanPoint (n + 1),
      ‖𝔈 n (ckPolyFundamentalSolution n k z)‖ ≤ C * euclideanNorm z ^ ((k : ℝ) - n) := by
  set σ := (sphereMeasure (n + 1)).real univ
  set L := ‖ckParavectorConjCLM n‖
  refine ⟨σ⁻¹ * L / k.factorial, by positivity, fun z => ?_⟩
  rcases eq_or_ne z 0 with rfl | hz
  · rw [ckPolyFundamentalSolution_zero_apply, map_zero, norm_zero]
    exact mul_nonneg (by positivity) (Real.rpow_nonneg (euclideanNorm_nonneg _) _)
  have ht := euclideanNorm_pos_of_ne_zero hz
  rw [ckPolyFundamentalSolution_eq k hz, map_smul, map_smul, norm_smul, norm_smul,
    ← ckParavectorConjCLM_apply]
  have h1 : ‖ckParavectorConjCLM n z‖ ≤ L * euclideanNorm z :=
    ((ckParavectorConjCLM n).le_opNorm z).trans
      (mul_le_mul_of_nonneg_left (norm_le_euclideanNorm z) (norm_nonneg _))
  have h2 : ‖ckAxisMonomial k z‖ ≤ euclideanNorm z ^ k / k.factorial := by
    rw [ckAxisMonomial, Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast]
    gcongr
    exact abs_apply_le_euclideanNorm z 0
  have hσ : 0 ≤ σ := measureReal_nonneg
  have hpow : euclideanNorm z ^ ((k : ℝ) - n) =
      euclideanNorm z ^ k * euclideanNorm z / euclideanNorm z ^ (n + 1) := by
    rw [Real.rpow_sub ht, Real.rpow_natCast, Real.rpow_natCast, pow_succ]
    field_simp
  rw [hpow, Real.norm_eq_abs, abs_inv, abs_mul, abs_of_nonneg hσ, abs_pow,
    abs_of_pos ht]
  calc (σ * euclideanNorm z ^ (n + 1))⁻¹ * (‖ckAxisMonomial k z‖ * ‖ckParavectorConjCLM n z‖)
      ≤ (σ * euclideanNorm z ^ (n + 1))⁻¹ *
          (euclideanNorm z ^ k / k.factorial * (L * euclideanNorm z)) := by
        gcongr
    _ = σ⁻¹ * L / k.factorial * (euclideanNorm z ^ k * euclideanNorm z / euclideanNorm z ^ (n + 1))
        := by
        field_simp

/-- **`g_{k+1}` is bounded on bounded sets for `k ≥ n`** [BP82, 2.2 (A)]: `g_{k+1} ∈ L^∞_loc`. -/
theorem exists_norm_ckPolyFundamentalSolution_le_of_le {k : ℕ} (hk : n ≤ k) (R : ℝ) :
    ∃ C : ℝ, ∀ z : EuclideanPoint (n + 1), euclideanNorm z ≤ R →
      ‖𝔈 n (ckPolyFundamentalSolution n k z)‖ ≤ C := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_ckPolyFundamentalSolution_le (n := n) k
  have hs : 0 ≤ (k : ℝ) - n := sub_nonneg.2 (by exact_mod_cast hk)
  refine ⟨C * R ^ ((k : ℝ) - n), fun z hz => (hC z).trans ?_⟩
  gcongr

/-- **`g_{k+1} ∈ L^q_loc` for `q (n − k) < n + 1`** [BP82, 2.2 (B)]. -/
theorem locallyIntegrable_norm_ckPolyFundamentalSolution_rpow (k : ℕ) {q : ℝ} (hq : 0 ≤ q)
    (hqk : q * (n - k) < n + 1) :
    LocallyIntegrable (fun z => ‖𝔈 n (ckPolyFundamentalSolution n k z)‖ ^ q) := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_ckPolyFundamentalSolution_le (n := n) k
  have hmeas : AEStronglyMeasurable
      (fun z => ‖𝔈 n (ckPolyFundamentalSolution n k z)‖ ^ q) volume :=
    ((locallyIntegrable_ckPolyFundamentalSolution (n := n) k).aestronglyMeasurable.norm
      |>.aemeasurable.pow_const q).aestronglyMeasurable
  have hball : ∀ R, IntegrableOn (fun z => ‖𝔈 n (ckPolyFundamentalSolution n k z)‖ ^ q)
      {z | euclideanNorm z < R} := fun R => by
    have hs : -(((n + 1 : ℕ)) : ℝ) < ((k : ℝ) - n) * q := by push_cast; nlinarith
    refine ((integrableOn_euclideanNorm_rpow_ball (Nat.succ_pos n) hs R).const_mul
      (C ^ q)).mono' hmeas.restrict (.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
      Real.rpow_mul (euclideanNorm_nonneg z), ← Real.mul_rpow hC0
        (Real.rpow_nonneg (euclideanNorm_nonneg z) _)]
    exact Real.rpow_le_rpow (norm_nonneg _) (hC z) hq
  refine locallyIntegrable_iff.2 fun K hK => ?_
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn continuous_euclideanNorm.continuousOn
  refine (hball (B + 1)).mono_set fun z hz => ?_
  have := hB z hz
  rw [Real.norm_eq_abs, abs_of_nonneg (euclideanNorm_nonneg z)] at this
  show euclideanNorm z < B + 1
  linarith

/-! ## Translation -/

theorem ckPartial_comp_sub (j : Fin (n + 1))
    (G : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n)
    (a y : EuclideanPoint (n + 1)) :
    ckPartial j (fun z => G (z - a)) y = ckPartial j G (y - a) := by
  simp only [ckPartial]
  rw [fderiv_comp_sub (f := fun z => 𝔈 n (G z)) a]

theorem ckPointRightDirac_comp_sub (G : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n)
    (a : EuclideanPoint (n + 1)) :
    ckPointRightDirac (fun z => G (z - a)) = fun y => ckPointRightDirac G (y - a) := by
  funext y
  simp only [ckPointRightDirac, ckPartial_comp_sub]

theorem ckPointRightDirac_iterate_comp_sub (i : ℕ)
    (G : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n) (a : EuclideanPoint (n + 1)) :
    ckPointRightDirac^[i] (fun z => G (z - a)) = fun y => (ckPointRightDirac^[i] G) (y - a) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih, ckPointRightDirac_comp_sub,
      Function.iterate_succ_apply']

/-! ## [BP82, Theorem 4.1] outside the ball -/

/-- **[BP82, Theorem 4.1]** for `x` outside the closed ball: for `f` of class `C^{k+1}` near it,
`∑_{j ≤ k} (−1)ʲ ∫_{|y−c|=R} g_{j+1}(y − x) dσ Dʲf = (−1)ᵏ ∫_{|y−c|<R} g_{k+1}(y − x) D^{k+1}f`. -/
theorem sum_ckBallFlux_eq_integral_of_notMem (k : ℕ) {c x : EuclideanPoint (n + 1)} {R : ℝ}
    (hR : 0 < R) (hx : x ∉ euclideanClosedBall c R)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} {U : Set (EuclideanPoint (n + 1))}
    (hU : IsOpen U) (hsub : euclideanClosedBall c R ⊆ U)
    (hf : ContDiffOn ℝ (k + 1 : ℕ) (fun y => 𝔈 n (f y)) U) :
    ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j •
        ckBallFlux c R (fun y => ckPolyFundamentalSolution n j (y - x)) (ckPointDirac^[j] f) =
      (-1 : ℝ) ^ k • ∫ y in euclideanBall c R,
        𝔈 n (ckPolyFundamentalSolution n k (y - x) * ckPointDirac^[k + 1] f y) := by
  set G : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n :=
    fun y => ckPolyFundamentalSolution n k (y - x)
  have hU' : IsOpen (U ∩ {y | y ≠ x}) := hU.inter isOpen_ne
  have hsub' : euclideanClosedBall c R ⊆ U ∩ {y | y ≠ x} :=
    fun y hy => ⟨hsub hy, fun h => hx (h ▸ hy)⟩
  have hG : ContDiffOn ℝ (k + 1 : ℕ) (fun y => 𝔈 n (G y)) (U ∩ {y | y ≠ x}) :=
    ((contDiffOn_ckPolyFundamentalSolution (n := n) k).comp
      (contDiff_id.sub contDiff_const).contDiffOn
        fun y (hy : y ∈ U ∩ {y | y ≠ x}) => sub_ne_zero.2 hy.2).of_le
      (by exact_mod_cast le_top)
  have h := sum_ckBallFlux_eq_integral k hR hU' hsub' hG (hf.mono inter_subset_left)
  have hzero : ∫ y in euclideanBall c R, 𝔈 n (ckPointRightDirac^[k + 1] G y * f y) = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun y hy => ?_
    have hyx : y - x ≠ 0 := sub_ne_zero.2 fun h' =>
      hx (h' ▸ euclideanBall_subset_euclideanClosedBall c R hy)
    rw [ckPointRightDirac_iterate_comp_sub]
    beta_reduce
    rw [ckPointRightDirac_iterate_ckPolyFundamentalSolution_self k hyx, zero_mul, map_zero]
  rw [hzero, zero_add] at h
  rw [← h]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  congr 1
  refine integral_congr_ae (.of_forall fun u => ?_)
  have hyx : c + R • 𝔢 u - x ≠ 0 := by
    refine sub_ne_zero.2 fun h' => hx ?_
    rw [← h']
    show euclideanNorm (c + R • 𝔢 u - c) ≤ R
    rw [add_sub_cancel_left, ← map_smul, euclideanNorm_euclideanSpaceEquiv, norm_smul,
      Real.norm_eq_abs, abs_of_pos hR, norm_eq_of_mem_sphere u, mul_one]
  simp only [G]
  rw [ckPointRightDirac_iterate_comp_sub]
  dsimp only
  have key := ckPointRightDirac_iterate_ckPolyFundamentalSolution (n := n) (k - j) j hyx
  rw [Nat.add_sub_cancel' hj'] at key
  rw [key]

/-! ## The right-handed representation, by reversion -/

local notation "rev" => CliffordAlgebra.reverse (Q := euclideanQuadraticForm n)

theorem coords_reverse (a : EuclideanCliffordAlgebra n) :
    𝔈 n (rev a) = reverseCoordEquiv n (𝔈 n a) :=
  (reverseCoordEquiv_euclideanCliffordCoordinateEquiv a).symm

theorem ckPartial_reverse (j : Fin (n + 1))
    (f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n)
    (y : EuclideanPoint (n + 1)) :
    ckPartial j (fun z => rev (f z)) y = rev (ckPartial j f y) := by
  simp only [ckPartial, coords_reverse]
  rw [show (fun z => reverseCoordEquiv n (𝔈 n (f z))) = reverseCoordEquiv n ∘ fun z => 𝔈 n (f z)
    from rfl, (reverseCoordEquiv n).comp_fderiv (f := fun z => 𝔈 n (f z))]
  apply (𝔈 n).injective
  rw [LinearEquiv.apply_symm_apply, coords_reverse, LinearEquiv.apply_symm_apply]
  rfl

/-- **`rev(Df) = rev(f) D`**: the reversion carries the left CK Dirac operator to the right one. -/
theorem reverse_ckPointDirac (f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n) :
    (fun y => rev (ckPointDirac f y)) = ckPointRightDirac (fun z => rev (f z)) := by
  funext y
  simp only [ckPointDirac, ckPointRightDirac, map_add, map_sum, CliffordAlgebra.reverse.map_mul,
    CliffordAlgebra.reverse_ι, ckPartial_reverse]

theorem reverse_ckPointDirac_iterate (i : ℕ)
    (f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n) :
    (fun y => rev ((ckPointDirac^[i] f) y)) = ckPointRightDirac^[i] (fun z => rev (f z)) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', reverse_ckPointDirac, ih, Function.iterate_succ_apply']

/-- `g_{k+1}` is a paravector multiple, fixed by the reversion. -/
theorem reverse_ckPolyFundamentalSolution (k : ℕ) (z : EuclideanPoint (n + 1)) :
    rev (ckPolyFundamentalSolution n k z) = ckPolyFundamentalSolution n k z := by
  simp only [ckPolyFundamentalSolution, ckFundamentalSolution, ckCauchyKernelPoint, ckCauchyKernel,
    smoothAxial, map_add, map_smul, CliffordAlgebra.reverse.map_one, CliffordAlgebra.reverse_ι]

/-- **`ψ = (ψ D^{k+1}) ∗ g_{k+1}`** for `ψ` of class `C^{k+1}` with compact support:
`ψ(x) = ∫ (ψ D^{k+1})(t) g_{k+1}(x − t) dt`, the right-handed form of
`ckCoords_eq_integral_of_hasCompactSupport`, by reversion. -/
theorem ckCoords_eq_integral_right_of_hasCompactSupport (k : ℕ)
    {ψ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hψ : ContDiff ℝ (k + 1 : ℕ) (fun y => 𝔈 n (ψ y))) (hψc : HasCompactSupport ψ)
    (x : EuclideanPoint (n + 1)) :
    𝔈 n (ψ x) =
      ∫ t, 𝔈 n ((ckPointRightDirac^[k + 1] ψ) t * ckPolyFundamentalSolution n k (x - t)) := by
  have hφ : ContDiff ℝ (k + 1 : ℕ) (fun y => 𝔈 n (rev (ψ y))) := by
    simp only [coords_reverse]
    exact (reverseCoordEquiv n).contDiff.comp hψ
  have hφc : HasCompactSupport (fun y => rev (ψ y)) := hψc.comp_left (map_zero _)
  have h := congrArg (reverseCoordEquiv n)
    (ckCoords_eq_integral_of_hasCompactSupport k hφ hφc x)
  rw [← coords_reverse, CliffordAlgebra.reverse_reverse,
    ← (reverseCoordEquiv n).integral_comp_comm] at h
  rw [h]
  refine integral_congr_ae (.of_forall fun t => ?_)
  dsimp only
  have hD := congrFun (reverse_ckPointDirac_iterate (k + 1) fun z => rev (ψ z)) t
  simp only [CliffordAlgebra.reverse_reverse] at hD
  rw [← coords_reverse, CliffordAlgebra.reverse.map_mul, reverse_ckPolyFundamentalSolution, hD]

theorem ckPointRightDirac_iterate_eq_reverse (i : ℕ)
    (ψ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n) (t : EuclideanPoint (n + 1)) :
    (ckPointRightDirac^[i] ψ) t = rev ((ckPointDirac^[i] fun z => rev (ψ z)) t) := by
  have hD := congrFun (reverse_ckPointDirac_iterate i fun z => rev (ψ z)) t
  simp only [CliffordAlgebra.reverse_reverse] at hD
  exact hD.symm

theorem ckPointRightDirac_iterate_eq_zero_of_notMem_tsupport (i : ℕ)
    {ψ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} {t : EuclideanPoint (n + 1)}
    (ht : t ∉ tsupport ψ) : (ckPointRightDirac^[i] ψ) t = 0 := by
  have ht' : t ∉ tsupport fun z => rev (ψ z) := fun h => ht (tsupport_comp_subset (map_zero _) _ h)
  rw [ckPointRightDirac_iterate_eq_reverse, ckPointDirac_iterate_eq_zero_of_notMem_tsupport i ht',
    map_zero]

/-! ## The Newtonian potential -/

/-- **The Newtonian potential of `D^{k+1}`** [BP82, 4.2]: `φ(x) = ∫ g_{k+1}(x − y) ρ(y) dy`, for a
density `ρ` vanishing off a compact set `S`. -/
def ckNewtonianPotential (k : ℕ) (ρ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n)
    (x : EuclideanPoint (n + 1)) : EuclideanCliffordAlgebra n :=
  (𝔈 n).symm (∫ y, 𝔈 n (ckPolyFundamentalSolution n k (x - y) * ρ y))

theorem coords_ckNewtonianPotential (k : ℕ)
    (ρ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n) (x : EuclideanPoint (n + 1)) :
    𝔈 n (ckNewtonianPotential k ρ x) =
      ∫ y, 𝔈 n (ckPolyFundamentalSolution n k (x - y) * ρ y) :=
  LinearEquiv.apply_symm_apply _ _

/-- **The Newtonian potential is a weak solution of `D^{k+1}u = ρ`** [BP82, Property 3, 5.1]: for
`ψ` of class `C^{k+1}` with compact support,
`∫ (ψ (−D)^{k+1})(x) φ(x) dx = ∫ ψ(y) ρ(y) dy`. -/
theorem integral_ckPointRightDirac_iterate_mul_ckNewtonianPotential (k : ℕ)
    {ρ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hρ : Integrable (fun y => 𝔈 n (ρ y))) (hρc : HasCompactSupport ρ)
    {ψ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hψ : ContDiff ℝ (k + 1 : ℕ) (fun y => 𝔈 n (ψ y))) (hψc : HasCompactSupport ψ) :
    ∫ x, 𝔈 n ((ckPointRightDirac^[k + 1] ψ) x * ckNewtonianPotential k ρ x) =
      (-1 : ℝ) ^ (k + 1) • ∫ y, 𝔈 n (ψ y * ρ y) := by
  set Ψ := ckPointRightDirac^[k + 1] ψ with hΨdef
  set M := cliffordMulCoord n with hM
  clear_value M
  set g : EuclideanPoint (n + 1) → EuclideanCliffordCoordinates n :=
    fun z => 𝔈 n (ckPolyFundamentalSolution n k z) with hgdef
  have hΨ : Continuous fun x => 𝔈 n (Ψ x) := by
    have h := contDiffOn_ckPointRightDirac_iterate (m := 0) (k + 1) isOpen_univ
      (by simpa using hψ.contDiffOn)
    exact continuousOn_univ.1 h.continuousOn
  have hΨc : HasCompactSupport Ψ := hψc.mono' fun t ht => by
    by_contra h
    exact ht (ckPointRightDirac_iterate_eq_zero_of_notMem_tsupport (k + 1) h)
  set K := tsupport Ψ
  set S := tsupport ρ
  set D := (fun p : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) => p.1 - p.2) '' (K ×ˢ S)
  have hD : IsCompact D := (IsCompact.prod hΨc hρc).image continuous_sub
  obtain ⟨C, hC⟩ := hΨc.isCompact.exists_bound_of_continuousOn hΨ.continuousOn
  have hC0 : ∀ x, ‖𝔈 n (Ψ x)‖ ≤ max C 0 := fun x => by
    by_cases hx : x ∈ K
    · exact (hC x hx).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hx, map_zero, norm_zero]; exact le_max_right _ _
  set gD := D.indicator g
  have hgD : Integrable gD :=
    (integrable_indicator_iff hD.measurableSet).2
      ((locallyIntegrable_ckPolyFundamentalSolution k).integrableOn_isCompact hD)
  -- the majorant `(x, y) ↦ ρ(y) g_D(x − y)`
  set P : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordCoordinates n :=
    fun p => M.flip (𝔈 n (ρ p.2)) (gD (p.1 - p.2))
  have hP : Integrable P (volume.prod volume) := hρ.convolution_integrand M.flip hgD
  have hgD_eq : ∀ x y, x ∈ K → y ∈ S → gD (x - y) = g (x - y) := fun x y hx hy =>
    indicator_of_mem (show x - y ∈ D from ⟨(x, y), ⟨hx, hy⟩, rfl⟩) _
  have hF : ∀ x y, 𝔈 n (Ψ x * (ckPolyFundamentalSolution n k (x - y) * ρ y)) =
      M (𝔈 n (Ψ x)) (P (x, y)) := fun x y => by
    by_cases hx : x ∈ K
    · by_cases hy : y ∈ S
      · simp only [P, ContinuousLinearMap.flip_apply, hgD_eq x y hx hy, g, hM,
          cliffordMulCoord_apply]
      · simp [image_eq_zero_of_notMem_tsupport hy, P]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  have hFint : Integrable (fun p : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) =>
      𝔈 n (Ψ p.1 * (ckPolyFundamentalSolution n k (p.1 - p.2) * ρ p.2))) (volume.prod volume) := by
    simp only [hF]
    refine (hP.norm.const_mul (‖M‖ * max C 0)).mono'
      (M.continuous₂.comp_aestronglyMeasurable₂
        (hΨ.comp continuous_fst).aestronglyMeasurable hP.aestronglyMeasurable)
      (.of_forall fun p => ?_)
    calc ‖M (𝔈 n (Ψ p.1)) (P p)‖ ≤ ‖M‖ * ‖𝔈 n (Ψ p.1)‖ * ‖P p‖ := M.le_opNorm₂ _ _
      _ ≤ ‖M‖ * max C 0 * ‖P p‖ := by gcongr; exact hC0 _
  -- the left side, `x` by `x`
  have hleft : ∀ᵐ x, 𝔈 n (Ψ x * ckNewtonianPotential k ρ x) =
      ∫ y, 𝔈 n (Ψ x * (ckPolyFundamentalSolution n k (x - y) * ρ y)) := by
    filter_upwards [hP.prod_right_ae] with x hx
    by_cases hxK : x ∈ K
    · have hint : Integrable fun y => 𝔈 n (ckPolyFundamentalSolution n k (x - y) * ρ y) := by
        refine hx.congr (.of_forall fun y => ?_)
        by_cases hy : y ∈ S
        · simp only [P, ContinuousLinearMap.flip_apply, hgD_eq x y hxK hy, g, hM,
            cliffordMulCoord_apply]
        · simp [image_eq_zero_of_notMem_tsupport hy, P]
      rw [← cliffordMulCoord_apply, coords_ckNewtonianPotential, ← hM,
        ← (M (𝔈 n (Ψ x))).integral_comp_comm hint]
      simp only [hM, cliffordMulCoord_apply]
    · simp [image_eq_zero_of_notMem_tsupport hxK]
  rw [integral_congr_ae hleft, integral_integral_swap hFint]
  rw [← integral_smul]
  refine integral_congr_ae (.of_forall fun y => ?_)
  -- the inner integral is the right-handed representation of `ψ` at `y`
  have hrep := ckCoords_eq_integral_right_of_hasCompactSupport k hψ hψc y
  have hsym : ∀ x, ckPolyFundamentalSolution n k (y - x) =
      (-1 : ℝ) ^ (k + 1) • ckPolyFundamentalSolution n k (x - y) := fun x => by
    rw [show y - x = -(x - y) by abel, ckPolyFundamentalSolution_neg]
  simp only [hsym, mul_smul_comm, map_smul] at hrep
  rw [integral_smul] at hrep
  have hint : Integrable fun x => 𝔈 n (Ψ x * ckPolyFundamentalSolution n k (x - y)) := by
    have h := integrableOn_bilin_continuousOn (n := n) M.flip
      (((locallyIntegrable_comp_sub_right (locallyIntegrable_ckPolyFundamentalSolution (n := n) k)
        y).integrableOn_isCompact hΨc)) hΨ.continuousOn hΨc hΨc.measurableSet subset_rfl
    rw [integrableOn_iff_integrable_of_support_subset] at h
    · refine h.congr (.of_forall fun x => ?_)
      simp only [ContinuousLinearMap.flip_apply, hM, cliffordMulCoord_apply]
    · intro x hx
      by_contra hxK
      exact hx (by simp [image_eq_zero_of_notMem_tsupport hxK])
  have hcomm := (M.flip (𝔈 n (ρ y))).integral_comp_comm hint
  simp only [ContinuousLinearMap.flip_apply] at hcomm
  calc ∫ x, 𝔈 n (Ψ x * (ckPolyFundamentalSolution n k (x - y) * ρ y))
      = ∫ x, M (𝔈 n (Ψ x * ckPolyFundamentalSolution n k (x - y))) (𝔈 n (ρ y)) := by
        refine integral_congr_ae (.of_forall fun x => ?_)
        simp only [hM, cliffordMulCoord_apply, mul_assoc]
    _ = M (∫ x, 𝔈 n (Ψ x * ckPolyFundamentalSolution n k (x - y))) (𝔈 n (ρ y)) := hcomm
    _ = (-1 : ℝ) ^ (k + 1) • 𝔈 n (ψ y * ρ y) := by
        have h1 : ∫ x, 𝔈 n (Ψ x * ckPolyFundamentalSolution n k (x - y)) =
            (-1 : ℝ) ^ (k + 1) • 𝔈 n (ψ y) := by
          rw [hrep, smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul]
        rw [h1, map_smul]
        simp [hM, cliffordMulCoord_apply]

/-- **`|φ(x)| ≤ C (|x| − R)^{k−n} ∫|ρ|`** for `|x| > R`, `ρ` vanishing off the ball `|y| ≤ R` and
`k < n`. -/
theorem exists_norm_ckNewtonianPotential_le {k : ℕ} (hk : k < n) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {ρ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} {R : ℝ},
      Integrable (fun y => 𝔈 n (ρ y)) → (∀ y, R < euclideanNorm y → ρ y = 0) →
      ∀ x, R < euclideanNorm x → ‖𝔈 n (ckNewtonianPotential k ρ x)‖ ≤
        A * (euclideanNorm x - R) ^ ((k : ℝ) - n) * ∫ y, ‖𝔈 n (ρ y)‖ := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_ckPolyFundamentalSolution_le (n := n) k
  set M := cliffordMulCoord n with hM
  refine ⟨‖M‖ * C, by positivity, fun {ρ R} hρ hsupp x hx => ?_⟩
  have hs : (k : ℝ) - n ≤ 0 := sub_nonpos.2 (by exact_mod_cast hk.le)
  rw [coords_ckNewtonianPotential]
  refine (norm_integral_le_of_norm_le (hρ.norm.const_mul
    (‖M‖ * C * (euclideanNorm x - R) ^ ((k : ℝ) - n))) (.of_forall fun y => ?_)).trans
    (le_of_eq (integral_const_mul _ _))
  by_cases hy : R < euclideanNorm y
  · rw [hsupp y hy]
    simp
  push Not at hy
  have hxy : euclideanNorm x - R ≤ euclideanNorm (x - y) := by
    have := euclideanNorm_add_le (x - y) y
    rw [sub_add_cancel] at this
    linarith
  rw [← cliffordMulCoord_apply, ← hM]
  calc ‖M (𝔈 n (ckPolyFundamentalSolution n k (x - y))) (𝔈 n (ρ y))‖
      ≤ ‖M‖ * ‖𝔈 n (ckPolyFundamentalSolution n k (x - y))‖ * ‖𝔈 n (ρ y)‖ := M.le_opNorm₂ _ _
    _ ≤ ‖M‖ * (C * euclideanNorm (x - y) ^ ((k : ℝ) - n)) * ‖𝔈 n (ρ y)‖ := by gcongr; exact hC _
    _ ≤ ‖M‖ * (C * (euclideanNorm x - R) ^ ((k : ℝ) - n)) * ‖𝔈 n (ρ y)‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos (by linarith) hxy hs) hC0) (by positivity))
          (norm_nonneg _)
    _ = ‖M‖ * C * (euclideanNorm x - R) ^ ((k : ℝ) - n) * ‖𝔈 n (ρ y)‖ := by ring

/-- **The Newtonian potential vanishes at infinity for `k < n`** [BP82, Property 1]: for `ρ`
integrable and vanishing off a compact set, `φ(x) → 0` as `|x| → ∞`. -/
theorem tendsto_ckNewtonianPotential_cocompact {k : ℕ} (hk : k < n)
    {ρ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hρ : Integrable (fun y => 𝔈 n (ρ y))) (hρc : HasCompactSupport ρ) :
    Tendsto (fun x => 𝔈 n (ckNewtonianPotential k ρ x)) (cocompact _) (𝓝 0) := by
  obtain ⟨A, hA0, hA⟩ := exists_norm_ckNewtonianPotential_le (n := n) hk
  obtain ⟨B, hB⟩ := hρc.isCompact.exists_bound_of_continuousOn
    continuous_euclideanNorm.continuousOn
  have hsupp : ∀ y, B < euclideanNorm y → ρ y = 0 := fun y hy => by
    by_contra h
    have := hB y (subset_tsupport _ h)
    rw [Real.norm_eq_abs, abs_of_nonneg (euclideanNorm_nonneg y)] at this
    linarith
  have hnorm : Tendsto (fun x : EuclideanPoint (n + 1) => euclideanNorm x) (cocompact _) atTop :=
    tendsto_atTop_mono norm_le_euclideanNorm tendsto_norm_cocompact_atTop
  have hs : 0 < (n : ℝ) - k := sub_pos.2 (by exact_mod_cast hk)
  have hlim : Tendsto (fun x : EuclideanPoint (n + 1) =>
      A * (euclideanNorm x - B) ^ ((k : ℝ) - n) * ∫ y, ‖𝔈 n (ρ y)‖) (cocompact _) (𝓝 0) := by
    have h := ((tendsto_rpow_neg_atTop hs).comp (tendsto_atTop_add_const_right _ (-B) hnorm))
    have h' := (h.const_mul A).mul_const (∫ y, ‖𝔈 n (ρ y)‖)
    simp only [mul_zero, zero_mul] at h'
    refine h'.congr fun x => ?_
    simp only [Function.comp_apply, neg_sub, ← sub_eq_add_neg]
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [hnorm.eventually_gt_atTop B] with x hx
  exact hA hρ hsupp x hx

/-- **[BP82, 5.1]**: on a bounded `Ω`, the Newtonian potential of the extension `f̃` of
`f ∈ L₁(Ω; A)` by `0` is a weak solution of `D^{k+1}u = f` in `Ω`. -/
theorem integral_ckPointRightDirac_iterate_mul_ckNewtonianPotential_indicator (k : ℕ)
    {Ω : Set (EuclideanPoint (n + 1))} (hΩ : Bornology.IsBounded Ω) (hΩm : MeasurableSet Ω)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : IntegrableOn (fun y => 𝔈 n (f y)) Ω)
    {ψ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hψ : ContDiff ℝ (k + 1 : ℕ) (fun y => 𝔈 n (ψ y))) (hψc : HasCompactSupport ψ)
    (hψΩ : tsupport ψ ⊆ Ω) :
    ∫ x, 𝔈 n ((ckPointRightDirac^[k + 1] ψ) x * ckNewtonianPotential k (Ω.indicator f) x) =
      (-1 : ℝ) ^ (k + 1) • ∫ y, 𝔈 n (ψ y * f y) := by
  have hint : Integrable fun y => 𝔈 n (Ω.indicator f y) := by
    have h := (integrable_indicator_iff hΩm).2 hf
    refine h.congr (.of_forall fun y => ?_)
    by_cases hy : y ∈ Ω <;> simp [hy]
  have hc : HasCompactSupport (Ω.indicator f) :=
    HasCompactSupport.intro' hΩ.isCompact_closure isClosed_closure fun y hy =>
      indicator_of_notMem (fun h => hy (subset_closure h)) _
  rw [integral_ckPointRightDirac_iterate_mul_ckNewtonianPotential k hint hc hψ hψc]
  congr 1
  refine integral_congr_ae (.of_forall fun y => ?_)
  by_cases hy : y ∈ Ω
  · simp [hy]
  · have : ψ y = 0 := image_eq_zero_of_notMem_tsupport fun h => hy (hψΩ h)
    simp [hy, this]

/-- **A weak solution of `D^{k+1}u = f` in `Ω`** [BP82, 3.2 (ii)]: `∫ (ψ(−D)^{k+1}) u = ∫ ψ f` for
every `ψ` of class `C^{k+1}` with compact support in `Ω`. -/
def IsCKWeakSolution (k : ℕ) (Ω : Set (EuclideanPoint (n + 1)))
    (u f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n) : Prop :=
  ∀ ψ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n,
    ContDiff ℝ (k + 1 : ℕ) (fun y => 𝔈 n (ψ y)) → HasCompactSupport ψ → tsupport ψ ⊆ Ω →
      ∫ x, 𝔈 n ((ckPointRightDirac^[k + 1] ψ) x * u x) =
        (-1 : ℝ) ^ (k + 1) • ∫ x, 𝔈 n (ψ x * f x)

/-- [BP82, Property 3]: the Newtonian potential is a weak solution of `D^{k+1}u = ρ` in
`ℝ^{n+1}`. -/
theorem isCKWeakSolution_ckNewtonianPotential (k : ℕ)
    {ρ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hρ : Integrable (fun y => 𝔈 n (ρ y))) (hρc : HasCompactSupport ρ) :
    IsCKWeakSolution k univ (ckNewtonianPotential k ρ) ρ := fun _ hψ hψc _ =>
  integral_ckPointRightDirac_iterate_mul_ckNewtonianPotential k hρ hρc hψ hψc

/-- [BP82, 5.1]: on a bounded `Ω`, `E ∗ f̃` is a weak solution of `D^{k+1}u = f` in `Ω`. -/
theorem isCKWeakSolution_ckNewtonianPotential_indicator (k : ℕ)
    {Ω : Set (EuclideanPoint (n + 1))} (hΩ : Bornology.IsBounded Ω) (hΩm : MeasurableSet Ω)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : IntegrableOn (fun y => 𝔈 n (f y)) Ω) :
    IsCKWeakSolution k Ω (ckNewtonianPotential k (Ω.indicator f)) f := fun _ hψ hψc hψΩ =>
  integral_ckPointRightDirac_iterate_mul_ckNewtonianPotential_indicator k hΩ hΩm hf hψ hψc hψΩ

/-- **`|a^μ − b^μ| ≤ |a − b|^μ`** for `a, b ≥ 0` and `0 ≤ μ ≤ 1` [BP82, Lemma 4.15]. -/
theorem abs_rpow_sub_rpow_le {a b μ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hμ : 0 ≤ μ) (hμ1 : μ ≤ 1) :
    |a ^ μ - b ^ μ| ≤ |a - b| ^ μ := by
  wlog hab : b ≤ a generalizing a b
  · rw [abs_sub_comm, abs_sub_comm a]; exact this hb ha (le_of_not_ge hab)
  have h := Real.rpow_add_le_add_rpow hb (sub_nonneg.2 hab) hμ hμ1
  rw [add_sub_cancel] at h
  rw [abs_of_nonneg (sub_nonneg.2 (Real.rpow_le_rpow hb hab hμ)), abs_of_nonneg (sub_nonneg.2 hab)]
  linarith

end CliffordAnalysis
