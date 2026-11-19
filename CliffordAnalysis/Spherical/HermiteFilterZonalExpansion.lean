/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Spherical.HermiteFilterCliffordExpansion
public import CliffordAnalysis.Smooth.ZonalMonogenic

/-!
# The filter functions in the zonal monogenics of [BDeSS03, §5]

`Spherical/HermiteFilterCliffordExpansion.lean` proves the expansions of [BDeSS03, §5]
(pp. 11–14) for any family `Z_{k,s}(u, ·)` of right monogenic Clifford polynomials, homogeneous of
degree `k − s`, with `(1/k!)⟨u, x⟩ᵏ = ∑ₛ uˢ Z_{k,s}(u, x) xˢ`. This file supplies the source's
`Z_{k,s}` — `fischerZonalMonogenic` of `Smooth/ZonalMonogenic.lean` — and states the expansions
with it, `m ≥ 3`.

## Main results

* `weightedHomogenizationPolynomial`, `fischerZonalPolynomial` — for fixed `u`, `x ↦ Z_{k,s}(u, x)`
  as a Clifford polynomial: `cliffordPolynomialRealize_fischerZonalPolynomial`, homogeneous of
  degree `k − s` (`fischerZonalPolynomial_mem_homogeneous`) and right monogenic
  (`polynomialRightMonogenic_fischerZonalPolynomial`);
* `cliffordSmooth_ι_pow_mul_fischerZonalMonogenic` — `u ↦ uˢ Z_{k,s}(u, x)` is smooth;
* `zonal_gaussianDirectionalTerm_eq_sum_cliffordPolynomialDiffOp`,
  `zonal_gaussianDirectionalTerm_eq_sum_smoothRightDirac` — **(4)** with the source's `Z_{k,s}`;
* `zonal_gaussianDirectionalTerm_eq_sum_smoothRightDirac_gaussian`,
  `zonal_gaussianDirectionalTerm_eq_sum_cliffordHermiteFactorBar`,
  `zonal_gaussianDirectionalTerm_inv_smul_eq_sum` — the decompositions of pp. 12–13, constant `1`;
* `zonal_hermiteFilterMulti_smul_one_eq_sum` — the final formula of p. 14, with the constant
  `1/((2π)^{m/2} σ^{m+i₁})`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ContDiff

open ClassicalAnalysis Finset

namespace CliffordAnalysis

variable {m : ℕ}

/-! ### `x ↦ Z_{k,s}(u, x)` as a Clifford polynomial -/

/-- `H_k f(q, P) = ∑_j f_{k−2j} q^{k−2j} Pʲ` with real polynomials `q`, `P` substituted. -/
def weightedHomogenizationPolynomial (k : ℕ) (f : Polynomial ℝ) (q P : MvPolynomial (Fin m) ℝ) :
    MvPolynomial (Fin m) ℝ :=
  ∑ j ∈ range (k / 2 + 1), MvPolynomial.C (f.coeff (k - 2 * j)) * q ^ (k - 2 * j) * P ^ j

/-- Evaluation of `H_k f(q, P)`. -/
theorem eval_weightedHomogenizationPolynomial (k : ℕ) (f : Polynomial ℝ)
    (q P : MvPolynomial (Fin m) ℝ) (x : EuclideanPoint m) :
    MvPolynomial.eval x (weightedHomogenizationPolynomial k f q P) =
      weightedHomogenization k f (MvPolynomial.eval x q) (MvPolynomial.eval x P) := by
  simp [weightedHomogenizationPolynomial, weightedHomogenization]

/-- `H_k f(q, P)` is homogeneous of degree `k` for `q` of degree `1`, `P` of degree `2`. -/
theorem isHomogeneous_weightedHomogenizationPolynomial (k : ℕ) (f : Polynomial ℝ)
    {q P : MvPolynomial (Fin m) ℝ} (hq : q.IsHomogeneous 1) (hP : P.IsHomogeneous 2) :
    (weightedHomogenizationPolynomial k f q P).IsHomogeneous k := by
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun j hj => ?_
  rw [Finset.mem_range] at hj
  have h := (((MvPolynomial.isHomogeneous_C _ (f.coeff (k - 2 * j))).mul
    (hq.pow (k - 2 * j))).mul (hP.pow j))
  rwa [show 0 + 1 * (k - 2 * j) + 2 * j = k by omega] at h

/-- `H_k 0 = 0`. -/
theorem weightedHomogenizationPolynomial_zero (k : ℕ) (q P : MvPolynomial (Fin m) ℝ) :
    weightedHomogenizationPolynomial k 0 q P = 0 := by
  simp [weightedHomogenizationPolynomial]

/-- The polynomial `|u|²|x|²` in `x`. -/
def zonalNormSqPolynomial (u : EuclideanPoint m) : MvPolynomial (Fin m) ℝ :=
  MvPolynomial.C (euclideanNormSq u) * scalarRadiusSq m

/-- Evaluation of `|u|²|x|²`. -/
theorem eval_zonalNormSqPolynomial (u x : EuclideanPoint m) :
    MvPolynomial.eval x (zonalNormSqPolynomial u) = euclideanNormSq u * euclideanNormSq x := by
  simp [zonalNormSqPolynomial, scalarRadiusSq, ClassicalAnalysis.polyRadiusSq, euclideanNormSq]

/-- `⟨u, x⟩` is homogeneous of degree `1`. -/
theorem isHomogeneous_innerPolynomial (u : EuclideanPoint m) :
    (innerPolynomial u).IsHomogeneous 1 :=
  MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ => MvPolynomial.isHomogeneous_C_mul_X _ j

/-- `|u|²|x|²` is homogeneous of degree `2`. -/
theorem isHomogeneous_zonalNormSqPolynomial (u : EuclideanPoint m) :
    (zonalNormSqPolynomial u).IsHomogeneous 2 := by
  have h := (MvPolynomial.isHomogeneous_C _ (euclideanNormSq u)).mul
    (ClassicalAnalysis.isHomogeneous_polyRadiusSq (𝕜 := ℝ) (n := m))
  rwa [zero_add] at h

/-- `u ∧ x = ∑ⱼ xⱼ (u ∧ eⱼ)`. -/
theorem wedgeBivector_eq_sum_right (u x : EuclideanPoint m) :
    wedgeBivector u x = ∑ j, x j • wedgeBivector u (Pi.single j 1) := by
  have hx : x = ∑ j, x j • (Pi.single j (1 : ℝ) : EuclideanPoint m) := by
    funext i
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hx]
  simp only [wedgeBivector, map_sum, map_smul, Finset.mul_sum, Finset.sum_mul, smul_mul_assoc,
    mul_smul_comm, ← Finset.sum_sub_distrib, ← smul_sub, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_comm]

/-- **`x ↦ Z_{k,s}(u, x)` as a Clifford polynomial**: the zonal form of
`fischerZonalMonogenic_eq` with `⟨u, x⟩` and `|u|²|x|²` as polynomials in `x`. -/
def fischerZonalPolynomial (m k s : ℕ) (u : EuclideanPoint m) : CliffordPolynomial m :=
  CliffordPolynomial.ofMvPolynomial (weightedHomogenizationPolynomial (k - s)
      (Polynomial.C (fischerZonalDenominator m s (k - s))⁻¹ * zonalScalarPolynomial m (k - s))
      (innerPolynomial u) (zonalNormSqPolynomial u)) +
    ∑ j, CliffordPolynomial.tmul (wedgeBivector u (Pi.single j 1))
      (weightedHomogenizationPolynomial (k - s - 1)
        (Polynomial.C (fischerZonalDenominator m s (k - s))⁻¹ * zonalBivectorPolynomial m (k - s))
        (innerPolynomial u) (zonalNormSqPolynomial u) * MvPolynomial.X j)

/-- **The realization is `Z_{k,s}(u, ·)`**. -/
theorem cliffordPolynomialRealize_fischerZonalPolynomial (k s : ℕ) (u x : EuclideanPoint m) :
    cliffordPolynomialRealize m (fischerZonalPolynomial m k s u) x =
      fischerZonalMonogenic m k s u x := by
  rw [fischerZonalMonogenic_eq, fischerZonalPolynomial, map_add, map_sum, Pi.add_apply,
    Finset.sum_apply, CliffordPolynomial.ofMvPolynomial, cliffordPolynomialRealize_tmul,
    eval_weightedHomogenizationPolynomial, eval_innerPolynomial, eval_zonalNormSqPolynomial,
    Algebra.algebraMap_eq_smul_one, wedgeBivector_eq_sum_right, Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [cliffordPolynomialRealize_tmul, MvPolynomial.eval_mul, MvPolynomial.eval_X,
    eval_weightedHomogenizationPolynomial, eval_innerPolynomial, eval_zonalNormSqPolynomial,
    smul_smul]
  rfl

/-- `x ↦ Z_{k,s}(u, x)` is homogeneous of degree `k − s`. -/
theorem fischerZonalPolynomial_mem_homogeneous (k s : ℕ) (u : EuclideanPoint m) :
    fischerZonalPolynomial m k s u ∈ homogeneousCliffordSubmodule m (k - s) := by
  refine Submodule.add_mem _ (CliffordPolynomial.ofMvPolynomial_mem_homogeneous
    (isHomogeneous_weightedHomogenizationPolynomial _ _ (isHomogeneous_innerPolynomial u)
      (isHomogeneous_zonalNormSqPolynomial u))) (Submodule.sum_mem _ fun j _ => ?_)
  rcases Nat.eq_zero_or_pos (k - s) with h | h
  · rw [h, zonalBivectorPolynomial_zero, mul_zero, weightedHomogenizationPolynomial_zero,
      zero_mul, CliffordPolynomial.tmul_zero]
    exact Submodule.zero_mem _
  · refine CliffordPolynomial.tmul_mem_homogeneous _ ?_
    have hh := (isHomogeneous_weightedHomogenizationPolynomial (k - s - 1)
      (Polynomial.C (fischerZonalDenominator m s (k - s))⁻¹ * zonalBivectorPolynomial m (k - s))
      (isHomogeneous_innerPolynomial u) (isHomogeneous_zonalNormSqPolynomial u)).mul
        (MvPolynomial.isHomogeneous_X ℝ j)
    rwa [show k - s - 1 + 1 = k - s by omega] at hh

/-- `x ↦ Z_{k,s}(u, x)` is right monogenic, as a polynomial. -/
theorem polynomialRightMonogenic_fischerZonalPolynomial (k s : ℕ) (u : EuclideanPoint m) :
    PolynomialRightMonogenic (fischerZonalPolynomial m k s u) := by
  apply cliffordPolynomialRealize_injective m
  rw [← smoothRightDirac_cliffordPolynomialRealize, map_zero]
  have h : cliffordPolynomialRealize m (fischerZonalPolynomial m k s u) =
      fun x => fischerZonalMonogenic m k s u x :=
    funext (cliffordPolynomialRealize_fischerZonalPolynomial k s u)
  rw [h, smoothRightDirac_fischerZonalMonogenic]

/-- **The Fischer decomposition with the polynomials** `Z_{k,s}(u, ·)`, `m ≥ 3`, in the form of the
hypotheses of `Spherical/HermiteFilterCliffordExpansion.lean`. -/
theorem fischerZonalPolynomial_decomposition (hm : 3 ≤ m) (k : ℕ) (u x : EuclideanPoint m) :
    ((k.factorial : ℝ)⁻¹ * (∑ j, u j * x j) ^ k) • (1 : EuclideanCliffordAlgebra m) =
      ∑ s ∈ range (k + 1), CliffordAlgebra.ι (euclideanQuadraticForm m) u ^ s *
        cliffordPolynomialRealize m (fischerZonalPolynomial m k s u) x *
          CliffordAlgebra.ι (euclideanQuadraticForm m) x ^ s := by
  simp only [cliffordPolynomialRealize_fischerZonalPolynomial]
  rw [sum_ι_pow_mul_fischerZonalMonogenic_mul_ι_pow hm, Algebra.algebraMap_eq_smul_one,
    div_eq_inv_mul]
  rfl

/-- `u ↦ uˢ Z_{k,s}(u, x)` is smooth: `Z_{k,s}(u, x)` is the reversed polynomial
`Z_{k,s}(x, ·)~` evaluated at `u`. -/
theorem cliffordSmooth_ι_pow_mul_fischerZonalMonogenic (k s : ℕ) (x : EuclideanPoint m) :
    CliffordSmooth fun u => CliffordAlgebra.ι (euclideanQuadraticForm m) u ^ s *
      fischerZonalMonogenic m k s u x := by
  have h : (fun u => CliffordAlgebra.ι (euclideanQuadraticForm m) u ^ s *
      fischerZonalMonogenic m k s u x) = cliffordPolynomialRealize m
        (cliffordPositionPolynomial m ^ s *
          polynomialReverse (fischerZonalPolynomial m k s x)) := by
    funext u
    rw [cliffordPolynomialRealize_mul,
      cliffordPolynomialRealize_cliffordPositionPolynomial_pow,
      ← smoothReverse_cliffordPolynomialRealize, smoothReverse,
      cliffordPolynomialRealize_fischerZonalPolynomial, reverse_fischerZonalMonogenic]
  rw [h]
  exact cliffordPolynomialRealize_smooth _

/-! ### The expansions with the source's `Z_{k,s}` -/

/-- **(4), first line** [BDeSS03, §5, (4)], p. 11, with the source's `Z_{k,s}`, `m ≥ 3`:
`F_k(u; x) = ∑ₛ uˢ Z_{k,s}(u, ∂ₓ) ∂ₓˢ V(x)`. -/
theorem zonal_gaussianDirectionalTerm_eq_sum_cliffordPolynomialDiffOp (hm : 3 ≤ m) (k : ℕ)
    (u x : EuclideanPoint m) :
    gaussianDirectionalTerm k u x • (1 : EuclideanCliffordAlgebra m) =
      ∑ s ∈ range (k + 1), CliffordAlgebra.ι (euclideanQuadraticForm m) u ^ s *
        cliffordPolynomialDiffOp (fischerZonalPolynomial m k s u)
          (smoothDirac^[s] fun y => gaussian y • (1 : EuclideanCliffordAlgebra m)) x :=
  gaussianDirectionalTerm_eq_sum_cliffordPolynomialDiffOp
    (fischerZonalPolynomial_decomposition hm k u) x

/-- **(4), second line** [BDeSS03, §5, (4)], p. 11, with the source's `Z_{k,s}`, `m ≥ 3`:
`F_k(u; x) = ∑ₛ uˢ (Z_{k,s}(u, ∂ₓ) V(x)) ∂ₓˢ`. -/
theorem zonal_gaussianDirectionalTerm_eq_sum_smoothRightDirac (hm : 3 ≤ m) (k : ℕ)
    (u x : EuclideanPoint m) :
    gaussianDirectionalTerm k u x • (1 : EuclideanCliffordAlgebra m) =
      ∑ s ∈ range (k + 1), CliffordAlgebra.ι (euclideanQuadraticForm m) u ^ s *
        smoothRightDirac^[s] (cliffordPolynomialDiffOp (fischerZonalPolynomial m k s u)
          fun y => gaussian y • (1 : EuclideanCliffordAlgebra m)) x :=
  gaussianDirectionalTerm_eq_sum_smoothRightDirac (fischerZonalPolynomial_decomposition hm k u) x

/-- **(4) with the Proposition** [BDeSS03, §5], p. 12, constant corrected to `1`, `m ≥ 3`:
`F_k(u; x) = ∑ₛ (−1)^{k−s} uˢ (Z_{k,s}(u, x) V(x)) ∂ₓˢ`. -/
theorem zonal_gaussianDirectionalTerm_eq_sum_smoothRightDirac_gaussian (hm : 3 ≤ m) (k : ℕ)
    (u x : EuclideanPoint m) :
    gaussianDirectionalTerm k u x • (1 : EuclideanCliffordAlgebra m) =
      ∑ s ∈ range (k + 1), (-1 : ℝ) ^ (k - s) •
        (CliffordAlgebra.ι (euclideanQuadraticForm m) u ^ s *
          smoothRightDirac^[s] (fun y => fischerZonalMonogenic m k s u y *
            algebraMap ℝ (EuclideanCliffordAlgebra m) (gaussian y)) x) := by
  have h := gaussianDirectionalTerm_eq_sum_smoothRightDirac_gaussian
    (fischerZonalPolynomial_decomposition hm k u)
    (fun s _ => fischerZonalPolynomial_mem_homogeneous k s u)
    (fun s _ => polynomialRightMonogenic_fischerZonalPolynomial k s u) x
  simpa only [cliffordPolynomialRealize_fischerZonalPolynomial] using h

/-- **The decomposition** [BDeSS03, §5], p. 13, constant corrected to `1`, `m ≥ 3`:
`F_k(u; x) = ∑ₛ (−1)^{k−s} uˢ Z_{k,s}(u, x) H̄_{s,k−s}(x) V(x)`. -/
theorem zonal_gaussianDirectionalTerm_eq_sum_cliffordHermiteFactorBar (hm : 3 ≤ m) (k : ℕ)
    (u x : EuclideanPoint m) :
    gaussianDirectionalTerm k u x • (1 : EuclideanCliffordAlgebra m) =
      ∑ s ∈ range (k + 1), (-1 : ℝ) ^ (k - s) •
        (CliffordAlgebra.ι (euclideanQuadraticForm m) u ^ s * fischerZonalMonogenic m k s u x *
          cliffordHermiteFactorBar s (k - s) x *
            algebraMap ℝ (EuclideanCliffordAlgebra m) (gaussian x)) := by
  have h := gaussianDirectionalTerm_eq_sum_cliffordHermiteFactorBar
    (fischerZonalPolynomial_decomposition hm k u)
    (fun s _ => fischerZonalPolynomial_mem_homogeneous k s u)
    (fun s _ => polynomialRightMonogenic_fischerZonalPolynomial k s u) x
  simpa only [cliffordPolynomialRealize_fischerZonalPolynomial] using h

/-- **The rescaled decomposition** [BDeSS03, §5], p. 13, constant corrected to `1`, `m ≥ 3`:
`F_k(u; x/σ) = σ⁻ᵏ ∑ₛ (−1)^{k−s} σˢ uˢ Z_{k,s}(u, x) H̄_{s,k−s}(x/σ) V^σ(x)`. -/
theorem zonal_gaussianDirectionalTerm_inv_smul_eq_sum (hm : 3 ≤ m) (k : ℕ)
    (u : EuclideanPoint m) {σ : ℝ} (hσ : σ ≠ 0) (x : EuclideanPoint m) :
    gaussianDirectionalTerm k u (σ⁻¹ • x) • (1 : EuclideanCliffordAlgebra m) =
      (σ ^ k)⁻¹ • ∑ s ∈ range (k + 1), ((-1 : ℝ) ^ (k - s) * σ ^ s) •
        (CliffordAlgebra.ι (euclideanQuadraticForm m) u ^ s * fischerZonalMonogenic m k s u x *
          cliffordHermiteFactorBar s (k - s) (σ⁻¹ • x) *
            algebraMap ℝ (EuclideanCliffordAlgebra m) (gaussian (σ⁻¹ • x))) := by
  have h := gaussianDirectionalTerm_inv_smul_eq_sum
    (fischerZonalPolynomial_decomposition hm k u)
    (fun s _ => fischerZonalPolynomial_mem_homogeneous k s u)
    (fun s _ => polynomialRightMonogenic_fischerZonalPolynomial k s u) hσ x
  simpa only [cliffordPolynomialRealize_fischerZonalPolynomial] using h

/-- **The decomposition of the classical filter functions into the generalized Clifford–Hermite
polynomials** [BDeSS03, §5], p. 14, with the source's `Z_{i₁,s}`, `m ≥ 3`, and the corrected
constant: for `|α| = i₁`, `D_α^{√2σ}(x) = 1/((2π)^{m/2} σ^{m+i₁}) (α!)^{−1/2}
∑ₛ (−1)^{i₁−s} σˢ ∂_u^α(uˢ Z_{i₁,s}(u, x)) H̄_{s,i₁−s}(x/σ) V^σ(x)`, the `u`-derivative at any
`v`. -/
theorem zonal_hermiteFilterMulti_smul_one_eq_sum (hm : 3 ≤ m) {σ : ℝ} (hσ : 0 < σ)
    (α : Fin m → ℕ) {i : ℕ} (hi : ∑ j, α j = i) (x v : EuclideanPoint m) :
    hermiteFilterMulti (√2 * σ) α (WithLp.toLp 2 x) • (1 : EuclideanCliffordAlgebra m) =
      (1 / ((2 * Real.pi) ^ ((m : ℝ) / 2) * σ ^ (m + i))) •
        (1 / √(∏ j, ((α j).factorial : ℝ))) • ∑ s ∈ range (i + 1), ((-1 : ℝ) ^ (i - s) * σ ^ s) •
          (smoothPartialMulti α (fun u => CliffordAlgebra.ι (euclideanQuadraticForm m) u ^ s *
            fischerZonalMonogenic m i s u x) v *
              cliffordHermiteFactorBar s (i - s) (σ⁻¹ • x) *
                algebraMap ℝ (EuclideanCliffordAlgebra m) (gaussian (σ⁻¹ • x))) := by
  have h := hermiteFilterMulti_smul_one_eq_sum hσ α hi
    (Z := fun u s => fischerZonalPolynomial m i s u)
    (fun u => fischerZonalPolynomial_decomposition hm i u)
    (fun u s _ => fischerZonalPolynomial_mem_homogeneous i s u)
    (fun u s _ => polynomialRightMonogenic_fischerZonalPolynomial i s u) x
    (fun s _ => by
      simpa only [cliffordPolynomialRealize_fischerZonalPolynomial] using
        cliffordSmooth_ι_pow_mul_fischerZonalMonogenic i s x) v
  simpa only [cliffordPolynomialRealize_fischerZonalPolynomial] using h

end CliffordAnalysis
