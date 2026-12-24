/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.AnalyticFunctional.DualFischerSeries
public import ClassicalAnalysis.Calculus.PolydiscTaylor

/-!
# Holomorphic functions near a polydisc are Fischer-summable

`AnalyticFunctional/DualFischerSeries.lean` sums [Som08]'s dual Fischer decomposition
`G[f] = ∑ₖ (∂ᵤᵏ Mₖ(G))[f]` for `G` of exponential type `R` and `f = ∑_d f_d` with
`∑_d (d + 1) Rᵈ ‖f_d‖/√d! < ∞` in the Fischer norm. This file proves that the analytic functions
of the paper satisfy that hypothesis: a function `F` with values in the complexified Clifford
coordinates, holomorphic on the closed polydisc `D̄(0, ρ)` of radius `ρ > R`, restricts on `ℝ^m`
(real parts) to `∑_d f_d`, `f_d` the degree-`d` Taylor polynomial with Clifford coefficients, and
Cauchy's estimate `|c_α| ≤ M/ρ^{|α|}` (`norm_germCoeff_le`) gives
`‖f_d‖ ≤ 2ᵐ (d + 1)ᵐ M √d!/ρᵈ`.

* `coeffHomogeneousPart` — `f_d = ∑_{|α| = d} c_α xᵅ` for a family `c_α ∈ ℝ_m`;
* `sqrt_fischerScalarForm_coeffHomogeneousPart_le`, `summable_coeffHomogeneousPart` — the Fischer
  bound and the Fischer summability for `R < ρ`;
* `hasSum_coeffHomogeneousPart` — `∑_d f_d(x) = ∑_α c_α xᵅ`, regrouped by degree;
* `holomorphicCliffordCoeff`, `hasSum_holomorphicCliffordCoeff` — the real Taylor coefficients
  of a holomorphic `F`, and `∑_d f_d(x) = Re F(x)` on the real points of the open polydisc;
* `exists_isFischerExpType_of_compactBound` — a functional bounded by `C sup_K |p|` on a compact
  `K` is of exponential type `R` for some `R ≥ 0` with `K ⊆ B̄(0, R)`.
-/

@[expose] public section

noncomputable section

open MvPolynomial Finset Filter Topology

namespace CliffordAnalysis

open ClassicalAnalysis

variable {m : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv m

/-- The **homogeneous part of degree `d`** `f_d = ∑_{|α| = d} c_α xᵅ` of a coefficient family
`c_α ∈ ℝ_m`. -/
def coeffHomogeneousPart (c : (Fin m →₀ ℕ) → EuclideanCliffordAlgebra m) (d : ℕ) :
    CliffordPolynomial m :=
  ∑ α ∈ degreeIndices m d, CliffordPolynomial.tmul (c α) (monomial α 1)

/-- `f_d ∈ P_d`. -/
theorem coeffHomogeneousPart_mem (c : (Fin m →₀ ℕ) → EuclideanCliffordAlgebra m) (d : ℕ) :
    coeffHomogeneousPart c d ∈ homogeneousCliffordSubmodule m d :=
  Submodule.sum_mem _ fun _ hα => CliffordPolynomial.tmul_mem_homogeneous _
    (isHomogeneous_monomial _ (mem_degreeIndices.mp hα))

private theorem card_degreeIndices_le (d : ℕ) :
    ((degreeIndices m d).card : ℝ) ≤ ((d : ℝ) + 1) ^ m := by
  have h : (degreeIndices m d).card ≤ (d + 1) ^ m := by
    rw [degreeIndices, Finset.card_map]
    refine (Finset.card_le_card (t := Fintype.piFinset fun _ : Fin m => range (d + 1))
      fun f hf => ?_).trans (le_of_eq ?_)
    · refine Fintype.mem_piFinset.2 fun i => Finset.mem_range.2 (Nat.lt_succ_of_le ?_)
      rw [← (mem_piAntidiag.1 hf).1]
      exact Finset.single_le_sum (f := f) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    · rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_range, Finset.card_univ,
        Fintype.card_fin]
  have h' := (Nat.cast_le (α := ℝ)).2 h
  push_cast at h'
  exact h'

private theorem fischerWeight_le_factorial (α : Fin m →₀ ℕ) :
    fischerWeight α ≤ (α.degree.factorial : ℝ) := by
  rw [fischerWeight_eq_prod (subset_univ _), Finsupp.degree_eq_sum]
  exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos _) (Nat.prod_factorial_dvd_factorial_sum _ _)

private theorem coeff_cliffordCoordinate_coeffHomogeneousPart
    (c : (Fin m →₀ ℕ) → EuclideanCliffordAlgebra m) (d : ℕ) (S : Finset (Fin m))
    (α : Fin m →₀ ℕ) :
    (cliffordCoordinate m S (coeffHomogeneousPart c d)).coeff α =
      if α ∈ degreeIndices m d then 𝔈 (c α) S else 0 := by
  simp only [coeffHomogeneousPart, map_sum, cliffordCoordinate_tmul, coeff_sum, coeff_smul,
    coeff_monomial, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq']
  rfl

/-- **The Fischer norm of `f_d`**: `‖f_d‖² ≤ 2ᵐ (d + 1)ᵐ d! (M/ρᵈ)²` under Cauchy's estimate
`|c_α| ≤ M/ρ^{|α|}`. -/
theorem fischerScalarForm_coeffHomogeneousPart_le {c : (Fin m →₀ ℕ) → EuclideanCliffordAlgebra m}
    {M ρ : ℝ} (hc : ∀ α, ‖𝔈 (c α)‖ ≤ M / ρ ^ α.degree) (d : ℕ) :
    fischerScalarForm m (coeffHomogeneousPart c d) (coeffHomogeneousPart c d) ≤
      2 ^ m * ((((d : ℝ) + 1) ^ m * d.factorial) * (M / ρ ^ d) ^ 2) := by
  rw [fischerScalarForm_apply, cliffordScalarCoord_cliffordFischerInner_self]
  have hS : ∀ S : Finset (Fin m), fischerInner (cliffordCoordinate m S (coeffHomogeneousPart c d))
      (cliffordCoordinate m S (coeffHomogeneousPart c d)) ≤
        ((d : ℝ) + 1) ^ m * d.factorial * (M / ρ ^ d) ^ 2 := fun S => by
    rw [fischerInner_eq_sum (s := degreeIndices m d) fun α hα => by
      by_contra h
      exact (mem_support_iff.1 hα) (by
        simp only [coeff_cliffordCoordinate_coeffHomogeneousPart, h, ↓reduceIte])]
    calc ∑ α ∈ degreeIndices m d, fischerWeight α *
          (cliffordCoordinate m S (coeffHomogeneousPart c d)).coeff α *
          (cliffordCoordinate m S (coeffHomogeneousPart c d)).coeff α
        ≤ ∑ _α ∈ degreeIndices m d, (d.factorial : ℝ) * (M / ρ ^ d) ^ 2 := by
          refine Finset.sum_le_sum fun α hα => ?_
          have hd := mem_degreeIndices.mp hα
          simp only [coeff_cliffordCoordinate_coeffHomogeneousPart, hα, ↓reduceIte]
          rw [mul_assoc, ← sq]
          have h1 : |𝔈 (c α) S| ≤ M / ρ ^ d :=
            hd ▸ (norm_le_pi_norm (𝔈 (c α)) S).trans (hc α)
          have h2 : (𝔈 (c α) S) ^ 2 ≤ (M / ρ ^ d) ^ 2 := sq_le_sq' (abs_le.1 h1).1 (abs_le.1 h1).2
          have h3 := fischerWeight_le_factorial α
          rw [hd] at h3
          exact mul_le_mul h3 h2 (sq_nonneg _) (by positivity)
      _ ≤ ((d : ℝ) + 1) ^ m * d.factorial * (M / ρ ^ d) ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
          exact mul_le_mul_of_nonneg_right (card_degreeIndices_le d) (by positivity)
  calc ∑ S : Finset (Fin m), fischerInner (cliffordCoordinate m S (coeffHomogeneousPart c d))
        (cliffordCoordinate m S (coeffHomogeneousPart c d))
      ≤ ∑ _S : Finset (Fin m), ((d : ℝ) + 1) ^ m * d.factorial * (M / ρ ^ d) ^ 2 :=
        Finset.sum_le_sum fun S _ => hS S
    _ = _ := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_finset,
          Fintype.card_fin]
        push_cast
        ring

/-- **The Fischer bound of `f_d`**: `‖f_d‖/√d! ≤ 2ᵐ (d + 1)ᵐ M/ρᵈ` under Cauchy's estimate
`|c_α| ≤ M/ρ^{|α|}`. -/
theorem sqrt_fischerScalarForm_coeffHomogeneousPart_le
    {c : (Fin m →₀ ℕ) → EuclideanCliffordAlgebra m} {M ρ : ℝ} (hM : 0 ≤ M) (hρ : 0 < ρ)
    (hc : ∀ α, ‖𝔈 (c α)‖ ≤ M / ρ ^ α.degree) (d : ℕ) :
    √(fischerScalarForm m (coeffHomogeneousPart c d) (coeffHomogeneousPart c d)) /
        √(d.factorial : ℝ) ≤ 2 ^ m * (((d : ℝ) + 1) ^ m * (M / ρ ^ d)) := by
  set A : ℝ := 2 ^ m * ((d : ℝ) + 1) ^ m
  set X : ℝ := M / ρ ^ d
  have hX : 0 ≤ X := by positivity
  have hA : 1 ≤ A := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
    (one_le_pow₀ (by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]))
  have hAA : √A ≤ A := by
    calc √A ≤ √(A ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = A := Real.sqrt_sq (by linarith)
  rw [div_le_iff₀ (Real.sqrt_pos.2 (by positivity))]
  calc √(fischerScalarForm m (coeffHomogeneousPart c d) (coeffHomogeneousPart c d))
      ≤ √(A * d.factorial * X ^ 2) := Real.sqrt_le_sqrt ((fischerScalarForm_coeffHomogeneousPart_le
        hc d).trans_eq (by simp only [A, X]; ring))
    _ = √A * √(d.factorial : ℝ) * X := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq hX]
    _ ≤ A * √(d.factorial : ℝ) * X := by gcongr
    _ = _ := by simp only [A, X]; ring

/-- **The Fischer summability** of `∑_d f_d` for `R < ρ`:
`∑_d (d + 1) Rᵈ ‖f_d‖/√d! < ∞`, the hypothesis of `hasSum_dualFischer`. -/
theorem summable_coeffHomogeneousPart {c : (Fin m →₀ ℕ) → EuclideanCliffordAlgebra m}
    {M ρ R : ℝ} (hM : 0 ≤ M) (hρ : 0 < ρ) (hR : 0 ≤ R) (hRρ : R < ρ)
    (hc : ∀ α, ‖𝔈 (c α)‖ ≤ M / ρ ^ α.degree) :
    Summable fun d : ℕ => ((d : ℝ) + 1) * (R ^ d *
      (√(fischerScalarForm m (coeffHomogeneousPart c d) (coeffHomogeneousPart c d)) /
        √(d.factorial : ℝ))) := by
  have hs := (summable_succ_pow_mul_pow (m + 1) (div_nonneg hR hρ.le)
    ((div_lt_one hρ).2 hRρ)).mul_left (2 ^ m * M)
  refine Summable.of_nonneg_of_le (fun d => by positivity) (fun d => ?_) hs
  calc ((d : ℝ) + 1) * (R ^ d * (√(fischerScalarForm m (coeffHomogeneousPart c d)
        (coeffHomogeneousPart c d)) / √(d.factorial : ℝ)))
      ≤ ((d : ℝ) + 1) * (R ^ d * (2 ^ m * (((d : ℝ) + 1) ^ m * (M / ρ ^ d)))) := by
        gcongr
        exact sqrt_fischerScalarForm_coeffHomogeneousPart_le hM hρ hc d
    _ = _ := by rw [div_pow]; field_simp; ring

/-- **`∑_d f_d(x) = ∑_α c_α xᵅ`**: a series of monomials regrouped by degree. -/
theorem hasSum_coeffHomogeneousPart {c : (Fin m →₀ ℕ) → EuclideanCliffordAlgebra m}
    {x : EuclideanPoint m} {a : EuclideanCliffordCoordinates m}
    (h : HasSum (fun α : Fin m →₀ ℕ => (∏ j, x j ^ α j) • 𝔈 (c α)) a) :
    HasSum (fun d => 𝔈 (cliffordPolynomialRealize m (coeffHomogeneousPart c d) x)) a := by
  let e : (Σ d, ↥(degreeIndices m d)) ≃ (Fin m →₀ ℕ) :=
    { toFun := fun p => p.2
      invFun := fun α => ⟨α.degree, α, mem_degreeIndices.2 rfl⟩
      left_inv := fun ⟨_, _, hα⟩ => Sigma.subtype_ext (mem_degreeIndices.1 hα) rfl
      right_inv := fun _ => rfl }
  refine (e.hasSum_iff.mpr h).sigma fun d => ?_
  have hv : 𝔈 (cliffordPolynomialRealize m (coeffHomogeneousPart c d) x) =
      ∑ α ∈ degreeIndices m d, (∏ j, x j ^ α j) • 𝔈 (c α) := by
    simp only [coeffHomogeneousPart, map_sum, Finset.sum_apply, cliffordPolynomialRealize_tmul,
      map_smul, eval_monomial, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  rw [hv, ← Finset.sum_coe_sort]
  exact hasSum_fintype _

/-- The **real Taylor coefficients** `c_α = Re c_α(F) ∈ ℝ_m` of a function `F` with values in the
complexified Clifford coordinates, holomorphic near `0`. -/
def holomorphicCliffordCoeff (F : (Fin m → ℂ) → (Finset (Fin m) → ℂ)) (α : Fin m →₀ ℕ) :
    EuclideanCliffordAlgebra m :=
  (euclideanCliffordCoordinateEquiv m).symm fun S => (germCoeff F α S).re

/-- **Cauchy's estimate** `|c_α| ≤ M/ρ^{|α|}` for `F` holomorphic on `D̄(0, ρ)`, `|F| ≤ M` there. -/
theorem norm_holomorphicCliffordCoeff_le {F : (Fin m → ℂ) → (Finset (Fin m) → ℂ)} {ρ M : ℝ}
    (hρ : 0 < ρ) (hF : DifferentiableOn ℂ F (closedPolydisc 0 fun _ => ρ))
    (hM : ∀ ξ ∈ closedPolydisc 0 (fun _ => ρ), ‖F ξ‖ ≤ M) (α : Fin m →₀ ℕ) :
    ‖𝔈 (holomorphicCliffordCoeff F α)‖ ≤ M / ρ ^ α.degree := by
  have h := norm_germCoeff_le (fun _ => hρ) hF hM α
  rw [Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_eq_sum] at h
  rw [holomorphicCliffordCoeff, LinearEquiv.apply_symm_apply]
  refine (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans h)).2 fun S => ?_
  rw [Real.norm_eq_abs]
  exact (Complex.abs_re_le_norm _).trans ((norm_le_pi_norm _ S).trans h)

/-- **[Som08], p. 696, the analytic functions as Fischer-summable series**: for `F` holomorphic on
the closed polydisc `D̄(0, ρ)`, `|F| ≤ M` there, the homogeneous parts `f_d` of its real Taylor
series satisfy `∑_d (d + 1) Rᵈ ‖f_d‖/√d! < ∞` for `0 ≤ R < ρ`, and `∑_d f_d(x) = Re F(x)` on the
real points of the open polydisc. -/
theorem fischerSummable_of_holomorphic {F : (Fin m → ℂ) → (Finset (Fin m) → ℂ)} {ρ M R : ℝ}
    (hρ : 0 < ρ) (hR : 0 ≤ R) (hRρ : R < ρ)
    (hF : DifferentiableOn ℂ F (closedPolydisc 0 fun _ => ρ))
    (hM : ∀ ξ ∈ closedPolydisc 0 (fun _ => ρ), ‖F ξ‖ ≤ M) :
    Summable (fun d : ℕ => ((d : ℝ) + 1) * (R ^ d *
      (√(fischerScalarForm m (coeffHomogeneousPart (holomorphicCliffordCoeff F) d)
        (coeffHomogeneousPart (holomorphicCliffordCoeff F) d)) / √(d.factorial : ℝ)))) ∧
    ∀ x : EuclideanPoint m, (∀ j, |x j| < ρ) →
      HasSum (fun d => 𝔈 (cliffordPolynomialRealize m
          (coeffHomogeneousPart (holomorphicCliffordCoeff F) d) x))
        (fun S => (F (fun j => (x j : ℂ)) S).re) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 fun j _ => by simp [hρ.le])
  refine ⟨summable_coeffHomogeneousPart hM0 hρ hR hRρ
    (norm_holomorphicCliffordCoeff_le hρ hF hM), fun x hx => hasSum_coeffHomogeneousPart ?_⟩
  have hz : (fun j => (x j : ℂ)) ∈ openPolydisc 0 (fun _ => ρ) :=
    Set.mem_univ_pi.2 fun j => by simpa [Complex.norm_real] using hx j
  let L : (Finset (Fin m) → ℂ) →L[ℝ] (Finset (Fin m) → ℝ) :=
    ContinuousLinearMap.pi fun S => Complex.reCLM.comp (ContinuousLinearMap.proj S)
  have h := L.hasSum (hasSum_germCoeff (fun _ => hρ) hF hz)
  refine h.congr_fun fun α => ?_
  funext S
  have hc : cMonomial α (fun j => (x j : ℂ)) = ((∏ j, x j ^ α j : ℝ) : ℂ) := by
    simp [cMonomial]
  rw [hc, holomorphicCliffordCoeff, LinearEquiv.apply_symm_apply]
  change (∏ j, x j ^ α j) * (germCoeff F α S).re =
    ((((∏ j, x j ^ α j : ℝ) : ℂ) • germCoeff F α) S).re
  rw [Pi.smul_apply, smul_eq_mul, Complex.re_ofReal_mul]

/-- **Compact carriers other than balls**: a functional bounded by `C sup_K |p|` on a compact `K`
is of exponential type `R` for some `R` with `K ⊆ B̄(0, R)`. -/
theorem exists_isFischerExpType_of_compactBound {K : Set (EuclideanPoint m)} (hK : IsCompact K)
    {C : ℝ}
    {G : ℕ → CliffordPolynomial m →ₗ[EuclideanCliffordAlgebra m] EuclideanCliffordAlgebra m}
    (hG : ∀ d, ∀ p ∈ homogeneousCliffordSubmodule m d, ∀ M : ℝ,
      (∀ u ∈ K, ‖𝔈 (cliffordPolynomialRealize m p u)‖ ≤ M) → ‖𝔈 (G d p)‖ ≤ C * M) :
    ∃ R, 0 ≤ R ∧ (∀ u ∈ K, euclideanNorm u ≤ R) ∧ IsFischerExpType R C G := by
  obtain ⟨R, hR⟩ := hK.bddAbove_image continuous_euclideanNorm.continuousOn
  exact ⟨max R 0, le_max_right _ _, fun u hu => (hR ⟨u, hu, rfl⟩).trans (le_max_left _ _),
    isFischerExpType_of_ballBound fun d p hp M hM =>
      hG d p hp M fun u hu => hM u ((hR ⟨u, hu, rfl⟩).trans (le_max_left _ _))⟩

end CliffordAnalysis
