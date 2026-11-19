/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Spherical.CauchyHua
public import CliffordAnalysis.Smooth.ComplexCliffordCoordinates
public import CliffordAnalysis.Spherical.SupBound
public import CliffordAnalysis.Spherical.OmegaMultiplication
public import CliffordAnalysis.Spherical.MonogenicEquivariant
public import ClassicalAnalysis.Calculus.HolomorphicSeries

/-!
# Frobenius type operators and boundary values on the Lie sphere

[BDSVA, §4, pp. 4–6]: a function on the unit ball of `ℝ^m` with an expansion of *Frobenius
type*, `f(x) = ∑_k [α_k(|x|²) P_k(x) + x β_k(|x|²) P̃_k(x)]`, `P_k, P̃_k ∈ M_k` inner spherical
monogenics and `α_k, β_k` real power series of radius at least `1`, complexifies to the Lie ball,
and under the conditions of Theorem 4.1 its complexification has `L²` boundary values on the Lie
sphere.  Values in `ℂ_m = ℂ ⊗ ℝ_m` are taken in the monomial coordinates (`CliffordCoordVec`,
the norm `|x|² = ∑_S |x_S|²` of `complexCliffordCoord_empty_conj_mul_self`); a real Clifford
polynomial is evaluated at `z ∈ ℂ^m` coordinatewise (`cliffordComplexify`).

## Main results

* `IsFrobeniusSolutionSet`, `IsFrobeniusType`, `FrobeniusData.IsExpansionOf` — **Definition 4.1**:
  every function of the set (the null solutions of the operator in the open unit ball) has an
  expansion `FrobeniusData` converging normally in the open ball.  The operator enters only
  through its solution set, a predicate on functions.
* `FrobeniusData.differentiableOn_alpha_beta` — **Lemma 4.1**: `α_k(z²)`, `β_k(z²)` are holomorphic
  in the Lie ball (`differentiableOn_powerSeriesFun_lieSq`).
* `FrobeniusData.Hypotheses` — the hypotheses of **Theorem 4.1**: (i) `|α_k| ≤ c₁`, `|β_k| ≤ c₂` on
  the open unit disc for all `k`; (ii) `∑_k ‖P_k‖²`, `∑_k ‖P̃_k‖²` finite in `L²(S^{m−1})`.
* `FrobeniusData.Hypotheses.normallyConvergent`, `.differentiableOn_complexified` — **Theorem 4.1,
  holomorphy**: `f(z) = ∑_k [α_k(z²)P_k(z) + z β_k(z²)P̃_k(z)]` (`FrobeniusData.complexified`)
  converges normally on the compact subsets of the Lie ball and is holomorphic there; the terms
  are bounded by `|P_k(z)| ≤ √(2^m) (k + m)^m / √σ ‖P_k‖ L(z)ᵏ`
  (`norm_cliffordComplexify_le_supBound`,
  from `|P_k| ≤ √(dim H_k/σ) ‖P_k‖` on the sphere and `norm_eval_le_mul_lieNorm_pow`).
* `FrobeniusData.Hypotheses.exists_boundaryValue` — **Theorem 4.1, `f ∈ L²₊(LS^{m−1})`**: the
  functions `(θ, ω) ↦ f(re^{iθ}ω)` converge in `L²(dθ dσ)` (`lieSphereMeasure`) as `r → 1⁻`.
* `FrobeniusData.Hypotheses.integral_norm_sq_le` — **the norm bound, corrected**:
  `∫∫ |f(re^{iθ}ω)|² dθ dσ ≤ 2π ∑_k (c₁² ‖P_k‖² + c₂² ‖P̃_k‖²)`; `not_printed_norm_bound` — the
  printed bound with `c₁, c₂` in place of `c₁², c₂²` fails for `α_0 ≡ 2`, `P_0 = 1`.
* `FrobeniusData.Hypotheses.integral_norm_sq_expansion_le`,
  `FrobeniusData.Hypotheses.integral_norm_sq_real_le` — **the remark on p. 6**: `L²` boundary
  behaviour on `S^{m−1}`, `∫_S |f(rω)|² dσ ≤ ∑_k (c₁² ‖P_k‖² + c₂² ‖P̃_k‖²)` for `r < 1`.

## The route

On the Lie sphere of radius `r`, `z = re^{iθ}ω`, the series is the double series
`∑_{k,s} [a_{k,s} r^{k+2s} e^{i(k+2s)θ} P_k(ω) + b_{k,s} r^{k+2s+1} e^{i(k+2s+1)θ} ω P̃_k(ω)]`
(`FrobeniusData.Hypotheses.hasSum_complexified`, `FrobeniusData.lsTerm`), orthogonal in
`L²(dθ dσ)` (`FrobeniusData.integral_inner_lsTerm_eq_zero`): different `(k, b)` by the
orthogonality of `P_k`, `P_l` (`k ≠ l`), `P_k`, `ωP̃_l` and `ωP̃_k`, `ωP̃_l` (`k ≠ l`) on the sphere
(`FrobeniusData.inner_piece_eq_zero`), equal `(k, b)` by the frequency.  Parseval
(`hasSum_integral_norm_sq_of_orthogonal`) gives the norm as `∑ r^{2n} lsWeight`, and Parseval on
circles bounds `∑ₛ a_{k,s}² ≤ c₁²` (`FrobeniusData.Hypotheses.coef_sq`).

## Readings

(i) is read as uniform in `k` and on the open disc, where the series converge.  [BDSVA, p. 6]
bounds the norm by `2π ∑ (c₁* ‖P_k‖² + c₂* ‖P̃_k‖²)` with `c* = sup |α_k|`; the square is missing.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Complex Metric Set Filter Topology MeasureTheory

namespace CliffordAnalysis

open ClassicalAnalysis

variable {m : ℕ}

/-! ### Complexified Clifford polynomials -/

/-- **The complexification of a real Clifford polynomial**, `R(z)` for `z ∈ ℂ^m`, in the
coordinates of `ℂ_m`: each coordinate polynomial `R_S` evaluated at `z`. -/
def cliffordComplexify (R : CliffordPolynomial m) (z : Fin m → ℂ) : CliffordCoordVec m :=
  WithLp.toLp 2 fun S =>
    MvPolynomial.eval z (MvPolynomial.map Complex.ofRealHom (cliffordPolynomialCoordinate m R S))

theorem cliffordComplexify_apply (R : CliffordPolynomial m) (z : Fin m → ℂ) (S : Finset (Fin m)) :
    cliffordComplexify R z S =
      MvPolynomial.eval z
        (MvPolynomial.map Complex.ofRealHom (cliffordPolynomialCoordinate m R S)) :=
  rfl

/-- The value of a real Clifford polynomial at `ω ∈ S^{m−1}`, as an element of `ℂ_m`. -/
def sphereCoordVec (R : CliffordPolynomial m) (ω : unitSphere m) : CliffordCoordVec m :=
  WithLp.toLp 2 fun S => ((euclideanCliffordCoordinateEquiv m (sphereRestrict m R ω) S : ℝ) : ℂ)

theorem sphereCoordVec_apply (R : CliffordPolynomial m) (ω : unitSphere m) (S : Finset (Fin m)) :
    sphereCoordVec R ω S =
      ((euclideanCliffordCoordinateEquiv m (sphereRestrict m R ω) S : ℝ) : ℂ) :=
  rfl

theorem eval_map_ofReal (p : MvPolynomial (Fin m) ℝ) (x : Fin m → ℝ) :
    MvPolynomial.eval (fun i => (x i : ℂ)) (MvPolynomial.map Complex.ofRealHom p) =
      (MvPolynomial.eval x p : ℂ) := by
  rw [MvPolynomial.eval_map]
  exact (MvPolynomial.eval₂_comp_left Complex.ofRealHom (RingHom.id ℝ) x p).symm

/-- **Homogeneity on the complex lines through the sphere**: for `R` homogeneous of degree `d`,
`R(cω) = cᵈ R(ω)`, `c ∈ ℂ`, `ω ∈ S^{m−1}`. -/
theorem cliffordComplexify_smul_euclideanRealPoint {d : ℕ} {R : CliffordPolynomial m}
    (hR : R ∈ homogeneousCliffordSubmodule m d) (c : ℂ) (ω : unitSphere m) :
    cliffordComplexify R (c • euclideanRealPoint (ω : EuclideanSpace ℝ (Fin m))) =
      c ^ d • sphereCoordVec R ω := by
  ext S
  rw [cliffordComplexify_apply, eval_smul_of_isHomogeneous
    ((isHomogeneous_cliffordPolynomialCoordinate hR S).map _), PiLp.smul_apply, smul_eq_mul,
    sphereCoordVec_apply, euclideanCliffordCoordinateEquiv_sphereRestrict,
    scalarSphereRestrict_apply]
  congr 1
  exact eval_map_ofReal _ _

theorem differentiable_cliffordComplexify (R : CliffordPolynomial m) :
    Differentiable ℂ (cliffordComplexify R) := by
  have h : cliffordComplexify R = fun z => (PiLp.continuousLinearEquiv 2 ℂ
      (fun _ : Finset (Fin m) => ℂ)).symm fun S => MvPolynomial.eval z
        (MvPolynomial.map Complex.ofRealHom (cliffordPolynomialCoordinate m R S)) := rfl
  rw [h]
  exact (ContinuousLinearEquiv.differentiable _).comp
    (differentiable_pi.2 fun S => differentiable_eval_mvPolynomial _)

/-- A vector of `ℂ_m` with all coordinates bounded by `c` has norm at most `√(2^m) c`. -/
theorem norm_le_of_forall_coord_le {v : CliffordCoordVec m} {c : ℝ} (hv : ∀ S, ‖v S‖ ≤ c) :
    ‖v‖ ≤ √(2 ^ m) * c := by
  have hc : 0 ≤ c := (norm_nonneg _).trans (hv ∅)
  rw [EuclideanSpace.norm_eq, ← Real.sqrt_sq hc, ← Real.sqrt_mul (by positivity)]
  refine Real.sqrt_le_sqrt ?_
  calc ∑ S, ‖v S‖ ^ 2 ≤ ∑ _S : Finset (Fin m), c ^ 2 :=
        Finset.sum_le_sum fun S _ => pow_le_pow_left₀ (norm_nonneg _) (hv S) 2
    _ = 2 ^ m * c ^ 2 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul]
      push_cast; ring

/-! ### Pointwise bounds -/

/-- The `L²(S^{m−1}; ℝ_m)` norm `‖P‖` of a Clifford polynomial, `∫_S |P|² dσ = ‖P‖²`. -/
abbrev sphereL2Norm (P : CliffordPolynomial m) : ℝ := ‖sphereRestrictL2 m P‖

/-- `|R(ω)| ≤ √(2^m) √(dim H_k / σ) ‖R‖` on the sphere, for `R` harmonic of degree `k`. -/
theorem norm_sphereCoordVec_le {k : ℕ} {H : CliffordPolynomial m}
    (hH : H ∈ homogeneousHarmonicSubmodule m k) (ω : unitSphere m) :
    ‖sphereCoordVec H ω‖ ≤ √(2 ^ m) * (sphericalHarmonicSupConst m k * sphereL2Norm H) :=
  norm_le_of_forall_coord_le fun S => by
    rw [sphereCoordVec_apply, Complex.norm_real, Real.norm_eq_abs]
    exact abs_euclideanCliffordCoordinateEquiv_sphereRestrict_le hH ω S

/-- **The complexification of a spherical harmonic is bounded by the Lie norm**:
`|R(z)| ≤ √(2^m) √(dim H_k / σ) ‖R‖ L(z)ᵏ` (`norm_eval_le_mul_lieNorm_pow` coordinatewise). -/
theorem norm_cliffordComplexify_le (hm : 0 < m) {k : ℕ} {H : CliffordPolynomial m}
    (hH : H ∈ homogeneousHarmonicSubmodule m k) (z : Fin m → ℂ) :
    ‖cliffordComplexify H z‖ ≤
      √(2 ^ m) * (sphericalHarmonicSupConst m k * sphereL2Norm H * lieNorm z ^ k) := by
  have hHh := ((mem_homogeneousHarmonicSubmodule H).1 hH).1
  refine norm_le_of_forall_coord_le fun S => ?_
  rw [cliffordComplexify_apply]
  refine norm_eval_le_mul_lieNorm_pow ((isHomogeneous_cliffordPolynomialCoordinate hHh S).map _)
    (fun x hx => ?_) z
  set η : unitSphere m := ⟨sphereDirection hm x, by simpa using norm_sphereDirection hm x⟩
  have hx' : euclideanRealPoint x =
      ((‖x‖ : ℝ) : ℂ) • euclideanRealPoint (η : EuclideanSpace ℝ (Fin m)) := by
    rw [← euclideanRealPoint_smul]
    exact congrArg _ (norm_smul_sphereDirection hm x).symm
  have h := congrArg (fun v : CliffordCoordVec m => v S)
    (cliffordComplexify_smul_euclideanRealPoint hHh ((‖x‖ : ℝ) : ℂ) η)
  simp only [cliffordComplexify_apply, PiLp.smul_apply, smul_eq_mul] at h
  rw [hx', h, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg x),
    sphereCoordVec_apply, Complex.norm_real, Real.norm_eq_abs]
  calc ‖x‖ ^ k * |euclideanCliffordCoordinateEquiv m (sphereRestrict m H η) S|
      ≤ 1 * (sphericalHarmonicSupConst m k * sphereL2Norm H) :=
        mul_le_mul (pow_le_one₀ (norm_nonneg x) hx)
          (abs_euclideanCliffordCoordinateEquiv_sphereRestrict_le hH η S) (abs_nonneg _)
          zero_le_one
    _ = _ := one_mul _

/-! ### Growth of the pointwise constant -/

/-- `dim H_k(S^{m−1}) ≤ (k + m)^m`: `H_k` is the image of the harmonics of degree `k`, a subspace
of the homogeneous polynomials, of dimension `C(m + k − 1, k) = C(m − 1 + k, m − 1)`. -/
theorem finrank_sphericalHarmonicLp_le_add_pow (hm : 0 < m) (k : ℕ) :
    (Module.finrank ℝ (sphericalHarmonicLp m k) : ℝ) ≤ ((k + m : ℕ) : ℝ) ^ m := by
  have h1 : Module.finrank ℝ (sphericalHarmonicLp m k) ≤
      Module.finrank ℝ (scalarHarmonicSubmodule m k) := Submodule.finrank_map_le _ _
  have h2 : Module.finrank ℝ (scalarHarmonicSubmodule m k) ≤
      Module.finrank ℝ (ScalarHomogeneousPolynomial m k) := Submodule.finrank_mono inf_le_left
  have h3 : Module.finrank ℝ (ScalarHomogeneousPolynomial m k) ≤ (k + m) ^ m := by
    rw [finrank_scalarHomogeneous_closedForm]
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    rw [show n + 1 + k - 1 = n + k by omega, ← Nat.choose_symm_add]
    calc (n + k).choose n ≤ (n + k) ^ n := Nat.choose_le_pow _ _
      _ ≤ (k + (n + 1)) ^ n := Nat.pow_le_pow_left (by omega) n
      _ ≤ (k + (n + 1)) ^ (n + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  exact_mod_cast h1.trans (h2.trans h3)

/-- The pointwise constant `√(2^m) (k + m)^m / √σ(S^{m−1})`, polynomial in `k`. -/
def lieSphereSupBound (m k : ℕ) : ℝ :=
  √(2 ^ m) * (((k + m : ℕ) : ℝ) ^ m / √((sphereMeasure m).real Set.univ))

theorem lieSphereSupBound_nonneg (m k : ℕ) : 0 ≤ lieSphereSupBound m k := by
  unfold lieSphereSupBound; positivity

/-- `√(dim H_k / σ) ≤ (k + m)^m / √σ`. -/
theorem sphericalHarmonicSupConst_le_add_pow (hm : 0 < m) (k : ℕ) :
    sphericalHarmonicSupConst m k ≤
      ((k + m : ℕ) : ℝ) ^ m / √((sphereMeasure m).real Set.univ) := by
  unfold sphericalHarmonicSupConst
  set d : ℝ := (Module.finrank ℝ (sphericalHarmonicLp m k) : ℝ)
  have hd0 : 0 ≤ d := Nat.cast_nonneg _
  rw [Real.sqrt_div' _ (sphereMeasure_real_univ_pos hm).le]
  refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  have hsq : √d ≤ d := by
    rcases eq_or_ne (Module.finrank ℝ (sphericalHarmonicLp m k)) 0 with h | h
    · simp [d, h]
    · have h1 : (1 : ℝ) ≤ d := Nat.one_le_cast.2 (Nat.one_le_iff_ne_zero.2 h)
      calc √d ≤ √(d ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        _ = d := Real.sqrt_sq hd0
  exact hsq.trans (finrank_sphericalHarmonicLp_le_add_pow hm k)

theorem summable_natCast_add_pow_mul_pow (c p : ℕ) {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) :
    Summable fun k : ℕ => ((k + c : ℕ) : ℝ) ^ p * ρ ^ k := by
  have h := summable_pow_mul_geometric_of_norm_lt_one p (r := ρ)
    (by rwa [Real.norm_of_nonneg h0.le])
  have h2 := ((summable_nat_add_iff c).2 h).mul_left (ρ ^ c)⁻¹
  refine h2.congr fun k => ?_
  have : ρ ^ c ≠ 0 := pow_ne_zero _ h0.ne'
  rw [pow_add]
  push_cast
  field_simp

theorem summable_lieSphereSupBound_mul_pow (m c : ℕ) {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) :
    Summable fun k => lieSphereSupBound m (k + c) * ρ ^ k := by
  refine ((summable_natCast_add_pow_mul_pow (c + m) m h0 h1).mul_left
    (√(2 ^ m) / √((sphereMeasure m).real Set.univ))).congr fun k => ?_
  unfold lieSphereSupBound
  rw [show k + c + m = k + (c + m) by ring]
  ring

/-! ### Inner and outer spherical monogenics -/

theorem polynomialPosition_mem_homogeneousHarmonicSubmodule {k : ℕ} {Q : CliffordPolynomial m}
    (hQ : Q ∈ homogeneousMonogenicSubmodule m k) :
    polynomialPosition Q ∈ homogeneousHarmonicSubmodule m (k + 1) :=
  (mem_homogeneousHarmonicSubmodule _).2
    ⟨polynomialPosition_mem_homogeneous ((mem_homogeneousMonogenicSubmodule Q).1 hQ).1,
      polynomialHarmonic_polynomialPosition hQ⟩

/-- `‖ω Q‖ = ‖Q‖` in `L²(S^{m−1}; ℝ_m)`. -/
theorem sphereL2Norm_polynomialPosition (Q : CliffordPolynomial m) :
    sphereL2Norm (polynomialPosition Q) = sphereL2Norm Q := by
  rw [sphereL2Norm, ← spherePositionL2_sphereRestrictL2, LinearIsometryEquiv.norm_map]

/-- `|R(z)| ≤ lieSphereSupBound m k ‖R‖ L(z)ᵏ` for `R` harmonic of degree `k`. -/
theorem norm_cliffordComplexify_le_supBound (hm : 0 < m) {k : ℕ} {H : CliffordPolynomial m}
    (hH : H ∈ homogeneousHarmonicSubmodule m k) (z : Fin m → ℂ) :
    ‖cliffordComplexify H z‖ ≤ lieSphereSupBound m k * sphereL2Norm H * lieNorm z ^ k := by
  refine (norm_cliffordComplexify_le hm hH z).trans ?_
  unfold lieSphereSupBound
  calc √(2 ^ m) * (sphericalHarmonicSupConst m k * sphereL2Norm H * lieNorm z ^ k)
      ≤ √(2 ^ m) * (((k + m : ℕ) : ℝ) ^ m / √((sphereMeasure m).real Set.univ) *
          sphereL2Norm H * lieNorm z ^ k) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (sphericalHarmonicSupConst_le_add_pow hm k) (norm_nonneg _)) (pow_nonneg (lieNorm_nonneg z) k))
          (Real.sqrt_nonneg _)
    _ = _ := by ring

/-! ### Frobenius expansions -/

/-- **The data of an expansion of Frobenius type** [BDSVA, (1) and Definition 4.1, p. 4]:
inner spherical monogenics `P_k, P̃_k ∈ M_k` (`P`, `Q`) and real power series
`α_k(u) = ∑ₛ a_{k,s} uˢ`, `β_k(u) = ∑ₛ b_{k,s} uˢ` of radius at least `1`. -/
structure FrobeniusData (m : ℕ) where
  /-- The coefficients `a_{k,s}` of `α_k`. -/
  a : ℕ → ℕ → ℝ
  /-- The coefficients `b_{k,s}` of `β_k`. -/
  b : ℕ → ℕ → ℝ
  /-- The inner spherical monogenics `P_k`. -/
  P : ℕ → CliffordPolynomial m
  /-- The inner spherical monogenics `P̃_k`. -/
  Q : ℕ → CliffordPolynomial m
  P_mem : ∀ k, P k ∈ homogeneousMonogenicSubmodule m k
  Q_mem : ∀ k, Q k ∈ homogeneousMonogenicSubmodule m k
  a_radius : ∀ k, RadiusGeOne (a k)
  b_radius : ∀ k, RadiusGeOne (b k)

namespace FrobeniusData

variable (D : FrobeniusData m)

/-- The term `α_k(|x|²) P_k(x) + x β_k(|x|²) P̃_k(x)` on `ℝ^m`. -/
def realTerm (k : ℕ) (x : EuclideanSpace ℝ (Fin m)) : EuclideanCliffordAlgebra m :=
  (∑' s, D.a k s * (‖x‖ ^ 2) ^ s) • cliffordPolynomialRealize m (D.P k) (euclideanSpaceEquiv m x) +
    (∑' s, D.b k s * (‖x‖ ^ 2) ^ s) •
      cliffordPolynomialRealize m (polynomialPosition (D.Q k)) (euclideanSpaceEquiv m x)

/-- **`f` has the expansion `D` in the open unit ball** [BDSVA, (1), p. 4]:
`f(x) = ∑_k [α_k(|x|²)P_k(x) + x β_k(|x|²)P̃_k(x)]`, coordinatewise in `ℝ_m`, the series
converging normally in the open ball: for every `r < 1` the sups over `|x| ≤ r` of the
coordinates of the terms have a summable majorant. -/
def IsExpansionOf (f : EuclideanSpace ℝ (Fin m) → EuclideanCliffordAlgebra m) : Prop :=
  (∀ r < 1, ∃ M : ℕ → ℝ, Summable M ∧ ∀ k (x : EuclideanSpace ℝ (Fin m)), ‖x‖ ≤ r →
      ∀ S, |euclideanCliffordCoordinateEquiv m (D.realTerm k x) S| ≤ M k) ∧
    ∀ x : EuclideanSpace ℝ (Fin m), ‖x‖ < 1 → ∀ S,
      euclideanCliffordCoordinateEquiv m (f x) S =
        ∑' k, euclideanCliffordCoordinateEquiv m (D.realTerm k x) S

/-- The complexified term `α_k(z²)P_k(z) + z β_k(z²)P̃_k(z)`, `z ∈ ℂ^m`, in `ℂ_m`. -/
def term (k : ℕ) (z : Fin m → ℂ) : CliffordCoordVec m :=
  powerSeriesFun (D.a k) (lieSq z) • cliffordComplexify (D.P k) z +
    powerSeriesFun (D.b k) (lieSq z) • cliffordComplexify (polynomialPosition (D.Q k)) z

/-- **The complexified series** `f(z) = ∑_k [α_k(z²)P_k(z) + z β_k(z²)P̃_k(z)]`
[BDSVA, §4, Step 2, p. 5]. -/
def complexified (z : Fin m → ℂ) : CliffordCoordVec m :=
  ∑' k, D.term k z

/-- **[BDSVA, Lemma 4.1]** for the data: `α_k(z²)` and `β_k(z²)` are holomorphic in the Lie
ball. -/
theorem differentiableOn_alpha_beta (k : ℕ) :
    DifferentiableOn ℂ (fun z : Fin m → ℂ => powerSeriesFun (D.a k) (lieSq z)) (lieBall m) ∧
      DifferentiableOn ℂ (fun z : Fin m → ℂ => powerSeriesFun (D.b k) (lieSq z)) (lieBall m) :=
  ⟨differentiableOn_powerSeriesFun_lieSq (D.a_radius k),
    differentiableOn_powerSeriesFun_lieSq (D.b_radius k)⟩

theorem differentiableOn_term (k : ℕ) : DifferentiableOn ℂ (D.term k) (lieBall m) :=
  ((D.differentiableOn_alpha_beta k).1.smul
    (differentiable_cliffordComplexify _).differentiableOn).add
    ((D.differentiableOn_alpha_beta k).2.smul
      (differentiable_cliffordComplexify _).differentiableOn)

/-- **The hypotheses of [BDSVA, Theorem 4.1]**: (i) `|α_k| ≤ c₁` and `|β_k| ≤ c₂` on the open
unit disc, for every `k`; (ii) `∑_k ‖P_k‖²` and `∑_k ‖P̃_k‖²` finite in `L²(S^{m−1})`. -/
structure Hypotheses (c₁ c₂ : ℝ) : Prop where
  alpha_le : ∀ k (u : ℂ), ‖u‖ < 1 → ‖powerSeriesFun (D.a k) u‖ ≤ c₁
  beta_le : ∀ k (u : ℂ), ‖u‖ < 1 → ‖powerSeriesFun (D.b k) u‖ ≤ c₂
  summable_P : Summable fun k => sphereL2Norm (D.P k) ^ 2
  summable_Q : Summable fun k => sphereL2Norm (D.Q k) ^ 2

variable {D} {c₁ c₂ : ℝ}

theorem Hypotheses.c₁_nonneg (h : D.Hypotheses c₁ c₂) : 0 ≤ c₁ :=
  (norm_nonneg _).trans (h.alpha_le 0 0 (by simp))

theorem Hypotheses.c₂_nonneg (h : D.Hypotheses c₁ c₂) : 0 ≤ c₂ :=
  (norm_nonneg _).trans (h.beta_le 0 0 (by simp))

/-- The bound of the `k`-th term on the Lie ball. -/
theorem Hypotheses.norm_term_le (hm : 0 < m) (h : D.Hypotheses c₁ c₂) (k : ℕ) {z : Fin m → ℂ}
    (hz : z ∈ lieBall m) :
    ‖D.term k z‖ ≤ c₁ * (lieSphereSupBound m k * sphereL2Norm (D.P k) * lieNorm z ^ k) +
      c₂ * (lieSphereSupBound m (k + 1) * sphereL2Norm (D.Q k) * lieNorm z ^ (k + 1)) := by
  have hu := norm_lieSq_lt_one_of_mem_lieBall hz
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul]
    exact mul_le_mul (h.alpha_le k _ hu) (norm_cliffordComplexify_le_supBound hm
      (mem_homogeneousHarmonicSubmodule_of_mem_homogeneousMonogenic (D.P_mem k)) z)
      (norm_nonneg _) h.c₁_nonneg
  · rw [norm_smul, ← sphereL2Norm_polynomialPosition]
    exact mul_le_mul (h.beta_le k _ hu) (norm_cliffordComplexify_le_supBound hm
      (polynomialPosition_mem_homogeneousHarmonicSubmodule (D.Q_mem k)) z)
      (norm_nonneg _) h.c₂_nonneg

theorem le_one_add_tsum_sq {f : ℕ → ℝ} (hf : Summable fun k => f k ^ 2) (k : ℕ) :
    f k ≤ 1 + ∑' j, f j ^ 2 := by
  have h := hf.le_tsum k fun j _ => sq_nonneg (f j)
  nlinarith [sq_nonneg (f k - 1)]

/-- **[BDSVA, Theorem 4.1], normal convergence**: under the hypotheses of the theorem the
complexified series converges normally on the compact subsets of the Lie ball. -/
theorem Hypotheses.normallyConvergent (hm : 0 < m) (h : D.Hypotheses c₁ c₂) {K : Set (Fin m → ℂ)}
    (hK : K ⊆ lieBall m) (hKc : IsCompact K) :
    ∃ M : ℕ → ℝ, Summable M ∧ ∀ k, ∀ z ∈ K, ‖D.term k z‖ ≤ M k := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, summable_zero, fun _ _ hz => absurd hz (Set.notMem_empty _)⟩
  obtain ⟨z₀, hz₀, hmax⟩ := hKc.exists_isMaxOn hne continuous_lieNorm.continuousOn
  have hρ₀ : lieNorm z₀ < 1 := hK hz₀
  set ρ := (lieNorm z₀ + 1) / 2
  have hρ0 : 0 < ρ := by have := lieNorm_nonneg z₀; simp only [ρ]; linarith
  have hρ1 : ρ < 1 := by simp only [ρ]; linarith
  set NP := 1 + ∑' j, sphereL2Norm (D.P j) ^ 2
  set NQ := 1 + ∑' j, sphereL2Norm (D.Q j) ^ 2
  refine ⟨fun k => c₁ * (lieSphereSupBound m k * NP * ρ ^ k) +
    c₂ * (lieSphereSupBound m (k + 1) * NQ * ρ ^ (k + 1)), ?_, fun k z hz => ?_⟩
  · refine Summable.add ?_ ?_
    · refine ((summable_lieSphereSupBound_mul_pow m 0 hρ0 hρ1).mul_left (c₁ * NP)).congr
        fun k => ?_
      simp only [add_zero]; ring
    · refine ((summable_lieSphereSupBound_mul_pow m 1 hρ0 hρ1).mul_left (c₂ * NQ * ρ)).congr
        fun k => ?_
      rw [pow_succ]; ring
  · have hLz : lieNorm z ≤ ρ := by
      have := hmax hz; simp only [mem_ofPred_eq] at this; simp only [ρ]; linarith
    refine (h.norm_term_le hm k (hK hz)).trans (add_le_add ?_ ?_)
    · refine mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left
        (le_one_add_tsum_sq h.summable_P k) (lieSphereSupBound_nonneg m k))
        (pow_le_pow_left₀ (lieNorm_nonneg z) hLz k) (pow_nonneg (lieNorm_nonneg z) _) ?_)
        h.c₁_nonneg
      exact mul_nonneg (lieSphereSupBound_nonneg m k)
        (add_nonneg zero_le_one (tsum_nonneg fun _ => sq_nonneg _))
    · refine mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left
        (le_one_add_tsum_sq h.summable_Q k) (lieSphereSupBound_nonneg m (k + 1)))
        (pow_le_pow_left₀ (lieNorm_nonneg z) hLz (k + 1)) (pow_nonneg (lieNorm_nonneg z) _) ?_)
        h.c₂_nonneg
      exact mul_nonneg (lieSphereSupBound_nonneg m _)
        (add_nonneg zero_le_one (tsum_nonneg fun _ => sq_nonneg _))

/-- **[BDSVA, Theorem 4.1], holomorphy**: the complexified series is holomorphic in the Lie
ball (`differentiableOn_tsum_of_normallyConvergent`). -/
theorem Hypotheses.differentiableOn_complexified (hm : 0 < m) (h : D.Hypotheses c₁ c₂) :
    DifferentiableOn ℂ D.complexified (lieBall m) :=
  differentiableOn_tsum_of_normallyConvergent isOpen_lieBall D.differentiableOn_term
    fun _ hK hKc => h.normallyConvergent hm hK hKc

end FrobeniusData

/-- **Definition 4.1 of [BDSVA], for the solution set**: every function of the set has, in the
open unit ball, an expansion of Frobenius type (`FrobeniusData.IsExpansionOf`).  The paper
defines an operator `P(x, ∂ₓ)` of Frobenius type by this property of its null solutions in
`B̊(1)`; the operator enters only through that set (`IsFrobeniusType`). -/
def IsFrobeniusSolutionSet (Sol : Set (EuclideanSpace ℝ (Fin m) → EuclideanCliffordAlgebra m)) :
    Prop :=
  ∀ f ∈ Sol, ∃ D : FrobeniusData m, D.IsExpansionOf f

/-- **[BDSVA, Definition 4.1]**: an operator on Clifford-valued functions is of Frobenius type
when its null solutions in the open unit ball form a set of Frobenius type. -/
def IsFrobeniusType
    (Pop : (EuclideanSpace ℝ (Fin m) → EuclideanCliffordAlgebra m) →
      EuclideanSpace ℝ (Fin m) → EuclideanCliffordAlgebra m) : Prop :=
  IsFrobeniusSolutionSet {f | ∀ x : EuclideanSpace ℝ (Fin m), ‖x‖ < 1 → Pop f x = 0}

/-! ### The orthogonal pieces on the sphere -/

theorem norm_sphereCoordVec_le_supBound (hm : 0 < m) {k : ℕ} {H : CliffordPolynomial m}
    (hH : H ∈ homogeneousHarmonicSubmodule m k) (ω : unitSphere m) :
    ‖sphereCoordVec H ω‖ ≤ lieSphereSupBound m k * sphereL2Norm H := by
  refine (norm_sphereCoordVec_le hH ω).trans ?_
  unfold lieSphereSupBound
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (sphericalHarmonicSupConst_le_add_pow hm k) (norm_nonneg _)) (Real.sqrt_nonneg _)

theorem lieSphereSupBound_mono (m : ℕ) {k l : ℕ} (h : k ≤ l) :
    lieSphereSupBound m k ≤ lieSphereSupBound m l := by
  unfold lieSphereSupBound
  gcongr

theorem continuous_sphereCoordVec (R : CliffordPolynomial m) : Continuous (sphereCoordVec R) := by
  have h : sphereCoordVec R = fun ω => (PiLp.continuousLinearEquiv 2 ℂ
      (fun _ : Finset (Fin m) => ℂ)).symm fun S =>
        ((euclideanCliffordCoordinateEquiv m (sphereRestrict m R ω) S : ℝ) : ℂ) := rfl
  rw [h]
  refine (ContinuousLinearEquiv.continuous _).comp (continuous_pi fun S => ?_)
  exact Complex.continuous_ofReal.comp
    ((continuous_apply S).comp (continuous_sphereCoordinates_sphereRestrict R))

/-- `∫_S ⟨R(ω), Q(ω)⟩_{ℂ_m} dσ = ∫_S [R̄ Q]₀ dσ`, the inner product of `L²(S^{m−1}; ℝ_m)`. -/
theorem integral_inner_sphereCoordVec (R Q : CliffordPolynomial m) :
    ∫ ω, inner ℂ (sphereCoordVec R ω) (sphereCoordVec Q ω) ∂sphereMeasure m =
      ((inner ℝ (sphereRestrictL2 m R) (sphereRestrictL2 m Q) : ℝ) : ℂ) := by
  rw [inner_sphereRestrictL2, sphereScalarInner, ← integral_complex_ofReal]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  simp only [PiLp.inner_apply, RCLike.inner_apply', sphereCoordVec_apply, Complex.conj_ofReal]
  rw [cliffordScalarCoord_cliffordConj_mul]
  push_cast
  rfl

/-- `∫_S |R(ω)|² dσ = ‖R‖²`. -/
theorem integral_norm_sq_sphereCoordVec (R : CliffordPolynomial m) :
    ∫ ω, ‖sphereCoordVec R ω‖ ^ 2 ∂sphereMeasure m = sphereL2Norm R ^ 2 := by
  have hint := integrable_sphereMeasure_of_continuous
    ((continuous_sphereCoordVec R).inner (𝕜 := ℂ) (continuous_sphereCoordVec R))
  have h1 : ∫ ω, ‖sphereCoordVec R ω‖ ^ 2 ∂sphereMeasure m =
      RCLike.re (∫ ω, inner ℂ (sphereCoordVec R ω) (sphereCoordVec R ω) ∂sphereMeasure m) := by
    rw [← integral_re hint]
    simp_rw [inner_self_eq_norm_sq (𝕜 := ℂ)]
  rw [h1, integral_inner_sphereCoordVec, real_inner_self_eq_norm_sq]
  exact Complex.ofReal_re _

namespace FrobeniusData

variable (D : FrobeniusData m)

/-- The polynomial of the piece `(k, b)`: `P_k` for `b = false`, `x P̃_k` for `b = true`. -/
def piece (k : ℕ) (b : Bool) : CliffordPolynomial m :=
  if b then polynomialPosition (D.Q k) else D.P k

/-- The degree `k + b` of the piece `(k, b)`. -/
def pieceDeg (k : ℕ) (b : Bool) : ℕ := k + if b then 1 else 0

/-- The coefficient `a_{k,s}` or `b_{k,s}`. -/
def coef (k : ℕ) (b : Bool) (s : ℕ) : ℝ := if b then D.b k s else D.a k s

/-- The power series `α_k` or `β_k`. -/
def series (k : ℕ) (b : Bool) : ℂ → ℂ := powerSeriesFun (fun s => D.coef k b s)

theorem piece_mem (k : ℕ) (b : Bool) :
    D.piece k b ∈ homogeneousHarmonicSubmodule m (pieceDeg k b) := by
  cases b
  · exact mem_homogeneousHarmonicSubmodule_of_mem_homogeneousMonogenic (D.P_mem k)
  · exact polynomialPosition_mem_homogeneousHarmonicSubmodule (D.Q_mem k)

theorem piece_mem_homogeneous (k : ℕ) (b : Bool) :
    D.piece k b ∈ homogeneousCliffordSubmodule m (pieceDeg k b) :=
  ((mem_homogeneousHarmonicSubmodule _).1 (D.piece_mem k b)).1

theorem sphereL2Norm_piece (k : ℕ) (b : Bool) :
    sphereL2Norm (D.piece k b) = if b then sphereL2Norm (D.Q k) else sphereL2Norm (D.P k) := by
  cases b
  · rfl
  · exact sphereL2Norm_polynomialPosition _

theorem coef_radius (k : ℕ) (b : Bool) : RadiusGeOne (fun s => D.coef k b s) := by
  cases b
  · exact D.a_radius k
  · exact D.b_radius k

/-- **Orthogonality of the pieces** on `S^{m−1}`: `P_k ⊥ P_l` (`k ≠ l`), `P_k ⊥ ω P̃_l`, and
`ω P̃_k ⊥ ω P̃_l` (`k ≠ l`), multiplication by `ω` being unitary. -/
theorem inner_piece_eq_zero {k l : ℕ} {b c : Bool} (h : (k, b) ≠ (l, c)) :
    inner ℝ (sphereRestrictL2 m (D.piece k b)) (sphereRestrictL2 m (D.piece l c)) = 0 := by
  cases b <;> cases c <;> simp only [piece, Bool.false_eq_true, ↓reduceIte]
  · rw [inner_sphereRestrictL2]
    exact sphereScalarInner_homogeneousMonogenic_eq_zero_of_ne (D.P_mem k) (D.P_mem l)
      fun hkl => h (by rw [hkl])
  · rw [inner_sphereRestrictL2]
    exact sphereScalarInner_homogeneousMonogenic_polynomialPosition_eq_zero (D.P_mem k)
      (D.Q_mem l)
  · rw [real_inner_comm, inner_sphereRestrictL2]
    exact sphereScalarInner_homogeneousMonogenic_polynomialPosition_eq_zero (D.P_mem l)
      (D.Q_mem k)
  · rw [← spherePositionL2_sphereRestrictL2, ← spherePositionL2_sphereRestrictL2,
      LinearIsometryEquiv.inner_map_map, inner_sphereRestrictL2]
    exact sphereScalarInner_homogeneousMonogenic_eq_zero_of_ne (D.Q_mem k) (D.Q_mem l)
      fun hkl => h (by rw [hkl])

theorem lieSq_smul_euclideanRealPoint (c : ℂ) (ω : unitSphere m) :
    lieSq (c • euclideanRealPoint (ω : EuclideanSpace ℝ (Fin m))) = c ^ 2 := by
  rw [lieSq_smul, ← complexPoint_zero_right,
    lieSq_complexPoint_of_inner_eq_zero (inner_zero_right _)]
  simp

/-- **The terms on the complex line through `ω`**: `α_k(c²) cᵏ P_k(ω) + β_k(c²) c^{k+1} ω P̃_k(ω)`
at `z = cω`. -/
theorem term_smul_euclideanRealPoint (k : ℕ) (c : ℂ) (ω : unitSphere m) :
    D.term k (c • euclideanRealPoint (ω : EuclideanSpace ℝ (Fin m))) =
      ∑ b : Bool, (D.series k b (c ^ 2) * c ^ pieceDeg k b) • sphereCoordVec (D.piece k b) ω := by
  have hP := ((mem_homogeneousMonogenicSubmodule _).1 (D.P_mem k)).1
  have hQ := polynomialPosition_mem_homogeneous
    ((mem_homogeneousMonogenicSubmodule _).1 (D.Q_mem k)).1
  rw [Fintype.sum_bool, term, lieSq_smul_euclideanRealPoint,
    cliffordComplexify_smul_euclideanRealPoint hP, cliffordComplexify_smul_euclideanRealPoint hQ]
  simp only [series, coef, piece, pieceDeg, Bool.false_eq_true, ↓reduceIte, add_zero, smul_smul]
  rw [add_comm]

theorem Hypotheses.norm_series_le {c₁ c₂ : ℝ} {D : FrobeniusData m} (h : D.Hypotheses c₁ c₂)
    (k : ℕ) (b : Bool) {u : ℂ} (hu : ‖u‖ < 1) :
    ‖D.series k b u‖ ≤ if b then c₂ else c₁ := by
  cases b
  · exact h.alpha_le k u hu
  · exact h.beta_le k u hu

end FrobeniusData

/-- `HasSum` over `ℕ × Bool` of a summable family, by fibers. -/
theorem hasSum_fiber_bool {V : Type*} [NormedAddCommGroup V]
    {f : ℕ × Bool → V} (hf : Summable f) :
    HasSum (fun k => ∑ b : Bool, f (k, b)) (∑' p, f p) :=
  hf.hasSum.prod_fiberwise fun _ => hasSum_fintype _

/-- A summable majorant in `k` gives summability over `ℕ × Bool`. -/
theorem summable_prod_bool_of_le {f : ℕ × Bool → ℝ} {u : ℕ → ℝ} (hf0 : 0 ≤ f)
    (hu : Summable u) (hfu : ∀ k b, f (k, b) ≤ u k) : Summable f := by
  have hu0 : ∀ k, 0 ≤ u k := fun k => (hf0 (k, false)).trans (hfu k false)
  refine Summable.of_nonneg_of_le hf0 (fun p => (hfu p.1 p.2).trans_eq (mul_one _).symm)
    (hu.mul_of_nonneg (Summable.of_finite (f := fun _ : Bool => (1 : ℝ))) hu0
      fun _ => zero_le_one)

namespace FrobeniusData

variable {D : FrobeniusData m} {c₁ c₂ : ℝ}

/-- **The remark of [BDSVA, p. 6]: `L²` boundary behaviour on `S^{m−1}`**: under the hypotheses
of Theorem 4.1, for `0 ≤ r < 1`, `∫_S |f(rω)|² dσ(ω) ≤ ∑_k (c₁² ‖P_k‖² + c₂² ‖P̃_k‖²)`; on the
sphere the terms `α_k(r²) rᵏ P_k(ω)` and `β_k(r²) r^{k+1} ω P̃_k(ω)` are orthogonal. -/
theorem Hypotheses.integral_norm_sq_real_le (hm : 0 < m) (h : D.Hypotheses c₁ c₂) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∫ ω, ‖D.complexified ((r : ℂ) • euclideanRealPoint (ω : EuclideanSpace ℝ (Fin m)))‖ ^ 2
        ∂sphereMeasure m ≤
      ∑' k, (c₁ ^ 2 * sphereL2Norm (D.P k) ^ 2 + c₂ ^ 2 * sphereL2Norm (D.Q k) ^ 2) := by
  set c : ℕ × Bool → ℂ := fun p => D.series p.1 p.2 ((r : ℂ) ^ 2) * (r : ℂ) ^ pieceDeg p.1 p.2
  set g : ℕ × Bool → unitSphere m → CliffordCoordVec m := fun p ω =>
    c p • sphereCoordVec (D.piece p.1 p.2) ω
  have hr2 : ‖(r : ℂ) ^ 2‖ < 1 := by
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0]; nlinarith
  set ρ := (r + 1) / 2
  have hρ0 : 0 < ρ := by simp only [ρ]; linarith
  have hρ1 : ρ < 1 := by simp only [ρ]; linarith
  set NP := 1 + ∑' j, sphereL2Norm (D.P j) ^ 2
  set NQ := 1 + ∑' j, sphereL2Norm (D.Q j) ^ 2
  -- a summable bound for the pieces
  set B : ℕ × Bool → ℝ := fun p => ‖c p‖ * (lieSphereSupBound m (pieceDeg p.1 p.2) *
    sphereL2Norm (D.piece p.1 p.2))
  have hgB : ∀ p ω, ‖g p ω‖ ≤ B p := fun p ω => by
    simp only [g, B, norm_smul]
    exact mul_le_mul_of_nonneg_left
      (norm_sphereCoordVec_le_supBound hm (D.piece_mem p.1 p.2) ω) (norm_nonneg _)
  have hρr : r ≤ ρ := by simp only [ρ]; linarith
  have hcρ : ∀ p : ℕ × Bool, ‖c p‖ ≤ max c₁ c₂ * ρ ^ p.1 := fun p => by
    simp only [c, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0]
    refine mul_le_mul ((h.norm_series_le p.1 p.2 hr2).trans ?_)
      (((pow_le_pow_of_le_one hr0 hr1.le (by unfold pieceDeg; omega)).trans
        (pow_le_pow_left₀ hr0 hρr _))) (by positivity) (le_max_of_le_left h.c₁_nonneg)
    split_ifs <;> simp
  have hcb : ∀ p : ℕ × Bool, ‖c p‖ ≤ if p.2 then c₂ else c₁ := fun p => by
    simp only [c, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0]
    calc ‖D.series p.1 p.2 ((r : ℂ) ^ 2)‖ * r ^ pieceDeg p.1 p.2
        ≤ (if p.2 then c₂ else c₁) * 1 :=
          mul_le_mul (h.norm_series_le p.1 p.2 hr2) (pow_le_one₀ hr0 hr1.le) (by positivity)
            (by split_ifs; exacts [h.c₂_nonneg, h.c₁_nonneg])
      _ = _ := mul_one _
  have hB0 : ∀ p, 0 ≤ B p := fun p =>
    mul_nonneg (norm_nonneg _) (mul_nonneg (lieSphereSupBound_nonneg _ _) (norm_nonneg _))
  have hNP : ∀ k, sphereL2Norm (D.P k) ≤ NP + NQ := fun k =>
    (le_one_add_tsum_sq h.summable_P k).trans
      (le_add_of_nonneg_right (add_nonneg zero_le_one (tsum_nonneg fun _ => sq_nonneg _)))
  have hNQ : ∀ k, sphereL2Norm (D.Q k) ≤ NP + NQ := fun k =>
    (le_one_add_tsum_sq h.summable_Q k).trans
      (le_add_of_nonneg_left (add_nonneg zero_le_one (tsum_nonneg fun _ => sq_nonneg _)))
  have hBs : Summable B := by
    refine summable_prod_bool_of_le hB0
      (u := fun k => max c₁ c₂ * (NP + NQ) * (lieSphereSupBound m (k + 1) * ρ ^ k))
      ((summable_lieSphereSupBound_mul_pow m 1 hρ0 hρ1).mul_left _) fun k b => ?_
    have hpiece : sphereL2Norm (D.piece k b) ≤ NP + NQ := by
      rw [sphereL2Norm_piece]; split_ifs; exacts [hNQ k, hNP k]
    calc B (k, b) ≤ max c₁ c₂ * ρ ^ k * (lieSphereSupBound m (k + 1) * (NP + NQ)) :=
          mul_le_mul (hcρ (k, b)) (mul_le_mul (lieSphereSupBound_mono m
            (by unfold pieceDeg; split_ifs <;> omega)) hpiece (norm_nonneg _)
            (lieSphereSupBound_nonneg _ _))
            (mul_nonneg (lieSphereSupBound_nonneg _ _) (norm_nonneg _))
            (mul_nonneg (le_max_of_le_left h.c₁_nonneg) (pow_nonneg hρ0.le _))
      _ = _ := by ring
  have horth : ∀ p q, p ≠ q →
      ∫ ω, inner ℂ (g p ω) (g q ω) ∂sphereMeasure m = 0 := fun p q hpq => by
    simp only [g, inner_smul_left, inner_smul_right]
    rw [integral_const_mul, integral_const_mul, integral_inner_sphereCoordVec,
      D.inner_piece_eq_zero hpq]
    simp
  have hpar := hasSum_integral_norm_sq_of_orthogonal (μ := sphereMeasure m) (g := g)
    (fun p => ((continuous_sphereCoordVec _).const_smul (c p)).aestronglyMeasurable) hB0 hBs
    hgB horth
  have hpt : ∀ ω : unitSphere m,
      D.complexified ((r : ℂ) • euclideanRealPoint (ω : EuclideanSpace ℝ (Fin m))) =
        ∑' p, g p ω := fun ω => by
    have hs : Summable fun p => g p ω := Summable.of_norm_bounded hBs fun p => hgB p ω
    refine Eq.trans ?_ (hasSum_fiber_bool hs).tsum_eq
    unfold complexified
    congr 1
    funext k
    rw [term_smul_euclideanRealPoint]
  simp_rw [hpt]
  have hgn : ∀ p, ∫ ω, ‖g p ω‖ ^ 2 ∂sphereMeasure m =
      ‖c p‖ ^ 2 * sphereL2Norm (D.piece p.1 p.2) ^ 2 := fun p => by
    simp only [g, norm_smul, mul_pow]
    rw [integral_const_mul, integral_norm_sq_sphereCoordVec]
  set d : ℕ × Bool → ℝ := fun p => (if p.2 then c₂ else c₁) ^ 2 *
    sphereL2Norm (D.piece p.1 p.2) ^ 2
  have hd0 : ∀ p, 0 ≤ d p := fun p => by positivity
  have hds : Summable d := summable_prod_bool_of_le hd0 (h.summable_P.mul_left (c₁ ^ 2) |>.add
    (h.summable_Q.mul_left (c₂ ^ 2))) fun k b => by
      simp only [d, sphereL2Norm_piece]
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> nlinarith [sq_nonneg c₁,
        sq_nonneg c₂, sq_nonneg (sphereL2Norm (D.P k)), sq_nonneg (sphereL2Norm (D.Q k))]
  have hle : ∀ p, ∫ ω, ‖g p ω‖ ^ 2 ∂sphereMeasure m ≤ d p := fun p => by
    rw [hgn]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hcb p) 2) (sq_nonneg _)
  calc _ ≤ ∑' p, d p := hasSum_le hle hpar hds.hasSum
    _ = _ := by
      rw [← (hasSum_fiber_bool hds).tsum_eq]
      congr 1
      funext k
      simp only [d, Fintype.sum_bool, sphereL2Norm_piece, Bool.false_eq_true, ↓reduceIte]
      ring

end FrobeniusData

/-! ### The double series on the Lie sphere -/

namespace FrobeniusData

variable (D : FrobeniusData m)

/-- The `θ`-frequency `k + b + 2s` of the term `(k, b, s)` of the double series. -/
def freq (i : ℕ × Bool × ℕ) : ℕ := pieceDeg i.1 i.2.1 + 2 * i.2.2

/-- **The term `(k, b, s)` of the double series on the Lie sphere** [BDSVA, p. 5]:
`a_{k,s} e^{i(k+2s)θ} P_k(ω)` (`b = false`) or `b_{k,s} e^{i(k+2s+1)θ} ω P̃_k(ω)` (`b = true`),
the value at `e^{iθ}ω` of `a_{k,s} z^{2s} P_k(z)`, resp. `b_{k,s} z^{2s} z P̃_k(z)`. -/
def lsTerm (i : ℕ × Bool × ℕ) (q : ℝ × unitSphere m) : CliffordCoordVec m :=
  ((D.coef i.1 i.2.1 i.2.2 : ℂ) * Complex.exp (((freq i : ℝ) * q.1 : ℝ) * I)) •
    sphereCoordVec (D.piece i.1 i.2.1) q.2

/-- The weight `∫ |lsTerm i|² dθ dσ = 2π a_{k,s}² ‖P_k‖²` (resp. `2π b_{k,s}² ‖P̃_k‖²`). -/
def lsWeight (i : ℕ × Bool × ℕ) : ℝ :=
  2 * Real.pi * (D.coef i.1 i.2.1 i.2.2 ^ 2 * sphereL2Norm (D.piece i.1 i.2.1) ^ 2)

theorem lsWeight_nonneg (i : ℕ × Bool × ℕ) : 0 ≤ D.lsWeight i := by
  unfold lsWeight; positivity

theorem continuous_lsTerm (i : ℕ × Bool × ℕ) : Continuous (D.lsTerm i) :=
  (by fun_prop : Continuous fun q : ℝ × unitSphere m =>
    (D.coef i.1 i.2.1 i.2.2 : ℂ) * Complex.exp (((freq i : ℝ) * q.1 : ℝ) * I)).smul
    ((continuous_sphereCoordVec _).comp continuous_snd)

theorem exists_bound_lsTerm (i : ℕ × Bool × ℕ) : ∃ C, ∀ q, ‖D.lsTerm i q‖ ≤ C := by
  obtain ⟨M, hM⟩ := (isCompact_univ (X := unitSphere m)).exists_bound_of_continuousOn
    (continuous_sphereCoordVec (D.piece i.1 i.2.1)).continuousOn
  refine ⟨|D.coef i.1 i.2.1 i.2.2| * M, fun q => ?_⟩
  rw [lsTerm, norm_smul, norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one,
    Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hM q.2 (Set.mem_univ _)) (abs_nonneg _)

/-- `∫ ⟨lsTerm i, lsTerm j⟩ = a_i a_j (∫₀^{2π} e^{i(n_j − n_i)θ} dθ) ⟨P_i, P_j⟩_{L²(S)}`. -/
theorem integral_inner_lsTerm (i j : ℕ × Bool × ℕ) :
    ∫ q, inner ℂ (D.lsTerm i q) (D.lsTerm j q) ∂lieSphereMeasure m =
      ((D.coef i.1 i.2.1 i.2.2 * D.coef j.1 j.2.1 j.2.2 : ℝ) : ℂ) *
        ((∫ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
          starRingEnd ℂ (Complex.exp (((freq i : ℝ) * θ : ℝ) * I)) *
            Complex.exp (((freq j : ℝ) * θ : ℝ) * I)) *
          ((inner ℝ (sphereRestrictL2 m (D.piece i.1 i.2.1))
            (sphereRestrictL2 m (D.piece j.1 j.2.1)) : ℝ) : ℂ)) := by
  have e : ∀ q : ℝ × unitSphere m, inner ℂ (D.lsTerm i q) (D.lsTerm j q) =
      ((D.coef i.1 i.2.1 i.2.2 * D.coef j.1 j.2.1 j.2.2 : ℝ) : ℂ) *
        ((starRingEnd ℂ (Complex.exp (((freq i : ℝ) * q.1 : ℝ) * I)) *
          Complex.exp (((freq j : ℝ) * q.1 : ℝ) * I)) *
          inner ℂ (sphereCoordVec (D.piece i.1 i.2.1) q.2)
            (sphereCoordVec (D.piece j.1 j.2.1) q.2)) := fun q => by
    simp only [lsTerm, inner_smul_left, inner_smul_right, map_mul, Complex.conj_ofReal]
    push_cast
    ring
  simp_rw [e]
  rw [integral_const_mul, lieSphereMeasure, integral_prod_mul
    (fun θ : ℝ => starRingEnd ℂ (Complex.exp (((freq i : ℝ) * θ : ℝ) * I)) *
      Complex.exp (((freq j : ℝ) * θ : ℝ) * I))
    (fun ω : unitSphere m => inner ℂ (sphereCoordVec (D.piece i.1 i.2.1) ω)
      (sphereCoordVec (D.piece j.1 j.2.1) ω)), integral_inner_sphereCoordVec]

theorem integral_Ioc_conj_exp_mul_self (n : ℕ) :
    ∫ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), starRingEnd ℂ (Complex.exp (((n : ℝ) * θ : ℝ) * I)) *
      Complex.exp (((n : ℝ) * θ : ℝ) * I) = ((2 * Real.pi : ℝ) : ℂ) := by
  have e : ∀ θ : ℝ, starRingEnd ℂ (Complex.exp (((n : ℝ) * θ : ℝ) * I)) *
      Complex.exp (((n : ℝ) * θ : ℝ) * I) = 1 := fun θ => by
    rw [Complex.conj_mul', Complex.norm_exp_ofReal_mul_I]; simp
  simp_rw [e]
  rw [setIntegral_const, Real.volume_real_Ioc_of_le (by positivity), sub_zero,
    Complex.real_smul, mul_one]

/-- **Orthogonality of the double series**: distinct `(k, b, s)` are orthogonal in
`L²(dθ dσ)`, by the sphere (`inner_piece_eq_zero`) or by the frequency. -/
theorem integral_inner_lsTerm_eq_zero {i j : ℕ × Bool × ℕ} (hij : i ≠ j) :
    ∫ q, inner ℂ (D.lsTerm i q) (D.lsTerm j q) ∂lieSphereMeasure m = 0 := by
  rw [integral_inner_lsTerm]
  by_cases hkb : (i.1, i.2.1) = (j.1, j.2.1)
  · have hs : i.2.2 ≠ j.2.2 := fun hs => hij (by
      obtain ⟨k, b, s⟩ := i; obtain ⟨k', b', s'⟩ := j
      simp only [Prod.mk.injEq] at hkb hs ⊢
      exact ⟨hkb.1, hkb.2, hs⟩)
    have hf : freq i ≠ freq j := by
      simp only [Prod.mk.injEq] at hkb
      unfold freq; rw [hkb.1, hkb.2]; omega
    rw [integral_Ioc_conj_exp_mul_exp hf]
    simp
  · rw [D.inner_piece_eq_zero hkb]
    simp

theorem integral_norm_sq_lsTerm (i : ℕ × Bool × ℕ) :
    ∫ q, ‖D.lsTerm i q‖ ^ 2 ∂lieSphereMeasure m = D.lsWeight i := by
  obtain ⟨C, hC⟩ := D.exists_bound_lsTerm i
  have hint := integrable_inner_of_bound (μ := lieSphereMeasure m)
    (D.continuous_lsTerm i).aestronglyMeasurable (D.continuous_lsTerm i).aestronglyMeasurable
    hC hC
  have h1 : ∫ q, ‖D.lsTerm i q‖ ^ 2 ∂lieSphereMeasure m =
      RCLike.re (∫ q, inner ℂ (D.lsTerm i q) (D.lsTerm i q) ∂lieSphereMeasure m) := by
    rw [← integral_re hint]
    simp_rw [inner_self_eq_norm_sq (𝕜 := ℂ)]
  rw [h1, integral_inner_lsTerm, integral_Ioc_conj_exp_mul_self, real_inner_self_eq_norm_sq,
    lsWeight]
  simp only [RCLike.re_to_complex]
  norm_cast
  ring

end FrobeniusData

namespace FrobeniusData

variable {D : FrobeniusData m} {c₁ c₂ : ℝ}

/-- **Parseval on circles for the coefficients**: `∑ₛ a_{k,s}² ≤ c₁²`, `∑ₛ b_{k,s}² ≤ c₂²`. -/
theorem Hypotheses.coef_sq (h : D.Hypotheses c₁ c₂) (k : ℕ) (b : Bool) :
    Summable (fun s => D.coef k b s ^ 2) ∧
      ∑' s, D.coef k b s ^ 2 ≤ (if b then c₂ else c₁) ^ 2 := by
  cases b
  · exact summable_sq_and_tsum_sq_le (D.a_radius k) (h.alpha_le k)
  · exact summable_sq_and_tsum_sq_le (D.b_radius k) (h.beta_le k)

theorem Hypotheses.abs_coef_le (h : D.Hypotheses c₁ c₂) (k : ℕ) (b : Bool) (s : ℕ) :
    |D.coef k b s| ≤ max c₁ c₂ := by
  have hc : 0 ≤ (if b then c₂ else c₁) := by split_ifs; exacts [h.c₂_nonneg, h.c₁_nonneg]
  refine (abs_le_of_sq_le_sq ?_ hc).trans (by split_ifs <;> simp)
  exact ((h.coef_sq k b).1.le_tsum s fun _ _ => sq_nonneg _).trans (h.coef_sq k b).2

/-- The pointwise bound of the terms of the double series. -/
theorem Hypotheses.norm_lsTerm_le (hm : 0 < m) (h : D.Hypotheses c₁ c₂) (i : ℕ × Bool × ℕ)
    (q : ℝ × unitSphere m) :
    ‖D.lsTerm i q‖ ≤ max c₁ c₂ * (lieSphereSupBound m (i.1 + 1) *
      ((1 + ∑' j, sphereL2Norm (D.P j) ^ 2) + (1 + ∑' j, sphereL2Norm (D.Q j) ^ 2))) := by
  rw [lsTerm, norm_smul, norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one,
    Real.norm_eq_abs]
  have hpiece : sphereL2Norm (D.piece i.1 i.2.1) ≤
      (1 + ∑' j, sphereL2Norm (D.P j) ^ 2) + (1 + ∑' j, sphereL2Norm (D.Q j) ^ 2) := by
    rw [sphereL2Norm_piece]
    split_ifs
    · exact (le_one_add_tsum_sq h.summable_Q _).trans
        (le_add_of_nonneg_left (add_nonneg zero_le_one (tsum_nonneg fun _ => sq_nonneg _)))
    · exact (le_one_add_tsum_sq h.summable_P _).trans
        (le_add_of_nonneg_right (add_nonneg zero_le_one (tsum_nonneg fun _ => sq_nonneg _)))
  refine mul_le_mul (h.abs_coef_le _ _ _) ((norm_sphereCoordVec_le_supBound hm
    (D.piece_mem i.1 i.2.1) q.2).trans (mul_le_mul (lieSphereSupBound_mono m
      (by unfold pieceDeg; split_ifs <;> omega)) hpiece (norm_nonneg _)
      (lieSphereSupBound_nonneg _ _))) (norm_nonneg _) (le_max_of_le_left h.c₁_nonneg)

/-- A summable majorant `C ρ^{k+b+2s} sup ‖lsTerm‖` of the double series, `0 < ρ < 1`. -/
theorem Hypotheses.summable_majorant (h : D.Hypotheses c₁ c₂) {C ρ : ℝ} (hC : 0 ≤ C)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    Summable fun i : ℕ × Bool × ℕ => C * ρ ^ freq i * (max c₁ c₂ *
      (lieSphereSupBound m (i.1 + 1) * ((1 + ∑' j, sphereL2Norm (D.P j) ^ 2) +
        (1 + ∑' j, sphereL2Norm (D.Q j) ^ 2)))) := by
  set N := (1 + ∑' j, sphereL2Norm (D.P j) ^ 2) + (1 + ∑' j, sphereL2Norm (D.Q j) ^ 2)
  have hN : 0 ≤ N := by positivity
  have hmax : 0 ≤ max c₁ c₂ := le_max_of_le_left h.c₁_nonneg
  have hg : Summable fun p : Bool × ℕ => (1 : ℝ) * (ρ ^ 2) ^ p.2 :=
    (Summable.of_finite (f := fun _ : Bool => (1 : ℝ))).mul_of_nonneg
      (summable_geometric_of_lt_one (by positivity) (by nlinarith)) (fun _ => zero_le_one)
      fun _ => by positivity
  have hf : Summable fun k : ℕ => C * max c₁ c₂ * N * (lieSphereSupBound m (k + 1) * ρ ^ k) :=
    (summable_lieSphereSupBound_mul_pow m 1 hρ0 hρ1).mul_left _
  refine Summable.of_nonneg_of_le (fun i => ?_) (fun i => ?_)
    (hf.mul_of_nonneg hg (fun k => mul_nonneg (by positivity)
      (mul_nonneg (lieSphereSupBound_nonneg _ _) (pow_nonneg hρ0.le _))) fun p => by positivity)
  · exact mul_nonneg (mul_nonneg hC (pow_nonneg hρ0.le _))
      (mul_nonneg hmax (mul_nonneg (lieSphereSupBound_nonneg _ _) hN))
  · obtain ⟨k, b, s⟩ := i
    have hfr : ρ ^ freq (k, b, s) ≤ ρ ^ k * (ρ ^ 2) ^ s := by
      rw [← pow_mul, ← pow_add, show freq (k, b, s) = pieceDeg k b + 2 * s from rfl]
      exact pow_le_pow_of_le_one hρ0.le hρ1.le (by unfold pieceDeg; split_ifs <;> omega)
    simp only
    calc C * ρ ^ freq (k, b, s) * (max c₁ c₂ * (lieSphereSupBound m (k + 1) * N))
        ≤ C * (ρ ^ k * (ρ ^ 2) ^ s) * (max c₁ c₂ * (lieSphereSupBound m (k + 1) * N)) := by
          gcongr
          exact mul_nonneg hmax (mul_nonneg (lieSphereSupBound_nonneg _ _) hN)
      _ = _ := by ring

/-- **Parseval on the Lie sphere**: for real coefficients `λᵢ = O(ρ^{freq i})`, `ρ < 1`,
`∫∫ |∑ᵢ λᵢ lsTermᵢ|² dθ dσ = ∑ᵢ λᵢ² lsWeightᵢ`. -/
theorem Hypotheses.hasSum_integral_norm_sq (hm : 0 < m) (h : D.Hypotheses c₁ c₂)
    {lam : ℕ × Bool × ℕ → ℝ} {C ρ : ℝ} (hC : 0 ≤ C) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hlam : ∀ i, |lam i| ≤ C * ρ ^ freq i) :
    HasSum (fun i => lam i ^ 2 * D.lsWeight i)
      (∫ q, ‖∑' i, (lam i : ℂ) • D.lsTerm i q‖ ^ 2 ∂lieSphereMeasure m) := by
  have hB := h.summable_majorant (D := D) hC hρ0 hρ1
  have h' := hasSum_integral_norm_sq_of_orthogonal (μ := lieSphereMeasure m)
    (g := fun i q => (lam i : ℂ) • D.lsTerm i q)
    (fun i => ((continuous_const (y := (lam i : ℂ))).smul
      (D.continuous_lsTerm i)).aestronglyMeasurable)
    (fun i => mul_nonneg (mul_nonneg hC (pow_nonneg hρ0.le _))
      (mul_nonneg (le_max_of_le_left h.c₁_nonneg) (mul_nonneg (lieSphereSupBound_nonneg _ _)
        (by positivity)))) hB
    (fun i q => by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul (hlam i) (h.norm_lsTerm_le hm i q) (norm_nonneg _)
        (mul_nonneg hC (pow_nonneg hρ0.le _)))
    (fun i j hij => by
      simp only [inner_smul_left, inner_smul_right, Complex.conj_ofReal]
      rw [integral_const_mul, integral_const_mul, D.integral_inner_lsTerm_eq_zero hij]
      simp)
  convert h' using 1
  funext i
  simp only [norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [integral_const_mul, D.integral_norm_sq_lsTerm]

/-- **The double series on the Lie sphere of radius `r`** [BDSVA, proof of Theorem 4.1, p. 5]:
at `z = re^{iθ}ω`, `f(z) = ∑_{k,b,s} r^{k+b+2s} lsTerm_{k,b,s}(θ, ω)`. -/
theorem Hypotheses.hasSum_complexified (hm : 0 < m) (h : D.Hypotheses c₁ c₂) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (q : ℝ × unitSphere m) :
    HasSum (fun i => ((r ^ freq i : ℝ) : ℂ) • D.lsTerm i q)
      (D.complexified ((r : ℂ) • lieSpherePoint q.1 (q.2 : EuclideanSpace ℝ (Fin m)))) := by
  set ρ := (r + 1) / 2
  have hρ0 : 0 < ρ := by simp only [ρ]; linarith
  have hρ1 : ρ < 1 := by simp only [ρ]; linarith
  set G : ℕ × Bool × ℕ → CliffordCoordVec m := fun i => ((r ^ freq i : ℝ) : ℂ) • D.lsTerm i q
  have hG : Summable G := Summable.of_norm_bounded (h.summable_majorant (D := D) zero_le_one
    hρ0 hρ1) fun i => by
      simp only [G, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_pow, abs_of_nonneg hr0]
      refine mul_le_mul ?_ (h.norm_lsTerm_le hm i q) (norm_nonneg _) (by positivity)
      rw [one_mul]
      exact pow_le_pow_left₀ hr0 (by simp only [ρ]; linarith) _
  set c : ℂ := (r : ℂ) * Complex.exp ((q.1 : ℂ) * I)
  have hz : (r : ℂ) • lieSpherePoint q.1 (q.2 : EuclideanSpace ℝ (Fin m)) =
      c • euclideanRealPoint (q.2 : EuclideanSpace ℝ (Fin m)) := by
    rw [lieSpherePoint, smul_smul]
  have hcpow : ∀ n : ℕ, c ^ n = ((r ^ n : ℝ) : ℂ) * Complex.exp (((n : ℝ) * q.1 : ℝ) * I) :=
    fun n => by
      rw [mul_pow, ← Complex.exp_nat_mul]
      push_cast
      ring_nf
  have hc2 : ‖c ^ 2‖ < 1 := by
    rw [norm_pow, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0,
      Complex.norm_exp_ofReal_mul_I, mul_one]
    nlinarith
  -- the fibers `(k, b)`
  have hX : ∀ k b, HasSum (fun s => G (k, b, s))
      ((D.series k b (c ^ 2) * c ^ pieceDeg k b) • sphereCoordVec (D.piece k b) q.2) :=
    fun k b => by
      have hs := (((D.coef_radius k b).hasSum hc2).mul_right (c ^ pieceDeg k b)).smul_const
        (sphereCoordVec (D.piece k b) q.2)
      rw [show D.series k b (c ^ 2) = powerSeriesFun (fun s => D.coef k b s) (c ^ 2) from rfl]
      convert hs using 1
      funext s
      simp only [G, lsTerm, smul_smul]
      congr 1
      rw [← pow_mul, mul_assoc, ← pow_add, hcpow]
      unfold freq
      push_cast
      rw [show pieceDeg k b + 2 * s = 2 * s + pieceDeg k b by ring]
      ring_nf
  have hk : ∀ k, HasSum (fun p : Bool × ℕ => G (k, p))
      (D.term k ((r : ℂ) • lieSpherePoint q.1 (q.2 : EuclideanSpace ℝ (Fin m)))) := fun k => by
    have hs := hG.prod_factor k
    have h2 := hs.hasSum.prod_fiberwise fun b => hX k b
    rw [hz, term_smul_euclideanRealPoint, ← h2.unique (hasSum_fintype _)]
    exact hs.hasSum
  have htot := hG.hasSum.prod_fiberwise hk
  rw [complexified, htot.tsum_eq]
  exact hG.hasSum

end FrobeniusData

namespace FrobeniusData

variable {D : FrobeniusData m} {c₁ c₂ : ℝ}

/-- **The weights are summable**, with `∑ lsWeight ≤ 2π ∑_k (c₁² ‖P_k‖² + c₂² ‖P̃_k‖²)`:
for each `k` the sum over `s` is `2π ‖P_k‖² ∑ₛ a_{k,s}² ≤ 2π c₁² ‖P_k‖²` (Parseval on circles,
`Hypotheses.coef_sq`), and likewise for the `β` part. -/
theorem Hypotheses.summable_lsWeight (h : D.Hypotheses c₁ c₂) :
    Summable D.lsWeight ∧ ∑' i, D.lsWeight i ≤
      2 * Real.pi * ∑' k, (c₁ ^ 2 * sphereL2Norm (D.P k) ^ 2 +
        c₂ ^ 2 * sphereL2Norm (D.Q k) ^ 2) := by
  set W : ℕ → Bool → ℝ := fun k b =>
    2 * Real.pi * ((if b then c₂ else c₁) ^ 2 * sphereL2Norm (D.piece k b) ^ 2)
  have hfib : ∀ k b, HasSum (fun s => D.lsWeight (k, b, s))
      (2 * Real.pi * ((∑' s, D.coef k b s ^ 2) * sphereL2Norm (D.piece k b) ^ 2)) := fun k b => by
    have := (((h.coef_sq k b).1.hasSum).mul_right (sphereL2Norm (D.piece k b) ^ 2)).mul_left
      (2 * Real.pi)
    exact this
  have hfibW : ∀ k b, 2 * Real.pi * ((∑' s, D.coef k b s ^ 2) * sphereL2Norm (D.piece k b) ^ 2)
      ≤ W k b := fun k b =>
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (h.coef_sq k b).2 (sq_nonneg _))
      (by positivity)
  have hW : ∀ k, W k false + W k true =
      2 * Real.pi * (c₁ ^ 2 * sphereL2Norm (D.P k) ^ 2 + c₂ ^ 2 * sphereL2Norm (D.Q k) ^ 2) :=
    fun k => by simp only [W, sphereL2Norm_piece, Bool.false_eq_true, ↓reduceIte]; ring
  have hWs : Summable fun k => W k false + W k true := by
    simp_rw [hW]
    exact ((h.summable_P.mul_left _).add (h.summable_Q.mul_left _)).mul_left _
  have hinner : ∀ k, Summable (fun p : Bool × ℕ => D.lsWeight (k, p)) ∧
      ∑' p : Bool × ℕ, D.lsWeight (k, p) ≤ W k false + W k true := fun k => by
    have hs : Summable (fun p : Bool × ℕ => D.lsWeight (k, p)) :=
      (summable_prod_of_nonneg (fun p => D.lsWeight_nonneg _)).2
        ⟨fun b => (hfib k b).summable, Summable.of_finite⟩
    refine ⟨hs, ?_⟩
    rw [hs.tsum_prod, tsum_fintype, Fintype.sum_bool, (hfib k true).tsum_eq,
      (hfib k false).tsum_eq, add_comm]
    exact add_le_add (hfibW k false) (hfibW k true)
  have hsum : Summable D.lsWeight :=
    (summable_prod_of_nonneg (fun i => D.lsWeight_nonneg i)).2 ⟨fun k => (hinner k).1,
      Summable.of_nonneg_of_le (fun k => tsum_nonneg fun _ => D.lsWeight_nonneg _)
        (fun k => (hinner k).2) hWs⟩
  refine ⟨hsum, ?_⟩
  rw [hsum.tsum_prod, ← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun k => ?_) ?_ (hWs.congr hW)
  · rw [← hW]; exact (hinner k).2
  · exact Summable.of_nonneg_of_le (fun k => tsum_nonneg fun _ => D.lsWeight_nonneg _)
      (fun k => (hinner k).2) hWs

/-- **The norm bound of [BDSVA, proof of Theorem 4.1, p. 6], corrected**: for `0 ≤ r < 1`,
`∫₀^{2π} ∫_S |f(re^{iθ}ω)|² dσ dθ ≤ 2π ∑_k (c₁² ‖P_k‖² + c₂² ‖P̃_k‖²)`, with `c₁ = sup |α_k|`,
`c₂ = sup |β_k|`.  The paper prints `c₁, c₂` for `c₁², c₂²` (`not_printed_norm_bound`). -/
theorem Hypotheses.integral_norm_sq_le (hm : 0 < m) (h : D.Hypotheses c₁ c₂) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∫ q, ‖D.complexified ((r : ℂ) • lieSpherePoint q.1 (q.2 : EuclideanSpace ℝ (Fin m)))‖ ^ 2
        ∂lieSphereMeasure m ≤
      2 * Real.pi * ∑' k, (c₁ ^ 2 * sphereL2Norm (D.P k) ^ 2 +
        c₂ ^ 2 * sphereL2Norm (D.Q k) ^ 2) := by
  have hρ0 : 0 < (r + 1) / 2 := by linarith
  have hρ1 : (r + 1) / 2 < 1 := by linarith
  have hpar := h.hasSum_integral_norm_sq hm (lam := fun i => r ^ freq i) zero_le_one hρ0 hρ1
    fun i => by
      rw [abs_pow, abs_of_nonneg hr0, one_mul]
      exact pow_le_pow_left₀ hr0 (by linarith) _
  have hpt : ∀ q : ℝ × unitSphere m,
      D.complexified ((r : ℂ) • lieSpherePoint q.1 (q.2 : EuclideanSpace ℝ (Fin m))) =
        ∑' i, ((r ^ freq i : ℝ) : ℂ) • D.lsTerm i q := fun q =>
    (h.hasSum_complexified hm hr0 hr1 q).tsum_eq.symm
  simp_rw [hpt]
  obtain ⟨hws, hwle⟩ := h.summable_lsWeight
  refine (hasSum_le (fun i => ?_) hpar hws.hasSum).trans hwle
  calc (r ^ freq i) ^ 2 * D.lsWeight i ≤ 1 * D.lsWeight i :=
        mul_le_mul_of_nonneg_right (pow_le_one₀ (pow_nonneg hr0 _) (pow_le_one₀ hr0 hr1.le))
          (D.lsWeight_nonneg i)
    _ = D.lsWeight i := one_mul _

theorem Hypotheses.continuous_complexified_lieSpherePoint (hm : 0 < m) (h : D.Hypotheses c₁ c₂)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Continuous fun q : ℝ × unitSphere m =>
      D.complexified ((r : ℂ) • lieSpherePoint q.1 (q.2 : EuclideanSpace ℝ (Fin m))) := by
  refine (h.differentiableOn_complexified hm).continuousOn.comp_continuous
    ((continuous_lieSpherePoint.comp (continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd))).const_smul (r : ℂ)) fun q => ?_
  rw [mem_lieBall, lieNorm_smul, lieNorm_lieSpherePoint _ (norm_coe_unitSphere q.2),
    Complex.norm_real, Real.norm_of_nonneg hr0, mul_one]
  exact hr1

/-- **[BDSVA, Theorem 4.1]: the complexified series is in `L²₊(LS^{m−1})`**: holomorphic in the
Lie ball (`Hypotheses.differentiableOn_complexified`) with boundary values in `L²` of the Lie
sphere: `f(re^{iθ}ω)` converges in `L²(dθ dσ)` as `r → 1⁻`.  In `L²(dθ dσ)` the terms
`a_{k,s} r^{k+2s} e^{i(k+2s)θ} P_k(ω)` and `b_{k,s} r^{k+2s+1} e^{i(k+2s+1)θ} ω P̃_k(ω)` are
orthogonal (`integral_inner_lsTerm_eq_zero`), so
`‖f_r − f_{r'}‖² = ∑ (r^n − r'^n)² lsWeight ≤ ∑ (1 − t^n)² lsWeight → 0`, `t ≤ r, r' < 1`, the
weights being summable (`Hypotheses.summable_lsWeight`). -/
theorem Hypotheses.exists_boundaryValue (hm : 0 < m) (h : D.Hypotheses c₁ c₂) :
    ∃ G : ℝ × unitSphere m → CliffordCoordVec m, MemLp G 2 (lieSphereMeasure m) ∧
      Tendsto (fun r : ℝ => eLpNorm (fun q =>
        D.complexified ((r : ℂ) • lieSpherePoint q.1 (q.2 : EuclideanSpace ℝ (Fin m))) - G q) 2
          (lieSphereMeasure m)) (𝓝[<] 1) (𝓝 0) := by
  obtain ⟨hws, -⟩ := h.summable_lsWeight
  set F : ℝ → ℝ × unitSphere m → CliffordCoordVec m := fun r q =>
    D.complexified ((r : ℂ) • lieSpherePoint q.1 (q.2 : EuclideanSpace ℝ (Fin m)))
  have hF : ∀ r ∈ Set.Ioo (0 : ℝ) 1, MemLp (F r) 2 (lieSphereMeasure m) := fun r hr => by
    have hρ0 : 0 < (r + 1) / 2 := by linarith [hr.1]
    have hρ1 : (r + 1) / 2 < 1 := by linarith [hr.2]
    have hB := h.summable_majorant (D := D) zero_le_one hρ0 hρ1
    refine MemLp.of_bound ((h.continuous_complexified_lieSpherePoint hm hr.1.le hr.2
      ).aestronglyMeasurable) (∑' i : ℕ × Bool × ℕ, 1 * ((r + 1) / 2) ^ freq i * (max c₁ c₂ *
        (lieSphereSupBound m (i.1 + 1) * ((1 + ∑' j, sphereL2Norm (D.P j) ^ 2) +
          (1 + ∑' j, sphereL2Norm (D.Q j) ^ 2))))) (ae_of_all _ fun q => ?_)
    rw [show F r q = ∑' i, ((r ^ freq i : ℝ) : ℂ) • D.lsTerm i q from
      (h.hasSum_complexified hm hr.1.le hr.2 q).tsum_eq.symm]
    refine tsum_of_norm_bounded hB.hasSum fun i => ?_
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_pow, abs_of_nonneg hr.1.le]
    refine mul_le_mul ?_ (h.norm_lsTerm_le hm i q) (norm_nonneg _) (by positivity)
    rw [one_mul]
    exact pow_le_pow_left₀ hr.1.le (by linarith [hr.2]) _
  set Φ : ℝ → ℝ := fun t => ∑' i, (1 - t ^ freq i) ^ 2 * D.lsWeight i
  have hΦ : Tendsto Φ (𝓝[<] 1) (𝓝 0) := by
    have h0 : (0 : ℝ) = ∑' i : ℕ × Bool × ℕ, (1 - (1 : ℝ) ^ freq i) ^ 2 * D.lsWeight i := by
      simp
    rw [h0]
    refine tendsto_tsum_of_dominated_convergence hws (fun i => ?_) ?_
    · exact ((by fun_prop : Continuous fun t : ℝ => (1 - t ^ freq i) ^ 2 * D.lsWeight i).tendsto
        1).mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with t ht i
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (D.lsWeight_nonneg i))]
      refine mul_le_of_le_one_left (D.lsWeight_nonneg i) ?_
      have h1 : t ^ freq i ≤ 1 := pow_le_one₀ ht.1.le ht.2.le
      have h2 : 0 ≤ t ^ freq i := pow_nonneg ht.1.le _
      nlinarith
  refine exists_memLp_tendsto_eLpNorm_of_cauchy hF hΦ fun t ht r hr r' hr' => ?_
  have hr0 : 0 ≤ r := ht.1.le.trans hr.1
  have hr0' : 0 ≤ r' := ht.1.le.trans hr'.1
  set ρ := (max r r' + 1) / 2
  have hρ0 : 0 < ρ := by simp only [ρ]; linarith [le_max_left r r']
  have hρ1 : ρ < 1 := by simp only [ρ]; linarith [max_lt hr.2 hr'.2]
  have hdiff : ∀ q, F r q - F r' q = ∑' i, ((r ^ freq i - r' ^ freq i : ℝ) : ℂ) • D.lsTerm i q :=
    fun q => by
      refine (((h.hasSum_complexified hm hr0 hr.2 q).sub
        (h.hasSum_complexified hm hr0' hr'.2 q)).congr_fun fun i => ?_).tsum_eq.symm
      rw [Complex.ofReal_sub, sub_smul]
  rw [show (fun x => ‖F r x - F r' x‖ ^ 2) = fun q => ‖∑' i, ((r ^ freq i - r' ^ freq i : ℝ) : ℂ) •
      D.lsTerm i q‖ ^ 2 from funext fun q => by rw [hdiff q]]
  have hpar := h.hasSum_integral_norm_sq hm (lam := fun i => r ^ freq i - r' ^ freq i)
    (C := 2) zero_le_two hρ0 hρ1 fun i => by
      have hrρ : r ≤ ρ := by simp only [ρ]; linarith [le_max_left r r', max_lt hr.2 hr'.2]
      have hrρ' : r' ≤ ρ := by simp only [ρ]; linarith [le_max_right r r', max_lt hr.2 hr'.2]
      have := pow_le_pow_left₀ hr0 hrρ (freq i)
      have := pow_le_pow_left₀ hr0' hrρ' (freq i)
      have := pow_nonneg hr0 (freq i)
      have := pow_nonneg hr0' (freq i)
      rw [abs_le]
      constructor <;> linarith
  refine hasSum_le (fun i => ?_) hpar ((hws.of_nonneg_of_le (fun i => mul_nonneg (sq_nonneg _)
    (D.lsWeight_nonneg i)) fun i => ?_).hasSum)
  · refine mul_le_mul_of_nonneg_right ?_ (D.lsWeight_nonneg i)
    have h1 : t ^ freq i ≤ r ^ freq i := pow_le_pow_left₀ ht.1.le hr.1 _
    have h2 : t ^ freq i ≤ r' ^ freq i := pow_le_pow_left₀ ht.1.le hr'.1 _
    have h3 : r ^ freq i ≤ 1 := pow_le_one₀ hr0 hr.2.le
    have h4 : r' ^ freq i ≤ 1 := pow_le_one₀ hr0' hr'.2.le
    refine sq_le_sq' ?_ ?_ <;> linarith
  · refine mul_le_of_le_one_left (D.lsWeight_nonneg i) ?_
    have h1 : t ^ freq i ≤ 1 := pow_le_one₀ ht.1.le ht.2.le
    have h2 : 0 ≤ t ^ freq i := pow_nonneg ht.1.le _
    nlinarith

end FrobeniusData

/-! ### The erratum in the norm bound -/

/-- The constant `1` has nonzero norm in `L²(S^{m−1}; ℝ_m)`, `m ≥ 1`: its `e_∅` coordinate is `1`
on the sphere, bounded by `√(dim H_0/σ) ‖1‖`
(`abs_euclideanCliffordCoordinateEquiv_sphereRestrict_le`). -/
theorem sphereL2Norm_one_ne_zero (hm : 0 < m) : sphereL2Norm (1 : CliffordPolynomial m) ≠ 0 := by
  classical
  intro h0
  set ω : unitSphere m := ⟨EuclideanSpace.single (⟨0, hm⟩ : Fin m) 1, by simp⟩
  have hc := abs_euclideanCliffordCoordinateEquiv_sphereRestrict_le
    (mem_homogeneousHarmonicSubmodule_of_mem_homogeneousMonogenic
      (one_mem_homogeneousMonogenicSubmodule (n := m))) ω ∅
  have h1 : euclideanCliffordCoordinateEquiv m 1 ∅ = 1 := by
    rw [← euclideanCliffordBasis_empty]
    show (euclideanCliffordBasis m).repr (euclideanCliffordBasis m ∅) ∅ = 1
    rw [Module.Basis.repr_self, Finsupp.single_eq_same]
  rw [euclideanCliffordCoordinateEquiv_sphereRestrict, Algebra.TensorProduct.one_def,
    cliffordPolynomialCoordinate_tmul, h1, one_smul, scalarSphereRestrict_apply, map_one] at hc
  rw [show sphereL2Norm (1 : CliffordPolynomial m) = ‖sphereRestrictL2 m 1‖ from rfl,
    Algebra.TensorProduct.one_def] at h0
  rw [h0, mul_zero] at hc
  norm_num at hc

/-- The data `α_0 ≡ 2`, `P_0 = 1`, all other terms `0`. -/
def erratumData (m : ℕ) : FrobeniusData m where
  a := fun k s => if k = 0 ∧ s = 0 then 2 else 0
  b := fun _ _ => 0
  P := fun k => if k = 0 then 1 else 0
  Q := fun _ => 0
  P_mem := fun k => by
    by_cases hk : k = 0
    · subst hk; simpa using one_mem_homogeneousMonogenicSubmodule
    · simp only [hk, ↓reduceIte]; exact Submodule.zero_mem _
  Q_mem := fun _ => Submodule.zero_mem _
  a_radius := fun k ρ _ _ => summable_of_ne_finset_zero (s := {0}) fun s hs => by
    simp only [Finset.mem_singleton] at hs
    simp [hs]
  b_radius := fun _ _ _ _ => by simp

theorem powerSeriesFun_erratumData_a (k : ℕ) (u : ℂ) :
    powerSeriesFun ((erratumData m).a k) u = if k = 0 then 2 else 0 := by
  unfold powerSeriesFun
  rw [tsum_eq_single 0 fun s hs => by simp [erratumData, hs]]
  by_cases hk : k = 0 <;> simp [erratumData, hk]

theorem erratumData_hypotheses : (erratumData m).Hypotheses 2 0 where
  alpha_le k u _ := by
    rw [powerSeriesFun_erratumData_a]; split_ifs <;> norm_num
  beta_le k u _ := by simp [erratumData, powerSeriesFun]
  summable_P := summable_of_ne_finset_zero (s := {0}) fun k hk => by
    simp only [Finset.mem_singleton] at hk
    simp [erratumData, hk]
  summable_Q := by simp [erratumData, sphereL2Norm]

/-- **The printed bound of [BDSVA, proof of Theorem 4.1, p. 6] is false**: with `α_0 ≡ 2`,
`P_0 = 1` and every other term `0` (so `c₁ = 2`, `c₂ = 0`), for every `0 ≤ r < 1`
`∫∫ |f(re^{iθ}ω)|² dθ dσ = 8π ‖1‖² > 4π ‖1‖² = 2π ∑_k (c₁ ‖P_k‖² + c₂ ‖P̃_k‖²)`; the correct bound
has `c₁²`, `c₂²` (`FrobeniusData.Hypotheses.integral_norm_sq_le`). -/
theorem not_printed_norm_bound (hm : 0 < m) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    2 * Real.pi * ∑' k, ((2 : ℝ) * sphereL2Norm ((erratumData m).P k) ^ 2 +
        0 * sphereL2Norm ((erratumData m).Q k) ^ 2) <
      ∫ q, ‖(erratumData m).complexified
        ((r : ℂ) • lieSpherePoint q.1 (q.2 : EuclideanSpace ℝ (Fin m)))‖ ^ 2
        ∂lieSphereMeasure m := by
  have h := erratumData_hypotheses (m := m)
  have hρ0 : 0 < (r + 1) / 2 := by linarith
  have hρ1 : (r + 1) / 2 < 1 := by linarith
  have hpar := h.hasSum_integral_norm_sq hm (lam := fun i => r ^ FrobeniusData.freq i)
    zero_le_one hρ0 hρ1 fun i => by
      rw [abs_pow, abs_of_nonneg hr0, one_mul]
      exact pow_le_pow_left₀ hr0 (by linarith) _
  have hpt : ∀ q : ℝ × unitSphere m,
      (erratumData m).complexified ((r : ℂ) • lieSpherePoint q.1 (q.2 : EuclideanSpace ℝ (Fin m))) =
        ∑' i, ((r ^ FrobeniusData.freq i : ℝ) : ℂ) • (erratumData m).lsTerm i q := fun q =>
    (h.hasSum_complexified hm hr0 hr1 q).tsum_eq.symm
  simp_rw [hpt]
  have hsingle : ∀ i ≠ ((0 : ℕ), false, (0 : ℕ)),
      (r ^ FrobeniusData.freq i) ^ 2 * (erratumData m).lsWeight i = 0 := fun i hi => by
    obtain ⟨k, b, s⟩ := i
    simp only [FrobeniusData.lsWeight, FrobeniusData.coef, erratumData]
    cases b
    · have : ¬ (k = 0 ∧ s = 0) := fun h' => hi (by rw [h'.1, h'.2])
      simp [this]
    · simp
  rw [hpar.unique (hasSum_single _ hsingle)]
  have hP : ∀ k, sphereL2Norm ((erratumData m).P k) ^ 2 =
      if k = 0 then sphereL2Norm (1 : CliffordPolynomial m) ^ 2 else 0 := fun k => by
    by_cases hk : k = 0 <;> simp [erratumData, hk, sphereL2Norm]
  rw [tsum_eq_single 0 fun k hk => by simp [hP, hk]]
  simp only [↓reduceIte, FrobeniusData.lsWeight, FrobeniusData.coef, FrobeniusData.piece,
    FrobeniusData.freq, FrobeniusData.pieceDeg, erratumData]
  have hpos : 0 < sphereL2Norm (1 : CliffordPolynomial m) ^ 2 := by
    have := sphereL2Norm_one_ne_zero (m := m) hm
    positivity
  have hπ := Real.pi_pos
  norm_num
  nlinarith

/-! ### The real expansion and its complexification -/

namespace FrobeniusData

variable {D : FrobeniusData m} {c₁ c₂ : ℝ}

/-- **The complexified term restricts to the real term**: at a real point the coordinates of
`α_k(z²)P_k(z) + z β_k(z²)P̃_k(z)` are those of `α_k(|x|²)P_k(x) + x β_k(|x|²)P̃_k(x)`. -/
theorem term_euclideanRealPoint (D : FrobeniusData m) (k : ℕ) (x : EuclideanSpace ℝ (Fin m))
    (S : Finset (Fin m)) :
    D.term k (euclideanRealPoint x) S =
      ((euclideanCliffordCoordinateEquiv m (D.realTerm k x) S : ℝ) : ℂ) := by
  simp only [term, realTerm, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    powerSeriesFun_lieSq_euclideanRealPoint, cliffordComplexify_apply, map_add, map_smul,
    Pi.add_apply, Pi.smul_apply, euclideanCliffordCoordinateEquiv_cliffordPolynomialRealize]
  rw [show euclideanRealPoint x = fun i => ((euclideanSpaceEquiv m x i : ℝ) : ℂ) from rfl,
    eval_map_ofReal, eval_map_ofReal]
  push_cast
  rfl

/-- **The remark of [BDSVA, p. 6]: `L²` boundary behaviour on `S^{m−1}`**: if `f` has an expansion
of Frobenius type satisfying the hypotheses of Theorem 4.1, then for every `0 ≤ r < 1`
`∫_S |f(rω)|² dσ(ω) ≤ ∑_k (c₁² ‖P_k‖² + c₂² ‖P̃_k‖²)`, so `sup_{r<1} ∫_S |f(rω)|² dσ < ∞`. -/
theorem Hypotheses.integral_norm_sq_expansion_le (hm : 0 < m) (h : D.Hypotheses c₁ c₂)
    {f : EuclideanSpace ℝ (Fin m) → EuclideanCliffordAlgebra m} (hf : D.IsExpansionOf f)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∫ ω : unitSphere m, ∑ S, euclideanCliffordCoordinateEquiv m
        (f (r • (ω : EuclideanSpace ℝ (Fin m)))) S ^ 2 ∂sphereMeasure m ≤
      ∑' k, (c₁ ^ 2 * sphereL2Norm (D.P k) ^ 2 + c₂ ^ 2 * sphereL2Norm (D.Q k) ^ 2) := by
  refine le_of_eq_of_le (integral_congr_ae (ae_of_all _ fun ω => ?_))
    (h.integral_norm_sq_real_le hm hr0 hr1)
  set x : EuclideanSpace ℝ (Fin m) := r • (ω : EuclideanSpace ℝ (Fin m))
  have hx : ‖x‖ < 1 := by
    rw [norm_smul, Real.norm_of_nonneg hr0, norm_coe_unitSphere, mul_one]; exact hr1
  have hz : (r : ℂ) • euclideanRealPoint (ω : EuclideanSpace ℝ (Fin m)) = euclideanRealPoint x :=
    (euclideanRealPoint_smul r _).symm
  have hzB : euclideanRealPoint x ∈ lieBall m := by
    rw [mem_lieBall, lieNorm_euclideanRealPoint]; exact hx
  obtain ⟨M, hM, hMb⟩ := h.normallyConvergent hm (Set.singleton_subset_iff.2 hzB)
    isCompact_singleton
  have hs : Summable fun k => D.term k (euclideanRealPoint x) :=
    Summable.of_norm_bounded hM fun k => hMb k _ (Set.mem_singleton _)
  have hcoord : ∀ S, D.complexified (euclideanRealPoint x) S =
      ((euclideanCliffordCoordinateEquiv m (f x) S : ℝ) : ℂ) := fun S => by
    have h1 := (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Finset (Fin m) => ℂ) S).map_tsum hs
    simp only [PiLp.proj_apply] at h1
    rw [complexified, h1, hf.2 x hx S, Complex.ofReal_tsum]
    simp_rw [term_euclideanRealPoint]
  rw [hz, EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [hcoord, Complex.norm_real, Real.norm_eq_abs, sq_abs]

end FrobeniusData

end CliffordAnalysis
