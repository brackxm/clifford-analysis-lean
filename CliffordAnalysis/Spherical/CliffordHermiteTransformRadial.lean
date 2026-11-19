/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Spherical.CliffordHermiteTransformExpansion

/-!
# The expansion (6) for signals radial about the window centre

The expansion (6) of [BDeSS03, §6] fails in general (`CliffordHermiteTransformExpansion.lean`), but
it holds in `L²` when the localized signal is radial about the window centre `p`: the radial
Clifford–Hermite polynomials `H_{2i}` are complete among the radial functions of
`L²(ℝᵐ; e^{−|x|²/2} dx)`.

## Main results

* `radialPoly`, `integral_mul_eval_radialPoly` — the radial part of a polynomial `q`, and
  `∫ φ(|y|) q(y) dμ = ∫ φ(|y|) (Rq)(y) dμ` for every radial `φ(|y|) ∈ L²(μ)`, `μ = e^{−|y|²/2} dy`, by
  the polar integration of the homogeneous components of `q` (`integral_radial_smul_homogeneous`);
* `mem_closure_span_hermiteRadialLp` — **the radial Clifford–Hermite polynomials are complete
  among the radial functions**: a radial `φ(|y|) ∈ L²(μ)` lies in the closed span of the
  `h_{2i}(|y|²)`, the scalar profiles of the `H_{2i}`; `hasSum_hermiteRadialLp` — the orthogonal
  expansion `f = ∑_i γ_{2i}^{−1} ⟨h_{2i}, f⟩ h_{2i}` (`inner_hermiteRadialLp`: `⟨h_{2i}, h_{2j}⟩ = δ_{ij} γ_{2i}`),
  through `hasSum_inner_smul_of_mem_closure`, the Fourier series of an element of the closed span of
  an orthonormal sequence;
* `cliffordHermiteCoeff_two_mul_of_radial`, `cliffordHermiteCoeff_two_mul_add_one_of_radial` — the
  coefficients of a radial signal: `L_{2i}^σ(p) = γ_{2i}^{−1} ⟨h_{2i}, L(p + σ ·/√2)⟩`, `L_{2i+1}^σ(p) = 0`;
* `tendsto_integral_cliffordHermiteExpansion_of_radial` — **the corrected (6)**: for a signal
  `L(p + z) = g(|z|)`, `g` measurable, with `V^σ(· − p) L ∈ L²`,
  `∫ |V^σ(x − p) L(x) − ∑_{j<N} L_j^σ(p) K̄_j^σ(x − p)|² dx → 0`.

## Reading of "radial"

The hypothesis is that `V^σ(· − p) L`, equivalently `L`, is radial about `p` with a measurable
profile.  "Radial about every `p`" (what the reconstruction (10) would need) forces `L` constant, so
(10) is corrected instead as the implication (6) ⟹ (10) (`hasSum_cliffordHermiteCoeff_mul_pattern`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Filter Topology

namespace CliffordAnalysis

open ClassicalAnalysis

variable {m : ℕ}

/-! ## The radial part of a polynomial -/

/-- `∫_{S^{m−1}} q dσ`. -/
def spherePolyIntegral (q : MvPolynomial (Fin m) ℝ) : ℝ :=
  ∫ ω, MvPolynomial.eval (euclideanSpaceEquiv m ω) q ∂sphereMeasure m

/-- **The radial part** `t ↦ ∑_{d even} A_m^{−1} (∫_{S^{m−1}} q_d dσ) t^{d/2}` of a polynomial `q`, `q_d` its
homogeneous components: `(Rq)(y) = radialPart q (|y|²)` (`radialPoly`) has the same pairing as `q`
with every radial function. -/
def radialPart (q : MvPolynomial (Fin m) ℝ) : Polynomial ℝ :=
  ∑ d ∈ Finset.range (q.totalDegree + 1), if Even d then
    Polynomial.C (spherePolyIntegral (MvPolynomial.homogeneousComponent d q) / (sphereMeasure m).real Set.univ) *
      Polynomial.X ^ (d / 2) else 0

/-- `(Rq)(y) = radialPart q (|y|²)`. -/
def radialPoly (q : MvPolynomial (Fin m) ℝ) : MvPolynomial (Fin m) ℝ :=
  Polynomial.aeval (scalarRadiusSq m) (radialPart q)

/-- A polynomial in `|y|²` evaluated. -/
theorem eval_aeval_scalarRadiusSq (h : Polynomial ℝ) (y : EuclideanPoint m) :
    MvPolynomial.eval y (Polynomial.aeval (scalarRadiusSq m) h) = h.eval (euclideanNormSq y) := by
  rw [← eval_scalarRadiusSq]
  induction h using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq, Polynomial.eval_add]
  | monomial n a => simp [Polynomial.aeval_monomial]

@[deprecated (since := "2026-11-18")]
alias eval_aeval_scalarRadiusSquared := eval_aeval_scalarRadiusSq

/-- `|y|^{2t}` is homogeneous of degree `2t`. -/
theorem isHomogeneous_scalarRadiusSq_pow (t : ℕ) : ((scalarRadiusSq m) ^ t).IsHomogeneous (2 * t) := by
  simpa [mul_comm] using (ClassicalAnalysis.isHomogeneous_polyRadiusSq (𝕜 := ℝ) (n := m)).pow t

@[deprecated (since := "2026-11-18")]
alias isHomogeneous_scalarRadiusSquared_pow := isHomogeneous_scalarRadiusSq_pow

@[deprecated (since := "2026-11-18")] alias euclideanNormSq_unitSphere_eq_one :=
  euclideanNormSq_euclideanSpaceEquiv

/-- `∫_{S^{m−1}} |ω|^{2t} dσ = A_m`. -/
theorem spherePolyIntegral_scalarRadiusSq_pow (t : ℕ) :
    spherePolyIntegral ((scalarRadiusSq m) ^ t) = (sphereMeasure m).real Set.univ := by
  simp only [spherePolyIntegral, map_pow, eval_scalarRadiusSq, euclideanNormSq_euclideanSpaceEquiv,
    one_pow, integral_const, smul_eq_mul, mul_one]

@[deprecated (since := "2026-11-18")]
alias spherePolyIntegral_scalarRadiusSquared_pow := spherePolyIntegral_scalarRadiusSq_pow

/-- **A radial function against a homogeneous polynomial**:
`∫ e^{−|y|²/2} φ(|y|) q(y) dy = (∫₀^∞ r^{m−1+d} φ(r) e^{−r²/2} dr) ∫_{S^{m−1}} q dσ`. -/
theorem integral_gaussian_smul_radial_mul_eval (hm : 0 < m) (φ : ℝ → ℝ) {d : ℕ}
    {q : MvPolynomial (Fin m) ℝ} (hq : q.IsHomogeneous d) :
    ∫ y, gaussian y • (φ (euclideanNorm y) * MvPolynomial.eval y q) =
      (∫ r in Set.Ioi (0 : ℝ), r ^ (m - 1 + d) * (φ r * Real.exp (-r ^ 2 / 2))) * spherePolyIntegral q := by
  have h := integral_radial_smul_homogeneous hm (fun r => φ r * Real.exp (-r ^ 2 / 2))
    (fun y => MvPolynomial.eval y q) d fun ω r _ => by
      rw [mvPolynomial_eval_smul_of_isHomogeneous hq, smul_eq_mul]
  rw [← smul_eq_mul, spherePolyIntegral, ← h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only [gaussian, smul_eq_mul, ← sq_euclideanNorm]
  ring

/-- Odd homogeneous polynomials are orthogonal to radial functions. -/
theorem integral_gaussian_smul_radial_mul_eval_odd (φ : ℝ → ℝ) {d : ℕ} {q : MvPolynomial (Fin m) ℝ}
    (hq : q.IsHomogeneous d) (hd : Odd d) :
    ∫ y, gaussian y • (φ (euclideanNorm y) * MvPolynomial.eval y q) = 0 := by
  have h := integral_neg_eq_self (fun y => gaussian y • (φ (euclideanNorm y) * MvPolynomial.eval y q)) volume
  have hf : (fun y : EuclideanPoint m => gaussian (-y) • (φ (euclideanNorm (-y)) * MvPolynomial.eval (-y) q)) =
      fun y => -(gaussian y • (φ (euclideanNorm y) * MvPolynomial.eval y q)) := by
    funext y
    rw [show -y = (-1 : ℝ) • y from (neg_one_smul ℝ y).symm, euclideanNorm_smul, gaussian, euclideanNormSq_smul,
      mvPolynomial_eval_smul_of_isHomogeneous hq, hd.neg_one_pow, gaussian]
    simp
  simp only [hf, integral_neg] at h
  linarith

/-- The radial polynomial evaluated. -/
theorem eval_radialPoly (q : MvPolynomial (Fin m) ℝ) (y : EuclideanPoint m) :
    MvPolynomial.eval y (radialPoly q) = ∑ d ∈ Finset.range (q.totalDegree + 1),
      if Even d then spherePolyIntegral (MvPolynomial.homogeneousComponent d q) /
        (sphereMeasure m).real Set.univ * MvPolynomial.eval y (scalarRadiusSq m ^ (d / 2)) else 0 := by
  rw [radialPoly, eval_aeval_scalarRadiusSq, radialPart, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun d _ => ?_
  split_ifs
  · simp [eval_scalarRadiusSq]
  · simp

/-- **The radial part has the pairing of `q` with every radial function** of `L²(μ)`,
`μ = e^{−|y|²/2} dy`: `∫ φ(|y|) q(y) dμ = ∫ φ(|y|) (Rq)(y) dμ`. -/
theorem integral_mul_eval_radialPoly (hm : 0 < m) {φ : ℝ → ℝ}
    (hφ : MemLp (fun y => φ (euclideanNorm y)) 2 (gaussianMeasure m)) (q : MvPolynomial (Fin m) ℝ) :
    ∫ y, φ (euclideanNorm y) * MvPolynomial.eval y q ∂gaussianMeasure m =
      ∫ y, φ (euclideanNorm y) * MvPolynomial.eval y (radialPoly q) ∂gaussianMeasure m := by
  have hA := (sphereMeasure_real_univ_pos hm).ne'
  have hint : ∀ p : MvPolynomial (Fin m) ℝ,
      Integrable fun y => gaussian y • (φ (euclideanNorm y) * MvPolynomial.eval y p) := fun p =>
    integrable_gaussianMeasure_iff.1 (hφ.integrable_mul (memLp_eval_gaussianMeasure p))
  have hL : (fun y => gaussian y • (φ (euclideanNorm y) * MvPolynomial.eval y q)) = fun y =>
      ∑ d ∈ Finset.range (q.totalDegree + 1),
        gaussian y • (φ (euclideanNorm y) * MvPolynomial.eval y (MvPolynomial.homogeneousComponent d q)) := by
    funext y
    conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent q]
    rw [map_sum, Finset.mul_sum, Finset.smul_sum]
  have hR : (fun y => gaussian y • (φ (euclideanNorm y) * MvPolynomial.eval y (radialPoly q))) = fun y =>
      ∑ d ∈ Finset.range (q.totalDegree + 1),
        (if Even d then spherePolyIntegral (MvPolynomial.homogeneousComponent d q) /
          (sphereMeasure m).real Set.univ else 0) *
            (gaussian y • (φ (euclideanNorm y) * MvPolynomial.eval y (scalarRadiusSq m ^ (d / 2)))) := by
    funext y
    rw [eval_radialPoly, Finset.mul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp only [smul_eq_mul]
    split_ifs <;> ring
  rw [integral_gaussianMeasure, integral_gaussianMeasure, hL, hR,
    integral_finsetSum _ fun d _ => hint _, integral_finsetSum _ fun d _ => (hint _).const_mul _]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [integral_const_mul]
  rcases Nat.even_or_odd d with hd | hd
  · rw [ite_eq_left hd, integral_gaussian_smul_radial_mul_eval hm φ
      (MvPolynomial.homogeneousComponent_isHomogeneous d q),
      integral_gaussian_smul_radial_mul_eval hm φ (isHomogeneous_scalarRadiusSq_pow (d / 2)),
      Nat.two_mul_div_two_of_even hd, spherePolyIntegral_scalarRadiusSq_pow]
    field_simp
  · rw [ite_eq_right (Nat.not_even_iff_odd.2 hd), zero_mul,
      integral_gaussian_smul_radial_mul_eval_odd φ (MvPolynomial.homogeneousComponent_isHomogeneous d q) hd]

/-! ## Orthogonal expansions in a closed span -/

/-- An element of the closed span of an orthonormal sequence is the sum of its Fourier series. -/
theorem hasSum_inner_smul_of_mem_closure {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {e : ℕ → E} (he : Orthonormal ℝ e) {f : E}
    (hf : f ∈ (Submodule.span ℝ (Set.range e)).topologicalClosure) :
    HasSum (fun i => inner ℝ (e i) f • e i) f := by
  set U := (Submodule.span ℝ (Set.range e)).topologicalClosure
  have : CompleteSpace U := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  let v : ℕ → U := fun i => ⟨e i, Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨i, rfl⟩)⟩
  have hv : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite] at he ⊢
    intro i j
    rw [Submodule.coe_inner]
    exact he i j
  have himage : ((↑) : U → E) '' (Submodule.span ℝ (Set.range v) : Set U) =
      Submodule.span ℝ (Set.range e) := by
    have h := Submodule.map_span U.subtype (Set.range v)
    rw [← Set.range_comp] at h
    have hc : (U.subtype ∘ v) = e := rfl
    rw [hc] at h
    rw [← h]
    rfl
  have hsp : ⊤ ≤ (Submodule.span ℝ (Set.range v)).topologicalClosure := by
    intro x _
    rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe,
      Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image, Set.mem_preimage, himage,
      ← Submodule.topologicalClosure_coe]
    exact x.2
  let b := HilbertBasis.mk hv hsp
  have h := (b.hasSum_repr ⟨f, hf⟩).mapL U.subtypeL
  simp only [b, HilbertBasis.repr_apply_apply, HilbertBasis.coe_mk, map_smul] at h
  simpa [v, Submodule.coe_inner] using h

/-! ## The radial Clifford–Hermite polynomials in `L²(μ)` -/

variable (m) in
/-- The scalar profile `h_{2i}(|y|²)` of `H_{2i}`, `H_{2i}(y) = h_{2i}(|y|²)`, in `L²(ℝᵐ; e^{−|y|²/2} dy)`. -/
def hermiteRadialLp (i : ℕ) : Lp ℝ 2 (gaussianMeasure m) :=
  gaussianPolynomialLp m (hermiteRadialProfilePoly m (2 * i))

/-- The `L²(μ)` inner product of two polynomials. -/
theorem inner_gaussianPolynomialLp (p q : MvPolynomial (Fin m) ℝ) :
    inner ℝ (gaussianPolynomialLp m p) (gaussianPolynomialLp m q) =
      ∫ y, MvPolynomial.eval y p * MvPolynomial.eval y q ∂gaussianMeasure m := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [gaussianPolynomialLp_ae_eq p, gaussianPolynomialLp_ae_eq q] with y h1 h2
  rw [h1, h2, real_inner_eq_re_inner, RCLike.inner_apply', conj_trivial]
  simp

/-- The `L²(μ)` inner product of a square integrable function with a polynomial. -/
theorem inner_toLp_gaussianPolynomialLp {F : EuclideanPoint m → ℝ} (hF : MemLp F 2 (gaussianMeasure m))
    (q : MvPolynomial (Fin m) ℝ) :
    inner ℝ (hF.toLp F) (gaussianPolynomialLp m q) = ∫ y, F y * MvPolynomial.eval y q ∂gaussianMeasure m := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hF.coeFn_toLp, gaussianPolynomialLp_ae_eq q] with y h1 h2
  rw [h1, h2, real_inner_eq_re_inner, RCLike.inner_apply', conj_trivial]
  simp

/-- `H_{2i}(y) = h_{2i}(|y|²)`. -/
theorem cliffordPolynomialRealize_cliffordHermite_two_mul_one (i : ℕ) (y : EuclideanPoint m) :
    cliffordPolynomialRealize m (cliffordHermite (2 * i) (CliffordPolynomial.ofClifford 1)) y =
      MvPolynomial.eval y (hermiteRadialProfilePoly m (2 * i)) • (1 : EuclideanCliffordAlgebra m) := by
  rw [← cliffordHermiteRadial_zero, cliffordHermiteRadial_eq_profile_smul, eval_hermiteRadialProfilePoly,
    show 2 * i % 2 = 0 by omega, pow_zero]
  rfl

/-- **The orthogonality of the `h_{2i}(|y|²)`**: `∫ e^{−|y|²/2} h_{2i} h_{2j} dy = δ_{ij} γ_{2i}`. -/
theorem integral_gaussian_mul_hermiteRadialProfilePoly (hm : 0 < m) (i j : ℕ) :
    ∫ y : EuclideanPoint m, gaussian y * (MvPolynomial.eval y (hermiteRadialProfilePoly m (2 * i)) *
      MvPolynomial.eval y (hermiteRadialProfilePoly m (2 * j))) =
      if i = j then cliffordHermiteTransformConst m (2 * i) 0 else 0 := by
  have hI : hermiteInner (cliffordHermite (2 * i) (CliffordPolynomial.ofClifford 1))
      (cliffordHermite (2 * j) (CliffordPolynomial.ofClifford (1 : EuclideanCliffordAlgebra m))) =
      (∫ y : EuclideanPoint m, gaussian y * (MvPolynomial.eval y (hermiteRadialProfilePoly m (2 * i)) *
        MvPolynomial.eval y (hermiteRadialProfilePoly m (2 * j)))) • (1 : EuclideanCliffordAlgebra m) := by
    rw [hermiteInner, gaussianInner, ← cliffordIntegral_smul_const]
    congr 1
    funext y
    rw [cliffordPolynomialRealize_cliffordHermite_two_mul_one, cliffordPolynomialRealize_cliffordHermite_two_mul_one,
      map_smul, cliffordConj_one, smul_mul_smul_comm, one_mul, smul_smul]
  have h1 : (1 : EuclideanCliffordAlgebra m) ≠ 0 := one_ne_zero
  split_ifs with hij
  · subst hij
    rw [hermiteInner_cliffordHermite_one_self_eq_const hm] at hI
    exact (smul_left_injective ℝ h1 hI).symm
  · rw [hermiteInner_cliffordHermite_eq_zero (CliffordPolynomial.ofClifford_mem_degree_zero 1)
      (polynomialDirac_ofClifford 1) (CliffordPolynomial.ofClifford_mem_degree_zero 1)
      (polynomialDirac_ofClifford 1) (Or.inl (by omega))] at hI
    exact (smul_eq_zero.1 hI.symm).resolve_right h1

/-- The `h_{2i}(|y|²)` are orthogonal in `L²(μ)`, with `‖h_{2i}‖² = γ_{2i}`. -/
theorem inner_hermiteRadialLp (hm : 0 < m) (i j : ℕ) :
    inner ℝ (hermiteRadialLp m i) (hermiteRadialLp m j) =
      if i = j then cliffordHermiteTransformConst m (2 * i) 0 else 0 := by
  rw [hermiteRadialLp, hermiteRadialLp, inner_gaussianPolynomialLp, integral_gaussianMeasure,
    ← integral_gaussian_mul_hermiteRadialProfilePoly hm]
  rfl

/-- `|y|^{2t}` lies in the span of the `h_{2i}(|y|²)`, `i ≤ t`: the profile `h_{2t}` has leading
term `(−|y|²)ᵗ`. -/
theorem gaussianPolynomialLp_scalarRadiusSq_pow_mem_span (t : ℕ) :
    gaussianPolynomialLp m (scalarRadiusSq m ^ t) ∈ Submodule.span ℝ (Set.range (hermiteRadialLp m)) := by
  set W := (Submodule.span ℝ (Set.range (hermiteRadialLp m))).comap (gaussianPolynomialLp m)
  suffices h : ∀ t, (-scalarRadiusSq m) ^ t ∈ W by
    have := W.smul_mem ((-1 : ℝ) ^ t) (h t)
    rw [MvPolynomial.smul_eq_C_mul, map_pow, map_neg, map_one, neg_pow (scalarRadiusSq m), ← mul_assoc, ← mul_pow,
      neg_one_mul,
      neg_neg, one_pow, one_mul] at this
    exact this
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    have hP : hermiteRadialProfilePoly m (2 * t) ∈ W := Submodule.subset_span ⟨t, rfl⟩
    have hsum : hermiteRadialProfilePoly m (2 * t) = (-scalarRadiusSq m) ^ t +
        ∑ i ∈ Finset.range t, MvPolynomial.C (hermiteCoeff m 0 t i) * (-scalarRadiusSq m) ^ i := by
      rw [hermiteRadialProfilePoly, show 2 * t / 2 = t by omega, show 2 * t % 2 = 0 by omega,
        Finset.sum_range_succ, hermiteCoeff_self, MvPolynomial.C_1, one_mul, add_comm]
    have hrest : ∑ i ∈ Finset.range t, MvPolynomial.C (hermiteCoeff m 0 t i) * (-scalarRadiusSq m) ^ i ∈ W :=
      W.sum_mem fun i hi => by
        rw [← MvPolynomial.smul_eq_C_mul]
        exact W.smul_mem _ (ih i (Finset.mem_range.1 hi))
    have := W.sub_mem hP hrest
    rwa [hsum, add_sub_cancel_right] at this

@[deprecated (since := "2026-11-18")]
alias gaussianPolynomialLp_scalarRadiusSquared_pow_mem_span :=
  gaussianPolynomialLp_scalarRadiusSq_pow_mem_span

/-- The radial part of a polynomial lies in the span of the `h_{2i}(|y|²)`. -/
theorem gaussianPolynomialLp_radialPoly_mem_span (q : MvPolynomial (Fin m) ℝ) :
    gaussianPolynomialLp m (radialPoly q) ∈ Submodule.span ℝ (Set.range (hermiteRadialLp m)) := by
  rw [radialPoly, Polynomial.aeval_eq_sum_range, map_sum]
  exact Submodule.sum_mem _ fun k _ => by
    rw [map_smul]
    exact Submodule.smul_mem _ _ (gaussianPolynomialLp_scalarRadiusSq_pow_mem_span k)

/-- `(Rq)(y) = ψ(|y|)` is itself radial. -/
theorem eval_radialPoly_eq (q : MvPolynomial (Fin m) ℝ) (y : EuclideanPoint m) :
    MvPolynomial.eval y (radialPoly q) = (radialPart q).eval (euclideanNorm y ^ 2) := by
  rw [radialPoly, eval_aeval_scalarRadiusSq, sq_euclideanNorm]

/-- **The radial Clifford–Hermite polynomials are complete among the radial functions**: a radial
`φ(|y|) ∈ L²(ℝᵐ; e^{−|y|²/2} dy)` lies in the closed span of the profiles `h_{2i}(|y|²)` of the `H_{2i}`. -/
theorem mem_closure_span_hermiteRadialLp (hm : 0 < m) {φ : ℝ → ℝ}
    (hφ : MemLp (fun y => φ (euclideanNorm y)) 2 (gaussianMeasure m)) :
    hφ.toLp _ ∈ (Submodule.span ℝ (Set.range (hermiteRadialLp m))).topologicalClosure := by
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, Metric.mem_closure_iff]
  intro ε hε
  have hdense : hφ.toLp _ ∈ closure (LinearMap.range (gaussianPolynomialLp m) : Set (Lp ℝ 2 (gaussianMeasure m))) := by
    rw [← Submodule.topologicalClosure_coe, topologicalClosure_range_gaussianPolynomialLp]
    trivial
  obtain ⟨v, ⟨q, rfl⟩, hv⟩ := Metric.mem_closure_iff.1 hdense ε hε
  refine ⟨gaussianPolynomialLp m (radialPoly q), gaussianPolynomialLp_radialPoly_mem_span q,
    lt_of_le_of_lt ?_ hv⟩
  have hψ : MemLp (fun y => (radialPart q).eval (euclideanNorm y ^ 2)) 2 (gaussianMeasure m) := by
    have h := memLp_eval_gaussianMeasure (radialPoly q)
    simp only [eval_radialPoly_eq] at h
    exact h
  have hw : gaussianPolynomialLp m (radialPoly q) = hψ.toLp _ :=
    MemLp.toLp_congr (memLp_eval_gaussianMeasure _) hψ
      (Filter.Eventually.of_forall fun y => eval_radialPoly_eq q y)
  have h1 : inner ℝ (hφ.toLp _) (gaussianPolynomialLp m q) =
      inner ℝ (hφ.toLp _) (gaussianPolynomialLp m (radialPoly q)) := by
    rw [inner_toLp_gaussianPolynomialLp, inner_toLp_gaussianPolynomialLp]
    exact integral_mul_eval_radialPoly hm hφ q
  have h2 : inner ℝ (gaussianPolynomialLp m (radialPoly q)) (gaussianPolynomialLp m q) =
      inner ℝ (gaussianPolynomialLp m (radialPoly q)) (gaussianPolynomialLp m (radialPoly q)) := by
    calc inner ℝ (gaussianPolynomialLp m (radialPoly q)) (gaussianPolynomialLp m q)
        = inner ℝ (hψ.toLp _) (gaussianPolynomialLp m q) := by rw [hw]
      _ = ∫ y, (radialPart q).eval (euclideanNorm y ^ 2) * MvPolynomial.eval y q ∂gaussianMeasure m :=
        inner_toLp_gaussianPolynomialLp hψ q
      _ = ∫ y, (radialPart q).eval (euclideanNorm y ^ 2) * MvPolynomial.eval y (radialPoly q)
          ∂gaussianMeasure m :=
        integral_mul_eval_radialPoly (φ := fun r => (radialPart q).eval (r ^ 2)) hm hψ q
      _ = inner ℝ (hψ.toLp _) (gaussianPolynomialLp m (radialPoly q)) :=
        (inner_toLp_gaussianPolynomialLp hψ _).symm
      _ = _ := by rw [← hw]
  set f := hφ.toLp _
  set g := gaussianPolynomialLp m q
  set w := gaussianPolynomialLp m (radialPoly q)
  have h0 : inner ℝ (f - w) (g - w) = 0 := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right, h1, h2]
    ring
  have hsq := norm_sub_sq_real (f - w) (g - w)
  rw [h0, show f - w - (g - w) = f - g by abel] at hsq
  rw [dist_eq_norm, dist_eq_norm]
  nlinarith [norm_nonneg (f - w), norm_nonneg (f - g), sq_nonneg ‖g - w‖]

/-- **The radial expansion in `L²(μ)`**: a radial `f = φ(|y|) ∈ L²(ℝᵐ; e^{−|y|²/2} dy)` is the sum
`f = ∑_i (⟨h_{2i}, f⟩/γ_{2i}) h_{2i}(|y|²)`. -/
theorem hasSum_hermiteRadialLp (hm : 0 < m) {φ : ℝ → ℝ}
    (hφ : MemLp (fun y => φ (euclideanNorm y)) 2 (gaussianMeasure m)) :
    HasSum (fun i => (inner ℝ (hermiteRadialLp m i) (hφ.toLp _) / cliffordHermiteTransformConst m (2 * i) 0) •
      hermiteRadialLp m i) (hφ.toLp _) := by
  set γ : ℕ → ℝ := fun i => cliffordHermiteTransformConst m (2 * i) 0
  have hγ : ∀ i, 0 < γ i := fun i => cliffordHermiteTransformConst_pos hm _ _
  set e : ℕ → Lp ℝ 2 (gaussianMeasure m) := fun i => (√(γ i))⁻¹ • hermiteRadialLp m i
  have he : Orthonormal ℝ e := by
    rw [orthonormal_iff_ite]
    intro i j
    simp only [e, real_inner_smul_left, real_inner_smul_right, inner_hermiteRadialLp hm]
    split_ifs with hij
    · subst hij
      field_simp
      rw [Real.sq_sqrt (hγ i).le]
      exact div_self (hγ i).ne'
    · simp
  have hsub : Submodule.span ℝ (Set.range (hermiteRadialLp m)) ≤ Submodule.span ℝ (Set.range e) :=
    Submodule.span_le.2 fun _ ⟨i, hi⟩ => by
      rw [← hi]
      have : hermiteRadialLp m i = √(γ i) • e i := by
        simp only [e, smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.2 (hγ i)).ne', one_smul]
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have h := hasSum_inner_smul_of_mem_closure he
    (Submodule.topologicalClosure_mono hsub (mem_closure_span_hermiteRadialLp hm hφ))
  convert h using 1
  funext i
  simp only [e, real_inner_smul_left, smul_smul]
  congr 1
  field_simp
  rw [Real.sq_sqrt (hγ i).le]

/-! ## The corrected (6) for radial signals -/

/-- `‖c · 1‖ = |c|` for the Euclidean norm of the Clifford coordinates. -/
theorem norm_cliffordEuclideanCoords_smul_one (s : ℝ) :
    ‖cliffordEuclideanCoords m (s • (1 : EuclideanCliffordAlgebra m))‖ = |s| := by
  have h := inner_cliffordCoordinatesEuclideanEquiv_euclideanCliffordCoordinateEquiv (1 : EuclideanCliffordAlgebra m) 1
  rw [real_inner_self_eq_norm_sq, cliffordConj_one, one_mul, cliffordScalarCoord_one] at h
  have h1 : ‖cliffordEuclideanCoords m (1 : EuclideanCliffordAlgebra m)‖ = 1 :=
    (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h
  rw [map_smul, norm_smul, h1, mul_one, Real.norm_eq_abs]

/-- `‖F − P‖²_{L²(μ)} = ∫ (F − P)² dμ`. -/
theorem norm_toLp_sub_gaussianPolynomialLp_sq {F : EuclideanPoint m → ℝ} (hF : MemLp F 2 (gaussianMeasure m))
    (P : MvPolynomial (Fin m) ℝ) :
    ‖hF.toLp F - gaussianPolynomialLp m P‖ ^ 2 =
      ∫ y, (F y - MvPolynomial.eval y P) ^ 2 ∂gaussianMeasure m := by
  have hd := hF.sub (memLp_eval_gaussianMeasure P)
  have he : hF.toLp F - gaussianPolynomialLp m P = hd.toLp (F - fun y => MvPolynomial.eval y P) := by
    rw [MemLp.toLp_sub hF (memLp_eval_gaussianMeasure P)]; rfl
  rw [he, ← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hd.coeFn_toLp] with y hy
  rw [hy, real_inner_eq_re_inner, RCLike.inner_apply', conj_trivial]
  simp [sq]

section Radial

variable {σ : ℝ} {L : EuclideanPoint m → ℝ} {p : EuclideanPoint m} {g : ℝ → ℝ}

/-- The radial signal at the scale of the Gaussian: `L(p + y/c) = g(|y|/c)`, `c = √2/σ`. -/
theorem radial_signal_eq (hσ : 0 < σ) (hrad : ∀ z, L (p + z) = g (euclideanNorm z)) (y : EuclideanPoint m) :
    L (p + (√2 / σ)⁻¹ • y) = g ((√2 / σ)⁻¹ * euclideanNorm y) := by
  rw [hrad, euclideanNorm_smul, abs_of_pos (by positivity)]

/-- A radial signal with `V^σ(· − p) L ∈ L²` gives a radial element of `L²(μ)`. -/
theorem memLp_radial_signal (hσ : 0 < σ) (hg : Measurable g) (hrad : ∀ z, L (p + z) = g (euclideanNorm z))
    (hL : MemLp (fun x => cliffordHermiteWindow σ (x - p) * L x) 2 volume) :
    MemLp (fun y : EuclideanPoint m => g ((√2 / σ)⁻¹ * euclideanNorm y)) 2 (gaussianMeasure m) := by
  have hc : 0 < √2 / σ := by positivity
  have hmeas : Measurable fun y : EuclideanPoint m => g ((√2 / σ)⁻¹ * euclideanNorm y) :=
    hg.comp ((measurable_const_mul _).comp
      (Real.continuous_sqrt.comp (contDiff_euclideanNormSq (k := 0)).continuous).measurable)
  rw [memLp_two_iff_integrable_sq hmeas.aestronglyMeasurable, integrable_gaussianMeasure_iff]
  have h := ((hL.integrable_sq.comp_add_left p).comp_smul (inv_ne_zero hc.ne'))
  refine h.congr (Filter.Eventually.of_forall fun y => ?_)
  simp only [smul_eq_mul, add_sub_cancel_left, mul_pow]
  rw [cliffordHermiteWindow_sq_eq_gaussian hσ.ne', smul_inv_smul₀ hc.ne', radial_signal_eq hσ hrad]

end Radial

section Radial

variable {σ : ℝ} {L : EuclideanPoint m → ℝ} {p : EuclideanPoint m} {g : ℝ → ℝ}

/-- `|(√2/σ)^m|⁻¹ = σᵐ/2^{m/2}`. -/
theorem abs_inv_sqrt_two_div_pow (hσ : 0 < σ) : |((√2 / σ) ^ m)⁻¹| = σ ^ m / 2 ^ ((m : ℝ) / 2) := by
  rw [abs_of_pos (by positivity), div_pow, inv_div, Real.sqrt_eq_rpow,
    ← Real.rpow_natCast ((2 : ℝ) ^ (1 / 2 : ℝ)) m, ← Real.rpow_mul zero_le_two]
  ring_nf

/-- **The even coefficients of a radial signal** are the Fourier coefficients of
`y ↦ L(p + σ y/√2)` in `L²(μ)`: `L_{2i}^σ(p) = γ_{2i}^{−1} ⟨h_{2i}, f⟩ · 1`. -/
theorem cliffordHermiteCoeff_two_mul_of_radial (hm : 0 < m) (hσ : 0 < σ) (hg : Measurable g)
    (hrad : ∀ z, L (p + z) = g (euclideanNorm z))
    (hL : MemLp (fun x => cliffordHermiteWindow σ (x - p) * L x) 2 volume) (i : ℕ) :
    cliffordHermiteCoeff σ L (2 * i) p =
      (inner ℝ (hermiteRadialLp m i) ((memLp_radial_signal hσ hg hrad hL).toLp _) /
        cliffordHermiteTransformConst m (2 * i) 0) • (1 : EuclideanCliffordAlgebra m) := by
  have hc : 0 < √2 / σ := by positivity
  set G : EuclideanPoint m → ℝ := fun y => gaussian y • (g ((√2 / σ)⁻¹ * euclideanNorm y) *
    MvPolynomial.eval y (hermiteRadialProfilePoly m (2 * i))) with hG
  have hint : (∫ y, L (p + y) * cliffordHermiteWindow σ y ^ 2 *
      MvPolynomial.eval ((√2 / σ) • y) (hermiteRadialProfilePoly m (2 * i))) =
      |((√2 / σ) ^ m)⁻¹| * ∫ y, G y := by
    have hcv := Measure.integral_comp_smul volume G (√2 / σ)
    rw [Module.finrank_fin_fun] at hcv
    rw [← smul_eq_mul (a := |((√2 / σ) ^ m)⁻¹|), ← hcv]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    have h1 := radial_signal_eq (p := p) hσ hrad ((√2 / σ) • y)
    rw [inv_smul_smul₀ hc.ne'] at h1
    simp only [hG, smul_eq_mul, h1, cliffordHermiteWindow_sq_eq_gaussian hσ.ne']
    ring
  rw [cliffordHermiteCoeff_eq_centred]
  have hH : (fun y => (L (p + y) * cliffordHermiteWindow σ y ^ 2) •
      cliffordHermiteRadial m 0 (2 * i) ((√2 / σ) • y)) = fun y =>
        (L (p + y) * cliffordHermiteWindow σ y ^ 2 *
          MvPolynomial.eval ((√2 / σ) • y) (hermiteRadialProfilePoly m (2 * i))) •
            (1 : EuclideanCliffordAlgebra m) := by
    funext y
    rw [cliffordHermiteRadial_eq_profile_smul, eval_hermiteRadialProfilePoly,
      show 2 * i % 2 = 0 by omega, pow_zero, smul_smul]
    rfl
  rw [hH, cliffordIntegral_smul_const, hint, smul_smul, abs_inv_sqrt_two_div_pow hσ, real_inner_comm,
    hermiteRadialLp, inner_toLp_gaussianPolynomialLp, integral_gaussianMeasure]
  have hγ := (cliffordHermiteTransformConst_pos hm (2 * i) 0).ne'
  have h2 : (2 : ℝ) ^ ((m : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
  have hσm : σ ^ m ≠ 0 := pow_ne_zero _ hσ.ne'
  have hs : 2 ^ ((m : ℝ) / 2) / (σ ^ m * cliffordHermiteTransformConst m (2 * i) 0) *
      (σ ^ m / 2 ^ ((m : ℝ) / 2)) = (cliffordHermiteTransformConst m (2 * i) 0)⁻¹ := by
    field_simp
  congr 1
  rw [← mul_assoc, hs, inv_mul_eq_div]

/-- The odd coefficients of a radial signal vanish. -/
theorem cliffordHermiteCoeff_two_mul_add_one_of_radial (hrad : ∀ z, L (p + z) = g (euclideanNorm z))
    (σ : ℝ) (i : ℕ) : cliffordHermiteCoeff σ L (2 * i + 1) p = 0 :=
  cliffordHermiteCoeff_eq_zero_of_odd_order (fun y => by
    rw [hrad, hrad, euclideanNorm, euclideanNorm, euclideanNormSq_neg]) σ (odd_two_mul_add_one i)

/-- **The corrected expansion (6)** ([BDeSS03, §6]): for a signal radial about the window centre,
`L(p + z) = g(|z|)` with `g` measurable, and `V^σ(· − p) L ∈ L²(ℝᵐ)`, `m ≥ 1`, `σ > 0`, the localized
signal is the `L²` sum of its Clifford–Hermite expansion,
`∫ |V^σ(x − p) L(x) − ∑_{j<N} L_j^σ(p) K̄_j^σ(x − p)|² dx → 0`, `|·|` the Euclidean norm of the
Clifford coordinates. -/
theorem tendsto_integral_cliffordHermiteExpansion_of_radial (hm : 0 < m) (hσ : 0 < σ) (hg : Measurable g)
    (hrad : ∀ z, L (p + z) = g (euclideanNorm z))
    (hL : MemLp (fun x => cliffordHermiteWindow σ (x - p) * L x) 2 volume) :
    Tendsto (fun N => ∫ x, ‖cliffordEuclideanCoords m
      ((cliffordHermiteWindow σ (x - p) * L x) • (1 : EuclideanCliffordAlgebra m) -
        ∑ j ∈ Finset.range N, cliffordHermiteCoeff σ L j p *
          cliffordConj (cliffordHermiteTransformFunction σ j (x - p)))‖ ^ 2) atTop (𝓝 0) := by
  have hc : 0 < √2 / σ := by positivity
  set hφ := memLp_radial_signal hσ hg hrad hL
  set f := hφ.toLp _
  set ρ : ℕ → ℝ := fun i => inner ℝ (hermiteRadialLp m i) f / cliffordHermiteTransformConst m (2 * i) 0
  set P : ℕ → MvPolynomial (Fin m) ℝ := fun M => ∑ i ∈ Finset.range M, ρ i • hermiteRadialProfilePoly m (2 * i)
  -- the localized expansion error as a function
  have hpt : ∀ N x, (cliffordHermiteWindow σ (x - p) * L x) • (1 : EuclideanCliffordAlgebra m) -
      ∑ j ∈ Finset.range N, cliffordHermiteCoeff σ L j p *
        cliffordConj (cliffordHermiteTransformFunction σ j (x - p)) =
      (cliffordHermiteWindow σ (x - p) * (L x - MvPolynomial.eval ((√2 / σ) • (x - p)) (P ((N + 1) / 2)))) •
        (1 : EuclideanCliffordAlgebra m) := by
    intro N x
    have hodd : ∀ i, cliffordHermiteCoeff σ L (2 * i + 1) p *
        cliffordConj (cliffordHermiteTransformFunction σ (2 * i + 1) (x - p)) = 0 := fun i => by
      rw [cliffordHermiteCoeff_two_mul_add_one_of_radial hrad, zero_mul]
    have heven : ∀ i, cliffordHermiteCoeff σ L (2 * i) p *
        cliffordConj (cliffordHermiteTransformFunction σ (2 * i) (x - p)) =
        (ρ i * (cliffordHermiteWindow σ (x - p) *
          MvPolynomial.eval ((√2 / σ) • (x - p)) (hermiteRadialProfilePoly m (2 * i)))) •
            (1 : EuclideanCliffordAlgebra m) := fun i => by
      rw [cliffordHermiteCoeff_two_mul_of_radial hm hσ hg hrad hL, cliffordHermiteTransformFunction,
        cliffordHermiteRadial_eq_profile_smul, ← eval_hermiteRadialProfilePoly, show 2 * i % 2 = 0 by omega,
        pow_zero, map_smul, map_smul, cliffordConj_one, smul_mul_smul_comm, one_mul, smul_smul,
        show m + 2 * 0 = m from rfl]
      congr 1
      ring
    rw [sum_range_eq_sum_range_half hodd]
    simp only [heven]
    rw [← Finset.sum_smul, ← sub_smul]
    congr 1
    simp only [P, map_sum, MvPolynomial.smul_eq_C_mul, MvPolynomial.eval_mul, MvPolynomial.eval_C]
    rw [mul_sub, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hT : ∀ N, ∫ x, ‖cliffordEuclideanCoords m
      ((cliffordHermiteWindow σ (x - p) * L x) • (1 : EuclideanCliffordAlgebra m) -
        ∑ j ∈ Finset.range N, cliffordHermiteCoeff σ L j p *
          cliffordConj (cliffordHermiteTransformFunction σ j (x - p)))‖ ^ 2 =
      |((√2 / σ) ^ m)⁻¹| * ‖f - gaussianPolynomialLp m (P ((N + 1) / 2))‖ ^ 2 := by
    intro N
    simp_rw [hpt N, norm_cliffordEuclideanCoords_smul_one, sq_abs]
    rw [norm_toLp_sub_gaussianPolynomialLp_sq, integral_gaussianMeasure]
    set H : EuclideanPoint m → ℝ := fun y => gaussian y •
      (g ((√2 / σ)⁻¹ * euclideanNorm y) - MvPolynomial.eval y (P ((N + 1) / 2))) ^ 2 with hH
    have hcv := Measure.integral_comp_smul volume H (√2 / σ)
    rw [Module.finrank_fin_fun] at hcv
    rw [← smul_eq_mul (a := |((√2 / σ) ^ m)⁻¹|), ← hcv,
      ← integral_sub_right_eq_self (fun x => H ((√2 / σ) • x)) p]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    have h1 := radial_signal_eq (p := p) hσ hrad ((√2 / σ) • (x - p))
    rw [inv_smul_smul₀ hc.ne', add_sub_cancel] at h1
    simp only [hH, smul_eq_mul, ← h1, ← cliffordHermiteWindow_sq_eq_gaussian hσ.ne']
    ring
  have hsum : ∀ M, gaussianPolynomialLp m (P M) = ∑ i ∈ Finset.range M, ρ i • hermiteRadialLp m i := by
    intro M
    simp only [P, map_sum, map_smul, hermiteRadialLp]
  have hlim : Tendsto (fun M => ‖f - gaussianPolynomialLp m (P M)‖ ^ 2) atTop (𝓝 0) := by
    have h := (hasSum_hermiteRadialLp (φ := fun r => g ((√2 / σ)⁻¹ * r)) hm hφ).tendsto_sum_nat
    change Tendsto (fun M => ∑ i ∈ Finset.range M, ρ i • hermiteRadialLp m i) atTop (𝓝 f) at h
    simp only [← hsum] at h
    have h2 := ((tendsto_const_nhds (x := f)).sub h).norm.pow 2
    simpa using h2
  have hdiv : Tendsto (fun N : ℕ => (N + 1) / 2) atTop atTop :=
    tendsto_atTop_atTop.2 fun b => ⟨2 * b, fun N hN => by omega⟩
  simp_rw [hT]
  simpa using (hlim.comp hdiv).const_mul |((√2 / σ) ^ m)⁻¹|

end Radial

end CliffordAnalysis
