/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Transform.CliffordLaguerrePolynomial
public import CliffordAnalysis.Hardy.MultivectorHilbertL2

/-!
# The Clifford–Laguerre wavelets

[BDeSS04, §§3–4]: for `α > −m` and `l ≥ 1` the **Clifford–Laguerre wavelets**

`ψ_{l,m,α}(x) = (L^{+,+}_{l,m,α+2l}(x) P⁺ + L^{+,−}_{l,m,α+2l}(x) P⁻) |x|^α e^{−|x|}
             = (−1)ˡ ∂ˡ(e^{−|x|} |x|^{α+2l} P⁺)`

(`laguerreWaveletC`, `laguerreWaveletC_eq_rodrigues`) are integrable, square integrable for
`α > −m/2`, and have vanishing moments up to order `l − 1`:
`∫ xᵗ ψ_{l,m,α}(x) dx = 0`, `t < l` (`integral_vecPowC_mul_laguerreWaveletC`, the paper's (4)).
Hence the **orthogonality relation** of the Clifford–Laguerre polynomials, for `2k < l`,
`∫ L̄^{+,+}_{k,m,α+2k}(x) (L^{+,+}_{l,m,α+2l} P⁺ + L^{+,−}_{l,m,α+2l} P⁻)(x) |x|^α e^{−|x|} dx = 0`
(`integral_conj_laguerreCliffordPP_mul_laguerreWaveletC`).

The proof is the paper's, read in the radial pairs: `xᵗ ψ` is axial, its integral is
`(A_m/2) M_t(U_l, V_l)` (`integral_axialFunC`), and the moments `M_t` of the pairs vanish below the
order by integration by parts on `(0, ∞)` (`laguerreAxialMoment_eq_zero`), the radial form of the
paper's Stokes argument.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Real Set MeasureTheory Polynomial Complex Filter Topology
open scoped RealInnerProductSpace

open ClassicalAnalysis

namespace CliffordAnalysis

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "V" => CliffordCoordVec m

variable (m) in
/-- **The Clifford–Laguerre wavelet** `ψ_{l,m,α}(x) = (L^{+,+}_{l,m,α+2l} P⁺ + L^{+,−}_{l,m,α+2l} P⁻)(x)
|x|^α e^{−|x|}` [BDeSS04, §4]. -/
def laguerreWaveletC (l : ℕ) (α : ℝ) (x : E) : V :=
  ((‖x‖ ^ α * Real.exp (-‖x‖) : ℝ) : ℂ) • laguerreCombC m (α + 2 * l) l x

/-- The wavelet in the radial pairs of exponent `α + 2l`: `ψ = U_l P⁺ + V_l P⁻` off the origin. -/
theorem laguerreWaveletC_eq_axialFunC (l : ℕ) (α : ℝ) {x : E} (hx : x ≠ 0) :
    laguerreWaveletC m l α x =
      axialFunC m (laguerreAxialU m (α + 2 * l) (1, 0) l) (laguerreAxialV m (α + 2 * l) (1, 0) l) x := by
  rw [laguerreWaveletC, laguerreCombC_eq_axialC _ _ hx, axialC_smul, axialFunC, laguerreAxialU,
    laguerreAxialV, show α + 2 * l - 2 * l = α by ring]
  congr 1 <;> push_cast <;> ring

/-- **The second form of the wavelet** [BDeSS04, §4]: `ψ_{l,m,α} = (−1)ˡ ∂ˡ(e^{−|x|}|x|^{α+2l} P⁺)`
off the origin. -/
theorem laguerreWaveletC_eq_rodrigues (l : ℕ) (α : ℝ) {x : E} (hx : x ≠ 0) :
    laguerreWaveletC m l α x = (-1 : ℂ) ^ l •
      (diracC m)^[l] (fun y => ((Real.exp (-‖y‖) * ‖y‖ ^ (α + 2 * l) : ℝ) : ℂ) • heavisidePos m y) x := by
  have hr : 0 < ‖x‖ := norm_pos_iff.2 hx
  rw [laguerreWaveletC, laguerreCombC_eq_rodrigues _ _ hx, smul_smul, ← mul_assoc]
  congr 1
  have h1 : ‖x‖ ^ α * Real.exp (-‖x‖) * (Real.exp ‖x‖ * ‖x‖ ^ (2 * (l : ℝ) - (α + 2 * l))) = 1 := by
    rw [show ‖x‖ ^ α * Real.exp (-‖x‖) * (Real.exp ‖x‖ * ‖x‖ ^ (2 * (l : ℝ) - (α + 2 * l))) =
      (Real.exp (-‖x‖) * Real.exp ‖x‖) * (‖x‖ ^ α * ‖x‖ ^ (2 * (l : ℝ) - (α + 2 * l))) by ring,
      ← Real.exp_add, ← Real.rpow_add hr]
    simp
  have h2 : ((‖x‖ ^ α * Real.exp (-‖x‖) : ℝ) : ℂ) * ((Real.exp ‖x‖ * ‖x‖ ^ (2 * (l : ℝ) - (α + 2 * l)) : ℝ) : ℂ)
      = 1 := by rw [← Complex.ofReal_mul, h1, Complex.ofReal_one]
  linear_combination (-1 : ℂ) ^ l * h2

/-! ## Integrability -/

theorem integrableOn_rpow_smul_laguerreAxialU {m : ℕ} (α' : ℝ) (p₀ : ℂ[X] × ℂ[X]) (k t : ℕ)
    (c : ℂ) (h : -1 < ((m - 1 + t : ℕ) : ℝ) + (α' - 2 * k)) :
    IntegrableOn (fun r : ℝ => r ^ (m - 1) • ((c * r) ^ t * laguerreAxialU m α' p₀ k r)) (Ioi 0) := by
  refine IntegrableOn.congr_fun ((integrableOn_pow_mul_laguerreAxialU m α' p₀ k (m - 1 + t) h).const_mul (c ^ t))
    (fun r _ => ?_) measurableSet_Ioi
  rw [Complex.real_smul, pow_add, mul_pow]; push_cast; ring

theorem integrableOn_rpow_smul_laguerreAxialV {m : ℕ} (α' : ℝ) (p₀ : ℂ[X] × ℂ[X]) (k t : ℕ)
    (c : ℂ) (h : -1 < ((m - 1 + t : ℕ) : ℝ) + (α' - 2 * k)) :
    IntegrableOn (fun r : ℝ => r ^ (m - 1) • ((c * r) ^ t * laguerreAxialV m α' p₀ k r)) (Ioi 0) := by
  refine IntegrableOn.congr_fun ((integrableOn_pow_mul_laguerreAxialV m α' p₀ k (m - 1 + t) h).const_mul (c ^ t))
    (fun r _ => ?_) measurableSet_Ioi
  rw [Complex.real_smul, pow_add, mul_pow]; push_cast; ring

/-- **`xᵗ ψ_{l,m,α}` is integrable** for `α > −m − t`. -/
theorem integrable_vecPowC_mul_laguerreWaveletC (hm : 0 < m) (l t : ℕ) {α : ℝ} (hα : -(m : ℝ) - t < α) :
    Integrable (fun x : E => cliffordCoordMul (vecPowC m x t) (laguerreWaveletC m l α x)) := by
  have hc : -1 < ((m - 1 + t : ℕ) : ℝ) + (α + 2 * l - 2 * l) := by
    rw [Nat.cast_add, Nat.cast_sub hm]; push_cast; linarith
  refine (integrable_axialFunC hm
    (integrableOn_rpow_smul_laguerreAxialU (α + 2 * l) (1, 0) l t (-I) hc)
    (integrableOn_rpow_smul_laguerreAxialV (α + 2 * l) (1, 0) l t I hc)).congr ?_
  filter_upwards [CliffordAnalysis.ae_ne_zero hm] with x hx
  rw [laguerreWaveletC_eq_axialFunC l α hx, vecPowC_eq_axialC hx, axialFunC, axialFunC, axialC_mul hx]

/-- **The wavelet is an `L¹` function** for `α > −m` [BDeSS04, §4]. -/
theorem integrable_laguerreWaveletC (hm : 0 < m) (l : ℕ) {α : ℝ} (hα : -(m : ℝ) < α) :
    Integrable (laguerreWaveletC m l α) := by
  refine (integrable_vecPowC_mul_laguerreWaveletC hm l 0 (by simpa using hα)).congr
    (Eventually.of_forall fun x => ?_)
  simp [vecPowC, cliffordCoordMul_cliffordC_one_left]

theorem norm_sq_expRpowPoly_le (γ : ℝ) (q : ℂ[X]) {r : ℝ} (hr : 0 < r) :
    ‖expRpowPoly γ q r‖ ^ 2 ≤ ‖expRpowPoly (2 * γ) (q * q.map (starRingEnd ℂ)) r‖ := by
  have hq : (q * q.map (starRingEnd ℂ)).eval (r : ℂ) = ((‖q.eval (r : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
    rw [eval_mul, eval_map_conj, Complex.conj_ofReal, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [expRpowPoly, expRpowPoly, hq, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ Real.exp (-r) * r ^ γ),
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ Real.exp (-r) * r ^ (2 * γ)),
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ ‖q.eval (r : ℂ)‖ ^ 2), mul_pow, mul_pow,
    ← Real.rpow_natCast (r ^ γ), ← Real.rpow_mul hr.le, Nat.cast_ofNat, mul_comm γ 2]
  gcongr
  rw [← Real.exp_nat_mul]
  exact Real.exp_le_exp.2 (by push_cast; nlinarith)

theorem integrableOn_rpow_smul_norm_sq_expRpowPoly {m : ℕ} (hm : 0 < m) {γ : ℝ} (hγ : -(m : ℝ) < 2 * γ)
    (q : ℂ[X]) :
    IntegrableOn (fun r : ℝ => r ^ (m - 1) • ‖expRpowPoly (2 * γ) (q * q.map (starRingEnd ℂ)) r‖) (Ioi 0) := by
  have h := (integrableOn_expRpowPoly (γ := 2 * γ + (m - 1 : ℕ))
    (by rw [Nat.cast_sub hm]; push_cast; linarith) (q * q.map (starRingEnd ℂ))).norm
  refine IntegrableOn.congr_fun h (fun r hr => ?_) measurableSet_Ioi
  have hr : 0 < r := hr
  rw [← pow_mul_expRpowPoly_eq_shift _ _ _ hr, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hr, smul_eq_mul]

/-- **The wavelet is an `L²` function** for `α > −m/2` [BDeSS04, §4]. -/
theorem memLp_two_laguerreWaveletC (hm : 0 < m) (l : ℕ) {α : ℝ} (hα : -(m : ℝ) / 2 < α) :
    MemLp (laguerreWaveletC m l α) 2 := by
  have hα' : -(m : ℝ) < α := by have : (0 : ℝ) < m := by exact_mod_cast hm
                                linarith
  have hint := integrable_laguerreWaveletC hm l hα'
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  rw [memLp_two_iff_integrable_sq_norm hint.aestronglyMeasurable]
  set A := (laguerreAxialPair m (α + 2 * l) (1, 0) l).1
  set B := (laguerreAxialPair m (α + 2 * l) (1, 0) l).2
  set G : ℝ → ℝ := fun r => 2 * (‖expRpowPoly (2 * α) (A * A.map (starRingEnd ℂ)) r‖ +
    ‖expRpowPoly (2 * α) (B * B.map (starRingEnd ℂ)) r‖)
  have hG : Integrable (fun x : E => G ‖x‖) := by
    refine (integrable_fun_norm_addHaar (μ := (volume : Measure E)) (f := G)).2 ?_
    rw [finrank_euclideanSpace_fin]
    have h1 := integrableOn_rpow_smul_norm_sq_expRpowPoly hm (by linarith) A (γ := α)
    have h2 := integrableOn_rpow_smul_norm_sq_expRpowPoly hm (by linarith) B (γ := α)
    refine IntegrableOn.congr_fun ((h1.add h2).const_mul 2) (fun r _ => ?_) measurableSet_Ioi
    simp only [G, Pi.add_apply, smul_eq_mul]; ring
  refine hG.mono' (hint.aestronglyMeasurable.norm.pow 2) ?_
  filter_upwards [CliffordAnalysis.ae_ne_zero hm] with x hx
  have hr : 0 < ‖x‖ := norm_pos_iff.2 hx
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), laguerreWaveletC_eq_axialFunC l α hx, axialFunC,
    laguerreAxialU_eq, laguerreAxialV_eq, show α + 2 * (l : ℝ) - 2 * l = α by ring]
  have hb := norm_axialC_le (m := m) (laguerreAxialU m (α + 2 * l) (1, 0) l ‖x‖)
    (laguerreAxialV m (α + 2 * l) (1, 0) l ‖x‖) x
  rw [laguerreAxialU_eq, laguerreAxialV_eq, show α + 2 * (l : ℝ) - 2 * l = α by ring] at hb
  have hU := norm_sq_expRpowPoly_le α A hr
  have hV := norm_sq_expRpowPoly_le α B hr
  calc ‖axialC m _ _ x‖ ^ 2 ≤ (‖expRpowPoly α A ‖x‖‖ + ‖expRpowPoly α B ‖x‖‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hb 2
    _ ≤ 2 * (‖expRpowPoly α A ‖x‖‖ ^ 2 + ‖expRpowPoly α B ‖x‖‖ ^ 2) := by
        nlinarith [sq_nonneg (‖expRpowPoly α A ‖x‖‖ - ‖expRpowPoly α B ‖x‖‖)]
    _ ≤ G ‖x‖ := by simp only [G]; linarith

/-! ## Vanishing moments and orthogonality -/

/-- **The moments of the wavelet**: `∫ xᵗ ψ_{l,m,α} dx = (A_m/2) M_t(U_l, V_l)`. -/
theorem integral_vecPowC_mul_laguerreWaveletC_eq (hm : 0 < m) (l t : ℕ) {α : ℝ} (hα : -(m : ℝ) - t < α) :
    ∫ x : E, cliffordCoordMul (vecPowC m x t) (laguerreWaveletC m l α x) =
      (((sphereMeasure m).real univ / 2 : ℝ) * laguerreAxialMoment m t
        (laguerreAxialU m (α + 2 * l) (1, 0) l) (laguerreAxialV m (α + 2 * l) (1, 0) l)) • cliffordC m 1 := by
  have hc : -1 < ((m - 1 + t : ℕ) : ℝ) + (α + 2 * l - 2 * l) := by
    rw [Nat.cast_add, Nat.cast_sub hm]; push_cast; linarith
  have h := integral_axialFunC hm
    (integrableOn_rpow_smul_laguerreAxialU (α + 2 * l) (1, 0) l t (-I) hc)
    (integrableOn_rpow_smul_laguerreAxialV (α + 2 * l) (1, 0) l t I hc)
  rw [integral_congr_ae (g := axialFunC m (fun r => (-I * r) ^ t * laguerreAxialU m (α + 2 * l) (1, 0) l r)
    (fun r => (I * r) ^ t * laguerreAxialV m (α + 2 * l) (1, 0) l r)), h, laguerreAxialMoment]
  · congr 2
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
    push_cast; ring
  · filter_upwards [CliffordAnalysis.ae_ne_zero hm] with x hx
    rw [laguerreWaveletC_eq_axialFunC l α hx, vecPowC_eq_axialC hx, axialFunC, axialFunC, axialC_mul hx]

/-- **The vanishing moments** [BDeSS04, (4) and §4]: for `m ≥ 2`, `α > −m` and `t < l`,
`∫ xᵗ ψ_{l,m,α}(x) dx = 0`. -/
theorem integral_vecPowC_mul_laguerreWaveletC (hm : 2 ≤ m) {l t : ℕ} (ht : t < l) {α : ℝ}
    (hα : -(m : ℝ) < α) :
    ∫ x : E, cliffordCoordMul (vecPowC m x t) (laguerreWaveletC m l α x) = 0 := by
  rw [integral_vecPowC_mul_laguerreWaveletC_eq (by omega) l t (by have : (0 : ℝ) ≤ t := t.cast_nonneg; linarith),
    laguerreAxialMoment_eq_zero m hm (α + 2 * l) (1, 0) t l ht (by linarith), mul_zero,
    zero_smul]

/-- **Zero momentum** [BDeSS04, §4]: `∫ ψ_{l,m,α} = 0` for `m ≥ 2`, `α > −m`, `l ≥ 1`. -/
theorem integral_laguerreWaveletC (hm : 2 ≤ m) {l : ℕ} (hl : 0 < l) {α : ℝ} (hα : -(m : ℝ) < α) :
    ∫ x : E, laguerreWaveletC m l α x = 0 := by
  have h := integral_vecPowC_mul_laguerreWaveletC hm hl hα
  simpa [vecPowC, cliffordCoordMul_cliffordC_one_left] using h

/-- **The conjugate of a polynomial in the vector variable** is the polynomial
`p̃(x) = p̄(−x)` (`p̃ = (map conj p)(−X)`), `x ≠ 0`. -/
theorem cliffordDagger_clPolyEval (p : ℂ[X]) {x : E} (hx : x ≠ 0) :
    cliffordDagger m (clPolyEval m p x) = clPolyEval m ((p.map (starRingEnd ℂ)).comp (-X)) x := by
  rw [clPolyEval_eq_axialC _ hx, clPolyEval_eq_axialC _ hx, cliffordDagger_axialC, eval_comp, eval_comp]
  simp only [eval_neg, eval_X, eval_map_conj, map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]
  congr 2 <;> ring_nf

/-- `p(x) ψ(x) = ∑ⱼ pⱼ xʲ ψ(x)`. -/
theorem cliffordCoordMul_clPolyEval (p : ℂ[X]) (x : E) (w : V) :
    cliffordCoordMul (clPolyEval m p x) w =
      ∑ j ∈ Finset.range (p.natDegree + 1), p.coeff j • cliffordCoordMul (vecPowC m x j) w := by
  rw [clPolyEval, Polynomial.sum_over_range]
  · rw [cliffordCoordMul_sum_left]
    simp only [cliffordCoordMul_smul_left]
  · intro n; simp

/-- **The orthogonality relation** [BDeSS04, Proposition]: for `m ≥ 2`, `α > −m` and `2k < l`,
`∫ L̄^{+,+}_{k,m,α+2k}(x) (L^{+,+}_{l,m,α+2l} P⁺ + L^{+,−}_{l,m,α+2l} P⁻)(x) |x|^α e^{−|x|} dx = 0`. -/
theorem integral_conj_laguerreCliffordPP_mul_laguerreWaveletC (hm : 2 ≤ m) {k l : ℕ} (hkl : 2 * k < l)
    {α : ℝ} (hα : -(m : ℝ) < α) :
    ∫ x : E, cliffordCoordMul (cliffordDagger m (clPolyEval m (laguerreCliffordPP m (α + 2 * k) k) x))
      (laguerreWaveletC m l α x) = 0 := by
  set q := ((laguerreCliffordPP m (α + 2 * k) k).map (starRingEnd ℂ)).comp (-X)
  have hq : q.natDegree = 2 * k := by
    rw [natDegree_comp, natDegree_map, natDegree_neg, natDegree_X, mul_one, natDegree_laguerreCliffordPP]
  rw [integral_congr_ae (g := fun x => ∑ j ∈ Finset.range (q.natDegree + 1),
      q.coeff j • cliffordCoordMul (vecPowC m x j) (laguerreWaveletC m l α x))]
  · rw [integral_finsetSum]
    · refine Finset.sum_eq_zero fun j hj => ?_
      rw [Finset.mem_range, hq] at hj
      rw [integral_smul, integral_vecPowC_mul_laguerreWaveletC hm (by omega) hα, smul_zero]
    · intro j _
      exact (integrable_vecPowC_mul_laguerreWaveletC (m := m) (by omega) l j (α := α)
        (by have : (0 : ℝ) ≤ j := j.cast_nonneg; linarith)).smul (q.coeff j)
  · filter_upwards [CliffordAnalysis.ae_ne_zero (by omega : 0 < m)] with x hx
    rw [cliffordDagger_clPolyEval _ hx, cliffordCoordMul_clPolyEval]

end CliffordAnalysis
