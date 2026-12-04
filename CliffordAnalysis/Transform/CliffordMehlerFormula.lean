/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Spherical.CliffordFractionalFourier
public import CliffordAnalysis.Spherical.CliffordHermiteTransform
public import CliffordAnalysis.Hardy.Cauchy
public import ClassicalAnalysis.Gaussian.FractionalFourier

/-!
# The Mehler formula for the generalized Clifford–Hermite polynomials

[BDeKS07, §5]. For orthonormal bases `Q_k = (Q_{k,i})ᵢ` of the inner spherical monogenics `M_k`
for `(P, Q) ↦ [∫_{S^{m−1}} P̄ Q dσ]₀/A_m` (`IsSphereOrthonormalBasis`, which exist:
`exists_isSphereOrthonormalBasis`), the functions `e_{ℓ,k,i} = 2^{m/4} γ_{ℓ,k}^{−1/2} φ_{ℓ,Q_{k,i}}`,
`γ_{ℓ,k}` the source's constant (`cliffordHermiteTransformConst`):

* `orthonormal_hermiteONBVec`, `cliffordHermitePiece_eq_span`, `starProjection_cliffordHermitePiece` —
  an orthonormal basis of each piece `𝒱_{ℓ,k}` of `L²(ℝᵐ; ℂ_m)` and the projections
  `P_{ℓ,k} f = ∑ᵢ ⟪e_{ℓ,k,i}, f⟫ e_{ℓ,k,i}`;
* `inner_hermiteONBVec_toLp_kernel`, `sum_norm_sq_hermiteONBFun_le` — the coefficients
  `⟪e, K_w(·, x) v⟫ = w^{ℓ+k} ⟪e(x), v⟫` of the kernel, and the Bessel bound
  `r^{2(ℓ+k)} ∑ᵢ |e_{ℓ,k,i}(x)|² ≤ 2ᵐ D_r`, uniform in `x`;
* `hasSum_hermiteONBFun_mehler`, `hasSum_hermiteONBFun_mul_conj` — **Mehler's formula in `L²(ℝᵐ; ℂ_m)`**,
  `∑_{ℓ,k} w^{ℓ+k} ∑ᵢ ⟪e_{ℓ,k,i}(x), v⟫ e_{ℓ,k,i}(y) = K_w(y, x) v` pointwise for `|w| < 1`, absolutely
  and uniformly convergent, and its Clifford-product form;
* `hasSum_hermitePsi_mehler`, `hasSum_hermitePsi_mehler_iterated` — **Theorem 1 of [BDeKS07]**,
  `∑_ℓ ∑_k (w^{ℓ+k}/γ_{ℓ,k}) 2^{−m} ∑ᵢ H_{ℓ,m,k}(√2 y)Q_{k,i}(√2 y)(H_{ℓ,m,k}(√2 x)Q_{k,i}(√2 x))‾ =
  ((2π)^{−1/2}(1 − w²)^{−1/2})ᵐ exp((2⟨x, y⟩w − (|x|² + |y|²)w²)/(1 − w²))` for `|w| < 1`;
* `cliffordFractionalFourier_ae_eq_tensor`, `hasSum_cliffordFractionalFourier`,
  `hasSum_cliffordFractionalFourier_inner` — `𝓕^a_C = 𝓕^{a,…,a}`, the series (8) and, at
  `w = e^{−iα}`, Theorem 1 as an identity of kernels.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Module Filter Topology SchwartzMap
open scoped RealInnerProductSpace ComplexConjugate

namespace CliffordAnalysis

open ClassicalAnalysis

variable {m : ℕ}

/-- `(P, Q) ↦ [∫_{S^{m−1}} P̄ Q dσ]₀ / A_m`, the real inner product on `M_k` in which the source's
`P_k^{(j)}` are orthonormal. -/
def monogenicSphereInner (P Q : CliffordPolynomial m) : ℝ :=
  cliffordScalarCoord m (sphereInner (sphereRestrict m P) (sphereRestrict m Q)) /
    (sphereMeasure m).real Set.univ

/-- `Q : J → M_k` is an orthonormal basis of the real inner product space `(M_k, monogenicSphereInner)`. -/
def IsSphereOrthonormalBasis (k : ℕ) {J : Type*} [DecidableEq J] (Q : J → CliffordPolynomial m) : Prop :=
  (∀ i, Q i ∈ homogeneousMonogenicSubmodule m k) ∧
    (∀ i i', monogenicSphereInner (Q i) (Q i') = if i = i' then 1 else 0) ∧
    ∀ P ∈ homogeneousMonogenicSubmodule m k, P ∈ Submodule.span ℝ (Set.range Q)

/-- The normalized functions `e_{ℓ,i} = 2^{m/4} γ_{ℓ,k}^{−1/2} φ_{ℓ,Q_i}` in `L²(ℝᵐ; ℂ_m)`. -/
def hermiteONBVec (ℓ k : ℕ) (P : CliffordPolynomial m) : ComplexCliffordL2 m :=
  ((√(2 ^ ((m : ℝ) / 2) / cliffordHermiteTransformConst m ℓ k) : ℝ) : ℂ) • cliffordHermiteFunctionL2 m ℓ P

theorem inner_hermiteONBVec (hm : 0 < m) {k : ℕ} {P Q : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) (hQ : Q ∈ homogeneousMonogenicSubmodule m k) (ℓ : ℕ) :
    inner ℂ (hermiteONBVec ℓ k P) (hermiteONBVec ℓ k Q) = (monogenicSphereInner P Q : ℂ) := by
  have hP' := (mem_homogeneousMonogenicSubmodule _).mp hP
  have hQ' := (mem_homogeneousMonogenicSubmodule _).mp hQ
  have hγ := cliffordHermiteTransformConst_pos hm ℓ k
  have hA := sphereMeasure_real_univ_pos (n := m) hm
  rw [hermiteONBVec, hermiteONBVec, inner_smul_left, inner_smul_right, inner_cliffordHermiteFunctionL2,
    hermiteInner_cliffordHermite_eq_smul_sphereInner hm hP'.1 hQ'.1 hQ'.2, map_smul, Complex.conj_ofReal,
    ← mul_assoc, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity), smul_eq_mul, monogenicSphereInner]
  have h2 : (2 : ℝ) ^ ((m : ℝ) / 2) * 2 ^ (-(m : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add two_pos]; ring_nf; simp
  rw [cliffordHermiteTransformConst_eq, ← cliffordHermiteGamma] at *
  have hg := cliffordHermiteGamma_pos hm ℓ k
  push_cast
  rw [show (((2 : ℝ) ^ ((m : ℝ) / 2) : ℝ) : ℂ) = ((2 ^ (-(m : ℝ) / 2) : ℝ) : ℂ)⁻¹ by
    rw [← Complex.ofReal_inv]; congr 1; exact eq_inv_of_mul_eq_one_left h2]
  field_simp
  refine mul_div_mul_left _ _ (mul_ne_zero ?_ ?_)
  · exact_mod_cast (Real.rpow_pos_of_pos two_pos _).ne'
  · exact_mod_cast hg.ne'


/-- The normalization constant `2^{m/4} γ_{ℓ,k}^{−1/2}`. -/
def hermiteONBConst (m ℓ k : ℕ) : ℂ :=
  ((√(2 ^ ((m : ℝ) / 2) / cliffordHermiteTransformConst m ℓ k) : ℝ) : ℂ)

/-- `e_{ℓ,P}` as a function, `2^{m/4} γ_{ℓ,k}^{−1/2} φ_{ℓ,P}`. -/
def hermiteONBFun (ℓ k : ℕ) (P : CliffordPolynomial m) (x : EuclideanSpace ℝ (Fin m)) :
    CliffordCoordVec m :=
  hermiteONBConst m ℓ k • cliffordHermiteFunction m ℓ P x

theorem coeFn_hermiteONBVec (ℓ k : ℕ) (P : CliffordPolynomial m) :
    (hermiteONBVec ℓ k P : EuclideanSpace ℝ (Fin m) → CliffordCoordVec m) =ᵐ[volume] hermiteONBFun ℓ k P := by
  rw [hermiteONBVec, cliffordHermiteFunctionL2_apply]
  filter_upwards [Lp.coeFn_smul (((√(2 ^ ((m : ℝ) / 2) / cliffordHermiteTransformConst m ℓ k) : ℝ) : ℂ))
    ((cliffordHermiteFunction m ℓ P).toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))),
    (cliffordHermiteFunction m ℓ P).coeFn_toLp 2 volume] with x h1 h2
  rw [h1, Pi.smul_apply, h2, hermiteONBFun, hermiteONBConst]

theorem continuous_hermiteONBFun (ℓ k : ℕ) (P : CliffordPolynomial m) :
    Continuous (hermiteONBFun ℓ k P) := by
  show Continuous (hermiteONBConst m ℓ k • ⇑(cliffordHermiteFunction m ℓ P))
  exact (cliffordHermiteFunction m ℓ P).continuous.const_smul _

theorem integrable_hermiteONBFun (ℓ k : ℕ) (P : CliffordPolynomial m) :
    Integrable (hermiteONBFun ℓ k P) :=
  ((cliffordHermiteFunction m ℓ P).integrable (μ := volume)).smul (hermiteONBConst m ℓ k)

theorem hermiteONBConst_ne_zero (hm : 0 < m) (ℓ k : ℕ) : hermiteONBConst m ℓ k ≠ 0 := by
  have hγ := cliffordHermiteTransformConst_pos hm ℓ k
  rw [hermiteONBConst, Ne, Complex.ofReal_eq_zero, Real.sqrt_eq_zero (by positivity)]
  exact (div_pos (Real.rpow_pos_of_pos two_pos _) hγ).ne'

section ONB

variable (hm : 0 < m) {J : Type*} [Fintype J] [DecidableEq J] {k : ℕ} {Q : J → CliffordPolynomial m}
  (hQ : IsSphereOrthonormalBasis k Q)
include hm hQ

omit [Fintype J] in
theorem orthonormal_hermiteONBVec (ℓ : ℕ) : Orthonormal ℂ fun i => hermiteONBVec (m := m) ℓ k (Q i) := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [inner_hermiteONBVec hm (hQ.1 i) (hQ.1 j), hQ.2.1]
  split_ifs <;> simp

theorem cliffordHermitePiece_eq_span (ℓ : ℕ) :
    cliffordHermitePiece m (ℓ, k) = Submodule.span ℂ (Set.range fun i => hermiteONBVec ℓ k (Q i)) := by
  have hc := hermiteONBConst_ne_zero hm ℓ k
  apply le_antisymm
  · rw [cliffordHermitePiece, Submodule.span_le]
    rintro _ ⟨P, hP, rfl⟩
    obtain ⟨c, hcP⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 (hQ.2.2 P hP)
    rw [SetLike.mem_coe, ← hcP, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [map_smul]
    have : cliffordHermiteFunctionL2 m ℓ (Q i) = (hermiteONBConst m ℓ k)⁻¹ • hermiteONBVec ℓ k (Q i) := by
      rw [hermiteONBVec, ← hermiteONBConst, smul_smul, inv_mul_cancel₀ hc, one_smul]
    rw [this]
    exact Submodule.smul_of_tower_mem _ (c i) (Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact Submodule.smul_mem _ _ (cliffordHermiteFunctionL2_mem_piece (hQ.1 i))

theorem starProjection_cliffordHermitePiece (ℓ : ℕ) (u : ComplexCliffordL2 m) :
    (cliffordHermitePiece m (ℓ, k)).starProjection u =
      ∑ i, inner ℂ (hermiteONBVec ℓ k (Q i)) u • hermiteONBVec ℓ k (Q i) := by
  have hon := orthonormal_hermiteONBVec hm hQ ℓ
  have hsp := cliffordHermitePiece_eq_span hm hQ ℓ
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · rw [hsp]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · intro v hv
    rw [hsp] at hv
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      rw [inner_sub_left, sum_inner]
      simp only [inner_smul_left, orthonormal_iff_ite.1 hon, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, inner_conj_symm, sub_self]
    | zero => exact inner_zero_right _
    | add x y _ _ hx hy => rw [inner_add_right, hx, hy, add_zero]
    | smul c x _ hx => rw [inner_smul_right, hx, mul_zero]

end ONB


/-- `S_w e_{ℓ,P} = w^{ℓ+k} e_{ℓ,P}`. -/
theorem complexMehlerTransform_hermiteONBFun {w : ℂ} (hw : ‖w‖ ≤ 1) (hw2 : w ^ 2 ≠ 1) {ℓ k : ℕ}
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k) (x : EuclideanSpace ℝ (Fin m)) :
    complexMehlerTransform _ w (hermiteONBFun ℓ k P) x = w ^ (ℓ + k) • hermiteONBFun ℓ k P x := by
  have hP' := (mem_homogeneousMonogenicSubmodule _).mp hP
  have h := complexMehlerTransform_schwartz_smul (w := w) (hermiteONBConst m ℓ k)
    (cliffordHermiteFunction m ℓ P) x
  rw [complexMehlerTransform_cliffordHermiteFunction hw hw2 hP'.1 hP'.2] at h
  rw [hermiteONBFun, smul_comm]
  exact h

/-- **The coefficients of the kernel**: `⟪e_{ℓ,P}, K_w(·, x) v⟫ = w^{ℓ+k} ⟪e_{ℓ,P}(x), v⟫`. -/
theorem inner_hermiteONBVec_toLp_kernel {w : ℂ} (hw : ‖w‖ < 1) {ℓ k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) (x : EuclideanSpace ℝ (Fin m)) (v : CliffordCoordVec m) :
    inner ℂ (hermiteONBVec ℓ k P) ((memLp_complexMehlerKernel_smul hw x v).toLp _) =
      w ^ (ℓ + k) * inner ℂ (hermiteONBFun ℓ k P x) v := by
  have hw2 : w ^ 2 ≠ 1 := fun h => one_sub_sq_ne_zero_of_norm_lt hw (by rw [h, sub_self])
  have hw' : ‖conj w‖ ≤ 1 := by rw [Complex.norm_conj]; exact hw.le
  have hw2' : conj w ^ 2 ≠ 1 := by rw [← map_pow, Ne, map_eq_one_iff _ (RingHom.injective _)]; exact hw2
  rw [MeasureTheory.L2.inner_def]
  have e1 : ∫ a, inner ℂ ((hermiteONBVec ℓ k P : EuclideanSpace ℝ (Fin m) → CliffordCoordVec m) a)
      (((memLp_complexMehlerKernel_smul hw x v).toLp _ : EuclideanSpace ℝ (Fin m) → CliffordCoordVec m) a) =
      ∫ z, complexMehlerKernel _ w z x * inner ℂ (hermiteONBFun ℓ k P z) v := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_hermiteONBVec ℓ k P, (memLp_complexMehlerKernel_smul hw x v).coeFn_toLp]
      with a h1 h2
    rw [h1, h2, inner_smul_right]
  have e2 : inner ℂ (complexMehlerTransform _ (conj w) (hermiteONBFun ℓ k P) x) v =
      ∫ z, complexMehlerKernel _ w z x * inner ℂ (hermiteONBFun ℓ k P z) v := by
    rw [← inner_conj_symm, complexMehlerTransform,
      ← integral_inner (integrable_complexMehlerKernel_smul hw' hw2' x (integrable_hermiteONBFun ℓ k P)),
      ← integral_conj]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [inner_smul_right, map_mul, inner_conj_symm]
    rw [conj_complexMehlerKernel hw' hw2', Complex.conj_conj, complexMehlerKernel_comm]
  rw [e1, ← e2, complexMehlerTransform_hermiteONBFun hw' hw2' hP, inner_smul_left, ← map_pow,
    Complex.conj_conj]


/-- The constant `(|c_r| ‖e^{−δ_r|·|²}‖_{L²})²` of the Bessel bound. -/
def mehlerBesselConst (m : ℕ) (r : ℝ) (hr : ‖(r : ℂ)‖ < 1) : ℝ :=
  (‖mehlerConst (EuclideanSpace ℝ (Fin m)) (r : ℂ)‖ *
    ‖(memLp_exp_neg_mul_norm_sq (V := EuclideanSpace ℝ (Fin m)) (mehlerDelta_pos hr)).toLp _‖) ^ 2

/-- **The Bessel bound**: `r^{2(ℓ+k)} ∑ᵢ |e_{ℓ,i}(x)|² ≤ 2ᵐ D_r`, uniformly in `x`, `0 < r < 1`. -/
theorem sum_norm_sq_hermiteONBFun_le (hm : 0 < m) {J : Type*} [Fintype J] [DecidableEq J] {k : ℕ}
    {Q : J → CliffordPolynomial m} (hQ : IsSphereOrthonormalBasis k Q) (ℓ : ℕ) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : ‖(r : ℂ)‖ < 1) (x : EuclideanSpace ℝ (Fin m)) :
    r ^ (2 * (ℓ + k)) * ∑ i, ‖hermiteONBFun ℓ k (Q i) x‖ ^ 2 ≤ 2 ^ m * mehlerBesselConst m r hr := by
  have hon := orthonormal_hermiteONBVec hm hQ ℓ
  have hA : ∀ A : Finset (Fin m), r ^ (2 * (ℓ + k)) *
      ∑ i, ‖(hermiteONBFun ℓ k (Q i) x) A‖ ^ 2 ≤ mehlerBesselConst m r hr := by
    intro A
    set v : CliffordCoordVec m := EuclideanSpace.single A 1
    have hv : ‖v‖ = 1 := by simp [v]
    have hB := hon.sum_inner_products_le (s := Finset.univ)
      (x := (memLp_complexMehlerKernel_smul hr x v).toLp _)
    have hN := norm_toLp_complexMehlerKernel_smul_le hr x v
    rw [hv, mul_one] at hN
    simp only [inner_hermiteONBVec_toLp_kernel hr (hQ.1 _) x v, norm_mul, norm_pow, mul_pow,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0] at hB
    rw [Finset.mul_sum]
    refine le_trans (le_of_eq ?_) (hB.trans (pow_le_pow_left₀ (norm_nonneg _) hN 2))
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [EuclideanSpace.inner_single_right, one_mul, Complex.norm_conj, ← pow_mul, mul_comm 2]
  calc r ^ (2 * (ℓ + k)) * ∑ i, ‖hermiteONBFun ℓ k (Q i) x‖ ^ 2
      = ∑ A : Finset (Fin m), r ^ (2 * (ℓ + k)) * ∑ i, ‖(hermiteONBFun ℓ k (Q i) x) A‖ ^ 2 := by
        simp only [EuclideanSpace.norm_sq_eq, ← Finset.mul_sum]
        rw [Finset.sum_comm]
    _ ≤ ∑ _A : Finset (Fin m), mehlerBesselConst m r hr := Finset.sum_le_sum fun A _ => hA A
    _ = 2 ^ m * mehlerBesselConst m r hr := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring


/-- **Mehler's formula in the Hilbert sum, pointwise**, `|w| < 1`: for orthonormal bases `Q_k` of
the `M_k` and `e_{ℓ,k,i} = 2^{m/4} γ_{ℓ,k}^{−1/2} φ_{ℓ,Q_{k,i}}`,
`∑_{ℓ,k} w^{ℓ+k} ∑ᵢ ⟪e_{ℓ,k,i}(x), v⟫ e_{ℓ,k,i}(y) = K_w(y, x) v` for all `x`, `y`, `v`,
absolutely and uniformly convergent. -/
theorem hasSum_hermiteONBFun_mehler (hm : 0 < m) {J : ℕ → Type*} [∀ k, Fintype (J k)]
    [∀ k, DecidableEq (J k)] {Q : ∀ k, J k → CliffordPolynomial m}
    (hQ : ∀ k, IsSphereOrthonormalBasis k (Q k)) {w : ℂ} (hw : ‖w‖ < 1)
    (x y : EuclideanSpace ℝ (Fin m)) (v : CliffordCoordVec m) :
    HasSum (fun p : ℕ × ℕ => w ^ (p.1 + p.2) • ∑ i, inner ℂ (hermiteONBFun p.1 p.2 (Q p.2 i) x) v •
      hermiteONBFun p.1 p.2 (Q p.2 i) y) (complexMehlerKernel _ w y x • v) := by
  -- the terms as functions of `y`
  set F : ℕ × ℕ → EuclideanSpace ℝ (Fin m) → CliffordCoordVec m := fun p y =>
    w ^ (p.1 + p.2) • ∑ i, inner ℂ (hermiteONBFun p.1 p.2 (Q p.2 i) x) v • hermiteONBFun p.1 p.2 (Q p.2 i) y
    with hF
  -- the radius `r = √((1 + |w|)/2)`
  set ρ : ℝ := (1 + ‖w‖) / 2
  have hρ0 : 0 < ρ := by positivity
  have hρ1 : ρ < 1 := by simp only [ρ]; linarith
  have hwρ : ‖w‖ < ρ := by simp only [ρ]; linarith
  set r : ℝ := √ρ
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = ρ := Real.sq_sqrt hρ0.le
  have hr : ‖(r : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0]
    exact (Real.sqrt_lt' one_pos).2 (by simpa using hρ1)
  set D := mehlerBesselConst m r hr
  have hD : 0 ≤ D := by simp only [D, mehlerBesselConst]; positivity
  set q : ℝ := ‖w‖ / ρ
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := (div_lt_one hρ0).2 hwρ
  -- the Bessel bound at `ρ = r²`
  have hb : ∀ (p : ℕ × ℕ) z, ∑ i, ‖hermiteONBFun p.1 p.2 (Q p.2 i) z‖ ^ 2 ≤ 2 ^ m * D / ρ ^ (p.1 + p.2) := by
    intro p z
    have h := sum_norm_sq_hermiteONBFun_le hm (hQ p.2) p.1 hr0 hr z
    rw [pow_mul, hr2] at h
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact h
  have hterm : ∀ p y, ‖F p y‖ ≤ ‖v‖ * (2 ^ m * D) * q ^ (p.1 + p.2) := by
    intro p y
    have h1 : ‖∑ i, inner ℂ (hermiteONBFun p.1 p.2 (Q p.2 i) x) v • hermiteONBFun p.1 p.2 (Q p.2 i) y‖ ≤
        ‖v‖ * (2 ^ m * D / ρ ^ (p.1 + p.2)) := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ i, ‖inner ℂ (hermiteONBFun p.1 p.2 (Q p.2 i) x) v • hermiteONBFun p.1 p.2 (Q p.2 i) y‖
          ≤ ∑ i, ‖v‖ * ((‖hermiteONBFun p.1 p.2 (Q p.2 i) x‖ ^ 2 +
              ‖hermiteONBFun p.1 p.2 (Q p.2 i) y‖ ^ 2) / 2) := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [norm_smul]
            have := norm_inner_le_norm (𝕜 := ℂ) (hermiteONBFun p.1 p.2 (Q p.2 i) x) v
            have h2 := two_mul_le_add_sq ‖hermiteONBFun p.1 p.2 (Q p.2 i) x‖
              ‖hermiteONBFun p.1 p.2 (Q p.2 i) y‖
            nlinarith [norm_nonneg v, norm_nonneg (hermiteONBFun p.1 p.2 (Q p.2 i) y),
              norm_nonneg (inner ℂ (hermiteONBFun p.1 p.2 (Q p.2 i) x) v)]
        _ = ‖v‖ * ((∑ i, ‖hermiteONBFun p.1 p.2 (Q p.2 i) x‖ ^ 2 +
              ∑ i, ‖hermiteONBFun p.1 p.2 (Q p.2 i) y‖ ^ 2) / 2) := by
            rw [← Finset.mul_sum, ← Finset.sum_div, ← Finset.sum_add_distrib]
        _ ≤ ‖v‖ * ((2 ^ m * D / ρ ^ (p.1 + p.2) + 2 ^ m * D / ρ ^ (p.1 + p.2)) / 2) := by
            gcongr
            · exact hb p x
            · exact hb p y
        _ = ‖v‖ * (2 ^ m * D / ρ ^ (p.1 + p.2)) := by ring
    simp only [F]
    rw [norm_smul, norm_pow]
    calc ‖w‖ ^ (p.1 + p.2) * ‖∑ i, inner ℂ (hermiteONBFun p.1 p.2 (Q p.2 i) x) v •
          hermiteONBFun p.1 p.2 (Q p.2 i) y‖
        ≤ ‖w‖ ^ (p.1 + p.2) * (‖v‖ * (2 ^ m * D / ρ ^ (p.1 + p.2))) := by gcongr
      _ = ‖v‖ * (2 ^ m * D) * q ^ (p.1 + p.2) := by
        simp only [q, div_pow]; field_simp
  have hu : Summable fun p : ℕ × ℕ => ‖v‖ * (2 ^ m * D) * q ^ (p.1 + p.2) := by
    have h := (summable_geometric_of_lt_one hq0 hq1).mul_of_nonneg (summable_geometric_of_lt_one hq0 hq1)
      (fun n => pow_nonneg hq0 n) (fun n => pow_nonneg hq0 n)
    refine (h.mul_left (‖v‖ * (2 ^ m * D))).congr fun p => ?_
    rw [pow_add]
  have hsumm : ∀ y, Summable fun p => F p y := fun y =>
    Summable.of_norm_bounded hu fun p => hterm p y
  have hcontF : ∀ p, Continuous (F p) := fun p => by
    simp only [F]
    exact (continuous_finsetSum Finset.univ fun i _ =>
      (continuous_hermiteONBFun (m := m) p.1 p.2 (Q p.2 i)).const_smul
        (inner ℂ (hermiteONBFun p.1 p.2 (Q p.2 i) x) v)).const_smul (w ^ (p.1 + p.2))
  have hcont : Continuous fun y => ∑' p, F p y := continuous_tsum hcontF hu fun p y => hterm p y
  have hK : Continuous fun y => complexMehlerKernel (EuclideanSpace ℝ (Fin m)) w y x • v :=
    ((continuous_complexMehlerKernel w).comp (Continuous.prodMk continuous_id continuous_const)).smul
      continuous_const
  -- the `L²` expansion of `K_w(·, x) v`
  set g := (memLp_complexMehlerKernel_smul hw x v).toLp _
  have hH := hasSum_starProjection_of_isHilbertSum (cliffordHermitePiece_isHilbertSum hm) g
  have hP : ∀ p : ℕ × ℕ, (cliffordHermitePiece m p).starProjection g =
      ∑ i, (w ^ (p.1 + p.2) * inner ℂ (hermiteONBFun p.1 p.2 (Q p.2 i) x) v) •
        hermiteONBVec p.1 p.2 (Q p.2 i) := by
    intro p
    rw [starProjection_cliffordHermitePiece hm (hQ p.2) p.1 g]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_hermiteONBVec_toLp_kernel hw ((hQ p.2).1 i) x v]
  have hcoe : ∀ p : ℕ × ℕ, ((cliffordHermitePiece m p).starProjection g :
      EuclideanSpace ℝ (Fin m) → CliffordCoordVec m) =ᵐ[volume] F p := by
    intro p
    rw [hP p]
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun i => (w ^ (p.1 + p.2) *
        inner ℂ (hermiteONBFun p.1 p.2 (Q p.2 i) x) v) • hermiteONBVec p.1 p.2 (Q p.2 i)),
      ae_all_iff.2 fun i => (Lp.coeFn_smul (w ^ (p.1 + p.2) *
        inner ℂ (hermiteONBFun p.1 p.2 (Q p.2 i) x) v) (hermiteONBVec p.1 p.2 (Q p.2 i))),
      ae_all_iff.2 fun i => coeFn_hermiteONBVec p.1 p.2 (Q p.2 i)] with z h1 h2 h3
    rw [h1]
    simp only [F, Finset.smul_sum, smul_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [h2 i, Pi.smul_apply, h3 i]
  -- along the squares `[0, N)²`
  set sN : ℕ → Finset (ℕ × ℕ) := fun N => Finset.range N ×ˢ Finset.range N
  have hsN : Tendsto sN atTop atTop := by
    refine tendsto_atTop_finset_of_monotone (fun a b hab => ?_) fun p => ?_
    · exact Finset.product_subset_product (Finset.range_mono hab) (Finset.range_mono hab)
    · refine ⟨max p.1 p.2 + 1, ?_⟩
      simp only [sN, Finset.mem_product, Finset.mem_range]
      omega
  obtain ⟨ns, hns, hae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (p := 2) (hH.comp hsN)).exists_seq_tendsto_ae
  have hall : ∀ᵐ z ∂(volume : Measure (EuclideanSpace ℝ (Fin m))), ∀ N,
      ((∑ p ∈ sN N, (cliffordHermitePiece m p).starProjection g : ComplexCliffordL2 m) :
        EuclideanSpace ℝ (Fin m) → CliffordCoordVec m) z = ∑ p ∈ sN N, F p z := by
    filter_upwards [ae_all_iff.2 fun N => Lp.coeFn_fun_finsetSum (sN N)
      (fun p => (cliffordHermitePiece m p).starProjection g), ae_all_iff.2 hcoe] with z h1 h2 N
    rw [h1 N]
    exact Finset.sum_congr rfl fun p _ => h2 p
  have heq : (fun z => ∑' p, F p z) =ᵐ[volume] fun z =>
      complexMehlerKernel (EuclideanSpace ℝ (Fin m)) w z x • v := by
    filter_upwards [hae, hall, (memLp_complexMehlerKernel_smul hw x v).coeFn_toLp] with z h1 h2 h3
    simp only [Function.comp_def, h2] at h1
    rw [← h3]
    exact tendsto_nhds_unique (((hsumm z).hasSum.comp hsN).comp hns.tendsto_atTop) h1
  have := congrFun ((Continuous.ae_eq_iff_eq volume hcont hK).1 heq) y
  rw [← this]
  exact (hsumm y).hasSum


/-- `∑_B [ā e_B]₀ ē_B = ā`. -/
theorem sum_cliffordScalarCoord_mul_cliffordConj_basis (a : EuclideanCliffordAlgebra m) :
    ∑ B : Finset (Fin m), cliffordScalarCoord m (cliffordConj a * euclideanCliffordBasis m B) •
      cliffordConj (euclideanCliffordBasis m B) = cliffordConj a := by
  conv_rhs => rw [← (euclideanCliffordBasis m).sum_repr a, map_sum]
  refine Finset.sum_congr rfl fun B _ => ?_
  rw [map_smul, euclideanCliffordBasis_repr_eq_cliffordScalarCoord, cliffordScalarCoord_cliffordConj_mul_comm,
    euclideanCliffordBasis_eq_monomial]

/-- `e_{ℓ,P}(z) = (c e^{−|z|²/2} ψ_{ℓ,P}(z))` in `ℂ_m`, `ψ_{ℓ,P}(z) = H_{ℓ,m,k}(√2 z) P(√2 z)`. -/
theorem hermiteONBFun_eq_cliffordC (ℓ k : ℕ) (P : CliffordPolynomial m) (z : EuclideanSpace ℝ (Fin m)) :
    hermiteONBFun ℓ k P z = cliffordC m ((√(2 ^ ((m : ℝ) / 2) / cliffordHermiteTransformConst m ℓ k) *
      Real.exp (-(‖z‖ ^ 2) / 2)) • cliffordPolynomialRealize m (cliffordHermite ℓ P) fun j => √2 * z j) := by
  rw [hermiteONBFun, cliffordHermiteFunction_apply, hermiteONBConst, Complex.coe_smul, smul_smul,
    ← map_smul]

/-- **Mehler's formula with Clifford products**, `|w| < 1`, for orthonormal bases `Q_k` of the
`M_k`: `∑_{ℓ,k} w^{ℓ+k} ∑ᵢ e_{ℓ,k,i}(y) ē_{ℓ,k,i}(x) = 2ᵐ K_w(y, x)`. -/
theorem hasSum_hermiteONBFun_mul_conj (hm : 0 < m) {J : ℕ → Type*} [∀ k, Fintype (J k)]
    [∀ k, DecidableEq (J k)] {Q : ∀ k, J k → CliffordPolynomial m}
    (hQ : ∀ k, IsSphereOrthonormalBasis k (Q k)) {w : ℂ} (hw : ‖w‖ < 1)
    (x y : EuclideanSpace ℝ (Fin m)) :
    HasSum (fun p : ℕ × ℕ => w ^ (p.1 + p.2) • ∑ i, cliffordC m
        ((√(2 ^ ((m : ℝ) / 2) / cliffordHermiteTransformConst m p.1 p.2) *
          Real.exp (-(‖y‖ ^ 2) / 2)) • cliffordPolynomialRealize m (cliffordHermite p.1 (Q p.2 i))
            (fun j => √2 * y j) *
          cliffordConj ((√(2 ^ ((m : ℝ) / 2) / cliffordHermiteTransformConst m p.1 p.2) *
            Real.exp (-(‖x‖ ^ 2) / 2)) • cliffordPolynomialRealize m (cliffordHermite p.1 (Q p.2 i))
              (fun j => √2 * x j))))
      (((2 : ℂ) ^ m * complexMehlerKernel _ w y x) • cliffordC m 1) := by
  set R : Finset (Fin m) → CliffordCoordVec m →L[ℂ] CliffordCoordVec m := fun B =>
    cliffordMulRightC (cliffordConj (euclideanCliffordBasis m B))
  have h := hasSum_sum (s := Finset.univ) fun B (_ : B ∈ Finset.univ) =>
    (hasSum_hermiteONBFun_mehler hm hQ hw x y (cliffordC m (euclideanCliffordBasis m B))).mapL (R B)
  convert h using 1
  · funext p
    simp only [map_smul, map_sum, ← Finset.smul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hermiteONBFun_eq_cliffordC, inner_cliffordC, R, cliffordMulRightC_cliffordC, ← map_smul,
      Complex.coe_smul, ← map_sum]
    congr 1
    conv_lhs => rw [← sum_cliffordScalarCoord_mul_cliffordConj_basis, Finset.mul_sum]
    simp only [mul_smul_comm]
  · simp only [map_smul, R, cliffordMulRightC_cliffordC, euclideanCliffordBasis_eq_monomial,
      euclideanCliffordMonomial_mul_cliffordConj_self, Finset.sum_const, Finset.card_univ,
      Fintype.card_finset, Fintype.card_fin]
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    push_cast; ring_nf


theorem monogenicSphereInner_eq_inner (P Q : CliffordPolynomial m) :
    monogenicSphereInner P Q =
      inner ℝ (sphereRestrictL2 m P) (sphereRestrictL2 m Q) / (sphereMeasure m).real Set.univ := by
  rw [monogenicSphereInner, inner_sphereRestrictL2, sphereScalarInner_eq_cliffordScalarCoord_sphereInner
    (continuous_sphereCoordinates_sphereRestrict P) (continuous_sphereCoordinates_sphereRestrict Q)]

/-- **Existence of orthonormal bases**: every `M_k` has a basis orthonormal for
`(P, Q) ↦ [∫_{S^{m−1}} P̄ Q dσ]₀/A_m`. -/
theorem exists_isSphereOrthonormalBasis (hm : 0 < m) (k : ℕ) :
    ∃ (n : ℕ) (Q : Fin n → CliffordPolynomial m), IsSphereOrthonormalBasis k Q := by
  obtain ⟨ι, hιdef⟩ : ∃ ι : homogeneousMonogenicSubmodule m k →ₗ[ℝ] CliffordSphereL2 m,
      ι = (sphereRestrictL2 m).comp (homogeneousMonogenicSubmodule m k).subtype := ⟨_, rfl⟩
  have hιapply : ∀ P, ι P = sphereRestrictL2 m (P : CliffordPolynomial m) := fun P => by
    rw [hιdef]; rfl
  have hinj : Function.Injective ι := by
    intro P Q hPQ
    rw [hιapply, hιapply] at hPQ
    have h' := sphereRestrict_eq_of_sphereRestrictL2_eq hPQ
    have hD : ((P : CliffordPolynomial m) - Q) ∈ homogeneousCliffordSubmodule m k :=
      Submodule.sub_mem _ ((mem_homogeneousMonogenicSubmodule _).1 P.2).1
        ((mem_homogeneousMonogenicSubmodule _).1 Q.2).1
    have h0 : sphereRestrict m ((P : CliffordPolynomial m) - Q) = 0 := by rw [map_sub, h', sub_self]
    exact Subtype.ext (sub_eq_zero.1 (eq_zero_of_sphereRestrict_eq_zero hm hD h0))
  set S := LinearMap.range ι
  set e := LinearEquiv.ofInjective ι hinj
  set b := stdOrthonormalBasis ℝ S
  have hA := sphereMeasure_real_univ_pos (n := m) hm
  set c := √((sphereMeasure m).real Set.univ)
  have hc : 0 < c := Real.sqrt_pos.2 hA
  have hc2 : c * c = (sphereMeasure m).real Set.univ := Real.mul_self_sqrt hA.le
  refine ⟨Module.finrank ℝ S, fun i => c • (e.symm (b i) : CliffordPolynomial m), ⟨fun i =>
    (homogeneousMonogenicSubmodule m k).smul_mem c (e.symm (b i)).2, fun i j => ?_, fun P hP => ?_⟩⟩
  · have hι : ∀ i, sphereRestrictL2 m (e.symm (b i) : CliffordPolynomial m) = (b i : CliffordSphereL2 m) := by
      intro i
      have := congrArg Subtype.val (e.apply_symm_apply (b i))
      rw [LinearEquiv.ofInjective_apply, hιapply] at this
      exact this
    rw [monogenicSphereInner_eq_inner, map_smul, map_smul, hι, hι, real_inner_smul_left,
      real_inner_smul_right, ← Submodule.coe_inner, orthonormal_iff_ite.1 b.orthonormal i j]
    split_ifs
    · rw [mul_one, hc2, div_self hA.ne']
    · rw [mul_zero, mul_zero, zero_div]
  · have hsum := congrArg (fun v => ((e.symm v : homogeneousMonogenicSubmodule m k) : CliffordPolynomial m))
      (b.sum_repr (e ⟨P, hP⟩))
    simp only [map_sum, map_smul, LinearEquiv.symm_apply_apply, Submodule.coe_sum,
      Submodule.coe_smul] at hsum
    rw [← hsum]
    refine Submodule.sum_mem _ fun i _ => ?_
    have : (b.repr (e ⟨P, hP⟩) i) • ((e.symm (b i) : homogeneousMonogenicSubmodule m k) : CliffordPolynomial m) =
        (b.repr (e ⟨P, hP⟩) i / c) • (c • ((e.symm (b i) : homogeneousMonogenicSubmodule m k) :
          CliffordPolynomial m)) := by
      rw [smul_smul, div_mul_cancel₀ _ hc.ne']
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)


theorem cliffordC_smul_mul_cliffordConj_smul (a b : ℝ) (u v : EuclideanCliffordAlgebra m) :
    cliffordC m ((a • u) * cliffordConj (b • v)) = ((a * b : ℝ) : ℂ) • cliffordC m (u * cliffordConj v) := by
  rw [map_smul, smul_mul_smul_comm, map_smul, Complex.coe_smul]

/-- `ψ_{ℓ,P}(x) = H_{ℓ,m,k}(√2 x) P(√2 x)`. -/
def hermitePsi (ℓ : ℕ) (P : CliffordPolynomial m) (x : EuclideanSpace ℝ (Fin m)) :
    EuclideanCliffordAlgebra m :=
  cliffordPolynomialRealize m (cliffordHermite ℓ P) fun j => √2 * x j

/-- **The Mehler formula for the generalized Clifford–Hermite polynomials**, `|w| < 1`, over
`ℕ × ℕ`: for orthonormal bases `Q_k` of the `M_k`,
`∑_{ℓ,k} (w^{ℓ+k}/γ_{ℓ,k}) 2^{−m} ∑ᵢ H_{ℓ,m,k}(√2 y) Q_{k,i}(√2 y) (H_{ℓ,m,k}(√2 x) Q_{k,i}(√2 x))‾
= ((2π)^{−1/2} (1 − w²)^{−1/2})ᵐ exp((2⟨x, y⟩w − (|x|² + |y|²)w²)/(1 − w²))`. -/
theorem hasSum_hermitePsi_mehler (hm : 0 < m) {J : ℕ → Type*} [∀ k, Fintype (J k)]
    [∀ k, DecidableEq (J k)] {Q : ∀ k, J k → CliffordPolynomial m}
    (hQ : ∀ k, IsSphereOrthonormalBasis k (Q k)) {w : ℂ} (hw : ‖w‖ < 1)
    (x y : EuclideanSpace ℝ (Fin m)) :
    HasSum (fun p : ℕ × ℕ => (w ^ (p.1 + p.2) / (cliffordHermiteTransformConst m p.1 p.2 : ℂ)) •
        (((2 : ℂ) ^ m)⁻¹ • ∑ i, cliffordC m (hermitePsi p.1 (Q p.2 i) y *
          cliffordConj (hermitePsi p.1 (Q p.2 i) x))))
      ((((((2 * Real.pi) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (1 - w ^ 2) ^ (-(1 / 2 : ℂ))) ^ m *
        Complex.exp ((2 * (⟪x, y⟫ : ℂ) * w - ((‖x‖ ^ 2 + ‖y‖ ^ 2 : ℝ) : ℂ) * w ^ 2) / (1 - w ^ 2))) •
          cliffordC m 1) := by
  have hne := one_sub_sq_ne_zero_of_norm_lt hw
  set E : ℝ := Real.exp ((‖x‖ ^ 2 + ‖y‖ ^ 2) / 2)
  set κ : ℂ := ((2 : ℂ) ^ m)⁻¹ * ((((2 : ℝ) ^ (-(m : ℝ) / 2) : ℝ) : ℂ) * (E : ℂ))
  have h := (hasSum_hermiteONBFun_mul_conj hm hQ hw x y).const_smul κ
  have hγ : ∀ p : ℕ × ℕ, 0 < cliffordHermiteTransformConst m p.1 p.2 := fun p =>
    cliffordHermiteTransformConst_pos hm p.1 p.2
  have hE : 0 < E := Real.exp_pos _
  convert h using 1
  · funext p
    simp only [hermitePsi, cliffordC_smul_mul_cliffordConj_smul, ← Finset.smul_sum, smul_smul]
    congr 1
    have h2 : (0 : ℝ) < 2 ^ ((m : ℝ) / 2) := by positivity
    have hs : √(2 ^ ((m : ℝ) / 2) / cliffordHermiteTransformConst m p.1 p.2) *
        √(2 ^ ((m : ℝ) / 2) / cliffordHermiteTransformConst m p.1 p.2) =
        2 ^ ((m : ℝ) / 2) / cliffordHermiteTransformConst m p.1 p.2 :=
      Real.mul_self_sqrt (div_nonneg h2.le (hγ p).le)
    have hexp : Real.exp (-(‖y‖ ^ 2) / 2) * Real.exp (-(‖x‖ ^ 2) / 2) * E = 1 := by
      simp only [E]; rw [← Real.exp_add, ← Real.exp_add]; ring_nf; simp
    have h22 : (2 : ℝ) ^ (-(m : ℝ) / 2) * 2 ^ ((m : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add two_pos]; ring_nf; simp
    simp only [κ]
    have hγC : (cliffordHermiteTransformConst m p.1 p.2 : ℂ) ≠ 0 := by exact_mod_cast (hγ p).ne'
    have key : (2 : ℝ) ^ (-(m : ℝ) / 2) * E *
        (√(2 ^ ((m : ℝ) / 2) / cliffordHermiteTransformConst m p.1 p.2) * Real.exp (-(‖y‖ ^ 2) / 2) *
          (√(2 ^ ((m : ℝ) / 2) / cliffordHermiteTransformConst m p.1 p.2) * Real.exp (-(‖x‖ ^ 2) / 2))) =
        (cliffordHermiteTransformConst m p.1 p.2)⁻¹ := by
      calc _ = (2 : ℝ) ^ (-(m : ℝ) / 2) * (√(2 ^ ((m : ℝ) / 2) / cliffordHermiteTransformConst m p.1 p.2) *
              √(2 ^ ((m : ℝ) / 2) / cliffordHermiteTransformConst m p.1 p.2)) *
            (Real.exp (-(‖y‖ ^ 2) / 2) * Real.exp (-(‖x‖ ^ 2) / 2) * E) := by ring
        _ = (cliffordHermiteTransformConst m p.1 p.2)⁻¹ := by
          rw [hs, hexp, mul_one, ← mul_div_assoc, h22, one_div]
    have hcast : ((2 : ℂ) ^ m)⁻¹ * ((((2 : ℝ) ^ (-(m : ℝ) / 2) : ℝ) : ℂ) * (E : ℂ)) *
        (w ^ (p.1 + p.2) * (((√(2 ^ ((m : ℝ) / 2) / cliffordHermiteTransformConst m p.1 p.2) *
          Real.exp (-(‖y‖ ^ 2) / 2) * (√(2 ^ ((m : ℝ) / 2) / cliffordHermiteTransformConst m p.1 p.2) *
            Real.exp (-(‖x‖ ^ 2) / 2))) : ℝ) : ℂ)) =
        ((2 : ℂ) ^ m)⁻¹ * w ^ (p.1 + p.2) * ((((2 : ℝ) ^ (-(m : ℝ) / 2) * E *
          (√(2 ^ ((m : ℝ) / 2) / cliffordHermiteTransformConst m p.1 p.2) * Real.exp (-(‖y‖ ^ 2) / 2) *
            (√(2 ^ ((m : ℝ) / 2) / cliffordHermiteTransformConst m p.1 p.2) *
              Real.exp (-(‖x‖ ^ 2) / 2)))) : ℝ) : ℂ) := by
      push_cast; ring
    rw [hcast, key]
    push_cast; ring
  · rw [smul_smul]
    congr 1
    have hc := two_rpow_mul_mehlerConst (V := EuclideanSpace ℝ (Fin m)) hne
    rw [finrank_euclideanSpace_fin] at hc
    rw [complexMehlerKernel, ← hc]
    simp only [κ, E]
    rw [Complex.ofReal_exp]
    have h2m : ((2 : ℂ) ^ m)⁻¹ * (2 : ℂ) ^ m = 1 := inv_mul_cancel₀ (pow_ne_zero _ two_ne_zero)
    have hsplit : Complex.exp ((2 * (⟪x, y⟫ : ℂ) * w - ((‖x‖ ^ 2 + ‖y‖ ^ 2 : ℝ) : ℂ) * w ^ 2) / (1 - w ^ 2)) =
        Complex.exp ((2 * (⟪x, y⟫ : ℂ) * w - ((‖x‖ ^ 2 + ‖y‖ ^ 2 : ℝ) : ℂ) * w ^ 2) / (1 - w ^ 2) -
          ((‖x‖ ^ 2 + ‖y‖ ^ 2 : ℝ) : ℂ) / 2) * Complex.exp (((‖x‖ ^ 2 + ‖y‖ ^ 2) / 2 : ℝ) : ℂ) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [hsplit]
    linear_combination (-(((2 : ℝ) ^ (-(m : ℝ) / 2) : ℝ) : ℂ)) * mehlerConst (EuclideanSpace ℝ (Fin m)) w *
      Complex.exp ((2 * (⟪x, y⟫ : ℂ) * w - ((‖x‖ ^ 2 + ‖y‖ ^ 2 : ℝ) : ℂ) * w ^ 2) / (1 - w ^ 2) -
        ((‖x‖ ^ 2 + ‖y‖ ^ 2 : ℝ) : ℂ) / 2) * Complex.exp (((‖x‖ ^ 2 + ‖y‖ ^ 2) / 2 : ℝ) : ℂ) * h2m


/-- **Theorem 1 as an iterated series** `∑_ℓ ∑_k ∑ᵢ`, `|w| < 1`: the inner series over `k`
converge, and their sum over `ℓ` is the closed form. -/
theorem hasSum_hermitePsi_mehler_iterated (hm : 0 < m) {J : ℕ → Type*} [∀ k, Fintype (J k)]
    [∀ k, DecidableEq (J k)] {Q : ∀ k, J k → CliffordPolynomial m}
    (hQ : ∀ k, IsSphereOrthonormalBasis k (Q k)) {w : ℂ} (hw : ‖w‖ < 1)
    (x y : EuclideanSpace ℝ (Fin m)) :
    (∀ ℓ, Summable fun k => (w ^ (ℓ + k) / (cliffordHermiteTransformConst m ℓ k : ℂ)) •
        (((2 : ℂ) ^ m)⁻¹ • ∑ i, cliffordC m (hermitePsi ℓ (Q k i) y * cliffordConj (hermitePsi ℓ (Q k i) x)))) ∧
      HasSum (fun ℓ => ∑' k, (w ^ (ℓ + k) / (cliffordHermiteTransformConst m ℓ k : ℂ)) •
        (((2 : ℂ) ^ m)⁻¹ • ∑ i, cliffordC m (hermitePsi ℓ (Q k i) y * cliffordConj (hermitePsi ℓ (Q k i) x))))
      ((((((2 * Real.pi) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (1 - w ^ 2) ^ (-(1 / 2 : ℂ))) ^ m *
        Complex.exp ((2 * (⟪x, y⟫ : ℂ) * w - ((‖x‖ ^ 2 + ‖y‖ ^ 2 : ℝ) : ℂ) * w ^ 2) / (1 - w ^ 2))) •
          cliffordC m 1) := by
  have h := hasSum_hermitePsi_mehler hm hQ hw x y
  have hs : ∀ ℓ, Summable fun k => (w ^ (ℓ + k) / (cliffordHermiteTransformConst m ℓ k : ℂ)) •
      (((2 : ℂ) ^ m)⁻¹ • ∑ i, cliffordC m (hermitePsi ℓ (Q k i) y * cliffordConj (hermitePsi ℓ (Q k i) x))) :=
    fun ℓ => h.summable.prod_factor ℓ
  exact ⟨hs, h.prod_fiberwise fun ℓ => (hs ℓ).hasSum⟩


/-- **`𝓕^a_C` coincides with the tensorial `𝓕^{a,…,a}`** on `L¹ ∩ L²`, `e^{−2iα} ≠ 1`. -/
theorem cliffordFractionalFourier_ae_eq_tensor (hm : 0 < m) (α : ℝ)
    (hα : Complex.exp (-(Complex.I * α)) ^ 2 ≠ 1)
    {f : EuclideanSpace ℝ (Fin m) → CliffordCoordVec m} (hf1 : Integrable f) (hf2 : MemLp f 2) :
    (cliffordFractionalFourier hm α (hf2.toLp f) : EuclideanSpace ℝ (Fin m) → CliffordCoordVec m) =ᵐ[volume]
      tensorFractionalFourier (fun _ => α) f := by
  filter_upwards [cliffordFractionalFourier_ae_eq hm α hα hf1 hf2] with ξ h
  rw [h, tensorFractionalFourier_const]

/-- **The series form of `𝓕^a_C`**: `𝓕^a_C f = ∑_{ℓ,k} e^{−i(ℓ+k)α} P_{ℓ,k} f` in `L²`. -/
theorem hasSum_cliffordFractionalFourier (hm : 0 < m) (α : ℝ) (f : ComplexCliffordL2 m) :
    HasSum (fun p : ℕ × ℕ => Complex.exp (-(Complex.I * ((p.1 + p.2 : ℕ) : ℂ) * α)) •
      (cliffordHermitePiece m p).starProjection f) (cliffordFractionalFourier hm α f) := by
  have h := hasSum_hilbertSumMultiplier (cliffordHermitePiece_isHilbertSum hm)
    (c := fun i => Complex.exp (-(Complex.I * ((α * oscillatorEigen i : ℝ) : ℂ)))) (C := 1)
    (fun _ => (norm_cexp_neg_I_mul _).le) f
  refine h.congr_fun fun p => ?_
  congr 2; simp only [oscillatorEigen]; push_cast; ring

theorem starProjection_cliffordFractionalFourier (hm : 0 < m) (α : ℝ) (f : ComplexCliffordL2 m) (p : ℕ × ℕ) :
    (cliffordHermitePiece m p).starProjection (cliffordFractionalFourier hm α f) =
      Complex.exp (-(Complex.I * ((p.1 + p.2 : ℕ) : ℂ) * α)) • (cliffordHermitePiece m p).starProjection f := by
  exact starProjection_eq_of_hasSum (cliffordHermitePiece_isHilbertSum hm).OrthogonalFamily
    (fun _ => Submodule.smul_mem _ _ (Submodule.starProjection_apply_mem _ _))
    (hasSum_cliffordFractionalFourier hm α f) p

/-- **Theorem 1 at `w = e^{−iα}`, as an identity of kernels**: for `f, g ∈ L¹ ∩ L²(ℝᵐ; ℂ_m)` and
`e^{−2iα} ≠ 1`, `∑_{ℓ,k} e^{−i(ℓ+k)α} ⟪P_{ℓ,k} g, P_{ℓ,k} f⟫ = ∫ ⟪g(y), ∫ K_{e^{−iα}}(y, x) f(x) dx⟫ dy`. -/
theorem hasSum_cliffordFractionalFourier_inner (hm : 0 < m) (α : ℝ)
    (hα : Complex.exp (-(Complex.I * α)) ^ 2 ≠ 1)
    {f g : EuclideanSpace ℝ (Fin m) → CliffordCoordVec m} (hf1 : Integrable f) (hf2 : MemLp f 2)
    (hg2 : MemLp g 2) :
    HasSum (fun p : ℕ × ℕ => Complex.exp (-(Complex.I * ((p.1 + p.2 : ℕ) : ℂ) * α)) *
        inner ℂ ((cliffordHermitePiece m p).starProjection (hg2.toLp g))
          ((cliffordHermitePiece m p).starProjection (hf2.toLp f)))
      (∫ y, inner ℂ (g y) (complexMehlerTransform _ (Complex.exp (-(Complex.I * α))) f y)) := by
  have h := hasSum_inner_starProjection_of_isHilbertSum (cliffordHermitePiece_isHilbertSum hm)
    (hg2.toLp g) (cliffordFractionalFourier hm α (hf2.toLp f))
  have hlim : inner ℂ (hg2.toLp g) (cliffordFractionalFourier hm α (hf2.toLp f)) =
      ∫ y, inner ℂ (g y) (complexMehlerTransform _ (Complex.exp (-(Complex.I * α))) f y) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hg2.coeFn_toLp, cliffordFractionalFourier_ae_eq hm α hα hf1 hf2] with y h1 h2
    rw [h1, h2]
  have hterm : ∀ p : ℕ × ℕ, inner ℂ ((cliffordHermitePiece m p).starProjection (hg2.toLp g))
      ((cliffordHermitePiece m p).starProjection (cliffordFractionalFourier hm α (hf2.toLp f))) =
      Complex.exp (-(Complex.I * ((p.1 + p.2 : ℕ) : ℂ) * α)) *
        inner ℂ ((cliffordHermitePiece m p).starProjection (hg2.toLp g))
          ((cliffordHermitePiece m p).starProjection (hf2.toLp f)) := fun p =>
    (congrArg (inner ℂ ((cliffordHermitePiece m p).starProjection (hg2.toLp g)))
      (starProjection_cliffordFractionalFourier hm α (hf2.toLp f) p)).trans (inner_smul_right _ _ _)
  have h' := h.congr_fun fun p => (hterm p).symm
  exact (congrArg (HasSum fun p : ℕ × ℕ => Complex.exp (-(Complex.I * ((p.1 + p.2 : ℕ) : ℂ) * α)) *
    inner ℂ ((cliffordHermitePiece m p).starProjection (hg2.toLp g))
      ((cliffordHermitePiece m p).starProjection (hf2.toLp f))) hlim).mp h'

/-- The terms of the kernel identity in the orthonormal basis `e_{ℓ,k,i}`:
`⟪P_{ℓ,k} g, P_{ℓ,k} f⟫ = ∑ᵢ ⟪g, e_{ℓ,k,i}⟫ ⟪e_{ℓ,k,i}, f⟫`. -/
theorem inner_starProjection_cliffordHermitePiece (hm : 0 < m) {J : Type*} [Fintype J] [DecidableEq J]
    {k : ℕ} {Q : J → CliffordPolynomial m} (hQ : IsSphereOrthonormalBasis k Q) (ℓ : ℕ)
    (f g : ComplexCliffordL2 m) :
    inner ℂ ((cliffordHermitePiece m (ℓ, k)).starProjection g) ((cliffordHermitePiece m (ℓ, k)).starProjection f) =
      ∑ i, inner ℂ g (hermiteONBVec ℓ k (Q i)) * inner ℂ (hermiteONBVec ℓ k (Q i)) f := by
  have hon := orthonormal_hermiteONBVec hm hQ ℓ
  rw [starProjection_cliffordHermitePiece hm hQ ℓ g, starProjection_cliffordHermitePiece hm hQ ℓ f,
    hon.inner_sum]
  simp only [inner_conj_symm]

/-! ## The orthonormal bases of `L²(ℝᵐ; ℂ_m)` -/

theorem inv_sqrt_two_pos : (0 : ℝ) < (√2)⁻¹ := inv_pos.2 (Real.sqrt_pos.2 two_pos)

section HilbertBasis

variable (hm : 0 < m) {J : ℕ → Type*} [∀ k, Fintype (J k)] [∀ k, DecidableEq (J k)]
  {Q : ∀ k, J k → CliffordPolynomial m} (hQ : ∀ k, IsSphereOrthonormalBasis k (Q k))
include hm hQ

omit [∀ k, Fintype (J k)] in
theorem orthonormal_hermiteONBVec_sigma :
    Orthonormal ℂ fun σ : Σ p : ℕ × ℕ, J p.2 => hermiteONBVec σ.1.1 σ.1.2 (Q σ.1.2 σ.2) := by
  rw [orthonormal_iff_ite]
  rintro ⟨p, i⟩ ⟨q, j⟩
  by_cases hpq : p = q
  · subst hpq
    rw [inner_hermiteONBVec hm ((hQ p.2).1 i) ((hQ p.2).1 j), (hQ p.2).2.1]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  · have hmem : ∀ (p : ℕ × ℕ) (i : J p.2), hermiteONBVec p.1 p.2 (Q p.2 i) ∈ cliffordHermitePiece m p :=
      fun p i => Submodule.smul_mem _ _ (cliffordHermiteFunctionL2_mem_piece ((hQ p.2).1 i))
    have h := cliffordHermitePiece_orthogonalFamily (m := m) hpq ⟨_, hmem p i⟩ ⟨_, hmem q j⟩
    have hne : (⟨p, i⟩ : Σ p : ℕ × ℕ, J p.2) ≠ ⟨q, j⟩ := fun h => hpq (congrArg Sigma.fst h)
    simp only [hne, ↓reduceIte]
    exact h

/-- **The orthonormal basis** `{e_{ℓ,k,i} = 2^{m/4} γ_{ℓ,k}^{−1/2} H_{ℓ,m,k}(√2 x) Q_{k,i}(√2 x) e^{−|x|²/2}}`
of `L²(ℝᵐ; ℂ_m)`. -/
def hermiteONBHilbertBasis : HilbertBasis (Σ p : ℕ × ℕ, J p.2) ℂ (ComplexCliffordL2 m) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_hermiteONBVec_sigma hm hQ) (by
    rw [Submodule.eq_bot_iff]
    intro v hv
    have hP : ∀ p : ℕ × ℕ, (cliffordHermitePiece m p).starProjection v = 0 := fun p => by
      rw [starProjection_cliffordHermitePiece hm (hQ p.2) p.1]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hmem : hermiteONBVec p.1 p.2 (Q p.2 i) ∈ Submodule.span ℂ (Set.range
          fun σ : Σ p : ℕ × ℕ, J p.2 => hermiteONBVec σ.1.1 σ.1.2 (Q σ.1.2 σ.2)) :=
        Submodule.subset_span ⟨(⟨p, i⟩ : Σ p : ℕ × ℕ, J p.2), rfl⟩
      rw [Submodule.inner_right_of_mem_orthogonal hmem hv, zero_smul]
    have hs := hasSum_starProjection_of_isHilbertSum (cliffordHermitePiece_isHilbertSum hm) v
    simp only [hP] at hs
    exact hs.unique hasSum_zero)

theorem coe_hermiteONBHilbertBasis :
    ⇑(hermiteONBHilbertBasis hm hQ) = fun σ => hermiteONBVec σ.1.1 σ.1.2 (Q σ.1.2 σ.2) :=
  HilbertBasis.coe_mkOfOrthogonalEqBot _ _

/-- **[BDeKS07, Proposition 2]**: the unscaled family `{γ_{ℓ,k}^{−1/2} H_{ℓ,m,k}(x) Q_{k,i}(x) e^{−|x|²/4}}`,
the image of `hermiteONBHilbertBasis` under the unitary dilation `f ↦ 2^{−m/4} f(x/√2)`, is an
orthonormal basis of `L²(ℝᵐ; ℂ_m)`. -/
def unscaledHermiteHilbertBasis : HilbertBasis (Σ p : ℕ × ℕ, J p.2) ℂ (ComplexCliffordL2 m) :=
  HilbertBasis.mkOfOrthogonalEqBot
    ((hermiteONBHilbertBasis hm hQ).orthonormal.comp_linearIsometryEquiv
      (unitaryDilationL2 (EuclideanSpace ℝ (Fin m)) (CliffordCoordVec m) inv_sqrt_two_pos)) (by
    rw [Submodule.eq_bot_iff]
    intro v hv
    set D := unitaryDilationL2 (EuclideanSpace ℝ (Fin m)) (CliffordCoordVec m) inv_sqrt_two_pos
    have h0 : D.symm v ∈ (Submodule.span ℂ (Set.range (hermiteONBHilbertBasis hm hQ)))ᗮ := by
      rw [Submodule.mem_orthogonal']
      intro u hu
      induction hu using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨σ, rfl⟩ := hx
        have hmem : D (hermiteONBHilbertBasis hm hQ σ) ∈ Submodule.span ℂ (Set.range
            (⇑D ∘ ⇑(hermiteONBHilbertBasis hm hQ))) := Submodule.subset_span ⟨σ, rfl⟩
        have := Submodule.inner_right_of_mem_orthogonal hmem hv
        rw [← D.inner_map_map, D.apply_symm_apply, ← inner_conj_symm, this, map_zero]
      | zero => exact inner_zero_right _
      | add x y _ _ hx hy => rw [inner_add_right, hx, hy, add_zero]
      | smul c x _ hx => rw [inner_smul_right, hx, mul_zero]
    have hbot := Submodule.topologicalClosure_eq_top_iff.1 (hermiteONBHilbertBasis hm hQ).dense_span
    rw [hbot, Submodule.mem_bot] at h0
    rw [← D.apply_symm_apply v, h0, map_zero])

theorem coeFn_unscaledHermiteHilbertBasis (σ : Σ p : ℕ × ℕ, J p.2) :
    (unscaledHermiteHilbertBasis hm hQ σ : EuclideanSpace ℝ (Fin m) → CliffordCoordVec m) =ᵐ[volume]
      fun x => (((√(cliffordHermiteTransformConst m σ.1.1 σ.1.2))⁻¹ * Real.exp (-(‖x‖ ^ 2) / 4) : ℝ) : ℂ) •
        cliffordC m (cliffordPolynomialRealize m (cliffordHermite σ.1.1 (Q σ.1.2 σ.2)) fun j => x j) := by
  have hb : unscaledHermiteHilbertBasis hm hQ σ =
      unitaryDilationL2 (EuclideanSpace ℝ (Fin m)) (CliffordCoordVec m) inv_sqrt_two_pos
        (hermiteONBVec σ.1.1 σ.1.2 (Q σ.1.2 σ.2)) := by
    rw [unscaledHermiteHilbertBasis, HilbertBasis.coe_mkOfOrthogonalEqBot, Function.comp_apply,
      coe_hermiteONBHilbertBasis]
  rw [hb, hermiteONBVec, map_smul, cliffordHermiteFunctionL2_apply, unitaryDilationL2_toLp]
  filter_upwards [Lp.coeFn_smul (((√(2 ^ ((m : ℝ) / 2) / cliffordHermiteTransformConst m σ.1.1 σ.1.2) : ℝ) : ℂ))
      ((((((√2)⁻¹ : ℝ) ^ ((finrank ℝ (EuclideanSpace ℝ (Fin m)) : ℝ) / 2) : ℝ) : ℂ) •
        schwartzDilation (EuclideanSpace ℝ (Fin m)) (CliffordCoordVec m) (√2)⁻¹ inv_sqrt_two_pos.ne'
          (cliffordHermiteFunction m σ.1.1 (Q σ.1.2 σ.2))).toLp 2),
    SchwartzMap.coeFn_toLp ((((((√2)⁻¹ : ℝ) ^ ((finrank ℝ (EuclideanSpace ℝ (Fin m)) : ℝ) / 2) : ℝ) : ℂ) •
        schwartzDilation (EuclideanSpace ℝ (Fin m)) (CliffordCoordVec m) (√2)⁻¹ inv_sqrt_two_pos.ne'
          (cliffordHermiteFunction m σ.1.1 (Q σ.1.2 σ.2)))) 2 volume] with x h1 h2
  rw [h1, Pi.smul_apply, h2, smul_apply, schwartzDilation_apply, cliffordHermiteFunction_apply,
    smul_smul, ← Complex.coe_smul (Real.exp _), smul_smul]
  have hx : (fun j => √2 * ((√2)⁻¹ • x) j) = fun j => x j := by
    funext j; simp only [PiLp.smul_apply, smul_eq_mul]; field_simp
  rw [hx]
  congr 1
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt zero_le_two,
    finrank_euclideanSpace_fin]
  have hγ := cliffordHermiteTransformConst_pos hm σ.1.1 σ.1.2
  have hconst : √(2 ^ ((m : ℝ) / 2) / cliffordHermiteTransformConst m σ.1.1 σ.1.2) *
      ((√2)⁻¹ : ℝ) ^ ((m : ℝ) / 2) = (√(cliffordHermiteTransformConst m σ.1.1 σ.1.2))⁻¹ := by
    have e1 : ((√2)⁻¹ : ℝ) ^ ((m : ℝ) / 2) = (√(2 ^ ((m : ℝ) / 2)))⁻¹ := by
      rw [Real.inv_rpow (Real.sqrt_nonneg _), Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
        ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num), mul_comm]
    have ha : 0 < √(2 ^ ((m : ℝ) / 2)) := Real.sqrt_pos.2 (by positivity)
    have hg : 0 < √(cliffordHermiteTransformConst m σ.1.1 σ.1.2) := Real.sqrt_pos.2 hγ
    rw [e1, Real.sqrt_div' _ hγ.le]
    field_simp
  have he : Real.exp (-(2⁻¹ * ‖x‖ ^ 2) / 2) = Real.exp (-(‖x‖ ^ 2) / 4) := by congr 1; ring
  rw [he, ← hconst]
  push_cast; ring

end HilbertBasis

/-- **The orthogonality relation with the source's constant**: for `P ∈ M_{k₁}`, `Q ∈ M_{k₂}`,
`∫ e^{−|x|²/2} (H_{ℓ,m,k₁} P)‾ H_{t,m,k₂} Q dx = δ_{ℓt} δ_{k₁k₂} (γ_{ℓ,k₁}/A_m) ∫_{S^{m−1}} P̄ Q dσ`. -/
theorem hermiteInner_cliffordHermite_eq_transformConst (hm : 0 < m) {k₁ k₂ : ℕ} {P Q : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k₁) (hPm : PolynomialMonogenic P)
    (hQ : Q ∈ homogeneousCliffordSubmodule m k₂) (hQm : PolynomialMonogenic Q) (ℓ t : ℕ) :
    hermiteInner (cliffordHermite ℓ P) (cliffordHermite t Q) =
      if ℓ = t ∧ k₁ = k₂ then
        (cliffordHermiteTransformConst m ℓ k₁ / (sphereMeasure m).real Set.univ) •
          sphereInner (sphereRestrict m P) (sphereRestrict m Q)
      else 0 := by
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    rw [hermiteInner_cliffordHermite_eq_smul_sphereInner hm hP hQ hQm, cliffordHermiteTransformConst_eq,
      mul_div_cancel_right₀ _ (sphereMeasure_real_univ_pos hm).ne', cliffordHermiteGamma]
  · exact hermiteInner_cliffordHermite_eq_zero hP hPm hQ hQm (not_and_or.1 h)

/-- **The normalized functions are eigenfunctions of the Fourier transform**:
`𝓕 φ_{ℓ,k,j} = e^{−i(ℓ+k)π/2} φ_{ℓ,k,j}` in `L²`. -/
theorem unitaryFourierL2_hermiteONBVec (hm : 0 < m) {ℓ k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) :
    unitaryFourierL2 _ _ (hermiteONBVec ℓ k P) =
      Complex.exp (-(Complex.I * ((Real.pi / 2 * (ℓ + k : ℕ) : ℝ) : ℂ))) • hermiteONBVec ℓ k P := by
  rw [hermiteONBVec, map_smul, unitaryFourierL2_cliffordHermiteFunctionL2 hm hP, smul_comm,
    cexp_neg_I_pi_div_two_mul_nat]

end CliffordAnalysis
