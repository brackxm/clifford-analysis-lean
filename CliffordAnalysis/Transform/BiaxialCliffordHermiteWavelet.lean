/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Transform.BiaxialCliffordHermite
public import CliffordAnalysis.Transform.LiftedCliffordHermiteWavelet
public import CliffordAnalysis.Harmonic.Polyaxial.SeparatelyMonogenicProductBasis

/-!
# The bi-axial Clifford–Hermite wavelets

[BDeSS03c, §§3.2–3.3, 4.2–4.3]: for `M ∈ M⁺_{(k,l)}` on `ℝ^{p+q}` (the paper's `P_k(x) P_l(y)`), the
**generalized bi-axial Clifford–Hermite wavelets**

`ψ_{n,a,b,k,l} = (−1)ⁿ ∂ⁿ (e^{−a|x|²/2} e^{−b|y|²/2} M) = e^{−a|x|²/2} e^{−b|y|²/2} H_{n,a,b,k,l} M`

in `𝓢(ℝ^{p+q}; ℂ_{p+q})` (`biaxialWaveletSchwartz`), built from the dilated Gaussian
`z ↦ e^{−|Λz|²/2} M(Λz)`, `Λ = diag(√a, …, √b, …)`.  Their Fourier transform is
`ψ̂(u) = (2π)^{(p+q)/2} (−i)^{n+k+l} a^{−p/2−k} b^{−q/2−l} e^{−|u_x|²/(2a)} e^{−|u_y|²/(2b)} uⁿ M(u)`
(`cliffordHat_biaxialWaveletSchwartz`), from the change of variables `cliffordHat_comp_diagScale` and the Fourier
transform of `e^{−|x|²/2} M`; zero momentum, the vanishing moments, the mother wavelet conditions and the CWT with
rotations of [BS01] follow.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory SchwartzMap Polynomial
open scoped RealInnerProductSpace ContDiff

namespace CliffordAnalysis

open ClassicalAnalysis

/-! ## Diagonal changes of variables -/

section DiagScale

variable {n : ℕ}

/-- The diagonal scaling `x ↦ (cᵢ xᵢ)` of `ℝⁿ`, as a linear equivalence for `cᵢ ≠ 0`. -/
def diagScaleEquiv (c : Fin n → ℝ) (hc : ∀ i, c i ≠ 0) : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) :=
  LinearEquiv.piCongrRight fun i => LinearEquiv.smulOfNeZero ℝ ℝ (c i) (hc i)

theorem diagScaleEquiv_apply (c : Fin n → ℝ) (hc : ∀ i, c i ≠ 0) (x : Fin n → ℝ) :
    diagScaleEquiv c hc x = fun i => c i * x i := by
  funext i
  simp [diagScaleEquiv, smul_eq_mul]

theorem det_diagScaleEquiv (c : Fin n → ℝ) (hc : ∀ i, c i ≠ 0) :
    LinearMap.det (diagScaleEquiv c hc : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) = ∏ i, c i := by
  rw [← LinearMap.det_toMatrix', show LinearMap.toMatrix' (diagScaleEquiv c hc : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) =
    Matrix.diagonal c from ?_, Matrix.det_diagonal]
  ext i j
  rw [LinearMap.toMatrix'_apply, LinearEquiv.coe_coe, diagScaleEquiv_apply, Matrix.diagonal_apply]
  by_cases h : i = j
  · subst h; simp
  · simp [h]

/-- **The change of variables** `∫ g(c x) dx = |∏ cᵢ|⁻¹ ∫ g` on `ℝⁿ`. -/
theorem integral_comp_diagScale {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (c : Fin n → ℝ)
    (hc : ∀ i, c i ≠ 0) (g : (Fin n → ℝ) → F) :
    ∫ x : Fin n → ℝ, g (fun i => c i * x i) = |∏ i, c i|⁻¹ • ∫ x, g x := by
  set L := diagScaleEquiv c hc
  have hdet : LinearMap.det (L : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) ≠ 0 := by
    rw [det_diagScaleEquiv]; exact Finset.prod_ne_zero_iff.2 fun i _ => hc i
  have hmap := Measure.map_linearMap_addHaar_eq_smul_addHaar (μ := (volume : Measure (Fin n → ℝ))) hdet
  have hemb : MeasurableEmbedding (L : (Fin n → ℝ) → (Fin n → ℝ)) :=
    (L.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding)
  have h1 := hemb.integral_map (μ := volume) g
  rw [LinearEquiv.coe_coe] at hmap
  rw [hmap, integral_smul_measure, det_diagScaleEquiv] at h1
  rw [show (fun x : Fin n → ℝ => g (fun i => c i * x i)) = fun x => g (L x) from
    funext fun x => by rw [diagScaleEquiv_apply], ← h1, ENNReal.toReal_ofReal (abs_nonneg _), abs_inv]

variable (n) in
/-- The diagonal scaling of `EuclideanSpace ℝ (Fin n)`, `cᵢ ≠ 0`. -/
def diagScaleCLE (c : Fin n → ℝ) (hc : ∀ i, c i ≠ 0) : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
  ((WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).trans
    ((diagScaleEquiv c hc).trans (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm)).toContinuousLinearEquiv

theorem diagScaleCLE_apply (c : Fin n → ℝ) (hc : ∀ i, c i ≠ 0) (z : EuclideanSpace ℝ (Fin n)) :
    diagScaleCLE n c hc z = WithLp.toLp 2 (fun i => c i * z i) := by
  simp [diagScaleCLE, diagScaleEquiv_apply]

theorem ofLp_diagScaleCLE (c : Fin n → ℝ) (hc : ∀ i, c i ≠ 0) (z : EuclideanSpace ℝ (Fin n)) :
    WithLp.ofLp (diagScaleCLE n c hc z) = fun i => c i * z i := by
  rw [diagScaleCLE_apply]

theorem norm_sq_diagScaleCLE (c : Fin n → ℝ) (hc : ∀ i, c i ≠ 0) (z : EuclideanSpace ℝ (Fin n)) :
    ‖diagScaleCLE n c hc z‖ ^ 2 = diagQuad (fun i => c i ^ 2) (WithLp.ofLp z) := by
  rw [EuclideanSpace.norm_sq_eq, diagQuad]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [diagScaleCLE_apply, Real.norm_eq_abs, sq_abs]
  ring

/-- **The Fourier transform under a diagonal change of variables**:
`(f ∘ Λ)^(u) = (∏ cᵢ)⁻¹ f̂(Λ⁻¹u)`, `Λ = diag(cᵢ)`, `cᵢ > 0`. -/
theorem cliffordHat_comp_diagScale (c : Fin n → ℝ) (hc : ∀ i, 0 < c i)
    (f : EuclideanSpace ℝ (Fin n) → CliffordCoordVec n) (u : EuclideanSpace ℝ (Fin n)) :
    cliffordHat (fun z => f (WithLp.toLp 2 (fun i => c i * z i))) u =
      (∏ i, c i)⁻¹ • cliffordHat f (WithLp.toLp 2 (fun i => (c i)⁻¹ * u i)) := by
  have hc0 : ∀ i, c i ≠ 0 := fun i => (hc i).ne'
  have hprod : 0 < ∏ i, c i := Finset.prod_pos fun i _ => hc i
  set h : (Fin n → ℝ) → CliffordCoordVec n := fun y =>
    Complex.exp (-(Complex.I * ⟪WithLp.toLp 2 (fun i => (c i)⁻¹ * y i), u⟫)) • f (WithLp.toLp 2 y)
  have hL : ∀ z : EuclideanSpace ℝ (Fin n), Complex.exp (-(Complex.I * ⟪z, u⟫)) •
      f (WithLp.toLp 2 (fun i => c i * z i)) = h (fun i => c i * WithLp.ofLp z i) := by
    intro z
    have hz : (WithLp.toLp 2 (fun i => (c i)⁻¹ * (c i * WithLp.ofLp z i)) : EuclideanSpace ℝ (Fin n)) = z := by
      ext i; simp [inv_mul_cancel_left₀ (hc0 i)]
    simp only [h, hz]
  have hR : ∀ y : Fin n → ℝ, h y = Complex.exp (-(Complex.I * ⟪WithLp.toLp 2 y,
      WithLp.toLp 2 (fun i => (c i)⁻¹ * u i)⟫)) • f (WithLp.toLp 2 y) := by
    intro y
    simp only [h]
    congr 4
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  have hE : ∀ G : (Fin n → ℝ) → CliffordCoordVec n, ∫ z : EuclideanSpace ℝ (Fin n), G (WithLp.ofLp z) = ∫ y, G y :=
    fun G => (PiLp.volume_preserving_ofLp (Fin n)).integral_comp
      (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm.measurableEmbedding G
  rw [cliffordHat, cliffordHat]
  simp_rw [hL]
  rw [hE (fun y => h (fun i => c i * y i)), integral_comp_diagScale c hc0 h, abs_of_pos hprod, ← hE h]
  simp_rw [hR]

end DiagScale

/-! ## Smoothness and Fourier transform of `γ_w P` -/

section Weighted

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv n

theorem cliffordSmooth_diagGaussian_smul_realize (w : Fin n → ℝ) (F : CliffordPolynomial n) :
    CliffordSmooth (fun y => diagGaussian w y • cliffordPolynomialRealize n F y) := by
  have he : cliffordCoordinates (fun y => diagGaussian w y • cliffordPolynomialRealize n F y) =
      fun y => diagGaussian w y • cliffordCoordinates (cliffordPolynomialRealize n F) y := by
    funext y
    simp [cliffordCoordinates]
  rw [cliffordSmooth_iff, he]
  exact (contDiff_diagGaussian w).smul (cliffordPolynomialRealize_smooth F)

/-- The Schwartz Dirac operator is `diracC` pointwise. -/
theorem schwartzDirac_eq_diracC (Φ : CliffordSchwartz n) :
    ⇑((schwartzDiracWeyl n).dirac Φ) = diracC n Φ := by
  funext x
  rw [CliffordAnalysis.schwartzDirac_apply, diracC]
  rfl

/-- `∂ (γ_w R) = −γ_w (W_w − ∂) R` in `ℂ_n`. -/
theorem diracC_cliffordCFun_diagGaussian_smul (w : Fin n → ℝ) (R : CliffordPolynomial n) :
    diracC n (cliffordCFun fun y => diagGaussian w y • cliffordPolynomialRealize n R y) =
      -cliffordCFun fun y => diagGaussian w y • cliffordPolynomialRealize n (diagHermiteStep w R) y := by
  rw [diracC_cliffordCFun (cliffordSmooth_diagGaussian_smul_realize w R), smoothDirac_diagGaussian_smul_realize]
  funext x
  simp only [cliffordCFun_apply, Pi.neg_apply, diagHermiteStep_apply, ← map_neg, ← smul_neg]
  congr 2
  rw [← Pi.neg_apply, ← map_neg, neg_sub]

end Weighted

/-! ## The bi-axial wavelets -/

section Wavelet

variable {p q : ℕ}

local notation "Eₚ" => EuclideanSpace ℝ (Fin (p + q))
local notation "𝔚" => schwartzDiracWeyl (p + q)
local notation "ιₚ" => CliffordAlgebra.ι (euclideanQuadraticForm (p + q))

/-- The diagonal scale `√wᵢ` of the bi-axial weights (`1` where a weight is not positive). -/
def biaxialScale (p q : ℕ) (a b : ℝ) : Fin (p + q) → ℝ :=
  fun i => if 0 < biaxialWeights p q a b i then √(biaxialWeights p q a b i) else 1

theorem biaxialScale_ne_zero (a b : ℝ) (i : Fin (p + q)) : biaxialScale p q a b i ≠ 0 := by
  unfold biaxialScale
  split_ifs with h
  · exact (Real.sqrt_pos.2 h).ne'
  · exact one_ne_zero

variable {a b : ℝ}

theorem biaxialScale_eq (ha : 0 < a) (hb : 0 < b) (i : Fin (p + q)) :
    biaxialScale p q a b i = if i ∈ firstBlock p q then √a else √b := by
  simp only [biaxialScale, biaxialWeights_pos ha hb i, ↓reduceIte]
  rw [biaxialWeights, apply_ite Real.sqrt]

theorem biaxialScale_pos (ha : 0 < a) (hb : 0 < b) (i : Fin (p + q)) : 0 < biaxialScale p q a b i := by
  rw [biaxialScale_eq ha hb]; split_ifs <;> positivity

theorem biaxialScale_sq (ha : 0 < a) (hb : 0 < b) (i : Fin (p + q)) :
    biaxialScale p q a b i ^ 2 = biaxialWeights p q a b i := by
  rw [biaxialScale_eq ha hb, biaxialWeights]
  split_ifs <;> exact Real.sq_sqrt (by positivity)

theorem prod_biaxialScale (ha : 0 < a) (hb : 0 < b) : ∏ i, biaxialScale p q a b i = √a ^ p * √b ^ q := by
  have h1 : ∏ i ∈ firstBlock p q, biaxialScale p q a b i = √a ^ p := by
    rw [Finset.prod_congr rfl (g := fun _ => √a) fun i hi => by
      simp only [biaxialScale_eq ha hb, hi, ↓reduceIte], Finset.prod_const, card_firstBlock]
  have h2 : ∏ i ∈ secondBlock p q, biaxialScale p q a b i = √b ^ q := by
    rw [Finset.prod_congr rfl (g := fun _ => √b) fun i hi => by
      have hni : i ∉ firstBlock p q := fun h => Finset.disjoint_left.1 firstBlock_disjoint_secondBlock h hi
      simp only [biaxialScale_eq ha hb, hni, ↓reduceIte], Finset.prod_const, card_secondBlock]
  rw [← firstBlock_union_secondBlock, Finset.prod_union firstBlock_disjoint_secondBlock, h1, h2]

/-- Scaling the two blocks by `t` and `r`. -/
theorem fun_ite_mul_eq_blockScale (t r : ℝ) (x : EuclideanPoint (p + q)) :
    (fun i => (if i ∈ firstBlock p q then t else r) * x i) =
      blockScale (firstBlock p q) t (blockScale (secondBlock p q) r x) := by
  funext i
  simp only [blockScale]
  by_cases h : i ∈ firstBlock p q
  · have h2 : i ∉ secondBlock p q := fun h2 => Finset.disjoint_left.1 firstBlock_disjoint_secondBlock h h2
    simp [h, h2]
  · have h2 : i ∈ secondBlock p q := by
      have := Finset.mem_univ i
      rw [← firstBlock_union_secondBlock, Finset.mem_union] at this
      exact this.resolve_left h
    simp [h, h2]

variable {k l : ℕ} {M : CliffordPolynomial (p + q)}

/-- `M(t x, r y) = tᵏ rˡ M(x, y)` for `M ∈ M⁺_{(k,l)}`. -/
theorem cliffordPolynomialRealize_ite_mul (hM : M ∈ separatelyMonogenicSubmodule (firstBlock p q) (secondBlock p q) k l)
    (t r : ℝ) (x : EuclideanPoint (p + q)) :
    cliffordPolynomialRealize (p + q) M (fun i => (if i ∈ firstBlock p q then t else r) * x i) =
      (t ^ k * r ^ l) • cliffordPolynomialRealize (p + q) M x := by
  obtain ⟨-, -, hES, hET⟩ := mem_separatelyMonogenicSubmodule.1 hM
  rw [fun_ite_mul_eq_blockScale, cliffordPolynomialRealize_blockScale_of_blockEuler _ hES,
    cliffordPolynomialRealize_blockScale_of_blockEuler _ hET, smul_smul, mul_comm]

theorem mem_homogeneousMonogenic_of_mem_separately
    (hM : M ∈ separatelyMonogenicSubmodule (firstBlock p q) (secondBlock p q) k l) :
    M ∈ homogeneousCliffordSubmodule (p + q) (k + l) ∧ PolynomialMonogenic M :=
  (mem_homogeneousMonogenicSubmodule M).1
    (separatelyMonogenicSubmodule_le firstBlock_disjoint_secondBlock firstBlock_union_secondBlock k l hM)

variable (p q a b k l) in
/-- **The dilated Gaussian** `z ↦ e^{−a|x|²/2} e^{−b|y|²/2} M(z)` in `𝓢(ℝ^{p+q}; ℂ_{p+q})`, built as
`(√aᵏ √bˡ)⁻¹ (e^{−|·|²/2} M)(Λz)`, `Λ = diag(√a, …, √b, …)`. -/
def biaxialGaussianSchwartz (M : CliffordPolynomial (p + q)) : CliffordSchwartz (p + q) :=
  ((((√a ^ k * √b ^ l)⁻¹ : ℝ)) : ℂ) • compCLMOfContinuousLinearEquiv ℝ
    (diagScaleCLE (p + q) (biaxialScale p q a b) (biaxialScale_ne_zero a b))
    (gaussPoly (p + q) (((√2 ^ (k + l))⁻¹ : ℝ) • M))

theorem biaxialGaussianSchwartz_apply (ha : 0 < a) (hb : 0 < b)
    (hM : M ∈ separatelyMonogenicSubmodule (firstBlock p q) (secondBlock p q) k l) (z : Eₚ) :
    biaxialGaussianSchwartz p q a b k l M z =
      cliffordC (p + q) (diagGaussian (biaxialWeights p q a b) (WithLp.ofLp z) •
        cliffordPolynomialRealize (p + q) M (WithLp.ofLp z)) := by
  obtain ⟨hMh, -⟩ := mem_homogeneousMonogenic_of_mem_separately hM
  have hs2 : (√2 : ℝ) ≠ 0 := (Real.sqrt_pos.2 two_pos).ne'
  have hsa : (√a : ℝ) ≠ 0 := (Real.sqrt_pos.2 ha).ne'
  have hsb : (√b : ℝ) ≠ 0 := (Real.sqrt_pos.2 hb).ne'
  rw [biaxialGaussianSchwartz, smul_apply, compCLMOfContinuousLinearEquiv_apply, Function.comp_apply, gaussPoly_apply,
    norm_sq_diagScaleCLE, map_smul, Pi.smul_apply,
    show (fun j => √2 * (diagScaleCLE (p + q) (biaxialScale p q a b) (biaxialScale_ne_zero a b) z) j) =
      (√2 : ℝ) • fun j => (if j ∈ firstBlock p q then √a else √b) * WithLp.ofLp z j from by
        funext j; simp [diagScaleCLE_apply, biaxialScale_eq ha hb], cliffordPolynomialRealize_smul_of_mem_homogeneous hMh,
    cliffordPolynomialRealize_ite_mul hM, smul_smul, smul_smul]
  have hq : diagQuad (fun i => biaxialScale p q a b i ^ 2) (WithLp.ofLp z) =
      diagQuad (biaxialWeights p q a b) (WithLp.ofLp z) := by
    simp only [diagQuad, biaxialScale_sq ha hb]
  rw [hq, diagGaussian, inv_mul_cancel₀ (pow_ne_zero _ hs2), one_mul, map_smul, map_smul, Complex.coe_smul,
    smul_comm (√a ^ k * √b ^ l)⁻¹ (Real.exp _), smul_smul (√a ^ k * √b ^ l)⁻¹,
    inv_mul_cancel₀ (mul_ne_zero (pow_ne_zero k hsa) (pow_ne_zero l hsb)), one_smul]

theorem biaxialGaussianSchwartz_eq_cliffordCFun (ha : 0 < a) (hb : 0 < b)
    (hM : M ∈ separatelyMonogenicSubmodule (firstBlock p q) (secondBlock p q) k l) :
    ⇑(biaxialGaussianSchwartz p q a b k l M) =
      cliffordCFun fun y => diagGaussian (biaxialWeights p q a b) y • cliffordPolynomialRealize (p + q) M y :=
  funext fun z => biaxialGaussianSchwartz_apply ha hb hM z

variable (p q a b k l) in
/-- **The generalized bi-axial Clifford–Hermite wavelet** `ψ_{n,a,b,k,l} = (−1)ⁿ ∂ⁿ(e^{−a|x|²/2} e^{−b|y|²/2} M)`
[BDeSS03c, §§3.2, 4.2] in `𝓢(ℝ^{p+q}; ℂ_{p+q})`; `M = 1`, `k = l = 0` gives `ψ_{n,a,b}`. -/
def biaxialWaveletSchwartz (M : CliffordPolynomial (p + q)) (n : ℕ) : CliffordSchwartz (p + q) :=
  ((-1 : ℂ) ^ n) • (((𝔚).dirac ^ n) (biaxialGaussianSchwartz p q a b k l M))

/-- **`ψ_{n,a,b,k,l}(z) = e^{−a|x|²/2} e^{−b|y|²/2} (A^n M)(z)`**, `A` the bi-axial creation operator. -/
theorem biaxialWaveletSchwartz_apply_creation (ha : 0 < a) (hb : 0 < b)
    (hM : M ∈ separatelyMonogenicSubmodule (firstBlock p q) (secondBlock p q) k l) (n : ℕ) (z : Eₚ) :
    biaxialWaveletSchwartz p q a b k l M n z = cliffordC (p + q) (diagGaussian (biaxialWeights p q a b) (WithLp.ofLp z) •
      cliffordPolynomialRealize (p + q) ((biaxialCreation (firstBlock p q) (secondBlock p q) a b ^ n) M)
        (WithLp.ofLp z)) := by
  have hstep := diagHermiteStep_eq_biaxialCreation (w := biaxialWeights p q a b) firstBlock_disjoint_secondBlock
    firstBlock_union_secondBlock (fun i hi => biaxialWeights_of_mem_first hi) (fun i hi => biaxialWeights_of_mem_second hi)
  have key : ∀ n : ℕ, ⇑(((𝔚).dirac ^ n) (biaxialGaussianSchwartz p q a b k l M)) =
      cliffordCFun fun y => diagGaussian (biaxialWeights p q a b) y •
        cliffordPolynomialRealize (p + q) (((-1 : ℝ) ^ n) • (diagHermiteStep (biaxialWeights p q a b) ^ n) M) y := by
    intro n
    induction n with
    | zero => simp [biaxialGaussianSchwartz_eq_cliffordCFun ha hb hM]
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, schwartzDirac_eq_diracC, ih, diracC_cliffordCFun_diagGaussian_smul]
      funext x
      simp only [Pi.neg_apply, cliffordCFun_apply, ← map_neg, ← smul_neg]
      congr 2
      rw [← Pi.neg_apply, ← map_neg, map_smul, pow_succ' (-1 : ℝ) n, pow_succ' (diagHermiteStep _) n,
        mul_apply_eq_comp]
      simp only [map_neg, map_smul, Pi.neg_apply, Pi.smul_apply, neg_one_mul, neg_smul]
  rw [biaxialWaveletSchwartz, smul_apply, key, cliffordCFun_apply, hstep]
  simp only [map_smul, Pi.smul_apply]
  set Y := cliffordC (p + q) (cliffordPolynomialRealize (p + q) ((biaxialCreation (firstBlock p q) (secondBlock p q) a b ^ n)
    M) (WithLp.ofLp z))
  rw [← Complex.coe_smul ((-1 : ℝ) ^ n) Y, smul_comm ((-1 : ℂ) ^ n), smul_smul]
  push_cast
  rw [← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]

end Wavelet

/-! ## The Fourier transform -/

section Fourier

variable {p q : ℕ} {a b : ℝ} {k l : ℕ} {M : CliffordPolynomial (p + q)}

local notation "Eₚ" => EuclideanSpace ℝ (Fin (p + q))
local notation "𝔚" => schwartzDiracWeyl (p + q)
local notation "ιₚ" => CliffordAlgebra.ι (euclideanQuadraticForm (p + q))

theorem cliffordHat_const_smul {m : ℕ} (c : ℂ) (f : EuclideanSpace ℝ (Fin m) → CliffordCoordVec m)
    (u : EuclideanSpace ℝ (Fin m)) : cliffordHat (fun z => c • f z) u = c • cliffordHat f u := by
  rw [cliffordHat, cliffordHat, ← integral_smul]
  congr 1
  funext x
  rw [smul_comm]

theorem biaxialScale_inv_eq (ha : 0 < a) (hb : 0 < b) (i : Fin (p + q)) :
    (biaxialScale p q a b i)⁻¹ = if i ∈ firstBlock p q then (√a)⁻¹ else (√b)⁻¹ := by
  rw [biaxialScale_eq ha hb, apply_ite (fun t : ℝ => t⁻¹)]

theorem biaxialScale_inv_sq (ha : 0 < a) (hb : 0 < b) (i : Fin (p + q)) :
    (biaxialScale p q a b i)⁻¹ ^ 2 = biaxialWeights p q a⁻¹ b⁻¹ i := by
  rw [inv_pow, biaxialScale_sq ha hb, biaxialWeights, biaxialWeights, apply_ite (fun t : ℝ => t⁻¹)]

/-- **The Fourier transform of the dilated Gaussian**:
`(γ_{a,b} M)^(u) = (2π)^{(p+q)/2} (−i)^{k+l} (√a^{p+2k} √b^{q+2l})⁻¹ e^{−|u_x|²/(2a)} e^{−|u_y|²/(2b)} M(u)`. -/
theorem cliffordHat_biaxialGaussianSchwartz (hm : 0 < p + q) (ha : 0 < a) (hb : 0 < b)
    (hM : M ∈ separatelyMonogenicSubmodule (firstBlock p q) (secondBlock p q) k l) (u : Eₚ) :
    cliffordHat (biaxialGaussianSchwartz p q a b k l M) u =
      ((((2 * Real.pi) ^ (((p + q : ℕ) : ℝ) / 2) * (√a ^ (p + 2 * k) * √b ^ (q + 2 * l))⁻¹ *
        diagGaussian (biaxialWeights p q a⁻¹ b⁻¹) (WithLp.ofLp u) : ℝ) : ℂ) * (-Complex.I) ^ (k + l)) •
        cliffordC (p + q) (cliffordPolynomialRealize (p + q) M (WithLp.ofLp u)) := by
  obtain ⟨hMh, hMm⟩ := mem_homogeneousMonogenic_of_mem_separately hM
  have hs2 : (√2 : ℝ) ≠ 0 := (Real.sqrt_pos.2 two_pos).ne'
  have hsa : (√a : ℝ) ≠ 0 := (Real.sqrt_pos.2 ha).ne'
  have hsb : (√b : ℝ) ≠ 0 := (Real.sqrt_pos.2 hb).ne'
  set c := biaxialScale p q a b
  set M' : CliffordPolynomial (p + q) := ((√2 ^ (k + l))⁻¹ : ℝ) • M with hM'
  have hM'h : M' ∈ homogeneousCliffordSubmodule (p + q) (k + l) := Submodule.smul_of_tower_mem _ _ hMh
  have hM'm : PolynomialMonogenic M' := by
    rw [PolynomialMonogenic, hM', ← polynomialDiracLinearMap_apply, map_smul, polynomialDiracLinearMap_apply,
      show polynomialDirac M = 0 from hMm, smul_zero]
  set G := gaussPoly (p + q) M'
  have hG : unitaryFourier _ _ G = (-Complex.I) ^ (k + l) • G := by
    have h := unitaryFourier_cliffordHermiteFunction_zero hM'h hM'm hm
    simpa [cliffordHermiteFunction, cliffordHermite_zero] using h
  have hfun : ⇑(biaxialGaussianSchwartz p q a b k l M) =
      fun z => ((((√a ^ k * √b ^ l)⁻¹ : ℝ)) : ℂ) • G (WithLp.toLp 2 (fun i => c i * z i)) := by
    funext z
    rw [biaxialGaussianSchwartz, smul_apply, compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
      diagScaleCLE_apply]
  rw [hfun, cliffordHat_const_smul, cliffordHat_comp_diagScale c (biaxialScale_pos ha hb), cliffordHat_eq_unitaryFourier,
    hG, smul_apply, gaussPoly_apply, prod_biaxialScale ha hb]
  have hv : (fun j => √2 * (WithLp.toLp 2 (fun i => (c i)⁻¹ * u i) : Eₚ) j) =
      (√2 : ℝ) • fun i => (if i ∈ firstBlock p q then (√a)⁻¹ else (√b)⁻¹) * WithLp.ofLp u i := by
    funext j; simp [biaxialScale_inv_eq ha hb, c]
  have hn : ‖(WithLp.toLp 2 (fun i => (c i)⁻¹ * u i) : Eₚ)‖ ^ 2 =
      diagQuad (biaxialWeights p q a⁻¹ b⁻¹) (WithLp.ofLp u) := by
    rw [EuclideanSpace.norm_sq_eq, diagQuad]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.norm_eq_abs, sq_abs, ← biaxialScale_inv_sq ha hb]
    simp only [c]
    ring
  rw [hv, hn, hM', map_smul, Pi.smul_apply, cliffordPolynomialRealize_smul_of_mem_homogeneous hMh,
    cliffordPolynomialRealize_ite_mul hM, ← diagGaussian]
  simp only [map_smul]
  simp only [← Complex.coe_smul, smul_smul]
  congr 1
  simp only [inv_pow]
  push_cast
  field_simp
  ring

/-- `ψ̂_n(u) = (−i)ⁿ uⁿ (γ_{a,b} M)^(u)`. -/
theorem cliffordHat_biaxialWaveletSchwartz_eq (M : CliffordPolynomial (p + q)) (n : ℕ) (u : Eₚ) :
    cliffordHat (biaxialWaveletSchwartz p q a b k l M n) u =
      ((-Complex.I) ^ n) • cliffordMulC (ιₚ (WithLp.ofLp u) ^ n) (cliffordHat (biaxialGaussianSchwartz p q a b k l M) u) := by
  rw [cliffordHat_eq_unitaryFourier, cliffordHat_eq_unitaryFourier, biaxialWaveletSchwartz, map_smul,
    unitaryFourier_dirac_pow, smul_apply, smul_apply, pos_pow_apply, ← Complex.coe_smul, ← Complex.coe_smul,
    map_smul (cliffordMulC _)]
  simp only [smul_smul]
  congr 1
  rw [neg_pow]
  ring

/-- **The Fourier transform of the generalized bi-axial Clifford–Hermite wavelets** [BDeSS03c, pp. 8, 14]:
`ψ̂_{n,a,b,k,l}(u) = (2π)^{(p+q)/2} (−i)^{n+k+l} (√a^{p+2k} √b^{q+2l})⁻¹ e^{−|u_x|²/(2a)} e^{−|u_y|²/(2b)} uⁿ M(u)`. -/
theorem cliffordHat_biaxialWaveletSchwartz (hm : 0 < p + q) (ha : 0 < a) (hb : 0 < b)
    (hM : M ∈ separatelyMonogenicSubmodule (firstBlock p q) (secondBlock p q) k l) (n : ℕ) (u : Eₚ) :
    cliffordHat (biaxialWaveletSchwartz p q a b k l M n) u =
      ((((2 * Real.pi) ^ (((p + q : ℕ) : ℝ) / 2) * (√a ^ (p + 2 * k) * √b ^ (q + 2 * l))⁻¹ *
        diagGaussian (biaxialWeights p q a⁻¹ b⁻¹) (WithLp.ofLp u) : ℝ) : ℂ) * (-Complex.I) ^ (n + k + l)) •
        cliffordC (p + q) (ιₚ (WithLp.ofLp u) ^ n * cliffordPolynomialRealize (p + q) M (WithLp.ofLp u)) := by
  rw [cliffordHat_biaxialWaveletSchwartz_eq, cliffordHat_biaxialGaussianSchwartz hm ha hb hM,
    map_smul (cliffordMulC _), cliffordMulC_cliffordC, smul_smul]
  congr 1
  rw [add_assoc, pow_add]
  ring

end Fourier

/-! ## Rodrigues formula, CK extension, moments and the mother wavelet conditions -/

section Properties

variable {p q : ℕ} {a b : ℝ} {k l : ℕ} {M : CliffordPolynomial (p + q)}

local notation "Eₚ" => EuclideanSpace ℝ (Fin (p + q))
local notation "𝔚" => schwartzDiracWeyl (p + q)
local notation "ιₚ" => CliffordAlgebra.ι (euclideanQuadraticForm (p + q))
local notation "𝔈" => euclideanCliffordCoordinateEquiv (p + q)

theorem diagHermiteStep_biaxialWeights :
    diagHermiteStep (biaxialWeights p q a b) = biaxialCreation (firstBlock p q) (secondBlock p q) a b :=
  diagHermiteStep_eq_biaxialCreation firstBlock_disjoint_secondBlock firstBlock_union_secondBlock
    (fun _ hi => biaxialWeights_of_mem_first hi) (fun _ hi => biaxialWeights_of_mem_second hi)

/-- **`(−∂)ʲ(γ_{a,b} M) = γ_{a,b} H_j M`** for `M ∈ M⁺_{(k,l)}`. -/
theorem iterate_neg_smoothDirac_biaxialWeight (hM : M ∈ separatelyMonogenicSubmodule (firstBlock p q) (secondBlock p q) k l)
    (j : ℕ) :
    (fun h => -smoothDirac h)^[j] (fun y => diagGaussian (biaxialWeights p q a b) y • cliffordPolynomialRealize (p + q) M y) =
      fun y => diagGaussian (biaxialWeights p q a b) y • (biaxialHermite p q a b k l j y * cliffordPolynomialRealize (p + q) M y) := by
  rw [iterate_neg_smoothDirac_diagGaussian_smul, diagHermiteStep_biaxialWeights]
  funext y
  rw [biaxialHermite_mul_realize hM]

/-- **The Rodrigues formula** [BDeSS03c, pp. 7, 13]:
`H_{j,a,b,k,l}(x, y) M = (−1)ʲ e^{a|x|²/2} e^{b|y|²/2} ∂ʲ(e^{−a|x|²/2} e^{−b|y|²/2} M)`. -/
theorem biaxialHermite_mul_eq_rodrigues (hM : M ∈ separatelyMonogenicSubmodule (firstBlock p q) (secondBlock p q) k l)
    (j : ℕ) (z : EuclideanPoint (p + q)) :
    biaxialHermite p q a b k l j z * cliffordPolynomialRealize (p + q) M z =
      ((-1 : ℝ) ^ j * (Real.exp (a * blockNormSq (firstBlock p q) z / 2) * Real.exp (b * blockNormSq (secondBlock p q) z / 2))) •
        smoothDirac^[j] (fun y => (Real.exp (-(a * blockNormSq (firstBlock p q) y) / 2) *
          Real.exp (-(b * blockNormSq (secondBlock p q) y) / 2)) • cliffordPolynomialRealize (p + q) M y) z := by
  have h := congrFun (iterate_neg_smoothDirac_biaxialWeight (a := a) (b := b) hM j) z
  simp only [diagGaussian_biaxialWeights] at h
  rw [iterate_neg_smoothDirac, Pi.smul_apply] at h
  have h1 : (Real.exp (a * blockNormSq (firstBlock p q) z / 2) * Real.exp (b * blockNormSq (secondBlock p q) z / 2)) *
      (Real.exp (-(a * blockNormSq (firstBlock p q) z) / 2) * Real.exp (-(b * blockNormSq (secondBlock p q) z) / 2)) = 1 := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; ring_nf; exact Real.exp_zero
  rw [mul_smul, smul_comm ((-1 : ℝ) ^ j), h, smul_smul, h1, one_smul]

/-- **The CK extension of `γ_{a,b} M`** [BDeSS03c, pp. 6, 12]: monogenic on an `x₀`-normal neighbourhood of
`ℝ^{p+q}`, with `F*(t, z) = γ_{a,b}(z) ∑ tʲ/j! H_{j,a,b,k,l}(z) M(z)` near each `(0, z)`, in coordinates. -/
theorem exists_biaxial_ckExtension (hm : p + q ≠ 0)
    (hM : M ∈ separatelyMonogenicSubmodule (firstBlock p q) (secondBlock p q) k l) :
    ∃ U, IsX0NormalNhd (Set.univ : Set (EuclideanPoint (p + q))) U ∧
      ∃ F : ℝ × EuclideanPoint (p + q) → EuclideanCliffordAlgebra (p + q), SmoothCKMonogenicOnNhd F U ∧
        (∀ z, F (0, z) = diagGaussian (biaxialWeights p q a b) z • cliffordPolynomialRealize (p + q) M z) ∧
        ∀ z, ∃ r > 0, ∀ t : ℝ, |t| < r →
          HasSum (fun j : ℕ => (t ^ j / j.factorial) • 𝔈 (diagGaussian (biaxialWeights p q a b) z •
              (biaxialHermite p q a b k l j z * cliffordPolynomialRealize (p + q) M z))) (𝔈 (F (t, z))) := by
  set f : EuclideanPoint (p + q) → EuclideanCliffordAlgebra (p + q) :=
    fun y => diagGaussian (biaxialWeights p q a b) y • cliffordPolynomialRealize (p + q) M y with hf
  have han : ∀ y ∈ (Set.univ : Set (EuclideanPoint (p + q))), HasMultiPowerSeriesAt f y := fun y _ =>
    hasMultiPowerSeriesAt_of_analyticAt (by
      simp only [hf, map_smul]
      exact (analyticAt_diagGaussian _ y).smul (analyticAt_cliffordCoordinates_realize _ y))
  obtain ⟨U, hU, F, hF, hF0⟩ := exists_isX0NormalNhd_smoothCKMonogenicOnNhd_eq hm isOpen_univ han
  refine ⟨U, hU, F, hF, fun z => hF0 z trivial, fun z => ?_⟩
  obtain ⟨r, hr, h⟩ := hasSum_iterate_neg_smoothDirac_of_smoothCKMonogenicOnNhd hm hU.1 hF isOpen_univ
    (fun y _ => hF0 y trivial) (Set.mem_univ z) (hU.2.1 z trivial)
  refine ⟨r, hr, fun t ht => ?_⟩
  have e : ∀ j : ℕ, (fun g => -smoothDirac g)^[j] f z = diagGaussian (biaxialWeights p q a b) z •
      (biaxialHermite p q a b k l j z * cliffordPolynomialRealize (p + q) M z) := fun j =>
    congrFun (iterate_neg_smoothDirac_biaxialWeight hM j) z
  simpa only [e] using h t ht

/-- **`ψ_{n,a,b,k,l}(z) = γ_{a,b}(z) H_{n,a,b,k,l}(z) M(z)`**. -/
theorem biaxialWaveletSchwartz_apply (ha : 0 < a) (hb : 0 < b)
    (hM : M ∈ separatelyMonogenicSubmodule (firstBlock p q) (secondBlock p q) k l) (n : ℕ) (z : Eₚ) :
    biaxialWaveletSchwartz p q a b k l M n z = cliffordC (p + q) (diagGaussian (biaxialWeights p q a b) (WithLp.ofLp z) •
      (biaxialHermite p q a b k l n (WithLp.ofLp z) * cliffordPolynomialRealize (p + q) M (WithLp.ofLp z))) := by
  rw [biaxialWaveletSchwartz_apply_creation ha hb hM, biaxialHermite_mul_realize hM]

/-- **`ψ_{n,a,b,k,l} = (−1)ⁿ ∂ⁿ(γ_{a,b} M)`**. -/
theorem biaxialWaveletSchwartz_apply_rodrigues (ha : 0 < a) (hb : 0 < b)
    (hM : M ∈ separatelyMonogenicSubmodule (firstBlock p q) (secondBlock p q) k l) (n : ℕ) (z : Eₚ) :
    biaxialWaveletSchwartz p q a b k l M n z = cliffordC (p + q) (((-1 : ℝ) ^ n) • smoothDirac^[n]
      (fun y => diagGaussian (biaxialWeights p q a b) y • cliffordPolynomialRealize (p + q) M y) (WithLp.ofLp z)) := by
  rw [biaxialWaveletSchwartz_apply ha hb hM, ← Pi.smul_apply ((-1 : ℝ) ^ n), ← iterate_neg_smoothDirac,
    iterate_neg_smoothDirac_biaxialWeight hM]

/-- **The vanishing moments** [BDeSS03c, p. 9]: `∫ (x + y)ʲ ψ_{n,a,b,k,l} = 0` for `j < n`. -/
theorem integral_vecPow_mul_biaxialWaveletSchwartz {j n : ℕ} (hjn : j < n) (M : CliffordPolynomial (p + q)) :
    ∫ z, cliffordCoordMul (cliffordC (p + q) (ιₚ (WithLp.ofLp z) ^ j)) (biaxialWaveletSchwartz p q a b k l M n z) = 0 := by
  simp only [biaxialWaveletSchwartz, smul_apply, cliffordCoordMul_smul_right]
  rw [integral_smul, integral_vecPow_mul_dirac_pow hjn, smul_zero]

/-- `M(0) = 0` for `M` homogeneous of positive degree. -/
theorem cliffordPolynomialRealize_zero_of_mem_homogeneous {n d : ℕ} {F : CliffordPolynomial n}
    (hF : F ∈ homogeneousCliffordSubmodule n d) (hd : d ≠ 0) : cliffordPolynomialRealize n F 0 = 0 := by
  rw [← zero_smul ℝ (0 : EuclideanPoint n), cliffordPolynomialRealize_smul_of_mem_homogeneous hF, zero_pow hd, zero_smul]

/-- **Zero momentum** [BDeSS03c, pp. 8, 13]: `∫ ψ_{n,a,b,k,l} = 0` for `(n, k, l) ≠ (0, 0, 0)`. -/
theorem integral_biaxialWaveletSchwartz (hm : 0 < p + q) (ha : 0 < a) (hb : 0 < b)
    (hM : M ∈ separatelyMonogenicSubmodule (firstBlock p q) (secondBlock p q) k l) {n : ℕ} (h : n ≠ 0 ∨ k ≠ 0 ∨ l ≠ 0) :
    ∫ z, biaxialWaveletSchwartz p q a b k l M n z = 0 := by
  obtain ⟨hMh, -⟩ := mem_homogeneousMonogenic_of_mem_separately hM
  have h0 : cliffordHat (biaxialWaveletSchwartz p q a b k l M n) 0 = ∫ z, biaxialWaveletSchwartz p q a b k l M n z := by
    simp [cliffordHat]
  rw [← h0, cliffordHat_biaxialWaveletSchwartz hm ha hb hM]
  have hz : ιₚ (WithLp.ofLp (0 : Eₚ)) ^ n * cliffordPolynomialRealize (p + q) M (WithLp.ofLp (0 : Eₚ)) = 0 := by
    rcases h with h | h
    · rw [WithLp.ofLp_zero, map_zero, zero_pow h, zero_mul]
    · rw [WithLp.ofLp_zero, cliffordPolynomialRealize_zero_of_mem_homogeneous hMh (by omega), mul_zero]
  rw [hz, map_zero, smul_zero]

/-- `uⁿ M(u) (uⁿ M(u))‾ = r |u|^{2n}` when `M M̄ = r`. -/
theorem ι_pow_mul_mul_cliffordConj (x : EuclideanPoint (p + q)) (n : ℕ) {A : EuclideanCliffordAlgebra (p + q)} {r : ℝ}
    (hA : A * cliffordConj A = r • 1) :
    ιₚ x ^ n * A * cliffordConj (ιₚ x ^ n * A) = (r * euclideanNormSq x ^ n) • (1 : EuclideanCliffordAlgebra (p + q)) := by
  rw [cliffordConj_mul, show ∀ u v w y : EuclideanCliffordAlgebra (p + q), u * v * (w * y) = u * (v * w) * y from
    fun u v w y => by noncomm_ring, hA, mul_smul_comm, mul_one, smul_mul_assoc, ι_pow_mul_cliffordConj_ι_pow, smul_smul,
    mul_comm]

/-- **`ψ̂ ψ̂†` is real valued** when `M M̄` is [BDeSS03c, pp. 11, 15]: `ψ̂ψ̂† = |c(u)|² r(u) |u|^{2n}`. -/
theorem exists_cliffordHat_mul_dagger_biaxialWaveletSchwartz (hm : 0 < p + q) (ha : 0 < a) (hb : 0 < b)
    (hM : M ∈ separatelyMonogenicSubmodule (firstBlock p q) (secondBlock p q) k l)
    (hMM : ∀ x, ∃ r : ℝ, cliffordPolynomialRealize (p + q) M x * cliffordConj (cliffordPolynomialRealize (p + q) M x) = r • 1)
    (n : ℕ) (u : Eₚ) :
    ∃ r : ℝ, cliffordCoordMul (cliffordHat (biaxialWaveletSchwartz p q a b k l M n) u)
      (cliffordDagger (p + q) (cliffordHat (biaxialWaveletSchwartz p q a b k l M n) u)) = (r : ℂ) • cliffordC (p + q) 1 := by
  obtain ⟨r, hr⟩ := hMM (WithLp.ofLp u)
  rw [cliffordHat_biaxialWaveletSchwartz hm ha hb hM, cliffordCoordMul_smul_cliffordC_dagger,
    ι_pow_mul_mul_cliffordConj _ n hr, map_smul, ← Complex.coe_smul (r * _), smul_smul]
  exact ⟨_, by rw [← Complex.ofReal_mul]⟩

/-- **The admissibility conditions** for `M M̄` real and `(n, k, l) ≠ (0, 0, 0)`. -/
theorem cliffordSpinAdmissible_biaxialWaveletSchwartz (hm : 0 < p + q) (ha : 0 < a) (hb : 0 < b)
    (hM : M ∈ separatelyMonogenicSubmodule (firstBlock p q) (secondBlock p q) k l)
    (hMM : ∀ x, ∃ r : ℝ, cliffordPolynomialRealize (p + q) M x * cliffordConj (cliffordPolynomialRealize (p + q) M x) = r • 1)
    {n : ℕ} (h : n ≠ 0 ∨ k ≠ 0 ∨ l ≠ 0) : CliffordSpinAdmissible (biaxialWaveletSchwartz p q a b k l M n) :=
  cliffordSpinAdmissible_of_cliffordHat _ (exists_cliffordHat_mul_dagger_biaxialWaveletSchwartz hm ha hb hM hMM n)
    (integrable_norm_sq_cliffordHat_div_of_integral_eq_zero hm _ (integral_biaxialWaveletSchwartz hm ha hb hM h))

/-- `ψ̂_n` does not vanish identically off the origin when `M ≠ 0`. -/
theorem exists_cliffordHat_biaxialWaveletSchwartz_ne_zero (hm : 0 < p + q) (ha : 0 < a) (hb : 0 < b)
    (hM : M ∈ separatelyMonogenicSubmodule (firstBlock p q) (secondBlock p q) k l)
    (hM0 : ∃ x, cliffordPolynomialRealize (p + q) M x ≠ 0) (n : ℕ) :
    ∃ ξ₀ : Eₚ, ξ₀ ≠ 0 ∧ cliffordHat (biaxialWaveletSchwartz p q a b k l M n) ξ₀ ≠ 0 := by
  obtain ⟨hMh, -⟩ := mem_homogeneousMonogenic_of_mem_separately hM
  obtain ⟨u, hu, hMu⟩ : ∃ u : EuclideanPoint (p + q), u ≠ 0 ∧ cliffordPolynomialRealize (p + q) M u ≠ 0 := by
    obtain ⟨x, hx⟩ := hM0
    by_cases hx0 : x = 0
    · subst hx0
      have hkl : k + l = 0 := by
        by_contra hkl
        exact hx (cliffordPolynomialRealize_zero_of_mem_homogeneous hMh hkl)
      set v : EuclideanPoint (p + q) := Pi.single ⟨0, hm⟩ 1
      have hv : v ≠ 0 := fun h => by simpa [v] using congrFun h ⟨0, hm⟩
      have e : cliffordPolynomialRealize (p + q) M (0 : EuclideanPoint (p + q)) = cliffordPolynomialRealize (p + q) M v := by
        rw [← zero_smul ℝ v, cliffordPolynomialRealize_smul_of_mem_homogeneous hMh, hkl, pow_zero, one_smul]
      exact ⟨v, hv, e ▸ hx⟩
    · exact ⟨x, hx0, hx⟩
  refine ⟨WithLp.toLp 2 u, fun h => hu (by simpa using congrArg WithLp.ofLp h), ?_⟩
  rw [cliffordHat_biaxialWaveletSchwartz hm ha hb hM]
  refine smul_ne_zero (mul_ne_zero ?_ (pow_ne_zero _ (neg_ne_zero.2 Complex.I_ne_zero))) fun h0 => ?_
  · have : (0 : ℝ) < (2 * Real.pi) ^ (((p + q : ℕ) : ℝ) / 2) * (√a ^ (p + 2 * k) * √b ^ (q + 2 * l))⁻¹ *
        diagGaussian (biaxialWeights p q a⁻¹ b⁻¹) (WithLp.ofLp (WithLp.toLp 2 u)) := by
      have := diagGaussian_pos (biaxialWeights p q a⁻¹ b⁻¹) u
      have : 0 < √a := Real.sqrt_pos.2 ha
      have : 0 < √b := Real.sqrt_pos.2 hb
      positivity
    exact_mod_cast this.ne'
  · exact ι_pow_mul_ne_zero hu n hMu (cliffordC_injective (h0.trans (map_zero _).symm))

/-- **The admissibility constant is positive** for `M M̄` real, `M ≠ 0`, `(n, k, l) ≠ (0, 0, 0)`. -/
theorem cliffordSpinAdmissibility_biaxialWaveletSchwartz_pos (hm : 0 < p + q) (ha : 0 < a) (hb : 0 < b)
    (hM : M ∈ separatelyMonogenicSubmodule (firstBlock p q) (secondBlock p q) k l)
    (hMM : ∀ x, ∃ r : ℝ, cliffordPolynomialRealize (p + q) M x * cliffordConj (cliffordPolynomialRealize (p + q) M x) = r • 1)
    (hM0 : ∃ x, cliffordPolynomialRealize (p + q) M x ≠ 0) {n : ℕ} (h : n ≠ 0 ∨ k ≠ 0 ∨ l ≠ 0) :
    0 < cliffordSpinAdmissibility (p + q) (biaxialWaveletSchwartz p q a b k l M n) := by
  obtain ⟨ξ₀, hξ₀, h0⟩ := exists_cliffordHat_biaxialWaveletSchwartz_ne_zero hm ha hb hM hM0 n
  exact cliffordSpinAdmissibility_pos_of_cliffordHat_ne_zero
    (cliffordSpinAdmissible_biaxialWaveletSchwartz hm ha hb hM hMM h) hξ₀ h0

/-- `|ψ̂_n(u)|² = c(u)² r(u) |u|^{2n}` for `M M̄ = r`. -/
theorem norm_sq_cliffordHat_biaxialWaveletSchwartz (hm : 0 < p + q) (ha : 0 < a) (hb : 0 < b)
    (hM : M ∈ separatelyMonogenicSubmodule (firstBlock p q) (secondBlock p q) k l) (n : ℕ) (u : Eₚ) {r : ℝ}
    (hr : cliffordPolynomialRealize (p + q) M (WithLp.ofLp u) * cliffordConj (cliffordPolynomialRealize (p + q) M (WithLp.ofLp u)) =
      r • 1) :
    ‖cliffordHat (biaxialWaveletSchwartz p q a b k l M n) u‖ ^ 2 =
      ((2 * Real.pi) ^ (((p + q : ℕ) : ℝ) / 2) * (√a ^ (p + 2 * k) * √b ^ (q + 2 * l))⁻¹ *
        diagGaussian (biaxialWeights p q a⁻¹ b⁻¹) (WithLp.ofLp u)) ^ 2 * (r * ‖u‖ ^ (2 * n)) := by
  have h := cliffordCoordMul_dagger_self_empty (cliffordHat (biaxialWaveletSchwartz p q a b k l M n) u)
  rw [cliffordHat_biaxialWaveletSchwartz hm ha hb hM, cliffordCoordMul_smul_cliffordC_dagger,
    ι_pow_mul_mul_cliffordConj _ n hr, map_smul, PiLp.smul_apply, PiLp.smul_apply, cliffordC_one_empty,
    Complex.normSq_mul, Complex.normSq_ofReal, map_pow, Complex.normSq_neg, Complex.normSq_I, one_pow, mul_one,
    ← cliffordHat_biaxialWaveletSchwartz hm ha hb hM, euclideanNormSq_ofLp] at h
  have h' : (((2 * Real.pi) ^ (((p + q : ℕ) : ℝ) / 2) * (√a ^ (p + 2 * k) * √b ^ (q + 2 * l))⁻¹ *
      diagGaussian (biaxialWeights p q a⁻¹ b⁻¹) (WithLp.ofLp u)) ^ 2 * (r * ‖u‖ ^ (2 * n)) : ℝ) =
      ‖cliffordHat (biaxialWaveletSchwartz p q a b k l M n) u‖ ^ 2 := by
    apply Complex.ofReal_injective
    rw [← h, Complex.real_smul, mul_one, pow_mul]
    push_cast
    ring
  exact h'.symm

end Properties

/-! ## The admissibility constants and the products `P_k(x) P_l(y)` -/

section Constants

variable {p q : ℕ} {a b : ℝ} {k l : ℕ} {M : CliffordPolynomial (p + q)}

local notation "Eₚ" => EuclideanSpace ℝ (Fin (p + q))

/-- `e^{−|u_x|²/(2a)} e^{−|u_y|²/(2b)}` squared is `e^{−|u_x|²/a} e^{−|u_y|²/b}`. -/
theorem diagGaussian_inv_sq (a b : ℝ) (u : EuclideanPoint (p + q)) :
    diagGaussian (biaxialWeights p q a⁻¹ b⁻¹) u ^ 2 =
      Real.exp (-blockNormSq (firstBlock p q) u / a) * Real.exp (-blockNormSq (secondBlock p q) u / b) := by
  rw [diagGaussian_biaxialWeights, mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
  congr 2 <;> · push_cast; field_simp

/-- **The admissibility constant** [BDeSS03c, pp. 11, 16], corrected for `k, l` (see the Errata): for `M M̄ = r`,
`C = (2π)^{p+q} (√a^{p+2k} √b^{q+2l})^{−2} ∫ |u|^{2n} r(u) e^{−|u_x|²/a} e^{−|u_y|²/b} du/|u|^{p+q}`. -/
theorem cliffordSpinAdmissibility_biaxialWaveletSchwartz (hm : 0 < p + q) (ha : 0 < a) (hb : 0 < b)
    (hM : M ∈ separatelyMonogenicSubmodule (firstBlock p q) (secondBlock p q) k l) {r : EuclideanPoint (p + q) → ℝ}
    (hr : ∀ x, cliffordPolynomialRealize (p + q) M x * cliffordConj (cliffordPolynomialRealize (p + q) M x) = r x • 1)
    (n : ℕ) :
    cliffordSpinAdmissibility (p + q) (biaxialWaveletSchwartz p q a b k l M n) =
      (2 * Real.pi) ^ (p + q) * ((√a ^ (p + 2 * k) * √b ^ (q + 2 * l)) ^ 2)⁻¹ *
        ∫ u : Eₚ, ‖u‖ ^ (2 * n) * r (WithLp.ofLp u) * (Real.exp (-blockNormSq (firstBlock p q) (WithLp.ofLp u) / a) *
          Real.exp (-blockNormSq (secondBlock p q) (WithLp.ofLp u) / b)) / ‖u‖ ^ (p + q) := by
  rw [cliffordSpinAdmissibility_eq_cliffordHat, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  simp only
  rw [norm_sq_cliffordHat_biaxialWaveletSchwartz hm ha hb hM n u (hr _), mul_pow, mul_pow, ← diagGaussian_inv_sq,
    ← Real.rpow_natCast ((2 * Real.pi) ^ _), ← Real.rpow_mul (by positivity)]
  have h2 : (((p + q : ℕ) : ℝ) / 2 * ((2 : ℕ) : ℝ)) = ((p + q : ℕ) : ℝ) := by push_cast; ring
  rw [h2, Real.rpow_natCast, inv_pow]
  ring

/-- **The constant is finite** for `M M̄` real and `(n, k, l) ≠ (0, 0, 0)`. -/
theorem integrable_biaxialWaveletSchwartz_admissibility (hm : 0 < p + q) (ha : 0 < a) (hb : 0 < b)
    (hM : M ∈ separatelyMonogenicSubmodule (firstBlock p q) (secondBlock p q) k l)
    {n : ℕ} (h : n ≠ 0 ∨ k ≠ 0 ∨ l ≠ 0) :
    MeasureTheory.Integrable fun u : Eₚ => ‖cliffordHat (biaxialWaveletSchwartz p q a b k l M n) u‖ ^ 2 / ‖u‖ ^ (p + q) :=
  integrable_norm_sq_cliffordHat_div_of_integral_eq_zero hm _ (integral_biaxialWaveletSchwartz hm ha hb hM h)

end Constants

/-! ## The products `P_k(x) P_l(y)` -/

section Products

variable {p q : ℕ}

local notation "L" => polyEmbed (Fin.castAddEmb q)
local notation "R" => polyEmbed (Fin.natAddEmb p)

/-- `P_k(x) P_l(y) ∈ M⁺_{(k,l)}`. -/
theorem polyEmbed_mul_mem {k l : ℕ} {P : CliffordPolynomial p} {Q : CliffordPolynomial q}
    (hP : P ∈ homogeneousCliffordSubmodule p k) (hPm : PolynomialMonogenic P)
    (hQ : Q ∈ homogeneousCliffordSubmodule q l) (hQm : PolynomialMonogenic Q) :
    L P * R Q ∈ separatelyMonogenicSubmodule (firstBlock p q) (secondBlock p q) k l :=
  polyEmbed_mul_mem_separatelyMonogenicSubmodule ((mem_homogeneousMonogenicSubmodule P).2 ⟨hP, hPm⟩)
    ((mem_homogeneousMonogenicSubmodule Q).2 ⟨hQ, hQm⟩)

/-- `(P_k P_l)(z) (P_k P_l)(z)‾ = (P_k P̄_k)(x) (P_l P̄_l)(y)` when both are real. -/
theorem realize_polyEmbed_mul_mul_cliffordConj {P : CliffordPolynomial p} {Q : CliffordPolynomial q}
    {rP : EuclideanPoint p → ℝ} {rQ : EuclideanPoint q → ℝ}
    (hP : ∀ x, cliffordPolynomialRealize p P x * cliffordConj (cliffordPolynomialRealize p P x) = rP x • 1)
    (hQ : ∀ y, cliffordPolynomialRealize q Q y * cliffordConj (cliffordPolynomialRealize q Q y) = rQ y • 1)
    (z : EuclideanPoint (p + q)) :
    cliffordPolynomialRealize (p + q) (L P * R Q) z * cliffordConj (cliffordPolynomialRealize (p + q) (L P * R Q) z) =
      (rP (z ∘ Fin.castAddEmb q) * rQ (z ∘ Fin.natAddEmb p)) • 1 := by
  rw [cliffordPolynomialRealize_mul, cliffordPolynomialRealize_polyEmbed, cliffordPolynomialRealize_polyEmbed,
    cliffordConj_mul, cliffordConj_cliffordMap, cliffordConj_cliffordMap,
    show ∀ u v w y : EuclideanCliffordAlgebra (p + q), u * v * (w * y) = u * (v * w) * y from
      fun u v w y => by noncomm_ring, ← map_mul, hQ, map_smul, map_one, mul_smul_comm, mul_one, smul_mul_assoc,
    ← map_mul, hP, map_smul, map_one, smul_smul, mul_comm]

end Products

/-! ## One block: `H_{l,p,a,k}` on `ℝᵖ` -/

section OneBlock

variable {p : ℕ}

variable (p) in
/-- **The one-block Clifford–Hermite polynomial** `H_{s,p,a,k}(x)` of the weight `e^{−a|x|²/2} P_k(x)` on `ℝᵖ`
[BDeSS03c, §§3.1, 4.1]: the real polynomial `scaledHermiteVector (p + 2k) a s` at the vector variable. -/
def scaledCliffordHermite (a : ℝ) (k s : ℕ) (x : EuclideanPoint p) : EuclideanCliffordAlgebra p :=
  aeval (CliffordAlgebra.ι (euclideanQuadraticForm p) x) (scaledHermiteVector ((p : ℝ) + 2 * k) a s)

theorem diagHermiteStep_const (a : ℝ) : diagHermiteStep (fun _ : Fin p => a) = blockCreation a Finset.univ := by
  refine LinearMap.ext fun F => ?_
  rw [diagHermiteStep_apply, diagPosition, diagBlockPosition_const_eq _ _ fun _ _ => rfl, blockCreation_apply,
    LinearMap.smul_apply, blockDirac_univ]

theorem mem_separately_univ_empty {k : ℕ} {P : CliffordPolynomial p} (hP : P ∈ homogeneousCliffordSubmodule p k)
    (hPm : PolynomialMonogenic P) : P ∈ separatelyMonogenicSubmodule Finset.univ ∅ k 0 := by
  refine mem_separatelyMonogenicSubmodule.2 ⟨by rw [blockDirac_univ]; exact hPm, by simp [blockDirac_apply], ?_,
    by simp [blockEuler_apply]⟩
  rw [blockEuler_univ, polynomialEuler_eq_nsmul_of_mem_homogeneous hP, Nat.cast_smul_eq_nsmul]

theorem biaxialCreation_univ_empty (a b : ℝ) :
    biaxialCreation (Finset.univ : Finset (Fin p)) ∅ a b = blockCreation a Finset.univ := by
  refine LinearMap.ext fun F => ?_
  rw [biaxialCreation_apply, blockCreation_apply, ← blockDirac_univ]
  simp [blockPosition_apply]

/-- `(a x − ∂)ˢ P_k = H_{s,p,a,k}(x) P_k`. -/
theorem realize_blockCreation_pow {k : ℕ} {P : CliffordPolynomial p} (hP : P ∈ homogeneousCliffordSubmodule p k)
    (hPm : PolynomialMonogenic P) (a : ℝ) (s : ℕ) (x : EuclideanPoint p) :
    cliffordPolynomialRealize p ((blockCreation a Finset.univ ^ s) P) x =
      scaledCliffordHermite p a k s x * cliffordPolynomialRealize p P x := by
  obtain ⟨hD, -, hE, -⟩ := mem_separatelyMonogenicSubmodule.1 (mem_separately_univ_empty hP hPm)
  rw [blockCreation_pow_eq hD hE, cliffordPolynomialRealize_blockVecPolyAct, blockVar_univ, Finset.card_univ,
    Fintype.card_fin]
  rfl

/-- **The Rodrigues formula on `ℝᵖ`** [BDeSS03c, pp. 7, 12]:
`H_{s,p,a,k}(x) P_k(x) = (−1)ˢ e^{a|x|²/2} ∂ˢ(e^{−a|x|²/2} P_k(x))`. -/
theorem scaledCliffordHermite_mul_eq_rodrigues {k : ℕ} {P : CliffordPolynomial p}
    (hP : P ∈ homogeneousCliffordSubmodule p k) (hPm : PolynomialMonogenic P) (a : ℝ) (s : ℕ) (x : EuclideanPoint p) :
    scaledCliffordHermite p a k s x * cliffordPolynomialRealize p P x =
      ((-1 : ℝ) ^ s * Real.exp (a * euclideanNormSq x / 2)) •
        smoothDirac^[s] (fun y => Real.exp (-(a * euclideanNormSq y) / 2) • cliffordPolynomialRealize p P y) x := by
  have h := congrFun (iterate_neg_smoothDirac_diagGaussian_smul (fun _ : Fin p => a) P s) x
  simp only [diagGaussian_const, diagHermiteStep_const] at h
  rw [iterate_neg_smoothDirac, Pi.smul_apply, realize_blockCreation_pow hP hPm] at h
  rw [mul_smul, smul_comm ((-1 : ℝ) ^ s), h, smul_smul, ← Real.exp_add]
  ring_nf
  rw [Real.exp_zero, one_smul]

/-- **The orthogonality on `ℝᵖ`** [BDeSS03c, pp. 7, 12]: for `P ∈ M_k`, `P' ∈ M_{k'}` and `j ≠ i` or `k ≠ k'`,
`∫ e^{−a|x|²/2} (H_{j,p,a,k} P)‾ H_{i,p,a,k'} P' dx = 0`, `a > 0`. -/
theorem cliffordIntegral_scaledCliffordHermite_eq_zero {a : ℝ} (ha : 0 < a) {k k' : ℕ} {P P' : CliffordPolynomial p}
    (hP : P ∈ homogeneousCliffordSubmodule p k) (hPm : PolynomialMonogenic P)
    (hP' : P' ∈ homogeneousCliffordSubmodule p k') (hP'm : PolynomialMonogenic P') {j i : ℕ} (h : j ≠ i ∨ k ≠ k') :
    cliffordIntegral (fun x => Real.exp (-(a * euclideanNormSq x) / 2) •
      (cliffordConj (scaledCliffordHermite p a k j x * cliffordPolynomialRealize p P x) *
        (scaledCliffordHermite p a k' i x * cliffordPolynomialRealize p P' x))) = 0 := by
  have h0 := diagInner_biaxialCreation_pow_eq_zero (S := Finset.univ) (T := ∅) (w := fun _ : Fin p => a)
    (by simp) (by simp) (fun _ => ha) ha one_pos (fun _ _ => rfl) (fun _ h => absurd h (Finset.notMem_empty _))
    (mem_separately_univ_empty hP hPm) (mem_separately_univ_empty hP' hP'm) (j := j) (i := i)
    (h.imp_right Or.inl)
  rw [diagInner, biaxialCreation_univ_empty] at h0
  simp only [realize_blockCreation_pow hP hPm, realize_blockCreation_pow hP' hP'm, diagGaussian_const] at h0
  exact h0

end OneBlock

/-! ## The bi-axial polynomials: values, degree, orthogonality -/

section BiaxialValues

variable {p q : ℕ} {a b : ℝ}

local notation "ιₚ" => CliffordAlgebra.ι (euclideanQuadraticForm (p + q))
local notation "X₁" => blockVar (firstBlock p q)
local notation "X₂" => blockVar (secondBlock p q)

theorem one_mem_separately : (1 : CliffordPolynomial (p + q)) ∈
    separatelyMonogenicSubmodule (firstBlock p q) (secondBlock p q) 0 0 := by
  have h := polyEmbed_mul_mem (p := p) (q := q) (P := 1) (Q := 1)
    ((mem_homogeneousMonogenicSubmodule _).1 one_mem_homogeneousMonogenicSubmodule).1
    ((mem_homogeneousMonogenicSubmodule _).1 one_mem_homogeneousMonogenicSubmodule).2
    ((mem_homogeneousMonogenicSubmodule _).1 one_mem_homogeneousMonogenicSubmodule).1
    ((mem_homogeneousMonogenicSubmodule _).1 one_mem_homogeneousMonogenicSubmodule).2
  rwa [map_one, map_one, one_mul] at h

theorem realize_one_eq (z : EuclideanPoint (p + q)) : cliffordPolynomialRealize (p + q) 1 z = 1 := by
  rw [show (1 : CliffordPolynomial (p + q)) = CliffordPolynomial.ofClifford 1 from rfl,
    cliffordPolynomialRealize_ofClifford_one]

/-- `H_{j,a,b}(z) = (A^j 1)(z)`. -/
theorem biaxialHermite_eq_realize (a b : ℝ) (j : ℕ) (z : EuclideanPoint (p + q)) :
    biaxialHermite p q a b 0 0 j z =
      cliffordPolynomialRealize (p + q) ((biaxialCreation (firstBlock p q) (secondBlock p q) a b ^ j) 1) z := by
  rw [← biaxialHermite_mul_realize one_mem_separately, realize_one_eq, mul_one]

/-- **`H_0 = 1`, `H_1 = a x + b y`, `H_2 = a²x² + b²y² + a(p + 2k) + b(q + 2l)`** [BDeSS03c, pp. 7, 13]. -/
theorem biaxialHermite_zero_one_two (a b : ℝ) (k l : ℕ) (z : EuclideanPoint (p + q)) :
    biaxialHermite p q a b k l 0 z = 1 ∧
      biaxialHermite p q a b k l 1 z = a • X₁ z + b • X₂ z ∧
      biaxialHermite p q a b k l 2 z = a ^ 2 • X₁ z ^ 2 + b ^ 2 • X₂ z ^ 2 +
        (a * ((p : ℝ) + 2 * k) + b * ((q : ℝ) + 2 * l)) • 1 := by
  refine ⟨by simp [biaxialHermite, scaledHermiteVector_zero], ?_, ?_⟩
  · simp [biaxialHermite, scaledHermiteVector_zero, scaledHermiteVector_one, Algebra.smul_def]
  · rw [show (2 : ℕ) = 2 * 1 from rfl, biaxialHermite_two_mul]
    simp [Finset.sum_range_succ, scaledHermiteVector_zero, scaledHermiteVector_two, Algebra.smul_def]
    noncomm_ring

/-- `x² y = y x²`: `x²` is a scalar. -/
theorem blockVar_sq_mul_comm (S T : Finset (Fin (p + q))) (z : EuclideanPoint (p + q)) :
    blockVar S z ^ 2 * blockVar T z = blockVar T z * blockVar S z ^ 2 := by
  rw [sq, blockVar_mul_self, smul_mul_assoc, one_mul, mul_smul_comm, mul_one]

/-- **`H_3`** [BDeSS03c, p. 13]: `a³x³ + b³y³ + ab²xy² + a²byx² + a(a(p + 2k) + b(q + 2l) + 2a)x
+ b(a(p + 2k) + b(q + 2l) + 2b)y`. -/
theorem biaxialHermite_three (a b : ℝ) (k l : ℕ) (z : EuclideanPoint (p + q)) :
    biaxialHermite p q a b k l 3 z = a ^ 3 • X₁ z ^ 3 + b ^ 3 • X₂ z ^ 3 + (a * b ^ 2) • (X₁ z * X₂ z ^ 2) +
      (a ^ 2 * b) • (X₂ z * X₁ z ^ 2) + (a * (a * ((p : ℝ) + 2 * k) + b * ((q : ℝ) + 2 * l) + 2 * a)) • X₁ z +
      (b * (a * ((p : ℝ) + 2 * k) + b * ((q : ℝ) + 2 * l) + 2 * b)) • X₂ z := by
  rw [show (3 : ℕ) = 2 * 1 + 1 from rfl, biaxialHermite_two_mul_add_one]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose_self, Nat.choose_zero_right,
    Nat.cast_one, one_smul, Nat.sub_zero, Nat.sub_self, mul_zero, mul_one, scaledHermiteVector_zero,
    scaledHermiteVector_one, scaledHermiteVector_two, scaledHermiteVector_three, map_add, map_mul, aeval_C, aeval_X,
    map_pow, map_one, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, mul_smul_comm, mul_add, add_mul,
    smul_add, show (2 * 1 + 1 : ℕ) = 3 from rfl, show (2 * 1 : ℕ) = 2 from rfl, mul_one, _root_.smul_pow, one_pow]
  rw [blockVar_sq_mul_comm]
  simp only [smul_smul]
  module

/-- **`H_{2t}` is scalar valued, `H_{2t+1}` vector valued** [BDeSS03c, p. 7]. -/
theorem biaxialHermite_scalar_vector (a b : ℝ) (k l t : ℕ) (z : EuclideanPoint (p + q)) :
    (∃ r : ℝ, biaxialHermite p q a b k l (2 * t) z = r • 1) ∧
      biaxialHermite p q a b k l (2 * t + 1) z ∈ LinearMap.range (CliffordAlgebra.ι (euclideanQuadraticForm (p + q))) := by
  have hev : ∀ (μ c : ℝ) (i : ℕ), ∀ j, Odd j → (scaledHermiteVector μ c (2 * i)).coeff j = 0 := fun μ c i j hj =>
    coeff_scaledHermiteVector_parity μ c (by rcases hj with ⟨r, rfl⟩; exact ⟨r + i, by ring⟩)
  have hod : ∀ (μ c : ℝ) (i : ℕ), ∀ j, Even j → (scaledHermiteVector μ c (2 * i + 1)).coeff j = 0 := fun μ c i j hj =>
    coeff_scaledHermiteVector_parity μ c (by rcases hj with ⟨r, rfl⟩; exact ⟨r + i, by ring⟩)
  have hX : ∀ S : Finset (Fin (p + q)), X₁ z ∈ LinearMap.range (CliffordAlgebra.ι (euclideanQuadraticForm (p + q))) ∧
      blockVar S z ∈ LinearMap.range (CliffordAlgebra.ι (euclideanQuadraticForm (p + q))) :=
    fun S => ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
  constructor
  · have hmem : biaxialHermite p q a b k l (2 * t) z ∈ Submodule.span ℝ {(1 : EuclideanCliffordAlgebra (p + q))} := by
      rw [biaxialHermite_two_mul]
      refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
      obtain ⟨r, hr⟩ := exists_aeval_blockVar_eq_smul_one (firstBlock p q) z (hev ((p : ℝ) + 2 * k) a i)
      obtain ⟨s, hs⟩ := exists_aeval_blockVar_eq_smul_one (secondBlock p q) z (hev ((q : ℝ) + 2 * l) b (t - i))
      rw [hr, hs, smul_mul_smul_comm, one_mul]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 hmem
    exact ⟨r, hr.symm⟩
  · rw [biaxialHermite_two_mul_add_one]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.add_mem _ ?_ ?_)
    · rw [(exists_aeval_blockVar_eq_smul (firstBlock p q) z (hod ((p : ℝ) + 2 * k) a i)).choose_spec,
        (exists_aeval_blockVar_eq_smul_one (secondBlock p q) z (hev ((q : ℝ) + 2 * l) b (t - i))).choose_spec,
        smul_mul_smul_comm, mul_one]
      exact Submodule.smul_mem _ _ (hX _).2
    · rw [(exists_aeval_blockVar_eq_smul_one (firstBlock p q) z (hev ((p : ℝ) + 2 * k) a i)).choose_spec,
        (exists_aeval_blockVar_eq_smul (secondBlock p q) z (hod ((q : ℝ) + 2 * l) b (t - i))).choose_spec,
        smul_mul_smul_comm, one_mul]
      exact Submodule.smul_mem _ _ (hX _).2

/-- **The orthogonality of the generalized bi-axial polynomials (1)** [BDeSS03c, p. 13]: for `M ∈ M⁺_{(k,l)}`,
`M' ∈ M⁺_{(k',l')}` and `j ≠ i`, `k ≠ k'` or `l ≠ l'`,
`∫ e^{−a|x|²/2} e^{−b|y|²/2} (H_{j,k,l} M)‾ H_{i,k',l'} M' = 0`. -/
theorem cliffordIntegral_biaxialHermite_eq_zero (ha : 0 < a) (hb : 0 < b) {k l k' l' : ℕ}
    {M M' : CliffordPolynomial (p + q)} (hM : M ∈ separatelyMonogenicSubmodule (firstBlock p q) (secondBlock p q) k l)
    (hM' : M' ∈ separatelyMonogenicSubmodule (firstBlock p q) (secondBlock p q) k' l') {j i : ℕ}
    (h : j ≠ i ∨ k ≠ k' ∨ l ≠ l') :
    cliffordIntegral (fun z => (Real.exp (-(a * blockNormSq (firstBlock p q) z) / 2) *
        Real.exp (-(b * blockNormSq (secondBlock p q) z) / 2)) •
      (cliffordConj (biaxialHermite p q a b k l j z * cliffordPolynomialRealize (p + q) M z) *
        (biaxialHermite p q a b k' l' i z * cliffordPolynomialRealize (p + q) M' z))) = 0 := by
  have h0 := diagInner_biaxialCreation_pow_eq_zero firstBlock_disjoint_secondBlock firstBlock_union_secondBlock
    (biaxialWeights_pos ha hb) ha hb (fun _ hi => biaxialWeights_of_mem_first hi)
    (fun _ hi => biaxialWeights_of_mem_second hi) hM hM' h
  rw [diagInner] at h0
  simp only [← biaxialHermite_mul_realize hM, ← biaxialHermite_mul_realize hM', diagGaussian_biaxialWeights] at h0
  exact h0

/-- `∂` lowers the span degree by one. -/
theorem polynomialDirac_mem_biaxialSpan_of_mem {S T : Finset (Fin (p + q))} (hST : Disjoint S T)
    (hcov : S ∪ T = Finset.univ) {k l : ℕ} {M : CliffordPolynomial (p + q)} (hM : M ∈ separatelyMonogenicSubmodule S T k l)
    {d : ℕ} {F : CliffordPolynomial (p + q)} (hF : F ∈ biaxialSpan S T M (d + 1)) :
    polynomialDirac F ∈ biaxialSpan S T M d := by
  rw [← polynomialDiracLinearMap_apply]
  induction hF using Submodule.span_induction with
  | mem F hF =>
    obtain ⟨α, β, hαβ, rfl⟩ := hF
    rw [polynomialDiracLinearMap_apply]
    exact polynomialDirac_mem_biaxialSpan hST hcov hM hαβ
  | zero => simp
  | add F G _ _ hF hG => rw [map_add]; exact Submodule.add_mem _ hF hG
  | smul c F _ hF => rw [map_smul]; exact Submodule.smul_mem _ _ hF

/-- `A^{j+1} 1 − W^{j+1} 1` has degree `≤ j`, `W = a x_S + b x_T`: `H_{j+1}` has degree `j + 1`. -/
theorem biaxialCreation_pow_sub_mem_biaxialSpan (a b : ℝ) (j : ℕ) :
    (biaxialCreation (firstBlock p q) (secondBlock p q) a b ^ (j + 1)) 1 -
        ((a • blockPosition (firstBlock p q) + b • blockPosition (secondBlock p q)) ^ (j + 1)) 1 ∈
      biaxialSpan (firstBlock p q) (secondBlock p q) 1 j := by
  have hST := firstBlock_disjoint_secondBlock (a := p) (b := q)
  have hcov := firstBlock_union_secondBlock (a := p) (b := q)
  set W : Module.End ℝ (CliffordPolynomial (p + q)) := a • blockPosition (firstBlock p q) + b • blockPosition (secondBlock p q)
  have hW : ∀ {d : ℕ} {F : CliffordPolynomial (p + q)}, F ∈ biaxialSpan (firstBlock p q) (secondBlock p q) 1 d →
      W F ∈ biaxialSpan (firstBlock p q) (secondBlock p q) 1 (d + 1) := by
    intro d F hF
    induction hF using Submodule.span_induction with
    | mem F hF =>
      obtain ⟨α, β, hαβ, rfl⟩ := hF
      simp only [W, LinearMap.add_apply, LinearMap.smul_apply]
      refine Submodule.add_mem _ (Submodule.smul_mem _ _ ?_) (Submodule.smul_mem _ _ ?_)
      · rw [← mul_apply_eq_comp, ← pow_succ']
        exact mem_biaxialSpan (by omega)
      · rw [blockPosition_blockPosition_pow_of_disjoint hST.symm, ← mul_apply_eq_comp (blockPosition _), ← pow_succ']
        exact Submodule.smul_mem _ _ (mem_biaxialSpan (by omega))
    | zero => simp
    | add F G _ _ hF hG => rw [map_add]; exact Submodule.add_mem _ hF hG
    | smul c F _ hF => rw [map_smul]; exact Submodule.smul_mem _ _ hF
  have hA : biaxialCreation (firstBlock p q) (secondBlock p q) a b = W - polynomialDiracLinearMap := rfl
  have hD1 : polynomialDirac (1 : CliffordPolynomial (p + q)) = 0 :=
    ((mem_homogeneousMonogenicSubmodule _).1 one_mem_homogeneousMonogenicSubmodule).2
  induction j with
  | zero =>
    rw [pow_one, pow_one, hA, LinearMap.sub_apply, sub_sub_cancel_left, polynomialDiracLinearMap_apply, hD1, neg_zero]
    exact Submodule.zero_mem _
  | succ j ih =>
    have e : (biaxialCreation (firstBlock p q) (secondBlock p q) a b ^ (j + 1 + 1)) 1 - (W ^ (j + 1 + 1)) 1 =
        W ((biaxialCreation (firstBlock p q) (secondBlock p q) a b ^ (j + 1)) 1 - (W ^ (j + 1)) 1) -
          polynomialDiracLinearMap ((biaxialCreation (firstBlock p q) (secondBlock p q) a b ^ (j + 1)) 1) := by
      have hAx : ∀ F, biaxialCreation (firstBlock p q) (secondBlock p q) a b F = W F - polynomialDiracLinearMap F :=
        fun F => by rw [hA]; rfl
      rw [pow_succ' _ (j + 1), pow_succ' W (j + 1), mul_apply_eq_comp, mul_apply_eq_comp, map_sub, hAx]
      abel
    rw [e]
    refine Submodule.sub_mem _ (hW ih) ?_
    rw [polynomialDiracLinearMap_apply]
    exact biaxialSpan_mono (Nat.le_succ j) (polynomialDirac_mem_biaxialSpan_of_mem hST hcov one_mem_separately
      (biaxialCreation_pow_mem_biaxialSpan hST hcov one_mem_separately a b (j + 1)))

/-- The leading term `(a x + b y)ʲ` does not vanish off the origin, `a, b > 0`. -/
theorem smul_blockVar_add_pow_ne_zero (ha : 0 < a) (hb : 0 < b) {z : EuclideanPoint (p + q)} (hz : z ≠ 0) (j : ℕ) :
    (a • X₁ z + b • X₂ z) ^ j ≠ 0 := by
  set v : EuclideanPoint (p + q) := a • blockProj (firstBlock p q) z + b • blockProj (secondBlock p q) z
  have hv : a • X₁ z + b • X₂ z = ιₚ v := by simp [v, blockVar, map_add, map_smul]
  have hv0 : v ≠ 0 := by
    intro h0
    apply hz
    funext i
    have hi := congrFun h0 i
    simp only [v, Pi.add_apply, Pi.smul_apply, blockProj, smul_eq_mul, Pi.zero_apply] at hi
    by_cases h1 : i ∈ firstBlock p q
    · have h2 : i ∉ secondBlock p q := fun h2 => Finset.disjoint_left.1 firstBlock_disjoint_secondBlock h1 h2
      simp [h1, h2] at hi
      rcases hi with h | h
      · exact absurd h ha.ne'
      · simpa using h
    · have h2 : i ∈ secondBlock p q := by
        have := Finset.mem_univ i
        rw [← firstBlock_union_secondBlock, Finset.mem_union] at this
        exact this.resolve_left h1
      simp [h1, h2] at hi
      rcases hi with h | h
      · exact absurd h hb.ne'
      · simpa using h
  rw [hv]
  have := ι_pow_mul_ne_zero hv0 j (B := (1 : EuclideanCliffordAlgebra (p + q))) one_ne_zero
  rwa [mul_one] at this

end BiaxialValues

/-! ## The circular and the elliptic cases -/

section Shape

variable {p q : ℕ}

theorem biaxialWeights_self (a : ℝ) : biaxialWeights p q a a = fun _ => a := by
  funext i; simp [biaxialWeights]

/-- **`a = b`: the weight is spherically symmetric**, `e^{−a|x|²/2} e^{−a|y|²/2} = e^{−a|z|²/2}`. -/
theorem diagGaussian_biaxialWeights_self (a : ℝ) (z : EuclideanPoint (p + q)) :
    diagGaussian (biaxialWeights p q a a) z = Real.exp (-(a * euclideanNormSq z) / 2) := by
  rw [biaxialWeights_self, diagGaussian_const]

/-- **`a ≠ b`: the weight is not spherically symmetric**: two points of norm `1` with different weights,
`p, q ≥ 1`. -/
theorem exists_diagGaussian_biaxialWeights_ne (hp : 0 < p) (hq : 0 < q) {a b : ℝ} (hab : a ≠ b) :
    ∃ z z' : EuclideanPoint (p + q), euclideanNormSq z = 1 ∧ euclideanNormSq z' = 1 ∧
      diagGaussian (biaxialWeights p q a b) z ≠ diagGaussian (biaxialWeights p q a b) z' := by
  refine ⟨Pi.single (Fin.castAdd q ⟨0, hp⟩) 1, Pi.single (Fin.natAdd p ⟨0, hq⟩) 1, ?_, ?_, ?_⟩
  · simp [euclideanNormSq, Pi.single_apply]
  · simp [euclideanNormSq, Pi.single_apply]
  · have h1 := castAdd_mem_firstBlock (b := q) (⟨0, hp⟩ : Fin p)
    have h2 := natAdd_mem_secondBlock (a := p) (⟨0, hq⟩ : Fin q)
    have h2' : Fin.natAdd p (⟨0, hq⟩ : Fin q) ∉ firstBlock p q :=
      fun h => Finset.disjoint_left.1 firstBlock_disjoint_secondBlock h h2
    simp only [diagGaussian, diagQuad, Pi.single_apply, ite_pow, one_pow, zero_pow two_ne_zero, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, biaxialWeights, h1, h2']
    intro h
    exact hab (by have := Real.exp_injective h; linarith)

/-- **`a = b = 1`: the Clifford–Hermite wavelets of [BS00]**, `ψ_{n,1,1} = ψ_n`. -/
theorem biaxialWaveletSchwartz_one_one (n : ℕ) (z : EuclideanSpace ℝ (Fin (p + q))) :
    biaxialWaveletSchwartz p q 1 1 0 0 1 n z = cliffordC (p + q) (cliffordHermiteWavelet (p + q) n (WithLp.ofLp z)) := by
  rw [biaxialWaveletSchwartz_apply_rodrigues one_pos one_pos one_mem_separately, ← genCliffordHermiteWavelet_one,
    show CliffordPolynomial.ofClifford (1 : EuclideanCliffordAlgebra (p + q)) = 1 from rfl,
    genCliffordHermiteWavelet_eq_iterate_smoothDirac
      ((mem_homogeneousMonogenicSubmodule _).1 one_mem_homogeneousMonogenicSubmodule).1
      ((mem_homogeneousMonogenicSubmodule _).1 one_mem_homogeneousMonogenicSubmodule).2]
  have hF : (fun y => diagGaussian (biaxialWeights p q 1 1) y • cliffordPolynomialRealize (p + q) 1 y) =
      fun y => Real.exp (-euclideanNormSq y / 2) • cliffordPolynomialRealize (p + q) 1 y := by
    funext y; rw [biaxialWeights_self, diagGaussian_one, gaussian]
  rw [hF]

end Shape

/-! ## The printed constants -/

section Printed

/-- The constant `2^{p+q−4} π² (A_{p−1} A_{q−1} Γ((p−1)/2) Γ((q−1)/2))²` of [BDeSS03c, pp. 15–16], `A_{p−1}` the area
of `S^{p−1}`; it is `(2π)^{p+q} (c_p c_q)²` with `c_p = printedHermiteFourierConstant p`. -/
def printedBiaxialConstant (p q : ℕ) : ℝ :=
  (2 : ℝ) ^ (((p + q : ℕ) : ℝ) - 4) * Real.pi ^ 2 * ((sphereMeasure p).real Set.univ * (sphereMeasure q).real Set.univ *
    Real.Gamma (((p : ℝ) - 1) / 2) * Real.Gamma (((q : ℝ) - 1) / 2)) ^ 2

/-- At `p = q = 3` the printed constant is `1024 π⁶ = 16 (2π)⁶`. -/
theorem printedBiaxialConstant_three : printedBiaxialConstant 3 3 = 1024 * Real.pi ^ 6 := by
  rw [printedBiaxialConstant, sphereMeasure_real_univ_three]
  norm_num [Real.Gamma_one]
  ring

theorem cliffordC_one_ne_zero (m : ℕ) : cliffordC m (1 : EuclideanCliffordAlgebra m) ≠ 0 := by
  intro h
  have := congrArg (fun v : CliffordCoordVec m => v ∅) h
  simp [cliffordC_one_empty] at this

/-- **The display of `ψ̂ ψ̂‾` as printed is false** [BDeSS03c, p. 15]: with the printed constant
`2^{p+q−4} π² (A_{p−1} A_{q−1} Γ((p−1)/2) Γ((q−1)/2))²` in place of `(2π)^{p+q}`, it fails at `p = q = 3`,
`a = b = 1`, `n = k = l = 0`, `P_k = P_l = 1`, `u = 0`. -/
theorem not_forall_cliffordHat_mul_dagger_biaxialWaveletSchwartz_printed :
    ¬ ∀ (a b : ℝ), 0 < a → 0 < b → ∀ (n : ℕ) (u : EuclideanSpace ℝ (Fin (3 + 3))),
      cliffordCoordMul (cliffordHat (biaxialWaveletSchwartz 3 3 a b 0 0 1 n) u)
          (cliffordDagger (3 + 3) (cliffordHat (biaxialWaveletSchwartz 3 3 a b 0 0 1 n) u)) =
        ((printedBiaxialConstant 3 3 * (a⁻¹) ^ 3 * (b⁻¹) ^ 3 *
          diagGaussian (biaxialWeights 3 3 a⁻¹ b⁻¹) (WithLp.ofLp u) ^ 2 : ℝ) : ℂ) •
          cliffordC (3 + 3) (CliffordAlgebra.ι (euclideanQuadraticForm (3 + 3)) (WithLp.ofLp u) ^ n *
            cliffordPolynomialRealize (3 + 3) 1 (WithLp.ofLp u) *
            cliffordConj (cliffordPolynomialRealize (3 + 3) 1 (WithLp.ofLp u)) *
            (-CliffordAlgebra.ι (euclideanQuadraticForm (3 + 3)) (WithLp.ofLp u)) ^ n) := by
  intro h
  have h0 := h 1 1 one_pos one_pos 0 0
  rw [cliffordHat_biaxialWaveletSchwartz (by norm_num) one_pos one_pos one_mem_separately,
    cliffordCoordMul_smul_cliffordC_dagger] at h0
  simp only [pow_zero, realize_one_eq, cliffordConj_one, mul_one, WithLp.ofLp_zero, inv_one, one_pow,
    Real.sqrt_one, Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_neg, Complex.normSq_I, map_pow] at h0
  have hg : diagGaussian (biaxialWeights 3 3 1 1) (0 : EuclideanPoint (3 + 3)) = 1 := by
    simp [diagGaussian, diagQuad]
  rw [hg, printedBiaxialConstant_three] at h0
  have h1 := congrArg (fun v : CliffordCoordVec (3 + 3) => v ∅) h0
  simp only [PiLp.smul_apply, cliffordC_one_empty, smul_eq_mul, mul_one] at h1
  have h2 := Complex.ofReal_injective h1
  have h3 : (2 * Real.pi) ^ (((3 + 3 : ℕ) : ℝ) / 2) = (2 * Real.pi) ^ (3 : ℕ) := by
    rw [← Real.rpow_natCast]; norm_num
  rw [h3, one_pow, mul_one] at h2
  have hπ : 0 < Real.pi ^ 6 := by positivity
  nlinarith [h2]

/-- **The display of `C_{n,a,b,k,l}` as printed is false** [BDeSS03c, p. 16]: with the printed constant, it fails
at `p = q = 3`, `a = b = 1`, `n = 1`, `k = l = 0`, `P_k = P_l = 1`. -/
theorem not_forall_cliffordSpinAdmissibility_biaxialWaveletSchwartz_printed :
    ¬ ∀ (a b : ℝ), 0 < a → 0 < b → ∀ n : ℕ, 0 < n →
      cliffordSpinAdmissibility (3 + 3) (biaxialWaveletSchwartz 3 3 a b 0 0 1 n) =
        printedBiaxialConstant 3 3 * (a⁻¹) ^ 3 * (b⁻¹) ^ 3 *
          ∫ u : EuclideanSpace ℝ (Fin (3 + 3)), ‖u‖ ^ (2 * n) / ‖u‖ ^ (3 + 3) * 1 *
            (Real.exp (-blockNormSq (firstBlock 3 3) (WithLp.ofLp u) / a) *
              Real.exp (-blockNormSq (secondBlock 3 3) (WithLp.ofLp u) / b)) := by
  intro h
  have hr : ∀ x : EuclideanPoint (3 + 3), cliffordPolynomialRealize (3 + 3) 1 x *
      cliffordConj (cliffordPolynomialRealize (3 + 3) 1 x) = (fun _ => (1 : ℝ)) x • 1 := fun x => by
    rw [realize_one_eq (p := 3) (q := 3), cliffordConj_one, mul_one, one_smul]
  have hpos := cliffordSpinAdmissibility_biaxialWaveletSchwartz_pos (p := 3) (q := 3) (a := 1) (b := 1) (n := 1)
    (by norm_num) one_pos one_pos one_mem_separately (fun x => ⟨1, hr x⟩) ⟨0, by rw [realize_one_eq (p := 3) (q := 3)]; exact one_ne_zero⟩
    (Or.inl one_ne_zero)
  have h0 := h 1 1 one_pos one_pos 1 one_pos
  rw [cliffordSpinAdmissibility_biaxialWaveletSchwartz (by norm_num) one_pos one_pos one_mem_separately hr,
    printedBiaxialConstant_three] at h0
  rw [cliffordSpinAdmissibility_biaxialWaveletSchwartz (by norm_num) one_pos one_pos one_mem_separately hr] at hpos
  set I := ∫ u : EuclideanSpace ℝ (Fin (3 + 3)), ‖u‖ ^ (2 * 1) * (fun _ => (1 : ℝ)) (WithLp.ofLp u) *
    (Real.exp (-blockNormSq (firstBlock 3 3) (WithLp.ofLp u) / 1) *
      Real.exp (-blockNormSq (secondBlock 3 3) (WithLp.ofLp u) / 1)) / ‖u‖ ^ (3 + 3)
  have hI : (∫ u : EuclideanSpace ℝ (Fin (3 + 3)), ‖u‖ ^ (2 * 1) / ‖u‖ ^ (3 + 3) * 1 *
      (Real.exp (-blockNormSq (firstBlock 3 3) (WithLp.ofLp u) / 1) *
        Real.exp (-blockNormSq (secondBlock 3 3) (WithLp.ofLp u) / 1))) = I := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    simp only
    ring
  rw [hI] at h0
  simp only [Real.sqrt_one, one_pow, mul_one, inv_one] at h0 hpos
  have hpi : 0 < Real.pi := Real.pi_pos
  have hI0 : 0 < I := by
    by_contra hI
    push Not at hI
    have : (2 * Real.pi) ^ (3 + 3) * I ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hI
    linarith
  have : (2 * Real.pi) ^ (3 + 3) = 64 * Real.pi ^ 6 := by ring
  rw [this] at h0
  nlinarith [pow_pos hpi 6]

end Printed

/-! ## The paper's forms -/

section PaperForms

variable {p q : ℕ} {a b : ℝ}

local notation "Eₚ" => EuclideanSpace ℝ (Fin (p + q))
local notation "ιₚ" => CliffordAlgebra.ι (euclideanQuadraticForm (p + q))
local notation "X₁" => blockVar (firstBlock p q)
local notation "X₂" => blockVar (secondBlock p q)
local notation "L" => polyEmbed (Fin.castAddEmb q)
local notation "R" => polyEmbed (Fin.natAddEmb p)

/-- **`H_3 = x(a³x² + ab²y² + a(ap + bq) + 2a²) + y(b³y² + a²bx² + b(ap + bq) + 2b²)`** [BDeSS03c, p. 7]. -/
theorem biaxialHermite_three_zero (a b : ℝ) (z : EuclideanPoint (p + q)) :
    biaxialHermite p q a b 0 0 3 z =
      X₁ z * (a ^ 3 • X₁ z ^ 2 + (a * b ^ 2) • X₂ z ^ 2 + (a * (a * p + b * q) + 2 * a ^ 2) • 1) +
        X₂ z * (b ^ 3 • X₂ z ^ 2 + (a ^ 2 * b) • X₁ z ^ 2 + (b * (a * p + b * q) + 2 * b ^ 2) • 1) := by
  rw [biaxialHermite_three]
  simp only [mul_add, mul_smul_comm, mul_one, ← pow_succ']
  push_cast
  simp only [mul_zero, add_zero]
  module

/-- **The Fourier transform of the bi-axial wavelets** [BDeSS03c, p. 8]:
`ψ̂_{n,a,b}(u) = (−i)ⁿ (2π)^{(p+q)/2} (1/a)^{p/2} (1/b)^{q/2} uⁿ e^{−|u_x|²/(2a)} e^{−|u_y|²/(2b)}`. -/
theorem cliffordHat_biaxialWaveletSchwartz_one (hm : 0 < p + q) (ha : 0 < a) (hb : 0 < b) (n : ℕ) (u : Eₚ) :
    cliffordHat (biaxialWaveletSchwartz p q a b 0 0 1 n) u =
      ((-Complex.I) ^ n * (((2 * Real.pi) ^ (((p + q : ℕ) : ℝ) / 2) * (√a ^ p * √b ^ q)⁻¹ *
        diagGaussian (biaxialWeights p q a⁻¹ b⁻¹) (WithLp.ofLp u) : ℝ) : ℂ)) • cliffordC (p + q) (ιₚ (WithLp.ofLp u) ^ n) := by
  rw [cliffordHat_biaxialWaveletSchwartz hm ha hb one_mem_separately, realize_one_eq, mul_one]
  simp only [mul_zero, add_zero]
  rw [mul_comm]

/-- **The display of `ψ̂ ψ̂‾`** [BDeSS03c, p. 15], corrected (see the Errata):
`ψ̂ψ̂‾ = (2π)^{p+q} (1/a)^{p+2k} (1/b)^{q+2l} uⁿ M(u) M̄(u) (−u)ⁿ e^{−|u_x|²/a} e^{−|u_y|²/b}`. -/
theorem cliffordHat_mul_dagger_biaxialWaveletSchwartz (hm : 0 < p + q) (ha : 0 < a) (hb : 0 < b) {k l : ℕ}
    {M : CliffordPolynomial (p + q)} (hM : M ∈ separatelyMonogenicSubmodule (firstBlock p q) (secondBlock p q) k l)
    (n : ℕ) (u : Eₚ) :
    cliffordCoordMul (cliffordHat (biaxialWaveletSchwartz p q a b k l M n) u)
        (cliffordDagger (p + q) (cliffordHat (biaxialWaveletSchwartz p q a b k l M n) u)) =
      (((2 * Real.pi) ^ (p + q) * ((√a ^ (p + 2 * k) * √b ^ (q + 2 * l)) ^ 2)⁻¹ *
        (Real.exp (-blockNormSq (firstBlock p q) (WithLp.ofLp u) / a) *
          Real.exp (-blockNormSq (secondBlock p q) (WithLp.ofLp u) / b)) : ℝ) : ℂ) •
        cliffordC (p + q) (ιₚ (WithLp.ofLp u) ^ n * cliffordPolynomialRealize (p + q) M (WithLp.ofLp u) *
          cliffordConj (cliffordPolynomialRealize (p + q) M (WithLp.ofLp u)) * (-ιₚ (WithLp.ofLp u)) ^ n) := by
  rw [cliffordHat_biaxialWaveletSchwartz hm ha hb hM, cliffordCoordMul_smul_cliffordC_dagger, cliffordConj_mul,
    cliffordConj_ι_pow_eq_neg_pow, ← mul_assoc, Complex.normSq_mul, Complex.normSq_ofReal, map_pow,
    Complex.normSq_neg, Complex.normSq_I, one_pow, mul_one, ← diagGaussian_inv_sq]
  congr 2
  have h2 : (2 * Real.pi) ^ (((p + q : ℕ) : ℝ) / 2) * (2 * Real.pi) ^ (((p + q : ℕ) : ℝ) / 2) =
      (2 * Real.pi) ^ (p + q) := by
    rw [← Real.rpow_add (by positivity), add_halves, Real.rpow_natCast]
  rw [← h2, sq, mul_inv]
  ring

/-- **`P_k P̄_k` and `P_l P̄_l` real make `ψ̂ψ̂‾` real** [BDeSS03c, p. 15]. -/
theorem exists_cliffordHat_mul_dagger_polyEmbed (hm : 0 < p + q) (ha : 0 < a) (hb : 0 < b) {k l : ℕ}
    {P : CliffordPolynomial p} {Q : CliffordPolynomial q}
    (hP : P ∈ homogeneousCliffordSubmodule p k) (hPm : PolynomialMonogenic P)
    (hQ : Q ∈ homogeneousCliffordSubmodule q l) (hQm : PolynomialMonogenic Q)
    (hPP : ∀ x, ∃ r : ℝ, cliffordPolynomialRealize p P x * cliffordConj (cliffordPolynomialRealize p P x) = r • 1)
    (hQQ : ∀ y, ∃ r : ℝ, cliffordPolynomialRealize q Q y * cliffordConj (cliffordPolynomialRealize q Q y) = r • 1)
    (n : ℕ) (u : Eₚ) :
    ∃ r : ℝ, cliffordCoordMul (cliffordHat (biaxialWaveletSchwartz p q a b k l (L P * R Q) n) u)
      (cliffordDagger (p + q) (cliffordHat (biaxialWaveletSchwartz p q a b k l (L P * R Q) n) u)) =
        (r : ℂ) • cliffordC (p + q) 1 :=
  exists_cliffordHat_mul_dagger_biaxialWaveletSchwartz hm ha hb (polyEmbed_mul_mem hP hPm hQ hQm)
    (fun z => ⟨_, realize_polyEmbed_mul_mul_cliffordConj (fun x => (hPP x).choose_spec)
      (fun y => (hQQ y).choose_spec) z⟩) n u

end PaperForms

/-! ## Real-valuedness of `ψ̂ψ̂‾`: the converse -/

section Converse

variable {p q : ℕ}

local notation "map₁" => CliffordAlgebra.map (coordExtendIsometry (Fin.castAddEmb q))
local notation "map₂" => CliffordAlgebra.map (coordExtendIsometry (Fin.natAddEmb p))
local notation "L" => polyEmbed (Fin.castAddEmb q)
local notation "R" => polyEmbed (Fin.natAddEmb p)

theorem blockProj_firstBlock_eq_coordExtend (z : EuclideanPoint (p + q)) :
    blockProj (firstBlock p q) z = coordExtend (Fin.castAddEmb q) (z ∘ Fin.castAddEmb q) := by
  funext j
  by_cases hj : j ∈ Set.range (Fin.castAddEmb q)
  · obtain ⟨i, rfl⟩ := hj
    rw [coordExtend_apply_self]
    simp [blockProj, castAdd_mem_firstBlock]
  · rw [coordExtend_apply_of_notMem _ _ hj, blockProj, ite_eq_right_iff]
    intro h
    simp only [firstBlock, Finset.mem_map, Finset.mem_univ, true_and] at h
    obtain ⟨i, hi⟩ := h
    exact absurd ⟨i, hi⟩ hj

/-- `H(x)` for `x` the first block's variable is the image of `H(x)` on `ℝᵖ` under `ℝ_{0,p} ⊂ ℝ_{0,p+q}`. -/
theorem aeval_blockVar_firstBlock_eq_map (h : ℝ[X]) (z : EuclideanPoint (p + q)) :
    aeval (blockVar (firstBlock p q) z) h =
      map₁ (aeval (CliffordAlgebra.ι (euclideanQuadraticForm p) (z ∘ Fin.castAddEmb q)) h) := by
  rw [blockVar, blockProj_firstBlock_eq_coordExtend]
  change aeval (CliffordAlgebra.ι _ (coordExtendIsometry (Fin.castAddEmb q) (z ∘ Fin.castAddEmb q))) h = _
  rw [← CliffordAlgebra.map_apply_ι, Polynomial.aeval_algHom_apply]

/-- **An even element of the first block commutes with the second block**. -/
theorem commute_cliffordMap_of_involute {c : EuclideanCliffordAlgebra p} (hc : CliffordAlgebra.involute c = c)
    (d : EuclideanCliffordAlgebra q) : Commute (map₁ c) (map₂ d) := by
  induction d using CliffordAlgebra.induction with
  | algebraMap r => rw [AlgHom.commutes]; exact Algebra.commute_algebraMap_right r _
  | ι v =>
    rw [CliffordAlgebra.map_apply_ι, ι_eq_sum_smul_generator]
    refine Commute.sum_right _ _ _ fun i _ => ?_
    by_cases hi : i ∈ Set.range (Fin.castAddEmb q)
    · have hi' : i ∉ Set.range (Fin.natAddEmb p) := by
        rintro ⟨j, rfl⟩
        obtain ⟨i', hi'⟩ := hi
        exact natAdd_ne_castAdd i' j hi'.symm
      change Commute _ (coordExtend (Fin.natAddEmb p) v i • _)
      rw [coordExtend_apply_of_notMem _ _ hi', zero_smul]
      exact Commute.zero_right _
    · refine Commute.smul_right ?_ _
      have h := generator_mul_cliffordMap (Fin.castAddEmb q) hi c
      rw [hc] at h
      exact h.symm
  | mul x y hx hy => rw [map_mul]; exact hx.mul_right hy
  | add x y hx hy => rw [map_add]; exact hx.add_right hy

theorem cliffordPolynomialRealize_polyInvolute {n : ℕ} (P : CliffordPolynomial n) (x : EuclideanPoint n) :
    cliffordPolynomialRealize n (polyInvolute n P) x = CliffordAlgebra.involute (cliffordPolynomialRealize n P x) := by
  induction P using TensorProduct.inductionOn with
  | tmul a f =>
    change cliffordPolynomialRealize n (CliffordPolynomial.tmul _ f) x =
      CliffordAlgebra.involute (cliffordPolynomialRealize n (CliffordPolynomial.tmul a f) x)
    rw [cliffordPolynomialRealize_tmul, cliffordPolynomialRealize_tmul, map_smul]
    rfl
  | add P Q hP hQ => rw [map_add, map_add, Pi.add_apply, hP, hQ, map_add, Pi.add_apply, map_add]

/-- **Even `P_k(x)` and `P_l(y)` commute** [BDeSS03c, p. 12]. -/
theorem commute_polyEmbed_of_even {P : CliffordPolynomial p} (hP : polyInvolute p P = P) (Q : CliffordPolynomial q) :
    Commute (L P) (R Q) := by
  have key : ∀ F : CliffordPolynomial p, Commute (L (F + polyInvolute p F)) (R Q) := by
    intro F
    induction F using TensorProduct.inductionOn with
    | tmul a f =>
      have he : CliffordAlgebra.involute (a + CliffordAlgebra.involute a) = a + CliffordAlgebra.involute a := by
        rw [map_add, CliffordAlgebra.involute_involute, add_comm]
      rw [show polyInvolute p (a ⊗ₜ[ℝ] f) = CliffordAlgebra.involute a ⊗ₜ[ℝ] f from rfl, ← TensorProduct.add_tmul,
        polyEmbed_tmul]
      induction Q using TensorProduct.inductionOn with
      | tmul d g =>
        rw [polyEmbed_tmul]
        change _ * _ = _ * _
        rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
          (commute_cliffordMap_of_involute he d).eq, mul_comm (MvPolynomial.rename _ f)]
      | add Q₁ Q₂ h₁ h₂ =>
        rw [show polyEmbed (Fin.natAddEmb p) (Q₁ + Q₂) = polyEmbed (Fin.natAddEmb p) Q₁ + polyEmbed (Fin.natAddEmb p) Q₂
          from map_add _ _ _]
        exact h₁.add_right h₂
    | add F G hF hG =>
      have e : F + G + polyInvolute p (F + G) = (F + polyInvolute p F) + (G + polyInvolute p G) := by
        rw [map_add]; abel
      rw [e, map_add]
      exact hF.add_left hG
  have h2 := (key P).smul_left (1 / 2 : ℝ)
  rwa [hP, ← two_smul ℝ P, map_smul, smul_smul, one_div, inv_mul_cancel₀ (two_ne_zero), one_smul] at h2

/-- **`map₁(A) map₂(B)` is a scalar only if `A`, `B` are** (for `A, B ≠ 0`): the coordinates of `map₁(A) map₂(B)` at
`S ⊔ T` are `A_S B_T`. -/
theorem coord_mul_eq_zero_of_cliffordMap_mul_eq {A : EuclideanCliffordAlgebra p} {B : EuclideanCliffordAlgebra q}
    {r : ℝ} (h : map₁ A * map₂ B = r • 1) {S : Finset (Fin p)} {T : Finset (Fin q)} (hST : S ≠ ∅ ∨ T ≠ ∅) :
    (euclideanCliffordBasis p).repr A S * (euclideanCliffordBasis q).repr B T = 0 := by
  set f : Finset (Fin p) × Finset (Fin q) → Finset (Fin (p + q)) :=
    fun st => st.1.map (Fin.castAddEmb q) ∪ st.2.map (Fin.natAddEmb p)
  have hinj : Function.Injective f := by
    rintro ⟨S₁, T₁⟩ ⟨S₂, T₂⟩ he
    simp only [f] at he
    refine Prod.ext (Finset.ext fun i => ?_) (Finset.ext fun j => ?_)
    · rw [← castAdd_mem_union_iff S₁ T₁ i, he, castAdd_mem_union_iff]
    · rw [← natAdd_mem_union_iff S₁ T₁ j, he, natAdd_mem_union_iff]
  have hprod : map₁ A * map₂ B = ∑ st : Finset (Fin p) × Finset (Fin q),
      ((euclideanCliffordBasis p).repr A st.1 * (euclideanCliffordBasis q).repr B st.2) •
        euclideanCliffordBasis (p + q) (f st) := by
    conv_lhs => rw [← (euclideanCliffordBasis p).sum_repr A, ← (euclideanCliffordBasis q).sum_repr B]
    rw [map_sum, map_sum, Finset.sum_mul_sum, ← Finset.univ_product_univ, Finset.sum_product]
    refine Finset.sum_congr rfl fun S' _ => Finset.sum_congr rfl fun T' _ => ?_
    rw [map_smul, map_smul, smul_mul_smul_comm, cliffordMap_basis_mul_cliffordMap_basis]
  have hc := congrArg (fun X => (euclideanCliffordBasis (p + q)).repr X (f (S, T))) h
  simp only [hprod, map_sum, map_smul, Module.Basis.repr_self] at hc
  rw [Finsupp.finsetSum_apply, ← euclideanCliffordBasis_empty, Module.Basis.repr_self] at hc
  simp only [Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero] at hc
  rw [Finset.sum_eq_single (S, T) (fun st _ hne => ite_eq_right_iff.2 fun he => absurd (hinj he) hne)
    (fun h => absurd (Finset.mem_univ _) h), ite_eq_left_of_eq_true _ _ (eq_true rfl)] at hc
  rw [hc, ite_eq_right_iff]
  intro he
  exfalso
  have he' : f (S, T) = f (∅, ∅) := by rw [← he]; simp [f]
  have := hinj he'
  simp only [Prod.mk.injEq] at this
  rcases hST with h | h
  · exact h this.1
  · exact h this.2

theorem eq_smul_one_of_cliffordMap_mul_eq {A : EuclideanCliffordAlgebra p} {B : EuclideanCliffordAlgebra q}
    {r : ℝ} (h : map₁ A * map₂ B = r • 1) (hB : B ≠ 0) : ∃ s : ℝ, A = s • 1 := by
  obtain ⟨T₀, hT₀⟩ : ∃ T₀, (euclideanCliffordBasis q).repr B T₀ ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hB ((euclideanCliffordBasis q).repr.injective (Finsupp.ext fun T => by simpa using hc T))
  refine ⟨(euclideanCliffordBasis p).repr A ∅, ?_⟩
  conv_lhs => rw [← (euclideanCliffordBasis p).sum_repr A]
  rw [Finset.sum_eq_single ∅ (fun S _ hS => ?_) (fun h => absurd (Finset.mem_univ _) h), euclideanCliffordBasis_empty]
  rw [(mul_eq_zero.1 (coord_mul_eq_zero_of_cliffordMap_mul_eq h (T := T₀) (Or.inl hS))).resolve_right hT₀, zero_smul]

theorem eq_smul_one_of_cliffordMap_mul_eq' {A : EuclideanCliffordAlgebra p} {B : EuclideanCliffordAlgebra q}
    {r : ℝ} (h : map₁ A * map₂ B = r • 1) (hA : A ≠ 0) : ∃ s : ℝ, B = s • 1 := by
  obtain ⟨S₀, hS₀⟩ : ∃ S₀, (euclideanCliffordBasis p).repr A S₀ ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hA ((euclideanCliffordBasis p).repr.injective (Finsupp.ext fun S => by simpa using hc S))
  refine ⟨(euclideanCliffordBasis q).repr B ∅, ?_⟩
  conv_lhs => rw [← (euclideanCliffordBasis q).sum_repr B]
  rw [Finset.sum_eq_single ∅ (fun T _ hT => ?_) (fun h => absurd (Finset.mem_univ _) h), euclideanCliffordBasis_empty]
  rw [(mul_eq_zero.1 (coord_mul_eq_zero_of_cliffordMap_mul_eq h (S := S₀) (Or.inr hT))).resolve_left hS₀, zero_smul]

variable {a b : ℝ} {k l : ℕ}

/-- `ψ̂ψ̂‾` real at `u` forces `M(u) M̄(u)` real, `u ≠ 0`. -/
theorem exists_mul_cliffordConj_of_cliffordHat (hm : 0 < p + q) (ha : 0 < a) (hb : 0 < b)
    {M : CliffordPolynomial (p + q)} (hM : M ∈ separatelyMonogenicSubmodule (firstBlock p q) (secondBlock p q) k l)
    (n : ℕ) {z : EuclideanPoint (p + q)} (hz : z ≠ 0)
    (h : ∃ r : ℝ, cliffordCoordMul (cliffordHat (biaxialWaveletSchwartz p q a b k l M n) (WithLp.toLp 2 z))
      (cliffordDagger (p + q) (cliffordHat (biaxialWaveletSchwartz p q a b k l M n) (WithLp.toLp 2 z))) =
        (r : ℂ) • cliffordC (p + q) 1) :
    ∃ s : ℝ, cliffordPolynomialRealize (p + q) M z * cliffordConj (cliffordPolynomialRealize (p + q) M z) = s • 1 := by
  obtain ⟨r, hr⟩ := h
  rw [cliffordHat_biaxialWaveletSchwartz hm ha hb hM, cliffordCoordMul_smul_cliffordC_dagger] at hr
  set c : ℝ := (2 * Real.pi) ^ (((p + q : ℕ) : ℝ) / 2) * (√a ^ (p + 2 * k) * √b ^ (q + 2 * l))⁻¹ *
    diagGaussian (biaxialWeights p q a⁻¹ b⁻¹) (WithLp.ofLp (WithLp.toLp 2 z)) with hc
  have hc0 : c ≠ 0 := by
    have := diagGaussian_pos (biaxialWeights p q a⁻¹ b⁻¹) z
    have : 0 < √a := Real.sqrt_pos.2 ha
    have : 0 < √b := Real.sqrt_pos.2 hb
    rw [hc]; positivity
  rw [Complex.normSq_mul, Complex.normSq_ofReal, map_pow, Complex.normSq_neg, Complex.normSq_I, one_pow, mul_one,
    WithLp.ofLp_toLp] at hr
  set A := CliffordAlgebra.ι (euclideanQuadraticForm (p + q)) z ^ n * cliffordPolynomialRealize (p + q) M z
  have hA : A * cliffordConj A = (r / (c * c)) • 1 := by
    apply cliffordC_injective
    have hcc : ((c * c : ℝ) : ℂ) ≠ 0 := by exact_mod_cast mul_ne_zero hc0 hc0
    rw [map_smul, ← Complex.coe_smul (r / (c * c)), ← smul_right_inj hcc, hr, smul_smul]
    congr 1
    have hcc'' : ((c : ℂ) * c) ≠ 0 := by exact_mod_cast mul_ne_zero hc0 hc0
    push_cast
    rw [mul_comm, div_mul_cancel₀ _ hcc'']
  set N := euclideanNormSq z
  have hN : N ≠ 0 := (euclideanNormSq_pos hz).ne'
  refine ⟨r / (c * c) / N ^ n, ?_⟩
  have h1 := congrArg (fun X => cliffordConj (CliffordAlgebra.ι (euclideanQuadraticForm (p + q)) z ^ n) * X *
    CliffordAlgebra.ι (euclideanQuadraticForm (p + q)) z ^ n) hA
  simp only [A, cliffordConj_mul] at h1
  rw [show ∀ u v w y x : EuclideanCliffordAlgebra (p + q), u * (v * w * (x * y)) * v = (u * v) * (w * x) * (y * v) from
    fun u v w y x => by noncomm_ring] at h1
  simp only [cliffordConj_ι_pow_mul_ι_pow, smul_mul_assoc, one_mul, mul_smul_comm, mul_one, smul_smul] at h1
  have hNn : N ^ n * N ^ n ≠ 0 := mul_ne_zero (pow_ne_zero n hN) (pow_ne_zero n hN)
  apply (smul_right_injective (EuclideanCliffordAlgebra (p + q)) hNn).eq_iff.1
  rw [h1, smul_smul]
  congr 1
  field_simp
  rfl

/-- **The converse** [BDeSS03c, p. 15]: for even `P_k, P_l ≠ 0`, `ψ̂ψ̂‾` real valued forces `P_k P̄_k` and
`P_l P̄_l` real valued. -/
theorem real_of_exists_cliffordHat_mul_dagger_polyEmbed (hm : 0 < p + q) (ha : 0 < a) (hb : 0 < b)
    {P : CliffordPolynomial p} {Q : CliffordPolynomial q}
    (hP : P ∈ homogeneousCliffordSubmodule p k) (hPm : PolynomialMonogenic P)
    (hQ : Q ∈ homogeneousCliffordSubmodule q l) (hQm : PolynomialMonogenic Q)
    (hPe : polyInvolute p P = P)
    (hP0 : ∃ x, cliffordPolynomialRealize p P x ≠ 0) (hQ0 : ∃ y, cliffordPolynomialRealize q Q y ≠ 0) (n : ℕ)
    (h : ∀ u, ∃ r : ℝ, cliffordCoordMul (cliffordHat (biaxialWaveletSchwartz p q a b k l (L P * R Q) n) u)
      (cliffordDagger (p + q) (cliffordHat (biaxialWaveletSchwartz p q a b k l (L P * R Q) n) u)) =
        (r : ℂ) • cliffordC (p + q) 1) :
    (∀ x, ∃ r : ℝ, cliffordPolynomialRealize p P x * cliffordConj (cliffordPolynomialRealize p P x) = r • 1) ∧
      (∀ y, ∃ r : ℝ, cliffordPolynomialRealize q Q y * cliffordConj (cliffordPolynomialRealize q Q y) = r • 1) := by
  have hM := polyEmbed_mul_mem hP hPm hQ hQm
  obtain ⟨hMh, -⟩ := mem_homogeneousMonogenic_of_mem_separately hM
  -- `M M̄` real everywhere
  have hall : ∀ z : EuclideanPoint (p + q), ∃ s : ℝ, cliffordPolynomialRealize (p + q) (L P * R Q) z *
      cliffordConj (cliffordPolynomialRealize (p + q) (L P * R Q) z) = s • 1 := by
    intro z
    by_cases hz : z = 0
    · subst hz
      by_cases hkl : k + l = 0
      · set v : EuclideanPoint (p + q) := Pi.single ⟨0, hm⟩ 1
        have hv : v ≠ 0 := fun h => by simpa [v] using congrFun h ⟨0, hm⟩
        have e : cliffordPolynomialRealize (p + q) (L P * R Q) 0 = cliffordPolynomialRealize (p + q) (L P * R Q) v := by
          rw [← zero_smul ℝ v, cliffordPolynomialRealize_smul_of_mem_homogeneous hMh, hkl, pow_zero, one_smul]
        rw [e]
        exact exists_mul_cliffordConj_of_cliffordHat hm ha hb hM n hv (h _)
      · exact ⟨0, by rw [cliffordPolynomialRealize_zero_of_mem_homogeneous hMh hkl, zero_mul, zero_smul]⟩
    · exact exists_mul_cliffordConj_of_cliffordHat hm ha hb hM n hz (h _)
  -- `M M̄ = map₁(P P̄) map₂(Q Q̄)`
  have hsplit : ∀ z : EuclideanPoint (p + q), cliffordPolynomialRealize (p + q) (L P * R Q) z *
      cliffordConj (cliffordPolynomialRealize (p + q) (L P * R Q) z) =
        map₁ (cliffordPolynomialRealize p P (z ∘ Fin.castAddEmb q) *
          cliffordConj (cliffordPolynomialRealize p P (z ∘ Fin.castAddEmb q))) *
        map₂ (cliffordPolynomialRealize q Q (z ∘ Fin.natAddEmb p) *
          cliffordConj (cliffordPolynomialRealize q Q (z ∘ Fin.natAddEmb p))) := by
    intro z
    have hXe : CliffordAlgebra.involute (cliffordPolynomialRealize p P (z ∘ Fin.castAddEmb q)) =
        cliffordPolynomialRealize p P (z ∘ Fin.castAddEmb q) := by
      rw [← cliffordPolynomialRealize_polyInvolute, hPe]
    set X := cliffordPolynomialRealize p P (z ∘ Fin.castAddEmb q)
    set Y := cliffordPolynomialRealize q Q (z ∘ Fin.natAddEmb p)
    have hX : CliffordAlgebra.involute (cliffordConj X) = cliffordConj X := by
      rw [cliffordConj_apply, hXe, ← CliffordAlgebra.reverse_involute, hXe]
    rw [cliffordPolynomialRealize_mul, cliffordPolynomialRealize_polyEmbed, cliffordPolynomialRealize_polyEmbed,
      cliffordConj_mul, cliffordConj_cliffordMap, cliffordConj_cliffordMap,
      show ∀ u v w y : EuclideanCliffordAlgebra (p + q), u * v * (w * y) = u * (v * w) * y from
        fun u v w y => by noncomm_ring, ← map_mul, mul_assoc, ← (commute_cliffordMap_of_involute hX (Y * cliffordConj Y)).eq,
      ← mul_assoc, ← map_mul]
  constructor
  · intro x
    obtain ⟨y₀, hy₀⟩ := hQ0
    obtain ⟨s, hs⟩ := hall (Fin.append x y₀)
    rw [hsplit, show (Fin.append x y₀ : EuclideanPoint (p + q)) ∘ Fin.castAddEmb q = x from
      funext fun i => Fin.append_left x y₀ i, show (Fin.append x y₀ : EuclideanPoint (p + q)) ∘ Fin.natAddEmb p = y₀ from
      funext fun j => Fin.append_right x y₀ j] at hs
    exact eq_smul_one_of_cliffordMap_mul_eq hs (mul_cliffordConj_ne_zero hy₀)
  · intro y
    obtain ⟨x₀, hx₀⟩ := hP0
    obtain ⟨s, hs⟩ := hall (Fin.append x₀ y)
    rw [hsplit, show (Fin.append x₀ y : EuclideanPoint (p + q)) ∘ Fin.castAddEmb q = x₀ from
      funext fun i => Fin.append_left x₀ y i, show (Fin.append x₀ y : EuclideanPoint (p + q)) ∘ Fin.natAddEmb p = y from
      funext fun j => Fin.append_right x₀ y j] at hs
    exact eq_smul_one_of_cliffordMap_mul_eq' hs (mul_cliffordConj_ne_zero hx₀)

end Converse

/-! ## The converse fails for `P_l = 0` -/

section ZeroFactor

/-- The even bivector `a₀ = e₁e₂ + e₃e₄` of `ℝ_{0,4}`. -/
def bivectorFour : EuclideanCliffordAlgebra 4 := euclideanCliffordMonomial 4 {0, 1} + euclideanCliffordMonomial 4 {2, 3}

theorem cliffordConj_bivectorFour : cliffordConj bivectorFour = -bivectorFour := by
  have hc : ∀ S : Finset (Fin 4), S.card = 2 →
      cliffordConj (euclideanCliffordMonomial 4 S) = -euclideanCliffordMonomial 4 S := by
    intro S hS
    rw [cliffordConj_euclideanCliffordMonomial, hS]
    norm_num
  rw [bivectorFour, map_add, hc _ (by decide), hc _ (by decide), neg_add]

theorem involute_bivectorFour : CliffordAlgebra.involute bivectorFour = bivectorFour := by
  rw [bivectorFour, euclideanCliffordMonomial_four_01, euclideanCliffordMonomial_four_23]
  simp [CliffordAlgebra.involute_ι]

/-- `a₀ ā₀ = 2 − 2 e₁e₂e₃e₄` is not a scalar. -/
theorem not_exists_bivectorFour_mul_cliffordConj :
    ¬ ∃ r : ℝ, bivectorFour * cliffordConj bivectorFour = r • 1 := by
  rintro ⟨r, hr⟩
  have hcomm : bivectorFour * cliffordConj bivectorFour = cliffordConj bivectorFour * bivectorFour := by
    rw [cliffordConj_bivectorFour, mul_neg, neg_mul]
  rw [hcomm, bivectorFour, cliffordConj_mul_self_monomial_four, ← euclideanCliffordMonomial_empty] at hr
  have h := congrArg (fun z => euclideanCliffordCoordinateEquiv 4 z {0, 1, 2, 3}) hr
  simp only [map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, ← euclideanCliffordBasis_eq_monomial,
    euclideanCliffordCoordinateEquiv_basis_apply] at h
  have hne : (∅ : Finset (Fin 4)) ≠ {0, 1, 2, 3} := by decide
  simp only [hne, ite_false, ite_true] at h
  norm_num at h

/-- **The "only if" needs `P_l ≠ 0`**: for `P_4 = a₀` (even, of degree `0`, `P_4 P̄_4 = 2 − 2e₁e₂e₃e₄` not real) and
`P_1 = 0` on `ℝ^{4+1}`, `ψ̂ψ̂‾ = 0` is real valued. -/
theorem not_forall_real_of_cliffordHat_zero :
    ¬ ∀ (P : CliffordPolynomial 4) (Q : CliffordPolynomial 1), P ∈ homogeneousCliffordSubmodule 4 0 →
      PolynomialMonogenic P → Q ∈ homogeneousCliffordSubmodule 1 0 → PolynomialMonogenic Q →
      polyInvolute 4 P = P → polyInvolute 1 Q = Q →
      (∀ u, ∃ r : ℝ, cliffordCoordMul (cliffordHat (biaxialWaveletSchwartz 4 1 1 1 0 0
          (polyEmbed (Fin.castAddEmb 1) P * polyEmbed (Fin.natAddEmb 4) Q) 0) u)
        (cliffordDagger (4 + 1) (cliffordHat (biaxialWaveletSchwartz 4 1 1 1 0 0
          (polyEmbed (Fin.castAddEmb 1) P * polyEmbed (Fin.natAddEmb 4) Q) 0) u)) = (r : ℂ) • cliffordC (4 + 1) 1) →
      ∀ x, ∃ r : ℝ, cliffordPolynomialRealize 4 P x * cliffordConj (cliffordPolynomialRealize 4 P x) = r • 1 := by
  intro h
  have hP : CliffordPolynomial.ofClifford bivectorFour ∈ homogeneousCliffordSubmodule 4 0 := by
    have h1 : CliffordPolynomial.ofClifford bivectorFour = bivectorFour • CliffordPolynomial.ofClifford 1 := by
      simp [CliffordPolynomial.ofClifford, CliffordPolynomial.tmul, TensorProduct.smul_tmul']
    rw [h1]
    exact Submodule.smul_mem _ _ ofClifford_one_mem_homogeneousCliffordSubmodule
  have hPe : polyInvolute 4 (CliffordPolynomial.ofClifford bivectorFour) = CliffordPolynomial.ofClifford bivectorFour := by
    change CliffordAlgebra.involute bivectorFour ⊗ₜ[ℝ] (1 : MvPolynomial (Fin 4) ℝ) = _
    rw [involute_bivectorFour]
    rfl
  have h0 := h (CliffordPolynomial.ofClifford bivectorFour) 0 hP (polynomialDirac_ofClifford _)
    (Submodule.zero_mem _)
    (by rw [PolynomialMonogenic, ← polynomialDiracLinearMap_apply, map_zero]) hPe (map_zero _) (fun u => ⟨0, by
      have hz : biaxialWaveletSchwartz 4 1 1 1 0 0 (polyEmbed (Fin.castAddEmb 1)
          (CliffordPolynomial.ofClifford bivectorFour) * polyEmbed (Fin.natAddEmb 4) 0) 0 = 0 := by
        simp [biaxialWaveletSchwartz, biaxialGaussianSchwartz]
      rw [hz]
      simp [cliffordHat, cliffordCoordMul]⟩) 0
  apply not_exists_bivectorFour_mul_cliffordConj
  simpa [CliffordPolynomial.ofClifford, CliffordPolynomial.tmul] using h0

end ZeroFactor

/-! ## The bi-axial case `M = 1` -/

section One

variable {p q : ℕ} {a b : ℝ}

theorem realize_one_mul_cliffordConj (x : EuclideanPoint (p + q)) :
    cliffordPolynomialRealize (p + q) 1 x * cliffordConj (cliffordPolynomialRealize (p + q) 1 x) =
      (fun _ => (1 : ℝ)) x • 1 := by
  rw [realize_one_eq, cliffordConj_one, mul_one, one_smul]

theorem exists_realize_one_mul_cliffordConj (x : EuclideanPoint (p + q)) :
    ∃ r : ℝ, cliffordPolynomialRealize (p + q) 1 x * cliffordConj (cliffordPolynomialRealize (p + q) 1 x) = r • 1 :=
  ⟨1, realize_one_mul_cliffordConj x⟩

theorem exists_realize_one_ne_zero : ∃ x : EuclideanPoint (p + q), cliffordPolynomialRealize (p + q) 1 x ≠ 0 :=
  ⟨0, by rw [realize_one_eq]; exact one_ne_zero⟩

/-- The bi-axial wavelets `ψ_{n,a,b}`, `n ≥ 1`, satisfy the admissibility conditions. -/
theorem cliffordSpinAdmissible_biaxialWaveletSchwartz_one (hm : 0 < p + q) (ha : 0 < a) (hb : 0 < b) {n : ℕ}
    (hn : n ≠ 0) : CliffordSpinAdmissible (biaxialWaveletSchwartz p q a b 0 0 1 n) :=
  cliffordSpinAdmissible_biaxialWaveletSchwartz hm ha hb one_mem_separately exists_realize_one_mul_cliffordConj
    (Or.inl hn)

/-- `C_{n,a,b} > 0`, `n ≥ 1`. -/
theorem cliffordSpinAdmissibility_biaxialWaveletSchwartz_one_pos (hm : 0 < p + q) (ha : 0 < a) (hb : 0 < b) {n : ℕ}
    (hn : n ≠ 0) : 0 < cliffordSpinAdmissibility (p + q) (biaxialWaveletSchwartz p q a b 0 0 1 n) :=
  cliffordSpinAdmissibility_biaxialWaveletSchwartz_pos hm ha hb one_mem_separately exists_realize_one_mul_cliffordConj
    exists_realize_one_ne_zero (Or.inl hn)

end One

/-! ## The Parseval chain, first line; the one-block CK extension -/

section Chain

variable {m : ℕ}

local notation "Eₘ" => EuclideanSpace ℝ (Fin m)
local notation "Vₘ" => CliffordCoordVec m

/-- **The Parseval chain, first line** [BDeSS03c, p. 10]: `[F, G] = C^{−1}(2π)^{−2m} ∫_{Spin} ∫ ∫₀^∞
𝓕(s 𝓕ψ‾(α s̄ξs) s̄ 𝓕f)(−z')‾ 𝓕(s 𝓕ψ‾(α s̄ξs) s̄ 𝓕g)(−z') dα/α dz' ds`. -/
theorem cliffordSpinWaveletBracket_eq_cliffordHat_chain (ψ f g : SchwartzMap Eₘ Vₘ) (C : ℝ) :
    cliffordSpinWaveletBracket m C (cliffordSpinWaveletTransform ψ f) (cliffordSpinWaveletTransform ψ g) =
      C⁻¹ • ∫ s, (∫ b, ∫ a in Set.Ioi (0 : ℝ), (((2 * Real.pi) ^ (2 * m))⁻¹ * a⁻¹ : ℝ) •
        cliffordPairingC m
          (cliffordHat (fun ξ => cliffordCoordMul (cliffordSpinConj s (cliffordDagger m
            (cliffordHat ψ (a • (spinSandwich s).symm ξ)))) (cliffordHat f ξ)) (-b))
          (cliffordHat (fun ξ => cliffordCoordMul (cliffordSpinConj s (cliffordDagger m
            (cliffordHat ψ (a • (spinSandwich s).symm ξ)))) (cliffordHat g ξ)) (-b))) ∂spinHaar m := by
  rw [cliffordSpinWaveletBracket]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
  refine integral_congr_ae (Filter.Eventually.of_forall fun b => ?_)
  refine setIntegral_congr_fun measurableSet_Ioi fun a ha => ?_
  have ha' : (0 : ℝ) < a := ha
  rw [(cliffordSpinWaveletTransform_eq_cliffordHat ψ f ha' b s).2.2,
    (cliffordSpinWaveletTransform_eq_cliffordHat ψ g ha' b s).2.2, cliffordPairingC_real_smul, smul_smul]
  congr 1
  have h1 : a ^ ((m : ℝ) / 2) * a ^ ((m : ℝ) / 2) = a ^ m := by
    rw [← Real.rpow_add ha', ← Real.rpow_natCast]; ring_nf
  have h2 : (2 * Real.pi) ^ (2 * m) = (2 * Real.pi) ^ m * (2 * Real.pi) ^ m := by ring
  rw [h2, pow_succ]
  field_simp
  rw [← h1]
  ring

end Chain

section OneBlockCK

variable {p : ℕ}

/-- **The CK extension of `e^{−a|x|²/2} P_k(x)` on `ℝᵖ`** [BDeSS03c, pp. 7, 12], which generates the one-block
polynomials: `G*(t, x) = e^{−a|x|²/2} ∑ tˡ/l! H_{l,p,a,k}(x) P_k(x)` near each `(0, x)`, in coordinates. -/
theorem exists_scaled_ckExtension (hp : p ≠ 0) (a : ℝ) {k : ℕ} {P : CliffordPolynomial p}
    (hP : P ∈ homogeneousCliffordSubmodule p k) (hPm : PolynomialMonogenic P) :
    ∃ U, IsX0NormalNhd (Set.univ : Set (EuclideanPoint p)) U ∧
      ∃ F : ℝ × EuclideanPoint p → EuclideanCliffordAlgebra p, SmoothCKMonogenicOnNhd F U ∧
        (∀ x, F (0, x) = Real.exp (-(a * euclideanNormSq x) / 2) • cliffordPolynomialRealize p P x) ∧
        ∀ x, ∃ r > 0, ∀ t : ℝ, |t| < r →
          HasSum (fun l : ℕ => (t ^ l / l.factorial) • euclideanCliffordCoordinateEquiv p
              (Real.exp (-(a * euclideanNormSq x) / 2) • (scaledCliffordHermite p a k l x * cliffordPolynomialRealize p P x)))
            (euclideanCliffordCoordinateEquiv p (F (t, x))) := by
  set f : EuclideanPoint p → EuclideanCliffordAlgebra p :=
    fun y => diagGaussian (fun _ => a) y • cliffordPolynomialRealize p P y with hf
  have han : ∀ y ∈ (Set.univ : Set (EuclideanPoint p)), HasMultiPowerSeriesAt f y := fun y _ =>
    hasMultiPowerSeriesAt_of_analyticAt (by
      simp only [hf, map_smul]
      exact (analyticAt_diagGaussian _ y).smul (analyticAt_cliffordCoordinates_realize _ y))
  obtain ⟨U, hU, F, hF, hF0⟩ := exists_isX0NormalNhd_smoothCKMonogenicOnNhd_eq hp isOpen_univ han
  refine ⟨U, hU, F, hF, fun x => by rw [hF0 x trivial, hf]; dsimp only; rw [diagGaussian_const], fun x => ?_⟩
  obtain ⟨r, hr, h⟩ := hasSum_iterate_neg_smoothDirac_of_smoothCKMonogenicOnNhd hp hU.1 hF isOpen_univ
    (fun y _ => hF0 y trivial) (Set.mem_univ x) (hU.2.1 x trivial)
  refine ⟨r, hr, fun t ht => ?_⟩
  have e : ∀ l : ℕ, (fun g => -smoothDirac g)^[l] f x = Real.exp (-(a * euclideanNormSq x) / 2) •
      (scaledCliffordHermite p a k l x * cliffordPolynomialRealize p P x) := fun l => by
    rw [hf, iterate_neg_smoothDirac_diagGaussian_smul, diagHermiteStep_const]
    dsimp only
    rw [realize_blockCreation_pow hP hPm, diagGaussian_const]
  simpa only [e] using h t ht

end OneBlockCK

end CliffordAnalysis
