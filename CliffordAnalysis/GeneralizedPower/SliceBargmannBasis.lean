/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedPower.SegalBargmannFueterSce
public import ClassicalAnalysis.Gaussian.HarmonicOscillator


/-!
# The slice Bargmann basis of `H_s`

[DDG23, Theorem 6.3, p. 18] makes `((σ/2) √π)^{−1/2} U_s : L²(ℝ) → H_s` a unitary isomorphism
(`sliceSegalBargmannLIE`, `GeneralizedPower/SegalBargmannFueterSce.lean`). Pushing the Hermite
basis through it:

* `realHermiteHilbertBasis` — the normalized Hermite functions `(√π 2ᵏ k!)^{−1/2} hₖ`, a Hilbert
  basis of the real `L²(ℝ)` (`ClassicalAnalysis/Gaussian/HarmonicOscillator.lean`);
* `sliceBargmannHilbertBasis` — **a Hilbert basis of `H_s`**, `n ≥ 1`, their images, `H_s` being
  complete as the closed range of `U_s`;
* `exists_coeFn_sliceBargmannHilbertBasis` — its `k`-th vector is, up to a positive constant, the
  class of `e^{−|x|²/2} |x|^{(1−n)/2} S_C[zᵏ e^{−z²/4}]`, by `U[hₖ] = 2^{−1/2} zᵏ e^{−z²/4}`
  (`ClassicalAnalysis/Gaussian/HermiteFunctions.lean`);
* `sliceRadon_sliceExtension_segalBargmann_hermiteFunction` — the axial transform of the Hermite
  functions, `Ř U_s hₖ = σ(S^{n−1}) GCK[2^{−1/2} x₀ᵏ e^{−x₀²/4}]` [DDG23, Theorem 6.5, p. 19], by
  `e^{Δ/2} hₖ = 2^{−1/2} xᵏ e^{−x²/4}`;
* `sliceExtension_mul_id`, `hasDerivAt_euclideanCliffordCoordinateEquiv_sliceExtension`,
  `sliceExtension_segalBargmann_harmonicOscillator` — `S_C[z F] = q S_C[F]` and
  `∂₀ S_C[F] = S_C[F′]` for `q = x₀ + x`, so **`U_s` carries `−d²/dy² + y²` to `2q ∂₀ + q² + 1`**.

So the slice extensions of the Bargmann functions `zᵏ e^{−z²/4}` are a complete orthogonal system
of `H_s` for the measure `dvₙ`; the source does not state this.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Complex

namespace CliffordAnalysis

open ClassicalAnalysis

/-- The normalized Hermite functions in the real `L²(ℝ)`. -/
def normalizedHermiteLpR (k : ℕ) : Lp ℝ 2 (volume : Measure ℝ) :=
  (√(√π * 2 ^ k * k.factorial))⁻¹ • hermiteLpR k

theorem orthonormal_normalizedHermiteLpR : Orthonormal ℝ normalizedHermiteLpR := by
  rw [orthonormal_iff_ite]
  intro j k
  simp only [normalizedHermiteLpR, real_inner_smul_left, real_inner_smul_right, inner_hermiteLpR]
  split_ifs with hjk
  · subst hjk
    have hp : 0 < √π * 2 ^ j * j.factorial := by positivity
    rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt hp.le, inv_mul_cancel₀ hp.ne']
  · rw [mul_zero, mul_zero]

/-- **The Hermite functions form a Hilbert basis of the real `L²(ℝ)`**, normalized. -/
def realHermiteHilbertBasis : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)) :=
  HilbertBasis.mkOfOrthogonalEqBot orthonormal_normalizedHermiteLpR (by
    rw [Submodule.eq_bot_iff]
    intro F hF
    refine eq_zero_of_inner_hermiteLpR fun k => ?_
    have h := Submodule.inner_right_of_mem_orthogonal
      (Submodule.subset_span (Set.mem_range_self k)) hF
    rw [normalizedHermiteLpR, real_inner_smul_left] at h
    have hp : 0 < √π * 2 ^ k * k.factorial := by positivity
    exact (mul_eq_zero.1 h).resolve_left (inv_ne_zero (Real.sqrt_pos.2 hp).ne'))

theorem coe_realHermiteHilbertBasis : ⇑realHermiteHilbertBasis = normalizedHermiteLpR :=
  HilbertBasis.coe_mkOfOrthogonalEqBot _ _

section SliceOscillator

variable {n : ℕ}

/-! ### `U_s` and the harmonic oscillator -/

/-- `x² = −|x|²` for a vector `x`. -/
theorem ι_mul_self_eq_neg_euclideanNorm_sq (x : EuclideanPoint n) :
    CliffordAlgebra.ι (euclideanQuadraticForm n) x * CliffordAlgebra.ι (euclideanQuadraticForm n) x =
      algebraMap ℝ _ (-(euclideanNorm x ^ 2)) := by
  rw [CliffordAlgebra.ι_sq_scalar, sq_euclideanNorm, euclideanNormSq]
  congr 1
  simp [euclideanQuadraticForm, QuadraticMap.weightedSumSquares_apply, Finset.sum_neg_distrib, sq]

/-- **The slice extension of `z F`**: `S_C[z F](x₀ + x) = (x₀ + x) S_C[F](x₀ + x)`. -/
theorem sliceExtension_mul_id (F : ℂ → ℂ) (p : ℝ × EuclideanPoint n) :
    sliceExtension (fun z => z * F z) p =
      (algebraMap ℝ _ p.1 + CliffordAlgebra.ι (euclideanQuadraticForm n) p.2) * sliceExtension F p := by
  have hx := ι_mul_self_eq_neg_euclideanNorm_sq p.2
  simp only [sliceExtension]
  set r := euclideanNorm p.2
  set w : ℂ := (p.1 : ℂ) + (r : ℂ) * I
  set e := CliffordAlgebra.ι (euclideanQuadraticForm n) p.2
  have hre : (w * F w).re = p.1 * (F w).re - r * (F w).im := by simp [w, Complex.mul_re]
  have him : (w * F w).im = p.1 * (F w).im + r * (F w).re := by
    simp only [w, Complex.mul_im, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, Complex.ofReal_im, Complex.I_im, Complex.add_im, Complex.mul_im]
    ring
  have hx' : e * e = (-(r ^ 2)) • (1 : EuclideanCliffordAlgebra n) := by
    rw [hx, Algebra.algebraMap_eq_smul_one]
  rw [hre, him]
  simp only [Algebra.algebraMap_eq_smul_one, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
    one_mul, mul_one, hx']
  by_cases hr : r = 0
  · have he : e = 0 := by
      have h0 : p.2 = 0 := by
        have h2 := sq_euclideanNorm p.2
        rw [show euclideanNorm p.2 = r from rfl, hr, euclideanNormSq] at h2
        funext i
        have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (p.2 i))).1
          (by linarith) i (Finset.mem_univ _)
        simpa using this
      simp [e, h0]
    simp [he, hr, smul_smul, mul_comm]
  · match_scalars <;> field_simp <;> ring

theorem euclideanCliffordCoordinateEquiv_sliceExtension (F : ℂ → ℂ) (p : ℝ × EuclideanPoint n) :
    euclideanCliffordCoordinateEquiv n (sliceExtension F p) =
      (F ((p.1 : ℂ) + (euclideanNorm p.2 : ℂ) * I)).re • euclideanCliffordCoordinateEquiv n 1 +
        ((F ((p.1 : ℂ) + (euclideanNorm p.2 : ℂ) * I)).im * (euclideanNorm p.2)⁻¹) •
          euclideanCliffordCoordinateEquiv n (CliffordAlgebra.ι (euclideanQuadraticForm n) p.2) := by
  rw [sliceExtension, map_add, map_smul, Algebra.algebraMap_eq_smul_one, map_smul]

/-- **The `x₀`-derivative of a slice extension**, in coordinates: for `F` entire,
`∂₀ S_C[F](x₀ + x) = S_C[F′](x₀ + x)`. -/
theorem hasDerivAt_euclideanCliffordCoordinateEquiv_sliceExtension {F : ℂ → ℂ}
    (hF : Differentiable ℂ F) (t₀ : ℝ) (x : EuclideanPoint n) :
    HasDerivAt (fun t => euclideanCliffordCoordinateEquiv n (sliceExtension F (t, x)))
      (euclideanCliffordCoordinateEquiv n (sliceExtension (deriv F) (t₀, x))) t₀ := by
  set c : ℂ := (euclideanNorm x : ℂ) * I
  have hd : HasDerivAt (fun w : ℂ => F (w + c)) (deriv F (t₀ + c)) (t₀ : ℂ) :=
    ((hF _).hasDerivAt).comp _ ((hasDerivAt_id _).add_const c) |>.congr_deriv (by simp)
  have hre := hd.real_of_complex
  have him : HasDerivAt (fun t : ℝ => (F (t + c)).im) (deriv F (t₀ + c)).im t₀ := by
    have h2 := (hd.const_mul (-I)).real_of_complex
    simpa [Complex.mul_re] using h2
  have h := (hre.smul_const (euclideanCliffordCoordinateEquiv n 1)).add
    ((him.mul_const (euclideanNorm x)⁻¹).smul_const
      (euclideanCliffordCoordinateEquiv n (CliffordAlgebra.ι (euclideanQuadraticForm n) x)))
  simp only [euclideanCliffordCoordinateEquiv_sliceExtension]
  exact h

/-- **`U_s` carries the harmonic oscillator to `2q ∂₀ + q² + 1`**, `q = x₀ + x`: for `f` as in
`segalBargmann_harmonicOscillator`, `U_s[−f″ + y² f] = q² U_s[f] + 2q S_C[U[f]′] + U_s[f]`, where
`S_C[U[f]′] = ∂₀ U_s[f]` (`hasDerivAt_euclideanCliffordCoordinateEquiv_sliceExtension`). -/
theorem sliceExtension_segalBargmann_harmonicOscillator {f f₁ f₂ : ℝ → ℝ} (hf : MemLp f 2 volume)
    (hf₁ : MemLp f₁ 2 volume) (hf₂ : MemLp f₂ 2 volume) (hd₁ : ∀ y, HasDerivAt f (f₁ y) y)
    (hd₂ : ∀ y, HasDerivAt f₁ (f₂ y) y) (hy : MemLp (fun y => y * f y) 2 volume)
    (hyy : MemLp (fun y => y * (y * f y)) 2 volume) (p : ℝ × EuclideanPoint n) :
    sliceExtension (segalBargmann (fun y => -f₂ y + y * (y * f y))) p =
      (algebraMap ℝ _ p.1 + CliffordAlgebra.ι (euclideanQuadraticForm n) p.2) *
          ((algebraMap ℝ _ p.1 + CliffordAlgebra.ι (euclideanQuadraticForm n) p.2) *
            sliceExtension (segalBargmann f) p) +
        (2 : ℝ) • ((algebraMap ℝ _ p.1 + CliffordAlgebra.ι (euclideanQuadraticForm n) p.2) *
          sliceExtension (deriv (segalBargmann f)) p) +
        sliceExtension (segalBargmann f) p := by
  have hU : segalBargmann (fun y => -f₂ y + y * (y * f y)) = (fun z =>
      z * (z * segalBargmann f z)) + ((fun z => ((2 : ℝ) : ℂ) * (z * deriv (segalBargmann f) z)) +
        segalBargmann f) := funext fun z => by
    rw [segalBargmann_harmonicOscillator hf hf₁ hf₂ hd₁ hd₂ hy hyy]
    simp only [Pi.add_apply]; push_cast; ring
  rw [hU, sliceExtension_add, sliceExtension_add, sliceExtension_real_smul,
    sliceExtension_mul_id (fun z => z * segalBargmann f z), sliceExtension_mul_id,
    sliceExtension_mul_id, add_assoc]

end SliceOscillator

variable (n : ℕ) [NeZero n]

instance : CompleteSpace (sliceBargmannSpace n) := by
  have h := isClosed_range_sliceSegalBargmannLp (n := n)
  rw [← LinearMap.coe_range, range_sliceSegalBargmannLp] at h
  exact h.completeSpace_coe

/-- **The slice Bargmann basis of `H_s`** [DDG23, Theorem 6.3, p. 18]: the images under the unitary
`((σ/2) √π)^{−1/2} U_s` of the normalized Hermite functions, a Hilbert basis of `H_s`. -/
def sliceBargmannHilbertBasis : HilbertBasis ℕ ℝ (sliceBargmannSpace n) :=
  HilbertBasis.mkOfOrthogonalEqBot
    (orthonormal_normalizedHermiteLpR.comp_linearIsometryEquiv (sliceSegalBargmannLIE n)) (by
    rw [Submodule.eq_bot_iff]
    intro G hG
    have h0 : (sliceSegalBargmannLIE n).symm G = 0 := by
      refine realHermiteHilbertBasis.repr.injective ?_
      ext k
      rw [map_zero, lp.coeFn_zero, Pi.zero_apply, HilbertBasis.repr_apply_apply,
        coe_realHermiteHilbertBasis]
      have h := Submodule.inner_right_of_mem_orthogonal
        (Submodule.subset_span (Set.mem_range_self k)) hG
      rw [Function.comp_apply, ← (sliceSegalBargmannLIE n).inner_map_map,
        LinearIsometryEquiv.apply_symm_apply] at *
      simpa using h
    simpa using congrArg (sliceSegalBargmannLIE n) h0)

theorem coe_sliceBargmannHilbertBasis :
    ⇑(sliceBargmannHilbertBasis n) = (sliceSegalBargmannLIE n) ∘ normalizedHermiteLpR :=
  HilbertBasis.coe_mkOfOrthogonalEqBot _ _

/-- **The slice Bargmann basis is `S_C[zᵏ e^{−z²/4}]`, weighted**: the `k`-th basis vector of
`H_s` is the class of `c e^{−|x|²/2} |x|^{(1−n)/2} S_C[zᵏ e^{−z²/4}]` for a constant `c > 0`. -/
theorem exists_coeFn_sliceBargmannHilbertBasis (k : ℕ) :
    ∃ c : ℝ, 0 < c ∧
      ((sliceBargmannHilbertBasis n k : sliceBargmannSpace n) :
        Lp (EuclideanSpace ℝ (Finset (Fin n))) 2 (volume : Measure (ℝ × EuclideanPoint n))) =ᵐ[volume]
        fun p => c • (sliceBargmannWeight n p.2 •
          cliffordCoeffVector (sliceExtension (bargmannMonomial k) p)) := by
  set κ : ℝ := (sphereMeasure n).real Set.univ / 2 * Real.sqrt Real.pi
  have hκ : 0 < κ := sliceSegalBargmannLp_const_pos
  set a : ℝ := (√(√π * 2 ^ k * k.factorial))⁻¹
  have ha : 0 < a := inv_pos.2 (Real.sqrt_pos.2 (by positivity))
  refine ⟨(Real.sqrt κ)⁻¹ * (a * (√2)⁻¹), by positivity, ?_⟩
  rw [coe_sliceBargmannHilbertBasis, Function.comp_apply]
  change (((Real.sqrt κ)⁻¹ • sliceSegalBargmannLp n (normalizedHermiteLpR k) :
    Lp (EuclideanSpace ℝ (Finset (Fin n))) 2 (volume : Measure (ℝ × EuclideanPoint n))) :
      ℝ × EuclideanPoint n → _) =ᵐ[volume] _
  have hU : segalBargmann (normalizedHermiteLpR k) = fun z => ((a * (√2)⁻¹ : ℝ) : ℂ) *
      bargmannMonomial k z := funext fun z => by
    have hae : (normalizedHermiteLpR k : ℝ → ℝ) =ᵐ[volume] a • hermiteFunction k := by
      filter_upwards [Lp.coeFn_smul a (hermiteLpR k), (memLp_hermiteFunction k).coeFn_toLp]
        with y h1 h2
      rw [normalizedHermiteLpR, h1, Pi.smul_apply, Pi.smul_apply]
      change a • ((memLp_hermiteFunction k).toLp _ : ℝ → ℝ) y = _
      rw [h2]
    rw [segalBargmann_congr_ae hae, segalBargmann_smul, segalBargmann_hermiteFunction]
    push_cast; ring
  filter_upwards [Lp.coeFn_smul (Real.sqrt κ)⁻¹ (sliceSegalBargmannLp n (normalizedHermiteLpR k)),
    MemLp.coeFn_toLp (memLp_sliceBargmannFunction (NeZero.ne n)
      (Lp.memLp (normalizedHermiteLpR k)))] with p h1 h2
  rw [h1, Pi.smul_apply]
  change (Real.sqrt κ)⁻¹ • ((memLp_sliceBargmannFunction (NeZero.ne n)
      (Lp.memLp (normalizedHermiteLpR k))).toLp _ : ℝ × EuclideanPoint n → _) p = _
  rw [h2, sliceBargmannFunction_eq, hU, sliceExtension_real_smul, cliffordCoeffVector_smul]
  module

omit [NeZero n] in
/-- **The axial coherent state transform of the Hermite functions** [DDG23, Theorem 6.5, p. 19]:
`Ř U_s hₖ = σ(S^{n−1}) GCK[2^{−1/2} x₀ᵏ e^{−x₀²/4}]` on `ℝ^{n+1}`, in coordinates, `n ≥ 1`. -/
theorem sliceRadon_sliceExtension_segalBargmann_hermiteFunction (hn : n ≠ 0) (k : ℕ)
    (p : ℝ × EuclideanPoint n) :
    euclideanCliffordCoordinateEquiv n
        (sliceRadon (sliceExtension (segalBargmann (hermiteFunction k))) p) =
      (sphereMeasure n).real Set.univ • euclideanCliffordCoordinateEquiv n
        (generalizedCKAnalytic (fun s : ℝ => ((√2)⁻¹ * s ^ k * Real.exp (-(s ^ 2) / 4)) •
          euclideanCliffordCoordinateEquiv n 1) p) := by
  rw [sliceRadon_sliceExtension_segalBargmann hn (memLp_hermiteFunction k)]
  simp_rw [heatSemigroup_hermiteFunction]

end CliffordAnalysis
