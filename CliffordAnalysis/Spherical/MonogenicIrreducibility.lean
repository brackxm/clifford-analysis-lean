/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
import CliffordAnalysis.Spherical.Irreducibility
import CliffordAnalysis.Spherical.SpinSurjective
import CliffordAnalysis.Spherical.MonogenicKernel
import CliffordAnalysis.Spherical.HilbertSumActions
import CliffordAnalysis.Euclidean.Centre

/-!
# The `Spin(n)`-module `M_k`: generation by the monogenic part of any harmonic

[BDS10, §4, eq. (6)] states, for the complex Clifford algebra `ℂ_m` and a spinor space `S`, that
each spinor-valued `M_k(ℝ^m; S)` is an irreducible `Pin(m)`-module under
`[L(s) P](X) = s P(ŝ⁻¹ X s)`; it gives no proof.  The library's `M_k` is `Cl_{0,n}`-valued, and
right multiplication by `Cl_{0,n}` commutes with `L(s) f(x) = s f(s̄ x s)` [DSS92, II.1.11.1,
p. 208], so `M_k` is never irreducible as a real representation; the faithful questions concern
the `Spin(n)`-invariant **right `Cl_{0,n}`-submodules** of `M_k`.  This file proves:

* `eq_homogeneousMonogenicRightSubmodule_of_spin_invariant` — **generation**, `n ≥ 3`: an
  `L`-invariant right submodule of `M_k` containing `Ψ h = ((k + n − 2) − Γ) h`, the monogenic
  part (`(2k + n − 2) P(k) h`, [DSS92, II.1.3, Corollary 1.3.3, p. 164]) of one nonzero real
  harmonic `h` of degree `k`, is all of `M_k`; also for real subspaces closed under right
  multiplication (`eq_homogeneousMonogenicSubmodule_of_spin_invariant`), and with `Ψ h` the
  monogenic zonal kernel `K_k(·, η)`
  (`eq_homogeneousMonogenicSubmodule_of_spin_invariant_of_kernel`): `M_k` is generated, as an
  invariant right module, by `K_k(·, η)`.
* `exists_spin_invariant_rightSubmodule_ne_of_mod_four_eq_three` — **the hypothesis cannot simply
  be dropped**: for `n ≡ 3 (mod 4)` the central idempotents `(1 ± e_N)/2` of `Cl_{0,n}` split
  `M_k` into two nonzero invariant right submodules, so "every nonzero invariant right submodule is
  `M_k`" is false there; the irreducibility of the source belongs to spinor-valued `M_k(S)`.
* `eq_top_of_specialOrthogonal_invariant` — on the way, **`H_k` is an irreducible representation
  of `SO(n)`**, `n ≥ 3`, the rotation version of `eq_top_of_orthogonal_invariant`
  (`Spherical/Irreducibility.lean`), since `Spin(n)` reaches only `SO(n)`.

## The argument

`L(s)` on a real polynomial is `L(s) p = (p ∘ A_s) s` (`spinActionLinear_ofMvPolynomial`), and
`Γ` commutes with `L(s)` and with right multiplication, so `L(s) Ψ(p) = Ψ(p ∘ A_s) s`.  For an
invariant right submodule `V`, the harmonics `p` with `Ψ p ∈ V` therefore form a subspace of
`H_k` invariant under every `A_s`, that is under `SO(n)` (`exists_spinOrthogonal_eq`), nonzero by
hypothesis, hence all of `H_k`.  Every `M ∈ M_k` has real harmonic coordinates `M_T`, and
`(2k + n − 2) M = ((k + n − 2) − Γ) M = ∑_T Ψ(M_T) e_T ∈ V`.

The `SO(n)` irreducibility repeats the zonal argument of `Spherical/Irreducibility.lean` with
rotations: `SO(n)` is transitive on `S^{n−1}` and a harmonic invariant under the rotations fixing a
pole is invariant under every `A ∈ O(n)` fixing it, because `A` agrees at two points with a
rotation (`exists_det_one_apply_eq_apply`: follow `A` by a reflection in a hyperplane through
both images, which exists for `n ≥ 3`).

## What is not here

Irreducibility itself: the step from a nonzero invariant `V` to some `Ψ h ∈ V`, which can hold at
most for `n ≡ 1, 2 (mod 4)` (for `n ≡ 0` the idempotents `(1 ± e_N)/2` commute with `Spin(n)`).  Nor
the spinor-valued `M_k(S)`, the reflections of `Pin(n)`, the inequivalence of the `M_k` for
different `k`, or `n ≤ 2`.

See the reference key in `references.md`.
-/

noncomputable section

open MeasureTheory InnerProductSpace

namespace CliffordAnalysis

variable {n : ℕ}

/-! ## `SO(n)` on the sphere -/

/-- **Two vectors of `ℝⁿ`, `n ≥ 3`, have a common unit normal**: a unit `w` with
`⟨w, y⟩ = ⟨w, z⟩ = 0`, in coordinates. -/
theorem exists_unit_orthogonal_pair (hn : 3 ≤ n) (y z : EuclideanSpace ℝ (Fin n)) :
    ∃ w : Fin n → ℝ, ∑ k, w k ^ 2 = 1 ∧ ∑ k, w k * y k = 0 ∧ ∑ k, w k * z k = 0 := by
  classical
  set K : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
    Submodule.span ℝ ((({y, z} : Finset (EuclideanSpace ℝ (Fin n)))) : Set _)
  have hK : Module.finrank ℝ K ≤ 2 :=
    (finrank_span_finset_le_card _).trans (Finset.card_le_two)
  have hKperp : Kᗮ ≠ ⊥ := by
    intro h
    have h1 := Submodule.finrank_add_finrank_orthogonal K
    rw [h, finrank_bot, add_zero, finrank_euclideanSpace, Fintype.card_fin] at h1
    omega
  obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hKperp
  have hnu : ‖u‖ ≠ 0 := norm_ne_zero_iff.2 hu0
  have horth : ∀ v ∈ ({y, z} : Finset (EuclideanSpace ℝ (Fin n))), ∑ k, u k * v k = 0 :=
    fun v hv => by
      have h := Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span hv) hu
      rw [real_inner_euclideanSpace_eq_sum] at h
      rw [← h]
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  refine ⟨fun k => ‖u‖⁻¹ * u k, ?_, ?_, ?_⟩
  · have h := EuclideanSpace.real_norm_sq_eq u
    simp only [mul_pow, ← Finset.mul_sum, ← h, inv_pow]
    exact inv_mul_cancel₀ (pow_ne_zero 2 hnu)
  · simp only [mul_assoc, ← Finset.mul_sum, horth y (by simp), mul_zero]
  · simp only [mul_assoc, ← Finset.mul_sum, horth z (by simp), mul_zero]

/-- A reflection in `w^⊥` fixes the points of the sphere in `w^⊥`. -/
theorem orthogonalSphereHomeomorph_reflectionOrthogonal {w : Fin n → ℝ}
    (hw : ∑ k, w k ^ 2 = 1) {ζ : unitSphere n}
    (hwζ : ∑ k, w k * (ζ : EuclideanSpace ℝ (Fin n)) k = 0) :
    orthogonalSphereHomeomorph (reflectionOrthogonal hw) ζ = ζ := by
  refine Subtype.ext ((euclideanSpaceEquiv n).injective ?_)
  rw [euclideanSpaceEquiv_orthogonalSphereHomeomorph, orthogonalMatrix_reflectionOrthogonal]
  funext j
  rw [linearSubstMap_apply]
  simp only [euclideanSpaceEquiv_apply_coord, reflectionMatrix, sub_mul, Finset.sum_sub_distrib,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, mul_assoc,
    ← Finset.mul_sum, hwζ, mul_zero, sub_zero]

/-- The determinant of `A⁻¹` is that of `A`, for the values `±1`; here, `det A = 1`. -/
theorem det_inv_orthogonal_eq_one {A : Matrix.orthogonalGroup (Fin n) ℝ}
    (hA : (A : Matrix (Fin n) (Fin n) ℝ).det = 1) :
    ((A⁻¹ : Matrix.orthogonalGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ).det = 1 := by
  have h := congrArg (fun B : Matrix.orthogonalGroup (Fin n) ℝ =>
    (B : Matrix (Fin n) (Fin n) ℝ).det) (inv_mul_cancel A)
  simp only [Submonoid.coe_mul, Matrix.det_mul, hA, mul_one, OneMemClass.coe_one,
    Matrix.det_one] at h
  exact h

/-- **Correcting the determinant**: for `n ≥ 3`, `A ∈ O(n)` and two points `ξ`, `ζ` of the sphere,
some `B ∈ SO(n)` agrees with `A` at both: `B ξ = A ξ`, `B ζ = A ζ`.  If `det A = −1`, follow `A` by
the reflection in a hyperplane through `A ξ` and `A ζ`. -/
theorem exists_det_one_apply_eq_apply (hn : 3 ≤ n) (A : Matrix.orthogonalGroup (Fin n) ℝ)
    (ξ ζ : unitSphere n) :
    ∃ B : Matrix.orthogonalGroup (Fin n) ℝ, (B : Matrix (Fin n) (Fin n) ℝ).det = 1 ∧
      orthogonalSphereHomeomorph B ξ = orthogonalSphereHomeomorph A ξ ∧
      orthogonalSphereHomeomorph B ζ = orthogonalSphereHomeomorph A ζ := by
  rcases det_orthogonalGroup_eq_one_or A with hdet | hdet
  · exact ⟨A, hdet, rfl, rfl⟩
  obtain ⟨w, hw, h1, h2⟩ := exists_unit_orthogonal_pair hn
    (orthogonalSphereHomeomorph A ξ : EuclideanSpace ℝ (Fin n))
    (orthogonalSphereHomeomorph A ζ)
  refine ⟨reflectionOrthogonal hw * A, ?_, ?_, ?_⟩
  · rw [Submonoid.coe_mul, Matrix.det_mul, hdet]
    change (Matrix.of (reflectionMatrix w)).det * -1 = 1
    rw [det_reflectionMatrix hw]
    norm_num
  · rw [orthogonalSphereHomeomorph_mul, orthogonalSphereHomeomorph_reflectionOrthogonal hw h1]
  · rw [orthogonalSphereHomeomorph_mul, orthogonalSphereHomeomorph_reflectionOrthogonal hw h2]

/-- **`SO(n)` is transitive on the sphere**, `n ≥ 3`. -/
theorem exists_det_one_apply_eq (hn : 3 ≤ n) (ω η : unitSphere n) :
    ∃ A : Matrix.orthogonalGroup (Fin n) ℝ, (A : Matrix (Fin n) (Fin n) ℝ).det = 1 ∧
      orthogonalSphereHomeomorph A ω = η := by
  obtain ⟨A, hA, -⟩ := exists_orthogonal_apply_eq ω η
  obtain ⟨B, hB, hBω, -⟩ := exists_det_one_apply_eq_apply hn A ω ω
  exact ⟨B, hB, hBω.trans hA⟩

/-! ## `H_k` is irreducible under `SO(n)`, `n ≥ 3` -/

/-- The orthogonal projection onto an `SO(n)`-invariant subspace of `H_k` commutes with `SO(n)`. -/
theorem starProjection_sphericalHarmonicOrthogonal_of_det {k : ℕ}
    (V : Submodule ℝ (sphericalHarmonicLp n k)) [V.HasOrthogonalProjection]
    (hV : ∀ A : Matrix.orthogonalGroup (Fin n) ℝ, (A : Matrix (Fin n) (Fin n) ℝ).det = 1 →
      ∀ f ∈ V, sphericalHarmonicOrthogonal k A f ∈ V)
    {A : Matrix.orthogonalGroup (Fin n) ℝ} (hA : (A : Matrix (Fin n) (Fin n) ℝ).det = 1)
    (x : sphericalHarmonicLp n k) :
    V.starProjection (sphericalHarmonicOrthogonal k A x) =
      sphericalHarmonicOrthogonal k A (V.starProjection x) := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (hV A hA _ (V.starProjection_apply_mem x)) fun w hw => ?_
  rw [← sphericalHarmonicOrthogonal_sub, ← sphericalHarmonicOrthogonal_inv k A w,
    inner_sphericalHarmonicOrthogonal]
  exact Submodule.starProjection_inner_eq_zero x _ (hV A⁻¹ (det_inv_orthogonal_eq_one hA) w hw)

/-- **Invariance about a pole under `SO(n)` is invariance under `O(n)`**, `n ≥ 3`: a function on
the sphere invariant under the rotations of determinant `1` fixing `ξ` is invariant under every
`A ∈ O(n)` fixing `ξ`. -/
theorem invariant_of_det_one_invariant (hn : 3 ≤ n) {Y : unitSphere n → ℝ} {ξ : unitSphere n}
    (hY : ∀ A : Matrix.orthogonalGroup (Fin n) ℝ, (A : Matrix (Fin n) (Fin n) ℝ).det = 1 →
      orthogonalSphereHomeomorph A ξ = ξ → ∀ ζ, Y (orthogonalSphereHomeomorph A ζ) = Y ζ)
    (A : Matrix.orthogonalGroup (Fin n) ℝ) (hA : orthogonalSphereHomeomorph A ξ = ξ)
    (ζ : unitSphere n) : Y (orthogonalSphereHomeomorph A ζ) = Y ζ := by
  obtain ⟨B, hB, hBξ, hBζ⟩ := exists_det_one_apply_eq_apply hn A ξ ζ
  rw [← hBζ]
  exact hY B hB (hBξ.trans hA) ζ

/-- **The spherical harmonics of degree `k` are an irreducible representation of `SO(n)`**,
`n ≥ 3`: a nonzero subspace of `H_k` invariant under every rotation of determinant `1` is all of
`H_k`.  The argument of `eq_top_of_orthogonal_invariant_of_profile`, with `SO(n)` transitive on
the sphere (`exists_det_one_apply_eq`) and its stabilizers giving the same invariant harmonics as
those of `O(n)` (`invariant_of_det_one_invariant`). -/
theorem eq_top_of_specialOrthogonal_invariant (hn : 3 ≤ n) {k : ℕ}
    (V : Submodule ℝ (sphericalHarmonicLp n k))
    (hV : ∀ A : Matrix.orthogonalGroup (Fin n) ℝ, (A : Matrix (Fin n) (Fin n) ℝ).det = 1 →
      ∀ f ∈ V, sphericalHarmonicOrthogonal k A f ∈ V)
    (hV0 : V ≠ ⊥) : V = ⊤ := by
  set P : ℝ → ℝ := fun t => (gegenbauerPolynomial (((n : ℝ) - 2) / 2) k).eval t /
    (gegenbauerPolynomial (((n : ℝ) - 2) / 2) k).eval 1
  have hP : ∀ ω : unitSphere n, ∀ Y ∈ sphericalHarmonicSubmodule n k,
      (∀ A : Matrix.orthogonalGroup (Fin n) ℝ, (A : Matrix (Fin n) (Fin n) ℝ).det = 1 →
        orthogonalSphereHomeomorph A ω = ω → ∀ ζ, Y (orthogonalSphereHomeomorph A ζ) = Y ζ) →
      ∀ ζ, Y ζ = Y ω * P (inner ℝ (ζ : EuclideanSpace ℝ (Fin n)) ω) := fun ω Y hY hinv ζ => by
    rw [eq_gegenbauerPolynomial_of_invariant hn hY ω
      (invariant_of_det_one_invariant hn hinv) ζ]
  set W : unitSphere n → sphericalHarmonicLp n k := fun ω => V.starProjection (zonalHarmonic n k ω)
  have hW : ∀ A : Matrix.orthogonalGroup (Fin n) ℝ, (A : Matrix (Fin n) (Fin n) ℝ).det = 1 →
      ∀ ω,
      sphericalHarmonicOrthogonal k A (W ω) = W (orthogonalSphereHomeomorph A ω) :=
    fun A hA ω => by
      simp only [W]
      rw [← starProjection_sphericalHarmonicOrthogonal_of_det V hV hA,
        sphericalHarmonicOrthogonal_zonalHarmonic]
  have hrep : ∀ ω, ∀ f ∈ V, sphericalHarmonicEval n k ω f = inner ℝ (W ω) f := fun ω f hf => by
    rw [← inner_zonalHarmonic]
    have h0 := Submodule.starProjection_inner_eq_zero (zonalHarmonic n k ω) f hf
    rw [inner_sub_left] at h0
    linarith
  obtain ⟨ω, hω⟩ : ∃ ω, W ω ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hV0
    rw [Submodule.eq_bot_iff]
    intro f hf
    exact eq_zero_of_sphericalHarmonicEval_eq_zero fun ζ => by
      rw [hrep ζ f hf, hall ζ, inner_zero_left]
  set Y : unitSphere n → ℝ := fun ζ => sphericalHarmonicEval n k ζ (W ω)
  have hY : ∀ ζ, Y ζ = Y ω * P (inner ℝ (ζ : EuclideanSpace ℝ (Fin n)) ω) := by
    refine hP ω Y ?_ fun A hA hAω ζ => ?_
    · obtain ⟨p, hp, hpY⟩ := exists_sphericalHarmonicEval_eq k (W ω)
      exact ⟨p, hp, funext fun ζ => (hpY ζ).symm⟩
    · have hstab : orthogonalSphereHomeomorph A⁻¹ ω = ω := by
        conv_lhs => rw [← hAω]
        rw [← orthogonalSphereHomeomorph_mul, inv_mul_cancel, orthogonalSphereHomeomorph_one]
      have h1 : sphericalHarmonicOrthogonal k A⁻¹ (W ω) = W ω := by
        rw [hW _ (det_inv_orthogonal_eq_one hA), hstab]
      simp only [Y]
      conv_rhs => rw [← h1]
      rw [sphericalHarmonicEval_sphericalHarmonicOrthogonal, inv_inv]
  set Z : unitSphere n → ℝ := fun ζ => zonalKernel n k ω ζ
  have hZ : ∀ ζ, Z ζ = Z ω * P (inner ℝ (ζ : EuclideanSpace ℝ (Fin n)) ω) := by
    refine hP ω Z ?_ fun A _ hA ζ => ?_
    · obtain ⟨p, hp, hpY⟩ := exists_sphericalHarmonicEval_eq k (zonalHarmonic n k ω)
      exact ⟨p, hp, funext fun ζ => (hpY ζ).symm⟩
    · simp only [Z]
      conv_lhs => rw [← hA]
      exact zonalKernel_orthogonalSphereHomeomorph k A ω ζ
  have hZω : Z ω ≠ 0 := by
    intro h0
    apply hω
    have hZ0 : zonalHarmonic n k ω = 0 :=
      eq_zero_of_sphericalHarmonicEval_eq_zero fun ζ => by
        change Z ζ = 0
        rw [hZ ζ, h0, zero_mul]
    simp only [W, hZ0, map_zero]
  set t : ℝ := Y ω / Z ω
  have hWZ : W ω = t • zonalHarmonic n k ω := by
    rw [← sub_eq_zero]
    refine eq_zero_of_sphericalHarmonicEval_eq_zero fun ζ => ?_
    rw [map_sub, map_smul, smul_eq_mul]
    change Y ζ - t * Z ζ = 0
    rw [hY ζ, hZ ζ]
    simp only [t]
    field_simp
    ring
  have ht : t ≠ 0 := fun h0 => hω (by rw [hWZ, h0, zero_smul])
  have hZmem : zonalHarmonic n k ω ∈ V := by
    have : zonalHarmonic n k ω = t⁻¹ • W ω := by
      rw [hWZ, smul_smul, inv_mul_cancel₀ ht, one_smul]
    rw [this]
    exact V.smul_mem _ (V.starProjection_apply_mem _)
  have hZall : ∀ η, zonalHarmonic n k η ∈ V := fun η => by
    obtain ⟨A, hA, hAη⟩ := exists_det_one_apply_eq hn ω η
    rw [← hAη, ← sphericalHarmonicOrthogonal_zonalHarmonic]
    exact hV A hA _ hZmem
  rw [eq_top_iff]
  intro f _
  have hg : f - V.starProjection f = 0 := eq_zero_of_sphericalHarmonicEval_eq_zero fun η => by
    rw [← inner_zonalHarmonic, real_inner_comm]
    exact Submodule.starProjection_inner_eq_zero f _ (hZall η)
  rw [sub_eq_zero] at hg
  rw [hg]
  exact V.starProjection_apply_mem f

/-! ## The `Spin` action on the monogenic parts of scalar harmonics -/

/-- **`L(s)` on a real polynomial**: `L(s) p = (p ∘ A_s) s`, the rotated polynomial with `s` on
the right, `A_s = spinOrthogonal s`. -/
theorem spinActionLinear_ofMvPolynomial (s : spinGroup (euclideanQuadraticForm n))
    (p : MvPolynomial (Fin n) ℝ) :
    spinActionLinear s (CliffordPolynomial.ofMvPolynomial p) =
      polynomialRightMul (s : EuclideanCliffordAlgebra n)
        (CliffordPolynomial.ofMvPolynomial (scalarOrthogonalAction (spinOrthogonal s)⁻¹ p)) := by
  rw [spinActionLinear_apply, CliffordPolynomial.ofMvPolynomial, cliffordLinearSubst_tmul,
    scalarOrthogonalAction_apply, inv_inv, orthogonalMatrix_spinOrthogonal,
    CliffordPolynomial.ofMvPolynomial, polynomialRightMul_tmul, one_mul]
  change (s : EuclideanCliffordAlgebra n) • ((1 : EuclideanCliffordAlgebra n) ⊗ₜ[ℝ] _) =
    (s : EuclideanCliffordAlgebra n) ⊗ₜ[ℝ] _
  rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]

/-- `c − Γ` commutes with the `Spin` action. -/
theorem polynomialAngularShift_spinActionLinear (c : ℝ) (s : spinGroup (euclideanQuadraticForm n))
    (P : CliffordPolynomial n) :
    polynomialAngularShift n c (spinActionLinear s P) =
      spinActionLinear s (polynomialAngularShift n c P) := by
  rw [polynomialAngularShift_apply, polynomialAngularShift_apply, map_sub, map_smul,
    polynomialAngular_spinActionLinear]

/-- **The monogenic part of a real polynomial**, unnormalized: `p ↦ ((k + n − 2) − Γ) p`, which on
a real harmonic `h` of degree `k` is `(2k + n − 2) P(k) h`, `P(k)` the projection of `H_k` onto
`M_k` [DSS92, II.1.3, Corollary 1.3.3, p. 164] (`polynomialAngularShift_mem_homogeneousMonogenic`).
-/
def scalarMonogenicPart (n k : ℕ) : MvPolynomial (Fin n) ℝ →ₗ[ℝ] CliffordPolynomial n :=
  polynomialAngularShift n ((k + n - 2 : ℝ)) ∘ₗ ofMvPolynomialLinearMap n

/-- Unfolding `scalarMonogenicPart`. -/
theorem scalarMonogenicPart_apply (k : ℕ) (p : MvPolynomial (Fin n) ℝ) :
    scalarMonogenicPart n k p =
      polynomialAngularShift n ((k + n - 2 : ℝ)) (CliffordPolynomial.ofMvPolynomial p) :=
  rfl

/-- **The monogenic parts in an invariant right submodule are rotation invariant**: if `V` is
invariant under `L(s)` and right multiplication and contains the monogenic part of `p`, it
contains that of `p ∘ A_s`, since `L(s) Ψ(p) = Ψ(p ∘ A_s) s`. -/
theorem scalarMonogenicPart_scalarOrthogonalAction_mem {V : Submodule ℝ (CliffordPolynomial n)}
    (hL : ∀ s : spinGroup (euclideanQuadraticForm n), ∀ f ∈ V, spinActionLinear s f ∈ V)
    (hR : ∀ a : EuclideanCliffordAlgebra n, ∀ f ∈ V, polynomialRightMul a f ∈ V) {k : ℕ}
    {p : MvPolynomial (Fin n) ℝ} (hp : scalarMonogenicPart n k p ∈ V)
    (s : spinGroup (euclideanQuadraticForm n)) :
    scalarMonogenicPart n k (scalarOrthogonalAction (spinOrthogonal s)⁻¹ p) ∈ V := by
  have h1 : spinActionLinear s (scalarMonogenicPart n k p) =
      polynomialRightMul (s : EuclideanCliffordAlgebra n)
        (scalarMonogenicPart n k (scalarOrthogonalAction (spinOrthogonal s)⁻¹ p)) := by
    rw [scalarMonogenicPart_apply, scalarMonogenicPart_apply,
      ← polynomialAngularShift_spinActionLinear, spinActionLinear_ofMvPolynomial,
      polynomialAngularShift_polynomialRightMul]
  have h2 := hR (star (s : EuclideanCliffordAlgebra n)) _ (hL s _ hp)
  rwa [h1, ← polynomialRightMul_mul, spinGroup.mul_star_self_of_mem s.2,
    polynomialRightMul_one] at h2

/-- Restriction to `L²(σ)` is injective on the real harmonics of degree `k`, `n ≥ 1`. -/
theorem eq_of_sphereRestrictLp_eq (hn : 0 < n) {k : ℕ} {p q : MvPolynomial (Fin n) ℝ}
    (hp : p ∈ scalarHarmonicSubmodule n k) (hq : q ∈ scalarHarmonicSubmodule n k)
    (h : sphereRestrictLp n p = sphereRestrictLp n q) : p = q := by
  have hpq : p - q ∈ scalarHarmonicSubmodule n k := Submodule.sub_mem _ hp hq
  have h0 : ∀ ω, scalarSphereRestrict n (p - q) ω = 0 := fun ω => by
    rw [← sphericalHarmonicEval_sphereRestrictLp hpq ω]
    have : (⟨sphereRestrictLp n (p - q), p - q, hpq, rfl⟩ : sphericalHarmonicLp n k) = 0 :=
      Subtype.ext (by simp [map_sub, h])
    rw [this, map_zero]
  have hhom : p - q ∈ MvPolynomial.homogeneousSubmodule (Fin n) ℝ k :=
    (MvPolynomial.mem_homogeneousSubmodule k _).mpr ((mem_scalarHarmonicSubmodule _).mp hpq).1
  have h00 := scalarSphereRestrict_injOn_homogeneous hn hhom (Submodule.zero_mem _)
    (funext fun ω => by rw [h0, map_zero]; rfl)
  exact sub_eq_zero.mp h00

/-! ## `M_k` is generated by the monogenic part of any nonzero harmonic -/

/-- **An invariant right submodule of `M_k` containing the monogenic part of one nonzero real
harmonic is all of `M_k`**, `n ≥ 3` (the `Spin` side of [BDS10, §4, eq. (6)], see the module
docstring for what is and is not covered).  Let `V ⊆ M_k` be invariant under
`L(s) f(x) = s f(s̄ x s)` for `s ∈ Spin(n)` [DSS92, II.1.11.1, p. 208] and under right
multiplication by `Cl_{0,n}`, and let `Ψ h = ((k + n − 2) − Γ) h ∈ V` for a nonzero real harmonic
`h` of degree `k`.  The real harmonics `p` with `Ψ p ∈ V` form an `SO(n)`-invariant subspace of
`H_k` (`scalarMonogenicPart_scalarOrthogonalAction_mem`, `Spin(n) → SO(n)` onto), nonzero, hence
all of `H_k` (`eq_top_of_specialOrthogonal_invariant`); and every `M ∈ M_k` is
`(2k + n − 2)⁻¹ ∑_T Ψ(M_T) e_T`, `M_T` its coordinates, which are real harmonics. -/
theorem eq_homogeneousMonogenicSubmodule_of_spin_invariant (hn : 3 ≤ n) {k : ℕ}
    {V : Submodule ℝ (CliffordPolynomial n)} (hVM : V ≤ homogeneousMonogenicSubmodule n k)
    (hL : ∀ s : spinGroup (euclideanQuadraticForm n), ∀ f ∈ V, spinActionLinear s f ∈ V)
    (hR : ∀ a : EuclideanCliffordAlgebra n, ∀ f ∈ V, polynomialRightMul a f ∈ V)
    {h : MvPolynomial (Fin n) ℝ} (hh : h ∈ scalarHarmonicSubmodule n k) (h0 : h ≠ 0)
    (hhV : scalarMonogenicPart n k h ∈ V) : V = homogeneousMonogenicSubmodule n k := by
  have hn0 : 0 < n := by omega
  set Up : Submodule ℝ (MvPolynomial (Fin n) ℝ) :=
    scalarHarmonicSubmodule n k ⊓ V.comap (scalarMonogenicPart n k) with hUp
  set U : Submodule ℝ (sphericalHarmonicLp n k) :=
    (Up.map (sphereRestrictLp n)).comap (sphericalHarmonicLp n k).subtype with hUdef
  have hU : ∀ A : Matrix.orthogonalGroup (Fin n) ℝ, (A : Matrix (Fin n) (Fin n) ℝ).det = 1 →
      ∀ f ∈ U, sphericalHarmonicOrthogonal k A f ∈ U := by
    intro A hA f hf
    obtain ⟨p, ⟨hp, hpV⟩, hpf⟩ := hf
    obtain ⟨s, hs⟩ := exists_spinOrthogonal_eq A⁻¹ (det_inv_orthogonal_eq_one hA)
    have hAs : A = (spinOrthogonal s)⁻¹ := by rw [hs, inv_inv]
    refine ⟨scalarOrthogonalAction A p,
      ⟨scalarOrthogonalAction_mem_scalarHarmonicSubmodule A hp, ?_⟩, ?_⟩
    · rw [hAs]
      exact scalarMonogenicPart_scalarOrthogonalAction_mem hL hR hpV s
    · change _ = sphereOrthogonalLp A (f : Lp ℝ 2 (sphereMeasure n))
      rw [show (f : Lp ℝ 2 (sphereMeasure n)) = sphereRestrictLp n p from hpf.symm,
        sphereOrthogonalLp_sphereRestrictLp]
  have hU0 : U ≠ ⊥ := by
    intro hbot
    have hmem : (⟨sphereRestrictLp n h, h, hh, rfl⟩ : sphericalHarmonicLp n k) ∈ U :=
      ⟨h, ⟨hh, hhV⟩, rfl⟩
    rw [hbot, Submodule.mem_bot] at hmem
    exact h0 (eq_of_sphereRestrictLp_eq hn0 hh (Submodule.zero_mem _)
      (by rw [map_zero]; exact congrArg Subtype.val hmem))
  have hUtop := eq_top_of_specialOrthogonal_invariant hn U hU hU0
  have hall : ∀ q ∈ scalarHarmonicSubmodule n k, scalarMonogenicPart n k q ∈ V := by
    intro q hq
    have hmem : (⟨sphereRestrictLp n q, q, hq, rfl⟩ : sphericalHarmonicLp n k) ∈ U := by
      rw [hUtop]
      exact Submodule.mem_top
    obtain ⟨p, ⟨hp, hpV⟩, hpq⟩ := hmem
    rwa [eq_of_sphereRestrictLp_eq hn0 hp hq hpq] at hpV
  refine le_antisymm hVM fun M hM => ?_
  obtain ⟨hMh, hMm⟩ := (mem_homogeneousMonogenicSubmodule M).1 hM
  have hshift : polynomialAngularShift n ((k + n - 2 : ℝ)) M = ((2 * k + n - 2 : ℝ)) • M := by
    rw [polynomialAngularShift_apply, polynomialAngular_of_homogeneous_monogenic hMh hMm]
    module
  have hdecomp : polynomialAngularShift n ((k + n - 2 : ℝ)) M =
      ∑ T, polynomialRightMul (euclideanCliffordBasis n T)
        (scalarMonogenicPart n k (cliffordPolynomialCoordinate n M T)) := by
    conv_lhs => rw [← sum_tmul_cliffordPolynomialCoordinate M]
    rw [map_sum]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [scalarMonogenicPart_apply, ← polynomialAngularShift_polynomialRightMul,
      CliffordPolynomial.ofMvPolynomial, polynomialRightMul_tmul, one_mul]
  have hc : (2 * k + n - 2 : ℝ) ≠ 0 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  have hmemV : ((2 * k + n - 2 : ℝ)) • M ∈ V := by
    rw [← hshift, hdecomp]
    refine Submodule.sum_mem _ fun T _ => hR _ _ (hall _ ?_)
    exact (mem_scalarHarmonicSubmodule _).2 ⟨isHomogeneous_cliffordPolynomialCoordinate hMh T,
      PolynomialHarmonic.scalarHarmonic_cliffordPolynomialCoordinate
        (PolynomialMonogenic.polynomialHarmonic M hMm) T⟩
  have := V.smul_mem ((2 * k + n - 2 : ℝ))⁻¹ hmemV
  rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this

/-- `1 ≠ 0` in `Cl_{0,n}`. -/
theorem euclideanClifford_one_ne_zero : (1 : EuclideanCliffordAlgebra n) ≠ 0 := by
  rw [← euclideanCliffordBasis_empty]
  exact (euclideanCliffordBasis n).ne_zero ∅

/-- **The diagonal of the monogenic kernel does not vanish**, `n ≥ 3`:
`K_k(η, η) = dim M_k / (2ⁿ σ(S^{n−1})) ≠ 0` (`sphericalMonogenicKernel_self`). -/
theorem sphericalMonogenicKernel_self_ne_zero (hn : 3 ≤ n) (k : ℕ) (η : unitSphere n) :
    sphericalMonogenicKernel n k η η ≠ 0 := by
  have hn0 : 0 < n := by omega
  rw [sphericalMonogenicKernel_self hn]
  have hdim : (0 : ℝ) < Module.finrank ℝ (homogeneousMonogenicSubmodule n k) := by
    rw [finrank_homogeneousMonogenic_closedForm hn0]
    exact_mod_cast Nat.mul_pos (Nat.pow_pos two_pos) (Nat.choose_pos (by omega))
  have hσ : 0 < (sphereMeasure n).real Set.univ := sphereMeasure_real_univ_pos hn0
  exact smul_ne_zero (by positivity) euclideanClifford_one_ne_zero

/-- **`M_k` is generated by the monogenic zonal kernel**, `n ≥ 3`: an invariant right submodule
of `M_k`, as in `eq_homogeneousMonogenicSubmodule_of_spin_invariant`, containing the spherical
monogenic `K_k(·, η)` (the reproducing kernel `sphericalMonogenicKernel` [DSS92, II.1.3,
pp. 164–165], given by a polynomial `M` restricting to it) is all of `M_k`.  `K_k(·, η)` is the
monogenic part of the zonal harmonic `Z_k(·, η)`, which is nonzero since
`K_k(η, η) = dim M_k / (2ⁿ σ(S^{n−1})) ≠ 0` (`sphericalMonogenicKernel_self`). -/
theorem eq_homogeneousMonogenicSubmodule_of_spin_invariant_of_kernel (hn : 3 ≤ n) {k : ℕ}
    {V : Submodule ℝ (CliffordPolynomial n)} (hVM : V ≤ homogeneousMonogenicSubmodule n k)
    (hL : ∀ s : spinGroup (euclideanQuadraticForm n), ∀ f ∈ V, spinActionLinear s f ∈ V)
    (hR : ∀ a : EuclideanCliffordAlgebra n, ∀ f ∈ V, polynomialRightMul a f ∈ V)
    {η : unitSphere n} {M : CliffordPolynomial n} (hM : M ∈ homogeneousMonogenicSubmodule n k)
    (hMK : ∀ ω, sphereRestrict n M ω = sphericalMonogenicKernel n k ω η) (hMV : M ∈ V) :
    V = homogeneousMonogenicSubmodule n k := by
  have hn0 : 0 < n := by omega
  have hc : (2 * k + n - 2 : ℝ) ≠ 0 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  have hh := zonalPolynomial_mem k η
  have hP : CliffordPolynomial.ofMvPolynomial (zonalPolynomial n k η) ∈
      homogeneousHarmonicSubmodule n k := by
    obtain ⟨h₁, h₂⟩ := (mem_scalarHarmonicSubmodule _).1 hh
    exact (mem_homogeneousHarmonicSubmodule _).2
      ⟨CliffordPolynomial.ofMvPolynomial_mem_homogeneous h₁,
        (polynomialHarmonic_ofMvPolynomial_iff _).2 h₂⟩
  set M₁ : CliffordPolynomial n :=
    ((2 * k + n - 2 : ℝ))⁻¹ • scalarMonogenicPart n k (zonalPolynomial n k η) with hM₁def
  have hM₁ : M₁ ∈ homogeneousMonogenicSubmodule n k :=
    Submodule.smul_mem _ _ (polynomialAngularShift_mem_homogeneousMonogenic hn0 hP)
  have hM₁K : ∀ ω, sphereRestrict n M₁ ω = sphericalMonogenicKernel n k ω η := fun ω => by
    rw [hM₁def, scalarMonogenicPart_apply, map_smul, Pi.smul_apply, sphericalMonogenicKernel,
      polynomialAngularShift_apply]
  have hMM₁ : M = M₁ :=
    sphereRestrict_injOn_homogeneous hn0 ((mem_homogeneousMonogenicSubmodule M).1 hM).1
      ((mem_homogeneousMonogenicSubmodule M₁).1 hM₁).1 (funext fun ω => by rw [hMK, hM₁K])
  have hV1 : scalarMonogenicPart n k (zonalPolynomial n k η) ∈ V := by
    have := V.smul_mem ((2 * k + n - 2 : ℝ)) hMV
    rwa [hMM₁, hM₁def, smul_smul, mul_inv_cancel₀ hc, one_smul] at this
  have hh0 : zonalPolynomial n k η ≠ 0 := by
    intro h0
    have hK := hM₁K η
    rw [hM₁def, h0, map_zero, smul_zero, map_zero, Pi.zero_apply] at hK
    exact sphericalMonogenicKernel_self_ne_zero hn k η hK.symm
  exact eq_homogeneousMonogenicSubmodule_of_spin_invariant hn hVM hL hR hh hh0 hV1

/-! ## Right `Cl_{0,n}`-submodules -/

/-- Right multiplication by a real number is the real scalar multiplication. -/
theorem polynomialRightMul_algebraMap (r : ℝ) (f : CliffordPolynomial n) :
    polynomialRightMul (algebraMap ℝ (EuclideanCliffordAlgebra n) r) f = r • f := by
  induction f using TensorProduct.inductionOn with
  | tmul b p =>
    change CliffordPolynomial.tmul (b * algebraMap ℝ _ r) p = r • (b ⊗ₜ[ℝ] p)
    rw [← Algebra.commutes, ← Algebra.smul_def, TensorProduct.smul_tmul']
  | add f g hf hg => rw [map_add, hf, hg, smul_add]

/-- The real subspace underlying a right `Cl_{0,n}`-submodule of the Clifford polynomials. -/
def rightSubmoduleRestrictReal
    (V : Submodule (EuclideanCliffordAlgebra n)ᵐᵒᵖ (CliffordPolynomial n)) :
    Submodule ℝ (CliffordPolynomial n) where
  carrier := V
  add_mem' := V.add_mem
  zero_mem' := V.zero_mem
  smul_mem' r f hf := by
    rw [← polynomialRightMul_algebraMap]
    exact V.smul_mem (MulOpposite.op (algebraMap ℝ _ r)) hf

/-- **`M_k` is generated, as a `Spin(n)`-invariant right `Cl_{0,n}`-module, by the monogenic part
of any nonzero real harmonic** (`n ≥ 3`), stated for right submodules
(`Submodule (Cl_{0,n})ᵐᵒᵖ`, `Polynomial/RightModule.lean`): a right submodule `V ⊆ M_k` invariant
under every `L(s)`, `s ∈ Spin(n)` [DSS92, II.1.11.1, p. 208], that contains
`Ψ h = ((k + n − 2) − Γ) h` for a nonzero real harmonic `h` of degree `k` is all of `M_k`.  The
`Spin` side of [BDS10, §4, eq. (6)]; the module docstring says what is and is not covered. -/
theorem eq_homogeneousMonogenicRightSubmodule_of_spin_invariant (hn : 3 ≤ n) {k : ℕ}
    {V : Submodule (EuclideanCliffordAlgebra n)ᵐᵒᵖ (CliffordPolynomial n)}
    (hVM : V ≤ homogeneousMonogenicRightSubmodule n k)
    (hL : ∀ s : spinGroup (euclideanQuadraticForm n), ∀ f ∈ V, spinActionLinear s f ∈ V)
    {h : MvPolynomial (Fin n) ℝ} (hh : h ∈ scalarHarmonicSubmodule n k) (h0 : h ≠ 0)
    (hhV : scalarMonogenicPart n k h ∈ V) : V = homogeneousMonogenicRightSubmodule n k := by
  have h1 := eq_homogeneousMonogenicSubmodule_of_spin_invariant hn
    (V := rightSubmoduleRestrictReal V) hVM hL
    (fun a f hf => V.smul_mem (MulOpposite.op a) hf) hh h0 hhV
  ext f
  rw [mem_homogeneousMonogenicRightSubmodule, ← h1]
  rfl

/-- `L(s)` commutes with right multiplication. -/
theorem spinActionLinear_polynomialRightMul (s : spinGroup (euclideanQuadraticForm n))
    (a : EuclideanCliffordAlgebra n) (f : CliffordPolynomial n) :
    spinActionLinear s (polynomialRightMul a f) =
      polynomialRightMul a (spinActionLinear s f) := by
  rw [spinActionLinear_apply, spinActionLinear_apply, polynomialRightMul_smul]
  congr 1
  induction f using TensorProduct.inductionOn with
  | tmul b p => rfl
  | add f g hf hg => simp only [map_add, hf, hg]

/-- `(1 ± e_N)/2 ≠ 0` for `n ≥ 1`: the scalar coordinate is `1/2`. -/
theorem half_one_add_smul_euclideanPseudoscalar_ne_zero (hn : 0 < n) (ε : ℝ) :
    (1 / 2 : ℝ) • (1 + ε • euclideanPseudoscalar n) ≠ 0 := by
  classical
  intro h0
  have h := congrArg (fun x => (euclideanCliffordBasis n).repr x ∅) h0
  have hne : (Finset.univ : Finset (Fin n)) ≠ ∅ :=
    (Finset.univ_nonempty_iff.2 ⟨⟨0, hn⟩⟩).ne_empty
  have h1 : (euclideanCliffordBasis n).repr 1 ∅ = 1 := by
    rw [← euclideanCliffordBasis_empty, Module.Basis.repr_self, Finsupp.single_eq_same]
  have h2 : (euclideanCliffordBasis n).repr (euclideanPseudoscalar n) ∅ = 0 := by
    rw [euclideanPseudoscalar, ← euclideanCliffordBasis_eq_monomial, Module.Basis.repr_self,
      Finsupp.single_eq_of_ne hne.symm]
  simp only [map_smul, map_add, Finsupp.smul_apply, Finsupp.add_apply, h1, h2, smul_eq_mul,
    map_zero, Finsupp.coe_zero, Pi.zero_apply] at h
  norm_num at h

/-- **Why the theorem assumes a scalar harmonic: for `n ≡ 3 (mod 4)`, `M_k` is reducible as a
`Spin(n)`-invariant right `Cl_{0,n}`-module.**  There `v = (1 − e_N)/2` is a central idempotent
of `Cl_{0,n}` (`centralIdempotents_of_mod_four_eq_three`, [DSS92, I.1.9, pp. 67–68]), and
`{f ∈ M_k : f v = 0} = M_k (1 + e_N)/2` is invariant under `L(s)` and right multiplication,
nonzero and not all of `M_k`: so "every nonzero invariant right submodule of `M_k` is `M_k`" fails
for these `n`, whatever `k`, and the irreducibility of [BDS10, §4] is a statement about
spinor-valued `M_k(S)`, not about `Cl_{0,n}`-valued `M_k`. -/
theorem exists_spin_invariant_rightSubmodule_ne_of_mod_four_eq_three (hn : n % 4 = 3) (k : ℕ) :
    ∃ V : Submodule (EuclideanCliffordAlgebra n)ᵐᵒᵖ (CliffordPolynomial n),
      V ≤ homogeneousMonogenicRightSubmodule n k ∧
      (∀ s : spinGroup (euclideanQuadraticForm n), ∀ f ∈ V, spinActionLinear s f ∈ V) ∧
      V ≠ ⊥ ∧ V ≠ homogeneousMonogenicRightSubmodule n k := by
  have hn3 : 3 ≤ n := by omega
  have hn0 : 0 < n := by omega
  have hidem := centralIdempotents_of_mod_four_eq_three hn
  set u : EuclideanCliffordAlgebra n := (1 / 2 : ℝ) • (1 + euclideanPseudoscalar n) with hu
  set v : EuclideanCliffordAlgebra n := (1 / 2 : ℝ) • (1 - euclideanPseudoscalar n) with hv
  obtain ⟨-, hvc, -, -, huv, -, -⟩ := hidem
  have hvcomm : ∀ b : EuclideanCliffordAlgebra n, b * v = v * b := fun b =>
    Subalgebra.mem_center_iff.1 hvc b
  have hu0 : u ≠ 0 := by
    have h := half_one_add_smul_euclideanPseudoscalar_ne_zero hn0 1
    rwa [one_smul] at h
  have hv0 : v ≠ 0 := by
    have h := half_one_add_smul_euclideanPseudoscalar_ne_zero hn0 (-1)
    rwa [neg_one_smul, ← sub_eq_add_neg] at h
  let V : Submodule (EuclideanCliffordAlgebra n)ᵐᵒᵖ (CliffordPolynomial n) :=
    { carrier := {f | f ∈ homogeneousMonogenicSubmodule n k ∧ polynomialRightMul v f = 0}
      add_mem' := fun hf hg => ⟨Submodule.add_mem _ hf.1 hg.1, by rw [map_add, hf.2, hg.2,
        add_zero]⟩
      zero_mem' := ⟨Submodule.zero_mem _, map_zero _⟩
      smul_mem' := fun a f hf => ⟨(homogeneousMonogenicRightSubmodule n k).smul_mem a hf.1, by
        change polynomialRightMul v (polynomialRightMul a.unop f) = 0
        rw [← polynomialRightMul_mul, hvcomm, polynomialRightMul_mul, hf.2, map_zero]⟩ }
  have hη : (EuclideanSpace.single (⟨0, hn0⟩ : Fin n) (1 : ℝ)) ∈ unitSphere n :=
    mem_unitSphere_iff.2 (by simp)
  set η : unitSphere n := ⟨_, hη⟩
  obtain ⟨M, hM, hMK⟩ := exists_sphericalMonogenicKernel_eq hn0 k η
  set c : ℝ := (Module.finrank ℝ (homogeneousMonogenicSubmodule n k) : ℝ) /
    (2 ^ n * (sphereMeasure n).real Set.univ) with hcdef
  have hc : c ≠ 0 := fun hc0 => sphericalMonogenicKernel_self_ne_zero hn3 k η (by
    rw [sphericalMonogenicKernel_self hn3, ← hcdef, hc0, zero_smul])
  have hRx : ∀ x : EuclideanCliffordAlgebra n, x ≠ 0 → polynomialRightMul x M ≠ 0 :=
    fun x hx h0 => by
      have h := congrFun (congrArg (sphereRestrict n) h0) η
      rw [sphereRestrict_polynomialRightMul, ← hMK, sphericalMonogenicKernel_self hn3, ← hcdef,
        map_zero, Pi.zero_apply, smul_one_mul] at h
      exact hx ((smul_eq_zero.1 h).resolve_left hc)
  refine ⟨V, fun f hf => hf.1, fun s f hf =>
    ⟨spinActionLinear_mem_homogeneousMonogenicSubmodule s hf.1,
      by rw [← spinActionLinear_polynomialRightMul, hf.2, map_zero]⟩, ?_, ?_⟩
  · intro hbot
    have hmem : polynomialRightMul u M ∈ V :=
      ⟨(homogeneousMonogenicRightSubmodule n k).smul_mem (MulOpposite.op u) hM,
        by rw [← polynomialRightMul_mul, huv, polynomialRightMul_zero_left]⟩
    rw [hbot, Submodule.mem_bot] at hmem
    exact hRx u hu0 hmem
  · intro htop
    have hmem : M ∈ V := by
      rw [htop]
      exact hM
    exact hRx v hv0 hmem.2

end CliffordAnalysis
