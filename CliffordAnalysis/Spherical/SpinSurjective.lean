/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
import CliffordAnalysis.Spherical.SpinKernel
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# `Spin(n) → SO(n)` is onto

[DSS92, I.1.10.2, p. 73]: every rotation of `ℝⁿ` is `x ↦ s x s̄` for some `s ∈ Spin(n)`
(`exists_spinOrthogonal_eq`), and every `x ↦ s x s̄` is a rotation (`det_spinOrthogonal`), so the
image is exactly `SO(n)` (`range_spinOrthogonal`). With the kernel `{±1}` of
`Spherical/SpinKernel.lean`, `Spin(n)/{±1} ≅ SO(n)`.

## The argument

The Cartan–Dieudonné theorem is mathlib's `LinearIsometryEquiv.reflections_generate_dim`: a linear
isometry of `ℝⁿ` is a product of at most `n` reflections `ρ_v` in hyperplanes `v^⊥`.

* In `Cl_{0,n}`, `a b a = (a·a) b − 2(a·b) a` (`ι_mul_ι_mul_ι`), so `ρ_v(y) = g y g` for
  `g = v/|v|` (`ι_reflection_orthogonal`); `ρ_0` is the identity and is dropped
  (`prod_reflections_filter`).
* The determinant of a product of `m` reflections in nonzero vectors is `(−1)ᵐ`
  (`det_prod_reflections`, from mathlib's `Submodule.det_reflection`), so a rotation uses an even
  number `2k` of them.
* Paired, `g₁g₂ ⋯ g₂ₖ₋₁g₂ₖ` is a product of the elements `g g'` of `Spin(n)`
  (`ι_mul_ι_mem_spinGroup`), and `ρ_{v₁} ⋯ ρ_{v₂ₖ}(y) = s y s̄` with `s̄ = g₂ₖ ⋯ g₁`
  (`exists_spinGroup_reflections`).

Conversely, if `x ↦ s x s̄` had determinant `−1`, composing with a rotation would give `u ∈ Spin(n)`
acting as the reflection in `e₁^⊥`; then `u e₁` is an odd unit anticommuting with every generator,
so commuting with the bivectors, so `a + b e_N` (`exists_eq_of_forall_commute_gen_mul_gen`), and
parity and the centrality of `e_N` for odd `n` force it to vanish (`not_spinGroup_reflection`).

See the reference key in `references.md`.
-/

noncomputable section

open CliffordAlgebra

namespace CliffordAnalysis

variable {n : ℕ}

local notation "ιₙ" => CliffordAlgebra.ι (euclideanQuadraticForm n)
local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-- `a b a = (a·a) b − 2(a·b) a` for vectors of `Cl_{0,n}`. -/
theorem ι_mul_ι_mul_ι (a b : EuclideanPoint n) :
    ιₙ a * ιₙ b * ιₙ a = ιₙ ((∑ k, a k ^ 2) • b - (2 * ∑ k, a k * b k) • a) := by
  have hpol := CliffordAlgebra.ι_mul_ι_add_swap (Q := euclideanQuadraticForm n) a b
  rw [polar_euclideanQuadraticForm] at hpol
  have hsq := CliffordAlgebra.ι_sq_scalar (Q := euclideanQuadraticForm n) a
  rw [euclideanQuadraticForm_apply'] at hsq
  have h1 : ιₙ a * ιₙ b = algebraMap ℝ _ (-2 * ∑ i, a i * b i) - ιₙ b * ιₙ a := by
    rw [← hpol]; abel
  rw [h1, sub_mul, mul_assoc, hsq, map_sub, map_smul, map_smul, Algebra.algebraMap_eq_smul_one,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, mul_smul_comm, mul_one]
  module

section General

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The reflection in `v^⊥`: `y − 2⟨v, y⟩/|v|² v`, in any real inner product space. -/
theorem reflection_orthogonal_singleton_apply (v y : F) :
    Submodule.reflection (ℝ ∙ v)ᗮ y = y - (2 * inner ℝ v y / ‖v‖ ^ 2) • v := by
  rw [Submodule.reflection_orthogonal, LinearIsometryEquiv.trans_apply,
    Submodule.reflection_singleton_apply]
  simp only [LinearIsometryEquiv.coe_neg, RCLike.ofReal_real_eq_id, id, neg_sub]
  rw [two_smul, two_mul, add_div, add_smul]

/-- Zero vectors contribute identities. -/
theorem prod_reflections_filter [DecidableEq F] (l : List F) :
    (l.map fun v => Submodule.reflection (ℝ ∙ v)ᗮ).prod =
      ((l.filter fun v => v ≠ 0).map fun v => Submodule.reflection (ℝ ∙ v)ᗮ).prod := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    by_cases hv : v = 0
    · have h1 : Submodule.reflection (ℝ ∙ v)ᗮ = 1 := by
        subst hv
        exact LinearIsometryEquiv.ext fun y => by rw [reflection_orthogonal_singleton_apply]; simp
      rw [List.map_cons, List.prod_cons, h1, one_mul, List.filter_cons_of_neg (by simpa using hv), ih]
    · simp [hv, ih]

variable [FiniteDimensional ℝ F]

/-- **The determinant of a product of reflections** in hyperplanes is `(−1)` to their number. -/
theorem det_prod_reflections (l : List F) (h0 : ∀ v ∈ l, v ≠ 0) :
    LinearMap.det ((l.map fun v => Submodule.reflection (ℝ ∙ v)ᗮ).prod.toLinearEquiv :
      F →ₗ[ℝ] F) = (-1) ^ l.length := by
  induction l with
  | nil => exact LinearMap.det_id
  | cons v l ih =>
    have hv := h0 v (by simp)
    have hdet : LinearMap.det ((Submodule.reflection (ℝ ∙ v)ᗮ).toLinearEquiv : F →ₗ[ℝ] F) = -1 := by
      have := Submodule.det_reflection (𝕜 := ℝ) (ℝ ∙ v)ᗮ
      rw [Submodule.orthogonal_orthogonal, finrank_span_singleton hv, pow_one] at this
      exact this
    have hcomp : ((Submodule.reflection (ℝ ∙ v)ᗮ *
        (l.map fun v => Submodule.reflection (ℝ ∙ v)ᗮ).prod).toLinearEquiv : F →ₗ[ℝ] F) =
        ((Submodule.reflection (ℝ ∙ v)ᗮ).toLinearEquiv : F →ₗ[ℝ] F) ∘ₗ
          ((l.map fun v => Submodule.reflection (ℝ ∙ v)ᗮ).prod.toLinearEquiv : F →ₗ[ℝ] F) := rfl
    rw [List.map_cons, List.prod_cons, hcomp, LinearMap.det_comp, hdet,
      ih fun w hw => h0 w (by simp [hw]), List.length_cons, pow_succ]
    ring

end General

/-- The reflection in `v^⊥` is `y ↦ g y g`, `g = v/|v|`. -/
theorem ι_reflection_orthogonal {v : 𝔼} (hv : v ≠ 0) (y : 𝔼) :
    ιₙ (euclideanSpaceEquiv n (Submodule.reflection (ℝ ∙ v)ᗮ y)) =
      (‖v‖⁻¹ • ιₙ (euclideanSpaceEquiv n v)) * ιₙ (euclideanSpaceEquiv n y) *
        (‖v‖⁻¹ • ιₙ (euclideanSpaceEquiv n v)) := by
  have hv' : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
  rw [smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, ι_mul_ι_mul_ι, ← map_smul]
  congr 1
  rw [reflection_orthogonal_singleton_apply]
  have hn : ∑ k, euclideanSpaceEquiv n v k ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
    simp [euclideanSpaceEquiv, sq_abs]
  have hi : ∑ k, euclideanSpaceEquiv n v k * euclideanSpaceEquiv n y k = inner ℝ v y := by
    simp [euclideanSpaceEquiv, PiLp.inner_apply, mul_comm]
  rw [hn, hi, map_sub, map_smul, smul_sub, smul_smul, smul_smul]
  congr 1
  · rw [show ‖v‖⁻¹ * ‖v‖⁻¹ * ‖v‖ ^ 2 = 1 by field_simp, one_smul]
  · congr 1
    field_simp

/-- `v/|v|` is a unit vector. -/
theorem sum_sq_euclideanSpaceEquiv_normalize {v : 𝔼} (hv : v ≠ 0) :
    ∑ k, euclideanSpaceEquiv n (‖v‖⁻¹ • v) k ^ 2 = 1 := by
  have hv' : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
  have h : ‖‖v‖⁻¹ • v‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hv']
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at h
  simpa [euclideanSpaceEquiv, mul_pow, sq_abs] using h

/-- **Products of an even number of reflections act through `Spin(n)`**: for nonzero `v₁, …, v₂ₖ`,
`ρ_{v₁} ⋯ ρ_{v₂ₖ}(y) = s y s̄` with `s = g₁ ⋯ g₂ₖ`, `gᵢ = vᵢ/|vᵢ|`. -/
theorem exists_spinGroup_reflections (k : ℕ) (l : List 𝔼) (hl : l.length = 2 * k)
    (h0 : ∀ v ∈ l, v ≠ 0) :
    ∃ s : spinGroup (euclideanQuadraticForm n), ∀ y : 𝔼,
      ιₙ (euclideanSpaceEquiv n ((l.map fun v => Submodule.reflection (ℝ ∙ v)ᗮ).prod y)) =
        (s : EuclideanCliffordAlgebra n) * ιₙ (euclideanSpaceEquiv n y) * star (s : _) := by
  induction k generalizing l with
  | zero =>
    rw [mul_zero, List.length_eq_zero_iff] at hl
    subst hl
    exact ⟨1, fun y => by simp⟩
  | succ k ih =>
    obtain ⟨a, b, rest, rfl⟩ : ∃ a b rest, l = a :: b :: rest := by
      rcases l with _ | ⟨a, _ | ⟨b, rest⟩⟩
      · simp at hl
      · simp at hl; omega
      · exact ⟨a, b, rest, rfl⟩
    have ha := h0 a (by simp)
    have hb := h0 b (by simp)
    obtain ⟨s', hs'⟩ := ih rest (by simp at hl; omega) fun v hv => h0 v (by simp [hv])
    have hga : ‖a‖⁻¹ • ιₙ (euclideanSpaceEquiv n a) = ιₙ (euclideanSpaceEquiv n (‖a‖⁻¹ • a)) := by
      rw [map_smul, map_smul]
    have hgb : ‖b‖⁻¹ • ιₙ (euclideanSpaceEquiv n b) = ιₙ (euclideanSpaceEquiv n (‖b‖⁻¹ • b)) := by
      rw [map_smul, map_smul]
    have hpair := ι_mul_ι_mem_spinGroup (sum_sq_euclideanSpaceEquiv_normalize ha)
      (sum_sq_euclideanSpaceEquiv_normalize hb)
    refine ⟨⟨_, hpair⟩ * s', fun y => ?_⟩
    simp only [List.map_cons, List.prod_cons, LinearIsometryEquiv.coe_mul, Function.comp_apply]
    rw [ι_reflection_orthogonal ha, ι_reflection_orthogonal hb, hs' y, hga, hgb]
    simp only [spinGroup.coe_star, Submonoid.coe_mul, star_mul, star_ι]
    noncomm_ring


/-- The determinant of `y ↦ A y` is `det A`. -/
theorem det_orthogonalIsometry (A : Matrix.orthogonalGroup (Fin n) ℝ) :
    LinearMap.det ((orthogonalIsometry A).toLinearEquiv : 𝔼 →ₗ[ℝ] 𝔼) =
      (A : Matrix (Fin n) (Fin n) ℝ).det := by
  have h : ((orthogonalIsometry A).toLinearEquiv : 𝔼 →ₗ[ℝ] 𝔼) =
      ((euclideanSpaceEquiv n).symm.toLinearEquiv : EuclideanPoint n →ₗ[ℝ] 𝔼) ∘ₗ
        Matrix.toLin' (A : Matrix (Fin n) (Fin n) ℝ) ∘ₗ
          ((euclideanSpaceEquiv n).symm.toLinearEquiv.symm : 𝔼 →ₗ[ℝ] EuclideanPoint n) := rfl
  rw [h, LinearMap.det_conj, LinearMap.det_toLin']

/-- **`Spin(n) → SO(n)` is onto** [DSS92, I.1.10.2, p. 73]: every orthogonal matrix of
determinant `1` is `x ↦ s x s̄` for some `s ∈ Spin(n)`. By the Cartan–Dieudonné theorem
(`LinearIsometryEquiv.reflections_generate_dim`) the rotation is a product of reflections, an even
number of them in nonzero vectors as the determinant is `1`, and each reflection is `y ↦ g y g`. -/
theorem exists_spinOrthogonal_eq (A : Matrix.orthogonalGroup (Fin n) ℝ)
    (hA : (A : Matrix (Fin n) (Fin n) ℝ).det = 1) :
    ∃ s : spinGroup (euclideanQuadraticForm n), spinOrthogonal s = A := by
  classical
  set B : Matrix.orthogonalGroup (Fin n) ℝ := star A with hBdef
  have hB : ∀ i j, (B : Matrix (Fin n) (Fin n) ℝ) i j = (A : Matrix (Fin n) (Fin n) ℝ) j i :=
    fun i j => by simp [hBdef, Matrix.star_apply]
  have hBdet : (B : Matrix (Fin n) (Fin n) ℝ).det = 1 := by
    have : (B : Matrix (Fin n) (Fin n) ℝ) = (A : Matrix (Fin n) (Fin n) ℝ).transpose :=
      Matrix.ext fun i j => hB i j
    rw [this, Matrix.det_transpose, hA]
  obtain ⟨l, -, hl⟩ := (orthogonalIsometry B).reflections_generate_dim
  rw [prod_reflections_filter] at hl
  set l' := l.filter fun v => v ≠ 0 with hl'def
  have h0 : ∀ v ∈ l', v ≠ 0 := fun v hv => by simpa [hl'def] using (List.mem_filter.1 hv).2
  have hdet := det_prod_reflections l' h0
  rw [← hl, det_orthogonalIsometry, hBdet] at hdet
  obtain ⟨k, hk⟩ := (neg_one_pow_eq_one_iff_even (by norm_num : (-1 : ℝ) ≠ 1)).1 hdet.symm
  obtain ⟨s, hs⟩ := exists_spinGroup_reflections k l' (by omega) h0
  refine ⟨s, Subtype.ext (Matrix.ext fun j i => ?_)⟩
  have hrow : spinMatrix s j = fun i => (A : Matrix (Fin n) (Fin n) ℝ) j i := by
    refine row_eq_of_sum_eq (B := fun j i => (A : Matrix (Fin n) (Fin n) ℝ) j i) ?_
    rw [spinMatrix_spec, ← ι_eq_sum_smul_generator]
    have h := hs ((euclideanSpaceEquiv n).symm (standardBasisVector j))
    rw [ContinuousLinearEquiv.apply_symm_apply, ← hl, euclideanSpaceEquiv_orthogonalIsometry,
      ContinuousLinearEquiv.apply_symm_apply] at h
    rw [← h]
    congr 1
    funext i
    rw [linearSubstMap_apply, Finset.sum_eq_single j (fun k _ hk => by
      simp [standardBasisVector, hk]) (by simp)]
    simp [standardBasisVector, orthogonalMatrix, hB]
  exact congrFun hrow i

/-! ### The image lies in `SO(n)` -/

/-- `det(1 − 2 w wᵀ) = −1` for a unit `w`. -/
theorem det_reflectionMatrix {w : Fin n → ℝ} (hw : ∑ k, w k ^ 2 = 1) :
    (Matrix.of (reflectionMatrix w)).det = -1 := by
  have h : Matrix.of (reflectionMatrix w) =
      1 + Matrix.replicateCol Unit ((-2 : ℝ) • w) * Matrix.replicateRow Unit w := by
    ext j k
    simp [reflectionMatrix, Matrix.one_apply, Matrix.mul_apply]
    ring
  rw [h, Matrix.det_one_add_replicateCol_mul_replicateRow]
  simp only [dotProduct, Pi.smul_apply, smul_eq_mul]
  have : ∑ i, w i * (-2 * w i) = -2 * ∑ i, w i ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [this, hw]
  norm_num

/-- An orthogonal matrix has determinant `±1`. -/
theorem det_eq_one_or_neg_one (A : Matrix.orthogonalGroup (Fin n) ℝ) :
    (A : Matrix (Fin n) (Fin n) ℝ).det = 1 ∨ (A : Matrix (Fin n) (Fin n) ℝ).det = -1 := by
  have h := congrArg Matrix.det ((Matrix.mem_orthogonalGroup_iff' _ _).1 A.2)
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
  rcases mul_self_eq_one_iff.1 h with h | h <;> simp [h]

/-- **An odd element anticommuting with every generator vanishes**, `n ≥ 1`: it commutes with the
bivectors, so it is `a + b e_N` (`exists_eq_of_forall_commute_gen_mul_gen`); for even `n`, `e_N` is
even and parity forces `v = 0`; for odd `n`, `e_N` is odd, so `a = 0`, and the central `e_N` commutes
with `e₁`. -/
theorem eq_zero_of_involute_eq_neg_of_anticommute (hn : 0 < n) {v : EuclideanCliffordAlgebra n}
    (hinv : involute v = -v)
    (hanti : ∀ j : Fin n, v * ιₙ (standardBasisVector j) = -(ιₙ (standardBasisVector j) * v)) :
    v = 0 := by
  set e : Fin n → EuclideanCliffordAlgebra n := fun j => ιₙ (standardBasisVector j) with hedef
  set j₀ : Fin n := ⟨0, hn⟩
  have hbiv : ∀ i j, Commute (ιₙ (standardBasisVector i) * ιₙ (standardBasisVector j)) v :=
    fun i j => by
      change e i * e j * v = v * (e i * e j)
      rw [mul_assoc, ← neg_neg (e j * v), ← hanti j, mul_neg, ← mul_assoc, ← neg_mul, ← hanti i,
        mul_assoc]
  obtain ⟨a, b, hab⟩ := exists_eq_of_forall_commute_gen_mul_gen (by omega) hbiv
  have hj₀ : e j₀ * e j₀ = -1 := by
    simp only [hedef]
    exact gen_mul_gen_self j₀
  rcases Nat.even_or_odd n with hev | hod
  · have hN : involute (euclideanPseudoscalar n) = euclideanPseudoscalar n :=
      involute_eq_of_mem_even (by
        have := euclideanPseudoscalar_mem_evenOdd (n := n)
        rwa [(ZMod.natCast_eq_zero_iff_even).mpr hev] at this)
    have : involute v = v := by
      rw [hab, map_add, map_smul, hN, AlgHom.commutes]
    have h2 : (2 : ℝ) • v = 0 := by rw [two_smul]; nth_rewrite 1 [← this]; rw [hinv, neg_add_cancel]
    exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
  · have hN : involute (euclideanPseudoscalar n) = -euclideanPseudoscalar n :=
      involute_eq_of_mem_odd (by
        have := euclideanPseudoscalar_mem_evenOdd (n := n)
        rwa [(ZMod.natCast_eq_one_iff_odd).mpr hod] at this)
    have ha : algebraMap ℝ (EuclideanCliffordAlgebra n) a = 0 := by
      have h1 := hinv
      rw [hab, map_add, map_smul, hN, AlgHom.commutes] at h1
      have h2 : (2 : ℝ) • algebraMap ℝ (EuclideanCliffordAlgebra n) a = 0 := by
        calc (2 : ℝ) • algebraMap ℝ (EuclideanCliffordAlgebra n) a
            = (algebraMap ℝ _ a + b • -euclideanPseudoscalar n) +
                (algebraMap ℝ _ a + b • euclideanPseudoscalar n) := by module
          _ = 0 := by rw [h1, neg_add_cancel]
      exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
    rw [ha, zero_add] at hab
    have hc : v * e j₀ = e j₀ * v := by
      rw [hab, smul_mul_assoc, mul_smul_comm]
      congr 1
      exact ((Subalgebra.mem_center_iff.1 (euclideanPseudoscalar_mem_center hod)) (e j₀)).symm
    have h3 : (2 : ℝ) • (v * e j₀) = 0 := by
      rw [two_smul]; nth_rewrite 2 [hc]; rw [hanti j₀, neg_add_cancel]
    have h4 : v * e j₀ = 0 := (smul_eq_zero.1 h3).resolve_left two_ne_zero
    calc v = -(v * e j₀ * e j₀) := by rw [mul_assoc, hj₀]; noncomm_ring
      _ = 0 := by rw [h4]; simp

/-- No even `u` acts as a reflection: `u e₀ ū = −e₀` and `u eⱼ ū = eⱼ` otherwise is impossible.
`v = u e₀` would be an odd unit anticommuting with every generator, so zero
(`eq_zero_of_involute_eq_neg_of_anticommute`). -/
theorem not_spinGroup_reflection (hn : 0 < n) (u : spinGroup (euclideanQuadraticForm n))
    (h : ∀ j : Fin n, (u : EuclideanCliffordAlgebra n) * ιₙ (standardBasisVector j) *
      star (u : EuclideanCliffordAlgebra n) =
      if j = ⟨0, hn⟩ then -ιₙ (standardBasisVector j) else ιₙ (standardBasisVector j)) : False := by
  set e : Fin n → EuclideanCliffordAlgebra n := fun j => ιₙ (standardBasisVector j) with hedef
  set j₀ : Fin n := ⟨0, hn⟩
  have hsu : star (u : EuclideanCliffordAlgebra n) * u = 1 := spinGroup.coe_star_mul_self u
  have hcomm : ∀ j, (u : EuclideanCliffordAlgebra n) * e j =
      (if j = j₀ then -e j else e j) * u := fun j => by
    rw [← h j, mul_assoc _ (star _), hsu, mul_one]
  set v := (u : EuclideanCliffordAlgebra n) * e j₀ with hvdef
  have hanti : ∀ j, v * e j = -(e j * v) := fun j => by
    by_cases hj : j = j₀
    · subst hj
      have h1 := hcomm j₀
      simp only [ite_true] at h1
      calc v * e j₀ = ((u : EuclideanCliffordAlgebra n) * e j₀) * e j₀ := rfl
        _ = (-e j₀ * u) * e j₀ := by rw [h1]
        _ = -(e j₀ * v) := by rw [hvdef]; noncomm_ring
    · have h1 := hcomm j
      simp only [hj, ite_false] at h1
      have hanti0 : e j₀ * e j = -(e j * e j₀) :=
        eq_neg_of_add_eq_zero_left (euclideanCliffordGenerator_anticommute (Ne.symm hj))
      rw [hvdef, mul_assoc, hanti0, mul_neg, ← mul_assoc, h1, mul_assoc, neg_mul_eq_mul_neg]
  have hinv : involute v = -v := by
    rw [hvdef, map_mul, spinGroup.involute_eq u.2, hedef]
    simp only [involute_ι, mul_neg]
  have hj₀ : e j₀ * e j₀ = -1 := by
    simp only [hedef]
    exact gen_mul_gen_self j₀
  have hv0 : v = 0 := eq_zero_of_involute_eq_neg_of_anticommute hn hinv hanti
  have he0 : e j₀ = 0 := by
    have := congrArg (star (u : EuclideanCliffordAlgebra n) * ·) hv0
    simp only [hvdef, ← mul_assoc, hsu, one_mul, mul_zero] at this
    exact this
  have : (-1 : EuclideanCliffordAlgebra n) = 0 := by rw [← hj₀, he0, zero_mul]
  exact one_ne_zero (neg_eq_zero.1 this)

/-- **The image of `Spin(n)` lies in `SO(n)`**: `det(x ↦ s x s̄) = 1`. A determinant `−1` would give,
composed with a reflection, an element of `Spin(n)` acting as the reflection in `e₁^⊥`
(`not_spinGroup_reflection`). -/
theorem det_spinOrthogonal (s : spinGroup (euclideanQuadraticForm n)) :
    ((spinOrthogonal s : Matrix.orthogonalGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ).det = 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Matrix.det_isEmpty]
  rcases det_eq_one_or_neg_one (spinOrthogonal s) with h | h
  · exact h
  exfalso
  set j₀ : Fin n := ⟨0, hn⟩
  have hw : ∑ k, standardBasisVector j₀ k ^ 2 = 1 := by
    rw [Finset.sum_eq_single j₀ (fun k _ hk => by simp [standardBasisVector, hk]) (by simp)]
    simp [standardBasisVector]
  set R := reflectionOrthogonal hw
  obtain ⟨t, ht⟩ := exists_spinOrthogonal_eq (R * spinOrthogonal s) (by
    rw [Submonoid.coe_mul, Matrix.det_mul, h]
    have := det_reflectionMatrix hw
    simp only [R, reflectionOrthogonal] at this ⊢
    rw [this]; norm_num)
  set A := spinMatrix s
  set M := spinMatrix t
  have hM : ∀ k i, M k i = ∑ l, reflectionMatrix (standardBasisVector j₀) k l * A l i := fun k i => by
    have := congrArg (fun B : Matrix.orthogonalGroup (Fin n) ℝ => (B : Matrix (Fin n) (Fin n) ℝ) k i) ht
    simpa [M, A, Matrix.mul_apply, R, reflectionOrthogonal, spinOrthogonal] using this
  have hAorth : ∀ j k, ∑ i, A j i * A k i = if j = k then 1 else 0 :=
    of_mem_orthogonalGroup_iff.1 (of_spinMatrix_mem_orthogonalGroup s)
  have hMorth : ∀ j k, ∑ i, M i j * M i k = if j = k then 1 else 0 :=
    sum_mul_of_of_mem_orthogonalGroup (of_spinMatrix_mem_orthogonalGroup t)
  obtain ⟨e, hedef⟩ : ∃ e : Fin n → EuclideanCliffordAlgebra n,
      e = fun j => ιₙ (standardBasisVector j) := ⟨_, rfl⟩
  have hspec : ∀ (x : spinGroup (euclideanQuadraticForm n)) j,
      ∑ i, spinMatrix x j i • e i = (x : EuclideanCliffordAlgebra n) * e j *
        star (x : EuclideanCliffordAlgebra n) := fun x j => by
    rw [hedef]
    simpa [spinGroup.coe_star] using spinMatrix_spec x j
  have hspecT : ∀ j, ∑ i, M j i • e i = (t : EuclideanCliffordAlgebra n) * e j *
      star (t : EuclideanCliffordAlgebra n) := hspec t
  have hspecS : ∀ j, ∑ i, A j i • e i = (s : EuclideanCliffordAlgebra n) * e j *
      star (s : EuclideanCliffordAlgebra n) := hspec s
  have hts : star (t : EuclideanCliffordAlgebra n) * t = 1 := spinGroup.coe_star_mul_self t
  have hst : (t : EuclideanCliffordAlgebra n) * star (t : EuclideanCliffordAlgebra n) = 1 :=
    spinGroup.coe_mul_star_self t
  -- `t̄ eᵢ t = ∑ₖ Mₖᵢ eₖ`
  have hinv : ∀ i, star (t : EuclideanCliffordAlgebra n) * e i * t = ∑ k, M k i • e k := fun i => by
    have h1 : (t : EuclideanCliffordAlgebra n) * (∑ k, M k i • e k) *
        star (t : EuclideanCliffordAlgebra n) = e i := by
      simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
      simp_rw [← hspecT, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_smul, hMorth i]
      simp
    rw [← h1]
    calc star (t : EuclideanCliffordAlgebra n) * ((t : EuclideanCliffordAlgebra n) * (∑ k, M k i • e k) *
          star (t : EuclideanCliffordAlgebra n)) * t
        = (star (t : EuclideanCliffordAlgebra n) * t) * (∑ k, M k i • e k) *
            (star (t : EuclideanCliffordAlgebra n) * t) := by noncomm_ring
      _ = ∑ k, M k i • e k := by rw [hts, one_mul, mul_one]
  set u : spinGroup (euclideanQuadraticForm n) := star t * s
  refine not_spinGroup_reflection hn u fun j => ?_
  have hu : (u : EuclideanCliffordAlgebra n) = star (t : EuclideanCliffordAlgebra n) * s := by
    simp [u, spinGroup.coe_star]
  have hej : ιₙ (standardBasisVector j) = e j := by rw [hedef]
  have hej₀ : ιₙ (standardBasisVector j₀) = e j₀ := by rw [hedef]
  rw [hu, star_mul, star_star, hej, show star (t : EuclideanCliffordAlgebra n) * s * e j *
      (star (s : EuclideanCliffordAlgebra n) * t) =
      star (t : EuclideanCliffordAlgebra n) * (s * e j * star (s : EuclideanCliffordAlgebra n)) * t
      by noncomm_ring, ← hspecS j]
  simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
  simp_rw [hinv, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  have hcoef : ∀ k, ∑ i, A j i * M k i = reflectionMatrix (standardBasisVector j₀) k j := fun k => by
    simp_rw [hM k, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [show ∀ x y, A j x * (reflectionMatrix (standardBasisVector j₀) k y * A y x) =
      reflectionMatrix (standardBasisVector j₀) k y * (A j x * A y x) from fun x y => by ring,
      ← Finset.mul_sum, hAorth j]
    simp
  simp_rw [← Finset.sum_smul, hcoef]
  simp only [reflectionMatrix, sub_smul, Finset.sum_sub_distrib, ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hsum : ∑ x, (2 * standardBasisVector j₀ x * standardBasisVector j₀ j) • e x =
      (2 * standardBasisVector j₀ j) • e j₀ := by
    rw [Finset.sum_eq_single j₀ (fun x _ hx => by simp [standardBasisVector, hx]) (by simp)]
    simp [standardBasisVector]
  rw [hsum]
  by_cases hj : j = j₀
  · subst hj
    rw [ite_eq_left (rfl : j₀ = ⟨0, hn⟩)]
    simp only [standardBasisVector, Pi.single_eq_same, mul_one]
    module
  · rw [ite_eq_right (show ¬ j = ⟨0, hn⟩ from hj)]
    simp [standardBasisVector, hj]

/-- **`Spin(n) → SO(n)` has image exactly `SO(n)`** [DSS92, I.1.10.2, p. 73]: with the kernel `{±1}`
(`spinOrthogonal_eq_one_iff_eq_one_or_eq_neg_one`), `Spin(n)/{±1} ≅ SO(n)`. -/
theorem range_spinOrthogonal :
    Set.range (spinOrthogonal (n := n)) =
      {A : Matrix.orthogonalGroup (Fin n) ℝ | (A : Matrix (Fin n) (Fin n) ℝ).det = 1} :=
  Set.ext fun A => ⟨by rintro ⟨s, rfl⟩; exact det_spinOrthogonal s,
    fun h => exists_spinOrthogonal_eq A h⟩

end CliffordAnalysis
