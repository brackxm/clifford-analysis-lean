/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
import CliffordAnalysis.Spherical.CliffordGroup
import CliffordAnalysis.Spherical.PinQuotient

/-!
# `Γ(n)/ℝ₊ ≅ Pin(n)`, `Γ(n)/ℝ* ≅ O(n)` and their even forms

[DSS92, I.1.10.1–2, pp. 71–72]: the spinorial norm `N(s) = s̄ s` of the Clifford group `Γ(n)`
(mathlib's `lipschitzGroup`, `Spherical/CliffordGroup.lean`) is a positive real
(`star_mul_self_eq_spinorNorm`, `spinorNorm_pos`), multiplicative (`spinorNorm_mul`), and
`s ↦ s/√N(s)` is a homomorphism onto `Pin(n)` (`lipschitzToPin`, `lipschitzToPin_surjective`) whose
kernel is the positive reals (`mem_ker_lipschitzToPin`), so `Γ(n)/ℝ₊ ≅ Pin(n)`
(`lipschitzQuotientPinEquiv`). Composed with `Pin(n) → O(n)` (`Spherical/PinQuotient.lean`) it is
onto `O(n)` with kernel the nonzero reals (`mem_ker_lipschitzHom`), so `Γ(n)/ℝ* ≅ O(n)`
(`lipschitzQuotientEquiv`), `n ≥ 1`. Positivity: `s = w r` with `w ∈ Pin(n)`, so `N(s) = r²`.

The even Clifford group `Γ⁺(n) = Γ(n) ∩ Cl⁺_{0,n}` (`evenLipschitzGroup`, closed under inverses as
`s⁻¹ = N(s)⁻¹ s̄`) maps onto `Spin(n)` with kernel the positive reals, so `Γ⁺(n)/ℝ₊ ≅ Spin(n)`
(`evenLipschitzQuotientSpinEquiv`), and onto `SO(n)` with kernel the nonzero reals, so
`Γ⁺(n)/ℝ* ≅ SO(n)` (`evenLipschitzQuotientEquiv`, `mem_range_evenLipschitzHom`).

See the reference key in `references.md`.
-/

noncomputable section

open CliffordAlgebra

namespace CliffordAnalysis

variable {n : ℕ}

/-- The spinorial norm, the scalar part of `s̄ s`. -/
def spinorNorm (x : EuclideanCliffordAlgebra n) : ℝ :=
  (euclideanCliffordBasis n).repr (star x * x) ∅

theorem repr_algebraMap_empty (r : ℝ) :
    (euclideanCliffordBasis n).repr (algebraMap ℝ (EuclideanCliffordAlgebra n) r) ∅ = r := by
  rw [Algebra.algebraMap_eq_smul_one, ← euclideanCliffordBasis_empty, map_smul,
    Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one]

theorem spinorNorm_algebraMap (r : ℝ) :
    spinorNorm (algebraMap ℝ (EuclideanCliffordAlgebra n) r) = r ^ 2 := by
  rw [spinorNorm, star_algebraMap, ← map_mul, repr_algebraMap_empty, sq]

/-- **`s̄ s = N(s)`** on the Clifford group. -/
theorem star_mul_self_eq_spinorNorm (hn : 0 < n) {s : (EuclideanCliffordAlgebra n)ˣ}
    (hs : s ∈ lipschitzGroup (euclideanQuadraticForm n)) :
    star (s : EuclideanCliffordAlgebra n) * s =
      algebraMap ℝ _ (spinorNorm (s : EuclideanCliffordAlgebra n)) := by
  obtain ⟨r, -, hr⟩ := exists_star_mul_self_eq_algebraMap hn hs
  rw [spinorNorm, hr, repr_algebraMap_empty]

theorem mul_star_self_eq_spinorNorm (hn : 0 < n) {s : (EuclideanCliffordAlgebra n)ˣ}
    (hs : s ∈ lipschitzGroup (euclideanQuadraticForm n)) :
    (s : EuclideanCliffordAlgebra n) * star (s : EuclideanCliffordAlgebra n) =
      algebraMap ℝ _ (spinorNorm (s : EuclideanCliffordAlgebra n)) := by
  calc (s : EuclideanCliffordAlgebra n) * star (s : EuclideanCliffordAlgebra n)
      = s * (star (s : EuclideanCliffordAlgebra n) * s) * ↑s⁻¹ := by
        simp only [mul_assoc, Units.mul_inv, mul_one]
    _ = _ := by
        rw [star_mul_self_eq_spinorNorm hn hs, ← Algebra.commutes, mul_assoc, Units.mul_inv,
          mul_one]

/-- **`N(s) > 0`**: `s = w r`, `w ∈ Pin(n)`, so `N(s) = r²`. -/
theorem spinorNorm_pos (hn : 0 < n) {s : (EuclideanCliffordAlgebra n)ˣ}
    (hs : s ∈ lipschitzGroup (euclideanQuadraticForm n)) :
    0 < spinorNorm (s : EuclideanCliffordAlgebra n) := by
  obtain ⟨w, r, hr0, hsw⟩ := exists_eq_mul_algebraMap_of_mem_lipschitzGroup hn hs
  have : star (s : EuclideanCliffordAlgebra n) * s = algebraMap ℝ _ (r ^ 2) := by
    rw [hsw, star_mul, star_algebraMap, mul_assoc, ← mul_assoc (star _),
      pinGroup.star_mul_self_of_mem w.2, one_mul, ← map_mul, sq]
  rw [spinorNorm, this, repr_algebraMap_empty]
  positivity

/-- **`N(st) = N(s) N(t)`**. -/
theorem spinorNorm_mul (hn : 0 < n) {s t : (EuclideanCliffordAlgebra n)ˣ}
    (hs : s ∈ lipschitzGroup (euclideanQuadraticForm n))
    (ht : t ∈ lipschitzGroup (euclideanQuadraticForm n)) :
    spinorNorm ((s * t : (EuclideanCliffordAlgebra n)ˣ) : EuclideanCliffordAlgebra n) =
      spinorNorm (s : EuclideanCliffordAlgebra n) *
        spinorNorm (t : EuclideanCliffordAlgebra n) := by
  have : star ((s * t : (EuclideanCliffordAlgebra n)ˣ) : EuclideanCliffordAlgebra n) * ↑(s * t) =
      algebraMap ℝ _ (spinorNorm (s : EuclideanCliffordAlgebra n) *
        spinorNorm (t : EuclideanCliffordAlgebra n)) := by
    rw [Units.val_mul, star_mul, mul_assoc, ← mul_assoc (star _) (s : EuclideanCliffordAlgebra n),
      star_mul_self_eq_spinorNorm hn hs, Algebra.commutes, ← mul_assoc,
      star_mul_self_eq_spinorNorm hn ht, ← map_mul, mul_comm]
  rw [spinorNorm, this, repr_algebraMap_empty]

/-- `s/√N(s)` lies in `Pin(n)`. -/
theorem smul_mem_pinGroup (hn : 0 < n) {s : (EuclideanCliffordAlgebra n)ˣ}
    (hs : s ∈ lipschitzGroup (euclideanQuadraticForm n)) :
    (Real.sqrt (spinorNorm (s : EuclideanCliffordAlgebra n)))⁻¹ • (s : EuclideanCliffordAlgebra n) ∈
      pinGroup (euclideanQuadraticForm n) := by
  set N := spinorNorm (s : EuclideanCliffordAlgebra n)
  have hN := spinorNorm_pos hn hs
  set c := (Real.sqrt N)⁻¹ with hc
  have hc0 : c ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr hN).ne'
  have hcc : c * c * N = 1 := by
    rw [hc, ← mul_inv, Real.mul_self_sqrt hN.le, inv_mul_cancel₀ hN.ne']
  let cu : (EuclideanCliffordAlgebra n)ˣ :=
    Units.map (algebraMap ℝ (EuclideanCliffordAlgebra n)).toMonoidHom (Units.mk0 c hc0)
  have hcu : (cu : EuclideanCliffordAlgebra n) = algebraMap ℝ _ c := rfl
  have hval : ((s * cu : (EuclideanCliffordAlgebra n)ˣ) : EuclideanCliffordAlgebra n) =
      c • (s : EuclideanCliffordAlgebra n) := by
    rw [Units.val_mul, hcu, ← Algebra.commutes, Algebra.smul_def]
  rw [← hval]
  refine pinGroup.units_mem_iff.mpr
    ⟨mul_mem hs (mem_lipschitzGroup_of_coe_eq_algebraMap hn hcu), ?_⟩
  rw [hval, Unitary.mem_iff, CliffordAlgebra.star_smul, smul_mul_smul_comm, smul_mul_smul_comm,
    star_mul_self_eq_spinorNorm hn hs, mul_star_self_eq_spinorNorm hn hs,
    Algebra.algebraMap_eq_smul_one, smul_smul, hcc, one_smul]
  exact ⟨rfl, rfl⟩

/-- **`s ↦ s/√N(s)`**, `Γ(n) → Pin(n)`. -/
def lipschitzToPin (hn : 0 < n) :
    lipschitzGroup (euclideanQuadraticForm n) →* pinGroup (euclideanQuadraticForm n) where
  toFun s := ⟨_, smul_mem_pinGroup hn s.2⟩
  map_one' := Subtype.ext (by
    simp only [OneMemClass.coe_one, Units.val_one, OneMemClass.coe_one]
    rw [show spinorNorm (1 : EuclideanCliffordAlgebra n) = 1 by
      simpa using spinorNorm_algebraMap (n := n) 1, Real.sqrt_one, inv_one, one_smul])
  map_mul' s t := Subtype.ext (by
    simp only [Subgroup.coe_mul, Submonoid.coe_mul]
    rw [spinorNorm_mul hn s.2 t.2, Real.sqrt_mul (spinorNorm_pos hn s.2).le, mul_inv,
      Units.val_mul, smul_mul_smul_comm, mul_comm (Real.sqrt _)⁻¹])

theorem coe_lipschitzToPin (hn : 0 < n) (s : lipschitzGroup (euclideanQuadraticForm n)) :
    (lipschitzToPin hn s : EuclideanCliffordAlgebra n) =
      (Real.sqrt
        (spinorNorm ((s : (EuclideanCliffordAlgebra n)ˣ) : EuclideanCliffordAlgebra n)))⁻¹ •
        ((s : (EuclideanCliffordAlgebra n)ˣ) : EuclideanCliffordAlgebra n) :=
  rfl

theorem lipschitzToPin_surjective (hn : 0 < n) : Function.Surjective (lipschitzToPin hn) := by
  intro p
  let u : (EuclideanCliffordAlgebra n)ˣ :=
    ⟨p, star (p : EuclideanCliffordAlgebra n), pinGroup.mul_star_self_of_mem p.2,
      pinGroup.star_mul_self_of_mem p.2⟩
  have hu : u ∈ lipschitzGroup (euclideanQuadraticForm n) :=
    pinGroup.units_mem_lipschitzGroup (x := u) p.2
  refine ⟨⟨u, hu⟩, Subtype.ext ?_⟩
  rw [coe_lipschitzToPin]
  change (Real.sqrt (spinorNorm (p : EuclideanCliffordAlgebra n)))⁻¹ •
    (p : EuclideanCliffordAlgebra n) = p
  rw [spinorNorm, pinGroup.star_mul_self_of_mem p.2, ← map_one (algebraMap ℝ _),
    repr_algebraMap_empty, Real.sqrt_one, inv_one, one_smul]

/-- **The kernel of `Γ(n) → Pin(n)` is the positive reals.** -/
theorem mem_ker_lipschitzToPin (hn : 0 < n) (s : lipschitzGroup (euclideanQuadraticForm n)) :
    s ∈ (lipschitzToPin hn).ker ↔
      ∃ r : ℝ, 0 < r ∧ ((s : (EuclideanCliffordAlgebra n)ˣ) : EuclideanCliffordAlgebra n) =
        algebraMap ℝ _ r := by
  rw [MonoidHom.mem_ker, ← Subtype.coe_inj, coe_lipschitzToPin, OneMemClass.coe_one]
  set N := spinorNorm ((s : (EuclideanCliffordAlgebra n)ˣ) : EuclideanCliffordAlgebra n)
  have hN := spinorNorm_pos hn s.2
  have hsq := Real.sqrt_pos.mpr hN
  constructor
  · intro h
    refine ⟨Real.sqrt N, hsq, ?_⟩
    rw [inv_smul_eq_iff₀ hsq.ne'] at h
    rw [h, Algebra.algebraMap_eq_smul_one]
  · rintro ⟨r, hr, hsr⟩
    have hNr : N = r ^ 2 := by rw [show N = spinorNorm _ from rfl, hsr, spinorNorm_algebraMap]
    rw [hNr, Real.sqrt_sq hr.le, hsr, Algebra.algebraMap_eq_smul_one, smul_smul,
      inv_mul_cancel₀ hr.ne', one_smul]

/-- **`Γ(n)/ℝ₊ ≅ Pin(n)`** [DSS92, I.1.10.2, p. 72]. -/
def lipschitzQuotientPinEquiv (hn : 0 < n) :
    lipschitzGroup (euclideanQuadraticForm n) ⧸ (lipschitzToPin hn).ker ≃*
      pinGroup (euclideanQuadraticForm n) :=
  QuotientGroup.quotientKerEquivOfSurjective _ (lipschitzToPin_surjective hn)

/-- `Γ(n) → O(n)`, through `Pin(n)`. -/
def lipschitzHom (hn : 0 < n) :
    lipschitzGroup (euclideanQuadraticForm n) →* Matrix.orthogonalGroup (Fin n) ℝ :=
  pinHom.comp (lipschitzToPin hn)

theorem lipschitzHom_surjective (hn : 0 < n) : Function.Surjective (lipschitzHom hn) :=
  pinHom_surjective.comp (lipschitzToPin_surjective hn)

/-- **The kernel of `Γ(n) → O(n)` is the nonzero reals.** -/
theorem mem_ker_lipschitzHom (hn : 0 < n) (s : lipschitzGroup (euclideanQuadraticForm n)) :
    s ∈ (lipschitzHom hn).ker ↔
      ∃ r : ℝ, r ≠ 0 ∧ ((s : (EuclideanCliffordAlgebra n)ˣ) : EuclideanCliffordAlgebra n) =
        algebraMap ℝ _ r := by
  rw [lipschitzHom, MonoidHom.mem_ker, MonoidHom.comp_apply, ← MonoidHom.mem_ker,
    mem_ker_pinHom hn, coe_lipschitzToPin]
  set N := spinorNorm ((s : (EuclideanCliffordAlgebra n)ˣ) : EuclideanCliffordAlgebra n)
  have hsq := Real.sqrt_pos.mpr (spinorNorm_pos hn s.2)
  constructor
  · rintro (h | h)
    · refine ⟨Real.sqrt N, hsq.ne', ?_⟩
      rw [inv_smul_eq_iff₀ hsq.ne'] at h
      rw [h, Algebra.algebraMap_eq_smul_one]
    · refine ⟨-Real.sqrt N, neg_ne_zero.mpr hsq.ne', ?_⟩
      rw [inv_smul_eq_iff₀ hsq.ne'] at h
      rw [h, Algebra.algebraMap_eq_smul_one, smul_neg, neg_smul]
  · rintro ⟨r, hr, hsr⟩
    have hNr : N = r ^ 2 := by rw [show N = spinorNorm _ from rfl, hsr, spinorNorm_algebraMap]
    rw [hNr, Real.sqrt_sq_eq_abs, hsr, Algebra.algebraMap_eq_smul_one, smul_smul]
    rcases lt_or_gt_of_ne hr with h | h
    · right
      rw [abs_of_neg h, inv_neg, neg_mul, inv_mul_cancel₀ hr, neg_smul, one_smul]
    · left
      rw [abs_of_pos h, inv_mul_cancel₀ hr, one_smul]

/-- **`Γ(n)/ℝ* ≅ O(n)`** [DSS92, I.1.10.1, p. 71]. -/
def lipschitzQuotientEquiv (hn : 0 < n) :
    lipschitzGroup (euclideanQuadraticForm n) ⧸ (lipschitzHom hn).ker ≃*
      Matrix.orthogonalGroup (Fin n) ℝ :=
  QuotientGroup.quotientKerEquivOfSurjective _ (lipschitzHom_surjective hn)

theorem mem_even_iff_mem_evenOdd_zero {x : EuclideanCliffordAlgebra n} :
    x ∈ even (euclideanQuadraticForm n) ↔ x ∈ evenOdd (euclideanQuadraticForm n) 0 := by
  rw [← even_toSubmodule]
  rfl

/-- **The even Clifford group** `Γ⁺(n) = Γ(n) ∩ Cl⁺_{0,n}`, `n ≥ 1`. -/
def evenLipschitzGroup (hn : 0 < n) : Subgroup (EuclideanCliffordAlgebra n)ˣ where
  carrier := {s | s ∈ lipschitzGroup (euclideanQuadraticForm n) ∧
    (s : EuclideanCliffordAlgebra n) ∈ even (euclideanQuadraticForm n)}
  mul_mem' hs ht := ⟨mul_mem hs.1 ht.1, by rw [Units.val_mul]; exact mul_mem hs.2 ht.2⟩
  one_mem' := ⟨one_mem _, by rw [Units.val_one]; exact one_mem _⟩
  inv_mem' {s} hs := by
    refine ⟨inv_mem hs.1, ?_⟩
    have hN := spinorNorm_pos hn hs.1
    have hinv : (↑s⁻¹ : EuclideanCliffordAlgebra n) =
        (spinorNorm (s : EuclideanCliffordAlgebra n))⁻¹ •
          star (s : EuclideanCliffordAlgebra n) := by
      calc (↑s⁻¹ : EuclideanCliffordAlgebra n)
          = ((spinorNorm (s : EuclideanCliffordAlgebra n))⁻¹ *
              spinorNorm (s : EuclideanCliffordAlgebra n)) •
                (↑s⁻¹ : EuclideanCliffordAlgebra n) := by
            rw [inv_mul_cancel₀ hN.ne', one_smul]
        _ = (spinorNorm (s : EuclideanCliffordAlgebra n))⁻¹ •
              (star (s : EuclideanCliffordAlgebra n) * s * ↑s⁻¹) := by
            rw [mul_smul, Algebra.smul_def (spinorNorm _), star_mul_self_eq_spinorNorm hn hs.1]
        _ = _ := by rw [mul_assoc, Units.mul_inv, mul_one]
    rw [hinv]
    refine Subalgebra.smul_mem _ ?_ _
    rw [mem_even_iff_mem_evenOdd_zero, star_def, reverse_mem_evenOdd_iff,
      involute_mem_evenOdd_iff, ← mem_even_iff_mem_evenOdd_zero]
    exact hs.2

/-- **`s ↦ s/√N(s)`**, `Γ⁺(n) → Spin(n)`. -/
def evenLipschitzToSpin (hn : 0 < n) :
    evenLipschitzGroup hn →* spinGroup (euclideanQuadraticForm n) :=
  ((pinGroup (euclideanQuadraticForm n)).subtype.comp ((lipschitzToPin hn).comp
    (Subgroup.inclusion (show evenLipschitzGroup hn ≤ lipschitzGroup (euclideanQuadraticForm n) from
      fun _ hs => hs.1)))).codRestrict (spinGroup (euclideanQuadraticForm n))
    fun s => ⟨(lipschitzToPin hn ⟨s, s.2.1⟩).2, by
      change (lipschitzToPin hn ⟨s, s.2.1⟩ : EuclideanCliffordAlgebra n) ∈ _
      rw [coe_lipschitzToPin]
      exact Subalgebra.smul_mem _ s.2.2 _⟩

theorem coe_evenLipschitzToSpin (hn : 0 < n) (s : evenLipschitzGroup hn) :
    (evenLipschitzToSpin hn s : EuclideanCliffordAlgebra n) =
      (lipschitzToPin hn ⟨s, s.2.1⟩ : EuclideanCliffordAlgebra n) :=
  rfl

theorem evenLipschitzToSpin_surjective (hn : 0 < n) :
    Function.Surjective (evenLipschitzToSpin hn) := by
  intro p
  obtain ⟨⟨u, hu⟩, hup⟩ := lipschitzToPin_surjective hn ⟨p, p.2.1⟩
  have hcoe : (lipschitzToPin hn ⟨u, hu⟩ : EuclideanCliffordAlgebra n) = p :=
    congrArg Subtype.val hup
  have hN := Real.sqrt_pos.mpr (spinorNorm_pos hn hu)
  have hue : (u : EuclideanCliffordAlgebra n) ∈ even (euclideanQuadraticForm n) := by
    change (Real.sqrt (spinorNorm (u : EuclideanCliffordAlgebra n)))⁻¹ •
      (u : EuclideanCliffordAlgebra n) = p at hcoe
    rw [inv_smul_eq_iff₀ hN.ne'] at hcoe
    rw [hcoe]
    exact Subalgebra.smul_mem _ p.2.2 _
  exact ⟨⟨u, hu, hue⟩, Subtype.ext hcoe⟩

/-- **The kernel of `Γ⁺(n) → Spin(n)` is the positive reals.** -/
theorem mem_ker_evenLipschitzToSpin (hn : 0 < n) (s : evenLipschitzGroup hn) :
    s ∈ (evenLipschitzToSpin hn).ker ↔
      ∃ r : ℝ, 0 < r ∧ ((s : (EuclideanCliffordAlgebra n)ˣ) : EuclideanCliffordAlgebra n) =
        algebraMap ℝ _ r := by
  rw [← mem_ker_lipschitzToPin hn ⟨s, s.2.1⟩, MonoidHom.mem_ker, MonoidHom.mem_ker,
    ← Subtype.coe_inj, ← Subtype.coe_inj, coe_evenLipschitzToSpin]
  rfl

/-- **`Γ⁺(n)/ℝ₊ ≅ Spin(n)`** [DSS92, I.1.10.2, p. 72]. -/
def evenLipschitzQuotientSpinEquiv (hn : 0 < n) :
    evenLipschitzGroup hn ⧸ (evenLipschitzToSpin hn).ker ≃* spinGroup (euclideanQuadraticForm n) :=
  QuotientGroup.quotientKerEquivOfSurjective _ (evenLipschitzToSpin_surjective hn)

/-- `Γ⁺(n) → SO(n)`, through `Spin(n)`. -/
def evenLipschitzHom (hn : 0 < n) :
    evenLipschitzGroup hn →* Matrix.orthogonalGroup (Fin n) ℝ :=
  spinHom.comp (evenLipschitzToSpin hn)

/-- **The image of `Γ⁺(n)` is `SO(n)`.** -/
theorem mem_range_evenLipschitzHom (hn : 0 < n) (A : Matrix.orthogonalGroup (Fin n) ℝ) :
    A ∈ (evenLipschitzHom hn).range ↔ (A : Matrix (Fin n) (Fin n) ℝ).det = 1 := by
  rw [← mem_range_spinHom]
  constructor
  · rintro ⟨s, rfl⟩
    exact ⟨_, rfl⟩
  · rintro ⟨p, rfl⟩
    obtain ⟨s, rfl⟩ := evenLipschitzToSpin_surjective hn p
    exact ⟨s, rfl⟩

/-- **The kernel of `Γ⁺(n) → SO(n)` is the nonzero reals.** -/
theorem mem_ker_evenLipschitzHom (hn : 0 < n) (s : evenLipschitzGroup hn) :
    s ∈ (evenLipschitzHom hn).ker ↔
      ∃ r : ℝ, r ≠ 0 ∧ ((s : (EuclideanCliffordAlgebra n)ˣ) : EuclideanCliffordAlgebra n) =
        algebraMap ℝ _ r := by
  rw [← mem_ker_lipschitzHom hn ⟨s, s.2.1⟩]
  rfl

/-- **`Γ⁺(n)/ℝ* ≅ SO(n)`** [DSS92, I.1.10.1, p. 71], the image being the orthogonal matrices of
determinant `1` (`mem_range_evenLipschitzHom`). -/
def evenLipschitzQuotientEquiv (hn : 0 < n) :
    evenLipschitzGroup hn ⧸ (evenLipschitzHom hn).ker ≃* (evenLipschitzHom hn).range :=
  QuotientGroup.quotientKerEquivRange _

end CliffordAnalysis
