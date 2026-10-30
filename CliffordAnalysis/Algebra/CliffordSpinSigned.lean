/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Algebra.CliffordCartanDieudonne
public import CliffordAnalysis.Algebra.CliffordPinSigned

/-!
# `Spin` with norm `±1`, and the twisted action onto `O(Q)` and `SO(Q)`

[DSS92, I.1.10.2, pp. 71–73] defines `Spin(p, q)` as the even part of `Pin(p, q)` and shows that
the twisted adjoint action maps `Pin(p, q)` onto `O(p, q)` and `Spin(p, q)` onto `SO(p, q)`.  Here:

* `twistedActionHom_eq_of_val_eq_smul`: elements differing by a nonzero scalar act alike;
* `mem_evenOdd_zero_iff_det_twistedActionHom`: **an element of the Lipschitz group is even iff its
  twisted action has determinant `1`** (finite dimension, over a field with `2` invertible);
* `spinSigned`: **the source's `Spin`**, the even elements of `pinSigned`;
  `spinGroup_le_spinSigned`: it contains mathlib's `spinGroup`;
* `mem_pinGroup_iff_mem_pinSigned`, `mem_spinGroup_iff_mem_spinSigned`: mathlib's `pinGroup` and
  `spinGroup` are the parts of `Pin` and `Spin` with `N(s) = 1`, the latter the source's `Spin⁺`;
* `exists_pinSigned_twistedActionHom_eq`: **`Pin` maps onto the isometries**: given an orthogonal
  basis of non-null vectors, every linear `f` with `Q ∘ f = Q` is `ρ(s)` for some `s ∈ Pin`;
* `det_twistedActionHom_of_mem_spinSigned`, `exists_spinSigned_twistedActionHom_eq`: **`Spin` maps
  into and onto the isometries of determinant `1`**.

Source pin: [DSS92, I.1.10.2, pp. 71–73].

## Deviations from the source

* Stated for any real quadratic module with an orthogonal basis of non-null vectors (the source
  states it for `ℝ^{p,q}`; see `Euclidean/SignatureSpin.lean` for that case and the kernel
  `{±1}`); `O` and `SO` are described as linear maps preserving `Q` (of determinant `1`), not
  as named groups.
* "Even" is membership in `evenOdd Q 0`.

See the reference key in `references.md`.
-/

@[expose] public section

open CliffordAlgebra QuadraticMap

namespace CliffordAnalysis

section Field

variable {K M : Type*} [Field K] [Invertible (2 : K)] [AddCommGroup M] [Module K M]
  {Q : QuadraticForm K M}

/-- **Elements differing by a nonzero scalar have the same twisted action.** -/
theorem twistedActionHom_eq_of_val_eq_smul {x y : lipschitzGroup Q} {r : K} (hr : r ≠ 0)
    (h : ((x : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) =
      r • ((y : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q)) :
    twistedActionHom x = twistedActionHom y := by
  refine LinearMap.ext fun w => cliffordι_injective Q ?_
  change ι Q (twistedAction x w) = ι Q (twistedAction y w)
  rw [ι_twistedAction, ι_twistedAction]
  have hinv : ((x⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) =
      r⁻¹ • ((y⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) := by
    apply Units.inv_eq_of_mul_eq_one_right
    rw [h, smul_mul_smul_comm, mul_inv_cancel₀ hr, one_smul, Units.mul_inv]
  rw [hinv, h, map_smul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul,
    mul_inv_cancel₀ hr, one_smul]

omit [Invertible (2 : K)] in
theorem prod_map_ι_mem_evenOdd (l : List M) :
    (l.map (ι Q)).prod ∈ evenOdd Q (l.length : ZMod 2) := by
  induction l with
  | nil => simpa using SetLike.GradedOne.one_mem (A := evenOdd Q)
  | cons v l ih =>
      rw [List.map_cons, List.prod_cons, List.length_cons, Nat.cast_succ, add_comm]
      exact SetLike.mul_mem_graded (ι_mem_evenOdd_one Q v) ih

/-- **An element of the Lipschitz group is even iff its twisted action has determinant `1`**
[DSS92, I.1.10.1, p. 71]. -/
theorem mem_evenOdd_zero_iff_det_twistedActionHom [FiniteDimensional K M]
    (x : lipschitzGroup Q) :
    ((x : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) ∈ evenOdd Q 0 ↔
      LinearMap.det (twistedActionHom x) = 1 := by
  obtain ⟨l, hl, hx⟩ := (mem_lipschitzGroup_iff_eq_prod _).1 x.2
  have hl' : ∀ v ∈ l, Q v ≠ 0 := fun v hv => (hl v hv).ne_zero
  obtain ⟨hdet, hinv⟩ := det_twistedActionHom_of_eq_prod hl' hx
  have h2 : (2 : K) ≠ 0 := Invertible.ne_zero 2
  have h1 : (-1 : K) ≠ 1 := fun h => h2 (by linear_combination -h)
  have : Nontrivial (CliffordAlgebra Q) := (cliffordAlgebraMap_injective Q).nontrivial
  rw [hdet, neg_one_pow_eq_one_iff_even h1]
  constructor
  · intro hev
    by_contra hodd
    rw [Nat.not_even_iff_odd] at hodd
    rw [hodd.neg_one_pow, neg_one_smul, involute_eq_of_mem_even hev] at hinv
    have h0 : (2 : K) • ((x : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) = 0 := by
      rw [two_smul]
      nth_rw 1 [hinv]
      exact neg_add_cancel _
    exact (x : (CliffordAlgebra Q)ˣ).ne_zero ((smul_eq_zero.1 h0).resolve_left h2)
  · intro hev
    have hpar := prod_map_ι_mem_evenOdd (Q := Q) l
    rwa [← hx, (ZMod.natCast_eq_zero_iff_even).2 hev] at hpar

end Field

section Real

variable {M : Type*} [AddCommGroup M] [Module ℝ M] {Q : QuadraticForm ℝ M}

/-- **The source's `Spin`**: the even elements of `Pin` [DSS92, I.1.10.2, p. 72]. -/
def spinSigned (Q : QuadraticForm ℝ M) : Subgroup (CliffordAlgebra Q)ˣ where
  carrier := {x | x ∈ pinSigned Q ∧ (x : CliffordAlgebra Q) ∈ evenOdd Q 0}
  one_mem' := ⟨one_mem _, by simpa using SetLike.GradedOne.one_mem (A := evenOdd Q)⟩
  mul_mem' := by
    rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
    exact ⟨mul_mem hx hy, by simpa using SetLike.mul_mem_graded hx' hy'⟩
  inv_mem' := by
    rintro x ⟨hx, hx'⟩
    refine ⟨inv_mem hx, ?_⟩
    obtain ⟨s, hs, hN⟩ : ∃ s : ℝ, s * s = 1 ∧ star (x : CliffordAlgebra Q) * x = s • 1 := by
      rcases hx.2 with h | h
      · exact ⟨1, by norm_num, by simpa using h⟩
      · exact ⟨-1, by norm_num, by simpa using h⟩
    have hinv : ((x⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) =
        s • star (x : CliffordAlgebra Q) := by
      apply Units.inv_eq_of_mul_eq_one_left
      rw [smul_mul_assoc, hN, smul_smul, hs, one_smul]
    have hstar : star (x : CliffordAlgebra Q) ∈ evenOdd Q 0 := by
      rw [star_def, involute_eq_of_mem_even hx']
      exact (reverse_mem_evenOdd_iff Q).2 hx'
    rw [hinv]
    exact Submodule.smul_mem _ s hstar

theorem spinSigned_le_pinSigned : spinSigned Q ≤ pinSigned Q := fun _ hx => hx.1

/-- mathlib's `spinGroup` (`N = 1`) lies in the source's `Spin`. -/
theorem spinGroup_le_spinSigned {x : (CliffordAlgebra Q)ˣ}
    (hx : (x : CliffordAlgebra Q) ∈ spinGroup Q) : x ∈ spinSigned Q := by
  refine ⟨pinGroup_le_pinSigned (spinGroup.mem_pin hx), ?_⟩
  rw [← even_toSubmodule]
  exact spinGroup.mem_even hx

/-- **mathlib's `pinGroup` is the part of `Pin` with `N(s) = 1`**. -/
theorem mem_pinGroup_iff_mem_pinSigned {x : (CliffordAlgebra Q)ˣ} :
    (x : CliffordAlgebra Q) ∈ pinGroup Q ↔
      x ∈ pinSigned Q ∧ star (x : CliffordAlgebra Q) * x = 1 := by
  refine ⟨fun hx => ⟨pinGroup_le_pinSigned hx, pinGroup.star_mul_self_of_mem hx⟩,
    fun ⟨hx, hN⟩ => pinGroup.units_mem_iff.2 ⟨hx.1, Unitary.mem_iff.2 ⟨hN, ?_⟩⟩⟩
  have : star (x : CliffordAlgebra Q) = ↑x⁻¹ := by
    rw [← mul_one (star (x : CliffordAlgebra Q)), ← Units.mul_inv x, ← mul_assoc, hN, one_mul]
  rw [this, Units.mul_inv]

/-- **mathlib's `spinGroup` is the source's `Spin⁺`**: the part of `Spin` with `N(s) = 1`
[DSS92, I.1.10.2, p. 73]. -/
theorem mem_spinGroup_iff_mem_spinSigned {x : (CliffordAlgebra Q)ˣ} :
    (x : CliffordAlgebra Q) ∈ spinGroup Q ↔
      x ∈ spinSigned Q ∧ star (x : CliffordAlgebra Q) * x = 1 := by
  refine ⟨fun hx => ⟨spinGroup_le_spinSigned hx, spinGroup.star_mul_self_of_mem hx⟩,
    fun ⟨hx, hN⟩ => spinGroup.mem_iff.2 ⟨mem_pinGroup_iff_mem_pinSigned.2 ⟨hx.1, hN⟩, ?_⟩⟩
  have h := hx.2
  rw [← even_toSubmodule] at h
  exact h

/-- **`Pin` maps onto the isometries** [DSS92, I.1.10.2, p. 73]: given a basis of pairwise
orthogonal non-null vectors, every linear `f` with `Q ∘ f = Q` is `ρ(s)` with `s ∈ Pin`. -/
theorem exists_pinSigned_twistedActionHom_eq {n : ℕ} (b : Module.Basis (Fin n) ℝ M)
    (hb : ∀ i j, i ≠ j → polar Q (b i) (b j) = 0) (hbQ : ∀ i, Q (b i) ≠ 0)
    {f : M →ₗ[ℝ] M} (hf : ∀ v, Q (f v) = Q v) :
    ∃ x : lipschitzGroup Q, (x : (CliffordAlgebra Q)ˣ) ∈ pinSigned Q ∧ twistedActionHom x = f := by
  obtain ⟨-, -, -, -, x, hx, -⟩ := exists_twistedActionHom_eq_of_isometry b hb hbQ hf
  obtain ⟨r, hr, y, hy, hxy⟩ := exists_pos_smul_mem_pinSigned x.2
  exact ⟨⟨y, hy.1⟩, hy, by rw [← hx]; exact (twistedActionHom_eq_of_val_eq_smul hr.ne' hxy).symm⟩

/-- **`Spin` acts by isometries of determinant `1`** [DSS92, I.1.10.2, p. 73]. -/
theorem det_twistedActionHom_of_mem_spinSigned [FiniteDimensional ℝ M] {x : lipschitzGroup Q}
    (hx : (x : (CliffordAlgebra Q)ˣ) ∈ spinSigned Q) :
    LinearMap.det (twistedActionHom x) = 1 :=
  (mem_evenOdd_zero_iff_det_twistedActionHom x).1 hx.2

/-- **`Spin` maps onto the isometries of determinant `1`** [DSS92, I.1.10.2, p. 73]. -/
theorem exists_spinSigned_twistedActionHom_eq [FiniteDimensional ℝ M] {n : ℕ}
    (b : Module.Basis (Fin n) ℝ M) (hb : ∀ i j, i ≠ j → polar Q (b i) (b j) = 0)
    (hbQ : ∀ i, Q (b i) ≠ 0) {f : M →ₗ[ℝ] M} (hf : ∀ v, Q (f v) = Q v)
    (hdet : LinearMap.det f = 1) :
    ∃ x : lipschitzGroup Q, (x : (CliffordAlgebra Q)ˣ) ∈ spinSigned Q ∧
      twistedActionHom x = f := by
  obtain ⟨x, hx, rfl⟩ := exists_pinSigned_twistedActionHom_eq b hb hbQ hf
  exact ⟨x, ⟨hx, (mem_evenOdd_zero_iff_det_twistedActionHom x).2 hdet⟩, rfl⟩

end Real

end CliffordAnalysis
