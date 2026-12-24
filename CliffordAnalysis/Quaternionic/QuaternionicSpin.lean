/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hermitian.ComplexStructureCover

/-!
# `Spin_I(4p)` and `Spin_Q(4p)`

[BDeSELS14, §3] (pp. 4–11), the Clifford-algebra half: the spin elements and bivectors of the
complex structure `I_{4p}` and of the quaternionic structure `(I_{4p}, J_{4p}, K_{4p})` on `ℝ^{4p}`.
The algebra is `Cl_{0,4p}` = `EuclideanCliffordAlgebra (n + n)`, `n = 2p` (for the quaternionic
part `n = p + p`), with generators `euclideanCliffordGenerator`.

**Coordinates (a departure from the paper's numbering).** The paper's `e_{2k−1}`, `e_{2k}`
(`k = 1, …, 2p`) are `e_{xₖ} = e_{Fin.castAdd n k}`, `e_{yₖ} = e_{Fin.natAdd n k}` (the library's
Hermitean coordinates, `hermIdx`); for the quaternionic structure the complex index `k` runs over
`cⱼ = Fin.castAdd p j` and `dⱼ = Fin.natAdd p j`, so that the paper's `e_{4j−3}, e_{4j−2}, e_{4j−1},
e_{4j}` are `e_{x(cⱼ)}, e_{y(cⱼ)}, e_{x(dⱼ)}, e_{y(dⱼ)}`. The structures are maps of vectors
(`complexI`, `quaternionicJMap`, `quaternionicKMap = J ∘ I`): `I e_{xₖ} = e_{yₖ}`, `I e_{yₖ} = −e_{xₖ}`;
`J e_{x(cⱼ)} = e_{x(dⱼ)}`, `J e_{x(dⱼ)} = −e_{x(cⱼ)}`, `J e_{y(cⱼ)} = −e_{y(dⱼ)}`,
`J e_{y(dⱼ)} = e_{y(cⱼ)}`, as read off the rows of the printed `I₄`, `J_{4p}` (p. 7) and checked on
the examples of pp. 6 and 10–11. The paper's matrices act on row vectors (`Y = X A`); the
library's rotation `spinHom s` and `LinearMap.toMatrix'` act on columns, so they are the transposes;
commuting with a structure is the same condition either way.

**Rotations.** `s ∈ Spin(4p)` acts by `X ↦ s X s̄` with matrix `spinHom s` (`ι_spinHom_mulVec`); a spin
element conjugating every vector by `T` has rotation `T` (`spinHom_eq_toMatrix'`). The sign question
of a double covering is settled by the scalar part: conjugation keeps `⟨·⟩₀`, so `s t = −t s` is
impossible when `⟨t⟩₀ ≠ 0`, and then `s` commutes with `t` iff the rotations commute
(`commute_iff_spinHom_commute`); `⟨s_I⟩₀ = (√2/2)^{2p}` and `⟨s_J⟩₀ = 2^{−p}`
(`cliffordScalarCoord_sI`, `cliffordScalarCoord_sQJ`), by the trace argument `⟨eₐ y⟩₀ = 0` when `eₐ`
anticommutes with `y` (`cliffordScalarCoord_eq_zero_of_anticommute`).

**`s_I` and `Spin_I(4p)`** (§3.1, (2)): `s_I = ∏ₖ (√2/2)(1 + e_{xₖ} e_{yₖ})` (`sI`, built from the
quarter turns `quarterRotor`) lies in `Spin(4p)`, conjugates `X` into `I[X]` (`sI_mul_ι_mul_star`,
`spinHom_sI`) and is the inverse `s̄_J` of the library's `s_J` of [BBDeSESS07] (`sI_eq_star_sJ`), so
`Spin_I(4p)` (`spinGroupI`) is the library's `Spin_J(2n)` (`spinGroupI_eq_spinJ`), the preimage of
`SO_I(4p)` (`mem_spinGroupI_iff_commute`, `mem_spinGroupI_iff_hermRotation`) mapped onto it
(`exists_spinGroupI_spinHom_eq`).

**Readings of `exp`.** The library has no exponential on `Cl_{0,4p}`; the paper applies `exp` only to
`θ b` with `b = eₐ e_b`, `b² = −1`, and to sums of commuting such terms, and `exp(θ eₐ e_b)` is read
as the rotor `cos θ + sin θ eₐ e_b` (`spinRotor` of angle `2θ`), a sum of commuting terms as the
product of the rotors: `exp(σ_I) = s_I` (`prod_spinRotor_eq_sI`), `exp(σⱼₖ)`, `exp(σ̃ⱼₖ)`
(`spinIGenOne_eq_spinRotor`, `spinIGenTwo_eq_spinRotor`), `exp(σ_J) = s_J`
(`prod_spinRotor_eq_sQJ`).

**The Lie algebras.** The bivectors are identified with `so(4p)` by `b ↦ (x ↦ [b, x])`
(`bivectorAdRaw`; `½ eᵢ eⱼ ↦ (eᵢ ↦ eⱼ, eⱼ ↦ −eᵢ)`, the transpose of the paper's matrix with `1` at
`(i, j)`), an injective Lie algebra map, so bivectors commute iff their maps do
(`commute_iff_bivectorAdRaw_commute`). `σ_I ↦ (π/2) I` and `σ_J ↦ (π/2) J`
(`bivectorAdRaw_sigmaI`, `bivectorAdRaw_sigmaQJ`), whence the bivector half of Proposition 3
(`commute_sigmaI_iff`) and `spin_Q(4p) ≅ so_Q(4p)` (`commute_sigmaI_sigmaQJ_iff`). The listed
bivectors `σⱼ`, `σⱼₖ`, `σ̃ⱼₖ` commute with `σ_I` (`commute_sigmaIOne`, …) and their quarter turns
lie in `Spin_I(4p)` (`quarterRotor_mem_spinGroupI`, `spinIGenOne_mem_spinGroupI`,
`spinIGenTwo_mem_spinGroupI`, the conjugates of [BBDeSESS07, Proposition 2.3]).

**`s_J` and `Spin_Q(4p)`** (§3.2, (3)): `s_J = ∏ⱼ ½(1 + e_{x(cⱼ)} e_{x(dⱼ)})(1 − e_{y(cⱼ)} e_{y(dⱼ)})`
(`sQJ`) conjugates `X` into `J[X]` (`sQJ_mul_ι_mul_star`); `Spin_Q(4p)` (`spinGroupQ`) is the
preimage of the rotations commuting with `I` and `J` (`mem_spinGroupQ_iff_commute`), they then
commute with `K` (`spinHom_commute_quaternionicK_of_mem_spinGroupQ`), and every such rotation of
determinant `1` is covered (`exists_spinGroupQ_spinHom_eq`), with kernel `{±1} ⊂ Spin_Q(4p)`
(`mem_spinGroupQ_of_mem_ker`). The seven families listed on p. 10 (`quatBivector`) commute with `σ_I`
and `σ_J` (`commute_quatBivector`), are linearly independent (`linearIndependent_quatBivector`,
read off by `x ↦ ⟨e_b eₐ x⟩₀`, `cliffordScalarCoord_pair`) and number `p(2p + 1)`
(`card_quatBivectorIndex`, `finrank_span_quatBivector`).

Not stated: that the listed bivectors span the commutant of `σ_I` and `σ_J` (so the dimension is
proved `≥ p(2p + 1)` only), that the generators of p. 5 generate `Spin_I(4p)`, and the `p = 1`
examples of pp. 6 and 10–11 (whose actions agree with the conventions above).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open ClassicalAnalysis Matrix

namespace CliffordAnalysis

-- Disequalities of indices built from `Fin.castAdd` and `Fin.natAdd`.
local macro "fin_ne" : tactic => `(tactic| (
  intro h
  simp only [Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd, ne_eq, Fin.lt_def] at *
  omega))

/-! ## Rotations, scalar parts and the sign of a commutation -/

section Generic

variable {N : ℕ}

local notation "𝔢" => euclideanCliffordGenerator (n := N)
local notation "ιN" => CliffordAlgebra.ι (euclideanQuadraticForm N)

/-- **The rotation of `s ∈ Spin(N)` on vectors**: `ι(R_s v) = s ι(v) s̄`, `R_s = spinHom s` acting
on columns. -/
theorem ι_spinHom_mulVec (s : spinGroup (euclideanQuadraticForm N)) (v : Fin N → ℝ) :
    ιN ((spinHom s : Matrix (Fin N) (Fin N) ℝ) *ᵥ v) =
      (s : EuclideanCliffordAlgebra N) * ιN v * star (s : EuclideanCliffordAlgebra N) := by
  have hent : ∀ i b, (spinHom s : Matrix (Fin N) (Fin N) ℝ) i b = spinMatrix s b i := by
    intro i b
    rw [spinHom_apply, Matrix.UnitaryGroup.inv_val]
    rfl
  calc ιN ((spinHom s : Matrix (Fin N) (Fin N) ℝ) *ᵥ v)
      = ∑ b, v b • ∑ i, spinMatrix s b i • ιN (standardBasisVector i) := by
        rw [ι_eq_sum_smul_generator]
        simp only [Matrix.mulVec, dotProduct, hent, Finset.sum_smul, Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => ?_
        rw [mul_comm]
    _ = _ := by
        simp only [spinMatrix_spec]
        rw [ι_eq_sum_smul_generator v, Finset.mul_sum, Finset.sum_mul]
        simp only [mul_smul_comm, smul_mul_assoc]
        rfl

/-- **A spin element conjugating every vector by `T` has rotation matrix `T`.** -/
theorem spinHom_eq_toMatrix' {s : spinGroup (euclideanQuadraticForm N)}
    {T : Module.End ℝ (Fin N → ℝ)}
    (h : ∀ v, (s : EuclideanCliffordAlgebra N) * ιN v * star (s : EuclideanCliffordAlgebra N) =
      ιN (T v)) :
    (spinHom s : Matrix (Fin N) (Fin N) ℝ) = LinearMap.toMatrix' T := by
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_toMatrix']
  refine LinearMap.ext fun v => ι_euclidean_injective ?_
  rw [Matrix.toLin'_apply, ι_spinHom_mulVec, h]

/-- A linear map of `Cl_{0,N}` sending each generator `eₐ` to the vector `T eₐ` sends every vector
`v` to `T v`. -/
theorem map_ι_eq_of_generator (F : EuclideanCliffordAlgebra N →ₗ[ℝ] EuclideanCliffordAlgebra N)
    (T : Module.End ℝ (Fin N → ℝ)) (h : ∀ a, F (𝔢 a) = ιN (T (Pi.single a 1))) (v : Fin N → ℝ) :
    F (ιN v) = ιN (T v) := by
  have hv : v = ∑ a, v a • (Pi.single a 1 : Fin N → ℝ) := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  rw [ι_eq_sum_smul_generator v, map_sum]
  conv_rhs => rw [hv, map_sum, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul, map_smul, map_smul]
  exact congrArg _ (h a)

/-- **The scalar part vanishes on an element anticommuting with a unit `u`, `u² = −1`**. -/
theorem cliffordScalarCoord_eq_zero_of_anticommute {u y : EuclideanCliffordAlgebra N}
    (hu : u * u = -1) (h : u * y = -(y * u)) : cliffordScalarCoord N y = 0 := by
  have h1 : u * (y * u) = y := by
    rw [← mul_assoc, h, neg_mul, mul_assoc, hu, mul_neg, mul_one, neg_neg]
  have h2 := cliffordScalarCoord_mul_comm u (y * u)
  rw [h1, mul_assoc, hu, mul_neg, mul_one, map_neg] at h2
  linarith

/-- **Commuting spin elements and commuting rotations**: for `t ∈ Spin(N)` with non-zero scalar
part, `s ∈ Spin(N)` commutes with `t` iff the rotations commute. The rotations of `s t` and `t s`
agree iff `s t = ± t s`, and `s t = −t s` would give `s t s̄ = −t`, conjugation keeping the scalar
part. -/
theorem commute_iff_spinHom_commute (s t : spinGroup (euclideanQuadraticForm N))
    (ht : cliffordScalarCoord N (t : EuclideanCliffordAlgebra N) ≠ 0) :
    (s : EuclideanCliffordAlgebra N) * (t : EuclideanCliffordAlgebra N) =
        (t : EuclideanCliffordAlgebra N) * (s : EuclideanCliffordAlgebra N) ↔
      (spinHom s : Matrix (Fin N) (Fin N) ℝ) * (spinHom t : Matrix (Fin N) (Fin N) ℝ) =
        (spinHom t : Matrix (Fin N) (Fin N) ℝ) * (spinHom s : Matrix (Fin N) (Fin N) ℝ) := by
  constructor
  · intro h
    have : s * t = t * s := Subtype.ext h
    rw [← Submonoid.coe_mul, ← Submonoid.coe_mul, ← map_mul, this, map_mul]
  · intro h
    have hst : spinHom (s * t) = spinHom (t * s) := by
      rw [map_mul, map_mul]; exact Subtype.ext h
    have hk : s * t * (t * s)⁻¹ ∈ (spinHom (n := N)).ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hst, mul_inv_cancel]
    have hts : star ((t * s : spinGroup (euclideanQuadraticForm N)) :
        EuclideanCliffordAlgebra N) * ((t * s : spinGroup _) : EuclideanCliffordAlgebra _) = 1 :=
      spinGroup.star_mul_self_of_mem (t * s).2
    have hsplit : ∀ ε : EuclideanCliffordAlgebra N,
        ((s * t * (t * s)⁻¹ : spinGroup (euclideanQuadraticForm N)) :
          EuclideanCliffordAlgebra N) = ε →
        (s : EuclideanCliffordAlgebra N) * (t : EuclideanCliffordAlgebra N) =
          ε * ((t : EuclideanCliffordAlgebra N) * (s : EuclideanCliffordAlgebra N)) := fun ε hε => by
      have e : ((s * t * (t * s)⁻¹ : spinGroup _) : EuclideanCliffordAlgebra N) *
          ((t * s : spinGroup _) : EuclideanCliffordAlgebra _) =
          (s : EuclideanCliffordAlgebra N) * (t : EuclideanCliffordAlgebra N) := by
        change (s : EuclideanCliffordAlgebra N) * (t : EuclideanCliffordAlgebra N) *
          star ((t * s : spinGroup _) : EuclideanCliffordAlgebra _) *
          ((t * s : spinGroup _) : EuclideanCliffordAlgebra _) = _
        rw [mul_assoc, hts, mul_one]
      rw [← e, hε]
      rfl
    rcases (mem_ker_spinHom _).1 hk with h1 | h1
    · rw [hsplit 1 h1, one_mul]
    · exfalso
      have hst' := hsplit (-1) h1
      have hss : (s : EuclideanCliffordAlgebra N) * star (s : EuclideanCliffordAlgebra N) = 1 :=
        spinGroup.mul_star_self_of_mem s.2
      have hconj : (s : EuclideanCliffordAlgebra N) * (t : EuclideanCliffordAlgebra N) *
          star (s : EuclideanCliffordAlgebra N) = -(t : EuclideanCliffordAlgebra N) := by
        rw [hst', neg_one_mul, neg_mul, mul_assoc, hss, mul_one]
      have hc := cliffordScalarCoord_mul_comm
        ((s : EuclideanCliffordAlgebra N) * (t : EuclideanCliffordAlgebra N))
        (star (s : EuclideanCliffordAlgebra N))
      rw [hconj, ← mul_assoc, spinGroup.star_mul_self_of_mem s.2, one_mul, map_neg] at hc
      exact ht (by linarith)

/-! ### Quarter turns -/

/-- **The quarter turn `(√2/2)(1 + eₐ e_b)`**, the rotor `exp((π/4) eₐ e_b)` (`quarterRotor_eq_spinRotor`):
conjugation by it turns `eₐ` into `e_b` and `e_b` into `−eₐ`. -/
def quarterRotor (a b : Fin N) : EuclideanCliffordAlgebra N :=
  (Real.sqrt 2 / 2) • 1 + (Real.sqrt 2 / 2) • (𝔢 a * 𝔢 b)

private theorem cos_sin_pi_div_two :
    Real.cos (Real.pi / 2 / 2) = Real.sqrt 2 / 2 ∧ Real.sin (Real.pi / 2 / 2) = Real.sqrt 2 / 2 := by
  rw [show Real.pi / 2 / 2 = Real.pi / 4 by ring, Real.cos_pi_div_four, Real.sin_pi_div_four]
  exact ⟨rfl, rfl⟩

/-- The quarter turn is the rotor of angle `π/2` (`cos(π/4) + sin(π/4) eₐ e_b`), the reading of
`exp((π/4) eₐ e_b)`. -/
private theorem quarterRotor_eq_spinRotor {a b : Fin N} (h : a ≠ b) :
    quarterRotor a b = (spinRotor h (Real.pi / 2) : EuclideanCliffordAlgebra N) := by
  rw [coe_spinRotor, cos_sin_pi_div_two.1, cos_sin_pi_div_two.2, quarterRotor]

/-- The rotor of angle `−π/2` in the plane `(eₐ, e_b)` is the quarter turn `(√2/2)(1 + e_b eₐ)`. -/
private theorem spinRotor_neg_pi_div_two {a b : Fin N} (h : a ≠ b) :
    (spinRotor h (-(Real.pi / 2)) : EuclideanCliffordAlgebra N) = quarterRotor b a := by
  rw [coe_spinRotor, cos_sin_neg_pi_div_two.1, cos_sin_neg_pi_div_two.2, quarterRotor,
    eq_neg_of_add_eq_zero_left (euclideanCliffordGenerator_anticommute h), neg_smul, smul_neg,
    neg_neg]

private theorem quarterRotor_mem_spinGroup {a b : Fin N} (h : a ≠ b) :
    quarterRotor a b ∈ spinGroup (euclideanQuadraticForm N) := by
  rw [quarterRotor_eq_spinRotor h]; exact Subtype.prop _

private theorem star_quarterRotor {a b : Fin N} (h : a ≠ b) :
    star (quarterRotor a b) = (Real.sqrt 2 / 2) • 1 - (Real.sqrt 2 / 2) • (𝔢 a * 𝔢 b) := by
  rw [quarterRotor_eq_spinRotor h, star_coe_spinRotor, cos_sin_pi_div_two.1, cos_sin_pi_div_two.2]

private theorem sqrt_two_half_sq : Real.sqrt 2 / 2 * (Real.sqrt 2 / 2) = 1 / 2 := by
  rw [div_mul_div_comm, Real.mul_self_sqrt (by norm_num)]; norm_num

/-- `(√2/2)(1 + eₐe_b) eₐ (√2/2)(1 − eₐe_b) = e_b`. -/
private theorem quarterRotor_conj_left {a b : Fin N} (h : a ≠ b) :
    quarterRotor a b * 𝔢 a * star (quarterRotor a b) = 𝔢 b := by
  rw [star_quarterRotor h, quarterRotor, rotor_mul_left_mul_rotor (euclideanCliffordGenerator_sq _)
    (euclideanCliffordGenerator_sq _) (euclideanCliffordGenerator_mul_anticomm h)]
  rw [sub_self, zero_smul, zero_add, show 2 * (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2) = 1 by
    nlinarith [sqrt_two_half_sq], one_smul]

/-- `(√2/2)(1 + eₐe_b) e_b (√2/2)(1 − eₐe_b) = −eₐ`. -/
private theorem quarterRotor_conj_right {a b : Fin N} (h : a ≠ b) :
    quarterRotor a b * 𝔢 b * star (quarterRotor a b) = -𝔢 a := by
  rw [star_quarterRotor h, quarterRotor, rotor_mul_right_mul_rotor (euclideanCliffordGenerator_sq _)
    (euclideanCliffordGenerator_sq _) (euclideanCliffordGenerator_mul_anticomm h)]
  rw [sub_self, zero_smul, zero_sub, show 2 * (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2) = 1 by
    nlinarith [sqrt_two_half_sq], one_smul]

/-- An element commuting with `eₐ` and `e_b` commutes with the quarter turn. -/
private theorem commute_quarterRotor_of_commute {a b : Fin N} {x : EuclideanCliffordAlgebra N}
    (ha : Commute x (𝔢 a)) (hb : Commute x (𝔢 b)) : Commute x (quarterRotor a b) :=
  ((Commute.one_right x).smul_right _).add_right ((ha.mul_right hb).smul_right _)

/-- The quarter turn commutes with the generators outside its plane. -/
private theorem quarterRotor_commute_gen {a b c : Fin N} (hca : c ≠ a) (hcb : c ≠ b) :
    Commute (quarterRotor a b) (𝔢 c) :=
  ((Commute.one_left _).smul_left _).add_left
    ((commute_bivector (euclideanCliffordGenerator_mul_anticomm hca) (euclideanCliffordGenerator_mul_anticomm hcb)).smul_left _)

/-- An element commutes with a spin element iff it commutes with its conjugate. -/
private theorem commute_star_iff_of_mem_spinGroup {u x : EuclideanCliffordAlgebra N}
    (hu : u ∈ spinGroup (euclideanQuadraticForm N)) : Commute x (star u) ↔ Commute x u := by
  let U : (EuclideanCliffordAlgebra N)ˣ :=
    ⟨u, star u, spinGroup.mul_star_self_of_mem hu, spinGroup.star_mul_self_of_mem hu⟩
  exact Commute.units_inv_right_iff (u := U)

/-! ### Products of commuting factors -/

private theorem prod_finRange_eq {m : ℕ} (f : Fin m → EuclideanCliffordAlgebra N)
    (hc : ∀ j k, Commute (f j) (f k)) (k : Fin m) :
    ((List.finRange m).map f).prod = f k * (((List.finRange m).erase k).map f).prod := by
  rw [← List.prod_cons, ← List.map_cons]
  refine List.Perm.prod_eq' ((List.perm_cons_erase (List.mem_finRange k)).map _) ?_
  exact List.pairwise_map.2 ((List.nodup_finRange m).imp fun _ => hc _ _)

/-- **Conjugating by a product of commuting spin elements**: if all factors but `f k` commute with
`g`, conjugating `g` by `∏ⱼ f j` is conjugating it by `f k`. -/
private theorem prod_finRange_conj {m : ℕ} (f : Fin m → EuclideanCliffordAlgebra N)
    (hf : ∀ j, f j ∈ spinGroup (euclideanQuadraticForm N)) (hc : ∀ j k, Commute (f j) (f k))
    (k : Fin m) {g : EuclideanCliffordAlgebra N} (hg : ∀ j, j ≠ k → Commute (f j) g) :
    ((List.finRange m).map f).prod * g * star ((List.finRange m).map f).prod =
      f k * g * star (f k) := by
  rw [prod_finRange_eq f hc k, star_mul]
  set r := (((List.finRange m).erase k).map f).prod
  have hrs : r ∈ spinGroup (euclideanQuadraticForm N) :=
    Submonoid.list_prod_mem _ fun x hx => by
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
      exact hf j
  have hr : r * star r = 1 := spinGroup.mul_star_self_of_mem hrs
  have hrg : Commute r g := by
    refine Commute.list_prod_left _ _ fun x hx => ?_
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
    refine hg j fun h => ?_
    subst h
    exact (List.nodup_finRange m).not_mem_erase hj
  calc f k * r * g * (star r * star (f k)) = f k * (r * g) * star r * star (f k) := by
        simp only [mul_assoc]
    _ = f k * (g * r) * star r * star (f k) := by rw [hrg.eq]
    _ = f k * g * (r * star r) * star (f k) := by simp only [mul_assoc]
    _ = f k * g * star (f k) := by rw [hr, mul_one]

private theorem cliffordScalarCoord_list_prod {m : ℕ} (f u w : Fin m → EuclideanCliffordAlgebra N)
    (c : ℝ) (hstep : ∀ j R, Commute R (u j) → Commute R (w j) →
      cliffordScalarCoord N (f j * R) = c * cliffordScalarCoord N R)
    (hcomm : ∀ j k, j ≠ k → Commute (f k) (u j) ∧ Commute (f k) (w j)) :
    ∀ L : List (Fin m), L.Nodup → cliffordScalarCoord N ((L.map f).prod) = c ^ L.length
  | [], _ => by simp
  | j :: L, hL => by
    obtain ⟨hj, hL'⟩ := List.nodup_cons.1 hL
    have hR : ∀ v ∈ [u j, w j], Commute (L.map f).prod v := fun v hv => by
      refine Commute.list_prod_left _ _ fun x hx => ?_
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hx
      have hjk : j ≠ k := fun h => hj (h ▸ hk)
      rcases List.mem_pair.1 hv with rfl | rfl
      · exact (hcomm j k hjk).1
      · exact (hcomm j k hjk).2
    rw [List.map_cons, List.prod_cons, hstep j _ (hR _ (by simp)) (hR _ (by simp)),
      cliffordScalarCoord_list_prod f u w c hstep hcomm L hL', List.length_cons, pow_succ']

/-- **The scalar part of a product of commuting factors**: if `⟨f j R⟩₀ = c ⟨R⟩₀` whenever `R`
commutes with `u j` and `w j`, and the other factors commute with these, `⟨∏ⱼ f j⟩₀ = cᵐ`. -/
private theorem cliffordScalarCoord_prod_finRange {m : ℕ} (f u w : Fin m → EuclideanCliffordAlgebra N)
    (c : ℝ) (hstep : ∀ j R, Commute R (u j) → Commute R (w j) →
      cliffordScalarCoord N (f j * R) = c * cliffordScalarCoord N R)
    (hcomm : ∀ j k, j ≠ k → Commute (f k) (u j) ∧ Commute (f k) (w j)) :
    cliffordScalarCoord N (((List.finRange m).map f).prod) = c ^ m := by
  rw [cliffordScalarCoord_list_prod f u w c hstep hcomm _ (List.nodup_finRange m),
    List.length_finRange]

/-- `⟨(√2/2)(1 + eₐ e_b) R⟩₀ = (√2/2) ⟨R⟩₀` for `R` commuting with `eₐ`: `eₐ` anticommutes with
`eₐ e_b R`. -/
private theorem cliffordScalarCoord_quarterRotor_mul {a b : Fin N} (h : a ≠ b)
    {R : EuclideanCliffordAlgebra N} (hR : Commute R (𝔢 a)) :
    cliffordScalarCoord N (quarterRotor a b * R) = Real.sqrt 2 / 2 * cliffordScalarCoord N R := by
  have h0 : cliffordScalarCoord N (𝔢 a * 𝔢 b * R) = 0 := by
    refine cliffordScalarCoord_eq_zero_of_anticommute (euclideanCliffordGenerator_sq a) ?_
    calc 𝔢 a * (𝔢 a * 𝔢 b * R) = -(𝔢 b * R) := by
          rw [← mul_assoc, ← mul_assoc, euclideanCliffordGenerator_sq, neg_one_mul, neg_mul]
      _ = -(𝔢 a * 𝔢 b * R * 𝔢 a) := by
          have hba : 𝔢 b * 𝔢 a = -(𝔢 a * 𝔢 b) := euclideanCliffordGenerator_mul_anticomm h.symm
          rw [mul_assoc (𝔢 a * 𝔢 b) R, hR.eq, ← mul_assoc, mul_assoc (𝔢 a) (𝔢 b) (𝔢 a), hba,
            mul_neg, ← mul_assoc, euclideanCliffordGenerator_sq, neg_one_mul, neg_neg]
  rw [quarterRotor, add_mul, smul_mul_assoc, smul_mul_assoc, one_mul, map_add, map_smul, map_smul,
    h0, smul_zero, add_zero, smul_eq_mul]

/-! ### Commutators with bivectors -/

/-- `[eₐ e_b, eₐ] = 2 e_b`. -/
private theorem gen_mul_gen_commutator_left {a b : Fin N} (h : a ≠ b) :
    𝔢 a * 𝔢 b * 𝔢 a - 𝔢 a * (𝔢 a * 𝔢 b) = (2 : ℝ) • 𝔢 b := by
  have h1 : 𝔢 a * 𝔢 b * 𝔢 a = 𝔢 b := by
    rw [mul_assoc, euclideanCliffordGenerator_mul_anticomm h.symm, mul_neg, ← mul_assoc, euclideanCliffordGenerator_sq,
      neg_one_mul, neg_neg]
  have h2 : 𝔢 a * (𝔢 a * 𝔢 b) = -𝔢 b := by
    rw [← mul_assoc, euclideanCliffordGenerator_sq, neg_one_mul]
  rw [h1, h2, sub_neg_eq_add, two_smul]

/-- `[eₐ e_b, e_b] = −2 eₐ`. -/
private theorem gen_mul_gen_commutator_right {a b : Fin N} (h : a ≠ b) :
    𝔢 a * 𝔢 b * 𝔢 b - 𝔢 b * (𝔢 a * 𝔢 b) = -((2 : ℝ) • 𝔢 a) := by
  have h1 : 𝔢 a * 𝔢 b * 𝔢 b = -𝔢 a := by
    rw [mul_assoc, euclideanCliffordGenerator_sq, mul_neg, mul_one]
  have h2 : 𝔢 b * (𝔢 a * 𝔢 b) = 𝔢 a := by
    rw [← mul_assoc, euclideanCliffordGenerator_mul_anticomm h.symm, neg_mul, mul_assoc, euclideanCliffordGenerator_sq,
      mul_neg, mul_one, neg_neg]
  rw [h1, h2, two_smul]
  abel

/-- `[eₐ e_b, e_c] = 0` for `c ∉ {a, b}`. -/
private theorem gen_mul_gen_commutator_of_ne {a b c : Fin N} (hca : c ≠ a) (hcb : c ≠ b) :
    𝔢 a * 𝔢 b * 𝔢 c - 𝔢 c * (𝔢 a * 𝔢 b) = 0 := by
  rw [(commute_bivector (euclideanCliffordGenerator_mul_anticomm hca) (euclideanCliffordGenerator_mul_anticomm hcb)).eq, sub_self]

/-- `eₐ e_b` is a bivector for `a ≠ b`. -/
private theorem gen_mul_gen_mem_euclideanGrade_two {a b : Fin N} (h : a ≠ b) :
    𝔢 a * 𝔢 b ∈ euclideanGrade N 2 := by
  have hd : standardBasisVector a ⬝ᵥ standardBasisVector b = 0 := by
    simp [standardBasisVector, h]
  change ιN (standardBasisVector a) * ιN (standardBasisVector b) ∈ _
  rw [ι_mul_ι_eq_wedgeBivector, hd, map_zero, sub_zero]
  exact wedgeBivector_mem_euclideanGrade_two _ _

/-- **Bivectors commute iff their skew maps do** (the bivector half of [BDeSELS14, Proposition 3]):
`B ↦ (x ↦ [B, x])` is an injective Lie algebra map of the bivectors into `so(N)`
(`bivectorAdRaw_commutator`, `bivectorAd_injective`). -/
theorem commute_iff_bivectorAdRaw_commute {B B' : EuclideanCliffordAlgebra N}
    (hB : B ∈ euclideanGrade N 2) (hB' : B' ∈ euclideanGrade N 2) :
    B * B' = B' * B ↔
      bivectorAdRaw N B * bivectorAdRaw N B' = bivectorAdRaw N B' * bivectorAdRaw N B := by
  constructor
  · intro h
    rw [← sub_eq_zero, ← bivectorAdRaw_commutator hB hB', h, sub_self, map_zero]
  · intro h
    have hz : bivectorAdRaw N (B * B' - B' * B) = 0 := by
      rw [bivectorAdRaw_commutator hB hB', h, sub_self]
    have hc := commutator_mem_euclideanGrade_two hB hB'
    have := @bivectorAd_injective N ⟨_, hc⟩ 0 (Subtype.ext (by
      rw [coe_bivectorAd, map_zero]; exact hz))
    exact sub_eq_zero.1 (congrArg Subtype.val this)

/-- `star ((√2/2)(1 + eₐ e_b)) = (√2/2)(1 + e_b eₐ)`. -/
private theorem star_quarterRotor_eq {a b : Fin N} (h : a ≠ b) :
    star (quarterRotor a b) = quarterRotor b a := by
  rw [star_quarterRotor h, quarterRotor, euclideanCliffordGenerator_mul_anticomm h, smul_neg, sub_neg_eq_add]

/-- **Two quarter turns**: `(√2/2)(1 + eₐe_b) (√2/2)(1 + e_c e_d) = ½(1 + eₐe_b)(1 + e_c e_d)`. -/
private theorem quarterRotor_mul_quarterRotor (a b c d : Fin N) :
    quarterRotor a b * quarterRotor c d = (1 / 2 : ℝ) • ((1 + 𝔢 a * 𝔢 b) * (1 + 𝔢 c * 𝔢 d)) := by
  have hc := sqrt_two_half_sq
  rw [quarterRotor, quarterRotor]
  generalize Real.sqrt 2 / 2 = t at hc ⊢
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  linear_combination (norm := module) hc • ((1 : EuclideanCliffordAlgebra N) + 𝔢 a * 𝔢 b +
    𝔢 c * 𝔢 d + 𝔢 a * 𝔢 b * (𝔢 c * 𝔢 d))

/-- The commutator with a sum, all of whose terms but the `k`-th commute with `g`. -/
private theorem sum_commutator_eq_single {m : ℕ} (f : Fin m → EuclideanCliffordAlgebra N)
    (g : EuclideanCliffordAlgebra N) (k : Fin m) (h : ∀ j, j ≠ k → f j * g - g * f j = 0) :
    (∑ j, f j) * g - g * ∑ j, f j = f k * g - g * f k := by
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib,
    Finset.sum_eq_single k (fun j _ hj => h j hj) (fun hk => absurd (Finset.mem_univ k) hk)]

/-- The commutator is a derivation: `[σ, xy] = [σ, x] y + x [σ, y]`. -/
private theorem commutator_mul (σ x y : EuclideanCliffordAlgebra N) :
    σ * (x * y) - x * y * σ = (σ * x - x * σ) * y + x * (σ * y - y * σ) := by
  noncomm_ring

/-- The quarter turn fixes the generators outside its plane. -/
private theorem quarterRotor_conj_of_ne {a b c : Fin N} (h : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b) :
    quarterRotor a b * 𝔢 c * star (quarterRotor a b) = 𝔢 c := by
  rw [(quarterRotor_commute_gen hca hcb).eq, mul_assoc,
    spinGroup.mul_star_self_of_mem (quarterRotor_mem_spinGroup h), mul_one]

/-- Conjugating by a product `u w` is conjugating by `w`, then by `u`. -/
private theorem mul_conj_eq (u w g : EuclideanCliffordAlgebra N) :
    u * w * g * star (u * w) = u * (w * g * star w) * star u := by
  rw [star_mul]; simp only [mul_assoc]

/-- The commutator with a sum. -/
private theorem commutator_add (σ x y : EuclideanCliffordAlgebra N) :
    σ * (x + y) - (x + y) * σ = (σ * x - x * σ) + (σ * y - y * σ) := by
  noncomm_ring

/-- The commutator with a difference. -/
private theorem commutator_sub (σ x y : EuclideanCliffordAlgebra N) :
    σ * (x - y) - (x - y) * σ = (σ * x - x * σ) - (σ * y - y * σ) := by
  noncomm_ring

private theorem gen_anticomm_bivector_left {c d : Fin N} (h : c ≠ d) :
    𝔢 c * (𝔢 c * 𝔢 d) = -(𝔢 c * 𝔢 d * 𝔢 c) := by
  rw [mul_assoc (𝔢 c) (𝔢 d), euclideanCliffordGenerator_mul_anticomm h.symm, mul_neg, ← mul_assoc, neg_neg]

private theorem gen_anticomm_bivector_right {c d : Fin N} (h : c ≠ d) :
    𝔢 d * (𝔢 c * 𝔢 d) = -(𝔢 c * 𝔢 d * 𝔢 d) := by
  rw [← mul_assoc, euclideanCliffordGenerator_mul_anticomm h.symm, neg_mul, mul_assoc]

private theorem anticomm_of_commute_anticomm {u X Y : EuclideanCliffordAlgebra N}
    (hX : Commute u X) (hY : u * Y = -(Y * u)) : u * (X * Y) = -(X * Y * u) := by
  rw [← mul_assoc, hX.eq, mul_assoc, hY, mul_neg, ← mul_assoc]

/-- **The coefficient of `e_c e_d` along `eₐ e_b`**: `⟨e_b eₐ e_c e_d⟩₀` is `1` for `(c, d) = (a, b)`,
`−1` for `(c, d) = (b, a)` and `0` otherwise (`a ≠ b`). -/
theorem cliffordScalarCoord_pair {a b c d : Fin N} (hab : a ≠ b) :
    cliffordScalarCoord N (𝔢 b * 𝔢 a * (𝔢 c * 𝔢 d)) =
      if c = a ∧ d = b then 1 else if c = b ∧ d = a then -1 else 0 := by
  have hX : ∀ g, g ≠ a → g ≠ b → Commute (𝔢 g) (𝔢 b * 𝔢 a) := fun g hga hgb =>
    (commute_bivector (euclideanCliffordGenerator_mul_anticomm hgb) (euclideanCliffordGenerator_mul_anticomm hga)).symm
  split_ifs with h1 h2
  · rw [h1.1, h1.2]
    have e : 𝔢 b * 𝔢 a * (𝔢 a * 𝔢 b) = 1 := by
      calc 𝔢 b * 𝔢 a * (𝔢 a * 𝔢 b) = 𝔢 b * (𝔢 a * 𝔢 a) * 𝔢 b := by noncomm_ring
        _ = 1 := by rw [euclideanCliffordGenerator_sq, mul_neg_one, neg_mul,
          euclideanCliffordGenerator_sq, neg_neg]
    rw [e, cliffordScalarCoord_one]
  · rw [h2.1, h2.2]
    have e : 𝔢 b * 𝔢 a * (𝔢 b * 𝔢 a) = -1 := by
      calc 𝔢 b * 𝔢 a * (𝔢 b * 𝔢 a) = 𝔢 b * (𝔢 a * 𝔢 b) * 𝔢 a := by noncomm_ring
        _ = -(𝔢 b * 𝔢 b * (𝔢 a * 𝔢 a)) := by rw [euclideanCliffordGenerator_mul_anticomm hab]; noncomm_ring
        _ = -1 := by rw [euclideanCliffordGenerator_sq, euclideanCliffordGenerator_sq,
          neg_one_mul, neg_neg]
    rw [e, map_neg, cliffordScalarCoord_one]
  · by_cases hcd : c = d
    · rw [← hcd, euclideanCliffordGenerator_sq, mul_neg, mul_one, map_neg, neg_eq_zero]
      refine cliffordScalarCoord_eq_zero_of_anticommute (euclideanCliffordGenerator_sq a) ?_
      calc 𝔢 a * (𝔢 b * 𝔢 a) = 𝔢 a * 𝔢 b * 𝔢 a := by noncomm_ring
        _ = -(𝔢 b * 𝔢 a * 𝔢 a) := by rw [euclideanCliffordGenerator_mul_anticomm hab]; noncomm_ring
    by_cases hc : c ≠ a ∧ c ≠ b
    · exact cliffordScalarCoord_eq_zero_of_anticommute (euclideanCliffordGenerator_sq c)
        (anticomm_of_commute_anticomm (hX c hc.1 hc.2) (gen_anticomm_bivector_left hcd))
    · have hd : d ≠ a ∧ d ≠ b := by
        constructor <;> intro e <;> subst e <;> simp_all
      exact cliffordScalarCoord_eq_zero_of_anticommute (euclideanCliffordGenerator_sq d)
        (anticomm_of_commute_anticomm (hX d hd.1 hd.2) (gen_anticomm_bivector_right hcd))

end Generic

/-! ## The complex structure `I`: `s_I` and `Spin_I(4p)` -/

section ComplexStructure

variable {n : ℕ}

local notation "𝔢" => euclideanCliffordGenerator (n := n + n)
local notation "ιn" => CliffordAlgebra.ι (euclideanQuadraticForm (n + n))

private theorem xy_ne (k : Fin n) : Fin.castAdd n k ≠ Fin.natAdd n k :=
  CliffordGens.castAdd_ne_natAdd k k

private theorem sIFactor_commute (j k : Fin n) :
    Commute (quarterRotor (Fin.castAdd n j) (Fin.natAdd n j) : EuclideanCliffordAlgebra (n + n))
      (quarterRotor (Fin.castAdd n k) (Fin.natAdd n k)) := by
  by_cases hjk : j = k
  · rw [hjk]
  refine commute_quarterRotor_of_commute (quarterRotor_commute_gen ?_ ?_)
    (quarterRotor_commute_gen ?_ ?_) <;> fin_ne

variable (n) in
/-- **[BDeSELS14, (2)]: `s_I = s₁ ⋯ s_{2p}`**, `sₖ = (√2/2)(1 + e_{xₖ} e_{yₖ})` (`quarterRotor`), the
paper's `e_{2k−1}`, `e_{2k}` being `e_{xₖ}`, `e_{yₖ}`. -/
def sI : EuclideanCliffordAlgebra (n + n) :=
  ((List.finRange n).map fun k => quarterRotor (Fin.castAdd n k) (Fin.natAdd n k)).prod

/-- **`s_I ∈ Spin(4p)`.** -/
theorem sI_mem_spinGroup : sI n ∈ spinGroup (euclideanQuadraticForm (n + n)) :=
  Submonoid.list_prod_mem _ fun x hx => by
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hx
    exact quarterRotor_mem_spinGroup (xy_ne k)

private theorem sI_conj_of (k : Fin n) {a : Fin (n + n)}
    (ha : a = Fin.castAdd n k ∨ a = Fin.natAdd n k) :
    sI n * 𝔢 a * star (sI n) = quarterRotor (Fin.castAdd n k) (Fin.natAdd n k) * 𝔢 a *
      star (quarterRotor (Fin.castAdd n k) (Fin.natAdd n k)) := by
  refine prod_finRange_conj _ (fun j => quarterRotor_mem_spinGroup (xy_ne j)) sIFactor_commute k
    fun j hjk => quarterRotor_commute_gen ?_ ?_ <;> rcases ha with rfl | rfl <;> fin_ne

/-- **`s_I e_{xₖ} s̄_I = e_{yₖ}`**, `I[e_{2k−1}] = e_{2k}`. -/
private theorem sI_conj_castAdd (k : Fin n) :
    sI n * 𝔢 (Fin.castAdd n k) * star (sI n) = 𝔢 (Fin.natAdd n k) := by
  rw [sI_conj_of k (Or.inl rfl), quarterRotor_conj_left (xy_ne k)]

/-- **`s_I e_{yₖ} s̄_I = −e_{xₖ}`**, `I[e_{2k}] = −e_{2k−1}`. -/
private theorem sI_conj_natAdd (k : Fin n) :
    sI n * 𝔢 (Fin.natAdd n k) * star (sI n) = -𝔢 (Fin.castAdd n k) := by
  rw [sI_conj_of k (Or.inr rfl), quarterRotor_conj_right (xy_ne k)]

variable (n) in
/-- **The complex structure `I_{4p}`** as the map of vectors `T_I`: `e_{xₖ} ↦ e_{yₖ}`,
`e_{yₖ} ↦ −e_{xₖ}` ([BDeSELS14, §4.1]); its matrix `toMatrix' (complexI n)` acts on columns, the
transpose of the printed `I_{4p}`, which acts on rows. -/
def complexI : Module.End ℝ (Fin (n + n) → ℝ) :=
  (Pi.basisFun ℝ (Fin (n + n))).constr ℝ
    (Fin.append (fun k => Pi.single (Fin.natAdd n k) 1) (fun k => -Pi.single (Fin.castAdd n k) 1))

theorem complexI_single_castAdd (k : Fin n) :
    complexI n (Pi.single (Fin.castAdd n k) 1) = Pi.single (Fin.natAdd n k) 1 := by
  rw [complexI, ← Pi.basisFun_apply ℝ, Module.Basis.constr_basis, Fin.append_left]

theorem complexI_single_natAdd (k : Fin n) :
    complexI n (Pi.single (Fin.natAdd n k) 1) = -Pi.single (Fin.castAdd n k) 1 := by
  rw [complexI, ← Pi.basisFun_apply ℝ, Module.Basis.constr_basis, Fin.append_right]

/-- **[BDeSELS14, (2)]: `s_I` corresponds to `I_{4p}`**: `s_I X s̄_I = I[X]` for every vector `X`. -/
theorem sI_mul_ι_mul_star (v : Fin (n + n) → ℝ) :
    sI n * ιn v * star (sI n) = ιn (complexI n v) := by
  refine map_ι_eq_of_generator (LinearMap.mulLeftRight ℝ (sI n, star (sI n))) _ (fun a => ?_) v
  rw [LinearMap.mulLeftRight_apply]
  refine Fin.addCases (fun k => ?_) (fun k => ?_) a
  · rw [sI_conj_castAdd, complexI_single_castAdd]; rfl
  · rw [sI_conj_natAdd, complexI_single_natAdd, map_neg]; rfl

/-- **The rotation of `s_I` is `I_{4p}`.** -/
theorem spinHom_sI :
    (spinHom (⟨sI n, sI_mem_spinGroup⟩ : spinGroup (euclideanQuadraticForm (n + n))) :
      Matrix (Fin (n + n)) (Fin (n + n)) ℝ) = LinearMap.toMatrix' (complexI n) :=
  spinHom_eq_toMatrix' sI_mul_ι_mul_star

/-- `⟨s_I⟩₀ = (√2/2)^{2p}`. -/
theorem cliffordScalarCoord_sI : cliffordScalarCoord (n + n) (sI n) = (Real.sqrt 2 / 2) ^ n := by
  refine cliffordScalarCoord_prod_finRange _ (fun k => 𝔢 (Fin.castAdd n k))
    (fun k => 𝔢 (Fin.castAdd n k)) _ (fun j R hR _ => cliffordScalarCoord_quarterRotor_mul
      (xy_ne j) hR) fun j k hjk => ?_
  have h := quarterRotor_commute_gen (a := Fin.castAdd n k) (b := Fin.natAdd n k)
    (c := Fin.castAdd n j) (by fin_ne) (by fin_ne)
  exact ⟨h, h⟩

private theorem star_list_prod_of_commute (L : List (EuclideanCliffordAlgebra (n + n)))
    (h : L.Pairwise Commute) : star L.prod = (L.map star).prod := by
  induction L with
  | nil => simp
  | cons a L ih =>
    obtain ⟨ha, hL⟩ := List.pairwise_cons.1 h
    rw [List.prod_cons, star_mul, ih hL, List.map_cons, List.prod_cons]
    refine (Commute.list_prod_right _ _ fun x hx => ?_).eq.symm
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx
    exact (ha b hb).star_star

/-- **`s_I = s̄_J`**: the library's `s_J = ∏ (1 − e_{xₖ} e_{yₖ})/√2` of [BBDeSESS07] (`sJ`) is the
inverse of `s_I`. -/
theorem sI_eq_star_sJ : sI n = star (sJ n) := by
  have hp : ∀ k : Fin n, sPara k = quarterRotor (Fin.natAdd n k) (Fin.castAdd n k) := fun k => by
    rw [sPara_eq_spinRotor, spinRotor_neg_pi_div_two]
  rw [sJ, star_list_prod_of_commute, List.map_map, sI]
  · congr 1
    refine List.map_congr_left fun k _ => ?_
    rw [Function.comp_apply, hp, star_quarterRotor (xy_ne k).symm, quarterRotor,
      euclideanCliffordGenerator_mul_anticomm (xy_ne k).symm, smul_neg, sub_neg_eq_add]
  · refine List.pairwise_map.2 ((List.nodup_finRange n).imp fun {j k} _ => ?_)
    rw [hp, hp]
    by_cases hjk : j = k
    · rw [hjk]
    refine commute_quarterRotor_of_commute (quarterRotor_commute_gen ?_ ?_)
      (quarterRotor_commute_gen ?_ ?_) <;> fin_ne

variable (n) in
/-- **[BDeSELS14, §3.1]: `Spin_I(4p)`**, the spin elements commuting with `s_I`. -/
def spinGroupI : Set (EuclideanCliffordAlgebra (n + n)) :=
  {s | s ∈ spinGroup (euclideanQuadraticForm (n + n)) ∧ s * sI n = sI n * s}

/-- **`Spin_I(4p) = Spin_J(4p)`** of [BBDeSESS07] (`spinJ`), `s_I` being `s̄_J`. -/
theorem spinGroupI_eq_spinJ : spinGroupI n = spinJ n := by
  ext s
  refine and_congr_right fun hs => ?_
  rw [sI_eq_star_sJ]
  exact commute_star_iff_of_mem_spinGroup sJ_mem_spinGroup

/-- **[BDeSELS14, §3.1]: `Spin_I(4p)` is the preimage of `SO_I(4p)`**: `s ∈ Spin(4p)` commutes with
`s_I` iff its rotation commutes with `I_{4p}`. -/
theorem mem_spinGroupI_iff_commute (s : spinGroup (euclideanQuadraticForm (n + n))) :
    (s : EuclideanCliffordAlgebra (n + n)) ∈ spinGroupI n ↔
      (spinHom s : Matrix (Fin (n + n)) (Fin (n + n)) ℝ) * LinearMap.toMatrix' (complexI n) =
        LinearMap.toMatrix' (complexI n) * (spinHom s : Matrix (Fin (n + n)) (Fin (n + n)) ℝ) := by
  rw [← spinHom_sI, ← commute_iff_spinHom_commute s ⟨sI n, sI_mem_spinGroup⟩
    (by rw [cliffordScalarCoord_sI]; positivity)]
  exact ⟨fun h => h.2, fun h => ⟨s.2, h⟩⟩

/-- The same in the library's coordinates `(x, y)` (`hermRotation`), where `I_{4p}` is the
transpose of the standard `J` (`mem_spinJ_iff_commute`). -/
theorem mem_spinGroupI_iff_hermRotation (s : spinGroup (euclideanQuadraticForm (n + n))) :
    (s : EuclideanCliffordAlgebra (n + n)) ∈ spinGroupI n ↔
      hermRotation s * standardComplexStructure n = standardComplexStructure n * hermRotation s := by
  rw [spinGroupI_eq_spinJ, mem_spinJ_iff_commute]

/-- **[BDeSELS14, §3.1]: `Spin_I(4p) → SO_I(4p)` is onto**: every rotation commuting with `I_{4p}`
is the rotation of an element of `Spin_I(4p)`; the kernel is `{±1}` (`mem_ker_spinHom`). -/
theorem exists_spinGroupI_spinHom_eq (A : orthogonalGroup (Fin (n + n)) ℝ)
    (hdet : (A : Matrix (Fin (n + n)) (Fin (n + n)) ℝ).det = 1)
    (hA : (A : Matrix (Fin (n + n)) (Fin (n + n)) ℝ) * LinearMap.toMatrix' (complexI n) =
      LinearMap.toMatrix' (complexI n) * (A : Matrix (Fin (n + n)) (Fin (n + n)) ℝ)) :
    ∃ s : spinGroup (euclideanQuadraticForm (n + n)),
      (s : EuclideanCliffordAlgebra (n + n)) ∈ spinGroupI n ∧ spinHom s = A := by
  obtain ⟨s, hs⟩ := (mem_range_spinHom A).2 hdet
  exact ⟨s, (mem_spinGroupI_iff_commute s).2 (by rw [hs]; exact hA), hs⟩

/-! ### The generators of `Spin_I(4p)` and the Lie algebra `spin_I(4p)` -/

/-- **[BDeSELS14, p. 5]: `exp(σ_I) = s_I`**, `σ_I = (π/4) ∑ₖ e_{xₖ} e_{yₖ}`, read as the product of
the commuting rotors `exp((π/4) e_{xₖ} e_{yₖ})`, the rotors of angle `π/2` (`spinRotor`). -/
theorem prod_spinRotor_eq_sI :
    ((List.finRange n).map fun k =>
      (spinRotor (CliffordGens.castAdd_ne_natAdd k k) (Real.pi / 2) :
        EuclideanCliffordAlgebra (n + n))).prod = sI n := by
  rw [sI]
  congr 1
  exact List.map_congr_left fun k _ => (quarterRotor_eq_spinRotor (xy_ne k)).symm

/-- `½(1 + e_{xⱼ} e_{xₖ})(1 + e_{yⱼ} e_{yₖ})`, the paper's `exp(σⱼₖ)`. -/
def spinIGenOne (j k : Fin n) : EuclideanCliffordAlgebra (n + n) :=
  (1 / 2 : ℝ) • ((1 + 𝔢 (Fin.castAdd n j) * 𝔢 (Fin.castAdd n k)) *
    (1 + 𝔢 (Fin.natAdd n j) * 𝔢 (Fin.natAdd n k)))

/-- `½(1 + e_{xⱼ} e_{yₖ})(1 + e_{xₖ} e_{yⱼ})`, the paper's `exp(σ̃ⱼₖ)`. -/
def spinIGenTwo (j k : Fin n) : EuclideanCliffordAlgebra (n + n) :=
  (1 / 2 : ℝ) • ((1 + 𝔢 (Fin.castAdd n j) * 𝔢 (Fin.natAdd n k)) *
    (1 + 𝔢 (Fin.castAdd n k) * 𝔢 (Fin.natAdd n j)))

/-- `exp(σⱼₖ) = exp((π/4) e_{xⱼ}e_{xₖ}) exp((π/4) e_{yⱼ}e_{yₖ})`, the product of two rotors of angle
`π/2`. -/
theorem spinIGenOne_eq_spinRotor {j k : Fin n} (hjk : j ≠ k) :
    spinIGenOne j k = (spinRotor (i := Fin.castAdd n j) (j := Fin.castAdd n k) (by fin_ne)
      (Real.pi / 2) : EuclideanCliffordAlgebra (n + n)) *
      spinRotor (i := Fin.natAdd n j) (j := Fin.natAdd n k) (by fin_ne) (Real.pi / 2) := by
  rw [← quarterRotor_eq_spinRotor, ← quarterRotor_eq_spinRotor, quarterRotor_mul_quarterRotor,
    spinIGenOne]

/-- `exp(σ̃ⱼₖ) = exp((π/4) e_{xⱼ}e_{yₖ}) exp((π/4) e_{xₖ}e_{yⱼ})`. -/
theorem spinIGenTwo_eq_spinRotor (j k : Fin n) :
    spinIGenTwo j k = (spinRotor (CliffordGens.castAdd_ne_natAdd j k) (Real.pi / 2) :
      EuclideanCliffordAlgebra (n + n)) *
      spinRotor (CliffordGens.castAdd_ne_natAdd k j) (Real.pi / 2) := by
  rw [← quarterRotor_eq_spinRotor, ← quarterRotor_eq_spinRotor, quarterRotor_mul_quarterRotor,
    spinIGenTwo]

private theorem star_mem_spinJ {s : EuclideanCliffordAlgebra (n + n)} (hs : s ∈ spinJ n) :
    star s ∈ spinJ n := by
  refine ⟨spinGroup.star_mem hs.1, ?_⟩
  have h : Commute (star s) (star (sJ n)) := Commute.star_star (show Commute s (sJ n) from hs.2)
  exact ((commute_star_iff_of_mem_spinGroup sJ_mem_spinGroup).1 h).eq

private theorem spinGroupI_star_mem {s : EuclideanCliffordAlgebra (n + n)} (hs : s ∈ spinJ n) :
    star s ∈ spinGroupI n := by
  rw [spinGroupI_eq_spinJ]; exact star_mem_spinJ hs

/-- **[BDeSELS14, p. 5]: the generators of `Spin_I(4p)`**: `sⱼ = exp(σⱼ)`, `exp(σⱼₖ)` and
`exp(σ̃ⱼₖ)` (`j ≠ k`) belong to `Spin_I(4p)`; they are the conjugates `s̄` of the generators of
`Spin_J(2n)` of [BBDeSESS07, Proposition 2.3] (`sPara_mem_spinJ`, `spinJGenOne_mem_spinJ`,
`spinJGenTwo_mem_spinJ`). -/
theorem quarterRotor_mem_spinGroupI (k : Fin n) :
    quarterRotor (Fin.castAdd n k) (Fin.natAdd n k) ∈ spinGroupI n := by
  have h := spinGroupI_star_mem (sPara_mem_spinJ k)
  rwa [sPara_eq_spinRotor, spinRotor_neg_pi_div_two, star_quarterRotor_eq (xy_ne k).symm] at h

theorem spinIGenOne_mem_spinGroupI {j k : Fin n} (hjk : j ≠ k) : spinIGenOne j k ∈ spinGroupI n := by
  have h := spinGroupI_star_mem (spinJGenOne_mem_spinJ hjk)
  have e : spinJGenOne j k = quarterRotor (Fin.castAdd n k) (Fin.castAdd n j) *
      quarterRotor (Fin.natAdd n k) (Fin.natAdd n j) := by
    rw [quarterRotor_mul_quarterRotor, spinJGenOne,
      euclideanCliffordGenerator_mul_anticomm (i := Fin.castAdd n j) (j := Fin.castAdd n k) (by fin_ne),
      euclideanCliffordGenerator_mul_anticomm (i := Fin.natAdd n j) (j := Fin.natAdd n k) (by fin_ne),
      sub_neg_eq_add, sub_neg_eq_add]
  rw [e, star_mul, star_quarterRotor_eq (by fin_ne), star_quarterRotor_eq (by fin_ne),
    ← (commute_quarterRotor_of_commute (quarterRotor_commute_gen (by fin_ne) (by fin_ne))
      (quarterRotor_commute_gen (by fin_ne) (by fin_ne))).eq,
    quarterRotor_mul_quarterRotor] at h
  exact h

theorem spinIGenTwo_mem_spinGroupI {j k : Fin n} (hjk : j ≠ k) : spinIGenTwo j k ∈ spinGroupI n := by
  have h := spinGroupI_star_mem (spinJGenTwo_mem_spinJ hjk)
  have e : spinJGenTwo j k = quarterRotor (Fin.natAdd n k) (Fin.castAdd n j) *
      quarterRotor (Fin.natAdd n j) (Fin.castAdd n k) := by
    rw [quarterRotor_mul_quarterRotor, spinJGenTwo,
      euclideanCliffordGenerator_mul_anticomm (i := Fin.castAdd n j) (j := Fin.natAdd n k) (by fin_ne),
      euclideanCliffordGenerator_mul_anticomm (i := Fin.castAdd n k) (j := Fin.natAdd n j) (by fin_ne),
      sub_neg_eq_add, sub_neg_eq_add]
  rw [e, star_mul, star_quarterRotor_eq (by fin_ne), star_quarterRotor_eq (by fin_ne),
    ← (commute_quarterRotor_of_commute (quarterRotor_commute_gen (by fin_ne) (by fin_ne))
      (quarterRotor_commute_gen (by fin_ne) (by fin_ne))).eq,
    quarterRotor_mul_quarterRotor] at h
  exact h

variable (n) in
/-- **[BDeSELS14, p. 5]: `σ_I = (π/4) ∑ₖ e_{xₖ} e_{yₖ}`**, the bivector of `s_I`. -/
def sigmaI : EuclideanCliffordAlgebra (n + n) :=
  (Real.pi / 4) • ∑ k, 𝔢 (Fin.castAdd n k) * 𝔢 (Fin.natAdd n k)

private theorem sigmaI_mem_euclideanGrade_two : sigmaI n ∈ euclideanGrade (n + n) 2 :=
  Submodule.smul_mem _ _ (Submodule.sum_mem _ fun k _ => gen_mul_gen_mem_euclideanGrade_two
    (xy_ne k))

/-- `[σ_I, e_{xₖ}] = (π/2) e_{yₖ}`. -/
private theorem sigmaI_commutator_castAdd (k : Fin n) :
    sigmaI n * 𝔢 (Fin.castAdd n k) - 𝔢 (Fin.castAdd n k) * sigmaI n =
      (Real.pi / 2) • 𝔢 (Fin.natAdd n k) := by
  rw [sigmaI, smul_mul_assoc, mul_smul_comm, ← smul_sub, sum_commutator_eq_single _ _ k
    (fun j hj => gen_mul_gen_commutator_of_ne (by fin_ne) (by fin_ne)),
    gen_mul_gen_commutator_left (xy_ne k), smul_smul]
  congr 1; ring

/-- `[σ_I, e_{yₖ}] = −(π/2) e_{xₖ}`. -/
private theorem sigmaI_commutator_natAdd (k : Fin n) :
    sigmaI n * 𝔢 (Fin.natAdd n k) - 𝔢 (Fin.natAdd n k) * sigmaI n =
      -((Real.pi / 2) • 𝔢 (Fin.castAdd n k)) := by
  rw [sigmaI, smul_mul_assoc, mul_smul_comm, ← smul_sub, sum_commutator_eq_single _ _ k
    (fun j hj => gen_mul_gen_commutator_of_ne (by fin_ne) (by fin_ne)),
    gen_mul_gen_commutator_right (xy_ne k), smul_neg, smul_smul]
  congr 2; ring

/-- `[σ_I, X] = (π/2) I[X]` for every vector `X`. -/
private theorem sigmaI_commutator (v : Fin (n + n) → ℝ) :
    sigmaI n * ιn v - ιn v * sigmaI n = ιn (((Real.pi / 2) • complexI n) v) := by
  refine map_ι_eq_of_generator (LinearMap.mulLeft ℝ (sigmaI n) - LinearMap.mulRight ℝ (sigmaI n))
    _ (fun a => ?_) v
  rw [LinearMap.sub_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
    LinearMap.smul_apply, map_smul]
  refine Fin.addCases (fun k => ?_) (fun k => ?_) a
  · rw [sigmaI_commutator_castAdd, complexI_single_castAdd]; rfl
  · rw [sigmaI_commutator_natAdd, complexI_single_natAdd, map_neg, smul_neg]; rfl

/-- **[BDeSELS14, p. 5]: `σ_I` corresponds to `(π/2) I_{4p} = log I_{4p}`** under
`spin(4p) ≅ so(4p)`, `b ↦ (x ↦ [b, x])` (`bivectorAdRaw`). -/
theorem bivectorAdRaw_sigmaI : bivectorAdRaw (n + n) (sigmaI n) = (Real.pi / 2) • complexI n :=
  LinearMap.ext fun v => ι_euclidean_injective (by
    rw [ι_bivectorAdRaw sigmaI_mem_euclideanGrade_two, sigmaI_commutator])

/-- **[BDeSELS14, Proposition 3], bivector half: `spin_I(4p) ≅ so_I(4p)`**: a bivector commutes with
`σ_I` iff its skew map `x ↦ [b, x]` commutes with `I_{4p}`. -/
theorem commute_sigmaI_iff {B : EuclideanCliffordAlgebra (n + n)}
    (hB : B ∈ euclideanGrade (n + n) 2) :
    Commute B (sigmaI n) ↔
      bivectorAdRaw (n + n) B * complexI n = complexI n * bivectorAdRaw (n + n) B := by
  rw [commute_iff_eq, commute_iff_bivectorAdRaw_commute hB sigmaI_mem_euclideanGrade_two,
    bivectorAdRaw_sigmaI, mul_smul_comm, smul_mul_assoc]
  exact smul_right_inj (by positivity)

variable (n) in
/-- `σⱼ = (π/4) e_{xⱼ} e_{yⱼ}`. -/
def sigmaIOne (j : Fin n) : EuclideanCliffordAlgebra (n + n) :=
  (Real.pi / 4) • (𝔢 (Fin.castAdd n j) * 𝔢 (Fin.natAdd n j))

variable (n) in
/-- `σⱼₖ = (π/4)(e_{xⱼ} e_{xₖ} + e_{yⱼ} e_{yₖ})`. -/
def sigmaITwo (j k : Fin n) : EuclideanCliffordAlgebra (n + n) :=
  (Real.pi / 4) • (𝔢 (Fin.castAdd n j) * 𝔢 (Fin.castAdd n k) +
    𝔢 (Fin.natAdd n j) * 𝔢 (Fin.natAdd n k))

variable (n) in
/-- `σ̃ⱼₖ = (π/4)(e_{xⱼ} e_{yₖ} + e_{xₖ} e_{yⱼ})`. -/
def sigmaIThree (j k : Fin n) : EuclideanCliffordAlgebra (n + n) :=
  (Real.pi / 4) • (𝔢 (Fin.castAdd n j) * 𝔢 (Fin.natAdd n k) +
    𝔢 (Fin.castAdd n k) * 𝔢 (Fin.natAdd n j))

/-- **[BDeSELS14, p. 5]: the bivectors `σⱼ`, `σⱼₖ`, `σ̃ⱼₖ` lie in `spin_I(4p)`**: they commute with
`σ_I`. -/
theorem commute_sigmaIOne (j : Fin n) : Commute (sigmaIOne n j) (sigmaI n) := by
  refine (sub_eq_zero.1 ?_).symm
  rw [sigmaIOne, mul_smul_comm, smul_mul_assoc, ← smul_sub, commutator_mul,
    sigmaI_commutator_castAdd, sigmaI_commutator_natAdd]
  simp only [smul_mul_assoc, mul_smul_comm, mul_neg, euclideanCliffordGenerator_sq]
  module

theorem commute_sigmaITwo (j k : Fin n) : Commute (sigmaITwo n j k) (sigmaI n) := by
  refine (sub_eq_zero.1 ?_).symm
  rw [sigmaITwo, mul_smul_comm, smul_mul_assoc, ← smul_sub, mul_add, add_mul, add_sub_add_comm,
    commutator_mul, commutator_mul, sigmaI_commutator_castAdd, sigmaI_commutator_natAdd,
    sigmaI_commutator_castAdd, sigmaI_commutator_natAdd]
  simp only [smul_mul_assoc, mul_smul_comm, neg_mul, mul_neg]
  module

theorem commute_sigmaIThree {j k : Fin n} (hjk : j ≠ k) :
    Commute (sigmaIThree n j k) (sigmaI n) := by
  refine (sub_eq_zero.1 ?_).symm
  rw [sigmaIThree, mul_smul_comm, smul_mul_assoc, ← smul_sub, mul_add, add_mul, add_sub_add_comm,
    commutator_mul, commutator_mul, sigmaI_commutator_castAdd, sigmaI_commutator_natAdd,
    sigmaI_commutator_castAdd, sigmaI_commutator_natAdd]
  simp only [smul_mul_assoc, mul_smul_comm, mul_neg]
  rw [euclideanCliffordGenerator_mul_anticomm (i := Fin.natAdd n k) (j := Fin.natAdd n j) (by fin_ne),
    euclideanCliffordGenerator_mul_anticomm (i := Fin.castAdd n k) (j := Fin.castAdd n j) (by fin_ne)]
  module

end ComplexStructure

/-! ## The quaternionic structure: `s_J` and `Spin_Q(4p)` -/

section Quaternionic

variable {p : ℕ}

local notation "𝔮" => euclideanCliffordGenerator (n := (p + p) + (p + p))
local notation "ιq" => CliffordAlgebra.ι (euclideanQuadraticForm ((p + p) + (p + p)))
local notation "xc[" j "]" => Fin.castAdd (p + p) (Fin.castAdd p j)
local notation "yc[" j "]" => Fin.natAdd (p + p) (Fin.castAdd p j)
local notation "xd[" j "]" => Fin.castAdd (p + p) (Fin.natAdd p j)
local notation "yd[" j "]" => Fin.natAdd (p + p) (Fin.natAdd p j)

/-- **[BDeSELS14, (3)]: `s̃ⱼ = ½(1 + e_{4j−3} e_{4j−1})(1 − e_{4j−2} e_{4j})`**, in the coordinates of
the module docstring `½(1 + e_{x(cⱼ)} e_{x(dⱼ)})(1 − e_{y(cⱼ)} e_{y(dⱼ)})`. -/
def sQPara (j : Fin p) : EuclideanCliffordAlgebra ((p + p) + (p + p)) :=
  (1 / 2 : ℝ) • ((1 + 𝔮 xc[j] * 𝔮 xd[j]) * (1 - 𝔮 yc[j] * 𝔮 yd[j]))

/-- `s̃ⱼ` is the product of the quarter turns in the planes `(e_{x(cⱼ)}, e_{x(dⱼ)})` and
`(e_{y(dⱼ)}, e_{y(cⱼ)})`. -/
private theorem sQPara_eq (j : Fin p) :
    sQPara j = quarterRotor xc[j] xd[j] * quarterRotor yd[j] yc[j] := by
  rw [quarterRotor_mul_quarterRotor, sQPara,
    euclideanCliffordGenerator_mul_anticomm (i := yd[j]) (j := yc[j]) (by fin_ne), ← sub_eq_add_neg]

/-- `exp((π/4)(e_{x(cⱼ)} e_{x(dⱼ)} − e_{y(cⱼ)} e_{y(dⱼ)})) = s̃ⱼ`, read as the product of the
commuting rotors of angles `π/2` and `−π/2`. -/
private theorem sQPara_eq_spinRotor (j : Fin p) :
    sQPara j = (spinRotor (i := xc[j]) (j := xd[j]) (by fin_ne) (Real.pi / 2) :
      EuclideanCliffordAlgebra ((p + p) + (p + p))) *
      spinRotor (i := yc[j]) (j := yd[j]) (by fin_ne) (-(Real.pi / 2)) := by
  rw [← quarterRotor_eq_spinRotor, spinRotor_neg_pi_div_two, sQPara_eq]

private theorem sQPara_mem_spinGroup (j : Fin p) :
    sQPara j ∈ spinGroup (euclideanQuadraticForm ((p + p) + (p + p))) := by
  rw [sQPara_eq]
  exact Submonoid.mul_mem _ (quarterRotor_mem_spinGroup (by fin_ne))
    (quarterRotor_mem_spinGroup (by fin_ne))

private theorem sQPara_commute_gen (j : Fin p) {g : Fin ((p + p) + (p + p))} (h1 : g ≠ xc[j])
    (h2 : g ≠ xd[j]) (h3 : g ≠ yd[j]) (h4 : g ≠ yc[j]) : Commute (sQPara j) (𝔮 g) := by
  rw [sQPara_eq]
  exact (quarterRotor_commute_gen h1 h2).mul_left (quarterRotor_commute_gen h3 h4)

private theorem sQPara_commute (j k : Fin p) : Commute (sQPara j) (sQPara k) := by
  by_cases hjk : j = k
  · rw [hjk]
  conv_rhs => rw [sQPara_eq]
  exact (commute_quarterRotor_of_commute (sQPara_commute_gen j (by fin_ne) (by fin_ne)
    (by fin_ne) (by fin_ne)) (sQPara_commute_gen j (by fin_ne) (by fin_ne) (by fin_ne)
    (by fin_ne))).mul_right (commute_quarterRotor_of_commute (sQPara_commute_gen j (by fin_ne)
    (by fin_ne) (by fin_ne) (by fin_ne)) (sQPara_commute_gen j (by fin_ne) (by fin_ne)
    (by fin_ne) (by fin_ne)))

variable (p) in
/-- **[BDeSELS14, (3)]: `s_J = s̃₁ ⋯ s̃ₚ`**, the spin element of the structure `J_{4p}`. -/
def sQJ : EuclideanCliffordAlgebra ((p + p) + (p + p)) :=
  ((List.finRange p).map sQPara).prod

/-- **`s_J ∈ Spin(4p)`.** -/
theorem sQJ_mem_spinGroup : sQJ p ∈ spinGroup (euclideanQuadraticForm ((p + p) + (p + p))) :=
  Submonoid.list_prod_mem _ fun x hx => by
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hx
    exact sQPara_mem_spinGroup k

/-- **`exp(σ_J) = s_J`** ([BDeSELS14, p. 10]), `σ_J = (π/4) ∑ⱼ (e_{x(cⱼ)} e_{x(dⱼ)} −
e_{y(cⱼ)} e_{y(dⱼ)})` read as the product of the commuting rotors. -/
theorem prod_spinRotor_eq_sQJ :
    ((List.finRange p).map fun j =>
      (spinRotor (i := xc[j]) (j := xd[j]) (by fin_ne) (Real.pi / 2) :
        EuclideanCliffordAlgebra ((p + p) + (p + p))) *
      spinRotor (i := yc[j]) (j := yd[j]) (by fin_ne) (-(Real.pi / 2))).prod = sQJ p := by
  rw [sQJ]
  congr 1
  exact List.map_congr_left fun j _ => (sQPara_eq_spinRotor j).symm

private theorem sQJ_conj_of (k : Fin p) {g : Fin ((p + p) + (p + p))}
    (hg : g = xc[k] ∨ g = xd[k] ∨ g = yc[k] ∨ g = yd[k]) :
    sQJ p * 𝔮 g * star (sQJ p) = sQPara k * 𝔮 g * star (sQPara k) := by
  refine prod_finRange_conj _ sQPara_mem_spinGroup sQPara_commute k fun j hjk =>
    sQPara_commute_gen j ?_ ?_ ?_ ?_ <;> rcases hg with rfl | rfl | rfl | rfl <;> fin_ne

/-- **`s_J` on the generators**: `e_{x(cⱼ)} ↦ e_{x(dⱼ)}`. -/
private theorem sQJ_conj_xc (k : Fin p) : sQJ p * 𝔮 xc[k] * star (sQJ p) = 𝔮 xd[k] := by
  rw [sQJ_conj_of k (Or.inl rfl), sQPara_eq, mul_conj_eq,
    quarterRotor_conj_of_ne (by fin_ne) (by fin_ne) (by fin_ne),
    quarterRotor_conj_left (by fin_ne)]

/-- `e_{x(dⱼ)} ↦ −e_{x(cⱼ)}`. -/
private theorem sQJ_conj_xd (k : Fin p) : sQJ p * 𝔮 xd[k] * star (sQJ p) = -𝔮 xc[k] := by
  rw [sQJ_conj_of k (Or.inr (Or.inl rfl)), sQPara_eq, mul_conj_eq,
    quarterRotor_conj_of_ne (by fin_ne) (by fin_ne) (by fin_ne),
    quarterRotor_conj_right (by fin_ne)]

/-- `e_{y(cⱼ)} ↦ −e_{y(dⱼ)}`. -/
private theorem sQJ_conj_yc (k : Fin p) : sQJ p * 𝔮 yc[k] * star (sQJ p) = -𝔮 yd[k] := by
  rw [sQJ_conj_of k (Or.inr (Or.inr (Or.inl rfl))), sQPara_eq, mul_conj_eq,
    quarterRotor_conj_right (by fin_ne), mul_neg, neg_mul,
    quarterRotor_conj_of_ne (by fin_ne) (by fin_ne) (by fin_ne)]

/-- `e_{y(dⱼ)} ↦ e_{y(cⱼ)}`. -/
private theorem sQJ_conj_yd (k : Fin p) : sQJ p * 𝔮 yd[k] * star (sQJ p) = 𝔮 yc[k] := by
  rw [sQJ_conj_of k (Or.inr (Or.inr (Or.inr rfl))), sQPara_eq, mul_conj_eq,
    quarterRotor_conj_left (by fin_ne),
    quarterRotor_conj_of_ne (by fin_ne) (by fin_ne) (by fin_ne)]

variable (p) in
/-- **The structure `J_{4p}`** ([BDeSELS14, §3.2, p. 7]) as the map of vectors `T_J`:
`e_{x(cⱼ)} ↦ e_{x(dⱼ)}`, `e_{x(dⱼ)} ↦ −e_{x(cⱼ)}`, `e_{y(cⱼ)} ↦ −e_{y(dⱼ)}`, `e_{y(dⱼ)} ↦ e_{y(cⱼ)}`
(the printed `e₁ ↦ e₃`, `e₃ ↦ −e₁`, `e₂ ↦ −e₄`, `e₄ ↦ e₂`, read off the rows of `J_{4p}`). -/
def quaternionicJMap : Module.End ℝ (Fin ((p + p) + (p + p)) → ℝ) :=
  (Pi.basisFun ℝ (Fin ((p + p) + (p + p)))).constr ℝ
    (Fin.append
      (Fin.append (fun j => Pi.single xd[j] 1) (fun j => -Pi.single xc[j] 1))
      (Fin.append (fun j => -Pi.single yd[j] 1) (fun j => Pi.single yc[j] 1)))

theorem quaternionicJ_single_xc (j : Fin p) : quaternionicJMap p (Pi.single xc[j] 1) = Pi.single xd[j] 1 := by
  rw [quaternionicJMap, ← Pi.basisFun_apply ℝ, Module.Basis.constr_basis, Fin.append_left, Fin.append_left]

theorem quaternionicJ_single_xd (j : Fin p) : quaternionicJMap p (Pi.single xd[j] 1) = -Pi.single xc[j] 1 := by
  rw [quaternionicJMap, ← Pi.basisFun_apply ℝ, Module.Basis.constr_basis, Fin.append_left, Fin.append_right]

theorem quaternionicJ_single_yc (j : Fin p) : quaternionicJMap p (Pi.single yc[j] 1) = -Pi.single yd[j] 1 := by
  rw [quaternionicJMap, ← Pi.basisFun_apply ℝ, Module.Basis.constr_basis, Fin.append_right, Fin.append_left]

theorem quaternionicJ_single_yd (j : Fin p) : quaternionicJMap p (Pi.single yd[j] 1) = Pi.single yc[j] 1 := by
  rw [quaternionicJMap, ← Pi.basisFun_apply ℝ, Module.Basis.constr_basis, Fin.append_right, Fin.append_right]

variable (p) in
/-- **`K_{4p} = J_{4p} ∘ I_{4p}`** ([BDeSELS14, Remark 2], `T_K = T_J ∘ T_I`). -/
def quaternionicKMap : Module.End ℝ (Fin ((p + p) + (p + p)) → ℝ) := quaternionicJMap p * complexI (p + p)

/-- **[BDeSELS14, (3)]: `s_J` corresponds to `J_{4p}`**: `s_J X s̄_J = J[X]` for every vector `X`. -/
theorem sQJ_mul_ι_mul_star (v : Fin ((p + p) + (p + p)) → ℝ) :
    sQJ p * ιq v * star (sQJ p) = ιq (quaternionicJMap p v) := by
  refine map_ι_eq_of_generator (LinearMap.mulLeftRight ℝ (sQJ p, star (sQJ p))) _ (fun a => ?_) v
  rw [LinearMap.mulLeftRight_apply]
  refine Fin.addCases (fun k => Fin.addCases (fun j => ?_) (fun j => ?_) k)
    (fun k => Fin.addCases (fun j => ?_) (fun j => ?_) k) a
  · rw [sQJ_conj_xc, quaternionicJ_single_xc]; rfl
  · rw [sQJ_conj_xd, quaternionicJ_single_xd, map_neg]; rfl
  · rw [sQJ_conj_yc, quaternionicJ_single_yc, map_neg]; rfl
  · rw [sQJ_conj_yd, quaternionicJ_single_yd]; rfl

/-- **The rotation of `s_J` is `J_{4p}`.** -/
private theorem spinHom_sQJ :
    (spinHom (⟨sQJ p, sQJ_mem_spinGroup⟩ : spinGroup (euclideanQuadraticForm ((p + p) + (p + p)))) :
      Matrix (Fin ((p + p) + (p + p))) (Fin ((p + p) + (p + p))) ℝ) =
        LinearMap.toMatrix' (quaternionicJMap p) :=
  spinHom_eq_toMatrix' sQJ_mul_ι_mul_star

/-- `⟨s_J⟩₀ = 2^{−p}`. -/
theorem cliffordScalarCoord_sQJ :
    cliffordScalarCoord ((p + p) + (p + p)) (sQJ p) = (1 / 2) ^ p := by
  refine cliffordScalarCoord_prod_finRange _ (fun j => 𝔮 xc[j]) (fun j => 𝔮 yd[j]) _
    (fun j R hR1 hR2 => ?_) fun j k hjk =>
      ⟨sQPara_commute_gen k (by fin_ne) (by fin_ne) (by fin_ne) (by fin_ne),
        sQPara_commute_gen k (by fin_ne) (by fin_ne) (by fin_ne) (by fin_ne)⟩
  rw [sQPara_eq, mul_assoc, cliffordScalarCoord_quarterRotor_mul (by fin_ne)
    ((quarterRotor_commute_gen (a := yd[j]) (b := yc[j]) (c := xc[j]) (by fin_ne)
      (by fin_ne)).mul_left hR1),
    cliffordScalarCoord_quarterRotor_mul (by fin_ne) hR2, ← mul_assoc, sqrt_two_half_sq]

variable (p) in
/-- **[BDeSELS14, §3.2, p. 9]: `Spin_Q(4p)`**, the spin elements commuting with `s_I` and `s_J`. -/
def spinGroupQ : Set (EuclideanCliffordAlgebra ((p + p) + (p + p))) :=
  {s | s ∈ spinGroup (euclideanQuadraticForm ((p + p) + (p + p))) ∧ s * sI (p + p) = sI (p + p) * s ∧
    s * sQJ p = sQJ p * s}

/-- `Spin_Q(4p) ⊆ Spin_I(4p)`. -/
private theorem spinGroupQ_subset_spinGroupI : spinGroupQ p ⊆ spinGroupI (p + p) := fun _ hs => ⟨hs.1, hs.2.1⟩

/-- **[BDeSELS14, §3.2, p. 9]: `Spin_Q(4p)` is the preimage of `SO_Q(4p)`**: `s ∈ Spin(4p)` commutes
with `s_I` and `s_J` iff its rotation `X ↦ s X s̄` commutes with `I_{4p}` and `J_{4p}`. -/
theorem mem_spinGroupQ_iff_commute (s : spinGroup (euclideanQuadraticForm ((p + p) + (p + p)))) :
    (s : EuclideanCliffordAlgebra ((p + p) + (p + p))) ∈ spinGroupQ p ↔
      (spinHom s : Matrix (Fin ((p + p) + (p + p))) (Fin ((p + p) + (p + p))) ℝ) *
          LinearMap.toMatrix' (complexI (p + p)) =
        LinearMap.toMatrix' (complexI (p + p)) * (spinHom s : Matrix _ (Fin ((p + p) + (p + p))) ℝ) ∧
      (spinHom s : Matrix (Fin ((p + p) + (p + p))) (Fin ((p + p) + (p + p))) ℝ) *
          LinearMap.toMatrix' (quaternionicJMap p) =
        LinearMap.toMatrix' (quaternionicJMap p) * (spinHom s : Matrix _ (Fin ((p + p) + (p + p))) ℝ) := by
  rw [← spinHom_sI, ← spinHom_sQJ, ← commute_iff_spinHom_commute s ⟨sI (p + p), sI_mem_spinGroup⟩
    (by rw [cliffordScalarCoord_sI]; positivity), ← commute_iff_spinHom_commute s
    ⟨sQJ p, sQJ_mem_spinGroup⟩ (by rw [cliffordScalarCoord_sQJ]; positivity)]
  exact ⟨fun h => h.2, fun h => ⟨s.2, h⟩⟩

/-- **[BDeSELS14, §3.2]: for `s ∈ Spin_Q(4p)` the rotation commutes with `I_{4p}`, `J_{4p}` and
`K_{4p}`.** -/
theorem spinHom_commute_quaternionicK_of_mem_spinGroupQ {s : spinGroup (euclideanQuadraticForm ((p + p) + (p + p)))}
    (hs : (s : EuclideanCliffordAlgebra ((p + p) + (p + p))) ∈ spinGroupQ p) :
    (spinHom s : Matrix (Fin ((p + p) + (p + p))) (Fin ((p + p) + (p + p))) ℝ) *
        LinearMap.toMatrix' (quaternionicKMap p) =
      LinearMap.toMatrix' (quaternionicKMap p) * (spinHom s : Matrix _ (Fin ((p + p) + (p + p))) ℝ) := by
  obtain ⟨hI, hJ⟩ := (mem_spinGroupQ_iff_commute s).1 hs
  rw [quaternionicKMap, LinearMap.toMatrix'_mul, ← Matrix.mul_assoc, hJ, Matrix.mul_assoc, hI,
    Matrix.mul_assoc]

/-- **[BDeSELS14, §3.2]: `Spin_Q(4p) → SO_Q(4p)` is onto**: every rotation commuting with `I_{4p}`
and `J_{4p}` is the rotation of an element of `Spin_Q(4p)`; the kernel `{±1}` (`mem_ker_spinHom`)
lies in `Spin_Q(4p)`, so `Spin_Q(4p)` doubly covers `SO_Q(4p)`. -/
theorem exists_spinGroupQ_spinHom_eq (A : orthogonalGroup (Fin ((p + p) + (p + p))) ℝ)
    (hdet : (A : Matrix (Fin ((p + p) + (p + p))) (Fin ((p + p) + (p + p))) ℝ).det = 1)
    (hI : (A : Matrix (Fin ((p + p) + (p + p))) (Fin ((p + p) + (p + p))) ℝ) *
        LinearMap.toMatrix' (complexI (p + p)) =
      LinearMap.toMatrix' (complexI (p + p)) * (A : Matrix _ (Fin ((p + p) + (p + p))) ℝ))
    (hJ : (A : Matrix (Fin ((p + p) + (p + p))) (Fin ((p + p) + (p + p))) ℝ) *
        LinearMap.toMatrix' (quaternionicJMap p) =
      LinearMap.toMatrix' (quaternionicJMap p) * (A : Matrix _ (Fin ((p + p) + (p + p))) ℝ)) :
    ∃ s : spinGroup (euclideanQuadraticForm ((p + p) + (p + p))),
      (s : EuclideanCliffordAlgebra ((p + p) + (p + p))) ∈ spinGroupQ p ∧ spinHom s = A := by
  obtain ⟨s, hs⟩ := (mem_range_spinHom A).2 hdet
  exact ⟨s, (mem_spinGroupQ_iff_commute s).2 (by rw [hs]; exact ⟨hI, hJ⟩), hs⟩

/-- **The kernel of `Spin_Q(4p) → SO_Q(4p)`**: the kernel `{±1}` of `Spin(4p) → SO(4p)`
(`mem_ker_spinHom`) lies in `Spin_Q(4p)`. -/
theorem mem_spinGroupQ_of_mem_ker {s : spinGroup (euclideanQuadraticForm ((p + p) + (p + p)))}
    (hs : s ∈ (spinHom (n := (p + p) + (p + p))).ker) :
    (s : EuclideanCliffordAlgebra ((p + p) + (p + p))) ∈ spinGroupQ p := by
  refine ⟨s.2, ?_, ?_⟩ <;> rcases (mem_ker_spinHom s).1 hs with h | h <;>
    rw [h] <;> simp only [one_mul, mul_one, neg_one_mul, mul_neg_one]

/-! ### The Lie algebra `spin_Q(4p)` -/

variable (p) in
/-- **[BDeSELS14, p. 10]: `σ_J = (π/4) ∑ⱼ (e_{4j−3} e_{4j−1} − e_{4j−2} e_{4j})`**, in the coordinates of
the module docstring `(π/4) ∑ⱼ (e_{x(cⱼ)} e_{x(dⱼ)} − e_{y(cⱼ)} e_{y(dⱼ)})`. -/
def sigmaQJ : EuclideanCliffordAlgebra ((p + p) + (p + p)) :=
  (Real.pi / 4) • ∑ j, (𝔮 xc[j] * 𝔮 xd[j] - 𝔮 yc[j] * 𝔮 yd[j])

private theorem sigmaQJ_mem_euclideanGrade_two : sigmaQJ p ∈ euclideanGrade ((p + p) + (p + p)) 2 :=
  Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ => Submodule.sub_mem _
    (gen_mul_gen_mem_euclideanGrade_two (by fin_ne))
    (gen_mul_gen_mem_euclideanGrade_two (by fin_ne)))

/-- `[σ_J, e_{x(cⱼ)}] = (π/2) e_{x(dⱼ)}`. -/
private theorem sigmaQJ_commutator_xc (k : Fin p) :
    sigmaQJ p * 𝔮 xc[k] - 𝔮 xc[k] * sigmaQJ p = (Real.pi / 2) • 𝔮 xd[k] := by
  rw [sigmaQJ, smul_mul_assoc, mul_smul_comm, ← smul_sub, sum_commutator_eq_single _ _ k
    (fun j hj => by rw [sub_mul, mul_sub, sub_sub_sub_comm, gen_mul_gen_commutator_of_ne
      (by fin_ne) (by fin_ne), gen_mul_gen_commutator_of_ne (by fin_ne) (by fin_ne), sub_zero]),
    sub_mul, mul_sub, sub_sub_sub_comm, gen_mul_gen_commutator_left (by fin_ne),
    gen_mul_gen_commutator_of_ne (by fin_ne) (by fin_ne), sub_zero, smul_smul]
  congr 1; ring

/-- `[σ_J, e_{x(dⱼ)}] = −(π/2) e_{x(cⱼ)}`. -/
private theorem sigmaQJ_commutator_xd (k : Fin p) :
    sigmaQJ p * 𝔮 xd[k] - 𝔮 xd[k] * sigmaQJ p = -((Real.pi / 2) • 𝔮 xc[k]) := by
  rw [sigmaQJ, smul_mul_assoc, mul_smul_comm, ← smul_sub, sum_commutator_eq_single _ _ k
    (fun j hj => by rw [sub_mul, mul_sub, sub_sub_sub_comm, gen_mul_gen_commutator_of_ne
      (by fin_ne) (by fin_ne), gen_mul_gen_commutator_of_ne (by fin_ne) (by fin_ne), sub_zero]),
    sub_mul, mul_sub, sub_sub_sub_comm, gen_mul_gen_commutator_right (by fin_ne),
    gen_mul_gen_commutator_of_ne (by fin_ne) (by fin_ne), sub_zero, smul_neg, smul_smul]
  congr 2; ring

/-- `[σ_J, e_{y(cⱼ)}] = −(π/2) e_{y(dⱼ)}`. -/
private theorem sigmaQJ_commutator_yc (k : Fin p) :
    sigmaQJ p * 𝔮 yc[k] - 𝔮 yc[k] * sigmaQJ p = -((Real.pi / 2) • 𝔮 yd[k]) := by
  rw [sigmaQJ, smul_mul_assoc, mul_smul_comm, ← smul_sub, sum_commutator_eq_single _ _ k
    (fun j hj => by rw [sub_mul, mul_sub, sub_sub_sub_comm, gen_mul_gen_commutator_of_ne
      (by fin_ne) (by fin_ne), gen_mul_gen_commutator_of_ne (by fin_ne) (by fin_ne), sub_zero]),
    sub_mul, mul_sub, sub_sub_sub_comm, gen_mul_gen_commutator_left (by fin_ne),
    gen_mul_gen_commutator_of_ne (by fin_ne) (by fin_ne), zero_sub, smul_neg, smul_smul]
  congr 2; ring

/-- `[σ_J, e_{y(dⱼ)}] = (π/2) e_{y(cⱼ)}`. -/
private theorem sigmaQJ_commutator_yd (k : Fin p) :
    sigmaQJ p * 𝔮 yd[k] - 𝔮 yd[k] * sigmaQJ p = (Real.pi / 2) • 𝔮 yc[k] := by
  rw [sigmaQJ, smul_mul_assoc, mul_smul_comm, ← smul_sub, sum_commutator_eq_single _ _ k
    (fun j hj => by rw [sub_mul, mul_sub, sub_sub_sub_comm, gen_mul_gen_commutator_of_ne
      (by fin_ne) (by fin_ne), gen_mul_gen_commutator_of_ne (by fin_ne) (by fin_ne), sub_zero]),
    sub_mul, mul_sub, sub_sub_sub_comm, gen_mul_gen_commutator_right (by fin_ne),
    gen_mul_gen_commutator_of_ne (by fin_ne) (by fin_ne), zero_sub, neg_neg, smul_smul]
  congr 1; ring

/-- `[σ_J, X] = (π/2) J[X]` for every vector `X`. -/
private theorem sigmaQJ_commutator (v : Fin ((p + p) + (p + p)) → ℝ) :
    sigmaQJ p * ιq v - ιq v * sigmaQJ p = ιq (((Real.pi / 2) • quaternionicJMap p) v) := by
  refine map_ι_eq_of_generator (LinearMap.mulLeft ℝ (sigmaQJ p) - LinearMap.mulRight ℝ (sigmaQJ p))
    _ (fun a => ?_) v
  rw [LinearMap.sub_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
    LinearMap.smul_apply, map_smul]
  refine Fin.addCases (fun k => Fin.addCases (fun j => ?_) (fun j => ?_) k)
    (fun k => Fin.addCases (fun j => ?_) (fun j => ?_) k) a
  · rw [sigmaQJ_commutator_xc, quaternionicJ_single_xc]; rfl
  · rw [sigmaQJ_commutator_xd, quaternionicJ_single_xd, map_neg, smul_neg]; rfl
  · rw [sigmaQJ_commutator_yc, quaternionicJ_single_yc, map_neg, smul_neg]; rfl
  · rw [sigmaQJ_commutator_yd, quaternionicJ_single_yd]; rfl

/-- **[BDeSELS14, p. 10]: `σ_J` corresponds to `(π/2) J_{4p} = log J_{4p}`** under `spin(4p) ≅ so(4p)`. -/
theorem bivectorAdRaw_sigmaQJ :
    bivectorAdRaw ((p + p) + (p + p)) (sigmaQJ p) = (Real.pi / 2) • quaternionicJMap p :=
  LinearMap.ext fun v => ι_euclidean_injective (by
    rw [ι_bivectorAdRaw sigmaQJ_mem_euclideanGrade_two, sigmaQJ_commutator])

/-- **[BDeSELS14, p. 10]: `spin_Q(4p) ≅ so_Q(4p)`**: a bivector commutes with `σ_I` and `σ_J` iff its
skew map `x ↦ [b, x]` commutes with `I_{4p}` and `J_{4p}`. -/
theorem commute_sigmaI_sigmaQJ_iff {B : EuclideanCliffordAlgebra ((p + p) + (p + p))}
    (hB : B ∈ euclideanGrade ((p + p) + (p + p)) 2) :
    Commute B (sigmaI (p + p)) ∧ Commute B (sigmaQJ p) ↔
      bivectorAdRaw _ B * complexI (p + p) = complexI (p + p) * bivectorAdRaw _ B ∧
        bivectorAdRaw _ B * quaternionicJMap p = quaternionicJMap p * bivectorAdRaw _ B := by
  refine and_congr (commute_sigmaI_iff hB) ?_
  rw [commute_iff_eq, commute_iff_bivectorAdRaw_commute hB sigmaQJ_mem_euclideanGrade_two,
    bivectorAdRaw_sigmaQJ, mul_smul_comm, smul_mul_assoc]
  exact smul_right_inj (by positivity)

/-! ### The basis of `spin_Q(4p)` -/

/-- `e_{4j−3} e_{4j−2} − e_{4j−1} e_{4j}`. -/
def quatBivOne (j : Fin p) : EuclideanCliffordAlgebra ((p + p) + (p + p)) :=
  𝔮 xc[j] * 𝔮 yc[j] - 𝔮 xd[j] * 𝔮 yd[j]

/-- `e_{4j−3} e_{4j−1} + e_{4j−2} e_{4j}`. -/
def quatBivTwo (j : Fin p) : EuclideanCliffordAlgebra ((p + p) + (p + p)) :=
  𝔮 xc[j] * 𝔮 xd[j] + 𝔮 yc[j] * 𝔮 yd[j]

/-- `e_{4j−3} e_{4j} − e_{4j−2} e_{4j−1}`. -/
def quatBivThree (j : Fin p) : EuclideanCliffordAlgebra ((p + p) + (p + p)) :=
  𝔮 xc[j] * 𝔮 yd[j] - 𝔮 yc[j] * 𝔮 xd[j]

/-- `e_{4j−3} e_{4k−3} + e_{4j−2} e_{4k−2} + e_{4j−1} e_{4k−1} + e_{4j} e_{4k}`. -/
def quatBivFour (j k : Fin p) : EuclideanCliffordAlgebra ((p + p) + (p + p)) :=
  𝔮 xc[j] * 𝔮 xc[k] + 𝔮 yc[j] * 𝔮 yc[k] + 𝔮 xd[j] * 𝔮 xd[k] + 𝔮 yd[j] * 𝔮 yd[k]

/-- `e_{4j−3} e_{4k−2} − e_{4j−2} e_{4k−3} − e_{4j−1} e_{4k} + e_{4j} e_{4k−1}`. -/
def quatBivFive (j k : Fin p) : EuclideanCliffordAlgebra ((p + p) + (p + p)) :=
  𝔮 xc[j] * 𝔮 yc[k] - 𝔮 yc[j] * 𝔮 xc[k] - 𝔮 xd[j] * 𝔮 yd[k] + 𝔮 yd[j] * 𝔮 xd[k]

/-- `e_{4j−3} e_{4k−1} + e_{4j−2} e_{4k} − e_{4j−1} e_{4k−3} − e_{4j} e_{4k−2}`. -/
def quatBivSix (j k : Fin p) : EuclideanCliffordAlgebra ((p + p) + (p + p)) :=
  𝔮 xc[j] * 𝔮 xd[k] + 𝔮 yc[j] * 𝔮 yd[k] - 𝔮 xd[j] * 𝔮 xc[k] - 𝔮 yd[j] * 𝔮 yc[k]

/-- `e_{4j−3} e_{4k} − e_{4j−2} e_{4k−1} + e_{4j−1} e_{4k−2} − e_{4j} e_{4k−3}`. -/
def quatBivSeven (j k : Fin p) : EuclideanCliffordAlgebra ((p + p) + (p + p)) :=
  𝔮 xc[j] * 𝔮 yd[k] - 𝔮 yc[j] * 𝔮 xd[k] + 𝔮 xd[j] * 𝔮 yc[k] - 𝔮 yd[j] * 𝔮 xc[k]

-- Expands `[σ, B]` for a combination `B` of products of two generators.
local macro "comm_expand" : tactic => `(tactic| (
  refine (sub_eq_zero.1 ?_).symm
  simp only [commutator_add, commutator_sub, commutator_mul, sigmaI_commutator_castAdd,
    sigmaI_commutator_natAdd, sigmaQJ_commutator_xc, sigmaQJ_commutator_xd, sigmaQJ_commutator_yc,
    sigmaQJ_commutator_yd, smul_mul_assoc, mul_smul_comm, neg_mul, mul_neg,
    euclideanCliffordGenerator_sq]))

/-- **[BDeSELS14, p. 10]: the basis of `spin_Q(4p)`**, first family: it commutes with `σ_I` and
`σ_J`. -/
private theorem commute_quatBivOne (j : Fin p) :
    Commute (quatBivOne j) (sigmaI (p + p)) ∧ Commute (quatBivOne j) (sigmaQJ p) := by
  constructor <;> rw [quatBivOne] <;> comm_expand <;> module

private theorem commute_quatBivTwo (j : Fin p) :
    Commute (quatBivTwo j) (sigmaI (p + p)) ∧ Commute (quatBivTwo j) (sigmaQJ p) := by
  constructor <;> rw [quatBivTwo] <;> comm_expand <;> module

private theorem commute_quatBivThree (j : Fin p) :
    Commute (quatBivThree j) (sigmaI (p + p)) ∧ Commute (quatBivThree j) (sigmaQJ p) := by
  constructor <;> rw [quatBivThree] <;> comm_expand
  · module
  · rw [euclideanCliffordGenerator_mul_anticomm (i := yd[j]) (j := xd[j]) (by fin_ne),
    euclideanCliffordGenerator_mul_anticomm (i := yc[j]) (j := xc[j]) (by fin_ne)]
    module

private theorem commute_quatBivFour (j k : Fin p) :
    Commute (quatBivFour j k) (sigmaI (p + p)) ∧ Commute (quatBivFour j k) (sigmaQJ p) := by
  constructor <;> rw [quatBivFour] <;> comm_expand <;> module

private theorem commute_quatBivFive (j k : Fin p) :
    Commute (quatBivFive j k) (sigmaI (p + p)) ∧ Commute (quatBivFive j k) (sigmaQJ p) := by
  constructor <;> rw [quatBivFive] <;> comm_expand <;> module

private theorem commute_quatBivSix (j k : Fin p) :
    Commute (quatBivSix j k) (sigmaI (p + p)) ∧ Commute (quatBivSix j k) (sigmaQJ p) := by
  constructor <;> rw [quatBivSix] <;> comm_expand <;> module

private theorem commute_quatBivSeven (j k : Fin p) :
    Commute (quatBivSeven j k) (sigmaI (p + p)) ∧ Commute (quatBivSeven j k) (sigmaQJ p) := by
  constructor <;> rw [quatBivSeven] <;> comm_expand <;> module

variable (p) in
/-- The pairs `j < k` in `Fin p`. -/
abbrev LtPair : Type := {x : Fin p × Fin p // x.1 < x.2}

variable (p) in
/-- The index set of the basis of `spin_Q(4p)`: three families indexed by `j`, four by `j < k`. -/
abbrev QuatBivectorIndex : Type :=
  Fin p ⊕ Fin p ⊕ Fin p ⊕ LtPair p ⊕ LtPair p ⊕ LtPair p ⊕ LtPair p

/-- **[BDeSELS14, p. 10]: the listed basis of `spin_Q(4p)`**, the seven families. -/
def quatBivector : QuatBivectorIndex p → EuclideanCliffordAlgebra ((p + p) + (p + p))
  | .inl j => quatBivOne j
  | .inr (.inl j) => quatBivTwo j
  | .inr (.inr (.inl j)) => quatBivThree j
  | .inr (.inr (.inr (.inl x))) => quatBivFour x.1.1 x.1.2
  | .inr (.inr (.inr (.inr (.inl x)))) => quatBivFive x.1.1 x.1.2
  | .inr (.inr (.inr (.inr (.inr (.inl x))))) => quatBivSix x.1.1 x.1.2
  | .inr (.inr (.inr (.inr (.inr (.inr x))))) => quatBivSeven x.1.1 x.1.2

/-- **[BDeSELS14, p. 10]: the basis lies in `spin_Q(4p)`**: each element commutes with `σ_I` and
`σ_J`. -/
theorem commute_quatBivector (i : QuatBivectorIndex p) :
    Commute (quatBivector i) (sigmaI (p + p)) ∧ Commute (quatBivector i) (sigmaQJ p) := by
  rcases i with j | j | j | x | x | x | x
  exacts [commute_quatBivOne j, commute_quatBivTwo j, commute_quatBivThree j,
    commute_quatBivFour _ _, commute_quatBivFive _ _, commute_quatBivSix _ _,
    commute_quatBivSeven _ _]

/-- The basis consists of bivectors. -/
private theorem quatBivector_mem_euclideanGrade_two (i : QuatBivectorIndex p) :
    quatBivector i ∈ euclideanGrade ((p + p) + (p + p)) 2 := by
  have h : ∀ {a b : Fin ((p + p) + (p + p))}, a ≠ b →
      𝔮 a * 𝔮 b ∈ euclideanGrade ((p + p) + (p + p)) 2 := gen_mul_gen_mem_euclideanGrade_two
  rcases i with j | j | j | ⟨⟨j, k⟩, hjk⟩ | ⟨⟨j, k⟩, hjk⟩ | ⟨⟨j, k⟩, hjk⟩ | ⟨⟨j, k⟩, hjk⟩ <;>
    simp only [quatBivector, quatBivOne, quatBivTwo, quatBivThree, quatBivFour, quatBivFive,
      quatBivSix, quatBivSeven] <;>
    repeat' first
      | refine Submodule.add_mem _ ?_ ?_
      | refine Submodule.sub_mem _ ?_ ?_
      | exact h (by fin_ne)

/-- The first term `eₐ e_b` of each basis element, read off by `x ↦ ⟨e_b eₐ x⟩₀`. -/
def quatWitness : QuatBivectorIndex p → Fin ((p + p) + (p + p)) × Fin ((p + p) + (p + p))
  | .inl j => (xc[j], yc[j])
  | .inr (.inl j) => (xc[j], xd[j])
  | .inr (.inr (.inl j)) => (xc[j], yd[j])
  | .inr (.inr (.inr (.inl x))) => (xc[x.1.1], xc[x.1.2])
  | .inr (.inr (.inr (.inr (.inl x)))) => (xc[x.1.1], yc[x.1.2])
  | .inr (.inr (.inr (.inr (.inr (.inl x))))) => (xc[x.1.1], xd[x.1.2])
  | .inr (.inr (.inr (.inr (.inr (.inr x))))) => (xc[x.1.1], yd[x.1.2])

private theorem quatWitness_ne (i : QuatBivectorIndex p) : (quatWitness i).1 ≠ (quatWitness i).2 := by
  rcases i with j | j | j | ⟨⟨j, k⟩, hjk⟩ | ⟨⟨j, k⟩, hjk⟩ | ⟨⟨j, k⟩, hjk⟩ | ⟨⟨j, k⟩, hjk⟩ <;>
    simp only [quatWitness] <;> fin_ne

open Classical in
private theorem cliffordScalarCoord_quatWitness (i i' : QuatBivectorIndex p) :
    cliffordScalarCoord ((p + p) + (p + p))
        (𝔮 (quatWitness i).2 * 𝔮 (quatWitness i).1 * quatBivector i') =
      if i' = i then 1 else 0 := by
  have hw := quatWitness_ne i
  rcases i with j | j | j | ⟨⟨j, k⟩, hjk⟩ | ⟨⟨j, k⟩, hjk⟩ | ⟨⟨j, k⟩, hjk⟩ | ⟨⟨j, k⟩, hjk⟩ <;>
  rcases i' with j' | j' | j' | ⟨⟨j', k'⟩, hjk'⟩ | ⟨⟨j', k'⟩, hjk'⟩ | ⟨⟨j', k'⟩, hjk'⟩ |
    ⟨⟨j', k'⟩, hjk'⟩ <;>
  simp only [quatWitness] at hw ⊢ <;>
  simp only [quatBivector, quatBivOne, quatBivTwo, quatBivThree, quatBivFour, quatBivFive,
    quatBivSix, quatBivSeven, mul_add, mul_sub, map_add, map_sub, cliffordScalarCoord_pair hw,
    Fin.castAdd_inj, Fin.natAdd_inj, CliffordGens.castAdd_ne_natAdd,
    CliffordGens.natAdd_ne_castAdd, false_and, and_false, Sum.inl.injEq, Sum.inr.injEq,
    reduceCtorEq, Subtype.mk.injEq, Prod.mk.injEq] <;>
  split_ifs <;> (try simp only [Fin.ext_iff, Fin.lt_def] at *) <;>
    first | (norm_num; done) | (exfalso; omega)

/-- **[BDeSELS14, p. 10]: the listed elements of `spin_Q(4p)` are linearly independent.** -/
theorem linearIndependent_quatBivector : LinearIndependent ℝ (quatBivector (p := p)) := by
  classical
  refine Fintype.linearIndependent_iff.2 fun g hg i => ?_
  have h := congrArg (fun x => cliffordScalarCoord ((p + p) + (p + p))
    (𝔮 (quatWitness i).2 * 𝔮 (quatWitness i).1 * x)) hg
  simp only [Finset.mul_sum, mul_smul_comm, map_sum, map_smul, cliffordScalarCoord_quatWitness,
    smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    map_zero] at h
  exact h

private theorem card_ltPair_mul_two : Fintype.card (LtPair p) * 2 = p * (p - 1) := by
  rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type, Finset.sum_comm]
  have h : ∀ k : Fin p, (∑ j : Fin p, if j < k then 1 else 0) = (k : ℕ) := fun k => by
    rw [← Finset.card_filter, ← Fin.card_Iio k]
    congr 1
    ext j
    simp
  simp only [h]
  rw [Fin.sum_univ_eq_sum_range (fun k => k) p, Finset.sum_range_id_mul_two]

/-- **[BDeSELS14, p. 10]: the basis has `p(2p + 1)` elements**, the dimension of `sp(p)`. -/
theorem card_quatBivectorIndex : Fintype.card (QuatBivectorIndex p) = p * (2 * p + 1) := by
  have h := card_ltPair_mul_two (p := p)
  simp only [Fintype.card_sum, Fintype.card_fin]
  rcases p with _ | q
  · simp
  · simp only [Nat.add_sub_cancel] at h
    nlinarith [h]

/-- **[BDeSELS14, p. 10]: the span of the listed basis of `spin_Q(4p)` has dimension `p(2p + 1)`**;
its elements commute with `σ_I` and `σ_J` (`commute_quatBivector`). -/
theorem finrank_span_quatBivector :
    Module.finrank ℝ (Submodule.span ℝ (Set.range (quatBivector (p := p)))) = p * (2 * p + 1) := by
  rw [finrank_span_eq_card linearIndependent_quatBivector, card_quatBivectorIndex]

end Quaternionic

end CliffordAnalysis
