/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hermitian.ComplexStructureExtension
public import CliffordAnalysis.Hermitian.UnitarySpin
public import CliffordAnalysis.Spherical.Spin.SpinGenerator
public import ClassicalAnalysis.Algebra.WittVacuum
public import Mathlib.RingTheory.Flat.Basic

/-!
# `Spin_J(2n)`: the spin elements commuting with `s_J`

[BBDeSESS07, §2]: the spin element of the complex structure `J` is `s_J = s₁ ⋯ sₙ`,
`sⱼ = (1 − eⱼ e_{n+j})/√2` (`sPara`, the rotor of angle `−π/2` in the plane `(eⱼ, e_{n+j})`,
`sPara_eq_spinRotor`; `sJ`). Each `sⱼ` turns `eⱼ` into `−e_{n+j}` and `e_{n+j}` into `eⱼ` and
commutes with the other `eₐ`, and the `sⱼ` commute, so `s_J X s̄_J = J X`
(`sJ_mul_G_mul_star_sJ`), and conjugation by `s_J` is the automorphism `𝒥` of `Cl_{0,2n}`
(`cliffordJ_eq_conj`). Hence `s` commutes with `s_J` iff `𝒥[s] = s` (`commute_sJ_iff`), and
`Spin_J(2n) = {s ∈ Spin(2n) : s s_J = s_J s}` (`spinJ`) contains the `sⱼ` and the elements
`½(1 − eⱼeₖ)(1 − e_{n+j}e_{n+k})`, `½(1 − eⱼe_{n+k})(1 − eₖe_{n+j})` (`spinJGenOne`,
`spinJGenTwo`), which `𝒥` fixes, the two factors trading places.

[BBDeSESS07, Proposition 2.4] (`mem_spinJ_iff`): `Spin_J(2n)` is `Ũ(n)`, the `s ∈ Spin(2n)` with
`s̄ I = e^{−iθ} I`. If `𝒥[s] = s`, the conjugates `s 𝔣ₖ s̄` are vectors on which `𝒥` is `−i`, so lie
in the span of the `𝔣ⱼ` and kill `I`; then every `𝔣ₖ` kills `s̄ I`, which `I` therefore fixes
(`hermIdem_mul_of_forall_witt_mul`); `s̄ I = x I` with `x ∈ ℂ_n` (`exists_mem_cliffordN_mul_hermIdem`)
and `I x I ∈ ℂ I` (`exists_hermIdem_mul_mul_hermIdem`), so `s̄ I = c I`, and `|c| = 1` from
`I s s̄ I = I`. Conversely for `s ∈ Ũ(n)` conjugation by `s` keeps the spans of the `𝔣ⱼ` and of
the `𝔣ⱼ†` ([BDeSS08b, Lemma 11]), on which `𝒥` is `∓i`, so `s` and `𝒥[s]` conjugate every `eₐ`
alike; `s̄ 𝒥[s]` is then central, `±1` (`center_eq_bot_of_even`), and the sign is `+`, `𝒥` fixing
`I` and `s̄ I = e^{−iθ} I ≠ 0`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open ClassicalAnalysis ClassicalAnalysis.CliffordGens

open scoped TensorProduct


namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔸" => ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + n)
local notation "𝔈" => complexEucGens (n + n)
local notation "𝔢" => euclideanCliffordGenerator (n := n + n)

/-! ## Rotors in a ring -/

section Rotor

variable {R : Type*} [Ring R] [Algebra ℝ R] {x y z w : R}

/-- The rotor `c + d xy` turns `x` into `(c² − d²) x + 2cd y`, for anticommuting `x`, `y` with
`x² = y² = −1`. -/
theorem rotor_mul_left_mul_rotor (hx : x * x = -1) (hy : y * y = -1) (hxy : x * y = -(y * x))
    (c d : ℝ) :
    (c • 1 + d • (x * y)) * x * (c • 1 - d • (x * y)) = (c ^ 2 - d ^ 2) • x + (2 * c * d) • y := by
  have h1 : x * y * x = y := by rw [hxy, neg_mul, mul_assoc, hx, mul_neg, mul_one, neg_neg]
  have h2 : x * (x * y) = -y := by rw [← mul_assoc, hx, neg_one_mul]
  have h4 : y * (x * y) = x := by
    rw [← mul_assoc, show y * x = -(x * y) by rw [hxy, neg_neg], neg_mul, mul_assoc, hy, mul_neg,
      mul_one, neg_neg]
  simp only [add_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, h1, h2, h4]
  module

/-- The rotor `c + d xy` turns `y` into `(c² − d²) y − 2cd x`, for anticommuting `x`, `y` with
`x² = y² = −1`. -/
theorem rotor_mul_right_mul_rotor (hx : x * x = -1) (hy : y * y = -1) (hxy : x * y = -(y * x))
    (c d : ℝ) :
    (c • 1 + d • (x * y)) * y * (c • 1 - d • (x * y)) = (c ^ 2 - d ^ 2) • y - (2 * c * d) • x := by
  have h1 : x * y * y = -x := by rw [mul_assoc, hy, mul_neg, mul_one]
  have h3 : x * (x * y) = -y := by rw [← mul_assoc, hx, neg_one_mul]
  have h4 : y * (x * y) = x := by
    rw [← mul_assoc, show y * x = -(x * y) by rw [hxy, neg_neg], neg_mul, mul_assoc, hy, mul_neg,
      mul_one, neg_neg]
  simp only [add_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, h1, h3, h4,
    smul_neg, neg_mul]
  module

omit [Algebra ℝ R] in
private theorem bivector_commute (hxz : x * z = -(z * x)) (hxw : x * w = -(w * x))
    (hyz : y * z = -(z * y)) (hyw : y * w = -(w * y)) : x * y * (z * w) = z * w * (x * y) := by
  calc x * y * (z * w) = x * (y * z) * w := by noncomm_ring
    _ = -(x * z * y * w) := by rw [hyz]; noncomm_ring
    _ = z * x * y * w := by rw [hxz]; noncomm_ring
    _ = z * x * (y * w) := by noncomm_ring
    _ = -(z * (x * w) * y) := by rw [hyw]; noncomm_ring
    _ = z * w * (x * y) := by rw [hxw]; noncomm_ring

omit [Algebra ℝ R] in
theorem commute_bivector (hzx : z * x = -(x * z)) (hzy : z * y = -(y * z)) :
    Commute (x * y) z := by
  change x * y * z = z * (x * y)
  calc x * y * z = x * (y * z) := by noncomm_ring
    _ = -(x * z * y) := by rw [← neg_neg (y * z), ← hzy]; noncomm_ring
    _ = z * (x * y) := by rw [← neg_neg (x * z), ← hzx]; noncomm_ring

end Rotor

/-! ## `s_J` -/

/-- **`sⱼ = (1 − eⱼ e_{n+j})/√2`**. -/
def sPara (j : Fin n) : EuclideanCliffordAlgebra (n + n) :=
  (Real.sqrt 2 / 2) • 1 + (-(Real.sqrt 2 / 2)) • (𝔢 (Fin.castAdd n j) * 𝔢 (Fin.natAdd n j))

/-- `cos(−π/4) = √2/2`, `sin(−π/4) = −√2/2`, as the half angle of `−π/2`. -/
theorem cos_sin_neg_pi_div_two :
    Real.cos (-(Real.pi / 2) / 2) = Real.sqrt 2 / 2 ∧
      Real.sin (-(Real.pi / 2) / 2) = -(Real.sqrt 2 / 2) := by
  rw [show -(Real.pi / 2) / 2 = -(Real.pi / 4) by ring, Real.cos_neg, Real.sin_neg,
    Real.cos_pi_div_four, Real.sin_pi_div_four]
  exact ⟨rfl, rfl⟩

/-- `sⱼ` is the rotor of angle `−π/2` in the plane `(eⱼ, e_{n+j})`. -/
theorem sPara_eq_spinRotor (j : Fin n) :
    sPara j = (spinRotor (CliffordGens.castAdd_ne_natAdd j j) (-(Real.pi / 2)) : EuclideanCliffordAlgebra (n + n)) := by
  rw [coe_spinRotor, cos_sin_neg_pi_div_two.1, cos_sin_neg_pi_div_two.2, sPara]

private theorem sPara_mem_spinGroup (j : Fin n) : sPara j ∈ spinGroup (euclideanQuadraticForm (n + n)) := by
  rw [sPara_eq_spinRotor]; exact Subtype.prop _

private theorem star_sPara (j : Fin n) :
    star (sPara j) = (Real.sqrt 2 / 2) • 1 - (-(Real.sqrt 2 / 2)) • (𝔢 (Fin.castAdd n j) * 𝔢 (Fin.natAdd n j)) := by
  rw [sPara_eq_spinRotor, star_coe_spinRotor, cos_sin_neg_pi_div_two.1, cos_sin_neg_pi_div_two.2]

private theorem sqrt_two_div_two_sq : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
  rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num

private theorem sPara_conj_castAdd (j : Fin n) :
    sPara j * 𝔢 (Fin.castAdd n j) * star (sPara j) = -𝔢 (Fin.natAdd n j) := by
  rw [star_sPara, sPara, rotor_mul_left_mul_rotor (euclideanCliffordGenerator_sq _)
    (euclideanCliffordGenerator_sq _) (euclideanCliffordGenerator_mul_anticomm (CliffordGens.castAdd_ne_natAdd j j))]
  have h := sqrt_two_div_two_sq
  rw [show (Real.sqrt 2 / 2) ^ 2 - (-(Real.sqrt 2 / 2)) ^ 2 = 0 by rw [neg_sq]; ring,
    show 2 * (Real.sqrt 2 / 2) * -(Real.sqrt 2 / 2) = -1 by nlinarith [h], zero_smul, zero_add,
    neg_one_smul]

private theorem sPara_conj_natAdd (j : Fin n) :
    sPara j * 𝔢 (Fin.natAdd n j) * star (sPara j) = 𝔢 (Fin.castAdd n j) := by
  rw [star_sPara, sPara, rotor_mul_right_mul_rotor (euclideanCliffordGenerator_sq _)
    (euclideanCliffordGenerator_sq _) (euclideanCliffordGenerator_mul_anticomm (CliffordGens.castAdd_ne_natAdd j j))]
  have h := sqrt_two_div_two_sq
  rw [show (Real.sqrt 2 / 2) ^ 2 - (-(Real.sqrt 2 / 2)) ^ 2 = 0 by rw [neg_sq]; ring,
    show 2 * (Real.sqrt 2 / 2) * -(Real.sqrt 2 / 2) = -1 by nlinarith [h], zero_smul, zero_sub,
    neg_one_smul, neg_neg]

private theorem sPara_commute_gen (j : Fin n) {a : Fin (n + n)} (h₁ : a ≠ Fin.castAdd n j)
    (h₂ : a ≠ Fin.natAdd n j) : Commute (sPara j) (𝔢 a) := by
  have hb : Commute (𝔢 (Fin.castAdd n j) * 𝔢 (Fin.natAdd n j)) (𝔢 a) :=
    commute_bivector (euclideanCliffordGenerator_mul_anticomm h₁) (euclideanCliffordGenerator_mul_anticomm h₂)
  exact ((Commute.one_left _).smul_left _).add_left (hb.smul_left _)

private theorem sPara_commute (j k : Fin n) : Commute (sPara j) (sPara k) := by
  by_cases hjk : j = k
  · rw [hjk]
  have hb : Commute (𝔢 (Fin.castAdd n j) * 𝔢 (Fin.natAdd n j)) (𝔢 (Fin.castAdd n k) * 𝔢 (Fin.natAdd n k)) := by
    have hne : ∀ {a b : Fin n}, a ≠ b → Fin.castAdd n a ≠ Fin.castAdd n b := fun h e =>
      h (Fin.castAdd_injective _ _ e)
    have hne' : ∀ {a b : Fin n}, a ≠ b → Fin.natAdd n a ≠ Fin.natAdd n b := fun h e =>
      h (Fin.natAdd_injective _ _ e)
    exact bivector_commute (euclideanCliffordGenerator_mul_anticomm (hne hjk)) (euclideanCliffordGenerator_mul_anticomm (CliffordGens.castAdd_ne_natAdd _ _))
      (euclideanCliffordGenerator_mul_anticomm (CliffordGens.natAdd_ne_castAdd _ _)) (euclideanCliffordGenerator_mul_anticomm (hne' hjk))
  have h1 := ((Commute.one_left (𝔢 (Fin.castAdd n k) * 𝔢 (Fin.natAdd n k))).smul_left
    (Real.sqrt 2 / 2)).add_left (hb.smul_left (-(Real.sqrt 2 / 2)))
  exact ((Commute.one_right _).smul_right (Real.sqrt 2 / 2)).add_right
    (h1.smul_right (-(Real.sqrt 2 / 2)))

variable (n) in
/-- **`s_J = s₁ ⋯ sₙ`**, the spin element of the complex structure `J`. -/
def sJ : EuclideanCliffordAlgebra (n + n) := ((List.finRange n).map sPara).prod

theorem sJ_mem_spinGroup : sJ n ∈ spinGroup (euclideanQuadraticForm (n + n)) :=
  Submonoid.list_prod_mem _ fun x hx => by
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
    exact sPara_mem_spinGroup j

/-- `s_J = sₖ · ∏_{j ≠ k} sⱼ`. -/
private theorem sJ_eq (k : Fin n) : sJ n = sPara k * (((List.finRange n).erase k).map sPara).prod := by
  rw [sJ, ← List.prod_cons, ← List.map_cons]
  refine List.Perm.prod_eq' ((List.perm_cons_erase (List.mem_finRange k)).map _) ?_
  exact List.pairwise_map.2 ((List.nodup_finRange n).imp fun _ => sPara_commute _ _)

private theorem rest_mem_spinGroup (k : Fin n) :
    (((List.finRange n).erase k).map sPara).prod ∈ spinGroup (euclideanQuadraticForm (n + n)) :=
  Submonoid.list_prod_mem _ fun x hx => by
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
    exact sPara_mem_spinGroup j

private theorem rest_commute (k : Fin n) {a : Fin (n + n)} (ha : a = Fin.castAdd n k ∨ a = Fin.natAdd n k) :
    Commute (((List.finRange n).erase k).map sPara).prod (𝔢 a) := by
  refine Commute.list_prod_left _ _ fun x hx => ?_
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
  have hjk : j ≠ k := fun h => by
    subst h; exact (List.nodup_finRange n).not_mem_erase hj
  refine sPara_commute_gen j ?_ ?_ <;> rcases ha with rfl | rfl
  · exact fun e => hjk (Fin.castAdd_injective _ _ e).symm
  · exact CliffordGens.natAdd_ne_castAdd _ _
  · exact CliffordGens.castAdd_ne_natAdd _ _
  · exact fun e => hjk (Fin.natAdd_injective _ _ e).symm

private theorem sJ_conj_of (k : Fin n) {a : Fin (n + n)} (ha : a = Fin.castAdd n k ∨ a = Fin.natAdd n k) :
    sJ n * 𝔢 a * star (sJ n) = sPara k * 𝔢 a * star (sPara k) := by
  rw [sJ_eq k, star_mul]
  set r := (((List.finRange n).erase k).map sPara).prod
  have hr : r * star r = 1 := spinGroup.mul_star_self_of_mem (rest_mem_spinGroup k)
  calc sPara k * r * 𝔢 a * (star r * star (sPara k)) =
      sPara k * (r * 𝔢 a) * star r * star (sPara k) := by simp only [mul_assoc]
    _ = sPara k * (𝔢 a * r) * star r * star (sPara k) := by rw [(rest_commute k ha).eq]
    _ = sPara k * 𝔢 a * (r * star r) * star (sPara k) := by simp only [mul_assoc]
    _ = sPara k * 𝔢 a * star (sPara k) := by rw [hr, mul_one]

/-- **`s_J eⱼ s̄_J = −e_{n+j}`**, `J eⱼ = −e_{n+j}`. -/
theorem sJ_conj_castAdd (k : Fin n) :
    sJ n * 𝔢 (Fin.castAdd n k) * star (sJ n) = -𝔢 (Fin.natAdd n k) := by
  rw [sJ_conj_of k (Or.inl rfl), sPara_conj_castAdd]

/-- **`s_J e_{n+j} s̄_J = eⱼ`**, `J e_{n+j} = eⱼ`. -/
theorem sJ_conj_natAdd (k : Fin n) :
    sJ n * 𝔢 (Fin.natAdd n k) * star (sJ n) = 𝔢 (Fin.castAdd n k) := by
  rw [sJ_conj_of k (Or.inr rfl), sPara_conj_natAdd]

/-- **Conjugation by `s_J` is `𝒥`**: `𝒥[x] = s_J x s̄_J`. -/
theorem cliffordJ_eq_conj (x : EuclideanCliffordAlgebra (n + n)) :
    cliffordJ n x = sJ n * x * star (sJ n) := by
  have hs1 : star (sJ n) * sJ n = 1 := spinGroup.star_mul_self_of_mem sJ_mem_spinGroup
  have hs2 : sJ n * star (sJ n) = 1 := spinGroup.mul_star_self_of_mem sJ_mem_spinGroup
  have hgen : ∀ a : Fin (n + n), cliffordJ n (𝔢 a) = sJ n * 𝔢 a * star (sJ n) := fun a =>
    Fin.addCases (fun k => by rw [cliffordJ_generator_castAdd, sJ_conj_castAdd])
      (fun k => by rw [cliffordJ_generator_natAdd, sJ_conj_natAdd]) a
  induction x using CliffordAlgebra.induction with
  | algebraMap r => rw [AlgHom.commutes, ← Algebra.commutes, mul_assoc, hs2, mul_one]
  | ι v =>
    rw [ι_eq_sum_smul_generator, map_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_smul, mul_smul_comm, smul_mul_assoc]
    exact congrArg _ (hgen a)
  | mul a b ha hb =>
    rw [map_mul, ha, hb]
    calc sJ n * a * star (sJ n) * (sJ n * b * star (sJ n)) =
        sJ n * a * (star (sJ n) * sJ n) * b * star (sJ n) := by simp only [mul_assoc]
      _ = sJ n * (a * b) * star (sJ n) := by rw [hs1, mul_one]; simp only [mul_assoc]
  | add a b ha hb => rw [map_add, ha, hb, mul_add, add_mul]

/-- **`s` commutes with `s_J` iff `𝒥[s] = s`.** -/
theorem commute_sJ_iff (x : EuclideanCliffordAlgebra (n + n)) :
    x * sJ n = sJ n * x ↔ cliffordJ n x = x := by
  have hs2 : sJ n * star (sJ n) = 1 := spinGroup.mul_star_self_of_mem sJ_mem_spinGroup
  have hs1 : star (sJ n) * sJ n = 1 := spinGroup.star_mul_self_of_mem sJ_mem_spinGroup
  rw [cliffordJ_eq_conj]
  constructor
  · intro h; rw [← h, mul_assoc, hs2, mul_one]
  · intro h
    calc x * sJ n = sJ n * x * star (sJ n) * sJ n := by rw [h]
      _ = sJ n * x := by rw [mul_assoc, hs1, mul_one]

private theorem cliffordJ_star (x : EuclideanCliffordAlgebra (n + n)) :
    cliffordJ n (star x) = star (cliffordJ n x) := by
  rw [cliffordJ_eq_conj, cliffordJ_eq_conj, star_mul, star_mul, star_star, mul_assoc]

private theorem cliffordJ_mem_spinGroup {s : EuclideanCliffordAlgebra (n + n)}
    (hs : s ∈ spinGroup (euclideanQuadraticForm (n + n))) :
    cliffordJ n s ∈ spinGroup (euclideanQuadraticForm (n + n)) := by
  rw [cliffordJ_eq_conj]
  exact Submonoid.mul_mem _ (Submonoid.mul_mem _ sJ_mem_spinGroup hs)
    (spinGroup.star_mem sJ_mem_spinGroup)

variable (n) in
/-- **[BBDeSESS07, Definition 2.2]: `Spin_J(2n)`**, the spin elements commuting with `s_J`. -/
def spinJ : Set (EuclideanCliffordAlgebra (n + n)) :=
  {s | s ∈ spinGroup (euclideanQuadraticForm (n + n)) ∧ s * sJ n = sJ n * s}

private theorem mem_spinJ_iff_cliffordJ {s : EuclideanCliffordAlgebra (n + n)} :
    s ∈ spinJ n ↔ s ∈ spinGroup (euclideanQuadraticForm (n + n)) ∧ cliffordJ n s = s := by
  rw [spinJ, Set.mem_ofPred_eq, commute_sJ_iff]

/-! ## The elements of Proposition 2.3 -/

/-- `½(1 − eⱼeₖ)(1 − e_{n+j}e_{n+k})`. -/
def spinJGenOne (j k : Fin n) : EuclideanCliffordAlgebra (n + n) :=
  (1 / 2 : ℝ) • ((1 - 𝔢 (Fin.castAdd n j) * 𝔢 (Fin.castAdd n k)) *
    (1 - 𝔢 (Fin.natAdd n j) * 𝔢 (Fin.natAdd n k)))

/-- `½(1 − eⱼe_{n+k})(1 − eₖe_{n+j})`. -/
def spinJGenTwo (j k : Fin n) : EuclideanCliffordAlgebra (n + n) :=
  (1 / 2 : ℝ) • ((1 - 𝔢 (Fin.castAdd n j) * 𝔢 (Fin.natAdd n k)) *
    (1 - 𝔢 (Fin.castAdd n k) * 𝔢 (Fin.natAdd n j)))

private theorem rotor_mul_rotor_eq {a b c d : Fin (n + n)} (hab : a ≠ b) (hcd : c ≠ d) :
    (spinRotor hab (-(Real.pi / 2)) : EuclideanCliffordAlgebra (n + n)) * spinRotor hcd (-(Real.pi / 2)) =
      (1 / 2 : ℝ) • ((1 - 𝔢 a * 𝔢 b) * (1 - 𝔢 c * 𝔢 d)) := by
  rw [coe_spinRotor, coe_spinRotor, cos_sin_neg_pi_div_two.1, cos_sin_neg_pi_div_two.2]
  have hc : Real.sqrt 2 / 2 * (Real.sqrt 2 / 2) = 1 / 2 := by nlinarith [sqrt_two_div_two_sq]
  clear hab hcd
  generalize Real.sqrt 2 / 2 = t at hc ⊢
  simp only [add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  linear_combination (norm := module) hc • ((1 : EuclideanCliffordAlgebra (n + n)) - 𝔢 a * 𝔢 b -
    𝔢 c * 𝔢 d + 𝔢 a * 𝔢 b * (𝔢 c * 𝔢 d))

private theorem cast_ne_cast {j k : Fin n} (h : j ≠ k) : Fin.castAdd n j ≠ Fin.castAdd n k :=
  fun e => h (Fin.castAdd_injective _ _ e)

private theorem nat_ne_nat {j k : Fin n} (h : j ≠ k) : Fin.natAdd n j ≠ Fin.natAdd n k :=
  fun e => h (Fin.natAdd_injective _ _ e)

/-- **[BBDeSESS07, Proposition 2.3]**, the elements: `sⱼ`, `½(1 − eⱼeₖ)(1 − e_{n+j}e_{n+k})` and
`½(1 − eⱼe_{n+k})(1 − eₖe_{n+j})` (`j ≠ k`) belong to `Spin_J(2n)`. -/
theorem sPara_mem_spinJ (j : Fin n) : sPara j ∈ spinJ n := by
  rw [mem_spinJ_iff_cliffordJ]
  refine ⟨sPara_mem_spinGroup j, ?_⟩
  rw [sPara, map_add, map_smul, map_smul, map_one, map_mul, cliffordJ_generator_castAdd,
    cliffordJ_generator_natAdd, neg_mul, euclideanCliffordGenerator_mul_anticomm (CliffordGens.natAdd_ne_castAdd j j), neg_neg]

theorem spinJGenOne_mem_spinJ {j k : Fin n} (hjk : j ≠ k) : spinJGenOne j k ∈ spinJ n := by
  rw [mem_spinJ_iff_cliffordJ]
  refine ⟨?_, ?_⟩
  · rw [spinJGenOne, ← rotor_mul_rotor_eq (cast_ne_cast hjk) (nat_ne_nat hjk)]
    exact Submonoid.mul_mem _ (Subtype.prop _) (Subtype.prop _)
  · have hc : Commute (𝔢 (Fin.castAdd n j) * 𝔢 (Fin.castAdd n k)) (𝔢 (Fin.natAdd n j) * 𝔢 (Fin.natAdd n k)) :=
      bivector_commute (euclideanCliffordGenerator_mul_anticomm (CliffordGens.castAdd_ne_natAdd _ _))
        (euclideanCliffordGenerator_mul_anticomm (CliffordGens.castAdd_ne_natAdd _ _)) (euclideanCliffordGenerator_mul_anticomm (CliffordGens.castAdd_ne_natAdd _ _))
        (euclideanCliffordGenerator_mul_anticomm (CliffordGens.castAdd_ne_natAdd _ _))
    rw [spinJGenOne, map_smul, map_mul, map_sub, map_sub, map_one, map_mul, map_mul,
      cliffordJ_generator_castAdd, cliffordJ_generator_castAdd, cliffordJ_generator_natAdd, cliffordJ_generator_natAdd,
      neg_mul_neg]
    congr 1
    simp only [sub_mul, mul_sub, one_mul, mul_one, hc.eq]
    abel

theorem spinJGenTwo_mem_spinJ {j k : Fin n} (hjk : j ≠ k) : spinJGenTwo j k ∈ spinJ n := by
  rw [mem_spinJ_iff_cliffordJ]
  refine ⟨?_, ?_⟩
  · rw [spinJGenTwo, ← rotor_mul_rotor_eq (CliffordGens.castAdd_ne_natAdd j k) (CliffordGens.castAdd_ne_natAdd k j)]
    exact Submonoid.mul_mem _ (Subtype.prop _) (Subtype.prop _)
  · have hc : Commute (𝔢 (Fin.castAdd n j) * 𝔢 (Fin.natAdd n k)) (𝔢 (Fin.castAdd n k) * 𝔢 (Fin.natAdd n j)) :=
      bivector_commute (euclideanCliffordGenerator_mul_anticomm (cast_ne_cast hjk))
        (euclideanCliffordGenerator_mul_anticomm (CliffordGens.castAdd_ne_natAdd _ _)) (euclideanCliffordGenerator_mul_anticomm (CliffordGens.natAdd_ne_castAdd _ _))
        (euclideanCliffordGenerator_mul_anticomm (nat_ne_nat hjk.symm))
    have h1 : cliffordJ n (𝔢 (Fin.castAdd n j) * 𝔢 (Fin.natAdd n k)) =
        𝔢 (Fin.castAdd n k) * 𝔢 (Fin.natAdd n j) := by
      rw [map_mul, cliffordJ_generator_castAdd, cliffordJ_generator_natAdd, neg_mul,
        euclideanCliffordGenerator_mul_anticomm (CliffordGens.natAdd_ne_castAdd j k), neg_neg]
    have h2 : cliffordJ n (𝔢 (Fin.castAdd n k) * 𝔢 (Fin.natAdd n j)) =
        𝔢 (Fin.castAdd n j) * 𝔢 (Fin.natAdd n k) := by
      rw [map_mul, cliffordJ_generator_castAdd, cliffordJ_generator_natAdd, neg_mul,
        euclideanCliffordGenerator_mul_anticomm (CliffordGens.natAdd_ne_castAdd k j), neg_neg]
    rw [spinJGenTwo, map_smul, map_mul, map_sub, map_sub, map_one, h1, h2]
    congr 1
    simp only [sub_mul, mul_sub, one_mul, mul_one, hc.eq]
    abel

/-! ## `Spin_J(2n) = Ũ(n)` -/

private theorem oneTmul_injective :
    Function.Injective (oneTmul : EuclideanCliffordAlgebra (n + n) → 𝔸) :=
  Algebra.TensorProduct.includeRight_injective (A := ℂ) (B := EuclideanCliffordAlgebra (n + n))
    (algebraMap ℝ ℂ).injective

private theorem complexJ_oneTmul (x : EuclideanCliffordAlgebra (n + n)) :
    complexJ n (oneTmul x) = oneTmul (cliffordJ n x) := rfl

/-- **`ℂ_{2n} I = ℂ_n I`**: every `a I` is `x I` with `x ∈ ℂ_n`. -/
theorem exists_mem_cliffordN_mul_hermIdem (a : 𝔸) :
    ∃ x ∈ cliffordN n, a * (𝔈).hermIdem = x * (𝔈).hermIdem := by
  let P : 𝔸 → Prop := fun a => ∀ x ∈ cliffordN n, ∃ x' ∈ cliffordN n,
    a * (x * (𝔈).hermIdem) = x' * (𝔈).hermIdem
  have hadd : ∀ a b, P a → P b → P (a + b) := fun a b ha hb x hx => by
    obtain ⟨x₁, h₁, e₁⟩ := ha x hx
    obtain ⟨x₂, h₂, e₂⟩ := hb x hx
    exact ⟨x₁ + x₂, Subalgebra.add_mem _ h₁ h₂, by rw [add_mul, e₁, e₂, add_mul]⟩
  have hsmul : ∀ (c : ℂ) a, P a → P (c • a) := fun c a ha x hx => by
    obtain ⟨x₁, h₁, e₁⟩ := ha x hx
    exact ⟨c • x₁, Subalgebra.smul_mem _ h₁ c, by rw [smul_mul_assoc, e₁, smul_mul_assoc]⟩
  have hmul : ∀ a b, P a → P b → P (a * b) := fun a b ha hb x hx => by
    obtain ⟨x₁, h₁, e₁⟩ := hb x hx
    obtain ⟨x₂, h₂, e₂⟩ := ha x₁ h₁
    exact ⟨x₂, h₂, by rw [mul_assoc, e₁, e₂]⟩
  have hgen : ∀ i, P ((𝔈).G i) := fun i x hx => by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · exact ⟨_, Subalgebra.mul_mem _ ((𝔈).G_castAdd_mem_lowerAlg j) hx, (mul_assoc _ _ _).symm⟩
    · refine ⟨(-Complex.I) • (complexInvolute (n + n) x * (𝔈).G (Fin.castAdd n j)),
        Subalgebra.smul_mem _ (Subalgebra.mul_mem _ ((𝔈).map_mem_lowerAlg complexInvolute_G hx)
          ((𝔈).G_castAdd_mem_lowerAlg j)) _, ?_⟩
      rw [← mul_assoc, (𝔈).G_natAdd_mul_of_mem_lowerAlg complexInvolute_G j hx, mul_assoc,
        (𝔈).G_natAdd_mul_hermIdem, mul_smul_comm, smul_mul_assoc, mul_assoc]
  have hall : ∀ a, P a := by
    intro a
    induction a using TensorProduct.inductionOn with
    | tmul c b =>
      rw [show c ⊗ₜ b = c • oneTmul b by rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]]
      refine hsmul c _ ?_
      induction b using CliffordAlgebra.induction with
      | algebraMap r =>
        intro x hx
        refine ⟨(r : ℂ) • x, Subalgebra.smul_mem _ hx _, ?_⟩
        rw [show oneTmul (algebraMap ℝ (EuclideanCliffordAlgebra (n + n)) r) = algebraMap ℝ 𝔸 r from
          Algebra.TensorProduct.includeRight.commutes r, ← Algebra.smul_def,
          complexClifford_real_smul, smul_mul_assoc]
      | ι v =>
        rw [ι_eq_sum_smul_generator, oneTmul, TensorProduct.tmul_sum]
        refine Finset.sum_induction _ P (fun a b => hadd a b) (fun x hx => ⟨0, Subalgebra.zero_mem _,
          by simp⟩) fun i _ => ?_
        rw [TensorProduct.tmul_smul, complexClifford_real_smul]
        exact hsmul _ _ (hgen i)
      | mul a b ha hb =>
        rw [oneTmul, ← one_mul (1 : ℂ), ← Algebra.TensorProduct.tmul_mul_tmul]
        exact hmul _ _ ha hb
      | add a b ha hb =>
        rw [oneTmul, TensorProduct.tmul_add]
        exact hadd _ _ ha hb
    | add a b ha hb => exact hadd a b ha hb
  obtain ⟨x, hx, e⟩ := hall a 1 (Subalgebra.one_mem _)
  exact ⟨x, hx, by rw [← e, one_mul]⟩

/-- **`I x I ∈ ℂ I`** for `x ∈ ℂ_n`: `I e_A I = 0` for `A ≠ ∅`. -/
theorem exists_hermIdem_mul_mul_hermIdem {x : 𝔸} (hx : x ∈ cliffordN n) :
    ∃ c : ℂ, (𝔈).hermIdem * x * (𝔈).hermIdem = c • (𝔈).hermIdem := by
  rw [mem_cliffordN_iff] at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨s, hs, rfl⟩ := hy
    by_cases h0 : s = ∅
    · subst h0
      refine ⟨1, ?_⟩
      rw [euclideanCliffordMonomial_empty, ← Algebra.TensorProduct.one_def, mul_one,
        (𝔈).hermIdem_mul_hermIdem, one_smul]
    refine ⟨0, ?_⟩
    have hne : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr h0
    set k := s.min' hne
    have hk : k ∈ s := s.min'_mem hne
    have hlt : ∀ x ∈ s.erase k, k < x := fun x hx =>
      lt_of_le_of_ne (s.min'_le x (Finset.mem_of_mem_erase hx)) (Finset.ne_of_mem_erase hx).symm
    have hkn : (k : ℕ) < n := hs k hk
    set j : Fin n := ⟨k, hkn⟩
    have hkj : k = Fin.castAdd n j := Fin.ext rfl
    have hsplit : (1 : ℂ) ⊗ₜ euclideanCliffordMonomial (n + n) s =
        (𝔈).G (Fin.castAdd n j) * (1 : ℂ) ⊗ₜ euclideanCliffordMonomial (n + n) (s.erase k) := by
      conv_lhs => rw [← Finset.insert_erase hk]
      rw [euclideanCliffordMonomial_insert_of_lt hlt (Finset.notMem_erase k s), ← hkj]
      simp [complexEucGens, euclideanCliffordGenerator, Algebra.TensorProduct.tmul_mul_tmul]
    have hlist : (1 : ℂ) ⊗ₜ euclideanCliffordMonomial (n + n) (s.erase k) =
        (((s.erase k).sort (· ≤ ·)).map (𝔈).G).prod := by
      rw [euclideanCliffordMonomial, ← Algebra.TensorProduct.includeRight_apply, map_list_prod,
        List.map_map]
      rfl
    have hkill : (𝔈).witt j * ((1 : ℂ) ⊗ₜ euclideanCliffordMonomial (n + n) (s.erase k) *
        (𝔈).hermIdem) = 0 := by
      rw [hlist]
      refine (𝔈).witt_mul_list_prod_mul_eq_zero j (fun a ha => ?_) ((𝔈).witt_mul_hermIdem j)
      have ha' : a ∈ s.erase k := (Finset.mem_sort _).1 ha
      refine ⟨fun e => ?_, fun e => ?_⟩
      · exact absurd (hlt a ha') (by rw [e, hkj]; exact lt_irrefl _)
      · have := hs a (Finset.mem_of_mem_erase ha')
        rw [e] at this; simp at this
    rw [hsplit, ← mul_assoc, (𝔈).hermIdem_mul_G_castAdd, mul_assoc, mul_assoc, hkill, mul_zero,
      zero_smul]
  | zero => exact ⟨0, by simp⟩
  | add y z _ _ hy hz =>
    obtain ⟨c₁, h₁⟩ := hy
    obtain ⟨c₂, h₂⟩ := hz
    exact ⟨c₁ + c₂, by rw [mul_add, add_mul, h₁, h₂, add_smul]⟩
  | smul c y _ hy =>
    obtain ⟨c₁, h₁⟩ := hy
    exact ⟨c * c₁, by rw [mul_smul_comm, smul_mul_assoc, h₁, smul_smul]⟩

/-- A vector on which `𝒥` is `−i` lies in the span of the `𝔣ⱼ`, so kills `I`. -/
private theorem vecG_mul_hermIdem_of_complexJ {u : Fin (n + n) → ℂ}
    (h : complexJ n ((𝔈).vecG u) = (-Complex.I) • (𝔈).vecG u) :
    (𝔈).vecG u * (𝔈).hermIdem = 0 := by
  rw [(𝔈).vecG_eq_witt] at h ⊢
  set A := ∑ j, (u (Fin.castAdd n j) + Complex.I * u (Fin.natAdd n j)) • (𝔈).witt j
  set B := ∑ j, (-u (Fin.castAdd n j) + Complex.I * u (Fin.natAdd n j)) • (𝔈).wittDagger j
  have hA : complexJ n A = (-Complex.I) • A := by
    simp only [A, map_sum, map_smul, complexJ_witt, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => smul_comm _ _ _
  have hB : complexJ n B = Complex.I • B := by
    simp only [B, map_sum, map_smul, complexJ_wittDagger, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => smul_comm _ _ _
  rw [map_add, hA, hB] at h
  have h2 : (2 * Complex.I) • B = 0 := by linear_combination (norm := module) h
  have hB0 : B = 0 := (smul_eq_zero.mp h2).resolve_left (by simp [Complex.I_ne_zero])
  rw [hB0, add_zero, Finset.sum_mul]
  exact Finset.sum_eq_zero fun j _ => by rw [smul_mul_assoc, (𝔈).witt_mul_hermIdem, smul_zero]

private theorem complexJ_conj {s : EuclideanCliffordAlgebra (n + n)} (X : 𝔸) :
    complexJ n (oneTmul s * X * oneTmul (star s)) =
      oneTmul (cliffordJ n s) * complexJ n X * oneTmul (star (cliffordJ n s)) := by
  rw [map_mul, map_mul, complexJ_oneTmul, complexJ_oneTmul, cliffordJ_star]

theorem oneTmul_star_mul_oneTmul {s : EuclideanCliffordAlgebra (n + n)}
    (hs : s ∈ spinGroup (euclideanQuadraticForm (n + n))) : oneTmul (star s) * oneTmul s = (1 : 𝔸) := by
  rw [oneTmul_mul, spinGroup.star_mul_self_of_mem hs]; rfl

theorem oneTmul_mul_oneTmul_star {s : EuclideanCliffordAlgebra (n + n)}
    (hs : s ∈ spinGroup (euclideanQuadraticForm (n + n))) : oneTmul s * oneTmul (star s) = (1 : 𝔸) := by
  rw [oneTmul_mul, spinGroup.mul_star_self_of_mem hs]; rfl

private theorem oneTmul_neg (x : EuclideanCliffordAlgebra (n + n)) :
    oneTmul (-x) = (-1 : ℂ) • oneTmul x := by
  rw [show -x = (-1 : ℝ) • x from (neg_one_smul ℝ x).symm, oneTmul, TensorProduct.tmul_smul,
    complexClifford_real_smul]
  push_cast
  rfl

/-- For `s ∈ Spin(2n)` with `𝒥[s] = ±s` (in particular `s ∈ Spin_J(2n)`), every `𝔣ₖ` kills
`s̄ I`: `𝒥` is `−i` on `s 𝔣ₖ s̄`, the two signs cancelling. -/
theorem witt_mul_oneTmul_star_mul_hermIdem {s : EuclideanCliffordAlgebra (n + n)}
    (hs : s ∈ spinGroup (euclideanQuadraticForm (n + n)))
    (hJ : cliffordJ n s = s ∨ cliffordJ n s = -s) (k : Fin n) :
    (𝔈).witt k * (oneTmul (star s) * (𝔈).hermIdem) = 0 := by
  obtain ⟨u, hu⟩ := (mem_span_G_iff _).1
    (oneTmul_mul_vecG_mul_oneTmul_star_mem_span hs (CliffordGens.wittCoeff k))
  have hconj : oneTmul (cliffordJ n s) * (𝔈).witt k * oneTmul (star (cliffordJ n s)) =
      oneTmul s * (𝔈).witt k * oneTmul (star s) := by
    rcases hJ with h | h
    · rw [h]
    · rw [h, star_neg, oneTmul_neg, oneTmul_neg, smul_mul_assoc, smul_mul_assoc, mul_smul_comm,
        smul_smul]
      norm_num
  have hJu : complexJ n ((𝔈).vecG u) = (-Complex.I) • (𝔈).vecG u := by
    rw [← hu, complexJ_conj, show (𝔈).vecG (CliffordGens.wittCoeff k) = (𝔈).witt k from rfl,
      complexJ_witt, mul_smul_comm, smul_mul_assoc, hconj]
  have h0 := vecG_mul_hermIdem_of_complexJ hJu
  rw [← hu] at h0
  calc (𝔈).witt k * (oneTmul (star s) * (𝔈).hermIdem) =
      oneTmul (star s) * (oneTmul s * (𝔈).vecG (CliffordGens.wittCoeff k) * oneTmul (star s) *
        (𝔈).hermIdem) := by
        rw [show (𝔈).vecG (CliffordGens.wittCoeff k) = (𝔈).witt k from rfl]
        simp only [← mul_assoc, oneTmul_star_mul_oneTmul hs, one_mul]
    _ = 0 := by rw [h0, mul_zero]

/-- For `s ∈ Spin(2n)` with every `𝔣ₖ` killing `s̄ I`: `s̄ I = c I` with `c̄ c = 1`. Indeed `I`
fixes `s̄ I`, `s̄ I = x I` with `x ∈ ℂ_n`, `I x I ∈ ℂ I`, and `I = I s s̄ I = c̄ c I`. -/
theorem exists_star_mul_hermIdem_eq_smul {s : EuclideanCliffordAlgebra (n + n)}
    (hs : s ∈ spinGroup (euclideanQuadraticForm (n + n)))
    (hk : ∀ k, (𝔈).witt k * (oneTmul (star s) * (𝔈).hermIdem) = 0) :
    ∃ c : ℂ, oneTmul (star s) * (𝔈).hermIdem = c • (𝔈).hermIdem ∧ starRingEnd ℂ c * c = 1 := by
  set y := oneTmul (star s) * (𝔈).hermIdem
  have hIy : (𝔈).hermIdem * y = y := (𝔈).hermIdem_mul_of_forall_witt_mul hk
  obtain ⟨x, hx, hxy⟩ := exists_mem_cliffordN_mul_hermIdem (oneTmul (star s))
  obtain ⟨c, hc⟩ := exists_hermIdem_mul_mul_hermIdem hx
  have hyc : y = c • (𝔈).hermIdem := by
    rw [← hIy, show y = x * (𝔈).hermIdem from hxy, ← mul_assoc, hc]
  have hconj : (𝔈).hermIdem * oneTmul s = starRingEnd ℂ c • (𝔈).hermIdem := by
    have := congrArg (complexCliffordConj (n + n)) hyc
    rwa [complexCliffordConj_mul, complexCliffordConj_hermIdem, complexCliffordConj_oneTmul,
      star_star, complexCliffordConj_complex_smul, complexCliffordConj_hermIdem] at this
  refine ⟨c, hyc, ?_⟩
  have h1 : (𝔈).hermIdem = (starRingEnd ℂ c * c) • (𝔈).hermIdem := by
    calc (𝔈).hermIdem = (𝔈).hermIdem * (oneTmul s * oneTmul (star s)) * (𝔈).hermIdem := by
          rw [oneTmul_mul_oneTmul_star hs, mul_one, (𝔈).hermIdem_mul_hermIdem]
      _ = ((𝔈).hermIdem * oneTmul s) * y := by simp only [y, mul_assoc]
      _ = (starRingEnd ℂ c * c) • (𝔈).hermIdem := by
          rw [hconj, hyc, smul_mul_smul_comm, (𝔈).hermIdem_mul_hermIdem]
  have h2 : (starRingEnd ℂ c * c - 1) • (𝔈).hermIdem = 0 := by
    rw [sub_smul, ← h1, one_smul, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_right hermIdem_ne_zero)

/-- **`𝒥[s] ≠ −s`** for `s ∈ Spin(2n)`: else `s̄ I = c I` with `c ≠ 0`, and `𝒥` fixes `I` while
turning `s̄ I` into `−s̄ I`. -/
theorem cliffordJ_ne_neg {s : EuclideanCliffordAlgebra (n + n)}
    (hs : s ∈ spinGroup (euclideanQuadraticForm (n + n))) : cliffordJ n s ≠ -s := by
  intro hJ
  obtain ⟨c, hc, hcc⟩ := exists_star_mul_hermIdem_eq_smul hs
    (witt_mul_oneTmul_star_mul_hermIdem hs (Or.inr hJ))
  have h := congrArg (complexJ n) hc
  rw [map_mul, complexJ_oneTmul, cliffordJ_star, hJ, star_neg, map_smul, complexJ_hermIdem,
    oneTmul_neg, smul_mul_assoc, hc, smul_smul] at h
  have h2 : (2 * c) • (𝔈).hermIdem = 0 := by
    rw [show 2 * c = c - (-1 * c) by ring, sub_smul, h, sub_self]
  rcases smul_eq_zero.mp h2 with h3 | h3
  · have : c = 0 := by simpa using h3
    rw [this, mul_zero] at hcc
    exact zero_ne_one hcc
  · exact hermIdem_ne_zero h3

/-- **[BBDeSESS07, Proposition 2.4]: `Spin_J(2n) = Ũ(n)`**, the `s ∈ Spin(2n)` with
`s̄ I = e^{−iθ} I` for some `θ > 0`. -/
theorem mem_spinJ_iff {s : EuclideanCliffordAlgebra (n + n)} :
    s ∈ spinJ n ↔ s ∈ spinGroup (euclideanQuadraticForm (n + n)) ∧ ∃ θ : ℝ, 0 < θ ∧
      oneTmul (star s) * (𝔈).hermIdem = Complex.exp (-(θ * Complex.I)) • (𝔈).hermIdem := by
  rw [mem_spinJ_iff_cliffordJ]
  constructor
  · rintro ⟨hs, hJ⟩
    refine ⟨hs, ?_⟩
    obtain ⟨c, hyc, hnorm⟩ := exists_star_mul_hermIdem_eq_smul hs
      (witt_mul_oneTmul_star_mul_hermIdem hs (Or.inl hJ))
    have hc1 : ‖c‖ = 1 := by
      have : (Complex.normSq c : ℂ) = 1 := by rw [Complex.normSq_eq_conj_mul_self, hnorm]
      have h' : Complex.normSq c = 1 := by exact_mod_cast this
      rw [← Real.sqrt_one, ← h', Complex.norm_def]
    refine ⟨2 * Real.pi - Complex.arg c, by linarith [Complex.arg_le_pi c, Real.pi_pos], ?_⟩
    rw [hyc]
    congr 1
    have h := Complex.norm_mul_exp_arg_mul_I c
    rw [hc1, Complex.ofReal_one, one_mul] at h
    rw [show -(((2 * Real.pi - Complex.arg c : ℝ) : ℂ) * Complex.I) =
        (Complex.arg c : ℂ) * Complex.I - 2 * Real.pi * Complex.I by push_cast; ring,
      Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one, h]
  · rintro ⟨hs, θ, hθ, h⟩
    refine ⟨hs, ?_⟩
    have hU : s ∈ unitarySpin n := ⟨hs, θ, hθ.le, h⟩
    set s' := cliffordJ n s
    have hs' : s' ∈ spinGroup (euclideanQuadraticForm (n + n)) := cliffordJ_mem_spinGroup hs
    -- `s` and `𝒥[s]` conjugate the `𝔣ₖ`, `𝔣ₖ†` alike
    have hf : ∀ k, oneTmul s' * (𝔈).witt k * oneTmul (star s') =
        oneTmul s * (𝔈).witt k * oneTmul (star s) := fun k => by
      obtain ⟨a, ha⟩ := exists_conj_hvec_eq hU (Pi.single k 1)
      have hv : (𝔈).hvec (Pi.single k 1) = (𝔈).witt k := by
        simp [CliffordGens.hvec, Pi.single_apply]
      rw [hv] at ha
      have hJ := complexJ_conj (s := s) ((𝔈).witt k)
      rw [ha, complexJ_witt, map_sum] at hJ
      simp only [map_smul, complexJ_witt] at hJ
      have : (-Complex.I) • (oneTmul s' * (𝔈).witt k * oneTmul (star s')) =
          (-Complex.I) • (oneTmul s * (𝔈).witt k * oneTmul (star s)) := by
        calc _ = oneTmul (cliffordJ n s) * ((-Complex.I) • (𝔈).witt k) * oneTmul (star (cliffordJ n s)) := by
              rw [mul_smul_comm, smul_mul_assoc]
          _ = ∑ x, a x • (-Complex.I) • (𝔈).witt x := hJ.symm
          _ = (-Complex.I) • (oneTmul s * (𝔈).witt k * oneTmul (star s)) := by
              rw [ha, Finset.smul_sum]
              exact Finset.sum_congr rfl fun j _ => smul_comm _ _ _
      exact smul_right_injective _ (by simp [Complex.I_ne_zero]) this
    have hfd : ∀ k, oneTmul s' * (𝔈).wittDagger k * oneTmul (star s') =
        oneTmul s * (𝔈).wittDagger k * oneTmul (star s) := fun k => by
      obtain ⟨a, ha⟩ := exists_conj_hvecDagger_eq hU (Pi.single k 1)
      have hv : (𝔈).hvecDagger (Pi.single k 1) = (𝔈).wittDagger k := by
        simp [CliffordGens.hvecDagger, Pi.single_apply]
      rw [hv] at ha
      have hJ := complexJ_conj (s := s) ((𝔈).wittDagger k)
      rw [ha, complexJ_wittDagger, map_sum] at hJ
      simp only [map_smul, complexJ_wittDagger] at hJ
      have : Complex.I • (oneTmul s' * (𝔈).wittDagger k * oneTmul (star s')) =
          Complex.I • (oneTmul s * (𝔈).wittDagger k * oneTmul (star s)) := by
        calc _ = oneTmul (cliffordJ n s) * (Complex.I • (𝔈).wittDagger k) * oneTmul (star (cliffordJ n s)) := by
              rw [mul_smul_comm, smul_mul_assoc]
          _ = ∑ x, a x • Complex.I • (𝔈).wittDagger x := hJ.symm
          _ = Complex.I • (oneTmul s * (𝔈).wittDagger k * oneTmul (star s)) := by
              rw [ha, Finset.smul_sum]
              exact Finset.sum_congr rfl fun j _ => smul_comm _ _ _
      exact smul_right_injective _ Complex.I_ne_zero this
    have hG : ∀ a, oneTmul s' * (𝔈).G a * oneTmul (star s') =
        oneTmul s * (𝔈).G a * oneTmul (star s) :=
      fun a => Fin.addCases (fun k => by
          rw [(𝔈).G_castAdd_eq, mul_sub, sub_mul, mul_sub, sub_mul, hf, hfd])
        (fun k => by
          rw [(𝔈).G_natAdd_eq, mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_mul_assoc,
            mul_add, add_mul, mul_add, add_mul, hf, hfd]) a
    -- `w = s̄ 𝒥[s]` is central
    set w := star s * s'
    have e1 : oneTmul (star s) * oneTmul s = (1 : 𝔸) := oneTmul_star_mul_oneTmul hs
    have e2 : oneTmul (star s') * oneTmul s' = (1 : 𝔸) := oneTmul_star_mul_oneTmul hs'
    have hw : ∀ a : Fin (n + n), w * 𝔢 a = 𝔢 a * w := fun a => by
      have key : oneTmul (star s) * oneTmul s' * (𝔈).G a =
          (𝔈).G a * (oneTmul (star s) * oneTmul s') := by
        calc oneTmul (star s) * oneTmul s' * (𝔈).G a =
            oneTmul (star s) * (oneTmul s' * (𝔈).G a * oneTmul (star s')) * oneTmul s' := by
              simp only [mul_assoc, e2, mul_one]
          _ = oneTmul (star s) * (oneTmul s * (𝔈).G a * oneTmul (star s)) * oneTmul s' := by
              rw [hG]
          _ = (𝔈).G a * (oneTmul (star s) * oneTmul s') := by
              simp only [← mul_assoc, e1, one_mul]
      apply oneTmul_injective
      show oneTmul (star s * s' * 𝔢 a) = oneTmul (𝔢 a * (star s * s'))
      rw [← oneTmul_mul, ← oneTmul_mul, ← oneTmul_mul, ← oneTmul_mul]
      exact key
    have hcen : w ∈ Subalgebra.center ℝ (EuclideanCliffordAlgebra (n + n)) :=
      mem_center_of_forall_commute_gen fun a => (hw a).symm
    rw [center_eq_bot_of_even ⟨n, rfl⟩, Algebra.mem_bot] at hcen
    obtain ⟨r, hr⟩ := hcen
    have hs's : s' = s * algebraMap ℝ (EuclideanCliffordAlgebra (n + n)) r := by
      calc s' = s * w := by
            simp only [w, ← mul_assoc, spinGroup.mul_star_self_of_mem hs, one_mul]
        _ = s * algebraMap ℝ (EuclideanCliffordAlgebra (n + n)) r := by rw [hr]
    -- the sign
    have hstar : oneTmul (star s') = (r : ℂ) • oneTmul (star s) := by
      rw [hs's, star_mul, CliffordAlgebra.star_algebraMap, ← oneTmul_mul,
        show oneTmul (algebraMap ℝ (EuclideanCliffordAlgebra (n + n)) r) = algebraMap ℝ 𝔸 r from
          Algebra.TensorProduct.includeRight.commutes r, ← Algebra.smul_def, complexClifford_real_smul]
    have hI := congrArg (complexJ n) h
    rw [map_mul, complexJ_hermIdem, complexJ_oneTmul, cliffordJ_star, map_smul,
      complexJ_hermIdem, show cliffordJ n s = s' from rfl, hstar, smul_mul_assoc, h, smul_smul]
      at hI
    have hr1 : (r : ℂ) = 1 := by
      have h3 : ((r : ℂ) * Complex.exp (-(θ * Complex.I)) - Complex.exp (-(θ * Complex.I))) •
          (𝔈).hermIdem = 0 := by rw [sub_smul, hI, sub_self]
      have h4 := (smul_eq_zero.mp h3).resolve_right hermIdem_ne_zero
      have h5 : ((r : ℂ) - 1) * Complex.exp (-(θ * Complex.I)) = 0 := by linear_combination h4
      exact sub_eq_zero.mp ((mul_eq_zero.mp h5).resolve_right (Complex.exp_ne_zero _))
    have : r = 1 := by exact_mod_cast hr1
    show s' = s
    rw [hs's, this, map_one, mul_one]
