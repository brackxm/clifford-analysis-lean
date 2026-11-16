/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Spherical.CliffordHermiteTransform

/-!
# The expansions (6) and (10) of the Clifford–Hermite transform

[BDeSS03, (6)] claims that "under very general conditions" the localized signal expands as
`V^σ(x − p) L(x) = ∑_j L_j^σ(p) K̄_j^σ(x − p)`, and [BDeSS03, (10)] (displayed already in §6)
that the signal is recovered as `L(x) = ∑_j ∑_{p ∈ P} L_j^σ(p) Q_j^σ(x − p)` with the pattern
functions `Q_j^σ = K̄_j^σ/W^σ`.  Both are false in dimension `m ≥ 2`: the `K_j^σ` are radial or a
radial function times `x`, so their closed span only holds signals that are radial about `p`.

## Main results

* `cliffordHermiteCoeff_eq_zero_of_odd_order`, `cliffordHermiteCoeff_eq_zero_of_even_order` — the
  coefficients of odd order vanish for a signal even about `p`, those of even order for a signal
  odd under a coordinate reflection about `p`;
* `not_forall_cliffordHermiteLocalizedExpansion_printed` — **(6) is false** for every `σ > 0`, `m ≥ 2`, already
  for Schwartz signals: `L(x) = x₁x₂ e^{−|x|²/2}` has every `L_j^σ(0) = 0`, but `V^σ L ≠ 0`;
* `not_forall_cliffordHermitePatternExpansion_printed` — **(10) is false** for every lattice `Tℤᵐ`:
  `L(x) = sin(2πx₁/T) sin(2πx₂/T)` has every `L_j^σ(p) = 0`, `p ∈ Tℤᵐ`;
* `hasSum_cliffordHermiteCoeff_mul_pattern` — the corrected (10): wherever the expansion (6) holds at
  every `p ∈ P` and `W^σ(x − p) = W^σ(x)` (a lattice, `cliffordHermiteWeight_sub_lattice`), (10)
  holds — the paper's "combining (5) and (6)".

The corrected (6) — the coefficients of any `L²`-convergent expansion are the `L_j^σ(p)`, and for a
signal radial about `p` the expansion converges in `L²` — is
`CliffordAnalysis/Spherical/CliffordHermiteTransformL2.lean`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real

namespace CliffordAnalysis

open ClassicalAnalysis

variable {m : ℕ}

local notation "ιₘ" => CliffordAlgebra.ι (euclideanQuadraticForm m)

/-! ## Symmetries -/

/-- The reflection `y ↦ y − 2yᵢ eᵢ` in the `i`th coordinate hyperplane. -/
def coordReflection (i : Fin m) : EuclideanPoint m ≃ᵐ EuclideanPoint m :=
  MeasurableEquiv.piCongrRight fun j => if j = i then MeasurableEquiv.neg ℝ else MeasurableEquiv.refl ℝ

/-- The coordinates of a reflected point. -/
theorem coordReflection_apply (i : Fin m) (y : EuclideanPoint m) (j : Fin m) :
    coordReflection i y j = if j = i then -y j else y j := by
  unfold coordReflection
  by_cases h : j = i <;> simp [h, MeasurableEquiv.piCongrRight]

/-- Coordinate reflections preserve Lebesgue measure. -/
theorem measurePreserving_coordReflection (i : Fin m) : MeasurePreserving (coordReflection i) :=
  measurePreserving_pi (fun _ : Fin m => (volume : Measure ℝ)) (fun _ => volume)
    (f := fun j => ⇑(if j = i then MeasurableEquiv.neg ℝ else MeasurableEquiv.refl ℝ)) fun j => by
      by_cases h : j = i
      · simp only [h, ite_true]; exact Measure.measurePreserving_neg _
      · simp only [h, ite_false]; exact MeasurePreserving.id _

/-- Coordinate reflections preserve `|y|²`. -/
theorem euclideanNormSq_coordReflection (i : Fin m) (y : EuclideanPoint m) :
    euclideanNormSq (coordReflection i y) = euclideanNormSq y := by
  simp only [euclideanNormSq, coordReflection_apply]
  exact Finset.sum_congr rfl fun j _ => by split_ifs <;> ring

/-- Coordinate reflections are linear. -/
theorem coordReflection_smul (i : Fin m) (c : ℝ) (y : EuclideanPoint m) :
    coordReflection i (c • y) = c • coordReflection i y := by
  funext j
  simp only [coordReflection_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring

/-- A Clifford-valued function that a measure-preserving equivalence turns into its negative has
integral zero. -/
theorem cliffordIntegral_eq_zero_of_comp_eq_neg (e : EuclideanPoint m ≃ᵐ EuclideanPoint m)
    (he : MeasurePreserving e) {G : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hG : ∀ y, G (e y) = -G y) : cliffordIntegral G = 0 := by
  have h1 := he.integral_comp' (fun y => euclideanCliffordCoordinateEquiv m (G y))
  have h2 : (fun y => euclideanCliffordCoordinateEquiv m (G (e y))) =
      fun y => -euclideanCliffordCoordinateEquiv m (G y) := funext fun y => by rw [hG, map_neg]
  rw [h2, integral_neg] at h1
  rw [cliffordIntegral, neg_eq_self.1 h1, map_zero]

/-- The coefficients centred at `p`: `L_n^σ(p) = 2^{m/2}/(σᵐ γ_n) ∫ L(p + y) H_n(√2 y/σ) V^σ(y)² dy`. -/
theorem cliffordHermiteCoeff_eq_centred (σ : ℝ) (L : EuclideanPoint m → ℝ) (n : ℕ)
    (p : EuclideanPoint m) :
    cliffordHermiteCoeff σ L n p =
      (2 ^ ((m : ℝ) / 2) / (σ ^ m * cliffordHermiteTransformConst m n 0)) •
        cliffordIntegral fun y =>
          (L (p + y) * cliffordHermiteWindow σ y ^ 2) • cliffordHermiteRadial m 0 n ((√2 / σ) • y) := by
  rw [cliffordHermiteCoeff]
  conv_rhs => rw [← cliffordIntegral_comp_sub _ p]
  simp only [add_sub_cancel]

/-- **Odd orders vanish for a signal even about `p`**: if `L(p − y) = L(p + y)`, then
`L_n^σ(p) = 0` for odd `n`. -/
theorem cliffordHermiteCoeff_eq_zero_of_odd_order {L : EuclideanPoint m → ℝ} {p : EuclideanPoint m}
    (hL : ∀ y, L (p + -y) = L (p + y)) (σ : ℝ) {n : ℕ} (hn : Odd n) :
    cliffordHermiteCoeff σ L n p = 0 := by
  rw [cliffordHermiteCoeff_eq_centred,
    cliffordIntegral_eq_zero_of_comp_eq_neg (MeasurableEquiv.neg _) (Measure.measurePreserving_neg _),
    smul_zero]
  intro y
  change (L (p + -y) * cliffordHermiteWindow σ (-y) ^ 2) • cliffordHermiteRadial m 0 n ((√2 / σ) • -y) = _
  rw [hL, cliffordHermiteWindow_neg, smul_neg, cliffordHermiteRadial_neg, hn.neg_one_pow, neg_one_smul,
    smul_neg]

/-- **Even orders vanish for a signal odd under a reflection about `p`**: if
`L(p + Rᵢ y) = −L(p + y)`, `Rᵢ` the reflection in the `i`th coordinate hyperplane, then
`L_n^σ(p) = 0` for even `n`. -/
theorem cliffordHermiteCoeff_eq_zero_of_even_order {L : EuclideanPoint m → ℝ} {p : EuclideanPoint m}
    (i : Fin m) (hL : ∀ y, L (p + coordReflection i y) = -L (p + y)) (σ : ℝ) {n : ℕ} (hn : Even n) :
    cliffordHermiteCoeff σ L n p = 0 := by
  rw [cliffordHermiteCoeff_eq_centred,
    cliffordIntegral_eq_zero_of_comp_eq_neg (coordReflection i) (measurePreserving_coordReflection i),
    smul_zero]
  intro y
  rw [hL, cliffordHermiteWindow, euclideanNormSq_coordReflection, ← cliffordHermiteWindow,
    ← coordReflection_smul, cliffordHermiteRadial_eq_of_even hn 0 (euclideanNormSq_coordReflection i _),
    neg_mul, neg_smul]

/-- **All coefficients vanish** for a signal even about `p` and odd under a reflection about `p`. -/
theorem cliffordHermiteCoeff_eq_zero_of_symm {L : EuclideanPoint m → ℝ} {p : EuclideanPoint m}
    (i : Fin m) (hL : ∀ y, L (p + -y) = L (p + y)) (hR : ∀ y, L (p + coordReflection i y) = -L (p + y))
    (σ : ℝ) (n : ℕ) : cliffordHermiteCoeff σ L n p = 0 := by
  rcases Nat.even_or_odd n with hn | hn
  · exact cliffordHermiteCoeff_eq_zero_of_even_order i hR σ hn
  · exact cliffordHermiteCoeff_eq_zero_of_odd_order hL σ hn

/-! ## The printed (6) is false -/

/-- The witness `L(x) = xᵢ xⱼ e^{−|x|²/2}`, `i ≠ j`. -/
def cliffordHermiteWitness (i j : Fin m) (x : EuclideanPoint m) : ℝ :=
  x i * x j * gaussian x

/-- The witness is a Schwartz function. -/
theorem exists_schwartz_cliffordHermiteWitness (i j : Fin m) :
    ∃ f : SchwartzMap (EuclideanSpace ℝ (Fin m)) ℝ,
      ∀ x, cliffordHermiteWitness i j x = f ((euclideanSpaceEquiv m).symm x) := by
  have hg : Function.HasTemperateGrowth fun y : EuclideanSpace ℝ (Fin m) => y i * y j :=
    ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).hasTemperateGrowth).mul
      (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).hasTemperateGrowth
  refine ⟨SchwartzMap.smulLeftCLM ℝ (fun y : EuclideanSpace ℝ (Fin m) => y i * y j)
    (gaussianSchwartz (EuclideanSpace ℝ (Fin m))), fun x => ?_⟩
  rw [SchwartzMap.smulLeftCLM_apply_apply hg, gaussianSchwartz_apply, norm_euclideanSpaceEquiv_symm,
    sq_euclideanNorm, cliffordHermiteWitness, gaussian, smul_eq_mul]
  rfl

/-- The witness is even. -/
theorem cliffordHermiteWitness_neg (i j : Fin m) (y : EuclideanPoint m) :
    cliffordHermiteWitness i j (-y) = cliffordHermiteWitness i j y := by
  simp only [cliffordHermiteWitness, Pi.neg_apply, gaussian, euclideanNormSq_neg]
  ring

/-- The witness is odd under the reflection in the `i`th coordinate hyperplane. -/
theorem cliffordHermiteWitness_coordReflection {i j : Fin m} (hij : i ≠ j) (y : EuclideanPoint m) :
    cliffordHermiteWitness i j (coordReflection i y) = -cliffordHermiteWitness i j y := by
  simp only [cliffordHermiteWitness, coordReflection_apply, gaussian, euclideanNormSq_coordReflection,
    ite_true, Ne.symm hij, ite_false]
  ring

/-- `|c|₀ = c`: the scalar coordinate of `c · 1`. -/
theorem eq_zero_of_coords_smul_one_eq_zero {c : ℝ}
    (h : euclideanCliffordCoordinateEquiv m (c • (1 : EuclideanCliffordAlgebra m)) = 0) : c = 0 := by
  have h' := congrArg (cliffordScalarCoord m) ((euclideanCliffordCoordinateEquiv m).injective
    (h.trans (map_zero _).symm))
  rwa [map_smul, cliffordScalarCoord_one, smul_eq_mul, mul_one, map_zero] at h'

/-- **The expansion (6) of the localized signal is false** ([BDeSS03, §6, (6)]), in every
dimension `m ≥ 2` and for every `σ > 0`, already for Schwartz signals and with the series read as
`tsum` in the coordinates of `ℝ_{0,m}` (weaker than convergence in any sense): at `p = 0` the
signal `x₁x₂ e^{−|x|²/2}` has all its coefficients zero. -/
theorem not_forall_cliffordHermiteLocalizedExpansion_printed (hm : 2 ≤ m) (σ : ℝ) :
    ¬ ∀ L : EuclideanPoint m → ℝ,
      (∃ f : SchwartzMap (EuclideanSpace ℝ (Fin m)) ℝ, ∀ x, L x = f ((euclideanSpaceEquiv m).symm x)) →
      ∀ p x : EuclideanPoint m,
        euclideanCliffordCoordinateEquiv m
            ((cliffordHermiteWindow σ (x - p) * L x) • (1 : EuclideanCliffordAlgebra m)) =
          ∑' j, euclideanCliffordCoordinateEquiv m
            (cliffordHermiteCoeff σ L j p * cliffordConj (cliffordHermiteTransformFunction σ j (x - p))) := by
  intro h
  set i : Fin m := ⟨0, by omega⟩
  set j : Fin m := ⟨1, by omega⟩
  have hij : i ≠ j := by simp [i, j, Fin.ext_iff]
  set x : EuclideanPoint m := fun k => if k = i ∨ k = j then 1 else 0
  have h0 := h (cliffordHermiteWitness i j) (exists_schwartz_cliffordHermiteWitness i j) 0 x
  simp only [cliffordHermiteCoeff_eq_zero_of_symm i (p := 0) (L := cliffordHermiteWitness i j)
    (fun y => by simp [cliffordHermiteWitness_neg]) (fun y => by simp [cliffordHermiteWitness_coordReflection hij]),
    zero_mul, map_zero, tsum_zero] at h0
  have hc := eq_zero_of_coords_smul_one_eq_zero h0
  rw [sub_zero] at hc
  have hx : cliffordHermiteWitness i j x ≠ 0 := by
    have h1 : x i = 1 ∧ x j = 1 := by simp [x]
    rw [cliffordHermiteWitness, h1.1, h1.2, one_mul, one_mul]
    exact (gaussian_pos x).ne'
  exact hx ((mul_eq_zero.1 hc).resolve_left (cliffordHermiteWindow_pos σ x).ne')

/-! ## The pattern functions and the printed (10) -/

/-- **The pattern functions** `Q_j^σ(x) = K̄_j^σ(x)/W^σ(x) = H̄_j(√2 x/σ) V^σ(x)/W^σ(x)` of
[BDeSS03, §6]. -/
def cliffordHermitePattern (σ : ℝ) (P : Set (EuclideanPoint m)) (n : ℕ) (x : EuclideanPoint m) :
    EuclideanCliffordAlgebra m :=
  (cliffordHermiteWeight σ P x)⁻¹ • cliffordConj (cliffordHermiteTransformFunction σ n x)

/-- **[BDeSS03, §6]**, the second form of the pattern functions:
`Q_j^σ(x) = H̄_j(√2 x/σ) V^σ(x)/W^σ(x)`. -/
theorem cliffordHermitePattern_eq (σ : ℝ) (P : Set (EuclideanPoint m)) (n : ℕ) (x : EuclideanPoint m) :
    cliffordHermitePattern σ P n x =
      (cliffordHermiteWindow σ x / cliffordHermiteWeight σ P x) •
        cliffordConj (cliffordHermiteRadial m 0 n ((√2 / σ) • x)) := by
  rw [cliffordHermitePattern, cliffordHermiteTransformFunction, map_smul, smul_smul]
  congr 1
  ring

/-- The lattice `Tℤᵐ`, the sampling grid of [BDeSS03, §§2–4]. -/
def cliffordHermiteLattice (T : ℝ) : Set (EuclideanPoint m) :=
  Set.range fun k : Fin m → ℤ => fun i => T * k i

/-- `sin(2π xᵢ/T)` is `Tℤᵐ`-periodic. -/
theorem sin_lattice_add {T : ℝ} (hT : T ≠ 0) {p : EuclideanPoint m} (hp : p ∈ cliffordHermiteLattice T)
    (y : EuclideanPoint m) (i : Fin m) :
    Real.sin (2 * π * (p + y) i / T) = Real.sin (2 * π * y i / T) := by
  obtain ⟨k, rfl⟩ := hp
  rw [Pi.add_apply, show 2 * π * (T * (k i : ℝ) + y i) / T = 2 * π * y i / T + k i * (2 * π) by
    field_simp; ring, Real.sin_add_int_mul_two_pi]

/-- The witness `L(x) = sin(2πxᵢ/T) sin(2πxⱼ/T)`. -/
def cliffordHermiteLatticeWitness (T : ℝ) (i j : Fin m) (x : EuclideanPoint m) : ℝ :=
  Real.sin (2 * π * x i / T) * Real.sin (2 * π * x j / T)

/-- **The reconstruction (10) is false** ([BDeSS03, §6, and (10) in §8]) on every lattice
`P = Tℤᵐ`, `T > 0`, in every dimension `m ≥ 2` and for every `σ`, with the double series read as
iterated `tsum`s in the coordinates of `ℝ_{0,m}`: the bounded smooth signal
`sin(2πx₁/T) sin(2πx₂/T)` has every coefficient `L_j^σ(p)`, `p ∈ Tℤᵐ`, zero. -/
theorem not_forall_cliffordHermitePatternExpansion_printed (hm : 2 ≤ m) {T : ℝ} (hT : 0 < T) (σ : ℝ) :
    ¬ ∀ L : EuclideanPoint m → ℝ, ∀ x : EuclideanPoint m,
      euclideanCliffordCoordinateEquiv m (L x • (1 : EuclideanCliffordAlgebra m)) =
        ∑' j, ∑' p : cliffordHermiteLattice (m := m) T, euclideanCliffordCoordinateEquiv m
          (cliffordHermiteCoeff σ L j p *
            cliffordHermitePattern σ (cliffordHermiteLattice T) j (x - (p : EuclideanPoint m))) := by
  intro h
  set i : Fin m := ⟨0, by omega⟩
  set j : Fin m := ⟨1, by omega⟩
  have hij : i ≠ j := by simp [i, j, Fin.ext_iff]
  set x : EuclideanPoint m := fun k => if k = i ∨ k = j then T / 4 else 0
  have hz : ∀ (n : ℕ) (p : cliffordHermiteLattice (m := m) T),
      cliffordHermiteCoeff σ (cliffordHermiteLatticeWitness T i j) n p = 0 := by
    intro n p
    refine cliffordHermiteCoeff_eq_zero_of_symm i (fun y => ?_) (fun y => ?_) σ n
    · simp only [cliffordHermiteLatticeWitness, sin_lattice_add hT.ne' p.2, Pi.neg_apply, mul_neg,
        neg_div, Real.sin_neg, neg_mul, neg_neg]
    · simp only [cliffordHermiteLatticeWitness, sin_lattice_add hT.ne' p.2, coordReflection_apply,
        ite_true, Ne.symm hij, ite_false, mul_neg, neg_div, Real.sin_neg, neg_mul]
  have h0 := h (cliffordHermiteLatticeWitness T i j) x
  simp only [hz, zero_mul, map_zero, tsum_zero] at h0
  have hc := eq_zero_of_coords_smul_one_eq_zero h0
  have h1 : x i = T / 4 ∧ x j = T / 4 := by simp [x]
  rw [cliffordHermiteLatticeWitness, h1.1, h1.2,
    show 2 * π * (T / 4) / T = π / 2 by field_simp; ring, Real.sin_pi_div_two, mul_one] at hc
  exact one_ne_zero hc

/-! ## The corrected (10) -/

/-- The weight of a lattice is periodic: `W^σ(x − p) = W^σ(x)` for `p ∈ Tℤᵐ`. -/
theorem cliffordHermiteWeight_sub_lattice (σ T : ℝ) {p : EuclideanPoint m}
    (hp : p ∈ cliffordHermiteLattice T) (x : EuclideanPoint m) :
    cliffordHermiteWeight σ (cliffordHermiteLattice T) (x - p) =
      cliffordHermiteWeight σ (cliffordHermiteLattice T) x := by
  obtain ⟨k, rfl⟩ := hp
  let e : cliffordHermiteLattice (m := m) T ≃ cliffordHermiteLattice (m := m) T :=
    { toFun := fun q => ⟨q.1 + fun i => T * k i, by
        obtain ⟨l, hl⟩ := q.2
        exact ⟨l + k, by rw [← hl]; funext i; simp [mul_add]⟩⟩
      invFun := fun q => ⟨q.1 - fun i => T * k i, by
        obtain ⟨l, hl⟩ := q.2
        exact ⟨l - k, by rw [← hl]; funext i; simp [mul_sub]⟩⟩
      left_inv := fun q => by simp
      right_inv := fun q => by simp }
  rw [cliffordHermiteWeight, cliffordHermiteWeight, ← e.symm.tsum_eq]
  congr 1
  funext q
  congr 1
  change x - _ - (q.1 - _) = x - q.1
  abel

/-- **[BDeSS03, (10)], corrected: (6) at every grid point gives (10).**  Wherever the localized
expansion (6) holds at every `p ∈ P` (as a sum in the coordinates of `ℝ_{0,m}`), the translates of
the window sum to a nonzero weight, and the weight is `P`-periodic at `x` (a lattice,
`cliffordHermiteWeight_sub_lattice`), the signal is the double series (10):
`L(x) = ∑_{p ∈ P} ∑_j L_j^σ(p) Q_j^σ(x − p)`. -/
theorem hasSum_cliffordHermiteCoeff_mul_pattern {σ : ℝ} {P : Set (EuclideanPoint m)}
    {L : EuclideanPoint m → ℝ} {x : EuclideanPoint m}
    (h6 : ∀ p ∈ P, HasSum (fun j => euclideanCliffordCoordinateEquiv m
        (cliffordHermiteCoeff σ L j p * cliffordConj (cliffordHermiteTransformFunction σ j (x - p))))
      (euclideanCliffordCoordinateEquiv m
        ((cliffordHermiteWindow σ (x - p) * L x) • (1 : EuclideanCliffordAlgebra m))))
    (hW : HasSum (fun p : P => cliffordHermiteWindow σ (x - (p : EuclideanPoint m)))
      (cliffordHermiteWeight σ P x))
    (hW0 : cliffordHermiteWeight σ P x ≠ 0)
    (hper : ∀ p ∈ P, cliffordHermiteWeight σ P (x - p) = cliffordHermiteWeight σ P x) :
    HasSum (fun p : P => ∑' j, euclideanCliffordCoordinateEquiv m
        (cliffordHermiteCoeff σ L j p * cliffordHermitePattern σ P j (x - (p : EuclideanPoint m))))
      (euclideanCliffordCoordinateEquiv m (L x • (1 : EuclideanCliffordAlgebra m))) := by
  have hterm : ∀ p : P, ∑' j, euclideanCliffordCoordinateEquiv m
      (cliffordHermiteCoeff σ L j p * cliffordHermitePattern σ P j (x - (p : EuclideanPoint m))) =
        ((cliffordHermiteWeight σ P x)⁻¹ * cliffordHermiteWindow σ (x - (p : EuclideanPoint m)) * L x) •
          euclideanCliffordCoordinateEquiv m (1 : EuclideanCliffordAlgebra m) := by
    intro p
    simp only [cliffordHermitePattern, hper p p.2, mul_smul_comm, map_smul]
    rw [((h6 p p.2).const_smul (cliffordHermiteWeight σ P x)⁻¹).tsum_eq, map_smul, smul_smul, mul_assoc]
  simp only [hterm]
  have h := (hW.mul_left ((cliffordHermiteWeight σ P x)⁻¹)).mul_right (L x)
  rw [inv_mul_cancel₀ hW0, one_mul] at h
  rw [map_smul]
  exact h.smul_const _

end CliffordAnalysis
