/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import ClassicalAnalysis.Calculus.SphericalCoordinatesThree

/-!
# The spherical operators as derivations

Clifford-free.  [Bra24c, §8]: the radial and angular operators off the origin, as identities
between operators.  The setting is a commutative `ℝ`-algebra `A` of functions with commuting
derivations `∂ⱼ`, coordinates `xⱼ` with `∂ᵢxⱼ = δᵢⱼ` and an invertible radius `r` with
`r² = ∑ⱼ xⱼ²` (`SphericalFrame`); the smooth functions on `ℝᵐ ∖ {0}` with their partial
derivatives are one (`puncturedFrame`).  With `ωⱼ = xⱼ/r` (`om`):

* `E = ∑ xⱼ∂ⱼ`, `∂_r = r⁻¹E`, `∂_{ωⱼ} = r∂ⱼ − ωⱼE` (`ang`), `L_{jk} = xⱼ∂ₖ − xₖ∂ⱼ`,
  `Δ = ∑ ∂ⱼ²`, `Δ* = ∑ ∂_{ωⱼ}²`;
* `∂ⱼr = ωⱼ`, `Er = r`, `Eωⱼ = 0`, `∂_{ωᵢ}[ωⱼ] = δᵢⱼ − ωᵢωⱼ`, `∂_{ωⱼ}r = 0`, `∑ ωⱼ∂_{ωⱼ} = 0`,
  `ωⱼ∂_{ωₖ} − ωₖ∂_{ωⱼ} = L_{jk}`, `∂_{ωₖ} = ∑ⱼ ωⱼL_{jk}`, `∂ⱼ = ωⱼ∂_r + r⁻¹∂_{ωⱼ}`;
* `[∂_{ωⱼ}, ∂_{ωₖ}] = ωⱼ∂_{ωₖ} − ωₖ∂_{ωⱼ}`, `[∂_r, ∂_{ωⱼ}] = 0`, `r²∂_r² = E(E − 1)`,
  `∑ⱼ ∂_{ωⱼ}² = r²Δ − E² − (m − 2)E`, hence **`Δ = ∂_r² + (m − 1)r⁻¹∂_r + r⁻²Δ*`**.
-/

@[expose] public section

noncomputable section

open scoped ContDiff

namespace ClassicalAnalysis

/-- **A spherical frame**: commuting derivations `∂ⱼ` of a commutative `ℝ`-algebra, coordinates
`xⱼ` with `∂ᵢxⱼ = δᵢⱼ`, and an invertible radius `r` with `r² = ∑ⱼ xⱼ²`. -/
structure SphericalFrame (A : Type*) [CommRing A] [Algebra ℝ A] (m : ℕ) where
  /-- The partial derivatives `∂ⱼ`. -/
  d : Fin m → Derivation ℝ A A
  comm : ∀ i j a, d i (d j a) = d j (d i a)
  /-- The coordinates `xⱼ`. -/
  X : Fin m → A
  dX : ∀ i j, d i (X j) = if i = j then 1 else 0
  /-- The radius `r`. -/
  r : A
  /-- Its inverse `r⁻¹`. -/
  rinv : A
  r_mul_rinv : r * rinv = 1
  r_mul_r : r * r = ∑ j, X j * X j

namespace SphericalFrame

variable {A : Type*} [CommRing A] [Algebra ℝ A] {m : ℕ} (F : SphericalFrame A m)

/-- `ωⱼ = xⱼ/r`. -/
def om (j : Fin m) : A := F.X j * F.rinv

/-- The Euler operator `E = ∑ⱼ xⱼ∂ⱼ`. -/
def euler (a : A) : A := ∑ j, F.X j * F.d j a

/-- The radial derivative `∂_r = r⁻¹E`. -/
def radial (a : A) : A := F.rinv * F.euler a

/-- The angular derivatives `∂_{ωⱼ} = r∂ⱼ − ωⱼE`. -/
def ang (j : Fin m) (a : A) : A := F.r * F.d j a - F.om j * F.euler a

/-- The angular momenta `L_{jk} = xⱼ∂ₖ − xₖ∂ⱼ`. -/
def angMom (j k : Fin m) (a : A) : A := F.X j * F.d k a - F.X k * F.d j a

/-- The Laplacian `Δ = ∑ⱼ ∂ⱼ²`. -/
def laplacian (a : A) : A := ∑ j, F.d j (F.d j a)

/-- The Laplace–Beltrami operator `Δ* = ∑ⱼ ∂_{ωⱼ}² = −∂_ω·∂_ω`. -/
def lapBeltrami (a : A) : A := ∑ j, F.ang j (F.ang j a)

theorem euler_add (a b : A) : F.euler (a + b) = F.euler a + F.euler b := by
  simp only [euler, map_add, mul_add, Finset.sum_add_distrib]

theorem euler_sub (a b : A) : F.euler (a - b) = F.euler a - F.euler b := by
  simp only [euler, map_sub, mul_sub, Finset.sum_sub_distrib]

theorem euler_mul (a b : A) : F.euler (a * b) = a * F.euler b + b * F.euler a := by
  simp only [euler, Derivation.leibniz, smul_eq_mul, mul_add, Finset.sum_add_distrib,
    Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun j _ => by ring

theorem euler_X (k : Fin m) : F.euler (F.X k) = F.X k := by
  simp [euler, F.dX]

/-- `∂ᵢ(Ea) = ∂ᵢa + E(∂ᵢa)`. -/
theorem d_euler (i : Fin m) (a : A) : F.d i (F.euler a) = F.d i a + F.euler (F.d i a) := by
  simp only [euler, map_sum, Derivation.leibniz, smul_eq_mul, F.dX, Finset.sum_add_distrib,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [add_comm]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by rw [F.comm]

/-- `r ∂ᵢr = xᵢ`. -/
theorem r_mul_d_r (i : Fin m) : F.r * F.d i F.r = F.X i := by
  have h := congrArg (F.d i) F.r_mul_r
  simp only [Derivation.leibniz, smul_eq_mul, map_sum, F.dX] at h
  have h2 : ∑ j, (F.X j * (if i = j then (1 : A) else 0) + F.X j * (if i = j then 1 else 0)) =
      F.X i + F.X i := by
    rw [Finset.sum_add_distrib]
    simp
  rw [h2] at h
  have : (2 : ℝ) • (F.r * F.d i F.r) = (2 : ℝ) • F.X i := by
    rw [two_smul, two_smul, ← h]
  exact smul_right_injective A two_ne_zero this

/-- **`∂ᵢr = ωᵢ`**. -/
theorem d_r (i : Fin m) : F.d i F.r = F.om i := by
  rw [om, ← F.r_mul_d_r]
  linear_combination (-(F.d i F.r)) * F.r_mul_rinv

/-- `∂ᵢ(r⁻¹) = −ωᵢ r⁻²`. -/
theorem d_rinv (i : Fin m) : F.d i F.rinv = -(F.om i * F.rinv * F.rinv) := by
  have h := congrArg (F.d i) F.r_mul_rinv
  rw [Derivation.leibniz, Derivation.map_one_eq_zero, smul_eq_mul, smul_eq_mul, d_r] at h
  linear_combination F.rinv * h - F.d i F.rinv * F.r_mul_rinv

theorem sum_X_mul_X_mul_rinv : ∑ j, F.X j * F.X j * (F.rinv * F.rinv) = 1 := by
  rw [← Finset.sum_mul, ← F.r_mul_r]
  linear_combination (F.r * F.rinv + 1) * F.r_mul_rinv

/-- `∑ⱼ ωⱼ² = 1`. -/
theorem sum_om_mul_om : ∑ j, F.om j * F.om j = 1 := by
  rw [← F.sum_X_mul_X_mul_rinv]
  exact Finset.sum_congr rfl fun j _ => by rw [om]; ring

/-- `∑ⱼ ωⱼ∂ⱼb = r⁻¹Eb`. -/
theorem sum_om_mul_d (b : A) : ∑ j, F.om j * F.d j b = F.rinv * F.euler b := by
  rw [euler, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [om]; ring

/-- **`Er = r`**. -/
theorem euler_r : F.euler F.r = F.r := by
  have h : F.euler F.r = (∑ j, F.X j * F.X j) * F.rinv := by
    rw [euler, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by rw [d_r, om]; ring
  rw [h, ← F.r_mul_r]
  linear_combination F.r * F.r_mul_rinv

/-- `E(r⁻¹) = −r⁻¹`. -/
theorem euler_rinv : F.euler F.rinv = -F.rinv := by
  have h : F.euler F.rinv = -((∑ j, F.X j * F.X j * (F.rinv * F.rinv)) * F.rinv) := by
    rw [euler, Finset.sum_mul, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [d_rinv, om]; ring
  rw [h, F.sum_X_mul_X_mul_rinv, one_mul]

/-- **`Eωⱼ = 0`**: `ωⱼ` is homogeneous of degree `0`. -/
theorem euler_om (k : Fin m) : F.euler (F.om k) = 0 := by
  rw [om, euler_mul, euler_X, euler_rinv]; ring

/-- `∂ᵢωₖ = (δᵢₖ − ωᵢωₖ)r⁻¹`. -/
theorem d_om (i k : Fin m) :
    F.d i (F.om k) = ((if i = k then 1 else 0) - F.om i * F.om k) * F.rinv := by
  rw [om, Derivation.leibniz, smul_eq_mul, smul_eq_mul, d_rinv, F.dX]
  simp only [om]; ring

/-- **`∂_{ωᵢ}[ωₖ] = δᵢₖ − ωᵢωₖ`** [Bra24c, §8, p. 5264]. -/
theorem ang_om (i k : Fin m) :
    F.ang i (F.om k) = (if i = k then 1 else 0) - F.om i * F.om k := by
  rw [ang, d_om, euler_om]
  linear_combination ((if i = k then 1 else 0) - F.om i * F.om k) * F.r_mul_rinv

/-- `∂_{ωᵢ}r = 0`. -/
theorem ang_r (i : Fin m) : F.ang i F.r = 0 := by
  rw [ang, d_r, euler_r]; ring

/-- `∂_{ωᵢ}(r⁻¹) = 0`. -/
theorem ang_rinv (i : Fin m) : F.ang i F.rinv = 0 := by
  rw [ang, d_rinv, euler_rinv]
  linear_combination (-(F.om i * F.rinv)) * F.r_mul_rinv

/-- `∂_{ωᵢ}` is a derivation. -/
theorem ang_mul (i : Fin m) (a b : A) : F.ang i (a * b) = a * F.ang i b + b * F.ang i a := by
  rw [ang, ang, ang, Derivation.leibniz, euler_mul, smul_eq_mul, smul_eq_mul]; ring

/-- **`∑ⱼ ωⱼ∂_{ωⱼ} = 0`**: `∂_ω` is orthogonal to `ω` [Bra24c, §8, p. 5264]. -/
theorem sum_om_mul_ang (a : A) : ∑ j, F.om j * F.ang j a = 0 := by
  have h : ∑ j, F.om j * F.ang j a =
      F.r * ∑ j, F.om j * F.d j a - (∑ j, F.om j * F.om j) * F.euler a := by
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [ang]; ring
  rw [h, sum_om_mul_d, sum_om_mul_om]
  linear_combination F.euler a * F.r_mul_rinv

/-- **`ωⱼ∂_{ωₖ} − ωₖ∂_{ωⱼ} = L_{jk}`** [Bra24c, §8, p. 5264]. -/
theorem om_mul_ang_sub (j k : Fin m) (a : A) :
    F.om j * F.ang k a - F.om k * F.ang j a = F.angMom j k a := by
  simp only [ang, angMom, om]
  linear_combination (F.X j * F.d k a - F.X k * F.d j a) * F.r_mul_rinv

/-- **`∂_{ωₖ} = ∑ⱼ ωⱼL_{jk}`** [Bra24c, §8, p. 5265]. -/
theorem ang_eq_sum_om_mul_angMom (k : Fin m) (a : A) :
    F.ang k a = ∑ j, F.om j * F.angMom j k a := by
  have h : ∑ j, F.om j * F.angMom j k a =
      (∑ j, F.om j * F.om j) * F.ang k a - F.om k * ∑ j, F.om j * F.ang j a := by
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [← F.om_mul_ang_sub]; ring
  rw [h, sum_om_mul_om, sum_om_mul_ang]; ring

/-- **`∂ⱼ = ωⱼ∂_r + r⁻¹∂_{ωⱼ}`** [Bra24c, §8, p. 5262]. -/
theorem d_eq_om_mul_radial_add (j : Fin m) (a : A) :
    F.d j a = F.om j * F.radial a + F.rinv * F.ang j a := by
  simp only [radial, ang, om]
  linear_combination (-(F.d j a)) * F.r_mul_rinv

/-- **`E = r∂_r`** [Bra24c, §8, p. 5264]. -/
theorem euler_eq_r_mul_radial (a : A) : F.euler a = F.r * F.radial a := by
  rw [radial]
  linear_combination (-(F.euler a)) * F.r_mul_rinv

theorem radial_mul (a b : A) : F.radial (a * b) = a * F.radial b + b * F.radial a := by
  rw [radial, radial, radial, euler_mul]; ring

/-- `∂_rωₖ = 0`. -/
theorem radial_om (k : Fin m) : F.radial (F.om k) = 0 := by rw [radial, euler_om, mul_zero]

/-- `E(∂ⱼa) = ∂ⱼ(Ea) − ∂ⱼa`. -/
theorem euler_d (j : Fin m) (a : A) : F.euler (F.d j a) = F.d j (F.euler a) - F.d j a := by
  rw [d_euler]; ring

/-- **`[∂_r, ∂_{ωⱼ}] = 0`**. -/
theorem radial_ang (j : Fin m) (a : A) : F.radial (F.ang j a) = F.ang j (F.radial a) := by
  have h1 : F.radial (F.ang j a) =
      F.rinv * (F.r * F.d j (F.euler a) - F.om j * F.euler (F.euler a)) := by
    rw [radial, ang, euler_sub, euler_mul, euler_mul, euler_r, euler_om, euler_d]; ring
  have h2 : F.ang j (F.radial a) = F.r * (F.rinv * F.d j (F.euler a) +
      F.euler a * -(F.om j * F.rinv * F.rinv)) -
        F.om j * (F.rinv * F.euler (F.euler a) + F.euler a * -F.rinv) := by
    rw [ang, radial, Derivation.leibniz, smul_eq_mul, smul_eq_mul, d_rinv, euler_mul,
      euler_rinv]
  rw [h1, h2]
  linear_combination (F.om j * F.rinv * F.euler a) * F.r_mul_rinv

/-- **`r²∂_r² = E(E − 1)`** [Bra24c, Proposition 7 (i)]. -/
theorem r_mul_r_mul_radial_radial (a : A) :
    F.r * F.r * F.radial (F.radial a) = F.euler (F.euler a) - F.euler a := by
  rw [radial, radial, euler_mul, euler_rinv]
  linear_combination (F.euler (F.euler a) - F.euler a) * (F.r * F.rinv + 1) * F.r_mul_rinv

/-- `∂_{ωⱼ}∂_{ωₖ}` in cartesian form. -/
theorem ang_ang (j k : Fin m) (a : A) :
    F.ang j (F.ang k a) = F.r * F.r * F.d j (F.d k a) -
      F.r * F.rinv * ((if j = k then 1 else 0) - F.om j * F.om k) * F.euler a -
        F.r * F.om k * F.d j a - F.r * F.om k * F.euler (F.d j a) -
          F.r * F.om j * F.euler (F.d k a) + F.om j * F.om k * F.euler (F.euler a) := by
  have hd : F.d j (F.ang k a) = F.om j * F.d k a + F.r * F.d j (F.d k a) -
      (((if j = k then 1 else 0) - F.om j * F.om k) * F.rinv * F.euler a +
        F.om k * (F.d j a + F.euler (F.d j a))) := by
    rw [ang, map_sub, Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, d_r, d_om, d_euler]; ring
  have he : F.euler (F.ang k a) = F.r * F.d k a + F.r * F.euler (F.d k a) -
      F.om k * F.euler (F.euler a) := by
    rw [ang, euler_sub, euler_mul, euler_mul, euler_r, euler_om]; ring
  rw [ang, hd, he]; ring

/-- **`[∂_{ωⱼ}, ∂_{ωₖ}] = ωⱼ∂_{ωₖ} − ωₖ∂_{ωⱼ} = L_{jk}`**. -/
theorem ang_ang_sub (j k : Fin m) (a : A) :
    F.ang j (F.ang k a) - F.ang k (F.ang j a) = F.om j * F.ang k a - F.om k * F.ang j a := by
  rw [ang_ang, ang_ang, F.comm j k, ang, ang]
  by_cases h : j = k
  · subst h; ring
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h), euler_d, euler_d]; ring

/-- `∑ⱼ ωⱼE(∂ⱼa) = r⁻¹(E²a − Ea)`. -/
theorem sum_om_mul_euler_d (a : A) :
    ∑ j, F.om j * F.euler (F.d j a) = F.rinv * (F.euler (F.euler a) - F.euler a) := by
  have h : ∑ j, F.om j * F.euler (F.d j a) =
      F.rinv * (∑ j, F.X j * F.d j (F.euler a) - ∑ j, F.X j * F.d j a) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [euler_d, om]; ring
  rw [h]; rfl

/-- **`∑ⱼ ∂_{ωⱼ}² = r²Δ − E² − (m − 2)E`**. -/
theorem lapBeltrami_eq (a : A) :
    F.lapBeltrami a =
      F.r * F.r * F.laplacian a - F.euler (F.euler a) - ((m : A) - 2) * F.euler a := by
  have key : ∀ j, F.ang j (F.ang j a) = F.r * F.r * F.d j (F.d j a) - F.r * F.rinv * F.euler a +
      (F.r * F.rinv * F.euler a + F.euler (F.euler a)) * (F.om j * F.om j) -
        F.r * (F.om j * F.d j a) - 2 * F.r * (F.om j * F.euler (F.d j a)) := fun j => by
    rw [ang_ang, ite_eq_left rfl]; ring
  rw [lapBeltrami, Finset.sum_congr rfl fun j _ => key j]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [sum_om_mul_om, sum_om_mul_d, sum_om_mul_euler_d, laplacian]
  linear_combination (-(m : A) * F.euler a - 2 * F.euler (F.euler a) + 2 * F.euler a) *
    F.r_mul_rinv

/-- **[Bra24c, §8, p. 5267]: `Δ = ∂_r² + (m − 1)r⁻¹∂_r + r⁻²Δ*`**. -/
theorem laplacian_eq (a : A) :
    F.laplacian a = F.radial (F.radial a) + ((m : A) - 1) * F.rinv * F.radial a +
      F.rinv * F.rinv * F.lapBeltrami a := by
  have h1 := F.r_mul_r_mul_radial_radial a
  have h2 := F.lapBeltrami_eq a
  have h3 := F.euler_eq_r_mul_radial a
  linear_combination (-(F.rinv * F.rinv)) * h2 + (-(F.rinv * F.rinv)) * h1 +
    (((m : A) - 1) * F.rinv * F.rinv) * h3 +
    (-(F.r * F.rinv + 1) * F.laplacian a + (F.r * F.rinv + 1) * F.radial (F.radial a) +
      ((m : A) - 1) * F.rinv * F.radial a) * F.r_mul_rinv

/-- **`E(E − 1) = ∑ⱼ∑ₖ xⱼxₖ∂ⱼ∂ₖ`** [Bra18, Lemma 3]. -/
theorem euler_euler_sub_euler (a : A) :
    F.euler (F.euler a) - F.euler a = ∑ j, ∑ k, F.X j * F.X k * F.d j (F.d k a) := by
  have h1 : F.euler (F.euler a) = ∑ j, F.X j * F.d j (F.euler a) := rfl
  have h2 : ∀ j, F.euler (F.d j a) = ∑ k, F.X k * F.d k (F.d j a) := fun j => rfl
  rw [h1]
  simp only [d_euler, h2, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  rw [show ∑ j, F.X j * F.d j a = F.euler a from rfl, add_sub_cancel_left]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by rw [F.comm k j]; ring

/-- `E(xⱼxₖb) = xⱼxₖ(Eb + 2b)`. -/
theorem euler_X_mul_X_mul (j k : Fin m) (b : A) :
    F.euler (F.X j * F.X k * b) = F.X j * F.X k * (F.euler b + 2 * b) := by
  rw [euler_mul, euler_mul, euler_X, euler_X]; ring

/-- **`E(E − 1)(E − 2) = ∑ⱼ∑ₖ∑ₗ xⱼxₖxₗ∂ⱼ∂ₖ∂ₗ`** [Bra18, §4, p. 11]. -/
theorem euler_cubic_eq_sum (a : A) :
    F.euler (F.euler (F.euler a)) - 3 * F.euler (F.euler a) + 2 * F.euler a =
      ∑ j, ∑ k, ∑ l, F.X j * F.X k * F.X l * F.d j (F.d k (F.d l a)) := by
  have hE : F.euler (∑ j, ∑ k, F.X j * F.X k * F.d j (F.d k a)) =
      ∑ j, ∑ k, F.X j * F.X k * (∑ l, F.X l * F.d l (F.d j (F.d k a))) +
        2 * ∑ j, ∑ k, F.X j * F.X k * F.d j (F.d k a) := by
    have hs : ∀ b c : A, F.euler (b + c) = F.euler b + F.euler c := F.euler_add
    have hsum : ∀ (s : Finset (Fin m)) (g : Fin m → A),
        F.euler (∑ i ∈ s, g i) = ∑ i ∈ s, F.euler (g i) := fun s g => by
      classical
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        have := F.euler_add 0 0; simpa using this
      | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, hs, ih]
    rw [hsum]
    simp only [hsum, euler_X_mul_X_mul, mul_add, Finset.sum_add_distrib]
    congr 1
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have h3 := F.euler_euler_sub_euler a
  have h4 : ∑ j, ∑ k, F.X j * F.X k * (∑ l, F.X l * F.d l (F.d j (F.d k a))) =
      ∑ j, ∑ k, ∑ l, F.X j * F.X k * F.X l * F.d j (F.d k (F.d l a)) := by
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
      Finset.sum_congr rfl fun l _ => ?_
    rw [F.comm l j, F.comm l k]; ring
  rw [← h4]
  have h5 := congrArg F.euler h3
  rw [euler_sub, hE] at h5
  linear_combination h5 - 2 * h3

/-- **`r³∂_r³ = E(E − 1)(E − 2)`** [Bra18, §4, p. 11]. -/
theorem r_cube_radial_cube (a : A) :
    F.r * F.r * F.r * F.radial (F.radial (F.radial a)) =
      F.euler (F.euler (F.euler a)) - 3 * F.euler (F.euler a) + 2 * F.euler a := by
  have h1 := F.r_mul_r_mul_radial_radial (F.radial a)
  have h2 : F.euler (F.radial a) = F.rinv * (F.euler (F.euler a) - F.euler a) := by
    rw [radial, euler_mul, euler_rinv]; ring
  have h3 : F.euler (F.rinv * (F.euler (F.euler a) - F.euler a)) =
      F.rinv * (F.euler (F.euler (F.euler a)) - 2 * F.euler (F.euler a) + F.euler a) := by
    rw [euler_mul, euler_rinv, euler_sub]; ring
  rw [h2, h3] at h1
  linear_combination F.r * h1 + (F.euler (F.euler (F.euler a)) - 3 * F.euler (F.euler a) +
    2 * F.euler a) * F.r_mul_rinv

/-- `L_{jk}L_{jk}a` in cartesian form. -/
theorem angMom_angMom (j k : Fin m) (a : A) :
    F.angMom j k (F.angMom j k a) = F.X j * F.X j * F.d k (F.d k a) +
      F.X k * F.X k * F.d j (F.d j a) - 2 * (F.X j * F.X k * F.d j (F.d k a)) -
        F.X j * F.d j a - F.X k * F.d k a +
          ((if k = j then F.X j * F.d k a else 0) + if j = k then F.X k * F.d j a else 0) := by
  simp only [angMom, map_sub, Derivation.leibniz, smul_eq_mul, F.dX, F.comm k j]
  split_ifs <;> ring

/-- `∑ⱼ∑ₖ L_{jk}² = 2(r²Δ − E² − (m − 2)E)`. -/
theorem sum_sum_angMom_angMom (a : A) :
    ∑ j, ∑ k, F.angMom j k (F.angMom j k a) =
      2 * (F.r * F.r * F.laplacian a - F.euler (F.euler a) - ((m : A) - 2) * F.euler a) := by
  simp only [angMom_angMom, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hΔ : ∑ j, ∑ k, F.X j * F.X j * F.d k (F.d k a) = F.r * F.r * F.laplacian a := by
    rw [F.r_mul_r, laplacian, Finset.sum_mul_sum]
  have hΔ' : ∑ j, ∑ k, F.X k * F.X k * F.d j (F.d j a) = F.r * F.r * F.laplacian a := by
    rw [Finset.sum_comm]; exact hΔ
  have h2 : ∑ j, ∑ k, 2 * (F.X j * F.X k * F.d j (F.d k a)) =
      2 * ∑ j, ∑ k, F.X j * F.X k * F.d j (F.d k a) := by simp only [Finset.mul_sum]
  have hE : ∑ j, F.X j * F.d j a = F.euler a := rfl
  have hE1 : ∑ j : Fin m, ∑ _k : Fin m, F.X j * F.d j a = (m : A) * F.euler a := by
    rw [Finset.sum_comm]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; rfl
  have hE2 : ∑ _j : Fin m, ∑ k : Fin m, F.X k * F.d k a = (m : A) * F.euler a := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; rfl
  rw [hΔ, hΔ', h2, hE1, hE2, hE, ← F.euler_euler_sub_euler a]
  ring

/-- **`Δ* = ∑_{j<k} L_{jk}²`** [Bra18, Proposition 3]. -/
theorem lapBeltrami_eq_sum_angMom_sq (a : A) :
    F.lapBeltrami a = ∑ p ∈ Finset.univ.filter (fun p : Fin m × Fin m => p.1 < p.2),
      F.angMom p.1 p.2 (F.angMom p.1 p.2 a) := by
  classical
  have hsym : ∀ j k, F.angMom k j (F.angMom k j a) = F.angMom j k (F.angMom j k a) := by
    intro j k; simp only [angMom, map_sub]; ring
  have hdiag : ∀ j, F.angMom j j (F.angMom j j a) = 0 := by
    intro j; simp [angMom]
  have hsplit : ∑ j, ∑ k, F.angMom j k (F.angMom j k a) =
      2 * ∑ p ∈ Finset.univ.filter (fun p : Fin m × Fin m => p.1 < p.2),
        F.angMom p.1 p.2 (F.angMom p.1 p.2 a) := by
    rw [← Finset.sum_product' (f := fun j k => F.angMom j k (F.angMom j k a)),
      Finset.univ_product_univ]
    have hU : (Finset.univ : Finset (Fin m × Fin m)) =
        Finset.univ.filter (fun p : Fin m × Fin m => p.1 < p.2) ∪
          (Finset.univ.filter (fun p : Fin m × Fin m => p.2 < p.1) ∪
            Finset.univ.filter (fun p : Fin m × Fin m => p.1 = p.2)) := by
      ext p; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
      rcases lt_trichotomy p.1 p.2 with h | h | h <;> simp [h]
    conv_lhs => rw [hU, Finset.sum_union (by
      rw [Finset.disjoint_union_right, Finset.disjoint_filter, Finset.disjoint_filter]
      exact ⟨fun p _ h h' => absurd h' (lt_asymm h), fun p _ h h' => absurd h' (ne_of_lt h)⟩),
      Finset.sum_union (by
      rw [Finset.disjoint_filter]; intro p _ h h'; exact absurd h' (ne_of_gt h))]
    have hswap : ∑ p ∈ Finset.univ.filter (fun p : Fin m × Fin m => p.2 < p.1),
        F.angMom p.1 p.2 (F.angMom p.1 p.2 a) =
        ∑ p ∈ Finset.univ.filter (fun p : Fin m × Fin m => p.1 < p.2),
          F.angMom p.1 p.2 (F.angMom p.1 p.2 a) :=
      Finset.sum_bij' (fun p _ => p.swap) (fun p _ => p.swap) (by simp) (by simp) (by simp)
        (by simp) (fun p _ => hsym p.2 p.1)
    have hzero : ∑ p ∈ Finset.univ.filter (fun p : Fin m × Fin m => p.1 = p.2),
        F.angMom p.1 p.2 (F.angMom p.1 p.2 a) = 0 :=
      Finset.sum_eq_zero fun p hp => by
        rw [(Finset.mem_filter.1 hp).2]; exact hdiag p.2
    rw [hswap, hzero]; ring
  have hinv : ((1 / 2 : ℝ) • (1 : A)) * 2 = 1 := by
    rw [show (2 : A) = (2 : ℝ) • (1 : A) by rw [two_smul, one_add_one_eq_two],
      smul_mul_smul_comm, mul_one, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul]
  have h := F.sum_sum_angMom_angMom a
  rw [hsplit] at h
  rw [lapBeltrami_eq]
  linear_combination (-((1 / 2 : ℝ) • (1 : A))) * h +
    (∑ p ∈ Finset.univ.filter (fun p : Fin m × Fin m => p.1 < p.2),
      F.angMom p.1 p.2 (F.angMom p.1 p.2 a) - (F.r * F.r * F.laplacian a - F.euler (F.euler a) -
        ((m : A) - 2) * F.euler a)) * hinv

/-- **`Δ* = L₁₂²`** for `m = 2` [Bra18, §5, p. 16]. -/
theorem lapBeltrami_two (F : SphericalFrame A 2) (a : A) :
    F.lapBeltrami a = F.angMom 0 1 (F.angMom 0 1 a) := by
  rw [lapBeltrami_eq_sum_angMom_sq,
    show (Finset.univ.filter fun p : Fin 2 × Fin 2 => p.1 < p.2) = {((0 : Fin 2), (1 : Fin 2))} by
      decide, Finset.sum_singleton]

end SphericalFrame

/-! ## The smooth functions on `ℝᵐ ∖ {0}` -/

variable {m : ℕ}

/-- `ℝᵐ ∖ {0}`. -/
def punctured (m : ℕ) : Set (Fin m → ℝ) := {x | x ≠ 0}

theorem isOpen_punctured : IsOpen (punctured m) := isOpen_ne

open Classical in
/-- A function on `ℝᵐ ∖ {0}`, extended by `0` at the origin. -/
def extendPunct (f : punctured m → ℝ) (x : Fin m → ℝ) : ℝ :=
  if h : x ∈ punctured m then f ⟨x, h⟩ else 0

theorem extendPunct_of_mem (f : punctured m → ℝ) {x : Fin m → ℝ} (hx : x ∈ punctured m) :
    extendPunct f x = f ⟨x, hx⟩ := by
  simp [extendPunct, hx]

theorem extendPunct_add (f g : punctured m → ℝ) :
    extendPunct (f + g) = extendPunct f + extendPunct g := by
  funext x; by_cases hx : x ∈ punctured m <;> simp [extendPunct, hx]

theorem extendPunct_mul (f g : punctured m → ℝ) :
    extendPunct (f * g) = extendPunct f * extendPunct g := by
  funext x; by_cases hx : x ∈ punctured m <;> simp [extendPunct, hx]

theorem extendPunct_smul (c : ℝ) (f : punctured m → ℝ) :
    extendPunct (c • f) = c • extendPunct f := by
  funext x; by_cases hx : x ∈ punctured m <;> simp [extendPunct, hx]

variable (m) in
/-- **The smooth functions on `ℝᵐ ∖ {0}`**, an `ℝ`-algebra. -/
def puncturedSmooth : Subalgebra ℝ (punctured m → ℝ) where
  carrier := {f | ContDiffOn ℝ ∞ (extendPunct f) (punctured m)}
  mul_mem' {f g} hf hg := by
    change ContDiffOn ℝ ∞ (extendPunct (f * g)) _
    rw [extendPunct_mul]; exact hf.mul hg
  add_mem' {f g} hf hg := by
    change ContDiffOn ℝ ∞ (extendPunct (f + g)) _
    rw [extendPunct_add]; exact hf.add hg
  algebraMap_mem' c := by
    refine (contDiffOn_const (c := c)).congr fun x hx => ?_
    rw [extendPunct_of_mem _ hx]; rfl

theorem puncturedSmooth_contDiffOn (f : puncturedSmooth m) :
    ContDiffOn ℝ ∞ (extendPunct (f : punctured m → ℝ)) (punctured m) := f.2

theorem puncturedSmooth_differentiableAt (f : puncturedSmooth m) {x : Fin m → ℝ}
    (hx : x ∈ punctured m) : DifferentiableAt ℝ (extendPunct (f : punctured m → ℝ)) x :=
  ((puncturedSmooth_contDiffOn f).contDiffAt (isOpen_punctured.mem_nhds hx)).differentiableAt
    (by simp)

/-- The partial derivative `∂ⱼf` of a function off the origin. -/
def puncturedPartialFun (j : Fin m) (f : punctured m → ℝ) : punctured m → ℝ :=
  fun x => fderiv ℝ (extendPunct f) x (Pi.single j 1)

theorem puncturedPartialFun_mem (j : Fin m) (f : puncturedSmooth m) :
    puncturedPartialFun j f ∈ puncturedSmooth m := by
  change ContDiffOn ℝ ∞ _ _
  refine (((puncturedSmooth_contDiffOn f).fderiv_of_isOpen isOpen_punctured (by simp)).clm_apply
    (contDiffOn_const (c := (Pi.single j 1 : Fin m → ℝ)))).congr ?_
  intro x hx
  rw [extendPunct_of_mem _ hx]; rfl

/-- `∂ⱼ` as a linear map of the smooth functions off the origin. -/
def puncturedPartialLin (j : Fin m) : puncturedSmooth m →ₗ[ℝ] puncturedSmooth m where
  toFun f := ⟨puncturedPartialFun j f, puncturedPartialFun_mem j f⟩
  map_add' f g := Subtype.ext <| funext fun x => by
    change fderiv ℝ (extendPunct ((f : punctured m → ℝ) + (g : punctured m → ℝ))) x _ =
      fderiv ℝ (extendPunct (f : punctured m → ℝ)) x _ +
        fderiv ℝ (extendPunct (g : punctured m → ℝ)) x _
    rw [extendPunct_add, fderiv_add (puncturedSmooth_differentiableAt f x.2)
      (puncturedSmooth_differentiableAt g x.2)]
    rfl
  map_smul' c f := Subtype.ext <| funext fun x => by
    change fderiv ℝ (extendPunct (c • (f : punctured m → ℝ))) x _ =
      c * fderiv ℝ (extendPunct (f : punctured m → ℝ)) x _
    rw [extendPunct_smul, fderiv_const_smul (puncturedSmooth_differentiableAt f x.2)]
    rfl

theorem puncturedPartialLin_leibniz (j : Fin m) (f g : puncturedSmooth m) :
    puncturedPartialLin j (f * g) = f • puncturedPartialLin j g + g • puncturedPartialLin j f :=
  Subtype.ext <| funext fun x => by
    change fderiv ℝ (extendPunct ((f : punctured m → ℝ) * (g : punctured m → ℝ))) x _ =
      (f : punctured m → ℝ) x * fderiv ℝ (extendPunct (g : punctured m → ℝ)) x _ +
        (g : punctured m → ℝ) x * fderiv ℝ (extendPunct (f : punctured m → ℝ)) x _
    rw [extendPunct_mul, fderiv_mul (puncturedSmooth_differentiableAt f x.2)
      (puncturedSmooth_differentiableAt g x.2)]
    simp [extendPunct_of_mem _ x.2]

/-- **`∂ⱼ` as a derivation** of the smooth functions off the origin. -/
def puncturedPartial (j : Fin m) : Derivation ℝ (puncturedSmooth m) (puncturedSmooth m) :=
  Derivation.mk' (puncturedPartialLin j) (puncturedPartialLin_leibniz j)

theorem puncturedPartial_apply (j : Fin m) (f : puncturedSmooth m) (x : punctured m) :
    (puncturedPartial j f : punctured m → ℝ) x =
      fderiv ℝ (extendPunct (f : punctured m → ℝ)) x (Pi.single j 1) := by
  rw [puncturedPartial, Derivation.coe_mk']; rfl

/-- `extendPunct (∂ⱼf)` agrees with `y ↦ fderiv f y eⱼ` near every point off the origin. -/
theorem extendPunct_puncturedPartial_eventuallyEq (j : Fin m) (f : puncturedSmooth m)
    {x : Fin m → ℝ} (hx : x ∈ punctured m) :
    extendPunct (puncturedPartial j f : punctured m → ℝ) =ᶠ[nhds x]
      fun y => fderiv ℝ (extendPunct (f : punctured m → ℝ)) y (Pi.single j 1) :=
  Filter.eventually_of_mem (isOpen_punctured.mem_nhds hx) fun y hy => by
    rw [extendPunct_of_mem _ hy, puncturedPartial_apply]

/-- **The partial derivatives commute** (Schwarz). -/
theorem puncturedPartial_comm (i j : Fin m) (f : puncturedSmooth m) :
    puncturedPartial i (puncturedPartial j f) = puncturedPartial j (puncturedPartial i f) := by
  refine Subtype.ext <| funext fun x => ?_
  rw [puncturedPartial_apply, puncturedPartial_apply,
    (extendPunct_puncturedPartial_eventuallyEq j f x.2).fderiv_eq,
    (extendPunct_puncturedPartial_eventuallyEq i f x.2).fderiv_eq]
  have hc := (puncturedSmooth_contDiffOn f).contDiffAt (isOpen_punctured.mem_nhds x.2)
  have hd : DifferentiableAt ℝ (fderiv ℝ (extendPunct (f : punctured m → ℝ))) x :=
    (hc.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  rw [fderiv_clm_apply hd (differentiableAt_const _), fderiv_clm_apply hd
    (differentiableAt_const _)]
  simp only [fderiv_fun_const, Pi.zero_apply, ContinuousLinearMap.comp_zero, zero_add,
    ContinuousLinearMap.flip_apply]
  exact (hc.isSymmSndFDerivAt (by simp)) _ _

/-- The coordinate functions `xⱼ` off the origin. -/
def puncturedCoord (j : Fin m) : puncturedSmooth m :=
  ⟨fun x => (x : Fin m → ℝ) j, by
    change ContDiffOn ℝ ∞ _ _
    exact (contDiff_apply ℝ (fun _ => ℝ) j).contDiffOn.congr fun x hx =>
      extendPunct_of_mem _ hx⟩

theorem puncturedPartial_coord (i j : Fin m) :
    puncturedPartial i (puncturedCoord j) = if i = j then 1 else 0 := by
  refine Subtype.ext <| funext fun x => ?_
  have he : extendPunct (puncturedCoord j : punctured m → ℝ) =ᶠ[nhds (x : Fin m → ℝ)]
      fun y => y j :=
    Filter.eventually_of_mem (isOpen_punctured.mem_nhds x.2) fun y hy => by
      rw [extendPunct_of_mem _ hy]; rfl
  rw [puncturedPartial_apply, he.fderiv_eq,
    show fderiv ℝ (fun y : Fin m → ℝ => y j) x = ContinuousLinearMap.proj j from
      (hasFDerivAt_apply j _).fderiv]
  split_ifs with h
  · subst h; simp
  · simp [Ne.symm h]

theorem sum_sq_pos_of_mem_punctured {y : Fin m → ℝ} (hy : y ∈ punctured m) :
    0 < ∑ j, y j ^ 2 := by
  refine lt_of_le_of_ne (Finset.sum_nonneg fun j _ => sq_nonneg _) fun h => hy ?_
  funext j
  have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (y j)).1 h.symm j
    (Finset.mem_univ _)
  simpa using this

theorem contDiffOn_sqrt_sum_sq :
    ContDiffOn ℝ ∞ (fun y : Fin m → ℝ => Real.sqrt (∑ j, y j ^ 2)) (punctured m) :=
  ((ContDiff.sum fun j _ => (contDiff_apply ℝ (fun _ => ℝ) j).pow 2).contDiffOn.sqrt
    fun _ hy => (sum_sq_pos_of_mem_punctured hy).ne')

variable (m) in
/-- The Euclidean radius `r = √(∑ⱼ xⱼ²)` off the origin. -/
def puncturedRadius : puncturedSmooth m :=
  ⟨fun x => Real.sqrt (∑ j, (x : Fin m → ℝ) j ^ 2), by
    change ContDiffOn ℝ ∞ _ _
    exact contDiffOn_sqrt_sum_sq.congr fun y hy => by rw [extendPunct_of_mem _ hy]⟩

variable (m) in
/-- `r⁻¹` off the origin. -/
def puncturedRadiusInv : puncturedSmooth m :=
  ⟨fun x => (Real.sqrt (∑ j, (x : Fin m → ℝ) j ^ 2))⁻¹, by
    change ContDiffOn ℝ ∞ _ _
    exact (contDiffOn_sqrt_sum_sq.inv fun y hy =>
      (Real.sqrt_pos.2 (sum_sq_pos_of_mem_punctured hy)).ne').congr fun y hy => by
        rw [extendPunct_of_mem _ hy]; rfl⟩

variable (m) in
/-- **The smooth functions off the origin form a spherical frame.** -/
def puncturedFrame : SphericalFrame (puncturedSmooth m) m where
  d := puncturedPartial
  comm := puncturedPartial_comm
  X := puncturedCoord
  dX := puncturedPartial_coord
  r := puncturedRadius m
  rinv := puncturedRadiusInv m
  r_mul_rinv := Subtype.ext <| funext fun x =>
    mul_inv_cancel₀ (Real.sqrt_pos.2 (sum_sq_pos_of_mem_punctured x.2)).ne'
  r_mul_r := Subtype.ext <| funext fun x => by
    change Real.sqrt _ * Real.sqrt _ = ((∑ j, puncturedCoord j * puncturedCoord j :
      puncturedSmooth m) : punctured m → ℝ) x
    rw [Real.mul_self_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg _)]
    change _ = (puncturedSmooth m).val (∑ j, puncturedCoord j * puncturedCoord j) x
    rw [map_sum, Finset.sum_apply]
    simp only [map_mul, Pi.mul_apply, sq]
    rfl

/-! ## The operators at a point, through the derivative of `f` -/

/-- `∂ⱼf(x)`. -/
def pdAt (f : (Fin m → ℝ) → ℝ) (x : Fin m → ℝ) (j : Fin m) : ℝ := fderiv ℝ f x (Pi.single j 1)

/-- `|x| = √(∑ⱼ xⱼ²)`. -/
def radiusAt (x : Fin m → ℝ) : ℝ := Real.sqrt (∑ j, x j ^ 2)

/-- `∂_{ωⱼ}f(x) = r∂ⱼf(x) − ωⱼEf(x)`. -/
def angAt (f : (Fin m → ℝ) → ℝ) (x : Fin m → ℝ) (j : Fin m) : ℝ :=
  radiusAt x * pdAt f x j - x j / radiusAt x * ∑ i, x i * pdAt f x i

/-- `L_{jk}f(x) = xⱼ∂ₖf(x) − xₖ∂ⱼf(x)`. -/
def angMomAt (f : (Fin m → ℝ) → ℝ) (x : Fin m → ℝ) (j k : Fin m) : ℝ :=
  x j * pdAt f x k - x k * pdAt f x j

/-- A linear form on `ℝᵐ` in coordinates. -/
theorem clm_apply_eq_sum (L : (Fin m → ℝ) →L[ℝ] ℝ) (v : Fin m → ℝ) :
    L v = ∑ j, v j * L (Pi.single j 1) := by
  conv_lhs => rw [← Finset.univ_sum_single v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show Pi.single j (v j) = v j • (Pi.single j 1 : Fin m → ℝ) by
    rw [← Pi.single_smul, smul_eq_mul, mul_one], map_smul, smul_eq_mul]

/-- **[Bra24c, §8, p. 5264]: `E = r∂_r`**, `∂_r` the derivative along the ray:
`d/dt f(tx/|x|)|_{t=|x|} = |x|⁻¹∑ⱼ xⱼ∂ⱼf(x)`. -/
theorem hasDerivAt_ray {f : (Fin m → ℝ) → ℝ} {x : Fin m → ℝ} (hx : x ≠ 0)
    (hf : DifferentiableAt ℝ f x) :
    HasDerivAt (fun t : ℝ => f (t • (radiusAt x)⁻¹ • x))
      ((radiusAt x)⁻¹ * ∑ j, x j * pdAt f x j) (radiusAt x) := by
  have hr : radiusAt x ≠ 0 := (Real.sqrt_pos.2 (sum_sq_pos_of_mem_punctured hx)).ne'
  have hc : HasDerivAt (fun t : ℝ => t • (radiusAt x)⁻¹ • x) ((radiusAt x)⁻¹ • x) (radiusAt x) := by
    simpa using (hasDerivAt_id (radiusAt x)).smul_const ((radiusAt x)⁻¹ • x)
  have hx' : radiusAt x • (radiusAt x)⁻¹ • x = x := by rw [smul_smul, mul_inv_cancel₀ hr, one_smul]
  rw [← hx'] at hf
  have := hf.hasFDerivAt.comp_hasDerivAt (radiusAt x) hc
  rw [hx', clm_apply_eq_sum] at this
  refine this.congr_deriv ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by simp [pdAt]; ring

/-- The rotation by `θ` in the `(xⱼ, xₖ)`-plane (`CliffordAnalysis.planeRotation k j` in the
Clifford library). -/
def planeRotationCoord (j k : Fin m) (θ : ℝ) (x : Fin m → ℝ) : Fin m → ℝ :=
  x + ((Real.cos θ - 1) * x j - Real.sin θ * x k) • Pi.single j 1 +
    (Real.sin θ * x j + (Real.cos θ - 1) * x k) • Pi.single k 1

/-- **[Bra24c, §8, p. 5265]: `L_{jk} = ∂_{θ_{jk}}`**, with `xⱼ = r_{jk}cos θ_{jk}`,
`xₖ = r_{jk}sin θ_{jk}`: the derivative of `f` along the rotation in the `(xⱼ, xₖ)`-plane. -/
theorem hasDerivAt_planeRotationCoord {f : (Fin m → ℝ) → ℝ} {x : Fin m → ℝ}
    (hf : DifferentiableAt ℝ f x) (j k : Fin m) :
    HasDerivAt (fun θ => f (planeRotationCoord j k θ x)) (angMomAt f x j k) 0 := by
  have h1 := (((Real.hasDerivAt_cos 0).sub_const 1).mul_const (x j)).sub
    ((Real.hasDerivAt_sin 0).mul_const (x k))
  have h2 := ((Real.hasDerivAt_sin 0).mul_const (x j)).add
    (((Real.hasDerivAt_cos 0).sub_const 1).mul_const (x k))
  have hc := ((hasDerivAt_const (0 : ℝ) x).add (h1.smul_const (Pi.single j 1 : Fin m → ℝ))).add
    (h2.smul_const (Pi.single k 1 : Fin m → ℝ))
  have hc' : HasDerivAt (fun θ => planeRotationCoord j k θ x) _ 0 := hc
  have h0 : planeRotationCoord j k 0 x = x := by simp [planeRotationCoord]
  rw [← h0] at hf
  have := hf.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hc'
  rw [h0] at this
  refine this.congr_deriv ?_
  simp only [Real.sin_zero, Real.cos_zero, neg_zero, zero_mul, one_mul, zero_sub,
    zero_add, add_zero, map_add, map_smul, smul_eq_mul, angMomAt, pdAt]
  ring

/-! ## The frame of the smooth functions, at a point -/

/-- The value at a point off the origin, an algebra map. -/
def puncturedEval (x : punctured m) : puncturedSmooth m →ₐ[ℝ] ℝ :=
  (Pi.evalAlgHom ℝ (fun _ : punctured m => ℝ) x).comp (puncturedSmooth m).val

theorem puncturedEval_apply (x : punctured m) (f : puncturedSmooth m) :
    puncturedEval x f = (f : punctured m → ℝ) x := rfl

/-- **[Bra24c, §8, p. 5264]: `E = r∂_r`** for the smooth functions off the origin, `∂_r = r⁻¹E` being
the derivative along the ray. -/
theorem hasDerivAt_ray_radial (f : puncturedSmooth m) (x : punctured m) :
    HasDerivAt (fun t : ℝ => extendPunct (f : punctured m → ℝ) (t • (radiusAt (x : Fin m → ℝ))⁻¹ •
      (x : Fin m → ℝ))) (puncturedEval x ((puncturedFrame m).radial f))
        (radiusAt (x : Fin m → ℝ)) := by
  refine (hasDerivAt_ray x.2 (puncturedSmooth_differentiableAt f x.2)).congr_deriv ?_
  simp only [SphericalFrame.radial, SphericalFrame.euler, map_mul, map_sum]
  rfl

/-- **[Bra24c, §8, p. 5265]: `L_{jk} = ∂_{θ_{jk}}`** for the smooth functions off the origin. -/
theorem hasDerivAt_planeRotationCoord_angMom (f : puncturedSmooth m) (x : punctured m) (j k : Fin m) :
    HasDerivAt (fun θ => extendPunct (f : punctured m → ℝ) (planeRotationCoord j k θ x))
      (puncturedEval x ((puncturedFrame m).angMom j k f)) 0 := by
  refine (hasDerivAt_planeRotationCoord (puncturedSmooth_differentiableAt f x.2) j k).congr_deriv ?_
  simp only [SphericalFrame.angMom, map_sub, map_mul]
  rfl

/-- **[Bra18, §5, p. 16], `m = 2`: `Δ* = ∂_θ²`**: `L₁₂ = ∂_θ` along the rotation in the plane, and
`Δ* = L₁₂²` is the derivative along it of `L₁₂f`. -/
theorem hasDerivAt_planeRotationCoord_lapBeltrami_two (f : puncturedSmooth 2) (x : punctured 2) :
    HasDerivAt (fun θ => extendPunct (f : punctured 2 → ℝ) (planeRotationCoord 0 1 θ x))
        (puncturedEval x ((puncturedFrame 2).angMom 0 1 f)) 0 ∧
      HasDerivAt (fun θ => extendPunct ((puncturedFrame 2).angMom 0 1 f : punctured 2 → ℝ)
        (planeRotationCoord 0 1 θ x)) (puncturedEval x ((puncturedFrame 2).lapBeltrami f)) 0 := by
  rw [(puncturedFrame 2).lapBeltrami_two]
  exact ⟨hasDerivAt_planeRotationCoord_angMom f x 0 1,
    hasDerivAt_planeRotationCoord_angMom _ x 0 1⟩

/-! ## Dimension 2: polar coordinates -/

/-- `(r, θ) ↦ (r cos θ, r sin θ)`. -/
def polarTwo (r θ : ℝ) : Fin 2 → ℝ := ![r * Real.cos θ, r * Real.sin θ]

theorem polarTwo_zero (r θ : ℝ) : polarTwo r θ 0 = r * Real.cos θ := rfl

theorem polarTwo_one (r θ : ℝ) : polarTwo r θ 1 = r * Real.sin θ := rfl

theorem radiusAt_polarTwo {r : ℝ} (hr : 0 < r) (θ : ℝ) : radiusAt (polarTwo r θ) = r := by
  rw [radiusAt, Fin.sum_univ_two, polarTwo_zero, polarTwo_one,
    show (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 by
      linear_combination r ^ 2 * Real.cos_sq_add_sin_sq θ, Real.sqrt_sq hr.le]

/-- **[Bra24c, §8, p. 5263], `m = 2`: `(∂_r, r⁻¹∂_θ) = A₂(∂_{x₁}, ∂_{x₂})`**, `A₂` the rotation
`[[cos θ, sin θ], [−sin θ, cos θ]]`: the derivatives of `f(r cos θ, r sin θ)` in `r` and `θ`. -/
theorem hasDerivAt_polarTwo {f : (Fin 2 → ℝ) → ℝ} {r θ : ℝ}
    (hf : DifferentiableAt ℝ f (polarTwo r θ)) :
    HasDerivAt (fun s => f (polarTwo s θ))
        (Real.cos θ * pdAt f (polarTwo r θ) 0 + Real.sin θ * pdAt f (polarTwo r θ) 1) r ∧
      HasDerivAt (fun t => f (polarTwo r t))
        (r * (-Real.sin θ * pdAt f (polarTwo r θ) 0 + Real.cos θ * pdAt f (polarTwo r θ) 1))
          θ := by
  constructor
  · have hc : HasDerivAt (fun s => polarTwo s θ) ![Real.cos θ, Real.sin θ] r := by
      refine hasDerivAt_pi.2 fun i => ?_
      fin_cases i
      · simpa [polarTwo] using (hasDerivAt_id r).mul_const (Real.cos θ)
      · simpa [polarTwo] using (hasDerivAt_id r).mul_const (Real.sin θ)
    have := hf.hasFDerivAt.comp_hasDerivAt r hc
    rw [clm_apply_eq_sum, Fin.sum_univ_two] at this
    refine this.congr_deriv ?_
    simp [pdAt]
  · have hc : HasDerivAt (fun t => polarTwo r t) ![-(r * Real.sin θ), r * Real.cos θ] θ := by
      refine hasDerivAt_pi.2 fun i => ?_
      fin_cases i
      · simpa [polarTwo] using (Real.hasDerivAt_cos θ).const_mul r
      · simpa [polarTwo] using (Real.hasDerivAt_sin θ).const_mul r
    have := hf.hasFDerivAt.comp_hasDerivAt θ hc
    rw [clm_apply_eq_sum, Fin.sum_univ_two] at this
    refine this.congr_deriv ?_
    simp [pdAt]; ring

/-- **[Bra24c, §8, p. 5263], `m = 2`**: `∂_{ω₁} = −sin θ ∂_θ`, `∂_{ω₂} = cos θ ∂_θ`, with
`∂_θ = r(−sin θ ∂_{x₁} + cos θ ∂_{x₂})`. -/
theorem angAt_polarTwo (f : (Fin 2 → ℝ) → ℝ) {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    angAt f (polarTwo r θ) 0 = -Real.sin θ *
        (r * (-Real.sin θ * pdAt f (polarTwo r θ) 0 + Real.cos θ * pdAt f (polarTwo r θ) 1)) ∧
      angAt f (polarTwo r θ) 1 = Real.cos θ *
        (r * (-Real.sin θ * pdAt f (polarTwo r θ) 0 + Real.cos θ * pdAt f (polarTwo r θ) 1)) := by
  have h0 : r * Real.cos θ / r = Real.cos θ := mul_div_cancel_left₀ _ hr.ne'
  have h1 : r * Real.sin θ / r = Real.sin θ := mul_div_cancel_left₀ _ hr.ne'
  simp only [angAt, radiusAt_polarTwo hr, Fin.sum_univ_two, polarTwo_zero, polarTwo_one, h0, h1]
  constructor
  · linear_combination (-(r * pdAt f (polarTwo r θ) 0)) * Real.cos_sq_add_sin_sq θ
  · linear_combination (-(r * pdAt f (polarTwo r θ) 1)) * Real.cos_sq_add_sin_sq θ

/-- **[Bra24c, §8, p. 5265], `m = 2`: `L₁₂ = ∂_θ`**. -/
theorem angMomAt_polarTwo (f : (Fin 2 → ℝ) → ℝ) (r θ : ℝ) :
    angMomAt f (polarTwo r θ) 0 1 =
      r * (-Real.sin θ * pdAt f (polarTwo r θ) 0 + Real.cos θ * pdAt f (polarTwo r θ) 1) := by
  rw [angMomAt, polarTwo_zero, polarTwo_one]; ring

/-! ## Dimension 3: spherical coordinates -/

/-- `(r, θ, φ) ↦ (r sin θ cos φ, r sin θ sin φ, r cos θ)`. -/
def sphThree (r θ φ : ℝ) : Fin 3 → ℝ :=
  ![r * Real.sin θ * Real.cos φ, r * Real.sin θ * Real.sin φ, r * Real.cos θ]

theorem sphThree_zero (r θ φ : ℝ) : sphThree r θ φ 0 = r * Real.sin θ * Real.cos φ := rfl

theorem sphThree_one (r θ φ : ℝ) : sphThree r θ φ 1 = r * Real.sin θ * Real.sin φ := rfl

theorem sphThree_two (r θ φ : ℝ) : sphThree r θ φ 2 = r * Real.cos θ := rfl

theorem radiusAt_sphThree {r : ℝ} (hr : 0 < r) (θ φ : ℝ) : radiusAt (sphThree r θ φ) = r := by
  rw [radiusAt, Fin.sum_univ_three, sphThree_zero, sphThree_one, sphThree_two,
    show (r * Real.sin θ * Real.cos φ) ^ 2 + (r * Real.sin θ * Real.sin φ) ^ 2 +
      (r * Real.cos θ) ^ 2 = r ^ 2 by
      linear_combination (r ^ 2 * Real.sin θ ^ 2) * Real.cos_sq_add_sin_sq φ +
        r ^ 2 * Real.sin_sq_add_cos_sq θ, Real.sqrt_sq hr.le]

/-- **[Bra24c, §8, p. 5263], `m = 3`: `(∂_r, r⁻¹∂_θ, (r sin θ)⁻¹∂_φ) = A₃(∂_{x₁}, ∂_{x₂}, ∂_{x₃})`**,
`A₃ = [[sin θ cos φ, sin θ sin φ, cos θ], [cos θ cos φ, cos θ sin φ, −sin θ], [−sin φ, cos φ, 0]]`:
the derivatives of `f(r sin θ cos φ, r sin θ sin φ, r cos θ)` in `r`, `θ` and `φ`. -/
theorem hasDerivAt_sphThree {f : (Fin 3 → ℝ) → ℝ} {r θ φ : ℝ}
    (hf : DifferentiableAt ℝ f (sphThree r θ φ)) :
    HasDerivAt (fun s => f (sphThree s θ φ))
        (Real.sin θ * Real.cos φ * pdAt f (sphThree r θ φ) 0 +
          Real.sin θ * Real.sin φ * pdAt f (sphThree r θ φ) 1 +
            Real.cos θ * pdAt f (sphThree r θ φ) 2) r ∧
      HasDerivAt (fun t => f (sphThree r t φ))
        (r * (Real.cos θ * Real.cos φ * pdAt f (sphThree r θ φ) 0 +
          Real.cos θ * Real.sin φ * pdAt f (sphThree r θ φ) 1 -
            Real.sin θ * pdAt f (sphThree r θ φ) 2)) θ ∧
      HasDerivAt (fun u => f (sphThree r θ u))
        (r * Real.sin θ * (-Real.sin φ * pdAt f (sphThree r θ φ) 0 +
          Real.cos φ * pdAt f (sphThree r θ φ) 1)) φ := by
  refine ⟨?_, ?_, ?_⟩
  · have hc : HasDerivAt (fun s => sphThree s θ φ)
        ![Real.sin θ * Real.cos φ, Real.sin θ * Real.sin φ, Real.cos θ] r := by
      refine hasDerivAt_pi.2 fun i => ?_
      fin_cases i
      · simpa [sphThree, mul_assoc] using (hasDerivAt_id r).mul_const (Real.sin θ * Real.cos φ)
      · simpa [sphThree, mul_assoc] using (hasDerivAt_id r).mul_const (Real.sin θ * Real.sin φ)
      · simpa [sphThree] using (hasDerivAt_id r).mul_const (Real.cos θ)
    have := hf.hasFDerivAt.comp_hasDerivAt r hc
    rw [clm_apply_eq_sum, Fin.sum_univ_three] at this
    refine this.congr_deriv ?_
    simp [pdAt]
  · have hc : HasDerivAt (fun t => sphThree r t φ)
        ![r * Real.cos θ * Real.cos φ, r * Real.cos θ * Real.sin φ, -(r * Real.sin θ)] θ := by
      refine hasDerivAt_pi.2 fun i => ?_
      fin_cases i
      · simpa [sphThree] using ((Real.hasDerivAt_sin θ).const_mul r).mul_const (Real.cos φ)
      · simpa [sphThree] using ((Real.hasDerivAt_sin θ).const_mul r).mul_const (Real.sin φ)
      · simpa [sphThree] using (Real.hasDerivAt_cos θ).const_mul r
    have := hf.hasFDerivAt.comp_hasDerivAt θ hc
    rw [clm_apply_eq_sum, Fin.sum_univ_three] at this
    refine this.congr_deriv ?_
    simp [pdAt]; ring
  · have hc : HasDerivAt (fun u => sphThree r θ u)
        ![-(r * Real.sin θ * Real.sin φ), r * Real.sin θ * Real.cos φ, 0] φ := by
      refine hasDerivAt_pi.2 fun i => ?_
      fin_cases i
      · simpa [sphThree] using (Real.hasDerivAt_cos φ).const_mul (r * Real.sin θ)
      · simpa [sphThree] using (Real.hasDerivAt_sin φ).const_mul (r * Real.sin θ)
      · simpa [sphThree] using hasDerivAt_const φ (r * Real.cos θ)
    have := hf.hasFDerivAt.comp_hasDerivAt φ hc
    rw [clm_apply_eq_sum, Fin.sum_univ_three] at this
    refine this.congr_deriv ?_
    simp [pdAt]; ring

/-- `∂_r` of `f` in polar coordinates, `(cos θ ∂₁ + sin θ ∂₂)f`. -/
def radialDerivTwo (f : (Fin 2 → ℝ) → ℝ) (r θ : ℝ) : ℝ :=
  Real.cos θ * pdAt f (polarTwo r θ) 0 + Real.sin θ * pdAt f (polarTwo r θ) 1

/-- `∂_θ` of `f` in polar coordinates, `r(−sin θ ∂₁ + cos θ ∂₂)f`. -/
def thetaDerivTwo (f : (Fin 2 → ℝ) → ℝ) (r θ : ℝ) : ℝ :=
  r * (-Real.sin θ * pdAt f (polarTwo r θ) 0 + Real.cos θ * pdAt f (polarTwo r θ) 1)

/-- `∂_r` of `f` in spherical coordinates, `(sin θ cos φ ∂₁ + sin θ sin φ ∂₂ + cos θ ∂₃)f`. -/
def radialDerivThree (f : (Fin 3 → ℝ) → ℝ) (r θ φ : ℝ) : ℝ :=
  Real.sin θ * Real.cos φ * pdAt f (sphThree r θ φ) 0 +
    Real.sin θ * Real.sin φ * pdAt f (sphThree r θ φ) 1 + Real.cos θ * pdAt f (sphThree r θ φ) 2

/-- `∂_θ` of `f` in spherical coordinates, `r(cos θ cos φ ∂₁ + cos θ sin φ ∂₂ − sin θ ∂₃)f`. -/
def thetaDerivThree (f : (Fin 3 → ℝ) → ℝ) (r θ φ : ℝ) : ℝ :=
  r * (Real.cos θ * Real.cos φ * pdAt f (sphThree r θ φ) 0 +
    Real.cos θ * Real.sin φ * pdAt f (sphThree r θ φ) 1 - Real.sin θ * pdAt f (sphThree r θ φ) 2)

/-- `∂_φ` of `f` in spherical coordinates, `r sin θ(−sin φ ∂₁ + cos φ ∂₂)f`. -/
def phiDerivThree (f : (Fin 3 → ℝ) → ℝ) (r θ φ : ℝ) : ℝ :=
  r * Real.sin θ * (-Real.sin φ * pdAt f (sphThree r θ φ) 0 +
    Real.cos φ * pdAt f (sphThree r θ φ) 1)

/-- **[Bra24c, §8, p. 5264], `m = 3`**: `∂_{ω₁} = cos θ cos φ ∂_θ − sin φ (1/sin θ)∂_φ`,
`∂_{ω₂} = cos θ sin φ ∂_θ + cos φ (1/sin θ)∂_φ`, `∂_{ω₃} = −sin θ ∂_θ`. -/
theorem angAt_sphThree (f : (Fin 3 → ℝ) → ℝ) {r : ℝ} (hr : 0 < r) (θ φ : ℝ)
    (hs : Real.sin θ ≠ 0) :
    angAt f (sphThree r θ φ) 0 = Real.cos θ * Real.cos φ * thetaDerivThree f r θ φ -
        Real.sin φ * ((Real.sin θ)⁻¹ * phiDerivThree f r θ φ) ∧
      angAt f (sphThree r θ φ) 1 = Real.cos θ * Real.sin φ * thetaDerivThree f r θ φ +
        Real.cos φ * ((Real.sin θ)⁻¹ * phiDerivThree f r θ φ) ∧
      angAt f (sphThree r θ φ) 2 = -Real.sin θ * thetaDerivThree f r θ φ := by
  have hr' := hr.ne'
  have e0 : sphThree r θ φ 0 / r = Real.sin θ * Real.cos φ := by
    rw [sphThree_zero]; field_simp
  have e1 : sphThree r θ φ 1 / r = Real.sin θ * Real.sin φ := by
    rw [sphThree_one]; field_simp
  have e2 : sphThree r θ φ 2 / r = Real.cos θ := by
    rw [sphThree_two]; field_simp
  have hΦ : (Real.sin θ)⁻¹ * phiDerivThree f r θ φ =
      r * (-Real.sin φ * pdAt f (sphThree r θ φ) 0 + Real.cos φ * pdAt f (sphThree r θ φ) 1) := by
    rw [phiDerivThree]; field_simp
  rw [hΦ]
  simp only [angAt, radiusAt_sphThree hr, Fin.sum_univ_three, e0, e1, e2]
  simp only [sphThree_zero, sphThree_one, sphThree_two, thetaDerivThree]
  set P0 := pdAt f (sphThree r θ φ) 0
  set P1 := pdAt f (sphThree r θ φ) 1
  set P2 := pdAt f (sphThree r θ φ) 2
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (-(r * P0) * Real.cos φ ^ 2 - r * P1 * Real.cos φ * Real.sin φ) *
      Real.sin_sq_add_cos_sq θ + (-(r * P0)) * Real.cos_sq_add_sin_sq φ
  · linear_combination (-(r * P1) * Real.sin φ ^ 2 - r * P0 * Real.cos φ * Real.sin φ) *
      Real.sin_sq_add_cos_sq θ + (-(r * P1)) * Real.cos_sq_add_sin_sq φ
  · linear_combination (-(r * P2)) * Real.sin_sq_add_cos_sq θ

/-- **[Bra24c, §8, p. 5265], `m = 3`**: `L₁₂ = ∂_φ`, `L₁₃ = cot θ sin φ ∂_φ − cos φ ∂_θ`,
`L₂₃ = −(sin φ ∂_θ + cot θ cos φ ∂_φ)`, so that
`Γ = e₂e₃(sin φ ∂_θ + cot θ cos φ ∂_φ) + e₃e₁(cot θ sin φ ∂_φ − cos φ ∂_θ) + e₁e₂(−∂_φ)`. -/
theorem angMomAt_sphThree (f : (Fin 3 → ℝ) → ℝ) (r θ φ : ℝ) (hs : Real.sin θ ≠ 0) :
    angMomAt f (sphThree r θ φ) 0 1 = phiDerivThree f r θ φ ∧
      angMomAt f (sphThree r θ φ) 0 2 = Real.cos θ / Real.sin θ * Real.sin φ *
        phiDerivThree f r θ φ - Real.cos φ * thetaDerivThree f r θ φ ∧
      angMomAt f (sphThree r θ φ) 1 2 = -(Real.sin φ * thetaDerivThree f r θ φ +
        Real.cos θ / Real.sin θ * Real.cos φ * phiDerivThree f r θ φ) := by
  have hq : ∀ c X : ℝ, Real.cos θ / Real.sin θ * c * (r * Real.sin θ * X) =
      Real.cos θ * c * r * X := fun c X => by field_simp
  simp only [phiDerivThree, hq]
  simp only [angMomAt, sphThree_zero, sphThree_one, sphThree_two, thetaDerivThree]
  set P0 := pdAt f (sphThree r θ φ) 0
  set P1 := pdAt f (sphThree r θ φ) 1
  set P2 := pdAt f (sphThree r θ φ) 2
  refine ⟨by ring, ?_, ?_⟩
  · linear_combination (r * Real.cos θ * P0) * Real.cos_sq_add_sin_sq φ
  · linear_combination (r * Real.cos θ * P1) * Real.cos_sq_add_sin_sq φ

end ClassicalAnalysis
