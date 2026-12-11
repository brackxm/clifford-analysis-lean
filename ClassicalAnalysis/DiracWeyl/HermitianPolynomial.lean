/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.DiracWeyl.HermitianSphericalMonogenic
public import ClassicalAnalysis.PotentialTheory.HermitianFischer
public import Mathlib.RingTheory.Flat.Basic

/-!
# Polynomials in `z`, `z^c` with values in an algebra, a Hermitean Dirac–Weyl system

The polynomials on `ℝ^{2n} = ℂⁿ` are the polynomials in the independent variables
`zⱼ = xⱼ + i yⱼ`, `zⱼᶜ = xⱼ − i yⱼ` (`ℂ[x, y] = ℂ[z, z^c]`). Here they are
`MvPolynomial (Fin (n + n)) ℂ`, the variable `castAdd j` standing for `zⱼ` and `natAdd j` for
`zⱼᶜ`, and the polynomials with values in a complex algebra `A` are
`HPoly A n = ℂ[z, z^c] ⊗ A`:

* `hPolyWeyl` — the real coordinates `xⱼ = ½(zⱼ + zⱼᶜ)`, `yⱼ = (zⱼ − zⱼᶜ)/(2i)` and the
  derivatives `∂_{xⱼ} = ∂_{zⱼ} + ∂_{zⱼᶜ}`, `∂_{yⱼ} = i(∂_{zⱼ} − ∂_{zⱼᶜ})`, a Weyl system on
  `ℂ[z, z^c]`;
* `hPolyDW 𝔊` — with anticommuting square roots `𝔊` of `−1` in `A` acting on the left, a
  Dirac–Weyl system on `HPoly A n`, so the Hermitean operators of
  `ClassicalAnalysis/DiracWeyl/HermitianDiracWeyl.lean` act on it: `zⱼ`, `zⱼᶜ` are the
  multiplications by the variables, `∂_{zⱼ}`, `∂_{zⱼᶜ}` the partial derivatives
  (`zCoord_hPolyDW`, `dz_hPolyDW`, …);
* `hPolyHom k l` — **the homogeneous polynomials of degree `(k, l)`**, the span of the
  `z^α (z^c)^β a` with `|α| = k`, `|β| = l` (`⊥` for `k < 0` or `l < 0`), finite-dimensional
  when `A` is; `z`, `z†`, `∂_z`, `∂_z†` shift the degree (`hz_mem_hPolyHom`, …), and `E_z`, `E_{z†}`
  act on it as `k`, `l` (`hEuler_hPolyDW_of_mem`, `hEulerDagger_hPolyDW_of_mem`);
* `hNormSq_hPolyDW_injective` — **`|z|²` is injective** for `n ≥ 1`.

Clifford-free. See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MvPolynomial TensorProduct

namespace ClassicalAnalysis

open CliffordGens (castAdd_ne_natAdd natAdd_ne_castAdd castAdd_eq_castAdd_iff)

variable {n : ℕ}

/-! ## The Weyl system on `ℂ[z, z^c]` -/

/-- The polynomials in `zⱼ = X (castAdd j)` and `zⱼᶜ = X (natAdd j)`. -/
abbrev HZPoly (n : ℕ) := MvPolynomial (Fin (n + n)) ℂ

/-- Multiplication by the variable `a`. -/
def zVarMul (a : Fin (n + n)) : Module.End ℂ (HZPoly n) := LinearMap.mulLeft ℂ (X a)

/-- The partial derivative in the variable `a`. -/
def zVarDer (a : Fin (n + n)) : Module.End ℂ (HZPoly n) := (pderiv a).toLinearMap

theorem zVarMul_apply (a : Fin (n + n)) (p : HZPoly n) : zVarMul a p = X a * p := rfl

theorem zVarDer_apply (a : Fin (n + n)) (p : HZPoly n) : zVarDer a p = pderiv a p := rfl

private theorem zVarDer_mul_zVarMul (a b : Fin (n + n)) :
    zVarDer a * zVarMul b = zVarMul b * zVarDer a + if a = b then 1 else 0 := by
  classical
  refine LinearMap.ext fun p => ?_
  simp only [mul_apply_eq_comp, LinearMap.add_apply, zVarDer_apply, zVarMul_apply,
    Derivation.leibniz, pderiv_X, smul_eq_mul]
  split_ifs with h
  · subst h; simp [add_comm]
  · simp [Ne.symm h]

private theorem zVarMul_comm (a b : Fin (n + n)) : zVarMul a * zVarMul b = zVarMul b * zVarMul a :=
  LinearMap.ext fun p => by simp [zVarMul_apply, mul_left_comm]

theorem zVarDer_comm (a b : Fin (n + n)) : zVarDer a * zVarDer b = zVarDer b * zVarDer a := by
  change polyPDerivEnd ℂ (n + n) a * polyPDerivEnd ℂ (n + n) b =
    polyPDerivEnd ℂ (n + n) b * polyPDerivEnd ℂ (n + n) a
  by_cases h : polyPDerivEnd ℂ (n + n) a = polyPDerivEnd ℂ (n + n) b
  · rw [h]
  · exact polyPDerivEnd_pairwise ⟨a, rfl⟩ ⟨b, rfl⟩ h

/-- The real coordinates: `xⱼ = ½(zⱼ + zⱼᶜ)`, `yⱼ = −(i/2)(zⱼ − zⱼᶜ)`. -/
def hPolyX : Fin (n + n) → Module.End ℂ (HZPoly n) :=
  Fin.addCases (fun j => (1 / 2 : ℂ) • (zVarMul (Fin.castAdd n j) + zVarMul (Fin.natAdd n j)))
    (fun j => (-Complex.I / 2) • (zVarMul (Fin.castAdd n j) - zVarMul (Fin.natAdd n j)))

/-- The real derivatives: `∂_{xⱼ} = ∂_{zⱼ} + ∂_{zⱼᶜ}`, `∂_{yⱼ} = i(∂_{zⱼ} − ∂_{zⱼᶜ})`. -/
def hPolyD : Fin (n + n) → Module.End ℂ (HZPoly n) :=
  Fin.addCases (fun j => zVarDer (Fin.castAdd n j) + zVarDer (Fin.natAdd n j))
    (fun j => Complex.I • (zVarDer (Fin.castAdd n j) - zVarDer (Fin.natAdd n j)))

private theorem zVarDer_commute (a b : Fin (n + n)) : Commute (zVarDer a) (zVarDer b) := zVarDer_comm a b

private theorem zVarMul_commute (a b : Fin (n + n)) : Commute (zVarMul a) (zVarMul b) := zVarMul_comm a b

theorem hPolyD_commute (a b : Fin (n + n)) : Commute (hPolyD a) (hPolyD b) := by
  have h := zVarDer_commute (n := n)
  refine Fin.addCases (fun j => ?_) (fun j => ?_) a <;> refine Fin.addCases (fun k => ?_) (fun k => ?_) b <;>
    simp only [hPolyD, Fin.addCases_left, Fin.addCases_right]
  · exact ((h _ _).add_right (h _ _)).add_left ((h _ _).add_right (h _ _))
  · exact (((h _ _).sub_right (h _ _)).add_left ((h _ _).sub_right (h _ _))).smul_right _
  · exact (((h _ _).add_right (h _ _)).sub_left ((h _ _).add_right (h _ _))).smul_left _
  · exact ((((h _ _).sub_right (h _ _)).sub_left ((h _ _).sub_right (h _ _))).smul_left _).smul_right _

theorem hPolyX_commute (a b : Fin (n + n)) : Commute (hPolyX a) (hPolyX b) := by
  have h := zVarMul_commute (n := n)
  refine Fin.addCases (fun j => ?_) (fun j => ?_) a <;> refine Fin.addCases (fun k => ?_) (fun k => ?_) b <;>
    simp only [hPolyX, Fin.addCases_left, Fin.addCases_right]
  · exact ((((h _ _).add_right (h _ _)).add_left ((h _ _).add_right (h _ _))).smul_left _).smul_right _
  · exact ((((h _ _).sub_right (h _ _)).add_left ((h _ _).sub_right (h _ _))).smul_left _).smul_right _
  · exact ((((h _ _).add_right (h _ _)).sub_left ((h _ _).add_right (h _ _))).smul_left _).smul_right _
  · exact ((((h _ _).sub_right (h _ _)).sub_left ((h _ _).sub_right (h _ _))).smul_left _).smul_right _

theorem hPolyD_mul_hPolyX (a b : Fin (n + n)) :
    hPolyD a * hPolyX b = hPolyX b * hPolyD a + if a = b then 1 else 0 := by
  have hc := castAdd_eq_castAdd_iff (n := n)
  have hd : ∀ j k : Fin n, (Fin.natAdd n j = Fin.natAdd n k) ↔ j = k := fun j k => Fin.natAdd_inj n
  refine Fin.addCases (fun j => ?_) (fun j => ?_) a <;> refine Fin.addCases (fun k => ?_) (fun k => ?_) b <;>
    simp only [hPolyD, hPolyX, Fin.addCases_left, Fin.addCases_right, mul_add, add_mul, mul_sub,
      sub_mul, smul_mul_assoc, mul_smul_comm, smul_add, smul_sub, zVarDer_mul_zVarMul, hc, hd,
      castAdd_ne_natAdd, natAdd_ne_castAdd, ite_false, add_zero] <;>
    split_ifs <;> match_scalars <;> first | ring1 | (ring_nf; simp [Complex.I_sq])

variable (n) in
/-- **The real coordinates and derivatives on `ℂ[z, z^c]`**, a Weyl system. -/
def hPolyWeyl : WeylSystem (Module.End ℂ (HZPoly n)) (n + n) where
  D := hPolyD
  X := hPolyX
  D_comm i j := (hPolyD_commute i j).eq
  X_comm i j := (hPolyX_commute i j).eq
  D_X := hPolyD_mul_hPolyX

/-! ## Polynomials with values in an algebra -/

/-- **The polynomials in `z`, `z^c` with values in `A`**: `ℂ[z, z^c] ⊗ A`. -/
abbrev HPoly (A : Type*) [Ring A] [Algebra ℂ A] (n : ℕ) := HZPoly n ⊗[ℂ] A

/-- A scalar operator acting on the polynomial factor. -/
def hzPolyOp (A : Type*) [Ring A] [Algebra ℂ A] (T : Module.End ℂ (HZPoly n)) :
    Module.End ℂ (HPoly A n) :=
  T.rTensor A

variable {A : Type*} [Ring A] [Algebra ℂ A]

/-- Left multiplication of the values by `a ∈ A`. -/
def coefOp (a : A) : Module.End ℂ (HPoly A n) := (LinearMap.mulLeft ℂ a).lTensor (HZPoly n)

theorem hzPolyOp_mul (S T : Module.End ℂ (HZPoly n)) : hzPolyOp A (S * T) = hzPolyOp A S * hzPolyOp A T :=
  LinearMap.rTensor_mul A S T

theorem hzPolyOp_add (S T : Module.End ℂ (HZPoly n)) : hzPolyOp A (S + T) = hzPolyOp A S + hzPolyOp A T :=
  map_add (LinearMap.rTensorHom A) S T

theorem hzPolyOp_sub (S T : Module.End ℂ (HZPoly n)) : hzPolyOp A (S - T) = hzPolyOp A S - hzPolyOp A T :=
  map_sub (LinearMap.rTensorHom A) S T

theorem hzPolyOp_smul (c : ℂ) (T : Module.End ℂ (HZPoly n)) : hzPolyOp A (c • T) = c • hzPolyOp A T :=
  map_smul (LinearMap.rTensorHom A) c T

theorem hzPolyOp_sum {ι : Type*} (s : Finset ι) (T : ι → Module.End ℂ (HZPoly n)) :
    hzPolyOp A (∑ i ∈ s, T i) = ∑ i ∈ s, hzPolyOp A (T i) :=
  map_sum (LinearMap.rTensorHom A) T s

theorem hzPolyOp_one : hzPolyOp A (1 : Module.End ℂ (HZPoly n)) = 1 := LinearMap.rTensor_id _ _

theorem hzPolyOp_zero : hzPolyOp A (0 : Module.End ℂ (HZPoly n)) = 0 := map_zero (LinearMap.rTensorHom A)

theorem hzPolyOp_tmul (T : Module.End ℂ (HZPoly n)) (p : HZPoly n) (a : A) :
    hzPolyOp A T (p ⊗ₜ a) = T p ⊗ₜ a := rfl

theorem coefOp_tmul (b : A) (p : HZPoly n) (a : A) : coefOp b (p ⊗ₜ a) = p ⊗ₜ (b * a) := rfl

theorem coefOp_mul (a b : A) : coefOp (n := n) (a * b) = coefOp a * coefOp b :=
  TensorProduct.ext' fun p x => by simp [coefOp_tmul, mul_assoc]

theorem coefOp_add (a b : A) : coefOp (n := n) (a + b) = coefOp a + coefOp b :=
  TensorProduct.ext' fun p x => by simp [coefOp_tmul, add_mul, tmul_add]

theorem coefOp_smul (c : ℂ) (a : A) : coefOp (n := n) (c • a) = c • coefOp a :=
  TensorProduct.ext' fun p x => by simp [coefOp_tmul, tmul_smul]

theorem coefOp_neg (a : A) : coefOp (n := n) (-a) = -coefOp a :=
  TensorProduct.ext' fun p x => by simp [coefOp_tmul, tmul_neg]

theorem coefOp_one : coefOp (n := n) (1 : A) = 1 :=
  TensorProduct.ext' fun p x => by simp [coefOp_tmul]

theorem coefOp_sum {ι : Type*} (s : Finset ι) (a : ι → A) :
    coefOp (n := n) (∑ i ∈ s, a i) = ∑ i ∈ s, coefOp (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coefOp]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, coefOp_add, ih]

theorem coefOp_commute_polyOp (a : A) (T : Module.End ℂ (HZPoly n)) :
    coefOp a * hzPolyOp A T = hzPolyOp A T * coefOp a := by
  rw [coefOp, hzPolyOp, Module.End.mul_eq_comp, Module.End.mul_eq_comp, LinearMap.lTensor_comp_rTensor,
    LinearMap.rTensor_comp_lTensor]

/-- **The Dirac–Weyl system of `A`-valued polynomials in `z`, `z^c`**, `𝔊` acting on the values. -/
def hPolyDW (𝔊 : CliffordGens A (n + n)) : DiracWeylSystem (Module.End ℂ (HPoly A n)) (n + n) where
  D i := hzPolyOp A (hPolyD i)
  X i := hzPolyOp A (hPolyX i)
  D_comm i j := by rw [← hzPolyOp_mul, ← hzPolyOp_mul, (hPolyD_commute i j).eq]
  X_comm i j := by rw [← hzPolyOp_mul, ← hzPolyOp_mul, (hPolyX_commute i j).eq]
  D_X i j := by
    rw [← hzPolyOp_mul, ← hzPolyOp_mul, hPolyD_mul_hPolyX, hzPolyOp_add]
    split_ifs
    · rw [hzPolyOp_one]
    · rw [hzPolyOp_zero]
  G i := coefOp (𝔊.G i)
  G_D i j := coefOp_commute_polyOp _ _
  G_X i j := coefOp_commute_polyOp _ _
  G_sq i := by rw [← coefOp_mul, 𝔊.G_sq, coefOp_neg, coefOp_one]
  G_anticomm i j h := by rw [← coefOp_mul, 𝔊.G_anticomm i j h, coefOp_neg, coefOp_mul]

variable (𝔊 : CliffordGens A (n + n))

private theorem hPolyDW_vecG (u : Fin (n + n) → ℂ) : (hPolyDW 𝔊).vecG u = coefOp (𝔊.vecG u) := by
  simp only [DiracWeylSystem.vecG, CliffordGens.vecG, coefOp_sum, coefOp_smul]
  rfl

theorem hPolyDW_witt (j : Fin n) : (hPolyDW 𝔊).witt j = coefOp (𝔊.witt j) :=
  hPolyDW_vecG 𝔊 _

theorem hPolyDW_wittDagger (j : Fin n) : (hPolyDW 𝔊).wittDagger j = coefOp (𝔊.wittDagger j) :=
  hPolyDW_vecG 𝔊 _

theorem zCoord_hPolyDW (j : Fin n) :
    (hPolyDW 𝔊).zCoord j = hzPolyOp A (zVarMul (Fin.castAdd n j)) := by
  change hzPolyOp A (hPolyX _) + Complex.I • hzPolyOp A (hPolyX _) = _
  rw [← hzPolyOp_smul, ← hzPolyOp_add]
  congr 1
  simp only [hPolyX, Fin.addCases_left, Fin.addCases_right, smul_smul, smul_sub, smul_add]
  match_scalars <;> (ring_nf; norm_num [Complex.I_sq])

theorem zcCoord_hPolyDW (j : Fin n) :
    (hPolyDW 𝔊).zcCoord j = hzPolyOp A (zVarMul (Fin.natAdd n j)) := by
  change hzPolyOp A (hPolyX _) - Complex.I • hzPolyOp A (hPolyX _) = _
  rw [← hzPolyOp_smul, ← hzPolyOp_sub]
  congr 1
  simp only [hPolyX, Fin.addCases_left, Fin.addCases_right, smul_smul, smul_sub, smul_add]
  match_scalars <;> (ring_nf; norm_num [Complex.I_sq])

theorem dz_hPolyDW (j : Fin n) : (hPolyDW 𝔊).dz j = hzPolyOp A (zVarDer (Fin.castAdd n j)) := by
  change (1 / 2 : ℂ) • (hzPolyOp A (hPolyD _) - Complex.I • hzPolyOp A (hPolyD _)) = _
  rw [← hzPolyOp_smul, ← hzPolyOp_sub, ← hzPolyOp_smul]
  congr 1
  simp only [hPolyD, Fin.addCases_left, Fin.addCases_right, smul_smul, smul_sub, smul_add]
  match_scalars <;> (ring_nf; norm_num [Complex.I_sq])

theorem dzc_hPolyDW (j : Fin n) : (hPolyDW 𝔊).dzc j = hzPolyOp A (zVarDer (Fin.natAdd n j)) := by
  change (1 / 2 : ℂ) • (hzPolyOp A (hPolyD _) + Complex.I • hzPolyOp A (hPolyD _)) = _
  rw [← hzPolyOp_smul, ← hzPolyOp_add, ← hzPolyOp_smul]
  congr 1
  simp only [hPolyD, Fin.addCases_left, Fin.addCases_right, smul_smul, smul_sub, smul_add]
  match_scalars <;> (ring_nf; norm_num [Complex.I_sq])

/-! ## Homogeneous polynomials of degree `(k, l)` -/

/-- The degree in `z` of a monomial. -/
def degZ (μ : Fin (n + n) →₀ ℕ) : ℕ := ∑ j : Fin n, μ (Fin.castAdd n j)

/-- The degree in `z^c` of a monomial. -/
def degZc (μ : Fin (n + n) →₀ ℕ) : ℕ := ∑ j : Fin n, μ (Fin.natAdd n j)

theorem degZ_add (μ ν : Fin (n + n) →₀ ℕ) : degZ (μ + ν) = degZ μ + degZ ν := by
  simp [degZ, Finset.sum_add_distrib]

theorem degZc_add (μ ν : Fin (n + n) →₀ ℕ) : degZc (μ + ν) = degZc μ + degZc ν := by
  simp [degZc, Finset.sum_add_distrib]

theorem degZ_single_castAdd (j : Fin n) (k : ℕ) : degZ (Finsupp.single (Fin.castAdd n j) k) = k := by
  simp [degZ, Finsupp.single_apply]

theorem degZ_single_natAdd (j : Fin n) (k : ℕ) : degZ (Finsupp.single (Fin.natAdd n j) k) = 0 := by
  simp [degZ, -Fin.natAdd_eq_addNat, natAdd_ne_castAdd]

theorem degZc_single_castAdd (j : Fin n) (k : ℕ) :
    degZc (Finsupp.single (Fin.castAdd n j) k) = 0 := by
  simp [degZc, -Fin.natAdd_eq_addNat, castAdd_ne_natAdd]

theorem degZc_single_natAdd (j : Fin n) (k : ℕ) : degZc (Finsupp.single (Fin.natAdd n j) k) = k := by
  simp [degZc, Finsupp.single_apply, -Fin.natAdd_eq_addNat, Fin.natAdd_inj]

/-- **The homogeneous polynomials of degree `(k, l)`**: the span of the `z^α (z^c)^β a` with
`|α| = k`, `|β| = l`. -/
def hPolyHom (A : Type*) [Ring A] [Algebra ℂ A] (n : ℕ) (k l : ℤ) : Submodule ℂ (HPoly A n) :=
  Submodule.span ℂ {x | ∃ (μ : Fin (n + n) →₀ ℕ) (a : A), (degZ μ : ℤ) = k ∧ (degZc μ : ℤ) = l ∧
    x = monomial μ 1 ⊗ₜ a}

theorem monomial_tmul_mem_hPolyHom {k l : ℤ} {μ : Fin (n + n) →₀ ℕ} (hk : (degZ μ : ℤ) = k)
    (hl : (degZc μ : ℤ) = l) (c : ℂ) (a : A) : monomial μ c ⊗ₜ a ∈ hPolyHom A n k l := by
  rw [show (monomial μ c : HZPoly n) = c • monomial μ 1 by rw [smul_monomial, smul_eq_mul, mul_one],
    smul_tmul]
  exact Submodule.subset_span ⟨μ, _, hk, hl, rfl⟩

theorem hPolyHom_eq_bot_of_neg_left {k l : ℤ} (hk : k < 0) : hPolyHom A n k l = ⊥ := by
  rw [hPolyHom, Submodule.span_eq_bot]
  rintro _ ⟨μ, a, h, -, rfl⟩
  omega

theorem hPolyHom_eq_bot_of_neg_right {k l : ℤ} (hl : l < 0) : hPolyHom A n k l = ⊥ := by
  rw [hPolyHom, Submodule.span_eq_bot]
  rintro _ ⟨μ, a, -, h, rfl⟩
  omega

/-- An operator taking the generators of degree `(k, l)` to degree `(k', l')` maps the whole space. -/
theorem mem_hPolyHom_of_generators {k l k' l' : ℤ} {T : Module.End ℂ (HPoly A n)}
    (h : ∀ (μ : Fin (n + n) →₀ ℕ) (a : A), (degZ μ : ℤ) = k → (degZc μ : ℤ) = l →
      T (monomial μ 1 ⊗ₜ a) ∈ hPolyHom A n k' l') {v : HPoly A n} (hv : v ∈ hPolyHom A n k l) :
    T v ∈ hPolyHom A n k' l' :=
  (Submodule.span_le (p := (hPolyHom A n k' l').comap T)).2
    (by rintro _ ⟨μ, a, h1, h2, rfl⟩; exact h μ a h1 h2) hv

theorem coefOp_mem_hPolyHom (b : A) {k l : ℤ} {v : HPoly A n} (hv : v ∈ hPolyHom A n k l) :
    coefOp b v ∈ hPolyHom A n k l :=
  mem_hPolyHom_of_generators (fun μ a h1 h2 => by
    rw [coefOp_tmul]; exact monomial_tmul_mem_hPolyHom h1 h2 1 _) hv

private theorem X_mul_monomial_one (a : Fin (n + n)) (μ : Fin (n + n) →₀ ℕ) :
    (X a * monomial μ 1 : HZPoly n) = monomial (Finsupp.single a 1 + μ) 1 := by
  rw [X, monomial_mul_monomial, one_mul]

theorem zVarMul_castAdd_mem (j : Fin n) {k l : ℤ} {v : HPoly A n} (hv : v ∈ hPolyHom A n k l) :
    hzPolyOp A (zVarMul (Fin.castAdd n j)) v ∈ hPolyHom A n (k + 1) l :=
  mem_hPolyHom_of_generators (fun μ a h1 h2 => by
    rw [hzPolyOp_tmul, zVarMul_apply, X_mul_monomial_one]
    refine monomial_tmul_mem_hPolyHom ?_ ?_ 1 a
    · rw [degZ_add, degZ_single_castAdd]; push_cast; omega
    · rw [degZc_add, degZc_single_castAdd]; simpa using h2) hv

theorem zVarMul_natAdd_mem (j : Fin n) {k l : ℤ} {v : HPoly A n} (hv : v ∈ hPolyHom A n k l) :
    hzPolyOp A (zVarMul (Fin.natAdd n j)) v ∈ hPolyHom A n k (l + 1) :=
  mem_hPolyHom_of_generators (fun μ a h1 h2 => by
    rw [hzPolyOp_tmul, zVarMul_apply, X_mul_monomial_one]
    refine monomial_tmul_mem_hPolyHom ?_ ?_ 1 a
    · rw [degZ_add, degZ_single_natAdd]; simpa using h1
    · rw [degZc_add, degZc_single_natAdd]; push_cast; omega) hv

private theorem pderiv_monomial_one (a : Fin (n + n)) (μ : Fin (n + n) →₀ ℕ) :
    (pderiv a (monomial μ 1) : HZPoly n) = monomial (μ - Finsupp.single a 1) (μ a : ℂ) := by
  rw [pderiv_monomial, one_mul]

private theorem eq_tsub_add_single {a : Fin (n + n)} {μ : Fin (n + n) →₀ ℕ} (h : μ a ≠ 0) :
    μ = (μ - Finsupp.single a 1) + Finsupp.single a 1 :=
  (tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 h))).symm

theorem zVarDer_castAdd_mem (j : Fin n) {k l : ℤ} {v : HPoly A n} (hv : v ∈ hPolyHom A n k l) :
    hzPolyOp A (zVarDer (Fin.castAdd n j)) v ∈ hPolyHom A n (k - 1) l :=
  mem_hPolyHom_of_generators (fun μ a h1 h2 => by
    rw [hzPolyOp_tmul, zVarDer_apply, pderiv_monomial_one]
    by_cases h0 : μ (Fin.castAdd n j) = 0
    · simp [h0]
    have hμ := eq_tsub_add_single h0
    refine monomial_tmul_mem_hPolyHom ?_ ?_ _ a
    · rw [hμ, degZ_add, degZ_single_castAdd] at h1; push_cast at h1; omega
    · rw [hμ, degZc_add, degZc_single_castAdd] at h2; simpa using h2) hv

theorem zVarDer_natAdd_mem (j : Fin n) {k l : ℤ} {v : HPoly A n} (hv : v ∈ hPolyHom A n k l) :
    hzPolyOp A (zVarDer (Fin.natAdd n j)) v ∈ hPolyHom A n k (l - 1) :=
  mem_hPolyHom_of_generators (fun μ a h1 h2 => by
    rw [hzPolyOp_tmul, zVarDer_apply, pderiv_monomial_one]
    by_cases h0 : μ (Fin.natAdd n j) = 0
    · rw [h0, Nat.cast_zero, monomial_zero, zero_tmul]; exact zero_mem _
    have hμ := eq_tsub_add_single h0
    refine monomial_tmul_mem_hPolyHom ?_ ?_ _ a
    · rw [hμ, degZ_add, degZ_single_natAdd] at h1; simpa using h1
    · rw [hμ, degZc_add, degZc_single_natAdd] at h2; push_cast at h2; omega) hv

/-! ## The Hermitean operators on `HPoly A n` -/

section Operators

variable (𝔊 : CliffordGens A (n + n)) {k l : ℤ} {v : HPoly A n}

theorem hz_mem_hPolyHom (hv : v ∈ hPolyHom A n k l) :
    (hPolyDW 𝔊).hz v ∈ hPolyHom A n (k + 1) l := by
  rw [DiracWeylSystem.hz, LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [mul_apply_eq_comp, hPolyDW_witt, zCoord_hPolyDW]
  exact coefOp_mem_hPolyHom _ (zVarMul_castAdd_mem j hv)

theorem hzDagger_mem_hPolyHom (hv : v ∈ hPolyHom A n k l) :
    (hPolyDW 𝔊).hzDagger v ∈ hPolyHom A n k (l + 1) := by
  rw [DiracWeylSystem.hzDagger, LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [mul_apply_eq_comp, hPolyDW_wittDagger, zcCoord_hPolyDW]
  exact coefOp_mem_hPolyHom _ (zVarMul_natAdd_mem j hv)

theorem hDirac_mem_hPolyHom (hv : v ∈ hPolyHom A n k l) :
    (hPolyDW 𝔊).hDirac v ∈ hPolyHom A n (k - 1) l := by
  rw [DiracWeylSystem.hDirac, LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [mul_apply_eq_comp, hPolyDW_wittDagger, dz_hPolyDW]
  exact coefOp_mem_hPolyHom _ (zVarDer_castAdd_mem j hv)

theorem hDiracDagger_mem_hPolyHom (hv : v ∈ hPolyHom A n k l) :
    (hPolyDW 𝔊).hDiracDagger v ∈ hPolyHom A n k (l - 1) := by
  rw [DiracWeylSystem.hDiracDagger, LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [mul_apply_eq_comp, hPolyDW_witt, dzc_hPolyDW]
  exact coefOp_mem_hPolyHom _ (zVarDer_natAdd_mem j hv)

theorem spinEuler_mem_hPolyHom (hv : v ∈ hPolyHom A n k l) :
    (hPolyDW 𝔊).spinEuler v ∈ hPolyHom A n k l := by
  rw [DiracWeylSystem.spinEuler, LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [mul_apply_eq_comp, hPolyDW_wittDagger, hPolyDW_witt]
  exact coefOp_mem_hPolyHom _ (coefOp_mem_hPolyHom _ hv)

theorem X_mul_pderiv_monomial_one (a : Fin (n + n)) (μ : Fin (n + n) →₀ ℕ) :
    (X a * pderiv a (monomial μ 1) : HZPoly n) = (μ a : ℂ) • monomial μ 1 := by
  rw [pderiv_monomial_one]
  by_cases h0 : μ a = 0
  · simp [h0]
  rw [X, monomial_mul_monomial, one_mul, add_comm (Finsupp.single a 1), ← eq_tsub_add_single h0, smul_monomial,
    smul_eq_mul, mul_one]

/-- **`E_z = k` on the polynomials of degree `(k, l)`**. -/
theorem hEuler_hPolyDW_of_mem (hv : v ∈ hPolyHom A n k l) :
    (hPolyDW 𝔊).hEuler v = (k : ℂ) • v := by
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨μ, a, h1, -, rfl⟩ := hx
    rw [DiracWeylSystem.hEuler, LinearMap.sum_apply]
    simp_rw [mul_apply_eq_comp, zCoord_hPolyDW, dz_hPolyDW, hzPolyOp_tmul, zVarMul_apply,
      zVarDer_apply, X_mul_pderiv_monomial_one, ← sum_tmul, ← Finset.sum_smul, smul_tmul']
    rw [← h1, degZ]
    push_cast
    rfl
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, hx, hy, smul_add]
  | smul c x _ hx => rw [map_smul, hx, smul_comm]

/-- **`E_{z†} = l` on the polynomials of degree `(k, l)`**. -/
theorem hEulerDagger_hPolyDW_of_mem (hv : v ∈ hPolyHom A n k l) :
    (hPolyDW 𝔊).hEulerDagger v = (l : ℂ) • v := by
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨μ, a, -, h2, rfl⟩ := hx
    rw [DiracWeylSystem.hEulerDagger, LinearMap.sum_apply]
    simp_rw [mul_apply_eq_comp, zcCoord_hPolyDW, dzc_hPolyDW, hzPolyOp_tmul, zVarMul_apply,
      zVarDer_apply, X_mul_pderiv_monomial_one, ← sum_tmul, ← Finset.sum_smul, smul_tmul']
    rw [← h2, degZc]
    push_cast
    rfl
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, hx, hy, smul_add]
  | smul c x _ hx => rw [map_smul, hx, smul_comm]

/-- **`|z|²` is injective** on the `A`-valued polynomials, `n ≥ 1`. -/
theorem hNormSq_hPolyDW_injective (hn : 0 < n) : Function.Injective (hPolyDW 𝔊).hNormSq := by
  set q : HZPoly n := ∑ j : Fin n, X (Fin.castAdd n j) * X (Fin.natAdd n j)
  have hq : q ≠ 0 := by
    intro h
    have := congrArg (eval fun _ => (1 : ℂ)) h
    simp [q] at this
    omega
  have h : (hPolyDW 𝔊).hNormSq = hzPolyOp A (LinearMap.mulLeft ℂ q) := by
    rw [DiracWeylSystem.hNormSq]
    simp_rw [zCoord_hPolyDW, zcCoord_hPolyDW, ← hzPolyOp_mul]
    rw [← hzPolyOp_sum]
    congr 1
    refine LinearMap.ext fun p => ?_
    simp [q, zVarMul_apply, Finset.sum_mul, mul_assoc]
  rw [h]
  exact Module.Flat.rTensor_preserves_injective_linearMap _ (mul_right_injective₀ hq)

end Operators

/-- **The polynomials of degree `(k, l)` are finite-dimensional** when `A` is. -/
instance [FiniteDimensional ℂ A] (k l : ℤ) : FiniteDimensional ℂ (hPolyHom A n k l) := by
  classical
  set s : Finset (Fin (n + n) →₀ ℕ) := Finset.finsuppAntidiag Finset.univ (k + l).toNat
  have hle : hPolyHom A n k l ≤
      ⨆ μ : s, LinearMap.range (TensorProduct.mk ℂ (HZPoly n) A (monomial μ.1 1)) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨μ, a, h1, h2, rfl⟩
    have hμ : μ ∈ s := by
      rw [Finset.mem_finsuppAntidiag]
      refine ⟨?_, by simp⟩
      rw [Fin.sum_univ_add]
      have : ((∑ j : Fin n, μ (Fin.castAdd n j) + ∑ j : Fin n, μ (Fin.natAdd n j) : ℕ) : ℤ) =
          k + l := by
        rw [← h1, ← h2, degZ, degZc]; push_cast; ring
      omega
    exact Submodule.mem_iSup_of_mem ⟨μ, hμ⟩ ⟨a, rfl⟩
  exact Submodule.finiteDimensional_of_le hle

end ClassicalAnalysis
