/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hermitian.CliffordHermite
public import CliffordAnalysis.Hermitian.SmoothConstants
public import ClassicalAnalysis.DiracWeyl.HermitianCliffordHermiteLaguerre

/-!
# The orthogonality of the Hermitean Clifford–Hermite polynomials

[BDeSDeSS07, §4]: the Gaussian pairing `⟨f, g⟩ = ∫ e^{−|ξ|²/2} f(ξ)† g(ξ) dξ` of `ℂ_m`-valued
polynomials (`gaussPair`), and the orthogonality of the four types of `h`-Clifford–Hermite
polynomials under it. The only analytic input is Gaussian integration by parts,
`∫ ξⱼ γ F = ∫ γ ∂ⱼ F` (`integral_inner_mul_gaussian_smul`), which makes `∂ⱼ − ξⱼ` and `−∂ⱼ`
adjoint (`gaussPair_D`); the rest is operator algebra:

* `GaussAdj T T'` — `⟨f, T g⟩ = ⟨T' f, g⟩` on polynomials, closed under products, sums and complex
  multiples (`GaussAdj.mul`, `GaussAdj.add`, `GaussAdj.smul`, `GaussAdj.sum`, `GaussAdj.symm`);
  `gaussAdj_D`, `gaussAdj_X`, `gaussAdj_G` the generators;
* `gaussAdj_gaussShift_hDiracDagger`, `gaussAdj_gaussShift_hDirac`,
  `gaussAdj_gaussShift_laplacian`, `gaussAdj_hz`, `gaussAdj_spinEuler`, … — the Gaussian shift
  `(∂_z† − ½z)` is adjoint to `−∂_z`, `(∂_z − ½z†)` to `−∂_z†`, `Δ'` to `Δ`, `z` to `z†`, and `β`
  is self-adjoint;
* `gaussPair_hCliffordHermite_eq_zero_of_lt` — a polynomial of degree `< 2p + 1` (`< 2p + 2`) is
  orthogonal to the polynomials of type I, II (III, IV) of degree `2p + 1` (`2p + 2`): `Δᵖ` lowers
  the degree by `2p`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ClassicalAnalysis ClassicalAnalysis.DiracWeylSystem
open scoped ContDiff RealInnerProductSpace TensorProduct

namespace CliffordAnalysis

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "V" => CliffordCoordVec m
local notation "𝔖" => smoothDiracWeylC m

/-! ## Polynomials -/

/-- Polynomials have temperate growth. -/
private theorem hasTemperateGrowth_of_mem_clifPolyFun {d : ℕ} {g : E → V} (hg : g ∈ clifPolyFun m d) :
    g.HasTemperateGrowth := by
  refine clifPolyFun_induction (p := fun g => g.HasTemperateGrowth) (fun f v hf => ?_)
    (Function.HasTemperateGrowth.const 0) (fun g h hg hh => hg.add hh)
    (fun c g hg => (Function.HasTemperateGrowth.const c).smul hg) hg
  have := hf.hasTemperateGrowth.smul (Function.HasTemperateGrowth.const v)
  convert this using 2 with x

/-- `g` is a polynomial. -/
def IsPoly (g : cliffordSmoothFun m) : Prop := ∃ d, PolyLE g d

private theorem PolyLE.isPoly {g : cliffordSmoothFun m} {d : ℕ} (h : PolyLE g d) : IsPoly g := ⟨d, h⟩

/-- A polynomial of degree `0` is killed by `∂ⱼ`. -/
private theorem PolyLE.D_eq_zero {g : cliffordSmoothFun m} (hg : PolyLE g 0) (j : Fin m) : (𝔖).D j g = 0 :=
  cliffordSmoothFun.ext fun ξ => by
    rw [smoothDiracWeylC_D_apply]; exact fderiv_eq_zero_of_mem_clifPolyFun_zero hg ξ _

/-! ## The Gaussian pairing -/

/-- **The Gaussian pairing** `⟨f, g⟩ = ∫ e^{−|ξ|²/2} f(ξ)† g(ξ) dξ`. -/
def gaussPair (f g : cliffordSmoothFun m) : V :=
  ∫ ξ, Real.exp (-‖ξ‖ ^ 2 / 2) • cliffordCoordMul (cliffordDagger m (f ξ)) (g ξ)

private theorem hasTemperateGrowth_pair {f g : cliffordSmoothFun m} (hf : IsPoly f) (hg : IsPoly g) :
    (fun ξ => cliffordCoordMul (cliffordDagger m (f ξ)) (g ξ)).HasTemperateGrowth := by
  obtain ⟨d, hd⟩ := hf
  obtain ⟨e, he⟩ := hg
  exact (cliffordCoordMulR m).bilinear_hasTemperateGrowth
    (hasTemperateGrowth_of_mem_clifPolyFun (dagger_mem_clifPolyFun hd))
    (hasTemperateGrowth_of_mem_clifPolyFun he)

private theorem integrable_pair {f g : cliffordSmoothFun m} (hf : IsPoly f) (hg : IsPoly g) :
    Integrable fun ξ : E => Real.exp (-‖ξ‖ ^ 2 / 2) • cliffordCoordMul (cliffordDagger m (f ξ)) (g ξ) :=
  integrable_gaussian_smul (hasTemperateGrowth_pair hf hg)

private theorem gaussPair_add_right {f g h : cliffordSmoothFun m} (hf : IsPoly f) (hg : IsPoly g)
    (hh : IsPoly h) : gaussPair f (g + h) = gaussPair f g + gaussPair f h := by
  rw [gaussPair, gaussPair, gaussPair, ← integral_add (integrable_pair hf hg) (integrable_pair hf hh)]
  congr 1; funext ξ
  rw [cliffordSmoothFun.add_apply, cliffordCoordMul_add_right, smul_add]

private theorem gaussPair_add_left {f g h : cliffordSmoothFun m} (hf : IsPoly f) (hg : IsPoly g)
    (hh : IsPoly h) : gaussPair (f + g) h = gaussPair f h + gaussPair g h := by
  rw [gaussPair, gaussPair, gaussPair, ← integral_add (integrable_pair hf hh) (integrable_pair hg hh)]
  congr 1; funext ξ
  rw [cliffordSmoothFun.add_apply, map_add, cliffordCoordMul_add_left, smul_add]

private theorem gaussPair_smul_right (c : ℂ) (f g : cliffordSmoothFun m) :
    gaussPair f (c • g) = c • gaussPair f g := by
  rw [gaussPair, gaussPair, ← integral_smul]
  congr 1; funext ξ
  rw [cliffordSmoothFun.smul_apply, cliffordCoordMul_smul_right, smul_comm]

private theorem gaussPair_smul_left (c : ℂ) (f g : cliffordSmoothFun m) :
    gaussPair (c • f) g = starRingEnd ℂ c • gaussPair f g := by
  rw [gaussPair, gaussPair, ← integral_smul]
  congr 1; funext ξ
  rw [cliffordSmoothFun.smul_apply, cliffordDagger_smul, cliffordCoordMul_smul_left, smul_comm]

theorem gaussPair_zero_right (f : cliffordSmoothFun m) : gaussPair f 0 = 0 := by
  simpa using gaussPair_smul_right 0 f 0

theorem gaussPair_zero_left (g : cliffordSmoothFun m) : gaussPair 0 g = 0 := by
  simpa using gaussPair_smul_left 0 0 g

/-- **Hermitean symmetry** `⟨g, f⟩ = ⟨f, g⟩†`. -/
private theorem gaussPair_swap {f g : cliffordSmoothFun m} (hf : IsPoly f) (hg : IsPoly g) :
    gaussPair g f = cliffordDagger m (gaussPair f g) := by
  rw [gaussPair, gaussPair, ← (cliffordDagger m).integral_comp_comm (integrable_pair hf hg)]
  congr 1; funext ξ
  rw [map_smul, cliffordDagger_mul, cliffordDagger_cliffordDagger]

private theorem gaussPair_X (j : Fin m) (f g : cliffordSmoothFun m) :
    gaussPair f ((𝔖).X j g) = gaussPair ((𝔖).X j f) g := by
  rw [gaussPair, gaussPair]
  congr 1; funext ξ
  rw [smoothDiracWeylC_X_apply, smoothDiracWeylC_X_apply, cliffordDagger_smul, Complex.conj_ofReal,
    cliffordCoordMul_smul_left, cliffordCoordMul_smul_right]

private theorem gaussPair_G (j : Fin m) (f g : cliffordSmoothFun m) :
    gaussPair f ((𝔖).G j g) = -gaussPair ((𝔖).G j f) g := by
  rw [gaussPair, gaussPair, ← integral_neg]
  congr 1; funext ξ
  rw [smoothDiracWeylC_G_apply, smoothDiracWeylC_G_apply, cliffordDagger_cliffordMulC,
    ← cliffordCoordMul_cliffordC_left, ← cliffordCoordMul_cliffordC_right, cliffordCoordMul_assoc,
    cliffordConj_generator, map_neg]
  have hneg : ∀ x y : V, cliffordCoordMul (-x) y = -cliffordCoordMul x y := fun x y => by
    simp [cliffordCoordMul_def]
  have hneg' : ∀ x y : V, cliffordCoordMul x (-y) = -cliffordCoordMul x y := fun x y =>
    map_neg (cliffordCoordMulL m x) y
  simp only [hneg, hneg', smul_neg, neg_neg]

/-- **Gaussian integration by parts**: `⟨f, ∂ⱼ g⟩ = ⟨ξⱼ f, g⟩ − ⟨∂ⱼ f, g⟩`. -/
theorem gaussPair_D (j : Fin m) {f g : cliffordSmoothFun m} (hf : IsPoly f) (hg : IsPoly g) :
    gaussPair f ((𝔖).D j g) = gaussPair ((𝔖).X j f) g - gaussPair ((𝔖).D j f) g := by
  have hDf : IsPoly ((𝔖).D j f) := let ⟨d, hd⟩ := hf; ⟨_, PolyLE.D j hd⟩
  have hDg : IsPoly ((𝔖).D j g) := let ⟨d, hd⟩ := hg; ⟨_, PolyLE.D j hd⟩
  have hIBP := integral_inner_mul_gaussian_smul (hasTemperateGrowth_pair hf hg) (unitVec j)
  have hder : ∀ ξ, fderiv ℝ (fun ξ => cliffordCoordMul (cliffordDagger m (f ξ)) (g ξ)) ξ (unitVec j) =
      cliffordCoordMul (cliffordDagger m ((𝔖).D j f ξ)) (g ξ) +
        cliffordCoordMul (cliffordDagger m (f ξ)) ((𝔖).D j g ξ) := fun ξ => by
    have h1 := ((cliffordDagger m).hasFDerivAt.comp ξ (cliffordSmoothFun.hasFDerivAt f ξ))
    have h2 := (cliffordCoordMulR m).hasFDerivAt_of_bilinear h1 (cliffordSmoothFun.hasFDerivAt g ξ)
    rw [show (fun ξ => cliffordCoordMul (cliffordDagger m (f ξ)) (g ξ)) =
      fun ξ => cliffordCoordMulR m ((cliffordDagger m ∘ f) ξ) (g ξ) from rfl, h2.fderiv]
    simp [smoothDiracWeylC_D_apply, add_comm]
  simp_rw [hder, smul_add] at hIBP
  rw [integral_add (integrable_pair hDf hg) (integrable_pair hf hDg)] at hIBP
  have hX : gaussPair ((𝔖).X j f) g = ∫ x : E, (⟪x, unitVec j⟫ * Real.exp (-‖x‖ ^ 2 / 2)) •
      cliffordCoordMul (cliffordDagger m (f x)) (g x) := by
    rw [gaussPair]
    congr 1; funext ξ
    rw [smoothDiracWeylC_X_apply, cliffordDagger_smul, Complex.conj_ofReal, cliffordCoordMul_smul_left,
      ← Complex.coe_smul, smul_smul]
    rw [← Complex.ofReal_mul, Complex.coe_smul]
    congr 1
    rw [unitVec, EuclideanSpace.inner_single_right]
    simp [mul_comm]
  rw [hX, hIBP, gaussPair, gaussPair]
  abel

theorem IsPoly.add {f g : cliffordSmoothFun m} (hf : IsPoly f) (hg : IsPoly g) : IsPoly (f + g) :=
  let ⟨d, hd⟩ := hf; let ⟨e, he⟩ := hg
  ⟨max d e, (hd.mono (le_max_left d e)).add (he.mono (le_max_right d e))⟩

theorem IsPoly.smul (c : ℂ) {f : cliffordSmoothFun m} (hf : IsPoly f) : IsPoly (c • f) :=
  let ⟨d, hd⟩ := hf; ⟨d, hd.smul c⟩

theorem IsPoly.zero : IsPoly (0 : cliffordSmoothFun m) := ⟨0, PolyLE.zero 0⟩

private theorem gaussPair_neg_left (f g : cliffordSmoothFun m) : gaussPair (-f) g = -gaussPair f g := by
  rw [← neg_one_smul ℂ f, gaussPair_smul_left]; simp

private theorem gaussPair_sub_left {f g h : cliffordSmoothFun m} (hf : IsPoly f) (hg : IsPoly g)
    (hh : IsPoly h) : gaussPair (f - g) h = gaussPair f h - gaussPair g h := by
  rw [sub_eq_add_neg, gaussPair_add_left hf (by rw [← neg_one_smul ℂ g]; exact hg.smul (-1)) hh,
    gaussPair_neg_left,
    sub_eq_add_neg]

/-! ## Adjoint pairs -/

/-- **`T'` is the Gaussian adjoint of `T`**: both keep the polynomials, and `⟨f, T g⟩ = ⟨T' f, g⟩`
for polynomials `f`, `g`. -/
def GaussAdj (T T' : Module.End ℂ (cliffordSmoothFun m)) : Prop :=
  (∀ g, IsPoly g → IsPoly (T g)) ∧ (∀ g, IsPoly g → IsPoly (T' g)) ∧
    ∀ f g, IsPoly f → IsPoly g → gaussPair f (T g) = gaussPair (T' f) g

namespace GaussAdj

variable {A A' B B' : Module.End ℂ (cliffordSmoothFun m)}

theorem mul (hA : GaussAdj A A') (hB : GaussAdj B B') : GaussAdj (A * B) (B' * A') :=
  ⟨fun g hg => hA.1 _ (hB.1 g hg), fun g hg => hB.2.1 _ (hA.2.1 g hg), fun f g hf hg => by
    rw [mul_apply_eq_comp, mul_apply_eq_comp, hA.2.2 f _ hf (hB.1 g hg),
      hB.2.2 _ g (hA.2.1 f hf) hg]⟩

theorem add (hA : GaussAdj A A') (hB : GaussAdj B B') : GaussAdj (A + B) (A' + B') :=
  ⟨fun g hg => (hA.1 g hg).add (hB.1 g hg), fun g hg => (hA.2.1 g hg).add (hB.2.1 g hg),
    fun f g hf hg => by
      rw [LinearMap.add_apply, LinearMap.add_apply, gaussPair_add_right hf (hA.1 g hg) (hB.1 g hg),
        gaussPair_add_left (hA.2.1 f hf) (hB.2.1 f hf) hg, hA.2.2 f g hf hg, hB.2.2 f g hf hg]⟩

theorem smul (c : ℂ) (hA : GaussAdj A A') : GaussAdj (c • A) (starRingEnd ℂ c • A') :=
  ⟨fun g hg => (hA.1 g hg).smul c, fun g hg => (hA.2.1 g hg).smul _, fun f g hf hg => by
    rw [LinearMap.smul_apply, LinearMap.smul_apply, gaussPair_smul_right, gaussPair_smul_left,
      Complex.conj_conj, hA.2.2 f g hf hg]⟩

theorem zero : GaussAdj (0 : Module.End ℂ (cliffordSmoothFun m)) 0 :=
  ⟨fun _ _ => IsPoly.zero, fun _ _ => IsPoly.zero, fun f g _ _ => by
    simp [gaussPair_zero_right, gaussPair_zero_left]⟩

theorem one : GaussAdj (1 : Module.End ℂ (cliffordSmoothFun m)) 1 :=
  ⟨fun _ hg => hg, fun _ hg => hg, fun _ _ _ _ => rfl⟩

theorem neg (hA : GaussAdj A A') : GaussAdj (-A) (-A') := by
  convert hA.smul (-1) using 1
  · module
  · rw [map_neg, map_one]; module

theorem sub (hA : GaussAdj A A') (hB : GaussAdj B B') : GaussAdj (A - B) (A' - B') := by
  convert hA.add hB.neg using 1 <;> module

theorem sum {ι : Type*} (s : Finset ι) {A A' : ι → Module.End ℂ (cliffordSmoothFun m)}
    (h : ∀ i, GaussAdj (A i) (A' i)) : GaussAdj (∑ i ∈ s, A i) (∑ i ∈ s, A' i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi]; exact (h i).add ih

theorem pow (hA : GaussAdj A A') (k : ℕ) : GaussAdj (A ^ k) (A' ^ k) := by
  induction k with
  | zero => simpa using one
  | succ k ih => rw [pow_succ, pow_succ']; exact ih.mul hA

theorem symm (hA : GaussAdj A A') : GaussAdj A' A :=
  ⟨hA.2.1, hA.1, fun f g hf hg => by
    rw [gaussPair_swap (hA.2.1 g hg) hf, ← hA.2.2 g f hg hf, ← gaussPair_swap hg (hA.1 f hf)]⟩

theorem congr_right (hA : GaussAdj A A') (h : A' = B') : GaussAdj A B' := h ▸ hA

end GaussAdj

private theorem gaussAdj_X (j : Fin m) : GaussAdj ((𝔖).X j) ((𝔖).X j) :=
  ⟨fun _ ⟨_, hd⟩ => ⟨_, PolyLE.X j hd⟩, fun _ ⟨_, hd⟩ => ⟨_, PolyLE.X j hd⟩,
    fun f g _ _ => gaussPair_X j f g⟩

private theorem gaussAdj_D (j : Fin m) : GaussAdj ((𝔖).D j) ((𝔖).X j - (𝔖).D j) :=
  ⟨fun _ ⟨_, hd⟩ => ⟨_, PolyLE.D j hd⟩,
    fun _ ⟨_, hd⟩ => ⟨_, (PolyLE.X j hd).sub ((PolyLE.D j hd).mono (by omega))⟩,
    fun f g hf hg => by
      rw [gaussPair_D j hf hg, LinearMap.sub_apply,
        gaussPair_sub_left (let ⟨_, hd⟩ := hf; ⟨_, PolyLE.X j hd⟩)
          (let ⟨_, hd⟩ := hf; ⟨_, PolyLE.D j hd⟩) hg]⟩

private theorem gaussAdj_G (j : Fin m) : GaussAdj ((𝔖).G j) (-(𝔖).G j) :=
  ⟨fun _ ⟨_, hd⟩ => ⟨_, PolyLE.G j hd⟩, fun _ ⟨_, hd⟩ => ⟨_, by
    rw [LinearMap.neg_apply, ← neg_one_smul ℂ]; exact (PolyLE.G j hd).smul (-1)⟩,
    fun f g _ _ => by rw [gaussPair_G, LinearMap.neg_apply, gaussPair_neg_left]⟩

/-- **The Gaussian shift `∂ⱼ − ξⱼ` is adjoint to `−∂ⱼ`**. -/
private theorem gaussAdj_gaussShift_D (j : Fin m) :
    GaussAdj ((𝔖).gaussShift.D j) ((-1 : ℂ) • (𝔖).D j) :=
  ((gaussAdj_D j).sub (gaussAdj_X j)).congr_right (by module)

/-- **`Δ'` is adjoint to `Δ`**. -/
theorem gaussAdj_gaussShift_laplacian : GaussAdj (𝔖).gaussShift.laplacian (𝔖).laplacian :=
  (GaussAdj.sum Finset.univ fun j => (gaussAdj_gaussShift_D j).mul (gaussAdj_gaussShift_D j)).congr_right
    (by simp only [WeylSystem.laplacian, smul_mul_assoc, mul_smul_comm, smul_smul]; norm_num)

section Hermitean

variable {n : ℕ}

local notation "𝒮" => smoothDiracWeylC (n + n)

private theorem gaussAdj_witt (j : Fin n) : GaussAdj ((𝒮).witt j) ((𝒮).wittDagger j) := by
  rw [witt_eq]
  refine (((gaussAdj_G _).sub ((gaussAdj_G _).smul Complex.I)).smul (1 / 2 : ℂ)).congr_right ?_
  rw [wittDagger_eq]
  simp only [map_div₀, map_one, map_ofNat, Complex.conj_I]
  module

private theorem gaussAdj_wittDagger (j : Fin n) : GaussAdj ((𝒮).wittDagger j) ((𝒮).witt j) :=
  (gaussAdj_witt j).symm

private theorem gaussAdj_zCoord (j : Fin n) : GaussAdj ((𝒮).zCoord j) ((𝒮).zcCoord j) :=
  ((gaussAdj_X _).add ((gaussAdj_X _).smul Complex.I)).congr_right (by
    rw [DiracWeylSystem.zcCoord, Complex.conj_I]; module)

private theorem gaussAdj_zcCoord (j : Fin n) : GaussAdj ((𝒮).zcCoord j) ((𝒮).zCoord j) :=
  (gaussAdj_zCoord j).symm

private theorem gaussAdj_gaussShift_dzc (j : Fin n) :
    GaussAdj ((𝒮).gaussShift.dzc j) ((-1 : ℂ) • (𝒮).dz j) := by
  rw [DiracWeylSystem.dzc]
  refine (((gaussAdj_gaussShift_D _).add ((gaussAdj_gaussShift_D _).smul Complex.I)).smul
    (1 / 2 : ℂ)).congr_right ?_
  rw [DiracWeylSystem.dz]
  simp only [map_div₀, map_one, map_ofNat, Complex.conj_I]
  module

private theorem gaussAdj_gaussShift_dz (j : Fin n) :
    GaussAdj ((𝒮).gaussShift.dz j) ((-1 : ℂ) • (𝒮).dzc j) := by
  rw [DiracWeylSystem.dz]
  refine (((gaussAdj_gaussShift_D _).sub ((gaussAdj_gaussShift_D _).smul Complex.I)).smul
    (1 / 2 : ℂ)).congr_right ?_
  rw [DiracWeylSystem.dzc]
  simp only [map_div₀, map_one, map_ofNat, Complex.conj_I]
  module

/-- **`∂_z† − ½z` is adjoint to `−∂_z`**. -/
theorem gaussAdj_gaussShift_hDiracDagger :
    GaussAdj (𝒮).gaussShift.hDiracDagger (-(𝒮).hDirac) :=
  (GaussAdj.sum Finset.univ fun j => (gaussAdj_witt j).mul (gaussAdj_gaussShift_dzc j)).congr_right
    (by simp only [DiracWeylSystem.hDirac, smul_mul_assoc, ← Finset.smul_sum,
      (𝒮).wittDagger_commute_dz]; module)

/-- **`∂_z − ½z†` is adjoint to `−∂_z†`**. -/
private theorem gaussAdj_gaussShift_hDirac :
    GaussAdj (𝒮).gaussShift.hDirac (-(𝒮).hDiracDagger) :=
  (GaussAdj.sum Finset.univ fun j => (gaussAdj_wittDagger j).mul (gaussAdj_gaussShift_dz j)).congr_right
    (by simp only [DiracWeylSystem.hDiracDagger, smul_mul_assoc, ← Finset.smul_sum,
      (𝒮).witt_commute_dzc]; module)

/-- **`z` is adjoint to `z†`**. -/
private theorem gaussAdj_hz : GaussAdj (𝒮).hz (𝒮).hzDagger :=
  (GaussAdj.sum Finset.univ fun j => (gaussAdj_witt j).mul (gaussAdj_zCoord j)).congr_right
    (by simp only [DiracWeylSystem.hzDagger, (𝒮).wittDagger_commute_zcCoord])

private theorem gaussAdj_hzDagger : GaussAdj (𝒮).hzDagger (𝒮).hz := gaussAdj_hz.symm

/-- **`β` is self-adjoint**. -/
private theorem gaussAdj_spinEuler : GaussAdj (𝒮).spinEuler (𝒮).spinEuler :=
  (GaussAdj.sum Finset.univ fun j => (gaussAdj_wittDagger j).mul (gaussAdj_witt j)).congr_right rfl

/-- **`|z|²` is self-adjoint**. -/
private theorem gaussAdj_hNormSq : GaussAdj (𝒮).hNormSq (𝒮).hNormSq :=
  (GaussAdj.sum Finset.univ fun j => (gaussAdj_zCoord j).mul (gaussAdj_zcCoord j)).congr_right
    (by simp only [DiracWeylSystem.hNormSq])

end Hermitean

/-! ## Degrees -/

theorem PolyLE.laplacian {g : cliffordSmoothFun m} {d : ℕ} (hg : PolyLE g d) :
    PolyLE ((𝔖).laplacian g) (d - 2) := by
  rw [WeylSystem.laplacian, LinearMap.sum_apply]
  exact PolyLE.sum _ fun j _ => by
    rw [mul_apply_eq_comp]; exact (PolyLE.D j (PolyLE.D j hg)).mono (by omega)

private theorem PolyLE.laplacian_eq_zero {g : cliffordSmoothFun m} {d : ℕ} (hg : PolyLE g d) (hd : d ≤ 1) :
    (𝔖).laplacian g = 0 := by
  rw [WeylSystem.laplacian, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [mul_apply_eq_comp, PolyLE.D_eq_zero ((PolyLE.D j hg).mono (by omega))]

/-- **`Δᵖ` kills the polynomials of degree `< 2p`**. -/
private theorem PolyLE.laplacian_pow_eq_zero {g : cliffordSmoothFun m} {d q : ℕ} (hg : PolyLE g d)
    (h : d < 2 * q) : ((𝔖).laplacian ^ q) g = 0 := by
  induction q generalizing g d with
  | zero => omega
  | succ q ih =>
    rw [pow_succ, mul_apply_eq_comp]
    rcases Nat.lt_or_ge d 2 with hd | hd
    · rw [hg.laplacian_eq_zero (by omega), map_zero]
    · exact ih hg.laplacian (by omega)

/-- `⟨f, T 1⟩ = 0` when `T`'s adjoint kills `f`. -/
private theorem gaussPair_apply_one_eq_zero {T T' : Module.End ℂ (cliffordSmoothFun m)} (h : GaussAdj T T')
    {f : cliffordSmoothFun m} (hf : IsPoly f) (h0 : T' f = 0) : gaussPair f (T (smoothOneC m)) = 0 := by
  rw [h.2.2 f _ hf ⟨0, PolyLE.one 0⟩, h0, gaussPair_zero_left]

/-- **`⟨f, Δ'ᵖ 1⟩ = 0` for `deg f < 2p`**. -/
private theorem gaussPair_laplacian_pow_one_eq_zero {f : cliffordSmoothFun m} {d q : ℕ} (hf : PolyLE f d)
    (h : d < 2 * q) : gaussPair f (((𝔖).gaussShift.laplacian ^ q) (smoothOneC m)) = 0 :=
  gaussPair_apply_one_eq_zero (gaussAdj_gaussShift_laplacian.pow q) hf.isPoly
    (hf.laplacian_pow_eq_zero h)

private theorem gaussPair_eq_zero_of_swap {f g : cliffordSmoothFun m} (hf : IsPoly f) (hg : IsPoly g)
    (h : gaussPair g f = 0) : gaussPair f g = 0 := by
  rw [gaussPair_swap hg hf, h, map_zero]

section Hermitean

variable {n : ℕ}

local notation "𝒮" => smoothDiracWeylC (n + n)

private theorem PolyLE.hDirac_eq_zero {g : cliffordSmoothFun (n + n)} (hg : PolyLE g 0) : (𝒮).hDirac g = 0 := by
  simp [DiracWeylSystem.hDirac, LinearMap.sum_apply, DiracWeylSystem.dz, hg.D_eq_zero]

private theorem PolyLE.hDiracDagger_eq_zero {g : cliffordSmoothFun (n + n)} (hg : PolyLE g 0) :
    (𝒮).hDiracDagger g = 0 := by
  simp [DiracWeylSystem.hDiracDagger, LinearMap.sum_apply, DiracWeylSystem.dzc, hg.D_eq_zero]

/-- A first-order operator `T` lowering the degree and killing constants: `Δᵖ T` kills the
polynomials of degree `< 2p + 1`. -/
private theorem laplacian_pow_apply_eq_zero {T : Module.End ℂ (cliffordSmoothFun (n + n))}
    (hT : ∀ {g : cliffordSmoothFun (n + n)} {d : ℕ}, PolyLE g d → PolyLE (T g) (d - 1))
    (hT0 : ∀ {g : cliffordSmoothFun (n + n)}, PolyLE g 0 → T g = 0)
    {g : cliffordSmoothFun (n + n)} {d q : ℕ} (hg : PolyLE g d) (h : d < 2 * q + 1) :
    (((𝒮).laplacian ^ q) (T g)) = 0 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [hT0 hg, map_zero]
  · exact (hT hg).laplacian_pow_eq_zero (by omega)

private theorem isPoly_odd₁ (p : ℕ) : IsPoly (hCliffordHermiteOdd₁ n p) :=
  (hCliffordHermite_mem_clifPolyFun p).1.isPoly

private theorem isPoly_odd₂ (p : ℕ) : IsPoly (hCliffordHermiteOdd₂ n p) :=
  (hCliffordHermite_mem_clifPolyFun p).2.1.isPoly

private theorem isPoly_even₁ (p : ℕ) : IsPoly (hCliffordHermiteEven₁ n p) :=
  (hCliffordHermite_mem_clifPolyFun p).2.2.1.isPoly

private theorem isPoly_even₂ (p : ℕ) : IsPoly (hCliffordHermiteEven₂ n p) :=
  (hCliffordHermite_mem_clifPolyFun p).2.2.2.isPoly

/-- **Degree orthogonality, type I**: `⟨f, H_{2q+1}^{(1)}⟩ = 0` for `deg f < 2q + 1`. -/
theorem gaussPair_odd₁_eq_zero {f : cliffordSmoothFun (n + n)} {d q : ℕ} (hf : PolyLE f d)
    (h : d < 2 * q + 1) : gaussPair f (hCliffordHermiteOdd₁ n q) = 0 := by
  refine gaussPair_apply_one_eq_zero
    (gaussAdj_gaussShift_hDiracDagger.mul (gaussAdj_gaussShift_laplacian.pow q)) hf.isPoly ?_
  rw [mul_apply_eq_comp, LinearMap.neg_apply, map_neg,
    laplacian_pow_apply_eq_zero PolyLE.hDirac PolyLE.hDirac_eq_zero hf h, neg_zero]

/-- **Degree orthogonality, type II**. -/
theorem gaussPair_odd₂_eq_zero {f : cliffordSmoothFun (n + n)} {d q : ℕ} (hf : PolyLE f d)
    (h : d < 2 * q + 1) : gaussPair f (hCliffordHermiteOdd₂ n q) = 0 := by
  refine gaussPair_apply_one_eq_zero
    (gaussAdj_gaussShift_hDirac.mul (gaussAdj_gaussShift_laplacian.pow q)) hf.isPoly ?_
  rw [mul_apply_eq_comp, LinearMap.neg_apply, map_neg,
    laplacian_pow_apply_eq_zero PolyLE.hDiracDagger PolyLE.hDiracDagger_eq_zero hf h, neg_zero]

/-- **Degree orthogonality, type III**: `⟨f, H_{2q+2}^{(3)}⟩ = 0` for `deg f < 2q + 2`. -/
theorem gaussPair_even₁_eq_zero {f : cliffordSmoothFun (n + n)} {d q : ℕ} (hf : PolyLE f d)
    (h : d < 2 * q + 2) : gaussPair f (hCliffordHermiteEven₁ n q) = 0 := by
  refine gaussPair_apply_one_eq_zero ((gaussAdj_gaussShift_hDirac.mul
    gaussAdj_gaussShift_hDiracDagger).mul (gaussAdj_gaussShift_laplacian.pow q)) hf.isPoly ?_
  simp only [mul_apply_eq_comp, LinearMap.neg_apply, map_neg, neg_neg]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [PolyLE.hDiracDagger_eq_zero hf, map_zero, map_zero]
  · exact laplacian_pow_apply_eq_zero (d := d - 1) PolyLE.hDirac PolyLE.hDirac_eq_zero
      (PolyLE.hDiracDagger hf) (by omega)

/-- **Degree orthogonality, type IV**. -/
theorem gaussPair_even₂_eq_zero {f : cliffordSmoothFun (n + n)} {d q : ℕ} (hf : PolyLE f d)
    (h : d < 2 * q + 2) : gaussPair f (hCliffordHermiteEven₂ n q) = 0 := by
  refine gaussPair_apply_one_eq_zero ((gaussAdj_gaussShift_hDiracDagger.mul
    gaussAdj_gaussShift_hDirac).mul (gaussAdj_gaussShift_laplacian.pow q)) hf.isPoly ?_
  simp only [mul_apply_eq_comp, LinearMap.neg_apply, map_neg, neg_neg]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [PolyLE.hDirac_eq_zero hf, map_zero, map_zero]
  · exact laplacian_pow_apply_eq_zero (d := d - 1) PolyLE.hDiracDagger PolyLE.hDiracDagger_eq_zero
      (PolyLE.hDirac hf) (by omega)

/-! ## The Laguerre forms on `ℝ^{2n}` -/

/-- **`∂_z† H_{2p+1}^{(1)} = 0`**. -/
private theorem hDiracDagger_odd₁ (p : ℕ) : (𝒮).hDiracDagger (hCliffordHermiteOdd₁ n p) = 0 := by
  rw [hCliffordHermiteOdd₁, ((𝒮).hcHermite_laguerre (fun a => D_smoothOneC a) p).1, map_smul,
    hDiracDagger_hz_radOp (fun a => D_smoothOneC a), smul_zero]

/-- **`∂_z H_{2p+1}^{(2)} = 0`**. -/
private theorem hDirac_odd₂ (p : ℕ) : (𝒮).hDirac (hCliffordHermiteOdd₂ n p) = 0 := by
  rw [hCliffordHermiteOdd₂, ((𝒮).hcHermite_laguerre (fun a => D_smoothOneC a) p).2.1, map_smul,
    hDirac_hzDagger_radOp (fun a => D_smoothOneC a), smul_zero]

/-! ## Orthogonality -/

/-- **Proposition 4.5, the same type**: `⟨H_{2p+1}^{(i)}, H_{2q+1}^{(i)}⟩ = 0` for `p ≠ q`. -/
theorem gaussPair_odd_same (p q : ℕ) (hpq : p ≠ q) :
    gaussPair (hCliffordHermiteOdd₁ n p) (hCliffordHermiteOdd₁ n q) = 0 ∧
    gaussPair (hCliffordHermiteOdd₂ n p) (hCliffordHermiteOdd₂ n q) = 0 := by
  rcases Nat.lt_or_gt_of_ne hpq with h | h
  · exact ⟨gaussPair_odd₁_eq_zero (hCliffordHermite_mem_clifPolyFun p).1 (by omega),
      gaussPair_odd₂_eq_zero (hCliffordHermite_mem_clifPolyFun p).2.1 (by omega)⟩
  · exact ⟨gaussPair_eq_zero_of_swap (isPoly_odd₁ p) (isPoly_odd₁ q)
        (gaussPair_odd₁_eq_zero (hCliffordHermite_mem_clifPolyFun q).1 (by omega)),
      gaussPair_eq_zero_of_swap (isPoly_odd₂ p) (isPoly_odd₂ q)
        (gaussPair_odd₂_eq_zero (hCliffordHermite_mem_clifPolyFun q).2.1 (by omega))⟩

/-- **Proposition 4.5, different types**: `⟨H_{2p+1}^{(1)}, H_{2q+1}^{(2)}⟩ = 0 =
⟨H_{2p+1}^{(2)}, H_{2q+1}^{(1)}⟩` for all `p`, `q`: the adjoint `−Δᵖ∂_z†` of `(∂_z − ½z†)Δ'ᵖ`
kills `H_{2p+1}^{(1)}`. -/
theorem gaussPair_odd_cross (p q : ℕ) :
    gaussPair (hCliffordHermiteOdd₁ n p) (hCliffordHermiteOdd₂ n q) = 0 ∧
    gaussPair (hCliffordHermiteOdd₂ n p) (hCliffordHermiteOdd₁ n q) = 0 := by
  constructor
  · refine gaussPair_apply_one_eq_zero
      (gaussAdj_gaussShift_hDirac.mul (gaussAdj_gaussShift_laplacian.pow q)) (isPoly_odd₁ p) ?_
    rw [mul_apply_eq_comp, LinearMap.neg_apply, hDiracDagger_odd₁, neg_zero, map_zero]
  · refine gaussPair_apply_one_eq_zero
      (gaussAdj_gaussShift_hDiracDagger.mul (gaussAdj_gaussShift_laplacian.pow q)) (isPoly_odd₂ p) ?_
    rw [mul_apply_eq_comp, LinearMap.neg_apply, hDirac_odd₂, neg_zero, map_zero]

/-- **Proposition 4.6 for `p ≠ q`**: the even types of different degrees are orthogonal. -/
theorem gaussPair_even_ne (p q : ℕ) (hpq : p ≠ q) :
    gaussPair (hCliffordHermiteEven₁ n p) (hCliffordHermiteEven₁ n q) = 0 ∧
    gaussPair (hCliffordHermiteEven₂ n p) (hCliffordHermiteEven₂ n q) = 0 ∧
    gaussPair (hCliffordHermiteEven₁ n p) (hCliffordHermiteEven₂ n q) = 0 ∧
    gaussPair (hCliffordHermiteEven₂ n p) (hCliffordHermiteEven₁ n q) = 0 := by
  obtain ⟨-, -, h3p, h4p⟩ := hCliffordHermite_mem_clifPolyFun (n := n) p
  obtain ⟨-, -, h3q, h4q⟩ := hCliffordHermite_mem_clifPolyFun (n := n) q
  rcases Nat.lt_or_gt_of_ne hpq with h | h
  · exact ⟨gaussPair_even₁_eq_zero h3p (by omega), gaussPair_even₂_eq_zero h4p (by omega),
      gaussPair_even₂_eq_zero h3p (by omega), gaussPair_even₁_eq_zero h4p (by omega)⟩
  · exact ⟨gaussPair_eq_zero_of_swap h3p.isPoly h3q.isPoly (gaussPair_even₁_eq_zero h3q (by omega)),
      gaussPair_eq_zero_of_swap h4p.isPoly h4q.isPoly (gaussPair_even₂_eq_zero h4q (by omega)),
      gaussPair_eq_zero_of_swap h3p.isPoly h4q.isPoly (gaussPair_even₁_eq_zero h4q (by omega)),
      gaussPair_eq_zero_of_swap h4p.isPoly h3q.isPoly (gaussPair_even₂_eq_zero h3q (by omega))⟩

/-- **Proposition 4.7**: the odd and the even types are orthogonal, in either order. -/
theorem gaussPair_odd_even (p q : ℕ) :
    gaussPair (hCliffordHermiteOdd₁ n p) (hCliffordHermiteEven₁ n q) = 0 ∧
    gaussPair (hCliffordHermiteOdd₁ n p) (hCliffordHermiteEven₂ n q) = 0 ∧
    gaussPair (hCliffordHermiteOdd₂ n p) (hCliffordHermiteEven₁ n q) = 0 ∧
    gaussPair (hCliffordHermiteOdd₂ n p) (hCliffordHermiteEven₂ n q) = 0 := by
  obtain ⟨h1p, h2p, -, -⟩ := hCliffordHermite_mem_clifPolyFun (n := n) p
  obtain ⟨-, -, h3q, h4q⟩ := hCliffordHermite_mem_clifPolyFun (n := n) q
  rcases Nat.lt_or_ge p (q + 1) with h | h
  · exact ⟨gaussPair_even₁_eq_zero h1p (by omega), gaussPair_even₂_eq_zero h1p (by omega),
      gaussPair_even₁_eq_zero h2p (by omega), gaussPair_even₂_eq_zero h2p (by omega)⟩
  · exact ⟨gaussPair_eq_zero_of_swap h1p.isPoly h3q.isPoly (gaussPair_odd₁_eq_zero h3q (by omega)),
      gaussPair_eq_zero_of_swap h1p.isPoly h4q.isPoly (gaussPair_odd₁_eq_zero h4q (by omega)),
      gaussPair_eq_zero_of_swap h2p.isPoly h3q.isPoly (gaussPair_odd₂_eq_zero h3q (by omega)),
      gaussPair_eq_zero_of_swap h2p.isPoly h4q.isPoly (gaussPair_odd₂_eq_zero h4q (by omega))⟩

end Hermitean

section Erratum

variable {n : ℕ}

local notation "𝒮" => smoothDiracWeylC (n + n)
local notation "𝔈" => complexEucGens (n + n)

private theorem smoothOneC_eq_smoothConst : smoothOneC m = smoothConst (coordOf 1) :=
  cliffordSmoothFun.ext fun ξ => by simp [smoothOneC, coordOf]

/-- `⟨c, 1⟩ = (2π)^{m/2} c†` for a constant `c`. -/
private theorem gaussPair_smoothConst_one (w : V) :
    gaussPair (smoothConst w) (smoothOneC m) =
      (2 * Real.pi) ^ ((m : ℝ) / 2) • cliffordDagger m w := by
  rw [gaussPair]
  simp only [smoothConst_apply, smoothOneC, cliffordCoordMul_cliffordC_one_right]
  rw [show (fun ξ : E => Real.exp (-‖ξ‖ ^ 2 / 2) • cliffordDagger m w) =
    fun ξ : E => Real.exp (-‖ξ‖ ^ 2 / 2) • cliffordDagger m w from rfl, integral_smul_const,
    integral_exp_neg_norm_sq_div_two]

/-- **`(n − β)β ≠ 0` in `ℂ_{2n}` for `n ≥ 2`**: on `𝔣₁†I` it acts as `n − 1`. -/
private theorem spinElt_mul_ne_zero (hn : 2 ≤ n) :
    ((n : ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + n)) - (𝔈).spinElt) * (𝔈).spinElt ≠ 0 := by
  intro h
  set j : Fin n := ⟨0, by omega⟩
  have hx : (𝔈).wittDagger j * (𝔈).hermIdem ≠ 0 := fun h0 => hermIdem_ne_zero (n := n) (by
    have := (𝔈).witt_mul_wittDagger_mul_hermIdem j j
    rwa [ite_eq_left rfl, h0, mul_zero, eq_comm] at this)
  have e : (((n : ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + n)) - (𝔈).spinElt) * (𝔈).spinElt) *
      ((𝔈).wittDagger j * (𝔈).hermIdem) = ((n : ℂ) - 1) • ((𝔈).wittDagger j * (𝔈).hermIdem) := by
    rw [mul_assoc, (𝔈).spinElt_mul_wittDagger_mul_hermIdem, sub_mul,
      (𝔈).spinElt_mul_wittDagger_mul_hermIdem, sub_smul, one_smul, Nat.cast_smul_eq_nsmul,
      nsmul_eq_mul]
  rw [h, zero_mul, eq_comm] at e
  have hn1 : (n : ℂ) - 1 ≠ 0 := by
    rw [sub_ne_zero]; exact_mod_cast (show n ≠ 1 by omega)
  exact hx ((smul_eq_zero.mp e).resolve_left hn1)

/-- **`⟨H_2^{(3)}, H_2^{(4)}⟩ = −¼ (2π)ⁿ [(n − β)β]†`**: the adjoint `∂_z†∂_z` of
`(∂_z† − ½z)(∂_z − ½z†)` carries `H_2^{(3)}` to `−¼(n − β)β`. -/
theorem gaussPair_even₁_zero_even₂_zero :
    gaussPair (hCliffordHermiteEven₁ n 0) (hCliffordHermiteEven₂ n 0) =
      (2 * Real.pi) ^ (((n + n : ℕ) : ℝ) / 2) • cliffordDagger (n + n)
        (coordOf ((-(1 / 4) : ℂ) • (((n : ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + n)) - (𝔈).spinElt) *
          (𝔈).spinElt))) := by
  have hadj := (gaussAdj_gaussShift_hDiracDagger (n := n)).mul gaussAdj_gaussShift_hDirac
    |>.mul (gaussAdj_gaussShift_laplacian.pow 0)
  rw [hCliffordHermiteEven₂, hadj.2.2 _ _ (isPoly_even₁ 0) ⟨0, PolyLE.one 0⟩]
  have e : ((𝒮).laplacian ^ 0 * (-(𝒮).hDiracDagger * -(𝒮).hDirac)) (hCliffordHermiteEven₁ n 0) =
      smoothConst (coordOf ((-(1 / 4) : ℂ) • (((n : ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + n)) -
        (𝔈).spinElt) * (𝔈).spinElt))) := by
    have h := (𝒮).hDiracDagger_hDirac_even_zero (v := smoothOneC (n + n)) (fun a => D_smoothOneC a)
    simp only [pow_zero, one_mul, mul_apply_eq_comp, LinearMap.neg_apply, map_neg, neg_neg]
    rw [hCliffordHermiteEven₁, pow_zero, mul_one, h, spinEuler_eq_smoothCliffordOpCC,
      smoothOneC_eq_smoothConst, smoothCliffordOpCC_smoothConst, ← map_natCast smoothCliffordOpCC,
      LinearMap.sub_apply, smoothCliffordOpCC_smoothConst, smoothCliffordOpCC_smoothConst, mul_one]
    have hsub : ∀ a b : ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + n), coordOf (a - b) =
        coordOf a - coordOf b := fun a b => (coordOf_linear.mk' _).map_sub a b
    refine cliffordSmoothFun.ext fun ξ => ?_
    rw [cliffordSmoothFun.smul_apply, cliffordSmoothFun.sub_apply, smoothConst_apply,
      smoothConst_apply, smoothConst_apply, coordOf_smul, sub_mul, hsub]
  rw [e, gaussPair_smoothConst_one]

/-- **`⟨H_2^{(3)}, H_2^{(4)}⟩ ≠ 0` for `n ≥ 2`**: the even types of the same degree are not
orthogonal. -/
theorem gaussPair_even₁_zero_even₂_zero_ne_zero (hn : 2 ≤ n) :
    gaussPair (hCliffordHermiteEven₁ n 0) (hCliffordHermiteEven₂ n 0) ≠ 0 := by
  rw [gaussPair_even₁_zero_even₂_zero]
  refine smul_ne_zero (by positivity) fun h => ?_
  have h' := congrArg (cliffordDagger (n + n)) h
  rw [cliffordDagger_cliffordDagger, map_zero] at h'
  exact coordOf_ne_zero (smul_ne_zero (by norm_num) (spinElt_mul_ne_zero hn)) h'

end Erratum

section Radial

variable {n : ℕ}

local notation "𝒮" => smoothDiracWeylC (n + n)

variable (n) in
/-- **`H̃_{2p}(X) = 2ᵖ p! L_pⁿ(½|X|²)`** on `ℝ^{2n}`. -/
def hTildeFun (p : ℕ) : cliffordSmoothFun (n + n) :=
  (𝒮).radOp (hTildePoly n p) (smoothOneC (n + n))

variable (n) in
/-- **`K̃_{2p}(X) = (−1)ᵖ 2^{p−2} p! L_p^{n+1}(½|X|²)`** on `ℝ^{2n}`. -/
def kTildeFun (p : ℕ) : cliffordSmoothFun (n + n) :=
  (𝒮).radOp (kTildePoly n p) (smoothOneC (n + n))

/-- `a(½|z|²)` has degree `≤ 2 deg a`. -/
private theorem polyLE_radOp (a : Polynomial ℂ) :
    PolyLE ((𝒮).radOp a (smoothOneC (n + n))) (2 * a.natDegree) := by
  rw [DiracWeylSystem.radOp, Polynomial.aeval_eq_sum_range, LinearMap.sum_apply]
  refine PolyLE.sum _ fun i hi => ?_
  rw [LinearMap.smul_apply, DiracWeylSystem.halfNormSq, smul_pow, LinearMap.smul_apply]
  exact ((PolyLE.hNormSq_pow i (PolyLE.one 0)).mono
    (by have := Finset.mem_range.1 hi; omega)).smul _ |>.smul _

private theorem polyLE_hTildeFun (p : ℕ) : PolyLE (hTildeFun n p) (2 * p) :=
  (polyLE_radOp _).mono (by have := natDegree_hTildePoly_le n p; omega)

private theorem polyLE_kTildeFun (p : ℕ) : PolyLE (kTildeFun n p) (2 * p) :=
  (polyLE_radOp _).mono (by have := natDegree_kTildePoly_le n p; omega)

/-- **(4.4) and its type II twin**: `H_{2p+1}^{(1)} = (−1)ᵖ(−½) z H̃_{2p}`,
`H_{2p+1}^{(2)} = (−1)ᵖ(−½) z† H̃_{2p}`. -/
theorem odd_eq_hTildeFun (p : ℕ) :
    hCliffordHermiteOdd₁ n p = ((-1 : ℂ) ^ p * (-1 / 2)) • (𝒮).hz (hTildeFun n p) ∧
    hCliffordHermiteOdd₂ n p = ((-1 : ℂ) ^ p * (-1 / 2)) • (𝒮).hzDagger (hTildeFun n p) :=
  ⟨((𝒮).hcHermite_laguerre (fun a => D_smoothOneC a) p).1,
    ((𝒮).hcHermite_laguerre (fun a => D_smoothOneC a) p).2.1⟩

/-- **(4.5), (4.6)**: `H_{2p+2}^{(3)} = z†z K̃_{2p} + (−1)^{p+1}½ β H̃_{2p}`,
`H_{2p+2}^{(4)} = z z† K̃_{2p} + (−1)^{p+1}½ (n − β) H̃_{2p}`. -/
theorem even_eq_kTildeFun (p : ℕ) :
    hCliffordHermiteEven₁ n p = (𝒮).hzDagger ((𝒮).hz (kTildeFun n p)) +
      ((-1 : ℂ) ^ (p + 1) * (1 / 2)) • (𝒮).spinEuler (hTildeFun n p) ∧
    hCliffordHermiteEven₂ n p = (𝒮).hz ((𝒮).hzDagger (kTildeFun n p)) +
      ((-1 : ℂ) ^ (p + 1) * (1 / 2)) •
        ((n : Module.End ℂ (cliffordSmoothFun (n + n))) - (𝒮).spinEuler) (hTildeFun n p) :=
  ⟨((𝒮).hcHermite_laguerre (fun a => D_smoothOneC a) p).2.2.1,
    ((𝒮).hcHermite_laguerre (fun a => D_smoothOneC a) p).2.2.2⟩

/-- **(4.7) in Laguerre form**: `H_{2p+2}^{(3)} + H_{2p+2}^{(4)} = r² K̃_{2p} + ½(−1)^{p+1} n H̃_{2p}`. -/
theorem even_add_eq_kTildeFun (p : ℕ) :
    hCliffordHermiteEven₁ n p + hCliffordHermiteEven₂ n p =
      (𝒮).hNormSq (kTildeFun n p) + ((1 / 2 : ℂ) * (-1) ^ (p + 1) * n) • hTildeFun n p := by
  obtain ⟨e3, e4⟩ := even_eq_kTildeFun (n := n) p
  have hN := LinearMap.congr_fun (𝒮).hz_mul_hzDagger_add (kTildeFun n p)
  simp only [LinearMap.add_apply, mul_apply_eq_comp] at hN
  rw [e3, e4, LinearMap.sub_apply, natCast_apply_eq_smul, ← hN]
  rw [← Nat.cast_smul_eq_nsmul ℂ]
  module

/-- `z H̃_{2q}` is a multiple of `H_{2q+1}^{(1)}`: it is orthogonal to the polynomials of degree
`< 2q + 1`. -/
private theorem gaussPair_hz_hTildeFun_eq_zero {f : cliffordSmoothFun (n + n)} {d q : ℕ} (hf : PolyLE f d)
    (h : d < 2 * q + 1) : gaussPair f ((𝒮).hz (hTildeFun n q)) = 0 := by
  have h1 := gaussPair_odd₁_eq_zero hf h
  rw [(odd_eq_hTildeFun q).1, gaussPair_smul_right] at h1
  exact (smul_eq_zero.mp h1).resolve_left (mul_ne_zero (pow_ne_zero _ (by norm_num)) (by norm_num))

private theorem gaussPair_hzDagger_hTildeFun_eq_zero {f : cliffordSmoothFun (n + n)} {d q : ℕ}
    (hf : PolyLE f d) (h : d < 2 * q + 1) : gaussPair f ((𝒮).hzDagger (hTildeFun n q)) = 0 := by
  have h1 := gaussPair_odd₂_eq_zero hf h
  rw [(odd_eq_hTildeFun q).2, gaussPair_smul_right] at h1
  exact (smul_eq_zero.mp h1).resolve_left (mul_ne_zero (pow_ne_zero _ (by norm_num)) (by norm_num))

theorem PolyLE.spinEuler {g : cliffordSmoothFun (n + n)} {d : ℕ} (hg : PolyLE g d) :
    PolyLE ((𝒮).spinEuler g) d := by
  rw [DiracWeylSystem.spinEuler, LinearMap.sum_apply]
  exact PolyLE.sum _ fun j _ => by rw [mul_apply_eq_comp]; exact (hg.witt j).wittDagger j

/-- `(−∂_X')^{2q+2} = (−1)^{q+1} Δ'^{q+1}`: the radial `H_{2q+2}`. -/
private theorem gaussShift_dirac_pow_even (q : ℕ) :
    ((𝒮).gaussShift.dirac) ^ (2 * q + 2) = ((-1 : ℂ) ^ (q + 1)) • (𝒮).gaussShift.laplacian ^ (q + 1) := by
  rw [show 2 * q + 2 = 2 * (q + 1) by ring, pow_mul, sq, dirac_mul_dirac, ← neg_one_smul ℂ, smul_pow]

/-- **(4.7)**: `H_{2p+2}^{(3)} + H_{2p+2}^{(4)} = (−1)^{p+1}¼ H_{2p+2}`, `H_{2p+2} = (−∂_X')^{2p+2} 1`. -/
theorem even_add_eq_rchp (p : ℕ) :
    hCliffordHermiteEven₁ n p + hCliffordHermiteEven₂ n p =
      ((-1 : ℂ) ^ (p + 1) * (1 / 4)) • (((𝒮).gaussShift.dirac) ^ (2 * p + 2)) (smoothOneC (n + n)) := by
  rw [(hCliffordHermite_recurrence p).2.2.2.2.2.2.2.2, gaussShift_dirac_pow_even, LinearMap.smul_apply,
    smul_smul]
  congr 1
  rw [mul_comm, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
  norm_num

/-- **The closed forms** [BDeSDeSS07, §4]: `H_{2p+1}^{(1)} = 4ᵖ((∂_z† − ½z)(∂_z − ½z†))ᵖ H_1^{(1)}`,
`H_{2p+1}^{(2)} = 4ᵖ((∂_z − ½z†)(∂_z† − ½z))ᵖ H_1^{(2)}`, with the low degrees. -/
theorem hCliffordHermite_closed (p : ℕ) :
    hCliffordHermiteOdd₁ n 0 = (-(1 / 2 : ℂ)) • (𝒮).hz (smoothOneC (n + n)) ∧
    hCliffordHermiteOdd₂ n 0 = (-(1 / 2 : ℂ)) • (𝒮).hzDagger (smoothOneC (n + n)) ∧
    hCliffordHermiteEven₁ n 0 = (𝒮).gaussShift.hDirac (hCliffordHermiteOdd₁ n 0) ∧
    hCliffordHermiteEven₂ n 0 = (𝒮).gaussShift.hDiracDagger (hCliffordHermiteOdd₂ n 0) ∧
    hCliffordHermiteOdd₁ n p = ((4 : ℂ) ^ p) •
      (((𝒮).gaussShift.hDiracDagger * (𝒮).gaussShift.hDirac) ^ p) (hCliffordHermiteOdd₁ n 0) ∧
    hCliffordHermiteOdd₂ n p = ((4 : ℂ) ^ p) •
      (((𝒮).gaussShift.hDirac * (𝒮).gaussShift.hDiracDagger) ^ p) (hCliffordHermiteOdd₂ n 0) := by
  refine ⟨hCliffordHermite_zero.1, hCliffordHermite_zero.2.1, (hCliffordHermite_recurrence 0).1,
    (hCliffordHermite_recurrence 0).2.1, ?_, ?_⟩
  · rw [hCliffordHermiteOdd₁, (𝒮).gaussShift.hDiracDagger_mul_laplacian_pow p, LinearMap.smul_apply,
      hCliffordHermiteOdd₁, pow_zero, mul_one, mul_apply_eq_comp]
  · rw [hCliffordHermiteOdd₂, (𝒮).gaussShift.hDirac_mul_laplacian_pow p, LinearMap.smul_apply,
      hCliffordHermiteOdd₂, pow_zero, mul_one, mul_apply_eq_comp]

/-- **Lemma 4.2**: `H̃_{2p}` is orthogonal to the radial `H_{2q+2}` for `p ≤ q`, and `r² K̃_{2p}`
for `p < q`. -/
theorem lemma_4_2 (p q : ℕ) :
    (p ≤ q → gaussPair (hTildeFun n p)
      ((((𝒮).gaussShift.dirac) ^ (2 * q + 2)) (smoothOneC (n + n))) = 0) ∧
    (p < q → gaussPair ((𝒮).hNormSq (kTildeFun n p))
      ((((𝒮).gaussShift.dirac) ^ (2 * q + 2)) (smoothOneC (n + n))) = 0) := by
  rw [gaussShift_dirac_pow_even, LinearMap.smul_apply]
  refine ⟨fun h => ?_, fun h => ?_⟩ <;> rw [gaussPair_smul_right]
  · rw [gaussPair_laplacian_pow_one_eq_zero (polyLE_hTildeFun p) (by omega), smul_zero]
  · rw [gaussPair_laplacian_pow_one_eq_zero (PolyLE.hNormSq (polyLE_kTildeFun p)) (by omega),
      smul_zero]

/-- **`⟨F, |z|² G⟩ = ⟨z F, z G⟩ + ⟨z† F, z† G⟩`**. -/
private theorem gaussPair_hNormSq_right {F G : cliffordSmoothFun (n + n)} (hF : IsPoly F) (hG : IsPoly G) :
    gaussPair F ((𝒮).hNormSq G) =
      gaussPair ((𝒮).hzDagger F) ((𝒮).hzDagger G) + gaussPair ((𝒮).hz F) ((𝒮).hz G) := by
  have hN := LinearMap.congr_fun (𝒮).hz_mul_hzDagger_add G
  simp only [LinearMap.add_apply, mul_apply_eq_comp] at hN
  rw [← hN, gaussPair_add_right hF (gaussAdj_hz.1 _ (gaussAdj_hzDagger.1 _ hG))
      (gaussAdj_hzDagger.1 _ (gaussAdj_hz.1 _ hG)),
    gaussAdj_hz.2.2 _ _ hF (gaussAdj_hzDagger.1 _ hG), gaussAdj_hzDagger.2.2 _ _ hF (gaussAdj_hz.1 _ hG)]

/-- **Corollary 4.3**: for `p < q`, `r² K̃_{2p}` is orthogonal to `H̃_{2q}`, `H_{2q+2}^{(3)}` and
`H_{2q+2}^{(4)}`. -/
theorem corollary_4_3 {p q : ℕ} (h : p < q) :
    gaussPair ((𝒮).hNormSq (kTildeFun n p)) (hTildeFun n q) = 0 ∧
    gaussPair ((𝒮).hNormSq (kTildeFun n p)) (hCliffordHermiteEven₁ n q) = 0 ∧
    gaussPair ((𝒮).hNormSq (kTildeFun n p)) (hCliffordHermiteEven₂ n q) = 0 := by
  have hK := polyLE_kTildeFun (n := n) p
  refine ⟨?_, gaussPair_even₁_eq_zero (PolyLE.hNormSq hK) (by omega),
    gaussPair_even₂_eq_zero (PolyLE.hNormSq hK) (by omega)⟩
  rw [← gaussAdj_hNormSq.2.2 _ _ hK.isPoly (polyLE_hTildeFun q).isPoly,
    gaussPair_hNormSq_right hK.isPoly (polyLE_hTildeFun q).isPoly,
    gaussPair_hzDagger_hTildeFun_eq_zero (PolyLE.hzDagger hK) (by omega),
    gaussPair_hz_hTildeFun_eq_zero (PolyLE.hz hK) (by omega), add_zero]

/-- `β z†z = z†z β`. -/
private theorem spinEuler_hzDagger_hz (g : cliffordSmoothFun (n + n)) :
    (𝒮).spinEuler ((𝒮).hzDagger ((𝒮).hz g)) = (𝒮).hzDagger ((𝒮).hz ((𝒮).spinEuler g)) := by
  have h1 := LinearMap.congr_fun (𝒮).spinEuler_mul_hzDagger ((𝒮).hz g)
  have h2 := LinearMap.congr_fun (𝒮).spinEuler_mul_hz g
  simp only [LinearMap.add_apply, LinearMap.sub_apply, mul_apply_eq_comp] at h1 h2
  rw [h1, h2, map_sub]; abel

/-- `β z z† = z z† β`. -/
private theorem spinEuler_hz_hzDagger (g : cliffordSmoothFun (n + n)) :
    (𝒮).spinEuler ((𝒮).hz ((𝒮).hzDagger g)) = (𝒮).hz ((𝒮).hzDagger ((𝒮).spinEuler g)) := by
  have h1 := LinearMap.congr_fun (𝒮).spinEuler_mul_hz ((𝒮).hzDagger g)
  have h2 := LinearMap.congr_fun (𝒮).spinEuler_mul_hzDagger g
  simp only [LinearMap.add_apply, LinearMap.sub_apply, mul_apply_eq_comp] at h1 h2
  rw [h1, h2, map_add]; abel

/-- **Corollary 4.4**: for `p < q`, `z†z K̃_{2p}` and `z z† K̃_{2p}` are orthogonal to `z†z K̃_{2q}`,
`z z† K̃_{2q}`, `H_{2q+2}^{(3)}` and `H_{2q+2}^{(4)}`. -/
theorem corollary_4_4 {p q : ℕ} (h : p < q) :
    (gaussPair ((𝒮).hzDagger ((𝒮).hz (kTildeFun n p))) ((𝒮).hzDagger ((𝒮).hz (kTildeFun n q))) = 0 ∧
      gaussPair ((𝒮).hzDagger ((𝒮).hz (kTildeFun n p))) ((𝒮).hz ((𝒮).hzDagger (kTildeFun n q))) = 0 ∧
      gaussPair ((𝒮).hzDagger ((𝒮).hz (kTildeFun n p))) (hCliffordHermiteEven₁ n q) = 0 ∧
      gaussPair ((𝒮).hzDagger ((𝒮).hz (kTildeFun n p))) (hCliffordHermiteEven₂ n q) = 0) ∧
    (gaussPair ((𝒮).hz ((𝒮).hzDagger (kTildeFun n p))) ((𝒮).hzDagger ((𝒮).hz (kTildeFun n q))) = 0 ∧
      gaussPair ((𝒮).hz ((𝒮).hzDagger (kTildeFun n p))) ((𝒮).hz ((𝒮).hzDagger (kTildeFun n q))) = 0 ∧
      gaussPair ((𝒮).hz ((𝒮).hzDagger (kTildeFun n p))) (hCliffordHermiteEven₁ n q) = 0 ∧
      gaussPair ((𝒮).hz ((𝒮).hzDagger (kTildeFun n p))) (hCliffordHermiteEven₂ n q) = 0) := by
  have hK := polyLE_kTildeFun (n := n) p
  have hKq := polyLE_kTildeFun (n := n) q
  have hH := polyLE_hTildeFun (n := n) q
  have hA : PolyLE ((𝒮).hzDagger ((𝒮).hz (kTildeFun n p))) (2 * p + 1 + 1) := hK.hz.hzDagger
  have hB : PolyLE ((𝒮).hz ((𝒮).hzDagger (kTildeFun n p))) (2 * p + 1 + 1) := hK.hzDagger.hz
  have hzz := LinearMap.congr_fun (𝒮).hz_mul_hz
  have hzz' := LinearMap.congr_fun (𝒮).hzDagger_mul_hzDagger
  simp only [mul_apply_eq_comp, LinearMap.zero_apply] at hzz hzz'
  -- the mixed products vanish
  have m1 : gaussPair ((𝒮).hzDagger ((𝒮).hz (kTildeFun n p))) ((𝒮).hz ((𝒮).hzDagger (kTildeFun n q))) =
      0 := by
    rw [← gaussAdj_hz.2.2 _ _ hK.hz.isPoly (hKq.hzDagger.hz.isPoly), hzz, gaussPair_zero_right]
  have m2 : gaussPair ((𝒮).hz ((𝒮).hzDagger (kTildeFun n p))) ((𝒮).hzDagger ((𝒮).hz (kTildeFun n q))) =
      0 := by
    rw [← gaussAdj_hzDagger.2.2 _ _ hK.hzDagger.isPoly (hKq.hz.hzDagger.isPoly), hzz',
      gaussPair_zero_right]
  obtain ⟨e3, e4⟩ := even_eq_kTildeFun (n := n) q
  have hβK : PolyLE ((𝒮).spinEuler (kTildeFun n p)) (2 * p) := hK.spinEuler
  -- `⟨z†z K̃_{2p}, β H̃_{2q}⟩ = ⟨z β K̃_{2p}, z H̃_{2q}⟩ = 0`
  have a1 : gaussPair ((𝒮).hzDagger ((𝒮).hz (kTildeFun n p))) ((𝒮).spinEuler (hTildeFun n q)) = 0 := by
    rw [gaussAdj_spinEuler.2.2 _ _ hA.isPoly hH.isPoly, spinEuler_hzDagger_hz,
      ← gaussAdj_hz.2.2 _ _ hβK.hz.isPoly hH.isPoly]
    exact gaussPair_hz_hTildeFun_eq_zero hβK.hz (by omega)
  have b1 : gaussPair ((𝒮).hz ((𝒮).hzDagger (kTildeFun n p))) (hTildeFun n q) = 0 := by
    rw [← gaussAdj_hzDagger.2.2 _ _ hK.hzDagger.isPoly hH.isPoly]
    exact gaussPair_hzDagger_hTildeFun_eq_zero hK.hzDagger (by omega)
  have b2 : gaussPair ((𝒮).hz ((𝒮).hzDagger (kTildeFun n p))) ((𝒮).spinEuler (hTildeFun n q)) = 0 := by
    rw [gaussAdj_spinEuler.2.2 _ _ hB.isPoly hH.isPoly, spinEuler_hz_hzDagger,
      ← gaussAdj_hzDagger.2.2 _ _ hβK.hzDagger.isPoly hH.isPoly]
    exact gaussPair_hzDagger_hTildeFun_eq_zero hβK.hzDagger (by omega)
  have hsplit3 : (𝒮).hzDagger ((𝒮).hz (kTildeFun n q)) = hCliffordHermiteEven₁ n q +
      (-((-1 : ℂ) ^ (q + 1) * (1 / 2))) • (𝒮).spinEuler (hTildeFun n q) := by rw [e3]; module
  have hsplit4 : (𝒮).hz ((𝒮).hzDagger (kTildeFun n q)) = hCliffordHermiteEven₂ n q +
      (-((-1 : ℂ) ^ (q + 1) * (1 / 2) * n)) • hTildeFun n q +
        ((-1 : ℂ) ^ (q + 1) * (1 / 2)) • (𝒮).spinEuler (hTildeFun n q) := by
    rw [e4, LinearMap.sub_apply, natCast_apply_eq_smul, ← Nat.cast_smul_eq_nsmul ℂ]; module
  have hE3 := (hCliffordHermite_mem_clifPolyFun (n := n) q).2.2.1
  have hE4 := (hCliffordHermite_mem_clifPolyFun (n := n) q).2.2.2
  have hβH : IsPoly ((𝒮).spinEuler (hTildeFun n q)) := hH.spinEuler.isPoly
  refine ⟨⟨?_, m1, gaussPair_even₁_eq_zero hA (by omega), gaussPair_even₂_eq_zero hA (by omega)⟩,
    ⟨m2, ?_, gaussPair_even₁_eq_zero hB (by omega), gaussPair_even₂_eq_zero hB (by omega)⟩⟩
  · rw [hsplit3, gaussPair_add_right hA.isPoly hE3.isPoly (hβH.smul _), gaussPair_smul_right, a1,
      gaussPair_even₁_eq_zero hA (by omega), smul_zero, add_zero]
  · rw [hsplit4, gaussPair_add_right hB.isPoly (hE4.isPoly.add (hH.isPoly.smul _)) (hβH.smul _),
      gaussPair_add_right hB.isPoly hE4.isPoly (hH.isPoly.smul _), gaussPair_smul_right,
      gaussPair_smul_right, b1, b2, gaussPair_even₂_eq_zero hB (by omega)]
    simp

end Radial

section Dagger

variable {n : ℕ}

local notation "𝒮" => smoothDiracWeylC (n + n)
local notation "𝔈" => complexEucGens (n + n)

/-- **`Iⱼ² = Iⱼ`**: `𝔣ⱼ𝔣ⱼ†𝔣ⱼ𝔣ⱼ† = 𝔣ⱼ(1 − 𝔣ⱼ𝔣ⱼ†)𝔣ⱼ† = 𝔣ⱼ𝔣ⱼ†`. -/
theorem wittIdem_mul_self (j : Fin n) : (𝔈).wittIdem j * (𝔈).wittIdem j = (𝔈).wittIdem j := by
  have h1 : (𝔈).wittDagger j * (𝔈).witt j = 1 - (𝔈).witt j * (𝔈).wittDagger j := by
    have := (𝔈).witt_mul_wittDagger_add j j
    rw [ite_eq_left rfl] at this
    rw [← this]; abel
  calc (𝔈).wittIdem j * (𝔈).wittIdem j = (𝔈).witt j * ((𝔈).wittDagger j * (𝔈).witt j) *
        (𝔈).wittDagger j := by simp only [CliffordGens.wittIdem, mul_assoc]
    _ = (𝔈).wittIdem j := by
      rw [h1, mul_sub, mul_one, sub_mul, ← mul_assoc ((𝔈).witt j) ((𝔈).witt j), (𝔈).witt_mul_self,
        zero_mul, zero_mul, sub_zero]
      rfl

theorem coordOf_mul (a b : ℂ ⊗[ℝ] EuclideanCliffordAlgebra m) :
    coordOf (a * b) = cliffordCoordMul (coordOf a) (coordOf b) := by
  have hadd : ∀ u v : ℂ ⊗[ℝ] EuclideanCliffordAlgebra m, coordOf (u + v) = coordOf u + coordOf v :=
    fun u v => (coordOf_linear.mk' _).map_add u v
  induction a using TensorProduct.inductionOn with
  | tmul c x =>
    rw [← cliffordMulCC_coordOf, cliffordMulCC_tmul, coordOf_tmul, cliffordCoordMul_smul_left,
      cliffordCoordMul_cliffordC_left]
  | add x y hx hy => rw [add_mul, hadd, hadd, hx, hy, cliffordCoordMul_add_left]

private theorem cliffordDagger_coordOf_vecG (u : Fin m → ℂ) :
    cliffordDagger m (coordOf ((complexEucGens m).vecG u)) =
      coordOf ((complexEucGens m).vecG fun a => -starRingEnd ℂ (u a)) := by
  simp only [CliffordGens.vecG]
  rw [show coordOf (∑ a, u a • (complexEucGens m).G a) = coordOfLinear (∑ a, u a • (complexEucGens m).G a)
    from rfl, show coordOf (∑ a, -starRingEnd ℂ (u a) • (complexEucGens m).G a) =
      coordOfLinear (∑ a, -starRingEnd ℂ (u a) • (complexEucGens m).G a) from rfl, map_sum, map_sum,
    map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [map_smul]
  rw [show coordOfLinear ((complexEucGens m).G a) = cliffordC m (euclideanCliffordGenerator a) by
    show coordOf ((1 : ℂ) ⊗ₜ _) = _; rw [coordOf_tmul, one_smul], cliffordDagger_smul,
    cliffordDagger_cliffordC_generator, smul_neg, neg_smul]

private theorem wittDaggerCoeff_eq (j : Fin n) :
    CliffordGens.wittDaggerCoeff j = fun a => -starRingEnd ℂ (CliffordGens.wittCoeff j a) := by
  funext a
  refine Fin.addCases (fun i => ?_) (fun i => ?_) a <;>
    simp only [CliffordGens.wittDaggerCoeff, CliffordGens.wittCoeff, Fin.append_left, Fin.append_right] <;>
    by_cases h : i = j <;> simp [h, map_div₀, map_ofNat, neg_div]

private theorem cliffordDagger_coordOf_witt (j : Fin n) :
    cliffordDagger (n + n) (coordOf ((𝔈).witt j)) = coordOf ((𝔈).wittDagger j) := by
  rw [CliffordGens.witt, CliffordGens.wittDagger, cliffordDagger_coordOf_vecG, wittDaggerCoeff_eq]

private theorem cliffordDagger_coordOf_wittDagger (j : Fin n) :
    cliffordDagger (n + n) (coordOf ((𝔈).wittDagger j)) = coordOf ((𝔈).witt j) := by
  rw [← cliffordDagger_coordOf_witt, cliffordDagger_cliffordDagger]

theorem cliffordDagger_coordOf_hvec (z : Fin n → ℂ) :
    cliffordDagger (n + n) (coordOf ((𝔈).hvec z)) = coordOf ((𝔈).hvecDagger z) := by
  simp only [CliffordGens.hvec, CliffordGens.hvecDagger]
  rw [show coordOf (∑ j, z j • (𝔈).witt j) = coordOfLinear (∑ j, z j • (𝔈).witt j) from rfl,
    show coordOf (∑ j, starRingEnd ℂ (z j) • (𝔈).wittDagger j) =
      coordOfLinear (∑ j, starRingEnd ℂ (z j) • (𝔈).wittDagger j) from rfl, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [map_smul]
  exact (cliffordDagger_smul _ _).trans (by rw [show coordOfLinear ((𝔈).witt j) = coordOf ((𝔈).witt j)
    from rfl, cliffordDagger_coordOf_witt]; rfl)

theorem cliffordDagger_coordOf_hvecDagger (z : Fin n → ℂ) :
    cliffordDagger (n + n) (coordOf ((𝔈).hvecDagger z)) = coordOf ((𝔈).hvec z) := by
  rw [← cliffordDagger_coordOf_hvec, cliffordDagger_cliffordDagger]

theorem cliffordDagger_coordOf_mul (a b : ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + n)) :
    cliffordDagger (n + n) (coordOf (a * b)) =
      cliffordCoordMul (cliffordDagger (n + n) (coordOf b)) (cliffordDagger (n + n) (coordOf a)) := by
  rw [coordOf_mul, cliffordDagger_mul]

private theorem cliffordDagger_coordOf_spinElt :
    cliffordDagger (n + n) (coordOf (𝔈).spinElt) = coordOf (𝔈).spinElt := by
  simp only [CliffordGens.spinElt]
  rw [show coordOf (∑ j, (𝔈).wittDagger j * (𝔈).witt j) =
    coordOfLinear (∑ j, (𝔈).wittDagger j * (𝔈).witt j) from rfl, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  show cliffordDagger _ (coordOf _) = coordOf _
  rw [cliffordDagger_coordOf_mul, cliffordDagger_coordOf_witt, cliffordDagger_coordOf_wittDagger,
    coordOf_mul]

private theorem cliffordDagger_coordOf_one : cliffordDagger m (coordOf 1) = coordOf 1 := by
  rw [show (1 : ℂ ⊗[ℝ] EuclideanCliffordAlgebra m) = (1 : ℂ) ⊗ₜ 1 from rfl, coordOf_tmul, one_smul,
    cliffordDagger_cliffordC, cliffordConj_one]

/-- The radial `a(½|z|²)` of a real polynomial is a real multiple of `1` at every point. -/
private theorem radOp_real_apply (P : Polynomial ℝ) (ξ : EuclideanSpace ℝ (Fin (n + n))) :
    ∃ s : ℝ, (𝒮).radOp (P.map Complex.ofRealHom) (smoothOneC (n + n)) ξ = coordOf ((s : ℂ) • 1) := by
  induction P using Polynomial.induction_on with
  | C c =>
    refine ⟨c, ?_⟩
    rw [Polynomial.map_C, Complex.ofRealHom_eq_coe, DiracWeylSystem.radOp_C, cliffordSmoothFun.smul_apply,
      coordOf_smul]
    congr 1
    simp [smoothOneC, coordOf]
  | add P Q hP hQ =>
    obtain ⟨a, ha⟩ := hP; obtain ⟨b, hb⟩ := hQ
    refine ⟨a + b, ?_⟩
    rw [Polynomial.map_add, DiracWeylSystem.radOp_add, LinearMap.add_apply,
      cliffordSmoothFun.add_apply, ha, hb, coordOf_smul, coordOf_smul, coordOf_smul, ← add_smul]
    push_cast; rfl
  | monomial k c ih =>
    obtain ⟨a, ha⟩ := ih
    refine ⟨a * ((1 / 2) * ∑ j, Complex.normSq (zAt ξ j)), ?_⟩
    rw [pow_succ, ← mul_assoc, Polynomial.map_mul, Polynomial.map_X, mul_comm _ Polynomial.X,
      DiracWeylSystem.radOp_X_mul, mul_apply_eq_comp, DiracWeylSystem.halfNormSq,
      LinearMap.smul_apply, cliffordSmoothFun.smul_apply, hNormSq_apply, ha, coordOf_smul,
      coordOf_smul, smul_smul, smul_smul]
    congr 1
    push_cast
    simp only [Complex.mul_conj]
    ring

private theorem map_hTildeReal (p : ℕ) : (hTildeReal n p).map Complex.ofRealHom = hTildePoly n p := by
  simp [hTildeReal, hTildePoly, lagC, Polynomial.map_mul]

private theorem map_kTildeReal (p : ℕ) : (kTildeReal n p).map Complex.ofRealHom = kTildePoly n p := by
  simp [kTildeReal, kTildePoly, lagC, Polynomial.map_mul]

theorem hz_apply_of_eq {g : cliffordSmoothFun (n + n)} {ξ : EuclideanSpace ℝ (Fin (n + n))}
    {mu : ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + n)} (h : g ξ = coordOf mu) :
    (𝒮).hz g ξ = coordOf ((𝔈).hvec (zAt ξ) * mu) := by
  have : (𝒮).hz g ξ = (𝒮).hz (smoothConst (coordOf mu)) ξ := by
    simp only [DiracWeylSystem.hz, LinearMap.sum_apply, mul_apply_eq_comp, cliffordSmoothFun.sum_apply,
      ← smoothCliffordOpCC_witt, smoothCliffordOpCC_apply, zCoord_apply, h, smoothConst_apply]
  rw [this, hz_smoothConst_apply]

theorem hzDagger_apply_of_eq {g : cliffordSmoothFun (n + n)} {ξ : EuclideanSpace ℝ (Fin (n + n))}
    {mu : ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + n)} (h : g ξ = coordOf mu) :
    (𝒮).hzDagger g ξ = coordOf ((𝔈).hvecDagger (zAt ξ) * mu) := by
  have : (𝒮).hzDagger g ξ = (𝒮).hzDagger (smoothConst (coordOf mu)) ξ := by
    simp only [DiracWeylSystem.hzDagger, LinearMap.sum_apply, mul_apply_eq_comp,
      cliffordSmoothFun.sum_apply, ← smoothCliffordOpCC_wittDagger, smoothCliffordOpCC_apply,
      zcCoord_apply, h, smoothConst_apply]
  rw [this, hzDagger_smoothConst_apply]

private theorem spinEuler_apply_of_eq {g : cliffordSmoothFun (n + n)} {ξ : EuclideanSpace ℝ (Fin (n + n))}
    {mu : ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + n)} (h : g ξ = coordOf mu) :
    (𝒮).spinEuler g ξ = coordOf ((𝔈).spinElt * mu) := by
  rw [spinEuler_eq_smoothCliffordOpCC, smoothCliffordOpCC_apply, h, cliffordMulCC_coordOf]

/-- **`(H_{2p+1}^{(1)})† = H_{2p+1}^{(2)}`** [BDeSDeSS07, §4]: the odd types are mutually adjoint. -/
theorem cliffordDagger_odd (p : ℕ) (ξ : EuclideanSpace ℝ (Fin (n + n))) :
    cliffordDagger (n + n) (hCliffordHermiteOdd₁ n p ξ) = hCliffordHermiteOdd₂ n p ξ ∧
    cliffordDagger (n + n) (hCliffordHermiteOdd₂ n p ξ) = hCliffordHermiteOdd₁ n p ξ := by
  obtain ⟨s, hs⟩ := radOp_real_apply (n := n) (hTildeReal n p) ξ
  rw [map_hTildeReal] at hs
  change hTildeFun n p ξ = _ at hs
  obtain ⟨e1, e2⟩ := odd_eq_hTildeFun (n := n) p
  have hc : starRingEnd ℂ ((-1 : ℂ) ^ p * (-1 / 2)) = (-1 : ℂ) ^ p * (-1 / 2) := by
    rw [show ((-1 : ℂ) ^ p * (-1 / 2)) = (((-1 : ℝ) ^ p * (-1 / 2) : ℝ) : ℂ) by push_cast; ring,
      Complex.conj_ofReal]
  have d1 : cliffordDagger (n + n) (hCliffordHermiteOdd₁ n p ξ) = hCliffordHermiteOdd₂ n p ξ := by
    rw [e1, e2, cliffordSmoothFun.smul_apply, cliffordSmoothFun.smul_apply, hz_apply_of_eq hs,
      hzDagger_apply_of_eq hs, cliffordDagger_smul, hc, mul_smul_comm, mul_one, mul_smul_comm, mul_one,
      coordOf_smul, coordOf_smul, cliffordDagger_smul, Complex.conj_ofReal, cliffordDagger_coordOf_hvec]
  exact ⟨d1, by rw [← d1, cliffordDagger_cliffordDagger]⟩

/-- **`(H_{2p+2}^{(3)})† = H_{2p+2}^{(3)}`, `(H_{2p+2}^{(4)})† = H_{2p+2}^{(4)}`** [BDeSDeSS07, §4]:
the even types are self-adjoint. -/
theorem cliffordDagger_even (p : ℕ) (ξ : EuclideanSpace ℝ (Fin (n + n))) :
    cliffordDagger (n + n) (hCliffordHermiteEven₁ n p ξ) = hCliffordHermiteEven₁ n p ξ ∧
    cliffordDagger (n + n) (hCliffordHermiteEven₂ n p ξ) = hCliffordHermiteEven₂ n p ξ := by
  obtain ⟨s, hs⟩ := radOp_real_apply (n := n) (hTildeReal n p) ξ
  obtain ⟨k, hk⟩ := radOp_real_apply (n := n) (kTildeReal n p) ξ
  rw [map_hTildeReal] at hs
  rw [map_kTildeReal] at hk
  change hTildeFun n p ξ = _ at hs
  change kTildeFun n p ξ = _ at hk
  obtain ⟨e3, e4⟩ := even_eq_kTildeFun (n := n) p
  have hc : starRingEnd ℂ ((-1 : ℂ) ^ (p + 1) * (1 / 2)) = (-1 : ℂ) ^ (p + 1) * (1 / 2) := by
    rw [show ((-1 : ℂ) ^ (p + 1) * (1 / 2)) = (((-1 : ℝ) ^ (p + 1) * (1 / 2) : ℝ) : ℂ) by push_cast; ring,
      Complex.conj_ofReal]
  have hzk := hz_apply_of_eq hk
  have hzk' := hzDagger_apply_of_eq hk
  have hA := hzDagger_apply_of_eq hzk
  have hB := hz_apply_of_eq hzk'
  have hβ := spinEuler_apply_of_eq hs
  have hsd : ∀ (a b : ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + n)), cliffordDagger (n + n) (coordOf a) = coordOf b →
      cliffordDagger (n + n) (coordOf b) = coordOf a := fun a b h => by
    rw [← h, cliffordDagger_cliffordDagger]
  have mulr : ∀ (x : ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + n)) (r : ℝ), x * ((r : ℂ) • 1) = (r : ℂ) • x :=
    fun x r => by rw [mul_smul_comm, mul_one]
  constructor
  · rw [e3, cliffordSmoothFun.add_apply, cliffordSmoothFun.smul_apply, hA, hβ, map_add, cliffordDagger_smul,
      hc]
    congr 1
    · rw [mulr, mul_smul_comm, coordOf_smul, cliffordDagger_smul, Complex.conj_ofReal, coordOf_mul,
        cliffordDagger_mul, cliffordDagger_coordOf_hvec, cliffordDagger_coordOf_hvecDagger, ← coordOf_mul]
    · rw [mulr, coordOf_smul, cliffordDagger_smul, Complex.conj_ofReal, cliffordDagger_coordOf_spinElt]
  · rw [e4, cliffordSmoothFun.add_apply, cliffordSmoothFun.smul_apply, hB, LinearMap.sub_apply,
      natCast_apply_eq_smul, cliffordSmoothFun.sub_apply, hβ, map_add, cliffordDagger_smul, hc]
    congr 1
    · rw [mulr, mul_smul_comm, coordOf_smul, cliffordDagger_smul, Complex.conj_ofReal, coordOf_mul,
        cliffordDagger_mul, cliffordDagger_coordOf_hvec, cliffordDagger_coordOf_hvecDagger, ← coordOf_mul]
    · rw [map_sub, show ((n • hTildeFun n p) ξ) = n • hTildeFun n p ξ from rfl, map_nsmul, hs, mulr,
        coordOf_smul, coordOf_smul, cliffordDagger_smul, cliffordDagger_smul, Complex.conj_ofReal,
        cliffordDagger_coordOf_spinElt, cliffordDagger_coordOf_one]

end Dagger

end CliffordAnalysis
