/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Polyaxial.Block.BlockSeparatelyMonogenicTaylor

/-!
# The form (3.9) of the components of a separately monogenic function, blocks of size 2

[DSS92, II.3.4.2, pp. 249–251] takes `ℝ^{2N} = ℝ² × ⋯ × ℝ²` and arrives at the form (3.9) of the
components of a separately monogenic function, `Π_{(k)} f = (∏_j z_j^{k_j}) C`, with
`z_j = x_{2j−1} + i_j x_{2j}`, `i_j = −e_{2j−1} e_{2j}`, and `C` a constant. Here, for blocks of
size 2 with coordinates `a_j, b_j` (`polyIndex m j 0`, `polyIndex m j 1`) and
`i_j = e_{b_j} e_{a_j}` (`planeUnit`, `i_j² = −1`):

* `eq_cos_smul_add_sin_smul_of_hasDerivAt` — the solutions of `Φ' = k JΦ`, `J² = −1`, are
  `Φ(t) = cos(kt) Φ(0) + sin(kt) JΦ(0)` (the angular equation (3.8)).
* `cliffordPolynomialRealize_eq_planeComplexVariable_pow_mul` — **one plane**: if
  `(e_a ∂_a + e_b ∂_b) P = 0` and `(x_a ∂_a + x_b ∂_b) P = k P`, then
  `P(x) = (x_a + i x_b)^k P(x')`, `x'` the point `x` with `x_a = 1`, `x_b = 0`. Along the circle
  `t ↦ (r cos t, r sin t)` in the plane, `d/dt P = k i P` (the Dirac equation gives
  `∂_b P = i ∂_a P`, the Euler equation `r(cos t + i sin t) ∂_a P = k P`), so
  `P(r cos θ, r sin θ) = (cos kθ + i sin kθ) P(r, 0) = (x_a + i x_b)^k P(1, 0)`, the last step
  through `ℂ → ℝ[i]`, `I ↦ i` (`Complex.liftAux`).
* `exists_cliffordPolynomialRealize_eq_prod_planeComplexVariable_pow` — **every `P ∈ M⁺_{(k)}` is
  `(∏_j z_j^{k_j}) C`** for blocks of size 2, the planes taken one at a time.
* `exists_polyBlockComponent_eq_prod_planeComplexVariable_pow` — **(3.9)**: for `f` separately
  monogenic near `B(0, R)` in `ℝ² × ⋯ × ℝ²`, `Π_{(k)} f = (∏_j z_j^{k_j}) C` on `B(0, R)`.

## Deviations from the source

The source reaches (3.9) through the radial equations (3.6)–(3.7) and the angular
equations (3.8), for every `γ ∈ ℤᴺ`, in a `Spin(2) × ⋯ × Spin(2)`-invariant domain. Here the
domain is a ball about the origin, where only the inner pieces survive
(`Polyaxial/Block/BlockSeparatelyMonogenicPolynomial.lean`), so `Π_{(k)} f` is already a polynomial in
`M⁺_{(k)}`; the angular equation is solved on that polynomial, and the radial dependence is its
homogeneity. The imaginary units are `i_j = e_{b_j} e_{a_j} = −e_{a_j} e_{b_j}`, as in the source,
with the source's `x_{2j−1}, x_{2j}` the coordinates `a_j, b_j`; the product is ordered by `j`.
The complexified setting of `Smooth/SeparatelyMonogenicPlanar.lean` is not used. The result is
stated in coordinates on the ball, as `hasSum_polyBlockComponent_of_separatelyMonogenic` is.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Metric

open ClassicalAnalysis

namespace CliffordAnalysis

/-! ## The angular equation -/

/-- **The solutions of `Φ' = k JΦ`**, `J² = −1` (the angular equation (3.8) of [DSS92, II.3.4.2,
p. 250]): `Φ(t) = cos(kt) Φ(0) + sin(kt) JΦ(0)`. The function
`cos(kt) Φ(t) − sin(kt) JΦ(t)` has derivative `0`. -/
theorem eq_cos_smul_add_sin_smul_of_hasDerivAt {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (J : V →L[ℝ] V) (hJ : ∀ v, J (J v) = -v) (k : ℝ) {Φ : ℝ → V}
    (hΦ : ∀ t, HasDerivAt Φ (k • J (Φ t)) t) (t : ℝ) :
    Φ t = Real.cos (k * t) • Φ 0 + Real.sin (k * t) • J (Φ 0) := by
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : ℝ → V, Ψ = fun s => Real.cos (k * s) • Φ s -
      Real.sin (k * s) • J (Φ s) := ⟨_, rfl⟩
  have hd : ∀ s, HasDerivAt Ψ 0 s := fun s => by
    have hl : HasDerivAt (fun s : ℝ => k * s) k s := by
      simpa using (hasDerivAt_id s).const_mul k
    have hc := hl.cos
    have hs := hl.sin
    have hJΦ : HasDerivAt (fun s => J (Φ s)) (J (k • J (Φ s))) s :=
      J.hasFDerivAt.comp_hasDerivAt s (hΦ s)
    have h := (hc.smul (hΦ s)).sub (hs.smul hJΦ)
    rw [hΨ]
    convert h using 1
    rw [map_smul, hJ]
    module
  have hc : Ψ t = Ψ 0 := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
  have h0 : Ψ 0 = Φ 0 := by rw [hΨ]; simp
  have h1 := Real.sin_sq_add_cos_sq (k * t)
  have key : Φ t = Real.cos (k * t) • Ψ t + Real.sin (k * t) • J (Ψ t) := by
    rw [hΨ]
    simp only [map_sub, map_smul, hJ]
    calc Φ t = (Real.sin (k * t) ^ 2 + Real.cos (k * t) ^ 2) • Φ t := by rw [h1, one_smul]
      _ = _ := by module
  rw [key, hc, h0]

/-! ## One plane -/

section Plane

variable {n : ℕ}

/-- **The imaginary unit of the plane `(a, b)`**: `i = e_b e_a` ([DSS92, II.3.4.2, p. 249]:
`i_j = −e_{2j−1} e_{2j}`). -/
def planeUnit (a b : Fin n) : EuclideanCliffordAlgebra n :=
  euclideanCliffordGenerator b * euclideanCliffordGenerator a

/-- `i² = −1` for `a ≠ b`. -/
theorem planeUnit_mul_self {a b : Fin n} (hab : a ≠ b) : planeUnit a b * planeUnit a b = -1 := by
  have h := euclideanCliffordGenerator_anticommute hab
  have hba : euclideanCliffordGenerator a * euclideanCliffordGenerator b =
      -(euclideanCliffordGenerator b * euclideanCliffordGenerator a) := eq_neg_of_add_eq_zero_left h
  simp only [planeUnit]
  calc euclideanCliffordGenerator b * euclideanCliffordGenerator a *
        (euclideanCliffordGenerator b * euclideanCliffordGenerator a) =
      euclideanCliffordGenerator b * (euclideanCliffordGenerator a *
        euclideanCliffordGenerator b) * euclideanCliffordGenerator a := by noncomm_ring
    _ = -1 := by
      rw [hba]
      simp only [mul_neg, neg_mul, ← mul_assoc, euclideanCliffordGenerator_sq, neg_neg, one_mul]

/-- **The plane variable** `z = x_a + i x_b` of the plane `(a, b)`. -/
def planeComplexVariable (a b : Fin n) (x : EuclideanPoint n) : EuclideanCliffordAlgebra n :=
  algebraMap ℝ (EuclideanCliffordAlgebra n) (x a) + x b • planeUnit a b

/-- The point `x` with `x_a = 1`, `x_b = 0`. -/
def planeBase (a b : Fin n) (x : EuclideanPoint n) : EuclideanPoint n :=
  x + (1 - x a) • standardBasisVector a + (0 - x b) • standardBasisVector b

theorem planeBase_apply_of_ne {a b i : Fin n} (x : EuclideanPoint n) (ha : i ≠ a) (hb : i ≠ b) :
    planeBase a b x i = x i := by
  simp [planeBase, standardBasisVector, ha, hb]

theorem planeBase_apply_left {a b : Fin n} (hab : a ≠ b) (x : EuclideanPoint n) :
    planeBase a b x a = 1 := by
  simp [planeBase, standardBasisVector, hab]

theorem planeBase_apply_right {a b : Fin n} (hab : a ≠ b) (x : EuclideanPoint n) :
    planeBase a b x b = 0 := by
  simp [planeBase, standardBasisVector, hab.symm]

/-- **A polynomial monogenic and homogeneous of degree `k` in a plane is `(x_a + i x_b)^k`
times its value at `x_a = 1`, `x_b = 0`** ([DSS92, II.3.4.2, (3.7)–(3.8), pp. 249–250]): for
`(e_a ∂_a + e_b ∂_b) P = 0` and `(x_a ∂_a + x_b ∂_b) P = k P`,
`P(x) = (x_a + i x_b)^k P(x')`. -/
theorem cliffordPolynomialRealize_eq_planeComplexVariable_pow_mul {a b : Fin n} (hab : a ≠ b)
    {P : CliffordPolynomial n} {k : ℕ} (hD : blockDirac {a, b} P = 0)
    (hE : blockEuler {a, b} P = (k : ℝ) • P) (x : EuclideanPoint n) :
    cliffordPolynomialRealize n P x =
      planeComplexVariable a b x ^ k * cliffordPolynomialRealize n P (planeBase a b x) := by
  obtain ⟨F, hF⟩ : ∃ F, F = cliffordPolynomialRealize n P := ⟨_, rfl⟩
  rw [← hF]
  obtain ⟨i, hi⟩ : ∃ i, i = planeUnit a b := ⟨_, rfl⟩
  have hii : i * i = -1 := hi ▸ planeUnit_mul_self hab
  -- polar coordinates of `(x_a, x_b)`
  obtain ⟨z, hz⟩ : ∃ z : ℂ, z = ⟨x a, x b⟩ := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = ‖z‖ := ⟨_, rfl⟩
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = Complex.arg z := ⟨_, rfl⟩
  have hu : r * Real.cos θ = x a := by rw [hr, hθ, Complex.norm_mul_cos_arg, hz]
  have hv : r * Real.sin θ = x b := by rw [hr, hθ, Complex.norm_mul_sin_arg, hz]
  -- the circle through `x` in the plane
  obtain ⟨γ, hγ⟩ : ∃ γ : ℝ → EuclideanPoint n, γ = fun t => x +
      (r * Real.cos t - x a) • standardBasisVector a +
      (r * Real.sin t - x b) • standardBasisVector b := ⟨_, rfl⟩
  have hγa : ∀ t, γ t a = r * Real.cos t := fun t => by
    simp [hγ, standardBasisVector, hab]
  have hγb : ∀ t, γ t b = r * Real.sin t := fun t => by
    simp [hγ, standardBasisVector, hab.symm]
  have hγθ : γ θ = x := by
    rw [hγ]; simp only [hu, hv, sub_self, zero_smul, add_zero]
  have hγ' : ∀ t, HasDerivAt γ ((-(r * Real.sin t)) • standardBasisVector a +
      (r * Real.cos t) • standardBasisVector b) t := fun t => by
    rw [hγ]
    have h1 := ((((Real.hasDerivAt_cos t).const_mul r).sub_const (x a)).smul_const
      (standardBasisVector a))
    have h2 := ((((Real.hasDerivAt_sin t).const_mul r).sub_const (x b)).smul_const
      (standardBasisVector b))
    convert (h1.const_add x).add h2 using 1
    simp only [mul_neg]
  -- the Dirac and Euler equations at a point
  have hsm := cliffordPolynomialRealize_smooth P
  have hDy : ∀ y, euclideanCliffordGenerator a * smoothPartial a F y +
      euclideanCliffordGenerator b * smoothPartial b F y = 0 := fun y => by
    have h := congrFun (smoothBlockDirac_cliffordPolynomialRealize {a, b} P) y
    rw [hD, map_zero, ← hF] at h
    simpa [smoothBlockDirac, Finset.sum_pair hab] using h
  have hEy : ∀ y, y a • smoothPartial a F y + y b • smoothPartial b F y = (k : ℝ) • F y :=
    fun y => by
      have h := congrFun (smoothBlockEuler_cliffordPolynomialRealize {a, b} P) y
      rw [hE, map_smul, ← hF] at h
      simpa [smoothBlockEuler, Finset.sum_pair hab] using h
  have hBA : ∀ y, smoothPartial b F y = i * smoothPartial a F y := fun y => by
    have h := hDy y
    have h' : euclideanCliffordGenerator a * smoothPartial a F y =
        -(euclideanCliffordGenerator b * smoothPartial b F y) := eq_neg_of_add_eq_zero_left h
    rw [hi, planeUnit, mul_assoc, h', mul_neg, ← mul_assoc, euclideanCliffordGenerator_sq,
      neg_one_mul, neg_neg]
  -- the angular equation `d/dt F(γ t) = k i F(γ t)`, in coordinates
  obtain ⟨E, hEdef⟩ : ∃ E : EuclideanCliffordAlgebra n ≃ₗ[ℝ] EuclideanCliffordCoordinates n,
      E = euclideanCliffordCoordinateEquiv n := ⟨_, rfl⟩
  obtain ⟨J, hJ⟩ : ∃ J : EuclideanCliffordCoordinates n →L[ℝ] EuclideanCliffordCoordinates n,
      J = LinearMap.toContinuousLinearMap (E.toLinearMap ∘ₗ LinearMap.mulLeft ℝ i ∘ₗ
        E.symm.toLinearMap) := ⟨_, rfl⟩
  have hJa : ∀ c, J (E c) = E (i * c) := fun c => by
    rw [hJ]; simp
  have hJJ : ∀ v, J (J v) = -v := fun v => by
    obtain ⟨c, rfl⟩ := E.surjective v
    rw [hJa, hJa, ← mul_assoc, hii, neg_one_mul, map_neg]
  have hΦ : ∀ t, HasDerivAt (fun t => cliffordCoordinates F (γ t))
      ((k : ℝ) • J (cliffordCoordinates F (γ t))) t := fun t => by
    have hdiff := (hF ▸ hsm).differentiable_cliffordCoordinates
    refine ((hdiff (γ t)).hasFDerivAt.comp_hasDerivAt t (hγ' t)).congr_deriv ?_
    rw [map_add, map_smul, map_smul, ← cliffordCoordinates_smoothPartial_apply a F _ (hdiff _),
      ← cliffordCoordinates_smoothPartial_apply b F _ (hdiff _)]
    simp only [cliffordCoordinates_apply, ← hEdef, hJa]
    rw [← map_smul, ← map_smul, ← map_add, ← map_smul]
    congr 1
    have h := hEy (γ t)
    rw [hγa, hγb, hBA] at h
    have h' : (k : ℝ) • (i * F (γ t)) = i * ((k : ℝ) • F (γ t)) := (mul_smul_comm _ _ _).symm
    rw [hBA, h', ← h, mul_add, mul_smul_comm, mul_smul_comm, ← mul_assoc, hii, neg_one_mul]
    module
  have hsol := eq_cos_smul_add_sin_smul_of_hasDerivAt J hJJ k hΦ θ
  simp only [hγθ, cliffordCoordinates_apply, ← hEdef, hJa] at hsol
  rw [← map_smul, ← map_smul, ← map_add] at hsol
  have hx : F x = (Real.cos (k * θ) • (1 : EuclideanCliffordAlgebra n) +
      Real.sin (k * θ) • i) * F (γ 0) := by
    rw [E.injective hsol, add_mul, smul_mul_assoc, one_mul, smul_mul_assoc]
  -- the value on the axis, by homogeneity
  have hγ0 : γ 0 = blockScale {a, b} r (planeBase a b x) := funext fun l => by
    by_cases hla : l = a
    · subst hla
      simp [hγ, blockScale, planeBase, standardBasisVector, hab]
    · by_cases hlb : l = b
      · subst hlb
        simp [hγ, blockScale, planeBase, standardBasisVector, hla]
      · simp [hγ, blockScale, planeBase, standardBasisVector, hla, hlb]
  rw [hγ0, hF, cliffordPolynomialRealize_blockScale_of_blockEuler _ hE, ← hF] at hx
  -- `(x_a + i x_b)^k = r^k (cos kθ + i sin kθ)`
  have hψ := Complex.liftAux_apply i hii
  have hzk : z ^ k = ⟨r ^ k * Real.cos (k * θ), r ^ k * Real.sin (k * θ)⟩ := by
    have hpol : z = (r : ℂ) * Complex.exp (θ * Complex.I) := by
      rw [hr, hθ, Complex.norm_mul_exp_arg_mul_I]
    rw [hpol, mul_pow, ← Complex.exp_nat_mul, ← mul_assoc, ← Complex.ofReal_pow]
    have hc : ((k : ℂ) * (θ : ℂ)) = ((k * θ : ℝ) : ℂ) := by push_cast; ring
    rw [hc]
    apply Complex.ext
    · simp only [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
    · simp only [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
  have hpv : planeComplexVariable a b x = Complex.liftAux i hii z := by
    rw [hψ, hz, planeComplexVariable, hi]
  rw [hpv, ← map_pow, hψ, hzk, hx]
  simp only [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, mul_smul_comm, one_mul,
    add_mul]
  module

end Plane

/-! ## Blocks of size 2 -/

section Blocks

variable {N : ℕ} {m : Fin N → ℕ} (hm2 : ∀ j, m j = 2)
include hm2

/-- The first coordinate `a_j` of the block `j`. -/
def planeFst (j : Fin N) : Fin (polyDim m) := polyIndex m j ⟨0, by rw [hm2 j]; norm_num⟩

/-- The second coordinate `b_j` of the block `j`. -/
def planeSnd (j : Fin N) : Fin (polyDim m) := polyIndex m j ⟨1, by rw [hm2 j]; norm_num⟩

theorem planeFst_ne_planeSnd (j : Fin N) : planeFst hm2 j ≠ planeSnd hm2 j := fun h => by
  have := polyIndex_injective m j h
  simp [Fin.ext_iff] at this

/-- `M_j = {a_j, b_j}`. -/
theorem polyBlock_eq_pair (j : Fin N) : polyBlock m j = {planeFst hm2 j, planeSnd hm2 j} := by
  ext i
  rw [mem_polyBlock, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨r, rfl⟩
    have hr : (r : ℕ) = 0 ∨ (r : ℕ) = 1 := by
      have h1 := r.2
      have h2 := hm2 j
      omega
    rcases hr with hr | hr
    · left; exact congrArg _ (Fin.ext hr)
    · right; exact congrArg _ (Fin.ext hr)
  · rintro (rfl | rfl)
    exacts [⟨_, rfl⟩, ⟨_, rfl⟩]

theorem planeFst_mem (j j' : Fin N) : planeFst hm2 j ∈ polyBlock m j' ↔ j = j' :=
  polyIndex_mem_polyBlock _

theorem planeSnd_mem (j j' : Fin N) : planeSnd hm2 j ∈ polyBlock m j' ↔ j = j' :=
  polyIndex_mem_polyBlock _

/-- **The planes one at a time**: for `P ∈ M⁺_{(k)}`, a list `L` of distinct blocks, and points
`x`, `y` agreeing off the blocks of `L` with `y_{a_j} = 1`, `y_{b_j} = 0` for `j ∈ L`,
`P(x) = (∏_{j ∈ L} z_j^{k_j}) P(y)`. -/
theorem cliffordPolynomialRealize_eq_list_prod {k : Fin N → ℕ}
    {P : CliffordPolynomial (polyDim m)} (hP : P ∈ blockMonogenicSubmodule (polyBlock m) k) :
    ∀ (L : List (Fin N)), L.Nodup → ∀ x y : EuclideanPoint (polyDim m),
      (∀ i, (∀ j ∈ L, i ∉ polyBlock m j) → x i = y i) →
      (∀ j ∈ L, y (planeFst hm2 j) = 1 ∧ y (planeSnd hm2 j) = 0) →
      cliffordPolynomialRealize (polyDim m) P x =
        (L.map fun j => planeComplexVariable (planeFst hm2 j) (planeSnd hm2 j) x ^ k j).prod *
          cliffordPolynomialRealize (polyDim m) P y := fun L => by
  induction L with
  | nil =>
    intro _ x y hxy _
    have : x = y := funext fun i => hxy i (by simp)
    simp [this]
  | cons j L ih =>
    intro hnd x y hxy hy
    rw [List.nodup_cons] at hnd
    have hab := planeFst_ne_planeSnd hm2 j
    have hD := (hP j).1
    have hE := (hP j).2
    rw [polyBlock_eq_pair hm2 j] at hD hE
    rw [cliffordPolynomialRealize_eq_planeComplexVariable_pow_mul hab hD hE x]
    have hrest : ∀ j' ∈ L, ∀ r, (r = planeFst hm2 j' ∨ r = planeSnd hm2 j') →
        r ≠ planeFst hm2 j ∧ r ≠ planeSnd hm2 j := fun j' hj' r hr => by
      have hjj : j' ≠ j := fun h => hnd.1 (h ▸ hj')
      have hmem : r ∈ polyBlock m j' := by
        rcases hr with rfl | rfl
        exacts [(planeFst_mem hm2 j' j').2 rfl, (planeSnd_mem hm2 j' j').2 rfl]
      constructor <;> rintro rfl
      · exact hjj ((planeFst_mem hm2 j j').1 hmem).symm
      · exact hjj ((planeSnd_mem hm2 j j').1 hmem).symm
    have hmap : (L.map fun j' => planeComplexVariable (planeFst hm2 j') (planeSnd hm2 j')
        (planeBase (planeFst hm2 j) (planeSnd hm2 j) x) ^ k j') =
        L.map fun j' => planeComplexVariable (planeFst hm2 j') (planeSnd hm2 j') x ^ k j' := by
      refine List.map_congr_left fun j' hj' => ?_
      obtain ⟨h1, h2⟩ := hrest j' hj' _ (Or.inl rfl)
      obtain ⟨h3, h4⟩ := hrest j' hj' _ (Or.inr rfl)
      simp only [planeComplexVariable, planeBase_apply_of_ne x h1 h2, planeBase_apply_of_ne x h3 h4]
    rw [ih hnd.2 _ y (fun i hi => ?_) (fun j' hj' => hy j' (List.mem_cons_of_mem _ hj')),
      hmap, List.map_cons, List.prod_cons, mul_assoc]
    by_cases hij : i ∈ polyBlock m j
    · rw [polyBlock_eq_pair hm2 j, Finset.mem_insert, Finset.mem_singleton] at hij
      rcases hij with rfl | rfl
      · rw [planeBase_apply_left hab, (hy j List.mem_cons_self).1]
      · rw [planeBase_apply_right hab, (hy j List.mem_cons_self).2]
    · have h1 : i ≠ planeFst hm2 j := fun h => hij (h ▸ (planeFst_mem hm2 j j).2 rfl)
      have h2 : i ≠ planeSnd hm2 j := fun h => hij (h ▸ (planeSnd_mem hm2 j j).2 rfl)
      rw [planeBase_apply_of_ne x h1 h2]
      refine hxy i fun j' hj' => ?_
      rcases List.mem_cons.1 hj' with rfl | hj'
      · exact hij
      · exact hi j' hj'

/-- **The inner separately spherical monogenics of blocks of size 2** ([DSS92, II.3.4.2, (3.9),
p. 251]): every `P ∈ M⁺_{(k)}` is `(∏_j z_j^{k_j}) C`, `z_j = x_{a_j} + i_j x_{b_j}`,
`i_j = e_{b_j} e_{a_j}`, for a constant `C`, the product ordered by `j`. -/
theorem exists_cliffordPolynomialRealize_eq_prod_planeComplexVariable_pow {k : Fin N → ℕ}
    {P : CliffordPolynomial (polyDim m)} (hP : P ∈ blockMonogenicSubmodule (polyBlock m) k) :
    ∃ C : EuclideanCliffordAlgebra (polyDim m), ∀ x : EuclideanPoint (polyDim m),
      cliffordPolynomialRealize (polyDim m) P x =
        ((List.finRange N).map fun j =>
          planeComplexVariable (planeFst hm2 j) (planeSnd hm2 j) x ^ k j).prod * C := by
  classical
  obtain ⟨y, hy⟩ : ∃ y : EuclideanPoint (polyDim m),
      y = fun i => if ∃ j, planeFst hm2 j = i then 1 else 0 := ⟨_, rfl⟩
  refine ⟨cliffordPolynomialRealize (polyDim m) P y, fun x =>
    cliffordPolynomialRealize_eq_list_prod hm2 hP _ (List.nodup_finRange N) x y
      (fun i hi => ?_) fun j _ => ⟨?_, ?_⟩⟩
  · obtain ⟨j, hj⟩ := polyBlock_cover i
    exact absurd hj (hi j (List.mem_finRange j))
  · rw [hy]; simp
  · rw [hy]
    simp only [ite_eq_right_iff, one_ne_zero, imp_false, not_exists]
    intro j' h
    have hmem := (planeSnd_mem hm2 j j).2 rfl
    rw [← h, planeFst_mem] at hmem
    subst hmem
    exact planeFst_ne_planeSnd hm2 j' h

/-- **The form (3.9)** ([DSS92, II.3.4.2, (3.9), p. 251]), blocks of size 2,
`f` separately monogenic on an open set containing `B(0, R)` in `ℝ² × ⋯ × ℝ²`: for every `(k)`
there is a constant `C` with `Π_{(k)} f = (∏_j z_j^{k_j}) C` on `B(0, R)`, in coordinates,
`z_j = x_{a_j} + i_j x_{b_j}`, `i_j = e_{b_j} e_{a_j}`. -/
theorem exists_polyBlockComponent_eq_prod_planeComplexVariable_pow (hn : 2 ≤ polyDim m)
    {f : EuclideanPoint (polyDim m) → EuclideanCliffordAlgebra (polyDim m)}
    {Ω : Set (EuclideanPoint (polyDim m))} (hΩ : IsOpen Ω)
    (hf : IsPolyBlockSeparatelyMonogenicOn m f Ω) {R : ℝ}
    (hB : ball (0 : EuclideanSpace ℝ (Fin (polyDim m))) R ⊆ euclideanSpaceEquiv (polyDim m) ⁻¹' Ω)
    (k : Fin N → ℕ) :
    ∃ C : EuclideanCliffordAlgebra (polyDim m),
      ∀ v ∈ ball (0 : EuclideanSpace ℝ (Fin (polyDim m))) R,
        cliffordCoordinatesL2 (polyBlockComponent m f k) v =
          cliffordCoordinatesL2 (fun x => ((List.finRange N).map fun j =>
            planeComplexVariable (planeFst hm2 j) (planeSnd hm2 j) x ^ k j).prod * C) v := by
  have hm : ∀ j, 0 < m j := fun j => by rw [hm2 j]; norm_num
  obtain ⟨P, hP, hPeq⟩ := exists_polyBlockComponent_eq_of_separatelyMonogenic hm hn hΩ hf hB k
  obtain ⟨C, hC⟩ := exists_cliffordPolynomialRealize_eq_prod_planeComplexVariable_pow hm2 hP
  refine ⟨C, fun v hv => ?_⟩
  rw [hPeq v hv]
  simp only [cliffordCoordinatesL2, cliffordCoordinates, hC]

end Blocks

end CliffordAnalysis
