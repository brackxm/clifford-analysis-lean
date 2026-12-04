/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Smooth.Inversion

/-!
# Reflections in arbitrary hyperplanes and spheres

[DSS92, II.1.9, p. 201] reflects a monogenic function in an arbitrary hyperplane and in an
arbitrary sphere:

* in the hyperplane through `y` with unit normal `w`: `R_H f (x) = w f(y + w (x − y) w)`;
* in the sphere with centre `u` and radius `R`:
  `R_S f (x) = R^m (x − u)/|x − u|^{m+1} · f(u + R² (x − u)/|x − u|²)`,

and states that both preserve monogenicity.  `Smooth/LinearSubstitution.lean` has the reflection
in a hyperplane through the origin and `Smooth/Inversion.lean` the inversion `I*`, which is `R_S`
for `u = 0`, `R = 1`.  The general cases differ from those by affine changes of variable, so
this file supplies the one missing piece,

`D (f ∘ φ) (x) = c · (D f)(φ x)`  for  `φ y = v + c y`   (`smoothDirac_comp_affine_apply`),

— the chain rule of `Smooth/Inversion.lean` with Jacobian `c · 1` — and the fact that a real
multiple of a monogenic function is monogenic.  Then (`m + 1 = n`)

`R_H f (x) = (R_w g)(x − y)`,  `g z = f(y + z)`,  and
`R_S f (x) = R^{n−1} · (I* g)(x − u)`,  `g z = f(u + R² z)`,

and monogenicity transfers through each step (`SmoothMonogenicAt.smoothHyperplaneReflection`,
`SmoothMonogenicAt.smoothSphereReflection`), at a point and on a neighbourhood.

The source's limit (p. 202) is here too: the reflections in the spheres of radius `R` and centre
`−R w` tend, as `R → ∞`, to the reflection in `w^⊥` (`tendsto_smoothSphereReflection_atTop`),
pointwise and coordinatewise, since the kernel factor tends to `w` and the reflected point to
`w x w`.  The single `(p, w)`-parametrized formula that follows it is here too
(`smoothSphericalReflection`): `p = 0` is the hyperplane, `p > 0` the sphere, `(−p, −w)` the
opposite orientation, every one preserves monogenicity, and the formula is continuous through
`p = 0` (`tendsto_smoothSphericalReflection_zero`).
-/

@[expose] public section

noncomputable section

open scoped BigOperators ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ} {f : EuclideanPoint n → EuclideanCliffordAlgebra n}
  {Ω : Set (EuclideanPoint n)} {x : EuclideanPoint n}

/-! ## Affine changes of variable -/

/-- The line derivative of an affine map `y ↦ v + c y` along the `i`-th coordinate: `c δᵢⱼ`. -/
theorem hasDerivAt_affine_update (v : EuclideanPoint n) (c : ℝ) (x : EuclideanPoint n)
    (i j : Fin n) :
    HasDerivAt (fun t : ℝ => (v + c • Function.update x i t) j)
      (c * standardBasisVector i j) (x i) := by
  have h := ((hasDerivAt_update_apply x i j).const_mul c).const_add (v j)
  convert h using 1

/-- **The Dirac operator under an affine change of variable** `y ↦ v + c y`:
`D (f ∘ φ) (x) = c · (D f)(φ x)`, wherever `f` is differentiable at `φ x`. -/
theorem smoothDirac_comp_affine_apply (v : EuclideanPoint n) (c : ℝ)
    (hf : DifferentiableAt ℝ (cliffordCoordinates f) (v + c • x)) :
    smoothDirac (fun y => f (v + c • y)) x = c • smoothDirac f (v + c • x) := by
  classical
  have hφ : DifferentiableAt ℝ (fun y : EuclideanPoint n => v + c • y) x :=
    (differentiableAt_const v).add (differentiableAt_id.const_smul c)
  have hp : ∀ i, smoothPartial i (fun y => f (v + c • y)) x =
      c • smoothPartial i f (v + c • x) := fun i => by
    rw [smoothPartial_comp_apply i hφ hf (J := fun j => c * standardBasisVector i j)
      (fun j => hasDerivAt_affine_update v c x i j)]
    rw [Finset.sum_eq_single i]
    · simp [standardBasisVector]
    · intro j _ hji
      simp [standardBasisVector, Ne.symm hji]
    · simp
  change ∑ i, _ • smoothPartial i (fun y => f (v + c • y)) x = c • ∑ i, _
  simp only [hp, Finset.smul_sum, smul_comm c]

theorem CliffordSmoothAt.comp_affine (v : EuclideanPoint n) (c : ℝ)
    (hf : CliffordSmoothAt f (v + c • x)) : CliffordSmoothAt (fun y => f (v + c • y)) x :=
  ContDiffAt.comp (g := cliffordCoordinates f) x hf
    (contDiffAt_const.add (contDiffAt_id.const_smul c))

/-- An affine change of variable preserves monogenicity at a point. -/
theorem SmoothMonogenicAt.comp_affine (v : EuclideanPoint n) (c : ℝ)
    (hf : SmoothMonogenicAt f (v + c • x)) :
    SmoothMonogenicAt (fun y => f (v + c • y)) x :=
  ⟨hf.1.comp_affine v c, by
    rw [smoothDirac_comp_affine_apply v c (hf.1.differentiableAt (by simp)), hf.2, smul_zero]⟩

/-- A real multiple of a function monogenic at `x` is monogenic at `x`. -/
theorem SmoothMonogenicAt.real_smul (r : ℝ) (hf : SmoothMonogenicAt f x) :
    SmoothMonogenicAt (fun y => r • f y) x := by
  have hcoord : cliffordCoordinates (fun y => r • f y) = r • cliffordCoordinates f := by
    funext y
    simp [cliffordCoordinates_apply, map_smul]
  have hd := hf.1.differentiableAt (by simp)
  have hp : ∀ i, smoothPartial i (fun y => r • f y) x = r • smoothPartial i f x := fun i => by
    have h := smoothPartial_comp_linearMap_apply i
      (r • LinearMap.id : EuclideanCliffordAlgebra n →ₗ[ℝ] EuclideanCliffordAlgebra n) hd
    simpa using h
  refine ⟨?_, ?_⟩
  · rw [cliffordSmoothAt_iff, hcoord]
    exact hf.1.const_smul r
  · change ∑ i, _ • smoothPartial i (fun y => r • f y) x = 0
    simp only [hp, smul_comm _ r, ← Finset.smul_sum]
    rw [show (∑ i, CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i) •
      smoothPartial i f x) = 0 from hf.2, smul_zero]

/-- The sum of two functions monogenic at `x` is monogenic at `x`. -/
theorem SmoothMonogenicAt.add {g : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hf : SmoothMonogenicAt f x) (hg : SmoothMonogenicAt g x) :
    SmoothMonogenicAt (fun y => f y + g y) x := by
  refine ⟨?_, ?_⟩
  · rw [cliffordSmoothAt_iff, cliffordCoordinates_add]
    exact hf.1.add hg.1
  · change ∑ i, _ • smoothPartial i (fun y => f y + g y) x = 0
    simp only [smoothPartial_add_apply _ (hf.1.differentiableAt (by simp))
      (hg.1.differentiableAt (by simp)), smul_add, Finset.sum_add_distrib]
    rw [show (∑ i, CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i) •
        smoothPartial i f x) = 0 from hf.2,
      show (∑ i, CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i) •
        smoothPartial i g x) = 0 from hg.2, add_zero]

/-- The sum of two functions right monogenic at `x` is right monogenic at `x`. -/
theorem SmoothRightMonogenicAt.add {f g : EuclideanPoint n → EuclideanCliffordAlgebra n}
    {x : EuclideanPoint n} (hf : SmoothRightMonogenicAt f x) (hg : SmoothRightMonogenicAt g x) :
    SmoothRightMonogenicAt (fun y => f y + g y) x := by
  rw [smoothRightMonogenicAt_iff_smoothMonogenicAt_smoothReverse] at hf hg ⊢
  have h : smoothReverse (fun y => f y + g y) = fun y => smoothReverse f y + smoothReverse g y :=
    funext fun y => by simp only [smoothReverse, map_add]
  rw [h]
  exact hf.add hg

/-- The zero function is monogenic everywhere. -/
theorem smoothMonogenicAt_zero : SmoothMonogenicAt (fun _ : EuclideanPoint n =>
    (0 : EuclideanCliffordAlgebra n)) x :=
  ⟨contDiffAt_const, by
    change ∑ i, _ • smoothPartial i (fun _ : EuclideanPoint n =>
      (0 : EuclideanCliffordAlgebra n)) x = 0
    simp [smoothPartial_const]⟩

/-! ## Reflection in a hyperplane through an arbitrary point -/

/-- The reflection in the hyperplane through `y` with normal `w`:
`R_H f (x) = w f(y + w (x − y) w)` ([DSS92, II.1.9.1, p. 201]). -/
def smoothHyperplaneReflection (y w : EuclideanPoint n)
    (f : EuclideanPoint n → EuclideanCliffordAlgebra n) :
    EuclideanPoint n → EuclideanCliffordAlgebra n :=
  fun x => CliffordAlgebra.ι (euclideanQuadraticForm n) w *
    f (y + linearSubstMap (reflectionMatrix w) (x - y))

/-- Through the origin it is the reflection of `Smooth/LinearSubstitution.lean`. -/
@[simp]
theorem smoothHyperplaneReflection_zero (w : EuclideanPoint n) :
    smoothHyperplaneReflection 0 w f = smoothReflection w f := by
  funext x
  simp [smoothHyperplaneReflection, smoothReflection]

/-- **Orientation** ([DSS92, II.1.9.1, p. 201]): changing the orientation of the hyperplane,
`w ↦ −w`, changes the sign of the reflected function. -/
theorem smoothHyperplaneReflection_neg (y w : EuclideanPoint n) :
    smoothHyperplaneReflection y (-w) f = -smoothHyperplaneReflection y w f := by
  have hA : reflectionMatrix (-w) = reflectionMatrix w := by
    funext j k
    simp [reflectionMatrix]
  funext x
  simp [smoothHyperplaneReflection, hA]

/-- **Reflection in a hyperplane through `y` preserves monogenicity at a point**
([DSS92, II.1.9.1, p. 201]). -/
theorem SmoothMonogenicAt.smoothHyperplaneReflection {y w : EuclideanPoint n}
    (hw : ∑ k, w k ^ 2 = 1)
    (hf : SmoothMonogenicAt f (y + linearSubstMap (reflectionMatrix w) (x - y))) :
    SmoothMonogenicAt (smoothHyperplaneReflection y w f) x := by
  set g : EuclideanPoint n → EuclideanCliffordAlgebra n := fun z => f (y + (1 : ℝ) • z)
  have hg : SmoothMonogenicAt g (linearSubstMap (reflectionMatrix w) (x - y)) :=
    SmoothMonogenicAt.comp_affine y 1 (by rwa [one_smul])
  have hR : SmoothMonogenicAt (CliffordAnalysis.smoothReflection w g) ((-y) + (1 : ℝ) • x) := by
    rw [one_smul, neg_add_eq_sub]
    exact hg.smoothReflection hw
  have h := hR.comp_affine (-y) 1
  have hfun : (fun z => CliffordAnalysis.smoothReflection w g (-y + (1 : ℝ) • z)) =
      CliffordAnalysis.smoothHyperplaneReflection y w f := by
    funext z
    simp [CliffordAnalysis.smoothReflection, CliffordAnalysis.smoothHyperplaneReflection, g,
      neg_add_eq_sub]
  rwa [hfun] at h

/-! ## Reflection in a sphere -/

/-- The reflection in the sphere with centre `u` and radius `R` ([DSS92, II.1.9.2, p. 201],
`m + 1 = n`): `R_S f (x) = R^{n−1} (x − u)/|x − u|ⁿ · f(u + R² (x − u)/|x − u|²)`. -/
def smoothSphereReflection (u : EuclideanPoint n) (R : ℝ)
    (f : EuclideanPoint n → EuclideanCliffordAlgebra n) :
    EuclideanPoint n → EuclideanCliffordAlgebra n :=
  fun x => R ^ (n - 1) • (cauchyKernel n (x - u) * f (u + R ^ 2 • inversionMap (x - u)))

/-- The unit sphere about the origin gives the inversion `I*`, as the source says. -/
@[simp]
theorem smoothSphereReflection_zero_one : smoothSphereReflection 0 1 f = smoothInversion f := by
  funext x
  simp [smoothSphereReflection, smoothInversion]

/-- **Reflection in a sphere preserves monogenicity at a point** ([DSS92, II.1.9.2, pp. 201–202]):
if `x ≠ u` and `f` is monogenic at the reflected point `u + R² (x − u)/|x − u|²`, then `R_S f` is
monogenic at `x`. -/
theorem SmoothMonogenicAt.smoothSphereReflection {u : EuclideanPoint n} {R : ℝ} (hx : x ≠ u)
    (hf : SmoothMonogenicAt f (u + R ^ 2 • inversionMap (x - u))) :
    SmoothMonogenicAt (smoothSphereReflection u R f) x := by
  set g : EuclideanPoint n → EuclideanCliffordAlgebra n := fun z => f (u + R ^ 2 • z)
  have hg : SmoothMonogenicAt g (inversionMap (x - u)) := hf.comp_affine u (R ^ 2)
  have hI : SmoothMonogenicAt (CliffordAnalysis.smoothInversion g) ((-u) + (1 : ℝ) • x) := by
    rw [one_smul, neg_add_eq_sub]
    exact hg.smoothInversion (sub_ne_zero.mpr hx)
  have h := (hI.comp_affine (-u) 1).real_smul (R ^ (n - 1))
  have hfun : (fun z => R ^ (n - 1) • CliffordAnalysis.smoothInversion g (-u + (1 : ℝ) • z)) =
      CliffordAnalysis.smoothSphereReflection u R f := by
    funext z
    simp [CliffordAnalysis.smoothInversion, CliffordAnalysis.smoothSphereReflection, g,
      neg_add_eq_sub]
  rwa [hfun] at h

/-- **Reflection in a sphere preserves monogenicity on a neighbourhood**: if `f` is monogenic
near `Ω`, then `R_S f` is monogenic near the reflected set, away from the centre. -/
theorem SmoothMonogenicOnNhd.smoothSphereReflection {u : EuclideanPoint n} {R : ℝ}
    (hf : SmoothMonogenicOnNhd f Ω) :
    SmoothMonogenicOnNhd (smoothSphereReflection u R f)
      ({u}ᶜ ∩ (fun x => u + R ^ 2 • inversionMap (x - u)) ⁻¹' Ω) :=
  fun _ hy => (hf _ hy.2).smoothSphereReflection hy.1

/-- **Reflection in a hyperplane through `y` preserves monogenicity on a neighbourhood.** -/
theorem SmoothMonogenicOnNhd.smoothHyperplaneReflection {y w : EuclideanPoint n}
    (hw : ∑ k, w k ^ 2 = 1) (hf : SmoothMonogenicOnNhd f Ω) :
    SmoothMonogenicOnNhd (smoothHyperplaneReflection y w f)
      ((fun x => y + linearSubstMap (reflectionMatrix w) (x - y)) ⁻¹' Ω) :=
  fun _ hy => (hf _ hy).smoothHyperplaneReflection hw

/-! ## Hyperplanes as limits of spheres -/

open Filter Topology in
/-- **The hyperplane reflection is the limit of sphere reflections** ([DSS92, II.1.9.2, p. 202]):
for a unit `w`, the reflections in the spheres of radius `R` and centre `−R w` tend, as
`R → ∞`, to the reflection in `w^⊥`, pointwise and coordinatewise, wherever `f` is continuous at
the reflected point `w x w`. -/
theorem tendsto_smoothSphereReflection_atTop {w : EuclideanPoint n} (hw : ∑ k, w k ^ 2 = 1)
    (hf : ContinuousAt (cliffordCoordinates f) (linearSubstMap (reflectionMatrix w) x)) :
    Tendsto (fun R : ℝ => cliffordCoordinates (smoothSphereReflection (-(R • w)) R f) x) atTop
      (𝓝 (cliffordCoordinates (smoothReflection w f) x)) := by
  classical
  have hn : n ≠ 0 := by
    rintro rfl
    simp at hw
  set a : ℝ := ∑ k, x k * w k with ha
  set X2 : ℝ := euclideanNormSq x with hX2
  set D : ℝ → ℝ := fun s => 1 + 2 * a * s + X2 * s ^ 2 with hD
  have hDc : ContinuousAt D 0 := by fun_prop
  have hDlim : Tendsto (fun R : ℝ => D R⁻¹) atTop (𝓝 1) := by
    have h := hDc.tendsto.comp tendsto_inv_atTop_zero
    simpa [D, Function.comp_def] using h
  have hρ : ∀ R : ℝ, euclideanNormSq (x + R • w) = X2 + 2 * R * a + R ^ 2 := by
    intro R
    have h : ∑ k, (x k + R * w k) ^ 2 =
        ∑ k, x k ^ 2 + 2 * R * ∑ k, x k * w k + R ^ 2 * ∑ k, w k ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    simp only [euclideanNormSq, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hX2]
    rw [h, hw, mul_one]
  -- eventually `R > 0` and `D R⁻¹ > 0`
  have hev : ∀ᶠ R : ℝ in atTop, 0 < R ∧ 0 < D R⁻¹ :=
    (eventually_gt_atTop 0).and (hDlim.eventually (lt_mem_nhds zero_lt_one))
  have hρD : ∀ R : ℝ, 0 < R → euclideanNormSq (x + R • w) = R ^ 2 * D R⁻¹ := by
    intro R hR
    rw [hρ]
    simp only [D]
    field_simp
    ring
  -- the reflected point
  have hT : Tendsto (fun R : ℝ => -(R • w) + R ^ 2 • inversionMap (x - -(R • w))) atTop
      (𝓝 (linearSubstMap (reflectionMatrix w) x)) := by
    refine tendsto_pi_nhds.mpr fun j => ?_
    set g : ℝ → ℝ := fun s => (x j - 2 * a * w j - w j * X2 * s) / D s with hg
    have hgc : ContinuousAt g 0 := ContinuousAt.div (by fun_prop) hDc (by simp [D])
    have hlim : Tendsto (fun R : ℝ => g R⁻¹) atTop (𝓝 (x j - 2 * a * w j)) := by
      have h := hgc.tendsto.comp tendsto_inv_atTop_zero
      simpa [g, D, Function.comp_def] using h
    have htarget : linearSubstMap (reflectionMatrix w) x j = x j - 2 * a * w j := by
      rw [linearSubstMap_apply]
      simp only [reflectionMatrix, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true, ha, Finset.mul_sum]
      congr 1
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [htarget]
    refine hlim.congr' ?_
    filter_upwards [hev] with R ⟨hR, hDR⟩
    have hP : 0 < X2 + 2 * R * a + R ^ 2 := by
      rw [← hρ, hρD R hR]
      positivity
    have hDv : D R⁻¹ = (X2 + 2 * R * a + R ^ 2) / R ^ 2 := by
      simp only [D]
      field_simp
      ring
    simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, inversionMap,
      sub_neg_eq_add, hρ R, g, hDv]
    have hP' : a * R * 2 + R ^ 2 + X2 ≠ 0 := by nlinarith
    field_simp
    linear_combination (-(w j)) * mul_inv_cancel₀ hP'
  -- the kernel factor
  set s2 : ℝ → ℝ := fun R => R ^ n * euclideanNormSq (x + R • w) ^ (-(n : ℝ) / 2) with hs2
  have hs2eq : ∀ R : ℝ, 0 < R → 0 < D R⁻¹ → s2 R = D R⁻¹ ^ (-(n : ℝ) / 2) := by
    intro R hR hDR
    simp only [s2]
    rw [hρD R hR, Real.mul_rpow (by positivity) hDR.le, ← mul_assoc]
    have hR2 : (R ^ 2) ^ (-(n : ℝ) / 2) = (R ^ n)⁻¹ := by
      rw [← Real.rpow_natCast R 2, ← Real.rpow_mul hR.le, ← Real.rpow_natCast R n,
        ← Real.rpow_neg hR.le]
      congr 1
      push_cast
      ring
    rw [hR2, mul_inv_cancel₀ (pow_pos hR n).ne', one_mul]
  have hs2lim : Tendsto s2 atTop (𝓝 1) := by
    have hc : ContinuousAt (fun s => D s ^ (-(n : ℝ) / 2)) 0 :=
      hDc.rpow_const (Or.inl (by simp [D]))
    have h' : Tendsto (fun R : ℝ => D R⁻¹ ^ (-(n : ℝ) / 2)) atTop (𝓝 1) := by
      have h := hc.tendsto.comp tendsto_inv_atTop_zero
      simpa [D, Function.comp_def] using h
    refine h'.congr' ?_
    filter_upwards [hev] with R ⟨hR, hDR⟩
    rw [hs2eq R hR hDR]
  have hs1lim : Tendsto (fun R : ℝ => R⁻¹ * s2 R) atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_zero.mul hs2lim
  -- assemble in coordinates
  set B := LinearMap.toContinuousLinearMap (cliffordCoordinateMul (n := n))
  set ex := euclideanCliffordCoordinateEquiv n (CliffordAlgebra.ι (euclideanQuadraticForm n) x)
  set ew := euclideanCliffordCoordinateEquiv n (CliffordAlgebra.ι (euclideanQuadraticForm n) w)
  have hK : Tendsto (fun R : ℝ => (R⁻¹ * s2 R) • ex + s2 R • ew) atTop (𝓝 ew) := by
    simpa using (hs1lim.smul_const ex).add (hs2lim.smul_const ew)
  have hF : Tendsto (fun R : ℝ =>
      cliffordCoordinates f (-(R • w) + R ^ 2 • inversionMap (x - -(R • w)))) atTop
      (𝓝 (cliffordCoordinates f (linearSubstMap (reflectionMatrix w) x))) :=
    hf.tendsto.comp hT
  have hlim := (B.continuous₂.tendsto _).comp (hK.prodMk_nhds hF)
  have hval : B ew (cliffordCoordinates f (linearSubstMap (reflectionMatrix w) x)) =
      cliffordCoordinates (smoothReflection w f) x := by
    simp only [B, ew, LinearMap.coe_toContinuousLinearMap', cliffordCoordinates_apply,
      cliffordCoordinateMul_apply]
    rfl
  rw [← hval]
  refine (hlim.congr' ?_)
  filter_upwards [hev] with R ⟨hR, _⟩
  have hker : (R ^ (n - 1) : ℝ) • cauchyKernel n (x - -(R • w)) =
      (R⁻¹ * s2 R) • CliffordAlgebra.ι (euclideanQuadraticForm n) x +
        s2 R • CliffordAlgebra.ι (euclideanQuadraticForm n) w := by
    rw [cauchyKernel_eq_smul_ι, sub_neg_eq_add, map_add, map_smul, smul_add, smul_add]
    simp only [smul_smul]
    have hpow : (R : ℝ) ^ (n - 1) * R = R ^ n := by
      rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hn)]
    congr 1
    · congr 1
      simp only [s2]
      rw [← hpow]
      field_simp
    · congr 1
      simp only [s2]
      rw [← hpow]
      ring
  change B ((R⁻¹ * s2 R) • ex + s2 R • ew)
      (cliffordCoordinates f (-(R • w) + R ^ 2 • inversionMap (x - -(R • w)))) =
    euclideanCliffordCoordinateEquiv n ((R ^ (n - 1) : ℝ) • (cauchyKernel n (x - -(R • w)) *
      f (-(R • w) + R ^ 2 • inversionMap (x - -(R • w)))))
  have hcoef : (R⁻¹ * s2 R) • ex + s2 R • ew = euclideanCliffordCoordinateEquiv n
      ((R⁻¹ * s2 R) • CliffordAlgebra.ι (euclideanQuadraticForm n) x +
        s2 R • CliffordAlgebra.ι (euclideanQuadraticForm n) w) := by
    simp only [ex, ew, map_add, map_smul]
  rw [← smul_mul_assoc, hker, hcoef]
  simp only [B, LinearMap.coe_toContinuousLinearMap', cliffordCoordinates_apply,
    cliffordCoordinateMul_apply]

/-! ## One formula for spheres and hyperplanes

[DSS92, II.1.9.2, p. 202] closes by parametrizing oriented spheres and hyperplanes together by
pairs `(p, w)`, `p = 1/R`, `w` a unit vector: the sphere of radius `R` with centre `−R w` and the
hyperplane `w^⊥` at `p = 0`.  One formula then covers every case,

`R_(p,w) f (x) = (p x + w)/|p x + w|ⁿ · f((w x w − p |x|² w)/|p x + w|²)`   (`m + 1 = n`).

The sign of the `|x|²` term is that of the source's own `T x`, displayed on the same page for the
sphere of centre `−R w`; the printed single formula has `+ |x|² p w`, which differs from `T x` at
every `x ≠ 0` when `p ≠ 0`.  The sign used here is the one that reduces to `R_S`
(`smoothSphericalReflection_eq_smoothSphereReflection`).
-/

/-- The point map of the `(p, w)` reflection: `x ↦ (w x w − p |x|² w)/|p x + w|²`. -/
def sphericalReflectionMap (p : ℝ) (w x : EuclideanPoint n) : EuclideanPoint n :=
  (euclideanNormSq (p • x + w))⁻¹ •
    (linearSubstMap (reflectionMatrix w) x - (p * euclideanNormSq x) • w)

/-- **The general spherical reflection** of [DSS92, II.1.9.2, p. 202], with `m + 1 = n`:
`R_(p,w) f (x) = E(p x + w) · f((w x w − p |x|² w)/|p x + w|²)`, `E` the Cauchy kernel. -/
def smoothSphericalReflection (p : ℝ) (w : EuclideanPoint n)
    (f : EuclideanPoint n → EuclideanCliffordAlgebra n) :
    EuclideanPoint n → EuclideanCliffordAlgebra n :=
  fun x => cauchyKernel n (p • x + w) * f (sphericalReflectionMap p w x)

/-- On the unit sphere the Cauchy kernel is the vector itself. -/
theorem cauchyKernel_eq_ι_of_normSq_eq_one {w : EuclideanPoint n} (hw : ∑ k, w k ^ 2 = 1) :
    cauchyKernel n w = CliffordAlgebra.ι (euclideanQuadraticForm n) w := by
  rw [cauchyKernel_eq_smul_ι, show euclideanNormSq w = 1 from hw, Real.one_rpow, one_smul]

@[simp]
theorem cauchyKernel_zero : cauchyKernel n 0 = 0 := by
  simp [cauchyKernel, cauchyKernelCoeff]

/-- The Cauchy kernel is odd. -/
theorem cauchyKernel_neg (y : EuclideanPoint n) : cauchyKernel n (-y) = -cauchyKernel n y := by
  rw [cauchyKernel_eq_smul_ι, cauchyKernel_eq_smul_ι, map_neg, smul_neg]
  congr 2
  simp [euclideanNormSq]

/-- At `p = 0` the point map is the reflection `x ↦ w x w`. -/
theorem sphericalReflectionMap_zero {w : EuclideanPoint n} (hw : ∑ k, w k ^ 2 = 1)
    (x : EuclideanPoint n) :
    sphericalReflectionMap 0 w x = linearSubstMap (reflectionMatrix w) x := by
  simp [sphericalReflectionMap, show euclideanNormSq w = 1 from hw]

/-- **`p = 0` is the hyperplane**: `R_(0,w) = R_w`, the reflection in `w^⊥`. -/
theorem smoothSphericalReflection_zero {w : EuclideanPoint n} (hw : ∑ k, w k ^ 2 = 1) :
    smoothSphericalReflection 0 w f = smoothReflection w f := by
  funext x
  simp only [smoothSphericalReflection, smoothReflection, zero_smul, zero_add,
    sphericalReflectionMap_zero hw, cauchyKernel_eq_ι_of_normSq_eq_one hw]

/-- The point map sees `(p, w)` and `(−p, −w)` alike. -/
theorem sphericalReflectionMap_neg (p : ℝ) (w x : EuclideanPoint n) :
    sphericalReflectionMap (-p) (-w) x = sphericalReflectionMap p w x := by
  have hA : reflectionMatrix (-w) = reflectionMatrix w := by
    funext j k
    simp [reflectionMatrix]
  have hy : (-p) • x + -w = -(p • x + w) := by module
  have hN : euclideanNormSq (-(p • x + w)) = euclideanNormSq (p • x + w) := by
    simp only [euclideanNormSq, Pi.neg_apply, neg_sq]
  simp only [sphericalReflectionMap, hA, hy, hN]
  congr 2
  module

/-- **Orientation** ([DSS92, II.1.9.2, p. 202]): `(p, w) ↦ (−p, −w)` reverses the orientation, and
`R_(−p,−w) f = −R_(p,w) f`. -/
theorem smoothSphericalReflection_neg (p : ℝ) (w : EuclideanPoint n) :
    smoothSphericalReflection (-p) (-w) f = -smoothSphericalReflection p w f := by
  funext x
  simp only [smoothSphericalReflection, sphericalReflectionMap_neg, Pi.neg_apply]
  rw [show (-p) • x + -w = -(p • x + w) by module, cauchyKernel_neg, neg_mul]

/-- The reflected point of `R_S`, for the sphere of radius `1/p` and centre `−w/p`, is the point
map of `R_(p,w)`. -/
theorem smoothSphereReflection_point_eq {p : ℝ} {w : EuclideanPoint n} (hw : ∑ k, w k ^ 2 = 1)
    (hp : 0 < p) (hy : p • x + w ≠ 0) :
    -(p⁻¹ • w) + p⁻¹ ^ 2 • inversionMap (x - -(p⁻¹ • w)) = sphericalReflectionMap p w x := by
  have hxu : x - -(p⁻¹ • w) = p⁻¹ • (p • x + w) := by
    rw [smul_add, smul_smul, inv_mul_cancel₀ hp.ne', one_smul, sub_neg_eq_add]
  set a : ℝ := ∑ k, x k * w k with ha
  have hN : euclideanNormSq (p • x + w) = p ^ 2 * euclideanNormSq x + 2 * p * a + 1 := by
    have h : ∑ k, (p * x k + w k) ^ 2 =
        p ^ 2 * ∑ k, x k ^ 2 + 2 * p * ∑ k, x k * w k + ∑ k, w k ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    simp only [euclideanNormSq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [h, hw]
  have hN0 : euclideanNormSq (p • x + w) ≠ 0 := euclideanNormSq_ne_zero hy
  set N := euclideanNormSq (p • x + w) with hNdef
  rw [hxu, inversionMap_smul (inv_ne_zero hp.ne'), inv_inv]
  funext j
  have hAx : linearSubstMap (reflectionMatrix w) x j = x j - 2 * a * w j := by
    rw [linearSubstMap_apply]
    simp only [reflectionMatrix, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, ha, Finset.mul_sum]
    congr 1
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by ring
  simp only [sphericalReflectionMap, inversionMap, Pi.add_apply, Pi.neg_apply, Pi.smul_apply,
    Pi.sub_apply, smul_eq_mul, hAx, ← hNdef]
  field_simp
  linear_combination (-(w j)) * hN

/-- **`p > 0` is the sphere** of radius `1/p` and centre `−w/p`, with the outer normal:
`R_(p,w) = R_S`. -/
theorem smoothSphericalReflection_eq_smoothSphereReflection {p : ℝ} {w : EuclideanPoint n}
    (hw : ∑ k, w k ^ 2 = 1) (hp : 0 < p) :
    smoothSphericalReflection p w f = smoothSphereReflection (-(p⁻¹ • w)) p⁻¹ f := by
  funext x
  have hxu : x - -(p⁻¹ • w) = p⁻¹ • (p • x + w) := by
    rw [smul_add, smul_smul, inv_mul_cancel₀ hp.ne', one_smul, sub_neg_eq_add]
  by_cases hy : p • x + w = 0
  · simp only [smoothSphericalReflection, smoothSphereReflection, hxu, hy, smul_zero,
      cauchyKernel_zero, zero_mul]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [smoothSphericalReflection, smoothSphereReflection, cauchyKernel]
  have hK : p⁻¹ ^ (n - 1) • cauchyKernel n (p⁻¹ • (p • x + w)) = cauchyKernel n (p • x + w) := by
    rw [cauchyKernel_smul (inv_pos.mpr hp), smul_smul, ← Real.rpow_natCast,
      Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hn.ne'), Nat.cast_one,
      ← Real.rpow_add (inv_pos.mpr hp)]
    simp
  simp only [smoothSphericalReflection, smoothSphereReflection]
  rw [smoothSphereReflection_point_eq hw hp hy, hxu, ← smul_mul_assoc, hK]

/-- **The printed single formula fails** [DSS92, II.1.9.2, p. 202]: for `p > 0` and `x ≠ 0` its
point `(w x w + |x|² p w)/|w + p x|²` is not the reflected point of `R_S`, the sphere of radius
`1/p` and centre `−w/p`; the two differ by `2p|x|² w/|p x + w|² ≠ 0`. -/
theorem printedSphericalReflectionPoint_ne {p : ℝ} {w x : EuclideanPoint n}
    (hw : ∑ k, w k ^ 2 = 1) (hp : 0 < p) (hx : x ≠ 0) (hy : p • x + w ≠ 0) :
    (euclideanNormSq (p • x + w))⁻¹ •
        (linearSubstMap (reflectionMatrix w) x + (p * euclideanNormSq x) • w) ≠
      -(p⁻¹ • w) + p⁻¹ ^ 2 • inversionMap (x - -(p⁻¹ • w)) := by
  rw [smoothSphereReflection_point_eq hw hp hy, sphericalReflectionMap]
  intro h
  have hw0 : w ≠ 0 := by
    rintro rfl
    simp at hw
  have h2 : ((euclideanNormSq (p • x + w))⁻¹ * (2 * p * euclideanNormSq x)) • w = 0 := by
    rw [mul_smul, ← sub_eq_zero.mpr h, ← smul_sub]
    congr 1
    module
  rcases smul_eq_zero.mp h2 with h3 | h3
  · simp only [mul_eq_zero, inv_eq_zero, euclideanNormSq_ne_zero hy, euclideanNormSq_ne_zero hx,
      hp.ne', two_ne_zero, or_self] at h3
  · exact hw0 h3

/-- **The general spherical reflection preserves monogenicity at a point**
([DSS92, II.1.9.2, pp. 201–202]), for every `p`: if `p x + w ≠ 0` and `f` is monogenic at the
reflected point, then `R_(p,w) f` is monogenic at `x`. -/
theorem SmoothMonogenicAt.smoothSphericalReflection {p : ℝ} {w : EuclideanPoint n}
    (hw : ∑ k, w k ^ 2 = 1) (hx : p • x + w ≠ 0)
    (hf : SmoothMonogenicAt f (sphericalReflectionMap p w x)) :
    SmoothMonogenicAt (smoothSphericalReflection p w f) x := by
  have key : ∀ q : ℝ, 0 < q → ∀ v : EuclideanPoint n, ∑ k, v k ^ 2 = 1 → q • x + v ≠ 0 →
      SmoothMonogenicAt f (sphericalReflectionMap q v x) →
      SmoothMonogenicAt (CliffordAnalysis.smoothSphericalReflection q v f) x := by
    intro q hq v hv hxv hfv
    rw [smoothSphericalReflection_eq_smoothSphereReflection hv hq]
    refine SmoothMonogenicAt.smoothSphereReflection ?_ ?_
    · intro h
      apply hxv
      rw [h, smul_neg, smul_smul, mul_inv_cancel₀ hq.ne', one_smul, neg_add_cancel]
    · rwa [smoothSphereReflection_point_eq hv hq hxv]
  rcases lt_trichotomy p 0 with hp | rfl | hp
  · have hw' : ∑ k, (-w) k ^ 2 = 1 := by simpa using hw
    have hx' : (-p) • x + -w ≠ 0 := by
      rw [show (-p) • x + -w = -(p • x + w) by module]
      exact neg_ne_zero.mpr hx
    have h := (key (-p) (neg_pos.mpr hp) (-w) hw' hx'
      (by rwa [sphericalReflectionMap_neg])).real_smul (-1)
    rw [smoothSphericalReflection_neg] at h
    convert h using 1
    funext y
    simp
  · rw [smoothSphericalReflection_zero hw]
    exact SmoothMonogenicAt.smoothReflection hw (by rwa [sphericalReflectionMap_zero hw] at hf)
  · exact key p hp w hw hx hf

/-- **The general spherical reflection preserves monogenicity on a neighbourhood.** -/
theorem SmoothMonogenicOnNhd.smoothSphericalReflection {p : ℝ} {w : EuclideanPoint n}
    (hw : ∑ k, w k ^ 2 = 1) (hf : SmoothMonogenicOnNhd f Ω) :
    SmoothMonogenicOnNhd (smoothSphericalReflection p w f)
      ({x | p • x + w ≠ 0} ∩ sphericalReflectionMap p w ⁻¹' Ω) :=
  fun _ hy => (hf _ hy.2).smoothSphericalReflection hw hy.1

open Filter Topology in
/-- **The formula is continuous through `p = 0`**: as `p → 0` from either side — spheres of
either orientation — `R_(p,w) f (x)` tends to the hyperplane reflection `R_w f (x)`, coordinatewise,
wherever `f` is continuous at `w x w`.  This is `tendsto_smoothSphereReflection_atTop` for both
orientations at once, and it is why one formula suffices. -/
theorem tendsto_smoothSphericalReflection_zero {w : EuclideanPoint n} (hw : ∑ k, w k ^ 2 = 1)
    (hf : ContinuousAt (cliffordCoordinates f) (linearSubstMap (reflectionMatrix w) x)) :
    Tendsto (fun p : ℝ => cliffordCoordinates (smoothSphericalReflection p w f) x) (𝓝 0)
      (𝓝 (cliffordCoordinates (smoothReflection w f) x)) := by
  have hw0 : w ≠ 0 := by
    rintro rfl
    simp at hw
  rw [← smoothSphericalReflection_zero hw (f := f)]
  have hK : ContinuousAt (fun p : ℝ => cliffordCoordinates (cauchyKernel n) (p • x + w)) 0 := by
    have h1 : ContinuousAt (cliffordCoordinates (cauchyKernel n)) ((0 : ℝ) • x + w) := by
      rw [zero_smul, zero_add]
      exact (cliffordSmoothAt_cauchyKernel hw0).continuousAt
    have hlin : ContinuousAt (fun p : ℝ => p • x + w) 0 := by fun_prop
    exact ContinuousAt.comp (g := cliffordCoordinates (cauchyKernel n)) h1 hlin
  have hT : ContinuousAt (fun p : ℝ => sphericalReflectionMap p w x) 0 := by
    have hlin : ContinuousAt (fun p : ℝ => p • x + w) 0 := by fun_prop
    have hN : ContinuousAt (fun p : ℝ => euclideanNormSq (p • x + w)) 0 :=
      ContinuousAt.comp (g := euclideanNormSq) (contDiff_euclideanNormSq (k := (⊤ : ℕ∞))).continuous.continuousAt
        hlin
    have hinv : ContinuousAt (fun p : ℝ => (euclideanNormSq (p • x + w))⁻¹) 0 :=
      hN.inv₀ (by simp [show euclideanNormSq w = 1 from hw])
    have hnum : ContinuousAt (fun p : ℝ =>
        linearSubstMap (reflectionMatrix w) x - (p * euclideanNormSq x) • w) 0 := by
      fun_prop
    exact hinv.smul hnum
  have hF : ContinuousAt (fun p : ℝ => cliffordCoordinates f (sphericalReflectionMap p w x)) 0 := by
    have h0 : ContinuousAt (cliffordCoordinates f) (sphericalReflectionMap 0 w x) := by
      rwa [sphericalReflectionMap_zero hw]
    exact ContinuousAt.comp (g := cliffordCoordinates f) h0 hT
  set B := LinearMap.toContinuousLinearMap (cliffordCoordinateMul (n := n))
  have hBa : ContinuousAt (fun p : ℝ => B (cliffordCoordinates (cauchyKernel n) (p • x + w))) 0 :=
    ContinuousAt.comp (g := B) B.continuous.continuousAt hK
  have hB : ContinuousAt (fun p : ℝ => B (cliffordCoordinates (cauchyKernel n) (p • x + w))
      (cliffordCoordinates f (sphericalReflectionMap p w x))) 0 :=
    hBa.clm_apply hF
  have hc : ContinuousAt
      (fun p : ℝ => cliffordCoordinates (smoothSphericalReflection p w f) x) 0 := by
    refine hB.congr (Filter.Eventually.of_forall fun p => ?_)
    change _ = euclideanCliffordCoordinateEquiv n
      (cauchyKernel n (p • x + w) * f (sphericalReflectionMap p w x))
    simp only [B, LinearMap.coe_toContinuousLinearMap', cliffordCoordinates_apply,
      cliffordCoordinateMul_apply]
  exact hc.tendsto

end CliffordAnalysis
