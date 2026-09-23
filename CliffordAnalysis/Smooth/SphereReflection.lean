/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

import CliffordAnalysis.Smooth.Inversion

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
`w x w`.  What is not here: the single `(p, w)`-parametrized formula that follows it.
-/

noncomputable section

open scoped BigOperators ContDiff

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

end CliffordAnalysis
