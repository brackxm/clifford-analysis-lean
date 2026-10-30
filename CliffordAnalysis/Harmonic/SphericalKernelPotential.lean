/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Harmonic.SphericalTransformIntegral
public import CliffordAnalysis.Analysis.NewtonianPotential
public import CliffordAnalysis.Analysis.HarmonicConstructions

/-!
# The harmonic potential of the spherical kernel, and the normal convergence of its expansions

[BDS82, 13.2, pp. 102–103] starts from the function

`|y − 1/u|^{1−m} · |u|^{1−m} = ||u| y − ū/|u||^{1−m}`,   `m > 1`,

harmonic in both variables `u` and `y` as long as `y ≠ 1/u = ū/|u|²`, and obtains the kernel
`s(y, u)` of the spherical transform from it by a Dirac derivative in each variable,
`s(y, u) = (1/ω_{m+1}) (D̄_y/(1 − m)) ||u| y − ū/|u||^{1−m} (D̄_u/(1 − m))`
(the scan cuts the tops of both operators; in the source's paravector model it is `D̄_y` that
turns `|y − x|^{1−m}/(1 − m)` into `ω_{m+1} E(y − x)`, `E(x) = x̄/(ω_{m+1} |x|^{m+1})`). In
`ℝⁿ` with `Cl_{0,n}`, `n = m + 1`, as in `Harmonic/SphericalTransformIntegral.lean`, the point
`1/u` is `x = u/|u|²`, `ū/|u|` is `u/|u|`, `D̄_u = −D_r` and `D̄_y = −D` on scalar functions, and
`ω_{m+1}` is `σ = σ(Sᵐ)`. So the formula reads
`s(y, u) = (n − 2)⁻¹ D_r[v ↦ σ⁻¹ (n − 2)⁻¹ D_y h(·, v)(y)](u)`, `D_r` acting in `v`.

## Main results

* `sphericalPotential` — **the harmonic function** `h(y, u) = ||u| y − u/|u||^{2−n}`
  [BDS82, 13.2, p. 102], with `|z|^{2−n} = (|z|²)^{(2−n)/2}`.
* `sphericalPotential_eq` — **the two printed forms agree** [BDS82, 13.2, p. 102]:
  `h(y, u) = |u|^{2−n} |y − u/|u|²|^{2−n}` for `u ≠ 0`.
* `sphericalPotential_comm` — `h(y, u) = h(u, y)` for `u, y ≠ 0`, from
  `||u| y − u/|u||² = |u|² |y|² − 2⟨u, y⟩ + 1` (`euclideanNormSq_norm_smul_sub`).
* `harmonicOnNhd_sphericalPotential_left`, `harmonicOnNhd_sphericalPotential_right` — **`h` is
  harmonic in `y` and in `u` as long as `y ≠ u/|u|²`** [BDS82, 13.2, p. 102]: in `y` it is the
  Newtonian potential under `z ↦ |u| z − u/|u|` (`harmonicOnNhd_norm_sq_rpow`,
  `harmonicAt_comp_add_smul`), in `u` by the symmetry.
* `sphericalKernel_eq_smoothRightDirac_smoothDirac_sphericalPotential` — **the first formula for
  `s(y, u)`** [BDS82, 13.2, p. 103], `n ≥ 3`, for `u ≠ 0` and `y ≠ u/|u|²`:
  `s(y, u) = (n − 2)⁻¹ D_r[v ↦ σ⁻¹ (n − 2)⁻¹ D_y h(·, v)(y)](u)`. The inner derivative is
  `D_y h(·, v)(y) = (2 − n) |v|^{2−n} (y − x)/|y − x|ⁿ = (n − 2) σ K[E(y − ·)](v)`,
  `x = v/|v|²`, `K` the Kelvin transform (`smoothDirac_sphericalPotential`,
  `smul_smoothDirac_sphericalPotential`), so the formula is the definition `sphericalKernel` of
  the second printed formula.
* `exists_summable_norm_sphericalKernelTerm_le`,
  `exists_summable_norm_sphericalKernelOuterTerm_le` — **normal convergence of the expansions**
  (13.2) and (13.4) [BDS82, 13.2, p. 103], `n ≥ 3`, in the kernels `qₖ` of
  `hasSum_sphericalKernel` and `hasSum_sphericalKernel_outer`: for fixed `y`, the terms of (13.2)
  are bounded on every compact set of `u ≠ 0` with `|u| |y| > 1` by a summable sequence; for fixed
  `u ≠ 0`, the terms of (13.4) are bounded on every compact set of `y` with `|u| |y| < 1` by a
  summable sequence. Both from `|qₖ(v, w)| ≤ M (|v|/ρ)ᵏ`, `ρ < |w|`
  (`exists_norm_laurentKernel_le`).

## Not covered

The normal convergence is proved here in one variable at a time, in the variable that enters `qₖ` as
its first argument: `u` for (13.2), `y` for (13.4). The source asserts it in `|u| |y| > 1` (resp. `<
1`) without naming the variables; jointly in `(y, u)`, through the bound of `qₖ(v, w)` uniform in
`w`, it is `AnalyticFunctional/SphericalKernelConvergence.lean`. The forms (13.1) and (13.3) through
the Gegenbauer polynomials are `AnalyticFunctional/SphericalKernelGegenbauer.lean`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology InnerProductSpace

namespace CliffordAnalysis

variable {n : ℕ}

/-! ## The harmonic function -/

/-- **The harmonic function of 13.2** [BDS82, 13.2, p. 102], `h(y, u) = ||u| y − u/|u||^{2−n}`,
the source's `||u| y − ū/|u||^{1−m}` in `ℝⁿ`, `n = m + 1`, with `|z|^{2−n} = (|z|²)^{(2−n)/2}`. -/
def sphericalPotential (n : ℕ) (y u : EuclideanPoint n) : ℝ :=
  euclideanNormSq (euclideanNorm u • y - (euclideanNorm u)⁻¹ • u) ^ ((2 - (n : ℝ)) / 2)

/-- `|u| ≠ 0` for `u ≠ 0`. -/
theorem euclideanNorm_ne_zero_of_ne_zero {u : EuclideanPoint n} (hu : u ≠ 0) :
    euclideanNorm u ≠ 0 := by
  intro h
  have h2 := sq_euclideanNorm u
  rw [h, zero_pow two_ne_zero] at h2
  exact euclideanNormSq_ne_zero hu h2.symm

/-- `|u| y − u/|u| = |u| (y − u/|u|²)` for `u ≠ 0`. -/
theorem norm_smul_sub_inv_smul_eq {u : EuclideanPoint n} (hu : u ≠ 0) (y : EuclideanPoint n) :
    euclideanNorm u • y - (euclideanNorm u)⁻¹ • u = euclideanNorm u • (y - inversionMap u) := by
  have hr := euclideanNorm_ne_zero_of_ne_zero hu
  rw [inversionMap_eq_smul, ← sq_euclideanNorm, smul_sub, smul_smul]
  congr 2
  field_simp

/-- **The two printed forms of the harmonic function agree** [BDS82, 13.2, p. 102]: for `u ≠ 0`,
`||u| y − u/|u||^{2−n} = |u|^{2−n} |y − u/|u|²|^{2−n}`, the source's
`|y − 1/u|^{1−m} · |u|^{1−m} = ||u| y − ū/|u||^{1−m}`. -/
theorem sphericalPotential_eq {u : EuclideanPoint n} (hu : u ≠ 0) (y : EuclideanPoint n) :
    sphericalPotential n y u = euclideanNormSq u ^ ((2 - (n : ℝ)) / 2) *
      euclideanNormSq (y - inversionMap u) ^ ((2 - (n : ℝ)) / 2) := by
  rw [sphericalPotential, norm_smul_sub_inv_smul_eq hu, euclideanNormSq_smul, sq_euclideanNorm,
    Real.mul_rpow (euclideanNormSq_nonneg u) (euclideanNormSq_nonneg _)]

/-- `||u| y − u/|u||² = |u|² |y|² − 2⟨u, y⟩ + 1` for `u ≠ 0`. -/
theorem euclideanNormSq_norm_smul_sub {u : EuclideanPoint n} (hu : u ≠ 0) (y : EuclideanPoint n) :
    euclideanNormSq (euclideanNorm u • y - (euclideanNorm u)⁻¹ • u) =
      euclideanNormSq u * euclideanNormSq y - 2 * ∑ i, u i * y i + 1 := by
  have hr := euclideanNorm_ne_zero_of_ne_zero hu
  have h2 := sq_euclideanNorm u
  have hexp : ∀ i, (euclideanNorm u * y i - (euclideanNorm u)⁻¹ * u i) ^ 2 =
      euclideanNorm u ^ 2 * y i ^ 2 - 2 * (u i * y i) + ((euclideanNorm u)⁻¹) ^ 2 * u i ^ 2 :=
    fun i => by field_simp; ring
  simp only [euclideanNormSq, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hexp,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [euclideanNormSq] at h2
  rw [← h2]
  field_simp

/-- **The harmonic function is symmetric**: `h(y, u) = h(u, y)` for `u, y ≠ 0`. -/
theorem sphericalPotential_comm {u y : EuclideanPoint n} (hu : u ≠ 0) (hy : y ≠ 0) :
    sphericalPotential n y u = sphericalPotential n u y := by
  rw [sphericalPotential, sphericalPotential, euclideanNormSq_norm_smul_sub hu,
    euclideanNormSq_norm_smul_sub hy]
  congr 1
  rw [mul_comm (euclideanNormSq u)]
  congr 3
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- `h(0, u) = 1` for `u ≠ 0`. -/
theorem sphericalPotential_zero_left {u : EuclideanPoint n} (hu : u ≠ 0) :
    sphericalPotential n 0 u = 1 := by
  rw [sphericalPotential, euclideanNormSq_norm_smul_sub hu]
  simp [euclideanNormSq]

/-- **The harmonic function is harmonic in `y`** [BDS82, 13.2, p. 102], for `u ≠ 0`, as long as
`y ≠ u/|u|²`, in mathlib's sense on `EuclideanSpace ℝ (Fin n)`: it is the Newtonian potential
`|w|^{2−n}` at `w = |u| y − u/|u|`. -/
theorem harmonicOnNhd_sphericalPotential_left {u : EuclideanPoint n} (hu : u ≠ 0) :
    HarmonicOnNhd
      (fun z : EuclideanSpace ℝ (Fin n) => sphericalPotential n (euclideanSpaceEquiv n z) u)
      ((euclideanSpaceEquiv n) ⁻¹' {y | y ≠ inversionMap u}) := by
  set e := euclideanSpaceEquiv n
  set r := euclideanNorm u
  have hr : r ≠ 0 := euclideanNorm_ne_zero_of_ne_zero hu
  set c : EuclideanSpace ℝ (Fin n) := -e.symm (r⁻¹ • u)
  have hc : ∀ z, c + r • z = e.symm (r • e z - r⁻¹ • u) := fun z => by
    simp only [c, map_sub, map_smul, ContinuousLinearEquiv.symm_apply_apply]
    abel
  have key : (fun z : EuclideanSpace ℝ (Fin n) => sphericalPotential n (e z) u) =
      fun z => (fun w : EuclideanSpace ℝ (Fin n) =>
        (‖w‖ ^ 2) ^ ((2 - Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) / 2 : ℝ)) (c + r • z) := by
    funext z
    rw [finrank_euclideanSpace_fin, hc]
    beta_reduce
    rw [norm_euclideanSpaceEquiv_symm, sq_euclideanNorm]
    rfl
  intro z hz
  rw [key]
  refine harmonicAt_comp_add_smul (harmonicOnNhd_norm_sq_rpow _ ?_)
  intro h0
  have h0' : e.symm (r • e z - r⁻¹ • u) = 0 := by rw [← hc]; exact h0
  rw [map_eq_zero_iff _ e.symm.injective, norm_smul_sub_inv_smul_eq hu,
    smul_eq_zero, sub_eq_zero] at h0'
  exact hz (h0'.resolve_left hr)

/-- **The harmonic function is harmonic in `u`** [BDS82, 13.2, p. 102] for `u ≠ 0`, as long as
`y ≠ u/|u|²`, in mathlib's sense on `EuclideanSpace ℝ (Fin n)`: for `y ≠ 0` by the symmetry
`h(y, u) = h(u, y)` and the harmonicity in the first variable, for `y = 0` since `h(0, u) = 1`. -/
theorem harmonicOnNhd_sphericalPotential_right (y : EuclideanPoint n) :
    HarmonicOnNhd
      (fun w : EuclideanSpace ℝ (Fin n) => sphericalPotential n y (euclideanSpaceEquiv n w))
      ((euclideanSpaceEquiv n) ⁻¹' {u | u ≠ 0 ∧ y ≠ inversionMap u}) := by
  set e := euclideanSpaceEquiv n
  intro w hw
  obtain ⟨hu, hyu⟩ := hw
  have hev : ∀ᶠ w' in 𝓝 w, e w' ≠ 0 := e.continuous.continuousAt.eventually_ne hu
  by_cases hy : y = 0
  · subst hy
    have h1 : (fun w' => sphericalPotential n 0 (e w')) =ᶠ[𝓝 w] fun _ => (1 : ℝ) := by
      filter_upwards [hev] with w' hw'
      exact sphericalPotential_zero_left hw'
    exact (harmonicAt_congr_nhds h1).2 (harmonicAt_const 1)
  · have h1 : (fun w' => sphericalPotential n y (e w')) =ᶠ[𝓝 w]
        fun w' => sphericalPotential n (e w') y := by
      filter_upwards [hev] with w' hw'
      exact sphericalPotential_comm hw' hy
    refine (harmonicAt_congr_nhds h1).2 (harmonicOnNhd_sphericalPotential_left hy w ?_)
    intro h
    exact hyu (by rw [h, inversionMap_inversionMap hy])

/-! ## The first formula for the kernel -/

/-- **`D_y h(·, u)`**: for `u ≠ 0` and `y ≠ u/|u|²`,
`D_y h(·, u)(y) = (2 − n) |u|^{2−n} (y − x)/|y − x|ⁿ`, `x = u/|u|²`, `h` read as a scalar
Clifford-valued function. -/
theorem smoothDirac_sphericalPotential {u y : EuclideanPoint n} (hu : u ≠ 0)
    (hy : y ≠ inversionMap u) :
    smoothDirac (fun z => sphericalPotential n z u • (1 : EuclideanCliffordAlgebra n)) y =
      ((2 - (n : ℝ)) * euclideanNormSq u ^ ((2 - (n : ℝ)) / 2)) •
        cauchyKernel n (y - inversionMap u) := by
  set a : ℝ := (2 - (n : ℝ)) / 2
  set x := inversionMap u
  set g : EuclideanPoint n → EuclideanCliffordAlgebra n := fun w =>
    euclideanNormSq w ^ a • (1 : EuclideanCliffordAlgebra n)
  have hyx : y - x ≠ 0 := sub_ne_zero.2 hy
  have hfun : (fun z => sphericalPotential n z u • (1 : EuclideanCliffordAlgebra n)) =
      fun z => euclideanNormSq u ^ a • g (z + -x) := by
    funext z
    rw [sphericalPotential_eq hu, mul_smul, ← sub_eq_add_neg]
  have hgd : ∀ w : EuclideanPoint n, w ≠ 0 → DifferentiableAt ℝ (cliffordCoordinates g) w :=
    fun w hw => by
      have hc : cliffordCoordinates g = fun w => euclideanNormSq w ^ a •
          cliffordCoordinates (fun _ : EuclideanPoint n => (1 : EuclideanCliffordAlgebra n)) w := by
        funext w; simp [g, cliffordCoordinates_apply, map_smul]
      rw [hc]
      exact ((contDiff_euclideanNormSq.differentiable (by simp)).differentiableAt.rpow_const
        (Or.inl (euclideanNormSq_ne_zero hw))).smul (differentiableAt_const _)
  have hgsub : DifferentiableAt ℝ (cliffordCoordinates fun z => g (z + -x)) y := by
    have h := (hgd (y + -x) (by rwa [← sub_eq_add_neg])).comp y
      ((differentiableAt_id).add_const (-x))
    exact h
  have h1 : smoothDirac (fun _ : EuclideanPoint n => (1 : EuclideanCliffordAlgebra n)) (y - x) =
      0 := by simp [smoothDirac]
  rw [hfun, smoothDirac_const_smul_apply hgsub, smoothDirac_comp_add (-x) g y, ← sub_eq_add_neg,
    smoothDirac_rpow_smul_apply hyx (differentiableAt_const _), h1, smul_zero, add_zero,
    mul_one, cauchyKernel_eq_smul_ι, smul_smul, smul_smul]
  congr 1
  rw [show a - 1 = -(n : ℝ) / 2 by simp only [a]; ring]
  simp only [a]
  ring

/-- **`D_y h(·, u)` through the fundamental solution**, `n ≠ 2`: for `u ≠ 0` and `y ≠ u/|u|²`,
`σ⁻¹ (n − 2)⁻¹ D_y h(·, u)(y) = K[E(y − ·)](u) = |u|^{2−n} E(y − u/|u|²)`, `E` the fundamental
solution and `K` the Kelvin transform: the source's `(1/ω_{m+1}) (D̄_y/(1 − m))` applied to the
harmonic function is `E(y − 1/u) |u|^{1−m}`. -/
theorem smul_smoothDirac_sphericalPotential (hn : (n : ℝ) ≠ 2) {u y : EuclideanPoint n}
    (hu : u ≠ 0) (hy : y ≠ inversionMap u) :
    (((sphereMeasure n).real univ)⁻¹ * ((n : ℝ) - 2)⁻¹) •
        smoothDirac (fun z => sphericalPotential n z u • (1 : EuclideanCliffordAlgebra n)) y =
      kelvinTransform (fun x => fundamentalSolution n (y - x)) u := by
  have hn2 : (n : ℝ) - 2 ≠ 0 := sub_ne_zero.2 hn
  rw [smoothDirac_sphericalPotential hu hy, kelvinTransform, fundamentalSolution, smul_smul,
    smul_smul]
  congr 1
  field_simp
  ring

/-- **The first formula for the kernel of the spherical transform** [BDS82, 13.2, p. 103],
`n ≥ 3`: for `u ≠ 0` and `y ≠ u/|u|²`,
`s(y, u) = (n − 2)⁻¹ D_r[v ↦ σ⁻¹ (n − 2)⁻¹ D_y h(·, v)(y)](u)`, the source's
`s(y, u) = (1/ω_{m+1}) (D̄_y/(1 − m)) ||u| y − ū/|u||^{1−m} (D̄_u/(1 − m))` with `D̄_y = −D` on
scalar functions and `D̄_u = −D_r`, `σ = σ(Sᵐ)` the source's `ω_{m+1}`. Near `u` the inner
function is `v ↦ K[E(y − ·)](v)` (`smul_smoothDirac_sphericalPotential`), so this is the second
printed formula, the definition `sphericalKernel`. -/
theorem sphericalKernel_eq_smoothRightDirac_smoothDirac_sphericalPotential (hn : 3 ≤ n)
    {u y : EuclideanPoint n} (hu : u ≠ 0) (hy : y ≠ inversionMap u) :
    sphericalKernel n y u = ((n : ℝ) - 2)⁻¹ • smoothRightDirac (fun v =>
      (((sphereMeasure n).real univ)⁻¹ * ((n : ℝ) - 2)⁻¹) •
        smoothDirac (fun z => sphericalPotential n z v • (1 : EuclideanCliffordAlgebra n)) y)
        u := by
  have hn' : (n : ℝ) ≠ 2 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    intro h; linarith
  have hinv : ContinuousAt inversionMap u := (contDiffAt_inversionMap hu).continuousAt
  have hev : (kelvinTransform fun x => fundamentalSolution n (y - x)) =ᶠ[𝓝 u] fun v =>
      (((sphereMeasure n).real univ)⁻¹ * ((n : ℝ) - 2)⁻¹) •
        smoothDirac (fun z => sphericalPotential n z v • (1 : EuclideanCliffordAlgebra n)) y := by
    filter_upwards [continuousAt_id.eventually_ne hu,
      hinv.eventually_ne (Ne.symm hy)] with v hv hyv
    exact (smul_smoothDirac_sphericalPotential hn' hv (Ne.symm hyv)).symm
  rw [sphericalKernel]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [smoothPartial_congr_of_eventuallyEq i hev]

/-! ## Normal convergence of the expansions -/

/-- The `k`-th term of the expansion (13.2) of `s(y, u)` (`hasSum_sphericalKernel`),
`((m + 2k − 1)/(m − 1)) σ⁻¹ |u|^{−n} qₖ(u/|u|², y) u`, in coordinates. -/
def sphericalKernelTerm (n : ℕ) (y u : EuclideanPoint n) (k : ℕ) :
    EuclideanCliffordCoordinates n :=
  (((n : ℝ) - 2 + 2 * k) / ((n : ℝ) - 2) *
      ((sphereMeasure n).real univ)⁻¹ * euclideanNormSq u ^ (-(n : ℝ) / 2)) •
    cliffordMulCoord n (laurentKernel n k ((euclideanSpaceEquiv n).symm (inversionMap u))
      ((euclideanSpaceEquiv n).symm y))
      (euclideanCliffordCoordinateEquiv n (CliffordAlgebra.ι (euclideanQuadraticForm n) u))

/-- The `k`-th term of the expansion (13.4) of `s(y, u)` (`hasSum_sphericalKernel_outer`),
`((m + 2k + 1)/(m − 1)) σ⁻¹ |u|^{−n} qₖ(y, u/|u|²) u`, in coordinates. -/
def sphericalKernelOuterTerm (n : ℕ) (y u : EuclideanPoint n) (k : ℕ) :
    EuclideanCliffordCoordinates n :=
  (((n : ℝ) + 2 * k) / ((n : ℝ) - 2) *
      ((sphereMeasure n).real univ)⁻¹ * euclideanNormSq u ^ (-(n : ℝ) / 2)) •
    cliffordMulCoord n (laurentKernel n k ((euclideanSpaceEquiv n).symm y)
      ((euclideanSpaceEquiv n).symm (inversionMap u)))
      (euclideanCliffordCoordinateEquiv n (CliffordAlgebra.ι (euclideanQuadraticForm n) u))

/-- `(α + β k) qᵏ` is summable for `0 ≤ q < 1`. -/
theorem summable_affine_mul_geometric {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (α β : ℝ) :
    Summable fun k : ℕ => (α + β * k) * q ^ k := by
  have h1 := (summable_geometric_of_lt_one hq0 hq1).mul_left α
  have h2 := (summable_pow_mul_geometric_of_norm_lt_one 1
    (by rw [Real.norm_of_nonneg hq0]; exact hq1)).mul_left β
  refine (h1.add h2).congr fun k => ?_
  simp only [pow_one]
  ring

/-- The norm of a scaled product in coordinates. -/
theorem norm_smul_cliffordMulCoord_le (a b c : ℝ) (A B : EuclideanCliffordCoordinates n) :
    ‖(a * b * c) • cliffordMulCoord n A B‖ ≤
      |a| * (|b * c| * (‖cliffordMulCoord n‖ * ‖A‖ * ‖B‖)) := by
  rw [norm_smul, Real.norm_eq_abs, mul_assoc a, abs_mul, mul_assoc]
  gcongr
  exact (cliffordMulCoord n).le_opNorm₂ A B

/-- `|(α + β k)/(n − 2)| ≤ (α + β k)/(n − 2)` for nonnegative data and `n ≥ 3`. -/
theorem abs_add_two_mul_div_sub_two {α : ℝ} (hα : 0 ≤ α) (hn : 3 ≤ n) (k : ℕ) :
    |(α + 2 * k) / ((n : ℝ) - 2)| = (α + 2 * k) / ((n : ℝ) - 2) := by
  have : (3 : ℝ) ≤ n := by exact_mod_cast hn
  exact abs_of_nonneg (div_nonneg (by positivity) (by linarith))

/-- **Normal convergence of the expansion (13.2) in `u`** [BDS82, 13.2, p. 103], `n ≥ 3`: for fixed
`y` and a compact set `K` of points `u ≠ 0` with `|u| |y| > 1` (that is, `|u/|u|²| < |y|`), the
terms `((m + 2k − 1)/(m − 1)) σ⁻¹ |u|^{−n} qₖ(u/|u|², y) u` of `hasSum_sphericalKernel` are bounded
on `K` by a summable sequence: `|qₖ(v, y)| ≤ M (|v|/ρ)ᵏ` for `|v| ≤ r < ρ < |y|`
(`exists_norm_laurentKernel_le`), `r` the maximum of `|u/|u|²|` on `K`. -/
theorem exists_summable_norm_sphericalKernelTerm_le (hn : 3 ≤ n) (y : EuclideanPoint n)
    {K : Set (EuclideanPoint n)} (hK : IsCompact K) (hK0 : ∀ u ∈ K, u ≠ 0)
    (hKy : ∀ u ∈ K, euclideanNorm (inversionMap u) < euclideanNorm y) :
    ∃ C : ℕ → ℝ, Summable C ∧ ∀ k, ∀ u ∈ K, ‖sphericalKernelTerm n y u k‖ ≤ C k := by
  rcases K.eq_empty_or_nonempty with hKe | hKne
  · exact ⟨0, summable_zero, fun k u hu => by simp [hKe] at hu⟩
  set e := euclideanSpaceEquiv n
  have hcont : ContinuousOn (fun u => euclideanNorm (inversionMap u)) K := fun u hu =>
    (continuous_euclideanNorm.continuousAt.comp
      (contDiffAt_inversionMap (hK0 u hu)).continuousAt).continuousWithinAt
  obtain ⟨u₀, hu₀, hmax⟩ := hK.exists_isMaxOn hKne hcont
  set r := euclideanNorm (inversionMap u₀)
  have hr0 : 0 ≤ r := euclideanNorm_nonneg _
  have hry : r < euclideanNorm y := hKy u₀ hu₀
  set ρ := (r + euclideanNorm y) / 2
  have hρ0 : 0 < ρ := by simp only [ρ]; linarith
  have hy' : e.symm y ≠ 0 := by
    intro h
    have : euclideanNorm y = 0 := by rw [← norm_euclideanSpaceEquiv_symm, h, norm_zero]
    linarith
  have hρy : ρ < ‖e.symm y‖ := by
    rw [norm_euclideanSpaceEquiv_symm]; simp only [ρ]; linarith
  obtain ⟨M, hM⟩ := exists_norm_laurentKernel_le (by omega) hy' hρ0 hρy
  have hM0 : 0 ≤ M := by
    have := hM 0 0
    simp only [pow_zero, mul_one] at this
    exact (norm_nonneg _).trans this
  -- the factor `σ⁻¹ |u|^{−n} u`, bounded on `K`
  have hgc : ContinuousOn (fun u => |((sphereMeasure n).real univ)⁻¹ *
      euclideanNormSq u ^ (-(n : ℝ) / 2)| *
      ‖euclideanCliffordCoordinateEquiv n (CliffordAlgebra.ι (euclideanQuadraticForm n) u)‖) K := by
    have hι : Continuous fun u : EuclideanPoint n =>
        euclideanCliffordCoordinateEquiv n (CliffordAlgebra.ι (euclideanQuadraticForm n) u) :=
      LinearMap.continuous_of_finiteDimensional
        ((euclideanCliffordCoordinateEquiv n).toLinearMap ∘ₗ
          CliffordAlgebra.ι (euclideanQuadraticForm n))
    refine ContinuousOn.mul (ContinuousOn.abs (continuousOn_const.mul fun u hu => ?_))
      hι.norm.continuousOn
    exact (contDiff_euclideanNormSq.continuous.continuousAt.rpow_const
      (Or.inl (euclideanNormSq_ne_zero (hK0 u hu)))).continuousWithinAt
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hgc
  refine ⟨fun k => ((n : ℝ) - 2 + 2 * k) / ((n : ℝ) - 2) *
      (‖cliffordMulCoord n‖ * (M * (r / ρ) ^ k) * B), ?_, fun k u hu => ?_⟩
  · have hs := summable_affine_mul_geometric (div_nonneg hr0 hρ0.le)
      ((div_lt_one hρ0).2 (by simp only [ρ]; linarith)) (((n : ℝ) - 2) / ((n : ℝ) - 2))
      (2 / ((n : ℝ) - 2))
    refine (hs.mul_left (‖cliffordMulCoord n‖ * M * B)).congr fun k => ?_
    ring
  · have hq := hM k (e.symm (inversionMap u))
    have hvr : ‖e.symm (inversionMap u)‖ ≤ r := by
      rw [norm_euclideanSpaceEquiv_symm]; exact hmax hu
    have hpow : (‖e.symm (inversionMap u)‖ / ρ) ^ k ≤ (r / ρ) ^ k :=
      pow_le_pow_left₀ (div_nonneg (norm_nonneg _) hρ0.le)
        (div_le_div_of_nonneg_right hvr hρ0.le) k
    have hBu := hB u hu
    rw [Real.norm_of_nonneg (by positivity)] at hBu
    refine (norm_smul_cliffordMulCoord_le _ _ _ _ _).trans ?_
    have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
    have hk0 : (0 : ℝ) ≤ k := k.cast_nonneg
    have hc0 : 0 ≤ ((n : ℝ) - 2 + 2 * k) / ((n : ℝ) - 2) :=
      div_nonneg (by linarith) (by linarith)
    rw [abs_add_two_mul_div_sub_two (α := (n : ℝ) - 2) (by linarith) hn k]
    refine mul_le_mul_of_nonneg_left ?_ hc0
    have hA : ‖laurentKernel n k (e.symm (inversionMap u)) (e.symm y)‖ ≤ M * (r / ρ) ^ k :=
      hq.trans (mul_le_mul_of_nonneg_left hpow hM0)
    calc |((sphereMeasure n).real univ)⁻¹ * euclideanNormSq u ^ (-(n : ℝ) / 2)| *
          (‖cliffordMulCoord n‖ * ‖laurentKernel n k (e.symm (inversionMap u)) (e.symm y)‖ *
            ‖euclideanCliffordCoordinateEquiv n (CliffordAlgebra.ι (euclideanQuadraticForm n) u)‖)
        = ‖cliffordMulCoord n‖ * ‖laurentKernel n k (e.symm (inversionMap u)) (e.symm y)‖ *
            (|((sphereMeasure n).real univ)⁻¹ * euclideanNormSq u ^ (-(n : ℝ) / 2)| *
              ‖euclideanCliffordCoordinateEquiv n
                (CliffordAlgebra.ι (euclideanQuadraticForm n) u)‖) := by ring
      _ ≤ ‖cliffordMulCoord n‖ * (M * (r / ρ) ^ k) * B := by
          gcongr

/-- **Normal convergence of the expansion (13.4) in `y`** [BDS82, 13.2, p. 103], `n ≥ 3`: for fixed
`u ≠ 0` and a compact set `K` of points `y` with `|u| |y| < 1` (that is, `|y| < |u/|u|²|`), the
terms `((m + 2k + 1)/(m − 1)) σ⁻¹ |u|^{−n} qₖ(y, u/|u|²) u` of `hasSum_sphericalKernel_outer` are
bounded on `K` by a summable sequence: `|qₖ(v, u/|u|²)| ≤ M (|v|/ρ)ᵏ` for `|v| ≤ r < ρ < |u/|u|²|`
(`exists_norm_laurentKernel_le`), `r` the maximum of `|y|` on `K`. -/
theorem exists_summable_norm_sphericalKernelOuterTerm_le (hn : 3 ≤ n) {u : EuclideanPoint n}
    (hu : u ≠ 0) {K : Set (EuclideanPoint n)} (hK : IsCompact K)
    (hKu : ∀ y ∈ K, euclideanNorm y < euclideanNorm (inversionMap u)) :
    ∃ C : ℕ → ℝ, Summable C ∧ ∀ k, ∀ y ∈ K, ‖sphericalKernelOuterTerm n y u k‖ ≤ C k := by
  rcases K.eq_empty_or_nonempty with hKe | hKne
  · exact ⟨0, summable_zero, fun k y hy => by simp [hKe] at hy⟩
  set e := euclideanSpaceEquiv n
  obtain ⟨y₀, hy₀, hmax⟩ := hK.exists_isMaxOn hKne continuous_euclideanNorm.continuousOn
  set r := euclideanNorm y₀
  have hr0 : 0 ≤ r := euclideanNorm_nonneg _
  have hrx : r < euclideanNorm (inversionMap u) := hKu y₀ hy₀
  set ρ := (r + euclideanNorm (inversionMap u)) / 2
  have hρ0 : 0 < ρ := by simp only [ρ]; linarith
  have hx' : e.symm (inversionMap u) ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ e.symm.injective]
    exact inversionMap_ne_zero hu
  have hρx : ρ < ‖e.symm (inversionMap u)‖ := by
    rw [norm_euclideanSpaceEquiv_symm]; simp only [ρ]; linarith
  obtain ⟨M, hM⟩ := exists_norm_laurentKernel_le (by omega) hx' hρ0 hρx
  have hM0 : 0 ≤ M := by
    have := hM 0 0
    simp only [pow_zero, mul_one] at this
    exact (norm_nonneg _).trans this
  set B := |((sphereMeasure n).real univ)⁻¹ * euclideanNormSq u ^ (-(n : ℝ) / 2)| *
    ‖euclideanCliffordCoordinateEquiv n (CliffordAlgebra.ι (euclideanQuadraticForm n) u)‖
  have hB0 : 0 ≤ B := by positivity
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨fun k => ((n : ℝ) + 2 * k) / ((n : ℝ) - 2) *
      (‖cliffordMulCoord n‖ * (M * (r / ρ) ^ k) * B), ?_, fun k y hy => ?_⟩
  · have hs := summable_affine_mul_geometric (div_nonneg hr0 hρ0.le)
      ((div_lt_one hρ0).2 (by simp only [ρ]; linarith)) ((n : ℝ) / ((n : ℝ) - 2))
      (2 / ((n : ℝ) - 2))
    refine (hs.mul_left (‖cliffordMulCoord n‖ * M * B)).congr fun k => ?_
    ring
  · have hq := hM k (e.symm y)
    have hvr : ‖e.symm y‖ ≤ r := by
      rw [norm_euclideanSpaceEquiv_symm]; exact hmax hy
    have hpow : (‖e.symm y‖ / ρ) ^ k ≤ (r / ρ) ^ k :=
      pow_le_pow_left₀ (div_nonneg (norm_nonneg _) hρ0.le)
        (div_le_div_of_nonneg_right hvr hρ0.le) k
    refine (norm_smul_cliffordMulCoord_le _ _ _ _ _).trans ?_
    have hk0 : (0 : ℝ) ≤ k := k.cast_nonneg
    have hc0 : 0 ≤ ((n : ℝ) + 2 * k) / ((n : ℝ) - 2) :=
      div_nonneg (by linarith) (by linarith)
    rw [abs_add_two_mul_div_sub_two (α := (n : ℝ)) (by linarith) hn k]
    refine mul_le_mul_of_nonneg_left ?_ hc0
    have hA : ‖laurentKernel n k (e.symm y) (e.symm (inversionMap u))‖ ≤ M * (r / ρ) ^ k :=
      hq.trans (mul_le_mul_of_nonneg_left hpow hM0)
    calc |((sphereMeasure n).real univ)⁻¹ * euclideanNormSq u ^ (-(n : ℝ) / 2)| *
          (‖cliffordMulCoord n‖ * ‖laurentKernel n k (e.symm y) (e.symm (inversionMap u))‖ *
            ‖euclideanCliffordCoordinateEquiv n (CliffordAlgebra.ι (euclideanQuadraticForm n) u)‖)
        = ‖cliffordMulCoord n‖ * ‖laurentKernel n k (e.symm y) (e.symm (inversionMap u))‖ * B := by
          simp only [B]; ring
      _ ≤ ‖cliffordMulCoord n‖ * (M * (r / ρ) ^ k) * B := by
          gcongr

/-- The expansion (13.2) through `sphericalKernelTerm`, `n ≥ 3`, `u ≠ 0`, `|u| |y| > 1`. -/
theorem hasSum_sphericalKernelTerm (hn : 3 ≤ n) {y u : EuclideanPoint n} (hu : u ≠ 0)
    (hyu : euclideanNorm (inversionMap u) < euclideanNorm y) :
    HasSum (sphericalKernelTerm n y u)
      (euclideanCliffordCoordinateEquiv n (sphericalKernel n y u)) :=
  hasSum_sphericalKernel hn hu hyu

/-- The expansion (13.4) through `sphericalKernelOuterTerm`, `n ≥ 3`, `u ≠ 0`, `|u| |y| < 1`. -/
theorem hasSum_sphericalKernelOuterTerm (hn : 3 ≤ n) {y u : EuclideanPoint n} (hu : u ≠ 0)
    (hyu : euclideanNorm y < euclideanNorm (inversionMap u)) :
    HasSum (sphericalKernelOuterTerm n y u)
      (euclideanCliffordCoordinateEquiv n (sphericalKernel n y u)) :=
  hasSum_sphericalKernel_outer hn hu hyu

end CliffordAnalysis
