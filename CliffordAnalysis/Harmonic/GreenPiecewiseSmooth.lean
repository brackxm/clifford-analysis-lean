/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Harmonic.CauchyPiecewiseSmooth

/-!
# Green's representation formula on a piecewise-smooth domain

Plan item 7, stage 1: the representation of a
`C²` function by Green's formula with the Newtonian kernel, on the piecewise-smooth domains of
`ClassicalAnalysis/Forms/PiecewiseSmoothDomain.lean`, by the regularized-kernel argument of
`cauchyPompeiu_of_stokes` (`Harmonic/CauchyBox.lean`) with the scalar divergence theorem in place
of the Clifford–Stokes theorem.

* `newtonProfile`, `regularizedNewtonKernel`, `newtonKernel` — the Newtonian kernel of `ℝ^{n+1}`,
  `Γ(z) = |z|^{1−n}/(1 − n)` (`log |z|` in the plane), and its regularization
  `Γ_ε(z) = h(|z|² + ε²)`; `∇Γ_ε` is the regularized Cauchy kernel `z/(|z|² + ε²)^{(n+1)/2}`
  (`familyGradient_regularizedNewtonKernel_sub`) and
  `ΔΓ_ε = (n + 1) ε² (|z|² + ε²)^{−(n+1)/2−1}`, the approximate identity of mass `σ(Sⁿ)`
  (`familyDiv_regularizedCauchyKernelCoeff_sub`);
* `greenField` — the field `u ∇Γ_ε(· − x) − Γ_ε(· − x) ∇u`, `ε = 0` included;
* `greenRepresentation_of_stokes` — **Green's representation from the divergence theorem**: a flux
  functional `Φ` with `Φ(V) = ∫_Ω div V` for `C¹` fields, continuous along `greenField` in `ε`,
  satisfies `Φ(u ∇Γ(· − x) − Γ(· − x) ∇u) = σ(Sⁿ) u(x) − ∫_Ω Γ(y − x) Δu(y) dy`;
* `PiecewiseSmoothDomain.greenRepresentation`, `greenRepresentation_of_harmonic` — **Green's
  representation formula on a piecewise-smooth domain**
  `σ(Sⁿ) u(x) = ∫_{∂Ω} ι_{u∇Γ(·−x) − Γ(·−x)∇u} dx + ∫_Ω Γ(y − x) Δu(y) dy` for `x` interior and
  off the outer faces, and for `u` harmonic `u(x) = σ(Sⁿ)⁻¹ ∫_{∂Ω} ι_{u∇Γ(·−x) − Γ(·−x)∇u} dx`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

/-! ## The Newtonian kernel -/

/-- The radial profile of the Newtonian kernel of `ℝ^{n+1}`: `r^{(1−n)/2}/(1 − n)`, and `(log r)/2`
for `n = 1`; its derivative is `r^{−(n+1)/2}/2`. -/
def newtonProfile (n : ℕ) (r : ℝ) : ℝ :=
  if n = 1 then Real.log r / 2 else r ^ ((1 - (n : ℝ)) / 2) / (1 - n)

private theorem hasDerivAt_newtonProfile {r : ℝ} (hr : 0 < r) :
    HasDerivAt (newtonProfile n) (r ^ (-((n + 1 : ℕ) : ℝ) / 2) / 2) r := by
  unfold newtonProfile
  split_ifs with h
  · subst h
    have := (Real.hasDerivAt_log hr.ne').div_const 2
    convert this using 1
    rw [show (-(((1 : ℕ) + 1 : ℕ) : ℝ) / 2) = -1 by norm_num, Real.rpow_neg_one]
  · have h1 : (1 - (n : ℝ)) ≠ 0 := fun h' => h (by exact_mod_cast (by linarith : (n : ℝ) = 1))
    have := (Real.hasDerivAt_rpow_const (p := (1 - (n : ℝ)) / 2) (Or.inl hr.ne')).div_const
      (1 - (n : ℝ))
    convert this using 1
    rw [show (1 - (n : ℝ)) / 2 - 1 = -((n + 1 : ℕ) : ℝ) / 2 by push_cast; ring]
    field_simp

private theorem contDiffOn_newtonProfile : ContDiffOn ℝ ⊤ (newtonProfile n) (Ioi 0) := by
  unfold newtonProfile
  split_ifs
  · exact (Real.contDiffOn_log.mono fun r hr => (ne_of_gt hr)).div_const _
  · exact (contDiffOn_id.rpow_const_of_ne fun r hr => ne_of_gt hr).div_const _

private theorem continuousAt_newtonProfile {r : ℝ} (hr : 0 < r) : ContinuousAt (newtonProfile n) r :=
  (hasDerivAt_newtonProfile hr).continuousAt

/-- **The regularized Newtonian kernel** `Γ_ε(z) = h(|z|² + ε²)`, `h = newtonProfile n`. -/
def regularizedNewtonKernel (n : ℕ) (ε : ℝ) (z : EuclideanPoint (n + 1)) : ℝ :=
  newtonProfile n (euclideanNormSq z + ε ^ 2)

/-- **The Newtonian kernel** of `ℝ^{n+1}`, `Γ(z) = |z|^{1−n}/(1 − n)` for `n ≠ 1` and `log |z|` in
the plane: `∇Γ(z) = z/|z|^{n+1}`, so `ΔΓ = σ(Sⁿ) δ`. -/
def newtonKernel (n : ℕ) (z : EuclideanPoint (n + 1)) : ℝ :=
  newtonProfile n (euclideanNormSq z)

private theorem regularizedNewtonKernel_zero : regularizedNewtonKernel n 0 = newtonKernel n := by
  funext z
  simp [regularizedNewtonKernel, newtonKernel]

/-- The differential of `y ↦ |y − x|² + c`. -/
private theorem hasFDerivAt_euclideanNormSq_sub_add {m : ℕ} (x y : EuclideanPoint m) (c : ℝ) :
    HasFDerivAt (fun y => euclideanNormSq (y - x) + c)
      (∑ i, (2 * (y - x) i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) i) y := by
  unfold euclideanNormSq
  refine (HasFDerivAt.fun_sum fun i _ => ?_).add_const c
  have h := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) i).hasFDerivAt
    (x := y) |>.sub_const (x i)).pow 2
  simp only [ContinuousLinearMap.proj_apply] at h
  refine h.congr_fderiv ?_
  congr 1
  norm_num

private theorem sum_smul_proj_apply_single {m : ℕ} (x y : EuclideanPoint m) (j : Fin m) :
    (∑ i, (2 * (y - x) i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) i)
      (Pi.single j 1) = 2 * (y - x) j := by
  simp [Pi.single_apply]

/-- **`∇Γ_ε(· − x)` is the regularized Cauchy kernel** `(y − x)/(|y − x|² + ε²)^{(n+1)/2}`. -/
theorem familyGradient_regularizedNewtonKernel_sub {ε : ℝ} {x y : EuclideanPoint (n + 1)}
    (h : 0 < euclideanNormSq (y - x) + ε ^ 2) (j : Fin (n + 1)) :
    familyGradient (fun y => regularizedNewtonKernel n ε (y - x)) j y =
      regularizedCauchyKernelCoeff (n + 1) ε j (y - x) := by
  have hd := (hasDerivAt_newtonProfile (n := n) h).comp_hasFDerivAt y
    (hasFDerivAt_euclideanNormSq_sub_add x y (ε ^ 2))
  rw [familyGradient, show (fun y => regularizedNewtonKernel n ε (y - x)) =
    newtonProfile n ∘ fun y => euclideanNormSq (y - x) + ε ^ 2 from rfl, hd.fderiv]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    sum_smul_proj_apply_single, regularizedCauchyKernelCoeff]
  ring

/-- **`ΔΓ_ε(· − x)` is the approximate identity**: the divergence of the regularized Cauchy kernel
is `(n + 1) ε² (|y − x|² + ε²)^{−(n+1)/2−1}`. -/
theorem familyDiv_regularizedCauchyKernelCoeff_sub {ε : ℝ} (hε : ε ≠ 0)
    (x y : EuclideanPoint (n + 1)) :
    familyDiv (fun j y => regularizedCauchyKernelCoeff (n + 1) ε j (y - x)) y =
      ((n + 1 : ℕ) : ℝ) * ε ^ 2 *
        (euclideanNormSq (y - x) + ε ^ 2) ^ (-((n + 1 : ℕ) : ℝ) / 2 - 1) := by
  rw [← regularized_jacobian_trace hε (y - x), familyDiv]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hρ := euclideanNormSq_add_sq_pos hε (y - x)
  have hd := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℝ) j).hasFDerivAt
    (x := y) |>.sub_const (x j)).fun_mul
    ((hasFDerivAt_euclideanNormSq_sub_add x y (ε ^ 2)).rpow_const
      (p := -((n + 1 : ℕ) : ℝ) / 2) (Or.inl hρ.ne'))
  simp only [ContinuousLinearMap.proj_apply] at hd
  rw [show (fun y => regularizedCauchyKernelCoeff (n + 1) ε j (y - x)) =
    fun y => (y j - x j) * (euclideanNormSq (y - x) + ε ^ 2) ^ (-((n + 1 : ℕ) : ℝ) / 2) from
    funext fun y => rfl, hd.fderiv]
  simp [standardBasisVector, Pi.single_apply]
  ring

private theorem contDiff_regularizedNewtonKernel_sub {ε : ℝ} (hε : ε ≠ 0) (x : EuclideanPoint (n + 1)) :
    ContDiff ℝ ⊤ fun y => regularizedNewtonKernel n ε (y - x) := by
  have hρ : ContDiff ℝ ⊤ fun y : EuclideanPoint (n + 1) => euclideanNormSq (y - x) + ε ^ 2 :=
    (contDiff_euclideanNormSq.comp (contDiff_id.sub contDiff_const)).add contDiff_const
  rw [contDiff_iff_contDiffAt]
  intro y
  exact (contDiffOn_newtonProfile.contDiffAt
    (Ioi_mem_nhds (euclideanNormSq_add_sq_pos hε (y - x)))).comp y hρ.contDiffAt

private theorem contDiff_regularizedCauchyKernelCoeff_sub {ε : ℝ} (hε : ε ≠ 0) (x : EuclideanPoint (n + 1))
    (j : Fin (n + 1)) : ContDiff ℝ ⊤ fun y => regularizedCauchyKernelCoeff (n + 1) ε j (y - x) := by
  have hρ : ContDiff ℝ ⊤ fun y : EuclideanPoint (n + 1) => euclideanNormSq (y - x) + ε ^ 2 :=
    (contDiff_euclideanNormSq.comp (contDiff_id.sub contDiff_const)).add contDiff_const
  exact ((contDiff_apply ℝ (fun _ => ℝ) j).comp (contDiff_id.sub contDiff_const)).mul
    (hρ.rpow_const_of_ne fun y => (euclideanNormSq_add_sq_pos hε (y - x)).ne')

private theorem tendsto_regularizedNewtonKernel {z : EuclideanPoint (n + 1)} (hz : z ≠ 0) :
    Tendsto (fun ε => regularizedNewtonKernel n ε z) (𝓝 0) (𝓝 (newtonKernel n z)) := by
  have hr : 0 < euclideanNormSq z :=
    lt_of_le_of_ne (euclideanNormSq_nonneg z) (euclideanNormSq_ne_zero hz).symm
  have h1 : Tendsto (fun ε : ℝ => euclideanNormSq z + ε ^ 2) (𝓝 0) (𝓝 (euclideanNormSq z)) := by
    simpa using ((continuous_pow 2).tendsto (0 : ℝ)).const_add (euclideanNormSq z)
  exact (continuousAt_newtonProfile hr).tendsto.comp h1

/-! ## A bound uniform in `ε` -/

/-- The bound `|z|^{1−n} + [n = 1] |z|⁻¹ + |z|² + 2` of `|Γ_ε(z)|`, `ε² ≤ 1`. -/
def newtonBound (n : ℕ) (z : EuclideanPoint (n + 1)) : ℝ :=
  euclideanNorm z ^ (1 - (n : ℝ)) + (if n = 1 then euclideanNorm z ^ (-1 : ℝ) else 0) +
    euclideanNormSq z + 2

theorem abs_regularizedNewtonKernel_le {ε : ℝ} (hε : ε ^ 2 ≤ 1) {z : EuclideanPoint (n + 1)}
    (hz : z ≠ 0) : |regularizedNewtonKernel n ε z| ≤ newtonBound n z := by
  have hr : 0 < euclideanNormSq z :=
    lt_of_le_of_ne (euclideanNormSq_nonneg z) (euclideanNormSq_ne_zero hz).symm
  set r := euclideanNormSq z with hr_def
  have hN : 0 < euclideanNorm z := Real.sqrt_pos.2 hr
  have hNr : euclideanNorm z ^ 2 = r := sq_euclideanNorm z
  have hρ : 0 < r + ε ^ 2 := add_pos_of_pos_of_nonneg hr (sq_nonneg ε)
  have hp1 : 0 ≤ euclideanNorm z ^ (1 - (n : ℝ)) := Real.rpow_nonneg hN.le _
  unfold regularizedNewtonKernel newtonProfile newtonBound
  rw [← hr_def]
  split_ifs with h1
  · subst h1
    rw [Real.rpow_neg_one]
    have hup : Real.log (r + ε ^ 2) ≤ r := by
      linarith [Real.log_le_sub_one_of_pos hρ, sq_nonneg ε]
    have hlow : -Real.log (r + ε ^ 2) ≤ 2 * (euclideanNorm z)⁻¹ := by
      have h1 : Real.log r ≤ Real.log (r + ε ^ 2) :=
        Real.log_le_log hr (by linarith [sq_nonneg ε])
      have h2 : Real.log r = -2 * Real.log (euclideanNorm z)⁻¹ := by
        rw [Real.log_inv, ← hNr, Real.log_pow]; push_cast; ring
      have h3 := Real.log_le_sub_one_of_pos (inv_pos.2 hN)
      linarith
    have hi : 0 ≤ (euclideanNorm z)⁻¹ := inv_nonneg.2 hN.le
    simp only [Nat.cast_one, sub_self, Real.rpow_zero]
    rw [abs_le]
    constructor <;> linarith
  · rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0
      simp only [CharP.cast_eq_zero, sub_zero, div_one, Real.rpow_one]
      rw [← Real.sqrt_eq_rpow, abs_of_nonneg (Real.sqrt_nonneg _)]
      have := Real.sq_sqrt hρ.le
      have := Real.sqrt_nonneg (r + ε ^ 2)
      nlinarith [sq_nonneg (√(r + ε ^ 2) - 1)]
    · have h2 : 2 ≤ n := by omega
      have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast h2
      have hneg : (1 - (n : ℝ)) / 2 ≤ 0 := by linarith
      have hP : 0 < (r + ε ^ 2) ^ ((1 - (n : ℝ)) / 2) := Real.rpow_pos_of_pos hρ _
      rw [abs_div, abs_of_pos hP, abs_of_neg (by linarith : 1 - (n : ℝ) < 0)]
      have hle : (r + ε ^ 2) ^ ((1 - (n : ℝ)) / 2) ≤ euclideanNorm z ^ (1 - (n : ℝ)) := by
        calc (r + ε ^ 2) ^ ((1 - (n : ℝ)) / 2) ≤ r ^ ((1 - (n : ℝ)) / 2) :=
              Real.rpow_le_rpow_of_nonpos hr (by linarith [sq_nonneg ε]) hneg
          _ = euclideanNorm z ^ (1 - (n : ℝ)) := by
              rw [← hNr, ← Real.rpow_natCast_mul hN.le]; push_cast; ring_nf
      have hdiv : (r + ε ^ 2) ^ ((1 - (n : ℝ)) / 2) / -(1 - (n : ℝ)) ≤
          (r + ε ^ 2) ^ ((1 - (n : ℝ)) / 2) := div_le_self hP.le (by linarith)
      linarith

theorem locallyIntegrable_newtonBound : LocallyIntegrable (newtonBound n) := by
  have h1 : LocallyIntegrable fun z : EuclideanPoint (n + 1) => euclideanNorm z ^ (1 - (n : ℝ)) :=
    locallyIntegrable_euclideanNorm_rpow (Nat.succ_pos n) (by push_cast; linarith)
  have h2 : LocallyIntegrable fun z : EuclideanPoint (n + 1) =>
      if n = 1 then euclideanNorm z ^ (-1 : ℝ) else 0 := by
    split_ifs with h
    · subst h
      exact locallyIntegrable_euclideanNorm_rpow (Nat.succ_pos 1) (by norm_num)
    · exact locallyIntegrable_const 0
  exact ((h1.add h2).add continuous_euclideanNormSq.locallyIntegrable).add
    (locallyIntegrable_const 2)

theorem integrableOn_newtonBound_sub {C : Set (EuclideanPoint (n + 1))} (hC : IsCompact C)
    (x : EuclideanPoint (n + 1)) : IntegrableOn (fun y => newtonBound n (y - x)) C := by
  have hC' : IsCompact ((fun y => y - x) '' C) := hC.image (continuous_id.sub continuous_const)
  have hloc := locallyIntegrable_newtonBound.integrableOn_isCompact hC'
  have := ((measurePreserving_sub_right volume x).integrableOn_comp_preimage
    (measurableEmbedding_subRight x)).2 hloc
  exact this.mono_set (subset_preimage_image _ _)

/-! ## The Green field -/

/-- **The Green field** `u ∇Γ_ε(· − x) − Γ_ε(· − x) ∇u`, `ε = 0` included. -/
def greenField (n : ℕ) (u : EuclideanPoint (n + 1) → ℝ) (x : EuclideanPoint (n + 1)) (ε : ℝ)
    (j : Fin (n + 1)) (y : EuclideanPoint (n + 1)) : ℝ :=
  u y * regularizedCauchyKernelCoeff (n + 1) ε j (y - x) -
    regularizedNewtonKernel n ε (y - x) * familyGradient u j y

private theorem familyDiv_sub {m : ℕ} {A B : Fin m → (Fin m → ℝ) → ℝ} {y : Fin m → ℝ}
    (hA : ∀ j, DifferentiableAt ℝ (A j) y) (hB : ∀ j, DifferentiableAt ℝ (B j) y) :
    familyDiv (fun j z => A j z - B j z) y = familyDiv A y - familyDiv B y := by
  simp only [familyDiv, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [fderiv_fun_sub (hA j) (hB j)]
  rfl

/-- **`div(u ∇Γ_ε(· − x) − Γ_ε(· − x) ∇u) = u ΔΓ_ε(· − x) − Γ_ε(· − x) Δu`**, `ε ≠ 0`. -/
private theorem familyDiv_greenField {u : EuclideanPoint (n + 1) → ℝ} {U : Set (EuclideanPoint (n + 1))}
    (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U) {ε : ℝ} (hε : ε ≠ 0) (x : EuclideanPoint (n + 1))
    {y : EuclideanPoint (n + 1)} (hy : y ∈ U) :
    familyDiv (greenField n u x ε) y =
      u y * (((n + 1 : ℕ) : ℝ) * ε ^ 2 *
        (euclideanNormSq (y - x) + ε ^ 2) ^ (-((n + 1 : ℕ) : ℝ) / 2 - 1)) -
      regularizedNewtonKernel n ε (y - x) * familyDiv (familyGradient u) y := by
  set v : EuclideanPoint (n + 1) → ℝ := fun y => regularizedNewtonKernel n ε (y - x)
  have hv : ContDiff ℝ ⊤ v := contDiff_regularizedNewtonKernel_sub hε x
  have hG : ∀ j, familyGradient v j = fun y => regularizedCauchyKernelCoeff (n + 1) ε j (y - x) :=
    fun j => funext fun y =>
      familyGradient_regularizedNewtonKernel_sub (euclideanNormSq_add_sq_pos hε (y - x)) j
  have hfield : greenField n u x ε =
      fun j y => u y * familyGradient v j y - v y * familyGradient u j y := by
    funext j y
    simp only [greenField, hG, v]
  have hud : DifferentiableAt ℝ u y :=
    (hu.contDiffAt (hU.mem_nhds hy)).differentiableAt (by norm_num)
  have hvd : ∀ z, DifferentiableAt ℝ v z := fun z => (hv.differentiable (by simp)) z
  have hGv : ∀ j, DifferentiableAt ℝ (familyGradient v j) y := fun j => by
    rw [hG j]
    exact ((contDiff_regularizedCauchyKernelCoeff_sub hε x j).differentiable (by simp)) y
  have hGu : ∀ j, DifferentiableAt ℝ (familyGradient u j) y := fun j =>
    ((contDiffOn_familyGradient hU hu j).contDiffAt (hU.mem_nhds hy)).differentiableAt one_ne_zero
  rw [hfield, familyDiv_sub (A := fun j y => u y * familyGradient v j y)
      (B := fun j y => v y * familyGradient u j y) (fun j => hud.mul (hGv j))
      (fun j => (hvd y).mul (hGu j)),
    familyDiv_mul_familyGradient hud hGv, familyDiv_mul_familyGradient (hvd y) hGu,
    show familyGradient v = fun j y => regularizedCauchyKernelCoeff (n + 1) ε j (y - x) from
      funext hG, familyDiv_regularizedCauchyKernelCoeff_sub hε x y]
  simp only [mul_comm (familyGradient u _ y)]
  ring

/-- The Green field is jointly continuous in `(ε, y)` on `ℝ × S`, for `S ⊆ U` missing `x`. -/
theorem continuousOn_greenField {u : EuclideanPoint (n + 1) → ℝ}
    {U S : Set (EuclideanPoint (n + 1))} (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U) (hS : S ⊆ U)
    {x : EuclideanPoint (n + 1)} (hx : x ∉ S) (j : Fin (n + 1)) :
    ContinuousOn (fun q : ℝ × EuclideanPoint (n + 1) => greenField n u x q.1 j q.2)
      (univ ×ˢ S) := by
  rintro ⟨ε, y⟩ ⟨-, hy⟩
  have hz : y - x ≠ 0 := sub_ne_zero.2 fun h => hx (h ▸ hy)
  have hr : 0 < euclideanNormSq (y - x) + ε ^ 2 := add_pos_of_pos_of_nonneg
    (lt_of_le_of_ne (euclideanNormSq_nonneg _) (euclideanNormSq_ne_zero hz).symm) (sq_nonneg ε)
  have hmaps : MapsTo (fun q : ℝ × EuclideanPoint (n + 1) => q.2) (univ ×ˢ S) U :=
    fun q hq => hS hq.2
  have hρ : Continuous fun q : ℝ × EuclideanPoint (n + 1) =>
      euclideanNormSq (q.2 - x) + q.1 ^ 2 :=
    (continuous_euclideanNormSq.comp (continuous_snd.sub continuous_const)).add
      (continuous_fst.pow 2)
  unfold greenField
  refine ContinuousWithinAt.sub (ContinuousWithinAt.mul ?_ ?_) (ContinuousWithinAt.mul ?_ ?_)
  · exact (hu.continuousOn _ (hS hy)).comp continuousWithinAt_snd hmaps
  · refine ContinuousAt.continuousWithinAt ?_
    exact ((continuous_apply j).comp (continuous_snd.sub continuous_const)).continuousAt.mul
      (hρ.continuousAt.rpow_const (Or.inl hr.ne'))
  · exact ((continuousAt_newtonProfile hr).comp (f := fun q : ℝ × EuclideanPoint (n + 1) =>
      euclideanNormSq (q.2 - x) + q.1 ^ 2) hρ.continuousAt).continuousWithinAt
  · exact ((contDiffOn_familyGradient hU hu j).continuousOn _ (hS hy)).comp continuousWithinAt_snd
      hmaps

/-! ## Green's representation formula -/

/-- **Green's representation formula from the divergence theorem**, unnormalized: if a flux
functional `Φ` satisfies the divergence theorem `Φ(V) = ∫_Ω div V` for every field `V` of class
`C¹` on `U`, and is continuous along the Green fields `u ∇Γ_ε(· − x) − Γ_ε(· − x) ∇u`, `ε = 0`
included, then `Φ(u ∇Γ(· − x) − Γ(· − x) ∇u) = σ(Sⁿ) u(x) − ∫_Ω Γ(y − x) Δu(y) dy` for `x ∈ Ω` and
`u` of class `C²` on `U`. Here `Ω` is open with `Ω ⊆ C ⊆ U`, `C` compact. The scalar analogue of
`cauchyPompeiu_of_stokes`. -/
theorem greenRepresentation_of_stokes {Ω C U : Set (EuclideanPoint (n + 1))} (hΩ : IsOpen Ω)
    (hC : IsCompact C) (hΩC : Ω ⊆ C) (hU : IsOpen U) (hsub : C ⊆ U) {x : EuclideanPoint (n + 1)}
    (hx : x ∈ Ω) {u : EuclideanPoint (n + 1) → ℝ} (hu : ContDiffOn ℝ 2 u U)
    (Φ : (Fin (n + 1) → EuclideanPoint (n + 1) → ℝ) → ℝ)
    (hStokes : ∀ V : Fin (n + 1) → EuclideanPoint (n + 1) → ℝ, (∀ j, ContDiffOn ℝ 1 (V j) U) →
      Φ V = ∫ y in Ω, familyDiv V y)
    (hcont : Continuous fun ε => Φ (greenField n u x ε)) :
    Φ (greenField n u x 0) = (sphereMeasure (n + 1)).real univ * u x -
      ∫ y in Ω, newtonKernel n (y - x) * familyDiv (familyGradient u) y := by
  set σ := (sphereMeasure (n + 1)).real univ
  have hBm := hΩ.measurableSet
  have huc : ContinuousOn u U := hu.continuousOn
  have hΔc : ContinuousOn (familyDiv (familyGradient u)) U :=
    continuousOn_familyDiv hU (contDiffOn_familyGradient hU hu)
  set g := Ω.indicator u
  set T : ℝ → ℝ := fun ε =>
    ∫ y in Ω, regularizedNewtonKernel n ε (y - x) * familyDiv (familyGradient u) y
  -- for `ε > 0`, the divergence theorem
  have heq : ∀ s : ℝ, 0 < s → Φ (greenField n u x s⁻¹) =
      (∫ y, (s ^ (n + 1) * cauchyMollifier (n + 1) (s • (x - y))) • g y) - T s⁻¹ := by
    intro s hs
    have hε : s⁻¹ ≠ 0 := inv_ne_zero hs.ne'
    have hV : ∀ j, ContDiffOn ℝ 1 (greenField n u x s⁻¹ j) U := fun j =>
      ((hu.of_le one_le_two).mul
        ((contDiff_regularizedCauchyKernelCoeff_sub hε x j).contDiffOn.of_le le_top)).sub
        (((contDiff_regularizedNewtonKernel_sub hε x).contDiffOn.of_le le_top).mul
          (contDiffOn_familyGradient hU hu j))
    rw [hStokes _ hV]
    set δ : EuclideanPoint (n + 1) → ℝ := fun y => ((n + 1 : ℕ) : ℝ) * (s⁻¹) ^ 2 *
      (euclideanNormSq (y - x) + (s⁻¹) ^ 2) ^ (-((n + 1 : ℕ) : ℝ) / 2 - 1)
    have hδc : Continuous δ := continuous_const.mul
      (((continuous_euclideanNormSq.comp (continuous_id.sub continuous_const)).add
        continuous_const).rpow_const fun y => Or.inl (euclideanNormSq_add_sq_pos hε (y - x)).ne')
    have hvc : Continuous fun y => regularizedNewtonKernel n s⁻¹ (y - x) :=
      (contDiff_regularizedNewtonKernel_sub hε x).continuous
    have h1 : IntegrableOn (fun y => u y * δ y) Ω :=
      (((huc.mono hsub).mul hδc.continuousOn).integrableOn_compact hC).mono_set hΩC
    have h2 : IntegrableOn
        (fun y => regularizedNewtonKernel n s⁻¹ (y - x) * familyDiv (familyGradient u) y) Ω :=
      ((hvc.continuousOn.mul (hΔc.mono hsub)).integrableOn_compact hC).mono_set hΩC
    rw [setIntegral_congr_fun hBm (g := fun y => u y * δ y -
        regularizedNewtonKernel n s⁻¹ (y - x) * familyDiv (familyGradient u) y)
      fun y hy => familyDiv_greenField hU hu hε x (hsub (hΩC hy)), integral_sub h1 h2]
    congr 1
    rw [← integral_indicator hBm]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    by_cases hy : y ∈ Ω
    · simp only [indicator_of_mem hy, g, smul_eq_mul, δ]
      rw [regularizedDirac_eq_cauchyMollifier hs, neg_sub, mul_comm]
    · simp [indicator_of_notMem hy, g]
  -- the approximate identity
  have hpeak : Tendsto (fun s : ℝ => ∫ y, (s ^ (n + 1) * cauchyMollifier (n + 1) (s • (x - y))) •
      g y) atTop (𝓝 (σ • u x)) := by
    have hg : Integrable g :=
      (((huc.mono hsub).integrableOn_compact hC).mono_set hΩC).integrable_indicator hBm
    have hgx : ContinuousAt g x :=
      (huc.continuousAt (hU.mem_nhds (hsub (hΩC hx)))).congr
        (by filter_upwards [hΩ.mem_nhds hx] with y hy; simp [g, indicator_of_mem hy])
    rw [← show g x = u x from indicator_of_mem hx _]
    exact tendsto_integral_cauchyMollifier_smul hg hgx
  -- the volume term, by dominated convergence
  have hT : Tendsto T (𝓝[>] 0)
      (𝓝 (∫ y in Ω, newtonKernel n (y - x) * familyDiv (familyGradient u) y)) := by
    obtain ⟨B, hBd⟩ := hC.exists_bound_of_continuousOn (hΔc.mono hsub)
    have hbint : IntegrableOn (fun y => newtonBound n (y - x)) Ω :=
      (integrableOn_newtonBound_sub hC x).mono_set hΩC
    refine tendsto_integral_filter_of_dominated_convergence (fun y => B * newtonBound n (y - x))
      ?_ ?_ (hbint.const_mul B) ?_
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      have hvc : Continuous fun y => regularizedNewtonKernel n ε (y - x) :=
        (contDiff_regularizedNewtonKernel_sub (ne_of_gt hε) x).continuous
      exact ((hvc.continuousOn.mul (hΔc.mono hsub)).mono hΩC).aestronglyMeasurable hBm
    · filter_upwards [Ioo_mem_nhdsGT one_pos] with ε hε
      filter_upwards [ae_restrict_mem hBm, ae_restrict_of_ae
        (compl_mem_ae_iff.2 (measure_singleton x))] with y hy hyx
      have hz : y - x ≠ 0 := sub_ne_zero.2 hyx
      have hε2 : ε ^ 2 ≤ 1 := by nlinarith [hε.1, hε.2]
      have hk := abs_regularizedNewtonKernel_le hε2 hz
      have hb := hBd y (hΩC hy)
      rw [norm_mul, Real.norm_eq_abs, mul_comm B]
      exact mul_le_mul hk hb (norm_nonneg _) ((abs_nonneg _).trans hk)
    · filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.2 (measure_singleton x))] with y hyx
      exact ((tendsto_regularizedNewtonKernel (sub_ne_zero.2 hyx)).mono_left
        nhdsWithin_le_nhds).mul_const _
  -- the two limits
  have hL : Tendsto (fun s : ℝ => Φ (greenField n u x s⁻¹)) atTop
      (𝓝 (Φ (greenField n u x 0))) := (hcont.tendsto 0).comp tendsto_inv_atTop_zero
  have hR : Tendsto (fun s : ℝ => Φ (greenField n u x s⁻¹)) atTop
      (𝓝 (σ • u x - ∫ y in Ω, newtonKernel n (y - x) * familyDiv (familyGradient u) y)) :=
    (hpeak.sub (hT.comp tendsto_inv_atTop_nhdsGT_zero)).congr'
      ((eventually_gt_atTop 0).mono fun s hs => (heq s hs).symm)
  exact tendsto_nhds_unique hL hR

end CliffordAnalysis

namespace ClassicalAnalysis.PiecewiseSmoothDomain

open CliffordAnalysis

variable {n : ℕ} (D : PiecewiseSmoothDomain n)

/-- **Green's representation formula on a piecewise-smooth domain**:
`∫_{∂Ω} ι_{u∇Γ(·−x) − Γ(·−x)∇u} dx = σ(Sⁿ) u(x) − ∫_Ω Γ(y − x) Δu(y) dy` for `u` of class `C²`
near `Ω̄`, `Γ` the Newtonian kernel, `x` interior to `Ω̄` and off the faces of the outer
boundary. -/
theorem greenRepresentation {u : EuclideanPoint (n + 1) → ℝ} {U : Set (EuclideanPoint (n + 1))}
    (hU : IsOpen U) (hK : D.carrier ⊆ U) (hu : ContDiffOn ℝ 2 u U) {x : EuclideanPoint (n + 1)}
    (hx : x ∈ interior D.carrier) (hxb : ∀ τ ∈ D.boundary.support, x ∉ τ.1 '' cubeSet n) :
    cubeChainIntegral D.boundary (fluxForm (greenField n u x 0)) =
      (sphereMeasure (n + 1)).real univ * u x -
        ∫ y in D.carrier, newtonKernel n (y - x) * familyDiv (familyGradient u) y := by
  have hae := D.interior_ae_eq_carrier
  rw [← setIntegral_congr_set hae]
  refine greenRepresentation_of_stokes isOpen_interior D.isCompact_carrier interior_subset hU hK hx
    hu (fun V => cubeChainIntegral D.boundary (fluxForm V)) (fun V hV => ?_) ?_
  · rw [setIntegral_congr_set hae]
    exact (D.setIntegral_familyDiv hU hK hV).symm
  · exact D.continuous_cubeChainIntegral_fluxForm fun τ hτ j =>
      continuousOn_greenField hU hu ((D.boundary_subset τ hτ).trans hK) (hxb τ hτ) j

/-- **The representation of a harmonic function on a piecewise-smooth domain**:
`u(x) = σ(Sⁿ)⁻¹ ∫_{∂Ω} ι_{u∇Γ(·−x) − Γ(·−x)∇u} dx` for `u` harmonic of class `C²` near `Ω̄`, `x`
interior and off the outer faces. -/
theorem greenRepresentation_of_harmonic {u : EuclideanPoint (n + 1) → ℝ}
    {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U) (hK : D.carrier ⊆ U)
    (hu : ContDiffOn ℝ 2 u U) (hΔ : EqOn (familyDiv (familyGradient u)) 0 U)
    {x : EuclideanPoint (n + 1)} (hx : x ∈ interior D.carrier)
    (hxb : ∀ τ ∈ D.boundary.support, x ∉ τ.1 '' cubeSet n) :
    u x = ((sphereMeasure (n + 1)).real univ)⁻¹ *
      cubeChainIntegral D.boundary (fluxForm (greenField n u x 0)) := by
  have hσ : 0 < (sphereMeasure (n + 1)).real univ := sphereMeasure_real_univ_pos (Nat.succ_pos n)
  rw [D.greenRepresentation hU hK hu hx hxb, setIntegral_congr_fun D.measurableSet_carrier
    (g := fun _ => 0) fun y hy => by simp [hΔ (hK hy)], integral_zero, sub_zero,
    inv_mul_cancel_left₀ hσ.ne']

end ClassicalAnalysis.PiecewiseSmoothDomain
