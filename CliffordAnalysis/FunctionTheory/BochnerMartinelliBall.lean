/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.CK.CKBochnerMartinelliFormula

/-!
# The Martinelli–Bochner formula on balls of `ℂⁿ`

[BDeSLES12, (2)]. On `ℝ^{2n} ≅ ℂⁿ`, with the real coordinates `(x₁, …, xₙ, y₁, …, yₙ)` and
`zⱼ = xⱼ + i yⱼ` (`complexCoord`), a function `f` holomorphic near the closed ball `B̄(c, R)` is
reproduced inside the ball by the Martinelli–Bochner kernel:

`f(z) = ∫_{|ξ − c| = R} f(ξ) U(ξ, z)`, `U(ξ, z) = (1/a_{2n}) ∑ⱼ (ξⱼᶜ − zⱼᶜ) νⱼ/|ξ − z|^{2n} dS(ξ)`,

`a_{2n}` the area of `S^{2n−1}`, `νⱼ = ν_{xⱼ} + i ν_{yⱼ}` the complex coordinates of the outer unit
normal and `dS` the surface measure (`integral_sphere_bochnerMartinelli`).  This is the density of the
form `(n − 1)!/(2πi)ⁿ ∑ⱼ (−1)^{j−1} (ξⱼᶜ − zⱼᶜ)/|ξ − z|^{2n} dξ₁ᶜ ∧ ⋯ [j] ⋯ ∧ dξₙᶜ ∧ dξ₁ ∧ ⋯ ∧ dξₙ`
on the sphere, `ℝ^{2n}` oriented by `(x₁, …, xₙ, y₁, …, yₙ)`.

The proof: the field `F(ξ) = f(ξ) K(ξ − z)`, `K(u)(v) = (1/a_{2n}) ∑ⱼ uⱼᶜ vⱼ/|u|^{2n}`
(`bmField`), is divergence free off `z` (`ballDiv_bmField`): `div F = ∑ⱼ (∂_{xⱼ} + i∂_{yⱼ})(f Kⱼ)`,
the derivatives of `f` cancel by the Cauchy–Riemann equations, and those of the kernel by
`∑ⱼ uⱼᶜ uⱼ = |u|²`.  The divergence theorem on the ball with a hole about `z`
(`integral_ball_sdiff_ball_ballDiv`) makes the flux through `|ξ − c| = R` that through every small
sphere `|ξ − z| = ε`, which is the mean `a_{2n}⁻¹ ∫ f(z + εω) dσ(ω)` (`sphereFlux_bmField`), with limit
`f(z)`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology Metric Complex
open scoped ContDiff

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin (n + n))

/-! ## The complex coordinates of `ℝ^{2n}` -/

variable (n) in
/-- **`ℝ^{2n} ≅ ℂⁿ`**: `zⱼ = xⱼ + i yⱼ`, `xⱼ` the `j`-th and `yⱼ` the `(n + j)`-th coordinate. -/
def complexCoord : EuclideanSpace ℝ (Fin (n + n)) →L[ℝ] (Fin n → ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w j => (w (Fin.castAdd n j) : ℂ) + (w (Fin.natAdd n j) : ℂ) * I
      map_add' := fun v w => by funext j; simp only [PiLp.add_apply, ofReal_add, Pi.add_apply]; ring
      map_smul' := fun r w => by
        funext j; simp only [PiLp.smul_apply, smul_eq_mul, ofReal_mul, RingHom.id_apply,
          Pi.smul_apply, real_smul]; ring }

theorem complexCoord_apply (w : 𝔼) (j : Fin n) :
    complexCoord n w j = (w (Fin.castAdd n j) : ℂ) + (w (Fin.natAdd n j) : ℂ) * I := rfl

theorem complexCoord_single_castAdd (k : Fin n) :
    complexCoord n (EuclideanSpace.single (Fin.castAdd n k) 1) = Pi.single k 1 := by
  funext j
  have h1 : ¬ (j : ℕ) + n = k := by omega
  have hn : n ≠ 0 := (Fin.pos j).ne'
  by_cases h : j = k
  · subst h; simp [complexCoord_apply, Fin.ext_iff, hn]
  · have h2 : ¬ (j : ℕ) = k := fun h' => h (Fin.ext h')
    simp [complexCoord_apply, Fin.ext_iff, h1, h2, h]

theorem complexCoord_single_natAdd (k : Fin n) :
    complexCoord n (EuclideanSpace.single (Fin.natAdd n k) 1) = I • Pi.single k 1 := by
  funext j
  have h1 : ¬ (j : ℕ) = k + n := by omega
  have hn : n ≠ 0 := (Fin.pos j).ne'
  by_cases h : j = k
  · subst h; simp [complexCoord_apply, Fin.ext_iff, hn]
  · have h2 : ¬ (j : ℕ) = k := fun h' => h (Fin.ext h')
    simp [complexCoord_apply, Fin.ext_iff, h1, h2, h]

theorem complexCoord_single_addNat (k : Fin n) :
    complexCoord n (EuclideanSpace.single (k.addNat n) 1) = I • Pi.single k 1 := by
  rw [← Fin.natAdd_eq_addNat, complexCoord_single_natAdd]

/-- `∑ⱼ |zⱼ|² = |w|²`. -/
theorem sum_conj_mul_complexCoord (w : 𝔼) :
    ∑ j, (starRingEnd ℂ) (complexCoord n w j) * complexCoord n w j = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_add]
  push_cast
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm, mul_conj, complexCoord_apply, normSq_add_mul_I, Real.norm_eq_abs,
    Real.norm_eq_abs, ← ofReal_pow, ← ofReal_pow, sq_abs, sq_abs]
  push_cast; ring

/-! ## The kernel and the field -/

variable (n) in
/-- The scalar factor `(a_{2n} |u|^{2n})⁻¹` of the kernel. -/
def bmScalar (u : 𝔼) : ℝ := (sphereArea (n + n) * (‖u‖ ^ 2) ^ n)⁻¹

variable (n) in
/-- **The Martinelli–Bochner kernel** `K(u)(v) = (1/a_{2n}) ∑ⱼ uⱼᶜ vⱼ/|u|^{2n}`, as a real linear map
of `v`. -/
def bmKernel (u : 𝔼) : 𝔼 →L[ℝ] ℂ :=
  (bmScalar n u : ℂ) • ∑ j, (starRingEnd ℂ) (complexCoord n u j) •
    ((ContinuousLinearMap.proj j).comp (complexCoord n))

theorem bmKernel_apply (u v : 𝔼) :
    bmKernel n u v = (bmScalar n u : ℂ) *
      ∑ j, (starRingEnd ℂ) (complexCoord n u j) * complexCoord n v j := by
  simp [bmKernel]

/-- The field `F(ξ) = f(ξ) K(ξ − z)`. -/
def bmField (g : (Fin n → ℂ) → ℂ) (z : 𝔼) (w : 𝔼) : 𝔼 →L[ℝ] ℂ :=
  g (complexCoord n w) • bmKernel n (w - z)

/-! ## Smoothness -/

theorem contDiffOn_bmScalar_sub (z : 𝔼) : ContDiffOn ℝ 1 (fun w => bmScalar n (w - z)) {z}ᶜ := by
  refine ContDiffOn.inv ?_ fun w hw => ?_
  · exact (contDiff_const.mul (((contDiff_id.sub contDiff_const).norm_sq ℝ).pow n)).contDiffOn
  · have : 0 < ‖w - z‖ := norm_pos_iff.2 (sub_ne_zero.2 hw)
    have ha : 0 < sphereArea (n + n) := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · exact (hw (by ext i; exact i.elim0)).elim
      · exact sphereMeasure_real_univ_pos (by omega)
    positivity

/-! ## The derivatives -/

/-- `∂ᵥ (a_{2n}|u|^{2n})⁻¹ = −2n (a_{2n}|u|^{2n})⁻¹ ⟨u, v⟩/|u|²`, `u = w − z ≠ 0`. -/
theorem hasFDerivAt_bmScalar_sub (hn : 0 < n) {z w : 𝔼} (hw : w ≠ z) :
    HasFDerivAt (fun w => bmScalar n (w - z))
      ((-(2 * n) * bmScalar n (w - z) / ‖w - z‖ ^ 2) • innerSL ℝ (w - z)) w := by
  have hu : 0 < ‖w - z‖ := norm_pos_iff.2 (sub_ne_zero.2 hw)
  have ha := (sphereMeasure_real_univ_pos (n := n + n) (by omega) : 0 < sphereArea (n + n))
  have hρ : HasFDerivAt (fun w => ‖w - z‖ ^ 2) (2 • (innerSL ℝ (w - z)).comp
      (ContinuousLinearMap.id ℝ 𝔼)) w := ((hasFDerivAt_id w).sub_const z).norm_sq
  have hne : sphereArea (n + n) * (‖w - z‖ ^ 2) ^ n ≠ 0 := by positivity
  have h := (hasFDerivAt_inv hne).comp w ((hρ.pow n).const_mul (sphereArea (n + n)))
  refine h.congr_fderiv ?_
  ext v
  simp only [bmScalar, FunLike.coe_smul, ContinuousLinearMap.coe_comp, Function.comp_apply,
    Pi.smul_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul, Pi.mul_apply,
    ContinuousLinearMap.toSpanSingleton_apply]
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  field_simp
  simp only [Pi.natCast_apply, Nat.cast_ofNat, ContinuousLinearMap.id_apply]
  ring

theorem bmField_apply_castAdd (g : (Fin n → ℂ) → ℂ) (z w : 𝔼) (k : Fin n) :
    bmField g z w (EuclideanSpace.single (Fin.castAdd n k) 1) =
      g (complexCoord n w) * ((bmScalar n (w - z) : ℂ) * (starRingEnd ℂ) (complexCoord n (w - z) k)) := by
  simp [bmField, bmKernel_apply, complexCoord_single_castAdd, Pi.single_apply]

theorem bmField_apply_natAdd (g : (Fin n → ℂ) → ℂ) (z w : 𝔼) (k : Fin n) :
    bmField g z w (EuclideanSpace.single (Fin.natAdd n k) 1) =
      g (complexCoord n w) * ((bmScalar n (w - z) : ℂ) * (starRingEnd ℂ) (complexCoord n (w - z) k)) *
        I := by
  simp only [bmField, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, bmKernel_apply,
    complexCoord_single_natAdd]
  simp [Pi.single_apply]
  ring

/-- The real linear map `w ↦ zₖᶜ`. -/
def conjCoordCLM (k : Fin n) : 𝔼 →L[ℝ] ℂ :=
  (conjCLE : ℂ →L[ℝ] ℂ).comp ((ContinuousLinearMap.proj k).comp (complexCoord n))

theorem conjCoordCLM_apply (k : Fin n) (w : 𝔼) :
    conjCoordCLM k w = (starRingEnd ℂ) (complexCoord n w k) := rfl

/-- The derivative of the kernel coefficient `Ψₖ(w) = (a_{2n}|w − z|^{2n})⁻¹ (wₖ − zₖ)ᶜ`. -/
theorem hasFDerivAt_bmCoeff (hn : 0 < n) {z w : 𝔼} (hw : w ≠ z) (k : Fin n) :
    HasFDerivAt (fun w => (bmScalar n (w - z) : ℂ) * conjCoordCLM k (w - z))
      ((bmScalar n (w - z) : ℂ) • (conjCoordCLM k).comp (ContinuousLinearMap.id ℝ 𝔼) +
        conjCoordCLM k (w - z) • ofRealCLM.comp
          ((-(2 * n) * bmScalar n (w - z) / ‖w - z‖ ^ 2) • innerSL ℝ (w - z))) w :=
  (ofRealCLM.hasFDerivAt.comp w (hasFDerivAt_bmScalar_sub hn hw)).mul
    ((conjCoordCLM k).hasFDerivAt.comp w ((hasFDerivAt_id w).sub_const z))

theorem fderiv_apply_clm_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {c : 𝔼 → 𝔼 →L[ℝ] V} {w : 𝔼} (hc : DifferentiableAt ℝ c w) (u v : 𝔼) :
    fderiv ℝ c w v u = fderiv ℝ (fun y => c y u) w v := by
  rw [fderiv_clm_apply hc (differentiableAt_const u)]
  simp

/-- **The Martinelli–Bochner field is divergence free** off its pole: the derivatives of `f`
cancel by the Cauchy–Riemann equations `∂_{yₖ} f = i ∂_{xₖ} f`, and those of the kernel by
`∑ₖ (∂_{xₖ} + i∂_{yₖ})(uₖᶜ/|u|^{2n}) = 2n/|u|^{2n} − 2n ∑ₖ uₖᶜuₖ/|u|^{2n+2} = 0`. -/
theorem ballDiv_bmField (hn : 0 < n) {W : Set (Fin n → ℂ)} (hW : IsOpen W) {g : (Fin n → ℂ) → ℂ}
    (hg : DifferentiableOn ℂ g W) {z w : 𝔼} (hwW : complexCoord n w ∈ W) (hw : w ≠ z) :
    ballDiv (bmField g z) w = 0 := by
  have hgw : DifferentiableAt ℂ g (complexCoord n w) := hg.differentiableAt (hW.mem_nhds hwW)
  have hG : HasFDerivAt (fun w => g (complexCoord n w))
      (((fderiv ℂ g (complexCoord n w)).restrictScalars ℝ).comp (complexCoord n)) w :=
    (hgw.hasFDerivAt.restrictScalars ℝ).comp w (complexCoord n).hasFDerivAt
  have hs := (hasFDerivAt_bmScalar_sub hn hw).differentiableAt
  have hF : DifferentiableAt ℝ (bmField g z) w := by
    unfold bmField bmKernel
    refine hG.differentiableAt.smul ((ofRealCLM.differentiableAt.comp w
      ((hasFDerivAt_bmScalar_sub hn hw).differentiableAt)).smul ?_)
    refine DifferentiableAt.fun_sum fun j _ => DifferentiableAt.smul_const ?_ _
    exact ((conjCoordCLM j).differentiableAt.comp w ((differentiableAt_id).sub_const z))
  have hx : ∀ k : Fin n, fderiv ℝ (fun y => bmField g z y (EuclideanSpace.single (Fin.castAdd n k) 1)) w
      (EuclideanSpace.single (Fin.castAdd n k) 1) =
      fderiv ℂ g (complexCoord n w) (Pi.single k 1) *
          ((bmScalar n (w - z) : ℂ) * conjCoordCLM k (w - z)) +
        g (complexCoord n w) * ((bmScalar n (w - z) : ℂ) +
          conjCoordCLM k (w - z) * ((-(2 * n) * bmScalar n (w - z) / ‖w - z‖ ^ 2 *
            (w - z) (Fin.castAdd n k) : ℝ) : ℂ)) := fun k => by
    have h : HasFDerivAt (fun y => g (complexCoord n y) *
        ((bmScalar n (y - z) : ℂ) * conjCoordCLM k (y - z))) _ w :=
      hG.mul (hasFDerivAt_bmCoeff hn hw k)
    rw [show (fun y => bmField g z y (EuclideanSpace.single (Fin.castAdd n k) 1)) =
      fun y => g (complexCoord n y) * ((bmScalar n (y - z) : ℂ) * conjCoordCLM k (y - z)) from
      funext fun y => bmField_apply_castAdd g z y k, h.fderiv]
    simp [conjCoordCLM_apply, complexCoord_single_castAdd, EuclideanSpace.inner_single_right]
    ring
  have hy : ∀ k : Fin n, fderiv ℝ (fun y => bmField g z y (EuclideanSpace.single (Fin.natAdd n k) 1)) w
      (EuclideanSpace.single (Fin.natAdd n k) 1) =
      (I * fderiv ℂ g (complexCoord n w) (Pi.single k 1) *
          ((bmScalar n (w - z) : ℂ) * conjCoordCLM k (w - z)) +
        g (complexCoord n w) * (-I * (bmScalar n (w - z) : ℂ) +
          conjCoordCLM k (w - z) * ((-(2 * n) * bmScalar n (w - z) / ‖w - z‖ ^ 2 *
            (w - z) (Fin.natAdd n k) : ℝ) : ℂ))) * I := fun k => by
    have h : HasFDerivAt (fun y => g (complexCoord n y) *
        ((bmScalar n (y - z) : ℂ) * conjCoordCLM k (y - z)) * I) _ w :=
      (hG.mul (hasFDerivAt_bmCoeff hn hw k)).mul_const I
    rw [show (fun y => bmField g z y (EuclideanSpace.single (Fin.natAdd n k) 1)) =
      fun y => g (complexCoord n y) * ((bmScalar n (y - z) : ℂ) * conjCoordCLM k (y - z)) * I from
      funext fun y => bmField_apply_natAdd g z y k, h.fderiv]
    simp [conjCoordCLM_apply, complexCoord_single_addNat, EuclideanSpace.inner_single_right]
    ring
  have hu : 0 < ‖w - z‖ := norm_pos_iff.2 (sub_ne_zero.2 hw)
  have hsum := sum_conj_mul_complexCoord (w - z)
  rw [ballDiv]
  simp only [fderiv_apply_clm_apply hF, Fin.sum_univ_add, hx, hy, ← Finset.sum_add_distrib]
  have hk : ∀ k : Fin n,
      fderiv ℂ g (complexCoord n w) (Pi.single k 1) *
          ((bmScalar n (w - z) : ℂ) * conjCoordCLM k (w - z)) +
        g (complexCoord n w) * ((bmScalar n (w - z) : ℂ) +
          conjCoordCLM k (w - z) * ((-(2 * n) * bmScalar n (w - z) / ‖w - z‖ ^ 2 *
            (w - z) (Fin.castAdd n k) : ℝ) : ℂ)) +
      (I * fderiv ℂ g (complexCoord n w) (Pi.single k 1) *
          ((bmScalar n (w - z) : ℂ) * conjCoordCLM k (w - z)) +
        g (complexCoord n w) * (-I * (bmScalar n (w - z) : ℂ) +
          conjCoordCLM k (w - z) * ((-(2 * n) * bmScalar n (w - z) / ‖w - z‖ ^ 2 *
            (w - z) (Fin.natAdd n k) : ℝ) : ℂ))) * I =
      g (complexCoord n w) * (2 * (bmScalar n (w - z) : ℂ) -
        ((2 * n * bmScalar n (w - z) / ‖w - z‖ ^ 2 : ℝ) : ℂ) *
          ((starRingEnd ℂ) (complexCoord n (w - z) k) * complexCoord n (w - z) k)) := fun k => by
    rw [conjCoordCLM_apply, complexCoord_apply (w - z) k]
    push_cast
    ring_nf
    rw [I_sq]
    ring
  rw [Finset.sum_congr rfl fun k _ => hk k, ← Finset.mul_sum, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, hsum]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hu2 : (‖w - z‖ : ℂ) ≠ 0 := by exact_mod_cast hu.ne'
  push_cast
  field_simp
  ring

theorem contDiffOn_bmField {W : Set (Fin n → ℂ)} (hW : IsOpen W) {g : (Fin n → ℂ) → ℂ}
    (hg : AnalyticOnNhd ℂ g W) (z : 𝔼) :
    ContDiffOn ℝ 1 (bmField g z) ((complexCoord n) ⁻¹' W \ {z}) := by
  have hG : ContDiffOn ℝ 1 (fun w => g (complexCoord n w)) ((complexCoord n) ⁻¹' W) :=
    ((hg.contDiffOn (n := 1) hW.uniqueDiffOn).restrict_scalars ℝ).comp (complexCoord n).contDiff.contDiffOn
      fun w hw => hw
  have hs : ContDiffOn ℝ 1 (fun w => (bmScalar n (w - z) : ℂ)) {z}ᶜ :=
    ofRealCLM.contDiff.comp_contDiffOn (contDiffOn_bmScalar_sub z)
  have hK : ContDiff ℝ 1 (fun w => ∑ j, (starRingEnd ℂ) (complexCoord n (w - z) j) •
      ((ContinuousLinearMap.proj j).comp (complexCoord n) : 𝔼 →L[ℝ] ℂ)) :=
    ContDiff.sum fun j _ => ((conjCoordCLM j).contDiff.comp
      (contDiff_id.sub contDiff_const)).smul contDiff_const
  exact (hG.mono sdiff_subset).smul ((hs.mono fun _ hw => (show _ ∧ _ from hw).2).smul hK.contDiffOn)

/-- **The flux through a small sphere about the pole** is the mean of `f` there:
`ε^{2n−1} ∫ F(z + εu)(u) dσ(u) = a_{2n}⁻¹ ∫ f(z + εu) dσ(u)`. -/
theorem sphereFlux_bmField (hn : 0 < n) (g : (Fin n → ℂ) → ℂ) (z : 𝔼) {ε : ℝ} (hε : 0 < ε) :
    sphereFlux (fun y => bmField g z (z + y)) ε =
      (sphereArea (n + n))⁻¹ • ∫ u, g (complexCoord n (z + ε • (u : 𝔼))) ∂sphereMeasure (n + n) := by
  rw [sphereFlux, ← integral_smul]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  have hu : ‖(u : 𝔼)‖ = 1 := norm_coe_unitSphere u
  have hsum := sum_conj_mul_complexCoord (u : 𝔼)
  simp only [bmField, add_sub_cancel_left, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    bmKernel_apply, map_smul, real_smul, map_mul, conj_ofReal]
  simp only [Finset.mul_sum] at hsum ⊢
  simp only [mul_assoc, ← Finset.mul_sum, hsum, hu, bmScalar, norm_smul, Real.norm_of_nonneg hε.le]
  have ha := (sphereMeasure_real_univ_pos (n := n + n) (by omega)).ne'
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [show k + 1 + (k + 1) - 1 = 2 * k + 1 by omega]
  have hε' : (ε : ℂ) ≠ 0 := by exact_mod_cast hε.ne'
  push_cast
  field_simp
  ring

/-! ## The formula -/

/-- **The Martinelli–Bochner formula on a ball**, in flux form: for `f` holomorphic near the closed
ball `B̄(c, R)` and `z` inside, the flux of `F(ξ) = f(ξ) K(ξ − z)` through the sphere is `f(z)`. -/
theorem sphereFlux_bmField_eq (hn : 0 < n) {W : Set (Fin n → ℂ)} (hW : IsOpen W)
    {g : (Fin n → ℂ) → ℂ} (hg : AnalyticOnNhd ℂ g W) {c z : 𝔼} {R : ℝ} (hz : z ∈ ball c R)
    (hsub : closedBall c R ⊆ (complexCoord n) ⁻¹' W) :
    sphereFlux (fun y => bmField g z (c + y)) R = g (complexCoord n z) := by
  set U := (complexCoord n) ⁻¹' W
  have hU : IsOpen U := hW.preimage (complexCoord n).continuous
  have hR : 0 < R := pos_of_mem_ball hz
  have hF := contDiffOn_bmField hW hg z
  set δ := (R - dist z c) / 2
  have hz' := mem_ball.1 hz
  have hδ : 0 < δ := by simp only [δ]; linarith
  have hδball : closedBall z δ ⊆ ball c R := fun w hw => by
    rw [mem_closedBall] at hw
    rw [mem_ball]
    calc dist w c ≤ dist w z + dist z c := dist_triangle _ _ _
      _ < R := by simp only [δ] at hw; linarith
  set ε : ℕ → ℝ := fun k => δ / ((k + 2 : ℕ) : ℝ)
  have hε : ∀ k, 0 < ε k := fun k => by positivity
  have hεδ : ∀ k, ε k ≤ δ := fun k =>
    div_le_self hδ.le (by exact_mod_cast (by omega : 1 ≤ k + 2))
  have hεball : ∀ k, closedBall z (ε k) ⊆ ball c R := fun k =>
    (closedBall_subset_closedBall (hεδ k)).trans hδball
  have hεlim : Tendsto ε atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat δ).comp (tendsto_add_atTop_nat 2)
  -- the flux is the same through every small sphere
  have hk : ∀ k, sphereFlux (fun y => bmField g z (c + y)) R =
      (sphereArea (n + n))⁻¹ • ∫ u, g (complexCoord n (z + ε k • (u : 𝔼))) ∂sphereMeasure (n + n) := by
    intro k
    have hann := integral_ball_sdiff_ball_ballDiv (by omega) hU hF hR (hε k) hsub (hεball k)
    rw [setIntegral_congr_fun (measurableSet_ball.diff measurableSet_ball) (g := fun _ => 0)
      fun w hw => ballDiv_bmField hn hW hg.differentiableOn
        (hsub (ball_subset_closedBall hw.1))
        fun h => hw.2 (h ▸ mem_ball_self (hε k)), integral_zero, sphereFlux_bmField hn g z (hε k)]
      at hann
    exact (sub_eq_zero.1 hann.symm)
  -- the mean over the small sphere tends to `f(z)`
  have hK : IsCompact (closedBall z δ) := isCompact_closedBall z δ
  have hKU : closedBall z δ ⊆ U := fun w hw => hsub (ball_subset_closedBall (hδball hw))
  have hGc : ContinuousOn (fun w => g (complexCoord n w)) U :=
    hg.continuousOn.comp (complexCoord n).continuous.continuousOn fun w hw => hw
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hGc.mono hKU)
  have hmem : ∀ k (u : unitSphere (n + n)), z + ε k • (u : 𝔼) ∈ closedBall z δ := fun k u => by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (hε k).le, norm_coe_unitSphere, mul_one]
    exact hεδ k
  have hzU : z ∈ U := hsub (ball_subset_closedBall hz)
  have hgz : ContinuousAt (fun w => g (complexCoord n w)) z := hGc.continuousAt (hU.mem_nhds hzU)
  have hmeas : ∀ k, AEStronglyMeasurable
      (fun u : unitSphere (n + n) => g (complexCoord n (z + ε k • (u : 𝔼))))
      (sphereMeasure (n + n)) := fun k =>
    ((hGc.mono hKU).comp_continuous (continuous_const.add
      (continuous_subtype_val.const_smul (ε k))) (hmem k)).aestronglyMeasurable
  have hpt : ∀ u : unitSphere (n + n),
      Tendsto (fun k => g (complexCoord n (z + ε k • (u : 𝔼)))) atTop
        (𝓝 (g (complexCoord n z))) := fun u => by
    have ht : Tendsto (fun k => z + ε k • (u : 𝔼)) atTop (𝓝 z) := by
      simpa using tendsto_const_nhds.add (hεlim.smul_const (u : 𝔼))
    exact hgz.tendsto.comp ht
  have hdct := tendsto_integral_of_dominated_convergence (μ := sphereMeasure (n + n))
    (fun _ => M) hmeas (integrable_const _) (fun k => ae_of_all _ fun u => hM _ (hmem k u))
    (ae_of_all _ hpt)
  have h' := hdct.const_smul (sphereArea (n + n))⁻¹
  have ha := (sphereMeasure_real_univ_pos (n := n + n) (by omega)).ne'
  rw [integral_const, smul_smul, show (sphereMeasure (n + n)).real univ = sphereArea (n + n) from rfl,
    inv_mul_cancel₀ ha, one_smul] at h'
  exact tendsto_nhds_unique (tendsto_const_nhds.congr hk) h'

/-- **The Martinelli–Bochner formula on a ball** [BDeSLES12, (2)]: for `f` holomorphic near the
closed ball `B̄(c, R)` of `ℝ^{2n} ≅ ℂⁿ` and `z` inside,
`f(z) = ∫_{|ξ − c| = R} f(ξ) (1/a_{2n}) ∑ⱼ (ξⱼᶜ − zⱼᶜ) νⱼ/|ξ − z|^{2n} dS(ξ)`, the surface integral
written `R^{2n−1} ∫_{S^{2n−1}} ⋯ dσ(ν)` with `ξ = c + Rν`. -/
theorem integral_sphere_bochnerMartinelli (hn : 0 < n) {W : Set (Fin n → ℂ)} (hW : IsOpen W)
    {g : (Fin n → ℂ) → ℂ} (hg : AnalyticOnNhd ℂ g W) {c z : 𝔼} {R : ℝ} (hz : z ∈ ball c R)
    (hsub : closedBall c R ⊆ (complexCoord n) ⁻¹' W) :
    ∫ ν, R ^ (n + n - 1) • (g (complexCoord n (c + R • (ν : 𝔼))) *
      ((sphereArea (n + n))⁻¹ * ∑ j, (starRingEnd ℂ) (complexCoord n (c + R • (ν : 𝔼)) j -
        complexCoord n z j) * complexCoord n (ν : 𝔼) j / ‖c + R • (ν : 𝔼) - z‖ ^ (2 * n)))
      ∂sphereMeasure (n + n) = g (complexCoord n z) := by
  rw [← sphereFlux_bmField_eq hn hW hg hz hsub, sphereFlux]
  refine integral_congr_ae (Eventually.of_forall fun ν => ?_)
  simp only [bmField, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, bmKernel_apply, bmScalar,
    map_sub, Pi.sub_apply, Finset.mul_sum, ← pow_mul]
  push_cast
  refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
  rw [mul_inv, div_eq_mul_inv]
  ring

end CliffordAnalysis
