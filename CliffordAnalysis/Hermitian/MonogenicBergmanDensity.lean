/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hermitian.MonogenicBergman

/-!
# The `g^ν_μ` are dense in the `h`-monogenic Bergman space; Theorem 2

[BDeSL15, §4, Theorem 2]: for `G = ∑_ν u_ν 𝔣†_ν I` in `𝓐²(B_{2n}; S^r_n)`,

* the coefficients `u_ν` are harmonic (`harmonicOnNhd_of_dirac_system`), so each is the `L²(B)` limit
  of its expansion `∑ₖ Q_{ν,k}` in homogeneous harmonics, `Q_{ν,k}(x) = D^k u_ν(0)(x, …, x)/k!`
  (`tendsto_setIntegral_ball_sub_sum_sq`, `eval_eq_iteratedFDeriv_of_hasSum`);
* **the homogeneous parts `∑_ν Q_{ν,k} 𝔣†_ν I` are `h`-monogenic** (`spinTaylor_mem`): `∂` of the
  part of degree `k + 1` is `∑_ν ∑ₐ D^{k+1}u_ν(0)(x, …, x, eₐ) eₐ 𝔣†_ν I/k! = 0`
  (`sum_iteratedFDeriv_snoc_eq_zero`), and `∂ = 2(∂_z† − ∂_z)` splits by the spinor degree; their
  bihomogeneous parts are in `M^{n,r}_{a,b}`, spanned by the `g^ν_μ` (Proposition 7);
* `mem_closure_span_gSpinBall` — **the `g^ν_μ` span a dense subspace**;
* `hasSum_gSpinBall` — **Theorem 2**: `G = ∑_{μ,ν} t^{r,ν}_μ[G] g^ν_μ` with
  `t^{r,ν}_μ[G] = ⟨G, g^ν_μ⟩/‖g^ν_μ‖²`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory MvPolynomial TensorProduct Set Filter Topology Metric

open scoped ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis

/-! ## Polynomials vanishing on the ball -/

section Vanish

variable {A : Type*} [Ring A] [Algebra ℂ A] {ι : Type*} [Fintype ι] (b : Module.Basis ι ℂ A)
  {n : ℕ}

/-- An `A`-valued polynomial whose values vanish on the unit ball is zero. -/
theorem eq_zero_of_hPolyFn_ball {P : HPoly A n}
    (h : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin (n + n))) 1,
      hPolyFn b P (euclideanSpaceEquiv (n + n) x) = 0) : P = 0 := by
  rw [← sum_polyCoord_tmul b P]
  refine Finset.sum_eq_zero fun i _ => ?_
  suffices polyCoord b i P = 0 by rw [this, zero_tmul]
  apply hzReal_injective
  rw [map_zero]
  refine eq_zero_of_eval_ofReal_eq_zero (δ := 1 / ((n + n : ℕ) + 1)) (by positivity) fun y hy => ?_
  rw [eval_hzReal, ← coord_hPolyFn b P y i]
  have hy' : (euclideanSpaceEquiv (n + n)).symm y ∈ ball (0 : EuclideanSpace ℝ (Fin (n + n))) 1 := by
    rw [mem_ball_zero_iff, EuclideanSpace.norm_eq, Real.sqrt_lt' one_pos, one_pow]
    calc ∑ i, ‖((euclideanSpaceEquiv (n + n)).symm y) i‖ ^ 2
        ≤ ∑ _i : Fin (n + n), (1 / ((n + n : ℕ) + 1 : ℝ)) ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          have he : ((euclideanSpaceEquiv (n + n)).symm y) i = y i := rfl
          rw [he, Real.norm_eq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hy i).le 2
      _ < 1 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_pow, one_pow,
            mul_one_div, div_lt_one (by positivity)]
          have : ((n + n : ℕ) : ℝ) < ((n + n : ℕ) + 1) ^ 2 := by nlinarith
          exact this
  have := h _ hy'
  rw [ContinuousLinearEquiv.apply_symm_apply] at this
  rw [this, map_zero]

/-- Polynomials of distinct bidegrees summing to zero vanish. -/
theorem eq_zero_of_sum_mem_hPolyHom {κ : Type*} {s : Finset κ} {X : κ → HPoly A n}
    {deg : κ → ℤ × ℤ} (hinj : Set.InjOn deg s) (hX : ∀ a ∈ s, X a ∈ hPolyHom A n (deg a).1 (deg a).2)
    (h : ∑ a ∈ s, X a = 0) : ∀ a ∈ s, X a = 0 := by
  classical
  intro a ha
  have hind := (iSupIndep_hPolyHom_int (A := A) (n := n)).disjoint_biSup
    (y := (s.erase a).image deg) (x := deg a) (by
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_erase, not_exists,
        not_and]
      exact fun b ⟨hb, hbs⟩ he => hb (hinj (Finset.mem_coe.2 hbs) (Finset.mem_coe.2 ha) he))
  have h1 : X a = -∑ b ∈ s.erase a, X b := by
    rw [eq_neg_iff_add_eq_zero, Finset.add_sum_erase s X ha, h]
  have h2 : -∑ b ∈ s.erase a, X b ∈ ⨆ j ∈ ((s.erase a).image deg : Set (ℤ × ℤ)),
      hPolyHom A n j.1 j.2 := by
    refine neg_mem (Submodule.sum_mem _ fun b hb => ?_)
    exact (le_biSup (fun j : ℤ × ℤ => hPolyHom A n j.1 j.2)
      (Finset.mem_coe.2 (Finset.mem_image_of_mem deg hb))) (hX b (Finset.mem_of_mem_erase hb))
  exact (Submodule.disjoint_def.1 hind) _ (hX a ha) (h1 ▸ h2)

end Vanish

/-! ## The homogeneous parts are `h`-monogenic -/

section Model

variable {k r : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin (k + 1 + (k + 1)))

local notation "𝐞" a => EuclideanSpace.single a (1 : ℝ)

theorem spNu_spin_mem (ν : SGTP k r 0 0) :
    (spinGens k).spinElt * spNu (spinGens k) (spinI k) ν = (r : ℂ) • spNu (spinGens k) (spinI k) ν ∧
      spNu (spinGens k) (spinI k) ν * spinI k = spNu (spinGens k) (spinI k) ν := by
  have h1 := (spB_spin_mem ν).2.1
  have h2 := (spB_mem spinVacuum_hermIdem ν).2
  rw [spB_zero_zero, spinEuler_tmul, ← tmul_smul] at h1
  rw [spB_zero_zero, LinearMap.lTensor_tmul] at h2
  exact ⟨by simpa [hConst_one_tmul] using congrArg (hConst _ (k + 1)) h1,
    by simpa [hConst_one_tmul] using congrArg (hConst _ (k + 1)) h2⟩

/-- **The `h`-Dirac system on a sum `∑_ν Q_ν 𝔣†_ν I` of Taylor terms**: if
`Q_ν(x) = D^j u_ν(0)(x, …, x)/j!` on the ball for analytic `u_ν` with `∂ ∑_ν u_ν 𝔣†_ν I = 0` near
`0`, then `∂ ∑_ν Q_ν 𝔣†_ν I = 0`. -/
theorem dirac_sum_spNu_eq_zero {u : SGTP k r 0 0 → 𝔼 → ℂ} (hu : ∀ ν, ContDiffAt ℝ ω (u ν) 0)
    (hD : ∀ᶠ y in 𝓝 (0 : 𝔼), ∑ ν, ∑ a, fderiv ℝ (u ν) y (𝐞 a) •
      ((spinGens k).G a * spNu (spinGens k) (spinI k) ν) = 0)
    {j : ℕ} {Q : SGTP k r 0 0 → HZPoly (k + 1)}
    (hQ : ∀ ν, ∀ x ∈ ball (0 : 𝔼) 1,
      hzBallFn (Q ν) x = ((j.factorial : ℂ))⁻¹ * iteratedFDeriv ℝ j (u ν) 0 (fun _ => x)) :
    (hPolyDW (spinGens k)).dirac (∑ ν, Q ν ⊗ₜ spNu (spinGens k) (spinI k) ν) = 0 := by
  refine eq_zero_of_hPolyFn_ball (spinBasis k) fun x hx => ?_
  rw [hPolyFn_dirac_sum]
  have hfd : ∀ ν a, hzFn (hPolyD a (Q ν)) (euclideanSpaceEquiv _ x) =
      fderiv ℝ (fun y => ((j.factorial : ℂ))⁻¹ * iteratedFDeriv ℝ j (u ν) 0 (fun _ => y)) x (𝐞 a) := by
    intro ν a
    rw [← hzBallFn, ← fderiv_hzBallFn]
    congr 1
    refine Filter.EventuallyEq.fderiv_eq ?_
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy using hQ ν y hy
  simp only [hfd]
  cases j with
  | zero => simp [iteratedFDeriv_zero_apply]
  | succ i =>
    have hdiag : ∀ ν a, fderiv ℝ (fun y => ((i + 1).factorial : ℂ)⁻¹ *
        iteratedFDeriv ℝ (i + 1) (u ν) 0 (fun _ => y)) x (𝐞 a) =
        ((i.factorial : ℂ))⁻¹ * iteratedFDeriv ℝ (i + 1) (u ν) 0 (Fin.snoc (fun _ => x) (𝐞 a)) := by
      intro ν a
      set A := iteratedFDeriv ℝ (i + 1) (u ν) 0
      have hA : ∀ (v : Fin (i + 1) → 𝔼) (σ : Equiv.Perm (Fin (i + 1))), A (v ∘ σ) = A v :=
        fun v σ => (hu ν).iteratedFDeriv_comp_perm v σ
      have hdA : DifferentiableAt ℝ (fun y : 𝔼 => A (fun _ => y)) x :=
        (((A.contDiff (n := 1)).comp (contDiff_pi.2 fun _ => contDiff_id)).differentiable
          one_ne_zero) x
      rw [fderiv_const_mul hdA, smul_apply, hasFDerivAt_diagonal_of_symm A hA,
        smul_eq_mul]
      have hu : Function.update (fun _ : Fin (i + 1) => x) (Fin.last i) (𝐞 a) =
          Fin.snoc (fun _ => x) (𝐞 a) := by
        funext l
        induction l using Fin.lastCases with
        | last => simp
        | cast l => simp
      rw [hu, nsmul_eq_mul, Nat.factorial_succ]
      push_cast
      field_simp
    simp only [hdiag, mul_smul, ← Finset.smul_sum]
    rw [sum_iteratedFDeriv_snoc_eq_zero hu hD i (fun _ => x), smul_zero]

/-- **An `S^r`-valued `h`-monogenic polynomial `∑_ν Q_ν 𝔣†_ν I`, `Q_ν` homogeneous of degree `j`, has
its class in the span of the `g^ν_μ`**: its bihomogeneous parts lie in `M^{n,r}_{a,j−a}`. -/
theorem spinBallL2_mem_span_of_dirac {j : ℕ} {Q : SGTP k r 0 0 → HZPoly (k + 1)}
    (hQ : ∀ ν, (Q ν).IsHomogeneous j)
    (hD : (hPolyDW (spinGens k)).dirac (∑ ν, Q ν ⊗ₜ spNu (spinGens k) (spinI k) ν) = 0) :
    spinBallL2 k r (∑ ν, Q ν ⊗ₜ spNu (spinGens k) (spinI k) ν) ∈
      Submodule.span ℂ (Set.range (gSpinBall k r)) := by
  classical
  set S : HPoly (ℂ ⊗[ℝ] EuclideanCliffordAlgebra (k + 1 + (k + 1))) (k + 1) :=
    ∑ ν, Q ν ⊗ₜ[ℂ] spNu (spinGens k) (spinI k) ν with hSdef
  -- spinor degree and values
  have hβ : (hPolyDW (spinGens k)).spinEuler S = (r : ℂ) • S := by
    simp only [hSdef, map_sum, spinEuler_tmul, (spNu_spin_mem _).1, tmul_smul, Finset.smul_sum]
  have hρ : (LinearMap.mulRight ℂ (spinI k)).lTensor _ S = S := by
    simp only [hSdef, map_sum, LinearMap.lTensor_tmul, LinearMap.mulRight_apply,
      (spNu_spin_mem _).2]
  -- `∂ = 2(∂_z† − ∂_z)` splits by the spinor degree
  have hDD : (hPolyDW (spinGens k)).hDirac S = 0 ∧ (hPolyDW (spinGens k)).hDiracDagger S = 0 := by
    rw [(hPolyDW (spinGens k)).dirac_eq, LinearMap.smul_apply, smul_eq_zero, LinearMap.sub_apply,
      sub_eq_zero] at hD
    have hX := (hPolyDW (spinGens k)).spinEuler_hDirac_apply_of_eigen hβ
    have hY := (hPolyDW (spinGens k)).spinEuler_hDiracDagger_apply_of_eigen hβ
    rcases hD with h2 | hXY
    · norm_num at h2
    rw [hXY] at hY
    have h0 : (2 : ℂ) • (hPolyDW (spinGens k)).hDirac S = 0 := by
      have := hX.symm.trans hY
      rw [← sub_eq_zero, ← sub_smul] at this
      ring_nf at this ⊢
      simpa using this
    have h0' : (hPolyDW (spinGens k)).hDirac S = 0 := (smul_eq_zero.1 h0).resolve_left two_ne_zero
    exact ⟨h0', hXY.trans h0'⟩
  -- the bihomogeneous parts
  set T : ℕ → HPoly _ (k + 1) := fun a => hzPolyOp _ (hzBihomProj (k + 1) a (j - a)) S with hTdef
  have hST : S = ∑ a ∈ Finset.range (j + 1), T a := by
    simp only [hTdef, hSdef, map_sum, hzPolyOp_tmul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [← sum_tmul, sum_hzBihomProj (hQ ν)]
  have hT : ∀ a : ℕ, T a ∈ hPolyHom _ (k + 1) (a : ℤ) ((j - a : ℕ) : ℤ) := fun a =>
    rTensor_hzBihomProj_mem a _ S
  have hcomm : ∀ (c : _) (a : ℕ), coefOp c (T a) = hzPolyOp _ (hzBihomProj (k + 1) a (j - a)) (coefOp c S) :=
    fun c a => LinearMap.congr_fun (coefOp_commute_polyOp c _) S
  have hTβ : ∀ a, (hPolyDW (spinGens k)).spinEuler (T a) = (r : ℂ) • T a := fun a => by
    rw [spinEuler_hPolyDW, hcomm, ← spinEuler_hPolyDW, hβ, map_smul]
  have hTρ : ∀ a, (LinearMap.mulRight ℂ (spinI k)).lTensor _ (T a) = T a := fun a => by
    have e1 := LinearMap.congr_fun (LinearMap.lTensor_comp_rTensor
      (f := hzBihomProj (k + 1) a (j - a)) (g := LinearMap.mulRight ℂ (spinI k))) S
    have e2 := LinearMap.congr_fun (LinearMap.rTensor_comp_lTensor
      (f := hzBihomProj (k + 1) a (j - a)) (g := LinearMap.mulRight ℂ (spinI k))) S
    rw [LinearMap.comp_apply] at e1 e2
    rw [hρ] at e2
    exact e1.trans e2.symm
  have hTD : ∀ a ∈ Finset.range (j + 1), (hPolyDW (spinGens k)).hDirac (T a) = 0 := by
    refine eq_zero_of_sum_mem_hPolyHom (deg := fun a => ((a : ℤ) - 1, ((j - a : ℕ) : ℤ)))
      (fun a ha a' ha' h => ?_) (fun a _ => hDirac_mem_hPolyHom _ (hT a)) ?_
    · simp only [Prod.mk.injEq] at h; omega
    · rw [← map_sum, ← hST, hDD.1]
  have hTDd : ∀ a ∈ Finset.range (j + 1), (hPolyDW (spinGens k)).hDiracDagger (T a) = 0 := by
    refine eq_zero_of_sum_mem_hPolyHom (deg := fun a => ((a : ℤ), ((j - a : ℕ) : ℤ) - 1))
      (fun a ha a' ha' h => ?_) (fun a _ => hDiracDagger_mem_hPolyHom _ (hT a)) ?_
    · simp only [Prod.mk.injEq] at h; omega
    · rw [← map_sum, ← hST, hDD.2]
  rw [hST, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  have hmem : T a ∈ hMonSpin (spinGens k) (a : ℕ) (j - a : ℕ) (((k + 1 : ℕ) : ℤ) - r) ⊓
      hSpinorVal (n := k + 1) (spinGens k).hermIdem :=
    ⟨mem_hMonSpin_iff_r'.2 ⟨hT a, hTβ a, hTD a ha, hTDd a ha⟩,
      lTensor_mulRight_hermIdem_eq_iff.1 (hTρ a)⟩
  have hspan := (spB_basis_model r a (j - a)).2.2 hmem
  have hmap := Submodule.mem_map_of_mem (f := spinBallL2 k r) hspan
  rw [Submodule.map_span, ← Set.range_comp] at hmap
  refine Submodule.span_mono ?_ hmap
  rintro _ ⟨y, rfl⟩
  exact ⟨⟨(a, j - a), y⟩, rfl⟩

theorem integrableOn_sub_sq {v S : 𝔼 → ℝ} (hv : IntegrableOn (fun x => v x ^ 2) (ball (0 : 𝔼) 1))
    (hvm : AEStronglyMeasurable v (volume.restrict (ball (0 : 𝔼) 1))) (hS : Continuous S) :
    IntegrableOn (fun x => (v x - S x) ^ 2) (ball (0 : 𝔼) 1) := by
  obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : 𝔼) 1).exists_bound_of_continuousOn hS.continuousOn
  refine Integrable.mono' ((hv.const_mul 2).add (integrableOn_const
    (measure_ball_lt_top).ne (C := 2 * K ^ 2))) ((hvm.sub hS.aestronglyMeasurable).pow 2)
    (ae_restrict_of_forall_mem measurableSet_ball fun x hx => ?_)
  have hSx : |S x| ≤ K := by
    have := hK x (ball_subset_closedBall hx)
    rwa [Real.norm_eq_abs] at this
  rw [Real.norm_eq_abs, abs_pow, sq_abs]
  have : (S x) ^ 2 ≤ K ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hSx 2
  simp only [Pi.add_apply]
  nlinarith [sq_nonneg (v x + S x)]

/-- **The `g^ν_μ` span a dense subspace of the `h`-monogenic Bergman space.** -/
theorem mem_closure_span_gSpinBall {F : SpinBallL2 k r} (hF : F ∈ spinBergman k r) :
    F ∈ (Submodule.span ℂ (Set.range (gSpinBall k r))).topologicalClosure := by
  obtain ⟨u, hu, hD, hFu⟩ := hF
  have hN : 2 ≤ k + 1 + (k + 1) := by omega
  have h0 : (0 : 𝔼) ∈ ball (0 : 𝔼) 1 := mem_ball_self one_pos
  have hharm : ∀ ν, InnerProductSpace.HarmonicOnNhd (u ν) (ball 0 1) :=
    harmonicOnNhd_of_dirac_system (spinGens k) (spNu_linearIndependent spinVacuum_hermIdem r)
      isOpen_ball hu hD
  set uR : SGTP k r 0 0 → 𝔼 → ℝ := fun ν x => (u ν x).re with huR
  set uI : SGTP k r 0 0 → 𝔼 → ℝ := fun ν x => (u ν x).im with huI
  have hR : ∀ ν, InnerProductSpace.HarmonicOnNhd (uR ν) (ball 0 1) := fun ν x hx =>
    (hharm ν x hx).comp_CLM Complex.reCLM
  have hI : ∀ ν, InnerProductSpace.HarmonicOnNhd (uI ν) (ball 0 1) := fun ν x hx =>
    (hharm ν x hx).comp_CLM Complex.imCLM
  have hmem : ∀ ν, MemLp (u ν) 2 (volume.restrict (ball (0 : 𝔼) 1)) := fun ν =>
    (Lp.memLp (F ν)).ae_eq (hFu ν)
  have hsqR : ∀ ν, IntegrableOn (fun x => uR ν x ^ 2) (ball (0 : 𝔼) 1) := fun ν =>
    ((hmem ν).re.integrable_norm_pow two_ne_zero).congr
      (Eventually.of_forall fun x => by simp [uR, Real.norm_eq_abs, sq_abs])
  have hsqI : ∀ ν, IntegrableOn (fun x => uI ν x ^ 2) (ball (0 : 𝔼) 1) := fun ν =>
    ((hmem ν).im.integrable_norm_pow two_ne_zero).congr
      (Eventually.of_forall fun x => by simp [uI, Real.norm_eq_abs, sq_abs])
  choose pR hpR hsR hlimR using fun ν => tendsto_setIntegral_ball_sub_sum_sq hN (hR ν) (hsqR ν)
  choose pI hpI hsI hlimI using fun ν => tendsto_setIntegral_ball_sub_sum_sq hN (hI ν) (hsqI ν)
  -- analyticity at `0`
  have hAR : ∀ ν, AnalyticAt ℝ (uR ν) 0 := fun ν =>
    analyticOnNhd_of_harmonicOnNhd hN isOpen_ball (hR ν) 0 h0
  have hAI : ∀ ν, AnalyticAt ℝ (uI ν) 0 := fun ν =>
    analyticOnNhd_of_harmonicOnNhd hN isOpen_ball (hI ν) 0 h0
  have hω : ∀ ν, ContDiffAt ℝ ω (u ν) 0 := fun ν => by
    have e : u ν = fun x => ((uR ν x : ℝ) : ℂ) + ((uI ν x : ℝ) : ℂ) * Complex.I :=
      funext fun x => (Complex.re_add_im _).symm
    rw [e]
    exact (((Complex.ofRealCLM.analyticAt _).comp (hAR ν)).add
      (((Complex.ofRealCLM.analyticAt _).comp (hAI ν)).mul analyticAt_const)).contDiffAt
  -- the Taylor terms
  have hre : ∀ ν j (v : Fin j → 𝔼), iteratedFDeriv ℝ j (uR ν) 0 v =
      (iteratedFDeriv ℝ j (u ν) 0 v).re := fun ν j v => by
    have e : uR ν = Complex.reCLM ∘ u ν := rfl
    rw [e, Complex.reCLM.iteratedFDeriv_comp_left ((hω ν).of_le le_top) le_rfl]
    rfl
  have him : ∀ ν j (v : Fin j → 𝔼), iteratedFDeriv ℝ j (uI ν) 0 v =
      (iteratedFDeriv ℝ j (u ν) 0 v).im := fun ν j v => by
    have e : uI ν = Complex.imCLM ∘ u ν := rfl
    rw [e, Complex.imCLM.iteratedFDeriv_comp_left ((hω ν).of_le le_top) le_rfl]
    rfl
  have hTR : ∀ ν j, ∀ x ∈ ball (0 : 𝔼) 1, eval (euclideanSpaceEquiv _ x) (pR ν j) =
      ((j.factorial : ℝ))⁻¹ * iteratedFDeriv ℝ j (uR ν) 0 (fun _ => x) := fun ν j x hx => by
    have := eval_eq_iteratedFDeriv_of_hasSum hN isOpen_ball (hR ν) h0 (hpR ν) (R := 1)
      (fun y hy => by simpa using hsR ν y hy) (x := x) (by simpa using hx) j
    simpa using this
  have hTI : ∀ ν j, ∀ x ∈ ball (0 : 𝔼) 1, eval (euclideanSpaceEquiv _ x) (pI ν j) =
      ((j.factorial : ℝ))⁻¹ * iteratedFDeriv ℝ j (uI ν) 0 (fun _ => x) := fun ν j x hx => by
    have := eval_eq_iteratedFDeriv_of_hasSum hN isOpen_ball (hI ν) h0 (hpI ν) (R := 1)
      (fun y hy => by simpa using hsI ν y hy) (x := x) (by simpa using hx) j
    simpa using this
  set Q : SGTP k r 0 0 → ℕ → HZPoly (k + 1) := fun ν j =>
    hzComplex (k + 1) (polyOfReal (pR ν j) + Complex.I • polyOfReal (pI ν j)) with hQdef
  have hQfn : ∀ ν j x, hzBallFn (Q ν j) x = (eval (euclideanSpaceEquiv _ x) (pR ν j) : ℂ) +
      Complex.I * (eval (euclideanSpaceEquiv _ x) (pI ν j) : ℂ) := fun ν j x => by
    rw [hzBallFn, ← eval_hzReal, hQdef, hzReal_hzComplex, eval_add, smul_eval, eval_polyOfReal,
      eval_polyOfReal, mul_comm]
  have hQT : ∀ ν j, ∀ x ∈ ball (0 : 𝔼) 1, hzBallFn (Q ν j) x =
      ((j.factorial : ℂ))⁻¹ * iteratedFDeriv ℝ j (u ν) 0 (fun _ => x) := fun ν j x hx => by
    rw [hQfn, hTR ν j x hx, hTI ν j x hx, hre, him]
    apply Complex.ext <;> simp
  have hQhom : ∀ ν j, (Q ν j).IsHomogeneous j := fun ν j => by
    refine isHomogeneous_hzComplex (IsHomogeneous.add ?_ ?_)
    · rw [polyOfReal_apply]
      exact ((mem_scalarHarmonicSubmodule _).1 (hpR ν j)).1.map _
    · rw [polyOfReal_apply, smul_eq_C_mul]
      simpa using (isHomogeneous_C _ _).mul (((mem_scalarHarmonicSubmodule _).1 (hpI ν j)).1.map _)
  have hDnear : ∀ᶠ y in 𝓝 (0 : 𝔼), ∑ ν, ∑ a, fderiv ℝ (u ν) y (𝐞 a) •
      ((spinGens k).G a * spNu (spinGens k) (spinI k) ν) = 0 :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds h0) fun y hy => hD y hy
  have hSspan : ∀ j, spinBallL2 k r (∑ ν, Q ν j ⊗ₜ spNu (spinGens k) (spinI k) ν) ∈
      Submodule.span ℂ (Set.range (gSpinBall k r)) := fun j =>
    spinBallL2_mem_span_of_dirac (fun ν => hQhom ν j) (dirac_sum_spNu_eq_zero hω hDnear (hQT · j))
  -- the partial sums
  set P : ℕ → SpinBallL2 k r := fun M =>
    spinBallL2 k r (∑ j ∈ Finset.range M, ∑ ν, Q ν j ⊗ₜ spNu (spinGens k) (spinI k) ν) with hPdef
  have hPmem : ∀ M, P M ∈ Submodule.span ℂ (Set.range (gSpinBall k r)) := fun M => by
    rw [hPdef]
    dsimp only
    rw [map_sum]
    exact Submodule.sum_mem _ fun j _ => hSspan j
  have hPν : ∀ M ν, P M ν = hzBallL2 (k + 1) (∑ j ∈ Finset.range M, Q ν j) := fun M ν => by
    rw [hPdef, spinBallL2_apply, Finset.sum_comm]
    simp_rw [← sum_tmul]
    rw [spNuPoly_sum _ spinVacuum_hermIdem basisInner_complexEucGens]
  have hnorm : ∀ M ν, ‖P M ν - F ν‖ ^ 2 =
      (∫ x in ball (0 : 𝔼) 1, (uR ν x - ∑ j ∈ Finset.range M,
        eval (euclideanSpaceEquiv _ x) (pR ν j)) ^ 2) +
      ∫ x in ball (0 : 𝔼) 1, (uI ν x - ∑ j ∈ Finset.range M,
        eval (euclideanSpaceEquiv _ x) (pI ν j)) ^ 2 := fun M ν => by
    rw [norm_sq_eq_integral_of_ae_eq (f := fun x => hzBallFn (∑ j ∈ Finset.range M, Q ν j) x - u ν x)]
    · rw [← integral_add]
      · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp only [hzBallFn, hzFn_sum] at hQfn ⊢
        simp only [hQfn, uR, uI, Complex.sq_norm, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.re_sum,
          Complex.im_sum, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im,
          Complex.I_re, Complex.I_im]
        ring_nf
      · exact integrableOn_sub_sq (hsqR ν) (hmem ν).re.aestronglyMeasurable
          (continuous_finsetSum _ fun j _ => (MvPolynomial.continuous_eval (p := pR ν j)).comp
            (euclideanSpaceEquiv _).continuous)
      · exact integrableOn_sub_sq (hsqI ν) (hmem ν).im.aestronglyMeasurable
          (continuous_finsetSum _ fun j _ => (MvPolynomial.continuous_eval (p := pI ν j)).comp
            (euclideanSpaceEquiv _).continuous)
    · filter_upwards [Lp.coeFn_sub (P M ν) (F ν), hzBallL2_ae_eq (∑ j ∈ Finset.range M, Q ν j),
        hFu ν] with x h1 h2 h3
      rw [h1, Pi.sub_apply, hPν, h2, h3]
  have hT : Tendsto (fun M => P M) atTop (𝓝 F) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsq : Tendsto (fun M => ‖P M - F‖ ^ 2) atTop (𝓝 0) := by
      simp only [PiLp.norm_sq_eq_of_L2, PiLp.sub_apply, hnorm]
      rw [show (0 : ℝ) = ∑ ν : SGTP k r 0 0, (0 + 0) by simp]
      exact tendsto_finsetSum _ fun ν _ => (hlimR ν).add (hlimI ν)
    have h := (Real.continuous_sqrt.tendsto 0).comp hsq
    rw [Real.sqrt_zero] at h
    refine h.congr fun M => ?_
    rw [Function.comp_apply, Real.sqrt_sq (norm_nonneg _)]
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe]
  exact mem_closure_of_tendsto hT (Eventually.of_forall hPmem)

/-- **[BDeSL15, Theorem 2], corrected**: every `G` of the Bergman space `𝓐²(B_{2n}; S^r_n)`,
`n = k + 1`, is the sum of its orthogonal series `G = ∑_{μ,ν} t^{r,ν}_μ[G] g^ν_μ` in
`L²(B_{2n}; S^r_n)`, over the patterns of all tops, with `t^{r,ν}_μ[G] = ⟨G, g^ν_μ⟩/‖g^ν_μ‖²`. -/
theorem hasSum_gSpinBall {G : SpinBallL2 k r} (hG : G ∈ spinBergman k r) :
    HasSum (fun y => (inner ℂ (gSpinBall k r y) G / (‖gSpinBall k r y‖ ^ 2 : ℂ)) • gSpinBall k r y)
      G := by
  set v := gSpinBall k r
  set w : SGTPAll k r → SpinBallL2 k r := fun y => ((‖v y‖⁻¹ : ℝ) : ℂ) • v y
  have hv0 : ∀ y, ‖v y‖ ≠ 0 := fun y => norm_ne_zero_iff.2 (gSpinBall_ne_zero y)
  have hw : Orthonormal ℂ w := by
    classical
    rw [orthonormal_iff_ite]
    intro y y'
    simp only [w, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
    split_ifs with h
    · subst h
      rw [inner_self_eq_norm_sq_to_K]
      have : ((‖v y‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hv0 y
      push_cast
      field_simp
      rfl
    · rw [inner_gSpinBall_eq_zero h, mul_zero, mul_zero]
  have hspan : Submodule.span ℂ (Set.range v) ≤ Submodule.span ℂ (Set.range w) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨y, rfl⟩
    have : v y = ((‖v y‖ : ℝ) : ℂ) • w y := by
      simp only [w, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ (hv0 y), Complex.ofReal_one,
        one_smul]
    rw [SetLike.mem_coe, this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨y, rfl⟩)
  have h := hasSum_inner_smul_of_mem_topologicalClosure hw
    (Submodule.topologicalClosure_mono hspan (mem_closure_span_gSpinBall hG))
  refine h.congr_fun fun y => ?_
  simp only [w, inner_smul_left, Complex.conj_ofReal, smul_smul]
  congr 1
  have : ((‖v y‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hv0 y
  push_cast
  field_simp

end Model

end CliffordAnalysis
