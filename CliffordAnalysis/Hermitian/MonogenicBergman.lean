/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hermitian.SpinorCoordinates
public import CliffordAnalysis.Hermitian.HarmonicBergman
public import CliffordAnalysis.Hermitian.DiracSystemTaylor

/-!
# The Bergman space of `S^r`-valued `h`-monogenic functions in the unit ball of `ℂⁿ`

[BDeSL15, §4]: `𝓐²(B_{2n}; S^r_n) = L²(B_{2n}; S^r_n) ∩ ker ∂`, in the spinor space `S_n = ℂ_{2n} I`
(`I` the primitive idempotent), with the basis `𝔣†_ν I` of `S^r_n` (Remark 4). A function
`G = ∑_ν G_ν 𝔣†_ν I` is read through its coefficients `G_ν`, so `L²(B_{2n}; S^r_n)` is the `L²` sum
`⨁_ν L²(B_{2n}; ℂ)` (`SpinBallL2`), whose inner product is `(I, I)⁻¹ ∫_B [F†G]₀` for the `h`-inner
product, the `𝔣†_ν I` being orthogonal with the norm of `I` (`SpinorCoordinates.lean`).

* `spinBergman` — **the Bergman space**: the classes with `C²` coefficients `u_ν` in the ball with
  `∂ ∑_ν u_ν 𝔣†_ν I = ∑_ν ∑ₐ ∂ₐu_ν eₐ 𝔣†_ν I = 0`, `∂` the Euclidean Dirac operator of `ℝ^{2n}`;
* `spinBallL2` — the class of an `ℂ_{2n}`-valued polynomial, through its coordinates;
  `inner_spinBallL2` — `⟪P, Q⟫ = (I, I)⁻¹ (2n + a + b + c + d)⁻¹ ⟨P, Q⟩_σ` for `S^r`-valued
  bihomogeneous `P`, `Q`;
* `gSpinBall_mem_spinBergman`, `inner_gSpinBall_eq_zero`, `gSpinBall_ne_zero` — **the `g^ν_μ` lie in
  the Bergman space, are mutually orthogonal and nonzero**;
* `mem_closure_span_gSpinBall` — **they span a dense subspace** (`MonogenicBergmanDensity.lean`);
* `hasSum_gSpinBall` — **Theorem 2**, `G = ∑_{μ,ν} ⟨G, g^ν_μ⟩/‖g^ν_μ‖² g^ν_μ`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory MvPolynomial TensorProduct Set Filter Topology Metric

open ClassicalAnalysis

namespace CliffordAnalysis

/-! ## Polynomial functions in real coordinates -/

section PolyFn

variable {N : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin N)

/-- **The derivative of a complex polynomial at real points.** -/
theorem hasFDerivAt_eval_ofReal (R : MvPolynomial (Fin N) ℂ) (x : 𝔼) :
    HasFDerivAt (fun y : 𝔼 => eval (fun i => ((y i : ℝ) : ℂ)) R)
      (∑ j, eval (fun i => ((x i : ℝ) : ℂ)) (pderiv j R) •
        (Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) j))) x := by
  classical
  induction R using MvPolynomial.induction_on with
  | C a =>
    have e : (fun y : 𝔼 => eval (fun i => ((y i : ℝ) : ℂ)) (C a)) = fun _ => a :=
      funext fun y => eval_C _
    rw [e]
    exact (hasFDerivAt_const a x).congr_fderiv (by ext v; simp)
  | add p q hp hq =>
    refine ((hp.add hq).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y => by simp)).congr_fderiv ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ext v
    simp [add_mul]
  | mul_X p i hp =>
    have hX : HasFDerivAt (fun y : 𝔼 => ((y i : ℝ) : ℂ))
        (Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) i)) x :=
      (Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) i)).hasFDerivAt
    have h := hp.mul hX
    have heq : (fun y : 𝔼 => eval (fun i => ((y i : ℝ) : ℂ)) (p * X i)) =
        fun y => eval (fun i => ((y i : ℝ) : ℂ)) p * ((y i : ℝ) : ℂ) := by
      funext y; simp
    rw [heq]
    refine h.congr_fderiv ?_
    ext v
    simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
      add_apply, smul_eq_mul, Derivation.leibniz, pderiv_X, map_add, map_mul,
      eval_X, ContinuousLinearMap.coe_comp, Function.comp_apply, Complex.ofRealCLM_apply,
      PiLp.proj_apply, Pi.single_apply, add_mul, Finset.sum_add_distrib]
    simp only [apply_ite (eval _), map_one, map_zero, mul_ite, mul_one, mul_zero, ite_mul,
      zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring

theorem fderiv_eval_ofReal (R : MvPolynomial (Fin N) ℂ) (x : 𝔼) (a : Fin N) :
    fderiv ℝ (fun y : 𝔼 => eval (fun i => ((y i : ℝ) : ℂ)) R) x (EuclideanSpace.single a 1) =
      eval (fun i => ((x i : ℝ) : ℂ)) (pderiv a R) := by
  classical
  rw [(hasFDerivAt_eval_ofReal R x).fderiv]
  simp [apply_ite (fun t : ℝ => (t : ℂ))]

theorem contDiff_eval_ofReal (R : MvPolynomial (Fin N) ℂ) :
    ContDiff ℝ ⊤ (fun y : 𝔼 => eval (fun i => ((y i : ℝ) : ℂ)) R) := by
  induction R using MvPolynomial.induction_on with
  | C a => simpa using contDiff_const (c := a)
  | add p q hp hq => simpa using hp.add hq
  | mul_X p i hp =>
    simpa using hp.mul (Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) i)).contDiff

end PolyFn

section HZ

variable {n : ℕ}

/-- The real derivatives in `z`, `zᶜ`: `∂_{xₐ}(hzReal p) = hzReal (Dₐ p)`. -/
theorem pderiv_hzReal_hPolyD (a : Fin (n + n)) (p : HZPoly n) :
    pderiv a (hzReal n p) = hzReal n (hPolyD a p) := by
  induction a using Fin.addCases with
  | left j =>
    rw [pderiv_castAdd_hzReal, hPolyD, Fin.addCases_left, LinearMap.add_apply, zVarDer_apply,
      zVarDer_apply]
  | right j =>
    rw [pderiv_natAdd_hzReal, hPolyD, Fin.addCases_right, LinearMap.smul_apply, LinearMap.sub_apply,
      zVarDer_apply, zVarDer_apply, map_smul]

theorem hzBallFn_eq (p : HZPoly n) :
    hzBallFn p = fun y : EuclideanSpace ℝ (Fin (n + n)) => eval (fun i => ((y i : ℝ) : ℂ)) (hzReal n p) := by
  funext y
  rw [hzBallFn, ← eval_hzReal]
  rfl

theorem contDiff_hzBallFn (p : HZPoly n) : ContDiff ℝ ⊤ (hzBallFn p) := by
  rw [hzBallFn_eq]; exact contDiff_eval_ofReal _

/-- **`∂ₐ` of a polynomial function** is the function of `Dₐ p`. -/
theorem fderiv_hzBallFn (p : HZPoly n) (x : EuclideanSpace ℝ (Fin (n + n))) (a : Fin (n + n)) :
    fderiv ℝ (hzBallFn p) x (EuclideanSpace.single a 1) = hzBallFn (hPolyD a p) x := by
  rw [hzBallFn_eq, fderiv_eval_ofReal, pderiv_hzReal_hPolyD, hzBallFn_eq]

/-- The coordinate polynomials of a bihomogeneous `A`-valued polynomial are bihomogeneous. -/
theorem rid_lTensor_mem_hzBihom {A : Type*} [Ring A] [Algebra ℂ A] (ℓ : A →ₗ[ℂ] ℂ) {a b : ℕ}
    {P : HPoly A n} (hP : P ∈ hPolyHom A n a b) :
    (TensorProduct.rid ℂ (HZPoly n)) (ℓ.lTensor (HZPoly n) P) ∈ hzBihom n a b := by
  induction hP using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨μ, y, h1, h2, rfl⟩ := hx
    rw [LinearMap.lTensor_tmul, TensorProduct.rid_tmul]
    have h1' : degZ μ = a := by exact_mod_cast h1
    have h2' : degZc μ = b := by exact_mod_cast h2
    exact Submodule.smul_mem _ _ (h1' ▸ h2' ▸ monomial_one_mem_hzBihom μ)
  | zero => rw [map_zero, map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add, map_add]; exact add_mem hx hy
  | smul c x _ hx => rw [map_smul, map_smul]; exact Submodule.smul_mem _ _ hx

/-- **The `L²(B)` pairing of bihomogeneous polynomials** through the sphere form. -/
theorem inner_hzBallL2_eq_hzConjForm {a b c d : ℕ} (hn : 0 < n) {p q : HZPoly n}
    (hp : p ∈ hzBihom n a b) (hq : q ∈ hzBihom n c d) :
    inner ℂ (hzBallL2 n p) (hzBallL2 n q) =
      (1 / ((n + n - 1 + (c + d + (a + b)) : ℕ) + 1 : ℂ)) * hzConjForm (hzSphereL n) p q := by
  rw [inner_hzBallL2, setIntegral_ball_hzBallFn_mul_conj hn hq hp, hzConjForm_hzSphereL]

end HZ

section HPolyFn

variable {A : Type*} [Ring A] [Algebra ℂ A] {ι : Type*} [Fintype ι] (b : Module.Basis ι ℂ A)
  {n : ℕ}

theorem hPolyFn_zero (x : Fin (n + n) → ℝ) : hPolyFn b (0 : HPoly A n) x = 0 := by
  simp [hPolyFn, hzFn]

theorem hPolyFn_add (P Q : HPoly A n) (x : Fin (n + n) → ℝ) :
    hPolyFn b (P + Q) x = hPolyFn b P x + hPolyFn b Q x := by
  simp [hPolyFn, hzFn_add, add_smul, Finset.sum_add_distrib]

theorem hPolyFn_sum {κ : Type*} (t : Finset κ) (P : κ → HPoly A n) (x : Fin (n + n) → ℝ) :
    hPolyFn b (∑ ν ∈ t, P ν) x = ∑ ν ∈ t, hPolyFn b (P ν) x := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [hPolyFn_zero]
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hPolyFn_add, ih]

end HPolyFn

/-- **The values of `∂ ∑_ν P_ν s_ν`**: `∑_ν ∑ₐ (Dₐ P_ν)(x) eₐ s_ν`. -/
theorem hPolyFn_dirac_sum {A : Type*} [Ring A] [Algebra ℂ A] {ι κ : Type*} [Fintype ι] [Fintype κ]
    (b : Module.Basis ι ℂ A) {n : ℕ} (𝔊 : CliffordGens A (n + n)) (P : κ → HZPoly n) (s : κ → A)
    (x : Fin (n + n) → ℝ) :
    hPolyFn b ((hPolyDW 𝔊).dirac (∑ ν, P ν ⊗ₜ s ν)) x =
      ∑ ν, ∑ a, hzFn (hPolyD a (P ν)) x • (𝔊.G a * s ν) := by
  rw [DiracWeylSystem.dirac, LinearMap.sum_apply, hPolyFn_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_sum, hPolyFn_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [mul_apply_eq_comp]
  change hPolyFn b (coefOp (𝔊.G a) (hzPolyOp A (hPolyD a) (P ν ⊗ₜ s ν))) x = _
  rw [hzPolyOp_tmul, coefOp_tmul, hPolyFn_tmul]

/-! ## The model `ℂ_{2n} I` -/

section Model

variable (k r : ℕ)

/-- The generators `eₐ` of `ℂ_{2n}`, `n = k + 1`. -/
abbrev spinGens : CliffordGens (ℂ ⊗[ℝ] EuclideanCliffordAlgebra (k + 1 + (k + 1))) (k + 1 + (k + 1)) :=
  complexEucGens (k + 1 + (k + 1))

/-- The primitive idempotent `I` of `ℂ_{2n}`. -/
abbrev spinI : ℂ ⊗[ℝ] EuclideanCliffordAlgebra (k + 1 + (k + 1)) := (spinGens k).hermIdem

/-- The basis `e_A` of `ℂ_{2n}`, orthonormal for the `h`-inner product. -/
abbrev spinBasis := cliffordCBasis (k + 1 + (k + 1))

/-- **`L²(B_{2n}; S^r_n)`**, through the coefficients `G_ν` of `G = ∑_ν G_ν 𝔣†_ν I`. -/
abbrev SpinBallL2 := PiLp 2 fun _ : SGTP k r 0 0 => HzBallL2 (k + 1)

/-- **The class of an `ℂ_{2n}`-valued polynomial**: its coordinates `G_ν` (`spNuPoly`) in `L²(B)`. -/
def spinBallL2 : HPoly (ℂ ⊗[ℝ] EuclideanCliffordAlgebra (k + 1 + (k + 1))) (k + 1) →ₗ[ℂ]
    SpinBallL2 k r :=
  (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap ∘ₗ
    LinearMap.pi fun ν => (hzBallL2 (k + 1)).comp (spNuPoly (spinBasis k) (spinGens k) (spinI k) ν)

theorem spinBallL2_apply (P : HPoly (ℂ ⊗[ℝ] EuclideanCliffordAlgebra (k + 1 + (k + 1))) (k + 1))
    (ν : SGTP k r 0 0) :
    spinBallL2 k r P ν = hzBallL2 (k + 1) (spNuPoly (spinBasis k) (spinGens k) (spinI k) ν P) := rfl

local notation "𝔼" => EuclideanSpace ℝ (Fin (k + 1 + (k + 1)))

/-- **The Bergman space `𝓐²(B_{2n}; S^r_n) = L²(B_{2n}; S^r_n) ∩ ker ∂`**: the classes of
`G = ∑_ν u_ν 𝔣†_ν I` with `C²` coefficients in the open unit ball and
`∂G = ∑_ν ∑ₐ (∂u_ν/∂xₐ) eₐ 𝔣†_ν I = 0` there. -/
def spinBergman : Submodule ℂ (SpinBallL2 k r) where
  carrier := {F | ∃ u : SGTP k r 0 0 → 𝔼 → ℂ, (∀ ν, ContDiffOn ℝ 2 (u ν) (ball 0 1)) ∧
    (∀ x ∈ ball (0 : 𝔼) 1, ∑ ν, ∑ a, fderiv ℝ (u ν) x (EuclideanSpace.single a 1) •
      ((spinGens k).G a * spNu (spinGens k) (spinI k) ν) = 0) ∧
    ∀ ν, (F ν : 𝔼 → ℂ) =ᵐ[volume.restrict (ball (0 : 𝔼) 1)] u ν}
  add_mem' := by
    rintro F G ⟨u, hu, hD, hF⟩ ⟨v, hv, hE, hG⟩
    refine ⟨u + v, fun ν => (hu ν).add (hv ν), fun x hx => ?_, fun ν => ?_⟩
    · have hd : ∀ ν, DifferentiableAt ℝ (u ν) x ∧ DifferentiableAt ℝ (v ν) x := fun ν =>
        ⟨((hu ν).contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt (by norm_num),
          ((hv ν).contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt (by norm_num)⟩
      simp only [Pi.add_apply]
      simp_rw [fderiv_add (hd _).1 (hd _).2]
      simp only [add_apply, add_smul, Finset.sum_add_distrib, hD x hx, hE x hx,
        add_zero]
    · exact (Lp.coeFn_add (F ν) (G ν)).trans ((hF ν).add (hG ν))
  zero_mem' := ⟨fun _ _ => 0, fun _ => contDiffOn_const, fun x _ => by simp,
    fun ν => Lp.coeFn_zero _ _ _⟩
  smul_mem' := by
    rintro c F ⟨u, hu, hD, hF⟩
    refine ⟨fun ν => c • u ν, fun ν => (hu ν).const_smul c, fun x hx => ?_, fun ν => ?_⟩
    · have hd : ∀ ν, DifferentiableAt ℝ (u ν) x := fun ν =>
        ((hu ν).contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt (by norm_num)
      simp_rw [fderiv_const_smul (hd _)]
      simp only [smul_apply, smul_assoc, ← Finset.smul_sum, hD x hx, smul_zero]
    · exact (Lp.coeFn_smul c (F ν)).trans ((hF ν).const_smul c)

/-- The patterns `(ν, μ)` of all tops `(a, b)`, spinor degree `r`, `n = k + 1`. -/
abbrev SGTPAll := Σ ab : ℕ × ℕ, SGTP k r ab.1 ab.2

/-- **The basis `g^ν_μ`** of the Bergman space, all patterns of all tops. -/
def gSpinBall (y : SGTPAll k r) : SpinBallL2 k r := spinBallL2 k r (spB (spinGens k) (spinI k) y.2)

variable {k r}

theorem spB_spin_mem {a b : ℕ} (y : SGTP k r a b) :
    spB (spinGens k) (spinI k) y ∈ hPolyHom _ (k + 1) a b ∧
      (hPolyDW (spinGens k)).spinEuler (spB (spinGens k) (spinI k) y) =
        (r : ℂ) • spB (spinGens k) (spinI k) y ∧
      (hPolyDW (spinGens k)).hDirac (spB (spinGens k) (spinI k) y) = 0 ∧
      (hPolyDW (spinGens k)).hDiracDagger (spB (spinGens k) (spinI k) y) = 0 :=
  mem_hMonSpin_iff_r'.1 (spB_mem spinVacuum_hermIdem y).1

theorem spB_spin_eq_sum {a b : ℕ} (y : SGTP k r a b) :
    spB (spinGens k) (spinI k) y = ∑ ν : SGTP k r 0 0,
      spNuPoly (spinBasis k) (spinGens k) (spinI k) ν (spB (spinGens k) (spinI k) y) ⊗ₜ
        spNu (spinGens k) (spinI k) ν :=
  eq_sum_spNuPoly _ spinVacuum_hermIdem basisInner_complexEucGens (spB_mem spinVacuum_hermIdem y).2
    (spB_spin_mem y).2.1

/-- **The pairing of the classes** of `g^ν_μ`, `g^{ν'}_{μ'}` through the sphere form. -/
theorem inner_gSpinBall (y y' : SGTPAll k r) :
    inner ℂ (gSpinBall k r y) (gSpinBall k r y') =
      (basisInner (spinBasis k) (spinI k) (spinI k))⁻¹ *
        (1 / (((k + 1 + (k + 1) - 1 + (y'.1.1 + y'.1.2 + (y.1.1 + y.1.2)) : ℕ) : ℂ) + 1)) *
          hSphereForm (spinBasis k) (spB (spinGens k) (spinI k) y.2)
            (spB (spinGens k) (spinI k) y'.2) := by
  obtain ⟨⟨a, b⟩, p⟩ := y
  obtain ⟨⟨c, d⟩, q⟩ := y'
  have hP := (spB_spin_mem p).1
  have hQ := (spB_spin_mem q).1
  have hκ := basisInner_I_ne_zero (spinBasis k) (spinVacuum_hermIdem (n := k + 1))
  rw [gSpinBall, gSpinBall, PiLp.inner_apply]
  simp only [spinBallL2_apply]
  have h1 : ∀ ν : SGTP k r 0 0,
      inner ℂ (hzBallL2 (k + 1) (spNuPoly (spinBasis k) (spinGens k) (spinI k) ν
          (spB (spinGens k) (spinI k) p)))
        (hzBallL2 (k + 1) (spNuPoly (spinBasis k) (spinGens k) (spinI k) ν
          (spB (spinGens k) (spinI k) q))) =
      (1 / (((k + 1 + (k + 1) - 1 + (c + d + (a + b)) : ℕ) : ℂ) + 1)) *
        hzConjForm (hzSphereL (k + 1))
          (spNuPoly (spinBasis k) (spinGens k) (spinI k) ν (spB (spinGens k) (spinI k) p))
          (spNuPoly (spinBasis k) (spinGens k) (spinI k) ν (spB (spinGens k) (spinI k) q)) :=
    fun ν => inner_hzBallL2_eq_hzConjForm (by omega) (rid_lTensor_mem_hzBihom _ hP)
      (rid_lTensor_mem_hzBihom _ hQ)
  rw [Finset.sum_congr rfl fun ν _ => h1 ν]
  conv_rhs => rw [spB_spin_eq_sum p, spB_spin_eq_sum q]
  rw [hPolyForm_sum_spNu _ spinVacuum_hermIdem basisInner_complexEucGens, ← Finset.mul_sum]
  field_simp

/-- **[BDeSL15, Proposition 7], the orthogonality in `L²(B_{2n}; S^r_n)`**: different patterns, of
the same or of different tops, give orthogonal `g^ν_μ`. -/
theorem inner_gSpinBall_eq_zero {y y' : SGTPAll k r} (h : y ≠ y') :
    inner ℂ (gSpinBall k r y) (gSpinBall k r y') = 0 := by
  rw [inner_gSpinBall]
  obtain ⟨⟨a, b⟩, p⟩ := y
  obtain ⟨⟨c, d⟩, q⟩ := y'
  by_cases hab : a = c ∧ b = d
  · obtain ⟨rfl, rfl⟩ := hab
    have hpq : p ≠ q := fun hpq => h (by subst hpq; rfl)
    rw [hSphereForm_spB_eq_zero _ k spinVacuum_hermIdem basisInner_complexEucGens p q hpq, mul_zero]
  · obtain ⟨hP, -, hD, hDd⟩ := spB_spin_mem p
    obtain ⟨hQ, -, hD', hDd'⟩ := spB_spin_mem q
    rw [hSphereForm_eq_zero_of_bidegree_ne _ hP hD hDd hQ hD' hDd' hab, mul_zero]

theorem gSpinBall_ne_zero (y : SGTPAll k r) : gSpinBall k r y ≠ 0 := by
  intro h0
  have hne := (spB_linearIndependent spinVacuum_hermIdem (r := r) (a := y.1.1) (b := y.1.2)).ne_zero y.2
  apply hne
  rw [spB_spin_eq_sum y.2]
  refine Finset.sum_eq_zero fun ν _ => ?_
  have : hzBallL2 (k + 1) (spNuPoly (spinBasis k) (spinGens k) (spinI k) ν
      (spB (spinGens k) (spinI k) y.2)) = 0 := by
    rw [← spinBallL2_apply]
    exact congrArg (fun F : SpinBallL2 k r => F ν) h0
  by_contra hc
  exact hzBallL2_ne_zero (fun h' => hc (by rw [h', zero_tmul])) this

/-- **The `g^ν_μ` lie in the Bergman space.** -/
theorem gSpinBall_mem_spinBergman (y : SGTPAll k r) : gSpinBall k r y ∈ spinBergman k r := by
  refine ⟨fun ν => hzBallFn (spNuPoly (spinBasis k) (spinGens k) (spinI k) ν
      (spB (spinGens k) (spinI k) y.2)),
    fun ν => (contDiff_hzBallFn _).contDiffOn.of_le le_top, fun x _ => ?_,
    fun ν => hzBallL2_ae_eq _⟩
  beta_reduce
  simp only [fderiv_hzBallFn]
  have hdirac : (hPolyDW (spinGens k)).dirac (spB (spinGens k) (spinI k) y.2) = 0 := by
    rw [(hPolyDW (spinGens k)).dirac_eq, LinearMap.smul_apply, LinearMap.sub_apply,
      (spB_spin_mem y.2).2.2.1, (spB_spin_mem y.2).2.2.2, sub_zero, smul_zero]
  have e := hPolyFn_dirac_sum (spinBasis k) (spinGens k)
    (fun ν => spNuPoly (spinBasis k) (spinGens k) (spinI k) ν (spB (spinGens k) (spinI k) y.2))
    (spNu (spinGens k) (spinI k) : SGTP k r 0 0 → _) (euclideanSpaceEquiv _ x)
  rw [← spB_spin_eq_sum y.2, hdirac, hPolyFn_zero] at e
  exact e.symm

end Model

end CliffordAnalysis
