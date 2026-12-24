/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hardy.BallPolynomialCauchy
public import CliffordAnalysis.Hermitian.DirichletTypeProblems
public import CliffordAnalysis.CK.ConjugateHarmonic

/-!
# The Hermitean operator calculus on polynomials in the unit ball

The polynomial core of [ABBDeSMS14] on the unit ball (`B` in `ℝ^{2n}`,
dimension `n + 1 + n + 1`): the `ℂ_{2n}`-valued polynomial functions (`hermPolyFun`, both parts
realizations of Clifford polynomials) are kept by `∂_X`, `∂_{X|}`, `∂_Z`, `∂_{Z†}` and the
Laplacian, they are determined by their values in `B` (`eq_zero_of_eqOn_ball`), and in `B` the
Cauchy–Bitsadze integrals `C_{∂B}`, `C|_{∂B}` of their traces and the Teodorescu transforms
`T_B`, `T|_B` of them are again polynomials; so are the matrix Teodorescu transform `T_B` and the
matrix Cauchy integral `C_{∂B}` of [ABBDeSMS14, §3] (`exists_hermMatTeod_eq`,
`exists_matrixCauchy_eq`), the latter being `c G − T_B[𝒟G]` there
(`matrixCauchy_eq_sub_hermMatTeod`).

## The argument

The real and imaginary parts of `C_{∂B}[g]` are the Euclidean Cauchy integrals of the parts of
`g`, polynomial in `B` by `exists_hypersurfaceCauchy_unitBallDomain_eq`; `C|_{∂B}` is
`s_J C_{∂B}[s̄_J · s_J] s̄_J`. A polynomial `u` is `∂_X g` for a polynomial `g`
(`polynomialDirac_surjective`), so `T_B[u] = g − C_{∂B}[g]` by the Borel–Pompeiu formula
(`cCauchyB_add_cTeod`); likewise `T|_B` with `g = s_J g' s̄_J`. The matrix operators are
combinations of these (`hermMatTeod`, `hermCauchyB_eq`, [ABBDeSMS14, Theorem 2]).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set ClassicalAnalysis

open scoped TensorProduct

namespace CliffordAnalysis

variable {n : ℕ}

local notation "ℛ" => EuclideanCliffordAlgebra (n + 1 + n + 1)
local notation "𝔸" => ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + 1 + n + 1)
local notation "𝔼" => EuclideanPoint (n + 1 + n + 1)
local notation "𝔢" => euclideanSpaceEquiv (n + 1 + n + 1)
local notation "𝔈" => euclideanCliffordCoordinateEquiv (n + 1 + n + 1)
local notation "ℜ" => cliffordPolynomialRealize (n + 1 + n + 1)
local notation "𝔹" => unitBallDomain (n + 1 + n + 1)
local notation "𝕊" => spinGroup (euclideanQuadraticForm (n + 1 + n + 1))

/-! ## Polynomial functions -/

variable (n) in
/-- **The real polynomial functions** `ℝ^{2n} → ℝ_{0,2n}`: realizations of Clifford polynomials. -/
def realPolyFun : Submodule ℝ (𝔼 → ℛ) := LinearMap.range ℜ

theorem realize_mem_realPolyFun (P : CliffordPolynomial (n + 1 + n + 1)) : ℜ P ∈ realPolyFun n :=
  ⟨P, rfl⟩

private theorem smoothDirac_mem_realPolyFun {f : 𝔼 → ℛ} (hf : f ∈ realPolyFun n) :
    smoothDirac f ∈ realPolyFun n := by
  obtain ⟨P, rfl⟩ := hf
  exact ⟨polynomialDirac P, (smoothDirac_cliffordPolynomialRealize P).symm⟩

/-- The coefficients of a realization mapped by `s (·) s̄`. -/
private theorem realize_rTensor_spinAd (s : 𝕊) (P : CliffordPolynomial (n + 1 + n + 1)) :
    ℜ (LinearMap.rTensor _ (spinAd s) P) = fun x => spinAd s (ℜ P x) := by
  induction P using TensorProduct.inductionOn with
  | tmul a p =>
    funext x
    rw [LinearMap.rTensor_tmul]
    change ℜ (CliffordPolynomial.tmul _ p) x = spinAd s (ℜ (CliffordPolynomial.tmul a p) x)
    rw [cliffordPolynomialRealize_tmul, cliffordPolynomialRealize_tmul, map_smul]
  | add P Q hP hQ =>
    funext x
    simp only [map_add, Pi.add_apply]
    rw [congrFun hP x, congrFun hQ x]

private theorem spinAd_comp_mem_realPolyFun (s : 𝕊) {f : 𝔼 → ℛ} (hf : f ∈ realPolyFun n) :
    (fun x => spinAd s (f x)) ∈ realPolyFun n := by
  obtain ⟨P, rfl⟩ := hf
  exact ⟨_, realize_rTensor_spinAd s P⟩

private theorem rotDirac_mem_realPolyFun (s : 𝕊) {f : 𝔼 → ℛ} (hf : f ∈ realPolyFun n) :
    rotDirac s f ∈ realPolyFun n := by
  have h := spinAd_comp_mem_realPolyFun s
    (smoothDirac_mem_realPolyFun (spinAd_comp_mem_realPolyFun (star s) hf))
  exact h

theorem cliffordSmooth_of_mem_realPolyFun {f : 𝔼 → ℛ} (hf : f ∈ realPolyFun n) :
    CliffordSmooth f := by
  obtain ⟨P, rfl⟩ := hf
  exact cliffordPolynomialRealize_smooth P

/-- `∂_X` is onto the polynomial functions. -/
private theorem exists_smoothDirac_eq_realPolyFun {f : 𝔼 → ℛ} (hf : f ∈ realPolyFun n) :
    ∃ g ∈ realPolyFun n, smoothDirac g = f := by
  obtain ⟨P, rfl⟩ := hf
  obtain ⟨Q, hQ⟩ := polynomialDirac_surjective (by omega) P
  exact ⟨ℜ Q, realize_mem_realPolyFun Q, by rw [smoothDirac_cliffordPolynomialRealize, hQ]⟩

/-- `∂_s = s ∂[s̄ · s] s̄` is onto the polynomial functions. -/
private theorem exists_rotDirac_eq (s : 𝕊) {f : 𝔼 → ℛ} (hf : f ∈ realPolyFun n) :
    ∃ g ∈ realPolyFun n, rotDirac s g = f := by
  obtain ⟨g, hg, hgf⟩ := exists_smoothDirac_eq_realPolyFun (spinAd_comp_mem_realPolyFun (star s) hf)
  refine ⟨fun x => spinAd s (g x), spinAd_comp_mem_realPolyFun s hg, ?_⟩
  funext x
  simp only [rotDirac, spinAd_star_spinAd]
  rw [show (fun y => g y) = g from rfl, hgf, spinAd_spinAd_star]

/-- **The identity theorem for polynomial functions**: one vanishing in the unit ball vanishes. -/
private theorem eq_zero_of_eqOn_ball_real {f : 𝔼 → ℛ} (hf : f ∈ realPolyFun n)
    (h : ∀ x ∈ domainInner 𝔹, f x = 0) : f = 0 := by
  obtain ⟨P, rfl⟩ := hf
  have hP : P = 0 := by
    apply cliffordPolynomialCoordinate_injective
    funext A
    rw [map_zero, Pi.zero_apply]
    set δ : ℝ := 1 / ((n + 1 + n + 1 : ℕ) : ℝ)
    have hδ : 0 < δ := by positivity
    refine MvPolynomial.funext_set (fun _ => Set.Ioo 0 δ) (fun _ => Set.Ioo_infinite hδ) ?_
    intro x hx
    rw [map_zero, ← euclideanCliffordCoordinateEquiv_cliffordPolynomialRealize]
    have hxB : x ∈ domainInner 𝔹 := by
      rw [mem_domainInner_unitBallDomain, euclideanNormSq]
      have hb : ∀ i, x i ^ 2 ≤ δ ^ 2 := fun i => by
        obtain ⟨h0, h1⟩ := hx i (mem_univ _)
        exact pow_le_pow_left₀ h0.le h1.le 2
      calc ∑ i, x i ^ 2 ≤ ∑ _i : Fin (n + 1 + n + 1), δ ^ 2 := Finset.sum_le_sum fun i _ => hb i
        _ = ((n + 1 + n + 1 : ℕ) : ℝ) * δ ^ 2 := by simp
        _ < 1 := by
          have hm : (2 : ℝ) ≤ ((n + 1 + n + 1 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : 2 ≤ n + 1 + n + 1)
          have e : ((n + 1 + n + 1 : ℕ) : ℝ) * δ ^ 2 = δ := by simp only [δ]; field_simp
          rw [e]; simp only [δ]; rw [div_lt_one (by positivity)]; linarith
    rw [h x hxB, map_zero, Pi.zero_apply]
  rw [hP, map_zero]

/-! ## `ℂ_{2n}`-valued polynomial functions -/

variable (n) in
/-- **The `ℂ_{2n}`-valued polynomial functions**: both parts are real polynomial functions. -/
def hermPolyFun : Submodule ℂ (𝔼 → 𝔸) where
  carrier := {u | reF u ∈ realPolyFun n ∧ imF u ∈ realPolyFun n}
  zero_mem' := by
    refine ⟨?_, ?_⟩ <;>
    · convert (realPolyFun n).zero_mem using 1
      funext x; simp [reF, imF]
  add_mem' := by
    rintro u v ⟨hu₁, hu₂⟩ ⟨hv₁, hv₂⟩
    refine ⟨?_, ?_⟩
    · convert (realPolyFun n).add_mem hu₁ hv₁ using 1
      funext x; simp [reF]
    · convert (realPolyFun n).add_mem hu₂ hv₂ using 1
      funext x; simp [imF]
  smul_mem' := by
    rintro c u ⟨hu₁, hu₂⟩
    refine ⟨?_, ?_⟩
    · convert (realPolyFun n).sub_mem ((realPolyFun n).smul_mem c.re hu₁)
        ((realPolyFun n).smul_mem c.im hu₂) using 1
      funext x; simp [reF, imF, complexifyRe_smul]
    · convert (realPolyFun n).add_mem ((realPolyFun n).smul_mem c.re hu₂)
        ((realPolyFun n).smul_mem c.im hu₁) using 1
      funext x; simp [reF, imF, complexifyIm_smul]

theorem cplx_mem_hermPolyFun {f g : 𝔼 → ℛ} (hf : f ∈ realPolyFun n) (hg : g ∈ realPolyFun n) :
    (fun x => cplx (f x) (g x)) ∈ hermPolyFun n := by
  refine ⟨?_, ?_⟩
  · convert hf using 1; funext x; simp [reF]
  · convert hg using 1; funext x; simp [imF]

private theorem cDirac_mem_hermPolyFun {u : 𝔼 → 𝔸} (hu : u ∈ hermPolyFun n) :
    cDirac u ∈ hermPolyFun n :=
  cplx_mem_hermPolyFun (smoothDirac_mem_realPolyFun hu.1) (smoothDirac_mem_realPolyFun hu.2)

private theorem cDiracJ_mem_hermPolyFun {u : 𝔼 → 𝔸} (hu : u ∈ hermPolyFun n) :
    cDiracJ u ∈ hermPolyFun n :=
  cplx_mem_hermPolyFun (rotDirac_mem_realPolyFun _ hu.1) (rotDirac_mem_realPolyFun _ hu.2)

private theorem hDiracZ_mem_hermPolyFun {u : 𝔼 → 𝔸} (hu : u ∈ hermPolyFun n) :
    hDiracZ u ∈ hermPolyFun n :=
  (hermPolyFun n).smul_mem _ ((hermPolyFun n).sub_mem (cDirac_mem_hermPolyFun hu)
    ((hermPolyFun n).smul_mem _ (cDiracJ_mem_hermPolyFun hu)))

private theorem hDiracZDagger_mem_hermPolyFun {u : 𝔼 → 𝔸} (hu : u ∈ hermPolyFun n) :
    hDiracZDagger u ∈ hermPolyFun n :=
  (hermPolyFun n).smul_mem _ ((hermPolyFun n).add_mem (cDirac_mem_hermPolyFun hu)
    ((hermPolyFun n).smul_mem _ (cDiracJ_mem_hermPolyFun hu)))

theorem partsContDiffOn_of_mem_hermPolyFun {u : 𝔼 → 𝔸} (hu : u ∈ hermPolyFun n) (U : Set 𝔼) :
    PartsContDiffOn u U :=
  ⟨((cliffordSmooth_of_mem_realPolyFun hu.1).of_le (by exact_mod_cast le_top)).contDiffOn,
    ((cliffordSmooth_of_mem_realPolyFun hu.2).of_le (by exact_mod_cast le_top)).contDiffOn⟩

theorem partsDifferentiableAt_of_mem_hermPolyFun {u : 𝔼 → 𝔸} (hu : u ∈ hermPolyFun n) (x : 𝔼) :
    PartsDifferentiableAt u x :=
  ⟨(cliffordSmooth_of_mem_realPolyFun hu.1).differentiable (by simp) x,
    (cliffordSmooth_of_mem_realPolyFun hu.2).differentiable (by simp) x⟩

/-- **The identity theorem**: a `ℂ_{2n}`-valued polynomial function vanishing in the unit ball
vanishes. -/
theorem eq_zero_of_eqOn_ball {u : 𝔼 → 𝔸} (hu : u ∈ hermPolyFun n)
    (h : ∀ x ∈ domainInner 𝔹, u x = 0) : u = 0 := by
  have h₁ := eq_zero_of_eqOn_ball_real hu.1 fun x hx => by simp [reF, h x hx]
  have h₂ := eq_zero_of_eqOn_ball_real hu.2 fun x hx => by simp [imF, h x hx]
  funext x
  have e1 : complexifyRe (u x) = 0 := congrFun h₁ x
  have e2 : complexifyIm (u x) = 0 := congrFun h₂ x
  rw [← cplx_re_im (u x), e1, e2]
  simp [cplx]

theorem eq_of_eqOn_ball {u v : 𝔼 → 𝔸} (hu : u ∈ hermPolyFun n) (hv : v ∈ hermPolyFun n)
    (h : ∀ x ∈ domainInner 𝔹, u x = v x) : u = v :=
  sub_eq_zero.1 (eq_zero_of_eqOn_ball ((hermPolyFun n).sub_mem hu hv)
    fun x hx => by simp [h x hx])

theorem cCont_of_mem_hermPolyFun {u : 𝔼 → 𝔸} (hu : u ∈ hermPolyFun n) (U : Set 𝔼) : CCont U u :=
  ⟨(cliffordSmooth_of_mem_realPolyFun hu.1).continuous.continuousOn,
    (cliffordSmooth_of_mem_realPolyFun hu.2).continuous.continuousOn⟩

private theorem closure_domainInner_subset_univ : closure (domainInner 𝔹) ⊆ (univ : Set 𝔼) :=
  subset_univ _

/-! ## The Cauchy–Bitsadze integrals of polynomial traces -/

/-- The real part of `C_{∂Ω}[g]` is the Euclidean Cauchy integral of the real part of `g`. -/
theorem reF_cCauchyB (D : SmoothDomain (n + 1 + n + 1)) (g : 𝔼 → 𝔸) (Y : 𝔼) :
    reF (cCauchyB D g) Y = hypersurfaceCauchy D (fun ζ => reF g (𝔢 ζ)) Y ∧
      imF (cCauchyB D g) Y = hypersurfaceCauchy D (fun ζ => imF g (𝔢 ζ)) Y := by
  simp only [reF, imF, cCauchyB, hIntegral, complexifyRe_cplx, complexifyIm_cplx,
    complexifyRe_one_tmul_mul, complexifyIm_one_tmul_mul, hypersurfaceCauchy]
  exact ⟨trivial, trivial⟩

/-- The real part of `C|_{∂Ω}[g]` is `s_J C_{∂Ω}[s̄_J Re g s_J] s̄_J`. -/
theorem reF_cCauchyBJ (D : SmoothDomain (n + 1 + n + 1)) (g : 𝔼 → 𝔸) (Y : 𝔼) :
    reF (cCauchyBJ D g) Y = spinAd (sJSpin n)
        (hypersurfaceCauchy D (fun ζ => spinAd (star (sJSpin n)) (reF g (𝔢 ζ))) Y) ∧
      imF (cCauchyBJ D g) Y = spinAd (sJSpin n)
        (hypersurfaceCauchy D (fun ζ => spinAd (star (sJSpin n)) (imF g (𝔢 ζ))) Y) := by
  have key : ∀ f : EuclideanSpace ℝ (Fin (n + 1 + n + 1)) → ℛ,
      (𝔈).symm (∫ ζ, 𝔈 (rotFundamentalSolution (sJSpin n) (𝔢 ζ - Y) * rotNormal D (sJSpin n) ζ *
        f ζ) ∂D.surfaceMeasure) =
      spinAd (sJSpin n) (hypersurfaceCauchy D (fun ζ => spinAd (star (sJSpin n)) (f ζ)) Y) := by
    intro f
    have e : ∀ ζ, 𝔈 (rotFundamentalSolution (sJSpin n) (𝔢 ζ - Y) * rotNormal D (sJSpin n) ζ * f ζ) =
        spinAdCoord (sJSpin n) (𝔈 (fundamentalSolution _ (𝔢 ζ - Y) * cliffordNormal D ζ *
          spinAd (star (sJSpin n)) (f ζ))) := fun ζ => by
      rw [spinAdCoord_apply, spinAd_mul, spinAd_mul, spinAd_spinAd_star]; rfl
    simp_rw [e]
    rw [ContinuousLinearEquiv.integral_comp_comm, hypersurfaceCauchy]
    apply (𝔈).injective
    rw [LinearEquiv.apply_symm_apply, ← spinAdCoord_apply, LinearEquiv.apply_symm_apply]
  simp only [reF, imF, cCauchyBJ, hIntegral, complexifyRe_cplx, complexifyIm_cplx,
    complexifyRe_one_tmul_mul, complexifyIm_one_tmul_mul]
  exact ⟨key _, key _⟩

private theorem eq_cplx_apply (u : 𝔼 → 𝔸) (Y : 𝔼) : u Y = cplx (reF u Y) (imF u Y) :=
  (cplx_re_im (u Y)).symm

/-- **`C_{∂B}[g]` is a polynomial in the ball** for a polynomial `g`. -/
private theorem exists_cCauchyB_eq {g : 𝔼 → 𝔸} (hg : g ∈ hermPolyFun n) :
    ∃ q ∈ hermPolyFun n, ∀ Y ∈ domainInner 𝔹, cCauchyB 𝔹 g Y = q Y := by
  obtain ⟨P, hP⟩ := hg.1
  obtain ⟨Q, hQ⟩ := hg.2
  obtain ⟨P', -, hP'⟩ := exists_hypersurfaceCauchy_unitBallDomain_eq (n := n + 1 + n) (by omega) P
  obtain ⟨Q', -, hQ'⟩ := exists_hypersurfaceCauchy_unitBallDomain_eq (n := n + 1 + n) (by omega) Q
  refine ⟨fun x => cplx (ℜ P' x) (ℜ Q' x),
    cplx_mem_hermPolyFun (realize_mem_realPolyFun P') (realize_mem_realPolyFun Q'), fun Y hY => ?_⟩
  rw [eq_cplx_apply (cCauchyB 𝔹 g) Y, (reF_cCauchyB 𝔹 g Y).1, (reF_cCauchyB 𝔹 g Y).2, ← hP, ← hQ,
    hP' Y hY, hQ' Y hY]

/-- **`C|_{∂B}[g]` is a polynomial in the ball** for a polynomial `g`. -/
private theorem exists_cCauchyBJ_eq {g : 𝔼 → 𝔸} (hg : g ∈ hermPolyFun n) :
    ∃ q ∈ hermPolyFun n, ∀ Y ∈ domainInner 𝔹, cCauchyBJ 𝔹 g Y = q Y := by
  obtain ⟨P, hP⟩ := spinAd_comp_mem_realPolyFun (star (sJSpin n)) hg.1
  obtain ⟨Q, hQ⟩ := spinAd_comp_mem_realPolyFun (star (sJSpin n)) hg.2
  obtain ⟨P', -, hP'⟩ := exists_hypersurfaceCauchy_unitBallDomain_eq (n := n + 1 + n) (by omega) P
  obtain ⟨Q', -, hQ'⟩ := exists_hypersurfaceCauchy_unitBallDomain_eq (n := n + 1 + n) (by omega) Q
  refine ⟨fun x => cplx (spinAd (sJSpin n) (ℜ P' x)) (spinAd (sJSpin n) (ℜ Q' x)),
    cplx_mem_hermPolyFun (spinAd_comp_mem_realPolyFun _ (realize_mem_realPolyFun P'))
      (spinAd_comp_mem_realPolyFun _ (realize_mem_realPolyFun Q')), fun Y hY => ?_⟩
  have eP : (fun ζ => spinAd (star (sJSpin n)) (reF g (𝔢 ζ))) = fun ζ => ℜ P (𝔢 ζ) := by
    funext ζ; rw [hP]
  have eQ : (fun ζ => spinAd (star (sJSpin n)) (imF g (𝔢 ζ))) = fun ζ => ℜ Q (𝔢 ζ) := by
    funext ζ; rw [hQ]
  rw [eq_cplx_apply (cCauchyBJ 𝔹 g) Y, (reF_cCauchyBJ 𝔹 g Y).1, (reF_cCauchyBJ 𝔹 g Y).2, eP, eQ,
    hP' Y hY, hQ' Y hY]

/-! ## The Teodorescu transforms of polynomials -/

/-- `∂_X` is onto the `ℂ_{2n}`-valued polynomial functions. -/
private theorem exists_cDirac_eq {u : 𝔼 → 𝔸} (hu : u ∈ hermPolyFun n) :
    ∃ g ∈ hermPolyFun n, cDirac g = u := by
  obtain ⟨g₁, hg₁, e₁⟩ := exists_smoothDirac_eq_realPolyFun hu.1
  obtain ⟨g₂, hg₂, e₂⟩ := exists_smoothDirac_eq_realPolyFun hu.2
  refine ⟨fun x => cplx (g₁ x) (g₂ x), cplx_mem_hermPolyFun hg₁ hg₂, ?_⟩
  have h₁ : reF (fun x => cplx (g₁ x) (g₂ x)) = g₁ := by funext x; simp [reF]
  have h₂ : imF (fun x => cplx (g₁ x) (g₂ x)) = g₂ := by funext x; simp [imF]
  funext x
  rw [cDirac, h₁, h₂, e₁, e₂, ← eq_cplx_apply]

/-- `∂_{X|}` is onto the `ℂ_{2n}`-valued polynomial functions. -/
private theorem exists_cDiracJ_eq {u : 𝔼 → 𝔸} (hu : u ∈ hermPolyFun n) :
    ∃ g ∈ hermPolyFun n, cDiracJ g = u := by
  obtain ⟨g₁, hg₁, e₁⟩ := exists_rotDirac_eq (sJSpin n) hu.1
  obtain ⟨g₂, hg₂, e₂⟩ := exists_rotDirac_eq (sJSpin n) hu.2
  refine ⟨fun x => cplx (g₁ x) (g₂ x), cplx_mem_hermPolyFun hg₁ hg₂, ?_⟩
  have h₁ : reF (fun x => cplx (g₁ x) (g₂ x)) = g₁ := by funext x; simp [reF]
  have h₂ : imF (fun x => cplx (g₁ x) (g₂ x)) = g₂ := by funext x; simp [imF]
  funext x
  rw [cDiracJ, h₁, h₂, e₁, e₂, ← eq_cplx_apply]

/-- **`T_B[u]` is a polynomial in the ball** for a polynomial `u`. -/
private theorem exists_cTeod_eq {u : 𝔼 → 𝔸} (hu : u ∈ hermPolyFun n) :
    ∃ q ∈ hermPolyFun n, ∀ Y ∈ domainInner 𝔹, cTeod (domainInner 𝔹) u Y = q Y := by
  obtain ⟨g, hg, rfl⟩ := exists_cDirac_eq hu
  obtain ⟨q, hq, hCq⟩ := exists_cCauchyB_eq hg
  refine ⟨g - q, (hermPolyFun n).sub_mem hg hq, fun Y hY => ?_⟩
  have h := cCauchyB_add_cTeod isOpen_univ closure_domainInner_subset_univ
    (partsContDiffOn_of_mem_hermPolyFun hg univ) hY
  rw [hCq Y hY] at h
  rw [Pi.sub_apply, ← h]; abel

/-- **`T|_B[u]` is a polynomial in the ball** for a polynomial `u`. -/
private theorem exists_cTeodJ_eq {u : 𝔼 → 𝔸} (hu : u ∈ hermPolyFun n) :
    ∃ q ∈ hermPolyFun n, ∀ Y ∈ domainInner 𝔹, cTeodJ (domainInner 𝔹) u Y = q Y := by
  obtain ⟨g, hg, rfl⟩ := exists_cDiracJ_eq hu
  obtain ⟨q, hq, hCq⟩ := exists_cCauchyBJ_eq hg
  refine ⟨g - q, (hermPolyFun n).sub_mem hg hq, fun Y hY => ?_⟩
  have h := cCauchyBJ_add_cTeodJ isOpen_univ closure_domainInner_subset_univ
    (partsContDiffOn_of_mem_hermPolyFun hg univ) hY
  rw [hCq Y hY] at h
  rw [Pi.sub_apply, ← h]; abel

/-- **The matrix Teodorescu transform `T_B` of a polynomial matrix function is a polynomial in the
ball** ([ABBDeSMS14, §3 (ii)] on `B`). -/
theorem exists_hermMatTeod_eq {g₁ g₂ : 𝔼 → 𝔸} (hg₁ : g₁ ∈ hermPolyFun n)
    (hg₂ : g₂ ∈ hermPolyFun n) :
    ∃ q₁ ∈ hermPolyFun n, ∃ q₂ ∈ hermPolyFun n, ∀ Y ∈ domainInner 𝔹,
      (hermMatTeod (domainInner 𝔹) g₁ g₂).1 Y = q₁ Y ∧
        (hermMatTeod (domainInner 𝔹) g₁ g₂).2 Y = q₂ Y := by
  obtain ⟨a₁, ha₁, ea₁⟩ := exists_cTeod_eq hg₁
  obtain ⟨b₁, hb₁, eb₁⟩ := exists_cTeodJ_eq hg₁
  obtain ⟨a₂, ha₂, ea₂⟩ := exists_cTeod_eq hg₂
  obtain ⟨b₂, hb₂, eb₂⟩ := exists_cTeodJ_eq hg₂
  refine ⟨hermConst n • (-a₁ - Complex.I • b₁) + hermConst n • (a₂ - Complex.I • b₂), ?_,
    hermConst n • (a₁ - Complex.I • b₁) + hermConst n • (-a₂ - Complex.I • b₂), ?_,
    fun Y hY => ⟨?_, ?_⟩⟩
  · exact (hermPolyFun n).add_mem ((hermPolyFun n).smul_mem _ ((hermPolyFun n).sub_mem
      ((hermPolyFun n).neg_mem ha₁) ((hermPolyFun n).smul_mem _ hb₁))) ((hermPolyFun n).smul_mem _
      ((hermPolyFun n).sub_mem ha₂ ((hermPolyFun n).smul_mem _ hb₂)))
  · exact (hermPolyFun n).add_mem ((hermPolyFun n).smul_mem _ ((hermPolyFun n).sub_mem
      ha₁ ((hermPolyFun n).smul_mem _ hb₁))) ((hermPolyFun n).smul_mem _
      ((hermPolyFun n).sub_mem ((hermPolyFun n).neg_mem ha₂) ((hermPolyFun n).smul_mem _ hb₂)))
  · simp only [hermMatTeod, hermTeod₁, hermTeod₂, ea₁ Y hY, eb₁ Y hY, ea₂ Y hY, eb₂ Y hY]
    simp
  · simp only [hermMatTeod, hermTeod₁, hermTeod₂, ea₁ Y hY, eb₁ Y hY, ea₂ Y hY, eb₂ Y hY]
    simp

/-- **The matrix Dirac operator** `𝒟_{(Z,Z†)}` on first rows of circulant matrix functions. -/
def hermMatDirac (g : (𝔼 → 𝔸) × (𝔼 → 𝔸)) : (𝔼 → 𝔸) × (𝔼 → 𝔸) :=
  (fun x => hDiracZ g.1 x + hDiracZDagger g.2 x, fun x => hDiracZDagger g.1 x + hDiracZ g.2 x)

private theorem hermMatDirac_mem {g : (𝔼 → 𝔸) × (𝔼 → 𝔸)} (h₁ : g.1 ∈ hermPolyFun n)
    (h₂ : g.2 ∈ hermPolyFun n) :
    (hermMatDirac g).1 ∈ hermPolyFun n ∧ (hermMatDirac g).2 ∈ hermPolyFun n :=
  ⟨(hermPolyFun n).add_mem (hDiracZ_mem_hermPolyFun h₁) (hDiracZDagger_mem_hermPolyFun h₂),
    (hermPolyFun n).add_mem (hDiracZDagger_mem_hermPolyFun h₁) (hDiracZ_mem_hermPolyFun h₂)⟩

/-- **The Borel–Pompeiu formula on the ball** for polynomial matrix functions
([ABBDeSMS14, Theorem 2]): `C_{∂B}[G] = c G − T_B[𝒟G]` in `B`, `c = (−1)^{n(n+1)/2}(2i)ⁿ`. -/
theorem matrixCauchy_eq_sub_hermMatTeod {g₁ g₂ : 𝔼 → 𝔸} (hg₁ : g₁ ∈ hermPolyFun n)
    (hg₂ : g₂ ∈ hermPolyFun n) {Y : 𝔼} (hY : Y ∈ domainInner 𝔹) :
    matrixCauchy 𝔹 (fun ζ => g₁ (𝔢 ζ)) (fun ζ => g₂ (𝔢 ζ)) Y =
      (hermConst n • g₁ Y - (hermMatTeod (domainInner 𝔹) (hermMatDirac (g₁, g₂)).1
          (hermMatDirac (g₁, g₂)).2).1 Y,
        hermConst n • g₂ Y - (hermMatTeod (domainInner 𝔹) (hermMatDirac (g₁, g₂)).1
          (hermMatDirac (g₁, g₂)).2).2 Y) := by
  have h := hermCauchyPompeiu_inner hY isOpen_univ closure_domainInner_subset_univ
    (partsContDiffOn_of_mem_hermPolyFun hg₁ univ) (partsContDiffOn_of_mem_hermPolyFun hg₂ univ)
  obtain ⟨d₁, d₂⟩ := hermMatDirac_mem (g := (g₁, g₂)) hg₁ hg₂
  obtain ⟨t₁, t₂⟩ := hermMatTeod_eq_integral (D := 𝔹) closure_domainInner_subset_univ
    (cCont_of_mem_hermPolyFun d₁ univ) (cCont_of_mem_hermPolyFun d₂ univ) Y
  simp only [hermMatDirac] at t₁ t₂ ⊢
  rw [t₁, t₂, sub_neg_eq_add, sub_neg_eq_add, eq_add_of_sub_eq h]
  rfl

/-- **The matrix Cauchy integral `C_{∂B}` of a polynomial matrix function is a polynomial in the
ball.** -/
theorem exists_matrixCauchy_eq {g₁ g₂ : 𝔼 → 𝔸} (hg₁ : g₁ ∈ hermPolyFun n)
    (hg₂ : g₂ ∈ hermPolyFun n) :
    ∃ q₁ ∈ hermPolyFun n, ∃ q₂ ∈ hermPolyFun n, ∀ Y ∈ domainInner 𝔹,
      matrixCauchy 𝔹 (fun ζ => g₁ (𝔢 ζ)) (fun ζ => g₂ (𝔢 ζ)) Y = (q₁ Y, q₂ Y) := by
  obtain ⟨d₁, d₂⟩ := hermMatDirac_mem (g := (g₁, g₂)) hg₁ hg₂
  obtain ⟨t₁, ht₁, t₂, ht₂, et⟩ := exists_hermMatTeod_eq d₁ d₂
  refine ⟨hermConst n • g₁ - t₁, (hermPolyFun n).sub_mem ((hermPolyFun n).smul_mem _ hg₁) ht₁,
    hermConst n • g₂ - t₂, (hermPolyFun n).sub_mem ((hermPolyFun n).smul_mem _ hg₂) ht₂,
    fun Y hY => ?_⟩
  rw [matrixCauchy_eq_sub_hermMatTeod hg₁ hg₂ hY, (et Y hY).1, (et Y hY).2]
  rfl

end CliffordAnalysis
