/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.CKSmooth.Exponential
public import CliffordAnalysis.Polynomial.CliffordHStar

/-!
# The exponential and the geometric series as monogenic plane waves; right monogenicity

For `t ≠ 0` let `ζ = ⟨x, t⟩ − x₀ t` (`planeWaveVariable_eq`), the image under `ψ_u`, `u = t/|t|`, of
`w = ⟨x, t⟩ + i x₀ |t|`.  Since `ψ_u` is a continuous homomorphism of real algebras, power series
in `w` become power series in `ζ`:

* `exp(x, t) = ∑ₖ ζᵏ / k! = e^{⟨x, t⟩} (cos(x₀ |t|) − sin(x₀ |t|) t/|t|)` [BDS82, 15.7.6, p. 131]
  (`hasSum_expPlaneWave`, `expPlaneWave_eq`), the monogenic exponential `expPlaneWave` of
  `CKSmooth/PlaneWave.lean`;
* `∑ₖ ζᵏ = (1 − ζ)⁻¹ = ((1 − ⟨x, t⟩) − x₀ t) / ((1 − ⟨x, t⟩)² + x₀² |t|²)` for
  `⟨x, t⟩² + x₀² |t|² < 1` [BDS82, 15.7.7, pp. 131–132]
  (`hasSum_geomPlaneWave`, `geomPlaneWave_eq`), a function monogenic wherever `w ≠ 1`, that is off
  `{x₀ = 0, ⟨x, t⟩ = 1}` (`smoothCKDirac_geomPlaneWave`).

Each `ζᵏ` is the plane wave of `wᵏ`, a homogeneous monogenic polynomial; the sums are taken in
the coordinates `euclideanCliffordCoordinateEquiv`, the Clifford algebra carrying no topology of
its own here.  The source also calls both functions right entire, resp. right monogenic
(`smoothCKRightDirac_expPlaneWave`, `smoothCKRightDirac_geomPlaneWave`): every plane wave is right
monogenic too [Som88, §1, p. 104] (`smoothCKRightDirac_monogenicPlaneWave`), its values being
fixed by reversion, so that `(∂₀ + D_r) F = ((∂₀ + D) F)^†` (`smoothCKRightDirac_eq_reverse`).
So are the plane-wave powers `p^α_θ = ψ_u(e^{iαθ} (e^{−iθ} w)^α)` off their cut [Som88, §1, p. 105]
(`planeWavePow`, `smoothCKDirac_planeWavePow`), which for integer exponents are `ζᵏ`
(`planeWavePow_natCast`).
-/

@[expose] public section

noncomputable section

open Complex

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-- The plane-wave variable `w = ⟨x, t⟩ + i x₀ |t|` of a direction `t ≠ 0`. -/
def planeWaveArg {t : 𝔼} (ht : t ≠ 0) (p : ℝ × EuclideanPoint n) : ℂ :=
  ((‖t‖ : ℝ) : ℂ) * planeWaveCoord (unitSphereNormalize ht) p

/-- `ψ_u` in coordinates, as a real-linear map `ℂ → ℝ^{2ⁿ}`; continuous, `ℂ` being
finite-dimensional. -/
def planeWaveCoordMap (ω : unitSphere n) : ℂ →ₗ[ℝ] EuclideanCliffordCoordinates n :=
  (euclideanCliffordCoordinateEquiv n).toLinearMap ∘ₗ (planeWaveHom ω).toLinearMap

/-- `ζ = ψ_u(w) = ⟨x, t⟩ − x₀ t`, the source's `⟨x, a⟩ e₀ − x₀ a`. -/
theorem planeWaveVariable_eq {t : 𝔼} (ht : t ≠ 0) (p : ℝ × EuclideanPoint n) :
    planeWaveHom (unitSphereNormalize ht) (planeWaveArg ht p) =
      algebraMap ℝ (EuclideanCliffordAlgebra n) (∑ j, p.2 j * euclideanSpaceEquiv n t j) -
        p.1 • CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n t) := by
  have h0 : (‖t‖ : ℝ) ≠ 0 := norm_ne_zero_iff.2 ht
  rw [planeWaveHom_apply, planeWaveArg, norm_mul_planeWaveCoord_unitSphereNormalize]
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero,
    add_zero, add_im, mul_im, zero_add]
  congr 1
  rw [unitSphereNormalize, map_smul, map_smul, smul_smul]
  congr 1
  field_simp

/-- **The exponential as a power series in `ζ`** [BDS82, 15.7.6, p. 131]:
`exp(x, t) = ∑ₖ ζᵏ / k!`, in coordinates. -/
theorem hasSum_expPlaneWave {t : 𝔼} (ht : t ≠ 0) (p : ℝ × EuclideanPoint n) :
    HasSum (fun k : ℕ => euclideanCliffordCoordinateEquiv n
        (((k.factorial : ℝ)⁻¹) • planeWaveHom (unitSphereNormalize ht) (planeWaveArg ht p) ^ k))
      (euclideanCliffordCoordinateEquiv n (expPlaneWave ht p)) := by
  have h := (NormedSpace.expSeries_div_hasSum_exp (planeWaveArg ht p)).map
    (planeWaveCoordMap (unitSphereNormalize ht))
    (LinearMap.continuous_of_finiteDimensional _)
  rw [← Complex.exp_eq_exp_ℂ] at h
  convert h using 1
  funext k
  simp only [Function.comp_apply, planeWaveCoordMap, LinearMap.coe_comp,
    LinearEquiv.coe_coe, AlgHom.toLinearMap_apply]
  · congr 1
    rw [div_eq_inv_mul, ← ofReal_natCast, ← ofReal_inv, ← real_smul, map_smul, map_pow]
  · rfl

/-- **The closed form of the exponential** [BDS82, 15.7.6, p. 131]:
`exp(x, t) = e^{⟨x, t⟩} (cos(x₀ |t|) − sin(x₀ |t|) t/|t|)`. -/
theorem expPlaneWave_eq {t : 𝔼} (ht : t ≠ 0) (p : ℝ × EuclideanPoint n) :
    expPlaneWave ht p =
      Real.exp (∑ j, p.2 j * euclideanSpaceEquiv n t j) •
        (algebraMap ℝ (EuclideanCliffordAlgebra n) (Real.cos (p.1 * ‖t‖)) -
          (Real.sin (p.1 * ‖t‖) * ‖t‖⁻¹) •
            CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n t)) := by
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = ∑ j, p.2 j * euclideanSpaceEquiv n t j := ⟨_, rfl⟩
  rw [← ha, expPlaneWave, norm_mul_planeWaveCoord_unitSphereNormalize, ← ha, planeWaveHom_apply,
    exp_re, exp_im]
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero,
    add_zero, add_im, mul_im, zero_add]
  rw [unitSphereNormalize, map_smul, map_smul, smul_smul, smul_sub, smul_smul,
    Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one (Real.cos _), smul_smul]
  congr 2
  ring

/-- **The geometric plane wave** `ψ_u((1 − w)⁻¹)` [BDS82, 15.7.7, pp. 131–132]. -/
def geomPlaneWave {t : 𝔼} (ht : t ≠ 0) (p : ℝ × EuclideanPoint n) : EuclideanCliffordAlgebra n :=
  planeWaveHom (unitSphereNormalize ht) (1 - planeWaveArg ht p)⁻¹

/-- **The geometric plane wave is monogenic** wherever `w ≠ 1`. -/
theorem smoothCKDirac_geomPlaneWave {t : 𝔼} (ht : t ≠ 0) {p : ℝ × EuclideanPoint n}
    (hp : planeWaveArg ht p ≠ 1) : smoothCKDirac (geomPlaneWave ht) p = 0 :=
  smoothCKDirac_monogenicPlaneWave_of_ne_zero ht (f := fun z => (1 - z)⁻¹)
    ((differentiableAt_const _).sub differentiableAt_id |>.inv (sub_ne_zero.mpr hp.symm))

/-- `|w|² = ⟨x, t⟩² + x₀² |t|²`. -/
theorem normSq_planeWaveArg {t : 𝔼} (ht : t ≠ 0) (p : ℝ × EuclideanPoint n) :
    normSq (planeWaveArg ht p) = (∑ j, p.2 j * euclideanSpaceEquiv n t j) ^ 2 +
      (p.1 * ‖t‖) ^ 2 := by
  rw [planeWaveArg, norm_mul_planeWaveCoord_unitSphereNormalize, normSq_add_mul_I]

/-- **The geometric series in `ζ`** [BDS82, 15.7.7, p. 131]: for
`⟨x, t⟩² + x₀² |t|² < 1`, `∑ₖ ζᵏ` converges to the geometric plane wave, in coordinates. -/
theorem hasSum_geomPlaneWave {t : 𝔼} (ht : t ≠ 0) {p : ℝ × EuclideanPoint n}
    (hp : (∑ j, p.2 j * euclideanSpaceEquiv n t j) ^ 2 + (p.1 * ‖t‖) ^ 2 < 1) :
    HasSum (fun k : ℕ => euclideanCliffordCoordinateEquiv n
        (planeWaveHom (unitSphereNormalize ht) (planeWaveArg ht p) ^ k))
      (euclideanCliffordCoordinateEquiv n (geomPlaneWave ht p)) := by
  have hw : ‖planeWaveArg ht p‖ < 1 := by
    rw [← normSq_planeWaveArg ht, ← Complex.sq_norm] at hp
    exact (sq_lt_one_iff₀ (norm_nonneg _)).mp hp
  have h := (hasSum_geometric_of_norm_lt_one hw).map
    (planeWaveCoordMap (unitSphereNormalize ht))
    (LinearMap.continuous_of_finiteDimensional _)
  convert h using 1
  funext k
  simp only [Function.comp_apply, planeWaveCoordMap, LinearMap.coe_comp,
    LinearEquiv.coe_coe, AlgHom.toLinearMap_apply, map_pow]
  rfl

/-- **The closed form** [BDS82, 15.7.7, p. 132]: the geometric plane wave is
`(1 − ζ)⁻¹ = ((1 − ⟨x, t⟩) − x₀ t) / ((1 − ⟨x, t⟩)² + x₀² |t|²)`. -/
theorem geomPlaneWave_eq {t : 𝔼} (ht : t ≠ 0) (p : ℝ × EuclideanPoint n) :
    geomPlaneWave ht p =
      ((1 - ∑ j, p.2 j * euclideanSpaceEquiv n t j) ^ 2 + (p.1 * ‖t‖) ^ 2)⁻¹ •
        (algebraMap ℝ (EuclideanCliffordAlgebra n) (1 - ∑ j, p.2 j * euclideanSpaceEquiv n t j) -
          p.1 • CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n t)) := by
  have h0 : (‖t‖ : ℝ) ≠ 0 := norm_ne_zero_iff.2 ht
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = ∑ j, p.2 j * euclideanSpaceEquiv n t j := ⟨_, rfl⟩
  rw [← ha, geomPlaneWave, planeWaveHom_apply, planeWaveArg,
    norm_mul_planeWaveCoord_unitSphereNormalize, ← ha]
  have hz : (1 : ℂ) - ((a : ℂ) + ((p.1 * ‖t‖ : ℝ) : ℂ) * I) =
      ((1 - a : ℝ) : ℂ) + ((-(p.1 * ‖t‖) : ℝ) : ℂ) * I := by
    push_cast
    ring
  rw [hz, inv_re, inv_im, normSq_add_mul_I]
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero,
    add_zero, add_im, mul_im, zero_add, neg_sq]
  rw [unitSphereNormalize, map_smul, map_smul, smul_smul, smul_sub, smul_smul,
    Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one (1 - a), smul_smul]
  congr 2
  · ring
  · field_simp

/-! ## Right monogenicity -/

/-- Reversion in coordinates: the coefficient of `e_S` is multiplied by `(−1)^{|S|(|S|−1)/2}`. -/
theorem euclideanCliffordCoordinateEquiv_reverse (x : EuclideanCliffordAlgebra n)
    (S : Finset (Fin n)) :
    euclideanCliffordCoordinateEquiv n (CliffordAlgebra.reverse x) S =
      (-1 : ℝ) ^ (S.card * (S.card - 1) / 2) * euclideanCliffordCoordinateEquiv n x S := by
  classical
  have h : CliffordAlgebra.reverse x = ∑ T, ((-1 : ℝ) ^ (T.card * (T.card - 1) / 2) *
      (euclideanCliffordBasis n).repr x T) • euclideanCliffordBasis n T := by
    conv_lhs => rw [← (euclideanCliffordBasis n).sum_repr x]
    rw [map_sum]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [map_smul, euclideanCliffordBasis_eq_monomial, reverse_euclideanCliffordMonomial, smul_smul,
      ← euclideanCliffordBasis_eq_monomial, mul_comm]
  rw [h]
  simp [euclideanCliffordCoordinateEquiv, Pi.single_apply, mul_ite]

/-- `∂₀` commutes with reversion, which acts diagonally on the coordinates. -/
theorem smoothCKTimeDerivative_reverse (F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n)
    (p : ℝ × EuclideanPoint n) :
    smoothCKTimeDerivative (fun q => CliffordAlgebra.reverse (F q)) p =
      CliffordAlgebra.reverse (smoothCKTimeDerivative F p) := by
  apply (euclideanCliffordCoordinateEquiv n).injective
  funext S
  rw [euclideanCliffordCoordinateEquiv_reverse]
  simp only [smoothCKTimeDerivative, LinearEquiv.apply_symm_apply,
    euclideanCliffordCoordinateEquiv_reverse]
  exact deriv_const_mul_field _

/-- For `F` with reversion-fixed values, `(∂₀ + D_r) F = ((∂₀ + D) F)^†`. -/
theorem smoothCKRightDirac_eq_reverse {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    {p : ℝ × EuclideanPoint n} (hrev : ∀ q, CliffordAlgebra.reverse (F q) = F q)
    (hd : DifferentiableAt ℝ (cliffordCoordinates fun x => F (p.1, x)) p.2) :
    smoothCKRightDirac F p = CliffordAlgebra.reverse (smoothCKDirac F p) := by
  have hF : (fun q => CliffordAlgebra.reverse (F q)) = F := funext hrev
  have hs : smoothReverse (fun x => F (p.1, x)) = fun x => F (p.1, x) :=
    funext fun x => hrev _
  rw [smoothCKRightDirac, smoothRightDirac_apply_eq_reverse hd, hs, smoothCKDirac, map_add,
    ← smoothCKTimeDerivative_reverse, hF]
  rfl

/-- Plane-wave values `a − b u` are fixed by reversion. -/
theorem reverse_planeWaveHom (ω : unitSphere n) (z : ℂ) :
    CliffordAlgebra.reverse (planeWaveHom ω z) = planeWaveHom ω z := by
  rw [planeWaveHom_apply, map_sub, map_smul, CliffordAlgebra.reverse_ι,
    CliffordAlgebra.reverse.commutes]

/-- **Plane waves are right monogenic** [Som88, §1, p. 104]: for `f` complex differentiable at
`⟨x, t⟩ + i x₀`, `F = ψ_t(f(⟨x, t⟩ + i x₀))` satisfies `(∂₀ + D_r) F = 0` there; its values lie in
the commutative algebra spanned by `1` and `t`, fixed by reversion. -/
theorem smoothCKRightDirac_monogenicPlaneWave (ω : unitSphere n) {f : ℂ → ℂ}
    {p : ℝ × EuclideanPoint n} (hf : DifferentiableAt ℂ f (planeWaveCoord ω p)) :
    smoothCKRightDirac (fun q => planeWaveHom ω (f (planeWaveCoord ω q))) p = 0 := by
  obtain ⟨F, hF⟩ : ∃ F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n,
      F = fun q => planeWaveHom ω (f (planeWaveCoord ω q)) := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : EuclideanPoint n → ℂ, g = fun x => f (planeWaveCoord ω (p.1, x)) :=
    ⟨_, rfl⟩
  have hz : DifferentiableAt ℝ (fun x : EuclideanPoint n => planeWaveCoord ω (p.1, x)) p.2 :=
    (planeWaveCoord ω).differentiableAt.comp p.2
      ((differentiableAt_const _).prodMk differentiableAt_id)
  have h1 : DifferentiableAt ℝ g p.2 := hg ▸ (hf.restrictScalars ℝ).comp p.2 hz
  have hcoord : cliffordCoordinates (fun x => F (p.1, x)) =
      fun x => LinearMap.toContinuousLinearMap (planeWaveCoordMap ω) (g x) := by
    rw [hF, hg]
    rfl
  have hd : DifferentiableAt ℝ (cliffordCoordinates fun x => F (p.1, x)) p.2 := by
    rw [hcoord]
    exact (LinearMap.toContinuousLinearMap (planeWaveCoordMap ω)).differentiableAt.comp p.2 h1
  have hrev : ∀ q, CliffordAlgebra.reverse (F q) = F q := fun q => by
    rw [hF]
    exact reverse_planeWaveHom ω _
  rw [← hF, smoothCKRightDirac_eq_reverse hrev hd, hF, smoothCKDirac_monogenicPlaneWave ω hf,
    map_zero]

/-- Right monogenic plane waves for any `t ≠ 0`, as in
`smoothCKDirac_monogenicPlaneWave_of_ne_zero`. -/
theorem smoothCKRightDirac_monogenicPlaneWave_of_ne_zero {t : 𝔼} (ht : t ≠ 0) {f : ℂ → ℂ}
    {p : ℝ × EuclideanPoint n}
    (hf : DifferentiableAt ℂ f (((‖t‖ : ℝ) : ℂ) * planeWaveCoord (unitSphereNormalize ht) p)) :
    smoothCKRightDirac (fun q => planeWaveHom (unitSphereNormalize ht)
      (f (((‖t‖ : ℝ) : ℂ) * planeWaveCoord (unitSphereNormalize ht) q))) p = 0 :=
  smoothCKRightDirac_monogenicPlaneWave _ (f := fun w => f (((‖t‖ : ℝ) : ℂ) * w))
    (hf.comp _ ((differentiableAt_id).const_mul _))

/-- **The exponential is right monogenic** [BDS82, 15.7.6, p. 131]: right entire. -/
theorem smoothCKRightDirac_expPlaneWave {t : 𝔼} (ht : t ≠ 0) (p : ℝ × EuclideanPoint n) :
    smoothCKRightDirac (expPlaneWave ht) p = 0 :=
  smoothCKRightDirac_monogenicPlaneWave_of_ne_zero ht (f := Complex.exp)
    (Complex.differentiableAt_exp)

/-- **The geometric plane wave is right monogenic** wherever `w ≠ 1` [BDS82, 15.7.7, p. 132]. -/
theorem smoothCKRightDirac_geomPlaneWave {t : 𝔼} (ht : t ≠ 0) {p : ℝ × EuclideanPoint n}
    (hp : planeWaveArg ht p ≠ 1) : smoothCKRightDirac (geomPlaneWave ht) p = 0 :=
  smoothCKRightDirac_monogenicPlaneWave_of_ne_zero ht (f := fun z => (1 - z)⁻¹)
    ((differentiableAt_const _).sub differentiableAt_id |>.inv (sub_ne_zero.mpr hp.symm))

/-! ## Plane-wave powers [Som88, §1, p. 105] -/

/-- **The plane-wave power** `p^α_θ` [Som88, §1, p. 105]: `ψ_u(e^{iαθ} (e^{−iθ} w)^α)`, the
branch of `w^α` whose cut is the ray `arg w = θ − π`, for `w = ⟨x, t⟩ + i x₀ |t|`. -/
def planeWavePow {t : 𝔼} (ht : t ≠ 0) (α : ℂ) (θ : ℝ) (p : ℝ × EuclideanPoint n) :
    EuclideanCliffordAlgebra n :=
  planeWaveHom (unitSphereNormalize ht)
    (Complex.exp (α * (θ * I)) * (Complex.exp (-(θ * I)) * planeWaveArg ht p) ^ α)

/-- The branch is holomorphic off its cut. -/
theorem differentiableAt_planeWavePow_branch (α : ℂ) (θ : ℝ) {w : ℂ}
    (hw : Complex.exp (-(θ * I)) * w ∈ slitPlane) :
    DifferentiableAt ℂ
      (fun z => Complex.exp (α * (θ * I)) * (Complex.exp (-(θ * I)) * z) ^ α) w :=
  (((differentiableAt_id).const_mul _).cpow_const hw).const_mul _

/-- **Plane-wave powers are left and right monogenic off their cut** [Som88, §1, p. 105]: where
`e^{−iθ} w` lies off `(−∞, 0]`, `(∂₀ + D) p^α_θ = 0` and `(∂₀ + D_r) p^α_θ = 0`. -/
theorem smoothCKDirac_planeWavePow {t : 𝔼} (ht : t ≠ 0) (α : ℂ) (θ : ℝ)
    {p : ℝ × EuclideanPoint n} (hp : Complex.exp (-(θ * I)) * planeWaveArg ht p ∈ slitPlane) :
    smoothCKDirac (planeWavePow ht α θ) p = 0 ∧ smoothCKRightDirac (planeWavePow ht α θ) p = 0 := by
  obtain ⟨g, hg⟩ : ∃ g : ℂ → ℂ,
      g = fun z => Complex.exp (α * (θ * I)) * (Complex.exp (-(θ * I)) * z) ^ α := ⟨_, rfl⟩
  have hF : planeWavePow ht α θ = fun q => planeWaveHom (unitSphereNormalize ht)
      (g (((‖t‖ : ℝ) : ℂ) * planeWaveCoord (unitSphereNormalize ht) q)) := by
    rw [hg]
    rfl
  have hd : DifferentiableAt ℂ g
      (((‖t‖ : ℝ) : ℂ) * planeWaveCoord (unitSphereNormalize ht) p) := by
    rw [hg]
    exact differentiableAt_planeWavePow_branch α θ hp
  rw [hF]
  exact ⟨smoothCKDirac_monogenicPlaneWave_of_ne_zero ht hd,
    smoothCKRightDirac_monogenicPlaneWave_of_ne_zero ht hd⟩

/-- **For integer exponents every branch is `ζᵏ`** [Som88, §1, p. 105]:
`p^k_θ = (⟨x, t⟩ − x₀ t)ᵏ`. -/
theorem planeWavePow_natCast {t : 𝔼} (ht : t ≠ 0) (k : ℕ) (θ : ℝ) (p : ℝ × EuclideanPoint n) :
    planeWavePow ht k θ p =
      (algebraMap ℝ (EuclideanCliffordAlgebra n) (∑ j, p.2 j * euclideanSpaceEquiv n t j) -
        p.1 • CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n t)) ^ k := by
  rw [← planeWaveVariable_eq, ← map_pow, planeWavePow, Complex.cpow_natCast, mul_pow,
    ← mul_assoc, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  rw [show (k : ℂ) * (θ * I) + (k : ℂ) * -(θ * I) = 0 by ring, Complex.exp_zero, one_mul]

end CliffordAnalysis
