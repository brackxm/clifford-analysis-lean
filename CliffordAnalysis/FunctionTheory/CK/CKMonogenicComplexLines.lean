/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.CK.CKMonogenicExistenceDomains

/-!
# Monogenic functions with values in a complex line of `Cl_{0,n}`

[DBP, §4, after Definition 4.3, p. 57]: an element `J ∈ Cl_{0,n}` with `J² = −1` and `J̄ = −J`
(a generator `eᵢ`, a bivector `eᵢeⱼ`, `i ≠ j`, or `(e₁ + ⋯ + eₙ)/√n`) spans with `1` a copy of `ℂ`,
`a + ib ↦ a + bJ` (`ckComplexEmbed`), on which `|·| = 2^{−n/2}|·|₀` is the modulus
(`ckUnitNorm_ckComplexEmbed`). For a function `F = a + bJ` with real `a`, `b`:

* `D F = ∂₀F + ∑ eᵢ ∂ᵢF`, and `D(F²) = (D F)·2F`, the line being commutative
  (`ckPointDirac_ckComplexEmbed_mul`); so the powers `F^{2ᵏ}` of a monogenic `F` are monogenic,
  and `F ∈ ₂M(Ω)` (`mem_ckSquareMonogenicFamily_of_ckComplexEmbed`);
* hence the examples of `₂M(Ω)` of [DBP, p. 57]: `f e₀ + g eᵢ`
  (`mem_ckSquareMonogenicFamily_generator`), `f e₀ + g eᵢeⱼ`
  (`mem_ckSquareMonogenicFamily_bivector`), the hypercomplex variables `ξᵢ`
  (`ckFueterZ_mem_ckSquareMonogenicFamily`), and for `n = 1` the whole family of monogenic
  functions (`ckSquareMonogenicFamily_eq_of_one`), `Cl_{0,1} = ℂ`;
* for `z(x) = ∑ₖ xₖcₖ` with `c₀ + ∑ eᵢ c_{i+1} = 0` in the line, `x ↦ h(z(x))` is monogenic where
  `h` is holomorphic (`isCKMonogenicOn_ckComplexEmbed_comp`).
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric
open scoped ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv
local notation "ιₙ" => CliffordAlgebra.ι (euclideanQuadraticForm n)

/-! ## The complex line spanned by `1` and `J` -/

/-- **`a + ib ↦ a + bJ`**, for `J² = −1`. -/
abbrev ckComplexEmbed (J : EuclideanCliffordAlgebra n) (hJ : J * J = -1) :
    ℂ →ₐ[ℝ] EuclideanCliffordAlgebra n :=
  Complex.liftAux J hJ

theorem ckComplexEmbed_apply {J : EuclideanCliffordAlgebra n} (hJ : J * J = -1) (w : ℂ) :
    ckComplexEmbed J hJ w = algebraMap ℝ _ w.re + w.im • J :=
  Complex.liftAux_apply _ _ _

private theorem cliffordScalarCoord_algebraMap (r : ℝ) :
    cliffordScalarCoord n (algebraMap ℝ (EuclideanCliffordAlgebra n) r) = r := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, cliffordScalarCoord_one, smul_eq_mul, mul_one]

private theorem cliffordConj_ckComplexEmbed {J : EuclideanCliffordAlgebra n} (hJ : J * J = -1)
    (hc : cliffordConj J = -J) (w : ℂ) :
    cliffordConj (ckComplexEmbed J hJ w) = ckComplexEmbed J hJ (starRingEnd ℂ w) := by
  rw [ckComplexEmbed_apply, ckComplexEmbed_apply, map_add, map_smul, Algebra.algebraMap_eq_smul_one,
    map_smul, cliffordConj_one, hc, Complex.conj_re, Complex.conj_im, neg_smul, smul_neg,
    ← Algebra.algebraMap_eq_smul_one]

/-- **`|a + bJ|₀ = 2^{n/2} |a + ib|`** for `J² = −1`, `J̄ = −J`. -/
theorem norm_ofCl_ckComplexEmbed {J : EuclideanCliffordAlgebra n} (hJ : J * J = -1)
    (hc : cliffordConj J = -J) (w : ℂ) :
    ‖CliffordSelf.ofCl (ckComplexEmbed J hJ w)‖ = (2 : ℝ) ^ ((n : ℝ) / 2) * ‖w‖ := by
  have hsq : ‖CliffordSelf.ofCl (ckComplexEmbed J hJ w)‖ ^ 2 = 2 ^ n * ‖w‖ ^ 2 := by
    rw [sq_norm_ofCl_eq_scalar, cliffordConj_ckComplexEmbed hJ hc, ← map_mul, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, ← Complex.coe_algebraMap,
      AlgHom.commutes, cliffordScalarCoord_algebraMap]
  have h0 : 0 ≤ (2 : ℝ) ^ ((n : ℝ) / 2) * ‖w‖ := by positivity
  refine (pow_left_inj₀ (norm_nonneg _) h0 two_ne_zero).1 ?_
  rw [hsq, mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ ((n : ℝ) / 2)), ← Real.rpow_mul (by norm_num)]
  norm_num

/-- **`|a + bJ| = |a + ib|`**, `|·| = 2^{−n/2}|·|₀` [DBP, Definition 4.3]. -/
theorem ckUnitNorm_ckComplexEmbed {J : EuclideanCliffordAlgebra n} (hJ : J * J = -1)
    (hc : cliffordConj J = -J) (w : ℂ) : ckUnitNorm (ckComplexEmbed J hJ w) = ‖w‖ := by
  rw [ckUnitNorm, norm_ofCl_ckComplexEmbed hJ hc, ← mul_assoc, ← Real.rpow_add two_pos, neg_div,
    neg_add_cancel, Real.rpow_zero, one_mul]

private theorem ckComplexEmbed_injective {J : EuclideanCliffordAlgebra n} (hJ : J * J = -1)
    (hc : cliffordConj J = -J) : Function.Injective (ckComplexEmbed J hJ) := by
  intro a b hab
  have h := norm_ofCl_ckComplexEmbed hJ hc (a - b)
  rw [map_sub, hab, sub_self] at h
  have h2 : ‖CliffordSelf.ofCl (0 : EuclideanCliffordAlgebra n)‖ = 0 := norm_zero
  rw [h2] at h
  have : ‖a - b‖ = 0 := by
    rcases mul_eq_zero.1 h.symm with h' | h'
    · exact absurd h' (by positivity)
    · exact h'
  exact sub_eq_zero.1 (norm_eq_zero.1 this)

/-- The coordinates of `a + bJ`, a real-linear map `ℂ → ℝ^{2ⁿ}`. -/
def ckComplexEmbedCoord (J : EuclideanCliffordAlgebra n) (hJ : J * J = -1) :
    ℂ →L[ℝ] EuclideanCliffordCoordinates n :=
  LinearMap.toContinuousLinearMap ((𝔈 n).toLinearMap ∘ₗ (ckComplexEmbed J hJ).toLinearMap)

theorem ckComplexEmbedCoord_apply {J : EuclideanCliffordAlgebra n} (hJ : J * J = -1) (w : ℂ) :
    ckComplexEmbedCoord J hJ w = 𝔈 n (ckComplexEmbed J hJ w) :=
  rfl

/-! ## `D` on functions with values in the line -/

private theorem ckPartial_ckComplexEmbed {J : EuclideanCliffordAlgebra n} (hJ : J * J = -1)
    {G : EuclideanPoint (n + 1) → ℂ} {x : EuclideanPoint (n + 1)} (hG : DifferentiableAt ℝ G x)
    (j : Fin (n + 1)) :
    ckPartial j (fun y => ckComplexEmbed J hJ (G y)) x =
      ckComplexEmbed J hJ (fderiv ℝ G x (standardBasisVector j)) := by
  have e : (fun y => 𝔈 n (ckComplexEmbed J hJ (G y))) = fun y => ckComplexEmbedCoord J hJ (G y) :=
    rfl
  rw [ckPartial, e, show (fun y => ckComplexEmbedCoord J hJ (G y)) = ckComplexEmbedCoord J hJ ∘ G
    from rfl, ((ckComplexEmbedCoord J hJ).hasFDerivAt.comp x hG.hasFDerivAt).fderiv]
  simp [ckComplexEmbedCoord_apply]

private theorem ckPointDirac_ckComplexEmbed {J : EuclideanCliffordAlgebra n} (hJ : J * J = -1)
    {G : EuclideanPoint (n + 1) → ℂ} {x : EuclideanPoint (n + 1)} (hG : DifferentiableAt ℝ G x) :
    ckPointDirac (fun y => ckComplexEmbed J hJ (G y)) x =
      ckComplexEmbed J hJ (fderiv ℝ G x (standardBasisVector 0)) +
        ∑ i : Fin n, ιₙ (standardBasisVector i) *
          ckComplexEmbed J hJ (fderiv ℝ G x (standardBasisVector i.succ)) := by
  simp only [ckPointDirac, ckPartial_ckComplexEmbed hJ hG]

/-- **`D(F²) = (D F)·2F`** for `F = a + bJ`. -/
theorem ckPointDirac_ckComplexEmbed_mul {J : EuclideanCliffordAlgebra n} (hJ : J * J = -1)
    {G : EuclideanPoint (n + 1) → ℂ} {x : EuclideanPoint (n + 1)} (hG : DifferentiableAt ℝ G x) :
    ckPointDirac (fun y => ckComplexEmbed J hJ (G y * G y)) x =
      ckPointDirac (fun y => ckComplexEmbed J hJ (G y)) x * ckComplexEmbed J hJ (2 * G x) := by
  have hGG : DifferentiableAt ℝ (fun y => G y * G y) x := hG.mul hG
  have hd : ∀ v, fderiv ℝ (fun y => G y * G y) x v = fderiv ℝ G x v * (2 * G x) := fun v => by
    rw [(hG.hasFDerivAt.fun_mul hG.hasFDerivAt).fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  rw [ckPointDirac_ckComplexEmbed hJ hGG, ckPointDirac_ckComplexEmbed hJ hG, add_mul,
    Finset.sum_mul]
  simp only [hd, map_mul, mul_assoc]

/-- The coefficient function of a monogenic `a + bJ` is `C¹`: `a + ib` is a linear image of the
coordinates. -/
private theorem contDiffOn_of_isCKMonogenicOn_ckComplexEmbed {J : EuclideanCliffordAlgebra n}
    (hJ : J * J = -1) (hc : cliffordConj J = -J) {Ω : Set (EuclideanPoint (n + 1))}
    {G : EuclideanPoint (n + 1) → ℂ} (hm : IsCKMonogenicOn Ω fun y => ckComplexEmbed J hJ (G y)) :
    ContDiffOn ℝ 1 G Ω := by
  have hker : LinearMap.ker (ckComplexEmbedCoord J hJ : ℂ →ₗ[ℝ] EuclideanCliffordCoordinates n) =
      ⊥ := by
    refine LinearMap.ker_eq_bot.2 fun a b hab => ckComplexEmbed_injective hJ hc ?_
    exact (𝔈 n).injective hab
  obtain ⟨P, hP⟩ := LinearMap.exists_leftInverse_of_injective _ hker
  have hG : G = fun y => LinearMap.toContinuousLinearMap P (𝔈 n (ckComplexEmbed J hJ (G y))) := by
    funext y
    change G y = P (ckComplexEmbedCoord J hJ (G y))
    have := LinearMap.congr_fun hP (G y)
    simpa using this.symm
  rw [hG]
  exact (LinearMap.toContinuousLinearMap P).contDiff.comp_contDiffOn hm.1

/-- **The squares of a monogenic `a + bJ` are monogenic.** -/
private theorem IsCKMonogenicOn.ckComplexEmbed_mul {J : EuclideanCliffordAlgebra n} (hJ : J * J = -1)
    {Ω : Set (EuclideanPoint (n + 1))} (hΩ : IsOpen Ω) {G : EuclideanPoint (n + 1) → ℂ}
    (hG : ContDiffOn ℝ 1 G Ω) (hm : IsCKMonogenicOn Ω fun y => ckComplexEmbed J hJ (G y)) :
    ContDiffOn ℝ 1 (fun y => G y * G y) Ω ∧
      IsCKMonogenicOn Ω fun y => ckComplexEmbed J hJ (G y * G y) := by
  have hGG : ContDiffOn ℝ 1 (fun y => G y * G y) Ω := hG.mul hG
  refine ⟨hGG, (ckComplexEmbedCoord J hJ).contDiff.comp_contDiffOn hGG, fun x hx => ?_⟩
  have hd : DifferentiableAt ℝ G x := (hG.differentiableOn one_ne_zero).differentiableAt
    (hΩ.mem_nhds hx)
  rw [ckPointDirac_ckComplexEmbed_mul hJ hd, hm.2 hx, Pi.zero_apply, zero_mul]

/-- **A monogenic function with values in the line `ℝ + ℝJ` lies in `₂M(Ω)`** [DBP, p. 57]: its
powers `F^{2ᵏ}` are monogenic, and `|F²| = |F|²`. -/
theorem mem_ckSquareMonogenicFamily_of_ckComplexEmbed {J : EuclideanCliffordAlgebra n}
    (hJ : J * J = -1) (hc : cliffordConj J = -J) {Ω : Set (EuclideanPoint (n + 1))}
    (hΩ : IsOpen Ω) {G : EuclideanPoint (n + 1) → ℂ}
    (hm : IsCKMonogenicOn Ω fun y => ckComplexEmbed J hJ (G y)) :
    (fun y => ckComplexEmbed J hJ (G y)) ∈ ckSquareMonogenicFamily Ω := by
  have hP : ∀ k : ℕ, ContDiffOn ℝ 1 (fun y => G y ^ 2 ^ k) Ω ∧
      IsCKMonogenicOn Ω fun y => ckComplexEmbed J hJ (G y ^ 2 ^ k) := by
    intro k
    induction k with
    | zero => simpa using ⟨contDiffOn_of_isCKMonogenicOn_ckComplexEmbed hJ hc hm, hm⟩
    | succ k ih =>
      have he : ∀ y, G y ^ 2 ^ (k + 1) = G y ^ 2 ^ k * G y ^ 2 ^ k := fun y => by
        rw [pow_succ, pow_mul, sq]
      simp only [he]
      exact IsCKMonogenicOn.ckComplexEmbed_mul hJ hΩ ih.1 ih.2
  intro k
  have hpow : (fun y => ckComplexEmbed J hJ (G y)) ^ 2 ^ k =
      fun y => ckComplexEmbed J hJ (G y ^ 2 ^ k) := funext fun y => by simp [map_pow]
  rw [hpow]
  refine ⟨(hP k).2, fun x _ => ?_⟩
  rw [← map_mul, ckUnitNorm_ckComplexEmbed hJ hc, ckUnitNorm_ckComplexEmbed hJ hc, norm_mul, sq]

/-! ## The examples of `₂M(Ω)` -/

theorem cliffordConj_generator_mul_generator {i j : Fin n} (hij : i ≠ j) :
    cliffordConj (euclideanCliffordGenerator i * euclideanCliffordGenerator j) =
      -(euclideanCliffordGenerator i * euclideanCliffordGenerator j) := by
  rw [cliffordConj_mul, cliffordConj_generator, cliffordConj_generator, neg_mul_neg]
  exact eq_neg_of_add_eq_zero_right (euclideanCliffordGenerator_anticommute hij)

/-- **[DBP, p. 57]**: a monogenic function `f e₀ + g eᵢ`, `f`, `g` real, lies in `₂M(Ω)`. -/
theorem mem_ckSquareMonogenicFamily_generator {Ω : Set (EuclideanPoint (n + 1))} (hΩ : IsOpen Ω)
    (i : Fin n) {f g : EuclideanPoint (n + 1) → ℝ}
    (hm : IsCKMonogenicOn Ω fun x => algebraMap ℝ _ (f x) + g x • euclideanCliffordGenerator i) :
    (fun x => algebraMap ℝ _ (f x) + g x • euclideanCliffordGenerator i) ∈
      ckSquareMonogenicFamily Ω := by
  have he : (fun x => algebraMap ℝ (EuclideanCliffordAlgebra n) (f x) +
      g x • euclideanCliffordGenerator i) = fun x =>
        ckComplexEmbed _ (euclideanCliffordGenerator_sq i) (⟨f x, g x⟩ : ℂ) :=
    funext fun x => by rw [ckComplexEmbed_apply]
  rw [he] at hm ⊢
  exact mem_ckSquareMonogenicFamily_of_ckComplexEmbed _ (cliffordConj_generator i) hΩ hm

/-- **[DBP, p. 57]**: a monogenic function `f e₀ + g eᵢeⱼ`, `i ≠ j`, `f`, `g` real, lies in
`₂M(Ω)`. -/
theorem mem_ckSquareMonogenicFamily_bivector {Ω : Set (EuclideanPoint (n + 1))} (hΩ : IsOpen Ω)
    {i j : Fin n} (hij : i ≠ j) {f g : EuclideanPoint (n + 1) → ℝ}
    (hm : IsCKMonogenicOn Ω fun x => algebraMap ℝ _ (f x) +
      g x • (euclideanCliffordGenerator i * euclideanCliffordGenerator j)) :
    (fun x => algebraMap ℝ _ (f x) +
      g x • (euclideanCliffordGenerator i * euclideanCliffordGenerator j)) ∈
      ckSquareMonogenicFamily Ω := by
  have he : (fun x => algebraMap ℝ (EuclideanCliffordAlgebra n) (f x) +
      g x • (euclideanCliffordGenerator i * euclideanCliffordGenerator j)) = fun x =>
        ckComplexEmbed _ (planeVar_bivector_sq hij) (⟨f x, g x⟩ : ℂ) :=
    funext fun x => by rw [ckComplexEmbed_apply]
  rw [he] at hm ⊢
  exact mem_ckSquareMonogenicFamily_of_ckComplexEmbed _ (cliffordConj_generator_mul_generator hij)
    hΩ hm

theorem ckFueterZ_eq (l : Fin n) (x : EuclideanPoint (n + 1)) :
    ckFueterZ l x = algebraMap ℝ _ (x l.succ) + (-x 0) • euclideanCliffordGenerator l := by
  rw [ckFueterZ, Algebra.algebraMap_eq_smul_one, neg_smul, ← sub_eq_add_neg]
  rfl

/-- **[DBP, p. 57]**: the hypercomplex variables `ξ_l = x_l e₀ − x₀ e_l` lie in `₂M(Ω)`. -/
theorem ckFueterZ_mem_ckSquareMonogenicFamily {Ω : Set (EuclideanPoint (n + 1))} (hΩ : IsOpen Ω)
    (l : Fin n) : ckFueterZ l ∈ ckSquareMonogenicFamily Ω := by
  have he : ckFueterZ l = fun x => algebraMap ℝ _ (x l.succ) +
      (-x 0) • euclideanCliffordGenerator l := funext (ckFueterZ_eq l)
  have hm := isCKMonogenicOn_ckFueterZ Ω l
  rw [he] at hm ⊢
  exact mem_ckSquareMonogenicFamily_generator hΩ l hm

/-- **[DBP, p. 57]**: "in the complex case this family consists of all holomorphic functions":
for `n = 1`, `Cl_{0,1} = ℂ`, `₂M(Ω)` is the family of all monogenic functions in `Ω`. -/
theorem ckSquareMonogenicFamily_eq_of_one {Ω : Set (EuclideanPoint 2)} (hΩ : IsOpen Ω) :
    ckSquareMonogenicFamily (n := 1) Ω = {f | IsCKMonogenicOn Ω f} := by
  set J := euclideanCliffordGenerator (n := 1) 0
  have hJ : J * J = -1 := euclideanCliffordGenerator_sq 0
  have hc : cliffordConj J = -J := cliffordConj_generator 0
  have hsurj : Function.Surjective (ckComplexEmbed J hJ) := by
    have hinj : Function.Injective ((ckComplexEmbed J hJ).toLinearMap) :=
      ckComplexEmbed_injective hJ hc
    have hdim : Module.finrank ℝ ℂ = Module.finrank ℝ (EuclideanCliffordAlgebra 1) := by
      rw [Complex.finrank_real_complex, LinearEquiv.finrank_eq (𝔈 1)]
      simp
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).1 hinj
  ext f
  refine ⟨fun hf => by simpa using (hf 0).1, fun hf => ?_⟩
  choose G hG using fun x => hsurj (f x)
  have he : f = fun x => ckComplexEmbed J hJ (G x) := funext fun x => (hG x).symm
  rw [he] at hf ⊢
  exact mem_ckSquareMonogenicFamily_of_ckComplexEmbed hJ hc hΩ hf

/-! ## Holomorphic functions of a complex coordinate -/

/-- **A complex coordinate** `z(x) = ∑ₖ xₖ cₖ`, real-linear. -/
def ckComplexCoord (c : Fin (n + 1) → ℂ) : EuclideanPoint (n + 1) →L[ℝ] ℂ :=
  ∑ k, (ContinuousLinearMap.proj k : EuclideanPoint (n + 1) →L[ℝ] ℝ).smulRight (c k)

theorem ckComplexCoord_apply (c : Fin (n + 1) → ℂ) (x : EuclideanPoint (n + 1)) :
    ckComplexCoord c x = ∑ k, x k • c k := by
  simp [ckComplexCoord]

private theorem ckComplexCoord_standardBasisVector (c : Fin (n + 1) → ℂ) (j : Fin (n + 1)) :
    ckComplexCoord c (standardBasisVector j) = c j := by
  classical
  rw [ckComplexCoord_apply, Finset.sum_eq_single j (fun k _ hk => by
    simp [standardBasisVector, hk]) (by simp)]
  simp [standardBasisVector]

/-- **`x ↦ h(z(x))` is monogenic where `h` is holomorphic**, when the line holds
`c₀ + ∑ eᵢ c_{i+1} = 0`: `D(h ∘ z) = (c₀ + ∑ eᵢ c_{i+1}) h'(z)`. -/
theorem isCKMonogenicOn_ckComplexEmbed_comp {J : EuclideanCliffordAlgebra n} (hJ : J * J = -1)
    {c : Fin (n + 1) → ℂ}
    (hK : ckComplexEmbed J hJ (c 0) +
      ∑ i : Fin n, ιₙ (standardBasisVector i) * ckComplexEmbed J hJ (c i.succ) = 0)
    {V : Set ℂ} (hV : IsOpen V) {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h V) :
    IsCKMonogenicOn (ckComplexCoord c ⁻¹' V)
      fun y => ckComplexEmbed J hJ (h (ckComplexCoord c y)) := by
  have hcd : ContDiffOn ℝ 1 (fun y => h (ckComplexCoord c y)) (ckComplexCoord c ⁻¹' V) := by
    have h1 : ContDiffOn ℝ 1 h V := (hh.contDiffOn hV).restrict_scalars ℝ
    exact h1.comp (ckComplexCoord c).contDiff.contDiffOn fun y hy => hy
  refine ⟨(ckComplexEmbedCoord J hJ).contDiff.comp_contDiffOn hcd, fun x hx => ?_⟩
  have hhx : HasDerivAt h (deriv h (ckComplexCoord c x)) (ckComplexCoord c x) :=
    (hh.differentiableAt (hV.mem_nhds hx)).hasDerivAt
  have hF := (hhx.hasFDerivAt.restrictScalars ℝ).comp x (ckComplexCoord c).hasFDerivAt
  have hd : ∀ j, fderiv ℝ (fun y => h (ckComplexCoord c y)) x (standardBasisVector j) =
      c j * deriv h (ckComplexCoord c x) := fun j => by
    rw [show (fun y => h (ckComplexCoord c y)) = h ∘ ckComplexCoord c from rfl, hF.fderiv]
    simp [ckComplexCoord_standardBasisVector]
  rw [ckPointDirac_ckComplexEmbed (G := fun y => h (ckComplexCoord c y)) hJ hF.differentiableAt,
    Pi.zero_apply]
  simp only [hd, map_mul, ← mul_assoc, ← Finset.sum_mul, ← add_mul, hK, zero_mul]

end CliffordAnalysis
