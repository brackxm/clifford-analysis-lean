/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Smooth.SphereReflection
public import CliffordAnalysis.Spherical.Restriction
public import CliffordAnalysis.Smooth.Euler
public import CliffordAnalysis.Spherical.HomogeneousMonogenic

/-!
# Outer spherical monogenics, as inversions of inner ones

[DSS92, II.1.1, Definitions (1)–(2), p. 157] calls a homogeneous monogenic polynomial of degree
`k` on `ℝ^{m+1}` an *inner* spherical monogenic of order `k`, and a homogeneous monogenic function
of degree `−(k + m)` an *outer* spherical monogenic of order `k`.  With `m + 1 = n` the outer
degree is `−(k + n − 1)`, and the functions live on `ℝⁿ ∖ {0}`.

The inversion `I*` of `Smooth/Inversion.lean` turns one into the other: it preserves
monogenicity off the origin, and it sends positive homogeneity of degree `k` to degree
`1 − n − k = −(k + n − 1)` (`smoothInversion_smul`).  So

`P ∈ M⁺(k)  ⟹  I* P  is an outer spherical monogenic of order k`
  (`isOuterSphericalMonogenic_smoothInversion`),

and `I*` is injective off the origin, being its own inverse up to sign.  The Cauchy kernel is the
case `k = 0`, `P = 1`.

This is the forward half of [DSS92, II.1.2, Remark (5), p. 159].  As linear algebra: the outer
spherical monogenics of order `k` form a real subspace (`outerSphericalMonogenicSubmodule`), and
`I*` is a linear injection of the inner ones into it for `n ≥ 1`
(`smoothInversionLinear_injective`).

**The converse**, for `n ≥ 2`: every outer spherical monogenic of order `k` is `I*` of an inner
one (`exists_eq_smoothInversion_of_isOuterSphericalMonogenic`), so `I*` is a linear isomorphism
`M⁺(k) ≃ M⁻(k)` (`smoothInversionLinearEquiv`), `M⁻(k)` is finite-dimensional, and
`dim M⁻(k) = 2ⁿ · C(n + k − 2, k)` (`finrank_outerSphericalMonogenic`).  The source proves the
converse in polar coordinates through its Theorem 0.2.12.  Here `I* F` is monogenic and
homogeneous of degree `k` on `ℝⁿ ∖ {0}`, and such a function is an inner spherical monogenic
there (`SmoothMonogenicOnNhd.exists_homogeneousMonogenic_eqOn`, `Spherical/HomogeneousMonogenic.lean`),
whose one analytic input is an integration by parts on `ℝⁿ`, not on the sphere.  For `n = 1`
the converse is false: the half-line indicator is outer of order `0` and not an inversion
(`not_surjective_smoothInversionLinear_one`).

Both kinds are eigenfunctions of the angular operator `Γ = −x D − E` (`Smooth/Euler.lean`): inner
ones of order `k` with eigenvalue `−k` (`smoothAngular_realize_of_mem_homogeneousMonogenic`),
outer ones with `k + n − 1` (`smoothAngular_of_isOuterSphericalMonogenic`), by Euler's identity
for homogeneous functions; and `D(x F) = (2k + n − 2) F` for outer `F`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ContDiff

namespace CliffordAnalysis

variable {n : ℕ}

/-- An **outer spherical monogenic of order `k`** ([DSS92, II.1.1, Definition (2), p. 157], with
`m + 1 = n`): monogenic on `ℝⁿ ∖ {0}` and positively homogeneous of degree `−(k + n − 1)`. -/
def IsOuterSphericalMonogenic (k : ℕ) (F : EuclideanPoint n → EuclideanCliffordAlgebra n) :
    Prop :=
  SmoothMonogenicOnNhd F {0}ᶜ ∧
    ∀ t : ℝ, 0 < t → ∀ y, F (t • y) = t ^ (-((k : ℝ) + n - 1)) • F y

/-- **`I*` of an inner spherical monogenic of order `k` is outer** ([DSS92, II.1.2 (5)]). -/
theorem isOuterSphericalMonogenic_smoothInversion {k : ℕ} {P : CliffordPolynomial n}
    (hP : P ∈ homogeneousMonogenicSubmodule n k) :
    IsOuterSphericalMonogenic k (smoothInversion (cliffordPolynomialRealize n P)) := by
  rw [mem_homogeneousMonogenicSubmodule] at hP
  refine ⟨(polynomialMonogenic_realize_smoothMonogenic hP.2).smoothInversion, fun t ht y => ?_⟩
  have hhom : ∀ c : ℝ, 0 < c → ∀ z, cliffordPolynomialRealize n P (c • z) =
      c ^ (k : ℝ) • cliffordPolynomialRealize n P z := fun c _ z => by
    rw [cliffordPolynomialRealize_smul_of_mem_homogeneous hP.1, Real.rpow_natCast]
  rw [smoothInversion_smul hhom ht]
  congr 2
  ring

/-- The Cauchy kernel is an outer spherical monogenic of order `0`: the inversion of the
constant `1`. -/
theorem isOuterSphericalMonogenic_cauchyKernel :
    IsOuterSphericalMonogenic 0 (cauchyKernel n) :=
  ⟨smoothMonogenicOnNhd_cauchyKernel, fun t ht y => by
    rw [cauchyKernel_smul ht]
    congr 2
    push_cast
    ring⟩

/-- **The inversion is injective off the origin**: `I*` is its own inverse up to sign there, so
functions whose inversions agree on `ℝⁿ ∖ {0}` agree there. -/
theorem eqOn_of_smoothInversion_eqOn {f g : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (h : Set.EqOn (smoothInversion f) (smoothInversion g) {0}ᶜ) : Set.EqOn f g {0}ᶜ := by
  intro x hx
  have hf := smoothInversion_smoothInversion (f := f) hx
  have hg := smoothInversion_smoothInversion (f := g) hx
  have hinv : smoothInversion f (inversionMap x) = smoothInversion g (inversionMap x) :=
    h (inversionMap_ne_zero hx)
  have hII : smoothInversion (smoothInversion f) x = smoothInversion (smoothInversion g) x := by
    change cauchyKernel n x * smoothInversion f (inversionMap x) =
      cauchyKernel n x * smoothInversion g (inversionMap x)
    rw [hinv]
  rw [hf, hg] at hII
  exact neg_inj.mp hII

/-! ## The space of outer spherical monogenics, and the inversion as a linear injection -/

/-- The outer spherical monogenics of order `k`, as a real subspace of the Clifford-valued
functions: the source's `M⁻(k; Cl_{0,n})` ([DSS92, II.1.1, Definition (2), p. 157]), for
`n ≥ 2`.  Homogeneity is asked at `0` too, which forces `F 0 = 0` when the degree is nonzero
(`IsOuterSphericalMonogenic.apply_zero`); for `n = 1`, `k = 0` the degree is `0` and `F 0` is
free, so there the submodule also contains functions vanishing off the origin. -/
def outerSphericalMonogenicSubmodule (n k : ℕ) :
    Submodule ℝ (EuclideanPoint n → EuclideanCliffordAlgebra n) where
  carrier := {F | IsOuterSphericalMonogenic k F}
  add_mem' {F G} hF hG := ⟨fun x hx => SmoothMonogenicAt.add (hF.1 x hx) (hG.1 x hx), fun t ht y => by
    simp only [Pi.add_apply]
    rw [hF.2 t ht y, hG.2 t ht y, smul_add]⟩
  zero_mem' := ⟨fun _ _ => smoothMonogenicAt_zero, fun t _ y => by simp⟩
  smul_mem' r F hF := ⟨fun x hx => SmoothMonogenicAt.real_smul r (hF.1 x hx), fun t ht y => by
    simp only [Pi.smul_apply]
    rw [hF.2 t ht y, smul_comm]⟩

/-- **The inversion as a real-linear map** from the inner spherical monogenics of order `k` to the
outer ones. -/
def smoothInversionLinear (n k : ℕ) :
    homogeneousMonogenicSubmodule n k →ₗ[ℝ] outerSphericalMonogenicSubmodule n k where
  toFun P := ⟨smoothInversion (cliffordPolynomialRealize n P),
    isOuterSphericalMonogenic_smoothInversion P.2⟩
  map_add' P Q := Subtype.ext <| funext fun y => by
    simp [smoothInversion, mul_add]
  map_smul' r P := Subtype.ext <| funext fun y => by
    simp [smoothInversion]

/-- **The inversion is injective on the inner spherical monogenics** for `n ≥ 1`: two of them
whose inversions agree agree off the origin (`eqOn_of_smoothInversion_eqOn`), hence as
polynomials, the punctured space being dense (`cliffordPolynomialRealize_eq_zero_of_eqOn_compl_zero`).  With `isOuterSphericalMonogenic_smoothInversion` this is the
forward half of [DSS92, II.1.2, Remark (5), p. 159] as linear algebra: `M⁺(k)` embeds in
`M⁻(k)`.  For `n = 0`, `k = 0` it fails — `ℝ⁰ ∖ {0}` is empty and `I* 1 = 0`; for `n = 0`,
`k ≥ 1`, `M⁺(k)` is trivial. -/
theorem smoothInversionLinear_injective {k : ℕ} (hn : 1 ≤ n) :
    Function.Injective (smoothInversionLinear n k) := by
  intro P Q h
  have hfun : smoothInversion (cliffordPolynomialRealize n P) =
      smoothInversion (cliffordPolynomialRealize n Q) := congrArg Subtype.val h
  have hoff : Set.EqOn (cliffordPolynomialRealize n P) (cliffordPolynomialRealize n Q) {0}ᶜ :=
    eqOn_of_smoothInversion_eqOn fun x _ => congrFun hfun x
  refine Subtype.ext (sub_eq_zero.1 (cliffordPolynomialRealize_eq_zero_of_eqOn_compl_zero hn
    fun x hx => ?_))
  simp [map_sub, hoff hx]

/-! ## The converse: every outer spherical monogenic is an inversion, for `n ≥ 2` -/

/-- **An outer spherical monogenic vanishes at the origin** for `n ≥ 2`: its degree
`−(k + n − 1)` is negative, and `F (2 • 0) = F 0`. -/
theorem IsOuterSphericalMonogenic.apply_zero (hn : 2 ≤ n) {k : ℕ}
    {F : EuclideanPoint n → EuclideanCliffordAlgebra n} (hF : IsOuterSphericalMonogenic k F) :
    F 0 = 0 := by
  have h := hF.2 2 two_pos 0
  rw [smul_zero] at h
  have hneg : -((k : ℝ) + n - 1) < 0 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hne : (2 : ℝ) ^ (-((k : ℝ) + n - 1)) ≠ 1 :=
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) hneg).ne
  have hzero : (1 - (2 : ℝ) ^ (-((k : ℝ) + n - 1))) • F 0 = 0 := by
    rw [sub_smul, one_smul, ← h, sub_self]
  exact (smul_eq_zero.1 hzero).resolve_left (sub_ne_zero.2 hne.symm)

/-- **Every outer spherical monogenic of order `k` is `I*` of an inner one**, for `n ≥ 2`: the
converse half of [DSS92, II.1.2, Remark (5), p. 159].

The source shows, in polar coordinates and through its Theorem 0.2.12, that the inversion of an
outer spherical monogenic extends monogenically across the origin.  Here `g = I* F` is monogenic
on `ℝⁿ ∖ {0}` and homogeneous of degree `k` (`smoothInversion_smul`), so it agrees there with an
inner spherical monogenic `P` (`SmoothMonogenicOnNhd.exists_homogeneousMonogenic_eqOn`, whose
only analytic input is one integration by parts on `ℝⁿ`); then `F = −I* g = I*(−P)` off the
origin by `I*² = −1`, and both sides vanish at the origin.

False for `n = 1`: on `ℝ ∖ {0}` a function equal to one constant on each half-line is outer of
order `0`, while `I*` of a constant `a` is `x/|x| · a`. -/
theorem exists_eq_smoothInversion_of_isOuterSphericalMonogenic (hn : 2 ≤ n) {k : ℕ}
    {F : EuclideanPoint n → EuclideanCliffordAlgebra n} (hF : IsOuterSphericalMonogenic k F) :
    ∃ P ∈ homogeneousMonogenicSubmodule n k,
      F = smoothInversion (cliffordPolynomialRealize n P) := by
  set g := smoothInversion F with hgdef
  have hg : SmoothMonogenicOnNhd g {0}ᶜ :=
    hF.1.smoothInversion.mono fun x hx => ⟨hx, inversionMap_ne_zero hx⟩
  have hhom : ∀ y : EuclideanPoint n, y ≠ 0 → ∀ t : ℝ, 0 < t →
      g (t • y) = t ^ (k : ℝ) • g y := fun y _ t ht => by
    rw [hgdef, smoothInversion_smul hF.2 ht y]
    congr 2
    ring
  obtain ⟨P, hP, hPeq⟩ := hg.exists_homogeneousMonogenic_eqOn hn hhom
  refine ⟨-P, neg_mem hP, funext fun x => ?_⟩
  by_cases hx : x = 0
  · subst hx
    rw [hF.apply_zero hn]
    change 0 = cauchyKernel n 0 * _
    simp [cauchyKernel, cauchyKernelCoeff]
  · have h1 : smoothInversion g x = -F x := smoothInversion_smoothInversion hx
    have h3 : smoothInversion g x =
        cauchyKernel n x * cliffordPolynomialRealize n P (inversionMap x) := by
      change cauchyKernel n x * g (inversionMap x) = _
      rw [hPeq (inversionMap_ne_zero hx)]
    change F x = cauchyKernel n x * cliffordPolynomialRealize n (-P) (inversionMap x)
    rw [map_neg, Pi.neg_apply, mul_neg, ← h3, h1, neg_neg]

/-- **`I*` maps `M⁺(k)` onto `M⁻(k)`** for `n ≥ 2`. -/
theorem smoothInversionLinear_surjective (hn : 2 ≤ n) {k : ℕ} :
    Function.Surjective (smoothInversionLinear n k) := fun F => by
  obtain ⟨P, hP, hFP⟩ := exists_eq_smoothInversion_of_isOuterSphericalMonogenic hn F.2
  exact ⟨⟨P, hP⟩, Subtype.ext hFP.symm⟩

/-- **The inversion is a linear isomorphism `M⁺(k) ≃ M⁻(k)`** for `n ≥ 2`: [DSS92, II.1.2,
Remark (5), p. 159], both halves. -/
def smoothInversionLinearEquiv (n k : ℕ) (hn : 2 ≤ n) :
    homogeneousMonogenicSubmodule n k ≃ₗ[ℝ] outerSphericalMonogenicSubmodule n k :=
  LinearEquiv.ofBijective (smoothInversionLinear n k)
    ⟨smoothInversionLinear_injective (by omega), smoothInversionLinear_surjective hn⟩

/-- The linear isomorphism is `I*`, by construction. -/
@[simp]
theorem smoothInversionLinearEquiv_apply (hn : 2 ≤ n) {k : ℕ}
    (P : homogeneousMonogenicSubmodule n k) :
    (smoothInversionLinearEquiv n k hn P : EuclideanPoint n → EuclideanCliffordAlgebra n) =
      smoothInversion (cliffordPolynomialRealize n P) :=
  rfl

/-- **The dimension of `M⁻(k)`**: `dim M⁻(k) = dim M⁺(k) = 2ⁿ · C(n + k − 2, k)` for `n ≥ 2`,
through `finrank_homogeneousMonogenic_closedForm`.  [DSS92, II.1.2, Remark (5), p. 159] gives
the equality of the two dimensions. -/
theorem finrank_outerSphericalMonogenic (hn : 2 ≤ n) (k : ℕ) :
    Module.finrank ℝ (outerSphericalMonogenicSubmodule n k) = 2 ^ n * (n + k - 2).choose k := by
  rw [← (smoothInversionLinearEquiv n k hn).finrank_eq]
  exact finrank_homogeneousMonogenic_closedForm (by omega) k

/-- **`M⁻(k)` is finite-dimensional** for `n ≥ 2`: its dimension is positive. -/
theorem finiteDimensional_outerSphericalMonogenic (hn : 2 ≤ n) (k : ℕ) :
    FiniteDimensional ℝ (outerSphericalMonogenicSubmodule n k) :=
  Module.finite_of_finrank_pos (by
    rw [finrank_outerSphericalMonogenic hn k]
    exact Nat.mul_pos (by positivity) (Nat.choose_pos (by omega)))

/-! ### The hypothesis `n ≥ 2` is necessary -/

/-- The half-line indicator on `ℝ¹`: `1` for `x > 0` and `0` otherwise. -/
def halfLineIndicator (x : EuclideanPoint 1) : EuclideanCliffordAlgebra 1 :=
  if 0 < x 0 then 1 else 0

/-- **The half-line indicator is an outer spherical monogenic of order `0` on `ℝ¹`**: locally
constant off the origin, and homogeneous of degree `−(0 + 1 − 1) = 0`. -/
theorem isOuterSphericalMonogenic_halfLineIndicator :
    IsOuterSphericalMonogenic 0 halfLineIndicator := by
  refine ⟨fun x hx => ?_, fun t ht y => ?_⟩
  · have hx0 : x 0 ≠ 0 := fun h => hx (funext fun j => by rw [Subsingleton.elim j 0, h]; rfl)
    set a := halfLineIndicator x
    have hloc : (fun _ => a) =ᶠ[nhds x] halfLineIndicator := by
      rcases hx0.lt_or_gt with hneg | hpos
      · have hopen : IsOpen {y : EuclideanPoint 1 | y 0 < 0} :=
          isOpen_lt (continuous_apply 0) continuous_const
        filter_upwards [hopen.mem_nhds hneg] with y hy
        simp [a, halfLineIndicator, not_lt.2 hy.le, not_lt.2 hneg.le]
      · have hopen : IsOpen {y : EuclideanPoint 1 | 0 < y 0} :=
          isOpen_lt continuous_const (continuous_apply 0)
        filter_upwards [hopen.mem_nhds hpos] with y hy
        simp [a, halfLineIndicator, hy, hpos]
    refine SmoothMonogenicAt.congr_of_eventuallyEq ?_ hloc
    refine ⟨(cliffordSmooth_const a).cliffordSmoothAt x, ?_⟩
    simp [smoothDirac, smoothPartial_const]
  · have hexp : -(((0 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) - 1) = 0 := by norm_num
    rw [hexp, Real.rpow_zero, one_smul]
    simp [halfLineIndicator, Pi.smul_apply, smul_eq_mul, mul_pos_iff_of_pos_left ht]

/-- **For `n = 1` the converse fails**: the half-line indicator is outer of order `0` but is not
`I*` of any inner spherical monogenic, since `I*` of a constant `a` is `x/|x| · a`, which takes
opposite values at `±1`.  So `smoothInversionLinear_surjective` genuinely needs `n ≥ 2`, and
`M⁻(0)` on `ℝ¹` is strictly larger than the image of `M⁺(0)`. -/
theorem not_surjective_smoothInversionLinear_one :
    ¬ Function.Surjective (smoothInversionLinear 1 0) := by
  intro hsurj
  obtain ⟨P, hP⟩ := hsurj ⟨halfLineIndicator, isOuterSphericalMonogenic_halfLineIndicator⟩
  have hfun : smoothInversion (cliffordPolynomialRealize 1 P) = halfLineIndicator :=
    congrArg Subtype.val hP
  set e : EuclideanPoint 1 := fun _ => 1
  have hneg : (-1 : ℝ) • e = -e := by simp
  have hinv : inversionMap (-e) = (-1 : ℝ)⁻¹ • inversionMap e := by
    rw [← hneg, inversionMap_smul (by norm_num)]
  have hreal : cliffordPolynomialRealize 1 P (inversionMap (-e)) =
      cliffordPolynomialRealize 1 P (inversionMap e) := by
    have hhom := ((mem_homogeneousMonogenicSubmodule _).1 P.2).1
    rw [hinv, cliffordPolynomialRealize_smul_of_mem_homogeneous hhom, pow_zero, one_smul]
  have hck : cauchyKernel 1 (-e) = -cauchyKernel 1 e := by
    rw [cauchyKernel_eq_smul_ι, cauchyKernel_eq_smul_ι, map_neg, smul_neg, ← hneg,
      euclideanNormSq_smul]
    norm_num
  have hplus : cauchyKernel 1 e * cliffordPolynomialRealize 1 P (inversionMap e) = 1 := by
    have := congrFun hfun e
    change cauchyKernel 1 e * _ = _ at this
    rw [this]
    simp [halfLineIndicator, e]
  have hminus : cauchyKernel 1 (-e) * cliffordPolynomialRealize 1 P (inversionMap (-e)) = 0 := by
    have := congrFun hfun (-e)
    change cauchyKernel 1 (-e) * _ = _ at this
    rw [this]
    simp [halfLineIndicator, e]
  rw [hck, hreal, neg_mul, hplus, neg_eq_zero] at hminus
  exact one_ne_zero hminus

/-! ### Inner and outer at once -/

/-- **A spherical monogenic that is both inner of order `k` and outer of order `l` is zero**,
unless `k + l + n = 1`: the two homogeneity degrees `k` and `−(l + n − 1)` differ, and a
function positively homogeneous of two different degrees vanishes.  The exception is real:
the constants are inner of order `0` and outer of order `0` for `n = 1`, and of order `1` for
`n = 0`. -/
theorem eq_zero_of_isOuterSphericalMonogenic_realize {k l : ℕ} (hkl : k + l + n ≠ 1)
    {P : CliffordPolynomial n} (hP : P ∈ homogeneousMonogenicSubmodule n k)
    (hF : IsOuterSphericalMonogenic l (cliffordPolynomialRealize n P)) : P = 0 := by
  have hhom := ((mem_homogeneousMonogenicSubmodule P).1 hP).1
  have hdeg : (k : ℝ) ≠ -((l : ℝ) + n - 1) := by
    intro h
    have : ((k + l + n : ℕ) : ℝ) = 1 := by push_cast; linarith
    exact hkl (by exact_mod_cast this)
  have hpow : (2 : ℝ) ^ (k : ℝ) ≠ (2 : ℝ) ^ (-((l : ℝ) + n - 1)) := by
    intro h
    rcases hdeg.lt_or_gt with hlt | hgt
    · exact (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hlt).ne h
    · exact (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hgt).ne h.symm
  apply cliffordPolynomialRealize_injective n
  funext y
  have h1 := cliffordPolynomialRealize_smul_of_mem_homogeneous hhom 2 y
  have h2 := hF.2 2 two_pos y
  rw [h1, ← Real.rpow_natCast] at h2
  have hzero : ((2 : ℝ) ^ (k : ℝ) - (2 : ℝ) ^ (-((l : ℝ) + n - 1))) •
      cliffordPolynomialRealize n P y = 0 := by
    rw [sub_smul, h2, sub_self]
  rw [map_zero, Pi.zero_apply]
  exact (smul_eq_zero.1 hzero).resolve_left (sub_ne_zero.2 hpow)

/-! ## The angular operator on inner and outer spherical monogenics -/

/-- **Inner spherical monogenics of order `k` are `Γ`-eigenfunctions with eigenvalue `−k`**,
everywhere: the smooth form of `polynomialAngular` on `M⁺(k)` ([DSS92, II.1.12.1, Proposition 3
(i), p. 218], `s = 0`). -/
theorem smoothAngular_realize_of_mem_homogeneousMonogenic {k : ℕ} {P : CliffordPolynomial n}
    (hP : P ∈ homogeneousMonogenicSubmodule n k) (x : EuclideanPoint n) :
    smoothAngular (cliffordPolynomialRealize n P) x =
      -((k : ℝ) • cliffordPolynomialRealize n P x) := by
  rw [mem_homogeneousMonogenicSubmodule] at hP
  refine smoothAngular_eq_of_homogeneous (fun t _ => ?_)
    ((polynomialMonogenic_realize_smoothMonogenic hP.2).smoothMonogenicAt x)
  rw [cliffordPolynomialRealize_smul_of_mem_homogeneous hP.1, Real.rpow_natCast]

/-- **Outer spherical monogenics of order `k` are `Γ`-eigenfunctions with eigenvalue
`k + n − 1`** off the origin: Euler's identity with degree `−(k + n − 1)`.  With the previous
theorem, `M⁺(k)` and `M⁻(k)` lie in the eigenspaces `−k` and `k + n − 1`, the two values
[DSS92, II.1.12.1, Proposition 3 (i), p. 218] finds on `x^s P_k` for `s` even and odd. -/
theorem smoothAngular_of_isOuterSphericalMonogenic {k : ℕ}
    {F : EuclideanPoint n → EuclideanCliffordAlgebra n} (hF : IsOuterSphericalMonogenic k F)
    {x : EuclideanPoint n} (hx : x ≠ 0) :
    smoothAngular F x = ((k : ℝ) + n - 1) • F x := by
  rw [smoothAngular_eq_of_homogeneous (fun t ht => hF.2 t ht x) (hF.1 x hx), ← neg_smul]
  congr 1
  ring

/-- `D(x F) = (2k + n − 2) F` off the origin for an outer spherical monogenic of order `k`. -/
theorem smoothDirac_smoothPosition_of_isOuterSphericalMonogenic {k : ℕ}
    {F : EuclideanPoint n → EuclideanCliffordAlgebra n} (hF : IsOuterSphericalMonogenic k F)
    {x : EuclideanPoint n} (hx : x ≠ 0) :
    smoothDirac (smoothPosition F) x = ((2 * k + n - 2 : ℝ)) • F x := by
  rw [smoothDirac_smoothPosition_of_homogeneous (fun t ht => hF.2 t ht x) (hF.1 x hx),
    ← neg_smul]
  congr 1
  ring

end CliffordAnalysis
