/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Sphere.SphereIntegralRadialCoordTaylor
public import ClassicalAnalysis.DistributionTheory.MonomialPseudofunction

/-!
# Weighted spherical means and their finite parts

[BDS04, §§8–9] generalizes the spherical means `Σ⁰[φ]`, `Σ¹[φ]` of [BDS04, §3] by a weight on
the sphere: a spherical monogenic `P_p(ω)`, or `ωP_p(ω)`, `P_p(ω)ω`. In coordinates every such
mean is a real combination of

`M_w[φ](r) = ∫_{S^{m−1}} w(ω) φ(rω) dσ(ω)`

for a real weight `w` on `ℝ^m`, read on the sphere (`sphereIntegralRadialWeight`; `w = 1` is
`sphereIntegralRadial`, `w = xⱼ` is `sphereIntegralRadialCoord`), and the distributions of
[BDS04, §9] apply `Fp r₊^ν` to `rᵉ M_w[φ]` (`weightedFinitePart`, with the finite part of
`ClassicalAnalysis/DistributionTheory/MonomialPseudofunction.lean`, defined for every real `ν`). Here `φ` is smooth with
compact support:

* `contDiff_sphereIntegralRadialWeight`, `hasCompactSupport_sphereIntegralRadialWeight` — `M_w[φ]`
  is a test function on the real line, for `w` continuous;
* `sphereIntegralRadialWeight_neg` — `M_w[φ](−r) = (−1)^d M_w[φ](r)` when `w(−x) = (−1)^d w(x)`;
* `sphereIntegralRadial_mul_eq`, `sphereIntegralRadialCoord_mul_eq` — for `w` homogeneous of
  degree `q`, `∫ (wφ)(rω) dσ = r^q M_w[φ](r)` and `∫ ωⱼ(wφ)(rω) dσ = r^q M_{xⱼw}[φ](r)`, `r > 0`;
* `sphereIntegralRadialWeight_coordDeriv` — **the flux identity**: for `w` smooth and homogeneous
  of degree `q`, `M_{∂ⱼw}[φ] + r M_w[∂ⱼφ] = r ∂_r M_{xⱼw}[φ] + (q + m − 1) M_{xⱼw}[φ]`, `r > 0`,
  from [BDKS05, Proposition 3.4 (ii)] at `p = 0` applied to `wφ`
  (`mul_sphereIntegralRadial_coordDeriv`);
* `neg_weightedFinitePart_coordDeriv` — **the Dirac rule in one coordinate**:
  `−⟨Fp r^ν, rᵉM_w[∂ⱼφ]⟩ = (ν − q − m + 1 + e)⟨Fp r^{ν−1}, rᵉM_{xⱼw}[φ]⟩ +
  ⟨Fp r^{ν−1}, rᵉM_{∂ⱼw}[φ]⟩ + ∑_{i ≤ N, ν + i = 0} cᵢ`, `cᵢ` the Taylor coefficients of
  `rᵉM_{xⱼw}[φ]`: the multiplication and derivative rules of `Fp` on the flux identity;
* `sum_smul_eq_sum_smul_of_sphere` — **the Clifford assembly**: a functional of the weight that is
  linear and sees only the sphere maps two families `∑ᵢ wᵢ cᵢ = ∑ₖ w′ₖ c′ₖ`, equal on the sphere
  with constant coefficients in a finite-dimensional space, to equal sums: what turns the
  coordinate identities into the Clifford ones of [BDS04, §§10–11];
* `sum_weightedFinitePart_smul_congr`, `sum_mean_smul_congr`, `sum_deriv_mean_smul_congr` — its
  instances for the finite parts and for the values and derivatives of `rᵉM_w[φ]` at `r`;
* `mul_pow_mul_sphereIntegralRadialWeight_coordDeriv` — the flux identity times `rᵉ`:
  `r(rᵉM_w[∂ⱼφ]) = r∂_r(rᵉM_{xⱼw}[φ]) + (q + m − 1 − e)rᵉM_{xⱼw}[φ] − rᵉM_{∂ⱼw}[φ]`;
* `weightedFinitePart_eq_sphereArea_mul` — `⟨Fp r₊^ν, rᵉM_w[φ]⟩ = a_m⟨Fp r₊^ν, (rᵉ/a_m)M_w[φ]⟩`, the
  normalization of the spherical means `Σ_p` of [BDKD10, (83)–(86)];
* `weightedFinitePart_eq_integral` — **above the poles the finite part is a locally integrable
  function**: for `ν + e > −1`, `⟨Fp r₊^ν, rᵉM_w[φ]⟩ = ∫ |y|^{ν+e−m+1} w(y/|y|) φ(y) dy`;
* `tendsto_setIntegral_weight_div_rpow_neg` — **at `ν = −1` it is a principal value** when
  `M_w[φ](0) = 0`: `lim_{ε→0⁺} ∫_{|x|>ε} w(x/|x|) φ(x)/|x|^m dV(x)`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace ClassicalAnalysis

variable {m : ℕ} {φ : EuclideanPoint m → ℝ}

variable (m) in
/-- **The weighted spherical mean** `M_w[φ](r) = ∫_{S^{m−1}} w(ω) φ(rω) dσ(ω)`, the weight `w`
read on the sphere. -/
def sphereIntegralRadialWeight (w φ : EuclideanPoint m → ℝ) (r : ℝ) : ℝ :=
  ∫ u, w (euclideanSpaceEquiv m u) * φ (r • euclideanSpaceEquiv m u) ∂sphereMeasure m

theorem contDiff_sphereIntegralRadialWeight {w : EuclideanPoint m → ℝ} (hw : Continuous w)
    (hφ : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ (sphereIntegralRadialWeight m w φ) := by
  have hK : ContDiffOn ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin m) =>
      φ (q.1 • euclideanSpaceEquiv m q.2)) univ :=
    (hφ.comp (contDiff_fst.smul ((euclideanSpaceEquiv m).contDiff.comp contDiff_snd))).contDiffOn
  have h := contDiffOn_integral_of_contDiffOn (μ := sphereMeasure m) isOpen_univ hK
    continuous_subtype_val (c := fun u : unitSphere m => w (euclideanSpaceEquiv m u))
    (hw.comp ((euclideanSpaceEquiv m).continuous.comp continuous_subtype_val)) isOpen_univ
    fun _ _ _ => mem_univ _
  rw [contDiffOn_univ] at h
  have heq : (fun x : ℝ => ∫ a : unitSphere m, (fun u : unitSphere m =>
      w (euclideanSpaceEquiv m u)) a *
      (fun q : ℝ × EuclideanSpace ℝ (Fin m) => φ (q.1 • euclideanSpaceEquiv m q.2))
        (x, (a : EuclideanSpace ℝ (Fin m))) ∂sphereMeasure m) = sphereIntegralRadialWeight m w φ :=
    funext fun r => by simp [sphereIntegralRadialWeight]
  rwa [heq] at h

theorem sphereIntegralRadialWeight_eq_zero_of_le {w : EuclideanPoint m → ℝ} {R : ℝ}
    (h : ∀ x, R ≤ euclideanNorm x → φ x = 0) {r : ℝ} (hr : R ≤ |r|) :
    sphereIntegralRadialWeight m w φ r = 0 := by
  have : ∀ u : unitSphere m, φ (r • euclideanSpaceEquiv m u) = 0 := fun u =>
    h _ (by rw [euclideanNorm_smul_unitSphere]; exact hr)
  simp [sphereIntegralRadialWeight, this]

theorem hasCompactSupport_sphereIntegralRadialWeight (w : EuclideanPoint m → ℝ)
    (hcs : HasCompactSupport φ) : HasCompactSupport (sphereIntegralRadialWeight m w φ) := by
  obtain ⟨R, -, h⟩ := exists_eq_zero_of_hasCompactSupport hcs
  exact HasCompactSupport.intro (isCompact_Icc (a := -R) (b := R)) fun r hr =>
    sphereIntegralRadialWeight_eq_zero_of_le h (le_abs_of_notMem_Icc hr)

/-- `M_w` sees `w` only on the sphere. -/
theorem sphereIntegralRadialWeight_congr {w w' : EuclideanPoint m → ℝ}
    (h : ∀ u : unitSphere m, w (euclideanSpaceEquiv m u) = w' (euclideanSpaceEquiv m u)) :
    sphereIntegralRadialWeight m w φ = sphereIntegralRadialWeight m w' φ := by
  funext r
  simp only [sphereIntegralRadialWeight, h]

theorem integrable_weight_mul (w : EuclideanPoint m → ℝ) (hw : Continuous w)
    (hφ : Continuous φ) (r : ℝ) :
    Integrable (fun u : unitSphere m => w (euclideanSpaceEquiv m u) *
      φ (r • euclideanSpaceEquiv m u)) (sphereMeasure m) :=
  integrable_sphereMeasure_of_continuous (by fun_prop)

theorem sphereIntegralRadialWeight_add {w w' : EuclideanPoint m → ℝ} (hw : Continuous w)
    (hw' : Continuous w') (hφ : Continuous φ) (r : ℝ) :
    sphereIntegralRadialWeight m (w + w') φ r =
      sphereIntegralRadialWeight m w φ r + sphereIntegralRadialWeight m w' φ r := by
  rw [sphereIntegralRadialWeight, sphereIntegralRadialWeight, sphereIntegralRadialWeight,
    ← integral_add (integrable_weight_mul w hw hφ r) (integrable_weight_mul w' hw' hφ r)]
  congr 1
  funext u
  simp only [Pi.add_apply]
  ring

theorem sphereIntegralRadialWeight_smul (a : ℝ) (w : EuclideanPoint m → ℝ) (r : ℝ) :
    sphereIntegralRadialWeight m (a • w) φ r = a * sphereIntegralRadialWeight m w φ r := by
  rw [sphereIntegralRadialWeight, sphereIntegralRadialWeight, ← integral_const_mul]
  congr 1
  funext u
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- **The parity of `M_w`**: `M_w[φ](−r) = (−1)^d M_w[φ](r)` when `w(−x) = (−1)^d w(x)`. -/
theorem sphereIntegralRadialWeight_neg {w : EuclideanPoint m → ℝ} {d : ℕ}
    (hw : ∀ x, w (-x) = (-1) ^ d * w x) (φ : EuclideanPoint m → ℝ) (r : ℝ) :
    sphereIntegralRadialWeight m w φ (-r) = (-1) ^ d * sphereIntegralRadialWeight m w φ r := by
  have h := integral_comp_linearIsometrySphereHomeomorph (n := m) (LinearIsometryEquiv.neg ℝ)
    (fun u : unitSphere m => w (euclideanSpaceEquiv m u) * φ (r • euclideanSpaceEquiv m u))
  simp only [coe_linearIsometrySphereHomeomorph, LinearIsometryEquiv.coe_neg,
    map_neg, smul_neg] at h
  rw [sphereIntegralRadialWeight, sphereIntegralRadialWeight, ← h, ← integral_const_mul]
  congr 1
  funext u
  rw [hw, neg_smul]
  have h1 : ((-1 : ℝ) ^ d) * (-1) ^ d = 1 := by rw [← mul_pow]; norm_num
  linear_combination (-(w (euclideanSpaceEquiv m u) * φ (-(r • euclideanSpaceEquiv m u)))) * h1

/-! ## Homogeneous weights -/

/-- For `w` homogeneous of degree `q`, `∫ (wφ)(rω) dσ = r^q M_w[φ](r)`, `r > 0`. -/
theorem sphereIntegralRadial_mul_eq {w : EuclideanPoint m → ℝ} {q : ℕ}
    (hw : ∀ t : ℝ, 0 < t → ∀ x, w (t • x) = t ^ q * w x) {r : ℝ} (hr : 0 < r) :
    sphereIntegralRadial m (fun x => w x * φ x) r = r ^ q * sphereIntegralRadialWeight m w φ r := by
  rw [sphereIntegralRadial, sphereIntegralRadialWeight, ← integral_const_mul]
  congr 1
  funext u
  rw [hw r hr]
  ring

/-- For `w` homogeneous of degree `q`, `∫ ωⱼ(wφ)(rω) dσ = r^q M_{xⱼw}[φ](r)`, `r > 0`. -/
theorem sphereIntegralRadialCoord_mul_eq {w : EuclideanPoint m → ℝ} {q : ℕ}
    (hw : ∀ t : ℝ, 0 < t → ∀ x, w (t • x) = t ^ q * w x) (j : Fin m) {r : ℝ} (hr : 0 < r) :
    sphereIntegralRadialCoord m j (fun x => w x * φ x) r =
      r ^ q * sphereIntegralRadialWeight m (fun x => x j * w x) φ r := by
  rw [sphereIntegralRadialCoord, sphereIntegralRadialWeight, ← integral_const_mul]
  congr 1
  funext u
  rw [hw r hr, euclideanSpaceEquiv_apply_coord]
  ring

/-- The partial derivatives of a homogeneous `w` of degree `q`: `t ∂ⱼw(tx) = t^q ∂ⱼw(x)`. -/
theorem mul_coordDeriv_smul_of_homogeneous {w : EuclideanPoint m → ℝ} (hw' : Differentiable ℝ w)
    {q : ℕ} (hw : ∀ t : ℝ, 0 < t → ∀ x, w (t • x) = t ^ q * w x) (j : Fin m) {t : ℝ} (ht : 0 < t)
    (x : EuclideanPoint m) : t * coordDeriv j w (t • x) = t ^ q * coordDeriv j w x := by
  have hfun : (fun y : EuclideanPoint m => w (t • y)) = fun y => t ^ q * w y :=
    funext fun y => hw t ht y
  have h1 : fderiv ℝ (fun y : EuclideanPoint m => w (t • y)) x (Pi.single j 1) =
      t * coordDeriv j w (t • x) := by
    have : HasFDerivAt (fun y : EuclideanPoint m => w (t • y))
        ((fderiv ℝ w (t • x)).comp (t • ContinuousLinearMap.id ℝ (EuclideanPoint m))) x :=
      (hw' (t • x)).hasFDerivAt.comp x ((hasFDerivAt_id x).const_smul t)
    rw [this.fderiv]
    simp [coordDeriv]
  have h2 : fderiv ℝ (fun y : EuclideanPoint m => t ^ q * w y) x (Pi.single j 1) =
      t ^ q * coordDeriv j w x := by
    rw [fderiv_const_mul (hw' x)]
    simp [coordDeriv]
  rw [← h1, ← h2, hfun]

/-- `∂ⱼ(wφ) = (∂ⱼw)φ + w ∂ⱼφ`. -/
theorem coordDeriv_mul_weight {w : EuclideanPoint m → ℝ} (hw : Differentiable ℝ w)
    (hφ : Differentiable ℝ φ) (j : Fin m) (y : EuclideanPoint m) :
    coordDeriv j (fun x => w x * φ x) y = coordDeriv j w y * φ y + w y * coordDeriv j φ y := by
  rw [coordDeriv, fderiv_fun_mul (hw y) (hφ y)]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul,
    coordDeriv]
  ring

/-- **The flux identity for a homogeneous weight**: for `w` smooth and homogeneous of degree `q`,
and `r > 0`, `M_{∂ⱼw}[φ](r) + r M_w[∂ⱼφ](r) = r ∂_r M_{xⱼw}[φ](r) + (q + m − 1) M_{xⱼw}[φ](r)`. -/
theorem sphereIntegralRadialWeight_coordDeriv (hm : 0 < m) (hφ : ContDiff ℝ ∞ φ)
    {w : EuclideanPoint m → ℝ} (hws : ContDiff ℝ ∞ w) {q : ℕ}
    (hw : ∀ t : ℝ, 0 < t → ∀ x, w (t • x) = t ^ q * w x) (j : Fin m) {r : ℝ} (hr : 0 < r) :
    sphereIntegralRadialWeight m (coordDeriv j w) φ r +
        r * sphereIntegralRadialWeight m w (coordDeriv j φ) r =
      r * deriv (sphereIntegralRadialWeight m (fun x => x j * w x) φ) r +
        ((q : ℝ) + m - 1) * sphereIntegralRadialWeight m (fun x => x j * w x) φ r := by
  have hwd : Differentiable ℝ w := hws.differentiable (by simp)
  have hφd : Differentiable ℝ φ := hφ.differentiable (by simp)
  have hψ : ContDiff ℝ ∞ (fun x => w x * φ x) := hws.mul hφ
  have hflux := mul_sphereIntegralRadial_coordDeriv hm hψ j hr
  -- the left side
  have hL : r * sphereIntegralRadial m (coordDeriv j (fun x => w x * φ x)) r =
      r ^ q * sphereIntegralRadialWeight m (coordDeriv j w) φ r +
        r ^ q * (r * sphereIntegralRadialWeight m w (coordDeriv j φ) r) := by
    rw [sphereIntegralRadial, sphereIntegralRadialWeight, sphereIntegralRadialWeight,
      ← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
      ← integral_add]
    · congr 1
      funext u
      rw [coordDeriv_mul_weight hwd hφd, mul_add, ← mul_assoc,
        mul_coordDeriv_smul_of_homogeneous hwd hw j hr, hw r hr]
      ring
    · exact (integrable_weight_mul _ (contDiff_coordDeriv hws j).continuous hφ.continuous
        r).const_mul _
    · exact ((integrable_weight_mul _ hws.continuous (contDiff_coordDeriv hφ j).continuous
        r).const_mul _).const_mul _
  -- the right side
  set M := sphereIntegralRadialWeight m (fun x => x j * w x) φ with hM
  have hMd : ContDiff ℝ ∞ M :=
    contDiff_sphereIntegralRadialWeight ((continuous_apply j).mul hws.continuous) hφ
  have hEq : sphereIntegralRadialCoord m j (fun x => w x * φ x) =ᶠ[𝓝 r]
      fun s => s ^ q * M s := by
    filter_upwards [Ioi_mem_nhds hr] with s hs
    exact sphereIntegralRadialCoord_mul_eq hw j hs
  have hD : deriv (sphereIntegralRadialCoord m j (fun x => w x * φ x)) r =
      (q : ℝ) * r ^ (q - 1) * M r + r ^ q * deriv M r := by
    rw [hEq.deriv_eq]
    have := (hasDerivAt_pow q r).mul ((hMd.differentiable (by simp)) r).hasDerivAt
    exact this.deriv
  rw [hL, hD, sphereIntegralRadialCoord_mul_eq hw j hr] at hflux
  have hrq : r * ((q : ℝ) * r ^ (q - 1)) = q * r ^ q := by
    rcases q with _ | q
    · simp
    · rw [Nat.add_sub_cancel, pow_succ]; push_cast; ring
  have hpos : 0 < r ^ q := pow_pos hr q
  refine mul_left_cancel₀ hpos.ne' ?_
  linear_combination hflux + M r * hrq

/-! ## The finite parts -/

variable (m) in
/-- **`⟨Fp r₊^ν, rᵉ M_w[φ]⟩`**, the finite part of `ClassicalAnalysis/DistributionTheory/MonomialPseudofunction.lean`
applied to the weighted spherical mean, for every real `ν`. -/
def weightedFinitePart (e : ℕ) (ν : ℝ) (w φ : EuclideanPoint m → ℝ) : ℝ :=
  finitePartPow ν (fun r => r ^ e * sphereIntegralRadialWeight m w φ r)

theorem contDiff_pow_mul_sphereIntegralRadialWeight {w : EuclideanPoint m → ℝ}
    (hw : Continuous w) (hφ : ContDiff ℝ ∞ φ) (e : ℕ) :
    ContDiff ℝ ∞ (fun r => r ^ e * sphereIntegralRadialWeight m w φ r) :=
  (contDiff_id.pow e).mul (contDiff_sphereIntegralRadialWeight hw hφ)

theorem hasCompactSupport_pow_mul_sphereIntegralRadialWeight (w : EuclideanPoint m → ℝ)
    (hcs : HasCompactSupport φ) (e : ℕ) :
    HasCompactSupport (fun r => r ^ e * sphereIntegralRadialWeight m w φ r) :=
  (hasCompactSupport_sphereIntegralRadialWeight w hcs).mul_left

/-- **The spherical means of [BDKD10, (83)–(86)] carry `1/a_m`**: `⟨Fp r₊^ν, rᵉM_w[φ]⟩ =
a_m⟨Fp r₊^ν, (rᵉ/a_m)M_w[φ]⟩`, `a_m = σ(S^{m−1})`, `m ≥ 1`. -/
theorem weightedFinitePart_eq_sphereArea_mul (hm : 0 < m) {w : EuclideanPoint m → ℝ}
    (hw : Continuous w) (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) (e : ℕ) (ν : ℝ) :
    weightedFinitePart m e ν w φ = sphereArea m *
      finitePartPow ν (fun r => r ^ e / sphereArea m * sphereIntegralRadialWeight m w φ r) := by
  have ha : sphereArea m ≠ 0 := (sphereArea_pos hm).ne'
  have e1 : (fun r => r ^ e / sphereArea m * sphereIntegralRadialWeight m w φ r) =
      fun r => (sphereArea m)⁻¹ * (r ^ e * sphereIntegralRadialWeight m w φ r) :=
    funext fun r => by ring
  rw [e1, finitePartPow_const_mul (contDiff_pow_mul_sphereIntegralRadialWeight hw hφ e)
    (hasCompactSupport_pow_mul_sphereIntegralRadialWeight w hcs e), ← mul_assoc, mul_inv_cancel₀ ha,
    one_mul, weightedFinitePart]

/-- **The Dirac rule in one coordinate**, for every real `ν`: for `w` smooth and homogeneous of
degree `q`, `−⟨Fp r^ν, rᵉM_w[∂ⱼφ]⟩ = (ν − (q + m − 1 − e))⟨Fp r^{ν−1}, rᵉM_{xⱼw}[φ]⟩ +
⟨Fp r^{ν−1}, rᵉM_{∂ⱼw}[φ]⟩ + ∑_{i ≤ N, ν + i = 0} cᵢ`, with `cᵢ` the Taylor coefficients of
`G = rᵉM_{xⱼw}[φ]` and any `N` with `ν + N > −1`. -/
theorem neg_weightedFinitePart_coordDeriv (hm : 0 < m) (hφ : ContDiff ℝ ∞ φ)
    (hcs : HasCompactSupport φ) {w : EuclideanPoint m → ℝ} (hws : ContDiff ℝ ∞ w) {q : ℕ}
    (hw : ∀ t : ℝ, 0 < t → ∀ x, w (t • x) = t ^ q * w x) (j : Fin m) (e : ℕ) {ν : ℝ} {N : ℕ}
    (hN : -1 < ν + N) :
    -weightedFinitePart m e ν w (coordDeriv j φ) =
      (ν - ((q : ℝ) + m - 1 - e)) * weightedFinitePart m e (ν - 1) (fun x => x j * w x) φ +
        weightedFinitePart m e (ν - 1) (coordDeriv j w) φ +
        ∑ i ∈ Finset.range (N + 1),
          iteratedDeriv i (fun r => r ^ e * sphereIntegralRadialWeight m (fun x => x j * w x) φ r)
            0 / (i.factorial : ℝ) * (1 - (ν + i) / (ν + i)) := by
  have hxw : Continuous (fun x : EuclideanPoint m => x j * w x) :=
    (continuous_apply j).mul hws.continuous
  have hdw : Continuous (coordDeriv j w) := (contDiff_coordDeriv hws j).continuous
  set G := fun r => r ^ e * sphereIntegralRadialWeight m (fun x => x j * w x) φ r with hG
  set H := fun r => r ^ e * sphereIntegralRadialWeight m (coordDeriv j w) φ r with hH
  set F := fun r => r ^ e * sphereIntegralRadialWeight m w (coordDeriv j φ) r with hF
  have hGs : ContDiff ℝ ∞ G := contDiff_pow_mul_sphereIntegralRadialWeight hxw hφ e
  have hHs : ContDiff ℝ ∞ H := contDiff_pow_mul_sphereIntegralRadialWeight hdw hφ e
  have hFs : ContDiff ℝ ∞ F :=
    contDiff_pow_mul_sphereIntegralRadialWeight hws.continuous (contDiff_coordDeriv hφ j) e
  have hGc : HasCompactSupport G := hasCompactSupport_pow_mul_sphereIntegralRadialWeight _ hcs e
  have hHc : HasCompactSupport H := hasCompactSupport_pow_mul_sphereIntegralRadialWeight _ hcs e
  have hFc : HasCompactSupport F := hasCompactSupport_pow_mul_sphereIntegralRadialWeight _
    (hcs.fderiv_apply (𝕜 := ℝ) _) e
  have hG's : ContDiff ℝ ∞ (deriv G) := (contDiff_infty_iff_deriv.1 hGs).2
  set a : ℝ := (q : ℝ) + m - 1 - e with ha
  -- `r F = r G′ + a G − H` on `(0, ∞)`
  have hpt : EqOn (fun r => r * F r) (fun r => r * deriv G r + (a * G r + (-1) * H r)) (Ioi 0) := by
    intro r hr
    have hr : (0 : ℝ) < r := hr
    have hflux := sphereIntegralRadialWeight_coordDeriv hm hφ hws hw j hr
    set M := sphereIntegralRadialWeight m (fun x => x j * w x) φ
    have hMd : DifferentiableAt ℝ M r :=
      ((contDiff_sphereIntegralRadialWeight hxw hφ).differentiable (by simp)) r
    have hdG : deriv G r = (e : ℝ) * r ^ (e - 1) * M r + r ^ e * deriv M r := by
      have := (hasDerivAt_pow e r).mul hMd.hasDerivAt
      exact this.deriv
    have hre : r * ((e : ℝ) * r ^ (e - 1)) = e * r ^ e := by
      rcases e with _ | e
      · simp
      · rw [Nat.add_sub_cancel, pow_succ]; push_cast; ring
    show r * F r = r * deriv G r + (a * G r + (-1) * H r)
    rw [hdG]
    simp only [hF, hG, hH]
    rw [ha]
    linear_combination r ^ e * hflux - M r * hre
  have h1 : finitePartPow ν F = finitePartPow (ν - 1) (fun r => r * F r) := by
    rw [finitePartPow_mul_id hFs hFc, sub_add_cancel]
  have h2 : finitePartPow (ν - 1) (fun r => r * F r) =
      finitePartPow (ν - 1) (fun r => r * deriv G r) + (a * finitePartPow (ν - 1) G +
        (-1) * finitePartPow (ν - 1) H) := by
    have c1 : ContDiff ℝ ∞ (fun r : ℝ => r * F r) := contDiff_id.mul hFs
    have c2 : ContDiff ℝ ∞ (fun r : ℝ => r * deriv G r) := contDiff_id.mul hG's
    have c3 : ContDiff ℝ ∞ (fun r : ℝ => a * G r) := contDiff_const.mul hGs
    have c4 : ContDiff ℝ ∞ (fun r : ℝ => (-1) * H r) := contDiff_const.mul hHs
    have c34 : ContDiff ℝ ∞ (fun r : ℝ => a * G r + (-1) * H r) := c3.add c4
    have k2 : HasCompactSupport (fun r : ℝ => r * deriv G r) := hGc.deriv.mul_left
    have k3 : HasCompactSupport (fun r : ℝ => a * G r) := hGc.mul_left
    have k4 : HasCompactSupport (fun r : ℝ => (-1) * H r) := hHc.mul_left
    rw [finitePartPow_congr_Ioi c1 hFc.mul_left (c2.add c34) (k2.add (k3.add k4)) hpt,
      finitePartPow_add c2 k2 c34 (k3.add k4), finitePartPow_add c3 k3 c4 k4,
      finitePartPow_const_mul hGs hGc, finitePartPow_const_mul hHs hHc]
  have h3 : finitePartPow (ν - 1) (fun r => r * deriv G r) = finitePartPow ν (deriv G) := by
    rw [finitePartPow_mul_id hG's hGc.deriv, sub_add_cancel]
  have h4 := neg_finitePartPow_deriv hGs hGc hN
  simp only [weightedFinitePart]
  rw [← hF, ← hG, ← hH, h1, h2, h3]
  linear_combination h4

/-! ## The Clifford assembly -/

/-- A functional of the weight, additive and homogeneous on continuous weights, of a finite
combination. -/
theorem functional_sum_mul (L : (EuclideanPoint m → ℝ) → ℝ)
    (hadd : ∀ w w', Continuous w → Continuous w' → L (w + w') = L w + L w')
    (hsmul : ∀ (a : ℝ) w, Continuous w → L (a • w) = a * L w) {τ : Type*} [Fintype τ]
    (u : τ → EuclideanPoint m → ℝ) (b : τ → ℝ) (hu : ∀ t, Continuous (u t)) :
    L (fun x => ∑ t, b t * u t x) = ∑ t, b t * L (u t) := by
  classical
  have hzero : L 0 = 0 := by
    have := hsmul 0 0 continuous_const
    simpa using this
  have key : ∀ s : Finset τ, L (fun x => ∑ t ∈ s, b t * u t x) = ∑ t ∈ s, b t * L (u t) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact hzero
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      have hc : Continuous (fun x => ∑ t ∈ s, b t * u t x) :=
        continuous_finsetSum _ fun t _ => continuous_const.mul (hu t)
      rw [show (fun x => b a * u a x + ∑ t ∈ s, b t * u t x) =
        (b a • u a) + (fun x => ∑ t ∈ s, b t * u t x) from rfl,
        hadd _ _ ((hu a).const_smul (b a)) hc, hsmul _ _ (hu a), ih]
  exact key Finset.univ

/-- **The Clifford assembly**: let `L` be a functional of the weight, additive and homogeneous on
continuous weights and seeing them only on the sphere. If the two families `∑ᵢ wᵢ(ω) cᵢ` and
`∑ₖ w′ₖ(ω) c′ₖ`, with continuous weights and constant coefficients in a finite-dimensional real
space, are equal on the sphere, then `∑ᵢ L(wᵢ) cᵢ = ∑ₖ L(w′ₖ) c′ₖ`. -/
theorem sum_smul_eq_sum_smul_of_sphere {V : Type*} [AddCommGroup V] [Module ℝ V]
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (L : (EuclideanPoint m → ℝ) → ℝ)
    (hadd : ∀ w w', Continuous w → Continuous w' → L (w + w') = L w + L w')
    (hsmul : ∀ (a : ℝ) w, Continuous w → L (a • w) = a * L w)
    (hsph : ∀ w w', (∀ u : unitSphere m, w (euclideanSpaceEquiv m u) =
      w' (euclideanSpaceEquiv m u)) → L w = L w')
    (w : ι → EuclideanPoint m → ℝ) (c : ι → V) (w' : κ → EuclideanPoint m → ℝ) (c' : κ → V)
    (hw : ∀ i, Continuous (w i)) (hw' : ∀ k, Continuous (w' k))
    (h : ∀ u : unitSphere m, ∑ i, w i (euclideanSpaceEquiv m u) • c i =
      ∑ k, w' k (euclideanSpaceEquiv m u) • c' k) :
    ∑ i, L (w i) • c i = ∑ k, L (w' k) • c' k := by
  classical
  rw [← sub_eq_zero]
  refine (Module.forall_dual_apply_eq_zero_iff ℝ _).1 fun f => ?_
  rw [map_sub, map_sum, map_sum, sub_eq_zero]
  simp only [map_smul, smul_eq_mul]
  have e1 : ∑ i, L (w i) * f (c i) = L (fun x => ∑ i, f (c i) * w i x) := by
    rw [functional_sum_mul L hadd hsmul w (fun i => f (c i)) hw]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have e2 : ∑ k, L (w' k) * f (c' k) = L (fun x => ∑ k, f (c' k) * w' k x) := by
    rw [functional_sum_mul L hadd hsmul w' (fun k => f (c' k)) hw']
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  rw [e1, e2]
  refine hsph _ _ fun u => ?_
  have := congrArg f (h u)
  simp only [map_sum, map_smul, smul_eq_mul] at this
  simpa only [mul_comm] using this

theorem weightedFinitePart_add (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) (e : ℕ) (ν : ℝ)
    {w w' : EuclideanPoint m → ℝ} (hw : Continuous w) (hw' : Continuous w') :
    weightedFinitePart m e ν (w + w') φ = weightedFinitePart m e ν w φ +
      weightedFinitePart m e ν w' φ := by
  rw [weightedFinitePart, weightedFinitePart, weightedFinitePart, ← finitePartPow_add
    (contDiff_pow_mul_sphereIntegralRadialWeight hw hφ e)
    (hasCompactSupport_pow_mul_sphereIntegralRadialWeight _ hcs e)
    (contDiff_pow_mul_sphereIntegralRadialWeight hw' hφ e)
    (hasCompactSupport_pow_mul_sphereIntegralRadialWeight _ hcs e)]
  congr 1
  funext r
  rw [sphereIntegralRadialWeight_add hw hw' hφ.continuous]
  ring

theorem weightedFinitePart_smul (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) (e : ℕ) (ν : ℝ)
    (a : ℝ)
    {w : EuclideanPoint m → ℝ} (hw : Continuous w) :
    weightedFinitePart m e ν (a • w) φ = a * weightedFinitePart m e ν w φ := by
  rw [weightedFinitePart, weightedFinitePart, ← finitePartPow_const_mul
    (contDiff_pow_mul_sphereIntegralRadialWeight hw hφ e)
    (hasCompactSupport_pow_mul_sphereIntegralRadialWeight w hcs e)]
  congr 1
  funext r
  rw [sphereIntegralRadialWeight_smul]
  ring

theorem weightedFinitePart_congr {e : ℕ} {ν : ℝ} {w w' : EuclideanPoint m → ℝ}
    (h : ∀ u : unitSphere m, w (euclideanSpaceEquiv m u) = w' (euclideanSpaceEquiv m u)) :
    weightedFinitePart m e ν w φ = weightedFinitePart m e ν w' φ := by
  rw [weightedFinitePart, weightedFinitePart, sphereIntegralRadialWeight_congr h]

/-- **The Clifford assembly of the finite parts**: families of weights equal on the sphere give
equal Clifford-valued finite parts. -/
theorem sum_weightedFinitePart_smul_congr {V : Type*} [AddCommGroup V] [Module ℝ V]
    {ι κ : Type*} [Fintype ι] [Fintype κ] (hφ : ContDiff ℝ ∞ φ)
    (hcs : HasCompactSupport φ) (e : ℕ) (ν : ℝ)
    (w : ι → EuclideanPoint m → ℝ) (c : ι → V) (w' : κ → EuclideanPoint m → ℝ) (c' : κ → V)
    (hw : ∀ i, Continuous (w i)) (hw' : ∀ k, Continuous (w' k))
    (h : ∀ u : unitSphere m, ∑ i, w i (euclideanSpaceEquiv m u) • c i =
      ∑ k, w' k (euclideanSpaceEquiv m u) • c' k) :
    ∑ i, weightedFinitePart m e ν (w i) φ • c i = ∑ k, weightedFinitePart m e ν (w' k) φ • c' k :=
  sum_smul_eq_sum_smul_of_sphere (fun u => weightedFinitePart m e ν u φ)
    (fun _ _ hu hu' => weightedFinitePart_add hφ hcs e ν hu hu')
    (fun a _ hu => weightedFinitePart_smul hφ hcs e ν a hu) (fun _ _ h => weightedFinitePart_congr h)
    w c w' c' hw hw' h

/-! ## Above the poles: locally integrable functions -/

/-- `⟨Fp r₊^ν, r^{e+1}M_w[φ]⟩ = ⟨Fp r₊^{ν+1}, rᵉM_w[φ]⟩`, the multiplication rule. -/
theorem weightedFinitePart_succ {w : EuclideanPoint m → ℝ} (hw : Continuous w)
    (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) (e : ℕ) (ν : ℝ) :
    weightedFinitePart m (e + 1) ν w φ = weightedFinitePart m e (ν + 1) w φ := by
  rw [weightedFinitePart, weightedFinitePart, ← finitePartPow_mul_id
    (contDiff_pow_mul_sphereIntegralRadialWeight hw hφ e)
    (hasCompactSupport_pow_mul_sphereIntegralRadialWeight w hcs e)]
  congr 1
  funext r
  ring

theorem weightedFinitePart_eq_zero_add {w : EuclideanPoint m → ℝ} (hw : Continuous w)
    (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) (e : ℕ) (ν : ℝ) :
    weightedFinitePart m e ν w φ = weightedFinitePart m 0 (ν + e) w φ := by
  induction e generalizing ν with
  | zero => simp
  | succ e ih =>
    rw [weightedFinitePart_succ hw hφ hcs, ih]
    push_cast
    ring_nf

/-- **Above the poles `Fp r₊^ν rᵉM_w[φ]` is a locally integrable function**: for `ν + e > −1`,
`⟨Fp r₊^ν, rᵉM_w[φ]⟩ = ∫ |y|^{ν+e−m+1} w(y/|y|) φ(y) dy`, by polar integration. -/
theorem weightedFinitePart_eq_integral (hm : 0 < m) {w : EuclideanPoint m → ℝ}
    (hw : Continuous w) (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) (e : ℕ) {ν : ℝ}
    (hν : -1 < ν + e) :
    weightedFinitePart m e ν w φ =
      ∫ y, euclideanNorm y ^ (ν + e - m + 1) * (w ((euclideanNorm y)⁻¹ • y) * φ y) := by
  set a := ν + e - m + 1 with ha
  have has : -(m : ℝ) < a := by rw [ha]; linarith
  -- a bound for `w` on the directions
  obtain ⟨C, hC⟩ := ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m)) 1).image
    (euclideanSpaceEquiv m).continuous).exists_bound_of_continuousOn hw.continuousOn
  have hdir : ∀ y : EuclideanPoint m, ‖w ((euclideanNorm y)⁻¹ • y)‖ ≤ C := fun y => by
    refine hC _ ⟨(euclideanSpaceEquiv m).symm ((euclideanNorm y)⁻¹ • y), ?_, by simp⟩
    rw [Metric.mem_closedBall, dist_zero_right, norm_euclideanSpaceEquiv_symm,
      euclideanNorm_smul, abs_inv,
      abs_of_nonneg (show 0 ≤ euclideanNorm y from Real.sqrt_nonneg _)]
    rcases eq_or_ne (euclideanNorm y) 0 with h | h
    · rw [h]; simp
    · rw [inv_mul_cancel₀ h]
  have hbase := integrable_euclideanNorm_rpow_mul hm hφ hcs has
  have hmeas : AEStronglyMeasurable (fun y : EuclideanPoint m => w ((euclideanNorm y)⁻¹ • y)) :=
    (hw.measurable.comp ((continuous_euclideanNorm.measurable.inv).smul
      measurable_id)).aestronglyMeasurable
  have hint : Integrable (fun y : EuclideanPoint m =>
      euclideanNorm y ^ a * (w ((euclideanNorm y)⁻¹ • y) * φ y)) := by
    refine (hbase.const_mul C).mono ?_ (Eventually.of_forall fun y => ?_)
    · have := hmeas.mul hbase.aestronglyMeasurable
      refine this.congr (Eventually.of_forall fun y => ?_)
      simp only [Pi.mul_apply]
      ring
    · rw [norm_mul, norm_mul, norm_mul, norm_mul]
      calc ‖euclideanNorm y ^ a‖ * (‖w ((euclideanNorm y)⁻¹ • y)‖ * ‖φ y‖)
          ≤ ‖euclideanNorm y ^ a‖ * (C * ‖φ y‖) := by
            gcongr; exact hdir y
        _ = C * (‖euclideanNorm y ^ a‖ * ‖φ y‖) := by ring
        _ ≤ ‖C‖ * (‖euclideanNorm y ^ a‖ * ‖φ y‖) := by
            gcongr
            exact Real.le_norm_self C
  rw [weightedFinitePart_eq_zero_add hw hφ hcs, weightedFinitePart,
    finitePartPow_eq_finitePart (contDiff_pow_mul_sphereIntegralRadialWeight hw hφ 0)
      (hasCompactSupport_pow_mul_sphereIntegralRadialWeight w hcs 0) (n := 0)
      (by push_cast; linarith) (Or.inl rfl),
    integral_eq_integral_Ioi_integral_unitSphere hm hint, finitePart]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  have hr : (0 : ℝ) < r := hr
  have hpt : ∀ u : unitSphere m, euclideanNorm (r • euclideanSpaceEquiv m u) ^ a *
      (w ((euclideanNorm (r • euclideanSpaceEquiv m u))⁻¹ • (r • euclideanSpaceEquiv m u)) *
        φ (r • euclideanSpaceEquiv m u)) =
      r ^ a * (w (euclideanSpaceEquiv m u) * φ (r • euclideanSpaceEquiv m u)) := fun u => by
    rw [euclideanNorm_smul_unitSphere, abs_of_pos hr, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  simp only [taylorAtZero_zero, sub_zero, pow_zero, one_mul, smul_eq_mul, hpt,
    integral_const_mul, sphereIntegralRadialWeight]
  rw [← mul_assoc, pow_sub_one_mul_rpow hr hm, ha]
  congr 2
  ring

/-! ## At `ν = −1`: the principal value -/

/-- **The integral over `|x| > ε` in polar coordinates**: `∫_{|x|>ε} w(x/|x|) φ(x)/|x|^m dV(x)
= ∫₀^∞ 1_{r>ε} r⁻¹ M_w[φ](r) dr`, `ε > 0`. -/
theorem setIntegral_weight_div_rpow_neg_eq (hm : 0 < m) {w : EuclideanPoint m → ℝ}
    (hw : Continuous w) (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) {ε : ℝ} (hε : 0 < ε) :
    ∫ y in {y : EuclideanPoint m | ε < euclideanNorm y},
        euclideanNorm y ^ (-(m : ℝ)) * (w ((euclideanNorm y)⁻¹ • y) * φ y) =
      ∫ r in Ioi 0, (Ioi ε).indicator
        (fun r => r ^ (-1 : ℝ) * sphereIntegralRadialWeight m w φ r) r := by
  set F : EuclideanPoint m → ℝ := fun y =>
    euclideanNorm y ^ (-(m : ℝ)) * (w ((euclideanNorm y)⁻¹ • y) * φ y) with hF
  have hmeas : MeasurableSet {y : EuclideanPoint m | ε < euclideanNorm y} :=
    measurableSet_lt measurable_const continuous_euclideanNorm.measurable
  obtain ⟨C, hC⟩ := ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m)) 1).image
    (euclideanSpaceEquiv m).continuous).exists_bound_of_continuousOn hw.continuousOn
  have hdir : ∀ y : EuclideanPoint m, ‖w ((euclideanNorm y)⁻¹ • y)‖ ≤ C := fun y => by
    refine hC _ ⟨(euclideanSpaceEquiv m).symm ((euclideanNorm y)⁻¹ • y), ?_, by simp⟩
    rw [Metric.mem_closedBall, dist_zero_right, norm_euclideanSpaceEquiv_symm,
      euclideanNorm_smul, abs_inv,
      abs_of_nonneg (show 0 ≤ euclideanNorm y from Real.sqrt_nonneg _)]
    rcases eq_or_ne (euclideanNorm y) 0 with h | h
    · rw [h]; simp
    · rw [inv_mul_cancel₀ h]
  have hint : Integrable ({y : EuclideanPoint m | ε < euclideanNorm y}.indicator F) := by
    have hb : Integrable fun y => C * (ε ^ (-(m : ℝ)) * |φ y|) :=
      ((hφ.continuous.integrable_of_hasCompactSupport hcs).abs.const_mul _).const_mul _
    refine hb.mono' ?_ (Eventually.of_forall fun y => ?_)
    · refine (AEStronglyMeasurable.indicator ?_ hmeas)
      refine (Measurable.mul ?_ ?_).aestronglyMeasurable
      · exact continuous_euclideanNorm.measurable.pow_const _
      · exact (hw.measurable.comp ((continuous_euclideanNorm.measurable.inv).smul
          measurable_id)).mul hφ.continuous.measurable
    · by_cases hy : ε < euclideanNorm y
      · have hy0 : 0 < euclideanNorm y := hε.trans hy
        rw [indicator_of_mem (show y ∈ {y : EuclideanPoint m | ε < euclideanNorm y} from hy),
          hF, norm_mul, norm_mul, Real.norm_eq_abs (euclideanNorm y ^ _),
          abs_of_pos (Real.rpow_pos_of_pos hy0 _), Real.norm_eq_abs (φ y)]
        have h2 : euclideanNorm y ^ (-(m : ℝ)) ≤ ε ^ (-(m : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos hε hy.le (by simp)
        calc euclideanNorm y ^ (-(m : ℝ)) * (‖w ((euclideanNorm y)⁻¹ • y)‖ * |φ y|)
            ≤ ε ^ (-(m : ℝ)) * (C * |φ y|) := by
              gcongr
              exact hdir y
          _ = C * (ε ^ (-(m : ℝ)) * |φ y|) := by ring
      · rw [indicator_of_notMem (show y ∉ {y : EuclideanPoint m | ε < euclideanNorm y} from hy),
          norm_zero]
        have : 0 ≤ C := (norm_nonneg _).trans (hdir y)
        positivity
  rw [← integral_indicator hmeas, integral_eq_integral_Ioi_integral_unitSphere hm hint]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  have hr0 : (0 : ℝ) < r := hr
  by_cases hεr : ε < r
  · have hpt : ∀ u : unitSphere m,
        {y : EuclideanPoint m | ε < euclideanNorm y}.indicator F (r • euclideanSpaceEquiv m u) =
          r ^ (-(m : ℝ)) * (w (euclideanSpaceEquiv m u) * φ (r • euclideanSpaceEquiv m u)) :=
      fun u => by
        rw [indicator_of_mem (show r • euclideanSpaceEquiv m u ∈
            {y : EuclideanPoint m | ε < euclideanNorm y} by
          simp only [mem_ofPred_eq, euclideanNorm_smul_unitSphere, abs_of_pos hr0]; exact hεr),
          hF]
        simp only [euclideanNorm_smul_unitSphere, abs_of_pos hr0, smul_smul,
          inv_mul_cancel₀ hr0.ne', one_smul]
    rw [indicator_of_mem (show r ∈ Ioi ε from hεr)]
    simp only [hpt, smul_eq_mul, integral_const_mul, sphereIntegralRadialWeight]
    rw [← mul_assoc, pow_sub_one_mul_rpow hr0 hm, show (-(m : ℝ)) + m - 1 = -1 by ring]
  · have hpt : ∀ u : unitSphere m,
        {y : EuclideanPoint m | ε < euclideanNorm y}.indicator F (r • euclideanSpaceEquiv m u) =
          0 := fun u =>
      indicator_of_notMem (by
        simp only [mem_ofPred_eq, euclideanNorm_smul_unitSphere, abs_of_pos hr0]; exact hεr) _
    rw [indicator_of_notMem (show r ∉ Ioi ε from hεr)]
    simp [hpt]

/-- **At `ν = −1` the finite part is a principal value**: when `M_w[φ](0) = 0`,
`⟨Fp r₊^{−1}, M_w[φ]⟩ = lim_{ε→0⁺} ∫_{|x|>ε} w(x/|x|) φ(x)/|x|^m dV(x)`. -/
theorem tendsto_setIntegral_weight_div_rpow_neg (hm : 0 < m) {w : EuclideanPoint m → ℝ}
    (hw : Continuous w) (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ)
    (h0 : sphereIntegralRadialWeight m w φ 0 = 0) :
    Tendsto (fun ε : ℝ => ∫ y in {y : EuclideanPoint m | ε < euclideanNorm y},
        euclideanNorm y ^ (-(m : ℝ)) * (w ((euclideanNorm y)⁻¹ • y) * φ y))
      (𝓝[>] 0) (𝓝 (weightedFinitePart m 0 (-1) w φ)) := by
  set g : ℝ → ℝ := fun r => r ^ (-1 : ℝ) * sphereIntegralRadialWeight m w φ r with hg
  obtain ⟨hgi, heq⟩ := finitePartPow_neg_one_of_eq_zero
    (contDiff_sphereIntegralRadialWeight hw hφ) (hasCompactSupport_sphereIntegralRadialWeight w hcs)
    h0
  have hw0 : weightedFinitePart m 0 (-1) w φ = ∫ r in Ioi 0, g r := by
    rw [weightedFinitePart, ← heq]
    congr 1
    funext r
    simp
  rw [hw0]
  have hlim : Tendsto (fun ε : ℝ => ∫ r in Ioi 0, (Ioi ε).indicator g r) (𝓝[>] 0)
      (𝓝 (∫ r in Ioi 0, g r)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun r => ‖g r‖) ?_ ?_ hgi.norm ?_
    · exact Eventually.of_forall fun ε =>
        (hgi.aestronglyMeasurable.indicator measurableSet_Ioi)
    · exact Eventually.of_forall fun ε => Eventually.of_forall fun r => by
        by_cases h : r ∈ Ioi ε
        · rw [indicator_of_mem h]
        · rw [indicator_of_notMem h, norm_zero]; exact norm_nonneg _
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun r hr => ?_)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < r from hr)] with ε hε
      rw [indicator_of_mem (show r ∈ Ioi ε from hε.2)]
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (setIntegral_weight_div_rpow_neg_eq hm hw hφ hcs hε).symm

/-! ## The flux identity for `rᵉM_w` -/

/-- **The flux identity times `rᵉ`**: for `w` smooth and homogeneous of degree `q` and `r > 0`,
`r (rᵉM_w[∂ⱼφ]) = r ∂_r(rᵉM_{xⱼw}[φ]) + (q + m − 1 − e) rᵉM_{xⱼw}[φ] − rᵉM_{∂ⱼw}[φ]`. -/
theorem mul_pow_mul_sphereIntegralRadialWeight_coordDeriv (hm : 0 < m) (hφ : ContDiff ℝ ∞ φ)
    {w : EuclideanPoint m → ℝ} (hws : ContDiff ℝ ∞ w) {q : ℕ}
    (hw : ∀ t : ℝ, 0 < t → ∀ x, w (t • x) = t ^ q * w x) (j : Fin m) (e : ℕ) {r : ℝ}
    (hr : 0 < r) :
    r * (r ^ e * sphereIntegralRadialWeight m w (coordDeriv j φ) r) =
      r * deriv (fun t => t ^ e * sphereIntegralRadialWeight m (fun x => x j * w x) φ t) r +
        ((q : ℝ) + m - 1 - e) * (r ^ e * sphereIntegralRadialWeight m (fun x => x j * w x) φ r) -
        r ^ e * sphereIntegralRadialWeight m (coordDeriv j w) φ r := by
  have hxw : Continuous (fun x : EuclideanPoint m => x j * w x) :=
    (continuous_apply j).mul hws.continuous
  have hflux := sphereIntegralRadialWeight_coordDeriv hm hφ hws hw j hr
  set M := sphereIntegralRadialWeight m (fun x => x j * w x) φ
  have hMd : DifferentiableAt ℝ M r :=
    ((contDiff_sphereIntegralRadialWeight hxw hφ).differentiable (by simp)) r
  have hdG : deriv (fun t => t ^ e * M t) r = (e : ℝ) * r ^ (e - 1) * M r + r ^ e * deriv M r := by
    have := (hasDerivAt_pow e r).mul hMd.hasDerivAt
    exact this.deriv
  have hre : r * ((e : ℝ) * r ^ (e - 1)) = e * r ^ e := by
    rcases e with _ | e
    · simp
    · rw [Nat.add_sub_cancel, pow_succ]; push_cast; ring
  rw [hdG]
  linear_combination r ^ e * hflux - M r * hre

/-- The value at `r` of `rᵉM_w[φ]`, assembled: weights equal on the sphere give equal sums. -/
theorem sum_mean_smul_congr {V : Type*} [AddCommGroup V] [Module ℝ V]
    {ι κ : Type*} [Fintype ι] [Fintype κ] (hφ : Continuous φ) (e : ℕ) (r : ℝ)
    (w : ι → EuclideanPoint m → ℝ) (c : ι → V) (w' : κ → EuclideanPoint m → ℝ) (c' : κ → V)
    (hw : ∀ i, Continuous (w i)) (hw' : ∀ k, Continuous (w' k))
    (h : ∀ u : unitSphere m, ∑ i, w i (euclideanSpaceEquiv m u) • c i =
      ∑ k, w' k (euclideanSpaceEquiv m u) • c' k) :
    ∑ i, (r ^ e * sphereIntegralRadialWeight m (w i) φ r) • c i =
      ∑ k, (r ^ e * sphereIntegralRadialWeight m (w' k) φ r) • c' k :=
  sum_smul_eq_sum_smul_of_sphere (fun u => r ^ e * sphereIntegralRadialWeight m u φ r)
    (fun a b ha hb => by rw [sphereIntegralRadialWeight_add ha hb hφ]; ring)
    (fun a b _ => by rw [sphereIntegralRadialWeight_smul]; ring)
    (fun a b hab => by rw [sphereIntegralRadialWeight_congr hab]) w c w' c' hw hw' h

/-- The derivative at `r` of `rᵉM_w[φ]`, assembled. -/
theorem sum_deriv_mean_smul_congr {V : Type*} [AddCommGroup V] [Module ℝ V]
    {ι κ : Type*} [Fintype ι] [Fintype κ] (hφ : ContDiff ℝ ∞ φ) (e : ℕ)
    (r : ℝ) (w : ι → EuclideanPoint m → ℝ) (c : ι → V) (w' : κ → EuclideanPoint m → ℝ)
    (c' : κ → V) (hw : ∀ i, Continuous (w i)) (hw' : ∀ k, Continuous (w' k))
    (h : ∀ u : unitSphere m, ∑ i, w i (euclideanSpaceEquiv m u) • c i =
      ∑ k, w' k (euclideanSpaceEquiv m u) • c' k) :
    ∑ i, deriv (fun t => t ^ e * sphereIntegralRadialWeight m (w i) φ t) r • c i =
      ∑ k, deriv (fun t => t ^ e * sphereIntegralRadialWeight m (w' k) φ t) r • c' k := by
  refine sum_smul_eq_sum_smul_of_sphere
    (fun u => deriv (fun t => t ^ e * sphereIntegralRadialWeight m u φ t) r)
    (fun a b ha hb => ?_) (fun a b hb => ?_)
    (fun a b hab => by simp only [sphereIntegralRadialWeight_congr hab]) w c w' c' hw hw' h
  · have : (fun t => t ^ e * sphereIntegralRadialWeight m (a + b) φ t) =
        fun t => t ^ e * sphereIntegralRadialWeight m a φ t +
          t ^ e * sphereIntegralRadialWeight m b φ t := funext fun t => by
      rw [sphereIntegralRadialWeight_add ha hb hφ.continuous, mul_add]
    rw [this]
    exact deriv_add
      (((contDiff_pow_mul_sphereIntegralRadialWeight ha hφ e).differentiable (by simp)) r)
      (((contDiff_pow_mul_sphereIntegralRadialWeight hb hφ e).differentiable (by simp)) r)
  · have : (fun t => t ^ e * sphereIntegralRadialWeight m (a • b) φ t) =
        fun t => a * (t ^ e * sphereIntegralRadialWeight m b φ t) := funext fun t => by
      rw [sphereIntegralRadialWeight_smul]; ring
    rw [this]
    exact deriv_const_mul _
      (((contDiff_pow_mul_sphereIntegralRadialWeight hb hφ e).differentiable (by simp)) r)

end ClassicalAnalysis
