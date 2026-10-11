/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
import CliffordAnalysis.Harmonic.StarLikeAlmansi
import CliffordAnalysis.Harmonic.WeightedAlmansi

/-!
# A harmonic function as `g + x h`, and the outer extension `|x|^{−n−2(k−1)} x h`

[MR02, (9)–(11), p. 1545, and p. 1546]: on an open `Ω ⊆ ℝⁿ`, `n ≥ 1`, star-like with centre `0`,
a smooth harmonic `f` is

`f = g + x h`,  `g = (I + ½ x I_{n/2} D) f`,  `h = −½ I_{n/2} D f`,

with `g` and `h` monogenic on `Ω` (`harmonicSplit`), and these are the only monogenic `g`, `h` with
`f = g + x h` on `Ω` (`harmonicSplit_unique`). The source's `I_{n/2}` is the ray integral
`J_{n−1}` of `Harmonic/StarLikeAlmansi.lean` (`I_s = J_{2s−1}`), so `h = J_{n−1}(−½ D f)`
(`harmonicSplitH`) and `g = f − x h` (`harmonicSplitG`).

For `f` homogeneous of degree `k` — here: `E f = k f` on `Ω` for the Euler operator `E` — with
`n + 2k − 2 ≠ 0`, `h = −D f/(n + 2k − 2)`, `E h = (k − 1) h` and `E g = k g`
(`harmonicSplitH_eqOn_of_smoothEuler`, `smoothEuler_harmonicSplitH`, `smoothEuler_harmonicSplitG`):
the source's `g ∈ H(k)`, `h ∈ H(k − 1)`. Then

`p(x) = |x|^{−n−2(k−1)} x h(x)`  (`outerExtension (k − 1) h`)

is monogenic off the origin (`SmoothMonogenicOnNhd.outerExtension`), positively homogeneous of
degree `−n − k + 2` (`outerExtension_smul`), equal to `ζ h(ζ)` on the unit sphere
(`outerExtension_of_euclideanNormSq_eq_one`), so that `f(ζ) = g(ζ) + p(ζ)` there: the
decomposition of a spherical harmonic into an inner and an outer spherical monogenic
(`harmonicSplit_inner_outer`). The source's remark that `x h` is not monogenic unless `h = 0` is
`eqOn_zero_of_smoothDirac_smoothPosition`.

## The argument

`D h = J_{n+1}(−½ D² f) = 0` by `D J_p = J_{p+2} D` and `D² = −Δ`. By `D x + x D = −2E − n`,
`D(x h) = −2(n/2 + E) h = −2(n/2 + E) J_{n−1}(−½ D f) = D f` ([MR02, (19) and Lemma 3.1]), so
`D g = 0`. Uniqueness is the case `k = 2` of `eqOn_zero_of_sum_posPow`. For `E f = k f`,
`[E, D] = −D` gives `E D f = (k − 1) D f`, and `J_p((n/2 + E) F) = F` with
`(n/2 + E) F = (n/2 + k − 1) F` gives `h`. For `p = ρ^b x h`, `ρ = |x|²`, `b = −(n + 2d)/2`:
`D(ρ^b x h) = 2b ρ^{b−1} x² h + ρ^b D(x h) = ρ^b (−2b − n − 2d) h = 0` when `E h = d h`.

## Deviations from the source

The source states (9)–(10) on the unit ball; here `Ω` is any star-like open set, as in its (6).
Homogeneity of a smooth function is the Euler identity `E f = k f` on `Ω`, in place of
`f ∈ 𝒫_k`. As printed, p. 1546 has two slips, corrected here: `p` is called an extension "to the
unit ball", but it is singular at the origin unless `h = 0` and is monogenic on `ℝⁿ ∖ {0}`; and
`p(λx) = λ^{−n−k+2} p(x)` "for any `λ ∈ ℝ`" holds for `λ > 0` (for `λ < 0`,
`p(λx) = |λ|^{−n−2k+2} λᵏ p(x)`, which differs in sign when `n` is odd). Its argument that `x h`
is not monogenic, `D(x h) = D h = 0` forcing `h = 0`, is made precise by `D(x h) = −(n + 2k − 2) h`.

See the reference key in `references.md`.
-/

noncomputable section

open Filter Topology Set

namespace CliffordAnalysis

variable {n : ℕ}

local notation "ιₙ" => CliffordAlgebra.ι (euclideanQuadraticForm n)

/-! ### Linearity of the Euler operator at a point -/

/-- `E (u + f) = E u + E f` at a point where both are differentiable. -/
theorem smoothEuler_fun_add_apply {u f : EuclideanPoint n → EuclideanCliffordAlgebra n}
    {x : EuclideanPoint n} (hu : DifferentiableAt ℝ (cliffordCoordinates u) x)
    (hf : DifferentiableAt ℝ (cliffordCoordinates f) x) :
    smoothEuler (fun y => u y + f y) x = smoothEuler u x + smoothEuler f x := by
  simp only [smoothEuler, smoothPartial_add_apply _ hu hf, smul_add, Finset.sum_add_distrib]

/-- `E (c f) = c E f` at a point where `f` is differentiable. -/
theorem smoothEuler_fun_const_smul_apply {f : EuclideanPoint n → EuclideanCliffordAlgebra n}
    {x : EuclideanPoint n} (hf : DifferentiableAt ℝ (cliffordCoordinates f) x) (c : ℝ) :
    smoothEuler (fun y => c • f y) x = c • smoothEuler f x := by
  simp only [smoothEuler, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show (fun y => c • f y) =
      fun y => (c • LinearMap.id : EuclideanCliffordAlgebra n →ₗ[ℝ] _) (f y) from rfl,
    smoothPartial_comp_linearMap_apply i _ hf]
  simp [smul_comm c (x i)]

/-! ### The decomposition `f = g + x h` -/

/-- **The coefficient `h = −½ I_{n/2} D f`** of [MR02, (10), p. 1545], as the ray integral
`J_{n−1}(−½ D f)` (`I_s = J_{2s−1}`). -/
def harmonicSplitH (f : EuclideanPoint n → EuclideanCliffordAlgebra n) :
    EuclideanPoint n → EuclideanCliffordAlgebra n :=
  rayIntegral (n - 1) fun y => (-1 / 2 : ℝ) • smoothDirac f y

/-- **The monogenic part `g = (I + ½ x I_{n/2} D) f = f − x h`** of [MR02, (10), p. 1545]. -/
def harmonicSplitG (f : EuclideanPoint n → EuclideanCliffordAlgebra n) :
    EuclideanPoint n → EuclideanCliffordAlgebra n :=
  fun y => f y - ιₙ y * harmonicSplitH f y

/-- `f = g + x h` everywhere, by definition ([MR02, (9), p. 1545]). -/
theorem harmonicSplitG_add (f : EuclideanPoint n → EuclideanCliffordAlgebra n)
    (y : EuclideanPoint n) : harmonicSplitG f y + ιₙ y * harmonicSplitH f y = f y :=
  sub_add_cancel _ _

theorem harmonicSplitG_eq (f : EuclideanPoint n → EuclideanCliffordAlgebra n) :
    harmonicSplitG f = fun y => f y + (-1 : ℝ) • smoothPosition (harmonicSplitH f) y := by
  funext y
  simp [harmonicSplitG, smoothPosition, sub_eq_add_neg]

variable {Ω : Set (EuclideanPoint n)} {f : EuclideanPoint n → EuclideanCliffordAlgebra n}

theorem CliffordSmoothOn.harmonicSplitH (hΩo : IsOpen Ω) (hΩ : StarConvex ℝ 0 Ω)
    (hf : CliffordSmoothOn f Ω) : CliffordSmoothOn (harmonicSplitH f) Ω :=
  ((hf.smoothDirac' hΩo).real_smul _).rayIntegral hΩo hΩ _

theorem CliffordSmoothOn.harmonicSplitG (hΩo : IsOpen Ω) (hΩ : StarConvex ℝ 0 Ω)
    (hf : CliffordSmoothOn f Ω) : CliffordSmoothOn (harmonicSplitG f) Ω := by
  rw [harmonicSplitG_eq]
  exact hf.add ((cliffordSmoothOn_smoothPosition (hf.harmonicSplitH hΩo hΩ)).real_smul _)

/-- **`h` is monogenic**: `D h = J_{n+1}(−½ D² f) = 0` for `f` harmonic. -/
theorem smoothDirac_harmonicSplitH (hΩo : IsOpen Ω) (hΩ : StarConvex ℝ 0 Ω)
    (hf : CliffordSmoothOn f Ω) (hΔ : ∀ y ∈ Ω, smoothLaplacian f y = 0) {y : EuclideanPoint n}
    (hy : y ∈ Ω) : smoothDirac (harmonicSplitH f) y = 0 := by
  have hDD : ∀ z ∈ Ω, smoothDirac (smoothDirac f) z = 0 := fun z hz => by
    rw [hf.smoothDirac_smoothDirac_eqOn hΩo hz, Pi.neg_apply, hΔ z hz, neg_zero]
  rw [harmonicSplitH, smoothDirac_rayIntegral hΩo hΩ ((hf.smoothDirac' hΩo).real_smul _) _ hy]
  refine rayIntegral_eq_zero hΩ (fun z hz => ?_) _ hy
  rw [smoothDirac_const_smul_apply ((hf.smoothDirac' hΩo).differentiableAt hΩo hz), hDD z hz,
    smul_zero]

/-- **`D(x h) = D f`** on `Ω`, `n ≥ 1`: `D(x h) = −2(n/2 + E) h` ([MR02, (19), p. 1548]) and
`(n/2 + E) J_{n−1} = I` ([MR02, Lemma 3.1, p. 1546]). -/
theorem smoothDirac_smoothPosition_harmonicSplitH (hn : 0 < n) (hΩo : IsOpen Ω)
    (hΩ : StarConvex ℝ 0 Ω) (hf : CliffordSmoothOn f Ω) (hΔ : ∀ y ∈ Ω, smoothLaplacian f y = 0)
    {y : EuclideanPoint n} (hy : y ∈ Ω) :
    smoothDirac (smoothPosition (harmonicSplitH f)) y = smoothDirac f y := by
  have h0 := (hf.harmonicSplitH hΩo hΩ).smoothDirac_smoothPosition_add_eqOn hΩo hy
  simp only at h0
  rw [smoothDirac_harmonicSplitH hΩo hΩ hf hΔ hy, mul_zero, add_zero] at h0
  have hE := smul_rayIntegral_add_smoothEuler hΩo hΩ ((hf.smoothDirac' hΩo).real_smul (-1 / 2 : ℝ))
    (n - 1) hy
  change ((((n - 1 : ℕ) : ℝ) + 1) / 2) • harmonicSplitH f y + smoothEuler (harmonicSplitH f) y =
    (-1 / 2 : ℝ) • smoothDirac f y at hE
  have hp : ((n - 1 : ℕ) : ℝ) + 1 = n := by
    push_cast [Nat.cast_sub (Nat.succ_le_of_lt hn)]; ring
  rw [hp] at hE
  rw [h0, show -((2 : ℝ) • smoothEuler (harmonicSplitH f) y) - (n : ℝ) • harmonicSplitH f y =
    (-2 : ℝ) • (((n : ℝ) / 2) • harmonicSplitH f y + smoothEuler (harmonicSplitH f) y) by module,
    hE, smul_smul]
  norm_num

/-- **`g` is monogenic**: `D g = D f − D(x h) = 0`. -/
theorem smoothDirac_harmonicSplitG (hn : 0 < n) (hΩo : IsOpen Ω) (hΩ : StarConvex ℝ 0 Ω)
    (hf : CliffordSmoothOn f Ω) (hΔ : ∀ y ∈ Ω, smoothLaplacian f y = 0) {y : EuclideanPoint n}
    (hy : y ∈ Ω) : smoothDirac (harmonicSplitG f) y = 0 := by
  have hX := cliffordSmoothOn_smoothPosition (hf.harmonicSplitH hΩo hΩ)
  rw [harmonicSplitG_eq, smoothDirac_add_apply (hf.differentiableAt hΩo hy)
    ((hX.real_smul _).differentiableAt hΩo hy),
    smoothDirac_const_smul_apply (hX.differentiableAt hΩo hy),
    smoothDirac_smoothPosition_harmonicSplitH hn hΩo hΩ hf hΔ hy, neg_one_smul, add_neg_cancel]

/-- **A harmonic function is `g + x h` with `g`, `h` monogenic** [MR02, (9)–(10), p. 1545]: on a
star-like open `Ω ⊆ ℝⁿ`, `n ≥ 1`, for `f` smooth with `Δ f = 0`, `g = (I + ½ x I_{n/2} D) f` and
`h = −½ I_{n/2} D f` are monogenic on `Ω` and `f = g + x h`. -/
theorem harmonicSplit (hn : 0 < n) (hΩo : IsOpen Ω) (hΩ : StarConvex ℝ 0 Ω)
    (hf : CliffordSmoothOn f Ω) (hΔ : ∀ y ∈ Ω, smoothLaplacian f y = 0) :
    SmoothMonogenicOnNhd (harmonicSplitG f) Ω ∧ SmoothMonogenicOnNhd (harmonicSplitH f) Ω ∧
      ∀ y, f y = harmonicSplitG f y + ιₙ y * harmonicSplitH f y := by
  refine ⟨(smoothMonogenicOnNhd_iff_of_isOpen hΩo).2 ⟨hf.harmonicSplitG hΩo hΩ, fun y hy =>
      smoothDirac_harmonicSplitG hn hΩo hΩ hf hΔ hy⟩,
    (smoothMonogenicOnNhd_iff_of_isOpen hΩo).2 ⟨hf.harmonicSplitH hΩo hΩ, fun y hy =>
      smoothDirac_harmonicSplitH hΩo hΩ hf hΔ hy⟩, fun y => (harmonicSplitG_add f y).symm⟩

/-- `u − v` is smooth and monogenic on an open set where `u` and `v` are. -/
theorem smoothMonogenic_sub_aux (hΩo : IsOpen Ω)
    {u v : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hu : SmoothMonogenicOnNhd u Ω) (hv : SmoothMonogenicOnNhd v Ω) :
    CliffordSmoothOn (fun y => u y + (-1 : ℝ) • v y) Ω ∧
      ∀ y ∈ Ω, smoothDirac (fun y => u y + (-1 : ℝ) • v y) y = 0 := by
  obtain ⟨hus, huD⟩ := (smoothMonogenicOnNhd_iff_of_isOpen hΩo).1 hu
  obtain ⟨hvs, hvD⟩ := (smoothMonogenicOnNhd_iff_of_isOpen hΩo).1 hv
  refine ⟨hus.add (hvs.real_smul _), fun y hy => ?_⟩
  rw [smoothDirac_add_apply (hus.differentiableAt hΩo hy)
    ((hvs.real_smul _).differentiableAt hΩo hy),
    smoothDirac_const_smul_apply (hvs.differentiableAt hΩo hy), huD hy, hvD hy]
  simp

/-- **Uniqueness of `f = g + x h`** [MR02, (9), p. 1545, "a unique decomposition"]: monogenic
`g'`, `h'` with `f = g' + x h'` on `Ω` are the `g`, `h` of (10). -/
theorem harmonicSplit_unique (hn : 0 < n) (hΩo : IsOpen Ω) (hΩ : StarConvex ℝ 0 Ω)
    (hf : CliffordSmoothOn f Ω) (hΔ : ∀ y ∈ Ω, smoothLaplacian f y = 0)
    {g' h' : EuclideanPoint n → EuclideanCliffordAlgebra n} (hg' : SmoothMonogenicOnNhd g' Ω)
    (hh' : SmoothMonogenicOnNhd h' Ω) (hfgh : ∀ y ∈ Ω, f y = g' y + ιₙ y * h' y) :
    EqOn g' (harmonicSplitG f) Ω ∧ EqOn h' (harmonicSplitH f) Ω := by
  obtain ⟨hg, hh, -⟩ := harmonicSplit hn hΩo hΩ hf hΔ
  set G : ℕ → EuclideanPoint n → EuclideanCliffordAlgebra n := fun j =>
    if j = 0 then fun y => g' y + (-1 : ℝ) • harmonicSplitG f y
    else fun y => h' y + (-1 : ℝ) • harmonicSplitH f y with hG
  have hGm : ∀ j < 2, CliffordSmoothOn (G j) Ω ∧ ∀ y ∈ Ω, smoothDirac (G j) y = 0 := by
    intro j _
    rcases j with _ | j
    · simpa [hG] using smoothMonogenic_sub_aux hΩo hg' hg
    · simpa [hG] using smoothMonogenic_sub_aux hΩo hh' hh
  have h0 : ∀ y ∈ Ω, ∑ j ∈ Finset.range 2, posPow j (G j) y = 0 := fun y hy => by
    have key : g' y + ιₙ y * h' y - (harmonicSplitG f y + ιₙ y * harmonicSplitH f y) = 0 := by
      rw [← hfgh y hy, harmonicSplitG_add, sub_self]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, posPow, hG, ite_true,
      one_ne_zero, ite_false, pow_zero, one_mul, pow_one, neg_one_smul, mul_add, mul_neg]
    rw [← key]
    abel
  have hz := eqOn_zero_of_sum_posPow hn hΩo hΩ 2 hGm h0
  refine ⟨fun y hy => ?_, fun y hy => ?_⟩
  · have := hz 0 (by norm_num) y hy
    simp only [hG, ite_true, neg_one_smul] at this
    exact add_neg_eq_zero.1 this
  · have := hz 1 (by norm_num) y hy
    simp only [hG, one_ne_zero, ite_false, neg_one_smul] at this
    exact add_neg_eq_zero.1 this

/-! ### Homogeneous harmonic functions -/

/-- `E D f = (k − 1) D f` on `Ω` when `E f = k f` there (`[E, D] = −D`). -/
theorem smoothEuler_smoothDirac_of_smoothEuler (hΩo : IsOpen Ω) (hf : CliffordSmoothOn f Ω)
    {k : ℝ} (hE : ∀ y ∈ Ω, smoothEuler f y = k • f y) {y : EuclideanPoint n} (hy : y ∈ Ω) :
    smoothEuler (smoothDirac f) y = (k - 1) • smoothDirac f y := by
  have hev : smoothEuler f =ᶠ[𝓝 y] fun z => k • f z :=
    Filter.eventually_of_mem (hΩo.mem_nhds hy) hE
  rw [hf.smoothEuler_smoothDirac_eqOn hΩo hy]
  dsimp only
  rw [smoothDirac_congr_of_eventuallyEq hev,
    smoothDirac_const_smul_apply (hf.differentiableAt hΩo hy), sub_smul, one_smul]

/-- **`h = −D f/(n + 2k − 2)`** for `f` harmonic with `E f = k f` on `Ω`, `n + 2k − 2 ≠ 0`
([MR02, (10) and (1), p. 1545]): `(n/2 + E)(−½ D f) = (n/2 + k − 1)(−½ D f)` and
`J_{n−1}(n/2 + E) = I`. -/
theorem harmonicSplitH_eqOn_of_smoothEuler (hn : 0 < n) (hΩo : IsOpen Ω) (hΩ : StarConvex ℝ 0 Ω)
    (hf : CliffordSmoothOn f Ω) {k : ℝ} (hk : (n : ℝ) + 2 * k - 2 ≠ 0)
    (hE : ∀ y ∈ Ω, smoothEuler f y = k • f y) {y : EuclideanPoint n} (hy : y ∈ Ω) :
    harmonicSplitH f y = (-1 / ((n : ℝ) + 2 * k - 2)) • smoothDirac f y := by
  set F : EuclideanPoint n → EuclideanCliffordAlgebra n := fun z => (-1 / 2 : ℝ) • smoothDirac f z
    with hFdef
  have hF : CliffordSmoothOn F Ω := (hf.smoothDirac' hΩo).real_smul _
  set p := n - 1
  have hp : (p : ℝ) + 1 = n := by
    simp only [p]; push_cast [Nat.cast_sub (Nat.succ_le_of_lt hn)]; ring
  set c : ℝ := ((p : ℝ) + 1) / 2 + (k - 1) with hc
  have hEF : ∀ z ∈ Ω, smoothEuler F z = (k - 1) • F z := fun z hz => by
    rw [hFdef, smoothEuler_fun_const_smul_apply ((hf.smoothDirac' hΩo).differentiableAt hΩo hz),
      smoothEuler_smoothDirac_of_smoothEuler hΩo hf hE hz, smul_comm]
  set G : EuclideanPoint n → EuclideanCliffordAlgebra n :=
    fun z => (((p : ℝ) + 1) / 2) • F z + smoothEuler F z with hGdef
  have hGs : CliffordSmoothOn G Ω := (hF.real_smul _).add (cliffordSmoothOn_smoothEuler hΩo hF)
  have hJG : rayIntegral p G y = F y := rayIntegral_smul_add_smoothEuler hΩo hΩ hF p hy
  have hzero : ∀ z ∈ Ω, (-c) • F z + G z = 0 := fun z hz => by
    rw [hGdef]; dsimp only; rw [hEF z hz, hc]; module
  have hJ := rayIntegral_smul_add hΩ hF.continuousOn hGs.continuousOn (-c) p hy
  rw [rayIntegral_eq_zero hΩ hzero p hy, hJG] at hJ
  have hcF : c • rayIntegral p F y = F y := by
    rw [neg_smul] at hJ; exact neg_add_eq_zero.1 hJ.symm
  have hc2 : c = ((n : ℝ) + 2 * k - 2) / 2 := by rw [hc, hp]; ring
  have hc0 : c ≠ 0 := by rw [hc2]; exact div_ne_zero hk two_ne_zero
  change rayIntegral p F y = _
  rw [← inv_smul_smul₀ hc0 (rayIntegral p F y), hcF, hFdef, smul_smul, hc2]
  congr 1
  field_simp

/-- **`E h = (k − 1) h`** on `Ω`: the source's `h ∈ H(k − 1)` [MR02, p. 1545]. -/
theorem smoothEuler_harmonicSplitH (hn : 0 < n) (hΩo : IsOpen Ω) (hΩ : StarConvex ℝ 0 Ω)
    (hf : CliffordSmoothOn f Ω) {k : ℝ} (hk : (n : ℝ) + 2 * k - 2 ≠ 0)
    (hE : ∀ y ∈ Ω, smoothEuler f y = k • f y) {y : EuclideanPoint n} (hy : y ∈ Ω) :
    smoothEuler (harmonicSplitH f) y = (k - 1) • harmonicSplitH f y := by
  have hev : harmonicSplitH f =ᶠ[𝓝 y]
      fun z => (-1 / ((n : ℝ) + 2 * k - 2)) • smoothDirac f z :=
    Filter.eventually_of_mem (hΩo.mem_nhds hy) fun z hz =>
      harmonicSplitH_eqOn_of_smoothEuler hn hΩo hΩ hf hk hE hz
  rw [smoothEuler_congr_of_eventuallyEq hev,
    smoothEuler_fun_const_smul_apply ((hf.smoothDirac' hΩo).differentiableAt hΩo hy),
    smoothEuler_smoothDirac_of_smoothEuler hΩo hf hE hy,
    harmonicSplitH_eqOn_of_smoothEuler hn hΩo hΩ hf hk hE hy, smul_comm]

/-- **`E g = k g`** on `Ω`: the source's `g ∈ H(k)` [MR02, p. 1545]. -/
theorem smoothEuler_harmonicSplitG (hn : 0 < n) (hΩo : IsOpen Ω) (hΩ : StarConvex ℝ 0 Ω)
    (hf : CliffordSmoothOn f Ω) {k : ℝ} (hk : (n : ℝ) + 2 * k - 2 ≠ 0)
    (hE : ∀ y ∈ Ω, smoothEuler f y = k • f y) {y : EuclideanPoint n} (hy : y ∈ Ω) :
    smoothEuler (harmonicSplitG f) y = k • harmonicSplitG f y := by
  have hH := hf.harmonicSplitH hΩo hΩ
  have hX := cliffordSmoothOn_smoothPosition hH
  rw [harmonicSplitG_eq, smoothEuler_fun_add_apply (hf.differentiableAt hΩo hy)
    ((hX.real_smul _).differentiableAt hΩo hy),
    smoothEuler_fun_const_smul_apply (hX.differentiableAt hΩo hy), hE y hy,
    smoothEuler_smoothPosition (hH.differentiableAt hΩo hy),
    smoothEuler_harmonicSplitH hn hΩo hΩ hf hk hE hy]
  simp only [smoothPosition, mul_smul_comm, smul_add]
  module

/-! ### The outer extension `p = |x|^{−n−2d} x h` -/

/-- **The outer extension** `p(x) = |x|^{−n−2d} x h(x)` of [MR02, p. 1546], there with `d = k − 1`,
written `ρ^{−(n+2d)/2} x h`, `ρ = |x|²`. -/
def outerExtension (d : ℝ) (h : EuclideanPoint n → EuclideanCliffordAlgebra n) :
    EuclideanPoint n → EuclideanCliffordAlgebra n :=
  fun y => euclideanNormSq y ^ (-((n : ℝ) + 2 * d) / 2) • smoothPosition h y

/-- **`p` is monogenic off the origin** [MR02, p. 1546]: for `h` monogenic on an open `Ω ∌ 0` with
`E h = d h`, `D(ρ^b x h) = ρ^b(−2b − n − 2d) h = 0`, `b = −(n + 2d)/2`. -/
theorem SmoothMonogenicOnNhd.outerExtension {h : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hΩo : IsOpen Ω) (hΩ0 : ∀ y ∈ Ω, y ≠ 0) (hh : SmoothMonogenicOnNhd h Ω) {d : ℝ}
    (hE : ∀ y ∈ Ω, smoothEuler h y = d • h y) :
    SmoothMonogenicOnNhd (CliffordAnalysis.outerExtension d h) Ω := by
  obtain ⟨hs, hD⟩ := (smoothMonogenicOnNhd_iff_of_isOpen hΩo).1 hh
  have hX := cliffordSmoothOn_smoothPosition hs
  refine (smoothMonogenicOnNhd_iff_of_isOpen hΩo).2 ⟨hX.rpow_smul hΩ0 _, fun y hy => ?_⟩
  have h0 := hs.smoothDirac_smoothPosition_add_eqOn hΩo hy
  simp only at h0
  rw [hD hy, Pi.zero_apply, mul_zero, add_zero, hE y hy] at h0
  have hρ : 0 < euclideanNormSq y :=
    lt_of_le_of_ne (euclideanNormSq_nonneg y) (Ne.symm (euclideanNormSq_ne_zero (hΩ0 y hy)))
  unfold CliffordAnalysis.outerExtension
  rw [smoothDirac_rpow_smul_apply (hΩ0 y hy)
    (hX.differentiableAt hΩo hy), h0, Pi.zero_apply]
  simp only [smoothPosition]
  rw [← mul_assoc, ι_mul_ι_eq_neg_euclideanNormSq, smul_mul_assoc, one_mul, smul_smul,
    Real.rpow_sub_one hρ.ne']
  field_simp
  module

/-- **`p` is homogeneous of degree `1 − n − d`** — `−n − k + 2` for `d = k − 1` [MR02, p. 1546] —
for `t > 0`, when `h(t y) = t^d h(y)`. -/
theorem outerExtension_smul {h : EuclideanPoint n → EuclideanCliffordAlgebra n} {d t : ℝ}
    (ht : 0 < t) {y : EuclideanPoint n} (hhom : h (t • y) = t ^ d • h y) :
    outerExtension d h (t • y) = t ^ (1 - (n : ℝ) - d) • outerExtension d h y := by
  simp only [outerExtension, smoothPosition, euclideanNormSq_smul, hhom, map_smul]
  rw [Real.mul_rpow (by positivity) (euclideanNormSq_nonneg y), ← Real.rpow_natCast,
    ← Real.rpow_mul ht.le, smul_mul_smul_comm, smul_smul, smul_smul]
  congr 1
  rw [show (1 : ℝ) - n - d = ((2 : ℕ) : ℝ) * (-((n : ℝ) + 2 * d) / 2) + 1 + d by push_cast; ring,
    Real.rpow_add ht, Real.rpow_add ht, Real.rpow_one]
  ring

/-- **`p(ζ) = ζ h(ζ)` on the unit sphere** [MR02, p. 1546]. -/
theorem outerExtension_of_euclideanNormSq_eq_one
    (h : EuclideanPoint n → EuclideanCliffordAlgebra n) (d : ℝ) {y : EuclideanPoint n}
    (hy : euclideanNormSq y = 1) : outerExtension d h y = ιₙ y * h y := by
  rw [outerExtension, hy, Real.one_rpow, one_smul, smoothPosition]

/-- **`x h` is not monogenic unless `h = 0`** [MR02, p. 1546]: for `h` monogenic with
`E h = d h` and `n + 2d ≠ 0`, `D(x h) = −(n + 2d) h`, so `D(x h) = 0` forces `h = 0`. -/
theorem eqOn_zero_of_smoothDirac_smoothPosition {h : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hΩo : IsOpen Ω) (hh : SmoothMonogenicOnNhd h Ω) {d : ℝ} (hd : (n : ℝ) + 2 * d ≠ 0)
    (hE : ∀ y ∈ Ω, smoothEuler h y = d • h y)
    (hxh : ∀ y ∈ Ω, smoothDirac (smoothPosition h) y = 0) : EqOn h 0 Ω := by
  obtain ⟨hs, hD⟩ := (smoothMonogenicOnNhd_iff_of_isOpen hΩo).1 hh
  intro y hy
  have h0 := hs.smoothDirac_smoothPosition_add_eqOn hΩo hy
  simp only at h0
  rw [hD hy, Pi.zero_apply, mul_zero, add_zero, hE y hy, hxh y hy, smul_smul,
    show -((2 * d) • h y) - (n : ℝ) • h y = (-((n : ℝ) + 2 * d)) • h y by module] at h0
  exact (smul_eq_zero.1 h0.symm).resolve_left (neg_ne_zero.2 hd)

/-- **A spherical harmonic as an inner plus an outer spherical monogenic** [MR02, (9)–(11),
p. 1545, and p. 1546]: on a star-like open `Ω ⊆ ℝⁿ`, `n ≥ 1`, for `f` smooth and harmonic with
`E f = k f`, `n + 2k − 2 ≠ 0`, the `g` of (10) is monogenic on `Ω` with `E g = k g`,
`p = |x|^{−n−2(k−1)} x h` is monogenic on `Ω ∖ {0}`, and `f(ζ) = g(ζ) + p(ζ)` for `|ζ| = 1`. -/
theorem harmonicSplit_inner_outer (hn : 0 < n) (hΩo : IsOpen Ω) (hΩ : StarConvex ℝ 0 Ω)
    (hf : CliffordSmoothOn f Ω) (hΔ : ∀ y ∈ Ω, smoothLaplacian f y = 0) {k : ℝ}
    (hk : (n : ℝ) + 2 * k - 2 ≠ 0) (hE : ∀ y ∈ Ω, smoothEuler f y = k • f y) :
    (SmoothMonogenicOnNhd (harmonicSplitG f) Ω ∧
        ∀ y ∈ Ω, smoothEuler (harmonicSplitG f) y = k • harmonicSplitG f y) ∧
      SmoothMonogenicOnNhd (outerExtension (k - 1) (harmonicSplitH f)) (Ω \ {0}) ∧
      ∀ y ∈ Ω, euclideanNormSq y = 1 →
        f y = harmonicSplitG f y + outerExtension (k - 1) (harmonicSplitH f) y := by
  obtain ⟨hg, hh, -⟩ := harmonicSplit hn hΩo hΩ hf hΔ
  refine ⟨⟨hg, fun y hy => smoothEuler_harmonicSplitG hn hΩo hΩ hf hk hE hy⟩, ?_,
    fun y _ hy1 => by rw [outerExtension_of_euclideanNormSq_eq_one _ _ hy1, harmonicSplitG_add]⟩
  exact (hh.mono sdiff_subset).outerExtension (hΩo.sdiff isClosed_singleton)
    (fun y hy => hy.2) fun y hy => smoothEuler_harmonicSplitH hn hΩo hΩ hf hk hE hy.1

end CliffordAnalysis
