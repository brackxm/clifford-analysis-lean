/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Harmonic.HarmonicMonogenicSplit
public import CliffordAnalysis.Harmonic.PolyharmonicAlmansi

/-!
# The formulas for the Almansi components

[MR02, Theorem 2.1, (2) and (4), p. 1544, and Lemma 3.3, p. 1547]: on an open `Ω ⊆ ℝⁿ`, `n ≥ 1`,
star-like with centre `0`, the monogenic `f_1, …, f_k` of `f = f_1 + x f_2 + ⋯ + x^{k−1} f_k`
(`Harmonic/StarLikeAlmansi.lean`) are given by

`f_k = Q_{k−1} D^{k−1} f`,
`f_{j+1} = Q_j D^j (I − x^{j+1} Q_{j+1} D^{j+1}) ⋯ (I − x^{k−1} Q_{k−1} D^{k−1}) f`,

with `Q_k = c_k⁻¹ I_{n/2} I_{n/2+1} ⋯ I_{n/2+[(k−1)/2]}`, `c_k = (−2)ᵏ [k/2]!`. Here, with the ray
integral `J_p` of `Harmonic/StarLikeAlmansi.lean` (`I_s = J_{2s−1}`):

* `rayProduct` — `J_{n−1} J_{n+1} ⋯ J_{n−1+2(j−1)} = I_{n/2} ⋯ I_{n/2+j−1}`, smooth and monogenic with
  its argument, and commuting with `s + E` (`smul_rayProduct_add_smoothEuler`).
* `almansiConst`, `almansiQ` — `c_k` and `Q_k`, so `Q_0 = I` and `Q_1 = −½ I_{n/2}`.
* `smoothDirac_iterate_posPow_almansiQ` — **`D^k x^k Q_k g = g`** for `g` monogenic (Lemma 3.3).
* `almansiQ_smoothDirac_iterate_posPow` — **`Q_k D^k x^k g = g`** for `g` monogenic: `Q_k` inverts
  `D^k x^k` on both sides, so `Q_k` maps the monogenic functions onto themselves (`exists_almansiQ_eqOn`,
  [MR02, (15)]).
* `almansiQ_smoothDirac_iterate_sum` — `Q_k D^k (∑_{j≤k} xʲ g_j) = g_k`.
* `almansiProj`, `almansiRest`, `almansiPart` — `I − xʲ Q_j D^j`, the products in (4), and the
  right-hand sides of (4), indexed from `0`: `almansiPart n k j f` is the source's `f_{j+1}`.
* `eqOn_almansiPart`, `almansiPart_spec` — **the formulas (4)**: any decomposition
  `f = ∑_{j<k} xʲ g_j` has `g_j = almansiPart n k j f` on `Ω`, and for `D^k f = 0` the
  `almansiPart n k j f` are monogenic with `f = ∑_{j<k} xʲ almansiPart n k j f`.

## The argument

For `h` monogenic, `D(x^{2m+1} h) = −2 x^{2m}(n/2 + m + E) h` and `D(x^{2m+2} h) = −(2m + 2) x^{2m+1} h`
(`smoothDirac_posPow_succ`). With `Q_{2m+1} = c_{2m+1}⁻¹ P_m J_{n−1+2m}`, `P_m` the product of the
first `m` integrals, `(n/2 + m + E)` passes through `P_m` and cancels `J_{n−1+2m}` (Lemma 3.1), and
`c_{2m+1} = −2 c_{2m}`; `Q_{2m+2}` and `Q_{2m+1}` have the same integrals and
`c_{2m+2} = −(2m + 2) c_{2m+1}`. So `D(x^{k+1} Q_{k+1} g) = xᵏ Q_k g`, and Lemma 3.3 follows by
induction. The source then reads `f_k = Q_{k−1} D^{k−1} f` from `D^{k−1} f = D^{k−1} x^{k−1} f_k`
through `Q_{k−1}⁻¹`; here `Q_k D^k x^k g = g` comes from Lemma 3.3 and uniqueness of the
decomposition: `x^k (Q_k D^k x^k g − g)` is annihilated by `D^k`, hence a sum of lower terms
(`exists_eq_sum_posPow`), and `eqOn_zero_of_sum_posPow` gives `Q_k D^k x^k g = g`.

## Deviations from the source

The source's `f_1, …, f_k` are `almansiPart n k 0 f, …, almansiPart n k (k − 1) f`. The ray
integrals in `rayProduct` are composed in the source's order, `I_{n/2}` outermost.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Set

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ} {Ω : Set (EuclideanPoint n)}

local notation "ιₙ" => CliffordAlgebra.ι (euclideanQuadraticForm n)

/-! ### Products of ray integrals -/

/-- `J_p` sees only the values on a star-like `Ω`. -/
theorem rayIntegral_congr (hΩ : StarConvex ℝ 0 Ω) {f g : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (h : EqOn f g Ω) (p : ℕ) : EqOn (rayIntegral p f) (rayIntegral p g) Ω := fun x hx => by
  simp only [rayIntegral]
  congr 1
  refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only [cliffordCoordinates_apply, h (starConvex_sq_smul_mem hΩ hx u)]

/-- **`I_{n/2} I_{n/2+1} ⋯ I_{n/2+j−1}`** [MR02, (2), p. 1544], as `J_{n−1} J_{n+1} ⋯ J_{n−1+2(j−1)}`,
`I_{n/2}` outermost. -/
def rayProduct (n : ℕ) :
    ℕ → (EuclideanPoint n → EuclideanCliffordAlgebra n) → EuclideanPoint n → EuclideanCliffordAlgebra n
  | 0, f => f
  | j + 1, f => rayProduct n j (rayIntegral (n - 1 + 2 * j) f)

theorem rayProduct_congr (hΩ : StarConvex ℝ 0 Ω) (j : ℕ)
    {f g : EuclideanPoint n → EuclideanCliffordAlgebra n} (h : EqOn f g Ω) :
    EqOn (rayProduct n j f) (rayProduct n j g) Ω := by
  induction j generalizing f g with
  | zero => exact h
  | succ j ih => exact ih (rayIntegral_congr hΩ h _)

theorem CliffordSmoothOn.rayProduct (hΩo : IsOpen Ω) (hΩ : StarConvex ℝ 0 Ω)
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} (hf : CliffordSmoothOn f Ω) (j : ℕ) :
    CliffordSmoothOn (CliffordAnalysis.rayProduct n j f) Ω := by
  induction j generalizing f with
  | zero => exact hf
  | succ j ih => exact ih (hf.rayIntegral hΩo hΩ _)

/-- The ray integrals keep monogenicity ([MR02, (15), p. 1547]). -/
theorem smoothDirac_rayProduct_eq_zero (hΩo : IsOpen Ω) (hΩ : StarConvex ℝ 0 Ω)
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} (hf : CliffordSmoothOn f Ω)
    (hfD : ∀ y ∈ Ω, smoothDirac f y = 0) (j : ℕ) : ∀ y ∈ Ω, smoothDirac (rayProduct n j f) y = 0 := by
  induction j generalizing f with
  | zero => exact hfD
  | succ j ih =>
    exact ih (hf.rayIntegral hΩo hΩ _) fun y hy => by
      rw [smoothDirac_rayIntegral hΩo hΩ hf _ hy]
      exact rayIntegral_eq_zero hΩ (fun z hz => hfD z hz) _ hy

/-- `s + E` commutes with the ray integrals. -/
theorem smul_rayProduct_add_smoothEuler (hΩo : IsOpen Ω) (hΩ : StarConvex ℝ 0 Ω)
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} (hf : CliffordSmoothOn f Ω) (s : ℝ) (j : ℕ)
    {y : EuclideanPoint n} (hy : y ∈ Ω) :
    s • rayProduct n j f y + smoothEuler (rayProduct n j f) y =
      rayProduct n j (fun z => s • f z + smoothEuler f z) y := by
  induction j generalizing f with
  | zero => rfl
  | succ j ih =>
    change s • rayProduct n j (rayIntegral (n - 1 + 2 * j) f) y +
        smoothEuler (rayProduct n j (rayIntegral (n - 1 + 2 * j) f)) y =
      rayProduct n j (rayIntegral (n - 1 + 2 * j) fun z => s • f z + smoothEuler f z) y
    rw [ih (hf.rayIntegral hΩo hΩ _)]
    refine rayProduct_congr hΩ j (fun z hz => ?_) hy
    rw [smoothEuler_rayIntegral hΩo hΩ hf _ hz,
      ← rayIntegral_smul_add hΩ hf.continuousOn (continuousOn_smoothEuler hΩo (hf.cliffordContDiffOn 1)) s _ hz]

/-! ### The operators `Q_k` -/

/-- **`c_k = (−2)ᵏ [k/2]!`** [MR02, (2), p. 1544]. -/
def almansiConst (k : ℕ) : ℝ :=
  (-2) ^ k * ((k / 2).factorial : ℝ)

theorem almansiConst_ne_zero (k : ℕ) : almansiConst k ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (by norm_num)) (by positivity)

theorem almansiConst_two_mul_add_one (m : ℕ) :
    almansiConst (2 * m + 1) = -2 * almansiConst (2 * m) := by
  simp only [almansiConst, show (2 * m + 1) / 2 = m by omega, show 2 * m / 2 = m by omega,
    pow_succ]
  ring

theorem almansiConst_two_mul_add_two (m : ℕ) :
    almansiConst (2 * m + 1 + 1) = -(((2 * m + 1 : ℕ) : ℝ) + 1) * almansiConst (2 * m + 1) := by
  simp only [almansiConst, show (2 * m + 1) / 2 = m by omega,
    show (2 * m + 1 + 1) / 2 = m + 1 by omega, pow_succ, Nat.factorial_succ]
  push_cast
  ring

/-- **`Q_k = c_k⁻¹ I_{n/2} I_{n/2+1} ⋯ I_{n/2+[(k−1)/2]}`** [MR02, (2), p. 1544]; `Q_0 = I`. -/
def almansiQ (n k : ℕ) (f : EuclideanPoint n → EuclideanCliffordAlgebra n) :
    EuclideanPoint n → EuclideanCliffordAlgebra n :=
  fun y => (almansiConst k)⁻¹ • rayProduct n ((k + 1) / 2) f y

theorem almansiQ_congr (hΩ : StarConvex ℝ 0 Ω) (k : ℕ)
    {f g : EuclideanPoint n → EuclideanCliffordAlgebra n} (h : EqOn f g Ω) :
    EqOn (almansiQ n k f) (almansiQ n k g) Ω := fun y hy => by
  simp only [almansiQ, rayProduct_congr hΩ _ h hy]

theorem CliffordSmoothOn.almansiQ (hΩo : IsOpen Ω) (hΩ : StarConvex ℝ 0 Ω)
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} (hf : CliffordSmoothOn f Ω) (k : ℕ) :
    CliffordSmoothOn (CliffordAnalysis.almansiQ n k f) Ω :=
  (hf.rayProduct hΩo hΩ _).real_smul _

/-- **`Q_k` keeps monogenicity** [MR02, (15), p. 1547]. -/
theorem smoothDirac_almansiQ_eq_zero (hΩo : IsOpen Ω) (hΩ : StarConvex ℝ 0 Ω)
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} (hf : CliffordSmoothOn f Ω)
    (hfD : ∀ y ∈ Ω, smoothDirac f y = 0) (k : ℕ) : ∀ y ∈ Ω, smoothDirac (almansiQ n k f) y = 0 :=
  fun y hy => by
    unfold almansiQ
    rw [smoothDirac_const_smul_apply ((hf.rayProduct hΩo hΩ _).differentiableAt hΩo hy),
      smoothDirac_rayProduct_eq_zero hΩo hΩ hf hfD _ y hy, smul_zero]

/-- One step of Lemma 3.3: `−(α_k Q_{k+1} g + β_k E Q_{k+1} g) = Q_k g`, the constants of
`D(x^{k+1} h) = −xᵏ(α_k h + β_k E h)`. -/
theorem neg_posPowDiracCoeff_almansiQ (hn : 0 < n) (hΩo : IsOpen Ω) (hΩ : StarConvex ℝ 0 Ω)
    {g : EuclideanPoint n → EuclideanCliffordAlgebra n} (hg : CliffordSmoothOn g Ω) (k : ℕ)
    {y : EuclideanPoint n} (hy : y ∈ Ω) :
    -((posPowDiracCoeff n k).1 • almansiQ n (k + 1) g y +
      (posPowDiracCoeff n k).2 • smoothEuler (almansiQ n (k + 1) g) y) = almansiQ n k g y := by
  have hEQ : ∀ j, smoothEuler (almansiQ n j g) y =
      (almansiConst j)⁻¹ • smoothEuler (rayProduct n ((j + 1) / 2) g) y := fun j =>
    smoothEuler_fun_const_smul_apply ((hg.rayProduct hΩo hΩ _).differentiableAt hΩo hy) _
  rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
  · have h1 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
    have h0 : (2 * m + 1) / 2 = m := by omega
    set p := n - 1 + 2 * m with hp
    set s : ℝ := ((p : ℝ) + 1) / 2 with hs
    have hs2 : (n : ℝ) + ((2 * m : ℕ) : ℝ) = 2 * s := by
      have : 1 ≤ n := hn
      rw [hs, hp]; push_cast [Nat.cast_sub this]; ring
    have hkey : s • rayProduct n (m + 1) g y + smoothEuler (rayProduct n (m + 1) g) y =
        rayProduct n m g y := by
      change s • rayProduct n m (rayIntegral p g) y + smoothEuler (rayProduct n m (rayIntegral p g)) y = _
      rw [smul_rayProduct_add_smoothEuler hΩo hΩ (hg.rayIntegral hΩo hΩ p) s m hy]
      exact rayProduct_congr hΩ m (fun z hz => smul_rayIntegral_add_smoothEuler hΩo hΩ hg p hz) hy
    rw [hEQ]
    simp only [posPowDiracCoeff, even_two_mul, ite_true, almansiQ, h1, h0]
    rw [hs2, almansiConst_two_mul_add_one]
    calc -((2 * s) • ((-2 * almansiConst (2 * m))⁻¹ • rayProduct n (m + 1) g y) +
          (2 : ℝ) • ((-2 * almansiConst (2 * m))⁻¹ • smoothEuler (rayProduct n (m + 1) g) y))
        = (-2 * (-2 * almansiConst (2 * m))⁻¹) •
            (s • rayProduct n (m + 1) g y + smoothEuler (rayProduct n (m + 1) g) y) := by module
      _ = (almansiConst (2 * m))⁻¹ • rayProduct n m g y := by
        rw [hkey, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by norm_num : (-2 : ℝ) ≠ 0), one_mul]
  · have h2 : (2 * m + 1 + 1 + 1) / 2 = m + 1 := by omega
    have h1 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
    rw [hEQ]
    simp only [posPowDiracCoeff, Nat.not_even_two_mul_add_one, ite_false, almansiQ, h1, h2, smul_smul]
    rw [almansiConst_two_mul_add_two, zero_mul, zero_smul, add_zero, ← neg_smul]
    congr 1
    have hc := almansiConst_ne_zero (2 * m + 1)
    have h3 : ((2 * m + 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
    field_simp

/-- **Lemma 3.3** [MR02, p. 1547]: `D^k x^k Q_k g = g` for `g` monogenic on a star-like `Ω`. -/
theorem smoothDirac_iterate_posPow_almansiQ (hn : 0 < n) (hΩo : IsOpen Ω) (hΩ : StarConvex ℝ 0 Ω)
    (k : ℕ) {g : EuclideanPoint n → EuclideanCliffordAlgebra n} (hg : CliffordSmoothOn g Ω)
    (hgD : ∀ y ∈ Ω, smoothDirac g y = 0) :
    ∀ y ∈ Ω, (smoothDirac^[k] (posPow k (almansiQ n k g))) y = g y := by
  induction k with
  | zero => intro y _; simp [almansiQ, almansiConst, posPow_zero, rayProduct]
  | succ k ih =>
    intro y hy
    have heq : EqOn (smoothDirac (posPow (k + 1) (almansiQ n (k + 1) g))) (posPow k (almansiQ n k g)) Ω :=
      fun z hz => by
        rw [smoothDirac_posPow_succ hΩo (hg.almansiQ hΩo hΩ _)
          (smoothDirac_almansiQ_eq_zero hΩo hΩ hg hgD _) k hz, ← mul_neg,
          neg_posPowDiracCoeff_almansiQ hn hΩo hΩ hg k hz]
        rfl
    rw [Function.iterate_succ_apply, smoothDirac_iterate_eqOn hΩo heq k hy]
    exact ih y hy

/-! ### Inverting `D^k x^k` -/

/-- `D^k` of a sum is the sum of the `D^k`s, on an open set. -/
theorem smoothDirac_iterate_add (hΩo : IsOpen Ω) {A B : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hA : CliffordSmoothOn A Ω) (hB : CliffordSmoothOn B Ω) (k : ℕ) :
    EqOn (smoothDirac^[k] fun y => A y + B y) (fun y => (smoothDirac^[k] A) y + (smoothDirac^[k] B) y)
      Ω := by
  induction k with
  | zero => intro y _; rfl
  | succ k ih =>
    intro y hy
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
      smoothDirac_congr_of_eventuallyEq (Filter.eventually_of_mem (hΩo.mem_nhds hy) fun z hz => ih hz)]
    exact smoothDirac_add_apply ((hA.smoothDirac_iterate hΩo k).differentiableAt hΩo hy)
      ((hB.smoothDirac_iterate hΩo k).differentiableAt hΩo hy)

/-- `D^k(xʲ g) = 0` for `j < k` and `g` monogenic. -/
theorem smoothDirac_iterate_posPow_of_lt (hΩo : IsOpen Ω) {j k : ℕ} (hjk : j < k)
    {g : EuclideanPoint n → EuclideanCliffordAlgebra n} (hgs : CliffordSmoothOn g Ω)
    (hgD : ∀ y ∈ Ω, smoothDirac g y = 0) : ∀ y ∈ Ω, (smoothDirac^[k] (posPow j g)) y = 0 := by
  intro y hy
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hjk
  rw [show j + 1 + m = m + (j + 1) by omega, Function.iterate_add_apply]
  rw [smoothDirac_iterate_eqOn hΩo (smoothDirac_iterate_posPow hΩo j hgs hgD) m hy,
    smoothDirac_iterate_const_zero]

/-- **`Q_k D^k x^k g = g`** for `g` monogenic on a star-like `Ω`, `n ≥ 1`: with Lemma 3.3, `Q_k`
is the inverse of `D^k x^k` on monogenic functions ([MR02, p. 1550], `f_k = Q_{k−1} D^{k−1} f`). -/
theorem almansiQ_smoothDirac_iterate_posPow (hn : 0 < n) (hΩo : IsOpen Ω) (hΩ : StarConvex ℝ 0 Ω)
    (k : ℕ) {g : EuclideanPoint n → EuclideanCliffordAlgebra n} (hg : CliffordSmoothOn g Ω)
    (hgD : ∀ y ∈ Ω, smoothDirac g y = 0) :
    EqOn (almansiQ n k (smoothDirac^[k] (posPow k g))) g Ω := by
  set G := smoothDirac^[k] (posPow k g) with hG
  have hGs : CliffordSmoothOn G Ω := (hg.posPow k).smoothDirac_iterate hΩo k
  have hGD : ∀ y ∈ Ω, smoothDirac G y = 0 := fun y hy => by
    rw [hG, ← Function.iterate_succ_apply' smoothDirac]
    exact smoothDirac_iterate_posPow hΩo k hg hgD y hy
  set h := almansiQ n k G with hh
  have hhs : CliffordSmoothOn h Ω := hGs.almansiQ hΩo hΩ k
  have hhD : ∀ y ∈ Ω, smoothDirac h y = 0 := smoothDirac_almansiQ_eq_zero hΩo hΩ hGs hGD k
  -- `φ = xᵏ h − xᵏ g` is annihilated by `Dᵏ`
  set φ : EuclideanPoint n → EuclideanCliffordAlgebra n := fun y => posPow k h y + -posPow k g y
    with hφ
  have hφs : CliffordSmoothOn φ Ω := (hhs.posPow k).add (hg.posPow k).neg
  have hφD : ∀ y ∈ Ω, (smoothDirac^[k] φ) y = 0 := fun y hy => by
    rw [hφ, smoothDirac_iterate_add hΩo (hhs.posPow k) (hg.posPow k).neg k hy]
    dsimp only
    rw [smoothDirac_iterate_neg hΩo (hg.posPow k) k hy,
      smoothDirac_iterate_posPow_almansiQ hn hΩo hΩ k hGs hGD y hy]
    exact add_neg_cancel _
  obtain ⟨g', hg', hφg'⟩ := exists_eq_sum_posPow hn hΩo hΩ k hφs hφD
  set g'' : ℕ → EuclideanPoint n → EuclideanCliffordAlgebra n := fun j =>
    if j < k then fun y => -g' j y else fun y => h y + -g y with hg''
  have hg''k : g'' k = fun y => h y + -g y := by simp [hg'']
  have hg''j : ∀ j < k, g'' j = fun y => -g' j y := fun j hj => by simp [hg'', hj]
  have hreg : ∀ j < k + 1, CliffordSmoothOn (g'' j) Ω ∧ ∀ y ∈ Ω, smoothDirac (g'' j) y = 0 := by
    intro j hj
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · rw [hg''j j hj]
      refine ⟨(hg' j hj).1.neg, fun y hy => ?_⟩
      rw [smoothDirac_neg_apply ((hg' j hj).1.differentiableAt hΩo hy), (hg' j hj).2 y hy,
        neg_zero]
    · rw [hg''k]
      refine ⟨hhs.add hg.neg, fun y hy => ?_⟩
      rw [smoothDirac_add_apply (hhs.differentiableAt hΩo hy) (hg.neg.differentiableAt hΩo hy),
        smoothDirac_neg_apply (hg.differentiableAt hΩo hy), hhD y hy, hgD y hy]
      simp
  have hsum : ∀ y ∈ Ω, ∑ j ∈ Finset.range (k + 1), posPow j (g'' j) y = 0 := fun y hy => by
    rw [Finset.sum_range_succ, hg''k, Finset.sum_congr rfl
      (g := fun j => posPow j (fun y => -g' j y) y) fun j hj => by rw [hg''j j (Finset.mem_range.1 hj)]]
    have h1 := hφg' y hy
    simp only [hφ, posPow] at h1 ⊢
    simp only [mul_neg, mul_add, Finset.sum_neg_distrib]
    rw [← h1]
    abel
  intro y hy
  have h0 := eqOn_zero_of_sum_posPow hn hΩo hΩ (k + 1) hreg hsum k (by omega) y hy
  rw [hg''k] at h0
  exact (add_neg_eq_zero.1 h0)

/-- **`Q_k H₁ = H₁`** [MR02, (15), p. 1547]: on a star-like open `Ω`, `n ≥ 1`, `Q_k` maps the
monogenic functions onto themselves, `g = Q_k f` for the monogenic `f = D^k xᵏ g`
(`almansiQ_smoothDirac_iterate_posPow`, `smoothDirac_iterate_posPow`). -/
theorem exists_almansiQ_eqOn (hn : 0 < n) (hΩo : IsOpen Ω) (hΩ : StarConvex ℝ 0 Ω) (k : ℕ)
    (g : EuclideanPoint n → EuclideanCliffordAlgebra n) (hg : CliffordSmoothOn g Ω)
    (hgD : ∀ y ∈ Ω, smoothDirac g y = 0) :
    ∃ f : EuclideanPoint n → EuclideanCliffordAlgebra n, CliffordSmoothOn f Ω ∧
      (∀ y ∈ Ω, smoothDirac f y = 0) ∧ EqOn (almansiQ n k f) g Ω :=
  ⟨smoothDirac^[k] (posPow k g), (hg.posPow k).smoothDirac_iterate hΩo k, fun y hy => by
    rw [← Function.iterate_succ_apply' smoothDirac]
    exact smoothDirac_iterate_posPow hΩo k hg hgD y hy,
    almansiQ_smoothDirac_iterate_posPow hn hΩo hΩ k hg hgD⟩

/-- **`Q_k D^k (∑_{j≤k} xʲ g_j) = g_k`** for `g_j` monogenic on a star-like `Ω`, `n ≥ 1`: the lower
terms are annihilated by `D^k`. -/
theorem almansiQ_smoothDirac_iterate_sum (hn : 0 < n) (hΩo : IsOpen Ω) (hΩ : StarConvex ℝ 0 Ω)
    (k : ℕ) {F : EuclideanPoint n → EuclideanCliffordAlgebra n}
    {g : ℕ → EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hg : ∀ j < k + 1, CliffordSmoothOn (g j) Ω ∧ ∀ y ∈ Ω, smoothDirac (g j) y = 0)
    (hF : ∀ y ∈ Ω, F y = ∑ j ∈ Finset.range (k + 1), posPow j (g j) y) :
    EqOn (almansiQ n k (smoothDirac^[k] F)) (g k) Ω := by
  have hterm : ∀ j ∈ Finset.range (k + 1), CliffordSmoothOn (posPow j (g j)) Ω := fun j hj =>
    (hg j (Finset.mem_range.1 hj)).1.posPow j
  have hD : EqOn (smoothDirac^[k] F) (smoothDirac^[k] (posPow k (g k))) Ω := fun y hy => by
    rw [smoothDirac_iterate_eqOn hΩo hF k hy, smoothDirac_iterate_sum hΩo _ hterm k hy]
    dsimp only
    rw [Finset.sum_range_succ, Finset.sum_eq_zero fun j hj =>
        have hj := Finset.mem_range.1 hj
        smoothDirac_iterate_posPow_of_lt hΩo hj (hg j (by omega)).1 (hg j (by omega)).2 y hy,
      zero_add]
  exact fun y hy => (almansiQ_congr hΩ k hD hy).trans
    (almansiQ_smoothDirac_iterate_posPow hn hΩo hΩ k (hg k (by omega)).1 (hg k (by omega)).2 hy)

/-! ### The formulas (4) -/

/-- **`(I − xʲ Q_j D^j) f`** [MR02, (4), p. 1544]. -/
def almansiProj (n j : ℕ) (f : EuclideanPoint n → EuclideanCliffordAlgebra n) :
    EuclideanPoint n → EuclideanCliffordAlgebra n :=
  fun y => f y - posPow j (almansiQ n j (smoothDirac^[j] f)) y

/-- **`(I − xʲ Q_j D^j)(I − x^{j+1} Q_{j+1} D^{j+1}) ⋯ (I − x^{j+d−1} Q_{j+d−1} D^{j+d−1}) f`**, the
products of [MR02, (4), p. 1544]. -/
def almansiRest (n : ℕ) :
    ℕ → ℕ → (EuclideanPoint n → EuclideanCliffordAlgebra n) → EuclideanPoint n → EuclideanCliffordAlgebra n
  | _, 0, f => f
  | j, d + 1, f => almansiProj n j (almansiRest n (j + 1) d f)

/-- **The right-hand sides of (4)** [MR02, p. 1544]: `Q_j D^j (I − x^{j+1} Q_{j+1} D^{j+1}) ⋯
(I − x^{k−1} Q_{k−1} D^{k−1}) f`, the source's `f_{j+1}`. -/
def almansiPart (n k j : ℕ) (f : EuclideanPoint n → EuclideanCliffordAlgebra n) :
    EuclideanPoint n → EuclideanCliffordAlgebra n :=
  almansiQ n j (smoothDirac^[j] (almansiRest n (j + 1) (k - 1 - j) f))

/-- The products of (4) remove the top terms: for `F = ∑_{i<j+d} xⁱ g_i`,
`almansiRest n j d F = ∑_{i<j} xⁱ g_i` on `Ω`. -/
theorem almansiRest_eqOn (hn : 0 < n) (hΩo : IsOpen Ω) (hΩ : StarConvex ℝ 0 Ω) (d : ℕ) :
    ∀ (j : ℕ) {F : EuclideanPoint n → EuclideanCliffordAlgebra n}
      {g : ℕ → EuclideanPoint n → EuclideanCliffordAlgebra n},
      (∀ i < j + d, CliffordSmoothOn (g i) Ω ∧ ∀ y ∈ Ω, smoothDirac (g i) y = 0) →
      (∀ y ∈ Ω, F y = ∑ i ∈ Finset.range (j + d), posPow i (g i) y) →
      ∀ y ∈ Ω, almansiRest n j d F y = ∑ i ∈ Finset.range j, posPow i (g i) y := by
  induction d with
  | zero =>
    intro j F g _ hF y hy
    rw [show almansiRest n j 0 F = F from rfl, hF y hy, add_zero]
  | succ d ih =>
    intro j F g hg hF
    have hR := ih (j + 1) (F := F) (g := g) (fun i hi => hg i (by omega))
      (fun y hy => by rw [hF y hy, show j + 1 + d = j + (d + 1) by omega])
    have hQ := almansiQ_smoothDirac_iterate_sum hn hΩo hΩ j (fun i hi => hg i (by omega)) hR
    intro y hy
    change almansiRest n (j + 1) d F y -
      posPow j (almansiQ n j (smoothDirac^[j] (almansiRest n (j + 1) d F))) y = _
    rw [hR y hy, Finset.sum_range_succ]
    simp only [posPow]
    rw [hQ hy, add_sub_cancel_right]

/-- **The formulas (4)** [MR02, Theorem 2.1, p. 1544]: on a star-like open `Ω`, `n ≥ 1`, if
`f = ∑_{j<k} xʲ g_j` with `g_j` monogenic, then `g_j = almansiPart n k j f` on `Ω`:
`g_{k−1} = Q_{k−1} D^{k−1} f`, …, `g_0 = (I − x Q_1 D) ⋯ (I − x^{k−1} Q_{k−1} D^{k−1}) f`. -/
theorem eqOn_almansiPart (hn : 0 < n) (hΩo : IsOpen Ω) (hΩ : StarConvex ℝ 0 Ω) (k : ℕ)
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} {g : ℕ → EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hg : ∀ j < k, CliffordSmoothOn (g j) Ω ∧ ∀ y ∈ Ω, smoothDirac (g j) y = 0)
    (hfg : ∀ y ∈ Ω, f y = ∑ j ∈ Finset.range k, posPow j (g j) y) :
    ∀ j < k, EqOn (g j) (almansiPart n k j f) Ω := by
  intro j hj
  have hR := almansiRest_eqOn hn hΩo hΩ (k - 1 - j) (j + 1) (F := f) (g := g) (fun i hi => hg i (by omega))
    (fun y hy => by rw [hfg y hy, show j + 1 + (k - 1 - j) = k by omega])
  exact fun y hy => (almansiQ_smoothDirac_iterate_sum hn hΩo hΩ j (fun i hi => hg i (by omega)) hR hy).symm

/-- **Almansi's theorem for `D^k` with the formulas (4)** [MR02, Theorem 2.1, p. 1544]: on a star-like
open `Ω`, `n ≥ 1`, a smooth `f` with `D^k f = 0` has `f = ∑_{j<k} xʲ almansiPart n k j f` on `Ω` with
every `almansiPart n k j f` monogenic on `Ω`. -/
theorem almansiPart_spec (hn : 0 < n) (hΩo : IsOpen Ω) (hΩ : StarConvex ℝ 0 Ω) (k : ℕ)
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} (hf : CliffordSmoothOn f Ω)
    (hk : ∀ y ∈ Ω, (smoothDirac^[k] f) y = 0) :
    (∀ j < k, CliffordSmoothOn (almansiPart n k j f) Ω ∧
      ∀ y ∈ Ω, smoothDirac (almansiPart n k j f) y = 0) ∧
    ∀ y ∈ Ω, f y = ∑ j ∈ Finset.range k, posPow j (almansiPart n k j f) y := by
  obtain ⟨g, hg, hfg⟩ := exists_eq_sum_posPow hn hΩo hΩ k hf hk
  have he := eqOn_almansiPart hn hΩo hΩ k hg hfg
  refine ⟨fun j hj => ⟨(hg j hj).1.congr (he j hj), fun y hy => ?_⟩, fun y hy => ?_⟩
  · rw [← smoothDirac_congr_of_eventuallyEq
      (Filter.eventually_of_mem (hΩo.mem_nhds hy) fun z hz => he j hj hz)]
    exact (hg j hj).2 y hy
  · rw [hfg y hy]
    refine Finset.sum_congr rfl fun j hj => ?_
    simp only [posPow, he j (Finset.mem_range.1 hj) hy]

end CliffordAnalysis
