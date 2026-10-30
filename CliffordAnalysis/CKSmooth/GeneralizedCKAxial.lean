/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.CKSmooth.GeneralizedCKAxisSeries
public import CliffordAnalysis.CKSmooth.AxialUniquenessClifford
public import Mathlib.Analysis.Normed.Operator.Prod
public import CliffordAnalysis.Harmonic.Analyticity

/-!
# The generalized CK extension is axial, and the only axial extension

[DDG23, Theorem 2.10, Definition 2.8 and Remark 2.9, p. 7]. Regrouping `GCK[f₀] = ∑ⱼ xʲ fⱼ(x₀)`
(`CKSmooth/GeneralizedCKAxisSeries.lean`) by the parity of `j`, with `x²ⁱ = (−|x|²)ⁱ`, gives

`GCK[f₀](x₀, x) = A(x₀, |x|²) + x B(x₀, |x|²)`   (`generalizedCKSeries_eq_generalizedCKFunA_add`),

`A`, `B` double power series in `x₀ − t₀` and `s = |x|²` with coefficients in the Clifford algebra.
A double power series converging absolutely on `‖(u, s)‖ < R` is analytic there
(`analyticAt_doubleSeries`, through the formal multilinear series of the monomials `uᵃ sⁱ`), so `A`
and `B` are smooth near `(t₀, 0)`, also for `s < 0`, and the generalized CK extension belongs to the
source's class of axial monogenic functions: `∑_S (A_S + x B_S) e_S` with `A_S`, `B_S` smooth
(`generalizedCKSeries_eq_sum_smoothAxial`). With `CKSmooth/AxialUniquenessClifford.lean` it follows
that **the generalized CK extension is the only axial monogenic function with the values `f₀` on the
axis**, near the axis (`eqOn_generalizedCKSeries_of_axial`); and **every axial monogenic function is
the generalized CK extension of its restriction to the axis**, which is real-analytic, near the axis
(`eqOn_generalizedCKAnalytic_of_axial`): the isomorphism `GCK : A(Ω₁) ⊗ R_m → AM(Ω)` of the source,
near the axis.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Set
open scoped ContDiff

namespace CliffordAnalysis

/-! ## Double power series -/

section DoubleSeries

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [NormedSpace ℝ E] in
/-- Summing along the antidiagonals and by columns agree for an absolutely summable family. -/
theorem tsum_antidiagonal_eq_tsum_tsum {g : ℕ × ℕ → E} (hg : Summable g) :
    ∑' k, ∑ q ∈ Finset.antidiagonal k, g q = ∑' i, ∑' a, g (a, i) := by
  set e := Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)
  have hS : Summable fun σ : (Σ k : ℕ, Finset.antidiagonal k) => g (e σ) := (e.summable_iff).2 hg
  have hfin : ∀ k, Summable fun q : Finset.antidiagonal k => g (e ⟨k, q⟩) :=
    fun k => (Finset.antidiagonal k).summable g
  calc ∑' k, ∑ q ∈ Finset.antidiagonal k, g q = ∑' q, g q := by
        rw [← e.tsum_eq g, Summable.tsum_sigma' hfin hS]
        refine tsum_congr fun k => ?_
        rw [← Finset.tsum_subtype (Finset.antidiagonal k) g]
        rfl
    _ = ∑' q : ℕ × ℕ, g q.swap := ((Equiv.prodComm ℕ ℕ).tsum_eq g).symm
    _ = _ := Summable.tsum_prod' (f := fun q : ℕ × ℕ => g q.swap) hg.prod_symm
          fun b => hg.prod_symm.prod_factor b

/-- The monomial `(y₁, …, y_k) ↦ ∏_{j<a} (y_j)₁ ∏_{j≥a} (y_j)₂` on `ℝ × ℝ`. -/
def monomialML (a k : ℕ) : ContinuousMultilinearMap ℝ (fun _ : Fin k => ℝ × ℝ) ℝ :=
  (ContinuousMultilinearMap.mkPiAlgebraFin ℝ k ℝ).compContinuousLinearMap fun j =>
    if (j : ℕ) < a then ContinuousLinearMap.fst ℝ ℝ ℝ else ContinuousLinearMap.snd ℝ ℝ ℝ

theorem monomialML_apply {a k : ℕ} (hak : a ≤ k) (y : ℝ × ℝ) :
    monomialML a k (fun _ => y) = y.1 ^ a * y.2 ^ (k - a) := by
  simp only [monomialML, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiAlgebraFin_apply, List.prod_ofFn]
  have h : ∀ j : Fin k, (if (j : ℕ) < a then ContinuousLinearMap.fst ℝ ℝ ℝ
      else ContinuousLinearMap.snd ℝ ℝ ℝ) y = (fun j : ℕ => if j < a then y.1 else y.2) j := by
    intro j; split_ifs with hj <;> simp [hj]
  simp only [h]
  rw [Fin.prod_univ_eq_prod_range (fun j : ℕ => if j < a then y.1 else y.2) k,
    ← Finset.prod_range_mul_prod_Ico _ hak]
  congr 1
  · rw [Finset.prod_congr rfl fun j hj => ite_eq_left_iff.2 fun h =>
      absurd (Finset.mem_range.mp hj) h, Finset.prod_const, Finset.card_range]
  · rw [Finset.prod_congr rfl fun j hj => ite_eq_right_iff.2 fun h =>
      absurd h (not_lt.2 (Finset.mem_Ico.mp hj).1), Finset.prod_const, Nat.card_Ico]

theorem norm_monomialML_le (a k : ℕ) : ‖monomialML a k‖ ≤ 1 := by
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have h1 : ‖ContinuousMultilinearMap.mkPiAlgebraFin ℝ k ℝ‖ ≤ 1 :=
    le_of_eq ContinuousMultilinearMap.norm_mkPiAlgebraFin
  have h2 : ∏ j : Fin k, ‖(if (j : ℕ) < a then ContinuousLinearMap.fst ℝ ℝ ℝ
      else ContinuousLinearMap.snd ℝ ℝ ℝ)‖ ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun j _ => by
      split_ifs
      · exact ContinuousLinearMap.norm_fst_le ℝ ℝ ℝ
      · exact ContinuousLinearMap.norm_snd_le ℝ ℝ ℝ
  calc _ ≤ 1 * 1 := mul_le_mul h1 h2 (by positivity) zero_le_one
    _ = 1 := one_mul 1

/-- The formal series of `∑ uᵃ sⁱ C(a, i)`. -/
def doubleFPS (C : ℕ × ℕ → E) : FormalMultilinearSeries ℝ (ℝ × ℝ) E :=
  fun k => ∑ q ∈ Finset.antidiagonal k, (monomialML q.1 k).smulRight (C q)

omit [CompleteSpace E] in
theorem doubleFPS_apply (C : ℕ × ℕ → E) (k : ℕ) (y : ℝ × ℝ) :
    doubleFPS C k (fun _ => y) = ∑ q ∈ Finset.antidiagonal k, (y.1 ^ q.1 * y.2 ^ q.2) • C q := by
  simp only [doubleFPS, sum_apply,
    ContinuousMultilinearMap.smulRight_apply]
  refine Finset.sum_congr rfl fun q hq => ?_
  have hq' : q.1 + q.2 = k := Finset.mem_antidiagonal.mp hq
  rw [monomialML_apply (by omega), show k - q.1 = q.2 by omega]

omit [CompleteSpace E] in
theorem norm_doubleFPS_le (C : ℕ × ℕ → E) (k : ℕ) :
    ‖doubleFPS C k‖ ≤ ∑ q ∈ Finset.antidiagonal k, ‖C q‖ := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ => ?_)
  rw [ContinuousMultilinearMap.norm_smulRight]
  exact (mul_le_of_le_one_left (norm_nonneg _) (norm_monomialML_le _ _))

/-- **A double power series is analytic where it converges absolutely**: if
`∑_{a,i} ‖C(a, i)‖ r^{a+i} < ∞` for every `r < R`, then `(u, s) ↦ ∑ᵢ ∑ₐ uᵃ sⁱ C(a, i)` is analytic
on `‖(u, s)‖ < R`. -/
theorem analyticAt_doubleSeries {C : ℕ × ℕ → E} {R : ℝ}
    (hC : ∀ r, 0 ≤ r → r < R → Summable fun q : ℕ × ℕ => ‖C q‖ * r ^ (q.1 + q.2)) {y : ℝ × ℝ}
    (hy : ‖y‖ < R) :
    AnalyticAt ℝ (fun y : ℝ × ℝ => ∑' i, ∑' a, (y.1 ^ a * y.2 ^ i) • C (a, i)) y := by
  have hR : 0 < R := (norm_nonneg y).trans_lt hy
  -- the sums along the antidiagonals of the majorant
  have hdiag : ∀ r, 0 ≤ r → r < R →
      Summable fun k => (∑ q ∈ Finset.antidiagonal k, ‖C q‖) * r ^ k := by
    intro r hr hrR
    set e := Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)
    have h := (e.summable_iff).2 (hC r hr hrR)
    have h' := ((summable_sigma_of_nonneg fun _ =>
      mul_nonneg (norm_nonneg _) (pow_nonneg hr _)).1 h).2
    refine h'.congr fun k => ?_
    show ∑' y : Finset.antidiagonal k, ‖C y.1‖ * r ^ ((y : ℕ × ℕ).1 + (y : ℕ × ℕ).2) = _
    rw [Finset.tsum_subtype (Finset.antidiagonal k) (fun q => ‖C q‖ * r ^ (q.1 + q.2)),
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [Finset.mem_antidiagonal.mp hq]
  have hsum : ∀ z : ℝ × ℝ, ‖z‖ < R → Summable fun k => doubleFPS C k (fun _ => z) := by
    intro z hz
    refine Summable.of_norm_bounded (hdiag ‖z‖ (norm_nonneg _) hz) fun k => ?_
    refine ((doubleFPS C k).le_opNorm _).trans ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact mul_le_mul_of_nonneg_right (norm_doubleFPS_le C k) (by positivity)
  have hrad : ENNReal.ofReal R ≤ (doubleFPS C).radius := by
    refine ENNReal.le_of_forall_nnreal_lt fun r hr => ?_
    have hr' : (r : ℝ) < R := by
      rwa [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff hR] at hr
    refine (doubleFPS C).le_radius_of_summable_norm ?_
    exact Summable.of_nonneg_of_le (fun _ => by positivity)
      (fun k => mul_le_mul_of_nonneg_right (norm_doubleFPS_le C k) (by positivity))
      (hdiag r r.2 hr')
  have hps : HasFPowerSeriesOnBall (fun z => ∑' k, doubleFPS C k (fun _ => z)) (doubleFPS C) 0
      (ENNReal.ofReal R) := by
    refine ⟨hrad, ENNReal.ofReal_pos.2 hR, fun {z} hz => ?_⟩
    have hz' : ‖z‖ < R := by
      rwa [Metric.mem_eball, edist_zero_right, ← ofReal_norm,
        ENNReal.ofReal_lt_ofReal_iff hR] at hz
    rw [zero_add]
    exact (hsum z hz').hasSum
  have hy' : y ∈ Metric.eball (0 : ℝ × ℝ) (ENNReal.ofReal R) := by
    rwa [Metric.mem_eball, edist_zero_right, ← ofReal_norm, ENNReal.ofReal_lt_ofReal_iff hR]
  refine (hps.analyticAt_of_mem hy').congr ?_
  have hopen : IsOpen {z : ℝ × ℝ | ‖z‖ < R} := isOpen_lt continuous_norm continuous_const
  filter_upwards [hopen.mem_nhds hy] with z hz
  simp only [doubleFPS_apply]
  refine tsum_antidiagonal_eq_tsum_tsum ?_
  refine Summable.of_norm_bounded (hC ‖z‖ (norm_nonneg _) hz) fun q => ?_
  rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_pow, abs_pow, mul_comm, pow_add]
  have h1 : |z.1| ≤ ‖z‖ := norm_fst_le z
  have h2 : |z.2| ≤ ‖z‖ := norm_snd_le z
  gcongr

end DoubleSeries

/-! ## The coefficient functions of the generalized CK extension -/

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv n
local notation "ιₙ" => CliffordAlgebra.ι (euclideanQuadraticForm n)

/-- The coefficient of `(x₀ − t₀)ᵃ sⁱ` in `A`: `(−1)ⁱ (a + 2i)!/(a! P(2i)) c_{a+2i}`. -/
def generalizedCKCoeffA (c : ℕ → EuclideanCliffordAlgebra n) (q : ℕ × ℕ) :
    EuclideanCliffordCoordinates n :=
  ((-1 : ℝ) ^ q.2 * appellCoeff n (q.1 + 2 * q.2) q.1 (2 * q.2)) • 𝔈 (c (q.1 + 2 * q.2))

/-- The coefficient of `(x₀ − t₀)ᵃ sⁱ` in `B`: `(−1)ⁱ (a + 2i + 1)!/(a! P(2i + 1)) c_{a+2i+1}`. -/
def generalizedCKCoeffB (c : ℕ → EuclideanCliffordAlgebra n) (q : ℕ × ℕ) :
    EuclideanCliffordCoordinates n :=
  ((-1 : ℝ) ^ q.2 * appellCoeff n (q.1 + (2 * q.2 + 1)) q.1 (2 * q.2 + 1)) •
    𝔈 (c (q.1 + (2 * q.2 + 1)))

/-- `A(x₀, s) = ∑ᵢ ∑ₐ (x₀ − t₀)ᵃ sⁱ C_A(a, i)`. -/
def generalizedCKFunA (t₀ : ℝ) (c : ℕ → EuclideanCliffordAlgebra n) (q : ℝ × ℝ) :
    EuclideanCliffordCoordinates n :=
  ∑' i, ∑' a, ((q.1 - t₀) ^ a * q.2 ^ i) • generalizedCKCoeffA c (a, i)

/-- `B(x₀, s) = ∑ᵢ ∑ₐ (x₀ − t₀)ᵃ sⁱ C_B(a, i)`. -/
def generalizedCKFunB (t₀ : ℝ) (c : ℕ → EuclideanCliffordAlgebra n) (q : ℝ × ℝ) :
    EuclideanCliffordCoordinates n :=
  ∑' i, ∑' a, ((q.1 - t₀) ^ a * q.2 ^ i) • generalizedCKCoeffB c (a, i)

/-- The majorant `∑_{a,b} C(a + b, a) uᵃ vᵇ |c_{a+b}| = ∑ₖ (u + v)ᵏ |cₖ|`. -/
theorem summable_choose_majorant {R : ℝ} {c : ℕ → EuclideanCliffordAlgebra n}
    (hc : ∀ r, 0 ≤ r → r < R → Summable fun k => ‖𝔈 (c k)‖ * r ^ k) {u v : ℝ} (hu : 0 ≤ u)
    (hv : 0 ≤ v) (huv : u + v < R) :
    Summable fun q : ℕ × ℕ =>
      ((q.1 + q.2).choose q.1 : ℝ) * u ^ q.1 * v ^ q.2 * ‖𝔈 (c (q.1 + q.2))‖ := by
  set h : ℕ × ℕ → ℝ := fun q =>
    ((q.1 + q.2).choose q.1 : ℝ) * u ^ q.1 * v ^ q.2 * ‖𝔈 (c (q.1 + q.2))‖
  have hh0 : ∀ q, 0 ≤ h q := fun q => by positivity
  set e := Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)
  have hdiag : ∀ k, ∑ q ∈ Finset.antidiagonal k, h q = ‖𝔈 (c k)‖ * (u + v) ^ k := by
    intro k
    rw [add_pow, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    have hak : a ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    simp only [h, show a + (k - a) = k by omega]
    ring
  rw [← e.summable_iff]
  refine (summable_sigma_of_nonneg fun _ => hh0 _).2 ⟨fun k => Summable.of_finite, ?_⟩
  refine (hc _ (by positivity) huv).congr fun k => ?_
  rw [← hdiag k, ← Finset.tsum_subtype]
  rfl

theorem abs_appellCoeff_le_choose (hn : n ≠ 0) (a b : ℕ) :
    |appellCoeff n (a + b) a b| ≤ ((a + b).choose a : ℝ) := by
  have h1 := appellCoeff_le_choose (n := n) hn (show a ≤ a + b by omega)
  have h0 := appellCoeff_nonneg (n := n) (a + b) a
  rw [show a + b - a = b by omega] at h1 h0
  rwa [abs_of_nonneg h0]

/-- The radius `R₀ = min(R/2, (R/2)²)`, with `r + √r < R` for `r < R₀`. -/
def generalizedCKRadius (R : ℝ) : ℝ := min (R / 2) ((R / 2) ^ 2)

theorem generalizedCKRadius_pos {R : ℝ} (hR : 0 < R) : 0 < generalizedCKRadius R := by
  unfold generalizedCKRadius; positivity

theorem add_sqrt_lt_of_lt_generalizedCKRadius {R r : ℝ} (hR : 0 < R) (hr : 0 ≤ r)
    (hrR : r < generalizedCKRadius R) :
    r + Real.sqrt r < R := by
  have h1 : r < R / 2 := hrR.trans_le (min_le_left _ _)
  have h2 : Real.sqrt r < R / 2 := by
    rw [show R / 2 = Real.sqrt ((R / 2) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    exact Real.sqrt_lt_sqrt hr (hrR.trans_le (min_le_right _ _))
  linarith

theorem summable_generalizedCKCoeffA (hn : n ≠ 0) {R : ℝ} (hR : 0 < R)
    {c : ℕ → EuclideanCliffordAlgebra n}
    (hc : ∀ r, 0 ≤ r → r < R → Summable fun k => ‖𝔈 (c k)‖ * r ^ k) :
    ∀ r, 0 ≤ r → r < generalizedCKRadius R →
      Summable fun q : ℕ × ℕ => ‖generalizedCKCoeffA c q‖ * r ^ (q.1 + q.2) := by
  intro r hr hrR
  have hM := (summable_choose_majorant hc hr (Real.sqrt_nonneg r)
    (add_sqrt_lt_of_lt_generalizedCKRadius hR hr hrR)).comp_injective
    (i := fun q : ℕ × ℕ => (q.1, 2 * q.2)) fun q q' h => by
      simp only [Prod.mk.injEq] at h; ext <;> omega
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun q => ?_) hM
  obtain ⟨a, i⟩ := q
  simp only [generalizedCKCoeffA, Function.comp, norm_smul, Real.norm_eq_abs, abs_mul, abs_pow,
      abs_neg,
    abs_one, one_pow, one_mul]
  have h1 := abs_appellCoeff_le_choose (n := n) hn a (2 * i)
  have h2 : r ^ (a + i) = r ^ a * Real.sqrt r ^ (2 * i) := by
    rw [pow_add, pow_mul, Real.sq_sqrt hr]
  rw [h2]
  calc |appellCoeff n (a + 2 * i) a (2 * i)| * ‖𝔈 (c (a + 2 * i))‖ * (r ^ a * Real.sqrt r ^ (2 * i))
      ≤ ((a + 2 * i).choose a : ℝ) * ‖𝔈 (c (a + 2 * i))‖ * (r ^ a * Real.sqrt r ^ (2 * i)) := by
        gcongr
    _ = _ := by ring

theorem summable_generalizedCKCoeffB (hn : n ≠ 0) {R : ℝ} (hR : 0 < R)
    {c : ℕ → EuclideanCliffordAlgebra n}
    (hc : ∀ r, 0 ≤ r → r < R → Summable fun k => ‖𝔈 (c k)‖ * r ^ k) :
    ∀ r, 0 ≤ r → r < generalizedCKRadius R →
      Summable fun q : ℕ × ℕ => ‖generalizedCKCoeffB c q‖ * r ^ (q.1 + q.2) := by
  intro r hr hrR
  rcases hr.lt_or_eq with hr' | hr'
  · have hM := (summable_choose_majorant hc hr (Real.sqrt_nonneg r)
      (add_sqrt_lt_of_lt_generalizedCKRadius hR hr hrR)).comp_injective
      (i := fun q : ℕ × ℕ => (q.1, 2 * q.2 + 1)) fun q q' h => by
        simp only [Prod.mk.injEq] at h; ext <;> omega
    have hs : 0 < Real.sqrt r := Real.sqrt_pos.2 hr'
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun q => ?_)
      (hM.mul_left (Real.sqrt r)⁻¹)
    obtain ⟨a, i⟩ := q
    simp only [generalizedCKCoeffB, Function.comp, norm_smul, Real.norm_eq_abs, abs_mul, abs_pow,
        abs_neg,
      abs_one, one_pow, one_mul]
    have h1 := abs_appellCoeff_le_choose (n := n) hn a (2 * i + 1)
    have h2 : r ^ (a + i) = (Real.sqrt r)⁻¹ * (r ^ a * Real.sqrt r ^ (2 * i + 1)) := by
      rw [pow_succ, pow_mul, Real.sq_sqrt hr, pow_add]
      field_simp
    rw [h2]
    calc |appellCoeff n (a + (2 * i + 1)) a (2 * i + 1)| * ‖𝔈 (c (a + (2 * i + 1)))‖ *
          ((Real.sqrt r)⁻¹ * (r ^ a * Real.sqrt r ^ (2 * i + 1)))
        ≤ ((a + (2 * i + 1)).choose a : ℝ) * ‖𝔈 (c (a + (2 * i + 1)))‖ *
            ((Real.sqrt r)⁻¹ * (r ^ a * Real.sqrt r ^ (2 * i + 1))) := by
          gcongr
      _ = _ := by ring
  · subst hr'
    refine summable_of_ne_finset_zero (s := {(0, 0)}) fun q hq => ?_
    have : q.1 + q.2 ≠ 0 := by
      intro h; apply hq; simp only [Finset.mem_singleton]; ext <;> omega
    simp [zero_pow this]

/-- **The generalized CK extension split by parity**: `GCK[f₀](x₀, x) = A(x₀, |x|²) + x B(x₀, |x|²)`
for `|x₀ − t₀| < R₀` and `|x|² < R₀`, in coordinates, `n ≥ 1`. -/
theorem generalizedCKSeries_eq_generalizedCKFunA_add (hn : n ≠ 0) (t₀ : ℝ) {R : ℝ} (hR : 0 < R)
    {c : ℕ → EuclideanCliffordAlgebra n}
    (hc : ∀ r, 0 ≤ r → r < R → Summable fun k => ‖𝔈 (c k)‖ * r ^ k) {p : ℝ × EuclideanPoint n}
    (hp1 : |p.1 - t₀| < generalizedCKRadius R) (hp2 : euclideanSqNorm p.2 < generalizedCKRadius R) :
    𝔈 (generalizedCKSeries t₀ c p) = generalizedCKFunA t₀ c (p.1, euclideanSqNorm p.2) +
      𝔈 (ιₙ p.2 * (𝔈).symm (generalizedCKFunB t₀ c (p.1, euclideanSqNorm p.2))) := by
  set u := p.1 - t₀
  set x := p.2
  set s := euclideanSqNorm x
  set X := ιₙ x
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun i _ => sq_nonneg (x i)
  have hxs : euclideanNorm x = Real.sqrt s := rfl
  have hp : |u| + euclideanNorm x < R := by
    have := add_sqrt_lt_of_lt_generalizedCKRadius hR (abs_nonneg u)
      (show |u| < generalizedCKRadius R from hp1)
    have h2 : Real.sqrt s < Real.sqrt (generalizedCKRadius R) := Real.sqrt_lt_sqrt hs0 hp2
    have h3 := add_sqrt_lt_of_lt_generalizedCKRadius hR (abs_nonneg u) hp1
    have h4 : Real.sqrt (generalizedCKRadius R) ≤ R / 2 := by
      rw [show R / 2 = Real.sqrt ((R / 2) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
      exact Real.sqrt_le_sqrt (min_le_right _ _)
    have h5 : |u| < R / 2 := hp1.trans_le (min_le_left _ _)
    rw [hxs]; linarith
  obtain ⟨hgs, heq⟩ := summable_generalizedCKDouble_and_eq hn t₀ hc hp
  set g := generalizedCKDouble t₀ c p
  -- the double families of `A` and `B` at `(u, s)`
  set r := max |u| s
  have hr0 : 0 ≤ r := (abs_nonneg u).trans (le_max_left _ _)
  have hrR : r < generalizedCKRadius R := max_lt hp1 hp2
  have hsumA : Summable fun q : ℕ × ℕ => (u ^ q.1 * s ^ q.2) • generalizedCKCoeffA c q := by
    refine Summable.of_norm_bounded (summable_generalizedCKCoeffA hn hR hc r hr0 hrR) fun q => ?_
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_pow, abs_pow, mul_comm, pow_add]
    gcongr
    · exact le_max_left _ _
    · rw [abs_of_nonneg hs0]; exact le_max_right _ _
  have hsumB : Summable fun q : ℕ × ℕ => (u ^ q.1 * s ^ q.2) • generalizedCKCoeffB c q := by
    refine Summable.of_norm_bounded (summable_generalizedCKCoeffB hn hR hc r hr0 hrR) fun q => ?_
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_pow, abs_pow, mul_comm, pow_add]
    gcongr
    · exact le_max_left _ _
    · rw [abs_of_nonneg hs0]; exact le_max_right _ _
  -- regroup by the power of `x`, then by parity
  have hgdef : g = generalizedCKDouble t₀ c p := rfl
  clear_value g
  have hcols : ∑' q, g q = ∑' b, ∑' a, g (a, b) := by
    rw [← (Equiv.prodComm ℕ ℕ).tsum_eq g]
    exact Summable.tsum_prod' (f := fun q : ℕ × ℕ => g q.swap) hgs.prod_symm
      fun b => hgs.prod_symm.prod_factor b
  have hF : Summable fun b => ∑' a, g (a, b) := hgs.prod_symm.prod
  have hFe : Summable fun i => ∑' a, g (a, 2 * i) :=
    hF.comp_injective (i := fun i : ℕ => 2 * i) fun i j h => by simp only at h; omega
  have hFo : Summable fun i => ∑' a, g (a, 2 * i + 1) :=
    hF.comp_injective (i := fun i : ℕ => 2 * i + 1) fun i j h => by simp only at h; omega
  rw [heq, hcols]
  refine (tsum_even_add_odd (f := fun b => ∑' a, g (a, b)) hFe hFo).symm.trans ?_
  congr 1
  · -- the even part
    refine tsum_congr fun i => tsum_congr fun a => ?_
    simp only [hgdef, generalizedCKDouble, generalizedCKCoeffA, ι_pow_even, smul_mul_assoc, one_mul,
        map_smul,
      smul_smul]
    congr 1
    rw [neg_pow]
    ring
  · -- the odd part
    set L : EuclideanCliffordCoordinates n →L[ℝ] EuclideanCliffordCoordinates n :=
      LinearMap.toContinuousLinearMap ((𝔈).toLinearMap ∘ₗ LinearMap.mulLeft ℝ X ∘ₗ
        (𝔈).symm.toLinearMap)
    have hL : ∀ w, L w = 𝔈 (X * (𝔈).symm w) := fun w => rfl
    rw [← hL, generalizedCKFunB]
    change _ = L (∑' i, ∑' a, (u ^ a * s ^ i) • generalizedCKCoeffB c (a, i))
    rw [L.map_tsum (f := fun i => ∑' a, (u ^ a * s ^ i) • generalizedCKCoeffB c (a, i))
      hsumB.prod_symm.prod]
    refine tsum_congr fun i => ?_
    rw [L.map_tsum (f := fun a => (u ^ a * s ^ i) • generalizedCKCoeffB c (a, i))
      (hsumB.prod_symm.prod_factor i)]
    refine tsum_congr fun a => ?_
    simp only [hgdef, generalizedCKDouble, generalizedCKCoeffB, hL, ι_pow_odd, map_smul,
        LinearEquiv.symm_apply_apply,
      mul_smul_comm, smul_mul_assoc, smul_smul]
    congr 1
    rw [neg_pow]
    ring

/-- The `S`-th coordinate function of `A`. -/
def generalizedCKCoordA (t₀ : ℝ) (c : ℕ → EuclideanCliffordAlgebra n) (S : Finset (Fin n))
    (q : ℝ × ℝ) : ℝ :=
  generalizedCKFunA t₀ c q S

/-- The `S`-th coordinate function of `B`. -/
def generalizedCKCoordB (t₀ : ℝ) (c : ℕ → EuclideanCliffordAlgebra n) (S : Finset (Fin n))
    (q : ℝ × ℝ) : ℝ :=
  generalizedCKFunB t₀ c q S

/-- **`A` and `B` are smooth near `(t₀, 0)`**, also for `s < 0`: on `‖(x₀ − t₀, s)‖ < R₀`. -/
theorem contDiffOn_generalizedCKCoordA_generalizedCKCoordB (hn : n ≠ 0) (t₀ : ℝ) {R : ℝ}
    (hR : 0 < R)
    {c : ℕ → EuclideanCliffordAlgebra n}
    (hc : ∀ r, 0 ≤ r → r < R → Summable fun k => ‖𝔈 (c k)‖ * r ^ k) (S : Finset (Fin n)) :
    ContDiffOn ℝ ∞ (generalizedCKCoordA t₀ c S) (Metric.ball (t₀, 0) (generalizedCKRadius R)) ∧
      ContDiffOn ℝ ∞ (generalizedCKCoordB t₀ c S) (Metric.ball (t₀, 0)
          (generalizedCKRadius R)) := by
  have hshift : ∀ q : ℝ × ℝ, q ∈ Metric.ball ((t₀, 0) : ℝ × ℝ) (generalizedCKRadius R) →
      ‖q - (t₀, 0)‖ < generalizedCKRadius R := fun q hq =>
          by rwa [Metric.mem_ball, dist_eq_norm] at hq
  have hpr : ContDiff ℝ ∞ (fun v : EuclideanCliffordCoordinates n => v S) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Finset (Fin n) => ℝ) S).contDiff
  have htr : ContDiff ℝ ∞ (fun q : ℝ × ℝ => q - ((t₀, 0) : ℝ × ℝ)) :=
    contDiff_id.sub contDiff_const
  constructor
  · intro q hq
    have hA := analyticAt_doubleSeries (summable_generalizedCKCoeffA hn hR hc) (hshift q hq)
    have h := hpr.contDiffAt.comp q ((hA.contDiffAt (n := ∞)).comp q htr.contDiffAt)
    refine (h.congr_of_eventuallyEq (Eventually.of_forall fun q' => ?_)).contDiffWithinAt
    simp [generalizedCKCoordA, generalizedCKFunA]
  · intro q hq
    have hB := analyticAt_doubleSeries (summable_generalizedCKCoeffB hn hR hc) (hshift q hq)
    have h := hpr.contDiffAt.comp q ((hB.contDiffAt (n := ∞)).comp q htr.contDiffAt)
    refine (h.congr_of_eventuallyEq (Eventually.of_forall fun q' => ?_)).contDiffWithinAt
    simp [generalizedCKCoordB, generalizedCKFunB]

/-- **The generalized CK extension is axial with smooth Clifford-valued coefficients**
[DDG23, Definition 2.8, Remark 2.9, p. 7], `n ≥ 1`: near `(t₀, 0)`,
`GCK[f₀] = ∑_S (A_S(x₀, |x|²) + x B_S(x₀, |x|²)) e_S`. -/
theorem generalizedCKSeries_eq_sum_smoothAxial (hn : n ≠ 0) (t₀ : ℝ) {R : ℝ} (hR : 0 < R)
    {c : ℕ → EuclideanCliffordAlgebra n}
    (hc : ∀ r, 0 ≤ r → r < R → Summable fun k => ‖𝔈 (c k)‖ * r ^ k) {p : ℝ × EuclideanPoint n}
    (hp : p ∈ axialDomain n (Metric.ball (t₀, 0) (generalizedCKRadius R))) :
    generalizedCKSeries t₀ c p = ∑ S, smoothAxial n (generalizedCKCoordA t₀ c S)
        (generalizedCKCoordB t₀ c S) p *
      euclideanCliffordBasis n S := by
  have hq : dist ((p.1, euclideanSqNorm p.2) : ℝ × ℝ) (t₀, 0) < generalizedCKRadius R := hp
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero] at hq
  have hp1 : |p.1 - t₀| < generalizedCKRadius R := (le_max_left _ _).trans_lt hq
  have hp2 : euclideanSqNorm p.2 < generalizedCKRadius R :=
    (le_abs_self _).trans_lt ((le_max_right _ _).trans_lt hq)
  apply (euclideanCliffordCoordinateEquiv n).injective
  rw [generalizedCKSeries_eq_generalizedCKFunA_add hn t₀ hR hc hp1 hp2, map_sum]
  set q : ℝ × ℝ := (p.1, euclideanSqNorm p.2)
  have hA := euclideanCliffordCoordinateEquiv_sum_smul_basis (fun S => generalizedCKFunA t₀ c q S)
  have hB := euclideanCliffordCoordinateEquiv_sum_smul_basis (fun S => generalizedCKFunB t₀ c q S)
  have hB' : (𝔈).symm (generalizedCKFunB t₀ c q) = ∑ S, generalizedCKFunB t₀ c q S •
      euclideanCliffordBasis n S := by
    apply (euclideanCliffordCoordinateEquiv n).injective
    rw [LinearEquiv.apply_symm_apply, hB]
  have hA' : generalizedCKFunA t₀ c q = 𝔈 (∑ S, generalizedCKFunA t₀ c q S •
      euclideanCliffordBasis n S) := by
    rw [hA]
  rw [hA', hB']
  rw [Finset.mul_sum, map_sum, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ => ?_
  simp only [smoothAxial, generalizedCKCoordA, generalizedCKCoordB, add_mul, smul_mul_assoc,
      one_mul, mul_smul_comm,
    map_add, map_smul, q]

/-- **The generalized CK extension is the only axial monogenic extension**
[DDG23, Theorem 2.10, p. 7], `n ≥ 1`: a function `∑_S (a_S(x₀, |x|²) + x b_S(x₀, |x|²)) e_S`, `a_S`,
`b_S` smooth on an open `U ∋ (t₀, 0)` and monogenic on `axialDomain n U`, equal on the axis near
`t₀` to `f₀ = ∑ₖ (x₀ − t₀)ᵏ cₖ`, is the generalized CK extension of `f₀` near `(t₀, 0)`. -/
theorem eqOn_generalizedCKSeries_of_axial (hn : n ≠ 0) (t₀ : ℝ) {R : ℝ} (hR : 0 < R)
    {c : ℕ → EuclideanCliffordAlgebra n}
    (hc : ∀ r, 0 ≤ r → r < R → Summable fun k => ‖𝔈 (c k)‖ * r ^ k) {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) {a b : Finset (Fin n) → ℝ × ℝ → ℝ} (ha : ∀ S, ContDiffOn ℝ ∞ (a S) U)
    (hb : ∀ S, ContDiffOn ℝ ∞ (b S) U)
    (hG : SmoothCKMonogenicOnNhd
      (fun p => ∑ S, smoothAxial n (a S) (b S) p * euclideanCliffordBasis n S) (axialDomain n U))
    (ht₀ : (t₀, (0 : ℝ)) ∈ U)
    (h0 : ∀ t, (t, (0 : ℝ)) ∈ U → |t - t₀| < R →
      ∑ S, smoothAxial n (a S) (b S) (t, 0) * euclideanCliffordBasis n S =
        (𝔈).symm (∑' k, (t - t₀) ^ k • 𝔈 (c k))) :
    ∃ ε > 0, EqOn (fun p => ∑ S, smoothAxial n (a S) (b S) p * euclideanCliffordBasis n S)
      (generalizedCKSeries t₀ c) (axialDomain n (Metric.ball (t₀, 0) ε)) := by
  obtain ⟨ε₁, hε₁, hball⟩ := Metric.isOpen_iff.1 hU _ ht₀
  set ε := min ε₁ (generalizedCKRadius R)
  have hε : 0 < ε := lt_min hε₁ (generalizedCKRadius_pos hR)
  set V := Metric.ball ((t₀, 0) : ℝ × ℝ) ε
  have hVU : V ⊆ U := (Metric.ball_subset_ball (min_le_left _ _)).trans hball
  have hVR : V ⊆ Metric.ball (t₀, 0) (generalizedCKRadius R) :=
      Metric.ball_subset_ball (min_le_right _ _)
  refine ⟨ε, hε, ?_⟩
  have hVo : IsOpen V := Metric.isOpen_ball
  have hDo : IsOpen (axialDomain n V) := isOpen_axialDomain hVo
  -- the difference, an axial function with smooth coefficients on `V`
  set a' : Finset (Fin n) → ℝ × ℝ → ℝ := fun S q => a S q - generalizedCKCoordA t₀ c S q
  set b' : Finset (Fin n) → ℝ × ℝ → ℝ := fun S q => b S q - generalizedCKCoordB t₀ c S q
  have ha' : ∀ S, ContDiffOn ℝ ∞ (a' S) V := fun S =>
    ((ha S).mono hVU).sub ((contDiffOn_generalizedCKCoordA_generalizedCKCoordB hn t₀ hR hc
        S).1.mono hVR)
  have hb' : ∀ S, ContDiffOn ℝ ∞ (b' S) V := fun S =>
    ((hb S).mono hVU).sub ((contDiffOn_generalizedCKCoordA_generalizedCKCoordB hn t₀ hR hc
        S).2.mono hVR)
  set G := fun p => ∑ S, smoothAxial n (a S) (b S) p * euclideanCliffordBasis n S
  set H := fun p => ∑ S, smoothAxial n (a' S) (b' S) p * euclideanCliffordBasis n S
  have hGCK : ∀ p ∈ axialDomain n V, generalizedCKSeries t₀ c p =
      ∑ S, smoothAxial n (generalizedCKCoordA t₀ c S) (generalizedCKCoordB t₀ c S) p *
          euclideanCliffordBasis n S :=
    fun p hp => generalizedCKSeries_eq_sum_smoothAxial hn t₀ hR hc (hVR hp)
  have hHG : ∀ p ∈ axialDomain n V, H p = G p - generalizedCKSeries t₀ c p := by
    intro p hp
    rw [hGCK p hp]
    simp only [H, G, a', b']
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [← sub_mul]
    congr 1
    simp only [smoothAxial, sub_smul]
    abel
  -- the points of `axialDomain n V`
  have hmem : ∀ p ∈ axialDomain n V, |p.1 - t₀| < ε ∧ euclideanSqNorm p.2 < ε := by
    intro p hp
    have hq : dist ((p.1, euclideanSqNorm p.2) : ℝ × ℝ) (t₀, 0) < ε := hp
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero] at hq
    exact ⟨(le_max_left _ _).trans_lt hq, (le_abs_self _).trans_lt ((le_max_right _ _).trans_lt hq)⟩
  have hGm : SmoothCKMonogenicOnNhd G (axialDomain n V) := fun p hp => hG p (hVU hp)
  have hCm : SmoothCKMonogenicOnNhd (generalizedCKSeries t₀ c) (axialDomain n V) := by
    intro p hp
    obtain ⟨h1, h2⟩ := hmem p hp
    refine smoothCKMonogenicOnNhd_generalizedCKSeries hn t₀ (R := ENNReal.ofReal R)
      (fun r hr => hc r r.2 ((ENNReal.ofReal_lt_ofReal_iff hR).1 (by simpa using hr))) p ?_
    simp only [Set.mem_ofPred_eq]
    refine (ENNReal.ofReal_lt_ofReal_iff hR).2 ?_
    have hε' : ε ≤ generalizedCKRadius R := min_le_right _ _
    have h3 : |p.1 - t₀| < R / 2 := h1.trans_le (hε'.trans (min_le_left _ _))
    have h4 : euclideanNorm p.2 < R / 2 := by
      rw [euclideanNorm,
        show R / 2 = Real.sqrt ((R / 2) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
      exact Real.sqrt_lt_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)
        (h2.trans_le (hε'.trans (min_le_right _ _)))
    linarith
  have hHm : SmoothCKMonogenicOnNhd H (axialDomain n V) := fun p hp =>
    ((hGm.sub hDo hCm) p hp).congr_of_eventuallyEq (by
      filter_upwards [hDo.mem_nhds hp] with q hq
      exact (hHG q hq).symm)
  have hconv : Convex ℝ (axialDomain n V) := by
    have h1 : Convex ℝ ((LinearMap.fst ℝ ℝ (EuclideanPoint n)) ⁻¹' Metric.ball t₀ ε) :=
      (convex_ball _ _).linear_preimage _
    have h2 : Convex ℝ (((euclideanSpaceEquiv n).symm.toLinearEquiv.toLinearMap ∘ₗ
        LinearMap.snd ℝ ℝ (EuclideanPoint n)) ⁻¹' Metric.ball 0 (Real.sqrt ε)) :=
      (convex_ball _ _).linear_preimage _
    convert h1.inter h2 using 1
    ext p
    have hs0 : 0 ≤ euclideanSqNorm p.2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    simp only [mem_axialDomain, V, Metric.mem_ball, Prod.dist_eq, Real.dist_eq, sub_zero,
      mem_inter_iff, mem_preimage, LinearMap.fst_apply, LinearMap.coe_comp, Function.comp_apply,
      LinearMap.snd_apply, max_lt_iff]
    rw [dist_zero_right]
    erw [norm_euclideanSpaceEquiv_symm p.2]
    rw [euclideanNorm, Real.sqrt_lt_sqrt_iff hs0, abs_of_nonneg hs0]
  have hH0 : ∀ t, (t, (0 : ℝ)) ∈ V →
      ∑ S, smoothAxial n (a' S) (b' S) (t, 0) * euclideanCliffordBasis n S = 0 := by
    intro t ht
    have htD : ((t, 0) : ℝ × EuclideanPoint n) ∈ axialDomain n V := by
      rw [mem_axialDomain]; simpa [euclideanSqNorm, euclideanNormSq] using ht
    have ht1 : |t - t₀| < R := (hmem _ htD).1.trans_le
      ((min_le_right _ _).trans ((min_le_left _ _).trans (by linarith)))
    have h := hHG _ htD
    simp only [H, G] at h
    rw [h, h0 t (hVU ht) ht1, generalizedCKSeries_axis, sub_self]
  have hzero := eqOn_zero_of_sum_smoothAxial_axis (Nat.one_le_iff_ne_zero.mpr hn) hVo
    hconv.isPreconnected ha' hb' hHm (Metric.mem_ball_self hε) hH0
  intro p hp
  have h := hzero hp
  simp only [Pi.zero_apply] at h
  rw [show (∑ S, smoothAxial n (a' S) (b' S) p * euclideanCliffordBasis n S) = H p from rfl,
    hHG p hp] at h
  exact sub_eq_zero.1 h


/-- A point of `axialDomain n (B((t₀, 0), ε))`, `ε ≤ R₀`, lies in `|x₀ − t₀| + |x| < R`. -/
theorem abs_add_euclideanNorm_lt_of_mem {t₀ R ε : ℝ} (hR : 0 < R) (hε : ε ≤ generalizedCKRadius R)
    {p : ℝ × EuclideanPoint n} (hp : p ∈ axialDomain n (Metric.ball (t₀, 0) ε)) :
    |p.1 - t₀| + euclideanNorm p.2 < R := by
  have hq : dist ((p.1, euclideanSqNorm p.2) : ℝ × ℝ) (t₀, 0) < ε := hp
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero] at hq
  have h1 : |p.1 - t₀| < ε := (le_max_left _ _).trans_lt hq
  have h2 : euclideanSqNorm p.2 < ε := (le_abs_self _).trans_lt ((le_max_right _ _).trans_lt hq)
  have h3 : |p.1 - t₀| < R / 2 := h1.trans_le (hε.trans (min_le_left _ _))
  have h4 : euclideanNorm p.2 < R / 2 := by
    rw [euclideanNorm,
      show R / 2 = Real.sqrt ((R / 2) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    exact Real.sqrt_lt_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)
      (h2.trans_le (hε.trans (min_le_right _ _)))
  linarith

/-- **Every axial monogenic function is the generalized CK extension of its values on the axis**
[DDG23, Theorem 2.10, p. 7: `GCK` is onto `AM(Ω)`, with inverse the restriction], `n ≥ 1`: for
`G = ∑_S (a_S(x₀, |x|²) + x b_S(x₀, |x|²)) e_S`, `a_S`, `b_S` smooth on an open `U ∋ (t₀, 0)` and
`G` monogenic on `axialDomain n U`, the restriction `f₀(t) = G(t, 0)` is real-analytic at `t₀`, its
coordinates being harmonic, and `G = ∑ⱼ xʲ f₀⁽ʲ⁾(x₀)/P(j)` near `(t₀, 0)`. -/
theorem eqOn_generalizedCKAnalytic_of_axial (hn : n ≠ 0) {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {a b : Finset (Fin n) → ℝ × ℝ → ℝ} (ha : ∀ S, ContDiffOn ℝ ∞ (a S) U)
    (hb : ∀ S, ContDiffOn ℝ ∞ (b S) U)
    (hG : SmoothCKMonogenicOnNhd
      (fun p => ∑ S, smoothAxial n (a S) (b S) p * euclideanCliffordBasis n S) (axialDomain n U))
    {t₀ : ℝ} (ht₀ : (t₀, (0 : ℝ)) ∈ U) :
    AnalyticAt ℝ (fun t => 𝔈 (∑ S, smoothAxial n (a S) (b S) (t, 0) * euclideanCliffordBasis n S))
        t₀ ∧
      ∃ ε > 0, EqOn (fun p => ∑ S, smoothAxial n (a S) (b S) p * euclideanCliffordBasis n S)
        (generalizedCKAnalytic fun t =>
          𝔈 (∑ S, smoothAxial n (a S) (b S) (t, 0) * euclideanCliffordBasis n S))
        (axialDomain n (Metric.ball (t₀, 0) ε)) := by
  set G := fun p => ∑ S, smoothAxial n (a S) (b S) p * euclideanCliffordBasis n S
  set f₀ : ℝ → EuclideanCliffordCoordinates n := fun t => 𝔈 (G (t, 0))
  have hΩ : IsOpen (axialDomain n U) := isOpen_axialDomain hU
  set φ := ckSpaceEquiv n
  -- the restriction is analytic: the coordinates are harmonic on `ℝ^{n+1}`
  have hA : AnalyticOnNhd ℝ (ckCoordinates G ∘ φ) (φ ⁻¹' axialDomain n U) :=
    analyticOnNhd_of_harmonicOnNhd_pi (by omega) (hΩ.preimage φ.continuous)
      (harmonicOnNhd_ckCoordinates_comp hΩ hG)
  set ℓ : ℝ →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    (φ.symm : ℝ × EuclideanPoint n →L[ℝ] _).comp (ContinuousLinearMap.inl ℝ ℝ (EuclideanPoint n))
  have hf₀ : f₀ = (ckCoordinates G ∘ φ) ∘ ℓ := by
    funext t
    simp [f₀, ℓ, ckCoordinates]
  have ht₀' : ((t₀, 0) : ℝ × EuclideanPoint n) ∈ axialDomain n U := by
    rw [mem_axialDomain]; simpa [euclideanSqNorm, euclideanNormSq] using ht₀
  have hanal : AnalyticAt ℝ f₀ t₀ := by
    rw [hf₀]
    refine (hA (ℓ t₀) ?_).comp (ℓ.analyticAt t₀)
    simpa [ℓ, φ] using ht₀'
  refine ⟨hanal, ?_⟩
  -- its power series at `t₀`, and the uniqueness of the extension
  obtain ⟨R, hR, c, hc, hfc⟩ := exists_powSeries_of_analyticAt hanal
  obtain ⟨ε, hε, hEq⟩ := eqOn_generalizedCKSeries_of_axial hn t₀ hR hc hU ha hb hG ht₀ fun t _
      ht => by
    rw [← hfc t ht, LinearEquiv.symm_apply_apply]
  refine ⟨min ε (generalizedCKRadius R), lt_min hε (generalizedCKRadius_pos hR), fun p hp => ?_⟩
  have hp1 : p ∈ axialDomain n (Metric.ball (t₀, 0) ε) :=
    Metric.ball_subset_ball (min_le_left _ _) hp
  rw [show G p = generalizedCKSeries t₀ c p from hEq hp1,
      generalizedCKSeries_eq_generalizedCKAnalytic hn hc hfc
    (abs_add_euclideanNorm_lt_of_mem hR (min_le_right _ _) hp)]

end CliffordAnalysis
