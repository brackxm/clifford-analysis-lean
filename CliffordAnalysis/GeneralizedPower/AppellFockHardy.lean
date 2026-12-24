/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedPower.AppellHilbertModule
public import Mathlib.Analysis.PSeries

/-!
# The Clifford–Appell–Fock and Clifford–Appell–Hardy spaces

[DDG23b, Examples 1–4, §5, §6, pp. 18–26]. The weights `cₖ = 1, 1/(k + 1), k, k!` (Hardy, Bergman,
Dirichlet, Fock) of slice monogenic series `∑ₖ xᵏ αₖ`, `n = 2m + 1`, their images under the
Fueter–Sce map, and the Clifford–Appell–Fock space `F(ℝ^{n+1})` (weight `bₖ = k!`) and
Clifford–Appell–Hardy space `H_n(B)` (weight `bₖ = 1`) of series `∑ₖ P_k αₖ`
(`generalizedCKSeries 0 α`), `n ≥ 1`.

* `fueterSceWeight_hardy`, `fueterSceWeight_bergman`, `fueterSceWeight_dirichlet`,
  `fueterSceWeight_fock` — **the weights `bₖ` of Examples 1–4**; `summable_div_fueterSceWeight_*` —
  **`Ω_b` is the unit ball** (`ℝ^{n+1}` for Fock); `appellNorm_fueterSceCoeff_sq_*` — **the norm
  identities** of the table on p. 20, with `f⁽ᵏ⁾(0)` = `sliceSeriesAxisDeriv`;
  `smoothCKLaplacian_iterate_sliceSeries_*` — `Δ^{(n−1)/2} ∑ₖ xᵏ βₖ = ∑ₖ P_k β'ₖ`.
* `cliffordAbs_generalizedCKSeries_le_exp_mul_appellNorm`, `summable_appellKernel_fock`,
  `appellInner_appellKernelCoeff_fock`, `generalizedCKSeries_appellKernelCoeff_fock_axis` —
  **Theorem 5.3 and Remark 5.4**: `|f(x)| ≤ e^{|x|²/2} ‖f‖_F`, the kernel
  `K_F(x, y) = ∑ₖ P_k(x) P̄_k(y)/k!` reproduces, and is `e^{x₀ y₀}` on the axis.
* `creationOp`, `annihilationOp` — `M_{P₁} = P₁ ⊙ ·` and `∂̄/2` (Definitions 5.6–5.7), which shift
  the coefficients (`creationOp_generalizedCKSeries_fock`,
  `annihilationOp_generalizedCKSeries_fock`);
  `not_exists_creationOp_fockDomainCoeff`, `not_exists_annihilationOp_fockDomainCoeff` — their
  domains are proper (p. 23), by the uniqueness of the coefficients
  (`eq_of_generalizedCKSeries_axis_eq`); `appellInner_annihilation_fock` — **Proposition 5.8**;
  `annihilationOp_creationOp_sub_fock` — **Proposition 5.9** as `[∂̄/2, M_{P₁}] = I`, while
  `[M_{P₁}, ∂̄/2] = I` as printed fails (`creationOp_annihilationOp_sub_printed`).
* `cliffordAbs_generalizedCKSeries_le_hardy`, `summable_appellKernel_hardy`,
  `appellInner_appellKernelCoeff_hardy`, `generalizedCKSeries_appellKernelCoeff_hardy_axis` —
  **Theorem 6.3 and Remark 6.4**: `|f(x)| ≤ (1 − |x|²)^{−1/2} ‖f‖`, `K_H` reproduces and is
  `(1 − x₀ y₀)⁻¹` on the axis.
* `gckProduct_gckInverse_generalizedCKSeries_printed` — (6.6) fails for `S = P₁^{−⊙} ⊙ ·` as printed
  (`S(1) = x₀⁻¹ ≠ 0`); `backwardShift` — the corrected `S(f) = GCK[(f(x₀) − f(0))/x₀]`, with
  `backwardShift_generalizedCKSeries_hardy` (6.8) and `appellInner_backwardShift_hardy`
  (**Theorem 6.8**).

See the reference key in `references.md`.
-/

@[expose] public section

open Finset Filter Topology

open scoped Nat

noncomputable section

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv n

/-! ## Auxiliary estimates -/

private theorem cliffordAbs_smul_one_sq (a : ℝ) :
    cliffordAbs (a • (1 : EuclideanCliffordAlgebra n)) ^ 2 = a ^ 2 := by
  rw [cliffordAbs_smul, cliffordAbs_one, mul_one, sq_abs]

/-- `∑ₖ (k + a)^N sᵏ < ∞` for `0 ≤ s < 1`. -/
private theorem summable_add_pow_mul_geometric {s : ℝ} (hs0 : 0 ≤ s) (hs : s < 1) (a N : ℕ) :
    Summable fun k : ℕ => ((k : ℝ) + a) ^ N * s ^ k := by
  have h : ∀ k : ℕ, ((k : ℝ) + a) ^ N * s ^ k =
      ∑ j ∈ range (N + 1), ((a : ℝ) ^ (N - j) * (N.choose j : ℝ)) * ((k : ℝ) ^ j * s ^ k) :=
    fun k => by
      rw [add_pow, sum_mul]
      exact sum_congr rfl fun j _ => by ring
  simp only [h]
  refine summable_sum fun j _ =>
    (summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) j ?_).mul_left _
  rwa [Real.norm_eq_abs, abs_of_nonneg hs0]

/-- `(k + j)!/k! ≤ (k + j)ʲ`. -/
private theorem factorial_add_div_le (j k : ℕ) : ((k + j) ! : ℝ) / k ! ≤ ((k : ℝ) + j) ^ j := by
  rw [add_comm k j, factorial_div_factorial_eq_descFactorial]
  calc ((j + k).descFactorial j : ℝ) ≤ ((j + k : ℕ) : ℝ) ^ j := by
        exact_mod_cast Nat.descFactorial_le_pow (j + k) j
    _ = ((k : ℝ) + j) ^ j := by push_cast; ring

/-- `(k + j)!/k! ≤ j! 2^{k+j}`. -/
private theorem factorial_add_div_le_two_pow (j k : ℕ) :
    ((k + j) ! : ℝ) / k ! ≤ j ! * 2 ^ (k + j) := by
  rw [add_comm k j, factorial_div_factorial_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose]
  push_cast
  gcongr
  exact_mod_cast Nat.choose_le_two_pow (j + k) j

/-- `∑ₖ r^{2k}/bₖ < ∞` for `0 ≤ r < 1` when `1/bₖ ≤ ((k + j)!/k!)²`. -/
private theorem summable_pow_div_of_inv_le {b : ℕ → ℝ} (hb : ∀ k, 0 < b k) {j : ℕ}
    (hbound : ∀ k, (b k)⁻¹ ≤ (((k + j) ! : ℝ) / k !) ^ 2) {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) :
    Summable fun k => r ^ (2 * k) / b k := by
  refine (summable_add_pow_mul_geometric (sq_nonneg r) (by nlinarith) j (2 * j)).of_nonneg_of_le
    (fun k => div_nonneg (pow_nonneg hr0 _) (hb k).le) fun k => ?_
  rw [div_eq_mul_inv, pow_mul, mul_comm]
  refine mul_le_mul_of_nonneg_right ((hbound k).trans ?_) (by positivity)
  rw [pow_mul']
  exact pow_le_pow_left₀ (by positivity) (factorial_add_div_le j k) 2

/-- `∑ₖ r^{2k}/bₖ = ∞` for `r ≥ 1` when `bₖ ≤ 1`: the terms are `≥ 1`. -/
private theorem not_summable_pow_div {b : ℕ → ℝ} (hb : ∀ k, 0 < b k) (hb1 : ∀ k, b k ≤ 1)
    {r : ℝ} (hr : 1 ≤ r) : ¬ Summable fun k => r ^ (2 * k) / b k := by
  intro hs
  have h : (1 : ℝ) ≤ 0 := ge_of_tendsto' hs.tendsto_atTop_zero fun k => by
    rw [le_div_iff₀ (hb k), one_mul]
    exact (hb1 k).trans (one_le_pow₀ hr)
  linarith

/-- `Ω_b` is the unit ball when `bₖ ≤ 1` and `1/bₖ ≤ ((k + j)!/k!)²`. -/
private theorem summable_pow_div_iff {b : ℕ → ℝ} (hb : ∀ k, 0 < b k) (hb1 : ∀ k, b k ≤ 1)
    {j : ℕ} (hbound : ∀ k, (b k)⁻¹ ≤ (((k + j) ! : ℝ) / k !) ^ 2) (p : ℝ × EuclideanPoint n) :
    Summable (fun k => ckNorm p ^ (2 * k) / b k) ↔ ckNorm p < 1 :=
  ⟨fun hs => not_le.1 fun h => not_summable_pow_div hb hb1 h hs,
    fun h => summable_pow_div_of_inv_le hb hbound (ckNorm_nonneg p) h⟩

/-- `∑ₖ r^{2k}/k! = e^{r²}`. -/
private theorem hasSum_pow_div_factorial (r : ℝ) :
    HasSum (fun k => r ^ (2 * k) / (k ! : ℝ)) (Real.exp (r ^ 2)) :=
  (hasSum_expCoeff_real (r ^ 2)).congr_fun fun k => by
    rw [expCoeff, pow_mul, inv_mul_eq_div]

/-- `∑ₖ r^{2k} = (1 − r²)⁻¹` for `0 ≤ r < 1`. -/
private theorem hasSum_pow_div_one {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) :
    HasSum (fun k => r ^ (2 * k) / 1) (1 - r ^ 2)⁻¹ :=
  (hasSum_geometric_of_abs_lt_one (r := r ^ 2) (by rw [abs_of_nonneg (sq_nonneg r)]; nlinarith)
    ).congr_fun fun k => by rw [div_one, pow_mul]

/-- On `|x| < 1` a square summable sequence gives a convergent power series. -/
private theorem summable_norm_coord_mul_pow_of_sq {β : ℕ → EuclideanCliffordAlgebra n}
    (hβ : Summable fun k => cliffordAbs (β k) ^ 2) :
    ∀ r, 0 ≤ r → r < 1 → Summable fun k => ‖𝔈 (β k)‖ * r ^ k := fun r hr hr1 =>
  summable_norm_coord_mul_pow_of_weight (c := fun _ => (1 : ℝ)) (fun _ => one_pos)
    (by simpa using hβ) hr (hasSum_pow_div_one hr hr1).summable r hr le_rfl

/-- In the Fock space the series `∑ₖ P_k αₖ` is entire. -/
private theorem summable_norm_coord_mul_pow_of_fock {β : ℕ → EuclideanCliffordAlgebra n}
    (hβ : Summable fun k => (k ! : ℝ) * cliffordAbs (β k) ^ 2) :
    ∀ r, 0 ≤ r → Summable fun k => ‖𝔈 (β k)‖ * r ^ k := fun r hr =>
  summable_norm_coord_mul_pow_of_weight (c := fun k => (k ! : ℝ)) (fun k => by positivity) hβ hr
    (hasSum_pow_div_factorial r).summable r hr le_rfl

/-! ## Examples 1–4: the weights -/

/-- **Example 1, the weight** [DDG23b, Example 1, p. 18]: for the Hardy weight `cₖ = 1`,
`bₖ = (k!)²/((k + n − 1)!)²`, `n = 2m + 1`. -/
theorem fueterSceWeight_hardy (m k : ℕ) :
    fueterSceWeight m (fun _ => 1) k = (k ! : ℝ) ^ 2 / ((k + 2 * m) ! : ℝ) ^ 2 := by
  rw [fueterSceWeight, one_mul, add_comm (2 * m) k]

/-- **Example 2, the weight** [DDG23b, Example 2, p. 19]: for the Bergman weight `cₖ = 1/(k + 1)`,
`bₖ = (k!)²/((k + n)! (k + n − 1)!)`, `n = 2m + 1`. -/
theorem fueterSceWeight_bergman (m k : ℕ) :
    fueterSceWeight m (fun k => 1 / ((k : ℝ) + 1)) k =
      (k ! : ℝ) ^ 2 / (((k + 2 * m + 1) ! : ℝ) * ((k + 2 * m) ! : ℝ)) := by
  rw [fueterSceWeight, add_comm (2 * m) k, Nat.factorial_succ]
  push_cast
  field_simp

/-- **Example 3, the weight** [DDG23b, Example 3, p. 19]: for the Dirichlet weight `cₖ = k`,
`bₖ = (k!)²/((k + n − 1)! (k + n − 2)!)`, `n = 2m + 1 ≥ 3`. -/
theorem fueterSceWeight_dirichlet {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    fueterSceWeight m (fun k => (k : ℝ)) k =
      (k ! : ℝ) ^ 2 / (((k + 2 * m) ! : ℝ) * ((k + 2 * m - 1) ! : ℝ)) := by
  have h := Nat.mul_factorial_pred (n := k + 2 * m) (by omega)
  have h0 : ((k + 2 * m : ℕ) : ℝ) ≠ 0 := by positivity
  rw [fueterSceWeight, add_comm (2 * m) k, ← h]
  push_cast at h0 ⊢
  field_simp

/-- **Example 4, the weight** [DDG23b, Example 4, p. 19]: for the Fock weight `cₖ = k!`,
`bₖ = (k!)²/(k + n − 1)!`, `n = 2m + 1`. -/
theorem fueterSceWeight_fock (m k : ℕ) :
    fueterSceWeight m (fun k => (k ! : ℝ)) k = (k ! : ℝ) ^ 2 / ((k + 2 * m) ! : ℝ) := by
  rw [fueterSceWeight, add_comm (2 * m) k]
  have : ((k + 2 * m) ! : ℝ) ≠ 0 := by positivity
  field_simp

/-! ## Examples 1–4: the domains `Ω_b` -/

/-- **Example 1, `Ω_b = B`** [DDG23b, Example 1, p. 18]: `∑ₖ |x|^{2k}/bₖ < ∞` iff `|x| < 1`. -/
theorem summable_div_fueterSceWeight_hardy_iff (m : ℕ) (p : ℝ × EuclideanPoint (2 * m + 1)) :
    Summable (fun k => ckNorm p ^ (2 * k) / fueterSceWeight m (fun _ => 1) k) ↔ ckNorm p < 1 := by
  simp only [fueterSceWeight_hardy]
  refine summable_pow_div_iff (j := 2 * m) (fun k => by positivity) (fun k => ?_) (fun k => ?_) p
  · rw [div_le_one (by positivity)]
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.factorial_le (by omega)) 2
  · rw [inv_div, div_pow]

/-- **Example 2, `Ω_b = B`** [DDG23b, Example 2, p. 19]: `∑ₖ |x|^{2k}/bₖ < ∞` iff `|x| < 1`. -/
theorem summable_div_fueterSceWeight_bergman_iff (m : ℕ) (p : ℝ × EuclideanPoint (2 * m + 1)) :
    Summable (fun k => ckNorm p ^ (2 * k) / fueterSceWeight m (fun k => 1 / ((k : ℝ) + 1)) k) ↔
      ckNorm p < 1 := by
  simp only [fueterSceWeight_bergman]
  refine summable_pow_div_iff (j := 2 * m + 1) (fun k => by positivity) (fun k => ?_)
    (fun k => ?_) p
  · have h1 : (k ! : ℝ) ≤ (k + 2 * m + 1) ! := by exact_mod_cast Nat.factorial_le (by omega)
    have h2 : (k ! : ℝ) ≤ (k + 2 * m) ! := by exact_mod_cast Nat.factorial_le (by omega)
    rw [div_le_one (by positivity), sq]
    exact mul_le_mul h1 h2 (by positivity) (by positivity)
  · have h : ((k + 2 * m) ! : ℝ) ≤ (k + 2 * m + 1) ! := by
      exact_mod_cast Nat.factorial_le (by omega)
    rw [inv_div, div_pow, ← add_assoc]
    exact div_le_div_of_nonneg_right (by rw [sq]; gcongr) (by positivity)

/-- **Example 3, `Ω_b = B`** [DDG23b, Example 3, p. 19]: `∑ₖ |x|^{2k}/bₖ < ∞` iff `|x| < 1`,
`n ≥ 3`. -/
theorem summable_div_fueterSceWeight_dirichlet_iff {m : ℕ} (hm : 1 ≤ m)
    (p : ℝ × EuclideanPoint (2 * m + 1)) :
    Summable (fun k => ckNorm p ^ (2 * k) / fueterSceWeight m (fun k => (k : ℝ)) k) ↔
      ckNorm p < 1 := by
  simp only [fueterSceWeight_dirichlet hm]
  refine summable_pow_div_iff (j := 2 * m) (fun k => by positivity) (fun k => ?_) (fun k => ?_) p
  · have h1 : (k ! : ℝ) ≤ (k + 2 * m) ! := by exact_mod_cast Nat.factorial_le (by omega)
    have h2 : (k ! : ℝ) ≤ (k + 2 * m - 1) ! := by exact_mod_cast Nat.factorial_le (by omega)
    rw [div_le_one (by positivity), sq]
    exact mul_le_mul h1 h2 (by positivity) (by positivity)
  · have h : ((k + 2 * m - 1) ! : ℝ) ≤ (k + 2 * m) ! := by
      exact_mod_cast Nat.factorial_le (by omega)
    rw [inv_div, div_pow]
    exact div_le_div_of_nonneg_right (by rw [sq]; gcongr) (by positivity)

/-- **Example 4, `Ω_b = ℝ^{n+1}`** [DDG23b, Example 4, p. 20]: `∑ₖ |x|^{2k}/bₖ < ∞` for every
`x`. -/
theorem summable_div_fueterSceWeight_fock (m : ℕ) (p : ℝ × EuclideanPoint (2 * m + 1)) :
    Summable fun k => ckNorm p ^ (2 * k) / fueterSceWeight m (fun k => (k ! : ℝ)) k := by
  simp only [fueterSceWeight_fock]
  refine (((hasSum_pow_div_factorial (√2 * ckNorm p)).summable).mul_left
    (((2 * m) ! : ℝ) * 2 ^ (2 * m))).of_nonneg_of_le
    (fun k => div_nonneg (pow_nonneg (ckNorm_nonneg p) _) (by positivity)) fun k => ?_
  have hk : (k ! : ℝ) ≠ 0 := by positivity
  have h := factorial_add_div_le_two_pow (2 * m) k
  have e : ckNorm p ^ (2 * k) / ((k ! : ℝ) ^ 2 / ((k + 2 * m) ! : ℝ)) =
      ((k + 2 * m) ! / k ! : ℝ) * (ckNorm p ^ (2 * k) / k !) := by
    field_simp
  rw [e, mul_pow, pow_mul (√2), Real.sq_sqrt zero_le_two, mul_div_assoc, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right (h.trans_eq ?_)
    (div_nonneg (pow_nonneg (ckNorm_nonneg p) _) (by positivity))
  rw [pow_add]
  ring

/-! ## Examples 1–4: the norm identity and the series -/

/-- **The derivatives on the axis of a slice series**: `f⁽ᵏ⁾(0)` for `f(x) = ∑ⱼ xʲ βⱼ`, the `k`-th
derivative at `0` of `t ↦ f(t)` on the real axis. -/
def sliceSeriesAxisDeriv (β : ℕ → EuclideanCliffordAlgebra n) (k : ℕ) :
    EuclideanCliffordAlgebra n :=
  (𝔈).symm (iteratedDeriv k
    (fun t => 𝔈 (sliceSeries 0 β (ckParavector ((t, 0) : ℝ × EuclideanPoint n)))) 0)

/-- On the unit ball a power series with weighted square summable coefficients converges, when
`∑ₖ r^{2k}/cₖ < ∞` for `r < 1`. -/
private theorem summable_norm_coord_mul_pow_of_ball {c : ℕ → ℝ} (hc : ∀ k, 0 < c k)
    {β : ℕ → EuclideanCliffordAlgebra n} (hβ : Summable fun k => c k * cliffordAbs (β k) ^ 2)
    (hrc : ∀ r, 0 ≤ r → r < 1 → Summable fun k => r ^ (2 * k) / c k) :
    ∀ r, 0 ≤ r → r < 1 → Summable fun k => ‖𝔈 (β k)‖ * r ^ k := fun r hr hr1 =>
  summable_norm_coord_mul_pow_of_weight hc hβ hr (hrc r hr hr1) r hr le_rfl

private theorem summable_norm_coord_mul_pow_of_bergman {β : ℕ → EuclideanCliffordAlgebra n}
    (hβ : Summable fun k : ℕ => 1 / ((k : ℝ) + 1) * cliffordAbs (β k) ^ 2) :
    ∀ r, 0 ≤ r → r < 1 → Summable fun k => ‖𝔈 (β k)‖ * r ^ k :=
  summable_norm_coord_mul_pow_of_ball (fun k => by positivity) hβ fun r hr hr1 =>
    (summable_add_pow_mul_geometric (sq_nonneg r) (by nlinarith) 1 1).congr fun k => by
      rw [pow_one, Nat.cast_one, div_div_eq_mul_div, div_one, pow_mul, mul_comm]

/-- A sequence with `∑ₖ k |βₖ|² < ∞` is square summable. -/
private theorem summable_sq_of_dirichlet {β : ℕ → EuclideanCliffordAlgebra n}
    (hβ : Summable fun k : ℕ => (k : ℝ) * cliffordAbs (β k) ^ 2) :
    Summable fun k => cliffordAbs (β k) ^ 2 :=
  (summable_nat_add_iff 1).1 (((summable_nat_add_iff 1).2 hβ).of_nonneg_of_le
    (fun _ => sq_nonneg _) fun k => by
      push_cast
      exact le_mul_of_one_le_left (sq_nonneg _) (by linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]))

/-- **Example 1, the norm** [DDG23b, Example 1, p. 18]: for `f = ∑ₖ xᵏ βₖ` in the slice Hardy
space, `‖Δ^{(n−1)/2} f‖² = γₙ² (‖f‖² − ∑_{k ≤ n−2} |f⁽ᵏ⁾(0)|²/(k!)²)`. -/
theorem appellNorm_fueterSceCoeff_sq_hardy (m : ℕ) {β : ℕ → EuclideanCliffordAlgebra (2 * m + 1)}
    (hβ : Summable fun k => cliffordAbs (β k) ^ 2) :
    appellNorm (fueterSceWeight m (fun _ => 1)) (fueterSceCoeff m β) ^ 2 =
      fueterSceConst m ^ 2 * (appellNorm (fun _ => 1) β ^ 2 -
        ∑ k ∈ range (2 * m), cliffordAbs (sliceSeriesAxisDeriv β k) ^ 2 / (k ! : ℝ) ^ 2) := by
  rw [appellNorm_fueterSceCoeff_sq m (c := fun _ => 1) (fun _ => zero_le_one) (by simpa using hβ)
    one_pos (summable_norm_coord_mul_pow_of_sq hβ)]
  simp only [one_mul]
  rfl

/-- **Example 2, the norm** [DDG23b, Example 2, p. 19]: for `f = ∑ₖ xᵏ βₖ` in the slice Bergman
space, `‖Δ^{(n−1)/2} f‖² = γₙ² (‖f‖² − ∑_{k ≤ n−2} |f⁽ᵏ⁾(0)|²/((k + 1)! k!))`. -/
theorem appellNorm_fueterSceCoeff_sq_bergman (m : ℕ)
    {β : ℕ → EuclideanCliffordAlgebra (2 * m + 1)}
    (hβ : Summable fun k : ℕ => 1 / ((k : ℝ) + 1) * cliffordAbs (β k) ^ 2) :
    appellNorm (fueterSceWeight m (fun k => 1 / ((k : ℝ) + 1))) (fueterSceCoeff m β) ^ 2 =
      fueterSceConst m ^ 2 * (appellNorm (fun k => 1 / ((k : ℝ) + 1)) β ^ 2 -
        ∑ k ∈ range (2 * m),
          cliffordAbs (sliceSeriesAxisDeriv β k) ^ 2 / (((k + 1) ! : ℝ) * (k ! : ℝ))) := by
  rw [appellNorm_fueterSceCoeff_sq m (fun k => by positivity) hβ one_pos
    (summable_norm_coord_mul_pow_of_bergman hβ)]
  congr 2
  refine sum_congr rfl fun k _ => ?_
  rw [sliceSeriesAxisDeriv, Nat.factorial_succ]
  push_cast
  field_simp

/-- **Example 3, the norm** [DDG23b, Example 3, p. 19]: for `f = ∑ₖ xᵏ βₖ` in the slice Dirichlet
space, `‖Δ^{(n−1)/2} f‖² = γₙ² (‖f‖² − ∑_{1 ≤ k ≤ n−2} |f⁽ᵏ⁾(0)|²/(k! (k − 1)!))`. -/
theorem appellNorm_fueterSceCoeff_sq_dirichlet (m : ℕ)
    {β : ℕ → EuclideanCliffordAlgebra (2 * m + 1)}
    (hβ : Summable fun k : ℕ => (k : ℝ) * cliffordAbs (β k) ^ 2) :
    appellNorm (fueterSceWeight m (fun k => (k : ℝ))) (fueterSceCoeff m β) ^ 2 =
      fueterSceConst m ^ 2 * (appellNorm (fun k => (k : ℝ)) β ^ 2 -
        ∑ k ∈ Ico 1 (2 * m),
          cliffordAbs (sliceSeriesAxisDeriv β k) ^ 2 / ((k ! : ℝ) * ((k - 1) ! : ℝ))) := by
  rw [appellNorm_fueterSceCoeff_sq m (fun k => k.cast_nonneg) hβ one_pos
    (summable_norm_coord_mul_pow_of_sq (summable_sq_of_dirichlet hβ))]
  congr 2
  rcases Nat.eq_zero_or_pos (2 * m) with h | h
  · simp [h]
  rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot h, Nat.cast_zero, zero_mul, zero_div, zero_add]
  refine sum_congr rfl fun k hk => ?_
  have hk1 : 1 ≤ k := (mem_Ico.1 hk).1
  have hf := Nat.mul_factorial_pred (n := k) (by omega)
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  rw [sliceSeriesAxisDeriv, ← hf]
  push_cast
  field_simp

/-- **Example 4, the norm** [DDG23b, Example 4, p. 20]: for `f = ∑ₖ xᵏ βₖ` in the slice Fock
space, `‖Δ^{(n−1)/2} f‖² = γₙ² (‖f‖² − ∑_{k ≤ n−2} |f⁽ᵏ⁾(0)|²/k!)`. -/
theorem appellNorm_fueterSceCoeff_sq_fock (m : ℕ) {β : ℕ → EuclideanCliffordAlgebra (2 * m + 1)}
    (hβ : Summable fun k => (k ! : ℝ) * cliffordAbs (β k) ^ 2) :
    appellNorm (fueterSceWeight m (fun k => (k ! : ℝ))) (fueterSceCoeff m β) ^ 2 =
      fueterSceConst m ^ 2 * (appellNorm (fun k => (k ! : ℝ)) β ^ 2 -
        ∑ k ∈ range (2 * m), cliffordAbs (sliceSeriesAxisDeriv β k) ^ 2 / (k ! : ℝ)) := by
  rw [appellNorm_fueterSceCoeff_sq m (fun k => k.factorial.cast_nonneg) hβ one_pos
    fun r hr _ => summable_norm_coord_mul_pow_of_fock hβ r hr]
  congr 2
  refine sum_congr rfl fun k _ => ?_
  have : (k ! : ℝ) ≠ 0 := by positivity
  rw [sliceSeriesAxisDeriv]
  field_simp

/-- **Example 1, the series** [DDG23b, Example 1 and Theorem 4.3, p. 18]: on the unit ball,
`Δ^{(n−1)/2} ∑ₖ xᵏ βₖ = ∑ₖ P_k(x) β'ₖ` with `β'` of (4.6), for `∑ₖ |βₖ|² < ∞`. -/
theorem smoothCKLaplacian_iterate_sliceSeries_hardy (m : ℕ)
    {β : ℕ → EuclideanCliffordAlgebra (2 * m + 1)} (hβ : Summable fun k => cliffordAbs (β k) ^ 2)
    {p : ℝ × EuclideanPoint (2 * m + 1)} (hp : ckNorm p < 1) :
    smoothCKLaplacian^[m] (fun q => sliceSeries 0 β (ckParavector q)) p =
      generalizedCKSeries 0 (fueterSceCoeff m β) p :=
  smoothCKLaplacian_iterate_sliceSeries_eq_fueterSceCoeff m (summable_norm_coord_mul_pow_of_sq hβ)
    hp

/-- **Example 2, the series** [DDG23b, Example 2 and Theorem 4.3, p. 19]: on the unit ball,
`Δ^{(n−1)/2} ∑ₖ xᵏ βₖ = ∑ₖ P_k(x) β'ₖ` with `β'` of (4.6), for `∑ₖ |βₖ|²/(k + 1) < ∞`. -/
theorem smoothCKLaplacian_iterate_sliceSeries_bergman (m : ℕ)
    {β : ℕ → EuclideanCliffordAlgebra (2 * m + 1)}
    (hβ : Summable fun k : ℕ => 1 / ((k : ℝ) + 1) * cliffordAbs (β k) ^ 2)
    {p : ℝ × EuclideanPoint (2 * m + 1)} (hp : ckNorm p < 1) :
    smoothCKLaplacian^[m] (fun q => sliceSeries 0 β (ckParavector q)) p =
      generalizedCKSeries 0 (fueterSceCoeff m β) p :=
  smoothCKLaplacian_iterate_sliceSeries_eq_fueterSceCoeff m
    (summable_norm_coord_mul_pow_of_bergman hβ) hp

/-- **Example 3, the series** [DDG23b, Example 3 and Theorem 4.3, p. 19]: on the unit ball,
`Δ^{(n−1)/2} ∑ₖ xᵏ βₖ = ∑ₖ P_k(x) β'ₖ` with `β'` of (4.6), for `∑ₖ k |βₖ|² < ∞`. -/
theorem smoothCKLaplacian_iterate_sliceSeries_dirichlet (m : ℕ)
    {β : ℕ → EuclideanCliffordAlgebra (2 * m + 1)}
    (hβ : Summable fun k : ℕ => (k : ℝ) * cliffordAbs (β k) ^ 2)
    {p : ℝ × EuclideanPoint (2 * m + 1)} (hp : ckNorm p < 1) :
    smoothCKLaplacian^[m] (fun q => sliceSeries 0 β (ckParavector q)) p =
      generalizedCKSeries 0 (fueterSceCoeff m β) p :=
  smoothCKLaplacian_iterate_sliceSeries_hardy m (summable_sq_of_dirichlet hβ) hp

/-- **Example 4, the series** [DDG23b, Example 4 and Theorem 4.3, p. 20]: on `ℝ^{n+1}`,
`Δ^{(n−1)/2} ∑ₖ xᵏ βₖ = ∑ₖ P_k(x) β'ₖ` with `β'` of (4.6), for `∑ₖ k! |βₖ|² < ∞`. -/
theorem smoothCKLaplacian_iterate_sliceSeries_fock (m : ℕ)
    {β : ℕ → EuclideanCliffordAlgebra (2 * m + 1)}
    (hβ : Summable fun k => (k ! : ℝ) * cliffordAbs (β k) ^ 2)
    (p : ℝ × EuclideanPoint (2 * m + 1)) :
    smoothCKLaplacian^[m] (fun q => sliceSeries 0 β (ckParavector q)) p =
      generalizedCKSeries 0 (fueterSceCoeff m β) p :=
  smoothCKLaplacian_iterate_sliceSeries_eq_fueterSceCoeff m (R := ckNorm p + 1)
    (fun r hr _ => summable_norm_coord_mul_pow_of_fock hβ r hr) (lt_add_one _)

/-! ## Coefficients of Clifford–Appell series -/

/-- `∑ₖ P_k(0) cₖ = c₀`. -/
private theorem generalizedCKSeries_origin (c : ℕ → EuclideanCliffordAlgebra n) :
    generalizedCKSeries 0 c ((0 : ℝ), (0 : EuclideanPoint n)) = c 0 := by
  rw [generalizedCKSeries_axis, tsum_eq_single 0 fun k hk => by rw [sub_zero, zero_pow hk,
    zero_smul], pow_zero, one_smul, LinearEquiv.symm_apply_apply]

private theorem generalizedCKSeries_zero_coeff (p : ℝ × EuclideanPoint n) :
    generalizedCKSeries 0 (fun _ => (0 : EuclideanCliffordAlgebra n)) p = 0 := by
  simp [generalizedCKSeries, generalizedCKTerm_zero]

/-- **The coefficients of a Clifford–Appell series are unique**: two series `∑ₖ P_k cₖ`,
`∑ₖ P_k dₖ` converging below the radius `R > 0` that agree on the axis have `c = d`. -/
theorem eq_of_generalizedCKSeries_axis_eq {R : ℝ} (hR : 0 < R)
    {c d : ℕ → EuclideanCliffordAlgebra n}
    (hc : ∀ r, 0 ≤ r → r < R → Summable fun k => ‖𝔈 (c k)‖ * r ^ k)
    (hd : ∀ r, 0 ≤ r → r < R → Summable fun k => ‖𝔈 (d k)‖ * r ^ k)
    (h : ∀ t, |t| < R → generalizedCKSeries 0 c (t, 0) = generalizedCKSeries 0 d (t, 0)) :
    c = d := by
  have hg : ∀ (e : ℕ → EuclideanCliffordAlgebra n) (t : ℝ),
      𝔈 (generalizedCKSeries 0 e (t, 0)) = ∑' k, t ^ k • 𝔈 (e k) := fun e t => by
    simp only [generalizedCKSeries_axis, sub_zero, LinearEquiv.apply_symm_apply]
  funext k
  rw [← iteratedDeriv_powSeries_zero hR hc (g := fun t => 𝔈 (generalizedCKSeries 0 c (t, 0)))
    (fun t _ => hg c t) k, ← iteratedDeriv_powSeries_zero hR hd
    (g := fun t => 𝔈 (generalizedCKSeries 0 c (t, 0))) (fun t ht => by
      rw [h t ht]
      exact hg d t) k]

/-- The shifted coefficients `(0, c₀, c₁, …)` converge below the same radius. -/
private theorem summable_shift {R : ℝ} {c : ℕ → EuclideanCliffordAlgebra n}
    (hc : ∀ r, 0 ≤ r → r < R → Summable fun k => ‖𝔈 (c k)‖ * r ^ k) :
    ∀ r, 0 ≤ r → r < R →
      Summable fun k => ‖𝔈 (if k = 0 then 0 else c (k - 1))‖ * r ^ k := fun r hr hrR =>
  (summable_nat_add_iff 1).1 (((hc r hr hrR).mul_left r).congr fun k => by
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Nat.add_sub_cancel,
      pow_succ]
    ring)

private theorem summable_shift_entire {c : ℕ → EuclideanCliffordAlgebra n}
    (hc : ∀ r, 0 ≤ r → Summable fun k => ‖𝔈 (c k)‖ * r ^ k) :
    ∀ r, 0 ≤ r → Summable fun k => ‖𝔈 (if k = 0 then 0 else c (k - 1))‖ * r ^ k := fun r hr =>
  summable_shift (R := r + 1) (fun s hs _ => hc s hs) r hr (lt_add_one r)

/-- The coefficients `(cₖ₊₁)` converge below the same radius. -/
private theorem summable_succ {R : ℝ} {c : ℕ → EuclideanCliffordAlgebra n}
    (hc : ∀ r, 0 ≤ r → r < R → Summable fun k => ‖𝔈 (c k)‖ * r ^ k) :
    ∀ r, 0 ≤ r → r < R → Summable fun k => ‖𝔈 (c (k + 1))‖ * r ^ k := fun r hr hrR => by
  rcases hr.eq_or_lt with rfl | hr0
  · exact summable_of_ne_finset_zero (s := {0}) fun k hk => by
      rw [Finset.mem_singleton] at hk
      rw [zero_pow hk, mul_zero]
  · refine (((summable_nat_add_iff 1).2 (hc r hr hrR)).mul_left r⁻¹).congr fun k => ?_
    rw [pow_succ]
    field_simp

/-- The coefficients `((k + 1) cₖ₊₁)` of the derivative of an entire series are entire. -/
private theorem summable_succ_smul_succ {c : ℕ → EuclideanCliffordAlgebra n}
    (hc : ∀ r, 0 ≤ r → Summable fun k => ‖𝔈 (c k)‖ * r ^ k) :
    ∀ r, 0 ≤ r → Summable fun k : ℕ => ‖𝔈 (((k : ℝ) + 1) • c (k + 1))‖ * r ^ k := fun r hr =>
  (summable_descFactorial_shift (R := r + 1) (fun s hs _ => hc s hs) 1 r hr
    (lt_add_one r)).congr fun k => by
      rw [add_comm 1 k, Nat.factorial_succ]
      push_cast
      have : (k ! : ℝ) ≠ 0 := by positivity
      field_simp

/-- `∑ₖ P_k(x) cₖ − ∑ₖ P_k(x) dₖ = ∑ₖ P_k(x) (cₖ − dₖ)` where both converge absolutely. -/
private theorem generalizedCKSeries_sub (hn : n ≠ 0) {c d : ℕ → EuclideanCliffordAlgebra n}
    {p : ℝ × EuclideanPoint n} (hc : Summable fun k => ‖𝔈 (c k)‖ * ckNorm p ^ k)
    (hd : Summable fun k => ‖𝔈 (d k)‖ * ckNorm p ^ k) :
    generalizedCKSeries 0 c p - generalizedCKSeries 0 d p = generalizedCKSeries 0 (c - d) p := by
  have hcd : Summable fun k => ‖𝔈 ((c - d) k)‖ * ckNorm p ^ k :=
    (hc.add hd).of_nonneg_of_le
      (fun _ => mul_nonneg (norm_nonneg _) (pow_nonneg (ckNorm_nonneg p) _)) fun k => by
      rw [Pi.sub_apply, map_sub, ← add_mul]
      exact mul_le_mul_of_nonneg_right (norm_sub_le _ _) (pow_nonneg (ckNorm_nonneg p) k)
  apply (𝔈).injective
  rw [map_sub]
  refine ((hasSum_generalizedCKSeries_zero hn hc).sub
    (hasSum_generalizedCKSeries_zero hn hd)).unique ?_
  convert hasSum_generalizedCKSeries_zero hn hcd using 2 with k
  rw [Pi.sub_apply, mul_sub, map_sub]

/-- Reindexing `⟨α, (0, β₀, β₁, …)⟩ = ∑ₖ b_{k+1} ᾱ_{k+1} βₖ`. -/
private theorem appellInner_shift (b : ℕ → ℝ) (α β : ℕ → EuclideanCliffordAlgebra n) :
    appellInner b α (fun k => if k = 0 then 0 else β (k - 1)) =
      (𝔈).symm (∑' k, 𝔈 (b (k + 1) • (cliffordConj (α (k + 1)) * β k))) := by
  rw [appellInner, ← Nat.succ_injective.tsum_eq (f := fun k => 𝔈 (b k • (cliffordConj (α k) *
    (if k = 0 then 0 else β (k - 1))))) fun k hk => ?_]
  · simp
  · cases k with
    | zero => simp at hk
    | succ j => exact ⟨j, rfl⟩

/-! ## §5: the Clifford–Appell–Fock space -/

/-- **Remark 5.1** [DDG23b, Remark 5.1, p. 21]: `(k!)²/(k + n − 1)! ≤ k!`, `n ≥ 1`. -/
theorem factorial_sq_div_factorial_add_le (hn : n ≠ 0) (k : ℕ) :
    (k ! : ℝ) ^ 2 / ((k + n - 1) ! : ℝ) ≤ k ! := by
  have h : (k ! : ℝ) ≤ (k + n - 1) ! := by exact_mod_cast Nat.factorial_le (by omega)
  rw [div_le_iff₀ (by positivity), sq]
  exact mul_le_mul_of_nonneg_left h (by positivity)

/-- **Remark 5.1** [DDG23b, Remark 5.1, p. 21]: the Clifford–Appell–Fock space `F(ℝ^{n+1})` lies in
the space `SB(Ω_b)` of (4.10): `∑ₖ k! |αₖ|² < ∞` gives `∑ₖ (k!)²/(k + n − 1)! |αₖ|² < ∞`. -/
theorem summable_factorial_sq_div_mul_of_fock (hn : n ≠ 0) {α : ℕ → EuclideanCliffordAlgebra n}
    (hα : Summable fun k => (k ! : ℝ) * cliffordAbs (α k) ^ 2) :
    Summable fun k => (k ! : ℝ) ^ 2 / ((k + n - 1) ! : ℝ) * cliffordAbs (α k) ^ 2 :=
  hα.of_nonneg_of_le (fun k => by positivity) fun k =>
    mul_le_mul_of_nonneg_right (factorial_sq_div_factorial_add_le hn k) (sq_nonneg _)

/-- `Ω_b = ℝ^{n+1}` for the Fock weight `bₖ = k!`: `∑ₖ |x|^{2k}/k! = e^{|x|²}`. -/
theorem summable_pow_div_factorial_ckNorm (p : ℝ × EuclideanPoint n) :
    Summable fun k => ckNorm p ^ (2 * k) / (k ! : ℝ) :=
  (hasSum_pow_div_factorial _).summable

/-- **Theorem 5.3, the bound** [DDG23b, Theorem 5.3, p. 22], sharpened: for `f = ∑ₖ P_k αₖ` in
`F(ℝ^{n+1})`, `|f(x)| ≤ e^{|x|²/2} ‖f‖_F`, `n ≥ 1`. -/
theorem cliffordAbs_generalizedCKSeries_le_exp_mul_appellNorm (hn : n ≠ 0)
    {α : ℕ → EuclideanCliffordAlgebra n} (hα : Summable fun k => (k ! : ℝ) * cliffordAbs (α k) ^ 2)
    (p : ℝ × EuclideanPoint n) :
    cliffordAbs (generalizedCKSeries 0 α p) ≤
      Real.exp (ckNorm p ^ 2 / 2) * appellNorm (fun k => (k ! : ℝ)) α := by
  have h := cliffordAbs_generalizedCKSeries_le_appellNorm hn (b := fun k => (k ! : ℝ))
    (fun k => by positivity) hα (summable_pow_div_factorial_ckNorm p)
  have he : Real.exp (ckNorm p ^ 2) = Real.exp (ckNorm p ^ 2 / 2) ^ 2 := by
    rw [sq (Real.exp _), ← Real.exp_add, add_halves]
  rwa [(hasSum_pow_div_factorial (ckNorm p)).tsum_eq, he, Real.sqrt_sq (Real.exp_pos _).le] at h

/-- **Theorem 5.3, the bound** [DDG23b, Theorem 5.3, p. 22], as printed: for `f = ∑ₖ P_k αₖ` in
`F(ℝ^{n+1})`, `|f(x)| ≤ 2^{n/2} e^{|x|²/2} ‖f‖_F`, `n ≥ 1`. -/
theorem cliffordAbs_generalizedCKSeries_le_sqrt_two_pow_exp_mul_appellNorm (hn : n ≠ 0)
    {α : ℕ → EuclideanCliffordAlgebra n} (hα : Summable fun k => (k ! : ℝ) * cliffordAbs (α k) ^ 2)
    (p : ℝ × EuclideanPoint n) :
    cliffordAbs (generalizedCKSeries 0 α p) ≤
      √(2 ^ n) * Real.exp (ckNorm p ^ 2 / 2) * appellNorm (fun k => (k ! : ℝ)) α := by
  refine (cliffordAbs_generalizedCKSeries_le_exp_mul_appellNorm hn hα p).trans ?_
  rw [mul_assoc]
  refine le_mul_of_one_le_left (mul_nonneg (Real.exp_pos _).le (appellNorm_nonneg _ α)) ?_
  rw [Real.one_le_sqrt]
  exact one_le_pow₀ one_le_two

/-- **Theorem 5.3, the kernel** [DDG23b, Theorem 5.3, (5.2), p. 22]:
`K_F(x, y) = ∑ₖ P_k(x) P̄_k(y)/k!` converges absolutely on `ℝ^{n+1} × ℝ^{n+1}`, `n ≥ 1`. -/
theorem summable_appellKernel_fock (hn : n ≠ 0) (x y : ℝ × EuclideanPoint n) :
    Summable fun k => 𝔈 (ckRealize n (ckAppellPolynomial n k) x *
      appellKernelCoeff (fun k => (k ! : ℝ)) y k) :=
  summable_appellKernel hn (fun k => by positivity) (summable_pow_div_factorial_ckNorm x)
    (summable_pow_div_factorial_ckNorm y)

/-- **Theorem 5.3, `K_y ∈ F(ℝ^{n+1})`** [DDG23b, Theorem 5.3, p. 22]. -/
theorem summable_appellKernelCoeff_fock (hn : n ≠ 0) (y : ℝ × EuclideanPoint n) :
    Summable fun k => (k ! : ℝ) * cliffordAbs (appellKernelCoeff (fun k => (k ! : ℝ)) y k) ^ 2 :=
  summable_appellKernelCoeff hn (b := fun k => (k ! : ℝ)) (fun k => by positivity)
    (summable_pow_div_factorial_ckNorm y)

/-- **Theorem 5.3, the reproducing property** [DDG23b, Theorem 5.3, p. 22]: `⟨K_y, f⟩_F = f(y)`
for `f = ∑ₖ P_k αₖ ∈ F(ℝ^{n+1})`, `n ≥ 1`. -/
theorem appellInner_appellKernelCoeff_fock (hn : n ≠ 0) {α : ℕ → EuclideanCliffordAlgebra n}
    (hα : Summable fun k => (k ! : ℝ) * cliffordAbs (α k) ^ 2) (y : ℝ × EuclideanPoint n) :
    appellInner (fun k => (k ! : ℝ)) (appellKernelCoeff (fun k => (k ! : ℝ)) y) α =
      generalizedCKSeries 0 α y :=
  appellInner_appellKernelCoeff hn (fun k => by positivity) hα
    (summable_pow_div_factorial_ckNorm y)

/-- **Remark 5.4** [DDG23b, Remark 5.4, p. 22]: on the axis
`K_F((x₀, 0), (y₀, 0)) = e^{x₀ y₀}`. -/
theorem generalizedCKSeries_appellKernelCoeff_fock_axis (x₀ y₀ : ℝ) :
    generalizedCKSeries 0
      (appellKernelCoeff (fun k => (k ! : ℝ)) ((y₀, 0) : ℝ × EuclideanPoint n)) (x₀, 0) =
        Real.exp (x₀ * y₀) • 1 := by
  apply (𝔈).injective
  rw [generalizedCKSeries_axis, LinearEquiv.apply_symm_apply, map_smul,
    ← ((hasSum_expCoeff_real (x₀ * y₀)).smul_const (𝔈 1)).tsum_eq]
  refine tsum_congr fun k => ?_
  rw [appellKernelCoeff, ckRealize_ckAppellPolynomial_axis, LinearMap.map_smul, cliffordConj_one,
    smul_smul, map_smul, smul_smul, sub_zero, expCoeff, mul_pow]
  congr 1
  ring

/-- **The creation operator** [DDG23b, Definition 5.6, (5.4), p. 22]: `M_{P₁}(f) = P₁ ⊙ f`, with
`P₁(x) = ((n + 1) x + (n − 1) x̄)/(2n)` (`ckRealize_ckAppellPolynomial_one`). -/
def creationOp (f : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n) :
    ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n :=
  gckProduct (ckRealize n (ckAppellPolynomial n 1)) f

/-- **The annihilation operator** [DDG23b, Definition 5.7, (5.6), p. 22]: `∂̄/2`. -/
def annihilationOp (f : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n) :
    ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n :=
  fun p => (1 / 2 : ℝ) • smoothCKConjugateDirac f p

/-- **`M_{P₁}` shifts the coefficients** [DDG23b, (5.5), p. 22]: `M_{P₁} ∑ₖ P_k βₖ = ∑ₖ P_{k+1} βₖ`
on `|x₀| + |x| < R`, where `∑ₖ |βₖ| rᵏ` converges for `r < R` (so that the generalized CK extension
of the axis function `t ∑ₖ tᵏ βₖ` is given by its series there), `n ≥ 1`. -/
theorem creationOp_generalizedCKSeries (hn : n ≠ 0) {R : ℝ} {β : ℕ → EuclideanCliffordAlgebra n}
    (hβ : ∀ r, 0 ≤ r → r < R → Summable fun k => ‖𝔈 (β k)‖ * r ^ k)
    {p : ℝ × EuclideanPoint n} (hp : |p.1| + euclideanNorm p.2 < R) :
    creationOp (generalizedCKSeries 0 β) p =
      generalizedCKSeries 0 (fun k => if k = 0 then 0 else β (k - 1)) p := by
  rw [creationOp, gckProduct]
  refine generalizedCKAnalytic_eq_generalizedCKSeries hn (summable_shift hβ) (fun t _ => ?_) hp
  rw [ckRealize_ckAppellPolynomial_axis, pow_one, generalizedCKSeries_axis, smul_mul_assoc,
    one_mul, map_smul, LinearEquiv.apply_symm_apply, ← tsum_const_smul'',
    ← Nat.succ_injective.tsum_eq (f := fun k => t ^ k • 𝔈 (if k = 0 then 0 else β (k - 1)))
      fun k hk => ?_]
  · refine tsum_congr fun k => ?_
    simp only [Nat.succ_eq_add_one, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false,
      Nat.add_sub_cancel, sub_zero, smul_smul, pow_succ]
    ring_nf
  · cases k with
    | zero => simp at hk
    | succ j => exact ⟨j, rfl⟩

/-- **(5.5) on `ℝ^{n+1}`** for an entire series. -/
theorem creationOp_generalizedCKSeries_of_entire (hn : n ≠ 0)
    {β : ℕ → EuclideanCliffordAlgebra n} (hβ : ∀ r, 0 ≤ r → Summable fun k => ‖𝔈 (β k)‖ * r ^ k) :
    creationOp (generalizedCKSeries 0 β) =
      generalizedCKSeries 0 (fun k => if k = 0 then 0 else β (k - 1)) :=
  funext fun p => creationOp_generalizedCKSeries hn (R := |p.1| + euclideanNorm p.2 + 1)
    (fun r hr _ => hβ r hr) (lt_add_one _)

/-- **`M_{P₁}` on `F(ℝ^{n+1})`** [DDG23b, Definition 5.6, (5.5), p. 22]: for `g = ∑ₖ P_k βₖ` with
`∑ₖ k! |βₖ|² < ∞`, `M_{P₁} g = ∑ₖ P_{k+1} βₖ` on `ℝ^{n+1}`, `n ≥ 1`. -/
theorem creationOp_generalizedCKSeries_fock (hn : n ≠ 0) {β : ℕ → EuclideanCliffordAlgebra n}
    (hβ : Summable fun k => (k ! : ℝ) * cliffordAbs (β k) ^ 2) :
    creationOp (generalizedCKSeries 0 β) =
      generalizedCKSeries 0 (fun k => if k = 0 then 0 else β (k - 1)) :=
  creationOp_generalizedCKSeries_of_entire hn (summable_norm_coord_mul_pow_of_fock hβ)

/-- **`∂̄/2` lowers the degree** for an entire series:
`∂̄/2 ∑ₖ P_k αₖ = ∑ₖ P_k (k + 1) αₖ₊₁` on `ℝ^{n+1}`, `n ≥ 1`. -/
theorem annihilationOp_generalizedCKSeries_of_entire (hn : n ≠ 0)
    {α : ℕ → EuclideanCliffordAlgebra n} (hα : ∀ r, 0 ≤ r → Summable fun k => ‖𝔈 (α k)‖ * r ^ k) :
    annihilationOp (generalizedCKSeries 0 α) =
      generalizedCKSeries 0 (fun k => ((k : ℝ) + 1) • α (k + 1)) := by
  funext p
  rw [annihilationOp, smoothCKConjugateDirac_generalizedCKSeries hn hα p,
    ← generalizedCKSeries_smul]
  congr 1
  funext k
  rw [smul_smul]
  congr 1
  ring

/-- **`∂̄/2` on `F(ℝ^{n+1})`** [DDG23b, Definition 5.7 and proof of Proposition 5.8, p. 23]: for
`f = ∑ₖ P_k αₖ` with `∑ₖ k! |αₖ|² < ∞`, `∂̄f/2 = ∑ₖ P_k (k + 1) αₖ₊₁` on `ℝ^{n+1}`, `n ≥ 1`. -/
theorem annihilationOp_generalizedCKSeries_fock (hn : n ≠ 0)
    {α : ℕ → EuclideanCliffordAlgebra n}
    (hα : Summable fun k => (k ! : ℝ) * cliffordAbs (α k) ^ 2) :
    annihilationOp (generalizedCKSeries 0 α) =
      generalizedCKSeries 0 (fun k => ((k : ℝ) + 1) • α (k + 1)) :=
  annihilationOp_generalizedCKSeries_of_entire hn (summable_norm_coord_mul_pow_of_fock hα)

/-- The coefficients `1/√((k + 1)(k + 1)!)` of the function `g` of [DDG23b, p. 23]. -/
def fockDomainCoeff (n k : ℕ) : EuclideanCliffordAlgebra n :=
  (1 / √(((k : ℝ) + 1) * ((k + 1) ! : ℝ))) • 1

private theorem cliffordAbs_fockDomainCoeff_sq (k : ℕ) :
    cliffordAbs (fockDomainCoeff n k) ^ 2 = 1 / (((k : ℝ) + 1) * ((k + 1) ! : ℝ)) := by
  rw [fockDomainCoeff, cliffordAbs_smul_one_sq, div_pow, Real.sq_sqrt (by positivity), one_pow]

/-- **`g = ∑ₖ P_k/√((k + 1)(k + 1)!)` lies in `F(ℝ^{n+1})`** [DDG23b, p. 23]:
`∑ₖ k!/((k + 1)(k + 1)!) = ∑ₖ 1/(k + 1)² < ∞`. -/
theorem summable_fockDomainCoeff :
    Summable fun k => (k ! : ℝ) * cliffordAbs (fockDomainCoeff n k) ^ 2 := by
  refine ((summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)).congr
    fun k => ?_
  rw [cliffordAbs_fockDomainCoeff_sq, Nat.factorial_succ]
  push_cast
  have : (k ! : ℝ) ≠ 0 := by positivity
  field_simp

/-- **`M_{P₁} g ∉ F(ℝ^{n+1})`** [DDG23b, p. 23]: `D(M_{P₁})` is a proper subset of `F(ℝ^{n+1})`;
`M_{P₁} g = ∑ₖ P_k/√(k k!)` is no Clifford–Appell series with `∑ₖ k! |δₖ|² < ∞`, `n ≥ 1`. -/
theorem not_exists_creationOp_fockDomainCoeff (hn : n ≠ 0) :
    ¬ ∃ δ : ℕ → EuclideanCliffordAlgebra n,
      Summable (fun k => (k ! : ℝ) * cliffordAbs (δ k) ^ 2) ∧
        creationOp (generalizedCKSeries 0 (fockDomainCoeff n)) = generalizedCKSeries 0 δ := by
  rintro ⟨δ, hδ, h⟩
  have hg := summable_norm_coord_mul_pow_of_fock (summable_fockDomainCoeff (n := n))
  rw [creationOp_generalizedCKSeries_fock hn summable_fockDomainCoeff] at h
  have he := eq_of_generalizedCKSeries_axis_eq one_pos
    (fun r hr _ => summable_shift_entire hg r hr)
    (fun r hr _ => summable_norm_coord_mul_pow_of_fock hδ r hr) fun t _ => congrFun h (t, 0)
  subst he
  refine Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).1
    (((summable_nat_add_iff 1).2 hδ).congr fun k => ?_))
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Nat.add_sub_cancel,
    cliffordAbs_fockDomainCoeff_sq]
  push_cast
  have : (k ! : ℝ) ≠ 0 := by positivity
  rw [Nat.factorial_succ]
  push_cast
  field_simp

/-- **`∂̄g/2 ∉ F(ℝ^{n+1})`** [DDG23b, p. 23]: `D(∂̄/2)` is a proper subset of `F(ℝ^{n+1})`;
`∂̄g/2 = ∑ₖ P_k (k + 1)/√((k + 2)(k + 2)!)` is no Clifford–Appell series with
`∑ₖ k! |δₖ|² < ∞`, `n ≥ 1`. -/
theorem not_exists_annihilationOp_fockDomainCoeff (hn : n ≠ 0) :
    ¬ ∃ δ : ℕ → EuclideanCliffordAlgebra n,
      Summable (fun k => (k ! : ℝ) * cliffordAbs (δ k) ^ 2) ∧
        annihilationOp (generalizedCKSeries 0 (fockDomainCoeff n)) = generalizedCKSeries 0 δ := by
  rintro ⟨δ, hδ, h⟩
  have hg := summable_norm_coord_mul_pow_of_fock (summable_fockDomainCoeff (n := n))
  rw [annihilationOp_generalizedCKSeries_fock hn summable_fockDomainCoeff] at h
  have he := eq_of_generalizedCKSeries_axis_eq one_pos
    (fun r hr _ => summable_succ_smul_succ hg r hr)
    (fun r hr _ => summable_norm_coord_mul_pow_of_fock hδ r hr) fun t _ => congrFun h (t, 0)
  subst he
  refine Real.not_summable_one_div_natCast ((summable_nat_add_iff 2).1
    ((hδ.mul_left 2).of_nonneg_of_le (fun k => by positivity) fun k => ?_))
  rw [cliffordAbs_smul, mul_pow, sq_abs, cliffordAbs_fockDomainCoeff_sq, Nat.factorial_succ,
    Nat.factorial_succ]
  push_cast
  have : (k ! : ℝ) ≠ 0 := by positivity
  rw [div_le_iff₀ (by positivity)]
  field_simp
  nlinarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]

/-- **Proposition 5.8** [DDG23b, Proposition 5.8, (5.7), (5.9), p. 23]:
`⟨∂̄f/2, g⟩_F = ⟨f, M_{P₁} g⟩_F` on the coefficients `((k + 1) αₖ₊₁)` of `∂̄f/2`
(`annihilationOp_generalizedCKSeries_fock`) and `(0, β₀, β₁, …)` of `M_{P₁} g`
(`creationOp_generalizedCKSeries_fock`); the identity of the coefficient sums holds for all
sequences. -/
theorem appellInner_annihilation_fock (α β : ℕ → EuclideanCliffordAlgebra n) :
    appellInner (fun k => (k ! : ℝ)) (fun k => ((k : ℝ) + 1) • α (k + 1)) β =
      appellInner (fun k => (k ! : ℝ)) α (fun k => if k = 0 then 0 else β (k - 1)) := by
  rw [appellInner_shift, appellInner]
  congr 1
  refine tsum_congr fun k => ?_
  rw [LinearMap.map_smul, smul_mul_assoc, smul_smul, Nat.factorial_succ]
  push_cast
  ring_nf

/-- **Proposition 5.9** [DDG23b, Proposition 5.9, p. 24], **with the commutator
`[∂̄/2, M_{P₁}] = I`**: `∂̄/2 (M_{P₁} f) − M_{P₁} (∂̄f/2) = f` on `ℝ^{n+1}` for `f ∈ F(ℝ^{n+1})`,
`n ≥ 1` (the source's proof, (5.10)–(5.11), computes this order). -/
theorem annihilationOp_creationOp_sub_fock (hn : n ≠ 0) {α : ℕ → EuclideanCliffordAlgebra n}
    (hα : Summable fun k => (k ! : ℝ) * cliffordAbs (α k) ^ 2) :
    annihilationOp (creationOp (generalizedCKSeries 0 α)) -
      creationOp (annihilationOp (generalizedCKSeries 0 α)) = generalizedCKSeries 0 α := by
  have hα' := summable_norm_coord_mul_pow_of_fock hα
  have hs := summable_shift_entire hα'
  have hd := summable_succ_smul_succ hα'
  rw [creationOp_generalizedCKSeries_of_entire hn hα',
    annihilationOp_generalizedCKSeries_of_entire hn hs,
    annihilationOp_generalizedCKSeries_of_entire hn hα',
    creationOp_generalizedCKSeries_of_entire hn hd]
  funext p
  rw [Pi.sub_apply, generalizedCKSeries_sub hn (summable_succ_smul_succ hs _ (ckNorm_nonneg p))
    (summable_shift_entire hd _ (ckNorm_nonneg p))]
  congr 1
  funext k
  cases k with
  | zero => simp
  | succ j =>
    simp only [Pi.sub_apply, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false,
      Nat.add_sub_cancel]
    push_cast
    rw [← sub_smul]
    ring_nf
    rw [one_smul]

/-- [DDG23b, Proposition 5.9, p. 24], **as printed**: with `[A, B] = AB − BA`,
`[M_{P₁}, ∂̄/2] = I` fails already on `P₀ = 1`, where `M_{P₁}(∂̄/2 1) − ∂̄/2 (M_{P₁} 1) = −1`,
`n ≥ 1`. -/
theorem creationOp_annihilationOp_sub_printed (hn : n ≠ 0) :
    creationOp (annihilationOp fun _ => (1 : EuclideanCliffordAlgebra n)) -
      annihilationOp (creationOp fun _ => 1) ≠ fun _ => 1 := by
  intro h
  set e : ℕ → EuclideanCliffordAlgebra n := fun k => if k = 0 then 1 else 0
  have h1 : (fun _ : ℝ × EuclideanPoint n => (1 : EuclideanCliffordAlgebra n)) =
      generalizedCKSeries 0 e := funext fun p => (generalizedCKSeries_ite_zero hn 1 p).symm
  have he : ∀ r, 0 ≤ r → Summable fun k => ‖𝔈 (e k)‖ * r ^ k := fun r _ =>
    summable_of_ne_finset_zero (s := {0}) fun k hk => by
      rw [Finset.mem_singleton] at hk
      simp [e, hk]
  have hp := congrFun h ((0 : ℝ), (0 : EuclideanPoint n))
  rw [h1, annihilationOp_generalizedCKSeries_of_entire hn he,
    creationOp_generalizedCKSeries_of_entire hn he,
    creationOp_generalizedCKSeries_of_entire hn (summable_succ_smul_succ he),
    annihilationOp_generalizedCKSeries_of_entire hn (summable_shift_entire he), Pi.sub_apply,
    generalizedCKSeries_origin, generalizedCKSeries_origin] at hp
  simp only [e, ite_true, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false,
    Nat.cast_zero, zero_add, one_smul, zero_sub] at hp
  have h2 : (2 : ℝ) • (1 : EuclideanCliffordAlgebra n) = 0 := by
    rw [two_smul]
    nth_rw 1 [← hp]
    exact neg_add_cancel 1
  have h3 := congrArg cliffordAbs h2
  rw [cliffordAbs_smul, cliffordAbs_one, cliffordAbs_zero] at h3
  norm_num at h3

/-! ## §6: the Clifford–Appell–Hardy space -/

/-- **Remark 6.1** [DDG23b, Remark 6.1, p. 25]: `(k!)²/((k + n − 1)!)² ≤ 1`, `n ≥ 1`. -/
theorem factorial_sq_div_factorial_add_sq_le_one (hn : n ≠ 0) (k : ℕ) :
    (k ! : ℝ) ^ 2 / ((k + n - 1) ! : ℝ) ^ 2 ≤ 1 := by
  rw [div_le_one (by positivity)]
  exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.factorial_le (by omega)) 2

/-- **Remark 6.1** [DDG23b, Remark 6.1, p. 25]: the Clifford–Appell–Hardy space `H_n(B)` lies in the
space `HA_n(Ω_b)` of (4.9): `∑ₖ |αₖ|² < ∞` gives `∑ₖ (k!)²/((k + n − 1)!)² |αₖ|² < ∞`. -/
theorem summable_factorial_sq_div_sq_mul_of_hardy (hn : n ≠ 0)
    {α : ℕ → EuclideanCliffordAlgebra n} (hα : Summable fun k => cliffordAbs (α k) ^ 2) :
    Summable fun k => (k ! : ℝ) ^ 2 / ((k + n - 1) ! : ℝ) ^ 2 * cliffordAbs (α k) ^ 2 :=
  hα.of_nonneg_of_le (fun k => by positivity) fun k =>
    mul_le_of_le_one_left (sq_nonneg _) (factorial_sq_div_factorial_add_sq_le_one hn k)

/-- **Theorem 6.3, the bound** [DDG23b, Theorem 6.3, p. 25]: for `f = ∑ₖ P_k αₖ ∈ H_n(B)` and
`|x| < 1`, `|f(x)| ≤ (∑ₖ |x|^{2k})^{1/2} ‖f‖ = (1 − |x|²)^{−1/2} ‖f‖`, `n ≥ 1`; the source drops
the factor `2^{n/2}` of its (4.3), and this sharper form holds. -/
theorem cliffordAbs_generalizedCKSeries_le_hardy (hn : n ≠ 0) {α : ℕ → EuclideanCliffordAlgebra n}
    (hα : Summable fun k => cliffordAbs (α k) ^ 2) {p : ℝ × EuclideanPoint n} (hp : ckNorm p < 1) :
    cliffordAbs (generalizedCKSeries 0 α p) ≤
      (√(1 - ckNorm p ^ 2))⁻¹ * appellNorm (fun _ => 1) α := by
  have hs := hasSum_pow_div_one (ckNorm_nonneg p) hp
  have h := cliffordAbs_generalizedCKSeries_le_appellNorm hn (b := fun _ => (1 : ℝ))
    (fun _ => one_pos) (by simpa using hα) hs.summable
  rwa [hs.tsum_eq, Real.sqrt_inv] at h

/-- **Theorem 6.3, the kernel** [DDG23b, Theorem 6.3, (6.2), p. 25]:
`K_H(x, y) = ∑ₖ P_k(x) P̄_k(y)` converges absolutely on `B × B`, `n ≥ 1`. -/
theorem summable_appellKernel_hardy (hn : n ≠ 0) {x y : ℝ × EuclideanPoint n}
    (hx : ckNorm x < 1) (hy : ckNorm y < 1) :
    Summable fun k => 𝔈 (ckRealize n (ckAppellPolynomial n k) x *
      appellKernelCoeff (fun _ => 1) y k) :=
  summable_appellKernel hn (b := fun _ => (1 : ℝ)) (fun _ => one_pos)
    (hasSum_pow_div_one (ckNorm_nonneg x) hx).summable
    (hasSum_pow_div_one (ckNorm_nonneg y) hy).summable

/-- **Theorem 6.3, `K_y ∈ H_n(B)`** [DDG23b, Theorem 6.3, p. 25]. -/
theorem summable_appellKernelCoeff_hardy (hn : n ≠ 0) {y : ℝ × EuclideanPoint n}
    (hy : ckNorm y < 1) :
    Summable fun k => cliffordAbs (appellKernelCoeff (fun _ => 1) y k) ^ 2 := by
  simpa using summable_appellKernelCoeff hn (b := fun _ => (1 : ℝ)) (fun _ => one_pos)
    (hasSum_pow_div_one (ckNorm_nonneg y) hy).summable

/-- **Theorem 6.3, the reproducing property** [DDG23b, Theorem 6.3, p. 25]: `⟨K_y, f⟩ = f(y)` for
`f = ∑ₖ P_k αₖ ∈ H_n(B)` and `|y| < 1`, `n ≥ 1`. -/
theorem appellInner_appellKernelCoeff_hardy (hn : n ≠ 0) {α : ℕ → EuclideanCliffordAlgebra n}
    (hα : Summable fun k => cliffordAbs (α k) ^ 2) {y : ℝ × EuclideanPoint n} (hy : ckNorm y < 1) :
    appellInner (fun _ => 1) (appellKernelCoeff (fun _ => 1) y) α = generalizedCKSeries 0 α y :=
  appellInner_appellKernelCoeff hn (b := fun _ => (1 : ℝ)) (fun _ => one_pos) (by simpa using hα)
    (hasSum_pow_div_one (ckNorm_nonneg y) hy).summable

/-- **Remark 6.4** [DDG23b, Remark 6.4, p. 25]: on the axis
`K_H((x₀, 0), (y₀, 0)) = (1 − x₀ y₀)⁻¹` for `x₀, y₀ ∈ (−1, 1)`. -/
theorem generalizedCKSeries_appellKernelCoeff_hardy_axis {x₀ y₀ : ℝ} (hx : |x₀| < 1)
    (hy : |y₀| < 1) :
    generalizedCKSeries 0 (appellKernelCoeff (fun _ => 1) ((y₀, 0) : ℝ × EuclideanPoint n))
      (x₀, 0) = (1 - x₀ * y₀)⁻¹ • 1 := by
  have hxy : |x₀ * y₀| < 1 := by
    rw [abs_mul]
    nlinarith [abs_nonneg x₀, abs_nonneg y₀]
  apply (𝔈).injective
  rw [generalizedCKSeries_axis, LinearEquiv.apply_symm_apply, map_smul,
    ← ((hasSum_geometric_of_abs_lt_one hxy).smul_const (𝔈 1)).tsum_eq]
  refine tsum_congr fun k => ?_
  simp only [appellKernelCoeff, ckRealize_ckAppellPolynomial_axis, cliffordConj_one, smul_smul,
    map_smul, sub_zero, inv_one, one_mul, mul_pow]

/-- [DDG23b, Definition 6.6 and (6.6), p. 25], **as printed**: with `S(f) = P₁^{−⊙} ⊙ f`,
`S(∑ₖ P_k αₖ) = ∑ₖ P_{k−1} αₖ` on `B` fails for `f = P₀ = 1` at `x = (1/2, 0)`, where
`S(1) = 2` (`gckProduct_gckInverse_one_axis`) while the right side is `0`, `n ≥ 1`. -/
theorem gckProduct_gckInverse_generalizedCKSeries_printed (hn : n ≠ 0) :
    ¬ ∀ α : ℕ → EuclideanCliffordAlgebra n, Summable (fun k => cliffordAbs (α k) ^ 2) →
      ∀ p : ℝ × EuclideanPoint n, ckNorm p < 1 →
        gckProduct (gckInverse (ckRealize n (ckAppellPolynomial n 1))) (generalizedCKSeries 0 α)
          p = generalizedCKSeries 0 (fun k => α (k + 1)) p := by
  intro h
  set e : ℕ → EuclideanCliffordAlgebra n := fun k => if k = 0 then 1 else 0
  have hs : Summable fun k => cliffordAbs (e k) ^ 2 :=
    summable_of_ne_finset_zero (s := {0}) fun k hk => by
      rw [Finset.mem_singleton] at hk
      simp [e, hk]
  have hp : ckNorm (((1 : ℝ) / 2, (0 : EuclideanPoint n))) < 1 := by
    have h1 := abs_fst_le_ckNorm (((1 : ℝ) / 2, (0 : EuclideanPoint n)))
    have h2 : ckNorm (((1 : ℝ) / 2, (0 : EuclideanPoint n))) ^ 2 = 1 / 4 := by
      rw [ckNorm_sq]
      simp [ckNormSq, euclideanNormSq]
      norm_num
    nlinarith [ckNorm_nonneg (((1 : ℝ) / 2, (0 : EuclideanPoint n)))]
  have h2 := h e hs _ hp
  rw [show generalizedCKSeries 0 e = fun _ => 1 from funext (generalizedCKSeries_ite_zero hn 1),
    gckProduct_gckInverse_one_axis, show (fun k => e (k + 1)) = fun _ => 0 from
      funext fun k => by simp [e], generalizedCKSeries_zero_coeff] at h2
  have h3 := congrArg cliffordAbs h2
  rw [cliffordAbs_smul, cliffordAbs_one, cliffordAbs_zero] at h3
  norm_num at h3

/-- **The backward shift**, corrected [DDG23b, Definition 6.6, p. 25]:
`S(f) = GCK[(f(x₀) − f(0))/x₀]`, the source's `P₁^{−⊙} ⊙ f` applied to `f − f(0)`; on the axis the
difference quotient is `dslope` (`f′(0)` at `x₀ = 0`). -/
def backwardShift (f : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n) :
    ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n :=
  generalizedCKAnalytic (dslope (fun t => 𝔈 (f (t, 0))) 0)

/-- **`S` shifts the coefficients back** [DDG23b, (6.6), (6.8), p. 25–26], corrected: for
`f = ∑ₖ P_k αₖ ∈ H_n(B)`, `S(f) = ∑ₖ P_k αₖ₊₁` on `|x₀| + |x| < 1`, where the generalized CK
extension of the axis function `∑ₖ tᵏ αₖ₊₁` (radius `1`) is given by its series, `n ≥ 1`. -/
theorem backwardShift_generalizedCKSeries_hardy (hn : n ≠ 0)
    {α : ℕ → EuclideanCliffordAlgebra n} (hα : Summable fun k => cliffordAbs (α k) ^ 2)
    {p : ℝ × EuclideanPoint n} (hp : |p.1| + euclideanNorm p.2 < 1) :
    backwardShift (generalizedCKSeries 0 α) p = generalizedCKSeries 0 (fun k => α (k + 1)) p := by
  have hR := summable_norm_coord_mul_pow_of_sq hα
  have hg : ∀ t, 𝔈 (generalizedCKSeries 0 α (t, 0)) = ∑' k, t ^ k • 𝔈 (α k) := fun t => by
    simp only [generalizedCKSeries_axis, sub_zero, LinearEquiv.apply_symm_apply]
  rw [backwardShift]
  refine generalizedCKAnalytic_eq_generalizedCKSeries hn (summable_succ hR) (fun t ht => ?_) hp
  rcases eq_or_ne t 0 with rfl | ht0
  · rw [dslope_same, ← iteratedDeriv_one, tsum_eq_single 0 fun k hk => by
      rw [zero_pow hk, zero_smul], pow_zero, one_smul]
    have h1 := iteratedDeriv_powSeries_zero one_pos hR
      (g := fun t => 𝔈 (generalizedCKSeries 0 α (t, 0))) (fun t _ => hg t) 1
    rw [Nat.factorial_one, Nat.cast_one, inv_one, one_smul] at h1
    rw [← h1, LinearEquiv.apply_symm_apply]
  · have hsum : Summable fun k => t ^ k • 𝔈 (α k) :=
      Summable.of_norm_bounded (hR |t| (abs_nonneg t) ht) fun k => by
        rw [norm_smul, Real.norm_eq_abs, abs_pow, mul_comm]
    have h0 : ∑' k, (0 : ℝ) ^ k • 𝔈 (α k) = 𝔈 (α 0) := by
      rw [tsum_eq_single 0 fun k hk => by rw [zero_pow hk, zero_smul], pow_zero, one_smul]
    rw [dslope_of_ne _ ht0, slope_def_module, hg, hg, sub_zero, h0, hsum.tsum_eq_zero_add,
      pow_zero, one_smul, add_sub_cancel_left, ← tsum_const_smul'']
    refine tsum_congr fun k => ?_
    rw [smul_smul, pow_succ]
    congr 1
    field_simp

/-- **`M_{P₁}` on `H_n(B)`** [DDG23b, Definition 6.5, (5.8), p. 25–26]: for
`g = ∑ₖ P_k βₖ ∈ H_n(B)`, `M_{P₁} g = ∑ₖ P_{k+1} βₖ` on `|x₀| + |x| < 1`, where the generalized CK
extension of the axis function `t ∑ₖ tᵏ βₖ` (radius `1`) is given by its series, `n ≥ 1`. -/
theorem creationOp_generalizedCKSeries_hardy (hn : n ≠ 0) {β : ℕ → EuclideanCliffordAlgebra n}
    (hβ : Summable fun k => cliffordAbs (β k) ^ 2) {p : ℝ × EuclideanPoint n}
    (hp : |p.1| + euclideanNorm p.2 < 1) :
    creationOp (generalizedCKSeries 0 β) p =
      generalizedCKSeries 0 (fun k => if k = 0 then 0 else β (k - 1)) p :=
  creationOp_generalizedCKSeries hn (summable_norm_coord_mul_pow_of_sq hβ) hp

/-- **Theorem 6.8** [DDG23b, Theorem 6.8, (6.7), p. 26], for the corrected backward shift:
`⟨S f, g⟩ = ⟨f, M_{P₁} g⟩` on the coefficients `(αₖ₊₁)` of `S f`
(`backwardShift_generalizedCKSeries_hardy`) and `(0, β₀, β₁, …)` of `M_{P₁} g`
(`creationOp_generalizedCKSeries_hardy`); the identity of the coefficient sums holds for all
sequences. -/
theorem appellInner_backwardShift_hardy (α β : ℕ → EuclideanCliffordAlgebra n) :
    appellInner (fun _ => 1) (fun k => α (k + 1)) β =
      appellInner (fun _ => 1) α (fun k => if k = 0 then 0 else β (k - 1)) := by
  rw [appellInner_shift]
  rfl

end CliffordAnalysis
