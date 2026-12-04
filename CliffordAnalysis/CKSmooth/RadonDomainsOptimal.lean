/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.CKSmooth.PlaneWavePolyOptimal

/-!
# The domains `Π(R)`, `Π̃(R)` and `Π*(R)` are optimal

[BDS82, 33.6, Definition, p. 287] calls an open neighbourhood `Ω ⊆ ℝ^{n+1}` of the origin
*optimal with respect to absolute convergence* if for every `u ∉ Ω` some monogenic function on
`Ω` has a multiple Taylor series about the origin converging absolutely in `Ω` but not at `u`
(`IsAbsConvOptimal`; the series is a multiple power series `∑_β x^β a_β` converging absolutely on
`Ω` to the function, which as such is its Taylor series). With the domains of [BDS82, 33.2,
p. 285], for weights `Rⱼ`,

* `Π(R) = {|x₀| |R| + ∑ⱼ Rⱼ |xⱼ| < 1}` (`radonDomain`),
* `Π̃(R) = Π₁(R₁) ∩ ⋯ ∩ Πₙ(Rₙ)`, `Πⱼ(Rⱼ) = {|x₀| + |xⱼ| < Rⱼ}` (`radonDomainTilde`),
* `Π*(R) = {|x₀| + |x| < 1/R}` (`radonDomainStar`),

[BDS82, 33.15, Proposition, p. 293] states that all three are optimal. Its proof, followed here:

* `isAbsConvOptimal_radonDomain` — `Π(R)` is optimal (33.6), with the Radon kernel `P(·, R)` of
  33.7 as the witness for every `u`, as in `radonKernel_optimal`, now for weights `Rⱼ ≥ 0`;
* `IsAbsConvOptimal.iInter` — an intersection of optimal domains that is open is optimal: a point
  outside it is outside one of them, whose witness serves;
* `isAbsConvOptimal_radonDomainTilde` — `Π̃(R)` is optimal, `Πⱼ(Rⱼ)` being `Π(Rⱼ⁻¹ eⱼ)`
  (`radonDomainTilde_eq_iInter`);
* `isAbsConvOptimal_radonDomainStar` — `Π*(R)` is optimal, for `n ≥ 1`.

The source writes `Π*(R) = ⋂_{|R⃗| = R} Π(R⃗)`, the weights `Rⱼ > 0` as in 33.2. For `n ≥ 2`
this intersection is strictly larger (and not open): `(0, R⁻¹ e₁)` lies in every such `Π(R⃗)`,
as `R₁ < |R⃗|`, but not in `Π*(R)` (`exists_mem_radonDomain_not_mem_radonDomainStar`), and the
proof's witnesses do not reach that point. Admitting weights `Rⱼ ≥ 0`, the identity holds
(`radonDomainStar_eq_iInter`): for `u ∉ Π*(R)` the weights `Rⱼ = R |uⱼ|/|u|` put `u` outside
`Π(R⃗)` (Cauchy–Schwarz being an equality there), and the conclusion stands with these weights.

The source's complex parameter `z ∈ ℂⁿ` is not formalized; of 33.16, the case `Π̃(R)` is
`CKSmooth/RadonOptimalCKExtension.lean`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Complex Set Finset
open scoped Nat

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)
local notation "𝔈" => euclideanCliffordCoordinateEquiv n

/-- **Optimal with respect to absolute convergence** [BDS82, 33.6, Definition, p. 287]: `Ω` is
an open neighbourhood of the origin, and for every `u ∉ Ω` some `F` monogenic on `Ω` has a
multiple power series `∑_β x^β a_β` about the origin converging absolutely on `Ω`, to `F`, and
not absolutely at `u`. -/
def IsAbsConvOptimal (Ω : Set (ℝ × EuclideanPoint n)) : Prop :=
  IsOpen Ω ∧ (0 : ℝ × EuclideanPoint n) ∈ Ω ∧
    ∀ u ∉ Ω, ∃ (F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n)
      (a : (Fin (n + 1) → ℕ) → EuclideanCliffordAlgebra n),
      SmoothCKMonogenicOnNhd F Ω ∧
      (∀ p ∈ Ω, Summable (fun β => ‖𝔈 (planeWaveMonomial p β • a β)‖) ∧
        HasSum (fun β => 𝔈 (planeWaveMonomial p β • a β)) (𝔈 (F p))) ∧
      ¬ Summable (fun β => ‖𝔈 (planeWaveMonomial u β • a β)‖)

/-- An open neighbourhood `Ω` of the origin is optimal as soon as every `u ∉ Ω` lies outside an
optimal domain containing `Ω`. -/
theorem IsAbsConvOptimal.of_forall_not_mem {Ω : Set (ℝ × EuclideanPoint n)} (hΩ : IsOpen Ω)
    (h0 : (0 : ℝ × EuclideanPoint n) ∈ Ω)
    (h : ∀ u ∉ Ω, ∃ Ω', IsAbsConvOptimal Ω' ∧ Ω ⊆ Ω' ∧ u ∉ Ω') : IsAbsConvOptimal Ω := by
  refine ⟨hΩ, h0, fun u hu => ?_⟩
  obtain ⟨Ω', ⟨-, -, hΩ'⟩, hsub, hu'⟩ := h u hu
  obtain ⟨F, a, hF, hsum, hnot⟩ := hΩ' u hu'
  exact ⟨F, a, hF.mono hsub, fun p hp => hsum p (hsub hp), hnot⟩

/-- **An intersection of optimal domains is optimal** [BDS82, 33.15, proof, p. 293], when it is
open. -/
theorem IsAbsConvOptimal.iInter {ι : Sort*} {Ω : ι → Set (ℝ × EuclideanPoint n)}
    (h : ∀ i, IsAbsConvOptimal (Ω i)) (hopen : IsOpen (⋂ i, Ω i)) :
    IsAbsConvOptimal (⋂ i, Ω i) := by
  refine .of_forall_not_mem hopen (mem_iInter.2 fun i => (h i).2.1) fun u hu => ?_
  obtain ⟨i, hi⟩ := not_forall.1 (mt mem_iInter.2 hu)
  exact ⟨Ω i, h i, iInter_subset Ω i, hi⟩

/-! ### The domain `Π(R)` -/

/-- **The domain `Π(R)`** [BDS82, 33.2, p. 285]: `|x₀| |R| + ∑ⱼ Rⱼ |xⱼ| < 1`. -/
def radonDomain (R : 𝔼) : Set (ℝ × EuclideanPoint n) :=
  {p | |p.1| * ‖R‖ + ∑ j, |p.2 j| * euclideanSpaceEquiv n R j < 1}

theorem isOpen_radonDomain (R : 𝔼) : IsOpen (radonDomain R) :=
  isOpen_lt (by fun_prop) continuous_const

theorem zero_mem_radonDomain (R : 𝔼) : (0 : ℝ × EuclideanPoint n) ∈ radonDomain R := by
  simp [radonDomain]

/-- **`Π(R)` is optimal with respect to absolute convergence** [BDS82, 33.6, p. 287; 33.15,
p. 293], for weights `Rⱼ ≥ 0`: the Radon kernel `P(·, R)` of 33.7, with the coefficients
`(k!)⁻¹ f⁽ᵏ⁾(0)` of `f = (1 − ζ)⁻¹`, is the witness for every `u ∉ Π(R)`. -/
theorem isAbsConvOptimal_radonDomain {R : 𝔼} (hR : ∀ j, 0 ≤ euclideanSpaceEquiv n R j) :
    IsAbsConvOptimal (radonDomain R) := by
  refine ⟨isOpen_radonDomain R, zero_mem_radonDomain R, fun u hu => ?_⟩
  have hu' : 1 ≤ |u.1| * ‖R‖ + ∑ j, |u.2 j| * euclideanSpaceEquiv n R j := not_lt.1 hu
  have habs : ∀ p : ℝ × EuclideanPoint n, ∑ j, |p.2 j * euclideanSpaceEquiv n R j| =
      ∑ j, |p.2 j| * euclideanSpaceEquiv n R j := fun p =>
    Finset.sum_congr rfl fun j _ => by rw [abs_mul, abs_of_nonneg (hR j)]
  have hR0 : R ≠ 0 := by
    rintro rfl
    simp at hu'
    linarith
  refine ⟨radonKernel R, planeWaveMultiCoeff hR0
    (fun k => (k ! : ℂ)⁻¹ * iteratedDeriv k (fun z : ℂ => (1 - z)⁻¹) 0), ?_,
    fun p hp => hasSum_planeWaveMonomial_radonKernel hR0 (habs p ▸ hp), ?_⟩
  · refine (smoothCKMonogenicOnNhd_radonKernel hR0).mono fun p hp => ?_
    simp only [radonDomain, Set.mem_ofPred_eq] at hp ⊢
    have hle : radonInner R p < 1 := by
      have h1 : radonInner R p ≤ ∑ j, |p.2 j| * euclideanSpaceEquiv n R j :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (le_abs_self _) (hR j)
      nlinarith [abs_nonneg p.1, norm_nonneg R]
    rw [radonDen]
    nlinarith [sq_nonneg (p.1 * ‖R‖)]
  · rw [show (fun k => (k ! : ℂ)⁻¹ * iteratedDeriv k (fun z : ℂ => (1 - z)⁻¹) 0) =
      fun k => (((1 : ℝ) : ℂ) ^ k)⁻¹ from funext taylorCoeff_one_sub_inv]
    exact not_summable_planeWaveMonomial_smul_planeWaveMultiCoeff hR0 one_pos (habs u ▸ hu')

/-! ### The domain `Π̃(R)` -/

/-- **The domain `Π̃(R)`** [BDS82, 33.2, p. 285]: `Π₁(R₁) ∩ ⋯ ∩ Πₙ(Rₙ)`,
`Πⱼ(Rⱼ) = {|x₀| + |xⱼ| < Rⱼ}`. -/
def radonDomainTilde (R : EuclideanPoint n) : Set (ℝ × EuclideanPoint n) :=
  {p | ∀ j, |p.1| + |p.2 j| < R j}

/-- `Π̃(R)` is open, for any `R`. -/
theorem isOpen_radonDomainTilde (R : EuclideanPoint n) : IsOpen (radonDomainTilde R) := by
  have : radonDomainTilde R = ⋂ j, {p : ℝ × EuclideanPoint n | |p.1| + |p.2 j| < R j} := by
    ext p; simp [radonDomainTilde]
  rw [this]
  exact isOpen_iInter_of_finite fun j => isOpen_lt (by fun_prop) continuous_const

/-- `Πⱼ(Rⱼ) = Π(Rⱼ⁻¹ eⱼ)`, so `Π̃(R) = ⋂ⱼ Π(Rⱼ⁻¹ eⱼ)`. -/
theorem radonDomainTilde_eq_iInter {R : EuclideanPoint n} (hR : ∀ j, 0 < R j) :
    radonDomainTilde R = ⋂ j, radonDomain (EuclideanSpace.single j (R j)⁻¹) := by
  ext p
  simp only [radonDomainTilde, radonDomain, mem_ofPred_eq, mem_iInter, euclideanSpaceEquiv_single,
    PiLp.norm_single, Real.norm_eq_abs, abs_inv, abs_of_pos (hR _)]
  refine forall_congr' fun j => ?_
  have hsum : ∑ i, |p.2 i| * (Pi.single j (R j)⁻¹ : EuclideanPoint n) i = |p.2 j| * (R j)⁻¹ := by
    rw [Finset.sum_eq_single j (fun i _ hi => by simp [hi]) (by simp)]
    simp
  rw [hsum, ← add_mul, ← div_eq_mul_inv, div_lt_one (hR j)]

/-- **`Π̃(R)` is optimal with respect to absolute convergence** [BDS82, 33.15, Proposition,
p. 293], for `Rⱼ > 0`: an intersection of the optimal domains `Πⱼ(Rⱼ) = Π(Rⱼ⁻¹ eⱼ)`. -/
theorem isAbsConvOptimal_radonDomainTilde {R : EuclideanPoint n} (hR : ∀ j, 0 < R j) :
    IsAbsConvOptimal (radonDomainTilde R) := by
  rw [radonDomainTilde_eq_iInter hR]
  refine .iInter (fun j => isAbsConvOptimal_radonDomain fun i => ?_)
    (isOpen_iInter_of_finite fun j => isOpen_radonDomain _)
  rw [euclideanSpaceEquiv_single, Pi.single_apply]
  split_ifs with h
  · subst h; exact (inv_pos.2 (hR i)).le
  · exact le_rfl

/-! ### The domain `Π*(R)` -/

/-- **The domain `Π*(R)`** [BDS82, 33.2, p. 285]: `|x₀| + |x| < 1/R`. -/
def radonDomainStar (R : ℝ) : Set (ℝ × EuclideanPoint n) :=
  {p | |p.1| + √(∑ j, p.2 j ^ 2) < R⁻¹}

theorem isOpen_radonDomainStar (R : ℝ) : IsOpen (radonDomainStar (n := n) R) :=
  isOpen_lt (by fun_prop) continuous_const

/-- Cauchy–Schwarz: for weights `Rⱼ ≥ 0`, `∑ⱼ Rⱼ |xⱼ| ≤ |R| |x|`. -/
theorem sum_abs_mul_le_norm_mul_sqrt (R : 𝔼) (x : EuclideanPoint n) :
    ∑ j, |x j| * euclideanSpaceEquiv n R j ≤ ‖R‖ * √(∑ j, x j ^ 2) := by
  refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans_eq ?_
  rw [mul_comm, sum_sq_euclideanSpaceEquiv_eq_norm_sq, Real.sqrt_sq (norm_nonneg R)]
  simp only [sq_abs]

/-- The equality case: for `n ≥ 1` and `R ≥ 0`, some weights `Rⱼ ≥ 0` with `|R⃗| = R` have
`∑ⱼ Rⱼ |xⱼ| = R |x|`, namely `Rⱼ = R |xⱼ|/|x|` for `x ≠ 0`. -/
theorem exists_sum_abs_mul_eq (hn : 0 < n) {R : ℝ} (hR : 0 ≤ R) (x : EuclideanPoint n) :
    ∃ t : 𝔼, (∀ j, 0 ≤ euclideanSpaceEquiv n t j) ∧ ‖t‖ = R ∧
      ∑ j, |x j| * euclideanSpaceEquiv n t j = R * √(∑ j, x j ^ 2) := by
  set s := √(∑ j, x j ^ 2)
  have hS : 0 ≤ ∑ j, x j ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  rcases (Real.sqrt_nonneg (∑ j, x j ^ 2)).eq_or_lt with hs | hs
  · have hx : ∀ j, x j = 0 := by
      intro j
      have h0 : ∑ j, x j ^ 2 = 0 := by rw [← Real.sqrt_eq_zero hS]; exact hs.symm
      exact pow_eq_zero_iff two_ne_zero |>.1
        ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (x j)).1 h0 j (mem_univ j))
    refine ⟨EuclideanSpace.single ⟨0, hn⟩ R, fun j => ?_, ?_, ?_⟩
    · rw [euclideanSpaceEquiv_single, Pi.single_apply]
      split_ifs <;> simp [hR]
    · rw [PiLp.norm_single, Real.norm_of_nonneg hR]
    · simp only [hx, abs_zero, zero_mul, Finset.sum_const_zero]
      rw [show s = 0 from hs.symm, mul_zero]
  · have hs0 : s ≠ 0 := hs.ne'
    have hS0 : ∑ j, x j ^ 2 ≠ 0 := fun h => by simp [h] at hs
    refine ⟨(euclideanSpaceEquiv n).symm fun j => R * |x j| / s, fun j => ?_, ?_, ?_⟩
    · simp only [ContinuousLinearEquiv.apply_symm_apply]
      positivity
    · have h2 : ‖(euclideanSpaceEquiv n).symm fun j => R * |x j| / s‖ ^ 2 = R ^ 2 := by
        rw [← sum_sq_euclideanSpaceEquiv_eq_norm_sq]
        simp only [ContinuousLinearEquiv.apply_symm_apply, div_pow, mul_pow, sq_abs]
        rw [← Finset.sum_div, ← Finset.mul_sum, Real.sq_sqrt hS]
        exact mul_div_cancel_right₀ _ hS0
      exact (pow_left_inj₀ (norm_nonneg _) hR two_ne_zero).1 h2
    · simp only [ContinuousLinearEquiv.apply_symm_apply]
      have : ∀ j, |x j| * (R * |x j| / s) = R / s * x j ^ 2 := fun j => by
        rw [← sq_abs (x j)]; ring
      simp_rw [this]
      rw [← Finset.mul_sum, ← Real.sq_sqrt hS]
      change R / s * s ^ 2 = R * s
      field_simp

/-- `Π*(R) ⊆ Π(R⃗)` for weights `Rⱼ ≥ 0` with `|R⃗| = R`. -/
theorem radonDomainStar_subset {R : ℝ} (hR : 0 < R) {t : 𝔼} (ht : ‖t‖ = R) :
    radonDomainStar (n := n) R ⊆ radonDomain t := by
  intro p hp
  simp only [radonDomainStar, radonDomain, mem_ofPred_eq] at hp ⊢
  have h1 := sum_abs_mul_le_norm_mul_sqrt t p.2
  rw [ht] at h1 ⊢
  have h2 : R * (|p.1| + √(∑ j, p.2 j ^ 2)) < R * R⁻¹ := mul_lt_mul_of_pos_left hp hR
  rw [mul_inv_cancel₀ hR.ne'] at h2
  linarith

/-- **`Π*(R)` as an intersection** [BDS82, 33.15, proof, p. 293], corrected: for `n ≥ 1` and
`R > 0`, `Π*(R) = ⋂ Π(R⃗)` over the weights `Rⱼ ≥ 0` with `|R⃗| = R`. The source takes `Rⱼ > 0`;
see `exists_mem_radonDomain_not_mem_radonDomainStar`. -/
theorem radonDomainStar_eq_iInter (hn : 0 < n) {R : ℝ} (hR : 0 < R) :
    radonDomainStar (n := n) R =
      ⋂ (t : 𝔼) (_ : ∀ j, 0 ≤ euclideanSpaceEquiv n t j) (_ : ‖t‖ = R), radonDomain t := by
  refine Subset.antisymm (fun p hp => mem_iInter₂.2 fun t _ => mem_iInter.2 fun ht =>
    radonDomainStar_subset hR ht hp) fun p hp => ?_
  obtain ⟨t, ht0, ht, hsum⟩ := exists_sum_abs_mul_eq hn hR.le p.2
  have hpt : p ∈ radonDomain t := mem_iInter.1 (mem_iInter₂.1 hp t ht0) ht
  simp only [radonDomainStar, radonDomain, mem_ofPred_eq] at hpt ⊢
  rw [ht, hsum] at hpt
  by_contra hc
  have h := mul_le_mul_of_nonneg_left (not_lt.1 hc) hR.le
  rw [mul_inv_cancel₀ hR.ne', mul_add] at h
  linarith

/-- **`Π*(R)` is optimal with respect to absolute convergence** [BDS82, 33.15, Proposition,
p. 293], for `n ≥ 1` and `R > 0`: every `u ∉ Π*(R)` lies outside some `Π(R⃗) ⊇ Π*(R)`, the
weights `Rⱼ = R |uⱼ|/|u| ≥ 0`, and `Π(R⃗)` is optimal. -/
theorem isAbsConvOptimal_radonDomainStar (hn : 0 < n) {R : ℝ} (hR : 0 < R) :
    IsAbsConvOptimal (radonDomainStar (n := n) R) := by
  refine .of_forall_not_mem (isOpen_radonDomainStar R) ?_ fun u hu => ?_
  · simp [radonDomainStar, hR]
  obtain ⟨t, ht0, ht, hsum⟩ := exists_sum_abs_mul_eq hn hR.le u.2
  refine ⟨radonDomain t, isAbsConvOptimal_radonDomain ht0, radonDomainStar_subset hR ht, ?_⟩
  simp only [radonDomainStar, radonDomain, mem_ofPred_eq, not_lt] at hu ⊢
  rw [ht, hsum]
  have h := mul_le_mul_of_nonneg_left hu hR.le
  rw [mul_inv_cancel₀ hR.ne', mul_add] at h
  linarith

/-- **Erratum to [BDS82, 33.15, proof, p. 293]**: for `n ≥ 2` and `R > 0`, the identity
`Π*(R) = ⋂_{|R⃗| = R} Π(R⃗)` fails for the weights `Rⱼ > 0` of 33.2: `(0, R⁻¹ e₁)` lies in every
such `Π(R⃗)`, as `R₁ < |R⃗|`, but not in `Π*(R)`. -/
theorem exists_mem_radonDomain_not_mem_radonDomainStar (hn : 2 ≤ n) {R : ℝ} (hR : 0 < R) :
    ∃ u : ℝ × EuclideanPoint n,
      (∀ t : 𝔼, (∀ j, 0 < euclideanSpaceEquiv n t j) → ‖t‖ = R → u ∈ radonDomain t) ∧
      u ∉ radonDomainStar R := by
  set i₀ : Fin n := ⟨0, by omega⟩
  set i₁ : Fin n := ⟨1, by omega⟩
  have hne : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  refine ⟨(0, Pi.single i₀ R⁻¹), fun t ht htR => ?_, ?_⟩
  · simp only [radonDomain, mem_ofPred_eq, abs_zero, zero_mul, zero_add]
    rw [Finset.sum_eq_single i₀ (fun i _ hi => by simp [hi]) (by simp)]
    simp only [Pi.single_eq_same, abs_inv, abs_of_pos hR]
    rw [inv_mul_lt_iff₀ hR, mul_one]
    have hsq : euclideanSpaceEquiv n t i₀ ^ 2 + euclideanSpaceEquiv n t i₁ ^ 2 ≤ R ^ 2 := by
      rw [← htR, ← sum_sq_euclideanSpaceEquiv_eq_norm_sq]
      calc _ = ∑ j ∈ {i₀, i₁}, euclideanSpaceEquiv n t j ^ 2 := (Finset.sum_pair hne).symm
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ => sq_nonneg _
    nlinarith [ht i₀, ht i₁]
  · simp only [radonDomainStar, mem_ofPred_eq, abs_zero, zero_add, not_lt]
    rw [Finset.sum_eq_single i₀ (fun i _ hi => by simp [hi]) (by simp)]
    simp only [Pi.single_eq_same, inv_pow]
    rw [Real.sqrt_inv, Real.sqrt_sq hR.le]

end CliffordAnalysis
