/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Analysis.Gaussian.OscillatorBargmann
public import CliffordAnalysis.Analysis.Gaussian.OscillatorCompact
public import CliffordAnalysis.Analysis.Gaussian.HermiteSchwartzPointwise
public import CliffordAnalysis.Analysis.Gaussian.OrnsteinUhlenbeck


/-!
# The ground state transformation: the harmonic oscillator and the Ornstein–Uhlenbeck operator

The map `(U F)(y) = π^{−1/4} F(√2 y) e^{−y²/2}` takes `L²(γ)` onto `L²(ℝ)` and the Ornstein–Uhlenbeck
operator `L` of `Analysis/Gaussian/OrnsteinUhlenbeck.lean` to the harmonic oscillator `H` of
`Analysis/Gaussian/HarmonicOscillator.lean`:

* `memLp_groundState`, `integral_hermiteFunction_mul_groundState` — `y ↦ F(√2 y) e^{−y²/2}` is in
  `L²(ℝ)`, with `∫ hₖ(y) F(√2 y) e^{−y²/2} dy = √π √2ᵏ ∫ Heₖ F dγ`;
* `groundStateLp`, `inner_hermiteLpR_groundStateLp` — `U`, with `⟪hₖ, U F⟫ = π^{1/4} √2ᵏ ⟪Heₖ, F⟫`, so
  `U (Heₖ/√k!) = hₖ/‖hₖ‖`;
* `norm_groundStateLp`, `exists_groundStateLp_eq` — **`U` is unitary**: an isometry onto `L²(ℝ)`;
* `oscillatorSemigroup_groundStateLp` — **`e^{−tH} U = e^{−t} U P₂ₜ`**;
* `mem_graph_harmonicOscillatorL2_groundStateLp` — **`H U = U (2L + 1)`** on the domain of `L`;
* `groundStateLp_add`, `groundStateLp_smul`, `groundStateEquiv` — `U` is linear, bundled as a linear
  isometry equivalence `L²(γ) ≃ L²(ℝ)`.

Classical: `e^{−y²/2}/π^{1/4}` is the ground state of `H`, and conjugating by it turns `H − 1` into
`2L` after the dilation `x = √2 y`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Polynomial Real ProbabilityTheory

namespace CliffordAnalysis

local notation "γ" => gaussianReal 0 1

/-- `y ↦ F(√2 y) e^{−y²/2}` lies in `L²(ℝ)` for `F ∈ L²(γ)`. -/
theorem memLp_groundState {F : ℝ → ℝ} (hF : MemLp F 2 γ) :
    MemLp (fun y => F (√2 * y) * rexp (-(y ^ 2) / 2)) 2 volume := by
  have hac' := gaussianReal_absolutelyContinuous' 0 (one_ne_zero (α := NNReal))
  have h2 : (√2 : ℝ) ≠ 0 := (Real.sqrt_pos.2 two_pos).ne'
  have hsq : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hFm : AEStronglyMeasurable F volume := hF.aestronglyMeasurable.mono_ac hac'
  have hint : Integrable (fun x => rexp (-(x ^ 2) / 2) * F x ^ 2) volume := by
    have h1 := (memLp_two_iff_integrable_sq hF.aestronglyMeasurable).1 hF
    rw [gaussianReal_of_var_ne_zero _ one_ne_zero, integrable_withDensity_iff_integrable_smul'
      (measurable_gaussianPDF _ _) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at h1
    refine (h1.const_mul (√(2 * π))).congr (ae_of_all _ fun x => ?_)
    dsimp only
    rw [smul_eq_mul, gaussianPDF, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _),
      gaussianPDFReal_zero_one]
    have : (0 : ℝ) < √(2 * π) := Real.sqrt_pos.2 (by positivity)
    field_simp
  have hGm : AEStronglyMeasurable (fun y => F (√2 * y) * rexp (-(y ^ 2) / 2)) volume :=
    (hFm.comp_quasiMeasurePreserving (quasiMeasurePreserving_const_mul h2)).mul
      (by fun_prop : Continuous fun y : ℝ => rexp (-(y ^ 2) / 2)).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq hGm]
  refine (hint.comp_mul_left' h2).congr (ae_of_all _ fun y => ?_)
  simp only [mul_pow]
  rw [← Real.exp_nat_mul, hsq]
  push_cast
  ring_nf

/-- `∫ hₖ(y) F(√2 y) e^{−y²/2} dy = √π √2ᵏ ∫ Heₖ F dγ`. -/
theorem integral_hermiteFunction_mul_groundState (F : ℝ → ℝ) (k : ℕ) :
    ∫ y, hermiteFunction k y * (F (√2 * y) * rexp (-(y ^ 2) / 2)) =
      √π * √2 ^ k * ∫ x, aeval x (hermite k) * F x ∂γ := by
  have hsq : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have e : ∀ y, hermiteFunction k y * (F (√2 * y) * rexp (-(y ^ 2) / 2)) = √2 ^ k *
      (fun x => aeval x (hermite k) * F x * rexp (-(x ^ 2) / 2)) (√2 * y) := fun y => by
    simp only [hermiteFunction]
    rw [mul_pow, hsq, show -(2 * y ^ 2) / 2 = -(y ^ 2) / 2 + -(y ^ 2) / 2 by ring, Real.exp_add]
    ring
  simp_rw [e]
  rw [integral_const_mul, Measure.integral_comp_mul_left
    (fun x => aeval x (hermite k) * F x * rexp (-(x ^ 2) / 2)) √2,
    integral_gaussianReal_eq_integral_smul one_ne_zero]
  have hpi : (0 : ℝ) < √(2 * π) := Real.sqrt_pos.2 (by positivity)
  have : ∫ x, aeval x (hermite k) * F x * rexp (-(x ^ 2) / 2) =
      √(2 * π) * ∫ x, gaussianPDFReal 0 1 x • (aeval x (hermite k) * F x) := by
    rw [← integral_const_mul]
    congr 1; funext x
    rw [gaussianPDFReal_zero_one, smul_eq_mul]
    field_simp
  rw [this, abs_of_pos (inv_pos.2 (Real.sqrt_pos.2 two_pos)), Real.sqrt_mul zero_le_two]
  have h2 : (√2 : ℝ) ≠ 0 := (Real.sqrt_pos.2 two_pos).ne'
  simp only [smul_eq_mul]
  field_simp

/-- **The ground state transformation** `U : L²(γ) → L²(ℝ)`, `(U F)(y) = π^{−1/4} F(√2 y) e^{−y²/2}`. -/
def groundStateLp (F : Lp ℝ 2 γ) : Lp ℝ 2 (volume : Measure ℝ) :=
  (√(√π))⁻¹ • (memLp_groundState (Lp.memLp F)).toLp _

/-- `⟪hₖ, U F⟫ = π^{1/4} √2ᵏ ⟪Heₖ, F⟫`. -/
theorem inner_hermiteLpR_groundStateLp (F : Lp ℝ 2 γ) (k : ℕ) :
    inner ℝ (hermiteLpR k) (groundStateLp F) = √(√π) * √2 ^ k * inner ℝ (hermiteGaussLp k) F := by
  have hp : 0 < √(√π) := Real.sqrt_pos.2 (Real.sqrt_pos.2 Real.pi_pos)
  rw [groundStateLp, real_inner_smul_right, inner_hermiteLpR_toLp,
    integral_hermiteFunction_mul_groundState, ← inner_hermiteGaussLp_toLp (Lp.memLp F),
    Lp.toLp_coeFn]
  field_simp
  rw [Real.sq_sqrt (Real.sqrt_nonneg _)]

/-- `⟪Heₖ, Pₜ F⟫ = e^{−kt} ⟪Heₖ, F⟫`. -/
theorem inner_hermiteGaussLp_ornsteinUhlenbeckSemigroup {t : ℝ} (ht : 0 ≤ t) (k : ℕ)
    (F : Lp ℝ 2 γ) :
    inner ℝ (hermiteGaussLp k) (ornsteinUhlenbeckSemigroup t F) =
      rexp (-(k * t)) * inner ℝ (hermiteGaussLp k) F := by
  rw [ornsteinUhlenbeckSemigroup, ← inner_diagonalCalc_left hermiteGaussLine_isHilbertSum _
    (abs_ornsteinUhlenbeckMultiplier_le ht), ← ornsteinUhlenbeckSemigroup,
    ornsteinUhlenbeckSemigroup_hermiteGaussLp ht, real_inner_smul_left]

/-- **The ground state transformation intertwines the semigroups**: `e^{−tH} U = e^{−t} U P₂ₜ`,
`t ≥ 0`. -/
theorem oscillatorSemigroup_groundStateLp {t : ℝ} (ht : 0 ≤ t) (F : Lp ℝ 2 γ) :
    oscillatorSemigroup t (groundStateLp F) =
      rexp (-t) • groundStateLp (ornsteinUhlenbeckSemigroup (2 * t) F) := by
  rw [← sub_eq_zero]
  refine eq_zero_of_inner_hermiteLpR fun k => ?_
  rw [inner_sub_right, sub_eq_zero, inner_hermiteLpR_oscillatorSemigroup ht, real_inner_smul_right,
    inner_hermiteLpR_groundStateLp, inner_hermiteLpR_groundStateLp,
    inner_hermiteGaussLp_ornsteinUhlenbeckSemigroup (by linarith)]
  have : rexp (-((2 * k + 1) * t)) = rexp (-t) * rexp (-(k * (2 * t))) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [this]; ring

/-- `‖Pₖ X‖² = ⟪hₖ, X⟫²/‖hₖ‖²` for the projection onto `ℝ hₖ`. -/
theorem norm_starProjection_hermiteLine_sq (k : ℕ) (X : Lp ℝ 2 (volume : Measure ℝ)) :
    ‖(hermiteLine k).starProjection X‖ ^ 2 = inner ℝ (hermiteLpR k) X ^ 2 / (√π * 2 ^ k * k.factorial) := by
  have hn := norm_hermiteLpR_sq k
  have hpos : 0 < ‖hermiteLpR k‖ := norm_pos_iff.2 (hermiteLpR_ne_zero k)
  rw [starProjection_hermiteLine, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ← hn]
  field_simp

/-- **`U` is an isometry**: `‖U F‖ = ‖F‖`. -/
theorem norm_groundStateLp (F : Lp ℝ 2 γ) : ‖groundStateLp F‖ = ‖F‖ := by
  have h1 := hasSum_norm_sq_starProjection_of_isHilbertSum hermiteLine_isHilbertSum (groundStateLp F)
  have h2 := hermiteGaussHilbertBasis.hasSum_inner_mul_inner F F
  rw [real_inner_self_eq_norm_sq] at h2
  have hsq : ‖groundStateLp F‖ ^ 2 = ‖F‖ ^ 2 := h1.unique (h2.congr_fun fun k => ?_)
  · exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 hsq
  have hk : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  have hpi : 0 < √π := Real.sqrt_pos.2 Real.pi_pos
  rw [norm_starProjection_hermiteLine_sq, inner_hermiteLpR_groundStateLp,
    real_inner_comm (hermiteGaussHilbertBasis k) F, coe_hermiteGaussHilbertBasis, normalizedHermiteGaussLp, real_inner_smul_left, mul_pow, mul_pow,
    Real.sq_sqrt hpi.le, ← pow_mul, mul_comm k 2, pow_mul, Real.sq_sqrt zero_le_two]
  field_simp
  rw [Real.sq_sqrt hk.le]

/-- `‖hₖ‖ = π^{1/4} √2ᵏ √k!`. -/
theorem norm_hermiteLpR_eq (k : ℕ) : ‖hermiteLpR k‖ = √(√π) * √2 ^ k * √(k.factorial : ℝ) := by
  have hk : (0 : ℝ) ≤ k.factorial := by positivity
  refine (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [norm_hermiteLpR_sq, mul_pow, mul_pow, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt hk,
    ← pow_mul, mul_comm k 2, pow_mul, Real.sq_sqrt zero_le_two]

/-- **`U` is onto**: every `G ∈ L²(ℝ)` is `U F`, `F = ∑ₖ ⟪ĥₖ, G⟫ eₖ`, `ĥₖ = hₖ/‖hₖ‖`; with
`norm_groundStateLp`, `U` is unitary. -/
theorem exists_groundStateLp_eq (G : Lp ℝ 2 (volume : Measure ℝ)) : ∃ F, groundStateLp F = G := by
  set d : ℕ → ℝ := fun k => inner ℝ (hermiteLpR k) G / ‖hermiteLpR k‖
  have hd : Memℓp d 2 := by
    rw [memℓp_gen_iff (by norm_num)]
    refine (hasSum_norm_sq_starProjection_of_isHilbertSum hermiteLine_isHilbertSum G).summable.congr
      fun k => ?_
    rw [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs,
      norm_starProjection_hermiteLine_sq, ← norm_hermiteLpR_sq, div_pow]
  refine ⟨hermiteGaussHilbertBasis.repr.symm ⟨d, hd⟩, ?_⟩
  rw [← sub_eq_zero]
  refine eq_zero_of_inner_hermiteLpR fun k => ?_
  rw [inner_sub_right, sub_eq_zero]
  set F := hermiteGaussHilbertBasis.repr.symm ⟨d, hd⟩
  have hb : inner ℝ (hermiteGaussHilbertBasis k) F = d k := by
    rw [← hermiteGaussHilbertBasis.repr_apply_apply, LinearIsometryEquiv.apply_symm_apply]
  have hk : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  have hHe : inner ℝ (hermiteGaussLp k) F = √(k.factorial : ℝ) * d k := by
    rw [← hb, coe_hermiteGaussHilbertBasis, normalizedHermiteGaussLp, real_inner_smul_left,
      ← mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.2 hk).ne', one_mul]
  have hne : ‖hermiteLpR k‖ ≠ 0 := norm_ne_zero_iff.2 (hermiteLpR_ne_zero k)
  rw [inner_hermiteLpR_groundStateLp, hHe]
  simp only [d]
  rw [← mul_assoc, ← norm_hermiteLpR_eq, mul_div_cancel₀ _ hne]

/-- **`U` intertwines the generators**: `H U = U (2L + 1)` — for `F` in the domain of `L`, `U F`
lies in the domain of the harmonic oscillator `H` with `H U F = U (2 L F + F)`. -/
theorem mem_graph_harmonicOscillatorL2_groundStateLp (F : ornsteinUhlenbeckL2.domain) :
    (groundStateLp (F : Lp ℝ 2 γ), groundStateLp ((2 : ℝ) • ornsteinUhlenbeckL2 F + F)) ∈
      harmonicOscillatorL2.graph := by
  have hL : ∀ k, inner ℝ (hermiteGaussLp k) (ornsteinUhlenbeckL2 F) =
      k * inner ℝ (hermiteGaussLp k) (F : Lp ℝ 2 γ) := fun k => by
    have h := starProjection_diagonalOperator hermiteGaussLine_isHilbertSum.OrthogonalFamily
      (fun k : ℕ => (k : ℝ)) F k
    have hmem : ∀ X : Lp ℝ 2 γ, inner ℝ (hermiteGaussLp k) ((hermiteGaussLine k).starProjection X) =
        inner ℝ (hermiteGaussLp k) X := fun X => by
      have h0 := Submodule.starProjection_inner_eq_zero X (hermiteGaussLp k)
        (hermiteGaussLp_mem_hermiteGaussLine k)
      rw [inner_sub_left, sub_eq_zero] at h0
      rw [real_inner_comm, ← h0, real_inner_comm]
    have h' := congrArg (inner ℝ (hermiteGaussLp k)) h
    rw [real_inner_smul_right, hmem, hmem] at h'
    exact h'
  have hproj : ∀ k : ℕ, (hermiteLine k).starProjection
      (groundStateLp ((2 : ℝ) • ornsteinUhlenbeckL2 F + F)) =
      (2 * k + 1 : ℝ) • (hermiteLine k).starProjection (groundStateLp (F : Lp ℝ 2 γ)) := fun k => by
    rw [starProjection_hermiteLine, starProjection_hermiteLine, smul_smul,
      inner_hermiteLpR_groundStateLp, inner_hermiteLpR_groundStateLp, inner_add_right,
      real_inner_smul_right, hL]
    congr 1
    ring
  refine (mem_graph_diagonalOperator_iff _ hermiteLine_isHilbertSum).2 ⟨?_, hproj⟩
  exact (hasSum_norm_sq_starProjection_of_isHilbertSum hermiteLine_isHilbertSum
    (groundStateLp ((2 : ℝ) • ornsteinUhlenbeckL2 F + F))).summable.congr fun k => by rw [hproj]

/-- `U F = X` iff `⟪hₖ, X⟫ = π^{1/4} √2ᵏ ⟪Heₖ, F⟫` for every `k`. -/
theorem groundStateLp_eq_iff {F : Lp ℝ 2 γ} {X : Lp ℝ 2 (volume : Measure ℝ)} :
    groundStateLp F = X ↔ ∀ k, inner ℝ (hermiteLpR k) X =
      √(√π) * √2 ^ k * inner ℝ (hermiteGaussLp k) F := by
  constructor
  · rintro rfl k; exact inner_hermiteLpR_groundStateLp F k
  · intro h
    rw [← sub_eq_zero]
    refine eq_zero_of_inner_hermiteLpR fun k => ?_
    rw [inner_sub_right, sub_eq_zero, inner_hermiteLpR_groundStateLp, h]

/-- `U` is additive. -/
theorem groundStateLp_add (F G : Lp ℝ 2 γ) :
    groundStateLp (F + G) = groundStateLp F + groundStateLp G :=
  groundStateLp_eq_iff.2 fun k => by
    rw [inner_add_right, inner_hermiteLpR_groundStateLp, inner_hermiteLpR_groundStateLp,
      inner_add_right]
    ring

/-- `U` is homogeneous. -/
theorem groundStateLp_smul (c : ℝ) (F : Lp ℝ 2 γ) :
    groundStateLp (c • F) = c • groundStateLp F :=
  groundStateLp_eq_iff.2 fun k => by
    rw [real_inner_smul_right, inner_hermiteLpR_groundStateLp, real_inner_smul_right]
    ring

/-- **The ground state transformation as a unitary** `L²(γ) ≃ L²(ℝ)`. -/
def groundStateEquiv : Lp ℝ 2 γ ≃ₗᵢ[ℝ] Lp ℝ 2 (volume : Measure ℝ) :=
  LinearIsometryEquiv.ofSurjective
    { toFun := groundStateLp
      map_add' := groundStateLp_add
      map_smul' := groundStateLp_smul
      norm_map' := norm_groundStateLp }
    fun G => exists_groundStateLp_eq G

@[simp] theorem groundStateEquiv_apply (F : Lp ℝ 2 γ) : groundStateEquiv F = groundStateLp F := rfl

end CliffordAnalysis
