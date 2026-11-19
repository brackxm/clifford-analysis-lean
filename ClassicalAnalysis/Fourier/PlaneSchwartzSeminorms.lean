/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Fourier.UnitaryFourier
public import ClassicalAnalysis.Fourier.PlaneMonomialBounds

/-!
# Partial derivatives, monomials and two systems of seminorms on `𝓢(ℝ²; H)`

For a complex normed space `H`:

* `schwartzPartialDerivEnd H j`, `schwartzCoordMulEnd H j` — mathlib's `∂ⱼ = ∂_{eⱼ}`
  (`lineDerivOpCLM`) and the multiplication by `xⱼ` (`smulLeftCLM`) on `𝓢(ℝⁿ; H)` as
  endomorphisms, with the Weyl relations `∂ᵢ∂ⱼ = ∂ⱼ∂ᵢ`, `xᵢxⱼ = xⱼxᵢ`, `∂ᵢxⱼ = xⱼ∂ᵢ + δᵢⱼ`;
* `planePartialMonomial H β` — `∂^β = ∂₁^{β₁}∂₂^{β₂}`, and `planeCoordMonomial H β` — the
  multiplication by `x^β = x₁^{β₁}x₂^{β₂}`, on `𝓢(ℝ²; H)`;
* `planeSeminormStar` — `p*_{ℓ,k}(φ) = sup_y sup_{|α| ≤ k} sup_{|β| ≤ ℓ} |y^α ∂^β φ(y)|`, and
  `planeSeminormP` — `p_{ℓ,k}(φ) = sup_x (1 + |x|²)^ℓ ∑_{|γ| ≤ k} |∂^γ φ(x)|`, with
  `planeSeminormStar_le_planeSeminormP`, `p*_{ℓ,k} ≤ p_{k,ℓ}`;
* `planePartialMonomial_mul_planeCoordMonomial_mem` — **Leibniz**: `∂^α x^β` lies in the span
  `planeLeibnizSpan` of the `x^{β'}∂^{α'}`, `|β'| ≤ |β|`, `|α'| ≤ |α|`, whence
  `exists_bound_of_mem_planeLeibnizSpan`;
* `withSeminorms_planeSeminormP`, `withSeminorms_planeSeminormStar` — **both systems generate the
  topology of `𝓢(ℝ²; H)`**, through `norm_iteratedFDeriv_le_planePartialMonomial`,
  `‖Dⁿφ(x)‖ ≤ 2ⁿ ∑_{|γ| ≤ n} |∂^γ φ(x)|`.

Clifford-free; the `ℂ₂`-valued instance and the Clifford–Fourier bound [BDeSS06, (3)] are in
`CliffordAnalysis/Transform/PlaneCliffordFourierSeminorm.lean`. See the reference key in
`references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory SchwartzMap Real Filter Topology LineDeriv Module
open scoped RealInnerProductSpace NNReal

namespace ClassicalAnalysis

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

/-! ## Partial derivatives and coordinates as endomorphisms -/

section Euclidean

variable {n : ℕ}

variable (H) in
/-- The partial derivative `∂ⱼ = ∂_{eⱼ}` on `𝓢(ℝⁿ; H)`. -/
def schwartzPartialDerivEnd (j : Fin n) : Module.End ℂ 𝓢(EuclideanSpace ℝ (Fin n), H) :=
  (lineDerivOpCLM ℂ 𝓢(EuclideanSpace ℝ (Fin n), H) (EuclideanSpace.single j (1 : ℝ))).toLinearMap

variable (H) in
/-- The multiplication by the coordinate `xⱼ = ⟨x, eⱼ⟩` on `𝓢(ℝⁿ; H)`. -/
def schwartzCoordMulEnd (j : Fin n) : Module.End ℂ 𝓢(EuclideanSpace ℝ (Fin n), H) :=
  (smulLeftCLM H fun x : EuclideanSpace ℝ (Fin n) =>
    ((⟪x, EuclideanSpace.single j (1 : ℝ)⟫ : ℝ) : ℂ)).toLinearMap

theorem schwartzPartialDerivEnd_apply (j : Fin n) (f : 𝓢(EuclideanSpace ℝ (Fin n), H)) :
    schwartzPartialDerivEnd H j f = ∂_{EuclideanSpace.single j (1 : ℝ)} f := rfl

theorem schwartzCoordMulEnd_apply (j : Fin n) (f : 𝓢(EuclideanSpace ℝ (Fin n), H))
    (x : EuclideanSpace ℝ (Fin n)) : schwartzCoordMulEnd H j f x = ((x j : ℝ) : ℂ) • f x := by
  change smulLeftCLM _ _ f x = _
  rw [smulLeftCLM_apply_apply (by fun_prop)]
  simp [EuclideanSpace.inner_single_right]

variable (H) in
theorem commute_schwartzPartialDerivEnd (i j : Fin n) :
    Commute (schwartzPartialDerivEnd H i) (schwartzPartialDerivEnd H j) :=
  LinearMap.ext fun f => lineDerivOp_lineDerivOp_comm_schwartz _ _ f

variable (H) in
theorem commute_schwartzCoordMulEnd (i j : Fin n) :
    Commute (schwartzCoordMulEnd H i) (schwartzCoordMulEnd H j) :=
  LinearMap.ext fun f => smulLeftCLM_inner_comm _ _ f

theorem schwartzPartialDerivEnd_mul_coordMulEnd (i j : Fin n) :
    schwartzPartialDerivEnd H i * schwartzCoordMulEnd H j =
      schwartzCoordMulEnd H j * schwartzPartialDerivEnd H i + if i = j then 1 else 0 :=
  LinearMap.ext fun f => by
    rw [mul_apply_eq_comp, LinearMap.add_apply, mul_apply_eq_comp]
    change ∂_{EuclideanSpace.single i (1 : ℝ)} (smulLeftCLM _ _ f) =
      smulLeftCLM _ _ (∂_{EuclideanSpace.single i (1 : ℝ)} f) + _
    rw [lineDerivOp_smulLeftCLM_inner]
    simp only [EuclideanSpace.inner_single_left, PiLp.single_apply]
    split_ifs <;> simp_all

variable (H) in
theorem schwartzPartialDerivEnd_mul_coordMulEnd_self (j : Fin n) :
    schwartzPartialDerivEnd H j * schwartzCoordMulEnd H j =
      schwartzCoordMulEnd H j * schwartzPartialDerivEnd H j + 1 := by
  simpa using schwartzPartialDerivEnd_mul_coordMulEnd (H := H) j j

variable (H) in
theorem commute_schwartzPartialDerivEnd_coordMulEnd {i j : Fin n} (h : i ≠ j) :
    Commute (schwartzPartialDerivEnd H i) (schwartzCoordMulEnd H j) := by
  simpa [Commute, SemiconjBy, h] using schwartzPartialDerivEnd_mul_coordMulEnd (H := H) i j

theorem schwartzCoordMulEnd_pow_apply (j : Fin n) (k : ℕ) (ψ : 𝓢(EuclideanSpace ℝ (Fin n), H))
    (x : EuclideanSpace ℝ (Fin n)) :
    (schwartzCoordMulEnd H j ^ k) ψ x = ((x j ^ k : ℝ) : ℂ) • ψ x := by
  induction k generalizing ψ with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, schwartzCoordMulEnd_apply, ih, smul_smul]
    push_cast; ring_nf

end Euclidean

local notation "E2" => EuclideanSpace ℝ (Fin 2)

/-- `∂ⱼ` on `𝓢(ℝ²; H)`. -/
local notation "𝔇" => schwartzPartialDerivEnd (n := 2) H

/-- `xⱼ` on `𝓢(ℝ²; H)`. -/
local notation "𝔛" => schwartzCoordMulEnd (n := 2) H

/-! ## Multi-indices, monomials and partial derivatives on the plane -/

variable (H) in
/-- `∂^β = ∂₁^{β₁}∂₂^{β₂}` on `𝓢(ℝ²; H)`. -/
def planePartialMonomial (β : ℕ × ℕ) : Module.End ℂ 𝓢(E2, H) :=
  𝔇 0 ^ β.1 * 𝔇 1 ^ β.2

variable (H) in
/-- Multiplication by `x^β = x₁^{β₁}x₂^{β₂}` on `𝓢(ℝ²; H)`. -/
def planeCoordMonomial (β : ℕ × ℕ) : Module.End ℂ 𝓢(E2, H) :=
  𝔛 0 ^ β.1 * 𝔛 1 ^ β.2

theorem planeCoordMonomial_apply (β : ℕ × ℕ) (ψ : 𝓢(E2, H)) (x : E2) :
    planeCoordMonomial H β ψ x = ((x 0 ^ β.1 * x 1 ^ β.2 : ℝ) : ℂ) • ψ x := by
  rw [planeCoordMonomial, mul_apply_eq_comp, schwartzCoordMulEnd_pow_apply,
    schwartzCoordMulEnd_pow_apply, smul_smul]
  push_cast; ring_nf

/-- `p*_{ℓ,k}(φ) = sup_y sup_{|α| ≤ k} sup_{|β| ≤ ℓ} |y^α ∂^β φ(y)|`. -/
def planeSeminormStar (ℓ k : ℕ) (φ : 𝓢(E2, H)) : ℝ :=
  ⨆ (y : E2) (α : multiIndexSet k) (β : multiIndexSet ℓ),
    ‖planeCoordMonomial H α (planePartialMonomial H β φ) y‖

/-- `p_{ℓ,k}(φ) = sup_x (1 + |x|²)^ℓ ∑_{|γ| ≤ k} |∂^γ φ(x)|`. -/
def planeSeminormP (ℓ k : ℕ) (φ : 𝓢(E2, H)) : ℝ :=
  ⨆ x : E2, (1 + ‖x‖ ^ 2) ^ ℓ * ∑ γ ∈ multiIndexSet k, ‖planePartialMonomial H γ φ x‖

theorem bddAbove_one_add_norm_sq_pow_mul_norm (ℓ : ℕ) (g : 𝓢(E2, H)) :
    BddAbove (Set.range fun x : E2 => (1 + ‖x‖ ^ 2) ^ ℓ * ‖g x‖) := by
  refine ⟨2 ^ (2 * ℓ) * (Finset.Iic ((2 * ℓ, 0) : ℕ × ℕ)).sup
    (fun m => SchwartzMap.seminorm ℂ m.1 m.2) g, ?_⟩
  rintro _ ⟨x, rfl⟩
  have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (2 * ℓ, 0)) le_rfl le_rfl g x
  rw [norm_iteratedFDeriv_zero] at h
  refine le_trans ?_ h
  show (1 + ‖x‖ ^ 2) ^ ℓ * ‖g x‖ ≤ (1 + ‖x‖) ^ (2 * ℓ) * ‖g x‖
  gcongr
  rw [pow_mul]
  gcongr
  nlinarith [norm_nonneg x]

theorem bddAbove_planeSeminormP (ℓ k : ℕ) (φ : 𝓢(E2, H)) :
    BddAbove (Set.range fun x : E2 =>
      (1 + ‖x‖ ^ 2) ^ ℓ * ∑ γ ∈ multiIndexSet k, ‖planePartialMonomial H γ φ x‖) := by
  have hb : ∀ γ ∈ multiIndexSet k, BddAbove (Set.range fun x : E2 =>
      (1 + ‖x‖ ^ 2) ^ ℓ * ‖planePartialMonomial H γ φ x‖) :=
    fun γ _ => bddAbove_one_add_norm_sq_pow_mul_norm ℓ _
  choose C hC using hb
  refine ⟨∑ γ ∈ (multiIndexSet k).attach, C γ.1 γ.2, ?_⟩
  rintro _ ⟨x, rfl⟩
  show (1 + ‖x‖ ^ 2) ^ ℓ * ∑ γ ∈ multiIndexSet k, ‖planePartialMonomial H γ φ x‖ ≤ _
  rw [Finset.mul_sum, ← Finset.sum_attach]
  exact Finset.sum_le_sum fun γ _ => hC γ.1 γ.2 ⟨x, rfl⟩

theorem le_planeSeminormP (ℓ k : ℕ) (φ : 𝓢(E2, H)) (x : E2) :
    (1 + ‖x‖ ^ 2) ^ ℓ * ∑ γ ∈ multiIndexSet k, ‖planePartialMonomial H γ φ x‖ ≤
      planeSeminormP ℓ k φ :=
  le_ciSup (bddAbove_planeSeminormP ℓ k φ) x

/-! ## The Leibniz span -/

variable (H) in
/-- `span {x^{β'}∂^{α'} : |α'| ≤ a, |β'| ≤ b}`. -/
def planeLeibnizSpan (a b : ℕ) : Submodule ℂ (Module.End ℂ 𝓢(E2, H)) :=
  Submodule.span ℂ {T | ∃ α β : ℕ × ℕ, α.1 + α.2 ≤ a ∧ β.1 + β.2 ≤ b ∧
    T = planeCoordMonomial H β * planePartialMonomial H α}

theorem schwartzPartialDerivEnd_mul_coordMulEnd_pow_succ (j : Fin 2) (n : ℕ) :
    𝔇 j * 𝔛 j ^ (n + 1) =
      𝔛 j ^ (n + 1) * 𝔇 j + ((n + 1 : ℕ) : ℂ) • 𝔛 j ^ n := by
  have hDX : 𝔇 j * 𝔛 j = 𝔛 j * 𝔇 j + 1 :=
    schwartzPartialDerivEnd_mul_coordMulEnd_self H j
  induction n with
  | zero => simp [hDX]
  | succ n ih =>
    rw [pow_succ, ← mul_assoc, ih, add_mul, mul_assoc, hDX, mul_add, mul_one, ← mul_assoc,
      ← pow_succ, smul_mul_assoc, ← pow_succ]
    push_cast; module

theorem schwartzPartialDerivEnd_mul_coordMulEnd_pow_of_ne {i j : Fin 2} (h : i ≠ j) (n : ℕ) :
    𝔇 i * 𝔛 j ^ n = 𝔛 j ^ n * 𝔇 i :=
  (Commute.pow_right (commute_schwartzPartialDerivEnd_coordMulEnd H h) n).eq

theorem schwartzPartialDerivEnd_mul_planePartialMonomial (a : ℕ × ℕ) :
    𝔇 0 * planePartialMonomial H a = planePartialMonomial H (a.1 + 1, a.2) ∧
      𝔇 1 * planePartialMonomial H a = planePartialMonomial H (a.1, a.2 + 1) := by
  constructor
  · rw [planePartialMonomial, planePartialMonomial, ← mul_assoc, ← pow_succ']
  · have hc : Commute (𝔇 (1 : Fin 2)) (𝔇 0) := commute_schwartzPartialDerivEnd H 1 0
    rw [planePartialMonomial, planePartialMonomial, ← mul_assoc, (hc.pow_right a.1).eq, mul_assoc,
      ← pow_succ']

theorem schwartzPartialDerivEnd_mul_coordMulEnd_pow (j : Fin 2) (n : ℕ) :
    𝔇 j * 𝔛 j ^ n =
      𝔛 j ^ n * 𝔇 j + (n : ℂ) • 𝔛 j ^ (n - 1) := by
  rcases n with _ | n
  · simp
  · rw [schwartzPartialDerivEnd_mul_coordMulEnd_pow_succ, Nat.add_sub_cancel]

theorem schwartzPartialDerivEnd_mul_planeCoordMonomial (i : Fin 2) (b : ℕ × ℕ) :
    ∃ c : ℂ, ∃ b' : ℕ × ℕ, b'.1 + b'.2 ≤ b.1 + b.2 ∧
      𝔇 i * planeCoordMonomial H b =
        planeCoordMonomial H b * 𝔇 i + c • planeCoordMonomial H b' := by
  obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  · refine ⟨b.1, (b.1 - 1, b.2), by dsimp only; omega, ?_⟩
    rw [planeCoordMonomial, ← mul_assoc, schwartzPartialDerivEnd_mul_coordMulEnd_pow, add_mul,
      mul_assoc, schwartzPartialDerivEnd_mul_coordMulEnd_pow_of_ne (by decide), ← mul_assoc,
      planeCoordMonomial, smul_mul_assoc]
  · refine ⟨b.2, (b.1, b.2 - 1), by dsimp only; omega, ?_⟩
    rw [planeCoordMonomial, ← mul_assoc,
      schwartzPartialDerivEnd_mul_coordMulEnd_pow_of_ne (by decide), mul_assoc,
      schwartzPartialDerivEnd_mul_coordMulEnd_pow, mul_add, ← mul_assoc, planeCoordMonomial,
      mul_smul_comm]

theorem schwartzPartialDerivEnd_mul_mem_planeLeibnizSpan (i : Fin 2) {a b : ℕ}
    {T : Module.End ℂ 𝓢(E2, H)} (hT : T ∈ planeLeibnizSpan H a b) :
    𝔇 i * T ∈ planeLeibnizSpan H (a + 1) b := by
  induction hT using Submodule.span_induction with
  | mem T hT =>
    obtain ⟨α, β, hα, hβ, rfl⟩ := hT
    obtain ⟨c, b', hb', h⟩ := schwartzPartialDerivEnd_mul_planeCoordMonomial (H := H) i β
    rw [← mul_assoc, h, add_mul, smul_mul_assoc, mul_assoc]
    refine Submodule.add_mem _ ?_ (Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨α, b', by omega, by omega, rfl⟩))
    obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    · exact Submodule.subset_span ⟨(α.1 + 1, α.2), β, by dsimp only; omega, hβ,
        by rw [(schwartzPartialDerivEnd_mul_planePartialMonomial α).1]⟩
    · exact Submodule.subset_span ⟨(α.1, α.2 + 1), β, by dsimp only; omega, hβ,
        by rw [(schwartzPartialDerivEnd_mul_planePartialMonomial α).2]⟩
  | zero => simp
  | add S T _ _ hS hT => rw [mul_add]; exact Submodule.add_mem _ hS hT
  | smul c T _ hT => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hT

/-- **Leibniz**: `∂^α x^β ∈ span {x^{β'}∂^{α'} : |α'| ≤ |α|, |β'| ≤ |β|}`. -/
theorem planePartialMonomial_mul_planeCoordMonomial_mem (α β : ℕ × ℕ) :
    planePartialMonomial H α * planeCoordMonomial H β ∈
      planeLeibnizSpan H (α.1 + α.2) (β.1 + β.2) := by
  obtain ⟨p, q⟩ := α
  have h0 : planePartialMonomial H (0, 0) * planeCoordMonomial H β ∈
      planeLeibnizSpan H 0 (β.1 + β.2) :=
    Submodule.subset_span ⟨(0, 0), β, by simp, le_rfl, by simp [planePartialMonomial]⟩
  have hq : ∀ q : ℕ, planePartialMonomial H (0, q) * planeCoordMonomial H β ∈
      planeLeibnizSpan H q (β.1 + β.2) := by
    intro q
    induction q with
    | zero => exact h0
    | succ q ih =>
      have := schwartzPartialDerivEnd_mul_mem_planeLeibnizSpan 1 ih
      rwa [← mul_assoc, (schwartzPartialDerivEnd_mul_planePartialMonomial (0, q)).2] at this
  induction p with
  | zero => simpa using hq q
  | succ p ih =>
    have := schwartzPartialDerivEnd_mul_mem_planeLeibnizSpan 0 ih
    rw [← mul_assoc, (schwartzPartialDerivEnd_mul_planePartialMonomial (p, q)).1] at this
    simpa [show p + 1 + q = p + q + 1 by ring] using this

/-- Every `T` in the Leibniz span is bounded by `C (1 + |x|²)^b ∑_{|γ| ≤ a} |∂^γ φ(x)|`. -/
theorem exists_bound_of_mem_planeLeibnizSpan {a b : ℕ} {T : Module.End ℂ 𝓢(E2, H)}
    (hT : T ∈ planeLeibnizSpan H a b) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (φ : 𝓢(E2, H)) (x : E2),
      ‖T φ x‖ ≤
        C * ((1 + ‖x‖ ^ 2) ^ b * ∑ γ ∈ multiIndexSet a, ‖planePartialMonomial H γ φ x‖) := by
  induction hT using Submodule.span_induction with
  | mem T hT =>
    obtain ⟨α, β, hα, hβ, rfl⟩ := hT
    refine ⟨1, zero_le_one, fun φ x => ?_⟩
    rw [one_mul, mul_apply_eq_comp, planeCoordMonomial_apply, norm_smul, Complex.norm_real,
      Real.norm_eq_abs]
    have h1 := abs_monomial_le_one_add_norm_sq_pow x β
    have h2 : (1 + ‖x‖ ^ 2) ^ (β.1 + β.2) ≤ (1 + ‖x‖ ^ 2) ^ b :=
      pow_le_pow_right₀ (by nlinarith [norm_nonneg x]) hβ
    have h3 : ‖planePartialMonomial H α φ x‖ ≤
        ∑ γ ∈ multiIndexSet a, ‖planePartialMonomial H γ φ x‖ :=
      Finset.single_le_sum (f := fun γ => ‖planePartialMonomial H γ φ x‖) (fun _ _ => norm_nonneg _)
        (mem_multiIndexSet.2 hα)
    exact mul_le_mul (h1.trans h2) h3 (norm_nonneg _) (by positivity)
  | zero => exact ⟨0, le_rfl, fun φ x => by simp⟩
  | add S T _ _ hS hT =>
    obtain ⟨C₁, hC₁, h₁⟩ := hS
    obtain ⟨C₂, hC₂, h₂⟩ := hT
    refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, fun φ x => ?_⟩
    rw [LinearMap.add_apply, add_apply, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (h₁ φ x) (h₂ φ x))
  | smul c T _ hT =>
    obtain ⟨C, hC, h⟩ := hT
    refine ⟨‖c‖ * C, mul_nonneg (norm_nonneg _) hC, fun φ x => ?_⟩
    rw [LinearMap.smul_apply, smul_apply, norm_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h φ x) (norm_nonneg _)

theorem planeLeibnizSpan_mono {a a' b b' : ℕ} (ha : a ≤ a') (hb : b ≤ b') :
    planeLeibnizSpan H a b ≤ planeLeibnizSpan H a' b' :=
  Submodule.span_mono fun _ ⟨α, β, hα, hβ, hT⟩ => ⟨α, β, hα.trans ha, hβ.trans hb, hT⟩

theorem planeSeminormP_nonneg (ℓ k : ℕ) (φ : 𝓢(E2, H)) : 0 ≤ planeSeminormP ℓ k φ :=
  (by positivity : (0 : ℝ) ≤ (1 + ‖(0 : E2)‖ ^ 2) ^ ℓ *
    ∑ γ ∈ multiIndexSet k, ‖planePartialMonomial H γ φ 0‖).trans (le_planeSeminormP ℓ k φ 0)

/-! ## The two systems of seminorms generate the topology of `𝓢(ℝ²; H)` -/

theorem continuous_planePartialMonomial (β : ℕ × ℕ) : Continuous (planePartialMonomial H β) := by
  have hpow : ∀ (j : Fin 2) (n : ℕ), Continuous (𝔇 j ^ n) := by
    intro j n
    induction n with
    | zero => exact continuous_id
    | succ n ih =>
      rw [pow_succ]
      exact ih.comp (lineDerivOpCLM ℂ 𝓢(E2, H) (EuclideanSpace.single j (1 : ℝ))).continuous
  exact (hpow 0 β.1).comp (hpow 1 β.2)

theorem planePartialMonomial_smul (β : ℕ × ℕ) (c : ℂ) (φ : 𝓢(E2, H)) :
    planePartialMonomial H β (c • φ) = c • planePartialMonomial H β φ := map_smul _ c φ

theorem norm_planePartialMonomial_le_sum {a : ℕ} {β : ℕ × ℕ} (hβ : β ∈ multiIndexSet a)
    (φ : 𝓢(E2, H)) (x : E2) :
    ‖planePartialMonomial H β φ x‖ ≤ ∑ γ ∈ multiIndexSet a, ‖planePartialMonomial H γ φ x‖ :=
  Finset.single_le_sum (f := fun γ => ‖planePartialMonomial H γ φ x‖) (fun _ _ => norm_nonneg _) hβ

variable (H) in
/-- `p_{ℓ,k}` as a seminorm. -/
def planeSeminormPSeminorm (i : ℕ × ℕ) : Seminorm ℂ 𝓢(E2, H) :=
  Seminorm.ofSMulLE (planeSeminormP i.1 i.2)
    (by
      unfold planeSeminormP
      simp only [map_zero, zero_apply, norm_zero, Finset.sum_const_zero, mul_zero,
        ciSup_const])
    (fun φ ψ => ciSup_le fun x => by
      refine le_trans ?_
        (add_le_add (le_planeSeminormP i.1 i.2 φ x) (le_planeSeminormP i.1 i.2 ψ x))
      rw [← mul_add, ← Finset.sum_add_distrib]
      gcongr with γ
      rw [map_add, add_apply]
      exact norm_add_le _ _)
    (fun c φ => ciSup_le fun x => by
      have h := le_planeSeminormP i.1 i.2 φ x
      calc (1 + ‖x‖ ^ 2) ^ i.1 * ∑ γ ∈ multiIndexSet i.2, ‖planePartialMonomial H γ (c • φ) x‖
          = ‖c‖ * ((1 + ‖x‖ ^ 2) ^ i.1 *
              ∑ γ ∈ multiIndexSet i.2, ‖planePartialMonomial H γ φ x‖) := by
            simp only [planePartialMonomial_smul, smul_apply, norm_smul, ← Finset.mul_sum]
            ring
        _ ≤ ‖c‖ * planeSeminormP i.1 i.2 φ := mul_le_mul_of_nonneg_left h (norm_nonneg _))

theorem planeSeminormPSeminorm_apply (i : ℕ × ℕ) (φ : 𝓢(E2, H)) :
    planeSeminormPSeminorm H i φ = planeSeminormP i.1 i.2 φ := rfl

/-- The inner supremum of `p*_{ℓ,k}` at `y` is at most `p_{k,ℓ}(φ)`. -/
theorem planeSeminormStar_inner_le (ℓ k : ℕ) (φ : 𝓢(E2, H)) (y : E2) :
    (⨆ (α : multiIndexSet k) (β : multiIndexSet ℓ),
        ‖planeCoordMonomial H α (planePartialMonomial H β φ) y‖) ≤
      planeSeminormP k ℓ φ := by
  refine ciSup_le fun α => ciSup_le fun β => ?_
  obtain ⟨α, hα⟩ := α
  obtain ⟨β, hβ⟩ := β
  refine le_trans ?_ (le_planeSeminormP k ℓ φ y)
  rw [planeCoordMonomial_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs]
  have hy : (1 : ℝ) ≤ 1 + ‖y‖ ^ 2 := by nlinarith [norm_nonneg y]
  exact mul_le_mul ((abs_monomial_le_one_add_norm_sq_pow y α).trans
      (pow_le_pow_right₀ hy (mem_multiIndexSet.1 hα)))
    (norm_planePartialMonomial_le_sum hβ φ y) (norm_nonneg _) (by positivity)

theorem le_planeSeminormStar {ℓ k : ℕ} {α β : ℕ × ℕ} (hα : α ∈ multiIndexSet k)
    (hβ : β ∈ multiIndexSet ℓ) (φ : 𝓢(E2, H)) (y : E2) :
    ‖planeCoordMonomial H α (planePartialMonomial H β φ) y‖ ≤ planeSeminormStar ℓ k φ := by
  have hB : BddAbove (Set.range fun y : E2 =>
      ⨆ (α : multiIndexSet k) (β : multiIndexSet ℓ),
        ‖planeCoordMonomial H α (planePartialMonomial H β φ) y‖) :=
    ⟨planeSeminormP k ℓ φ, by rintro _ ⟨y, rfl⟩; exact planeSeminormStar_inner_le ℓ k φ y⟩
  refine le_trans ?_ (le_ciSup hB y)
  refine le_trans ?_ (le_ciSup (Set.finite_range _).bddAbove ⟨α, hα⟩)
  exact le_ciSup
    (f := fun β : multiIndexSet ℓ => ‖planeCoordMonomial H α (planePartialMonomial H β φ) y‖)
    (Set.finite_range _).bddAbove ⟨β, hβ⟩

theorem planeSeminormStar_le_planeSeminormP (ℓ k : ℕ) (φ : 𝓢(E2, H)) :
    planeSeminormStar ℓ k φ ≤ planeSeminormP k ℓ φ :=
  ciSup_le fun y => planeSeminormStar_inner_le ℓ k φ y

variable (H) in
/-- `p*_{ℓ,k}` as a seminorm, indexed by `(ℓ, k)`. -/
def planeSeminormStarSeminorm (i : ℕ × ℕ) : Seminorm ℂ 𝓢(E2, H) :=
  Seminorm.ofSMulLE (planeSeminormStar i.1 i.2)
    (le_antisymm ((planeSeminormStar_le_planeSeminormP i.1 i.2 0).trans_eq (by
      unfold planeSeminormP
      simp only [map_zero, zero_apply, norm_zero, Finset.sum_const_zero, mul_zero,
        ciSup_const]))
      ((norm_nonneg _).trans (le_planeSeminormStar (α := (0, 0)) (β := (0, 0))
        (mem_multiIndexSet.2 (Nat.zero_le _)) (mem_multiIndexSet.2 (Nat.zero_le _))
        (0 : 𝓢(E2, H)) 0)))
    (fun φ ψ => ciSup_le fun y => ciSup_le fun α => ciSup_le fun β => by
      obtain ⟨α, hα⟩ := α
      obtain ⟨β, hβ⟩ := β
      refine le_trans ?_
        (add_le_add (le_planeSeminormStar hα hβ φ y) (le_planeSeminormStar hα hβ ψ y))
      rw [map_add, map_add, add_apply]
      exact norm_add_le _ _)
    (fun c φ => ciSup_le fun y => ciSup_le fun α => ciSup_le fun β => by
      obtain ⟨α, hα⟩ := α
      obtain ⟨β, hβ⟩ := β
      rw [planePartialMonomial_smul, map_smul, smul_apply, norm_smul]
      exact mul_le_mul_of_nonneg_left (le_planeSeminormStar hα hβ φ y) (norm_nonneg _))

theorem planeSeminormStarSeminorm_apply (i : ℕ × ℕ) (φ : 𝓢(E2, H)) :
    planeSeminormStarSeminorm H i φ = planeSeminormStar i.1 i.2 φ := rfl

/-- The seminorms `p_{ℓ,k}` are continuous on `𝓢`. -/
theorem continuous_planeSeminormPSeminorm (i : ℕ × ℕ) :
    Continuous (planeSeminormPSeminorm H i) := by
  set q : Seminorm ℂ 𝓢(E2, H) := ∑ γ ∈ multiIndexSet i.2,
    (2 ^ (2 * i.1) : ℝ≥0) • ((Finset.Iic ((2 * i.1, 0) : ℕ × ℕ)).sup
      (schwartzSeminormFamily ℂ E2 H)).comp (planePartialMonomial H γ)
  have hq : Continuous q := by
    refine Seminorm.continuous_finsetSum fun γ _ => ?_
    have h1 := (schwartz_withSeminorms ℂ E2 H).finset_sups.continuous_seminorm
      (Finset.Iic ((2 * i.1, 0) : ℕ × ℕ))
    exact (h1.comp (continuous_planePartialMonomial γ)).const_smul _ |>.congr fun _ => rfl
  refine Seminorm.continuous_of_le hq fun φ => ciSup_le fun x => ?_
  change _ ≤ (q : 𝓢(E2, H) → ℝ) φ
  rw [show (q : 𝓢(E2, H) → ℝ) φ = ∑ γ ∈ multiIndexSet i.2, (2 ^ (2 * i.1) : ℝ) *
      ((Finset.Iic ((2 * i.1, 0) : ℕ × ℕ)).sup (schwartzSeminormFamily ℂ E2 H))
        (planePartialMonomial H γ φ)
      by simp [q, NNReal.smul_def]]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun γ _ => ?_
  have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (2 * i.1, 0)) le_rfl le_rfl
    (planePartialMonomial H γ φ) x
  rw [norm_iteratedFDeriv_zero] at h
  refine le_trans ?_ h
  gcongr
  rw [pow_mul]
  gcongr
  nlinarith [norm_nonneg x]

/-- `∂^{e_{i₁}} ⋯ ∂^{e_{iₙ}} = ∂^β` for some `|β| = n`. -/
theorem exists_iteratedLineDerivOp_eq_planePartialMonomial (n : ℕ) (i : Fin n → Fin 2) :
    ∃ β : ℕ × ℕ, β ∈ multiIndexSet n ∧ ∀ φ : 𝓢(E2, H),
      ∂^{fun j => (EuclideanSpace.single (i j) (1 : ℝ) : E2)} φ = planePartialMonomial H β φ := by
  induction n with
  | zero => exact ⟨(0, 0), mem_multiIndexSet.2 (by simp), fun φ => by simp [planePartialMonomial]⟩
  | succ n ih =>
    obtain ⟨β, hβ, h⟩ := ih (Fin.tail i)
    rw [mem_multiIndexSet] at hβ
    obtain h0 | h1 : i 0 = 0 ∨ i 0 = 1 := by
      rcases i 0 with ⟨_ | _ | k, hk⟩
      · simp
      · simp
      · omega
    · refine ⟨(β.1 + 1, β.2), mem_multiIndexSet.2 (by dsimp only; omega), fun φ => ?_⟩
      rw [iteratedLineDerivOp_succ_left]
      change ∂_{EuclideanSpace.single (i 0) (1 : ℝ)}
        (∂^{fun j => (EuclideanSpace.single (Fin.tail i j) (1 : ℝ) : E2)} φ) = _
      rw [h, h0, ← (schwartzPartialDerivEnd_mul_planePartialMonomial β).1]
      rfl
    · refine ⟨(β.1, β.2 + 1), mem_multiIndexSet.2 (by dsimp only; omega), fun φ => ?_⟩
      rw [iteratedLineDerivOp_succ_left]
      change ∂_{EuclideanSpace.single (i 0) (1 : ℝ)}
        (∂^{fun j => (EuclideanSpace.single (Fin.tail i j) (1 : ℝ) : E2)} φ) = _
      rw [h, h1, ← (schwartzPartialDerivEnd_mul_planePartialMonomial β).2]
      rfl

/-- `‖Dⁿφ(x)‖ ≤ 2ⁿ ∑_{|γ| ≤ n} |∂^γ φ(x)|`. -/
theorem norm_iteratedFDeriv_le_planePartialMonomial (n : ℕ) (φ : 𝓢(E2, H)) (x : E2) :
    ‖iteratedFDeriv ℝ n φ x‖ ≤ 2 ^ n * ∑ γ ∈ multiIndexSet n, ‖planePartialMonomial H γ φ x‖ := by
  refine (norm_le_sum_euclideanSpace_single _).trans ?_
  have hcard : (Finset.univ : Finset (Fin n → Fin 2)).card = 2 ^ n := by simp
  calc ∑ i : Fin n → Fin 2, ‖iteratedFDeriv ℝ n φ x (fun j => EuclideanSpace.single (i j) (1 : ℝ))‖
      ≤ ∑ _i : Fin n → Fin 2, ∑ γ ∈ multiIndexSet n, ‖planePartialMonomial H γ φ x‖ := by
        refine Finset.sum_le_sum fun i _ => ?_
        obtain ⟨β, hβ, h⟩ := exists_iteratedLineDerivOp_eq_planePartialMonomial (H := H) n i
        rw [← iteratedLineDerivOp_eq_iteratedFDeriv]
        change ‖∂^{fun j => (EuclideanSpace.single (i j) (1 : ℝ) : E2)} φ x‖ ≤ _
        rw [h]
        exact norm_planePartialMonomial_le_sum hβ φ x
    _ = 2 ^ n * ∑ γ ∈ multiIndexSet n, ‖planePartialMonomial H γ φ x‖ := by
        rw [Finset.sum_const, hcard, nsmul_eq_mul]; push_cast; ring

/-- **[BDeSS06, Theorem 5.2], p. 9**: the seminorms `p_{ℓ,k}` generate the topology of
`𝓢(ℝ²; H)`. -/
theorem withSeminorms_planeSeminormP : WithSeminorms (planeSeminormPSeminorm H) := by
  refine (schwartz_withSeminorms ℂ E2 H).congr (fun i => ?_) (fun i => ?_)
  · obtain ⟨s, C, -, hC⟩ := Seminorm.bound_of_continuous (schwartz_withSeminorms ℂ E2 H)
      (planeSeminormPSeminorm H i) (continuous_planeSeminormPSeminorm i)
    exact ⟨s, C, hC⟩
  · refine ⟨{(i.1, i.2)}, ⟨2 ^ i.2, by positivity⟩, fun φ => ?_⟩
    simp only [Finset.sup_singleton, Seminorm.comp_id]
    refine SchwartzMap.seminorm_le_bound ℂ i.1 i.2 φ (by positivity) fun x => ?_
    have h1 := norm_iteratedFDeriv_le_planePartialMonomial i.2 φ x
    have h2 := le_planeSeminormP i.1 i.2 φ x
    have h3 : ‖x‖ ^ i.1 ≤ (1 + ‖x‖ ^ 2) ^ i.1 :=
      pow_le_pow_left₀ (norm_nonneg _) (by nlinarith [norm_nonneg x]) _
    have hS : 0 ≤ ∑ γ ∈ multiIndexSet i.2, ‖planePartialMonomial H γ φ x‖ :=
      Finset.sum_nonneg fun _ _ => norm_nonneg _
    calc ‖x‖ ^ i.1 * ‖iteratedFDeriv ℝ i.2 φ x‖
        ≤ (1 + ‖x‖ ^ 2) ^ i.1 *
            (2 ^ i.2 * ∑ γ ∈ multiIndexSet i.2, ‖planePartialMonomial H γ φ x‖) :=
          mul_le_mul h3 h1 (norm_nonneg _) (by positivity)
      _ = 2 ^ i.2 * ((1 + ‖x‖ ^ 2) ^ i.1 *
            ∑ γ ∈ multiIndexSet i.2, ‖planePartialMonomial H γ φ x‖) := by
          ring
      _ ≤ 2 ^ i.2 * planeSeminormP i.1 i.2 φ := mul_le_mul_of_nonneg_left h2 (by positivity)

theorem continuous_planeSeminormStarSeminorm (i : ℕ × ℕ) :
    Continuous (planeSeminormStarSeminorm H i) :=
  Seminorm.continuous_of_le (continuous_planeSeminormPSeminorm (i.2, i.1))
    fun φ => planeSeminormStar_le_planeSeminormP i.1 i.2 φ

/-- **[BDeSS06, Theorem 5.2], p. 9**: the seminorms `p*_{ℓ,k}` generate the topology of
`𝓢(ℝ²; H)`. -/
theorem withSeminorms_planeSeminormStar : WithSeminorms (planeSeminormStarSeminorm H) := by
  refine (schwartz_withSeminorms ℂ E2 H).congr (fun i => ?_) (fun i => ?_)
  · obtain ⟨s, C, -, hC⟩ := Seminorm.bound_of_continuous (schwartz_withSeminorms ℂ E2 H)
      (planeSeminormStarSeminorm H i) (continuous_planeSeminormStarSeminorm i)
    exact ⟨s, C, hC⟩
  · set N : ℝ := ((multiIndexSet i.2).card : ℝ)
    refine ⟨{(i.2, i.1)}, ⟨2 ^ (i.1 + i.2 + 1) * N, by positivity⟩, fun φ => ?_⟩
    simp only [Finset.sup_singleton, Seminorm.comp_id]
    refine SchwartzMap.seminorm_le_bound ℂ i.1 i.2 φ (by positivity) fun x => ?_
    set P := planeSeminormStar i.2 i.1 φ
    have hk1 : ((i.1, 0) : ℕ × ℕ) ∈ multiIndexSet i.1 := mem_multiIndexSet.2 (by simp)
    have hk2 : ((0, i.1) : ℕ × ℕ) ∈ multiIndexSet i.1 := mem_multiIndexSet.2 (by simp)
    have hγ : ∀ γ ∈ multiIndexSet i.2, (|x 0 ^ i.1 * x 1 ^ 0| + |x 0 ^ 0 * x 1 ^ i.1|) *
        ‖planePartialMonomial H γ φ x‖ ≤ 2 * P := by
      intro γ hγ
      have e1 := le_planeSeminormStar hk1 hγ φ x
      have e2 := le_planeSeminormStar hk2 hγ φ x
      rw [planeCoordMonomial_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs] at e1 e2
      dsimp only at e1 e2
      linarith
    calc ‖x‖ ^ i.1 * ‖iteratedFDeriv ℝ i.2 φ x‖
        ≤ (2 ^ i.1 * (|x 0 ^ i.1 * x 1 ^ 0| + |x 0 ^ 0 * x 1 ^ i.1|)) *
            (2 ^ i.2 * ∑ γ ∈ multiIndexSet i.2, ‖planePartialMonomial H γ φ x‖) :=
          mul_le_mul (norm_pow_le_two_pow_mul_abs_monomial x i.1)
            (norm_iteratedFDeriv_le_planePartialMonomial i.2 φ x) (norm_nonneg _) (by positivity)
      _ = 2 ^ (i.1 + i.2) * ∑ γ ∈ multiIndexSet i.2,
            (|x 0 ^ i.1 * x 1 ^ 0| + |x 0 ^ 0 * x 1 ^ i.1|) * ‖planePartialMonomial H γ φ x‖ := by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, pow_add]
          refine Finset.sum_congr rfl fun γ _ => by ring
      _ ≤ 2 ^ (i.1 + i.2) * ∑ _γ ∈ multiIndexSet i.2, 2 * P :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hγ) (by positivity)
      _ = 2 ^ (i.1 + i.2 + 1) * N * P := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring

end ClassicalAnalysis
