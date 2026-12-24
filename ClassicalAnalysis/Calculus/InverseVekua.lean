/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Calculus.RepeatedIntegration
public import ClassicalAnalysis.Calculus.VariableLimitIntegral
public import ClassicalAnalysis.Calculus.PlanarVekua
public import ClassicalAnalysis.SeveralComplex.CompactDbar

/-!
# Inverting the Vekua system: the plane part of the inverse Fueter mapping theorem

[CPSS14, Theorem 3, pp. 7–9], Clifford-free. On the plane `t = (t₀, t₁) = (x₀, r)`, for `A`, `B`
solving the Vekua-type system `∂ₜ₀A − ∂ₜ₁B = (2N/t₁) B`, `∂ₜ₀B + ∂ₜ₁A = 0` (2), written
`t₁ (∂ₜ₀A − ∂ₜ₁B) = 2N B` so that it makes sense on the axis too, and a base line `t₁ = c`:

* `vekuaIntegralA`, `vekuaIntegralB` — the integrals (13), (14),
  `I₁ = ∫_c^r t (r² − t²)^{N−1} A(x₀, t) dt`, `I₂ = r ∫_c^r (r² − t²)^{N−1} B(x₀, t) dt`;
  `contDiffOn_vekuaIntegralA` and `contDiffOn_vekuaIntegralB` — they are `C¹` with the partial
  derivatives of the proof;
* `vekuaIntegral_cauchyRiemann` — the two displays of the proof (p. 8):
  `∂ₓ₀I₁ − ∂ᵣI₂ = −c (r² − c²)^{N−1} B(x₀, c)` and `∂ᵣI₁ + ∂ₓ₀I₂ = r (r² − c²)^{N−1} A(x₀, c)`;
* `inverseFueterRe`, `inverseFueterIm` — the candidates (8), (9),
  `u = K_N I₁ + ∑_{j<N} αⱼ(x₀) r^{2j}`, `v = K_N I₂ + ∑_{j<N} βⱼ(x₀) r^{2j+1}`,
  `K_N = 1/(2N ((2N − 2)!!)²)` (`inverseFueterConst`);
* `inverseFueter_cauchyRiemann_eq` — the closing displays of the proof (pp. 8–9), the
  Cauchy–Riemann defects of `u`, `v` as polynomials in `r`; `inverseFueter_cauchyRiemann_iff` —
  `u`, `v` satisfy the Cauchy–Riemann equations exactly when (10)–(12) hold;
* `exists_inverseFueterCoeff` — the system (10)–(12) is solvable on every open interval of `x₀`;
* `invCoordDeriv_iterate_inverseFueterRe`, `derivInvCoord_iterate_inverseFueterIm` —
  `(r⁻¹∂ᵣ)ᴺ u = A/(2N)!!` and `(∂ᵣ r⁻¹)ᴺ v = B/(2N)!!` for smooth `u`, `v` of the form (8), (9):
  the derivatives along `r` are taken on the slices `x₀ = const` (`invCoordDeriv_iterate_eq`,
  `derivInvCoord_iterate_eq`) and computed by [CPSS14, Lemma 1 and Theorem 2]
  (`Calculus/RepeatedIntegration.lean`).

See the reference key in `references.md`.
-/


@[expose] public section

noncomputable section

open Set Filter Topology intervalIntegral
open scoped Nat ContDiff

namespace ClassicalAnalysis

/-! ## The integrals (13), (14) -/

/-- **[CPSS14, (13)], p. 8**: `I₁(x₀, r) = ∫_c^r t (r² − t²)^{N−1} A(x₀, t) dt`. -/
def vekuaIntegralA (N : ℕ) (c : ℝ) (A : (Fin 2 → ℝ) → ℝ) (t : Fin 2 → ℝ) : ℝ :=
  ∫ s in c..t 1, s * (t 1 ^ 2 - s ^ 2) ^ (N - 1) * A ![t 0, s]

/-- **[CPSS14, (14)], p. 8**: `I₂(x₀, r) = r ∫_c^r (r² − t²)^{N−1} B(x₀, t) dt`. -/
def vekuaIntegralB (N : ℕ) (c : ℝ) (B : (Fin 2 → ℝ) → ℝ) (t : Fin 2 → ℝ) : ℝ :=
  t 1 * ∫ s in c..t 1, (t 1 ^ 2 - s ^ 2) ^ (N - 1) * B ![t 0, s]

/-- `∫_c^r (r² − t²)^{N−1} B(x₀, t) dt`, the integral in `I₂`. -/
def vekuaIntegralB' (N : ℕ) (c : ℝ) (B : (Fin 2 → ℝ) → ℝ) (t : Fin 2 → ℝ) : ℝ :=
  ∫ s in c..t 1, (t 1 ^ 2 - s ^ 2) ^ (N - 1) * B ![t 0, s]

theorem vekuaIntegralB_eq (N : ℕ) (c : ℝ) (B : (Fin 2 → ℝ) → ℝ) (t : Fin 2 → ℝ) :
    vekuaIntegralB N c B t = t 1 * vekuaIntegralB' N c B t := rfl

theorem vec_zero_one (t : Fin 2 → ℝ) : ![t 0, t 1] = t := by
  funext i; fin_cases i <;> rfl

/-! ## Derivatives along the coordinate lines -/

section Lines

variable {V : Set (Fin 2 → ℝ)}

private theorem hasDerivAt_vec_zero (τ s : ℝ) :
    HasDerivAt (fun y : ℝ => (![y, s] : Fin 2 → ℝ)) (Pi.single 0 1) τ := by
  refine hasDerivAt_pi.2 fun i => ?_
  fin_cases i
  · simpa using hasDerivAt_id' τ
  · simpa using hasDerivAt_const τ s

private theorem hasDerivAt_vec_one (τ s : ℝ) :
    HasDerivAt (fun y : ℝ => (![s, y] : Fin 2 → ℝ)) (Pi.single 1 1) τ := by
  refine hasDerivAt_pi.2 fun i => ?_
  fin_cases i
  · simpa using hasDerivAt_const τ s
  · simpa using hasDerivAt_id' τ

/-- The derivative of `A` along the `t₀`-line is `∂₀A`. -/
theorem hasDerivAt_line_zero {A : (Fin 2 → ℝ) → ℝ} {p : Fin 2 → ℝ}
    (hA : DifferentiableAt ℝ A p) :
    HasDerivAt (fun y => A ![y, p 1]) (coordDeriv 0 A p) (p 0) := by
  have h : HasFDerivAt A (fderiv ℝ A p) ![p 0, p 1] := by
    rw [vec_zero_one]; exact hA.hasFDerivAt
  exact h.comp_hasDerivAt (p 0) (hasDerivAt_vec_zero (p 0) (p 1))

/-- The derivative of `A` along the `t₁`-line is `∂₁A`. -/
theorem hasDerivAt_line_one {A : (Fin 2 → ℝ) → ℝ} {p : Fin 2 → ℝ}
    (hA : DifferentiableAt ℝ A p) :
    HasDerivAt (fun y => A ![p 0, y]) (coordDeriv 1 A p) (p 1) := by
  have h : HasFDerivAt A (fderiv ℝ A p) ![p 0, p 1] := by
    rw [vec_zero_one]; exact hA.hasFDerivAt
  exact h.comp_hasDerivAt (p 1) (hasDerivAt_vec_one (p 1) (p 0))

end Lines

/-! ## Smoothness and partial derivatives of `I₁`, `I₂` -/

section Integrals

variable {N : ℕ} {c : ℝ} {A B : (Fin 2 → ℝ) → ℝ} {V U : Set (Fin 2 → ℝ)}

/-- The kernel set `{(t, s) : (t₀, s) ∈ V}`. -/
private def kernelSet (V : Set (Fin 2 → ℝ)) : Set ((Fin 2 → ℝ) × ℝ) :=
  {p | ![p.1 0, p.2] ∈ V}

private theorem continuous_kernelPoint :
    Continuous fun p : (Fin 2 → ℝ) × ℝ => (![p.1 0, p.2] : Fin 2 → ℝ) := by
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact (show Continuous fun p : (Fin 2 → ℝ) × ℝ => p.1 0 by fun_prop)
  · simpa using (continuous_snd : Continuous fun p : (Fin 2 → ℝ) × ℝ => p.2)

private theorem isOpen_kernelSet (hV : IsOpen V) : IsOpen (kernelSet V) :=
  hV.preimage continuous_kernelPoint

/-- A kernel `w(t₁, s) G(t₀, s)` with `w` polynomial and `G` of class `C¹`: its smoothness and
partial derivatives. -/
private theorem kernel_facts (hV : IsOpen V) {G : (Fin 2 → ℝ) → ℝ} (hG : ContDiffOn ℝ 1 G V)
    {w w' : ℝ → ℝ → ℝ} (hw : Continuous fun p : ℝ × ℝ => w p.1 p.2)
    (hw' : Continuous fun p : ℝ × ℝ => w' p.1 p.2)
    (hdw : ∀ r s, HasDerivAt (fun y => w y s) (w' r s) r) :
    ContinuousOn (Function.uncurry fun (t : Fin 2 → ℝ) (s : ℝ) => w (t 1) s * G ![t 0, s])
        (kernelSet V) ∧
      ContinuousOn (Function.uncurry fun (t : Fin 2 → ℝ) (s : ℝ) =>
        w (t 1) s * coordDeriv 0 G ![t 0, s]) (kernelSet V) ∧
      ContinuousOn (Function.uncurry fun (t : Fin 2 → ℝ) (s : ℝ) => w' (t 1) s * G ![t 0, s])
        (kernelSet V) ∧
      (∀ p ∈ kernelSet V, HasDerivAt (fun τ => w (Function.update p.1 0 τ 1) p.2 *
        G ![Function.update p.1 0 τ 0, p.2]) (w (p.1 1) p.2 * coordDeriv 0 G ![p.1 0, p.2])
          (p.1 0)) ∧
      (∀ p ∈ kernelSet V, HasDerivAt (fun τ => w (Function.update p.1 1 τ 1) p.2 *
        G ![Function.update p.1 1 τ 0, p.2]) (w' (p.1 1) p.2 * G ![p.1 0, p.2]) (p.1 1)) := by
  have hGc : ContinuousOn G V := hG.continuousOn
  have hdG : ContinuousOn (coordDeriv 0 G) V := by
    have := hG.continuousOn_fderiv_of_isOpen hV le_rfl
    exact (this.clm_apply continuousOn_const)
  have hpt : Continuous fun p : (Fin 2 → ℝ) × ℝ => (p.1 1, p.2) :=
    ((continuous_apply 1).comp continuous_fst).prodMk continuous_snd
  refine ⟨?_, ?_, ?_, fun p hp => ?_, fun p hp => ?_⟩
  · exact (hw.comp hpt).continuousOn.mul
      (hGc.comp continuous_kernelPoint.continuousOn fun p hp => hp)
  · exact (hw.comp hpt).continuousOn.mul
      (hdG.comp continuous_kernelPoint.continuousOn fun p hp => hp)
  · exact (hw'.comp hpt).continuousOn.mul
      (hGc.comp continuous_kernelPoint.continuousOn fun p hp => hp)
  · have hd : DifferentiableAt ℝ G ![p.1 0, p.2] :=
      (hG.contDiffAt (hV.mem_nhds hp)).differentiableAt one_ne_zero
    have h := hasDerivAt_line_zero hd
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h
    simpa using h.const_mul (w (p.1 1) p.2)
  · have h := (hdw (p.1 1) p.2).mul_const (G ![p.1 0, p.2])
    simpa using h

/-- **[CPSS14, Theorem 3, proof], p. 8**: `I₁` is `C¹`, with
`∂ₓ₀I₁ = ∫_c^r t (r² − t²)^{N−1} ∂ₓ₀A(x₀, t) dt` and
`∂ᵣI₁ = r (r² − r²)^{N−1} A(x₀, r) + ∫_c^r t · 2(N − 1) r (r² − t²)^{N−2} A(x₀, t) dt`. -/
theorem contDiffOn_vekuaIntegralA (hV : IsOpen V) (hA : ContDiffOn ℝ 1 A V) (hU : IsOpen U)
    (hUV : ∀ t ∈ U, ∀ s ∈ uIcc c (t 1), ![t 0, s] ∈ V) :
    ContDiffOn ℝ 1 (vekuaIntegralA N c A) U ∧
      (∀ t ∈ U, coordDeriv 0 (vekuaIntegralA N c A) t =
        ∫ s in c..t 1, s * (t 1 ^ 2 - s ^ 2) ^ (N - 1) * coordDeriv 0 A ![t 0, s]) ∧
      (∀ t ∈ U, coordDeriv 1 (vekuaIntegralA N c A) t =
        t 1 * (t 1 ^ 2 - t 1 ^ 2) ^ (N - 1) * A t +
          ∫ s in c..t 1, s * (2 * (N - 1 : ℕ) * t 1 * (t 1 ^ 2 - s ^ 2) ^ (N - 2)) *
            A ![t 0, s]) := by
  obtain ⟨k₁, k₂, k₃, d₀, d₁⟩ := kernel_facts hV hA (w := fun r s => s * (r ^ 2 - s ^ 2) ^ (N - 1))
    (w' := fun r s => s * (2 * (N - 1 : ℕ) * r * (r ^ 2 - s ^ 2) ^ (N - 2))) (by fun_prop)
    (by fun_prop) (fun r s => by
      have h := ((hasDerivAt_pow 2 r).sub_const (s ^ 2)).pow (N - 1)
      convert h.const_mul s using 1
      rw [Nat.sub_sub]; push_cast; ring)
  have h := contDiffOn_intervalIntegral_upper (isOpen_kernelSet hV) k₁ k₂ k₃ d₀ d₁ hU
    (c := c) fun t ht s hs => hUV t ht s hs
  refine ⟨h.1, h.2.1, fun t ht => (h.2.2 t ht).trans ?_⟩
  simp only [vec_zero_one]

/-- `∫_c^r (r² − t²)^{N−1} B(x₀, t) dt` is `C¹`, with its partial derivatives. -/
theorem contDiffOn_vekuaIntegralB' (hV : IsOpen V) (hB : ContDiffOn ℝ 1 B V) (hU : IsOpen U)
    (hUV : ∀ t ∈ U, ∀ s ∈ uIcc c (t 1), ![t 0, s] ∈ V) :
    ContDiffOn ℝ 1 (vekuaIntegralB' N c B) U ∧
      (∀ t ∈ U, coordDeriv 0 (vekuaIntegralB' N c B) t =
        ∫ s in c..t 1, (t 1 ^ 2 - s ^ 2) ^ (N - 1) * coordDeriv 0 B ![t 0, s]) ∧
      (∀ t ∈ U, coordDeriv 1 (vekuaIntegralB' N c B) t =
        (t 1 ^ 2 - t 1 ^ 2) ^ (N - 1) * B t +
          ∫ s in c..t 1, 2 * (N - 1 : ℕ) * t 1 * (t 1 ^ 2 - s ^ 2) ^ (N - 2) * B ![t 0, s]) := by
  obtain ⟨k₁, k₂, k₃, d₀, d₁⟩ := kernel_facts hV hB (w := fun r s => (r ^ 2 - s ^ 2) ^ (N - 1))
    (w' := fun r s => 2 * (N - 1 : ℕ) * r * (r ^ 2 - s ^ 2) ^ (N - 2)) (by fun_prop)
    (by fun_prop) (fun r s => by
      have h := ((hasDerivAt_pow 2 r).sub_const (s ^ 2)).pow (N - 1)
      convert h using 1
      rw [Nat.sub_sub]; push_cast; ring)
  have h := contDiffOn_intervalIntegral_upper (isOpen_kernelSet hV) k₁ k₂ k₃ d₀ d₁ hU
    (c := c) fun t ht s hs => hUV t ht s hs
  refine ⟨h.1, h.2.1, fun t ht => (h.2.2 t ht).trans ?_⟩
  simp only [vec_zero_one]

end Integrals

/-! ## The Cauchy–Riemann defects of `I₁`, `I₂` -/

section Displays

variable {N : ℕ} {c : ℝ} {A B : (Fin 2 → ℝ) → ℝ} {V U : Set (Fin 2 → ℝ)}

/-- The derivative along the `i`-th coordinate line of a function differentiable at `t`. -/
theorem coordDeriv_hasDerivAt_update {F : (Fin 2 → ℝ) → ℝ} {t : Fin 2 → ℝ}
    (hF : DifferentiableAt ℝ F t) (i : Fin 2) :
    HasDerivAt (fun τ => F (Function.update t i τ)) (coordDeriv i F t) (t i) := by
  have hl : HasDerivAt (fun τ : ℝ => Function.update t i τ) (Pi.single i 1) (t i) := by
    refine hasDerivAt_pi.2 fun j => ?_
    by_cases hj : j = i
    · subst hj; simpa using hasDerivAt_id' (t j)
    · simpa [Function.update_of_ne hj, Pi.single_apply, hj] using hasDerivAt_const (t i) (t j)
  have hF' : HasFDerivAt F (fderiv ℝ F t) (Function.update t i (t i)) := by
    rw [Function.update_eq_self]; exact hF.hasFDerivAt
  exact hF'.comp_hasDerivAt (t i) hl

/-- `∂ᵢ(t₁ F) = t₁ ∂ᵢF + δᵢ₁ F`. -/
private theorem coordDeriv_coord_one_mul {F : (Fin 2 → ℝ) → ℝ} {t : Fin 2 → ℝ}
    (hF : DifferentiableAt ℝ F t) :
    coordDeriv 0 (fun t => t 1 * F t) t = t 1 * coordDeriv 0 F t ∧
      coordDeriv 1 (fun t => t 1 * F t) t = F t + t 1 * coordDeriv 1 F t := by
  have hd : DifferentiableAt ℝ (fun t : Fin 2 → ℝ => t 1 * F t) t :=
    ((differentiable_apply 1).differentiableAt).mul hF
  constructor
  · refine coordDeriv_eq_of_hasDerivAt 0 hd ?_
    simpa using (coordDeriv_hasDerivAt_update hF 0).const_mul (t 1)
  · refine coordDeriv_eq_of_hasDerivAt 1 hd ?_
    convert (hasDerivAt_id' (t 1)).mul (coordDeriv_hasDerivAt_update hF 1) using 1
    · funext τ; simp
    · simp [Function.update_eq_self]

private theorem continuousOn_line {G : (Fin 2 → ℝ) → ℝ} (hG : ContinuousOn G V) {x₀ : ℝ}
    {S : Set ℝ} (hS : ∀ s ∈ S, ![x₀, s] ∈ V) : ContinuousOn (fun s => G ![x₀, s]) S :=
  hG.comp (by fun_prop) fun s hs => hS s hs

private theorem continuousOn_coordDeriv (hV : IsOpen V) {G : (Fin 2 → ℝ) → ℝ}
    (hG : ContDiffOn ℝ 1 G V) (i : Fin 2) : ContinuousOn (coordDeriv i G) V :=
  (hG.continuousOn_fderiv_of_isOpen hV le_rfl).clm_apply continuousOn_const

private theorem hasDerivAt_line_one' (hV : IsOpen V) {G : (Fin 2 → ℝ) → ℝ}
    (hG : ContDiffOn ℝ 1 G V) {x₀ s : ℝ} (hs : ![x₀, s] ∈ V) :
    HasDerivAt (fun y => G ![x₀, y]) (coordDeriv 1 G ![x₀, s]) s := by
  have h := hasDerivAt_line_one ((hG.contDiffAt (hV.mem_nhds hs)).differentiableAt one_ne_zero)
  simpa using h

/-- **[CPSS14, Theorem 3, proof], p. 8**: for `A`, `B` solving the Vekua system
`t (∂ₓ₀A − ∂ₜB) = 2N B`, `∂ₓ₀B + ∂ₜA = 0` along the segments from `(x₀, c)` to `(x₀, r)`,
`∂ₓ₀I₁ − ∂ᵣI₂ = −c (r² − c²)^{N−1} B(x₀, c)` and `∂ᵣI₁ + ∂ₓ₀I₂ = r (r² − c²)^{N−1} A(x₀, c)`. -/
theorem vekuaIntegral_cauchyRiemann (hN : 1 ≤ N) (hV : IsOpen V) (hA : ContDiffOn ℝ 1 A V)
    (hB : ContDiffOn ℝ 1 B V) (hU : IsOpen U)
    (hUV : ∀ t ∈ U, ∀ s ∈ uIcc c (t 1), ![t 0, s] ∈ V)
    (h₁ : ∀ t ∈ U, ∀ s ∈ uIcc c (t 1),
      s * (coordDeriv 0 A ![t 0, s] - coordDeriv 1 B ![t 0, s]) = 2 * N * B ![t 0, s])
    (h₂ : ∀ t ∈ U, ∀ s ∈ uIcc c (t 1), coordDeriv 0 B ![t 0, s] + coordDeriv 1 A ![t 0, s] = 0)
    {t : Fin 2 → ℝ} (ht : t ∈ U) :
    coordDeriv 0 (vekuaIntegralA N c A) t - coordDeriv 1 (vekuaIntegralB N c B) t =
        -c * (t 1 ^ 2 - c ^ 2) ^ (N - 1) * B ![t 0, c] ∧
      coordDeriv 1 (vekuaIntegralA N c A) t + coordDeriv 0 (vekuaIntegralB N c B) t =
        t 1 * (t 1 ^ 2 - c ^ 2) ^ (N - 1) * A ![t 0, c] := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  obtain ⟨-, hA0, hA1⟩ := contDiffOn_vekuaIntegralA (N := n + 1) hV hA hU hUV
  obtain ⟨hBc, hB0, hB1⟩ := contDiffOn_vekuaIntegralB' (N := n + 1) hV hB hU hUV
  have hBd : DifferentiableAt ℝ (vekuaIntegralB' (n + 1) c B) t :=
    (hBc.contDiffAt (hU.mem_nhds ht)).differentiableAt one_ne_zero
  obtain ⟨hP0, hP1⟩ := coordDeriv_coord_one_mul hBd
  have eB : vekuaIntegralB (n + 1) c B = fun t => t 1 * vekuaIntegralB' (n + 1) c B t := rfl
  rw [eB, hP0, hP1, hA0 t ht, hA1 t ht, hB0 t ht, hB1 t ht]
  simp only [vekuaIntegralB', Nat.add_sub_cancel]
  set r := t 1
  set x₀ := t 0
  have hseg : ∀ s ∈ uIcc c r, ![x₀, s] ∈ V := hUV t ht
  have ca := continuousOn_line hA.continuousOn hseg
  have cb := continuousOn_line hB.continuousOn hseg
  have ca0 := continuousOn_line (continuousOn_coordDeriv hV hA 0) hseg
  have ca1 := continuousOn_line (continuousOn_coordDeriv hV hA 1) hseg
  have cb0 := continuousOn_line (continuousOn_coordDeriv hV hB 0) hseg
  have cb1 := continuousOn_line (continuousOn_coordDeriv hV hB 1) hseg
  have hpoly : ∀ (k : ℕ) (q : ℝ → ℝ), ContinuousOn q (uIcc c r) →
      IntervalIntegrable (fun s => s ^ k * (r ^ 2 - s ^ 2) ^ n * q s) MeasureTheory.volume c r ∧
      IntervalIntegrable (fun s => s ^ k * (r ^ 2 - s ^ 2) ^ (n - 1) * q s)
        MeasureTheory.volume c r := fun k q hq =>
    ⟨((by fun_prop : Continuous fun s : ℝ => s ^ k * (r ^ 2 - s ^ 2) ^ n).continuousOn.mul
        hq).intervalIntegrable,
      ((by fun_prop : Continuous fun s : ℝ => s ^ k * (r ^ 2 - s ^ 2) ^ (n - 1)).continuousOn.mul
        hq).intervalIntegrable⟩
  constructor
  · -- integration by parts against `u(s) = s (r² − s²)ⁿ`
    have ibp := integral_mul_deriv_eq_deriv_mul (a := c) (b := r)
      (u := fun s => s * (r ^ 2 - s ^ 2) ^ n)
      (u' := fun s => (r ^ 2 - s ^ 2) ^ n - 2 * n * (s ^ 2 * (r ^ 2 - s ^ 2) ^ (n - 1)))
      (v := fun s => B ![x₀, s]) (v' := fun s => coordDeriv 1 B ![x₀, s])
      (fun s _ => by
        have h := (hasDerivAt_id' s).mul (((hasDerivAt_pow 2 s).const_sub (r ^ 2)).pow n)
        convert h using 1
        rcases n with _ | n
        · simp
        · simp only [Nat.add_sub_cancel, Nat.reduceSub, pow_one, Pi.pow_apply]; push_cast; ring)
      (fun s hs => hasDerivAt_line_one' hV hB (hseg s hs))
      ((by fun_prop : Continuous fun s : ℝ =>
        (r ^ 2 - s ^ 2) ^ n - 2 * n * (s ^ 2 * (r ^ 2 - s ^ 2) ^ (n - 1))).intervalIntegrable _ _)
      (cb1.intervalIntegrable)
    have e1 : ∫ s in c..r, s * (r ^ 2 - s ^ 2) ^ n * coordDeriv 0 A ![x₀, s] =
        ∫ s in c..r, (s * (r ^ 2 - s ^ 2) ^ n * coordDeriv 1 B ![x₀, s] +
          2 * (n + 1 : ℕ) * ((r ^ 2 - s ^ 2) ^ n * B ![x₀, s])) := by
      refine integral_congr fun s hs => ?_
      have := h₁ t ht s hs
      push_cast at this ⊢
      linear_combination (r ^ 2 - s ^ 2) ^ n * this
    rw [e1, integral_add ((hpoly 1 _ cb1).1.congr (fun s _ => by ring)) ?_,
      integral_const_mul, ibp]
    swap
    · exact ((hpoly 0 _ cb).1.congr (fun s _ => by ring)).const_mul _
    have hBt : B t = B ![x₀, r] := by simp only [x₀, r, vec_zero_one]
    have hi : ∀ q : ℝ → ℝ, Continuous q →
        IntervalIntegrable (fun x => q x * B ![x₀, x]) MeasureTheory.volume c r :=
      fun q hq => (hq.continuousOn.mul cb).intervalIntegrable
    have key : (∫ x in c..r, ((r ^ 2 - x ^ 2) ^ n - 2 * n * (x ^ 2 * (r ^ 2 - x ^ 2) ^ (n - 1))) *
          B ![x₀, x]) - 2 * (n + 1 : ℕ) * (∫ x in c..r, (r ^ 2 - x ^ 2) ^ n * B ![x₀, x]) +
        (∫ x in c..r, (r ^ 2 - x ^ 2) ^ n * B ![x₀, x]) +
        r * ∫ x in c..r, 2 * n * r * (r ^ 2 - x ^ 2) ^ (n + 1 - 2) * B ![x₀, x] = 0 := by
      rw [← integral_const_mul, ← integral_const_mul, ← integral_sub (hi _ (by fun_prop))
        ((hi _ (by fun_prop)).const_mul _), ← integral_add ((hi _ (by fun_prop)).sub
        ((hi _ (by fun_prop)).const_mul _)) (hi _ (by fun_prop)), ← integral_add
        (((hi _ (by fun_prop)).sub ((hi _ (by fun_prop)).const_mul _)).add (hi _ (by fun_prop)))
        ((hi (fun x => 2 * n * r * (r ^ 2 - x ^ 2) ^ (n + 1 - 2)) (by fun_prop)).const_mul _)]
      rw [← integral_zero (a := c) (b := r) (μ := MeasureTheory.volume)]
      refine integral_congr fun x _ => ?_
      rcases n with _ | n
      · simp; ring
      · simp only [Nat.add_sub_cancel, show n + 1 + 1 - 2 = n by omega]; push_cast; ring
    rw [hBt]
    linear_combination -key
  · have ibp := integral_mul_deriv_eq_deriv_mul (a := c) (b := r)
      (u := fun s => (r ^ 2 - s ^ 2) ^ n)
      (u' := fun s => -(2 * n * (s * (r ^ 2 - s ^ 2) ^ (n - 1))))
      (v := fun s => A ![x₀, s]) (v' := fun s => coordDeriv 1 A ![x₀, s])
      (fun s _ => by
        have h := ((hasDerivAt_pow 2 s).const_sub (r ^ 2)).pow n
        convert h using 1
        simp only [Nat.reduceSub, pow_one]; push_cast; ring)
      (fun s hs => hasDerivAt_line_one' hV hA (hseg s hs))
      ((by fun_prop : Continuous fun s : ℝ =>
        -(2 * n * (s * (r ^ 2 - s ^ 2) ^ (n - 1)))).intervalIntegrable _ _)
      (ca1.intervalIntegrable)
    have e2 : ∫ s in c..r, (r ^ 2 - s ^ 2) ^ n * coordDeriv 0 B ![x₀, s] =
        -∫ s in c..r, (r ^ 2 - s ^ 2) ^ n * coordDeriv 1 A ![x₀, s] := by
      rw [← integral_neg]
      refine integral_congr fun s hs => ?_
      linear_combination (r ^ 2 - s ^ 2) ^ n * h₂ t ht s hs
    rw [e2, ibp]
    have hAt : A t = A ![x₀, r] := by simp only [x₀, r, vec_zero_one]
    have hi : ∀ q : ℝ → ℝ, Continuous q →
        IntervalIntegrable (fun x => q x * A ![x₀, x]) MeasureTheory.volume c r :=
      fun q hq => (hq.continuousOn.mul ca).intervalIntegrable
    have key : (∫ s in c..r, s * (2 * n * r * (r ^ 2 - s ^ 2) ^ (n + 1 - 2)) * A ![x₀, s]) +
        r * ∫ s in c..r, -(2 * n * (s * (r ^ 2 - s ^ 2) ^ (n - 1))) * A ![x₀, s] = 0 := by
      rw [← integral_const_mul, ← integral_add
        (hi (fun s => s * (2 * n * r * (r ^ 2 - s ^ 2) ^ (n + 1 - 2))) (by fun_prop))
        ((hi _ (by fun_prop)).const_mul _)]
      rw [← integral_zero (a := c) (b := r) (μ := MeasureTheory.volume)]
      refine integral_congr fun x _ => ?_
      rcases n with _ | n
      · simp
      · simp only [Nat.add_sub_cancel, show n + 1 + 1 - 2 = n by omega]; push_cast; ring
    rw [hAt]
    linear_combination key

end Displays

/-! ## The candidates (8), (9) -/

/-- **[CPSS14, Theorem 3], p. 7**: `K_N = 1/(2N ((2N − 2)!!)²)`. -/
def inverseFueterConst (N : ℕ) : ℝ := 1 / (2 * N * ((2 * N - 2)‼ : ℝ) ^ 2)

/-- **[CPSS14, (8)], p. 7**: `u(x₀, r) = K_N I₁(x₀, r) + ∑_{j<N} αⱼ(x₀) r^{2j}`. -/
def inverseFueterRe (N : ℕ) (c : ℝ) (A : (Fin 2 → ℝ) → ℝ) (α : ℕ → ℝ → ℝ)
    (t : Fin 2 → ℝ) : ℝ :=
  inverseFueterConst N * vekuaIntegralA N c A t + ∑ j ∈ Finset.range N, α j (t 0) * t 1 ^ (2 * j)

/-- **[CPSS14, (9)], p. 7**: `v(x₀, r) = K_N I₂(x₀, r) + ∑_{j<N} βⱼ(x₀) r^{2j+1}`. -/
def inverseFueterIm (N : ℕ) (c : ℝ) (B : (Fin 2 → ℝ) → ℝ) (β : ℕ → ℝ → ℝ)
    (t : Fin 2 → ℝ) : ℝ :=
  inverseFueterConst N * vekuaIntegralB N c B t +
    ∑ j ∈ Finset.range N, β j (t 0) * t 1 ^ (2 * j + 1)

section Candidates

variable {N : ℕ} {c : ℝ} {A B : (Fin 2 → ℝ) → ℝ} {V U : Set (Fin 2 → ℝ)}

/-- The polynomial part `∑ⱼ γⱼ(t₀) t₁^{e(j)}`: differentiable, with its partial derivatives. -/
private theorem polyPart_facts {γ : ℕ → ℝ → ℝ} (e : ℕ → ℕ) {t : Fin 2 → ℝ}
    (hγ : ∀ j < N, DifferentiableAt ℝ (γ j) (t 0)) :
    DifferentiableAt ℝ (fun t : Fin 2 → ℝ => ∑ j ∈ Finset.range N, γ j (t 0) * t 1 ^ e j) t ∧
      coordDeriv 0 (fun t : Fin 2 → ℝ => ∑ j ∈ Finset.range N, γ j (t 0) * t 1 ^ e j) t =
        ∑ j ∈ Finset.range N, deriv (γ j) (t 0) * t 1 ^ e j ∧
      coordDeriv 1 (fun t : Fin 2 → ℝ => ∑ j ∈ Finset.range N, γ j (t 0) * t 1 ^ e j) t =
        ∑ j ∈ Finset.range N, γ j (t 0) * (e j * t 1 ^ (e j - 1)) := by
  have hd : DifferentiableAt ℝ (fun t : Fin 2 → ℝ => ∑ j ∈ Finset.range N, γ j (t 0) * t 1 ^ e j)
      t := by
    have : ∀ j ∈ Finset.range N, DifferentiableAt ℝ (fun t : Fin 2 → ℝ => γ j (t 0) * t 1 ^ e j)
        t := fun j hj => by
      have h0 : DifferentiableAt ℝ (fun t : Fin 2 → ℝ => γ j (t 0)) t :=
        (hγ j (Finset.mem_range.1 hj)).comp t (differentiable_apply 0).differentiableAt
      exact h0.mul ((differentiable_apply 1).differentiableAt.pow _)
    simpa using DifferentiableAt.fun_sum this
  refine ⟨hd, coordDeriv_eq_of_hasDerivAt 0 hd ?_, coordDeriv_eq_of_hasDerivAt 1 hd ?_⟩
  · have : ∀ j ∈ Finset.range N, HasDerivAt (fun τ => γ j τ * t 1 ^ e j)
        (deriv (γ j) (t 0) * t 1 ^ e j) (t 0) := fun j hj =>
      ((hγ j (Finset.mem_range.1 hj)).hasDerivAt).mul_const _
    simpa using HasDerivAt.fun_sum this
  · have : ∀ j ∈ Finset.range N, HasDerivAt (fun τ => γ j (t 0) * τ ^ e j)
        (γ j (t 0) * (e j * t 1 ^ (e j - 1))) (t 1) := fun j _ =>
      (hasDerivAt_pow _ _).const_mul _
    simpa using HasDerivAt.fun_sum this

/-- **[CPSS14, Theorem 3, proof], pp. 8–9**: for `A`, `B` solving the Vekua system along the
segments and `αⱼ`, `βⱼ` differentiable, `u`, `v` of (8), (9) are differentiable and
`∂ₓ₀u − ∂ᵣv = ∑_{j<N} (αⱼ' − (2j + 1)βⱼ) r^{2j} − K_N c (r² − c²)^{N−1} B(x₀, c)`,
`∂ᵣu + ∂ₓ₀v = ∑_{j<N−1} (βⱼ' + 2(j + 1)α_{j+1}) r^{2j+1} + β_{N−1}' r^{2N−1}
  + K_N r (r² − c²)^{N−1} A(x₀, c)`. -/
theorem inverseFueter_cauchyRiemann_eq (hN : 1 ≤ N) (hV : IsOpen V) (hA : ContDiffOn ℝ 1 A V)
    (hB : ContDiffOn ℝ 1 B V) (hU : IsOpen U)
    (hUV : ∀ t ∈ U, ∀ s ∈ uIcc c (t 1), ![t 0, s] ∈ V)
    (h₁ : ∀ t ∈ U, ∀ s ∈ uIcc c (t 1),
      s * (coordDeriv 0 A ![t 0, s] - coordDeriv 1 B ![t 0, s]) = 2 * N * B ![t 0, s])
    (h₂ : ∀ t ∈ U, ∀ s ∈ uIcc c (t 1), coordDeriv 0 B ![t 0, s] + coordDeriv 1 A ![t 0, s] = 0)
    {α β : ℕ → ℝ → ℝ} {t : Fin 2 → ℝ} (ht : t ∈ U)
    (hα : ∀ j < N, DifferentiableAt ℝ (α j) (t 0))
    (hβ : ∀ j < N, DifferentiableAt ℝ (β j) (t 0)) :
    DifferentiableAt ℝ (inverseFueterRe N c A α) t ∧
      DifferentiableAt ℝ (inverseFueterIm N c B β) t ∧
      coordDeriv 0 (inverseFueterRe N c A α) t - coordDeriv 1 (inverseFueterIm N c B β) t =
        ∑ j ∈ Finset.range N, (deriv (α j) (t 0) - (2 * j + 1) * β j (t 0)) * t 1 ^ (2 * j) -
          inverseFueterConst N * c * (t 1 ^ 2 - c ^ 2) ^ (N - 1) * B ![t 0, c] ∧
      coordDeriv 1 (inverseFueterRe N c A α) t + coordDeriv 0 (inverseFueterIm N c B β) t =
        ∑ j ∈ Finset.range (N - 1),
            (deriv (β j) (t 0) + 2 * (j + 1) * α (j + 1) (t 0)) * t 1 ^ (2 * j + 1) +
          deriv (β (N - 1)) (t 0) * t 1 ^ (2 * N - 1) +
          inverseFueterConst N * t 1 * (t 1 ^ 2 - c ^ 2) ^ (N - 1) * A ![t 0, c] := by
  obtain ⟨hIA, -, -⟩ := contDiffOn_vekuaIntegralA (N := N) hV hA hU hUV
  obtain ⟨hIB', -, -⟩ := contDiffOn_vekuaIntegralB' (N := N) hV hB hU hUV
  have dA : DifferentiableAt ℝ (vekuaIntegralA N c A) t :=
    (hIA.contDiffAt (hU.mem_nhds ht)).differentiableAt one_ne_zero
  have dB : DifferentiableAt ℝ (vekuaIntegralB N c B) t :=
    ((differentiable_apply 1).differentiableAt).mul
      ((hIB'.contDiffAt (hU.mem_nhds ht)).differentiableAt one_ne_zero)
  obtain ⟨pα, pα0, pα1⟩ := polyPart_facts (fun j => 2 * j) hα
  obtain ⟨pβ, pβ0, pβ1⟩ := polyPart_facts (fun j => 2 * j + 1) hβ
  have eu : inverseFueterRe N c A α = fun t => inverseFueterConst N * vekuaIntegralA N c A t +
      ∑ j ∈ Finset.range N, α j (t 0) * t 1 ^ (2 * j) := rfl
  have ev : inverseFueterIm N c B β = fun t => inverseFueterConst N * vekuaIntegralB N c B t +
      ∑ j ∈ Finset.range N, β j (t 0) * t 1 ^ (2 * j + 1) := rfl
  have du : DifferentiableAt ℝ (inverseFueterRe N c A α) t := by
    rw [eu]; exact (dA.const_mul _).add pα
  have dv : DifferentiableAt ℝ (inverseFueterIm N c B β) t := by
    rw [ev]; exact (dB.const_mul _).add pβ
  have lin : ∀ (F G : (Fin 2 → ℝ) → ℝ) (i : Fin 2), DifferentiableAt ℝ F t →
      DifferentiableAt ℝ G t → coordDeriv i (fun t => inverseFueterConst N * F t + G t) t =
        inverseFueterConst N * coordDeriv i F t + coordDeriv i G t := fun F G i hF hG => by
    simp only [coordDeriv]
    rw [fderiv_fun_add (hF.const_mul _) hG, fderiv_const_mul hF]
    simp
  obtain ⟨d1, d2⟩ := vekuaIntegral_cauchyRiemann hN hV hA hB hU hUV h₁ h₂ ht
  refine ⟨du, dv, ?_, ?_⟩
  · rw [eu, ev, lin _ _ _ dA pα, lin _ _ _ dB pβ, pα0, pβ1]
    have : inverseFueterConst N * coordDeriv 0 (vekuaIntegralA N c A) t +
        ∑ j ∈ Finset.range N, deriv (α j) (t 0) * t 1 ^ (2 * j) -
        (inverseFueterConst N * coordDeriv 1 (vekuaIntegralB N c B) t +
          ∑ j ∈ Finset.range N, β j (t 0) * (((2 * j + 1 : ℕ) : ℝ) * t 1 ^ (2 * j + 1 - 1))) =
        inverseFueterConst N * (coordDeriv 0 (vekuaIntegralA N c A) t -
          coordDeriv 1 (vekuaIntegralB N c B) t) +
        ∑ j ∈ Finset.range N, (deriv (α j) (t 0) - (2 * j + 1) * β j (t 0)) * t 1 ^ (2 * j) := by
      rw [mul_sub]
      simp only [sub_mul, Finset.sum_sub_distrib, Nat.add_sub_cancel]
      push_cast
      have : ∑ j ∈ Finset.range N, β j (t 0) * ((2 * j + 1) * t 1 ^ (2 * j)) =
          ∑ j ∈ Finset.range N, (2 * j + 1) * β j (t 0) * t 1 ^ (2 * j) :=
        Finset.sum_congr rfl fun j _ => by ring
      rw [this]; ring
    rw [this, d1]; ring
  · rw [eu, ev, lin _ _ _ dA pα, lin _ _ _ dB pβ, pα1, pβ0]
    obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    rw [Finset.sum_range_succ' (fun j => α j (t 0) * (((2 * j : ℕ) : ℝ) * t 1 ^ (2 * j - 1))),
      Finset.sum_range_succ (fun j => deriv (β j) (t 0) * t 1 ^ (2 * j + 1))]
    have hsum : ∑ j ∈ Finset.range n, α (j + 1) (t 0) * (((2 * (j + 1) : ℕ) : ℝ) *
        t 1 ^ (2 * (j + 1) - 1)) + ∑ j ∈ Finset.range n, deriv (β j) (t 0) * t 1 ^ (2 * j + 1) =
        ∑ j ∈ Finset.range n,
          (deriv (β j) (t 0) + 2 * (j + 1) * α (j + 1) (t 0)) * t 1 ^ (2 * j + 1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [show 2 * (j + 1) - 1 = 2 * j + 1 by omega]; push_cast; ring
    have e2 : 2 * (n + 1) - 1 = 2 * n + 1 := by omega
    rw [e2]
    simp only [Nat.add_sub_cancel] at d2
    linear_combination hsum + inverseFueterConst (n + 1) * d2

end Candidates

/-! ## The Cauchy–Riemann equations and (10)–(12) -/

section System

/-- A polynomial `∑_{j<N} dⱼ r^{2j+e}` vanishing on an infinite set has all `dⱼ = 0`. -/
theorem eq_zero_of_sum_pow_eq_zero {N e : ℕ} {d : ℕ → ℝ} {S : Set ℝ} (hS : S.Infinite)
    (h : ∀ r ∈ S, ∑ j ∈ Finset.range N, d j * r ^ (2 * j + e) = 0) : ∀ j < N, d j = 0 := by
  classical
  set p : _root_.Polynomial ℝ := ∑ j ∈ Finset.range N, _root_.Polynomial.C (d j) * _root_.Polynomial.X ^ (2 * j + e)
  have hp : p = 0 := _root_.Polynomial.eq_zero_of_infinite_isRoot p (hS.mono fun r hr => by
    simp [p, _root_.Polynomial.eval_finsetSum, h r hr])
  intro i hi
  have := congrArg (fun q : _root_.Polynomial ℝ => q.coeff (2 * i + e)) hp
  simp only [p, _root_.Polynomial.finsetSum_coeff, _root_.Polynomial.coeff_C_mul_X_pow,
    _root_.Polynomial.coeff_zero] at this
  rw [Finset.sum_eq_single i (fun j _ hj => by rw [ite_eq_right (by omega)])
    (fun h => absurd (Finset.mem_range.2 hi) h), ite_eq_left rfl] at this
  exact this

/-- `c (r² − c²)^{N−1} = ∑_{j<N} (−1)^{N−j−1} C(N−1, j) c^{2(N−j)−1} r^{2j}`. -/
theorem mul_sq_sub_sq_pow_eq_sum {N : ℕ} (hN : 1 ≤ N) (c r : ℝ) :
    c * (r ^ 2 - c ^ 2) ^ (N - 1) = ∑ j ∈ Finset.range N,
      (-1) ^ (N - j - 1) * ((N - 1).choose j : ℝ) * c ^ (2 * (N - j) - 1) * r ^ (2 * j) := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  rw [Nat.add_sub_cancel, sub_eq_add_neg, add_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  obtain ⟨k, rfl⟩ : ∃ k, n = j + k := ⟨n - j, by have := Finset.mem_range.1 hj; omega⟩
  rw [show j + k + 1 - j - 1 = k by omega, show 2 * (j + k + 1 - j) - 1 = 2 * k + 1 by omega,
    show j + k - j = k by omega, neg_pow, ← pow_mul]
  ring

/-- `r (r² − c²)^{N−1} = ∑_{j<N} (−1)^{N−j−1} C(N−1, j) c^{2(N−j−1)} r^{2j+1}`. -/
theorem mul_sq_sub_sq_pow_eq_sum' {N : ℕ} (hN : 1 ≤ N) (c r : ℝ) :
    r * (r ^ 2 - c ^ 2) ^ (N - 1) = ∑ j ∈ Finset.range N,
      (-1) ^ (N - j - 1) * ((N - 1).choose j : ℝ) * c ^ (2 * (N - j - 1)) * r ^ (2 * j + 1) := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  rw [Nat.add_sub_cancel, sub_eq_add_neg, add_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  obtain ⟨k, rfl⟩ : ∃ k, n = j + k := ⟨n - j, by have := Finset.mem_range.1 hj; omega⟩
  rw [show j + k + 1 - j - 1 = k by omega, show j + k - j = k by omega, neg_pow, ← pow_mul]
  ring

variable {N : ℕ} {c : ℝ} {A B : (Fin 2 → ℝ) → ℝ} {V U : Set (Fin 2 → ℝ)}

/-- **[CPSS14, Theorem 3, proof], p. 9**: `u`, `v` of (8), (9) satisfy the Cauchy–Riemann
equations on `U` exactly when the coefficients solve (10)–(12):
`αⱼ' − (2j + 1)βⱼ = (−1)^{N−j−1} K_N C(N−1, j) c^{2(N−j)−1} B(x₀, c)`, `j < N`,
`βⱼ' + 2(j + 1)α_{j+1} = (−1)^{N−j} K_N C(N−1, j) c^{2(N−j−1)} A(x₀, c)`, `j < N − 1`,
`β_{N−1}' = −K_N A(x₀, c)`. -/
theorem inverseFueter_cauchyRiemann_iff (hN : 1 ≤ N) (hV : IsOpen V) (hA : ContDiffOn ℝ 1 A V)
    (hB : ContDiffOn ℝ 1 B V) (hU : IsOpen U)
    (hUV : ∀ t ∈ U, ∀ s ∈ uIcc c (t 1), ![t 0, s] ∈ V)
    (h₁ : ∀ t ∈ U, ∀ s ∈ uIcc c (t 1),
      s * (coordDeriv 0 A ![t 0, s] - coordDeriv 1 B ![t 0, s]) = 2 * N * B ![t 0, s])
    (h₂ : ∀ t ∈ U, ∀ s ∈ uIcc c (t 1), coordDeriv 0 B ![t 0, s] + coordDeriv 1 A ![t 0, s] = 0)
    {α β : ℕ → ℝ → ℝ} (hα : ∀ j < N, ∀ t ∈ U, DifferentiableAt ℝ (α j) (t 0))
    (hβ : ∀ j < N, ∀ t ∈ U, DifferentiableAt ℝ (β j) (t 0)) :
    (∀ t ∈ U, coordDeriv 0 (inverseFueterRe N c A α) t -
          coordDeriv 1 (inverseFueterIm N c B β) t = 0 ∧
        coordDeriv 1 (inverseFueterRe N c A α) t +
          coordDeriv 0 (inverseFueterIm N c B β) t = 0) ↔
      ∀ t ∈ U, (∀ j < N, deriv (α j) (t 0) - (2 * j + 1) * β j (t 0) =
          (-1) ^ (N - j - 1) * inverseFueterConst N * ((N - 1).choose j : ℝ) *
            c ^ (2 * (N - j) - 1) * B ![t 0, c]) ∧
        (∀ j < N - 1, deriv (β j) (t 0) + 2 * (j + 1) * α (j + 1) (t 0) =
          (-1) ^ (N - j) * inverseFueterConst N * ((N - 1).choose j : ℝ) *
            c ^ (2 * (N - j - 1)) * A ![t 0, c]) ∧
        deriv (β (N - 1)) (t 0) = -inverseFueterConst N * A ![t 0, c] := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  set K := inverseFueterConst (n + 1)
  have disp := fun t (ht : t ∈ U) => inverseFueter_cauchyRiemann_eq hN hV hA hB hU hUV h₁ h₂ ht
    (α := α) (β := β) (fun j hj => hα j hj t ht) (fun j hj => hβ j hj t ht)
  -- the defects as polynomials in `r`
  have first : ∀ t ∈ U, coordDeriv 0 (inverseFueterRe (n + 1) c A α) t -
      coordDeriv 1 (inverseFueterIm (n + 1) c B β) t = ∑ j ∈ Finset.range (n + 1),
        (deriv (α j) (t 0) - (2 * j + 1) * β j (t 0) - (-1) ^ (n + 1 - j - 1) * K *
          ((n + 1 - 1).choose j : ℝ) * c ^ (2 * (n + 1 - j) - 1) * B ![t 0, c]) *
            t 1 ^ (2 * j + 0) := fun t ht => by
    rw [(disp t ht).2.2.1, show K * c * (t 1 ^ 2 - c ^ 2) ^ (n + 1 - 1) * B ![t 0, c] =
      K * B ![t 0, c] * (c * (t 1 ^ 2 - c ^ 2) ^ (n + 1 - 1)) by ring,
      mul_sq_sub_sq_pow_eq_sum hN, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [add_zero]; ring
  set e : ℕ → ℝ → ℝ := fun j x₀ => if j < n then
      deriv (β j) x₀ + 2 * (j + 1) * α (j + 1) x₀ - (-1) ^ (n + 1 - j) * K *
        ((n + 1 - 1).choose j : ℝ) * c ^ (2 * (n + 1 - j - 1)) * A ![x₀, c]
    else deriv (β n) x₀ + K * A ![x₀, c] with he
  have second : ∀ t ∈ U, coordDeriv 1 (inverseFueterRe (n + 1) c A α) t +
      coordDeriv 0 (inverseFueterIm (n + 1) c B β) t =
        ∑ j ∈ Finset.range (n + 1), e j (t 0) * t 1 ^ (2 * j + 1) := fun t ht => by
    rw [(disp t ht).2.2.2, show K * t 1 * (t 1 ^ 2 - c ^ 2) ^ (n + 1 - 1) * A ![t 0, c] =
      K * A ![t 0, c] * (t 1 * (t 1 ^ 2 - c ^ 2) ^ (n + 1 - 1)) by ring,
      mul_sq_sub_sq_pow_eq_sum' hN, Finset.mul_sum, Finset.sum_range_succ _ n,
      Finset.sum_range_succ (fun j => e j (t 0) * t 1 ^ (2 * j + 1)) n]
    simp only [he, lt_irrefl, ite_false, Nat.add_sub_cancel, Nat.choose_self, Nat.cast_one]
    have hs : ∑ j ∈ Finset.range n, (if j < n then deriv (β j) (t 0) + 2 * (j + 1) *
        α (j + 1) (t 0) - (-1) ^ (n + 1 - j) * K * (n.choose j : ℝ) * c ^ (2 * (n + 1 - j - 1)) *
          A ![t 0, c] else deriv (β n) (t 0) + K * A ![t 0, c]) * t 1 ^ (2 * j + 1) =
        ∑ j ∈ Finset.range n, ((deriv (β j) (t 0) + 2 * (j + 1) * α (j + 1) (t 0)) *
          t 1 ^ (2 * j + 1) + K * A ![t 0, c] * ((-1) ^ (n + 1 - j - 1) * (n.choose j : ℝ) *
            c ^ (2 * (n + 1 - j - 1)) * t 1 ^ (2 * j + 1))) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [ite_eq_left (Finset.mem_range.1 hj)]
      obtain ⟨k, rfl⟩ : ∃ k, n = j + 1 + k := ⟨n - j - 1, by have := Finset.mem_range.1 hj; omega⟩
      rw [show j + 1 + k + 1 - j = k + 2 by omega, show k + 2 - 1 = k + 1 by omega]
      ring
    rw [hs, Finset.sum_add_distrib, show 2 * (n + 1) - 1 = 2 * n + 1 by omega,
      show n + 1 - n - 1 = 0 by omega]
    simp only [pow_zero, mul_zero]
    ring
  constructor
  · intro hcr t ht
    have hS : {r : ℝ | ![t 0, r] ∈ U}.Infinite := by
      have hmem : {r : ℝ | ![t 0, r] ∈ U} ∈ 𝓝 (t 1) := by
        refine (hU.preimage (by fun_prop : Continuous fun r : ℝ => (![t 0, r] : Fin 2 → ℝ))).mem_nhds ?_
        simp only [mem_preimage, vec_zero_one]; exact ht
      exact infinite_of_mem_nhds _ hmem
    have hz1 := eq_zero_of_sum_pow_eq_zero hS (N := n + 1) (e := 0) fun r hr => by
      have := first _ hr; simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at this
      rw [← this, (hcr _ hr).1]
    have hz2 := eq_zero_of_sum_pow_eq_zero hS (N := n + 1) (e := 1) fun r hr => by
      have := second _ hr; simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at this
      rw [← this, (hcr _ hr).2]
    refine ⟨fun j hj => sub_eq_zero.1 (hz1 j hj), fun j hj => ?_, ?_⟩
    · have := hz2 j (by omega)
      simp only [he, ite_eq_left (show j < n by omega)] at this
      rw [show n + 1 - j - 1 = n - j by omega] at this ⊢
      exact sub_eq_zero.1 this
    · have := hz2 n (by omega)
      simp only [he, lt_irrefl, ite_false] at this
      simp only [Nat.add_sub_cancel]
      linear_combination this
  · intro hsys t ht
    obtain ⟨s10, s11, s12⟩ := hsys t ht
    refine ⟨?_, ?_⟩
    · rw [first t ht]
      exact Finset.sum_eq_zero fun j hj => by
        rw [s10 j (Finset.mem_range.1 hj)]; ring
    · rw [second t ht]
      refine Finset.sum_eq_zero fun j hj => ?_
      by_cases hjn : j < n
      · simp only [he, ite_eq_left hjn]
        rw [s11 j (by omega), show n + 1 - j - 1 = n - j by omega]; ring
      · simp only [he, ite_eq_right hjn]
        simp only [Nat.add_sub_cancel] at s12
        rw [s12]; ring

end System

/-! ## Solving (10)–(12) -/

section Solve

variable {I : Set ℝ}

/-- `x ↦ ∫_{x₀}^x h`. -/
private def prim (x₀ : ℝ) (h : ℝ → ℝ) (x : ℝ) : ℝ := ∫ y in x₀..x, h y

private theorem hasDerivAt_prim (hI : IsOpen I) (hI' : I.OrdConnected) {x₀ : ℝ} (hx₀ : x₀ ∈ I)
    {h : ℝ → ℝ} (hh : ContinuousOn h I) {x : ℝ} (hx : x ∈ I) :
    HasDerivAt (prim x₀ h) (h x) x :=
  integral_hasDerivAt_right ((hh.mono (hI'.uIcc_subset hx₀ hx)).intervalIntegrable)
    (hh.stronglyMeasurableAtFilter hI x hx) (hh.continuousAt (hI.mem_nhds hx))

/-- The coefficients `(α_{N−1−i}, β_{N−1−i})`, solved from the top by integration. -/
private def coeffPairs (N : ℕ) (R S : ℕ → ℝ → ℝ) (T : ℝ → ℝ) (x₀ : ℝ) :
    ℕ → (ℝ → ℝ) × (ℝ → ℝ)
  | 0 => (prim x₀ fun x => R (N - 1) x + (2 * (N - 1 : ℕ) + 1) * prim x₀ T x, prim x₀ T)
  | i + 1 =>
    (prim x₀ fun x => R (N - 2 - i) x + (2 * (N - 2 - i : ℕ) + 1) *
        prim x₀ (fun y => S (N - 2 - i) y - 2 * ((N - 2 - i : ℕ) + 1) *
          (coeffPairs N R S T x₀ i).1 y) x,
      prim x₀ fun y => S (N - 2 - i) y - 2 * ((N - 2 - i : ℕ) + 1) *
        (coeffPairs N R S T x₀ i).1 y)

private theorem coeffPairs_facts (hI : IsOpen I) (hI' : I.OrdConnected) {x₀ : ℝ} (hx₀ : x₀ ∈ I)
    {N : ℕ} {R S : ℕ → ℝ → ℝ} {T : ℝ → ℝ} (hR : ∀ j, ContinuousOn (R j) I)
    (hS : ∀ j, ContinuousOn (S j) I) (hT : ContinuousOn T I) (i : ℕ) :
    ∀ x ∈ I, HasDerivAt (coeffPairs N R S T x₀ i).1
        (R (N - 1 - i) x + (2 * (N - 1 - i : ℕ) + 1) * (coeffPairs N R S T x₀ i).2 x) x ∧
      HasDerivAt (coeffPairs N R S T x₀ i).2 (if i = 0 then T x else
        S (N - 1 - i) x - 2 * ((N - 1 - i : ℕ) + 1) * (coeffPairs N R S T x₀ (i - 1)).1 x) x := by
  induction i with
  | zero =>
    intro x hx
    have hp := fun x (hx : x ∈ I) => hasDerivAt_prim hI hI' hx₀ hT hx
    have hc : ContinuousOn (prim x₀ T) I := fun y hy => (hp y hy).continuousAt.continuousWithinAt
    refine ⟨?_, by simpa [coeffPairs] using hp x hx⟩
    exact hasDerivAt_prim hI hI' hx₀
      (h := fun x => R (N - 1) x + (2 * (N - 1 : ℕ) + 1) * prim x₀ T x)
      ((hR (N - 1)).add (continuousOn_const.mul hc)) hx
  | succ i ih =>
    intro x hx
    have hc1 : ContinuousOn (coeffPairs N R S T x₀ i).1 I :=
      fun y hy => (ih y hy).1.continuousAt.continuousWithinAt
    have hβ := fun y (hy : y ∈ I) => hasDerivAt_prim hI hI' hx₀
      (h := fun y => S (N - 2 - i) y - 2 * ((N - 2 - i : ℕ) + 1) *
        (coeffPairs N R S T x₀ i).1 y)
      ((hS (N - 2 - i)).sub (continuousOn_const.mul hc1)) hy
    have hc2 : ContinuousOn (prim x₀ fun y => S (N - 2 - i) y - 2 * ((N - 2 - i : ℕ) + 1) *
        (coeffPairs N R S T x₀ i).1 y) I := fun y hy => (hβ y hy).continuousAt.continuousWithinAt
    have hα := hasDerivAt_prim hI hI' hx₀ (h := fun x => R (N - 2 - i) x +
      (2 * (N - 2 - i : ℕ) + 1) * prim x₀ (fun y => S (N - 2 - i) y - 2 * ((N - 2 - i : ℕ) + 1) *
        (coeffPairs N R S T x₀ i).1 y) x) ((hR (N - 2 - i)).add (continuousOn_const.mul hc2)) hx
    rw [show N - 1 - (i + 1) = N - 2 - i by omega]
    exact ⟨hα, by simpa [coeffPairs] using hβ x hx⟩

/-- **[CPSS14, Theorem 3], p. 7**: the system (10)–(12) has solutions on every open interval:
for continuous right-hand sides `Rⱼ`, `Sⱼ`, `T` there are differentiable `αⱼ`, `βⱼ` with
`αⱼ' − (2j + 1)βⱼ = Rⱼ` (`j < N`), `βⱼ' + 2(j + 1)α_{j+1} = Sⱼ` (`j < N − 1`), `β_{N−1}' = T`. -/
theorem exists_inverseFueterCoeff (hI : IsOpen I) (hI' : I.OrdConnected) (hne : I.Nonempty)
    (N : ℕ) {R S : ℕ → ℝ → ℝ} {T : ℝ → ℝ} (hR : ∀ j, ContinuousOn (R j) I)
    (hS : ∀ j, ContinuousOn (S j) I) (hT : ContinuousOn T I) :
    ∃ α β : ℕ → ℝ → ℝ, (∀ j < N, DifferentiableOn ℝ (α j) I) ∧
      (∀ j < N, DifferentiableOn ℝ (β j) I) ∧ ∀ x ∈ I,
        (∀ j < N, deriv (α j) x - (2 * j + 1) * β j x = R j x) ∧
        (∀ j < N - 1, deriv (β j) x + 2 * (j + 1) * α (j + 1) x = S j x) ∧
        deriv (β (N - 1)) x = T x := by
  obtain ⟨x₀, hx₀⟩ := hne
  have F := coeffPairs_facts hI hI' hx₀ hR hS hT (N := N)
  refine ⟨fun j => (coeffPairs N R S T x₀ (N - 1 - j)).1,
    fun j => (coeffPairs N R S T x₀ (N - 1 - j)).2,
    fun j _ x hx => (F _ x hx).1.differentiableAt.differentiableWithinAt,
    fun j _ x hx => (F _ x hx).2.differentiableAt.differentiableWithinAt, fun x hx => ?_⟩
  refine ⟨fun j hj => ?_, fun j hj => ?_, ?_⟩
  · rw [(F _ x hx).1.deriv, show N - 1 - (N - 1 - j) = j by omega]; ring
  · rw [(F _ x hx).2.deriv, ite_eq_right (by omega), show N - 1 - (N - 1 - j) = j by omega,
      show N - 1 - j - 1 = N - 1 - (j + 1) by omega]
    push_cast; ring
  · simpa using (F 0 x hx).2.deriv

end Solve

/-! ## The radial derivatives along the slices `x₀ = const` -/

section Slices

variable {Ξ : Set (Fin 2 → ℝ)}

/-- `(r⁻¹∂ᵣ)ʲ` on the plane is `(x⁻¹ d/dx)ʲ` on the slices `x₀ = const`: for `w` smooth on the
open `Ξ` off `t₁ = 0`, agreeing with `g` on an open interval `J` of the slice through `x₀`. -/
theorem invCoordDeriv_iterate_eq (hΞ : IsOpen Ξ) (h0 : ∀ t ∈ Ξ, t 1 ≠ 0)
    {w : (Fin 2 → ℝ) → ℝ} (hw : ContDiffOn ℝ ∞ w Ξ) {x₀ : ℝ} {J : Set ℝ} (hJ : IsOpen J)
    (hJΞ : ∀ y ∈ J, ![x₀, y] ∈ Ξ) {g : ℝ → ℝ} (hg : ∀ y ∈ J, w ![x₀, y] = g y) (j : ℕ) :
    ∀ y ∈ J, (invCoordDeriv 1)^[j] w ![x₀, y] = invDeriv^[j] g y := by
  induction j with
  | zero => exact hg
  | succ j ih =>
    intro y hy
    have hW := (contDiffOn_invCoordDeriv_iterate_planarLaplacian_iterate hΞ h0 hw j 0).1
    simp only [Function.iterate_zero, id] at hW
    have hd : DifferentiableAt ℝ ((invCoordDeriv 1)^[j] w) ![x₀, y] :=
      (hW.contDiffAt (hΞ.mem_nhds (hJΞ y hy))).differentiableAt (by simp)
    have hl := hasDerivAt_line_one hd
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hl
    have hev : (fun y' => (invCoordDeriv 1)^[j] w ![x₀, y']) =ᶠ[𝓝 y] invDeriv^[j] g :=
      Filter.eventually_of_mem (hJ.mem_nhds hy) ih
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', invCoordDeriv, invDeriv,
      ← (hl.congr_of_eventuallyEq hev.symm).deriv]
    simp

/-- `(∂ᵣ r⁻¹)ʲ` on the plane is `(d/dx x⁻¹)ʲ` on the slices `x₀ = const`. -/
theorem derivInvCoord_iterate_eq (hΞ : IsOpen Ξ) (h0 : ∀ t ∈ Ξ, t 1 ≠ 0)
    {w : (Fin 2 → ℝ) → ℝ} (hw : ContDiffOn ℝ ∞ w Ξ) {x₀ : ℝ} {J : Set ℝ} (hJ : IsOpen J)
    (hJΞ : ∀ y ∈ J, ![x₀, y] ∈ Ξ) {g : ℝ → ℝ} (hg : ∀ y ∈ J, w ![x₀, y] = g y) (j : ℕ) :
    ∀ y ∈ J, (derivInvCoord 1)^[j] w ![x₀, y] = derivInv^[j] g y := by
  induction j with
  | zero => exact hg
  | succ j ih =>
    intro y hy
    have hW := (contDiffOn_invCoordDeriv_iterate_planarLaplacian_iterate hΞ h0 hw j 0).2
    simp only [Function.iterate_zero, id] at hW
    have hW' : ContDiffOn ℝ ∞ (fun t => (derivInvCoord 1)^[j] w t / t 1) Ξ :=
      hW.div (by fun_prop : ContDiffOn ℝ ∞ (fun t : Fin 2 → ℝ => t 1) Ξ) h0
    have hd : DifferentiableAt ℝ (fun t => (derivInvCoord 1)^[j] w t / t 1) ![x₀, y] :=
      (hW'.contDiffAt (hΞ.mem_nhds (hJΞ y hy))).differentiableAt (by simp)
    have hl := hasDerivAt_line_one hd
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hl
    have hev : (fun y' => (derivInvCoord 1)^[j] w ![x₀, y'] / y') =ᶠ[𝓝 y]
        fun y' => derivInv^[j] g y' / y' :=
      Filter.eventually_of_mem (hJ.mem_nhds hy) fun y' hy' => by simp only [ih y' hy']
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', derivInvCoord, derivInv,
      ← (hl.congr_of_eventuallyEq hev.symm).deriv]

variable {N : ℕ} {c : ℝ} {A B : (Fin 2 → ℝ) → ℝ} {V : Set (Fin 2 → ℝ)}

/-- `(2N)!! = 2N (2N − 2)!!`, `N ≥ 1`. -/
theorem doubleFactorial_two_mul_eq (hN : 1 ≤ N) :
    ((2 * N)‼ : ℝ) = 2 * N * ((2 * N - 2)‼ : ℝ) := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  rw [show 2 * (n + 1) = 2 * n + 2 by ring, Nat.doubleFactorial_add_two,
    show 2 * n + 2 - 2 = 2 * n by omega]
  push_cast; ring

/-- An interval `(c, b)` through `t₁` inside the slice of `Ξ` at `x₀ = t₀`, with `[c, b]` inside
the slice of `V`. -/
private theorem exists_slice_interval (hΞ : IsOpen Ξ) (hΞc : ∀ t ∈ Ξ, c < t 1)
    (hseg : ∀ t ∈ Ξ, ∀ s ∈ Ioc c (t 1), ![t 0, s] ∈ Ξ)
    (hV : ∀ t ∈ Ξ, ∀ s ∈ Icc c (t 1), ![t 0, s] ∈ V) {t : Fin 2 → ℝ} (ht : t ∈ Ξ) :
    ∃ b, t 1 < b ∧ (∀ y ∈ Ioo c b, ![t 0, y] ∈ Ξ) ∧ ∀ y ∈ Icc c b, ![t 0, y] ∈ V := by
  have hmem : {y : ℝ | ![t 0, y] ∈ Ξ} ∈ 𝓝 (t 1) := by
    refine (hΞ.preimage (by fun_prop : Continuous fun y : ℝ => (![t 0, y] : Fin 2 → ℝ))).mem_nhds ?_
    simpa [vec_zero_one] using ht
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hmem
  refine ⟨t 1 + ε / 2, by linarith, fun y hy => ?_, fun y hy => ?_⟩
  · rcases le_or_gt y (t 1) with h | h
    · exact hseg t ht y ⟨hy.1, h⟩
    · exact hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hy.2])
  · rcases le_or_gt y (t 1) with h | h
    · exact hV t ht y ⟨hy.1, h⟩
    · have hyΞ : ![t 0, y] ∈ Ξ :=
        hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hy.2])
      have := hV _ hyΞ y ⟨(by have := hΞc _ hyΞ; simp at this; linarith), by simp⟩
      simpa using this

/-- **[CPSS14, Theorem 3, proof], p. 7**: a smooth `u` of the form (8) has
`(r⁻¹∂ᵣ)ᴺ u = A/(2N)!!` ([CPSS14, Lemma 1 and Theorem 2] on the slices `x₀ = const`). -/
theorem invCoordDeriv_iterate_inverseFueterRe (hN : 1 ≤ N) (hc : 0 ≤ c) (hΞ : IsOpen Ξ)
    (hΞc : ∀ t ∈ Ξ, c < t 1) (hseg : ∀ t ∈ Ξ, ∀ s ∈ Ioc c (t 1), ![t 0, s] ∈ Ξ)
    (hV : ∀ t ∈ Ξ, ∀ s ∈ Icc c (t 1), ![t 0, s] ∈ V) (hA : ContinuousOn A V)
    {α : ℕ → ℝ → ℝ} {u : (Fin 2 → ℝ) → ℝ} (hu : ContDiffOn ℝ ∞ u Ξ)
    (hue : EqOn u (inverseFueterRe N c A α) Ξ) {t : Fin 2 → ℝ} (ht : t ∈ Ξ) :
    (invCoordDeriv 1)^[N] u t = A t / ((2 * N)‼ : ℝ) := by
  obtain ⟨b, htb, hJ, hJV⟩ := exists_slice_interval hΞ hΞc hseg hV ht
  set f : ℝ → ℝ := fun s => A ![t 0, s] / ((2 * N)‼ : ℝ)
  have hf : ContinuousOn f (Icc c b) :=
    (hA.comp (by fun_prop) fun y hy => hJV y hy).div_const _
  have hcb : c < b := (hΞc t ht).trans htb
  set g : ℝ → ℝ := fun y => repeatedPhi f c N y + ∑ j ∈ Finset.range N, α j (t 0) * y ^ (2 * j)
    with hgd
  have hg : ∀ y ∈ Ioo c b, u ![t 0, y] = g y := fun y hy => by
    rw [hgd, hue (hJ y hy), inverseFueterRe]
    beta_reduce
    rw [repeatedPhi_eq ordConnected_Icc ⟨le_rfl, hcb.le⟩ hf hN
      (Ioo_subset_Icc_self hy)]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, vekuaIntegralA, inverseFueterConst, f]
    congr 1
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ => ?_
    rw [doubleFactorial_two_mul_eq hN]
    field_simp
  have h0 : ∀ t ∈ Ξ, t 1 ≠ 0 := fun t ht => ((hc.trans_lt (hΞc t ht))).ne'
  have hsl := invCoordDeriv_iterate_eq hΞ h0 hu isOpen_Ioo hJ hg N (t 1) ⟨hΞc t ht, htb⟩
  rw [vec_zero_one] at hsl
  rw [hsl, ((invDeriv_iterate_solution_iff hcb hf (fun h => (not_lt.2 hc) h.1) N).2
    ⟨fun j => α j (t 0), fun y _ => rfl⟩).2 ⟨hΞc t ht, htb⟩]
  simp [f, vec_zero_one]

/-- **[CPSS14, Theorem 3, proof], p. 7**: a smooth `v` of the form (9) has
`(∂ᵣ r⁻¹)ᴺ v = B/(2N)!!`. -/
theorem derivInvCoord_iterate_inverseFueterIm (hN : 1 ≤ N) (hc : 0 ≤ c) (hΞ : IsOpen Ξ)
    (hΞc : ∀ t ∈ Ξ, c < t 1) (hseg : ∀ t ∈ Ξ, ∀ s ∈ Ioc c (t 1), ![t 0, s] ∈ Ξ)
    (hV : ∀ t ∈ Ξ, ∀ s ∈ Icc c (t 1), ![t 0, s] ∈ V) (hB : ContinuousOn B V)
    {β : ℕ → ℝ → ℝ} {v : (Fin 2 → ℝ) → ℝ} (hv : ContDiffOn ℝ ∞ v Ξ)
    (hve : EqOn v (inverseFueterIm N c B β) Ξ) {t : Fin 2 → ℝ} (ht : t ∈ Ξ) :
    (derivInvCoord 1)^[N] v t = B t / ((2 * N)‼ : ℝ) := by
  obtain ⟨b, htb, hJ, hJV⟩ := exists_slice_interval hΞ hΞc hseg hV ht
  set f : ℝ → ℝ := fun s => B ![t 0, s] / ((2 * N)‼ : ℝ)
  have hf : ContinuousOn f (Icc c b) :=
    (hB.comp (by fun_prop) fun y hy => hJV y hy).div_const _
  have hcb : c < b := (hΞc t ht).trans htb
  set g : ℝ → ℝ := fun y => repeatedPsi f c N y +
    ∑ j ∈ Finset.range N, β j (t 0) * y ^ (2 * j + 1) with hgd
  have hg : ∀ y ∈ Ioo c b, v ![t 0, y] = g y := fun y hy => by
    rw [hgd, hve (hJ y hy), inverseFueterIm]
    beta_reduce
    rw [repeatedPsi_eq ordConnected_Icc ⟨le_rfl, hcb.le⟩ hf hN
      (Ioo_subset_Icc_self hy)]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, vekuaIntegralB, inverseFueterConst,
      f]
    congr 1
    rw [← mul_assoc, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ => ?_
    rw [doubleFactorial_two_mul_eq hN]
    field_simp
  have h0 : ∀ t ∈ Ξ, t 1 ≠ 0 := fun t ht => ((hc.trans_lt (hΞc t ht))).ne'
  have hsl := derivInvCoord_iterate_eq hΞ h0 hv isOpen_Ioo hJ hg N (t 1) ⟨hΞc t ht, htb⟩
  rw [vec_zero_one] at hsl
  rw [hsl, ((derivInv_iterate_solution_iff hcb hf (fun h => (not_lt.2 hc) h.1) N).2
    ⟨fun j => β j (t 0), fun y _ => rfl⟩).2 ⟨hΞc t ht, htb⟩]
  simp [f, vec_zero_one]

end Slices

/-! ## From the Cauchy–Riemann equations to a holomorphic function -/

section Holomorphic

open Complex

/-- The function `x₀ + ir ↦ u(x₀, r) + i v(x₀, r)` of a pair `u`, `v` on the plane. -/
def planePair (u v : (Fin 2 → ℝ) → ℝ) (z : ℂ) : ℂ :=
  (u ![z.re, z.im] : ℂ) + (v ![z.re, z.im] : ℂ) * I

/-- The set `{x₀ + ir : (x₀, r) ∈ U}`. -/
def planeSet (U : Set (Fin 2 → ℝ)) : Set ℂ := {z | ![z.re, z.im] ∈ U}

theorem planeToC_re_im (t : Fin 2 → ℝ) : ![(planeToC t).re, (planeToC t).im] = t := by
  simp [planeToC, vec_zero_one]

@[simp] theorem preimage_planeSet (U : Set (Fin 2 → ℝ)) : planeToC ⁻¹' planeSet U = U := by
  ext t; simp [planeSet, planeToC_re_im]

theorem isOpen_planeSet {U : Set (Fin 2 → ℝ)} (hU : IsOpen U) : IsOpen (planeSet U) :=
  hU.preimage (by fun_prop)

theorem holPlaneRe_planePair (u v : (Fin 2 → ℝ) → ℝ) (t : Fin 2 → ℝ) :
    holPlaneRe (planePair u v) t = u t := by
  simp [holPlaneRe, planePair, planeToC_re_im]

theorem holPlaneIm_planePair (u v : (Fin 2 → ℝ) → ℝ) (t : Fin 2 → ℝ) :
    holPlaneIm (planePair u v) t = v t := by
  simp [holPlaneIm, planePair, planeToC_re_im]

/-- **The Cauchy–Riemann equations make `u + iv` holomorphic**: for `u`, `v` real-differentiable
on `U` with `∂₀u = ∂₁v`, `∂₁u = −∂₀v`, `u + iv` is holomorphic on `{x₀ + ir : (x₀, r) ∈ U}`. -/
theorem differentiableOn_planePair {U : Set (Fin 2 → ℝ)} {u v : (Fin 2 → ℝ) → ℝ}
    (hu : ∀ t ∈ U, DifferentiableAt ℝ u t) (hv : ∀ t ∈ U, DifferentiableAt ℝ v t)
    (hcr : ∀ t ∈ U, coordDeriv 0 u t - coordDeriv 1 v t = 0 ∧
      coordDeriv 1 u t + coordDeriv 0 v t = 0) :
    DifferentiableOn ℂ (planePair u v) (planeSet U) := by
  intro z hz
  set e : ℂ →L[ℝ] (Fin 2 → ℝ) := ContinuousLinearMap.pi ![reCLM, imCLM]
  have he : ∀ w, e w = ![w.re, w.im] := fun w => by
    funext i; fin_cases i <;> simp [e]
  have he1 : e 1 = Pi.single 0 1 := by rw [he]; funext i; fin_cases i <;> simp
  have heI : e I = Pi.single 1 1 := by rw [he]; funext i; fin_cases i <;> simp
  have hz' : e z ∈ U := by rw [he]; exact hz
  have hU := hu _ hz'
  have hV := hv _ hz'
  have hfu : HasFDerivAt (fun w => (u (e w) : ℂ))
      (ofRealCLM.comp ((fderiv ℝ u (e z)).comp e)) z :=
    ofRealCLM.hasFDerivAt.comp z (hU.hasFDerivAt.comp z e.hasFDerivAt)
  have hfv0 : HasFDerivAt (fun w => (v (e w) : ℂ))
      (ofRealCLM.comp ((fderiv ℝ v (e z)).comp e)) z :=
    ofRealCLM.hasFDerivAt.comp z (hV.hasFDerivAt.comp z e.hasFDerivAt)
  have hpp : planePair u v = fun w => (u (e w) : ℂ) + (v (e w) : ℂ) * I := by
    funext w; simp [planePair, he]
  have hf : HasFDerivAt (planePair u v) (ofRealCLM.comp ((fderiv ℝ u (e z)).comp e) +
      I • ofRealCLM.comp ((fderiv ℝ v (e z)).comp e)) z := by
    rw [hpp]; exact hfu.add (hfv0.mul_const I)
  refine (SeveralComplex.differentiableAt_complex_of_wirtingerDbar_eq_zero hf.differentiableAt
    ?_).differentiableWithinAt
  obtain ⟨c1, c2⟩ := hcr _ hz'
  simp only [coordDeriv] at c1 c2
  rw [SeveralComplex.wirtingerDbar, hf.fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ofRealCLM_apply,
    he1, heI]
  apply mul_eq_zero_of_right
  apply Complex.ext <;> simp [he1, heI] <;> linarith

end Holomorphic

end ClassicalAnalysis
