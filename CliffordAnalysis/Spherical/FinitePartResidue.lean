/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Spherical.FinitePartRadial
public import CliffordAnalysis.Spherical.SphereIntegralRadialTaylor
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv

/-!
# The residues and the normalization of `Fp x₊^μ`

[BDKS05, §1, pp. 60–61]: the points `μ = −n`, `n ≥ 1`, are simple poles of `Fp x₊^μ` with residue
`(−1)^{n−1}/(n − 1)! δ^{(n−1)}`, and `Fp x₊^μ/Γ(μ + 1)` extends to `μ = −n` with value
`δ^{(n−1)}`. Here, for one test function at a time and real `μ`:
`(μ + n)⟨Fp x₊^μ, φ⟩ → φ^{(n−1)}(0)/(n − 1)!` as `μ → −n` from the strip `−n − 1 < μ < −n` below
and from the strip `−n < μ < −n + 1` above (`tendsto_mul_finitePart`), and
`⟨Fp x₊^μ, φ⟩/Γ(μ + 1) → (−1)^{n−1}φ^{(n−1)}(0)` (`tendsto_finitePart_div_Gamma`).

## The argument

In each strip the finite part is the Mellin-form continuation `F_N(μ + 1)` of
`Analysis/HalfLinePowerResidues.lean` (`ofReal_finitePart_eq_halfLinePowerCont`), and the
continuations for `N = n − 1` and `N = n` agree above `−n` (`halfLinePowerCont_eq_of_le`). Its
residue at `s = −(n − 1)` is `φ^{(n−1)}(0)/(n − 1)!` (`tendsto_mul_halfLinePowerCont`). For the
normalization, `Γ(t + 1) = t(t − 1) ⋯ (t − k)Γ(t − k)` (`Gamma_add_one_eq_prod_mul`) gives
`(μ + n)Γ(μ + 1) → (−1)^{n−1}/(n − 1)!` (`tendsto_mul_Gamma_add_one`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Real Set Filter Topology Asymptotics
open scoped ContDiff

namespace CliffordAnalysis

/-- `𝓝[<] a` and `𝓝[>] a` lie in `𝓝[≠] a`. -/
theorem nhdsLT_le_nhdsNE (a : ℝ) : 𝓝[<] a ≤ 𝓝[≠] a :=
  nhdsWithin_mono _ fun _ hx => ne_of_lt hx

theorem nhdsGT_le_nhdsNE (a : ℝ) : 𝓝[>] a ≤ 𝓝[≠] a :=
  nhdsWithin_mono _ fun _ hx => ne_of_gt hx

/-- **The residues of `Fp x₊^μ`** [BDKS05, §1, p. 60]: for `n ≥ 1`,
`(μ + n)⟨Fp x₊^μ, φ⟩ → φ^{(n−1)}(0)/(n − 1)!` as `μ → −n`, from the strip below
(`finitePart n`) and from the strip above (`finitePart (n − 1)`). -/
theorem tendsto_mul_finitePart {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) {n : ℕ}
    (hn : 1 ≤ n) :
    Tendsto (fun μ => (μ + n) * finitePart n μ φ) (𝓝[<] (-(n : ℝ)))
        (𝓝 (iteratedDeriv (n - 1) φ 0 / ((n - 1).factorial : ℝ))) ∧
      Tendsto (fun μ => (μ + n) * finitePart (n - 1) μ φ) (𝓝[>] (-(n : ℝ)))
        (𝓝 (iteratedDeriv (n - 1) φ 0 / ((n - 1).factorial : ℝ))) := by
  set ψ : ℝ → ℂ := fun x => (φ x : ℂ) with hψdef
  have hψ : ContDiff ℝ n ψ :=
    (Complex.ofRealCLM.contDiff.comp hφ).of_le (by exact_mod_cast le_top)
  have htop : ∀ a : ℝ, ψ =O[atTop] (· ^ (-a)) := fun a => by
    obtain ⟨R, -, hR⟩ := exists_eq_zero_of_lt_of_hasCompactSupport hc
    refine (isBigO_zero _ _).congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_gt_atTop R] with x hx
    simp [hψdef, hR x hx]
  have hres := tendsto_mul_halfLinePowerCont hψ htop (k := n - 1) (by omega)
  have hcoef : halfLineTaylorCoeff ψ (n - 1) =
      ((iteratedDeriv (n - 1) φ 0 / ((n - 1).factorial : ℝ) : ℝ) : ℂ) := by
    rw [halfLineTaylorCoeff, hψdef, iteratedDeriv_ofReal_comp hφ]
    push_cast
    rfl
  rw [hcoef] at hres
  have hn' : ((n - 1 : ℕ) : ℝ) = n - 1 := by rw [Nat.cast_sub hn, Nat.cast_one]
  -- `μ ↦ μ + 1` from `𝓝[≠] (−n)` in `ℝ` to `𝓝[≠] (−(n − 1))` in `ℂ`
  have hshift : Tendsto (fun μ : ℝ => (μ : ℂ) + 1) (𝓝[≠] (-(n : ℝ)))
      (𝓝[≠] (-((n - 1 : ℕ) : ℂ))) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have hc1 : Continuous (fun μ : ℝ => (μ : ℂ) + 1) := by fun_prop
      have h := (hc1.tendsto (-(n : ℝ))).mono_left (nhdsWithin_le_nhds (s := {-(n : ℝ)}ᶜ))
      convert h using 2
      push_cast [Nat.cast_sub hn]
      ring
    · filter_upwards [self_mem_nhdsWithin] with μ hμ
      rw [mem_compl_singleton_iff] at hμ ⊢
      intro h
      apply hμ
      have h' : ((μ + 1 : ℝ) : ℂ) = ((-(n : ℝ) + 1 : ℝ) : ℂ) := by
        push_cast [Nat.cast_sub hn] at h ⊢
        linear_combination h
      have := Complex.ofReal_injective h'
      linarith
  have hre : ∀ {l : Filter ℝ} {f : ℝ → ℝ} {c : ℝ},
      Tendsto (fun μ => (f μ : ℂ)) l (𝓝 (c : ℂ)) → Tendsto f l (𝓝 c) := fun h => by
    have := (Complex.continuous_re.tendsto _).comp h
    simpa [Function.comp_def] using this
  constructor
  · refine hre ((hres.comp (hshift.mono_left (nhdsLT_le_nhdsNE _))).congr' ?_)
    filter_upwards [Ioo_mem_nhdsLT (show -(n : ℝ) - 1 < -(n : ℝ) by linarith)] with μ hμ
    rw [Function.comp_apply, ← ofReal_finitePart_eq_halfLinePowerCont hφ hc (N := n)
      (by linarith [hμ.1]) (Or.inr hμ.2)]
    push_cast [Nat.cast_sub hn]
    ring
  · refine hre ((hres.comp (hshift.mono_left (nhdsGT_le_nhdsNE _))).congr' ?_)
    filter_upwards [Ioo_mem_nhdsGT (show -(n : ℝ) < -(n : ℝ) + 1 by linarith)] with μ hμ
    have hs : -((n - 1 : ℕ) : ℝ) < ((μ : ℂ) + 1).re := by
      simp only [Complex.add_re, Complex.ofReal_re, Complex.one_re, hn']
      linarith [hμ.1]
    rw [Function.comp_apply, ← halfLinePowerCont_eq_of_le htop hψ (N := n - 1) (by omega) hs,
      ← ofReal_finitePart_eq_halfLinePowerCont hφ hc (N := n - 1) (by rw [hn']; linarith [hμ.1])
        (Or.inr (by rw [hn']; linarith [hμ.2]))]
    push_cast [Nat.cast_sub hn]
    ring

/-- The same with the residue as the overview writes it, `(−1)^{n−1}/(n − 1)! δ^{(n−1)}` applied to
`φ`, `⟨δ^{(n−1)}, φ⟩ = (−1)^{n−1}φ^{(n−1)}(0)`. -/
theorem tendsto_mul_finitePart_delta {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun μ => (μ + n) * finitePart n μ φ) (𝓝[<] (-(n : ℝ)))
        (𝓝 ((-1) ^ (n - 1) / ((n - 1).factorial : ℝ) * ((-1) ^ (n - 1) * iteratedDeriv (n - 1) φ 0))) ∧
      Tendsto (fun μ => (μ + n) * finitePart (n - 1) μ φ) (𝓝[>] (-(n : ℝ)))
        (𝓝 ((-1) ^ (n - 1) / ((n - 1).factorial : ℝ) * ((-1) ^ (n - 1) * iteratedDeriv (n - 1) φ 0))) := by
  have e : (-1 : ℝ) ^ (n - 1) / ((n - 1).factorial : ℝ) * ((-1) ^ (n - 1) * iteratedDeriv (n - 1) φ 0) =
      iteratedDeriv (n - 1) φ 0 / ((n - 1).factorial : ℝ) := by
    have hsq : ((-1 : ℝ) ^ (n - 1)) * (-1) ^ (n - 1) = 1 := by rw [← mul_pow]; norm_num
    rw [div_mul_eq_mul_div, ← mul_assoc, hsq, one_mul]
  rw [e]
  exact tendsto_mul_finitePart hφ hc hn

/-- `Γ(t + 1) = t(t − 1) ⋯ (t − k) Γ(t − k)` when none of `t, t − 1, …, t − k` is `0`. -/
theorem Gamma_add_one_eq_prod_mul (k : ℕ) {t : ℝ} (ht : ∀ i ∈ Finset.range (k + 1), t - i ≠ 0) :
    Real.Gamma (t + 1) = (∏ i ∈ Finset.range (k + 1), (t - i)) * Real.Gamma (t - k) := by
  induction k with
  | zero =>
    have h0 := ht 0 (by simp)
    simp only [Nat.cast_zero, sub_zero] at h0 ⊢
    rw [Real.Gamma_add_one h0]
    simp
  | succ k ih =>
    have hk := ht (k + 1) (by simp)
    rw [ih fun i hi => ht i (Finset.mem_range.2 (by have := Finset.mem_range.1 hi; omega)),
      show t - (k : ℝ) = (t - ((k + 1 : ℕ) : ℝ)) + 1 by push_cast; ring, Real.Gamma_add_one hk,
      Finset.prod_range_succ (fun i : ℕ => t - i) (k + 1)]
    ring

/-- **The residue of `Γ(μ + 1)` at `μ = −n`**, `n ≥ 1`: `(μ + n)Γ(μ + 1) → (−1)^{n−1}/(n − 1)!`. -/
theorem tendsto_mul_Gamma_add_one {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun μ : ℝ => (μ + n) * Real.Gamma (μ + 1)) (𝓝[≠] (-(n : ℝ)))
      (𝓝 ((-1) ^ (n - 1) / ((n - 1).factorial : ℝ))) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  -- with `t = μ + k + 1`: `t Γ(t − k) = Γ(t + 1)/∏_{i=1}^{k} (t − i)`
  set P : ℝ → ℝ := fun t => ∏ i ∈ Finset.range k, (t - (i + 1)) with hP
  have hP0 : P 0 = (-1) ^ k * (k.factorial : ℝ) := by
    simp only [hP, zero_sub, Finset.prod_neg, Finset.card_range]
    congr 1
    rw [← Finset.prod_range_add_one_eq_factorial]
    push_cast
    rfl
  have hP0' : P 0 ≠ 0 := by rw [hP0]; exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (by positivity)
  have hPc : Continuous P := by rw [hP]; fun_prop
  have hGc : ContinuousAt Real.Gamma 1 :=
    (Real.differentiableAt_Gamma fun m h => by
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith).continuousAt
  have hlim : Tendsto (fun t : ℝ => Real.Gamma (t + 1) / P t) (𝓝 0)
      (𝓝 ((-1) ^ k / (k.factorial : ℝ))) := by
    have h1 : Tendsto (fun t : ℝ => Real.Gamma (t + 1)) (𝓝 0) (𝓝 1) := by
      have hc1 : Continuous (fun t : ℝ => t + 1) := by fun_prop
      have ht : Tendsto (fun t : ℝ => t + 1) (𝓝 0) (𝓝 1) := by simpa using hc1.tendsto 0
      have := hGc.tendsto.comp ht
      simpa [Function.comp_def, Real.Gamma_one] using this
    have h := h1.div (hPc.tendsto 0) hP0'
    convert h using 2
    rw [hP0, one_div, mul_inv, ← inv_pow, inv_neg_one, div_eq_mul_inv]
  have hc2 : Continuous (fun μ : ℝ => μ + ((k + 1 : ℕ) : ℝ)) := by fun_prop
  have hmap : Tendsto (fun μ : ℝ => μ + ((k + 1 : ℕ) : ℝ)) (𝓝[≠] (-((k + 1 : ℕ) : ℝ))) (𝓝 0) := by
    have := (hc2.tendsto (-((k + 1 : ℕ) : ℝ))).mono_left
      (nhdsWithin_le_nhds (s := {-((k + 1 : ℕ) : ℝ)}ᶜ))
    simpa using this
  refine (hlim.comp hmap).congr' ?_
  have hev : ∀ᶠ μ in 𝓝[≠] (-((k + 1 : ℕ) : ℝ)),
      ∀ i ∈ Finset.range (k + 1), μ + ((k + 1 : ℕ) : ℝ) - i ≠ 0 := by
    have hball : ∀ᶠ μ in 𝓝 (-((k + 1 : ℕ) : ℝ)), |μ + ((k + 1 : ℕ) : ℝ)| < 1 := by
      have := hc2.tendsto (-((k + 1 : ℕ) : ℝ))
      simp only [neg_add_cancel] at this
      exact this.eventually (Metric.ball_mem_nhds 0 one_pos) |>.mono fun μ hμ => by
        simpa [Real.dist_eq] using hμ
    filter_upwards [nhdsWithin_le_nhds hball, self_mem_nhdsWithin] with μ hμ hne i hi
    have hi' : (i : ℝ) ≤ k := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    rcases Nat.eq_zero_or_pos i with rfl | hipos
    · rw [mem_compl_singleton_iff] at hne
      intro h
      apply hne
      simp only [Nat.cast_zero, sub_zero] at h
      linarith
    · have : (1 : ℝ) ≤ i := by exact_mod_cast hipos
      have := (abs_lt.1 hμ).2
      intro h
      linarith
  filter_upwards [hev] with μ hμ
  have hG := Gamma_add_one_eq_prod_mul k hμ
  rw [Finset.prod_range_succ', show μ + ((k + 1 : ℕ) : ℝ) - k = μ + 1 by push_cast; ring] at hG
  have hPμ : P (μ + ((k + 1 : ℕ) : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i hi => by
      have := hμ (i + 1) (Finset.mem_range.2 (by have := Finset.mem_range.1 hi; omega))
      push_cast at this ⊢
      exact this
  rw [Function.comp_apply, hG]
  simp only [hP, Nat.cast_zero, sub_zero] at hG hPμ ⊢
  field_simp
  push_cast
  ring_nf

/-- **The normalization `[Fp x₊^μ/Γ(μ + 1)]_{μ=−n} = δ^{(n−1)}`** [BDKS05, §1, p. 61]: for
`n ≥ 1`, `⟨Fp x₊^μ, φ⟩/Γ(μ + 1) → (−1)^{n−1}φ^{(n−1)}(0)` as `μ → −n` from both strips. -/
theorem tendsto_finitePart_div_Gamma {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun μ => finitePart n μ φ / Real.Gamma (μ + 1)) (𝓝[<] (-(n : ℝ)))
        (𝓝 ((-1) ^ (n - 1) * iteratedDeriv (n - 1) φ 0)) ∧
      Tendsto (fun μ => finitePart (n - 1) μ φ / Real.Gamma (μ + 1)) (𝓝[>] (-(n : ℝ)))
        (𝓝 ((-1) ^ (n - 1) * iteratedDeriv (n - 1) φ 0)) := by
  obtain ⟨h1, h2⟩ := tendsto_mul_finitePart hφ hc hn
  have hG := tendsto_mul_Gamma_add_one hn
  have hfac : ((n - 1).factorial : ℝ) ≠ 0 := by positivity
  have hne : ((-1 : ℝ) ^ (n - 1) / ((n - 1).factorial : ℝ)) ≠ 0 :=
    div_ne_zero (pow_ne_zero _ (by norm_num)) hfac
  have hval : iteratedDeriv (n - 1) φ 0 / ((n - 1).factorial : ℝ) /
      ((-1) ^ (n - 1) / ((n - 1).factorial : ℝ)) = (-1) ^ (n - 1) * iteratedDeriv (n - 1) φ 0 := by
    have hsq : ((-1 : ℝ) ^ (n - 1)) ^ 2 = 1 := by rw [← pow_mul, pow_mul', neg_one_sq, one_pow]
    field_simp
    rw [hsq, mul_one]
  have hev : ∀ {l : Filter ℝ}, l ≤ 𝓝[≠] (-(n : ℝ)) → ∀ᶠ μ in l, μ + (n : ℝ) ≠ 0 := fun hl =>
    hl (by
      filter_upwards [self_mem_nhdsWithin] with μ hμ h
      exact hμ (by rw [mem_singleton_iff]; linarith))
  constructor
  · refine hval ▸ (h1.div (hG.mono_left (nhdsLT_le_nhdsNE _)) hne).congr' ?_
    filter_upwards [hev (nhdsLT_le_nhdsNE _)] with μ hμ
    simp only [Pi.div_apply]
    rw [mul_div_mul_left _ _ hμ]
  · refine hval ▸ (h2.div (hG.mono_left (nhdsGT_le_nhdsNE _)) hne).congr' ?_
    filter_upwards [hev (nhdsGT_le_nhdsNE _)] with μ hμ
    simp only [Pi.div_apply]
    rw [mul_div_mul_left _ _ hμ]

end CliffordAnalysis
