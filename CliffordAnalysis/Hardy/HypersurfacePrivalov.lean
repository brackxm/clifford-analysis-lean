/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hardy.HypersurfacePlemelj

/-!
# Privalov's theorem on a smooth hypersurface

The Hilbert transform of a smooth closed hypersurface maps `ν`-Hölder densities to `ν`-Hölder
functions, `0 < ν < 1`, with a bound on the Hölder constant and on the sup norm (the
Privalov–Plemelj estimate, quoted in [ABBDeSS12b, §2, Theorem 4] through Abreu Blaya et al. for the
Hermitean Hilbert transform on `C^{0,ν}(Γ)`).

* **For a kernel of Calderón type** (`IsBoundaryKernel`) whose truncated integrals
  `∫_{‖ζ − η‖ > ε} K(η, ζ) dσ(ζ)` are bounded uniformly in `η ∈ ∂Ω` and `ε > 0`, the subtracted
  integral `G(ξ) = ∫_{∂Ω} K(ξ, ζ)(f(ζ) − f(ξ)) dσ(ζ)` is `ν`-Hölder on `∂Ω`:
  `‖G(ξ) − G(η)‖ ≤ C L ‖ξ − η‖^ν` (`norm_boundaryKernelDiff_sub_le_of_holderOnWith`). The integral is
  split at `‖ζ − η‖ = 2t`, `t = ‖ξ − η‖`: near the pole both integrands are
  `O(‖ζ − ·‖^{ν+1−m})`, giving `O(t^ν)`; away from it the kernel estimate gives
  `O(t ‖ζ − η‖^{ν−m})`, whose integral over `‖ζ − η‖ > 2t` is `O(t^ν)` because `ν < 1`, and the
  remaining term is `(f(η) − f(ξ)) ∫_{‖ζ − η‖ > 2t} K(η, ζ) dσ(ζ) = O(t^ν)`.
* **The Hilbert transform** `H[u] = u + 2∫ E(ζ − ·) ν(ζ)(u(ζ) − u(·)) dσ` is `ν`-Hölder on `∂Ω` with
  constant `C L` and bounded by `M + C L` for `u` with `‖u‖ ≤ M` and Hölder constant `L` on `∂Ω`
  (`exists_holderOnWith_hypersurfaceHilbert`), in coordinates; the truncated integrals of the
  Cauchy kernel are bounded by those of `C[1]` (`exists_norm_hypersurfaceCauchyTrunc_le_of_holderOnWith`).
* `H` is additive on `ν`-Hölder densities, `0 < ν ≤ 1` (`hypersurfaceHilbert_add_of_holderOnWith`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set Metric ClassicalAnalysis
open scoped NNReal

namespace CliffordAnalysis

section Privalov

variable {m : ℕ} {D : SmoothDomain m}

variable {W V Y : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [CompleteSpace Y] {B : W →L[ℝ] V →L[ℝ] Y}
  {K : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → W} {A : ℝ}
  {f : EuclideanSpace ℝ (Fin m) → V} {L ν : ℝ≥0}

local notation "E" => EuclideanSpace ℝ (Fin m)

omit [CompleteSpace W] [CompleteSpace Y] in
/-- The near part: `‖∫_S B(K(x, ζ))(f(ζ) − f(x)) dσ‖ ≤ c R^ν` for `S ⊆ B(x, R)`. -/
private theorem norm_setIntegral_near_le (hm : 2 ≤ m)
    (hK : IsBoundaryKernel D K A) (hf : HolderOnWith L ν f D.boundary) {C₁ : ℝ}
    (hC₁ : ∀ (x : E) (R : ℝ), 0 < R →
      IntegrableOn (fun ζ => ‖ζ - x‖ ^ (-((m : ℝ) - 1 - ν))) (ball x R) D.surfaceMeasure ∧
      ∫ ζ in ball x R, ‖ζ - x‖ ^ (-((m : ℝ) - 1 - ν)) ∂D.surfaceMeasure ≤
        C₁ * R ^ ((m : ℝ) - 1 - ((m : ℝ) - 1 - ν)))
    {x : E} (hx : x ∈ D.boundary) {S : Set E} {R : ℝ} (hR : 0 < R)
    (hSR : S ⊆ ball x R) :
    ‖∫ ζ in S, B (K x ζ) (f ζ - f x) ∂D.surfaceMeasure‖ ≤
      ‖B‖ * A * 2 ^ ((m : ℝ) - 1) * L * (C₁ * R ^ (ν : ℝ)) := by
  have hA := hK.nonneg
  set c := ‖B‖ * A * 2 ^ ((m : ℝ) - 1) * L
  have hc : 0 ≤ c := by positivity
  obtain ⟨hint, hle⟩ := hC₁ x R hR
  have hint' : IntegrableOn (fun ζ => c * ‖ζ - x‖ ^ (-((m : ℝ) - 1 - ν))) S D.surfaceMeasure :=
    IntegrableOn.mono_set (Integrable.const_mul hint c) hSR
  have hexp : (m : ℝ) - 1 - ((m : ℝ) - 1 - ν) = ν := by ring
  rw [hexp] at hle
  calc ‖∫ ζ in S, B (K x ζ) (f ζ - f x) ∂D.surfaceMeasure‖
      ≤ ∫ ζ in S, c * ‖ζ - x‖ ^ (-((m : ℝ) - 1 - ν)) ∂D.surfaceMeasure := by
        refine norm_integral_le_of_norm_le hint' ?_
        filter_upwards [ae_restrict_of_ae D.ae_mem_boundary] with ζ hζ
        exact norm_kernel_apply_sub_le_of_holderOnWith (by omega) hK hf
          (mk_self_mem_boundaryPairs hx) hζ
    _ ≤ ∫ ζ in ball x R, c * ‖ζ - x‖ ^ (-((m : ℝ) - 1 - ν)) ∂D.surfaceMeasure :=
        setIntegral_mono_set (hint.const_mul c) (Eventually.of_forall fun ζ => by positivity)
          (Eventually.of_forall hSR)
    _ = c * ∫ ζ in ball x R, ‖ζ - x‖ ^ (-((m : ℝ) - 1 - ν)) ∂D.surfaceMeasure :=
        integral_const_mul _ _
    _ ≤ c * (C₁ * R ^ (ν : ℝ)) := mul_le_mul_of_nonneg_left hle hc

/-- **Privalov's estimate for the subtracted integral**: for a kernel of Calderón type whose
truncated integrals are bounded by `T`, and `f` `ν`-Hölder on `∂Ω`, `0 < ν < 1`,
`‖G(ξ, ξ) − G(η, η)‖ ≤ C L ‖ξ − η‖^ν` on `∂Ω`, `C` depending on the domain, `ν`, `‖B‖`, `A`, `T`. -/
private theorem exists_norm_boundaryKernelDiff_sub_le_of_holderOnWith (hm : 2 ≤ m) (hν : 0 < ν)
    (hν1 : ν < 1) (B : W →L[ℝ] V →L[ℝ] Y) (hK : IsBoundaryKernel D K A) {T : ℝ}
    (hT : ∀ η ∈ D.boundary, ∀ ε, 0 < ε →
      ‖∫ ζ in {ζ | ε < ‖ζ - η‖}, K η ζ ∂D.surfaceMeasure‖ ≤ T) :
    ∃ C, 0 ≤ C ∧ ∀ (f : E → V) (L : ℝ≥0), HolderOnWith L ν f D.boundary →
      ∀ ξ ∈ D.boundary, ∀ η ∈ D.boundary,
        ‖boundaryKernelDiff D B K f ξ ξ - boundaryKernelDiff D B K f η η‖ ≤
          C * L * ‖ξ - η‖ ^ (ν : ℝ) := by
  have hA := hK.nonneg
  have hm0 : 0 < m := by omega
  have hν' : (0 : ℝ) < ν := hν
  have hν1' : (ν : ℝ) < 1 := hν1
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  obtain ⟨C₁, hC₁0, hC₁⟩ := D.exists_setIntegral_ball_rpow_neg_le hm0 (α := (m : ℝ) - 1 - ν)
    (by linarith) (by linarith)
  obtain ⟨C₂, hC₂0, hC₂⟩ := D.exists_setIntegral_compl_ball_rpow_neg_le hm0 (β := (m : ℝ) - ν)
    (by linarith)
  have hT0 : 0 ≤ T := by
    obtain ⟨η, hη⟩ : D.boundary.Nonempty := D.boundary_nonempty hm0
    exact (norm_nonneg _).trans (hT η hη 1 one_pos)
  refine ⟨‖B‖ * (A * 2 ^ ((m : ℝ) - 1) * C₁ * 8 + 2 * A * C₂ + T), by positivity,
    fun f L hf ξ hξ η hη => ?_⟩
  rcases eq_or_ne ξ η with rfl | hne
  · simp only [sub_self, norm_zero]; positivity
  set t := ‖ξ - η‖ with htdef
  have ht : 0 < t := norm_pos_iff.2 (sub_ne_zero.2 hne)
  set I : Set E := {ζ | ‖ζ - η‖ ≤ 2 * t}
  set O : Set E := {ζ | 2 * t < ‖ζ - η‖}
  have hIm : MeasurableSet I := measurableSet_le (by fun_prop) measurable_const
  have hIc : Iᶜ = O := by ext ζ; simp [I, O, not_le]
  set a : E → Y := fun ζ => B (K ξ ζ) (f ζ - f ξ)
  set b : E → Y := fun ζ => B (K η ζ) (f ζ - f η)
  set c : E → Y := fun ζ => B (K η ζ) (f η - f ξ)
  have ha : Integrable a D.surfaceMeasure :=
    integrable_kernel_apply_sub_of_holderOnWith hm hν hν1.le hK hf (mk_self_mem_boundaryPairs hξ)
  have hb : Integrable b D.surfaceMeasure :=
    integrable_kernel_apply_sub_of_holderOnWith hm hν hν1.le hK hf (mk_self_mem_boundaryPairs hη)
  have hKO : IntegrableOn (K η) O D.surfaceMeasure :=
    integrableOn_lt_norm_sub (by omega) hK η (by positivity)
  have hc : IntegrableOn c O D.surfaceMeasure := (B.flip (f η - f ξ)).integrable_comp hKO
  have hsplit : boundaryKernelDiff D B K f ξ ξ - boundaryKernelDiff D B K f η η =
      ((∫ ζ in I, a ζ ∂D.surfaceMeasure) - ∫ ζ in I, b ζ ∂D.surfaceMeasure) +
        (∫ ζ in O, (a ζ - b ζ - c ζ) ∂D.surfaceMeasure) + ∫ ζ in O, c ζ ∂D.surfaceMeasure := by
    have e1 : ∫ ζ in O, (a ζ - b ζ - c ζ) ∂D.surfaceMeasure =
        ((∫ ζ in O, a ζ ∂D.surfaceMeasure) - ∫ ζ in O, b ζ ∂D.surfaceMeasure) -
          ∫ ζ in O, c ζ ∂D.surfaceMeasure := by
      rw [integral_sub (f := fun ζ => a ζ - b ζ) (g := c) (ha.integrableOn.sub hb.integrableOn) hc,
        integral_sub (f := a) (g := b) ha.integrableOn hb.integrableOn]
    rw [e1, boundaryKernelDiff, boundaryKernelDiff, ← integral_add_compl hIm ha,
      ← integral_add_compl hIm hb, hIc]
    abel
  -- the near parts
  have hIξ : I ⊆ ball ξ (4 * t) := fun ζ hζ => by
    have h1 : ‖ζ - η‖ ≤ 2 * t := hζ
    rw [mem_ball, dist_eq_norm]
    have := norm_sub_le_norm_sub_add_norm_sub ζ η ξ
    rw [norm_sub_rev η ξ, ← htdef] at this
    linarith
  have hIη : I ⊆ ball η (3 * t) := fun ζ hζ => by
    have h1 : ‖ζ - η‖ ≤ 2 * t := hζ
    rw [mem_ball, dist_eq_norm]; linarith
  have n₁ := norm_setIntegral_near_le hm hK hf (B := B) hC₁ hξ (by positivity) hIξ
  have n₂ := norm_setIntegral_near_le hm hK hf (B := B) hC₁ hη (by positivity) hIη
  have p₁ : (4 * t) ^ (ν : ℝ) ≤ 4 * t ^ (ν : ℝ) := by
    rw [Real.mul_rpow (by norm_num) ht.le]
    gcongr
    calc (4 : ℝ) ^ (ν : ℝ) ≤ 4 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hν1.le
      _ = 4 := Real.rpow_one 4
  have p₂ : (3 * t) ^ (ν : ℝ) ≤ 4 * t ^ (ν : ℝ) := by
    rw [Real.mul_rpow (by norm_num) ht.le]
    gcongr
    calc (3 : ℝ) ^ (ν : ℝ) ≤ 3 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hν1.le
      _ ≤ 4 := by norm_num
  -- the far part with the kernel estimate
  have hfar : ‖∫ ζ in O, (a ζ - b ζ - c ζ) ∂D.surfaceMeasure‖ ≤
      ‖B‖ * (2 * A * C₂) * L * t ^ (ν : ℝ) := by
    obtain ⟨hint, hle⟩ := hC₂ η (2 * t) (by positivity)
    have hO : O ⊆ (ball η (2 * t))ᶜ := fun ζ hζ h => by
      have h1 : 2 * t < ‖ζ - η‖ := hζ
      rw [mem_ball, dist_eq_norm] at h; linarith
    set g : E → ℝ := fun ζ => (‖B‖ * A * L * t * 2) * ‖ζ - η‖ ^ (-((m : ℝ) - ν))
    have hg : IntegrableOn g O D.surfaceMeasure := IntegrableOn.mono_set (Integrable.const_mul hint _) hO
    have hpt : ∀ᵐ ζ ∂D.surfaceMeasure.restrict O, ‖a ζ - b ζ - c ζ‖ ≤ g ζ := by
      filter_upwards [ae_restrict_mem (measurableSet_lt (measurable_const)
        (by fun_prop : Measurable fun ζ : E => ‖ζ - η‖)),
        ae_restrict_of_ae D.ae_mem_boundary] with ζ hζO hζ
      have hζO' : 2 * t < ‖ζ - η‖ := hζO
      have hpos : 0 < ‖ζ - η‖ := by linarith
      have e : a ζ - b ζ - c ζ = B (K ξ ζ - K η ζ) (f ζ - f ξ) := by
        simp only [a, b, c, map_sub, sub_apply]; abel
      have hk := hK.norm_sub_le ξ η ζ (by rw [← htdef]; linarith)
      have hd : ‖ζ - ξ‖ ≤ 2 * ‖ζ - η‖ := by
        have := norm_sub_le_norm_sub_add_norm_sub ζ η ξ
        rw [norm_sub_rev η ξ, ← htdef] at this
        linarith
      have hfl : ‖f ζ - f ξ‖ ≤ L * ‖ζ - ξ‖ ^ (ν : ℝ) := by
        simpa [dist_eq_norm] using hf.dist_le hζ hξ
      have hp2 : ‖ζ - ξ‖ ^ (ν : ℝ) ≤ 2 * ‖ζ - η‖ ^ (ν : ℝ) := by
        calc ‖ζ - ξ‖ ^ (ν : ℝ) ≤ (2 * ‖ζ - η‖) ^ (ν : ℝ) :=
              Real.rpow_le_rpow (norm_nonneg _) hd hν'.le
          _ = 2 ^ (ν : ℝ) * ‖ζ - η‖ ^ (ν : ℝ) := Real.mul_rpow (by norm_num) hpos.le
          _ ≤ 2 * ‖ζ - η‖ ^ (ν : ℝ) := by
              gcongr
              calc (2 : ℝ) ^ (ν : ℝ) ≤ 2 ^ (1 : ℝ) :=
                    Real.rpow_le_rpow_of_exponent_le (by norm_num) hν1.le
                _ = 2 := Real.rpow_one 2
      have hexp : ‖ζ - η‖ ^ (-(m : ℝ)) * ‖ζ - η‖ ^ (ν : ℝ) = ‖ζ - η‖ ^ (-((m : ℝ) - ν)) := by
        rw [← Real.rpow_add hpos]; ring_nf
      rw [e]
      calc ‖B (K ξ ζ - K η ζ) (f ζ - f ξ)‖ ≤ ‖B‖ * ‖K ξ ζ - K η ζ‖ * ‖f ζ - f ξ‖ :=
            B.le_opNorm₂ _ _
        _ ≤ ‖B‖ * (A * t * ‖ζ - η‖ ^ (-(m : ℝ))) * (L * (2 * ‖ζ - η‖ ^ (ν : ℝ))) := by
            gcongr
            exact hfl.trans (mul_le_mul_of_nonneg_left hp2 L.2)
        _ = (‖B‖ * A * L * t * 2) * (‖ζ - η‖ ^ (-(m : ℝ)) * ‖ζ - η‖ ^ (ν : ℝ)) := by ring
        _ = g ζ := by rw [hexp]
    have hexp2 : (2 * t) ^ ((m : ℝ) - 1 - ((m : ℝ) - ν)) = (2 * t) ^ ((ν : ℝ) - 1) := by
      congr 1; ring
    have hq : t * (2 * t) ^ ((ν : ℝ) - 1) ≤ t ^ (ν : ℝ) := by
      rw [Real.mul_rpow (by norm_num) ht.le]
      have h2 : (2 : ℝ) ^ ((ν : ℝ) - 1) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
      have h3 : t * t ^ ((ν : ℝ) - 1) = t ^ (ν : ℝ) := by
        rw [mul_comm, ← Real.rpow_add_one ht.ne']; ring_nf
      have h4 : 0 ≤ t * t ^ ((ν : ℝ) - 1) := by positivity
      calc t * (2 ^ ((ν : ℝ) - 1) * t ^ ((ν : ℝ) - 1)) =
            2 ^ ((ν : ℝ) - 1) * (t * t ^ ((ν : ℝ) - 1)) := by ring
        _ ≤ 1 * (t * t ^ ((ν : ℝ) - 1)) := mul_le_mul_of_nonneg_right h2 h4
        _ = t ^ (ν : ℝ) := by rw [one_mul, h3]
    calc ‖∫ ζ in O, (a ζ - b ζ - c ζ) ∂D.surfaceMeasure‖ ≤ ∫ ζ in O, g ζ ∂D.surfaceMeasure :=
          norm_integral_le_of_norm_le hg hpt
      _ ≤ ∫ ζ in (ball η (2 * t))ᶜ, g ζ ∂D.surfaceMeasure :=
          setIntegral_mono_set (hint.const_mul _) (Eventually.of_forall fun ζ => by positivity)
            (Eventually.of_forall hO)
      _ = (‖B‖ * A * L * t * 2) *
            ∫ ζ in (ball η (2 * t))ᶜ, ‖ζ - η‖ ^ (-((m : ℝ) - ν)) ∂D.surfaceMeasure :=
          integral_const_mul _ _
      _ ≤ (‖B‖ * A * L * t * 2) * (C₂ * (2 * t) ^ ((ν : ℝ) - 1)) := by
          rw [← hexp2]; exact mul_le_mul_of_nonneg_left hle (by positivity)
      _ = ‖B‖ * (2 * A * C₂) * L * (t * (2 * t) ^ ((ν : ℝ) - 1)) := by ring
      _ ≤ ‖B‖ * (2 * A * C₂) * L * t ^ (ν : ℝ) :=
          mul_le_mul_of_nonneg_left hq (by positivity)
  -- the constant part
  have hcst : ‖∫ ζ in O, c ζ ∂D.surfaceMeasure‖ ≤ ‖B‖ * T * L * t ^ (ν : ℝ) := by
    have e : ∫ ζ in O, c ζ ∂D.surfaceMeasure =
        B (∫ ζ in O, K η ζ ∂D.surfaceMeasure) (f η - f ξ) :=
      ((B.flip (f η - f ξ)).integral_comp_comm hKO)
    have hfl : ‖f η - f ξ‖ ≤ L * t ^ (ν : ℝ) := by
      have := hf.dist_le hη hξ
      rwa [dist_eq_norm, dist_eq_norm, norm_sub_rev η ξ] at this
    rw [e]
    calc ‖B (∫ ζ in O, K η ζ ∂D.surfaceMeasure) (f η - f ξ)‖ ≤
          ‖B‖ * ‖∫ ζ in O, K η ζ ∂D.surfaceMeasure‖ * ‖f η - f ξ‖ := B.le_opNorm₂ _ _
      _ ≤ ‖B‖ * T * (L * t ^ (ν : ℝ)) := by
          gcongr
          exact hT η hη _ (by positivity)
      _ = ‖B‖ * T * L * t ^ (ν : ℝ) := by ring
  rw [hsplit]
  have hL : (0 : ℝ) ≤ L := L.2
  have htν : 0 ≤ t ^ (ν : ℝ) := by positivity
  set c₀ := ‖B‖ * A * 2 ^ ((m : ℝ) - 1) * L
  have hc₀ : 0 ≤ c₀ := by positivity
  have m₁ : c₀ * (C₁ * (4 * t) ^ (ν : ℝ)) ≤ c₀ * (C₁ * (4 * t ^ (ν : ℝ))) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left p₁ hC₁0) hc₀
  have m₂ : c₀ * (C₁ * (3 * t) ^ (ν : ℝ)) ≤ c₀ * (C₁ * (4 * t ^ (ν : ℝ))) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left p₂ hC₁0) hc₀
  calc ‖((∫ ζ in I, a ζ ∂D.surfaceMeasure) - ∫ ζ in I, b ζ ∂D.surfaceMeasure) +
        (∫ ζ in O, (a ζ - b ζ - c ζ) ∂D.surfaceMeasure) + ∫ ζ in O, c ζ ∂D.surfaceMeasure‖
      ≤ (‖∫ ζ in I, a ζ ∂D.surfaceMeasure‖ + ‖∫ ζ in I, b ζ ∂D.surfaceMeasure‖) +
          ‖∫ ζ in O, (a ζ - b ζ - c ζ) ∂D.surfaceMeasure‖ +
          ‖∫ ζ in O, c ζ ∂D.surfaceMeasure‖ := by
        refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
          (add_le_add (norm_sub_le _ _) le_rfl)) le_rfl)
    _ ≤ (c₀ * (C₁ * (4 * t ^ (ν : ℝ))) + c₀ * (C₁ * (4 * t ^ (ν : ℝ)))) +
          ‖B‖ * (2 * A * C₂) * L * t ^ (ν : ℝ) + ‖B‖ * T * L * t ^ (ν : ℝ) := by
        gcongr
        · exact n₁.trans m₁
        · exact n₂.trans m₂
    _ = ‖B‖ * (A * 2 ^ ((m : ℝ) - 1) * C₁ * 8 + 2 * A * C₂ + T) * L * t ^ (ν : ℝ) := by
        simp only [c₀]; ring

end Privalov

/-! ## The Hilbert transform -/

section Hilbert

variable {n : ℕ} (D : SmoothDomain (n + 1))

local notation "𝔈" => euclideanCliffordCoordinateEquiv (n + 1)

/-- Hölder continuity on a set in terms of `dist`. -/
theorem holderOnWith_of_dist_le {X Z : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Z]
    {C r : ℝ≥0} {f : X → Z} {s : Set X}
    (h : ∀ x ∈ s, ∀ y ∈ s, dist (f x) (f y) ≤ C * dist x y ^ (r : ℝ)) : HolderOnWith C r f s := by
  intro x hx y hy
  have h1 : (C : ENNReal) * edist x y ^ (r : ℝ) = ENNReal.ofReal (C * dist x y ^ (r : ℝ)) := by
    rw [edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg r.coe_nonneg,
      ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_coe_nnreal]
  rw [h1, edist_dist]
  exact ENNReal.ofReal_le_ofReal (h x hx y hy)

/-- **Privalov's theorem on a smooth hypersurface**: for `0 < ν < 1` there is `C` such that for
every `u` with `‖u‖ ≤ M` and `ν`-Hölder constant `L` on `∂Ω` (in coordinates), the Hilbert transform
`H[u]` is `ν`-Hölder on `∂Ω` with constant `C L` and bounded by `M + C L`. -/
theorem exists_holderOnWith_hypersurfaceHilbert (hn : 2 ≤ n + 1) {ν : ℝ≥0} (hν : 0 < ν)
    (hν1 : ν < 1) :
    ∃ C : ℝ≥0, ∀ (u : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanCliffordAlgebra (n + 1))
      (L : ℝ≥0) (M : ℝ), HolderOnWith L ν (fun ζ => 𝔈 (u ζ)) D.boundary →
      (∀ ζ ∈ D.boundary, ‖𝔈 (u ζ)‖ ≤ M) →
      HolderOnWith (C * L) ν (fun ξ => 𝔈 (hypersurfaceHilbert D u ξ)) D.boundary ∧
        ∀ ξ ∈ D.boundary, ‖𝔈 (hypersurfaceHilbert D u ξ)‖ ≤ M + C * L := by
  have hK := isBoundaryKernel_hypersurfaceCauchyKernel D
  have hν' : (0 : ℝ) < ν := hν
  have hν1' : (ν : ℝ) < 1 := hν1
  have hm2 : (2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hn
  obtain ⟨C₀, hC₀0, hC₀⟩ := exists_norm_hypersurfaceCauchyTrunc_le_of_holderOnWith D hn hν hν1.le
  have hT : ∀ η ∈ D.boundary, ∀ ε, 0 < ε → ‖∫ ζ in {ζ | ε < ‖ζ - η‖},
      hypersurfaceCauchyKernel D (euclideanSpaceEquiv (n + 1) η) ζ ∂D.surfaceMeasure‖ ≤
        C₀ * (‖𝔈 1‖ + 0) := fun η hη ε hε => by
    have h := hC₀ (fun _ => 1) 0 ‖𝔈 1‖ (HolderWith.const.holderOnWith _)
      (fun _ _ => le_rfl) η hη ε hε
    rw [coord_hypersurfaceCauchyTrunc_eq] at h
    simpa only [cliffordMulCoord_one_right, NNReal.coe_zero] using h
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_norm_boundaryKernelDiff_sub_le_of_holderOnWith hn hν hν1
    (cliffordMulCoord (n + 1)) hK hT
  obtain ⟨C₂, -, hC₂⟩ := D.exists_integral_rpow_neg_le (by omega)
    (α := ((n + 1 : ℕ) : ℝ) - 1 - ν) (by linarith) (by linarith)
  set c : ℝ := 1 + 2 * C₁ + 2 * (‖cliffordMulCoord (n + 1)‖ * cauchyKernelConst n *
    2 ^ (((n + 1 : ℕ) : ℝ) - 1) * C₂)
  have hc : 0 ≤ c := by
    have := cauchyKernelConst_nonneg n
    have : 0 ≤ C₂ := (integral_nonneg fun _ => by positivity).trans ((hC₂ 0).2)
    positivity
  refine ⟨c.toNNReal, fun u L M hu huM => ⟨holderOnWith_of_dist_le fun ξ hξ η hη => ?_,
    fun ξ hξ => ?_⟩⟩
  · rw [dist_eq_norm, coord_hypersurfaceHilbert, coord_hypersurfaceHilbert, NNReal.coe_mul,
      Real.coe_toNNReal _ hc]
    have h1 := hu.dist_le hξ hη
    simp only [dist_eq_norm] at h1 ⊢
    have h2 := hC₁ (fun ζ => 𝔈 (u ζ)) L hu ξ hξ η hη
    have e : 𝔈 (u ξ) + (2 : ℝ) • boundaryKernelDiff D (cliffordMulCoord (n + 1))
        (fun x ζ => hypersurfaceCauchyKernel D (euclideanSpaceEquiv (n + 1) x) ζ)
        (fun ζ => 𝔈 (u ζ)) ξ ξ - (𝔈 (u η) + (2 : ℝ) • boundaryKernelDiff D
        (cliffordMulCoord (n + 1))
        (fun x ζ => hypersurfaceCauchyKernel D (euclideanSpaceEquiv (n + 1) x) ζ)
        (fun ζ => 𝔈 (u ζ)) η η) = (𝔈 (u ξ) - 𝔈 (u η)) + (2 : ℝ) • (boundaryKernelDiff D
        (cliffordMulCoord (n + 1))
        (fun x ζ => hypersurfaceCauchyKernel D (euclideanSpaceEquiv (n + 1) x) ζ)
        (fun ζ => 𝔈 (u ζ)) ξ ξ - boundaryKernelDiff D (cliffordMulCoord (n + 1))
        (fun x ζ => hypersurfaceCauchyKernel D (euclideanSpaceEquiv (n + 1) x) ζ)
        (fun ζ => 𝔈 (u ζ)) η η) := by
      rw [smul_sub]; abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_two]
    have hL : (0 : ℝ) ≤ L := L.2
    have ht : 0 ≤ ‖ξ - η‖ ^ (ν : ℝ) := by positivity
    have h3 : 0 ≤ ‖cliffordMulCoord (n + 1)‖ * cauchyKernelConst n *
        2 ^ (((n + 1 : ℕ) : ℝ) - 1) * C₂ * L * ‖ξ - η‖ ^ (ν : ℝ) := by
      have := cauchyKernelConst_nonneg n
      have : 0 ≤ C₂ := (integral_nonneg fun _ => by positivity).trans ((hC₂ 0).2)
      positivity
    simp only [c]
    linear_combination h1 + 2 * h2 + 2 * h3
  · rw [coord_hypersurfaceHilbert, Real.coe_toNNReal _ hc]
    have h1 := norm_boundaryKernelDiff_le_of_holderOnWith hn hν hν1.le hK hu
      (B := cliffordMulCoord (n + 1)) (fun x => (hC₂ x).2) (mk_self_mem_boundaryPairs hξ)
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_two]
    have hL : (0 : ℝ) ≤ L := L.2
    have := huM ξ hξ
    simp only [c]
    nlinarith [mul_nonneg hC₁0 hL]

/-- **The Hilbert transform is additive on `ν`-Hölder densities**, `0 < ν ≤ 1`, at boundary points:
the subtracted integrands are integrable. -/
theorem hypersurfaceHilbert_add_of_holderOnWith (hn : 2 ≤ n + 1) {ν L₁ L₂ : ℝ≥0} (hν : 0 < ν)
    (hν1 : ν ≤ 1) {u v : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanCliffordAlgebra (n + 1)}
    (hu : HolderOnWith L₁ ν (fun ζ => 𝔈 (u ζ)) D.boundary)
    (hv : HolderOnWith L₂ ν (fun ζ => 𝔈 (v ζ)) D.boundary)
    {ξ : EuclideanSpace ℝ (Fin (n + 1))} (hξ : ξ ∈ D.boundary) :
    hypersurfaceHilbert D (fun ζ => u ζ + v ζ) ξ =
      hypersurfaceHilbert D u ξ + hypersurfaceHilbert D v ξ := by
  have hi : ∀ {w : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanCliffordAlgebra (n + 1)} {L : ℝ≥0},
      HolderOnWith L ν (fun ζ => 𝔈 (w ζ)) D.boundary →
      Integrable (fun ζ => 𝔈 (fundamentalSolution (n + 1) (euclideanSpaceEquiv (n + 1) ζ -
        euclideanSpaceEquiv (n + 1) ξ) * cliffordNormal D ζ * (w ζ - w ξ))) D.surfaceMeasure :=
    fun hw => (integrable_kernel_apply_sub_of_holderOnWith hn hν hν1
      (isBoundaryKernel_hypersurfaceCauchyKernel D) hw (B := cliffordMulCoord (n + 1))
      (mk_self_mem_boundaryPairs hξ)).congr (Eventually.of_forall fun ζ => by
        simp only [coord_fundamentalSolution_mul_mul, map_sub])
  have h : (fun ζ => 𝔈 (fundamentalSolution (n + 1) (euclideanSpaceEquiv (n + 1) ζ -
      euclideanSpaceEquiv (n + 1) ξ) * cliffordNormal D ζ * (u ζ + v ζ - (u ξ + v ξ)))) =
      fun ζ => 𝔈 (fundamentalSolution (n + 1) (euclideanSpaceEquiv (n + 1) ζ -
        euclideanSpaceEquiv (n + 1) ξ) * cliffordNormal D ζ * (u ζ - u ξ)) +
      𝔈 (fundamentalSolution (n + 1) (euclideanSpaceEquiv (n + 1) ζ -
        euclideanSpaceEquiv (n + 1) ξ) * cliffordNormal D ζ * (v ζ - v ξ)) :=
    funext fun ζ => by rw [add_sub_add_comm, mul_add, map_add]
  rw [hypersurfaceHilbert, hypersurfaceHilbert, hypersurfaceHilbert, h,
    integral_add (hi hu) (hi hv), map_add, smul_add]
  abel

end Hilbert

end CliffordAnalysis
