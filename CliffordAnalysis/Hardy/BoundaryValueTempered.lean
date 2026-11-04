/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hardy.BoundaryValueContinuity
public import CliffordAnalysis.Harmonic.DiracSolvabilityGrowth

/-!
# Tempered boundary values of monogenic functions of weak slow growth

[BDS82, 26.8, p. 208]: for `f ∈ M_{(r)}(Ω₊; A) ∩ S'_{(l)}(Ω₊; A)`, `Ω = ]−b, b[ × Ω̃` convex, the
boundary value `∂⁺f = lim_{x₀→0+} f(x + x₀)` exists in `S'_{(l)s}(Ω̃; A)`. The proof builds iterated
primitives `f_l = h_l + g_l`, `h_l(x₀, x) = ∫_{b/2}^{x₀} f_{l−1}(x + s) ds`,
`D₀ g_l = −f_{l−1}(b/2 + ·)` solved in `S'` (19.5), until `f_{l₀}` is continuous up to `x₀ = 0`
and of slow growth there. Here the case `Ω̃ = ℝ^{n+1}`, in function form:

* `exists_smoothCKMonogenicOnNhd_smoothCKTimeDerivative_eq_of_growth` — **a monogenic primitive of
  slow growth**: for `G` monogenic on `]0, b[ × ℝ^{n+1}` with `|G(c, x)| ≤ A (1 + |x|)^l`, some `F`
  monogenic there has `∂₀ F = G` and `|F(c, x)| ≤ A' (1 + |x|)^{2l+4}`; the source's `f_l`, with
  `g_l` from `D f = g` with slow growth (`exists_smoothDirac_eq_of_norm_le`, 19.4) in place of 19.5,
  and 20.3 with a given `ψ` (`smoothCKMonogenicOnNhd_integral_add`);
* `exists_continuousOn_iterate_of_norm_le_rpow_mul_pow` — **26.8 for `Ω̃ = ℝ^{n+1}`**: for `f`
  monogenic on `]0, b[ × ℝ^{n+1}` with `x₀ᵏ |f(x₀, x)| ≤ C (1 + |x|)^p`, some `F` monogenic there
  with `∂₀^{2k+1} F = f` has coordinates extending to a continuous `G` on `[0, b[ × ℝ^{n+1}` with
  `|G(x₀, x)| ≤ C' (1 + |x|)^N` for `0 ≤ x₀ ≤ c`, so that `∂⁺f = ∂₀^{2k+1} G(0, ·)` is tempered.

Each primitive lowers the exponent of `x₀` by `1/2` (`norm_le_add_rpow_of_hasDerivAt`, applied for
each `x` with the constant `B (1 + |x|)^N`), the polynomial degree in `x` growing from `N` to
`2N + 4`; after `2k` primitives the bound is `B (1 + |x|)^N`, and the last primitive is
`F(c, x) − ∫_{x₀}^c g(s, x) ds`, continuous up to `x₀ = 0` (`continuousOn_sub_intervalIntegral`).

## Deviations from the source

The source's hypothesis `f ∈ S'_{(l)}(Ω₊; A)` is replaced by its consequence through 25.3, the weak
slow growth (26.3) near `x₀ = 0`, `x₀ᵏ |f| ≤ C (1 + |x|)^p`; `Ω̃` is the whole space `ℝ^{n+1}`,
`n + 1 ≥ 2`, and the bound is assumed on `]0, b[` (for finite `b` the source's bound also allows
growth at `x₀ = b`, which here is avoided by shrinking `b`). The conclusion is the continuity and
slow growth of the primitive up to `x₀ = 0`; the distributional statement `∂⁺f ∈ S'` itself is not
formalized. The number `2k + 1` of primitives is explicit, and the source's 19.5 is replaced by
19.4 for the smooth data `f_{l−1}(c, ·)`. Corollary 25.4 for a convex `U ≠ ℝᴺ`, the coordinator's
first choice for this item, rests on [BDS82, 5.6 (ii)] (a stereographic transfer of `S(U)` and
`S'(U)`), which has no honest function-level form within reach.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set

namespace CliffordAnalysis

open ClassicalAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv (n + 1)

/-- **A monogenic `x₀`-primitive of slow growth** [BDS82, 26.8, proof, pp. 208–209]: for
`0 < c < b`, `n + 1 ≥ 2` and `G` monogenic on `]0, b[ × ℝ^{n+1}` with
`|G(c, x)| ≤ A (1 + |x|)^l`, some `F` monogenic there has `∂₀ F = G` and
`|F(c, x)| ≤ A' (1 + |x|)^{2l+4}`: `F(x₀, x) = ∫_c^{x₀} G(s, x) ds + ψ(x)` with `D ψ = −G(c, ·)`
of slow growth (19.4). -/
theorem exists_smoothCKMonogenicOnNhd_smoothCKTimeDerivative_eq_of_growth (hn : 2 ≤ n + 1)
    {b c : ℝ} (hc : 0 < c) (hcb : c < b)
    {G : ℝ × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hG : SmoothCKMonogenicOnNhd G (Ioo 0 b ×ˢ univ)) {A : ℝ} {l : ℕ}
    (hA : ∀ x, ‖ckCoordinates G (c, x)‖ ≤ A * (1 + euclideanNorm x) ^ l) :
    ∃ F : ℝ × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      SmoothCKMonogenicOnNhd F (Ioo 0 b ×ˢ univ) ∧
      (∀ p ∈ Ioo 0 b ×ˢ (univ : Set (EuclideanPoint (n + 1))),
        smoothCKTimeDerivative F p = G p) ∧
      ∃ A', ∀ x, ‖ckCoordinates F (c, x)‖ ≤ A' * (1 + euclideanNorm x) ^ (2 * l + 4) := by
  set Ω := Ioo 0 b ×ˢ (univ : Set (EuclideanPoint (n + 1))) with hΩdef
  have hΩ : IsOpen Ω := isOpen_Ioo.prod isOpen_univ
  set Ω' : Set (ℝ × EuclideanPoint (n + 1)) := (fun q => (q.1 + c, q.2)) ⁻¹' Ω
  have hΩ' : IsOpen Ω' := hΩ.preimage (by fun_prop)
  have hseg' : ∀ q ∈ Ω', ∀ s ∈ uIcc (0 : ℝ) q.1, (s, q.2) ∈ Ω' := by
    intro q hq s hs
    have hq1 : q.1 + c ∈ Ioo 0 b := hq.1
    refine ⟨?_, mem_univ _⟩
    show s + c ∈ Ioo 0 b
    rcases mem_uIcc.1 hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨by linarith, by linarith [hq1.2]⟩
    · exact ⟨by linarith [hq1.1], by linarith⟩
  have hG' : SmoothCKMonogenicOnNhd (fun q => G (q.1 + c, q.2)) Ω' :=
    fun q hq => (hG (q.1 + c, q.2) hq).comp_add_const
  have hcΩ : ∀ x : EuclideanPoint (n + 1), (c, x) ∈ Ω := fun x => ⟨⟨hc, hcb⟩, mem_univ _⟩
  -- the data `g = −G(c, ·)` is smooth and of slow growth
  set g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1) := fun x => -G (c, x)
  have hgc : cliffordCoordinates g = fun x => -ckCoordinates G (c, x) := by
    funext x; simp [g, cliffordCoordinates_apply, ckCoordinates]
  have hgs : ∀ m : ℕ, CliffordContDiffOn m g univ := fun m => by
    rw [CliffordContDiffOn, hgc]
    exact (contDiff_iff_contDiffAt.2 fun x => (((hG (c, x) (hcΩ x)).1.of_le
      (by exact_mod_cast le_top)).comp x (contDiffAt_const.prodMk contDiffAt_id)).neg).contDiffOn
  have hgb : ∀ x, ‖cliffordCoordinates g x‖ ≤ A * (1 + euclideanNorm x) ^ l := fun x => by
    rw [hgc, norm_neg]; exact hA x
  obtain ⟨ψ, hψreg, hψD, Cψ, hCψ⟩ := exists_smoothDirac_eq_of_norm_le hn (hgs 1) hgb
  have hψs : CliffordSmoothOn ψ ((fun x => ((0 : ℝ), x)) ⁻¹' Ω') :=
    contDiffOn_infty.2 fun m => (hψreg m (hgs m)).mono (subset_univ _)
  have h := smoothCKMonogenicOnNhd_integral_add hΩ' hseg' hG' hψs (fun x _ => by
    rw [hψD x]; simp [g])
  set F' := fun p : ℝ × EuclideanPoint (n + 1) => (𝔈).symm
    ((∫ s in (0 : ℝ)..p.1, ckCoordinates (fun q => G (q.1 + c, q.2)) (s, p.2)) +
      cliffordCoordinates ψ p.2) with hF'def
  have hmem : ∀ p ∈ Ω, (p.1 + -c, p.2) ∈ Ω' := fun p hp => by
    show (p.1 + -c + c, p.2) ∈ Ω
    simpa using hp
  refine ⟨fun p => F' (p.1 + -c, p.2), fun p hp => ?_, fun p hp => ?_, Cψ, fun x => ?_⟩
  · exact SmoothCKMonogenicAt.comp_add_const (h.1 _ (hmem p hp))
  · rw [smoothCKTimeDerivative_comp_add_const, h.2 _ (hmem p hp)]
    simp
  · simpa [hF'def, ckCoordinates] using hCψ x

/-- **[BDS82, 26.8, p. 208], for `Ω̃ = ℝ^{n+1}`, in function form**: for `n + 1 ≥ 2`, `b > 0` and
`f` monogenic on `]0, b[ × ℝ^{n+1}` of weak slow growth near `x₀ = 0`,
`x₀ᵏ |f(x₀, x)| ≤ C (1 + |x|)^p`, there are `F` monogenic on `]0, b[ × ℝ^{n+1}` with
`∂₀^{2k+1} F = f`, `0 < c < b`, `C'`, `N` and `G` continuous on `[0, b[ × ℝ^{n+1}` equal to the
coordinates of `F` on `]0, b[ × ℝ^{n+1}` with `|G(x₀, x)| ≤ C' (1 + |x|)^N` for `0 ≤ x₀ ≤ c`: the
boundary value `∂₀^{2k+1} G(0, ·)` is a tempered distribution. -/
theorem exists_continuousOn_iterate_of_norm_le_rpow_mul_pow (hn : 2 ≤ n + 1) {b : ℝ}
    (hb : 0 < b) {f : ℝ × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf : SmoothCKMonogenicOnNhd f (Ioo 0 b ×ˢ univ)) {C : ℝ} {p k : ℕ}
    (hC : ∀ t ∈ Ioo 0 b, ∀ x,
      t ^ k * ‖ckCoordinates f (t, x)‖ ≤ C * (1 + euclideanNorm x) ^ p) :
    ∃ F : ℝ × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      SmoothCKMonogenicOnNhd F (Ioo 0 b ×ˢ univ) ∧
      EqOn (smoothCKTimeDerivative^[2 * k + 1] F) f (Ioo 0 b ×ˢ univ) ∧
      ∃ c > 0, c < b ∧ ∃ C' N,
        ∃ G : ℝ × EuclideanPoint (n + 1) → EuclideanCliffordCoordinates (n + 1),
        ContinuousOn G (Ico 0 b ×ˢ univ) ∧ EqOn G (ckCoordinates F) (Ioo 0 b ×ˢ univ) ∧
        ∀ t ∈ Icc 0 c, ∀ x, ‖G (t, x)‖ ≤ C' * (1 + euclideanNorm x) ^ N := by
  set Ω := Ioo 0 b ×ˢ (univ : Set (EuclideanPoint (n + 1))) with hΩdef
  have hΩ : IsOpen Ω := isOpen_Ioo.prod isOpen_univ
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = min (b / 2) 1 := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hcdef]; exact lt_min (by positivity) one_pos
  have hcb : c < b := by rw [hcdef]; exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hc1 : c ≤ 1 := by rw [hcdef]; exact min_le_right _ _
  have hline : ∀ t ∈ Ioc 0 c, ∀ x : EuclideanPoint (n + 1), (t, x) ∈ Ω := fun t ht x =>
    ⟨⟨ht.1, lt_of_le_of_lt ht.2 hcb⟩, mem_univ _⟩
  have hnorm1 : ∀ x : EuclideanPoint (n + 1), 1 ≤ 1 + euclideanNorm x := fun x => by
    linarith [euclideanNorm_nonneg x]
  -- one step: from a bound `B (1 + |x|)^N t^{−a}` to `B' (1 + |x|)^{N'} t^{−(a − 1/2)}`
  have hstep : ∀ (F₀ : ℝ × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)),
      SmoothCKMonogenicOnNhd F₀ Ω → ∀ (B a : ℝ) (N : ℕ), 0 ≤ B → 1 / 2 ≤ a →
      (∀ t ∈ Ioc 0 c, ∀ x, ‖ckCoordinates F₀ (t, x)‖ ≤
        B * (1 + euclideanNorm x) ^ N * t ^ (-a)) →
      ∃ F₁ : ℝ × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
        SmoothCKMonogenicOnNhd F₁ Ω ∧ (∀ q ∈ Ω, smoothCKTimeDerivative F₁ q = F₀ q) ∧
        ∃ B' N', 0 ≤ B' ∧ ∀ t ∈ Ioc 0 c, ∀ x, ‖ckCoordinates F₁ (t, x)‖ ≤
          B' * (1 + euclideanNorm x) ^ N' * t ^ (-(a - 1 / 2)) := by
    intro F₀ hF₀ B a N hB ha hbd
    have hAc : ∀ x, ‖ckCoordinates F₀ (c, x)‖ ≤ (B * c ^ (-a)) * (1 + euclideanNorm x) ^ N :=
      fun x => (hbd c ⟨hc0, le_rfl⟩ x).trans (le_of_eq (by ring))
    obtain ⟨F₁, hF₁, hT, A', hA'⟩ :=
      exists_smoothCKMonogenicOnNhd_smoothCKTimeDerivative_eq_of_growth hn hc0 hcb hF₀ hAc
    refine ⟨F₁, hF₁, hT, max A' 0 + 2 * B, 2 * N + 4, by positivity, fun t ht x => ?_⟩
    have ht0 : 0 < t := ht.1
    have hcont : ∀ (H : ℝ × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)),
        SmoothCKMonogenicOnNhd H Ω →
        ContinuousOn (fun s => ckCoordinates H (s, x)) (Ioc 0 c) := fun H hH s hs =>
      (ContinuousAt.comp (x := s) (f := fun s' : ℝ => (s', x))
        (hH (s, x) (hline s hs x)).1.continuousAt
        (continuous_id.prodMk continuous_const).continuousAt).continuousWithinAt
    have hrp := norm_le_add_rpow_of_hasDerivAt (G := fun s => ckCoordinates F₁ (s, x))
      (g := fun s => ckCoordinates F₀ (s, x)) (C := B * (1 + euclideanNorm x) ^ N) hc1 ha
      (mul_nonneg hB (pow_nonneg (by linarith [hnorm1 x]) _))
      (fun s hs => by
        have h := hasDerivAt_ckCoordinates_smoothCKTimeDerivative
          ((hF₁ (s, x) (hline s ⟨hs.1, hs.2.le⟩ x)).1.differentiableAt (by simp))
        have e : ckCoordinates (smoothCKTimeDerivative F₁) (s, x) = ckCoordinates F₀ (s, x) := by
          simp only [ckCoordinates]; rw [hT _ (hline s ⟨hs.1, hs.2.le⟩ x)]
        rwa [e] at h)
      (hcont F₁ hF₁) (hcont F₀ hF₀) (fun s hs => hbd s hs x) ht
    have hone : 1 ≤ t ^ (-(a - 1 / 2)) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht0 (ht.2.trans hc1) (by linarith)
    have hpow : (1 + euclideanNorm x) ^ N ≤ (1 + euclideanNorm x) ^ (2 * N + 4) :=
      pow_le_pow_right₀ (hnorm1 x) (by omega)
    have hX : 0 ≤ (1 + euclideanNorm x) ^ (2 * N + 4) := pow_nonneg (by linarith [hnorm1 x]) _
    have hT0 : 0 ≤ t ^ (-(a - 1 / 2)) := Real.rpow_nonneg ht0.le _
    have hcx : ‖ckCoordinates F₁ (c, x)‖ ≤
        max A' 0 * (1 + euclideanNorm x) ^ (2 * N + 4) * t ^ (-(a - 1 / 2)) :=
      (hA' x).trans ((mul_le_mul_of_nonneg_right (le_max_left _ _) hX).trans
        (le_mul_of_one_le_right (mul_nonneg (le_max_right _ _) hX) hone))
    calc ‖ckCoordinates F₁ (t, x)‖
        ≤ ‖ckCoordinates F₁ (c, x)‖ + 2 * (B * (1 + euclideanNorm x) ^ N) *
            t ^ (-(a - 1 / 2)) := hrp
      _ ≤ max A' 0 * (1 + euclideanNorm x) ^ (2 * N + 4) * t ^ (-(a - 1 / 2)) +
            2 * (B * (1 + euclideanNorm x) ^ (2 * N + 4)) * t ^ (-(a - 1 / 2)) := by
          gcongr
      _ = (max A' 0 + 2 * B) * (1 + euclideanNorm x) ^ (2 * N + 4) * t ^ (-(a - 1 / 2)) := by
          ring
  -- the iterated primitives of order `≤ 2k`
  have hind : ∀ j, j ≤ 2 * k → ∃ Fj : ℝ × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      SmoothCKMonogenicOnNhd Fj Ω ∧ EqOn (smoothCKTimeDerivative^[j] Fj) f Ω ∧
      ∃ B N, 0 ≤ B ∧ ∀ t ∈ Ioc 0 c, ∀ x, ‖ckCoordinates Fj (t, x)‖ ≤
        B * (1 + euclideanNorm x) ^ N * t ^ (-((k : ℝ) - j / 2)) := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨f, hf, fun _ _ => rfl, max C 0, p, le_max_right _ _, fun t ht x => ?_⟩
      have ht0 : 0 < t := ht.1
      have h1 := hC t ⟨ht0, lt_of_le_of_lt ht.2 hcb⟩ x
      have htk : 0 < t ^ k := pow_pos ht0 k
      have hX : 0 ≤ (1 + euclideanNorm x) ^ p := pow_nonneg (by linarith [hnorm1 x]) _
      rw [Nat.cast_zero, zero_div, sub_zero, Real.rpow_neg ht0.le, Real.rpow_natCast,
        ← div_eq_mul_inv, le_div_iff₀ htk]
      exact (mul_comm _ _).trans_le (h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hX))
    | succ j ih =>
      intro hj
      obtain ⟨Fj, hFj, hEq, B, N, hB, hbd⟩ := ih (by omega)
      have ha : 1 / 2 ≤ (k : ℝ) - j / 2 := by
        have : ((j + 1 : ℕ) : ℝ) ≤ 2 * k := by exact_mod_cast hj
        push_cast at this; linarith
      obtain ⟨F₁, hF₁, hT, B', N', hB', hbd'⟩ := hstep Fj hFj B _ N hB ha hbd
      refine ⟨F₁, hF₁, fun q hq => ?_, B', N', hB', fun t ht x => ?_⟩
      · rw [Function.iterate_succ_apply,
          iterate_smoothCKTimeDerivative_congr_of_eqOn hΩ (fun q hq => hT q hq) j hq]
        exact hEq hq
      · rw [show -((k : ℝ) - ((j + 1 : ℕ) : ℝ) / 2) = -((k : ℝ) - j / 2 - 1 / 2) by push_cast; ring]
        exact hbd' t ht x
  obtain ⟨Fk, hFk, hEqk, B, N, hB, hbdk⟩ := hind (2 * k) le_rfl
  have hzero : ∀ t ∈ Ioc 0 c, ∀ x, ‖ckCoordinates Fk (t, x)‖ ≤ B * (1 + euclideanNorm x) ^ N :=
    fun t ht x => by
      have := hbdk t ht x
      rwa [show -((k : ℝ) - ((2 * k : ℕ) : ℝ) / 2) = 0 by push_cast; ring, Real.rpow_zero,
        mul_one] at this
  have hAc : ∀ x, ‖ckCoordinates Fk (c, x)‖ ≤ B * (1 + euclideanNorm x) ^ N :=
    fun x => hzero c ⟨hc0, le_rfl⟩ x
  obtain ⟨F, hF, hT, A', hA'⟩ :=
    exists_smoothCKMonogenicOnNhd_smoothCKTimeDerivative_eq_of_growth hn hc0 hcb hFk hAc
  have hEqF : EqOn (smoothCKTimeDerivative^[2 * k + 1] F) f Ω := fun q hq => by
    rw [Function.iterate_succ_apply,
      iterate_smoothCKTimeDerivative_congr_of_eqOn hΩ (fun q hq => hT q hq) (2 * k) hq]
    exact hEqk hq
  -- continuity and the integral representation
  have hcontΩ : ∀ (H : ℝ × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)),
      SmoothCKMonogenicOnNhd H Ω → ContinuousOn (ckCoordinates H) Ω := fun H hH q hq =>
    (hH q hq).1.continuousAt.continuousWithinAt
  have hsubΩ : ∀ V : Set (EuclideanPoint (n + 1)), Ioc 0 c ×ˢ V ⊆ Ω := fun V q hq =>
    hline q.1 hq.1 q.2
  set g := ckCoordinates Fk
  have hderF : ∀ x ∈ (univ : Set (EuclideanPoint (n + 1))), ∀ t ∈ Ioo 0 c,
      HasDerivAt (fun s => ckCoordinates F (s, x)) (g (t, x)) t := by
    intro x _ t ht
    have hq := hline t ⟨ht.1, ht.2.le⟩ x
    have h := hasDerivAt_ckCoordinates_smoothCKTimeDerivative
      ((hF (t, x) hq).1.differentiableAt (by simp))
    have e : ckCoordinates (smoothCKTimeDerivative F) (t, x) = g (t, x) := by
      simp only [g, ckCoordinates]; rw [hT _ hq]
    rwa [e] at h
  have hFc : ∀ x ∈ (univ : Set (EuclideanPoint (n + 1))),
      ContinuousOn (fun s => ckCoordinates F (s, x)) (Ioc 0 c) := fun x _ =>
    (hcontΩ F hF).comp (continuous_id.prodMk continuous_const).continuousOn
      fun s hs => hline s hs x
  have hrep : ∀ q ∈ Ioc 0 c ×ˢ (univ : Set (EuclideanPoint (n + 1))),
      ckCoordinates F (c, q.2) - ∫ s in q.1..c, g (s, q.2) = ckCoordinates F q :=
    fun q hq => sub_intervalIntegral_eq hderF hFc ((hcontΩ Fk hFk).mono (hsubΩ univ)) hq
  set G : ℝ × EuclideanPoint (n + 1) → EuclideanCliffordCoordinates (n + 1) := fun q =>
    if 0 < q.1 then ckCoordinates F q else ckCoordinates F (c, q.2) - ∫ s in (0 : ℝ)..c, g (s, q.2)
    with hGdef
  have hGform : ∀ q ∈ Icc 0 c ×ˢ (univ : Set (EuclideanPoint (n + 1))),
      G q = ckCoordinates F (c, q.2) - ∫ s in q.1..c, g (s, q.2) := by
    intro q hq
    rcases eq_or_lt_of_le hq.1.1 with hq0 | hq0
    · simp only [hGdef, ← hq0, lt_irrefl, ↓reduceIte]
    · simp only [hGdef, hq0, ↓reduceIte]
      exact (hrep q ⟨⟨hq0, hq.1.2⟩, mem_univ _⟩).symm
  refine ⟨F, hF, hEqF, c, hc0, hcb, max A' 0 + B, 2 * N + 4, G, fun q hq => ?_,
    fun q hq => by simp only [hGdef, hq.1.1, ↓reduceIte], fun t ht x => ?_⟩
  · rcases eq_or_lt_of_le hq.1.1 with hq0 | hq0
    · -- at the boundary
      set V := Metric.closedBall q.2 1
      obtain ⟨M, hM⟩ := (isCompact_closedBall q.2 1).exists_bound_of_continuousOn
        (f := fun y : EuclideanPoint (n + 1) => B * (1 + euclideanNorm y) ^ N)
        ((continuous_const.mul
          ((continuous_const.add continuous_euclideanNorm).pow N)).continuousOn)
      have hgM : ∀ r ∈ Ioc 0 c ×ˢ V, ‖g r‖ ≤ M := fun r hr =>
        (hzero r.1 hr.1 r.2).trans ((Real.le_norm_self _).trans (hM r.2 hr.2))
      have hGc : ContinuousOn (fun y => ckCoordinates F (c, y)) V :=
        (hcontΩ F hF).comp (continuous_const.prodMk continuous_id).continuousOn
          fun y _ => hline c ⟨hc0, le_rfl⟩ y
      have hcontG := continuousOn_sub_intervalIntegral hc0.le
        ((hcontΩ Fk hFk).mono (hsubΩ V)) hgM hGc
      have hqS : q ∈ Icc 0 c ×ˢ V := ⟨⟨hq.1.1, by rw [← hq0]; exact hc0.le⟩,
        Metric.mem_closedBall_self zero_le_one⟩
      have hGeq : EqOn G (fun r => ckCoordinates F (c, r.2) - ∫ s in r.1..c, g (s, r.2))
          (Icc 0 c ×ˢ V) := fun r hr => hGform r ⟨hr.1, mem_univ _⟩
      have hW : Icc 0 c ×ˢ V ∈ 𝓝[Ico 0 b ×ˢ univ] q := by
        have hopen : IsOpen (Iio c ×ˢ Metric.ball q.2 1) := isOpen_Iio.prod Metric.isOpen_ball
        have hmem : q ∈ Iio c ×ˢ Metric.ball q.2 1 :=
          ⟨by rw [mem_Iio, ← hq0]; exact hc0, Metric.mem_ball_self one_pos⟩
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hopen.mem_nhds hmem)]
          with r hr1 hr2
        exact ⟨⟨hr1.1.1, le_of_lt hr2.1⟩, Metric.ball_subset_closedBall hr2.2⟩
      exact ((hcontG q hqS).congr hGeq (hGeq hqS)).mono_of_mem_nhdsWithin hW
    · -- inside
      have hqΩ : q ∈ Ω := ⟨⟨hq0, hq.1.2⟩, mem_univ _⟩
      have hev : G =ᶠ[𝓝 q] ckCoordinates F := by
        filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds hq0] with r hr
        simp only [hGdef, hr, ↓reduceIte]
      exact ((hcontΩ F hF q hqΩ).continuousAt (hΩ.mem_nhds hqΩ)).congr hev.symm
        |>.continuousWithinAt
  · -- the growth bound on `[0, c]`
    rw [hGform (t, x) ⟨ht, mem_univ _⟩]
    have hX : 0 ≤ (1 + euclideanNorm x) ^ (2 * N + 4) := pow_nonneg (by linarith [hnorm1 x]) _
    have hpow : (1 + euclideanNorm x) ^ N ≤ (1 + euclideanNorm x) ^ (2 * N + 4) :=
      pow_le_pow_right₀ (hnorm1 x) (by omega)
    have hint : ‖∫ s in t..c, g (s, x)‖ ≤ B * (1 + euclideanNorm x) ^ N * |c - t| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => ?_
      rw [uIoc_of_le ht.2] at hs
      exact hzero s ⟨lt_of_le_of_lt ht.1 hs.1, hs.2⟩ x
    have hct : |c - t| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    calc ‖ckCoordinates F (c, x) - ∫ s in t..c, g (s, x)‖
        ≤ ‖ckCoordinates F (c, x)‖ + ‖∫ s in t..c, g (s, x)‖ := norm_sub_le _ _
      _ ≤ max A' 0 * (1 + euclideanNorm x) ^ (2 * N + 4) +
            B * (1 + euclideanNorm x) ^ (2 * N + 4) * 1 := by
          gcongr
          · exact (hA' x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hX)
          · exact hint.trans (mul_le_mul (mul_le_mul_of_nonneg_left hpow hB) hct
              (abs_nonneg _) (mul_nonneg hB hX))
      _ = (max A' 0 + B) * (1 + euclideanNorm x) ^ (2 * N + 4) := by ring

end CliffordAnalysis