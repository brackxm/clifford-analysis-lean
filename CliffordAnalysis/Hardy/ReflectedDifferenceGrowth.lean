/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hardy.BoundaryValueContinuity
public import CliffordAnalysis.Harmonic.Liouville

/-!
# The reflected difference controls both sides

[BDS82, 26.6, p. 207]: for `f` monogenic in `Ω ∖ Ω̃`, the existence of the distributional limit
of `h(x₀, x) = f(x + x₀) − f(x − x₀)` as `x₀ → 0+` implies the existence of both boundary values
`∂±f`. The source's proof: `h` is harmonic in `Ω*₊`, so (25.7, 26.2) `x₀ᵏ h` is locally bounded;
`D̄ h = 2 ∂f/∂x₀`, so `∂f/∂x₀` satisfies estimates of the same type, hence so does `f`, and 26.2
applies. Here the growth form, in the CK model `ℝ × ℝⁿ` of the library:

* `norm_fderiv_le_of_harmonicOnNhd_pi` — the gradient estimate `‖Du(x)‖ ≤ N M / R` for
  `ℝ^ι`-valued harmonic functions on `B(x, R) ⊆ ℝᴺ` bounded by `M`, coordinatewise from
  `abs_fderiv_apply_le_of_harmonicOnNhd`;
* `norm_ckCoordinates_smoothCKConjugateDirac_le` — `|D̄ F| ≤ (1 + ∑ᵢ ‖eᵢ‖) ‖d F‖`;
* `exists_pow_mul_norm_le_of_reflected_difference` — **26.6 in growth form**: for `n ≥ 1` and
  `f` monogenic on `(]−ε, 0[ ∪ ]0, ε[) × U`, `x₀ᵏ |h(x₀, x)| ≤ C` on `]0, ε[ × U` gives, for every
  compact `K ⊆ U`, `x₀^{k+1} |f(±x₀, x)| ≤ C'` on `]0, δ] × K`;
* `exists_continuousOn_iterate_of_reflected_difference` — with the continuity step of 26.2
  (`exists_continuousOn_iterate_smoothCKTimeDerivative_eqOn`): near every point of `U`, an
  iterated `x₀`-primitive of `f` of order `2k + 3` on the side `x₀ > 0` extends continuously to
  `x₀ = 0`.

The derivative: on the Euclidean ball of radius `x₀/2` about `(x₀, x)`, `|h| ≤ C (x₀/2)^{−k}`, so
`|∂f/∂x₀| = |D̄ h|/2 = O(x₀^{−(k+1)})` (`smoothCKConjugateDirac_sub_comp_neg`); one integration from
`x₀ = δ` (`norm_le_add_rpow_of_hasDerivAt`) bounds `f` on the side `x₀ > 0`, and
`f(−x₀, x) = f(x₀, x) − h(x₀, x)` on the other.

## Deviations from the source

The source's hypothesis is the existence of `lim h` in `𝒟*_{(l)s}(Ω̃; A)`, which through 25.7 and
25.8 gives the growth bound used here as hypothesis; its conclusion, the existence of `∂±f`, is
replaced by the growth bound for `f` and, on the side `x₀ > 0`, the continuous extension of an
iterated primitive. The domain is the product `(]−ε, ε[ ∖ {0}) × U` rather than an `x₀`-normal
`Ω`, and the exponent grows by one. For the side `x₀ < 0` only the growth bound is stated: the
reflection `x₀ ↦ −x₀` does not preserve monogenicity.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set InnerProductSpace

namespace CliffordAnalysis

variable {n : ℕ}

/-- **The gradient estimate for vector-valued harmonic functions**: for `u : ℝᴺ → ℝ^ι` harmonic
on `B(x, R)`, continuous on `B̄(x, R)` and bounded there by `M`, `‖Du(x)‖ ≤ N M / R`, `N ≥ 2`. -/
theorem norm_fderiv_le_of_harmonicOnNhd_pi {N : ℕ} (hN : 2 ≤ N) {ι : Type*} [Fintype ι]
    {u : EuclideanSpace ℝ (Fin N) → ι → ℝ} {x : EuclideanSpace ℝ (Fin N)} {R M : ℝ} (hR : 0 < R)
    (hc : ContinuousOn u (Metric.closedBall x R)) (hu : HarmonicOnNhd u (Metric.ball x R))
    (hM : ∀ y ∈ Metric.closedBall x R, ‖u y‖ ≤ M) :
    ‖fderiv ℝ u x‖ ≤ N * M / R := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM x (Metric.mem_closedBall_self hR.le))
  have hdiff : DifferentiableAt ℝ u x :=
    (hu x (Metric.mem_ball_self hR)).1.differentiableAt (by simp)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun s => ?_
  have hs : fderiv ℝ u x v s = fderiv ℝ (fun y => u y s) x v := by
    have h := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) s).hasFDerivAt.comp x
      hdiff.hasFDerivAt).fderiv
    rw [show (fun y => u y s) = (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) s) ∘ u
      from rfl, h]
    rfl
  rw [hs, Real.norm_eq_abs]
  exact (abs_fderiv_apply_le_of_harmonicOnNhd hN hR
    ((continuous_apply s).comp_continuousOn hc)
    (hu.comp_CLM (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) s))
    (fun y hy => (norm_le_pi_norm (u y) s).trans (hM y hy)) v).trans_eq (by ring)

/-- **`D̄ = ∂₀ − D` is bounded by the derivative**: where the coordinates of `F` are
differentiable, `|D̄ F| ≤ (1 + ∑ᵢ ‖eᵢ‖) ‖d F‖`, `eᵢ` acting by left multiplication on
coordinates. -/
theorem norm_ckCoordinates_smoothCKConjugateDirac_le
    {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} {p : ℝ × EuclideanPoint n}
    (hF : DifferentiableAt ℝ (ckCoordinates F) p) :
    ‖ckCoordinates (smoothCKConjugateDirac F) p‖ ≤
      (1 + ∑ i, ‖cliffordCoordinateMulι (n := n) i‖) * ‖fderiv ℝ (ckCoordinates F) p‖ := by
  set A := fderiv ℝ (ckCoordinates F) p
  have hF' : HasFDerivAt (ckCoordinates F) A (p.1, p.2) := by simpa using hF.hasFDerivAt
  -- the time derivative
  have hT : ckCoordinates (smoothCKTimeDerivative F) p = A ((1 : ℝ), (0 : EuclideanPoint n)) := by
    have h1 := hasDerivAt_ckCoordinates_smoothCKTimeDerivative (t := p.1) (x := p.2)
      (by simpa using hF)
    have h2 : HasDerivAt (fun s => ckCoordinates F (s, p.2)) (A ((1 : ℝ), (0 : EuclideanPoint n)))
        p.1 := by
      have hp1 : HasDerivAt (fun s : ℝ => (s, p.2)) ((1 : ℝ), (0 : EuclideanPoint n)) p.1 :=
        (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
      exact hF'.comp_hasDerivAt p.1 hp1
    simpa using h1.unique h2
  -- the spatial Dirac operator
  set g : EuclideanPoint n → EuclideanCliffordAlgebra n := fun y => F (p.1, y)
  have hgc : cliffordCoordinates g = fun y => ckCoordinates F (p.1, y) := rfl
  have hgd : HasFDerivAt (cliffordCoordinates g)
      (A.comp (ContinuousLinearMap.inr ℝ ℝ (EuclideanPoint n))) p.2 := by
    rw [hgc]
    exact hF'.comp p.2 (hasFDerivAt_prodMk_right p.1 p.2)
  have hS : cliffordCoordinates (smoothDirac g) p.2 =
      ∑ i, cliffordCoordinateMulι i (A ((0 : ℝ), Pi.single i 1)) := by
    rw [cliffordCoordinates_smoothDirac_apply hgd.differentiableAt, hgd.fderiv]
    rfl
  have hsplit : ckCoordinates (smoothCKConjugateDirac F) p =
      ckCoordinates (smoothCKTimeDerivative F) p - cliffordCoordinates (smoothDirac g) p.2 := by
    simp only [ckCoordinates, smoothCKConjugateDirac, smoothCKSpatialDirac, map_sub,
      cliffordCoordinates_apply, g]
  rw [hsplit, hT, hS]
  have hnorm1 : ‖((1 : ℝ), (0 : EuclideanPoint n))‖ = 1 := by simp
  have hnorm2 : ∀ i : Fin n, ‖((0 : ℝ), (Pi.single i 1 : EuclideanPoint n))‖ = 1 := fun i => by
    simp [Pi.norm_single]
  calc ‖A ((1 : ℝ), (0 : EuclideanPoint n)) -
        ∑ i, cliffordCoordinateMulι i (A ((0 : ℝ), Pi.single i 1))‖
      ≤ ‖A ((1 : ℝ), (0 : EuclideanPoint n))‖ +
          ∑ i, ‖cliffordCoordinateMulι i (A ((0 : ℝ), Pi.single i 1))‖ :=
        (norm_sub_le _ _).trans (by gcongr; exact norm_sum_le _ _)
    _ ≤ ‖A‖ + ∑ i, ‖cliffordCoordinateMulι (n := n) i‖ * ‖A‖ := by
        gcongr with i
        · simpa [hnorm1] using A.le_opNorm ((1 : ℝ), (0 : EuclideanPoint n))
        · refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
          gcongr
          simpa [hnorm2 i] using A.le_opNorm ((0 : ℝ), (Pi.single i 1 : EuclideanPoint n))
    _ = (1 + ∑ i, ‖cliffordCoordinateMulι (n := n) i‖) * ‖A‖ := by
        rw [← Finset.sum_mul]; ring

/-- **[BDS82, 26.6, p. 207], in growth form**: for `n ≥ 1`, `U ⊆ ℝⁿ` open, `ε > 0` and `f`
monogenic on `(]−ε, 0[ ∪ ]0, ε[) × U`, if the reflected difference `h(x₀, x) = f(x₀, x) − f(−x₀, x)`
satisfies `x₀ᵏ |h(x₀, x)| ≤ C` on `]0, ε[ × U`, then for every compact `K ⊆ U` there are `δ > 0`
and `C'` with `x₀^{k+1} |f(±x₀, x)| ≤ C'` for `0 < x₀ ≤ δ`, `x ∈ K`. -/
theorem exists_pow_mul_norm_le_of_reflected_difference (hn : 1 ≤ n)
    {U : Set (EuclideanPoint n)} (hU : IsOpen U) {ε : ℝ} (hε : 0 < ε)
    {f : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hf : SmoothCKMonogenicOnNhd f ((Ioo (-ε) 0 ∪ Ioo 0 ε) ×ˢ U)) {C : ℝ} {k : ℕ}
    (hC : ∀ t ∈ Ioo 0 ε, ∀ x ∈ U,
      t ^ k * ‖ckCoordinates f (t, x) - ckCoordinates f (-t, x)‖ ≤ C)
    {K : Set (EuclideanPoint n)} (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ δ > 0, δ < ε ∧ ∃ C', ∀ t ∈ Ioc 0 δ, ∀ x ∈ K,
      t ^ (k + 1) * ‖ckCoordinates f (t, x)‖ ≤ C' ∧
        t ^ (k + 1) * ‖ckCoordinates f (-t, x)‖ ≤ C' := by
  set Ω := (Ioo (-ε) 0 ∪ Ioo 0 ε) ×ˢ U with hΩdef
  have hΩ : IsOpen Ω := (isOpen_Ioo.union isOpen_Ioo).prod hU
  set e := ckSpaceEquiv n
  obtain ⟨E', hE'⟩ : ∃ E' : ℝ × EuclideanPoint n →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)),
      E' = e.symm := ⟨_, rfl⟩
  set h : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n := fun q => f q - f (-q.1, q.2)
    with hhdef
  have hckh : ∀ q, ckCoordinates h q = ckCoordinates f q - ckCoordinates f (-q.1, q.2) :=
    fun q => by simp [ckCoordinates, hhdef, map_sub]
  obtain ⟨η, hη, hηU⟩ := hK.exists_cthickening_subset_open hU hKU
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = min (ε / 2) (min η 1) := ⟨_, rfl⟩
  have hδ : 0 < δ := by rw [hδdef]; exact lt_min (by positivity) (lt_min hη one_pos)
  have hδε : δ ≤ ε / 2 := by rw [hδdef]; exact min_le_left _ _
  have hδη : δ ≤ η := by rw [hδdef]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hδ1 : δ ≤ 1 := by rw [hδdef]; exact (min_le_right _ _).trans (min_le_right _ _)
  set C₀ := max C 0
  have hC₀ : 0 ≤ C₀ := le_max_right _ _
  set S := 1 + ∑ i, ‖cliffordCoordinateMulι (n := n) i‖
  have hS : 0 ≤ S := by positivity
  set K₂ := (1 / 2 : ℝ) * S * ‖E'‖ * ((n + 1 : ℕ) : ℝ) * C₀ * 2 ^ (k + 1) with hK₂def
  have hK₂ : 0 ≤ K₂ := by positivity
  have hH := harmonicOnNhd_ckCoordinates_sub_comp_neg hΩ hf
  have hpos : ∀ t ∈ Ioc 0 δ, ∀ x ∈ K, (t, x) ∈ Ω ∧ (-t, x) ∈ Ω := by
    intro t ht x hx
    have htε : t < ε := lt_of_le_of_lt (ht.2.trans hδε) (by linarith)
    exact ⟨⟨Or.inr ⟨ht.1, htε⟩, hKU hx⟩, ⟨Or.inl ⟨by linarith, by linarith [ht.1]⟩, hKU hx⟩⟩
  -- the derivative in `x₀` is `O(x₀^{−(k+1)})`
  have hderiv : ∀ t ∈ Ioc 0 δ, ∀ x ∈ K,
      ‖ckCoordinates (smoothCKTimeDerivative f) (t, x)‖ ≤ K₂ * t ^ (-((k : ℝ) + 1)) := by
    intro t ht x hx
    have ht0 : 0 < t := ht.1
    set p : ℝ × EuclideanPoint n := (t, x)
    set y₀ := e.symm p
    have hball : ∀ y ∈ Metric.closedBall y₀ (t / 2),
        e y ∈ Ω ∩ {q | (-q.1, q.2) ∈ Ω} ∧ t / 2 ≤ (e y).1 ∧ (e y).1 < ε := by
      intro y hy
      rw [Metric.mem_closedBall, dist_eq_norm] at hy
      have h0 : |(e y).1 - t| ≤ t / 2 := by
        have := PiLp.norm_apply_le (y - y₀) 0
        simp only [PiLp.sub_apply, Real.norm_eq_abs] at this
        have hy0 : y₀ 0 = t := by simp [y₀, p, e, ckSpaceEquiv]
        rw [hy0] at this
        simpa [e] using this.trans hy
      have hsp : (e y).2 ∈ U := by
        refine hηU (Metric.mem_cthickening_of_dist_le _ x η K hx ?_)
        refine (dist_pi_le_iff hη.le).2 fun j => ?_
        have := PiLp.norm_apply_le (y - y₀) j.succ
        simp only [PiLp.sub_apply, Real.norm_eq_abs] at this
        have hyj : y₀ j.succ = x j := by simp [y₀, p, e, ckSpaceEquiv]
        rw [hyj] at this
        rw [Real.dist_eq]
        simpa [e] using (this.trans hy).trans (by linarith [ht.2])
      rw [abs_le] at h0
      have hlt : (e y).1 < ε := by linarith [ht.2]
      refine ⟨⟨⟨Or.inr ⟨by linarith, hlt⟩, hsp⟩, ⟨Or.inl ⟨by linarith, by linarith⟩, hsp⟩⟩,
        by linarith, hlt⟩
    set u := ckCoordinates h ∘ e
    have hu_ball : HarmonicOnNhd u (Metric.ball y₀ (t / 2)) := fun y hy =>
      hH y (hball y (Metric.ball_subset_closedBall hy)).1
    have hu_cont : ContinuousOn u (Metric.closedBall y₀ (t / 2)) := fun y hy =>
      (hH y (hball y hy).1).1.continuousAt.continuousWithinAt
    set M := C₀ / (t / 2) ^ k
    have hu_bound : ∀ y ∈ Metric.closedBall y₀ (t / 2), ‖u y‖ ≤ M := fun y hy => by
      obtain ⟨-, hlo, hhi⟩ := hball y hy
      have h1 := hC (e y).1 ⟨by linarith, hhi⟩ (e y).2 (hball y hy).1.1.2
      simp only [u, Function.comp_apply, hckh]
      rw [le_div_iff₀ (by positivity)]
      calc _ ≤ ‖ckCoordinates f (e y) - ckCoordinates f (-(e y).1, (e y).2)‖ * (e y).1 ^ k := by
            gcongr
        _ ≤ C₀ := by rw [mul_comm]; exact h1.trans (le_max_left _ _)
    have hgrad := norm_fderiv_le_of_harmonicOnNhd_pi (N := n + 1) (by omega) (by positivity)
      hu_cont hu_ball hu_bound
    -- transport to `ℝ × ℝⁿ`
    have hud : HasFDerivAt u (fderiv ℝ u y₀) y₀ :=
      ((hH y₀ (hball y₀ (Metric.mem_closedBall_self (by positivity))).1).1.differentiableAt
        (by simp)).hasFDerivAt
    have hcomp : HasFDerivAt (ckCoordinates h)
        ((fderiv ℝ u y₀).comp E') p := by
      have hud' : HasFDerivAt u (fderiv ℝ u y₀) (E' p) := by
        rw [hE', ContinuousLinearEquiv.coe_coe]; exact hud
      exact (hud'.comp p E'.hasFDerivAt).congr_of_eventuallyEq
        (Eventually.of_forall fun q => by simp [u, hE'])
    have hDh := norm_ckCoordinates_smoothCKConjugateDirac_le hcomp.differentiableAt
    rw [hcomp.fderiv] at hDh
    have hfd : ‖(fderiv ℝ u y₀).comp E'‖ ≤
        ((n + 1 : ℕ) : ℝ) * M / (t / 2) * ‖E'‖ :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans (by gcongr)
    obtain ⟨hp, hp'⟩ := hpos t ht x hx
    have hT := smoothCKConjugateDirac_sub_comp_neg hΩ hf hp hp'
    have hT' : ckCoordinates (smoothCKTimeDerivative f) p =
        (1 / 2 : ℝ) • ckCoordinates (smoothCKConjugateDirac h) p := by
      simp only [ckCoordinates]
      rw [show smoothCKConjugateDirac h p = (2 : ℝ) • smoothCKTimeDerivative f p from hT,
        map_smul, smul_smul]
      norm_num
    rw [hT', norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hM : M = C₀ / (t / 2) ^ k := rfl
    calc 1 / 2 * ‖ckCoordinates (smoothCKConjugateDirac h) p‖
        ≤ 1 / 2 * (S * (((n + 1 : ℕ) : ℝ) * M / (t / 2) *
            ‖E'‖)) := by
          gcongr
          exact hDh.trans (mul_le_mul_of_nonneg_left hfd hS)
      _ = K₂ * t ^ (-((k : ℝ) + 1)) := by
          rw [hM, hK₂def, div_pow, Real.rpow_neg ht0.le, show ((k : ℝ) + 1) = ((k + 1 : ℕ) : ℝ) by
            push_cast; ring, Real.rpow_natCast]
          field_simp
          ring
  -- integrate in `x₀` from `δ`
  have hsub : ({δ} ×ˢ K : Set (ℝ × EuclideanPoint n)) ⊆ Ω := fun q hq => by
    rw [mem_prod, mem_singleton_iff] at hq
    rw [← Prod.mk.eta (p := q), hq.1]
    exact (hpos δ ⟨hδ, le_rfl⟩ q.2 hq.2).1
  have hcf : ContinuousOn (ckCoordinates f) Ω := fun q hq =>
    (hf q hq).1.continuousAt.continuousWithinAt
  have hTm := hf.smoothCKTimeDerivative (by omega) hΩ
  have hcT : ContinuousOn (ckCoordinates (smoothCKTimeDerivative f)) Ω := fun q hq =>
    (hTm q hq).1.continuousAt.continuousWithinAt
  obtain ⟨B, hB⟩ := (isCompact_singleton.prod hK).exists_bound_of_continuousOn (hcf.mono hsub)
  refine ⟨δ, hδ, by linarith, max B 0 + 2 * K₂ + C₀, fun t ht x hx => ?_⟩
  have ht0 : 0 < t := ht.1
  have ht1 : t ≤ 1 := ht.2.trans hδ1
  have hline : ∀ s ∈ Ioc 0 δ, (s, x) ∈ Ω := fun s hs => (hpos s hs x hx).1
  have hstep := norm_le_add_rpow_of_hasDerivAt (G := fun s => ckCoordinates f (s, x))
    (g := fun s => ckCoordinates (smoothCKTimeDerivative f) (s, x)) (a := (k : ℝ) + 1) hδ1
    (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]) hK₂
    (fun s hs => hasDerivAt_ckCoordinates_smoothCKTimeDerivative
      ((hf (s, x) (hline s ⟨hs.1, hs.2.le⟩)).1.differentiableAt (by simp)))
    (hcf.comp (continuous_id.prodMk continuous_const).continuousOn fun s hs => hline s hs)
    (hcT.comp (continuous_id.prodMk continuous_const).continuousOn fun s hs => hline s hs)
    (fun s hs => hderiv s hs x hx) ht
  have hBx : ‖ckCoordinates f (δ, x)‖ ≤ max B 0 := (hB (δ, x) ⟨rfl, hx⟩).trans (le_max_left _ _)
  have hpowle : t ^ (k + 1) ≤ 1 := pow_le_one₀ ht0.le ht1
  have hrp : t ^ (k + 1) * t ^ (-((k : ℝ) + 1 - 1 / 2)) = t ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add ht0]
    congr 1; push_cast; ring
  have hhalf : t ^ (1 / 2 : ℝ) ≤ 1 := Real.rpow_le_one ht0.le ht1 (by norm_num)
  have hplus : t ^ (k + 1) * ‖ckCoordinates f (t, x)‖ ≤ max B 0 + 2 * K₂ := by
    calc t ^ (k + 1) * ‖ckCoordinates f (t, x)‖
        ≤ t ^ (k + 1) * (‖ckCoordinates f (δ, x)‖ + 2 * K₂ * t ^ (-((k : ℝ) + 1 - 1 / 2))) := by
          gcongr
      _ = t ^ (k + 1) * ‖ckCoordinates f (δ, x)‖ + 2 * K₂ * t ^ (1 / 2 : ℝ) := by
          rw [mul_add, ← hrp]; ring
      _ ≤ 1 * max B 0 + 2 * K₂ * 1 := by
          gcongr
      _ = max B 0 + 2 * K₂ := by ring
  have htε : t ∈ Ioo 0 ε := ⟨ht0, lt_of_le_of_lt (ht.2.trans hδε) (by linarith)⟩
  have hdiff := hC t htε x (hKU hx)
  have hdiff' : t ^ (k + 1) * ‖ckCoordinates f (t, x) - ckCoordinates f (-t, x)‖ ≤ C₀ := by
    rw [pow_succ, mul_comm (t ^ k) t, mul_assoc]
    exact (mul_le_mul ht1 (hdiff.trans (le_max_left _ _)) (by positivity) zero_le_one).trans_eq
      (one_mul _)
  refine ⟨by linarith, ?_⟩
  calc t ^ (k + 1) * ‖ckCoordinates f (-t, x)‖
      ≤ t ^ (k + 1) * ‖ckCoordinates f (t, x)‖ +
          t ^ (k + 1) * ‖ckCoordinates f (t, x) - ckCoordinates f (-t, x)‖ := by
        rw [← mul_add]; gcongr; exact norm_le_norm_add_norm_sub _ _
    _ ≤ max B 0 + 2 * K₂ + C₀ := add_le_add hplus hdiff'

/-- **[BDS82, 26.6, p. 207] with 26.2 (iii) ⇒ (i)**: for `m ≥ 1`, if the reflected difference
of `f`, monogenic on `(]−ε, 0[ ∪ ]0, ε[) × U`, satisfies `x₀ᵏ |f(x₀, x) − f(−x₀, x)| ≤ C`, then
near every point of `U` an iterated `x₀`-primitive of order `2k + 3` of `f` on the side
`x₀ > 0` is monogenic and extends continuously to `x₀ = 0`. -/
theorem exists_continuousOn_iterate_of_reflected_difference {m : ℕ} (hm : 1 ≤ m)
    {U : Set (EuclideanPoint (m + 1))} (hU : IsOpen U) {ε : ℝ} (hε : 0 < ε)
    {f : ℝ × EuclideanPoint (m + 1) → EuclideanCliffordAlgebra (m + 1)}
    (hf : SmoothCKMonogenicOnNhd f ((Ioo (-ε) 0 ∪ Ioo 0 ε) ×ˢ U)) {C : ℝ} {k : ℕ}
    (hC : ∀ t ∈ Ioo 0 ε, ∀ x ∈ U,
      t ^ k * ‖ckCoordinates f (t, x) - ckCoordinates f (-t, x)‖ ≤ C)
    {x₀ : EuclideanPoint (m + 1)} (hx₀ : x₀ ∈ U) :
    ∃ r > 0, ∃ δ > 0, ∃ F : ℝ × EuclideanPoint (m + 1) → EuclideanCliffordAlgebra (m + 1),
      SmoothCKMonogenicOnNhd F (Ioo 0 δ ×ˢ Metric.ball x₀ r) ∧
      EqOn (smoothCKTimeDerivative^[2 * (k + 1) + 1] F) f (Ioo 0 δ ×ˢ Metric.ball x₀ r) ∧
      ∃ G : ℝ × EuclideanPoint (m + 1) → EuclideanCliffordCoordinates (m + 1),
        ContinuousOn G (Ico 0 δ ×ˢ Metric.ball x₀ r) ∧
          EqOn G (ckCoordinates F) (Ioo 0 δ ×ˢ Metric.ball x₀ r) := by
  obtain ⟨R, hR, hRU⟩ := Metric.isOpen_iff.1 hU x₀ hx₀
  have hKU : Metric.closedBall x₀ (R / 2) ⊆ U :=
    (Metric.closedBall_subset_ball (by linarith)).trans hRU
  obtain ⟨δ, hδ, hδε, C', hC'⟩ := exists_pow_mul_norm_le_of_reflected_difference (n := m + 1)
    (by omega) hU hε hf hC (isCompact_closedBall x₀ (R / 2)) hKU
  have hsub : Ioo 0 δ ×ˢ Metric.ball x₀ (R / 2) ⊆ (Ioo (-ε) 0 ∪ Ioo 0 ε) ×ˢ U := fun q hq =>
    ⟨Or.inr ⟨hq.1.1, hq.1.2.trans hδε⟩, hKU (Metric.ball_subset_closedBall hq.2)⟩
  obtain ⟨F, hF, hFf, G, hG, hGF⟩ := exists_continuousOn_iterate_smoothCKTimeDerivative_eqOn
    (n := m) (by omega) Metric.isOpen_ball hδ (hf.mono hsub) (C := C') (k := k + 1)
    fun q hq => (hC' q.1 ⟨hq.1.1, hq.1.2.le⟩ q.2 (Metric.ball_subset_closedBall hq.2)).1
  exact ⟨R / 2, by positivity, δ, hδ, F, hF, hFf, G, hG, hGF⟩

end CliffordAnalysis
