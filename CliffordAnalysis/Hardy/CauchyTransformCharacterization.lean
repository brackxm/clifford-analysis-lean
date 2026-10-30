/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hardy.CauchyTransformJump
public import CliffordAnalysis.FunctionTheory.CKPrimitive
public import CliffordAnalysis.FunctionTheory.ConjugateHarmonic
public import CliffordAnalysis.CKSmooth.Painleve
public import CliffordAnalysis.CKSmooth.Classical

/-!
# Monogenic functions determined by their jump across `x₀ = 0`

[BDS82, 27.4, p. 211], [BDS82, 27.8–27.9, pp. 213–215], for functions. The source represents
distributions on `ℝⁿ` as boundary values `BV f = lim f(x + x₀) − lim f(x − x₀)` of functions
monogenic off `x₀ = 0`; here the boundary values are one-sided limits of functions, taken within
the half spaces `x₀ > 0` and `x₀ < 0`.

* `smoothCKMonogenicOnNhd_piecewise_of_tendsto` — the removability behind both statements: `F`
  monogenic on `Ω ∖ Z`, `Z` a closed subset of `x₀ = 0`, with a limit `c(p)` within `x₀ ≠ 0` at each
  `p ∈ Ω ∩ Z`, is, redefined as `c` on `Z`, monogenic on `Ω` — Painlevé's theorem
  (`smoothCKMonogenicOnNhd_of_tendsto_diff_hyperplane`, [BDS82, 10.6]).
* `exists_smoothCKMonogenicOnNhd_eq_sub_of_jump_eq` — **the uniqueness half of the representation
  theorem** [BDS82, 27.4, p. 211]: if `f`, `g` are monogenic in `Ω ∖ {x₀ = 0}` with one-sided
  limits `f^±`, `g^±` on `Ω ∩ {x₀ = 0}` and `BV f = f⁺ − f⁻ = g⁺ − g⁻ = BV g`, then `f − g` extends
  to a function monogenic on `Ω`.
* `eq_zero_of_smoothCKMonogenicOnNhd_univ_of_tendsto_cocompact` — a function monogenic on
  `ℝ^{n+1}` and tending to `0` at infinity vanishes: Liouville's theorem
  (`eq_const_of_smoothCKMonogenicOnNhd_univ`, [BDS82, 12.3.11]), the last step of the proof of 27.8.
* `eqOn_of_jump_eq` — **a function monogenic off a compact `K ⊂ ℝⁿ` and vanishing at infinity is
  determined by its jump on `K`** [BDS82, 27.8, p. 213], the injectivity of
  `BV : M_{(r)E*} → E*_{(1)}(ℝⁿ; A)` [BDS82, 27.9 (iii), p. 215]; `eqOn_zero_of_jump_eq_zero`
  for `g = 0`.
* `eqOn_inv_smul_cliffordCauchyTransform` — **such a function is the Cauchy transform of its
  jump** in the form the proof of 27.8 uses: if `f − ω_{n+1}⁻¹ T̂φ` has limits within `x₀ ≠ 0` at
  the points of `K ⊇ supp φ`, then `f = ω_{n+1}⁻¹ T̂φ` off `K`, `T̂` the Cauchy transform of
  `Hardy/CauchyTransform.lean`.

The source's boundary values are distributional limits of `f(x ± x₀)` as `x₀ → 0+`; pointwise
vertical limits would not suffice for the removability
(`exists_tendsto_vertical_not_smoothCKMonogenic`), so the limits are taken within the half spaces.
Here the jump of `T̂φ` is used only as a vertical limit
(`tendsto_inv_smul_cliffordCauchyTransform_sub_neg`), so the last statement keeps the hypothesis
on `f − ω_{n+1}⁻¹ T̂φ`; for Hölder `φ`, `Hardy/CauchyTransformBoundaryValues.lean` drops it.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Set

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv n

/-- **Removability over a closed subset of `x₀ = 0`**, `n ≥ 1`: for `Ω` open, `Z` closed inside
`x₀ = 0`, `F` monogenic on `Ω ∖ Z` whose coordinates tend to `c(p)` within `x₀ ≠ 0` at each
`p ∈ Ω ∩ Z`, the function equal to `c` on `Z` and to `F` off `Z` is monogenic on `Ω` — by
Painlevé's theorem [BDS82, 10.6, p. 64]. -/
theorem smoothCKMonogenicOnNhd_piecewise_of_tendsto (hn : 1 ≤ n)
    {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω Z : Set (ℝ × EuclideanPoint n)}
    [DecidablePred (· ∈ Z)] (hΩ : IsOpen Ω) (hZ : IsClosed Z) (hZ0 : ∀ p ∈ Z, p.1 = 0)
    (hF : SmoothCKMonogenicOnNhd F (Ω \ Z))
    {c : ℝ × EuclideanPoint n → EuclideanCliffordCoordinates n}
    (hc : ∀ p ∈ Ω ∩ Z, Tendsto (ckCoordinates F) (𝓝[{q | q.1 ≠ 0}] p) (𝓝 (c p))) :
    SmoothCKMonogenicOnNhd (Z.piecewise (fun q => (𝔈).symm (c q)) F) Ω := by
  set G := Z.piecewise (fun q => (𝔈).symm (c q)) F with hGdef
  have hGF : ∀ q ∉ Z, G q = F q := fun q hq => by simp [hGdef, hq]
  have hG : SmoothCKMonogenicOnNhd G (Ω \ Z) := fun p hp =>
    (hF p hp).congr_of_eventuallyEq <| by
      filter_upwards [hZ.isOpen_compl.mem_nhds hp.2] with q hq
      exact (hGF q hq).symm
  refine smoothCKMonogenicOnNhd_of_tendsto_diff_hyperplane hn hΩ
    (hG.mono fun p hp => ⟨hp.1, fun hpZ => hp.2 (hZ0 p hpZ)⟩) fun p hp hp0 => ?_
  by_cases hpZ : p ∈ Z
  · have hGp : ckCoordinates G p = c p := by simp [ckCoordinates, hGdef, hpZ]
    rw [hGp]
    have h1 := (hc p ⟨hp, hpZ⟩).mono_left
      (nhdsWithin_mono p (fun q (hq : q ∈ Ω \ {q | q.1 = 0}) => (hq.2 : q.1 ≠ 0)))
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with q hq
    have hqZ : q ∉ Z := fun h => hq.2 (hZ0 q h)
    simp [ckCoordinates, hGF q hqZ]
  · exact ((hG p ⟨hp, hpZ⟩).1.continuousAt.tendsto).mono_left nhdsWithin_le_nhds

/-- **A monogenic function vanishing at infinity is zero**, `n ≥ 1`: `G` monogenic on `ℝ^{n+1}`
with coordinates tending to `0` at infinity is `0` — Liouville's theorem [BDS82, 12.3.11, p. 99],
as in the proof of [BDS82, 27.8, p. 214]. -/
theorem eq_zero_of_smoothCKMonogenicOnNhd_univ_of_tendsto_cocompact (hn : 1 ≤ n)
    {G : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hG : SmoothCKMonogenicOnNhd G univ)
    (hlim : Tendsto (ckCoordinates G) (cocompact _) (𝓝 0)) (p : ℝ × EuclideanPoint n) :
    G p = 0 := by
  have hcont : Continuous (ckCoordinates G) :=
    continuous_iff_continuousAt.2 fun q => (hG q trivial).1.continuousAt
  obtain ⟨t, ht, hts⟩ := mem_cocompact.1
    (hlim.eventually (Metric.closedBall_mem_nhds (0 : EuclideanCliffordCoordinates n) one_pos))
  obtain ⟨M, hM⟩ := ht.exists_bound_of_continuousOn hcont.continuousOn
  have hb : ∀ q, ‖ckCoordinates G q‖ ≤ max M 1 := fun q => by
    by_cases hq : q ∈ t
    · exact (hM q hq).trans (le_max_left _ _)
    · have h := hts hq
      simp only [dist_zero_right] at h
      exact h.trans (le_max_right _ _)
  have hconst : ∀ q, G q = G p := fun q => eq_const_of_smoothCKMonogenicOnNhd_univ hn hG hb q p
  have hlim' : Tendsto (fun _ : ℝ × EuclideanPoint n => ckCoordinates G p) (cocompact _)
      (𝓝 0) := by
    refine hlim.congr fun q => ?_
    simp [ckCoordinates, hconst q]
  have h0 : ckCoordinates G p = 0 := tendsto_nhds_unique tendsto_const_nhds hlim'
  simpa [ckCoordinates] using h0

/-- One-sided limits with equal values give the limit within `x₀ ≠ 0`. -/
theorem tendsto_nhdsWithin_ne_of_pos_of_neg
    {u : ℝ × EuclideanPoint n → EuclideanCliffordCoordinates n} {p : ℝ × EuclideanPoint n}
    {L : EuclideanCliffordCoordinates n} (hpos : Tendsto u (𝓝[{q | 0 < q.1}] p) (𝓝 L))
    (hneg : Tendsto u (𝓝[{q | q.1 < 0}] p) (𝓝 L)) :
    Tendsto u (𝓝[{q | q.1 ≠ 0}] p) (𝓝 L) := by
  have hset : {q : ℝ × EuclideanPoint n | q.1 ≠ 0} = {q | 0 < q.1} ∪ {q | q.1 < 0} := by
    ext q
    exact ne_iff_lt_or_gt.trans or_comm
  rw [hset, nhdsWithin_union]
  exact hpos.sup hneg

/-- **Functions with the same boundary values differ by a monogenic function**
[BDS82, 27.4, p. 211], `n ≥ 1`: for `Ω` open, `f`, `g` monogenic on `Ω ∖ {x₀ = 0}` whose
coordinates have, at each `(0, t) ∈ Ω`, the limits `f^±(t)`, `g^±(t)` within `x₀ > 0` and `x₀ < 0`,
and with `BV f = f⁺ − f⁻ = g⁺ − g⁻ = BV g` there, `f − g` extends to a function monogenic on `Ω`. -/
theorem exists_smoothCKMonogenicOnNhd_eq_sub_of_jump_eq (hn : 1 ≤ n)
    {f g : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (ℝ × EuclideanPoint n)}
    (hΩ : IsOpen Ω) (hf : SmoothCKMonogenicOnNhd f (Ω \ {q | q.1 = 0}))
    (hg : SmoothCKMonogenicOnNhd g (Ω \ {q | q.1 = 0}))
    {fp fm gp gm : EuclideanPoint n → EuclideanCliffordCoordinates n}
    (hfp : ∀ t, ((0 : ℝ), t) ∈ Ω →
      Tendsto (ckCoordinates f) (𝓝[{q | 0 < q.1}] ((0 : ℝ), t)) (𝓝 (fp t)))
    (hfm : ∀ t, ((0 : ℝ), t) ∈ Ω →
      Tendsto (ckCoordinates f) (𝓝[{q | q.1 < 0}] ((0 : ℝ), t)) (𝓝 (fm t)))
    (hgp : ∀ t, ((0 : ℝ), t) ∈ Ω →
      Tendsto (ckCoordinates g) (𝓝[{q | 0 < q.1}] ((0 : ℝ), t)) (𝓝 (gp t)))
    (hgm : ∀ t, ((0 : ℝ), t) ∈ Ω →
      Tendsto (ckCoordinates g) (𝓝[{q | q.1 < 0}] ((0 : ℝ), t)) (𝓝 (gm t)))
    (hjump : ∀ t, ((0 : ℝ), t) ∈ Ω → fp t - fm t = gp t - gm t) :
    ∃ h : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n, SmoothCKMonogenicOnNhd h Ω ∧
      ∀ q ∈ Ω, q.1 ≠ 0 → h q = f q - g q := by
  classical
  set Z : Set (ℝ × EuclideanPoint n) := {q | q.1 = 0}
  have hZ : IsClosed Z := isClosed_eq continuous_fst continuous_const
  have hF : SmoothCKMonogenicOnNhd (fun q => f q - g q) (Ω \ Z) :=
    hf.sub (hΩ.sdiff hZ) hg
  refine ⟨Z.piecewise (fun q => (𝔈).symm (fp q.2 - gp q.2)) fun q => f q - g q,
    smoothCKMonogenicOnNhd_piecewise_of_tendsto hn hΩ hZ (fun p hp => hp) hF fun p hp => ?_,
    fun q _ hq => by simp [Z, Set.piecewise, hq]⟩
  obtain ⟨hpΩ, hp0⟩ := hp
  have hpe : p = ((0 : ℝ), p.2) := Prod.ext hp0 rfl
  rw [hpe] at hpΩ ⊢
  rw [ckCoordinates_sub]
  refine tendsto_nhdsWithin_ne_of_pos_of_neg ((hfp _ hpΩ).sub (hgp _ hpΩ)) ?_
  have h := (hfm _ hpΩ).sub (hgm _ hpΩ)
  have he : fm p.2 - gm p.2 = fp p.2 - gp p.2 := by
    rw [sub_eq_sub_iff_sub_eq_sub, ← neg_sub (fp p.2), hjump _ hpΩ, neg_sub]
  rwa [he] at h

/-- **A function monogenic off a compact set of `x₀ = 0` and vanishing at infinity is
determined by its jump** [BDS82, 27.8, p. 213], [BDS82, 27.9 (iii), p. 215], `n ≥ 1`: for
`K ⊂ ℝⁿ` compact and `f`, `g` monogenic on `ℝ^{n+1} ∖ ({0} × K)` with coordinates tending to `0`
at infinity, whose coordinates have, at each `t ∈ K`, the limits `f^±(t)`, `g^±(t)` within `x₀ > 0`
and `x₀ < 0`, and with `BV f = f⁺ − f⁻ = g⁺ − g⁻ = BV g` on `K`, `f = g` off `{0} × K`. -/
theorem eqOn_of_jump_eq (hn : 1 ≤ n) {K : Set (EuclideanPoint n)} (hK : IsCompact K)
    {f g : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hf : SmoothCKMonogenicOnNhd f ((fun t => ((0 : ℝ), t)) '' K)ᶜ)
    (hg : SmoothCKMonogenicOnNhd g ((fun t => ((0 : ℝ), t)) '' K)ᶜ)
    (hflim : Tendsto (ckCoordinates f) (cocompact _) (𝓝 0))
    (hglim : Tendsto (ckCoordinates g) (cocompact _) (𝓝 0))
    {fp fm gp gm : EuclideanPoint n → EuclideanCliffordCoordinates n}
    (hfp : ∀ t ∈ K, Tendsto (ckCoordinates f) (𝓝[{q | 0 < q.1}] ((0 : ℝ), t)) (𝓝 (fp t)))
    (hfm : ∀ t ∈ K, Tendsto (ckCoordinates f) (𝓝[{q | q.1 < 0}] ((0 : ℝ), t)) (𝓝 (fm t)))
    (hgp : ∀ t ∈ K, Tendsto (ckCoordinates g) (𝓝[{q | 0 < q.1}] ((0 : ℝ), t)) (𝓝 (gp t)))
    (hgm : ∀ t ∈ K, Tendsto (ckCoordinates g) (𝓝[{q | q.1 < 0}] ((0 : ℝ), t)) (𝓝 (gm t)))
    (hjump : ∀ t ∈ K, fp t - fm t = gp t - gm t) :
    EqOn f g ((fun t => ((0 : ℝ), t)) '' K)ᶜ := by
  classical
  set Z : Set (ℝ × EuclideanPoint n) := (fun t => ((0 : ℝ), t)) '' K with hZdef
  have hZc : IsCompact Z := hK.image (by fun_prop)
  have hZ0 : ∀ p ∈ Z, p.1 = 0 := by
    rintro p ⟨t, -, rfl⟩
    rfl
  have hF : SmoothCKMonogenicOnNhd (fun q => f q - g q) (univ \ Z) := by
    rw [← compl_eq_univ_sdiff]
    exact hf.sub hZc.isClosed.isOpen_compl hg
  set G := Z.piecewise (fun q => (𝔈).symm (fp q.2 - gp q.2)) fun q => f q - g q with hGdef
  have hG : SmoothCKMonogenicOnNhd G univ := by
    refine smoothCKMonogenicOnNhd_piecewise_of_tendsto hn isOpen_univ hZc.isClosed hZ0 hF
      fun p hp => ?_
    obtain ⟨t, ht, rfl⟩ := hp.2
    rw [ckCoordinates_sub]
    refine tendsto_nhdsWithin_ne_of_pos_of_neg ((hfp t ht).sub (hgp t ht)) ?_
    have h := (hfm t ht).sub (hgm t ht)
    have he : fm t - gm t = fp t - gp t := by
      rw [sub_eq_sub_iff_sub_eq_sub, ← neg_sub (fp t), hjump t ht, neg_sub]
    rwa [he] at h
  have hGF : ∀ q ∉ Z, G q = f q - g q := fun q hq => by simp [hGdef, hq]
  have hGlim : Tendsto (ckCoordinates G) (cocompact _) (𝓝 0) := by
    have h := hflim.sub hglim
    rw [sub_zero] at h
    refine h.congr' ?_
    filter_upwards [hZc.compl_mem_cocompact] with q hq
    simp [ckCoordinates, hGF q hq]
  intro q hq
  have h0 := eq_zero_of_smoothCKMonogenicOnNhd_univ_of_tendsto_cocompact hn hG hGlim q
  rw [hGF q hq] at h0
  exact sub_eq_zero.1 h0

/-- **A function monogenic off a compact set of `x₀ = 0`, vanishing at infinity and without
jump, is zero** [BDS82, 27.8, p. 213], [BDS82, 27.9 (iii), p. 215], `n ≥ 1`: the kernel of `BV`
on `M_{(r)E*}` is `{0}`. -/
theorem eqOn_zero_of_jump_eq_zero (hn : 1 ≤ n) {K : Set (EuclideanPoint n)} (hK : IsCompact K)
    {f : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hf : SmoothCKMonogenicOnNhd f ((fun t => ((0 : ℝ), t)) '' K)ᶜ)
    (hflim : Tendsto (ckCoordinates f) (cocompact _) (𝓝 0))
    {fp fm : EuclideanPoint n → EuclideanCliffordCoordinates n}
    (hfp : ∀ t ∈ K, Tendsto (ckCoordinates f) (𝓝[{q | 0 < q.1}] ((0 : ℝ), t)) (𝓝 (fp t)))
    (hfm : ∀ t ∈ K, Tendsto (ckCoordinates f) (𝓝[{q | q.1 < 0}] ((0 : ℝ), t)) (𝓝 (fm t)))
    (hjump : ∀ t ∈ K, fp t = fm t) :
    EqOn f 0 ((fun t => ((0 : ℝ), t)) '' K)ᶜ := by
  have h0 : ckCoordinates (0 : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n) = 0 := by
    funext q; simp [ckCoordinates]
  have hz : SmoothCKMonogenicOnNhd (0 : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n)
      ((fun t => ((0 : ℝ), t)) '' K)ᶜ := by
    have := hf.sub (hK.image (by fun_prop)).isClosed.isOpen_compl hf
    simp only [sub_self] at this
    exact this
  refine eqOn_of_jump_eq hn hK hf hz hflim (by rw [h0]; exact tendsto_const_nhds) hfp hfm
    (gp := 0) (gm := 0) (fun t _ => by rw [h0]; exact tendsto_const_nhds)
    (fun t _ => by rw [h0]; exact tendsto_const_nhds) fun t ht => ?_
  rw [hjump t ht, sub_self, sub_self]

/-- **A function monogenic off `{0} × K` and vanishing at infinity is the Cauchy transform of its
jump**, in the form of the proof of [BDS82, 27.8, pp. 213–214], `n ≥ 1`: for `K ⊂ ℝⁿ` compact,
`φ` continuous with `supp φ ⊆ K`, and `f` monogenic on `ℝ^{n+1} ∖ ({0} × K)` with coordinates
tending to `0` at infinity, if `f − ω_{n+1}⁻¹ T̂φ` has a limit within `x₀ ≠ 0` at each point of
`{0} × K`, then `f = ω_{n+1}⁻¹ T̂φ` off `{0} × K`; `T̂` is `cliffordCauchyTransform`, without the
source's factor `1/ω_{n+1}` [BDS82, 27.6, p. 211]. -/
theorem eqOn_inv_smul_cliffordCauchyTransform (hn : 1 ≤ n) {K : Set (EuclideanPoint n)}
    (hK : IsCompact K) {u : EuclideanPoint n → EuclideanCliffordCoordinates n}
    (hu : Continuous u) (huK : tsupport u ⊆ K)
    {f : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hf : SmoothCKMonogenicOnNhd f ((fun t => ((0 : ℝ), t)) '' K)ᶜ)
    (hflim : Tendsto (ckCoordinates f) (cocompact _) (𝓝 0))
    (hext : ∀ t ∈ K, ∃ L, Tendsto (fun q => ckCoordinates f q -
        ((sphereMeasure (n + 1)).real univ)⁻¹ • 𝔈 (cliffordCauchyTransform u q))
      (𝓝[{q | q.1 ≠ 0}] ((0 : ℝ), t)) (𝓝 L)) :
    EqOn f (fun q => ((sphereMeasure (n + 1)).real univ)⁻¹ • cliffordCauchyTransform u q)
      ((fun t => ((0 : ℝ), t)) '' K)ᶜ := by
  classical
  set s := ((sphereMeasure (n + 1)).real univ)⁻¹
  have huc : HasCompactSupport u := hK.of_isClosed_subset (isClosed_tsupport u) huK
  set Z : Set (ℝ × EuclideanPoint n) := (fun t => ((0 : ℝ), t)) '' K with hZdef
  have hZc : IsCompact Z := hK.image (by fun_prop)
  have hZ0 : ∀ p ∈ Z, p.1 = 0 := by
    rintro p ⟨t, -, rfl⟩
    rfl
  have hT : SmoothCKMonogenicOnNhd (fun q => s • cliffordCauchyTransform u q) Zᶜ :=
    ((smoothCKMonogenicOnNhd_cliffordCauchyTransform hu huc).mono
      (compl_subset_compl.2 (image_mono huK))).const_smul hZc.isClosed.isOpen_compl s
  have hcT : ckCoordinates (fun q => s • cliffordCauchyTransform u q) =
      fun q => s • 𝔈 (cliffordCauchyTransform u q) :=
    ckCoordinates_smul _ _
  set F := fun q => f q - s • cliffordCauchyTransform u q with hFdef
  have hcF : ckCoordinates F =
      fun q => ckCoordinates f q - s • 𝔈 (cliffordCauchyTransform u q) := by
    rw [hFdef, ckCoordinates_sub, hcT]; rfl
  have hF : SmoothCKMonogenicOnNhd F (univ \ Z) := by
    rw [← compl_eq_univ_sdiff]
    exact hf.sub hZc.isClosed.isOpen_compl hT
  set c : ℝ × EuclideanPoint n → EuclideanCliffordCoordinates n := fun p =>
    if h : p.2 ∈ K then (hext p.2 h).choose else 0
  have hG := smoothCKMonogenicOnNhd_piecewise_of_tendsto hn isOpen_univ hZc.isClosed hZ0 hF
    (c := c) fun p hp => by
      obtain ⟨t, ht, rfl⟩ := hp.2
      rw [hcF]
      simp only [c, ht, dite_true]
      exact (hext t ht).choose_spec
  set G := Z.piecewise (fun q => (𝔈).symm (c q)) F
  have hGF : ∀ q ∉ Z, G q = F q := fun q hq => by simp [G, hq]
  have hGlim : Tendsto (ckCoordinates G) (cocompact _) (𝓝 0) := by
    have h := hflim.sub ((tendsto_cliffordCauchyTransform_cocompact hn hu huc).const_smul s)
    rw [smul_zero, sub_zero] at h
    refine h.congr' ?_
    filter_upwards [hZc.compl_mem_cocompact] with q hq
    simp [ckCoordinates, hGF q hq, F]
  intro q hq
  have h0 := eq_zero_of_smoothCKMonogenicOnNhd_univ_of_tendsto_cocompact hn hG hGlim q
  rw [hGF q hq] at h0
  exact sub_eq_zero.1 h0

end CliffordAnalysis
