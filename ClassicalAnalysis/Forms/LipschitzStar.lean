/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Forms.LipschitzBox

/-!
# Star-shaped and convex domains as Lipschitz domains

Plan item 7, stage 2, examples.

* `LipschitzChart.exists_of_decreasing` — **a sublevel set is locally a Lipschitz epigraph**: if
  near `p`, in the coordinates `z` of a rigid motion `x = Q z + p`, a set is `{G < 0}` with `G`
  Lipschitz, `G(0) = 0`, and `G` decreasing at a uniform rate `a > 0` along `e₀`, then the set is
  `{z₀ > φ(z')}` on a cylinder, `φ(z')` the zero of `t ↦ G(t, z')` (intermediate value theorem),
  Lipschitz with constant `K / a`, extended to `ℝⁿ` by McShane (`LipschitzOnWith.extend_real`);
* `LipschitzDomain.ofLocalCharts` — a bounded open set with a Lipschitz chart at every boundary point
  is a Lipschitz domain (the boundary is compact);
* `LipschitzChart.exists_of_gauge`, `LipschitzDomain.ofGauge` — **a star-shaped domain
  `{x : g(x − c) < 1}` with a positively homogeneous continuous gauge `g`, Lipschitz near every
  `x ≠ 0`, is a Lipschitz domain**: at a boundary point `p`, `q = p − c`, `g(q) = 1`, and along the
  ray towards `c`, `g(y − σ q) ≤ (1 − σ) g(y) + K σ |y − q| ≤ g(y) − σ / 2` near `q` by homogeneity;
* `LipschitzDomain.ofConvex` — **every bounded convex open nonempty set is a Lipschitz domain**,
  through the Minkowski gauge (mathlib's `gauge`, Lipschitz by `Convex.lipschitz_gauge`);
* `LipschitzDomain.polytope` — **convex polytopes**, bounded nonempty intersections of finitely many
  open half-spaces `{⟨aᵢ, x⟩ < bᵢ}`, and the open simplex `LipschitzDomain.simplex`;
* `LipschitzDomain.ofRadial` — **star-shaped domains `{c + r ω : 0 ≤ r < R(ω)}` with `R` Lipschitz
  and positive on the Euclidean unit sphere**, through the gauge `|y| / R(y / |y|)`;
* `LipschitzDomain.flux_eq_cubeChainIntegral` — **the Lipschitz flux equals the flux of a
  piecewise-smooth domain on the same set** (up to a null set), both being `∫_Ω div V`; so for a
  piecewise-smooth domain with convex interior (`LipschitzDomain.flux_ofConvex_interior`), in
  particular the parallelepiped `PiecewiseSmoothDomain.parallelepiped`, the image of one cube under
  an affine map of positive determinant (`LipschitzDomain.flux_parallelepiped`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology Metric Matrix

namespace ClassicalAnalysis

variable {n : ℕ}

/-! ## A sublevel set as a Lipschitz epigraph -/

private theorem norm_insertNth_sub_le (k : Fin (n + 1)) (t : ℝ) (v w : Fin n → ℝ) :
    ‖(Fin.insertNth k t v : Fin (n + 1) → ℝ) - Fin.insertNth k t w‖ ≤ ‖v - w‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
  refine Fin.succAboveCases k ?_ (fun l => ?_) i
  · simp
  · simpa using norm_le_pi_norm (v - w) l

private theorem insertNth_mem_ball {k : Fin (n + 1)} {t δ : ℝ} {v : Fin n → ℝ} (hδ : 0 < δ)
    (ht : |t| < δ) (hv : v ∈ ball (0 : Fin n → ℝ) δ) :
    (Fin.insertNth k t v : Fin (n + 1) → ℝ) ∈ ball (0 : Fin (n + 1) → ℝ) δ := by
  rw [mem_ball_zero_iff, pi_norm_lt_iff hδ]
  rw [mem_ball_zero_iff, pi_norm_lt_iff hδ] at hv
  intro i
  refine Fin.succAboveCases k ?_ (fun l => ?_) i
  · simpa using ht
  · simpa using hv l

private theorem insertNth_zero_zero' :
    (Fin.insertNth 0 (0 : ℝ) (0 : Fin n → ℝ) : Fin (n + 1) → ℝ) = 0 := by
  funext i
  refine Fin.cases ?_ (fun l => ?_) i <;> simp

/-- **A sublevel set is locally a Lipschitz epigraph.** Near `p`, in the coordinates `z` of the
rigid motion `x = Q z + p`, let the set be `{G < 0}` on `ball 0 δ`, `G` `K`-Lipschitz there,
`G(0) = 0`, and `G(t, z') ≤ G(s, z') − a (t − s)` for `s ≤ t`. Then the set is `{z₀ > φ(z')}` on a
cylinder around `0`, `φ` Lipschitz. -/
theorem LipschitzChart.exists_of_decreasing {Ω : Set (Fin (n + 1) → ℝ)} {p : Fin (n + 1) → ℝ}
    (Q : Matrix.orthogonalGroup (Fin (n + 1)) ℝ) {G : (Fin (n + 1) → ℝ) → ℝ} {δ a : ℝ}
    {K : NNReal} (hδ : 0 < δ) (ha : 0 < a)
    (hΩ : ∀ z ∈ ball (0 : Fin (n + 1) → ℝ) δ, rigidMotion Q p z ∈ Ω ↔ G z < 0)
    (hG0 : G 0 = 0) (hGL : LipschitzOnWith K G (ball 0 δ))
    (hdec : ∀ (z' : Fin n → ℝ) (s t : ℝ), s ≤ t →
      (Fin.insertNth 0 s z' : Fin (n + 1) → ℝ) ∈ ball 0 δ →
      (Fin.insertNth 0 t z' : Fin (n + 1) → ℝ) ∈ ball 0 δ →
      G (Fin.insertNth 0 t z') ≤ G (Fin.insertNth 0 s z') - a * (t - s)) :
    ∃ c : LipschitzChart n, p ∈ c.Z ∧ Ω ∩ c.Z = c.region ∩ c.Z := by
  set h := δ / 2 with hh_def
  have hh : 0 < h := half_pos hδ
  have hhδ : h < δ := half_lt_self hδ
  set r := min h (a * h / (2 * (K + 1))) with hr_def
  have hK1 : (0 : ℝ) < K + 1 := by positivity
  have hr : 0 < r := lt_min hh (by positivity)
  have hrδ : r < δ := (min_le_left _ _).trans_lt hhδ
  have hKr : K * r ≤ a * h / 2 := by
    have h1 : r ≤ a * h / (2 * (K + 1)) := min_le_right _ _
    have h2 : (K : ℝ) * r ≤ (K + 1) * r := by nlinarith [hr.le]
    have h3 : (K + 1) * r ≤ (K + 1) * (a * h / (2 * (K + 1))) :=
      mul_le_mul_of_nonneg_left h1 hK1.le
    have h4 : (K + 1 : ℝ) * (a * h / (2 * (K + 1))) = a * h / 2 := by field_simp
    linarith
  -- the line through `z'`
  have hmem : ∀ z' ∈ ball (0 : Fin n → ℝ) r, ∀ t, |t| ≤ h →
      (Fin.insertNth 0 t z' : Fin (n + 1) → ℝ) ∈ ball 0 δ := fun z' hz' t ht =>
    insertNth_mem_ball hδ (ht.trans_lt hhδ) (ball_subset_ball hrδ.le hz')
  have hGz : ∀ z' ∈ ball (0 : Fin n → ℝ) r,
      |G (Fin.insertNth 0 (0 : ℝ) z')| ≤ a * h / 2 := fun z' hz' => by
    have h1 := hGL.dist_le_mul _ (hmem z' hz' 0 (by simp [hh.le])) 0 (mem_ball_self hδ)
    rw [hG0, Real.dist_eq, sub_zero, dist_zero_right] at h1
    have h2 : ‖(Fin.insertNth 0 (0 : ℝ) z' : Fin (n + 1) → ℝ)‖ ≤ ‖z'‖ := by
      simpa [insertNth_zero_zero'] using norm_insertNth_sub_le 0 (0 : ℝ) z' 0
    have h3 : ‖z'‖ < r := mem_ball_zero_iff.1 hz'
    nlinarith [NNReal.coe_nonneg K, norm_nonneg z']
  have hcont : ∀ z' ∈ ball (0 : Fin n → ℝ) r,
      ContinuousOn (fun t => G (Fin.insertNth 0 t z')) (Icc (-h) h) := fun z' hz' =>
    hGL.continuousOn.comp
      (Continuous.finInsertNth (A := fun _ => ℝ) 0 continuous_id continuous_const).continuousOn
      fun t ht => hmem z' hz' t (abs_le.2 ⟨ht.1, ht.2⟩)
  have hzero : ∀ z' ∈ ball (0 : Fin n → ℝ) r,
      ∃ t ∈ Ioo (-h) h, G (Fin.insertNth 0 t z') = 0 := fun z' hz' => by
    have hG := hGz z' hz'
    rw [abs_le] at hG
    have hhi := hdec z' 0 h hh.le (hmem z' hz' 0 (by simp [hh.le]))
      (hmem z' hz' h (by rw [abs_of_pos hh]))
    have hlo := hdec z' (-h) 0 (by linarith) (hmem z' hz' (-h) (by rw [abs_neg, abs_of_pos hh]))
      (hmem z' hz' 0 (by simp [hh.le]))
    obtain ⟨t, ht, htG⟩ := intermediate_value_Ioo' (by linarith : -h ≤ h) (hcont z' hz')
      (show (0 : ℝ) ∈ Ioo _ _ from ⟨by nlinarith, by nlinarith⟩)
    exact ⟨t, ht, htG⟩
  choose! φ₀ hφ₀ hφ₀G using hzero
  -- the zero characterizes the sublevel set on the line
  have hchar : ∀ z' ∈ ball (0 : Fin n → ℝ) r, ∀ t ∈ Ioo (-h) h,
      G (Fin.insertNth 0 t z') < 0 ↔ φ₀ z' < t := fun z' hz' t ht => by
    have hφ := hφ₀ z' hz'
    have hmt := hmem z' hz' t (abs_le.2 ⟨ht.1.le, ht.2.le⟩)
    have hmφ := hmem z' hz' (φ₀ z') (abs_le.2 ⟨hφ.1.le, hφ.2.le⟩)
    constructor
    · intro hG
      by_contra hle
      push Not at hle
      have := hdec z' t (φ₀ z') hle hmt hmφ
      rw [hφ₀G z' hz'] at this
      nlinarith
    · intro hlt
      have := hdec z' (φ₀ z') t hlt.le hmφ hmt
      rw [hφ₀G z' hz'] at this
      nlinarith
  -- the zero is Lipschitz
  set Ka : NNReal := K / Real.toNNReal a with hKa_def
  have hKa : (Ka : ℝ) = K / a := by rw [hKa_def, NNReal.coe_div, Real.coe_toNNReal _ ha.le]
  have hlip : LipschitzOnWith Ka φ₀ (ball 0 r) := by
    refine LipschitzOnWith.of_le_add_mul _ fun z₂ hz₂ z₁ hz₁ => ?_
    rw [hKa]
    by_cases hle : φ₀ z₂ ≤ φ₀ z₁
    · have : 0 ≤ (K : ℝ) / a * dist z₂ z₁ := by positivity
      linarith
    push Not at hle
    have hφ₁ := hφ₀ z₁ hz₁
    have hφ₂ := hφ₀ z₂ hz₂
    have h1 := hdec z₂ (φ₀ z₁) (φ₀ z₂) hle.le
      (hmem z₂ hz₂ _ (abs_le.2 ⟨hφ₁.1.le, hφ₁.2.le⟩))
      (hmem z₂ hz₂ _ (abs_le.2 ⟨hφ₂.1.le, hφ₂.2.le⟩))
    rw [hφ₀G z₂ hz₂] at h1
    have h2 := hGL.dist_le_mul _ (hmem z₂ hz₂ _ (abs_le.2 ⟨hφ₁.1.le, hφ₁.2.le⟩)) _
      (hmem z₁ hz₁ _ (abs_le.2 ⟨hφ₁.1.le, hφ₁.2.le⟩))
    rw [hφ₀G z₁ hz₁, Real.dist_eq, sub_zero, dist_eq_norm] at h2
    have h3 := norm_insertNth_sub_le 0 (φ₀ z₁) z₂ z₁
    have h4 : G (Fin.insertNth 0 (φ₀ z₁) z₂) ≤ K * dist z₂ z₁ := by
      rw [dist_eq_norm]
      calc G (Fin.insertNth 0 (φ₀ z₁) z₂) ≤ |G (Fin.insertNth 0 (φ₀ z₁) z₂)| := le_abs_self _
        _ ≤ _ := h2
        _ ≤ _ := mul_le_mul_of_nonneg_left h3 (NNReal.coe_nonneg K)
    have h5 : φ₀ z₂ - φ₀ z₁ ≤ K * dist z₂ z₁ / a := by
      rw [le_div_iff₀ ha]; nlinarith
    rw [div_mul_eq_mul_div]
    linarith
  obtain ⟨φ, hφL, hφeq⟩ := hlip.extend_real
  -- the chart
  set C : Set (Fin (n + 1) → ℝ) :=
    {z | z 0 ∈ Ioo (-h) h} ∩ (fun z => fun l => z (Fin.succAbove 0 l)) ⁻¹' ball 0 r with hC_def
  have hCo : IsOpen C :=
    (isOpen_Ioo.preimage (continuous_apply 0)).inter (isOpen_ball.preimage
      (continuous_pi fun l => continuous_apply _))
  let c : LipschitzChart n :=
    ⟨Q, p, 0, φ, Ka, hφL, rigidMotion Q p '' C, (rigidMotion Q p).isOpenMap C hCo⟩
  have hC0 : (0 : Fin (n + 1) → ℝ) ∈ C :=
    ⟨⟨by simp [hh], by simp [hh]⟩, mem_ball_self hr⟩
  refine ⟨c, ⟨0, hC0, by simp [rigidMotion_apply]⟩, ?_⟩
  ext y
  constructor
  · rintro ⟨hyΩ, z, hz, rfl⟩
    refine ⟨⟨z, ?_, rfl⟩, z, hz, rfl⟩
    set z' : Fin n → ℝ := fun l => z (Fin.succAbove 0 l)
    have hzz : (Fin.insertNth 0 (z 0) z' : Fin (n + 1) → ℝ) = z := Fin.insertNth_self_removeNth 0 z
    have hzb : z ∈ ball (0 : Fin (n + 1) → ℝ) δ := by
      rw [← hzz]; exact hmem z' hz.2 _ (abs_le.2 ⟨hz.1.1.le, hz.1.2.le⟩)
    have h1 := (hΩ z hzb).1 hyΩ
    rw [← hzz] at h1
    have h2 := (hchar z' hz.2 (z 0) hz.1).1 h1
    show φ z' < z 0
    rwa [← hφeq hz.2]
  · rintro ⟨⟨w, hw, hwy⟩, z, hz, rfl⟩
    have hwz := (rigidMotion Q p).injective hwy
    subst hwz
    refine ⟨?_, w, hz, rfl⟩
    set z' : Fin n → ℝ := fun l => w (Fin.succAbove 0 l)
    have hzz : (Fin.insertNth 0 (w 0) z' : Fin (n + 1) → ℝ) = w := Fin.insertNth_self_removeNth 0 w
    have hzb : w ∈ ball (0 : Fin (n + 1) → ℝ) δ := by
      rw [← hzz]; exact hmem z' hz.2 _ (abs_le.2 ⟨hz.1.1.le, hz.1.2.le⟩)
    refine (hΩ w hzb).2 ?_
    rw [← hzz]
    refine (hchar z' hz.2 (w 0) hz.1).2 ?_
    have : φ z' < w 0 := hw
    rwa [hφeq hz.2]

namespace LipschitzDomain

/-- **Finitely many Lipschitz charts cover the boundary** of a bounded set with a Lipschitz chart
at every boundary point: the boundary is compact. -/
theorem exists_charts_of_forall_frontier {Ω : Set (Fin (n + 1) → ℝ)}
    (hb : Bornology.IsBounded Ω)
    (h : ∀ p ∈ frontier Ω, ∃ c : LipschitzChart n, p ∈ c.Z ∧ Ω ∩ c.Z = c.region ∩ c.Z) :
    ∃ (N : ℕ) (c : Fin N → LipschitzChart n),
      (∀ i, Ω ∩ (c i).Z = (c i).region ∩ (c i).Z) ∧ frontier Ω ⊆ ⋃ i, (c i).Z := by
  have hK : IsCompact (frontier Ω) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_frontier
      (hb.closure.subset frontier_subset_closure)
  choose cp hcp using fun p : frontier Ω => h p.1 p.2
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun p => (cp p).Z) (fun p => (cp p).isOpen_Z)
    fun p hp => mem_iUnion.2 ⟨⟨p, hp⟩, (hcp ⟨p, hp⟩).1⟩
  refine ⟨t.card, fun i => cp (t.equivFin.symm i).1, fun i => (hcp _).2, fun p hp => ?_⟩
  obtain ⟨q, hq, hpq⟩ := mem_iUnion₂.1 (ht hp)
  refine mem_iUnion.2 ⟨t.equivFin ⟨q, hq⟩, ?_⟩
  show p ∈ (cp (t.equivFin.symm (t.equivFin ⟨q, hq⟩)).1).Z
  rw [Equiv.symm_apply_apply]
  exact hpq

/-- **The Lipschitz domain of a bounded open set with a Lipschitz chart at every boundary
point.** -/
def ofLocalCharts {Ω : Set (Fin (n + 1) → ℝ)} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (h : ∀ p ∈ frontier Ω, ∃ c : LipschitzChart n, p ∈ c.Z ∧ Ω ∩ c.Z = c.region ∩ c.Z) :
    LipschitzDomain n :=
  ofCharts hΩ hb (exists_charts_of_forall_frontier hb h).choose_spec.choose
    (exists_charts_of_forall_frontier hb h).choose_spec.choose_spec.1
    (exists_charts_of_forall_frontier hb h).choose_spec.choose_spec.2

@[simp]
theorem ofLocalCharts_Ω {Ω : Set (Fin (n + 1) → ℝ)} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (h : ∀ p ∈ frontier Ω, ∃ c : LipschitzChart n, p ∈ c.Z ∧ Ω ∩ c.Z = c.region ∩ c.Z) :
    (ofLocalCharts hΩ hb h).Ω = Ω :=
  rfl

end LipschitzDomain

/-! ## Star-shaped domains with a Lipschitz gauge -/

/-- **A star-shaped domain with a Lipschitz gauge has a Lipschitz chart at every boundary point.**
`Ω = {x : g(x − c) < 1}`, `g` continuous, positively homogeneous, Lipschitz near every `x ≠ 0`. At
`p ∈ ∂Ω`, `q = p − c` has `g(q) = 1`; the rigid motion takes `e₀` to `−q / |q|`, and along it
`g(y − σ q) ≤ (1 − σ) g(y) + K σ |y − q| ≤ g(y) − σ / 2` near `q`. -/
theorem LipschitzChart.exists_of_gauge {g : (Fin (n + 1) → ℝ) → ℝ} (c : Fin (n + 1) → ℝ)
    (hg : Continuous g) (hhom : ∀ s : ℝ, 0 ≤ s → ∀ x, g (s • x) = s * g x)
    (hlip : ∀ x ≠ 0, ∃ K, ∃ t ∈ 𝓝 x, LipschitzOnWith K g t) {p : Fin (n + 1) → ℝ}
    (hp : p ∈ frontier {x | g (x - c) < 1}) :
    ∃ ch : LipschitzChart n, p ∈ ch.Z ∧ {x | g (x - c) < 1} ∩ ch.Z = ch.region ∩ ch.Z := by
  have hcont : Continuous fun x => g (x - c) := hg.comp (continuous_id.sub continuous_const)
  have hopen : IsOpen {x | g (x - c) < 1} := isOpen_lt hcont continuous_const
  have hg0 : g 0 = 0 := by simpa using hhom 0 le_rfl 0
  set q := p - c with hq_def
  have hgq : g q = 1 := by
    rw [frontier, hopen.interior_eq] at hp
    have h1 : g q ≤ 1 := closure_lt_subset_le hcont continuous_const hp.1
    have h2 : ¬ g q < 1 := hp.2
    linarith [not_lt.1 h2]
  have hq0 : q ≠ 0 := fun h => by rw [h, hg0] at hgq; exact zero_ne_one hgq
  -- the direction towards the center
  have hqq : 0 < q ⬝ᵥ q := lt_of_le_of_ne
    (Finset.sum_nonneg fun i _ => mul_self_nonneg (q i)) (Ne.symm (mt dotProduct_self_eq_zero.1 hq0))
  set lam := √(q ⬝ᵥ q) with hlam_def
  have hlam : 0 < lam := Real.sqrt_pos.2 hqq
  have hlam2 : lam * lam = q ⬝ᵥ q := Real.mul_self_sqrt hqq.le
  have hd : (-(lam⁻¹ • q)) ⬝ᵥ (-(lam⁻¹ • q)) = 1 := by
    rw [neg_dotProduct, dotProduct_neg, neg_neg, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      smul_eq_mul, ← hlam2]
    field_simp
  obtain ⟨Q, hQ⟩ := exists_orthogonal_mulVec_single 0 hd
  set B := ‖rotCLM Q‖ with hB_def
  have hB : 0 ≤ B := norm_nonneg _
  have hQz : ∀ z, ‖Q.1 *ᵥ z‖ ≤ B * ‖z‖ := fun z => (rotCLM Q).le_opNorm z
  obtain ⟨K, t, ht, hK⟩ := hlip q hq0
  obtain ⟨ε₀, hε₀, hεt⟩ := Metric.mem_nhds_iff.1 ht
  set ε := min ε₀ 1 with hε_def
  have hε : 0 < ε := lt_min hε₀ one_pos
  have hε1 : ε ≤ 1 := min_le_right _ _
  have hKε : LipschitzOnWith K g (ball q ε) :=
    hK.mono ((ball_subset_ball (min_le_left _ _)).trans hεt)
  set M := ‖q‖ + 1 with hM_def
  have hM : 0 < M := by positivity
  have hK1 : (0 : ℝ) < K + 1 := by positivity
  set δ := min (min (ε / (4 * (B + 1))) (1 / (4 * (K + 1) * (B + 1))))
    (min (lam / 2) (ε * lam / (8 * M))) with hδ_def
  have hδ : 0 < δ := by positivity
  have hBδ1 : B * δ ≤ ε / 4 := by
    have h1 : δ ≤ ε / (4 * (B + 1)) := (min_le_left _ _).trans (min_le_left _ _)
    have h2 : (B + 1) * (ε / (4 * (B + 1))) = ε / 4 := by field_simp
    nlinarith [mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ B + 1)]
  have hBδ2 : K * (B * δ) ≤ 1 / 4 := by
    have h1 : δ ≤ 1 / (4 * (K + 1) * (B + 1)) := (min_le_left _ _).trans (min_le_right _ _)
    have h2 : (K + 1) * (B + 1) * (1 / (4 * (K + 1) * (B + 1))) = 1 / 4 := by field_simp
    have h3 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (K + 1) * (B + 1))
    nlinarith [NNReal.coe_nonneg K, mul_nonneg (NNReal.coe_nonneg K) hB, hδ.le,
      mul_nonneg (mul_nonneg (NNReal.coe_nonneg K) hB) hδ.le]
  have hδlam : 2 * δ / lam ≤ 1 := by
    have h1 : δ ≤ lam / 2 := (min_le_right _ _).trans (min_le_left _ _)
    rw [div_le_one hlam]; linarith
  have hδM : 2 * δ / lam * M ≤ ε / 4 := by
    have h1 : δ ≤ ε * lam / (8 * M) := (min_le_right _ _).trans (min_le_right _ _)
    rw [div_mul_eq_mul_div, div_le_iff₀ hlam]
    have h2 : 8 * M * (ε * lam / (8 * M)) = ε * lam := by field_simp
    nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 8 * M)]
  -- the defining function in the chart coordinates
  set G : (Fin (n + 1) → ℝ) → ℝ := fun z => g (Q.1 *ᵥ z + q) - 1 with hG_def
  have hnear : ∀ z ∈ ball (0 : Fin (n + 1) → ℝ) δ, ‖Q.1 *ᵥ z‖ ≤ B * δ := fun z hz =>
    (hQz z).trans (mul_le_mul_of_nonneg_left (mem_ball_zero_iff.1 hz).le hB)
  have hnear' : ∀ z ∈ ball (0 : Fin (n + 1) → ℝ) δ, Q.1 *ᵥ z + q ∈ ball q ε := fun z hz => by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_right]
    linarith [hnear z hz]
  have hΩ : ∀ z ∈ ball (0 : Fin (n + 1) → ℝ) δ,
      rigidMotion Q p z ∈ {x | g (x - c) < 1} ↔ G z < 0 := fun z _ => by
    show g (Q.1 *ᵥ z + p - c) < 1 ↔ g (Q.1 *ᵥ z + q) - 1 < 0
    rw [add_sub_assoc, sub_neg]
  have hG0 : G 0 = 0 := by simp [hG_def, hgq]
  have hGL : LipschitzOnWith (K * ‖rotCLM Q‖₊) G (ball 0 δ) := by
    refine LipschitzOnWith.of_dist_le_mul fun z hz w hw => ?_
    simp only [hG_def, dist_sub_right]
    refine (hKε.dist_le_mul _ (hnear' z hz) _ (hnear' w hw)).trans ?_
    rw [dist_add_right, dist_eq_norm, dist_eq_norm, ← mulVec_sub, NNReal.coe_mul, coe_nnNorm,
      mul_assoc]
    exact mul_le_mul_of_nonneg_left (hQz _) (NNReal.coe_nonneg K)
  have ha : (0 : ℝ) < 1 / (2 * lam) := by positivity
  refine LipschitzChart.exists_of_decreasing Q hδ ha hΩ hG0 hGL fun z' s t hst hs ht => ?_
  have hcoord : ∀ u, (Fin.insertNth 0 u z' : Fin (n + 1) → ℝ) ∈ ball 0 δ → |u| < δ :=
    fun u hu => by
      have := (norm_le_pi_norm (Fin.insertNth 0 u z' : Fin (n + 1) → ℝ) 0).trans_lt
        (mem_ball_zero_iff.1 hu)
      simpa using this
  have hs' := hcoord s hs
  have ht' := hcoord t ht
  set y := Q.1 *ᵥ Fin.insertNth 0 s z' + q with hy_def
  set σ := (t - s) / lam with hσ_def
  have hσ0 : 0 ≤ σ := div_nonneg (by linarith) hlam.le
  have hσ : σ ≤ 2 * δ / lam := by
    rw [hσ_def]
    gcongr
    linarith [(abs_lt.1 hs').1, (abs_lt.1 ht').2]
  have hins : (Fin.insertNth 0 t z' : Fin (n + 1) → ℝ) =
      Fin.insertNth 0 s z' + (t - s) • Pi.single 0 1 := by
    funext i
    refine Fin.cases ?_ (fun l => ?_) i <;> simp
  have hnew : Q.1 *ᵥ Fin.insertNth 0 t z' + q = (1 - σ) • y + σ • (y - q) := by
    rw [hins, mulVec_add, mulVec_smul, hQ, hy_def, hσ_def]
    module
  have hey : ‖y - q‖ ≤ B * δ := by rw [hy_def, add_sub_cancel_right]; exact hnear _ hs
  have hy : y ∈ ball q ε := hnear' _ hs
  have hnewmem : (1 - σ) • y + σ • (y - q) ∈ ball q ε := hnew ▸ hnear' _ ht
  have hyM : ‖y‖ ≤ M := by
    have h2 : ‖y - q‖ ≤ 1 := by linarith
    have h3 : ‖y‖ ≤ ‖q‖ + ‖y - q‖ := by
      calc ‖y‖ = ‖q + (y - q)‖ := by rw [add_sub_cancel]
        _ ≤ _ := norm_add_le _ _
    linarith
  have hsc : (1 - σ) • y ∈ ball q ε := by
    rw [mem_ball, dist_eq_norm]
    have e : (1 - σ) • y - q = (y - q) - σ • y := by module
    rw [e]
    have h1 : ‖(y - q) - σ • y‖ ≤ ‖y - q‖ + σ * ‖y‖ := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, Real.norm_of_nonneg hσ0]
    have h2 : σ * ‖y‖ ≤ 2 * δ / lam * M :=
      mul_le_mul hσ hyM (norm_nonneg _) (by positivity)
    linarith
  have h1 : g ((1 - σ) • y + σ • (y - q)) ≤ g ((1 - σ) • y) + K * (σ * ‖y - q‖) := by
    have := hKε.dist_le_mul _ hnewmem _ hsc
    rw [Real.dist_eq, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hσ0] at this
    linarith [le_abs_self (g ((1 - σ) • y + σ • (y - q)) - g ((1 - σ) • y))]
  have h2 : g ((1 - σ) • y) = (1 - σ) * g y := hhom _ (by linarith) y
  have h3 : 1 - K * ‖y - q‖ ≤ g y := by
    have := hKε.dist_le_mul _ hy _ (mem_ball_self hε)
    rw [Real.dist_eq, hgq, dist_eq_norm] at this
    linarith [neg_abs_le (g y - 1)]
  have hKe : K * ‖y - q‖ ≤ 1 / 4 :=
    (mul_le_mul_of_nonneg_left hey (NNReal.coe_nonneg K)).trans hBδ2
  have e2 : 1 / (2 * lam) * (t - s) = σ / 2 := by rw [hσ_def]; field_simp
  simp only [hG_def]
  rw [hnew, e2]
  have h4 : 1 / 2 ≤ g y - K * ‖y - q‖ := by linarith
  nlinarith [mul_le_mul_of_nonneg_left h4 hσ0]

namespace LipschitzDomain

/-- **A star-shaped domain `{x : g(x − c) < 1}` with a Lipschitz gauge is a Lipschitz domain**: `g`
continuous, positively homogeneous, Lipschitz near every `x ≠ 0`, the domain bounded. -/
def ofGauge {g : (Fin (n + 1) → ℝ) → ℝ} (c : Fin (n + 1) → ℝ) (hg : Continuous g)
    (hhom : ∀ s : ℝ, 0 ≤ s → ∀ x, g (s • x) = s * g x)
    (hlip : ∀ x ≠ 0, ∃ K, ∃ t ∈ 𝓝 x, LipschitzOnWith K g t)
    (hb : Bornology.IsBounded {x | g (x - c) < 1}) : LipschitzDomain n :=
  ofLocalCharts (isOpen_lt (hg.comp (continuous_id.sub continuous_const)) continuous_const) hb
    fun _ hp => LipschitzChart.exists_of_gauge c hg hhom hlip hp

@[simp]
theorem ofGauge_Ω {g : (Fin (n + 1) → ℝ) → ℝ} (c : Fin (n + 1) → ℝ) (hg : Continuous g)
    (hhom : ∀ s : ℝ, 0 ≤ s → ∀ x, g (s • x) = s * g x)
    (hlip : ∀ x ≠ 0, ∃ K, ∃ t ∈ 𝓝 x, LipschitzOnWith K g t)
    (hb : Bornology.IsBounded {x | g (x - c) < 1}) :
    (ofGauge c hg hhom hlip hb).Ω = {x | g (x - c) < 1} :=
  rfl

end LipschitzDomain

/-! ## Convex domains and polytopes -/

/-- A convex open set is the unit sublevel set of the gauge of its translate by an inner point. -/
private theorem setOf_gauge_sub_lt_one {Ω : Set (Fin (n + 1) → ℝ)} (hΩ : IsOpen Ω)
    (hc : Convex ℝ Ω) {x₀ : Fin (n + 1) → ℝ} (hx₀ : x₀ ∈ Ω) :
    {x | gauge ((fun y => x₀ + y) ⁻¹' Ω) (x - x₀) < 1} = Ω := by
  have hs := setOfPred_gauge_lt_one_eq_self_of_isOpen (hc.translate_preimage_right x₀)
    (by simpa using hx₀) (hΩ.preimage (continuous_const.add continuous_id))
  ext x
  have := Set.ext_iff.1 hs (x - x₀)
  simp only [mem_ofPred_eq, mem_preimage, add_sub_cancel] at this
  exact this

/-- **A convex open set has a Lipschitz chart at every boundary point**, through the Minkowski
gauge of its translate by an inner point. -/
theorem LipschitzChart.exists_of_convex {Ω : Set (Fin (n + 1) → ℝ)} (hΩ : IsOpen Ω)
    (hc : Convex ℝ Ω) (hne : Ω.Nonempty) {p : Fin (n + 1) → ℝ} (hp : p ∈ frontier Ω) :
    ∃ ch : LipschitzChart n, p ∈ ch.Z ∧ Ω ∩ ch.Z = ch.region ∩ ch.Z := by
  obtain ⟨x₀, hx₀⟩ := hne
  set s := (fun y => x₀ + y) ⁻¹' Ω
  have hs : Convex ℝ s := hc.translate_preimage_right x₀
  have hs0 : s ∈ 𝓝 0 :=
    (hΩ.preimage (continuous_const.add continuous_id)).mem_nhds (by simpa [s] using hx₀)
  obtain ⟨K, hK⟩ := hs.lipschitz_gauge hs0
  have heq := setOf_gauge_sub_lt_one hΩ hc hx₀
  rw [← heq] at hp ⊢
  exact LipschitzChart.exists_of_gauge x₀ hK.continuous
    (fun a ha x => by rw [gauge_smul_of_nonneg ha, smul_eq_mul])
    (fun _ _ => ⟨K, univ, univ_mem, hK.lipschitzOnWith⟩) hp

namespace LipschitzDomain

/-- **Every bounded convex open nonempty set is a Lipschitz domain.** -/
def ofConvex {Ω : Set (Fin (n + 1) → ℝ)} (hΩ : IsOpen Ω) (hc : Convex ℝ Ω)
    (hb : Bornology.IsBounded Ω) (hne : Ω.Nonempty) : LipschitzDomain n :=
  ofLocalCharts hΩ hb fun _ hp => LipschitzChart.exists_of_convex hΩ hc hne hp

@[simp]
theorem ofConvex_Ω {Ω : Set (Fin (n + 1) → ℝ)} (hΩ : IsOpen Ω) (hc : Convex ℝ Ω)
    (hb : Bornology.IsBounded Ω) (hne : Ω.Nonempty) : (ofConvex hΩ hc hb hne).Ω = Ω :=
  rfl

end LipschitzDomain

/-- The open polytope `{x : ⟨aᵢ, x⟩ < bᵢ for all i}`, a finite intersection of open half-spaces. -/
def polytopeSet {m : ℕ} (a : Fin m → Fin (n + 1) → ℝ) (b : Fin m → ℝ) :
    Set (Fin (n + 1) → ℝ) :=
  {x | ∀ i, a i ⬝ᵥ x < b i}

theorem isOpen_polytopeSet {m : ℕ} (a : Fin m → Fin (n + 1) → ℝ) (b : Fin m → ℝ) :
    IsOpen (polytopeSet a b) := by
  rw [polytopeSet, ofPred_forall]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_lt (continuous_const.dotProduct continuous_id) continuous_const

theorem convex_polytopeSet {m : ℕ} (a : Fin m → Fin (n + 1) → ℝ) (b : Fin m → ℝ) :
    Convex ℝ (polytopeSet a b) := by
  intro x hx y hy α β hα hβ hαβ i
  have hx' := hx i
  have hy' := hy i
  show a i ⬝ᵥ (α • x + β • y) < b i
  rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have hb : α * b i + β * b i = b i := by rw [← add_mul, hαβ, one_mul]
  rcases hα.lt_or_eq with hα' | hα'
  · nlinarith [mul_lt_mul_of_pos_left hx' hα', mul_le_mul_of_nonneg_left hy'.le hβ]
  · subst hα'
    have hβ1 : β = 1 := by linarith
    subst hβ1
    linarith

namespace LipschitzDomain

/-- **A convex polytope is a Lipschitz domain**: a bounded nonempty intersection of finitely many
open half-spaces `{⟨aᵢ, x⟩ < bᵢ}`. -/
def polytope {m : ℕ} (a : Fin m → Fin (n + 1) → ℝ) (b : Fin m → ℝ)
    (hb : Bornology.IsBounded (polytopeSet a b)) (hne : (polytopeSet a b).Nonempty) :
    LipschitzDomain n :=
  ofConvex (isOpen_polytopeSet a b) (convex_polytopeSet a b) hb hne

@[simp]
theorem polytope_Ω {m : ℕ} (a : Fin m → Fin (n + 1) → ℝ) (b : Fin m → ℝ)
    (hb : Bornology.IsBounded (polytopeSet a b)) (hne : (polytopeSet a b).Nonempty) :
    (polytope a b hb hne).Ω = polytopeSet a b :=
  rfl

end LipschitzDomain

/-- The open standard simplex `{x : xᵢ > 0, ∑ᵢ xᵢ < 1}` of `ℝ^{n+1}`. -/
def openSimplexSet (n : ℕ) : Set (Fin (n + 1) → ℝ) := {x | (∀ i, 0 < x i) ∧ ∑ i, x i < 1}

theorem isOpen_openSimplexSet (n : ℕ) : IsOpen (openSimplexSet n) := by
  show IsOpen ({x : Fin (n + 1) → ℝ | ∀ i, 0 < x i} ∩ {x | ∑ i, x i < 1})
  refine IsOpen.inter ?_ (isOpen_lt (continuous_finsetSum (f := fun i (x : Fin (n + 1) → ℝ) => x i)
    _ fun i _ => continuous_apply i) continuous_const)
  rw [ofPred_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)

theorem convex_openSimplexSet (n : ℕ) : Convex ℝ (openSimplexSet n) := by
  intro x hx y hy α β hα hβ hαβ
  refine ⟨fun i => ?_, ?_⟩
  · show 0 < α * x i + β * y i
    rcases hα.lt_or_eq with hα' | hα'
    · nlinarith [mul_pos hα' (hx.1 i), mul_nonneg hβ (hy.1 i).le]
    · subst hα'
      have hβ1 : β = 1 := by linarith
      subst hβ1
      simpa using hy.1 i
  · show ∑ i, (α * x i + β * y i) < 1
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    rcases hα.lt_or_eq with hα' | hα'
    · nlinarith [mul_lt_mul_of_pos_left hx.2 hα', mul_le_mul_of_nonneg_left hy.2.le hβ, hαβ]
    · subst hα'
      have hβ1 : β = 1 := by linarith
      subst hβ1
      simpa using hy.2

theorem isBounded_openSimplexSet (n : ℕ) : Bornology.IsBounded (openSimplexSet n) := by
  refine (Metric.isBounded_closedBall (x := (0 : Fin (n + 1) → ℝ)) (r := 1)).subset fun x hx => ?_
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  rw [Real.norm_of_nonneg (hx.1 i).le]
  have := Finset.single_le_sum (f := x) (fun j _ => (hx.1 j).le) (Finset.mem_univ i)
  linarith [hx.2]

theorem nonempty_openSimplexSet (n : ℕ) : (openSimplexSet n).Nonempty := by
  refine ⟨fun _ => 1 / (2 * (n + 1)), fun _ => by positivity, ?_⟩
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  have : ((n : ℝ) + 1) * (1 / (2 * (n + 1))) = 1 / 2 := by field_simp
  linarith

namespace LipschitzDomain

/-- **The open standard simplex is a Lipschitz domain.** -/
def simplex (n : ℕ) : LipschitzDomain n :=
  ofConvex (isOpen_openSimplexSet n) (convex_openSimplexSet n) (isBounded_openSimplexSet n)
    (nonempty_openSimplexSet n)

@[simp]
theorem simplex_Ω (n : ℕ) : (simplex n).Ω = openSimplexSet n :=
  rfl

end LipschitzDomain

/-! ## Star-shaped domains with a Lipschitz radial function -/

section Radial

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `|x / |x| − y / |y|| ≤ 2 |x − y| / |x|` for `x ≠ 0`. -/
private theorem norm_inv_smul_sub_inv_smul_le {x : E} (hx : x ≠ 0) (y : E) :
    ‖‖x‖⁻¹ • x - ‖y‖⁻¹ • y‖ ≤ 2 * ‖x - y‖ / ‖x‖ := by
  have hx' : 0 < ‖x‖ := norm_pos_iff.2 hx
  have e : ‖x‖⁻¹ • x - ‖y‖⁻¹ • y = ‖x‖⁻¹ • (x - y) + (‖x‖⁻¹ - ‖y‖⁻¹) • y := by module
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hx'.le), Real.norm_eq_abs]
  have h2 : |‖x‖⁻¹ - ‖y‖⁻¹| * ‖y‖ ≤ ‖x - y‖ / ‖x‖ := by
    by_cases hy : y = 0
    · simp only [hy, norm_zero, mul_zero]; positivity
    have hy' : 0 < ‖y‖ := norm_pos_iff.2 hy
    have e2 : |‖x‖⁻¹ - ‖y‖⁻¹| * ‖y‖ = |‖y‖ - ‖x‖| / ‖x‖ := by
      rw [show ‖x‖⁻¹ - ‖y‖⁻¹ = (‖y‖ - ‖x‖) / (‖x‖ * ‖y‖) by field_simp, abs_div,
        abs_of_pos (mul_pos hx' hy')]
      field_simp
    rw [e2]
    gcongr
    rw [abs_sub_comm]
    exact abs_norm_sub_norm_le x y
  have h1 : ‖x‖⁻¹ * ‖x - y‖ = ‖x - y‖ / ‖x‖ := inv_mul_eq_div _ _
  have h3 : 2 * ‖x - y‖ / ‖x‖ = ‖x - y‖ / ‖x‖ + ‖x - y‖ / ‖x‖ := by ring
  linarith

/-- **The gauge of the star-shaped domain with radial function `R`**, `|y| / R(y / |y|)`. -/
def radialGauge (R : E → ℝ) (y : E) : ℝ := ‖y‖ / R (‖y‖⁻¹ • y)

theorem radialGauge_smul (R : E → ℝ) {s : ℝ} (hs : 0 ≤ s) (y : E) :
    radialGauge R (s • y) = s * radialGauge R y := by
  rcases hs.lt_or_eq with hs' | rfl
  · have e : ‖s • y‖⁻¹ • (s • y) = ‖y‖⁻¹ • y := by
      rw [norm_smul, Real.norm_of_nonneg hs, smul_smul, mul_inv, mul_comm s⁻¹, mul_assoc,
        inv_mul_cancel₀ hs'.ne', mul_one]
    rw [radialGauge, radialGauge, e, norm_smul, Real.norm_of_nonneg hs, mul_div_assoc]
  · simp [radialGauge]

theorem radialGauge_le {R : E → ℝ} {m : ℝ} (hm0 : 0 < m)
    (hm : ∀ ω ∈ sphere (0 : E) 1, m ≤ R ω) (y : E) : |radialGauge R y| ≤ ‖y‖ / m := by
  by_cases hy : y = 0
  · simp [hy, radialGauge]
  have hω : ‖y‖⁻¹ • y ∈ sphere (0 : E) 1 := by
    rw [mem_sphere_zero_iff_norm]; exact norm_smul_inv_norm hy
  have hR := hm _ hω
  rw [radialGauge, abs_of_nonneg (div_nonneg (norm_nonneg _) (hm0.trans_le hR).le)]
  exact div_le_div_of_nonneg_left (norm_nonneg _) hm0 hR

theorem radialGauge_locallyLipschitz {R : E → ℝ} {K : NNReal} {m : ℝ} (hm0 : 0 < m)
    (hm : ∀ ω ∈ sphere (0 : E) 1, m ≤ R ω) (hR : LipschitzOnWith K R (sphere 0 1)) {x₀ : E}
    (hx₀ : x₀ ≠ 0) : ∃ K', ∃ t ∈ 𝓝 x₀, LipschitzOnWith K' (radialGauge R) t := by
  set ρ := ‖x₀‖ / 2 with hρ_def
  have hρ : 0 < ρ := by positivity
  refine ⟨Real.toNNReal (1 / m + 6 * K / (m * m)), ball x₀ ρ, ball_mem_nhds x₀ hρ,
    LipschitzOnWith.of_le_add_mul _ fun x hx y hy => ?_⟩
  rw [Real.coe_toNNReal _ (by positivity)]
  have hxρ : ρ < ‖x‖ := by
    have := norm_sub_norm_le x₀ x
    rw [mem_ball, dist_eq_norm, ← norm_neg, neg_sub] at hx
    linarith
  have hyρ : ρ < ‖y‖ := by
    have := norm_sub_norm_le x₀ y
    rw [mem_ball, dist_eq_norm, ← norm_neg, neg_sub] at hy
    linarith
  have hy3 : ‖y‖ ≤ 3 * ρ := by
    have := norm_le_insert' y x₀
    rw [mem_ball, dist_eq_norm] at hy
    linarith
  have hx0 : x ≠ 0 := norm_pos_iff.1 (hρ.trans hxρ)
  have hy0 : y ≠ 0 := norm_pos_iff.1 (hρ.trans hyρ)
  have hωx : ‖x‖⁻¹ • x ∈ sphere (0 : E) 1 := by
    rw [mem_sphere_zero_iff_norm]; exact norm_smul_inv_norm hx0
  have hωy : ‖y‖⁻¹ • y ∈ sphere (0 : E) 1 := by
    rw [mem_sphere_zero_iff_norm]; exact norm_smul_inv_norm hy0
  set Rx := R (‖x‖⁻¹ • x)
  set Ry := R (‖y‖⁻¹ • y)
  set d := dist x y with hd_def
  have hRx : m ≤ Rx := hm _ hωx
  have hRy : m ≤ Ry := hm _ hωy
  have hRx0 : 0 < Rx := hm0.trans_le hRx
  have hRy0 : 0 < Ry := hm0.trans_le hRy
  have hdiff : |Ry - Rx| ≤ K * (2 * d / ρ) := by
    have h1 := hR.dist_le_mul _ hωy _ hωx
    rw [Real.dist_eq, dist_eq_norm] at h1
    have h2 := norm_inv_smul_sub_inv_smul_le hx0 y
    rw [norm_sub_rev] at h1
    have h3 : 2 * ‖x - y‖ / ‖x‖ ≤ 2 * d / ρ := by
      rw [hd_def, dist_eq_norm]
      exact div_le_div_of_nonneg_left (by positivity) hρ hxρ.le
    calc |Ry - Rx| ≤ K * ‖‖x‖⁻¹ • x - ‖y‖⁻¹ • y‖ := h1
      _ ≤ K * (2 * d / ρ) := mul_le_mul_of_nonneg_left (h2.trans h3) (NNReal.coe_nonneg K)
  have hab : ‖x‖ - ‖y‖ ≤ d := by rw [hd_def, dist_eq_norm]; exact norm_sub_norm_le x y
  have key : radialGauge R x - radialGauge R y =
      (‖x‖ - ‖y‖) / Rx + ‖y‖ * (Ry - Rx) / (Rx * Ry) := by
    have ex : radialGauge R x = ‖x‖ / Rx := rfl
    have ey : radialGauge R y = ‖y‖ / Ry := rfl
    rw [ex, ey]
    field_simp
    ring
  have t1 : (‖x‖ - ‖y‖) / Rx ≤ d / m := by
    by_cases hs : ‖x‖ - ‖y‖ ≤ 0
    · exact (div_nonpos_of_nonpos_of_nonneg hs hRx0.le).trans (by positivity)
    push Not at hs
    calc (‖x‖ - ‖y‖) / Rx ≤ (‖x‖ - ‖y‖) / m := div_le_div_of_nonneg_left hs.le hm0 hRx
      _ ≤ d / m := by gcongr
  have t2 : ‖y‖ * (Ry - Rx) / (Rx * Ry) ≤ 6 * K * d / (m * m) := by
    have hmm : m * m ≤ Rx * Ry := mul_le_mul hRx hRy hm0.le hRx0.le
    have hnum : ‖y‖ * (Ry - Rx) ≤ 6 * K * d := by
      have h1 : ‖y‖ * (Ry - Rx) ≤ ‖y‖ * |Ry - Rx| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) (norm_nonneg _)
      have h2 : ‖y‖ * |Ry - Rx| ≤ 3 * ρ * (K * (2 * d / ρ)) :=
        mul_le_mul hy3 hdiff (abs_nonneg _) (by positivity)
      have h3 : 3 * ρ * (K * (2 * d / ρ)) = 6 * K * d := by field_simp; ring
      linarith
    by_cases hs : ‖y‖ * (Ry - Rx) ≤ 0
    · exact (div_nonpos_of_nonpos_of_nonneg hs (by positivity)).trans (by positivity)
    push Not at hs
    calc ‖y‖ * (Ry - Rx) / (Rx * Ry) ≤ ‖y‖ * (Ry - Rx) / (m * m) :=
          div_le_div_of_nonneg_left hs.le (by positivity) hmm
      _ ≤ 6 * K * d / (m * m) := by gcongr
  have e3 : (1 / m + 6 * K / (m * m)) * d = d / m + 6 * K * d / (m * m) := by ring
  rw [e3]
  linarith

/-- The star-shaped set `{c + r ω : ω ∈ S, 0 ≤ r < R(ω)}` is the unit sublevel set of the radial
gauge. -/
private theorem radialSet_eq [Nontrivial E] {R : E → ℝ}
    (hpos : ∀ ω ∈ sphere (0 : E) 1, 0 < R ω) (c : E) :
    {x | ∃ ω ∈ sphere (0 : E) 1, ∃ r, 0 ≤ r ∧ r < R ω ∧ x = c + r • ω} =
      {x | radialGauge R (x - c) < 1} := by
  ext x
  constructor
  · rintro ⟨ω, hω, r, hr0, hr, rfl⟩
    have hω1 : ‖ω‖ = 1 := mem_sphere_zero_iff_norm.1 hω
    show radialGauge R (c + r • ω - c) < 1
    rw [add_sub_cancel_left, radialGauge_smul R hr0, radialGauge, hω1, inv_one, one_smul,
      ← mul_div_assoc, mul_one, div_lt_one (hpos ω hω)]
    exact hr
  · intro hx
    by_cases hy : x - c = 0
    · obtain ⟨ω, hω⟩ := (NormedSpace.sphere_nonempty (x := (0 : E)) (r := 1)).2 zero_le_one
      refine ⟨ω, hω, 0, le_rfl, hpos ω hω, ?_⟩
      rw [zero_smul, add_zero]
      exact (sub_eq_zero.1 hy)
    · have hω : ‖x - c‖⁻¹ • (x - c) ∈ sphere (0 : E) 1 := by
        rw [mem_sphere_zero_iff_norm]; exact norm_smul_inv_norm hy
      refine ⟨_, hω, ‖x - c‖, norm_nonneg _, ?_, ?_⟩
      · have : radialGauge R (x - c) < 1 := hx
        rwa [radialGauge, div_lt_one (hpos _ hω)] at this
      · rw [smul_inv_smul₀ (norm_ne_zero_iff.2 hy), add_sub_cancel]

/-- The bounds of a positive continuous function on the unit sphere. -/
theorem exists_bounds_sphere [FiniteDimensional ℝ E] [Nontrivial E] {R : E → ℝ}
    (hR : ContinuousOn R (sphere 0 1)) (hpos : ∀ ω ∈ sphere (0 : E) 1, 0 < R ω) :
    ∃ m M, 0 < m ∧ (∀ ω ∈ sphere (0 : E) 1, m ≤ R ω) ∧ ∀ ω ∈ sphere (0 : E) 1, R ω ≤ M := by
  have hne : (sphere (0 : E) 1).Nonempty := NormedSpace.sphere_nonempty.2 zero_le_one
  obtain ⟨a, ha, hamin⟩ := (isCompact_sphere (0 : E) 1).exists_isMinOn hne hR
  obtain ⟨b, -, hbmax⟩ := (isCompact_sphere (0 : E) 1).exists_isMaxOn hne hR
  exact ⟨R a, R b, hpos a ha, fun ω hω => hamin hω, fun ω hω => hbmax hω⟩

end Radial

namespace LipschitzDomain

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **A star-shaped domain with a Lipschitz radial function is a Lipschitz domain**: for a linear
coordinate system `e` (`EuclideanSpace ℝ (Fin (n + 1))` through `(euclideanSpaceEquiv _).symm` for
the Euclidean sphere), `Ω = {x : e x = e c + r ω, ω ∈ S, 0 ≤ r < R(ω)}`, `R` Lipschitz and positive
on the unit sphere `S` of `E` (`ofRadial_Ω`), through the gauge `|y| / R(y / |y|)`. -/
def ofRadial (e : (Fin (n + 1) → ℝ) ≃L[ℝ] E) (c : Fin (n + 1) → ℝ) {R : E → ℝ} {K : NNReal}
    (hR : LipschitzOnWith K R (sphere 0 1)) (hpos : ∀ ω ∈ sphere (0 : E) 1, 0 < R ω) :
    LipschitzDomain n :=
  haveI : FiniteDimensional ℝ E := LinearEquiv.finiteDimensional e.toLinearEquiv
  haveI : Nontrivial E := e.symm.toEquiv.nontrivial
  have hb := exists_bounds_sphere hR.continuousOn hpos
  ofGauge (g := fun x => radialGauge R (e x)) c
    (by
      obtain ⟨m, -, hm0, hm, -⟩ := hb
      refine continuous_iff_continuousAt.2 fun x => ?_
      by_cases hx : e x = 0
      · have hx0 : x = 0 := e.injective (by rw [hx, map_zero])
        subst hx0
        refine ContinuousAt.comp (g := radialGauge R) ?_ e.continuous.continuousAt
        have h0 : radialGauge R (e 0) = 0 := by simp [radialGauge]
        rw [ContinuousAt, h0]
        refine squeeze_zero_norm (fun y => (radialGauge_le hm0 hm y)) ?_
        simpa using ((continuous_norm.div_const m).tendsto (e 0))
      · obtain ⟨K', t, ht, hK'⟩ := radialGauge_locallyLipschitz hm0 hm hR hx
        exact ((hK'.continuousOn).continuousAt ht).comp e.continuous.continuousAt)
    (fun s hs x => by simp only [map_smul]; exact radialGauge_smul R hs (e x))
    (fun x hx => by
      obtain ⟨m, -, hm0, hm, -⟩ := hb
      obtain ⟨K', t, ht, hK'⟩ := radialGauge_locallyLipschitz (x₀ := e x) hm0 hm hR
        (fun h => hx (e.injective (by rw [h, map_zero])))
      exact ⟨K' * ‖(e : (Fin (n + 1) → ℝ) →L[ℝ] E)‖₊, e ⁻¹' t, e.continuous.continuousAt ht,
        hK'.comp (ContinuousLinearMap.lipschitzWith (e : (Fin (n + 1) → ℝ) →L[ℝ] E)).lipschitzOnWith
          (mapsTo_preimage _ _)⟩)
    (by
      obtain ⟨m, M, hm0, hm, hM⟩ := hb
      refine (Metric.isBounded_closedBall (x := c)
        (r := ‖(e.symm : E →L[ℝ] (Fin (n + 1) → ℝ))‖ * M)).subset fun x hx => ?_
      have hx' : radialGauge R (e (x - c)) < 1 := hx
      have hlt : ‖e (x - c)‖ ≤ M := by
        by_cases h0 : e (x - c) = 0
        · rw [h0, norm_zero]
          obtain ⟨ω, hω⟩ := (NormedSpace.sphere_nonempty (x := (0 : E)) (r := 1)).2 zero_le_one
          exact ((hm0.trans_le (hm ω hω)).trans_le (hM ω hω)).le
        have hω : ‖e (x - c)‖⁻¹ • e (x - c) ∈ sphere (0 : E) 1 := by
          rw [mem_sphere_zero_iff_norm]; exact norm_smul_inv_norm h0
        rw [radialGauge, div_lt_one (hm0.trans_le (hm _ hω))] at hx'
        exact hx'.le.trans (hM _ hω)
      rw [mem_closedBall, dist_eq_norm]
      calc ‖x - c‖ = ‖e.symm (e (x - c))‖ := by rw [e.symm_apply_apply]
        _ ≤ ‖(e.symm : E →L[ℝ] (Fin (n + 1) → ℝ))‖ * ‖e (x - c)‖ :=
          (e.symm : E →L[ℝ] (Fin (n + 1) → ℝ)).le_opNorm _
        _ ≤ _ := mul_le_mul_of_nonneg_left hlt (norm_nonneg _))

/-- The domain of `ofRadial`: `{x : e x = e c + r ω, ω ∈ S, 0 ≤ r < R(ω)}`. -/
theorem ofRadial_Ω (e : (Fin (n + 1) → ℝ) ≃L[ℝ] E) (c : Fin (n + 1) → ℝ) {R : E → ℝ}
    {K : NNReal} (hR : LipschitzOnWith K R (sphere 0 1)) (hpos : ∀ ω ∈ sphere (0 : E) 1, 0 < R ω) :
    (ofRadial e c hR hpos).Ω =
      {x | ∃ ω ∈ sphere (0 : E) 1, ∃ r, 0 ≤ r ∧ r < R ω ∧ e x = e c + r • ω} := by
  have : Nontrivial E := e.symm.toEquiv.nontrivial
  ext x
  have h := Set.ext_iff.1 (radialSet_eq hpos (e c)) (e x)
  simp only [mem_ofPred_eq] at h
  show radialGauge R (e (x - c)) < 1 ↔ _
  rw [map_sub, ← h]
  rfl

end LipschitzDomain

/-! ## Agreement with the piecewise-smooth flux -/

namespace LipschitzDomain

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- **The Lipschitz flux equals the flux of a piecewise-smooth domain on the same set**, up to a
null set, for `V` of class `C¹` near both: both are `∫_Ω div V`. -/
theorem flux_eq_cubeChainIntegral (D : LipschitzDomain n) (P : PiecewiseSmoothDomain n)
    (hae : D.Ω =ᵐ[volume] P.carrier) {V : Fin (n + 1) → (Fin (n + 1) → ℝ) → F}
    {U : Set (Fin (n + 1) → ℝ)} (hU : IsOpen U) (hD : closure D.Ω ⊆ U) (hP : P.carrier ⊆ U)
    (hV : ∀ j, ContDiffOn ℝ 1 (V j) U) :
    D.flux V = cubeChainIntegral P.boundary (fluxForm V) := by
  rw [← D.setIntegral_familyDiv hU hD hV, ← P.setIntegral_familyDiv hU hP hV]
  exact setIntegral_congr_set hae

/-- The same for a Lipschitz domain on the interior of a piecewise-smooth domain. -/
theorem flux_eq_cubeChainIntegral_of_interior (D : LipschitzDomain n)
    (P : PiecewiseSmoothDomain n) (hΩ : D.Ω = interior P.carrier)
    {V : Fin (n + 1) → (Fin (n + 1) → ℝ) → F} {U : Set (Fin (n + 1) → ℝ)} (hU : IsOpen U)
    (hP : P.carrier ⊆ U) (hV : ∀ j, ContDiffOn ℝ 1 (V j) U) :
    D.flux V = cubeChainIntegral P.boundary (fluxForm V) :=
  D.flux_eq_cubeChainIntegral P (hΩ ▸ P.interior_ae_eq_carrier) hU
    (hΩ ▸ (closure_minimal interior_subset P.isCompact_carrier.isClosed).trans hP) hP hV

/-- **A piecewise-smooth domain with convex nonempty interior**: the interior is a Lipschitz domain
(`ofConvex`), with the flux of the piecewise-smooth domain. -/
theorem flux_ofConvex_interior (P : PiecewiseSmoothDomain n) (hc : Convex ℝ (interior P.carrier))
    (hne : (interior P.carrier).Nonempty) {V : Fin (n + 1) → (Fin (n + 1) → ℝ) → F}
    {U : Set (Fin (n + 1) → ℝ)} (hU : IsOpen U) (hP : P.carrier ⊆ U)
    (hV : ∀ j, ContDiffOn ℝ 1 (V j) U) :
    (ofConvex isOpen_interior hc (P.isCompact_carrier.isBounded.subset interior_subset) hne).flux V =
      cubeChainIntegral P.boundary (fluxForm V) :=
  flux_eq_cubeChainIntegral_of_interior _ P rfl hU hP hV

end LipschitzDomain

namespace PiecewiseSmoothDomain

/-- The affine cube `u ↦ x₀ + A u`. -/
def affineCube (x₀ : Fin (n + 1) → ℝ) (A : (Fin (n + 1) → ℝ) ≃L[ℝ] (Fin (n + 1) → ℝ)) :
    SingularCube (Fin (n + 1) → ℝ) (n + 1) :=
  ⟨fun u => x₀ + A u, contDiff_const.add A.contDiff⟩

theorem fderiv_affineCube (x₀ : Fin (n + 1) → ℝ) (A : (Fin (n + 1) → ℝ) ≃L[ℝ] (Fin (n + 1) → ℝ))
    (u : Fin (n + 1) → ℝ) :
    fderiv ℝ (affineCube x₀ A).1 u = (A : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ)) :=
  (A.hasFDerivAt.const_add x₀).fderiv

/-- **The parallelepiped `x₀ + A [0, 1]^{n+1}`** as a piecewise-smooth domain, one affine cube,
`det A > 0`. -/
def parallelepiped (x₀ : Fin (n + 1) → ℝ) (A : (Fin (n + 1) → ℝ) ≃L[ℝ] (Fin (n + 1) → ℝ))
    (hA : 0 < (A : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ)).det) : PiecewiseSmoothDomain n :=
  ofCubes (fun _ : Fin 1 => affineCube x₀ A)
    (fun _ => Function.Injective.injOn (f := (affineCube x₀ A).1)
      fun _ _ h => A.injective (add_left_cancel h))
    (fun _ u _ => by rwa [fderiv_affineCube])
    (fun k l hkl => absurd (Subsingleton.elim k l) hkl)

private theorem carrier_parallelepiped (x₀ : Fin (n + 1) → ℝ)
    (A : (Fin (n + 1) → ℝ) ≃L[ℝ] (Fin (n + 1) → ℝ))
    (hA : 0 < (A : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ)).det) :
    (parallelepiped x₀ A hA).carrier = (fun u => x₀ + A u) '' cubeSet (n + 1) := by
  show ⋃ _ : Fin 1, (affineCube x₀ A).1 '' cubeSet (n + 1) = _
  rw [iUnion_const]
  rfl

/-- The interior of the parallelepiped, `x₀ + A (0, 1)^{n+1}`: convex and nonempty. -/
theorem interior_carrier_parallelepiped (x₀ : Fin (n + 1) → ℝ)
    (A : (Fin (n + 1) → ℝ) ≃L[ℝ] (Fin (n + 1) → ℝ))
    (hA : 0 < (A : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ)).det) :
    interior (parallelepiped x₀ A hA).carrier =
      (fun u => x₀ + A u) '' interior (cubeSet (n + 1)) := by
  have hf : (fun u => x₀ + A u) = ⇑(A.toHomeomorph.trans (Homeomorph.addLeft x₀)) :=
    funext fun _ => rfl
  rw [carrier_parallelepiped, hf, Homeomorph.image_interior]

theorem convex_interior_carrier_parallelepiped (x₀ : Fin (n + 1) → ℝ)
    (A : (Fin (n + 1) → ℝ) ≃L[ℝ] (Fin (n + 1) → ℝ))
    (hA : 0 < (A : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ)).det) :
    Convex ℝ (interior (parallelepiped x₀ A hA).carrier) := by
  refine Convex.interior ?_
  rw [carrier_parallelepiped]
  rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ α β hα hβ hαβ
  refine ⟨α • u + β • v, convex_Icc (0 : Fin (n + 1) → ℝ) 1 hu hv hα hβ hαβ, ?_⟩
  simp only [map_add, map_smul]
  rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hαβ, one_smul]

theorem nonempty_interior_carrier_parallelepiped (x₀ : Fin (n + 1) → ℝ)
    (A : (Fin (n + 1) → ℝ) ≃L[ℝ] (Fin (n + 1) → ℝ))
    (hA : 0 < (A : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ)).det) :
    (interior (parallelepiped x₀ A hA).carrier).Nonempty := by
  rw [interior_carrier_parallelepiped]
  refine ⟨_, ⟨fun _ => 1 / 2, ?_, rfl⟩⟩
  refine interior_maximal (t := univ.pi fun _ => Ioo (0 : ℝ) 1)
    (fun x hx => (show x ∈ Icc (0 : Fin (n + 1) → ℝ) 1 from
      ⟨fun i => (hx i (mem_univ i)).1.le, fun i => (hx i (mem_univ i)).2.le⟩))
    (isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo) fun i _ => ⟨by norm_num, by norm_num⟩

end PiecewiseSmoothDomain

namespace LipschitzDomain

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- **The open parallelepiped `x₀ + A (0, 1)^{n+1}` as a Lipschitz domain**, `det A > 0`. -/
def parallelepiped (x₀ : Fin (n + 1) → ℝ) (A : (Fin (n + 1) → ℝ) ≃L[ℝ] (Fin (n + 1) → ℝ))
    (hA : 0 < (A : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ)).det) : LipschitzDomain n :=
  ofConvex isOpen_interior (PiecewiseSmoothDomain.convex_interior_carrier_parallelepiped x₀ A hA)
    ((PiecewiseSmoothDomain.parallelepiped x₀ A hA).isCompact_carrier.isBounded.subset
      interior_subset)
    (PiecewiseSmoothDomain.nonempty_interior_carrier_parallelepiped x₀ A hA)

private theorem parallelepiped_Ω (x₀ : Fin (n + 1) → ℝ) (A : (Fin (n + 1) → ℝ) ≃L[ℝ] (Fin (n + 1) → ℝ))
    (hA : 0 < (A : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ)).det) :
    (parallelepiped x₀ A hA).Ω = (fun u => x₀ + A u) '' interior (cubeSet (n + 1)) :=
  PiecewiseSmoothDomain.interior_carrier_parallelepiped x₀ A hA

/-- **The flux of the Lipschitz parallelepiped is the flux of the piecewise-smooth one**, for `V`
of class `C¹` on an open set containing `x₀ + A [0, 1]^{n+1}`. -/
theorem flux_parallelepiped (x₀ : Fin (n + 1) → ℝ)
    (A : (Fin (n + 1) → ℝ) ≃L[ℝ] (Fin (n + 1) → ℝ))
    (hA : 0 < (A : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ)).det)
    {V : Fin (n + 1) → (Fin (n + 1) → ℝ) → F} {U : Set (Fin (n + 1) → ℝ)} (hU : IsOpen U)
    (hP : (PiecewiseSmoothDomain.parallelepiped x₀ A hA).carrier ⊆ U)
    (hV : ∀ j, ContDiffOn ℝ 1 (V j) U) :
    (parallelepiped x₀ A hA).flux V =
      cubeChainIntegral (PiecewiseSmoothDomain.parallelepiped x₀ A hA).boundary (fluxForm V) :=
  flux_eq_cubeChainIntegral_of_interior _ _ rfl hU hP hV

end LipschitzDomain

end ClassicalAnalysis
