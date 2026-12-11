/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.CK.CKMonogenicDomains

/-!
# Monogenic existence domains: the family `₂M(Ω)`

[DBP, §4 from Definition 4.3]: for `Ω ⊆ ℝ^{n+1}` open, `n ≥ 1`,

* `ckUnitNorm a = |a| = 2^{−n/2} |a|₀` — the norm of [DBP, Definition 4.3], the Euclidean norm of
  the coordinates (`|·|₀ = ‖CliffordSelf.ofCl ·‖` is `2^{n/2}` times it);
* `ckSquareMonogenicFamily Ω` — **the family `₂M(Ω)`** [DBP, Definition 4.3]: the left monogenic
  `f` with `|f·f| = |f|²` whose powers `f^{2ᵏ}` share both properties, so that
  `|f^{2ᵏ}| = |f|^{2ᵏ}` (`ckUnitNorm_pow_two_pow`); `IsCKSquareMonogenicConvex Ω`,
  `₂M(Ω)`-convexity;
* `ckPowerMonogenicFamily Ω` — the larger family of [DBP, §4, final Remark]: the monogenic `f`
  with infinitely many monogenic powers `f^α`, `|f^α| = |f|^α` (`ckSquareMonogenicFamily_subset`);
* `exists_isCKMonogenicOn_unbounded` — **[DBP, Theorem 4.4]** for any family `𝓕` of the larger
  kind: if `Ω ≠ ℝ^{n+1}` is `𝓕`-convex, some monogenic `F` in `Ω` is unbounded on a sequence in
  `B̊(x, d(x, ∂Ω))` for every `x ∈ Ω` with rational coordinates;
* `limsup_norm_ofCl_eq_top_of_unbounded` — **[DBP, Proposition 4.5]**: such an `F` has
  `lim sup_{x → η, x ∈ Ω} |F(x)|₀ = +∞` at every `η ∈ ∂Ω`;
* `isCKMonogenicExistenceDomain_of_unbounded` — **[DBP, Theorem 4.6]**: and `Ω` is a monogenic
  existence domain for it (`exists_isCKMonogenicExistenceDomain_of_isFamilyConvex`, and for
  `₂M(Ω)` itself `exists_isCKMonogenicExistenceDomain`).

## The proof of Theorem 4.4

As the paper's, the construction of Cartan and Thullen: the rational points `η` of `Ω` are run
through as `w_j`, each infinitely often (`w_j = η_{i(j)}`, `j = ⟨i, k⟩`). Recursively, with compact
`L_j ⊆ Ω` exhausting `Ω` and `K_j = L̂_j` their compact `𝓕`-hulls, the ball
`B̊(w_j, d(w_j, ∂Ω))` is not contained in `K_j`, so some `x_j` of it lies outside `K_j`, and some
`g ∈ 𝓕` has `|g(x_j)|₀ > sup_{L_j} |g|₀ ≥ sup_{K_j} |g|₀`; after dividing by a real number
(`|c g| < 1 < |c g(x_j)|`) a power `h_j = (c g)^α`, `α` in the infinite set of good exponents, has
`|h_j|₀ ≤ 2^{−j}` on `K_j` and `|h_j(x_j)|₀ ≥ j + 1 + ∑_{i<j} |h_i(x_j)|₀`
(`exists_ckPowerMonogenic_step`). The series `F = ∑ h_j` converges normally on the compact subsets
of `Ω`, and `|F(x_j)|₀ ≥ j`. The paper's sequence of exponents `a_v` and its weights `1/v²` are
replaced by this choice of the powers.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric
open scoped ContDiff ENNReal

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv

/-! ## Rational points -/

/-- **The points with rational coordinates** of `ℝᴺ`. -/
def ratPoints (N : ℕ) : Set (EuclideanPoint N) :=
  range fun q : Fin N → ℚ => fun i => (q i : ℝ)

private theorem mem_ratPoints {N : ℕ} {x : EuclideanPoint N} :
    x ∈ ratPoints N ↔ ∀ i, ∃ q : ℚ, x i = q := by
  constructor
  · rintro ⟨q, rfl⟩ i; exact ⟨q i, rfl⟩
  · intro h
    choose q hq using h
    exact ⟨q, funext fun i => (hq i).symm⟩

private theorem countable_ratPoints (N : ℕ) : (ratPoints N).Countable :=
  countable_range _

private theorem dense_ratPoints (N : ℕ) : Dense (ratPoints N) :=
  DenseRange.piMap (f := fun _ : Fin N => ((↑) : ℚ → ℝ)) fun _ => Rat.denseRange_cast

private theorem exists_mem_ratPoints {N : ℕ} {U : Set (EuclideanPoint N)} (hU : IsOpen U)
    (hne : U.Nonempty) : ∃ x ∈ U, x ∈ ratPoints N := by
  obtain ⟨x, hx1, hx2⟩ := (dense_ratPoints N).inter_open_nonempty U hU hne
  exact ⟨x, hx1, hx2⟩

/-! ## The norm `|·|` and the families -/

/-- **`|a| = 2^{−n/2} |a|₀`** [DBP, Definition 4.3 (ii), p. 57]. -/
def ckUnitNorm (a : EuclideanCliffordAlgebra n) : ℝ :=
  (2 : ℝ) ^ (-(n : ℝ) / 2) * ‖CliffordSelf.ofCl a‖

private theorem ckUnitNorm_nonneg (a : EuclideanCliffordAlgebra n) : 0 ≤ ckUnitNorm a := by
  unfold ckUnitNorm; positivity

theorem norm_ofCl_eq_ckUnitNorm (a : EuclideanCliffordAlgebra n) :
    ‖CliffordSelf.ofCl a‖ = (2 : ℝ) ^ ((n : ℝ) / 2) * ckUnitNorm a := by
  rw [ckUnitNorm, ← mul_assoc, ← Real.rpow_add two_pos, neg_div, add_neg_cancel, Real.rpow_zero,
    one_mul]

private theorem ckUnitNorm_smul (c : ℝ) (a : EuclideanCliffordAlgebra n) :
    ckUnitNorm (c • a) = |c| * ckUnitNorm a := by
  rw [ckUnitNorm, ckUnitNorm]
  change _ * ‖c • CliffordSelf.ofCl a‖ = _
  rw [norm_smul, Real.norm_eq_abs]
  ring

/-- **The family `₂M(Ω)`** [DBP, Definition 4.3, p. 57]: (i) `f` is left monogenic in `Ω`;
(ii) `|f·f| = |f|²`, `|f| = 2^{−n/2}|f|₀`; (iii) all the functions `f^{2ᵏ}` satisfy (i) and (ii)
(`k = 0` is `f`). -/
def ckSquareMonogenicFamily (Ω : Set (EuclideanPoint (n + 1))) :
    Set (EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n) :=
  {f | ∀ k : ℕ, IsCKMonogenicOn Ω (f ^ 2 ^ k) ∧ ∀ x ∈ Ω,
    ckUnitNorm ((f ^ 2 ^ k) x * (f ^ 2 ^ k) x) = ckUnitNorm ((f ^ 2 ^ k) x) ^ 2}

/-- **The `₂M(Ω)`-convex hull** [DBP, Definition 3.1, p. 55], with `|·|₀`. -/
def ckSquareMonogenicHull (Ω K : Set (EuclideanPoint (n + 1))) : Set (EuclideanPoint (n + 1)) :=
  familyConvexHull Ω ((fun f x => CliffordSelf.ofCl (f x)) '' ckSquareMonogenicFamily Ω) K

/-- **`₂M(Ω)`-convexity** [DBP, Definition 3.3, p. 55]. -/
def IsCKSquareMonogenicConvex (Ω : Set (EuclideanPoint (n + 1))) : Prop :=
  IsFamilyConvex Ω ((fun f x => CliffordSelf.ofCl (f x)) '' ckSquareMonogenicFamily Ω)

/-- **The family of the final Remark of [DBP, §4], p. 59**: the left monogenic `f` in `Ω` with
infinitely many monogenic powers `f^α`, `|f^α| = |f|^α` on `Ω`. -/
def ckPowerMonogenicFamily (Ω : Set (EuclideanPoint (n + 1))) :
    Set (EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n) :=
  {f | IsCKMonogenicOn Ω f ∧ {α : ℕ | IsCKMonogenicOn Ω (f ^ α) ∧
    ∀ x ∈ Ω, ckUnitNorm ((f ^ α) x) = ckUnitNorm (f x) ^ α}.Infinite}

/-- **`|f^{2ᵏ}| = |f|^{2ᵏ}`** on `Ω` for `f ∈ ₂M(Ω)`. -/
theorem ckUnitNorm_pow_two_pow {Ω : Set (EuclideanPoint (n + 1))}
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : f ∈ ckSquareMonogenicFamily Ω) {x : EuclideanPoint (n + 1)} (hx : x ∈ Ω) (k : ℕ) :
    ckUnitNorm ((f ^ 2 ^ k) x) = ckUnitNorm (f x) ^ 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have he : (f ^ 2 ^ (k + 1)) x = (f ^ 2 ^ k) x * (f ^ 2 ^ k) x := by
      rw [pow_succ, pow_mul, sq, Pi.mul_apply]
    rw [he, (hf k).2 x hx, ih, ← pow_mul, ← pow_succ]

/-- **`₂M(Ω)` lies in the family of the final Remark** [DBP, §4, p. 59]: the exponents `2ᵏ`. -/
theorem ckSquareMonogenicFamily_subset (Ω : Set (EuclideanPoint (n + 1))) :
    ckSquareMonogenicFamily Ω ⊆ ckPowerMonogenicFamily Ω := by
  intro f hf
  refine ⟨by simpa using (hf 0).1, ?_⟩
  refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ => 2 ^ k)
    (Nat.pow_right_injective le_rfl) fun k => ⟨(hf k).1, fun x hx => ckUnitNorm_pow_two_pow hf hx k⟩

/-! ## One step of the construction -/

/-- **One step**: for `L ⊆ Ω` compact, `d ∈ Ω`, `ε > 0` and `A`, a point `z` of
`B̊(d, d(d, ∂Ω))` outside the `𝓕`-hull of `L` and a monogenic `h` with `|h|₀ ≤ ε` on the hull and
`|h(z)|₀ ≥ A(z)`. -/
theorem exists_ckPowerMonogenic_step {Ω : Set (EuclideanPoint (n + 1))} (hΩo : IsOpen Ω)
    (hΩ : Ω ≠ univ) {𝓕 : Set (EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n)}
    (h𝓕 : 𝓕 ⊆ ckPowerMonogenicFamily Ω)
    (hconv : IsFamilyConvex Ω ((fun f x => CliffordSelf.ofCl (f x)) '' 𝓕))
    {L : Set (EuclideanPoint (n + 1))} (hL : IsCompact L) (hLΩ : L ⊆ Ω)
    {d : EuclideanPoint (n + 1)} (hd : d ∈ Ω) {ε : ℝ} (hε : 0 < ε)
    (A : EuclideanPoint (n + 1) → ℝ) :
    ∃ z ∈ euclideanBall d (euclideanBoundaryDist Ω d),
      z ∉ familyConvexHull Ω ((fun f x => CliffordSelf.ofCl (f x)) '' 𝓕) L ∧
      ∃ h, IsCKMonogenicOn Ω h ∧
        (∀ p ∈ familyConvexHull Ω ((fun f x => CliffordSelf.ofCl (f x)) '' 𝓕) L,
          ‖CliffordSelf.ofCl (h p)‖ ≤ ε) ∧ A z ≤ ‖CliffordSelf.ofCl (h z)‖ := by
  set K := familyConvexHull Ω ((fun f x => CliffordSelf.ofCl (f x)) '' 𝓕) L
  have hK : IsCompact K := hconv L hLΩ hL
  have hKΩ : K ⊆ Ω := fun p hp => hp.1
  obtain ⟨z, hzB, hzK⟩ := not_subset.1
    (not_euclideanBall_euclideanBoundaryDist_subset_of_isCompact hΩo hΩ hd hK hKΩ)
  have hzΩ : z ∈ Ω := euclideanBall_euclideanBoundaryDist_subset hΩo hd hzB
  refine ⟨z, hzB, hzK, ?_⟩
  have hz' : ¬ ∀ φ ∈ (fun f x => CliffordSelf.ofCl (f x)) '' 𝓕,
      (‖φ z‖₊ : ℝ≥0∞) ≤ ⨆ q ∈ L, (‖φ q‖₊ : ℝ≥0∞) := fun h => hzK ⟨hzΩ, h⟩
  push Not at hz'
  obtain ⟨_, ⟨g, hg, rfl⟩, hgz⟩ := hz'
  obtain ⟨hgm, hI⟩ := h𝓕 hg
  set S := ⨆ q ∈ L, (‖CliffordSelf.ofCl (g q)‖₊ : ℝ≥0∞)
  have hSlt : S ≠ ⊤ := (hgz.trans_le le_top).ne
  set κ : ℝ := (2 : ℝ) ^ (-(n : ℝ) / 2)
  have hκ : 0 < κ := by positivity
  set s := κ * S.toReal
  set a := ckUnitNorm (g z)
  have hs0 : 0 ≤ s := mul_nonneg hκ.le ENNReal.toReal_nonneg
  have hsa : s < a := by
    have := (ENNReal.toReal_lt_toReal hSlt ENNReal.coe_ne_top).2 hgz
    simp only [ENNReal.coe_toReal, coe_nnNorm] at this
    exact mul_lt_mul_of_pos_left this hκ
  have hbound : ∀ p ∈ K, ckUnitNorm (g p) ≤ s := fun p hp => by
    have h1 := hp.2 _ ⟨g, hg, rfl⟩
    have h2 := ENNReal.toReal_mono hSlt h1
    simp only [ENNReal.coe_toReal, coe_nnNorm] at h2
    exact mul_le_mul_of_nonneg_left h2 hκ.le
  set c := 2 / (a + s)
  have hapos : 0 < a + s := by linarith
  have hc0 : 0 < c := div_pos two_pos hapos
  have hcs : c * s < 1 := by
    rw [div_mul_eq_mul_div, div_lt_one hapos]; linarith
  have hca : 1 < c * a := by
    rw [div_mul_eq_mul_div, one_lt_div hapos]; linarith
  set B := (2 : ℝ) ^ ((n : ℝ) / 2)
  have hB : 0 < B := by positivity
  have hlim0 : Tendsto (fun N : ℕ => B * (c * s) ^ N) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hcs).const_mul B
  have hlimT : Tendsto (fun N : ℕ => B * (c * a) ^ N) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hca).const_mul_atTop hB
  obtain ⟨N, hN⟩ := (((tendsto_order.1 hlim0).2 ε hε).and
    (hlimT.eventually_ge_atTop (A z))).exists_forall_of_atTop
  obtain ⟨α, ⟨hαm, hαn⟩, hαN⟩ := hI.exists_gt N
  obtain ⟨hN1, hN2⟩ := hN α hαN.le
  have hnorm : ∀ p ∈ Ω, ‖CliffordSelf.ofCl (c ^ α • (g ^ α) p)‖ =
      B * (c * ckUnitNorm (g p)) ^ α := fun p hp => by
    rw [norm_ofCl_eq_ckUnitNorm, ckUnitNorm_smul, hαn p hp, abs_of_pos (pow_pos hc0 α), mul_pow]
  refine ⟨fun p => c ^ α • (g ^ α) p, hαm.const_smul hΩo _, fun p hp => ?_, ?_⟩
  · rw [hnorm p (hKΩ hp)]
    refine le_trans ?_ hN1.le
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hc0.le (ckUnitNorm_nonneg _))
      (mul_le_mul_of_nonneg_left (hbound p hp) hc0.le) _) hB.le
  · rw [hnorm z hzΩ]; exact hN2

/-! ## Theorem 4.4 -/

/-- **[DBP, Theorem 4.4], p. 57**, for any family `𝓕` of the final Remark (p. 59): if the open
`Ω ≠ ℝ^{n+1}` is `𝓕`-convex, some monogenic `F` in `Ω` is, for each `x ∈ Ω` with rational
coordinates, unbounded on a sequence of `B̊(x, d(x, ∂Ω))`. -/
theorem exists_isCKMonogenicOn_unbounded (hn : 1 ≤ n) {Ω : Set (EuclideanPoint (n + 1))}
    (hΩo : IsOpen Ω) (hΩ : Ω ≠ univ)
    {𝓕 : Set (EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n)}
    (h𝓕 : 𝓕 ⊆ ckPowerMonogenicFamily Ω)
    (hconv : IsFamilyConvex Ω ((fun f x => CliffordSelf.ofCl (f x)) '' 𝓕)) :
    ∃ F, IsCKMonogenicOn Ω F ∧ ∀ x ∈ Ω, x ∈ ratPoints (n + 1) →
      ∃ u : ℕ → EuclideanPoint (n + 1), (∀ ν, u ν ∈ euclideanBall x (euclideanBoundaryDist Ω x)) ∧
        ¬ BddAbove (range fun ν => ‖CliffordSelf.ofCl (F (u ν))‖) := by
  rcases Ω.eq_empty_or_nonempty with hemp | hne
  · exact ⟨fun _ => 0, isCKMonogenicOn_const Ω 0, fun x hx => by simp [hemp] at hx⟩
  set HL := familyConvexHull Ω ((fun f x => CliffordSelf.ofCl (f x)) '' 𝓕)
  -- the rational points of `Ω`
  set D := Ω ∩ ratPoints (n + 1)
  have hDc : D.Countable := (countable_ratPoints _).mono inter_subset_right
  have hDne : D.Nonempty := by
    obtain ⟨x, hx, hq⟩ := exists_mem_ratPoints hΩo hne; exact ⟨x, hx, hq⟩
  obtain ⟨u, hu⟩ := hDc.exists_eq_range hDne
  have huD : ∀ i, u i ∈ D := fun i => hu ▸ mem_range_self i
  set pt : ℕ → EuclideanPoint (n + 1) := fun j => u (Nat.unpair j).1
  have hptΩ : ∀ j, pt j ∈ Ω := fun j => (huD _).1
  -- a compact exhaustion of `Ω`
  obtain ⟨E, hEc, hEΩ, hEmono, hEsup⟩ :
      ∃ E : ℕ → Set (EuclideanPoint (n + 1)),
      (∀ j, IsCompact (E j)) ∧ (∀ j, E j ⊆ Ω) ∧ Monotone E ∧
        ∀ C ⊆ Ω, IsCompact C → ∃ j, C ⊆ E j := by
    have : LocallyCompactSpace Ω := hΩo.locallyCompactSpace
    let K₀ := CompactExhaustion.choice Ω
    refine ⟨fun j => Subtype.val '' K₀ j, fun j => (K₀.isCompact j).image continuous_subtype_val,
      fun j => by rintro _ ⟨x, _, rfl⟩; exact x.2, fun i j hij => image_mono (K₀.subset hij),
      fun C hCΩ hC => ?_⟩
    have hC' : IsCompact (Subtype.val ⁻¹' C : Set Ω) := by
      rw [Subtype.isCompact_iff, image_preimage_eq_of_subset (by rwa [Subtype.range_coe])]
      exact hC
    obtain ⟨j, hj⟩ := K₀.exists_superset_of_isCompact hC'
    exact ⟨j, fun p hp => ⟨⟨p, hCΩ hp⟩, hj hp, rfl⟩⟩
  -- the step, as a function
  have step : ∀ (L : Set (EuclideanPoint (n + 1))) (A : EuclideanPoint (n + 1) → ℝ)
      (d : EuclideanPoint (n + 1)) (ε : ℝ),
      ∃ zh : EuclideanPoint (n + 1) × (EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n),
        IsCompact L → L ⊆ Ω → d ∈ Ω → 0 < ε →
          zh.1 ∈ euclideanBall d (euclideanBoundaryDist Ω d) ∧ zh.1 ∉ HL L ∧
            IsCKMonogenicOn Ω zh.2 ∧ (∀ p ∈ HL L, ‖CliffordSelf.ofCl (zh.2 p)‖ ≤ ε) ∧
            A zh.1 ≤ ‖CliffordSelf.ofCl (zh.2 zh.1)‖ := by
    intro L A d ε
    by_cases h : IsCompact L ∧ L ⊆ Ω ∧ d ∈ Ω ∧ 0 < ε
    · obtain ⟨z, hzB, hzK, g, hg, hgK, hgz⟩ :=
        exists_ckPowerMonogenic_step hΩo hΩ h𝓕 hconv h.1 h.2.1 h.2.2.1 h.2.2.2 A
      exact ⟨(z, g), fun _ _ _ _ => ⟨hzB, hzK, hg, hgK, hgz⟩⟩
    · exact ⟨(0, 0), fun h1 h2 h3 h4 => absurd ⟨h1, h2, h3, h4⟩ h⟩
  choose Φ hΦ using step
  set ε : ℕ → ℝ := fun j => (1 / 2 : ℝ) ^ j
  have hεpos : ∀ j, 0 < ε j := fun j => by positivity
  set Ac : ℕ → (EuclideanPoint (n + 1) → ℝ) → EuclideanPoint (n + 1) → ℝ :=
    fun j S w => (j : ℝ) + 1 + S w
  set nxt : ℕ → Set (EuclideanPoint (n + 1)) × (EuclideanPoint (n + 1) → ℝ) →
      Set (EuclideanPoint (n + 1)) × (EuclideanPoint (n + 1) → ℝ) := fun j s =>
    (E (j + 1) ∪ HL s.1 ∪ {(Φ s.1 (Ac j s.2) (pt j) (ε j)).1},
      fun w => s.2 w + ‖CliffordSelf.ofCl ((Φ s.1 (Ac j s.2) (pt j) (ε j)).2 w)‖)
  obtain ⟨st, hst0, hstS⟩ : ∃ st : ℕ → Set (EuclideanPoint (n + 1)) × (EuclideanPoint (n + 1) → ℝ),
      st 0 = (E 0, fun _ => 0) ∧ ∀ j, st (j + 1) = nxt j (st j) :=
    ⟨fun j => Nat.rec (E 0, fun _ => 0) nxt j, rfl, fun j => rfl⟩
  set z : ℕ → EuclideanPoint (n + 1) := fun j => (Φ (st j).1 (Ac j (st j).2) (pt j) (ε j)).1
  set h : ℕ → EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n :=
    fun j => (Φ (st j).1 (Ac j (st j).2) (pt j) (ε j)).2
  have hst1 : ∀ j, (st (j + 1)).1 = E (j + 1) ∪ HL (st j).1 ∪ {z j} :=
    fun j => by rw [hstS]
  have hst2 : ∀ j w, (st (j + 1)).2 w = (st j).2 w + ‖CliffordSelf.ofCl (h j w)‖ :=
    fun j w => by rw [hstS]
  have hcomp : ∀ j, IsCompact (st j).1 ∧ (st j).1 ⊆ Ω := by
    intro j
    induction j with
    | zero => rw [hst0]; exact ⟨hEc 0, hEΩ 0⟩
    | succ j ih =>
      rw [hst1]
      have hz := (hΦ (st j).1 (Ac j (st j).2) (pt j) (ε j) ih.1 ih.2 (hptΩ j) (hεpos j)).1
      exact ⟨((hEc _).union (hconv _ ih.2 ih.1)).union isCompact_singleton,
        union_subset (union_subset (hEΩ _) fun p hp => hp.1)
          (singleton_subset_iff.2 (euclideanBall_euclideanBoundaryDist_subset hΩo (hptΩ j) hz))⟩
  have hP : ∀ j, z j ∈ euclideanBall (pt j) (euclideanBoundaryDist Ω (pt j)) ∧
      z j ∉ HL (st j).1 ∧ IsCKMonogenicOn Ω (h j) ∧
      (∀ p ∈ HL (st j).1, ‖CliffordSelf.ofCl (h j p)‖ ≤ ε j) ∧
      Ac j (st j).2 (z j) ≤ ‖CliffordSelf.ofCl (h j (z j))‖ :=
    fun j => hΦ _ _ _ _ (hcomp j).1 (hcomp j).2 (hptΩ j) (hεpos j)
  have hEst : ∀ j, E j ⊆ (st j).1 := by
    intro j
    cases j with
    | zero => rw [hst0]
    | succ j => rw [hst1]; exact subset_union_left.trans subset_union_left
  have hstH : ∀ j, (st j).1 ⊆ HL (st j).1 := fun j => subset_familyConvexHull _ (hcomp j).2
  have hmono : Monotone fun j => (st j).1 := monotone_nat_of_le_succ fun j => by
    rw [hst1]
    exact (hstH j).trans (subset_union_right.trans subset_union_left)
  have hzst : ∀ j, z j ∈ (st (j + 1)).1 := fun j => by rw [hst1]; exact Or.inr rfl
  have hS : ∀ j w, (st j).2 w = ∑ i ∈ Finset.range j, ‖CliffordSelf.ofCl (h i w)‖ := by
    intro j w
    induction j with
    | zero => rw [hst0]; simp
    | succ j ih => rw [hst2, ih, Finset.sum_range_succ]
  have hev : ∀ C ⊆ Ω, IsCompact C →
      ∀ᶠ j in atTop, ∀ p ∈ C, ‖CliffordSelf.ofCl (h j p)‖ ≤ ε j := by
    intro C hCΩ hC
    obtain ⟨j0, hj0⟩ := hEsup C hCΩ hC
    filter_upwards [eventually_ge_atTop j0] with j hj p hp
    exact (hP j).2.2.2.1 p (hstH j (hEst j (hEmono hj (hj0 hp))))
  have hεs : Summable ε := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  -- the series
  have hUC : ∀ C ⊆ Ω, IsCompact C → UniformCauchySeqOn
      (fun N p => 𝔈 n (∑ i ∈ Finset.range N, h i p)) atTop C := by
    intro C hCΩ hC
    have hT := tendstoUniformlyOn_tsum_nat_eventually hεs (f := fun i p => 𝔈 n (h i p)) (s := C)
      ((hev C hCΩ hC).mono fun j hj p hp => (norm_coords_le_norm_ofCl _).trans (hj p hp))
    simpa only [map_sum] using hT.uniformCauchySeqOn
  obtain ⟨f, hf, hlim⟩ := exists_isCKMonogenicOn_tendstoLocallyUniformlyOn hn hΩo
    (F := fun N p => ∑ i ∈ Finset.range N, h i p)
    (fun N => isCKMonogenicOn_finset_sum hΩo _ fun i _ => (hP i).2.2.1) hUC
  have hsum : ∀ p ∈ Ω,
      HasSum (fun i => CliffordSelf.ofCl (h i p)) (CliffordSelf.ofCl (f p)) := by
    intro p hp
    have ht := ((ckCoordToSelf n).continuous.tendsto _).comp (hlim.tendsto_at hp)
    have hsm : Summable fun i => CliffordSelf.ofCl (h i p) :=
      Summable.of_norm_bounded_eventually_nat hεs
        ((hev {p} (singleton_subset_iff.2 hp) isCompact_singleton).mono fun j hj => hj p rfl)
    refine hsm.hasSum_iff_tendsto_nat.2 ?_
    rw [← ckCoordToSelf_apply]
    refine ht.congr fun N => ?_
    simp only [Function.comp_apply, map_sum, ckCoordToSelf_apply]
  -- `|f(z_j)|₀ ≥ j`
  have hlow : ∀ j : ℕ, (j : ℝ) ≤ ‖CliffordSelf.ofCl (f (z j))‖ := by
    intro j
    have hzΩ : z j ∈ Ω := euclideanBall_euclideanBoundaryDist_subset hΩo (hptΩ j) (hP j).1
    have hs := (hasSum_nat_add_iff' (j + 1)).2 (hsum (z j) hzΩ)
    have hgeo : HasSum (fun i => ε (i + (j + 1))) ((1 / 2 : ℝ) ^ j) := by
      have := (hasSum_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
        (by norm_num)).mul_left ((1 / 2 : ℝ) ^ (j + 1))
      convert this using 1
      · funext i; simp only [ε]; rw [pow_add, mul_comm]
      · rw [pow_succ, mul_assoc]; norm_num
    have htail := hs.norm_le_of_bounded hgeo fun i =>
      (hP _).2.2.2.1 _ (hstH _ (hmono (by omega : j + 1 ≤ i + (j + 1)) (hzst j)))
    have hhalf : (1 / 2 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hA := (hP j).2.2.2.2
    simp only [Ac, hS] at hA
    rw [Finset.sum_range_succ] at htail
    have hsumle := norm_sum_le (Finset.range j) fun i => CliffordSelf.ofCl (h i (z j))
    set T := ∑ i ∈ Finset.range j, CliffordSelf.ofCl (h i (z j))
    set a := CliffordSelf.ofCl (f (z j))
    set b := CliffordSelf.ofCl (h j (z j))
    have h1 : ‖b‖ ≤ ‖a‖ + ‖a - (T + b)‖ + ‖T‖ :=
      calc ‖b‖ = ‖a - (a - (T + b)) - T‖ := by congr 1; abel
        _ ≤ ‖a - (a - (T + b))‖ + ‖T‖ := norm_sub_le _ _
        _ ≤ ‖a‖ + ‖a - (T + b)‖ + ‖T‖ := by linarith [norm_sub_le a (a - (T + b))]
    linarith
  -- the sequences at the rational points
  refine ⟨f, hf, fun x hx hxq => ?_⟩
  obtain ⟨i, rfl⟩ : x ∈ range u := hu ▸ ⟨hx, hxq⟩
  refine ⟨fun ν => z (Nat.pair i ν), fun ν => ?_, ?_⟩
  · have := (hP (Nat.pair i ν)).1
    simpa only [pt, Nat.unpair_pair] using this
  · rintro ⟨M, hM⟩
    have h1 := hM ⟨⌈M⌉₊ + 1, rfl⟩
    have h2 := hlow (Nat.pair i (⌈M⌉₊ + 1))
    have h3 : ((⌈M⌉₊ + 1 : ℕ) : ℝ) ≤ (Nat.pair i (⌈M⌉₊ + 1) : ℕ) := by
      exact_mod_cast Nat.right_le_pair _ _
    have h4 : M ≤ ⌈M⌉₊ := Nat.le_ceil M
    push_cast at h3
    simp only at h1
    linarith

/-! ## Proposition 4.5 and Theorem 4.6 -/

/-- The conclusion of [DBP, Theorem 4.4]: `F` is unbounded on a sequence of `B̊(x, d(x, ∂Ω))` for
each `x ∈ Ω` with rational coordinates. -/
def IsCKRationallyUnbounded (Ω : Set (EuclideanPoint (n + 1)))
    (F : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n) : Prop :=
  ∀ x ∈ Ω, x ∈ ratPoints (n + 1) →
    ∃ u : ℕ → EuclideanPoint (n + 1), (∀ ν, u ν ∈ euclideanBall x (euclideanBoundaryDist Ω x)) ∧
      ¬ BddAbove (range fun ν => ‖CliffordSelf.ofCl (F (u ν))‖)

/-- A Euclidean ball lies in the sup-norm ball of the same radius. -/
private theorem euclideanBall_subset_ball (c : EuclideanPoint (n + 1)) (r : ℝ) :
    euclideanBall c r ⊆ ball c r := fun x hx => by
  rw [mem_ball, dist_eq_norm]
  exact (norm_le_euclideanNorm _).trans_lt hx

/-- Near a boundary point `η` of the open `Ω`, every neighbourhood holds a ball
`B̊(w, d(w, ∂Ω))` about a rational point `w ∈ Ω`. -/
private theorem exists_ratPoints_euclideanBall_subset {Ω : Set (EuclideanPoint (n + 1))} (hΩo : IsOpen Ω)
    {η : EuclideanPoint (n + 1)} (hη : η ∈ frontier Ω) {r : ℝ} (hr : 0 < r) :
    ∃ w ∈ Ω, w ∈ ratPoints (n + 1) ∧ euclideanNorm (w - η) < r / 2 ∧
      euclideanBall w (euclideanBoundaryDist Ω w) ⊆ euclideanBall η r := by
  obtain ⟨v, hvB, hvΩ⟩ := mem_closure_iff.1 (frontier_subset_closure hη) _
    (isOpen_euclideanBall η (r / 2)) (mem_euclideanBall_self (by positivity))
  obtain ⟨w, ⟨hwΩ, hwB⟩, hwq⟩ := exists_mem_ratPoints (hΩo.inter (isOpen_euclideanBall η (r / 2)))
    ⟨v, hvΩ, hvB⟩
  have hd : euclideanBoundaryDist Ω w ≤ euclideanNorm (w - η) := euclideanBoundaryDist_le w hη
  have hwB' : euclideanNorm (w - η) < r / 2 := hwB
  refine ⟨w, hwΩ, hwq, hwB', fun x hx => ?_⟩
  have hx' : euclideanNorm (x - w) < euclideanBoundaryDist Ω w := hx
  show euclideanNorm (x - η) < r
  linarith [euclideanNorm_sub_le x w η]

/-- **[DBP, Proposition 4.5], p. 58**: with the notations of Theorem 4.4,
`lim sup_{x → η, x ∈ Ω} |F(x)|₀ = +∞` for every `η ∈ ∂Ω`. -/
theorem limsup_norm_ofCl_eq_top_of_unbounded {Ω : Set (EuclideanPoint (n + 1))} (hΩo : IsOpen Ω)
    {F : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} (hF : IsCKRationallyUnbounded Ω F)
    {η : EuclideanPoint (n + 1)} (hη : η ∈ frontier Ω) :
    limsup (fun x => (‖CliffordSelf.ofCl (F x)‖₊ : ℝ≥0∞)) (𝓝[Ω] η) = ⊤ := by
  refine ENNReal.eq_top_of_forall_nnreal_le fun M => le_limsup_of_frequently_le ?_
  rw [Filter.frequently_iff]
  intro U hU
  obtain ⟨V, hVo, hηV, hVU⟩ := mem_nhdsWithin.1 hU
  obtain ⟨r, hr, hrV⟩ := Metric.isOpen_iff.1 hVo η hηV
  obtain ⟨w, hwΩ, hwq, -, hsub⟩ := exists_ratPoints_euclideanBall_subset hΩo hη hr
  obtain ⟨u, huB, hunb⟩ := hF w hwΩ hwq
  obtain ⟨ν, hν⟩ : ∃ ν, (M : ℝ) < ‖CliffordSelf.ofCl (F (u ν))‖ := by
    by_contra hc
    push Not at hc
    exact hunb ⟨M, by rintro _ ⟨ν, rfl⟩; exact hc ν⟩
  refine ⟨u ν, hVU ⟨hrV (euclideanBall_subset_ball η r (hsub (huB ν))),
    euclideanBall_euclideanBoundaryDist_subset hΩo hwΩ (huB ν)⟩, ?_⟩
  rw [ENNReal.coe_le_coe, ← NNReal.coe_le_coe, coe_nnNorm]
  exact hν.le

/-- **[DBP, Theorem 4.6], p. 59**: a monogenic `F` in the open `Ω` with the property of
Theorem 4.4 has `Ω` as a monogenic existence domain: near a point `q ∈ U₁ ∖ Ω` of the closure of
the component of `Ω ∩ U₁` through `U₂`, a ball `B̊(w, d(w, ∂Ω))` about a rational `w` lies in that
component, where an extension of `F` to `U₁` would be bounded. -/
theorem isCKMonogenicExistenceDomain_of_unbounded (hn : 1 ≤ n) {Ω : Set (EuclideanPoint (n + 1))}
    (hΩo : IsOpen Ω) {F : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hFm : IsCKMonogenicOn Ω F) (hF : IsCKRationallyUnbounded Ω F) :
    IsCKMonogenicExistenceDomain Ω F := by
  intro U₁ U₂ hU₁o hU₁c hU₂o hU₂c hsub hne G hG hEq
  obtain ⟨u₀, hu₀⟩ := hU₂c.nonempty
  set W := connectedComponentIn (Ω ∩ U₁) u₀
  have hWo : IsOpen W := (hΩo.inter hU₁o).connectedComponentIn
  have hWsub : W ⊆ Ω ∩ U₁ := connectedComponentIn_subset _ _
  have hGW : EqOn G F W :=
    eqOn_connectedComponentIn_of_isCKMonogenicOn hn hΩo hU₁o hU₂o hsub hFm hG hEq hu₀
  have hU₁Ω : ¬ U₁ ⊆ Ω := fun h' =>
    hne (Subset.antisymm inter_subset_right fun p hp => ⟨h' hp, hp⟩)
  obtain ⟨q, hqU₁, hqfr, hqcl⟩ :=
    exists_mem_frontier_closure_connectedComponentIn hΩo hU₁o hU₁c.isPreconnected (hsub hu₀) hU₁Ω
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hU₁o q hqU₁
  obtain ⟨w, hwB, hwW⟩ := mem_closure_iff.1 hqcl _ (isOpen_euclideanBall q (r / 3))
    (mem_euclideanBall_self (by positivity))
  obtain ⟨d, ⟨hdW, hdB⟩, hdq⟩ := exists_mem_ratPoints (hWo.inter (isOpen_euclideanBall q (r / 3)))
    ⟨w, hwW, hwB⟩
  have hdΩ : d ∈ Ω := (hWsub hdW).1
  set ρ := euclideanBoundaryDist Ω d
  have hdB' : euclideanNorm (d - q) < r / 3 := hdB
  have hρ : ρ ≤ euclideanNorm (d - q) := euclideanBoundaryDist_le d hqfr
  have hclU : euclideanClosedBall d ρ ⊆ U₁ := fun p hp => by
    have h1 : euclideanNorm (p - d) ≤ ρ := hp
    refine hrU (euclideanBall_subset_ball q r ?_)
    show euclideanNorm (p - q) < r
    linarith [euclideanNorm_sub_le p d q]
  have hBW : euclideanBall d ρ ⊆ W := by
    by_cases hρ0 : 0 < ρ
    · have h := (convex_euclideanBall d ρ).isPreconnected.subset_connectedComponentIn
        (F := Ω ∩ U₁) (mem_euclideanBall_self hρ0) fun p hp =>
          ⟨euclideanBall_euclideanBoundaryDist_subset hΩo hdΩ hp,
            hclU (euclideanBall_subset_euclideanClosedBall _ _ hp)⟩
      rwa [← connectedComponentIn_eq hdW] at h
    · intro p hp
      exact absurd ((euclideanNorm_nonneg _).trans_lt hp) (not_lt.2 (not_lt.1 hρ0))
  obtain ⟨M, hM⟩ := (isCompact_euclideanClosedBall d ρ).exists_bound_of_continuousOn
    (hG.continuousOn_ofCl.mono hclU)
  obtain ⟨u, huB, hunb⟩ := hF d hdΩ hdq
  refine hunb ⟨M, ?_⟩
  rintro _ ⟨ν, rfl⟩
  have h1 := hM (u ν) (euclideanBall_subset_euclideanClosedBall _ _ (huB ν))
  rwa [hGW (hBW (huB ν))] at h1

/-- **[DBP, final Remark of §4], p. 59**: convexity with respect to a family `𝓕` of monogenic
functions with infinitely many monogenic powers `f^α`, `|f^α| = |f|^α`, makes `Ω` a monogenic
existence domain. -/
theorem exists_isCKMonogenicExistenceDomain_of_isFamilyConvex (hn : 1 ≤ n)
    {Ω : Set (EuclideanPoint (n + 1))} (hΩo : IsOpen Ω)
    {𝓕 : Set (EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n)}
    (h𝓕 : 𝓕 ⊆ ckPowerMonogenicFamily Ω)
    (hconv : IsFamilyConvex Ω ((fun f x => CliffordSelf.ofCl (f x)) '' 𝓕)) :
    ∃ f, IsCKMonogenicOn Ω f ∧ IsCKMonogenicExistenceDomain Ω f := by
  by_cases hΩ : Ω = univ
  · subst hΩ
    exact ⟨fun _ => 0, isCKMonogenicOn_const _ 0,
      fun U₁ U₂ _ _ _ _ _ hne => absurd (univ_inter U₁) hne⟩
  obtain ⟨F, hFm, hF⟩ := exists_isCKMonogenicOn_unbounded hn hΩo hΩ h𝓕 hconv
  exact ⟨F, hFm, isCKMonogenicExistenceDomain_of_unbounded hn hΩo hFm hF⟩

/-- **[DBP, Theorem 4.6], p. 59**: a `₂M(Ω)`-convex domain is a monogenic existence domain. -/
theorem exists_isCKMonogenicExistenceDomain (hn : 1 ≤ n) {Ω : Set (EuclideanPoint (n + 1))}
    (hΩo : IsOpen Ω) (h : IsCKSquareMonogenicConvex Ω) :
    ∃ f, IsCKMonogenicOn Ω f ∧ IsCKMonogenicExistenceDomain Ω f :=
  exists_isCKMonogenicExistenceDomain_of_isFamilyConvex hn hΩo (ckSquareMonogenicFamily_subset Ω) h

end CliffordAnalysis
