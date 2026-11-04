/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.CKSmooth.NormalNeighbourhood
public import CliffordAnalysis.Polynomial.CliffordModuleDuals

/-!
# The CK extension on the pyramid, and the maximal `x₀`-normal neighbourhood

[BDS82, 14.2, pp. 108–110; 14.4, p. 110]. `CKSmooth/AnalyticCKExtension.lean` extends a convergent
multiple power series `f(x) = ∑_α (x − c)^α a_α` to `f*(x₀, x) = ∑_α V_α(x₀, x − c) a_α` on a
sup-norm cube; this module does it on the source's own domain, and builds the maximal
`x₀`-normal neighbourhood of 14.4.

**14.2 on the pyramid.** With the norm `|a|₀ = 2^{m/2} (∑_A a_A²)^{1/2}` of [BDS82, 1.11, p. 9]
(`cliffordNormZero`), the variable `z_l = x_l − x₀ e_l` is a paravector, so

`|z_l|₀ = 2^{m/2} (x₀² + x_l²)^{1/2}`   (`cliffordNormZero_ckRealize_ckFueterVariable`),

and `|·|₀` is submultiplicative; hence `|V_α(x₀, x) a|₀ ≤ ∏ᵢ |zᵢ|₀^{αᵢ} |a|₀`
(`cliffordNormZero_ckRealize_ckFueterMonomial_mul_le`), the source's estimate on p. 109. On the
pyramid `C_{m+1}(c, 2^{−m/2} ρ')`, `x₀² + (xᵢ − cᵢ)² < 2^{−m} ρ'ᵢ²`, this is at most
`ρ'^α |a|₀`. So if the series converges as a multiple power series in `C_m(c, ρ)`, that is
`∑_α |a_α|₀ ρ'^α < ∞` for `0 < ρ'ᵢ < ρᵢ`, then `f*` converges locally uniformly and is monogenic
on `C_{m+1}(c, 2^{−m/2} ρ)` (`smoothCKMonogenicOnNhd_ckAnalyticSeries_ckPyramid`, Weierstrass'
theorem), is `f` on `x₀ = 0`, and is the only monogenic function there with these values, the
pyramid being an `x₀`-normal neighbourhood of its basis (`eqOn_ckAnalyticSeries_ckPyramid`).

**14.4, the maximal neighbourhood.** For `f` on `Ω ⊆ ℝᵐ`, `ckMaxNormalNhd f Ω` is the union of all
`x₀`-normal neighbourhoods of `Ω` carrying a monogenic extension of `f`. The intersection of two
`x₀`-normal neighbourhoods is `x₀`-normal (`IsX0NormalNhd.inter`), so two such extensions agree
where both are defined (`IsX0NormalNhd.eqOn_inter`); for `f` analytic on an open `Ω` the union is
therefore an `x₀`-normal neighbourhood (`isX0NormalNhd_ckMaxNormalNhd`) carrying one monogenic
extension of `f`, unique, and containing every `x₀`-normal neighbourhood with an extension, on
which that extension is the restriction (`exists_ckMaxNormalNhd_extension`, the proposition;
`isGreatest_ckMaxNormalNhd`). As in the source's proof, it contains the pyramid
`C_{m+1}(y, 2^{−m/2} ρ)` of each Taylor series of `f` converging in `C_m(y, ρ)`, with basis in
`Ω`, and the extension is that series' `f*` there (`ckPyramid_subset_ckMaxNormalNhd`).

The analyticity of `f` is read as in `HasMultiPowerSeriesAt`, a multiple power series on a
sup-norm ball about each point; only the existence of one `x₀`-normal neighbourhood with an
extension (`exists_isX0NormalNhd_smoothCKMonogenicOnNhd_eq`) is used.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Set

namespace CliffordAnalysis

open ClassicalAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv n

/-! ## The bound `|z_l|₀ = 2^{m/2} (x₀² + x_l²)^{1/2}` -/

/-- **`|z_l|₀ = 2^{m/2} (x₀² + x_l²)^{1/2}`** [BDS82, 14.2, p. 109], `z_l = x_l − x₀ e_l` a
paravector [BDS82, 1.11, p. 9]. -/
theorem cliffordNormZero_ckRealize_ckFueterVariable (i : Fin n) (p : ℝ × EuclideanPoint n) :
    cliffordNormZero n (ckRealize n (ckFueterVariable i) p) =
      Real.sqrt (2 ^ n * (p.1 ^ 2 + p.2 i ^ 2)) := by
  have h : ckRealize n (ckFueterVariable i) p =
      cliffordParavector n (p.2 i) ((-p.1) • standardBasisVector i) := by
    rw [ckRealize_ckFueterVariable, cliffordParavector, map_smul, Algebra.algebraMap_eq_smul_one,
      neg_smul, sub_eq_add_neg]
  have hs : ∑ j, ((-p.1) • standardBasisVector i) j ^ 2 = p.1 ^ 2 := by
    simp [standardBasisVector, Pi.single_apply]
  rw [h, cliffordNormZero, cliffordInnerZero_cliffordParavector, hs, add_comm (p.2 i ^ 2)]

/-- A product of Fueter variables: `|z_{l₁} ⋯ z_{lₖ} v|₀ ≤ |z_{l₁}|₀ ⋯ |z_{lₖ}|₀ |v|₀`. -/
theorem cliffordNormZero_ckRealize_ckFueterWordProduct_mul_le (l : List (Fin n))
    (p : ℝ × EuclideanPoint n) (v : EuclideanCliffordAlgebra n) :
    cliffordNormZero n (ckRealize n (ckFueterWordProduct l) p * v) ≤
      (l.map fun i => Real.sqrt (2 ^ n * (p.1 ^ 2 + p.2 i ^ 2))).prod * cliffordNormZero n v := by
  induction l generalizing v with
  | nil => simp [ckFueterWordProduct]
  | cons i l ih =>
    have h : ckRealize n (ckFueterWordProduct (i :: l)) p =
        ckRealize n (ckFueterVariable i) p * ckRealize n (ckFueterWordProduct l) p := by
      simp [ckFueterWordProduct, map_mul]
    rw [h, mul_assoc, List.map_cons, List.prod_cons, mul_assoc]
    refine (cliffordNormZero_mul_le _ _).trans ?_
    rw [cliffordNormZero_ckRealize_ckFueterVariable]
    exact mul_le_mul_of_nonneg_left (ih v) (Real.sqrt_nonneg _)

/-- A sum of word products, all permutations of one word `l₀`: at most
`#L |z_{l₀}|₀ |v|₀`, `|z_{l₀}|₀` the product over the letters of `l₀`. -/
theorem cliffordNormZero_ckRealize_sum_ckFueterWordProduct_mul_le (L : List (List (Fin n)))
    (l₀ : List (Fin n)) (hL : ∀ l ∈ L, l.Perm l₀) (p : ℝ × EuclideanPoint n)
    (v : EuclideanCliffordAlgebra n) :
    cliffordNormZero n (ckRealize n (L.map ckFueterWordProduct).sum p * v) ≤
      L.length * ((l₀.map fun i => Real.sqrt (2 ^ n * (p.1 ^ 2 + p.2 i ^ 2))).prod *
        cliffordNormZero n v) := by
  induction L with
  | nil => simp [cliffordNormZero, cliffordInnerZero]
  | cons l L ih =>
    rw [List.map_cons, List.sum_cons, map_add, Pi.add_apply, add_mul, List.length_cons]
    refine (cliffordNormZero_add_le _ _).trans ?_
    have h1 := cliffordNormZero_ckRealize_ckFueterWordProduct_mul_le l p v
    rw [((hL l List.mem_cons_self).map _).prod_eq] at h1
    have h2 := ih fun l' hl' => hL l' (List.mem_cons_of_mem _ hl')
    push_cast
    linarith

/-- **The Fueter polynomials are bounded** [BDS82, 14.2, p. 109]:
`|V_α(x₀, x) v|₀ ≤ ∏ᵢ |zᵢ|₀^{αᵢ} |v|₀`, `|zᵢ|₀ = 2^{m/2} (x₀² + xᵢ²)^{1/2}`. -/
theorem cliffordNormZero_ckRealize_ckFueterMonomial_mul_le (α : Fin n →₀ ℕ)
    (p : ℝ × EuclideanPoint n) (v : EuclideanCliffordAlgebra n) :
    cliffordNormZero n (ckRealize n (ckFueterMonomial 1 α) p * v) ≤
      (α.prod fun i e => Real.sqrt (2 ^ n * (p.1 ^ 2 + p.2 i ^ 2)) ^ e) *
        cliffordNormZero n v := by
  rw [← ckFueterPolynomial_eq_ckFueterMonomial, ckFueterPolynomial,
    ckFueterSymmetrized_eq_inv_smul_sum, ckFueterSymmetrizedSum, map_smul, Pi.smul_apply,
    smul_mul_assoc, cliffordNormZero_smul, abs_inv, Nat.abs_cast,
    ← prod_map_ckFueterExponentWord]
  set l := ckFueterExponentWord α
  have h := cliffordNormZero_ckRealize_sum_ckFueterWordProduct_mul_le l.permutations l
    (fun l' hl' => List.mem_permutations.1 hl') p v
  rw [List.length_permutations] at h
  have hf : (0 : ℝ) < l.length.factorial := by exact_mod_cast Nat.factorial_pos _
  calc (l.length.factorial : ℝ)⁻¹ *
        cliffordNormZero n (ckRealize n (l.permutations.map ckFueterWordProduct).sum p * v)
      ≤ (l.length.factorial : ℝ)⁻¹ * (l.length.factorial *
          ((l.map fun i => Real.sqrt (2 ^ n * (p.1 ^ 2 + p.2 i ^ 2))).prod *
            cliffordNormZero n v)) :=
        mul_le_mul_of_nonneg_left h (inv_nonneg.2 hf.le)
    _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ hf.ne', one_mul]

/-- The coordinates are bounded by `|·|₀`: `|v_A| ≤ 2^{−m/2} |v|₀ ≤ |v|₀`. -/
theorem norm_euclideanCliffordCoordinateEquiv_le_cliffordNormZero
    (v : EuclideanCliffordAlgebra n) : ‖𝔈 v‖ ≤ cliffordNormZero n v := by
  refine (pi_norm_le_iff_of_nonneg (cliffordNormZero_nonneg v)).2 fun s => ?_
  have h1 : ‖𝔈 v s‖ ≤ ‖cliffordCoeffVector v‖ := by
    have := PiLp.norm_apply_le (cliffordCoeffVector v) s
    simpa [cliffordCoeffVector, euclideanCliffordCoordinateEquiv] using this
  have h2 : (1 : ℝ) ≤ Real.sqrt (2 ^ n) := by
    rw [Real.one_le_sqrt]
    exact one_le_pow₀ one_le_two
  rw [cliffordNormZero_eq]
  nlinarith [norm_nonneg (cliffordCoeffVector v)]

/-- The term `V_α(x₀, x − c) a` is at most `∏ᵢ (2^m (x₀² + (xᵢ − cᵢ)²))^{αᵢ/2} |a|₀` in
coordinates. -/
theorem norm_ckAnalyticTerm_le_cliffordNormZero (c : EuclideanPoint n)
    (a : EuclideanCliffordAlgebra n) (α : Fin n →₀ ℕ) (p : ℝ × EuclideanPoint n) :
    ‖𝔈 (ckAnalyticTerm c a α p)‖ ≤
      (α.prod fun i e => Real.sqrt (2 ^ n * (p.1 ^ 2 + (p.2 i - c i) ^ 2)) ^ e) *
        cliffordNormZero n a :=
  (norm_euclideanCliffordCoordinateEquiv_le_cliffordNormZero _).trans
    (cliffordNormZero_ckRealize_ckFueterMonomial_mul_le α (p.1, p.2 - c) a)

/-! ## 14.2 on the pyramid -/

/-- The pyramid `C_{m+1}(c, 2^{−m/2} r)` in terms of `|zᵢ|₀`: `(x₀, x)` lies in it iff
`2^{m/2} (x₀² + (xᵢ − cᵢ)²)^{1/2} < rᵢ` for every `i`. -/
theorem mem_ckPyramid_div_sqrt_iff {c : EuclideanPoint n} {r : Fin n → ℝ} (hr : ∀ i, 0 ≤ r i)
    (p : ℝ × EuclideanPoint n) :
    p ∈ ckPyramid c (fun i => r i / Real.sqrt (2 ^ n)) ↔
      ∀ i, Real.sqrt (2 ^ n * (p.1 ^ 2 + (p.2 i - c i) ^ 2)) < r i := by
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  refine forall_congr' fun i => ?_
  rw [div_pow, Real.sq_sqrt h2.le, lt_div_iff₀ h2, Real.sqrt_lt (by positivity) (hr i), mul_comm]

/-- **14.2 on the pyramid** [BDS82, 14.2, pp. 108–110], `n ≥ 1`: if `∑_α (x − c)^α a_α` converges
as a multiple power series in `C_m(c, ρ)`, that is `∑_α |a_α|₀ ρ'^α < ∞` whenever `0 < ρ'ᵢ < ρᵢ`,
then `f* = ∑_α V_α(x₀, x − c) a_α` converges and is monogenic on the pyramid
`C_{m+1}(c, 2^{−m/2} ρ)`, `x₀² + (xᵢ − cᵢ)² < 2^{−m} ρᵢ²`; it is `∑_α (x − c)^α a_α` on `x₀ = 0`
(`ckAnalyticSeries_zero_fst`). -/
theorem smoothCKMonogenicOnNhd_ckAnalyticSeries_ckPyramid (hn : n ≠ 0) (c : EuclideanPoint n)
    {ρ : Fin n → ℝ} (hρ : ∀ i, 0 ≤ ρ i) {a : (Fin n →₀ ℕ) → EuclideanCliffordAlgebra n}
    (ha : ∀ r : Fin n → ℝ, (∀ i, 0 < r i ∧ r i < ρ i) →
      Summable fun α => cliffordNormZero n (a α) * α.prod fun i e => r i ^ e) :
    SmoothCKMonogenicOnNhd (ckAnalyticSeries c a)
      (ckPyramid c fun i => ρ i / Real.sqrt (2 ^ n)) := by
  set P : (Fin n → ℝ) → Set (ℝ × EuclideanPoint n) :=
    fun r => ckPyramid c fun i => r i / Real.sqrt (2 ^ n)
  set Rs := {r : Fin n → ℝ | ∀ i, 0 < r i ∧ r i < ρ i}
  have hΩ : P ρ = ⋃ r ∈ Rs, P r := by
    ext p
    simp only [mem_iUnion, exists_prop, P]
    constructor
    · intro hp
      have h := (mem_ckPyramid_div_sqrt_iff hρ p).1 hp
      have h0 : ∀ i, 0 ≤ Real.sqrt (2 ^ n * (p.1 ^ 2 + (p.2 i - c i) ^ 2)) :=
        fun i => Real.sqrt_nonneg _
      refine ⟨fun i => (Real.sqrt (2 ^ n * (p.1 ^ 2 + (p.2 i - c i) ^ 2)) + ρ i) / 2,
        fun i => ⟨?_, ?_⟩, ?_⟩
      · linarith [h0 i, h i]
      · linarith [h i]
      · refine (mem_ckPyramid_div_sqrt_iff (fun i => by linarith [h0 i, h i]) p).2 fun i => ?_
        linarith [h i]
    · rintro ⟨r, hr, hp⟩
      exact (mem_ckPyramid_div_sqrt_iff hρ p).2 fun i =>
        ((mem_ckPyramid_div_sqrt_iff (fun j => (hr j).1.le) p).1 hp i).trans (hr i).2
  refine (smoothCKMonogenicOnNhd_of_tendstoLocallyUniformlyOn (Nat.one_le_iff_ne_zero.mpr hn)
    (isOpen_ckPyramid _ _) (l := atTop)
    (F := fun s p => ∑ α ∈ s, ckAnalyticTerm c (a α) α p)
    (Eventually.of_forall fun s => smoothCKMonogenicOnNhd_finset_sum _ (isOpen_ckPyramid _ _)
      fun α _ p _ => smoothCKMonogenicAt_ckAnalyticTerm c (a α) α p) ?_)
  change TendstoLocallyUniformlyOn _ _ _ (P ρ)
  rw [hΩ]
  refine tendstoLocallyUniformlyOn_biUnion (fun r _ => isOpen_ckPyramid _ _) fun r hr => ?_
  have hT := tendstoUniformlyOn_tsum (ha r hr)
    (f := fun α p => 𝔈 (ckAnalyticTerm c (a α) α p)) (s := P r) fun α p hp => by
      refine (norm_ckAnalyticTerm_le_cliffordNormZero c (a α) α p).trans
        (le_of_le_of_eq (mul_le_mul_of_nonneg_right ?_ (cliffordNormZero_nonneg _))
          (mul_comm _ _))
      exact finsupp_prod_pow_le_prod_pow α (fun i => Real.sqrt_nonneg _) fun i =>
        ((mem_ckPyramid_div_sqrt_iff (fun j => (hr j).1.le) p).1 hp i).le
  refine hT.tendstoLocallyUniformlyOn.congr_right ?_ |>.congr ?_
  · intro p _
    simp [ckCoordinates, ckAnalyticSeries]
  · intro s p _
    simp [ckCoordinates, map_sum]

/-- **The CK extension is unique on the pyramid** [BDS82, 14.2, p. 108; 14.4, p. 110], `n ≥ 1`:
a monogenic function on `C_{m+1}(c, 2^{−m/2} ρ)` that is `∑_α (x − c)^α a_α` on the basis
`C_m(c, 2^{−m/2} ρ)` is `∑_α V_α(x₀, x − c) a_α`; the pyramid is an `x₀`-normal neighbourhood of
its basis. -/
theorem eqOn_ckAnalyticSeries_ckPyramid (hn : n ≠ 0) (c : EuclideanPoint n)
    {ρ : Fin n → ℝ} (hρ : ∀ i, 0 ≤ ρ i) {a : (Fin n →₀ ℕ) → EuclideanCliffordAlgebra n}
    (ha : ∀ r : Fin n → ℝ, (∀ i, 0 < r i ∧ r i < ρ i) →
      Summable fun α => cliffordNormZero n (a α) * α.prod fun i e => r i ^ e)
    {G : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hG : SmoothCKMonogenicOnNhd G (ckPyramid c fun i => ρ i / Real.sqrt (2 ^ n)))
    (h0 : ∀ x ∈ ckBox c (fun i => ρ i / Real.sqrt (2 ^ n)),
      G (0, x) = (𝔈).symm (∑' α, (α.prod fun i e => (x - c) i ^ e) • 𝔈 (a α))) :
    EqOn (ckAnalyticSeries c a) G (ckPyramid c fun i => ρ i / Real.sqrt (2 ^ n)) :=
  (isX0NormalNhd_ckPyramid fun i => div_nonneg (hρ i) (Real.sqrt_nonneg _)
    ).eqOn_of_smoothCKMonogenicOnNhd (Nat.one_le_iff_ne_zero.mpr hn)
    (smoothCKMonogenicOnNhd_ckAnalyticSeries_ckPyramid hn c hρ ha) hG
    fun x hx => by rw [ckAnalyticSeries_zero_fst, h0 x hx]

/-! ## The maximal `x₀`-normal neighbourhood (14.4) -/

/-- For `Ω' ⊆ Ω`, the intersection of `x₀`-normal neighbourhoods of `Ω` and of `Ω'` is an
`x₀`-normal neighbourhood of `Ω'`: the slices are intervals. -/
theorem IsX0NormalNhd.inter_of_subset {Ω Ω' : Set (EuclideanPoint n)}
    {U U' : Set (ℝ × EuclideanPoint n)} (hU : IsX0NormalNhd Ω U) (hU' : IsX0NormalNhd Ω' U')
    (hΩ' : Ω' ⊆ Ω) : IsX0NormalNhd Ω' (U ∩ U') := by
  rw [isX0NormalNhd_iff] at hU hU' ⊢
  refine ⟨hU.1.inter hU'.1, fun x hx => ⟨hU.2.1 x (hΩ' hx), hU'.2.1 x hx⟩,
    fun p hp => ⟨(hU'.2.2 p hp.2).1, ?_⟩⟩
  have e : {s : ℝ | (s, p.2) ∈ U ∩ U'} = {s | (s, p.2) ∈ U} ∩ {s | (s, p.2) ∈ U'} := rfl
  rw [e, isPreconnected_iff_ordConnected]
  exact (isPreconnected_iff_ordConnected.1 (hU.2.2 p hp.1).2).inter
    (isPreconnected_iff_ordConnected.1 (hU'.2.2 p hp.2).2)

/-- **The intersection of two `x₀`-normal neighbourhoods is `x₀`-normal** [BDS82, 14.4, p. 110,
proof]. -/
theorem IsX0NormalNhd.inter {Ω : Set (EuclideanPoint n)} {U₁ U₂ : Set (ℝ × EuclideanPoint n)}
    (h₁ : IsX0NormalNhd Ω U₁) (h₂ : IsX0NormalNhd Ω U₂) : IsX0NormalNhd Ω (U₁ ∩ U₂) :=
  h₁.inter_of_subset h₂ subset_rfl

/-- For `Ω' ⊆ Ω`, the union of `x₀`-normal neighbourhoods of `Ω` and of `Ω'` is an `x₀`-normal
neighbourhood of `Ω`: the slices over a point of `Ω` contain `0`. -/
theorem IsX0NormalNhd.union_of_subset {Ω Ω' : Set (EuclideanPoint n)}
    {U U' : Set (ℝ × EuclideanPoint n)} (hU : IsX0NormalNhd Ω U) (hU' : IsX0NormalNhd Ω' U')
    (hΩ' : Ω' ⊆ Ω) : IsX0NormalNhd Ω (U ∪ U') := by
  rw [isX0NormalNhd_iff] at hU hU' ⊢
  obtain ⟨hUo, hU0, hUs⟩ := hU
  obtain ⟨hU'o, hU'0, hU's⟩ := hU'
  refine ⟨hUo.union hU'o, fun x hx => Or.inl (hU0 x hx), fun p hp => ?_⟩
  have hx : p.2 ∈ Ω := hp.elim (fun h => (hUs p h).1) fun h => hΩ' (hU's p h).1
  refine ⟨hx, ?_⟩
  have e : {s : ℝ | (s, p.2) ∈ U ∪ U'} = {s | (s, p.2) ∈ U} ∪ {s | (s, p.2) ∈ U'} := rfl
  rw [e]
  have h1 : IsPreconnected {s : ℝ | (s, p.2) ∈ U} := (hUs (0, p.2) (hU0 _ hx)).2
  rcases eq_empty_or_nonempty {s : ℝ | (s, p.2) ∈ U'} with he | ⟨s, hs⟩
  · rw [he, union_empty]
    exact h1
  · exact IsPreconnected.union 0 (hU0 _ hx) (hU'0 _ (hU's (s, p.2) hs).1) h1
      (hU's (s, p.2) hs).2

/-- **Two extensions agree where both are defined** [BDS82, 14.4, p. 110, proof], `n ≥ 1`:
monogenic extensions of `f` to `x₀`-normal neighbourhoods `U₁`, `U₂` of `Ω` agree on
`U₁ ∩ U₂`. -/
theorem IsX0NormalNhd.eqOn_inter (hn : n ≠ 0) {f : EuclideanPoint n → EuclideanCliffordAlgebra n}
    {Ω : Set (EuclideanPoint n)} {U₁ U₂ : Set (ℝ × EuclideanPoint n)}
    (h₁ : IsX0NormalNhd Ω U₁) (h₂ : IsX0NormalNhd Ω U₂)
    {F₁ F₂ : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hF₁ : SmoothCKMonogenicOnNhd F₁ U₁) (hF₂ : SmoothCKMonogenicOnNhd F₂ U₂)
    (hf₁ : ∀ x ∈ Ω, F₁ (0, x) = f x) (hf₂ : ∀ x ∈ Ω, F₂ (0, x) = f x) :
    EqOn F₁ F₂ (U₁ ∩ U₂) :=
  (h₁.inter h₂).eqOn_of_smoothCKMonogenicOnNhd (Nat.one_le_iff_ne_zero.mpr hn)
    (fun p hp => hF₁ p hp.1) (fun p hp => hF₂ p hp.2) fun x hx => (hf₁ x hx).trans (hf₂ x hx).symm

/-- The `x₀`-normal neighbourhoods of `Ω` carrying a monogenic extension of `f`. -/
def ckNormalExtensionNhds (f : EuclideanPoint n → EuclideanCliffordAlgebra n)
    (Ω : Set (EuclideanPoint n)) : Set (Set (ℝ × EuclideanPoint n)) :=
  {U | IsX0NormalNhd Ω U ∧ ∃ F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n,
    SmoothCKMonogenicOnNhd F U ∧ ∀ x ∈ Ω, F (0, x) = f x}

/-- **The maximal `x₀`-normal neighbourhood** [BDS82, 14.4, p. 110]: the union of all
`x₀`-normal neighbourhoods of `Ω` in which `f` has a monogenic extension. -/
def ckMaxNormalNhd (f : EuclideanPoint n → EuclideanCliffordAlgebra n)
    (Ω : Set (EuclideanPoint n)) : Set (ℝ × EuclideanPoint n) :=
  ⋃₀ ckNormalExtensionNhds f Ω

/-- Every `x₀`-normal neighbourhood carrying an extension lies in the maximal one. -/
theorem subset_ckMaxNormalNhd {f : EuclideanPoint n → EuclideanCliffordAlgebra n}
    {Ω : Set (EuclideanPoint n)} {U : Set (ℝ × EuclideanPoint n)} (hU : IsX0NormalNhd Ω U)
    {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} (hF : SmoothCKMonogenicOnNhd F U)
    (hFf : ∀ x ∈ Ω, F (0, x) = f x) : U ⊆ ckMaxNormalNhd f Ω :=
  subset_sUnion_of_mem ⟨hU, F, hF, hFf⟩

/-- **The maximal neighbourhood is `x₀`-normal** [BDS82, 14.4, p. 110], `n ≥ 1`, for `f` given
near every point of an open `Ω ⊆ ℝⁿ` by a convergent multiple power series. -/
theorem isX0NormalNhd_ckMaxNormalNhd (hn : n ≠ 0)
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (EuclideanPoint n)}
    (hΩ : IsOpen Ω) (hf : ∀ y ∈ Ω, HasMultiPowerSeriesAt f y) :
    IsX0NormalNhd Ω (ckMaxNormalNhd f Ω) := by
  obtain ⟨U, hU, F, hF, hFf⟩ := exists_isX0NormalNhd_smoothCKMonogenicOnNhd_eq hn hΩ hf
  have : Nonempty (ckNormalExtensionNhds f Ω) := ⟨⟨U, hU, F, hF, hFf⟩⟩
  rw [ckMaxNormalNhd, sUnion_eq_iUnion]
  exact IsX0NormalNhd.iUnion fun V => V.2.1

/-- **The extensions gather to one on the maximal neighbourhood** [BDS82, 14.4, p. 110], `n ≥ 1`:
some `F`, monogenic on `ckMaxNormalNhd f Ω`, is `f` on `{0} × Ω`. -/
theorem exists_smoothCKMonogenicOnNhd_ckMaxNormalNhd (hn : n ≠ 0)
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (EuclideanPoint n)}
    (hΩ : IsOpen Ω) (hf : ∀ y ∈ Ω, HasMultiPowerSeriesAt f y) :
    ∃ F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n,
      SmoothCKMonogenicOnNhd F (ckMaxNormalNhd f Ω) ∧ ∀ x ∈ Ω, F (0, x) = f x := by
  classical
  set S := ckNormalExtensionNhds f Ω
  have hG : ∀ U ∈ S, ∃ F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n,
      SmoothCKMonogenicOnNhd F U ∧ ∀ x ∈ Ω, F (0, x) = f x := fun U hU => hU.2
  choose! G hGm hGf using hG
  obtain ⟨U₀, hU₀, F₀, hF₀, hF₀f⟩ := exists_isX0NormalNhd_smoothCKMonogenicOnNhd_eq hn hΩ hf
  have hU₀S : U₀ ∈ S := ⟨hU₀, F₀, hF₀, hF₀f⟩
  set F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n := fun p =>
    if h : ∃ U ∈ S, p ∈ U then G h.choose p else 0
  have hFeq : ∀ U ∈ S, ∀ p ∈ U, F p = G U p := by
    intro U hU p hp
    have h : ∃ U ∈ S, p ∈ U := ⟨U, hU, hp⟩
    simp only [F, h, ↓reduceDIte]
    exact IsX0NormalNhd.eqOn_inter hn h.choose_spec.1.1 hU.1 (hGm _ h.choose_spec.1) (hGm U hU)
      (hGf _ h.choose_spec.1) (hGf U hU) ⟨h.choose_spec.2, hp⟩
  refine ⟨F, fun p hp => ?_, fun x hx => ?_⟩
  · obtain ⟨U, hU, hpU⟩ := mem_sUnion.1 hp
    refine (hGm U hU p hpU).congr_of_eventuallyEq ?_
    filter_upwards [hU.1.1.mem_nhds hpU] with q hq
    exact (hFeq U hU q hq).symm
  · have h0 := hU₀.2.1 x hx
    rw [hFeq U₀ hU₀S _ h0, hGf U₀ hU₀S x hx]

/-- **The maximal `x₀`-normal neighbourhood is the greatest one carrying an extension**
[BDS82, 14.4, p. 110], `n ≥ 1`. -/
theorem isGreatest_ckMaxNormalNhd (hn : n ≠ 0)
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (EuclideanPoint n)}
    (hΩ : IsOpen Ω) (hf : ∀ y ∈ Ω, HasMultiPowerSeriesAt f y) :
    IsGreatest (ckNormalExtensionNhds f Ω) (ckMaxNormalNhd f Ω) :=
  ⟨⟨isX0NormalNhd_ckMaxNormalNhd hn hΩ hf, exists_smoothCKMonogenicOnNhd_ckMaxNormalNhd hn hΩ hf⟩,
    fun _ hU => subset_sUnion_of_mem hU⟩

/-- **Proposition 14.4** [BDS82, 14.4, p. 110], `n ≥ 1`: for `f` given near every point of an open
`Ω ⊆ ℝⁿ` by a convergent multiple power series, `ckMaxNormalNhd f Ω` is an `x₀`-normal
neighbourhood of `Ω` carrying a monogenic `F` with `F(0, x) = f(x)`; `F` is unique there, and
every `x₀`-normal neighbourhood `V` with a monogenic extension `G` of `f` lies in it, with
`G = F` on `V`. -/
theorem exists_ckMaxNormalNhd_extension (hn : n ≠ 0)
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (EuclideanPoint n)}
    (hΩ : IsOpen Ω) (hf : ∀ y ∈ Ω, HasMultiPowerSeriesAt f y) :
    IsX0NormalNhd Ω (ckMaxNormalNhd f Ω) ∧
      ∃ F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n,
        SmoothCKMonogenicOnNhd F (ckMaxNormalNhd f Ω) ∧ (∀ x ∈ Ω, F (0, x) = f x) ∧
        (∀ G : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n,
          SmoothCKMonogenicOnNhd G (ckMaxNormalNhd f Ω) → (∀ x ∈ Ω, G (0, x) = f x) →
            EqOn G F (ckMaxNormalNhd f Ω)) ∧
        ∀ V : Set (ℝ × EuclideanPoint n), IsX0NormalNhd Ω V →
          ∀ G : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n,
            SmoothCKMonogenicOnNhd G V → (∀ x ∈ Ω, G (0, x) = f x) →
              V ⊆ ckMaxNormalNhd f Ω ∧ EqOn G F V := by
  have hM := isX0NormalNhd_ckMaxNormalNhd hn hΩ hf
  obtain ⟨F, hF, hFf⟩ := exists_smoothCKMonogenicOnNhd_ckMaxNormalNhd hn hΩ hf
  refine ⟨hM, F, hF, hFf, fun G hG hGf => ?_, fun V hV G hG hGf => ?_⟩
  · exact hM.eqOn_of_smoothCKMonogenicOnNhd (Nat.one_le_iff_ne_zero.mpr hn) hG hF
      fun x hx => (hGf x hx).trans (hFf x hx).symm
  · have hVM := subset_ckMaxNormalNhd hV hG hGf
    exact ⟨hVM, fun p hp => IsX0NormalNhd.eqOn_inter hn hV hM hG hF hGf hFf ⟨hp, hVM hp⟩⟩

/-- **The pyramids lie in the maximal neighbourhood** [BDS82, 14.4, p. 110, proof], `n ≥ 1`: if
`f` is `∑_α (x − c)^α a_α` on `C_m(c, 2^{−m/2} ρ) ⊆ Ω`, the series converging as a multiple power
series in `C_m(c, ρ)`, then `C_{m+1}(c, 2^{−m/2} ρ) ⊆ ckMaxNormalNhd f Ω`, and there every
monogenic extension of `f` to the maximal neighbourhood is `∑_α V_α(x₀, x − c) a_α`. -/
theorem ckPyramid_subset_ckMaxNormalNhd (hn : n ≠ 0)
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (EuclideanPoint n)}
    (hΩ : IsOpen Ω) (hf : ∀ y ∈ Ω, HasMultiPowerSeriesAt f y) (c : EuclideanPoint n)
    {ρ : Fin n → ℝ} (hρ : ∀ i, 0 ≤ ρ i) {a : (Fin n →₀ ℕ) → EuclideanCliffordAlgebra n}
    (ha : ∀ r : Fin n → ℝ, (∀ i, 0 < r i ∧ r i < ρ i) →
      Summable fun α => cliffordNormZero n (a α) * α.prod fun i e => r i ^ e)
    (hbox : ckBox c (fun i => ρ i / Real.sqrt (2 ^ n)) ⊆ Ω)
    (hfa : ∀ x ∈ ckBox c (fun i => ρ i / Real.sqrt (2 ^ n)),
      f x = (𝔈).symm (∑' α, (α.prod fun i e => (x - c) i ^ e) • 𝔈 (a α))) :
    ckPyramid c (fun i => ρ i / Real.sqrt (2 ^ n)) ⊆ ckMaxNormalNhd f Ω ∧
      ∀ F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n,
        SmoothCKMonogenicOnNhd F (ckMaxNormalNhd f Ω) → (∀ x ∈ Ω, F (0, x) = f x) →
          EqOn F (ckAnalyticSeries c a) (ckPyramid c fun i => ρ i / Real.sqrt (2 ^ n)) := by
  classical
  have hn1 := Nat.one_le_iff_ne_zero.mpr hn
  set P := ckPyramid c fun i => ρ i / Real.sqrt (2 ^ n)
  set M := ckMaxNormalNhd f Ω
  have hPn : IsX0NormalNhd (ckBox c fun i => ρ i / Real.sqrt (2 ^ n)) P :=
    isX0NormalNhd_ckPyramid fun i => div_nonneg (hρ i) (Real.sqrt_nonneg _)
  have hS : SmoothCKMonogenicOnNhd (ckAnalyticSeries c a) P :=
    smoothCKMonogenicOnNhd_ckAnalyticSeries_ckPyramid hn c hρ ha
  have hS0 : ∀ x ∈ ckBox c (fun i => ρ i / Real.sqrt (2 ^ n)),
      ckAnalyticSeries c a (0, x) = f x := fun x hx => by
    rw [ckAnalyticSeries_zero_fst, hfa x hx]
  have hM : IsX0NormalNhd Ω M := isX0NormalNhd_ckMaxNormalNhd hn hΩ hf
  obtain ⟨F, hF, hFf⟩ := exists_smoothCKMonogenicOnNhd_ckMaxNormalNhd hn hΩ hf
  have hagree : EqOn F (ckAnalyticSeries c a) (M ∩ P) :=
    (hM.inter_of_subset hPn hbox).eqOn_of_smoothCKMonogenicOnNhd hn1 (fun p hp => hF p hp.1)
      (fun p hp => hS p hp.2) fun x hx => (hFf x (hbox hx)).trans (hS0 x hx).symm
  set G : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n := fun p =>
    if p ∈ P then ckAnalyticSeries c a p else F p
  have hGM : ∀ p ∈ M, G p = F p := fun p hp => by
    by_cases h : p ∈ P
    · simp only [G, h, ↓reduceIte]
      exact (hagree ⟨hp, h⟩).symm
    · simp only [G, h, ↓reduceIte]
  have hGP : ∀ p ∈ P, G p = ckAnalyticSeries c a p := fun p hp => by simp only [G, hp, ↓reduceIte]
  have hG : SmoothCKMonogenicOnNhd G (M ∪ P) := by
    rintro p (hp | hp)
    · refine (hF p hp).congr_of_eventuallyEq ?_
      filter_upwards [hM.1.mem_nhds hp] with q hq
      exact (hGM q hq).symm
    · refine (hS p hp).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_ckPyramid _ _).mem_nhds hp] with q hq
      exact (hGP q hq).symm
  have hGf : ∀ x ∈ Ω, G (0, x) = f x := fun x hx => (hGM _ (hM.2.1 x hx)).trans (hFf x hx)
  have hPM : P ⊆ M := fun p hp =>
    subset_ckMaxNormalNhd (hM.union_of_subset hPn hbox) hG hGf (Or.inr hp)
  refine ⟨hPM, fun F' hF' hF'f => ?_⟩
  exact hPn.eqOn_of_smoothCKMonogenicOnNhd hn1 (fun p hp => hF' p (hPM hp)) hS
    fun x hx => (hF'f x (hbox hx)).trans (hS0 x hx).symm

end CliffordAnalysis
