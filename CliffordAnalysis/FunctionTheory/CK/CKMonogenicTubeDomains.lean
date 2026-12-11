/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.CK.CKMonogenicComplexLines
public import ClassicalAnalysis.SpecialFunctions.FactorialGapSeries

/-!
# Tube domains over a plane: the examples of [DBP, §4]

[DBP, §4, Examples, p. 59]:

* **(i)** for coordinates `a < b` and an open `ω ⊆ ℂ`, the tube
  `Ω = {x : x_a + i x_b ∈ ω}` (`ckPlaneTube`) is `₂M(Ω)`-convex, hence a monogenic existence
  domain (`isCKSquareMonogenicConvex_ckPlaneTube`). For `c ∉ ω`, `1/(x_a + i x_b − c)` read in
  the line `ℝ + ℝJ`, `J = e_b` if `a = 0` and `J = e_a e_b` otherwise, lies in `₂M(Ω)`
  (`exists_mem_ckSquareMonogenicFamily_inv`); with the `ξ_l` it keeps the hull of a compact `K`
  bounded and away from `∂Ω`, in place of the holomorphic hull of the projection of `K` that the
  paper invokes;
* **(ii)** for `p(x) = ξ₁ + ⋯ + ξ_n = (x₁ + ⋯ + x_n) − x₀(e₁ + ⋯ + e_n)`, a point of the line
  `ℝ + ℝJ`, `J = (e₁ + ⋯ + e_n)/√n`, with modulus `((x₁ + ⋯ + x_n)² + n x₀²)^{1/2}`
  (`ckSumFueterZ_eq`), the series `F = ∑_α p^{α!}` converges normally in
  `Ω = {(x₁ + ⋯ + x_n)² + n x₀² < 1}` (`exists_summable_norm_ofCl_ckSumFueterZ_pow_factorial`),
  is monogenic there (`isCKMonogenicOn_ckFactorialGapSum`), and is unbounded near every point of
  `∂Ω` (`limsup_norm_ofCl_ckFactorialGapSum_eq_top`), the gap series `∑ w^{k!}` being unbounded
  near every point of the unit circle; `Ω` being convex, it is a monogenic existence domain for `F`
  (`isCKMonogenicExistenceDomain_ckFactorialGapSum`,
  `isCKMonogenicExistenceDomain_of_convex_of_limsup`).
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric Complex
open scoped ContDiff ENNReal

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv
local notation "ιₙ" => CliffordAlgebra.ι (euclideanQuadraticForm n)

private theorem ckSquareMonogenicFamily_anti {Ω Ω' : Set (EuclideanPoint (n + 1))} (h : Ω' ⊆ Ω) :
    ckSquareMonogenicFamily Ω ⊆ ckSquareMonogenicFamily Ω' := fun _ hf k =>
  ⟨(hf k).1.mono h, fun x hx => (hf k).2 x (h hx)⟩

/-- `Ω` open and convex, `F` monogenic in `Ω` with `lim sup_{x → η} |F(x)|₀ = +∞` at every
`η ∈ ∂Ω`: then `Ω` is a monogenic existence domain for `F`. Near a point `q ∈ U₁ ∖ Ω` of the
closure of the component `W` of `Ω ∩ U₁` through `U₂`, the convex `Ω ∩ B̊(q, r)` lies in `W`. -/
theorem isCKMonogenicExistenceDomain_of_convex_of_limsup (hn : 1 ≤ n)
    {Ω : Set (EuclideanPoint (n + 1))} (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω)
    {F : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} (hFm : IsCKMonogenicOn Ω F)
    (hF : ∀ η ∈ frontier Ω,
      limsup (fun x => (‖CliffordSelf.ofCl (F x)‖₊ : ℝ≥0∞)) (𝓝[Ω] η) = ⊤) :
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
  have hclU : euclideanClosedBall q (r / 2) ⊆ U₁ := fun p hp => by
    have h1 : euclideanNorm (p - q) ≤ r / 2 := hp
    refine hrU ?_
    rw [mem_ball, dist_eq_norm]
    exact (norm_le_euclideanNorm _).trans_lt (by linarith)
  obtain ⟨w, hwB, hwW⟩ := mem_closure_iff.1 hqcl _ (isOpen_euclideanBall q (r / 2))
    (mem_euclideanBall_self (by positivity))
  have hBW : Ω ∩ euclideanBall q (r / 2) ⊆ W := by
    have h := (hΩc.inter (convex_euclideanBall q (r / 2))).isPreconnected
      |>.subset_connectedComponentIn
      (F := Ω ∩ U₁) ⟨(hWsub hwW).1, hwB⟩ fun p hp =>
        ⟨hp.1, hclU (euclideanBall_subset_euclideanClosedBall _ _ hp.2)⟩
    rwa [← connectedComponentIn_eq hwW] at h
  obtain ⟨M, hM⟩ := (isCompact_euclideanClosedBall q (r / 2)).exists_bound_of_continuousOn
    (hG.continuousOn_ofCl.mono hclU)
  have hlim := hF q hqfr
  have hfreq : ∃ᶠ x in 𝓝[Ω] q, ((‖M‖₊ + 1 : NNReal) : ℝ≥0∞) < ‖CliffordSelf.ofCl (F x)‖₊ :=
    frequently_lt_of_lt_limsup (by isBoundedDefault) (by rw [hlim]; exact ENNReal.coe_lt_top)
  have hev : ∀ᶠ x in 𝓝[Ω] q, x ∈ Ω ∩ euclideanBall q (r / 2) :=
    inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds ((isOpen_euclideanBall q (r / 2)).mem_nhds
      (mem_euclideanBall_self (by positivity))))
  obtain ⟨x, hx1, hx2⟩ := (hfreq.and_eventually hev).exists
  have h1 := hM x (euclideanBall_subset_euclideanClosedBall _ _ hx2.2)
  rw [hGW (hBW hx2)] at h1
  rw [ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, coe_nnNorm, NNReal.coe_add, coe_nnNorm,
    NNReal.coe_one, Real.norm_eq_abs] at hx1
  linarith [le_abs_self M]

/-! ## Example (i): tubes over a coordinate plane -/

/-- **The tube** `Ω = {x ∈ ℝ^{n+1} : x_a + i x_b ∈ ω}` over the coordinate plane `(x_a, x_b)`
[DBP, §4, Example (i)]. -/
def ckPlaneTube (a b : Fin (n + 1)) (D : Set ℂ) : Set (EuclideanPoint (n + 1)) :=
  {x | (x a : ℂ) + x b * I ∈ D}

private theorem continuous_planeCoord (a b : Fin (n + 1)) :
    Continuous fun x : EuclideanPoint (n + 1) => (x a : ℂ) + x b * I := by fun_prop

theorem isOpen_ckPlaneTube (a b : Fin (n + 1)) {D : Set ℂ} (hD : IsOpen D) :
    IsOpen (ckPlaneTube a b D) :=
  hD.preimage (continuous_planeCoord a b)

/-- **For `c ∈ ℂ` a member of `₂M` off `x_a + i x_b = c` of modulus `|x_a + i x_b − c|⁻¹`**,
`a < b`:
`1/(z − c)` in the line `ℝ + ℝe_b` (`a = 0`) or `1/(z̄ − c̄)` in `ℝ + ℝe_ae_b` (`a > 0`). -/
theorem exists_mem_ckSquareMonogenicFamily_inv {a b : Fin (n + 1)} (hab : a < b) (c : ℂ) :
    ∃ Φ ∈ ckSquareMonogenicFamily {x : EuclideanPoint (n + 1) | (x a : ℂ) + x b * I ≠ c},
      ∀ x : EuclideanPoint (n + 1), (x a : ℂ) + x b * I ≠ c →
        ckUnitNorm (Φ x) = ‖(x a : ℂ) + x b * I - c‖⁻¹ := by
  classical
  obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 (Fin.pos_iff_ne_zero.1
    (lt_of_le_of_lt (Fin.zero_le a) hab))
  rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨i, rfl⟩
  · -- the plane `(x₀, x_b)`: `J = e_j`, `z = x₀ + i x_b`
    set J := euclideanCliffordGenerator j
    have hJ : J * J = -1 := euclideanCliffordGenerator_sq j
    set cv : Fin (n + 1) → ℂ := fun k => if k = 0 then 1 else if k = j.succ then I else 0
    have hz : ∀ x : EuclideanPoint (n + 1), ckComplexCoord cv x = (x 0 : ℂ) + x j.succ * I := by
      intro x
      rw [ckComplexCoord_apply, Fin.sum_univ_succ]
      simp [cv, Fin.succ_ne_zero, Finset.sum_ite_eq', Fin.succ_inj]
    have hK : ckComplexEmbed J hJ (cv 0) +
        ∑ k : Fin n, ιₙ (standardBasisVector k) * ckComplexEmbed J hJ (cv k.succ) = 0 := by
      simp only [cv, Fin.succ_ne_zero, ite_true, ite_false, Fin.succ_inj, map_one]
      rw [Finset.sum_eq_single j (fun k _ hk => by simp [hk]) (by simp)]
      simp only [ite_true, Complex.liftAux_apply_I]
      change 1 + J * J = 0
      rw [hJ, add_neg_cancel]
    have hV : IsOpen {w : ℂ | w ≠ c} := isOpen_ne
    have hh : DifferentiableOn ℂ (fun w : ℂ => (w - c)⁻¹) {w | w ≠ c} := fun w hw =>
      ((differentiableAt_id.sub_const c).inv (sub_ne_zero.2 hw)).differentiableWithinAt
    have hm := isCKMonogenicOn_ckComplexEmbed_comp hJ hK hV hh
    have hpre : ckComplexCoord cv ⁻¹' {w | w ≠ c} = {x | (x 0 : ℂ) + x j.succ * I ≠ c} := by
      ext x; simp [hz]
    rw [hpre] at hm
    refine ⟨_, mem_ckSquareMonogenicFamily_of_ckComplexEmbed hJ (cliffordConj_generator j)
      (hpre ▸ hV.preimage (ckComplexCoord cv).continuous) hm, fun x hx => ?_⟩
    rw [ckUnitNorm_ckComplexEmbed hJ (cliffordConj_generator j), hz, norm_inv]
  · -- the plane `(x_a, x_b)`, `a = i + 1`: `J = e_i e_j`, `z = x_a − i x_b`
    have hij : i < j := Fin.succ_lt_succ_iff.1 hab
    set J := euclideanCliffordGenerator i * euclideanCliffordGenerator j
    have hJ : J * J = -1 := planeVar_bivector_sq hij.ne
    set cv : Fin (n + 1) → ℂ := Pi.single i.succ 1 + Pi.single j.succ (-I)
    have hz : ∀ x : EuclideanPoint (n + 1),
        ckComplexCoord cv x = starRingEnd ℂ ((x i.succ : ℂ) + x j.succ * I) := by
      intro x
      rw [ckComplexCoord_apply]
      simp only [cv, Pi.add_apply, smul_add, Finset.sum_add_distrib, Pi.single_apply, smul_ite,
        smul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      simp
    have hji : euclideanCliffordGenerator j * J = euclideanCliffordGenerator i := by
      have h' : euclideanCliffordGenerator j * euclideanCliffordGenerator i =
          -(euclideanCliffordGenerator i * euclideanCliffordGenerator j) :=
        eq_neg_of_add_eq_zero_left (by
          rw [add_comm]; exact euclideanCliffordGenerator_anticommute hij.ne)
      rw [show euclideanCliffordGenerator j * J = euclideanCliffordGenerator j *
        euclideanCliffordGenerator i * euclideanCliffordGenerator j by simp only [J, mul_assoc],
        h', neg_mul, mul_assoc, euclideanCliffordGenerator_sq, mul_neg, mul_one, neg_neg]
    have hK : ckComplexEmbed J hJ (cv 0) +
        ∑ k : Fin n, ιₙ (standardBasisVector k) * ckComplexEmbed J hJ (cv k.succ) = 0 := by
      have h0 : cv 0 = 0 := by
        simp [cv, (Fin.succ_ne_zero i).symm, (Fin.succ_ne_zero j).symm]
      have hs : ∀ k : Fin n, ιₙ (standardBasisVector k) * ckComplexEmbed J hJ (cv k.succ) =
          (if k = i then euclideanCliffordGenerator i else 0) +
            (if k = j then -(euclideanCliffordGenerator j * J) else 0) := by
        intro k
        simp only [cv, Pi.add_apply, Pi.single_apply, Fin.succ_inj, map_add]
        split_ifs with h1 h2 h2
        · exact absurd (h1.symm.trans h2) hij.ne
        all_goals simp_all [euclideanCliffordGenerator]
      rw [h0, map_zero, zero_add, Finset.sum_congr rfl fun k _ => hs k, Finset.sum_add_distrib,
        Finset.sum_ite_eq', Finset.sum_ite_eq',
        ite_eq_left_iff.2 fun h => absurd (Finset.mem_univ _) h,
        ite_eq_left_iff.2 fun h => absurd (Finset.mem_univ _) h, hji, add_neg_cancel]
    have hV : IsOpen {w : ℂ | w ≠ starRingEnd ℂ c} := isOpen_ne
    have hh : DifferentiableOn ℂ (fun w : ℂ => (w - starRingEnd ℂ c)⁻¹)
        {w | w ≠ starRingEnd ℂ c} := fun w hw =>
      (DifferentiableAt.inv (h := fun w : ℂ => w - starRingEnd ℂ c) (z := w)
        (differentiableAt_id.sub_const _) (sub_ne_zero.2 hw)).differentiableWithinAt
    have hm := isCKMonogenicOn_ckComplexEmbed_comp hJ hK hV hh
    have hpre : ckComplexCoord cv ⁻¹' {w | w ≠ starRingEnd ℂ c} =
        {x | (x i.succ : ℂ) + x j.succ * I ≠ c} := by
      ext x
      simp only [mem_preimage, mem_ofPred_eq, hz]
      exact (starRingEnd ℂ).injective.ne_iff
    rw [hpre] at hm
    refine ⟨_, mem_ckSquareMonogenicFamily_of_ckComplexEmbed hJ
      (cliffordConj_generator_mul_generator hij.ne)
      (hpre ▸ hV.preimage (ckComplexCoord cv).continuous) hm, fun x hx => ?_⟩
    rw [ckUnitNorm_ckComplexEmbed hJ (cliffordConj_generator_mul_generator hij.ne), hz,
      ← map_sub, norm_inv, Complex.norm_conj]

/-- **[DBP, §4, Example (i)], p. 59**: the tube `Ω = {x : x_a + i x_b ∈ D}` over an open `D` of
the coordinate plane `(x_a, x_b)`, `a < b`, is `₂M(Ω)`-convex, `n ≥ 1`. -/
theorem isCKSquareMonogenicConvex_ckPlaneTube (hn : 1 ≤ n) {a b : Fin (n + 1)} (hab : a < b)
    {D : Set ℂ} (hD : IsOpen D) : IsCKSquareMonogenicConvex (ckPlaneTube a b D) := by
  set Ω := ckPlaneTube a b D
  have hΩ : IsOpen Ω := isOpen_ckPlaneTube a b hD
  intro K hKΩ hK
  set H := ckSquareMonogenicHull Ω K
  have hcont : ∀ φ ∈ (fun f x => CliffordSelf.ofCl (f x)) '' ckSquareMonogenicFamily Ω,
      ContinuousOn φ Ω := by
    rintro _ ⟨f, hf, rfl⟩; exact (by simpa using (hf 0).1 : IsCKMonogenicOn Ω f).continuousOn_ofCl
  obtain ⟨C, hC, hHC⟩ := exists_isClosed_familyConvexHull_eq_inter_of_continuousOn hΩ hcont K
  change H = Ω ∩ C at hHC
  have hbdd : Bornology.IsBounded H :=
    isBounded_familyConvexHull_of_ckFueterZ_mem hn (F := ckSquareMonogenicFamily Ω)
      (fun l => ckFueterZ_mem_ckSquareMonogenicFamily hΩ l) hK
  have hclΩ : closure H ⊆ Ω := by
    intro u hu
    by_contra huΩ
    set c : ℂ := (u a : ℂ) + u b * I
    have hcD : c ∉ D := huΩ
    obtain ⟨Φ, hΦ, hΦn⟩ := exists_mem_ckSquareMonogenicFamily_inv hab c
    have hΩc : Ω ⊆ {x : EuclideanPoint (n + 1) | (x a : ℂ) + x b * I ≠ c} :=
      fun x hx hxc => hcD (hxc ▸ hx)
    have hΦΩ : Φ ∈ ckSquareMonogenicFamily Ω := ckSquareMonogenicFamily_anti hΩc hΦ
    have hΦm : IsCKMonogenicOn Ω Φ := by simpa using (hΦΩ 0).1
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hΦm.continuousOn_ofCl.mono hKΩ)
    set B := (2 : ℝ) ^ ((n : ℝ) / 2)
    have hB : 0 < B := by positivity
    have hMH : ∀ x ∈ H, ‖CliffordSelf.ofCl (Φ x)‖ ≤ max M 0 := fun x hx =>
      norm_le_of_mem_familyConvexHull hx ⟨Φ, hΦΩ, rfl⟩ (le_max_right _ _)
        fun q hq => (hM q hq).trans (le_max_left _ _)
    set δ := B / (max M 0 + 1)
    have hδ : 0 < δ := div_pos hB (by positivity)
    have hcont' : Tendsto (fun x : EuclideanPoint (n + 1) => ‖(x a : ℂ) + x b * I - c‖) (𝓝 u)
        (𝓝 0) := by
      have hc : Continuous fun x : EuclideanPoint (n + 1) => ‖(x a : ℂ) + x b * I - c‖ := by
        fun_prop
      have h := hc.tendsto u
      simpa [c] using h
    have hne' : (𝓝[H] u).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hu
    have hev : ∀ᶠ x in 𝓝[H] u, ‖(x a : ℂ) + x b * I - c‖ < δ :=
      nhdsWithin_le_nhds (hcont'.eventually (gt_mem_nhds hδ))
    obtain ⟨x, hx1, hx2⟩ := (hev.and self_mem_nhdsWithin).exists
    have hxΩ : x ∈ Ω := hx2.1
    have hxc : (x a : ℂ) + x b * I - c ≠ 0 := sub_ne_zero.2 (hΩc hxΩ)
    have hpos : 0 < ‖(x a : ℂ) + x b * I - c‖ := norm_pos_iff.2 hxc
    have h1 := hMH x hx2
    rw [norm_ofCl_eq_ckUnitNorm, hΦn x (hΩc hxΩ)] at h1
    have h2 : B * ‖(x a : ℂ) + x b * I - c‖⁻¹ > max M 0 + 1 := by
      rw [gt_iff_lt, ← div_eq_mul_inv, lt_div_iff₀ hpos]
      calc (max M 0 + 1) * ‖(x a : ℂ) + x b * I - c‖ < (max M 0 + 1) * δ :=
            mul_lt_mul_of_pos_left hx1 (by positivity)
        _ = B := by simp only [δ]; field_simp
    linarith
  have hHcl : IsClosed H := isClosed_of_closure_subset fun u hu => by
    rw [hHC]
    exact ⟨hclΩ hu, closure_minimal (hHC ▸ inter_subset_right) hC hu⟩
  exact Metric.isCompact_of_isClosed_isBounded hHcl hbdd

/-! ## Example (ii): the gap series in `p = ξ₁ + ⋯ + ξ_n` -/

/-- **`p(x) = ξ₁(x) + ⋯ + ξ_n(x)`** [DBP, §4, Example (ii)]. -/
def ckSumFueterZ (x : EuclideanPoint (n + 1)) : EuclideanCliffordAlgebra n :=
  ∑ l : Fin n, ckFueterZ l x

/-- **`F(x) = ∑_{α ≥ 0} p(x)^{α!}`** [DBP, §4, Example (ii)], the sum taken in coordinates. -/
def ckFactorialGapSum (x : EuclideanPoint (n + 1)) : EuclideanCliffordAlgebra n :=
  (𝔈 n).symm (∑' α : ℕ, 𝔈 n (ckSumFueterZ x ^ α.factorial))

/-- **The tube** `Ω = {x : (x₁ + ⋯ + x_n)² + n x₀² < 1}` [DBP, §4, Example (ii)]. -/
def ckGapTube (n : ℕ) : Set (EuclideanPoint (n + 1)) :=
  {x | (∑ l : Fin n, x l.succ) ^ 2 + n * x 0 ^ 2 < 1}

/-- `J = (e₁ + ⋯ + e_n)/√n`. -/
def ckDiagUnit (n : ℕ) : EuclideanCliffordAlgebra n :=
  CliffordAlgebra.ι (euclideanQuadraticForm n) fun _ => (Real.sqrt n)⁻¹

theorem ckDiagUnit_mul_self (hn : 1 ≤ n) : ckDiagUnit n * ckDiagUnit n = -1 := by
  refine ι_mul_ι_self_of_unit ?_
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, inv_pow,
    Real.sq_sqrt hn'.le]
  field_simp

private theorem cliffordConj_ckDiagUnit : cliffordConj (ckDiagUnit n) = -ckDiagUnit n :=
  cliffordConj_ι _

/-- The coefficients of `z(x) = (x₁ + ⋯ + x_n) − i√n x₀`. -/
def ckGapCoeff (n : ℕ) : Fin (n + 1) → ℂ :=
  Fin.cons (-(Real.sqrt n : ℂ) * I) fun _ => 1

private theorem ckComplexCoord_ckGapCoeff (x : EuclideanPoint (n + 1)) :
    ckComplexCoord (ckGapCoeff n) x =
      ((∑ l : Fin n, x l.succ : ℝ) : ℂ) + ((-(Real.sqrt n * x 0) : ℝ) : ℂ) * I := by
  rw [ckComplexCoord_apply, Fin.sum_univ_succ]
  simp [ckGapCoeff]
  ring

private theorem norm_sq_ckComplexCoord_ckGapCoeff (x : EuclideanPoint (n + 1)) :
    ‖ckComplexCoord (ckGapCoeff n) x‖ ^ 2 = (∑ l : Fin n, x l.succ) ^ 2 + n * x 0 ^ 2 := by
  rw [ckComplexCoord_ckGapCoeff, Complex.sq_norm, Complex.normSq_add_mul_I, neg_sq, mul_pow,
    Real.sq_sqrt (Nat.cast_nonneg n)]

private theorem ckGapTube_eq (n : ℕ) :
    ckGapTube n = ckComplexCoord (ckGapCoeff n) ⁻¹' ball 0 1 := by
  ext x
  simp only [ckGapTube, mem_ofPred_eq, mem_preimage, mem_ball_zero_iff,
    ← norm_sq_ckComplexCoord_ckGapCoeff]
  exact ⟨fun h => by nlinarith [norm_nonneg (ckComplexCoord (ckGapCoeff n) x)],
    fun h => by nlinarith [norm_nonneg (ckComplexCoord (ckGapCoeff n) x)]⟩

private theorem isOpen_ckGapTube (n : ℕ) : IsOpen (ckGapTube n) := by
  rw [ckGapTube_eq]; exact isOpen_ball.preimage (ckComplexCoord _).continuous

private theorem convex_ckGapTube (n : ℕ) : Convex ℝ (ckGapTube n) := by
  rw [ckGapTube_eq]
  exact (convex_ball (0 : ℂ) 1).linear_preimage (ckComplexCoord (ckGapCoeff n)).toLinearMap

/-- **`p(x) = (x₁ + ⋯ + x_n) − x₀(e₁ + ⋯ + e_n)`, the point `z(x)` of the line `ℝ + ℝJ`**. -/
theorem ckSumFueterZ_eq (hn : 1 ≤ n) (x : EuclideanPoint (n + 1)) :
    ckSumFueterZ x = ckComplexEmbed (ckDiagUnit n) (ckDiagUnit_mul_self hn)
      (ckComplexCoord (ckGapCoeff n) x) := by
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  rw [ckComplexCoord_ckGapCoeff, ckComplexEmbed_apply]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im, Complex.mul_im,
    zero_add, ckDiagUnit]
  rw [← map_smul]
  have hv : ((-(Real.sqrt n * x 0)) • fun _ : Fin n => (Real.sqrt n)⁻¹) =
      ∑ l : Fin n, (-x 0) • standardBasisVector l := by
    funext k
    simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, standardBasisVector,
      Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    field_simp
  rw [hv, map_sum, ckSumFueterZ, ← Finset.sum_congr rfl fun l _ => (ckFueterZ_eq l x).symm,
    Finset.sum_add_distrib, map_sum]
  simp only [map_smul, euclideanCliffordGenerator]

/-- **Normal convergence** [DBP, §4, Example (ii); BDS82, Proposition 15.7.4]: on each compact
`K ⊆ Ω` the terms `|p(x)^{α!}|₀` have a summable bound. -/
theorem exists_summable_norm_ofCl_ckSumFueterZ_pow_factorial (hn : 1 ≤ n)
    {K : Set (EuclideanPoint (n + 1))} (hK : IsCompact K) (hKΩ : K ⊆ ckGapTube n) :
    ∃ M : ℕ → ℝ, Summable M ∧ ∀ α, ∀ x ∈ K,
      ‖CliffordSelf.ofCl (ckSumFueterZ x ^ α.factorial)‖ ≤ M α := by
  set P := ckComplexCoord (ckGapCoeff n)
  obtain ⟨r, hr0, hr1, hrK⟩ : ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ x ∈ K, ‖P x‖ ≤ r := by
    rcases K.eq_empty_or_nonempty with hKe | hKne
    · exact ⟨0, le_rfl, one_pos, by simp [hKe]⟩
    obtain ⟨y, hyK, hy⟩ := hK.exists_isMaxOn hKne (continuous_norm.comp P.continuous).continuousOn
    have hyΩ := hKΩ hyK
    rw [ckGapTube_eq, mem_preimage, mem_ball_zero_iff] at hyΩ
    exact ⟨‖P y‖, norm_nonneg _, hyΩ, fun x hx => hy hx⟩
  refine ⟨fun α => (2 : ℝ) ^ ((n : ℝ) / 2) * r ^ α,
    (summable_geometric_of_lt_one hr0 hr1).mul_left _, fun α x hx => ?_⟩
  rw [ckSumFueterZ_eq hn, ← map_pow, norm_ofCl_ckComplexEmbed _ cliffordConj_ckDiagUnit]
  exact mul_le_mul_of_nonneg_left (norm_pow_factorial_le (hrK x hx) hr0 hr1.le α) (by positivity)

private theorem ckFactorialGapSum_eq (hn : 1 ≤ n) {x : EuclideanPoint (n + 1)} (hx : x ∈ ckGapTube n) :
    ckFactorialGapSum x = ckComplexEmbed (ckDiagUnit n) (ckDiagUnit_mul_self hn)
      (factorialGapSeries (ckComplexCoord (ckGapCoeff n) x)) := by
  set P := ckComplexCoord (ckGapCoeff n)
  have hxP : ‖P x‖ < 1 := by
    rw [ckGapTube_eq, mem_preimage, mem_ball_zero_iff] at hx; exact hx
  set L := ckComplexEmbedCoord (ckDiagUnit n) (ckDiagUnit_mul_self hn)
  have ht : ∑' α : ℕ, 𝔈 n (ckSumFueterZ x ^ α.factorial) = L (factorialGapSeries (P x)) := by
    rw [factorialGapSeries, L.map_tsum (summable_pow_factorial hxP)]
    refine tsum_congr fun α => ?_
    rw [ckSumFueterZ_eq hn, ← map_pow]; rfl
  rw [ckFactorialGapSum, ht, ckComplexEmbedCoord_apply, LinearEquiv.symm_apply_apply]

/-- **`F` is monogenic in `Ω`** [DBP, §4, Example (ii)]. -/
theorem isCKMonogenicOn_ckFactorialGapSum (hn : 1 ≤ n) :
    IsCKMonogenicOn (ckGapTube n) (ckFactorialGapSum (n := n)) := by
  have hK : ckComplexEmbed (ckDiagUnit n) (ckDiagUnit_mul_self hn) (ckGapCoeff n 0) +
      ∑ i : Fin n, ιₙ (standardBasisVector i) *
        ckComplexEmbed (ckDiagUnit n) (ckDiagUnit_mul_self hn) (ckGapCoeff n i.succ) = 0 := by
    have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
    simp only [ckGapCoeff, Fin.cons_zero, Fin.cons_succ, map_one, mul_one]
    rw [ckComplexEmbed_apply]
    simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.I_re, mul_zero,
      Complex.neg_im, Complex.ofReal_im, Complex.I_im, mul_one, neg_zero, sub_zero,
      Complex.mul_im, zero_add, map_zero, ckDiagUnit]
    rw [← map_smul, ← map_sum, ← map_add]
    convert map_zero (ιₙ)
    funext k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, standardBasisVector,
      Pi.single_apply, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Pi.zero_apply]
    field_simp
    ring
  have hm := isCKMonogenicOn_ckComplexEmbed_comp (ckDiagUnit_mul_self hn) hK isOpen_ball
    differentiableOn_factorialGapSeries
  rw [← ckGapTube_eq] at hm
  exact hm.congr (isOpen_ckGapTube n) fun x hx => ckFactorialGapSum_eq hn hx

/-- **`F` becomes unbounded on `∂Ω`** [DBP, §4, Example (ii)]:
`lim sup_{x → η, x ∈ Ω} |F(x)|₀ = +∞` for every `η ∈ ∂Ω`. -/
theorem limsup_norm_ofCl_ckFactorialGapSum_eq_top (hn : 1 ≤ n) {η : EuclideanPoint (n + 1)}
    (hη : η ∈ frontier (ckGapTube n)) :
    limsup (fun x => (‖CliffordSelf.ofCl (ckFactorialGapSum x)‖₊ : ℝ≥0∞))
      (𝓝[ckGapTube n] η) = ⊤ := by
  set P := ckComplexCoord (ckGapCoeff n)
  have hs1 : 1 ≤ Real.sqrt n := Real.one_le_sqrt.2 (by exact_mod_cast hn)
  have hPη : ‖P η‖ = 1 := by
    have hcl : ‖P η‖ ≤ 1 := by
      have h := closure_minimal (s := ckGapTube n) (t := P ⁻¹' closedBall 0 1)
        (by rw [ckGapTube_eq]; exact preimage_mono ball_subset_closedBall)
        (isClosed_closedBall.preimage P.continuous) (frontier_subset_closure hη)
      simpa using h
    have hnot : ¬ ‖P η‖ < 1 := fun h => by
      rw [(isOpen_ckGapTube n).frontier_eq] at hη
      exact hη.2 (by rw [ckGapTube_eq]; simpa using h)
    linarith [not_lt.1 hnot]
  -- a right inverse of `z`
  set l₀ : Fin n := ⟨0, hn⟩
  set S : ℂ → EuclideanPoint (n + 1) := fun v k =>
    if k = 0 then -v.im / Real.sqrt n else if k = l₀.succ then v.re else 0
  have hPS : ∀ v, P (S v) = v := by
    intro v
    rw [ckComplexCoord_ckGapCoeff]
    simp only [S, Fin.succ_ne_zero, ite_false, Fin.succ_inj, ite_true, Finset.sum_ite_eq',
      Finset.mem_univ]
    apply Complex.ext <;> simp
    field_simp
  have hSn : ∀ v, ‖S v‖ ≤ ‖v‖ := by
    intro v
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg v)).2 fun k => ?_
    simp only [S]
    split_ifs
    · rw [Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos (by linarith : 0 < Real.sqrt n)]
      calc |v.im| / Real.sqrt n ≤ |v.im| / 1 :=
            div_le_div_of_nonneg_left (abs_nonneg _) one_pos hs1
        _ ≤ ‖v‖ := by rw [div_one]; exact Complex.abs_im_le_norm v
    · rw [Real.norm_eq_abs]; exact Complex.abs_re_le_norm v
    · simp
  refine ENNReal.eq_top_of_forall_nnreal_le fun M => le_limsup_of_frequently_le ?_
  rw [Filter.frequently_iff]
  intro U hU
  obtain ⟨V, hVo, hηV, hVU⟩ := mem_nhdsWithin.1 hU
  obtain ⟨r, hr, hrV⟩ := Metric.isOpen_iff.1 hVo η hηV
  obtain ⟨w, hw1, hwε, hwM⟩ := exists_norm_factorialGapSeries_gt hPη hr (M : ℝ)
  set x := η + S (w - P η)
  have hPx : P x = w := by rw [map_add, hPS, add_sub_cancel]
  have hxΩ : x ∈ ckGapTube n := by
    rw [ckGapTube_eq, mem_preimage, hPx, mem_ball_zero_iff]; exact hw1
  have hxη : x ∈ ball η r := by
    rw [mem_ball, dist_eq_norm, show x - η = S (w - P η) by simp [x]]
    exact (hSn _).trans_lt hwε
  refine ⟨x, hVU ⟨hrV hxη, hxΩ⟩, ?_⟩
  rw [ENNReal.coe_le_coe, ← NNReal.coe_le_coe, coe_nnNorm, ckFactorialGapSum_eq hn hxΩ, hPx,
    norm_ofCl_ckComplexEmbed _ cliffordConj_ckDiagUnit]
  have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) / 2) := Real.one_le_rpow (by norm_num) (by positivity)
  nlinarith [norm_nonneg (factorialGapSeries w)]

/-- **[DBP, §4, Example (ii)], p. 59**: `Ω = {(x₁ + ⋯ + x_n)² + n x₀² < 1}` is a monogenic
existence domain for `F = ∑ p^{α!}`. -/
theorem isCKMonogenicExistenceDomain_ckFactorialGapSum (hn : 1 ≤ n) :
    IsCKMonogenicExistenceDomain (ckGapTube n) (ckFactorialGapSum (n := n)) :=
  isCKMonogenicExistenceDomain_of_convex_of_limsup hn (isOpen_ckGapTube n) (convex_ckGapTube n)
    (isCKMonogenicOn_ckFactorialGapSum hn) fun _ hη =>
      limsup_norm_ofCl_ckFactorialGapSum_eq_top hn hη

end CliffordAnalysis
