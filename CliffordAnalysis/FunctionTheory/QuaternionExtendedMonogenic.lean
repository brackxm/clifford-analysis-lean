/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.QuaternionMorera

/-!
# Extended `(k)`-monogeneity

[BraMor, §4]: a left-`(k)`-monogenic `f` satisfies
`∑_{j<k} (−1)ʲ ∫_{∂J} g_{j+1}(u − x) dσ_u Dʲf(u) = 0` for every `x` and every box `J` not containing
`x` (`sum_quaternionBoxFluxMul_kernel_eq_zero`), by Green's identity on the box, `g_{j+1}D = g_j`
and `g₁D = 0` off the origin; this condition, with arbitrary data `g^{(j)}` integrable on the
boundaries, defines extended left-`(k)`-monogeneity (`IsQuaternionExtendedMonogenic`), and a
left-`(k)`-monogenic `f` is extended left-`(k)`-monogenic with `Dʲf` as its extended derivatives
(`isQuaternionExtendedMonogenic_of_monogenic`).  Differentiating the flux sum in its singular point
(`hasDerivAt_setIntegral_kernel`, `hasDerivAt_quaternionBoxFluxMul_kernel`) and combining the
partial derivatives with `eᵢ` on the left turns `g_{j+1}` into `Dg_{j+1} = g_j`: the extended
`Dᵐ`-derivative `g^{(m)}` is extended left-`(k − m)`-monogenic with extended derivatives
`g^{(m + j)}` ([BraMor, Theorem 4.1], `IsQuaternionExtendedMonogenic.shift`).

[BraMor, Proposition 2.2], the Cauchy–Pompeiu formula for `Dᵏ` on a ball inside and outside
(`eq_sum_quaternionBallFlux_add`, `sum_quaternionBallFlux_add_eq_zero`), and [BraMor,
Proposition 2.3], the single-layer potential monogenic off the sphere (`quaternionSingleLayer_spec`),
are here too.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace CliffordAnalysis

local notation "ℍ" => Quaternion ℝ

theorem quaternionRightDirac_comp_sub (h : EuclideanPoint 4 → ℍ) (x u : EuclideanPoint 4) :
    quaternionRightDirac (fun v => h (v - x)) u = quaternionRightDirac h (u - x) := by
  simp only [quaternionRightDirac, quaternionPartial]; rw [fderiv_comp_sub]

/-- `u ↦ g_{j+1}(u − x) D = g_j(u − x)` for `j ≥ 1`, and `0` for `j = 0`, off `x`. -/
theorem quaternionRightDirac_quaternionKernel_succ_sub (j : ℕ) {x u : EuclideanPoint 4} (hu : u ≠ x) :
    quaternionRightDirac (fun v => quaternionKernel (j + 1) (v - x)) u =
      if j = 0 then 0 else quaternionKernel j (u - x) := by
  rw [quaternionRightDirac_comp_sub]
  rcases j with _ | j
  · simp [quaternionRightDirac_quaternionKernel_one (sub_ne_zero.2 hu)]
  · simp [quaternionRightDirac_quaternionKernel_succ_succ j (sub_ne_zero.2 hu)]

theorem contDiffOn_quaternionKernel_sub (j : ℕ) (x : EuclideanPoint 4) :
    ContDiffOn ℝ ∞ (fun u => quaternionKernel j (u - x)) {u | u ≠ x} :=
  (contDiffOn_quaternionKernel j).comp (by fun_prop) fun u hu => sub_ne_zero.2 hu

/-- **[BraMor, Proposition 4.1]**: if `f` is left-`(k)`-monogenic in `U`, then for each `x ∈ U` and
each box `J ⊆ U ∖ {x}`, `∑_{j<k} (−1)ʲ ∫_{∂J} g_{j+1}(u − x) dσ_u Dʲf(u) = 0`. -/
theorem sum_quaternionBoxFluxMul_kernel_eq_zero {k : ℕ} {U : Set (EuclideanPoint 4)} (hU : IsOpen U)
    {f : EuclideanPoint 4 → ℍ} (hf : ContDiffOn ℝ k f U) (hD : EqOn (quaternionDirac^[k] f) 0 U)
    {x : EuclideanPoint 4} {a b : EuclideanPoint 4} (hab : a ≤ b) (hsub : Icc a b ⊆ U)
    (hx : x ∉ Icc a b) :
    ∑ j ∈ Finset.range k, (-1 : ℝ) ^ j •
      quaternionBoxFluxMul a b (fun u => quaternionKernel (j + 1) (u - x)) (quaternionDirac^[j] f) =
      0 := by
  have hfs : ContDiffOn ℝ ∞ f U := contDiffOn_of_quaternionDirac_iterate_eqOn_zero hU hf hD
  set W : Set (EuclideanPoint 4) := U ∩ {u | u ≠ x}
  have hW : IsOpen W := hU.inter isOpen_ne
  have hJW : Icc a b ⊆ W := fun u hu => ⟨hsub hu, fun h => hx (h ▸ hu)⟩
  have hDj : ∀ j, ContDiffOn ℝ 1 (quaternionDirac^[j] f) W := fun j =>
    (contDiffOn_quaternionDirac_iterate (m := 1) j hU (hfs.of_le (by exact_mod_cast le_top))).mono
      inter_subset_left
  have hK : ∀ j, ContDiffOn ℝ 1 (fun u => quaternionKernel (j + 1) (u - x)) W := fun j =>
    ((contDiffOn_quaternionKernel_sub (j + 1) x).of_le (by exact_mod_cast le_top)).mono
      inter_subset_right
  set T : ℕ → ℍ := fun j => ∫ u in Icc a b, quaternionKernel j (u - x) * (quaternionDirac^[j] f) u
  have hterm : ∀ j, quaternionBoxFluxMul a b (fun u => quaternionKernel (j + 1) (u - x))
      (quaternionDirac^[j] f) = (if j = 0 then 0 else T j) + T (j + 1) := fun j => by
    rw [quaternionBoxFluxMul_eq_integral hab hW hJW (hK j) (hDj j)]
    have hint1 : IntegrableOn (fun u => quaternionRightDirac (fun v => quaternionKernel (j + 1) (v - x)) u *
        (quaternionDirac^[j] f) u) (Icc a b) := by
      refine ContinuousOn.integrableOn_compact isCompact_Icc ?_
      refine (ContinuousOn.congr (f := fun u => if j = 0 then 0 else quaternionKernel j (u - x)) ?_
        fun u hu => quaternionRightDirac_quaternionKernel_succ_sub j (hJW hu).2).mul
          ((hDj j).continuousOn.mono hJW)
      split_ifs
      · exact continuousOn_const
      · exact ((contDiffOn_quaternionKernel_sub j x).continuousOn).mono fun u hu => (hJW hu).2
    have hc2 : ContinuousOn (fun u => quaternionDirac (quaternionDirac^[j] f) u) (Icc a b) :=
      ((contDiffOn_quaternionDirac_iterate (m := 0) (j + 1) hU
        (hfs.of_le (by exact_mod_cast le_top))).continuousOn.mono fun u hu => (hJW hu).1).congr
        fun u _ => by rw [Function.iterate_succ_apply']
    have hint2 : IntegrableOn (fun u => quaternionKernel (j + 1) (u - x) *
        quaternionDirac (quaternionDirac^[j] f) u) (Icc a b) :=
      (((hK j).continuousOn.mono hJW).mul hc2).integrableOn_compact isCompact_Icc
    rw [integral_add hint1 hint2]
    congr 1
    · rw [setIntegral_congr_fun measurableSet_Icc fun u hu => by
        rw [quaternionRightDirac_quaternionKernel_succ_sub j (hJW hu).2]]
      split_ifs
      · simp
      · rfl
    · refine setIntegral_congr_fun measurableSet_Icc fun u _ => ?_
      simp only [Function.iterate_succ_apply']
  have hT : T k = 0 := by
    simp only [T]
    rw [setIntegral_congr_fun measurableSet_Icc fun u hu => by rw [hD (hsub hu)]]
    simp
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  obtain ⟨l, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
  rw [Finset.sum_congr rfl fun j _ => by rw [hterm j]]
  have h := sum_range_neg_one_pow_smul_add (fun j => if j = 0 then (0 : ℍ) else T j) l
  simp only [Nat.add_one_ne_zero, ↓reduceIte] at h
  rw [h, hT, smul_zero, add_zero]

/-- **Extended left-`(k)`-monogeneity** [BraMor, Definition 4.2]: `f = g^{(0)}` is extended
left-`(k)`-monogenic in `U` iff `f` and functions `g^{(j)}`, `j = 1, …, k − 1`, are integrable on the
boundary of every box in `U` and `∑_{j<k} (−1)ʲ ∫_{∂J} g_{j+1}(u − x) dσ_u g^{(j)}(u) = 0` for each
`x ∈ U` and each box `J ⊆ U ∖ {x}`; `g^{(j)}` is an extended `Dʲ`-derivative of `f`. -/
def IsQuaternionExtendedMonogenic (k : ℕ) (g : ℕ → EuclideanPoint 4 → ℍ) (U : Set (EuclideanPoint 4)) :
    Prop :=
  (∀ j < k, ∀ a b, a ≤ b → Icc a b ⊆ U → ∀ i : Fin 4,
    IntegrableOn (fun x => g j (i.insertNth (b i) x)) (Icc (a ∘ i.succAbove) (b ∘ i.succAbove)) ∧
    IntegrableOn (fun x => g j (i.insertNth (a i) x)) (Icc (a ∘ i.succAbove) (b ∘ i.succAbove))) ∧
  ∀ x ∈ U, ∀ a b, a ≤ b → Icc a b ⊆ U \ {x} →
    ∑ j ∈ Finset.range k, (-1 : ℝ) ^ j •
      quaternionBoxFluxMul a b (fun u => quaternionKernel (j + 1) (u - x)) (g j) = 0

/-- **[BraMor, §4, Remark 1)]**: a left-`(k)`-monogenic `f` is extended left-`(k)`-monogenic, with
`Dʲf` as its extended `Dʲ`-derivatives. -/
theorem isQuaternionExtendedMonogenic_of_monogenic {k : ℕ} {U : Set (EuclideanPoint 4)} (hU : IsOpen U)
    {f : EuclideanPoint 4 → ℍ} (hf : ContDiffOn ℝ k f U) (hD : EqOn (quaternionDirac^[k] f) 0 U) :
    IsQuaternionExtendedMonogenic k (fun j => quaternionDirac^[j] f) U := by
  have hfs : ContDiffOn ℝ ∞ f U := contDiffOn_of_quaternionDirac_iterate_eqOn_zero hU hf hD
  refine ⟨fun j _ a b hab hsub i => ?_, fun x _ a b hab hsub => ?_⟩
  · have hc : ContinuousOn (quaternionDirac^[j] f) (Icc a b) :=
      ((contDiffOn_quaternionDirac_iterate (m := 0) j hU
        (hfs.of_le (by exact_mod_cast le_top))).continuousOn).mono hsub
    exact ⟨integrableOn_quaternion_face hc i ⟨hab i, le_rfl⟩,
      integrableOn_quaternion_face hc i ⟨le_rfl, hab i⟩⟩
  · exact sum_quaternionBoxFluxMul_kernel_eq_zero hU hf hD hab (hsub.trans sdiff_subset)
      fun h => (hsub h).2 rfl

/-! ## The Cauchy–Pompeiu formula for `Dᵏ` on a ball, inside and outside -/

/-- **The Cauchy–Pompeiu formula for `Dᵏ`** on a ball, `f ∈ C_k`, `k ≥ 1`, `x` inside:
`f(x) = ∑_{j<k} (−1)ʲ ∫_{∂B} g_{j+1}(u − x) dσ_u Dʲf(u) + (−1)ᵏ ∫_B g_k(u − x) Dᵏf(u) du`. -/
theorem eq_sum_quaternionBallFlux_add {k : ℕ} (hk : 0 < k) {c x : EuclideanPoint 4} {R : ℝ}
    (hx : x ∈ euclideanBall c R) {f : EuclideanPoint 4 → ℍ} {U : Set (EuclideanPoint 4)}
    (hU : IsOpen U) (hsub : euclideanClosedBall c R ⊆ U) (hf : ContDiffOn ℝ k f U) :
    f x = ∑ j ∈ Finset.range k, (-1 : ℝ) ^ j •
        quaternionBallFlux c R (fun y => quaternionKernel (j + 1) (y - x)) (quaternionDirac^[j] f) +
      (-1 : ℝ) ^ k • ∫ y in euclideanBall c R, quaternionKernel k (y - x) * (quaternionDirac^[k] f) y := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  apply quaternionCornerCoord_injective
  have h := ckCoords_eq_sum_ckBallFlux_add m hx hU hsub (contDiffOn_quaternionCornerCoord hf)
  simp only [ckPointDirac_iterate_quaternionCorner, ckBallFlux_quaternionCorner,
    quaternionCornerHom_ckPolyFundamentalSolution, mul_quaternionCorner, integral_quaternionCorner] at h
  rw [quaternionCornerCoord_apply, h, map_add, map_sum, map_smul]
  simp only [map_smul]

theorem quaternionRightDirac_eq_of_eventuallyEq {f g : EuclideanPoint 4 → ℍ} {x : EuclideanPoint 4}
    (h : f =ᶠ[𝓝 x] g) : quaternionRightDirac f x = quaternionRightDirac g x := by
  simp only [quaternionRightDirac, quaternionPartial, h.fderiv_eq]

/-- `g_k(· − x) Dⁱ = g_{k−i}(· − x)` off `x` for `i < k`, and `g_k(· − x) Dᵏ = 0`. -/
theorem quaternionRightDirac_iterate_quaternionKernel_sub {k : ℕ} (hk : 0 < k) (x : EuclideanPoint 4) :
    ∀ i ≤ k, EqOn (quaternionRightDirac^[i] fun u => quaternionKernel k (u - x))
      (fun u => if i = k then 0 else quaternionKernel (k - i) (u - x)) {u | u ≠ x}
  | 0, _ => fun u _ => by
    simp only [Function.iterate_zero, id, show (0 : ℕ) ≠ k by omega, ↓reduceIte, Nat.sub_zero]
  | i + 1, hi => fun u hu => by
    have hopen : IsOpen {u : EuclideanPoint 4 | u ≠ x} := isOpen_ne
    rw [Function.iterate_succ_apply', quaternionRightDirac_eq_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (hopen.mem_nhds hu)
        (quaternionRightDirac_iterate_quaternionKernel_sub hk x i (by omega)))]
    have hik : i ≠ k := by omega
    simp only [hik, ↓reduceIte]
    obtain ⟨j, hj⟩ : ∃ j, k - i = j + 1 := ⟨k - i - 1, by omega⟩
    rw [hj, quaternionRightDirac_quaternionKernel_succ_sub j hu]
    rcases j with _ | j
    · simp [show i + 1 = k by omega]
    · simp [show i + 1 ≠ k by omega, show k - (i + 1) = j + 1 by omega]

/-- **The Cauchy–Pompeiu formula for `Dᵏ` outside a ball**: for `x` outside the closed ball the
same expression vanishes, by Green's identity with `g_k(u − x)`. -/
theorem sum_quaternionBallFlux_add_eq_zero {k : ℕ} (hk : 0 < k) {c x : EuclideanPoint 4} {R : ℝ}
    (hR : 0 < R) (hx : x ∉ euclideanClosedBall c R) {f : EuclideanPoint 4 → ℍ}
    {U : Set (EuclideanPoint 4)} (hU : IsOpen U) (hsub : euclideanClosedBall c R ⊆ U)
    (hf : ContDiffOn ℝ k f U) :
    ∑ j ∈ Finset.range k, (-1 : ℝ) ^ j •
        quaternionBallFlux c R (fun y => quaternionKernel (j + 1) (y - x)) (quaternionDirac^[j] f) +
      (-1 : ℝ) ^ k • ∫ y in euclideanBall c R, quaternionKernel k (y - x) * (quaternionDirac^[k] f) y =
      0 := by
  set W : Set (EuclideanPoint 4) := U ∩ {u | u ≠ x}
  have hW : IsOpen W := hU.inter isOpen_ne
  have hBW : euclideanClosedBall c R ⊆ W := fun u hu => ⟨hsub hu, fun h => hx (h ▸ hu)⟩
  have hK : ContDiffOn ℝ k (fun u => quaternionKernel k (u - x)) W :=
    ((contDiffOn_quaternionKernel_sub k x).of_le (by exact_mod_cast le_top)).mono inter_subset_right
  have hG := sum_quaternionBallFlux_eq_integral hk hR hW hBW hK (hf.mono inter_subset_left)
  have hiter := quaternionRightDirac_iterate_quaternionKernel_sub hk x
  -- the right derivatives of the kernel near the sphere
  have hflux : ∀ j ∈ Finset.range k,
      quaternionBallFlux c R (quaternionRightDirac^[k - 1 - j] fun u => quaternionKernel k (u - x))
        (quaternionDirac^[j] f) =
      quaternionBallFlux c R (fun y => quaternionKernel (j + 1) (y - x)) (quaternionDirac^[j] f) :=
    fun j hj => by
      have hj' := Finset.mem_range.1 hj
      unfold quaternionBallFlux
      refine integral_congr_ae (Eventually.of_forall fun u => ?_)
      have hu : (c + R • euclideanSpaceEquiv 4 u) ∈ {v : EuclideanPoint 4 | v ≠ x} :=
        (hBW (sphere_point_mem_closedBall c hR.le u)).2
      dsimp only
      rw [hiter (k - 1 - j) (by omega) hu]
      simp only [show k - 1 - j ≠ k by omega, ↓reduceIte, show k - (k - 1 - j) = j + 1 by omega]
  rw [Finset.sum_congr rfl fun j hj => by rw [hflux j hj]] at hG
  rw [hG, setIntegral_congr_fun (measurableSet_euclideanBall c R) (g := fun _ => 0) fun y hy => by
      rw [hiter k le_rfl (hBW (euclideanBall_subset_euclideanClosedBall c R hy)).2]; simp]
  rw [integral_zero, zero_add, ← add_smul, show (-1 : ℝ) ^ (k - 1) + (-1) ^ k = 0 by
    obtain ⟨l, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
    simp [pow_succ], zero_smul]

/-- **The single-layer potential** `P₁(x) = ∫_{∂B} g₁(u − x) dσ_u ξ(u)` of a density continuous on the
sphere is smooth and left monogenic inside and outside the sphere [BraMor, Proposition 2.3]. -/
theorem quaternionSingleLayer_spec {c : EuclideanPoint 4} {R : ℝ} (hR : 0 < R)
    {ξ : EuclideanPoint 4 → ℍ}
    (hξ : Continuous fun u : unitSphere 4 => ξ (c + R • euclideanSpaceEquiv 4 u)) :
    ContDiffOn ℝ ∞ (fun x => quaternionBallFlux c R (fun u => quaternionKernel 1 (u - x)) ξ)
        {x | euclideanNorm (x - c) ≠ R} ∧
      EqOn (quaternionDirac fun x => quaternionBallFlux c R (fun u => quaternionKernel 1 (u - x)) ξ) 0
        {x | euclideanNorm (x - c) ≠ R} := by
  have h1 : (fun x => quaternionBallFlux c R (fun u => quaternionKernel 1 (u - x)) ξ) =
      quaternionCauchyTypeIntegral 1 c R (fun _ => ξ) := by
    funext x; simp [quaternionCauchyTypeIntegral]
  rw [h1]
  exact quaternionCauchyTypeIntegral_spec (k := 1) hR fun _ _ => hξ

/-! ## Differentiating fluxes in the singular point -/

/-- **A kernel integral differentiated in its parameter**: for `K` smooth off `0`, `p` continuous
on a compact `s` avoiding `x`, and `G` integrable on `s`,
`d/dt ∫_s K(p(y) − (x + t v)) G(y) dy |_{t=0} = −∫_s K′(p(y) − x)(v) G(y) dy`. -/
theorem hasDerivAt_setIntegral_kernel {m : ℕ} {s : Set (Fin m → ℝ)} (hs : IsCompact s)
    (hsm : MeasurableSet s) {p : (Fin m → ℝ) → EuclideanPoint 4} (hp : Continuous p)
    {K : EuclideanPoint 4 → ℍ} (hK : ContDiffOn ℝ ∞ K {z | z ≠ 0}) {G : (Fin m → ℝ) → ℍ}
    (hG : IntegrableOn G s) {x : EuclideanPoint 4} (hx : ∀ y ∈ s, p y ≠ x) (v : EuclideanPoint 4) :
    HasDerivAt (fun t : ℝ => ∫ y in s, K (p y - (x + t • v)) * G y)
      (∫ y in s, -(fderiv ℝ K (p y - x) v) * G y) 0 := by
  have hopen : IsOpen {z : EuclideanPoint 4 | z ≠ 0} := isOpen_ne
  -- a lower and an upper bound for `‖p y − x‖` on `s`
  obtain ⟨B, hB⟩ := hs.exists_bound_of_continuousOn (f := fun y => ‖p y - x‖⁻¹)
    (((hp.sub continuous_const).norm.continuousOn).inv₀ fun y hy => norm_ne_zero_iff.2
      (sub_ne_zero.2 (hx y hy)))
  obtain ⟨R, hR⟩ := hs.exists_bound_of_continuousOn (f := fun y => ‖p y - x‖)
    (hp.sub continuous_const).norm.continuousOn
  set δ : ℝ := (max B 1)⁻¹
  have hδ : 0 < δ := inv_pos.2 (lt_of_lt_of_le one_pos (le_max_right _ _))
  have hlow : ∀ y ∈ s, δ ≤ ‖p y - x‖ := fun y hy => by
    have h1 := hB y hy
    rw [Real.norm_eq_abs, abs_inv, abs_norm] at h1
    have hpos : 0 < ‖p y - x‖ := norm_pos_iff.2 (sub_ne_zero.2 (hx y hy))
    rw [inv_le_comm₀ (lt_of_lt_of_le one_pos (le_max_right _ _)) hpos]
    exact h1.trans (le_max_left _ _)
  set ε : ℝ := δ / (2 * (‖v‖ + 1))
  have hε : 0 < ε := by positivity
  have hsmall : ∀ t ∈ Metric.ball (0 : ℝ) ε, ‖t • v‖ ≤ δ / 2 := fun t ht => by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
    rw [norm_smul, Real.norm_eq_abs]
    calc |t| * ‖v‖ ≤ ε * (‖v‖ + 1) := mul_le_mul ht.le (by linarith) (norm_nonneg _) hε.le
      _ = δ / 2 := by simp only [ε]; field_simp
  set Z : Set (EuclideanPoint 4) := Metric.closedBall 0 (R + δ) ∩ {z | δ / 2 ≤ ‖z‖}
  have hZ : IsCompact Z := (isCompact_closedBall 0 _).inter_right
    (isClosed_le continuous_const continuous_norm)
  have hZ0 : Z ⊆ {z | z ≠ 0} := fun z hz h => by
    have : δ / 2 ≤ ‖z‖ := hz.2
    rw [h, norm_zero] at this; linarith
  have hmem : ∀ y ∈ s, ∀ t ∈ Metric.ball (0 : ℝ) ε, p y - (x + t • v) ∈ Z := fun y hy t ht => by
    have h1 := hsmall t ht
    have h2 : p y - (x + t • v) = (p y - x) - t • v := by abel
    refine ⟨?_, ?_⟩
    · rw [mem_closedBall_zero_iff, h2]
      have h3 := hR y hy; rw [Real.norm_eq_abs, abs_norm] at h3
      linarith [norm_sub_le (p y - x) (t • v)]
    · show δ / 2 ≤ ‖p y - (x + t • v)‖
      rw [h2]
      linarith [norm_sub_norm_le (p y - x) (t • v), hlow y hy]
  obtain ⟨M, hM⟩ := hZ.exists_bound_of_continuousOn
    ((hK.continuousOn_fderiv_of_isOpen hopen (by simp)).mono hZ0)
  have hKd : ∀ z ∈ Z, HasFDerivAt K (fderiv ℝ K z) z := fun z hz =>
    ((hK.contDiffAt (hopen.mem_nhds (hZ0 hz))).differentiableAt (by simp)).hasFDerivAt
  have hcont : ∀ t ∈ Metric.ball (0 : ℝ) ε, ContinuousOn (fun y => K (p y - (x + t • v))) s :=
    fun t ht => hK.continuousOn.comp (by fun_prop) fun y hy => hZ0 (hmem y hy t ht)
  have h0 : (0 : ℝ) ∈ Metric.ball (0 : ℝ) ε := Metric.mem_ball_self hε
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict s)
    (F := fun t y => K (p y - (x + t • v)) * G y)
    (F' := fun t y => -(fderiv ℝ K (p y - (x + t • v)) v) * G y) (x₀ := 0)
    (bound := fun y => M * ‖v‖ * ‖G y‖) (Metric.ball_mem_nhds 0 hε)
    (Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hε) fun t ht =>
      ((hcont t ht).aestronglyMeasurable hsm).mul hG.aestronglyMeasurable)
    (hG.continuousOn_mul_of_subset (hcont 0 h0) hs hsm subset_rfl)
    (by
      have hc : ContinuousOn (fun y => fderiv ℝ K (p y - (x + (0 : ℝ) • v)) v) s :=
        ((hK.continuousOn_fderiv_of_isOpen hopen (by simp)).clm_apply continuousOn_const).comp
          (by fun_prop) fun y hy => hZ0 (hmem y hy 0 h0)
      exact (hc.aestronglyMeasurable hsm).neg.mul hG.aestronglyMeasurable)
    ((ae_restrict_mem hsm).mono fun y hy t ht => by
      rw [norm_mul, norm_neg]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      exact ((fderiv ℝ K _).le_opNorm v).trans (mul_le_mul_of_nonneg_right
        (hM _ (hmem y hy t ht)) (norm_nonneg _)))
    (hG.norm.const_mul _)
    ((ae_restrict_mem hsm).mono fun y hy t ht => by
      have hl : HasDerivAt (fun t : ℝ => p y - (x + t • v)) (-v) t := by
        simpa using ((hasDerivAt_id t).smul_const v).const_add x |>.const_sub (p y)
      have := ((hKd _ (hmem y hy t ht)).comp_hasDerivAt t hl).mul_const (G y)
      simpa using this)
  simpa using h.2

/-- **The box flux differentiated in the singular point**:
`d/dt ∫_{∂J} K(u − (x + t v)) dσ_u f(u) |_{t=0} = −∫_{∂J} K′(u − x)(v) dσ_u f(u)` for `x ∉ J`. -/
theorem hasDerivAt_quaternionBoxFluxMul_kernel {a b x : EuclideanPoint 4} (hab : a ≤ b)
    (hx : x ∉ Icc a b) {K : EuclideanPoint 4 → ℍ} (hK : ContDiffOn ℝ ∞ K {z | z ≠ 0})
    {f : EuclideanPoint 4 → ℍ}
    (hf : ∀ i : Fin 4,
      IntegrableOn (fun z => f (i.insertNth (b i) z)) (Icc (a ∘ i.succAbove) (b ∘ i.succAbove)) ∧
      IntegrableOn (fun z => f (i.insertNth (a i) z)) (Icc (a ∘ i.succAbove) (b ∘ i.succAbove)))
    (v : EuclideanPoint 4) :
    HasDerivAt (fun t : ℝ => quaternionBoxFluxMul a b (fun u => K (u - (x + t • v))) f)
      (quaternionBoxFluxMul a b (fun u => -(fderiv ℝ K (u - x) v)) f) 0 := by
  have face : ∀ (i : Fin 4) {c : ℝ}, c ∈ Icc (a i) (b i) →
      IntegrableOn (fun z => f (i.insertNth c z)) (Icc (a ∘ i.succAbove) (b ∘ i.succAbove)) →
      HasDerivAt (fun t : ℝ => ∫ z in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
          K (i.insertNth c z - (x + t • v)) * quaternionUnit i * f (i.insertNth c z))
        (∫ z in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
          -(fderiv ℝ K (i.insertNth c z - x) v) * quaternionUnit i * f (i.insertNth c z)) 0 := by
    intro i c hc hfi
    have h := hasDerivAt_setIntegral_kernel isCompact_Icc measurableSet_Icc
      (continuous_const.finInsertNth i continuous_id) hK (hfi.const_mul (quaternionUnit i))
      (fun z hz h => hx (by
        have := insertNth_mem_Icc i hc hz; simp only [id] at h; rwa [h] at this)) v
    simpa only [mul_assoc, id] using h
  unfold quaternionBoxFluxMul
  exact HasDerivAt.fun_sum fun i _ =>
    (face i ⟨hab i, le_rfl⟩ (hf i).1).fun_sub (face i ⟨le_rfl, hab i⟩ (hf i).2)

theorem integral_quaternion_mul_left {α : Type*} [MeasurableSpace α] {μ : Measure α} (q : ℍ)
    {φ : α → ℍ} (hφ : Integrable φ μ) : ∫ y, q * φ y ∂μ = q * ∫ y, φ y ∂μ :=
  (ContinuousLinearMap.mul ℝ ℍ q).integral_comp_comm hφ

/-- `∫_{∂J} (DK)(u − x) dσ_u f(u) = ∑ᵢ eᵢ ∫_{∂J} ∂ᵢK(u − x) dσ_u f(u)` for `x ∉ J`. -/
theorem quaternionBoxFluxMul_quaternionDirac_kernel {a b x : EuclideanPoint 4} (hab : a ≤ b)
    (hx : x ∉ Icc a b) {K : EuclideanPoint 4 → ℍ} (hK : ContDiffOn ℝ ∞ K {z | z ≠ 0})
    {f : EuclideanPoint 4 → ℍ}
    (hf : ∀ i : Fin 4,
      IntegrableOn (fun z => f (i.insertNth (b i) z)) (Icc (a ∘ i.succAbove) (b ∘ i.succAbove)) ∧
      IntegrableOn (fun z => f (i.insertNth (a i) z)) (Icc (a ∘ i.succAbove) (b ∘ i.succAbove))) :
    quaternionBoxFluxMul a b (fun u => -(quaternionDirac K (u - x))) f =
      ∑ i, quaternionUnit i *
        quaternionBoxFluxMul a b (fun u => -(fderiv ℝ K (u - x) (Pi.single i 1))) f := by
  have face : ∀ (l : Fin 4) {c : ℝ}, c ∈ Icc (a l) (b l) →
      IntegrableOn (fun z => f (l.insertNth c z)) (Icc (a ∘ l.succAbove) (b ∘ l.succAbove)) →
      ∫ z in Icc (a ∘ l.succAbove) (b ∘ l.succAbove),
          -(quaternionDirac K (l.insertNth c z - x)) * quaternionUnit l * f (l.insertNth c z) =
        ∑ i, quaternionUnit i * ∫ z in Icc (a ∘ l.succAbove) (b ∘ l.succAbove),
          -(fderiv ℝ K (l.insertNth c z - x) (Pi.single i 1)) * quaternionUnit l *
            f (l.insertNth c z) := by
    intro l c hc hfi
    have hint : ∀ i : Fin 4, IntegrableOn (fun z => -(fderiv ℝ K (l.insertNth c z - x)
        (Pi.single i 1)) * quaternionUnit l * f (l.insertNth c z))
        (Icc (a ∘ l.succAbove) (b ∘ l.succAbove)) := fun i => by
      refine hfi.continuousOn_mul_of_subset ?_ isCompact_Icc measurableSet_Icc subset_rfl
      exact ((((hK.continuousOn_fderiv_of_isOpen isOpen_ne (by simp)).clm_apply
        continuousOn_const).comp ((continuous_const.finInsertNth l continuous_id).sub
          continuous_const).continuousOn fun z hz => sub_ne_zero.2 fun h =>
            hx (by have := insertNth_mem_Icc l hc hz; simp only [id] at h; rwa [h] at this)).neg).mul
              continuousOn_const
    rw [Finset.sum_congr rfl fun i _ => (integral_quaternion_mul_left _ (hint i)).symm,
      ← integral_finsetSum _ fun i _ => (hint i).const_mul _]
    refine setIntegral_congr_fun measurableSet_Icc fun z _ => ?_
    simp only [quaternionDirac_eq_sum, ← Finset.sum_neg_distrib, Finset.sum_mul, mul_neg, neg_mul,
      mul_assoc]
  unfold quaternionBoxFluxMul
  simp only [Finset.mul_sum, mul_sub]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_sub_distrib, face l ⟨hab l, le_rfl⟩ (hf l).1, face l ⟨le_rfl, hab l⟩ (hf l).2]

theorem quaternionBoxFluxMul_congr {a b : EuclideanPoint 4} {h h' f : EuclideanPoint 4 → ℍ}
    (hab : a ≤ b) (hh : ∀ u ∈ Icc a b, h u = h' u) :
    quaternionBoxFluxMul a b h f = quaternionBoxFluxMul a b h' f := by
  unfold quaternionBoxFluxMul
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1 <;> refine setIntegral_congr_fun measurableSet_Icc fun z hz => ?_
  · rw [hh _ (insertNth_mem_Icc i ⟨hab i, le_rfl⟩ hz)]
  · rw [hh _ (insertNth_mem_Icc i ⟨le_rfl, hab i⟩ hz)]

theorem quaternionBoxFluxMul_neg (a b : EuclideanPoint 4) (h f : EuclideanPoint 4 → ℍ) :
    quaternionBoxFluxMul a b (fun u => -h u) f = -quaternionBoxFluxMul a b h f := by
  simp only [quaternionBoxFluxMul, neg_mul, integral_neg, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by abel

/-- `D g_{j+1} = g_j` for `j ≥ 1`, and `0` for `j = 0`, off the origin. -/
theorem quaternionDirac_quaternionKernel_succ (j : ℕ) {u : EuclideanPoint 4} (hu : u ≠ 0) :
    quaternionDirac (quaternionKernel (j + 1)) u = if j = 0 then 0 else quaternionKernel j u := by
  rcases j with _ | j
  · simp [quaternionDirac_quaternionKernel_one hu]
  · simp [quaternionDirac_quaternionKernel_succ_succ j hu]

/-- One step of **[BraMor, Theorem 4.1]**: if `f` is extended left-`(k + 1)`-monogenic in `U` with
extended derivatives `g^{(j)}`, then `g^{(1)}` is extended left-`(k)`-monogenic in `U` with extended
derivatives `g^{(j + 1)}`. -/
theorem IsQuaternionExtendedMonogenic.succ_shift {k : ℕ} {g : ℕ → EuclideanPoint 4 → ℍ}
    {U : Set (EuclideanPoint 4)} (hU : IsOpen U) (hg : IsQuaternionExtendedMonogenic (k + 1) g U) :
    IsQuaternionExtendedMonogenic k (fun j => g (j + 1)) U := by
  refine ⟨fun j hj => hg.1 (j + 1) (by omega), fun x hx a b hab hsub => ?_⟩
  have hxJ : x ∉ Icc a b := fun h => (hsub h).2 rfl
  have hJU : Icc a b ⊆ U := hsub.trans sdiff_subset
  have hint : ∀ j < k + 1, ∀ i : Fin 4,
      IntegrableOn (fun z => g j (i.insertNth (b i) z)) (Icc (a ∘ i.succAbove) (b ∘ i.succAbove)) ∧
      IntegrableOn (fun z => g j (i.insertNth (a i) z)) (Icc (a ∘ i.succAbove) (b ∘ i.succAbove)) :=
    fun j hj i => hg.1 j hj a b hab hJU i
  -- the flux sum vanishes for every singular point near `x`
  have hev : ∀ᶠ y in 𝓝 x, ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j •
      quaternionBoxFluxMul a b (fun u => quaternionKernel (j + 1) (u - y)) (g j) = 0 := by
    filter_upwards [hU.mem_nhds hx, isClosed_Icc.isOpen_compl.mem_nhds hxJ] with y hyU hyJ
    exact hg.2 y hyU a b hab fun u hu => ⟨hJU hu, fun h => hyJ (h ▸ hu)⟩
  -- so do its partial derivatives in `x`
  have hD : ∀ i : Fin 4, ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j • quaternionBoxFluxMul a b
      (fun u => -(fderiv ℝ (quaternionKernel (j + 1)) (u - x) (Pi.single i 1))) (g j) = 0 := by
    intro i
    have h1 : HasDerivAt (fun t : ℝ => ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j •
        quaternionBoxFluxMul a b (fun u => quaternionKernel (j + 1) (u - (x + t • Pi.single i 1)))
          (g j))
        (∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j • quaternionBoxFluxMul a b
          (fun u => -(fderiv ℝ (quaternionKernel (j + 1)) (u - x) (Pi.single i 1))) (g j)) 0 :=
      HasDerivAt.fun_sum fun j hj => (hasDerivAt_quaternionBoxFluxMul_kernel hab hxJ
        (contDiffOn_quaternionKernel (j + 1)) (hint j (Finset.mem_range.1 hj)) _).fun_const_smul _
    have hc : Tendsto (fun t : ℝ => x + t • (Pi.single i 1 : EuclideanPoint 4)) (𝓝 0) (𝓝 x) :=
      Continuous.tendsto' (by fun_prop) _ _ (by simp)
    exact h1.unique ((hasDerivAt_const (0 : ℝ) (0 : ℍ)).congr_of_eventuallyEq (hc.eventually hev))
  -- and their `D`-combination is the flux sum of the shifted data
  have hcomb : ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j • quaternionBoxFluxMul a b
      (fun u => -(quaternionDirac (quaternionKernel (j + 1)) (u - x))) (g j) = 0 := by
    rw [Finset.sum_congr rfl fun j hj => by
      rw [quaternionBoxFluxMul_quaternionDirac_kernel hab hxJ (contDiffOn_quaternionKernel (j + 1))
        (hint j (Finset.mem_range.1 hj)), Finset.smul_sum]]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Finset.sum_congr rfl fun j _ => (mul_smul_comm _ _ _).symm, ← Finset.mul_sum, hD i,
      mul_zero]
  rw [Finset.sum_congr rfl fun j _ => by
    rw [quaternionBoxFluxMul_congr hab fun u hu => by
      rw [quaternionDirac_quaternionKernel_succ j (sub_ne_zero.2 fun h => hxJ (by rw [← h]; exact hu))]]] at hcomb
  have h0 : quaternionBoxFluxMul a b (fun _ => 0) (g 0) = 0 := by simp [quaternionBoxFluxMul]
  rw [Finset.sum_range_succ'] at hcomb
  simpa [quaternionBoxFluxMul_neg, pow_succ, h0] using hcomb

/-- **[BraMor, Theorem 4.1]**: if `f` is extended left-`(k)`-monogenic in `U` with extended
derivatives `g^{(j)}`, then for `m ≤ k` its extended `Dᵐ`-derivative `g^{(m)}` is extended
left-`(k − m)`-monogenic in `U`, with extended derivatives `g^{(m + j)}`. -/
theorem IsQuaternionExtendedMonogenic.shift {k m : ℕ} {g : ℕ → EuclideanPoint 4 → ℍ}
    {U : Set (EuclideanPoint 4)} (hU : IsOpen U) (hg : IsQuaternionExtendedMonogenic k g U)
    (hm : m ≤ k) : IsQuaternionExtendedMonogenic (k - m) (fun j => g (j + m)) U := by
  induction m with
  | zero => simpa using hg
  | succ m ih =>
    have h := ih (by omega)
    rw [show k - m = k - (m + 1) + 1 by omega] at h
    have e : (fun j => g (j + (m + 1))) = fun j => (fun j => g (j + m)) (j + 1) :=
      funext fun j => by rw [show j + (m + 1) = j + 1 + m by omega]
    rw [e]
    exact h.succ_shift hU

end CliffordAnalysis
