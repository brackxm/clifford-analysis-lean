/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.QuaternionAreolarMollification
public import CliffordAnalysis.FunctionTheory.QuaternionVolumePotential

/-!
# Morera's theorem with the Cauchy kernel

**[BraMor, Proposition 4.2]** (`quaternionDirac_iterate_eqOn_zero_of_kernel_flux`): `f ∈ C_{k−1}(Ω)`
with `∑_{j<k} (−1)ʲ ∫_{∂J} g_{j+1}(u − x) dσ_u Dʲf(u) = 0` for every `x ∈ Ω` and box
`J ⊆ Ω ∖ {x}` is left `(k)`-monogenic; with Proposition 4.1 this is the equivalence of
**[BraMor, Definition 4.1]** (`quaternionDirac_iterate_eqOn_zero_iff_kernel_flux`).

## The argument

The data `Dʲf` make `f` extended left `(k)`-monogenic, so by [BraMor, Theorem 4.1] `h = D^{k−1}f` is
extended left `(1)`-monogenic: `∫_{∂J} g₁(u − x) dσ_u h(u) = 0` for `J ∌ x`; then `h` is monogenic
(`contDiffOn_and_quaternionDirac_eqOn_zero_of_kernel_flux`) and Proposition 3.2 makes `f` left
`(k)`-monogenic. For `k = 1`: the flux is additive under splitting a box (`quaternionBoxFluxMul_split`),
so through any box `[a, b]` around `x` it equals the flux through a small cube about `x`
(`quaternionBoxFluxMul_eq_cube`), at most `(32/π²) sup |h − h(x)|` away from `h(x)`
(`norm_quaternionBoxFluxMul_kernel_cube_le`): `h(x) = ∫_{∂[a,b]} g₁(u − x) dσ_u h(u)`
(`quaternionBoxFluxMul_kernel_eq_of_vanish`). For a box `J'` with `[a, b]` a thickening of it,
Fubini on the faces (`quaternionBoxFlux_quaternionBoxFluxMul_swap`) gives
`∫_{∂J'} dσ_x h(x) = ∫_{∂[a,b]} (∫_{∂J'} dσ_x g₁(u − x)) dσ_u h(u) = 0`, `x ↦ g₁(u − x)` being
monogenic on `J'`; so `h` is monogenic by Morera's theorem.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace CliffordAnalysis

local notation "ℍ" => Quaternion ℝ

/-- **The flux `∫_{∂I} h dσ f` is additive**: splitting a box by `xₖ = c` splits it. -/
theorem quaternionBoxFluxMul_split {a b : EuclideanPoint 4}
    {h f : EuclideanPoint 4 → ℍ} {T : Set (EuclideanPoint 4)} (hh : ContinuousOn h T)
    (hf : ContinuousOn f T)
    (hT : ∀ i : Fin 4, ∀ c ∈ ({a i, b i} : Set ℝ), ∀ y ∈ Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
      i.insertNth c y ∈ T)
    (k : Fin 4) {c : ℝ} (hc₁ : a k ≤ c) (hc₂ : c ≤ b k) :
    quaternionBoxFluxMul a b h f = quaternionBoxFluxMul a (Function.update b k c) h f +
      quaternionBoxFluxMul (Function.update a k c) b h f := by
  have hint : ∀ i : Fin 4, ∀ c' ∈ ({a i, b i} : Set ℝ), ∀ q : ℍ, IntegrableOn
      (fun x => h (i.insertNth c' x) * q * f (i.insertNth c' x)) (Icc (a ∘ i.succAbove) (b ∘ i.succAbove)) :=
    fun i c' hc' q => (((hh.mul continuousOn_const).mul hf).comp
      (continuous_const.finInsertNth i continuous_id).continuousOn fun y hy => hT i c' hc' y hy
      ).integrableOn_compact isCompact_Icc
  simp only [quaternionBoxFluxMul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases eq_or_ne i k with rfl | hik
  · have hb : Function.update b i c ∘ i.succAbove = b ∘ i.succAbove := by
      funext j; simp [Fin.succAbove_ne i j]
    have ha : Function.update a i c ∘ i.succAbove = a ∘ i.succAbove := by
      funext j; simp [Fin.succAbove_ne i j]
    simp only [hb, ha, Function.update_self]
    abel
  · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hik.symm
    have hb : Function.update b (i.succAbove j) c ∘ i.succAbove =
        Function.update (b ∘ i.succAbove) j c :=
      Function.update_comp_eq_of_injective _ Fin.succAbove_right_injective _ _
    have ha : Function.update a (i.succAbove j) c ∘ i.succAbove =
        Function.update (a ∘ i.succAbove) j c :=
      Function.update_comp_eq_of_injective _ Fin.succAbove_right_injective _ _
    simp only [hb, ha, Function.update_of_ne hik]
    rw [setIntegral_Icc_split j hc₁ hc₂ (hint i _ (Or.inr rfl) _),
      setIntegral_Icc_split j hc₁ hc₂ (hint i _ (Or.inl rfl) _)]
    abel

/-- The faces of a box inside `[a, b]` whose ends avoid the coordinates of `x` avoid `x`. -/
theorem insertNth_mem_Icc_diff {a b p q x : EuclideanPoint 4} (hsub : Icc p q ⊆ Icc a b)
    (hp : ∀ i, p i ≠ x i) (hq : ∀ i, q i ≠ x i) (i : Fin 4) (c : ℝ) (hc : c ∈ ({p i, q i} : Set ℝ))
    (y : Fin 3 → ℝ) (hy : y ∈ Icc (p ∘ i.succAbove) (q ∘ i.succAbove)) (hpq : p i ≤ q i) :
    i.insertNth c y ∈ Icc a b \ {x} := by
  have hc' : c ∈ Icc (p i) (q i) := by
    rcases hc with rfl | rfl
    · exact ⟨le_rfl, hpq⟩
    · exact ⟨hpq, le_rfl⟩
  refine ⟨hsub (insertNth_mem_Icc i hc' hy), fun h => ?_⟩
  have := congrFun h i
  simp only [Fin.insertNth_apply_same] at this
  rcases hc with rfl | rfl
  · exact hp i this
  · exact hq i this

/-- **One step of the excision**: if the flux vanishes on the boxes inside `[a, b]` avoiding `x`,
then shrinking a box `[α, β] ⊆ [a, b]` to `[xₘ − r, xₘ + r]` in the coordinate `m` keeps it. -/
theorem quaternionBoxFluxMul_excise_step {a b x : EuclideanPoint 4} {h f : EuclideanPoint 4 → ℍ}
    (hh : ContinuousOn h (Icc a b \ {x})) (hf : ContinuousOn f (Icc a b \ {x}))
    (h0 : ∀ p q, p ≤ q → Icc p q ⊆ Icc a b → x ∉ Icc p q → quaternionBoxFluxMul p q h f = 0)
    {α β : EuclideanPoint 4} (hαβ : α ≤ β) (hsub : Icc α β ⊆ Icc a b) (hαx : ∀ i, α i ≠ x i)
    (hβx : ∀ i, β i ≠ x i) (m : Fin 4) {r : ℝ} (hr : 0 < r) (hα : α m ≤ x m - r)
    (hβ : x m + r ≤ β m) :
    quaternionBoxFluxMul α β h f = quaternionBoxFluxMul (Function.update α m (x m - r))
      (Function.update β m (x m + r)) h f := by
  set α' := Function.update α m (x m - r)
  have hα'i : ∀ i, α' i ≠ x i := fun i => by
    rcases eq_or_ne i m with rfl | hi
    · simp only [α', Function.update_self]; linarith
    · simp only [α', Function.update_of_ne hi]; exact hαx i
  have hle1 : α' ≤ β := fun i => by
    rcases eq_or_ne i m with rfl | hi
    · simp only [α', Function.update_self]; linarith
    · simp only [α', Function.update_of_ne hi]; exact hαβ i
  have hsub' : Icc α' β ⊆ Icc a b := (Icc_subset_Icc_left fun i => by
    rcases eq_or_ne i m with rfl | hi
    · simp only [α', Function.update_self]; exact hα
    · simp only [α', Function.update_of_ne hi]; rfl).trans hsub
  rw [quaternionBoxFluxMul_split hh hf (fun i c hc y hy =>
      insertNth_mem_Icc_diff hsub hαx hβx i c hc y hy (hαβ i)) m hα (by linarith),
    quaternionBoxFluxMul_split hh hf (fun i c hc y hy =>
      insertNth_mem_Icc_diff hsub' hα'i hβx i c hc y hy (hle1 i)) m (by simp [α']; linarith) hβ]
  have hl : quaternionBoxFluxMul α (Function.update β m (x m - r)) h f = 0 := by
    refine h0 _ _ (fun i => ?_) ((Icc_subset_Icc_right fun i => ?_).trans hsub) fun hx => ?_
    · rcases eq_or_ne i m with rfl | hi
      · simp only [Function.update_self]; exact hα
      · simp only [Function.update_of_ne hi]; exact hαβ i
    · rcases eq_or_ne i m with rfl | hi
      · simp only [Function.update_self]; linarith
      · simp only [Function.update_of_ne hi]; rfl
    · have := hx.2 m
      simp only [Function.update_self] at this
      linarith
  have hr' : quaternionBoxFluxMul (Function.update α' m (x m + r)) β h f = 0 := by
    refine h0 _ _ (fun i => ?_) ((Icc_subset_Icc_left fun i => ?_).trans hsub) fun hx => ?_
    · rcases eq_or_ne i m with rfl | hi
      · simp only [Function.update_self]; exact hβ
      · simp only [α', Function.update_of_ne hi]; exact hαβ i
    · rcases eq_or_ne i m with rfl | hi
      · simp only [Function.update_self]; linarith
      · simp only [α', Function.update_of_ne hi]; rfl
    · have := hx.1 m
      simp only [Function.update_self] at this
      linarith
  rw [hl, hr', zero_add, add_zero]

/-- **The excision**: if the flux vanishes on the boxes inside `[a, b]` avoiding `x`, it equals the
flux through any cube `[x − r, x + r] ⊆ [a, b]`, `r > 0`. -/
theorem quaternionBoxFluxMul_eq_cube {a b x : EuclideanPoint 4} {h f : EuclideanPoint 4 → ℍ}
    (hh : ContinuousOn h (Icc a b \ {x})) (hf : ContinuousOn f (Icc a b \ {x}))
    (h0 : ∀ p q, p ≤ q → Icc p q ⊆ Icc a b → x ∉ Icc p q → quaternionBoxFluxMul p q h f = 0)
    {r : ℝ} (hr : 0 < r) (hcube : ∀ i, a i < x i - r ∧ x i + r < b i) :
    quaternionBoxFluxMul a b h f =
      quaternionBoxFluxMul (fun i => x i - r) (fun i => x i + r) h f := by
  let lo : ℕ → EuclideanPoint 4 := fun m i => if (i : ℕ) < m then x i - r else a i
  let hi : ℕ → EuclideanPoint 4 := fun m i => if (i : ℕ) < m then x i + r else b i
  have hlohi : ∀ m, lo m ≤ hi m := fun m i => by
    simp only [lo, hi]; split_ifs <;> linarith [hcube i]
  have hsub : ∀ m, Icc (lo m) (hi m) ⊆ Icc a b := fun m => Icc_subset_Icc (fun i => by
    simp only [lo]; split_ifs <;> linarith [hcube i]) (fun i => by
    simp only [hi]; split_ifs <;> linarith [hcube i])
  have hlox : ∀ m i, lo m i ≠ x i := fun m i => by
    simp only [lo]; split_ifs <;> linarith [hcube i]
  have hhix : ∀ m i, hi m i ≠ x i := fun m i => by
    simp only [hi]; split_ifs <;> linarith [hcube i]
  have key : ∀ (m : Fin 4) (i : Fin 4), (i : ℕ) < (m : ℕ) + 1 ↔ (i : ℕ) < m ∨ i = m := fun m i => by
    constructor
    · intro h
      rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | h
      · exact Or.inl h
      · exact Or.inr (Fin.ext h)
    · rintro (h | rfl) <;> omega
  have hstep : ∀ m : Fin 4, quaternionBoxFluxMul (lo m) (hi m) h f =
      quaternionBoxFluxMul (lo (m + 1)) (hi (m + 1)) h f := fun m => by
    rw [quaternionBoxFluxMul_excise_step hh hf h0 (hlohi m) (hsub m) (hlox m) (hhix m) m hr
      (by simp only [lo, lt_irrefl, ite_false]; linarith [hcube m])
      (by simp only [hi, lt_irrefl, ite_false]; linarith [hcube m])]
    congr 1 <;> funext i <;> rcases eq_or_ne i m with rfl | him
    · simp [lo]
    · simp only [Function.update_of_ne him, lo, key m i, him, or_false]
    · simp [hi]
    · simp only [Function.update_of_ne him, hi, key m i, him, or_false]
  have h0' : lo 0 = a := by funext i; simp [lo]
  have h0'' : hi 0 = b := by funext i; simp [hi]
  have h4 : lo 4 = fun i => x i - r := by funext i; simp [lo, i.isLt]
  have h4' : hi 4 = fun i => x i + r := by funext i; simp [hi, i.isLt]
  have := (hstep 0).trans ((hstep 1).trans ((hstep 2).trans (hstep 3)))
  simpa [h0', h0'', h4, h4'] using this

theorem norm_quaternionUnit (i : Fin 4) : ‖quaternionUnit i‖ = 1 := by
  rw [norm_eq_sqrt_real_inner, Quaternion.inner_self, Quaternion.normSq_def']
  fin_cases i <;> simp [quaternionUnit]

/-- **The kernel flux through a small cube is bounded independently of its size**:
`|∫_{∂C} g₁(u − x) dσ_u w(u)| ≤ (32/π²) sup_C |w|` for the cube `C = [x − r, x + r]`. -/
theorem norm_quaternionBoxFluxMul_kernel_cube_le {x : EuclideanPoint 4} {r : ℝ} (hr : 0 < r)
    {w : EuclideanPoint 4 → ℍ} {M : ℝ}
    (hw : ∀ u ∈ Icc (fun i => x i - r) (fun i => x i + r), ‖w u‖ ≤ M) :
    ‖quaternionBoxFluxMul (fun i => x i - r) (fun i => x i + r)
      (fun u => quaternionKernel 1 (u - x)) w‖ ≤ 32 / Real.pi ^ 2 * M := by
  set a : EuclideanPoint 4 := fun i => x i - r
  set b : EuclideanPoint 4 := fun i => x i + r
  have hab : a ≤ b := fun i => by simp only [a, b]; linarith
  have hpi : 0 < Real.pi := Real.pi_pos
  have hvol : ∀ i : Fin 4, volume.real (Icc (a ∘ i.succAbove) (b ∘ i.succAbove)) = (2 * r) ^ 3 := by
    intro i
    rw [Measure.real, Real.volume_Icc_pi, ENNReal.toReal_prod]
    simp only [Function.comp_apply, a, b]
    rw [Finset.prod_congr rfl fun j _ => by
      rw [show x (i.succAbove j) + r - (x (i.succAbove j) - r) = 2 * r by ring,
        ENNReal.toReal_ofReal (by linarith)]]
    simp
  have face : ∀ (i : Fin 4) (c : ℝ), (c = x i - r ∨ c = x i + r) →
      ‖∫ y in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
        quaternionKernel 1 (i.insertNth c y - x) * quaternionUnit i * w (i.insertNth c y)‖ ≤
        4 / Real.pi ^ 2 * M := by
    intro i c hc
    have hcI : c ∈ Icc (a i) (b i) := by
      rcases hc with rfl | rfl <;> constructor <;> simp only [a, b] <;> linarith
    have hbound : ∀ y ∈ Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
        ‖quaternionKernel 1 (i.insertNth c y - x) * quaternionUnit i * w (i.insertNth c y)‖ ≤
          (2 * Real.pi ^ 2)⁻¹ * (r ^ 3)⁻¹ * M := by
      intro y hy
      have hu := insertNth_mem_Icc i hcI hy
      have hr3 : r ≤ euclideanNorm (i.insertNth c y - x) := by
        have := abs_apply_le_euclideanNorm (i.insertNth c y - x) i
        simp only [Pi.sub_apply, Fin.insertNth_apply_same] at this
        rcases hc with rfl | rfl
        · rw [show x i - r - x i = -r by ring, abs_neg, abs_of_pos hr] at this; exact this
        · rw [show x i + r - x i = r by ring, abs_of_pos hr] at this; exact this
      rw [norm_mul, norm_mul, norm_quaternionUnit, mul_one, norm_quaternionKernel_one]
      refine mul_le_mul (mul_le_mul_of_nonneg_left ?_ (by positivity)) (hw _ hu) (norm_nonneg _)
        (by positivity)
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hr.le hr3 3)
    have hM : 0 ≤ M := (norm_nonneg _).trans (hw x ⟨fun i => by simp only [a]; linarith,
      fun i => by simp only [b]; linarith⟩)
    refine (norm_setIntegral_le_of_norm_le_const (by
      rw [Real.volume_Icc_pi]; exact ENNReal.prod_lt_top fun _ _ => ENNReal.ofReal_lt_top)
      hbound).trans (le_of_eq ?_)
    rw [hvol]
    field_simp
    ring
  unfold quaternionBoxFluxMul
  calc _ ≤ ∑ i : Fin 4, (4 / Real.pi ^ 2 * M + 4 / Real.pi ^ 2 * M) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
          (norm_sub_le _ _).trans (add_le_add (face i _ (Or.inr rfl)) (face i _ (Or.inl rfl))))
    _ = 32 / Real.pi ^ 2 * M := by simp; ring

/-- `∫ φ q = (∫ φ) q` in `ℍ`. -/
theorem integral_quaternion_mul_right {α : Type*} [MeasurableSpace α] {μ : Measure α} (q : ℍ)
    {φ : α → ℍ} (hφ : Integrable φ μ) : ∫ y, φ y * q ∂μ = (∫ y, φ y ∂μ) * q :=
  ((ContinuousLinearMap.mul ℝ ℍ).flip q).integral_comp_comm hφ

/-- `∫_{∂I} h dσ (f − c) = ∫_{∂I} h dσ f − (∫_{∂I} h dσ) c` for `h`, `f` continuous on the faces. -/
theorem quaternionBoxFluxMul_sub_const {a b : EuclideanPoint 4} {h f : EuclideanPoint 4 → ℍ}
    {T : Set (EuclideanPoint 4)} (hh : ContinuousOn h T) (hf : ContinuousOn f T)
    (hT : ∀ i : Fin 4, ∀ c ∈ ({a i, b i} : Set ℝ), ∀ y ∈ Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
      i.insertNth c y ∈ T) (c : ℍ) :
    quaternionBoxFluxMul a b h (fun u => f u - c) =
      quaternionBoxFluxMul a b h f - quaternionBoxFluxMul a b h (fun _ => 1) * c := by
  have hint : ∀ (g : EuclideanPoint 4 → ℍ), ContinuousOn g T → ∀ i : Fin 4, ∀ c' ∈ ({a i, b i} : Set ℝ),
      IntegrableOn (fun x => h (i.insertNth c' x) * quaternionUnit i * g (i.insertNth c' x))
        (Icc (a ∘ i.succAbove) (b ∘ i.succAbove)) :=
    fun g hg i c' hc' => (((hh.mul continuousOn_const).mul hg).comp
      (continuous_const.finInsertNth i continuous_id).continuousOn fun y hy => hT i c' hc' y hy
      ).integrableOn_compact isCompact_Icc
  have h1 := hint _ hf
  have h2 := hint (fun _ => c) continuousOn_const
  have h3 : ∀ i : Fin 4, ∀ c' ∈ ({a i, b i} : Set ℝ),
      IntegrableOn (fun x => h (i.insertNth c' x) * quaternionUnit i)
        (Icc (a ∘ i.succAbove) (b ∘ i.succAbove)) := fun i c' hc' => by
    simpa using hint (fun _ => 1) continuousOn_const i c' hc'
  simp only [quaternionBoxFluxMul, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [mul_sub, mul_one]
  rw [integral_sub (h1 i _ (Or.inr rfl)) (h2 i _ (Or.inr rfl)),
    integral_sub (h1 i _ (Or.inl rfl)) (h2 i _ (Or.inl rfl)), sub_mul,
    integral_quaternion_mul_right c (h3 i _ (Or.inr rfl)),
    integral_quaternion_mul_right c (h3 i _ (Or.inl rfl))]
  abel

/-- A point strictly inside a box is in its interior. -/
theorem mem_interior_Icc_of_lt {a b x : EuclideanPoint 4} (h : ∀ i, a i < x i ∧ x i < b i) :
    x ∈ interior (Icc a b) := by
  refine interior_maximal (t := Set.pi univ fun i => Ioo (a i) (b i))
    (fun y (hy : y ∈ Set.pi univ fun i => Ioo (a i) (b i)) => show y ∈ Icc a b from
      ⟨fun i => (hy i (mem_univ i)).1.le, fun i => (hy i (mem_univ i)).2.le⟩)
    (isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo) fun i _ => h i

/-- **The kernel flux reproduces the function**: if `∫_{∂J} g₁(u − x) dσ_u h(u) = 0` for the boxes
`J ⊆ [a, b]` avoiding `x`, a point strictly inside, and `h` is continuous on `[a, b]`, then
`∫_{∂[a,b]} g₁(u − x) dσ_u h(u) = h(x)`. -/
theorem quaternionBoxFluxMul_kernel_eq_of_vanish {a b x : EuclideanPoint 4}
    (hx : ∀ i, a i < x i ∧ x i < b i) {h : EuclideanPoint 4 → ℍ} (hh : ContinuousOn h (Icc a b))
    (h0 : ∀ p q, p ≤ q → Icc p q ⊆ Icc a b → x ∉ Icc p q →
      quaternionBoxFluxMul p q (fun u => quaternionKernel 1 (u - x)) h = 0) :
    quaternionBoxFluxMul a b (fun u => quaternionKernel 1 (u - x)) h = h x := by
  have hK : ContinuousOn (fun u => quaternionKernel 1 (u - x)) (Icc a b \ {x}) :=
    (contDiffOn_quaternionKernel_sub 1 x).continuousOn.mono fun u hu => hu.2
  have hpi : 0 < Real.pi := Real.pi_pos
  -- the flux through every small cube
  obtain ⟨ρ, hρ, hρx⟩ : ∃ ρ > 0, ∀ i, a i < x i - ρ ∧ x i + ρ < b i := by
    refine ⟨(Finset.univ.inf' Finset.univ_nonempty fun i => min (x i - a i) (b i - x i)) / 2,
      by
        refine half_pos ((Finset.lt_inf'_iff _).2 fun i _ => lt_min ?_ ?_)
        · linarith [hx i]
        · linarith [hx i], fun i => ?_⟩
    have hi := Finset.inf'_le (fun i => min (x i - a i) (b i - x i)) (Finset.mem_univ i)
    have hpos : 0 < Finset.univ.inf' Finset.univ_nonempty fun i => min (x i - a i) (b i - x i) :=
      (Finset.lt_inf'_iff _).2 fun i _ => lt_min (by linarith [hx i]) (by linarith [hx i])
    constructor <;> linarith [min_le_left (x i - a i) (b i - x i), min_le_right (x i - a i) (b i - x i)]
  have hcube : ∀ r, 0 < r → r ≤ ρ →
      quaternionBoxFluxMul a b (fun u => quaternionKernel 1 (u - x)) h - h x =
        quaternionBoxFluxMul (fun i => x i - r) (fun i => x i + r)
          (fun u => quaternionKernel 1 (u - x)) (fun u => h u - h x) := by
    intro r hr hrρ
    have hcr : ∀ i, a i < x i - r ∧ x i + r < b i := fun i => by
      constructor <;> linarith [hρx i]
    have hsubC : Icc (fun i => x i - r) (fun i => x i + r) ⊆ Icc a b :=
      Icc_subset_Icc (fun i => (hcr i).1.le) (fun i => (hcr i).2.le)
    have hTC : ∀ i : Fin 4, ∀ c ∈ ({(fun i => x i - r) i, (fun i => x i + r) i} : Set ℝ),
        ∀ y ∈ Icc ((fun i => x i - r) ∘ i.succAbove) ((fun i => x i + r) ∘ i.succAbove),
        i.insertNth c y ∈ Icc a b \ {x} := fun i c hc y hy =>
      insertNth_mem_Icc_diff hsubC (fun i => ne_of_lt (by linarith)) (fun i => ne_of_gt (by linarith))
        i c hc y hy (by linarith)
    have hone : quaternionBoxFluxMul (fun i => x i - r) (fun i => x i + r)
        (fun u => quaternionKernel 1 (u - x)) (fun _ => 1) = 1 := by
      have := eq_quaternionBoxFluxMul_kernel_sub_integral
        (mem_interior_Icc_of_lt (a := fun i => x i - r) (b := fun i => x i + r)
          fun i => ⟨show x i - r < x i by linarith, show x i < x i + r by linarith⟩)
        (contDiff_const (c := (1 : ℍ)))
      have hD : ∀ y, quaternionDirac (fun _ : EuclideanPoint 4 => (1 : ℍ)) y = 0 := fun y => by
        simp [quaternionDirac, quaternionPartial]
      simp only [hD, mul_zero, integral_zero, sub_zero] at this
      exact this.symm
    rw [quaternionBoxFluxMul_eq_cube hK (hh.mono sdiff_subset) h0 hr hcr,
      quaternionBoxFluxMul_sub_const hK (hh.mono sdiff_subset) hTC, hone, one_mul]
  -- the limit
  have hle : ∀ ε > 0, ‖quaternionBoxFluxMul a b (fun u => quaternionKernel 1 (u - x)) h - h x‖ ≤
      32 / Real.pi ^ 2 * ε := by
    intro ε hε
    have hxI : x ∈ Icc a b := ⟨fun i => (hx i).1.le, fun i => (hx i).2.le⟩
    obtain ⟨δ, hδ, hδh⟩ := Metric.continuousWithinAt_iff.1 (hh x hxI) ε hε
    set r := min (δ / 2) ρ
    have hr : 0 < r := lt_min (by linarith) hρ
    rw [hcube r hr (min_le_right _ _)]
    refine norm_quaternionBoxFluxMul_kernel_cube_le hr fun u hu => ?_
    have huI : u ∈ Icc a b := Icc_subset_Icc (fun i => by linarith [hρx i, min_le_right (δ / 2) ρ])
      (fun i => by linarith [hρx i, min_le_right (δ / 2) ρ]) hu
    have hd : dist u x < δ := by
      refine lt_of_le_of_lt ((dist_pi_le_iff hr.le).2 fun i => ?_) (lt_of_le_of_lt (min_le_left _ _)
        (by linarith))
      rw [Real.dist_eq, abs_le]
      constructor <;> linarith [hu.1 i, hu.2 i]
    exact (hδh huI hd).le.trans_eq' (by rw [dist_eq_norm])
  have h0' : ‖quaternionBoxFluxMul a b (fun u => quaternionKernel 1 (u - x)) h - h x‖ ≤ 0 := by
    refine le_of_forall_pos_lt_add fun ε hε => ?_
    have := hle (ε * Real.pi ^ 2 / 64) (by positivity)
    have h32 : 32 / Real.pi ^ 2 * (ε * Real.pi ^ 2 / 64) = ε / 2 := by field_simp; ring
    linarith
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h0')

/-- **Fubini for two face integrals**: `∫_{y'} c ∫_y F(y, y') w(y) = ∫_y (∫_{y'} c F(y, y')) w(y)`
for `F` continuous on `R × R'` and `w` on `R`, both compact. -/
theorem integral_mul_integral_swap {R R' : Set (Fin 3 → ℝ)} (hR : IsCompact R) (hR' : IsCompact R')
    {F : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℍ} (hF : ContinuousOn (Function.uncurry F) (R ×ˢ R'))
    {w : (Fin 3 → ℝ) → ℍ} (hw : ContinuousOn w R) (c : ℍ) :
    ∫ y' in R', c * ∫ y in R, F y y' * w y = ∫ y in R, (∫ y' in R', c * F y y') * w y := by
  have hc : ContinuousOn (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) => c * F p.1 p.2 * w p.1) (R ×ˢ R') :=
    (continuousOn_const.mul hF).mul (hw.comp continuous_fst.continuousOn fun p hp => hp.1)
  have hint : Integrable (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) => c * F p.1 p.2 * w p.1)
      ((volume.restrict R).prod (volume.restrict R')) := by
    rw [Measure.prod_restrict]
    exact hc.integrableOn_compact (hR.prod hR')
  have hF1 : ∀ y' ∈ R', Integrable (fun y => F y y' * w y) (volume.restrict R) := fun y' hy' =>
    ((hF.comp (continuous_id.prodMk continuous_const).continuousOn fun y hy => ⟨hy, hy'⟩).mul hw
      ).integrableOn_compact hR
  have hF2 : ∀ y ∈ R, Integrable (fun y' => c * F y y') (volume.restrict R') := fun y hy =>
    (continuousOn_const.mul (hF.comp (continuous_const.prodMk continuous_id).continuousOn
      fun y' hy' => ⟨hy, hy'⟩)).integrableOn_compact hR'
  calc ∫ y' in R', c * ∫ y in R, F y y' * w y
      = ∫ y' in R', ∫ y in R, c * F y y' * w y := by
        refine setIntegral_congr_fun hR'.measurableSet fun y' hy' => ?_
        rw [← integral_quaternion_mul_left c (hF1 y' hy')]
        simp only [mul_assoc]
    _ = ∫ y in R, ∫ y' in R', c * F y y' * w y := (integral_integral_swap hint).symm
    _ = ∫ y in R, (∫ y' in R', c * F y y') * w y := by
        refine setIntegral_congr_fun hR.measurableSet fun y hy => ?_
        rw [integral_quaternion_mul_right (w y) (hF2 y hy)]

/-- The `y'`-integrability in `integral_mul_integral_swap`. -/
theorem integrableOn_mul_integral {R R' : Set (Fin 3 → ℝ)} (hR : IsCompact R) (hR' : IsCompact R')
    {F : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℍ} (hF : ContinuousOn (Function.uncurry F) (R ×ˢ R'))
    {w : (Fin 3 → ℝ) → ℍ} (hw : ContinuousOn w R) (c : ℍ) :
    IntegrableOn (fun y' => c * ∫ y in R, F y y' * w y) R' := by
  have hc : ContinuousOn (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) => c * (F p.1 p.2 * w p.1)) (R ×ˢ R') :=
    continuousOn_const.mul (hF.mul (hw.comp continuous_fst.continuousOn fun p hp => hp.1))
  have hint : Integrable (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) => c * (F p.1 p.2 * w p.1))
      ((volume.restrict R).prod (volume.restrict R')) := by
    rw [Measure.prod_restrict]
    exact hc.integrableOn_compact (hR.prod hR')
  refine hint.integral_prod_right.congr ((ae_restrict_iff' hR'.measurableSet).2
    (Eventually.of_forall fun y' hy' => ?_))
  exact integral_quaternion_mul_left c (((hF.comp (continuous_id.prodMk continuous_const).continuousOn
    fun y hy => ⟨hy, hy'⟩).mul hw).integrableOn_compact (μ := volume) hR)

/-- The `y`-integrability in `integral_mul_integral_swap`. -/
theorem integrableOn_integral_mul {R R' : Set (Fin 3 → ℝ)} (hR : IsCompact R) (hR' : IsCompact R')
    {F : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℍ} (hF : ContinuousOn (Function.uncurry F) (R ×ˢ R'))
    {w : (Fin 3 → ℝ) → ℍ} (hw : ContinuousOn w R) (c : ℍ) :
    IntegrableOn (fun y => (∫ y' in R', c * F y y') * w y) R := by
  have hc : ContinuousOn (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) => c * F p.1 p.2 * w p.1) (R ×ˢ R') :=
    (continuousOn_const.mul hF).mul (hw.comp continuous_fst.continuousOn fun p hp => hp.1)
  have hint : Integrable (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) => c * F p.1 p.2 * w p.1)
      ((volume.restrict R).prod (volume.restrict R')) := by
    rw [Measure.prod_restrict]
    exact hc.integrableOn_compact (hR.prod hR')
  refine hint.integral_prod_left.congr ((ae_restrict_iff' hR.measurableSet).2
    (Eventually.of_forall fun y hy => ?_))
  show ∫ y' in R', c * F y y' * w y = (∫ y' in R', c * F y y') * w y
  have hi : IntegrableOn (fun y' => c * F y y') R' :=
    ((continuousOn_const (c := c)).mul (hF.comp (continuous_const.prodMk continuous_id).continuousOn
      fun y' hy' => ⟨hy, hy'⟩)).integrableOn_compact hR'
  exact integral_quaternion_mul_right (w y) hi

/-- **Fubini for two box fluxes**: `∫_{∂J'} dσ_x ∫_{∂J} K(u, x) dσ_u h(u) =
∫_{∂J} (∫_{∂J'} dσ_x K(u, x)) dσ_u h(u)` for `K` continuous on the products of faces. -/
theorem quaternionBoxFlux_quaternionBoxFluxMul_swap {a b a' b' : EuclideanPoint 4}
    {K : EuclideanPoint 4 → EuclideanPoint 4 → ℍ} {h : EuclideanPoint 4 → ℍ}
    (hK : ∀ i : Fin 4, ∀ c ∈ ({a i, b i} : Set ℝ), ∀ l : Fin 4, ∀ c' ∈ ({a' l, b' l} : Set ℝ),
      ContinuousOn (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) => K (i.insertNth c p.1) (l.insertNth c' p.2))
        (Icc (a ∘ i.succAbove) (b ∘ i.succAbove) ×ˢ Icc (a' ∘ l.succAbove) (b' ∘ l.succAbove)))
    (hh : ∀ i : Fin 4, ∀ c ∈ ({a i, b i} : Set ℝ),
      ContinuousOn (fun y => h (i.insertNth c y)) (Icc (a ∘ i.succAbove) (b ∘ i.succAbove))) :
    quaternionBoxFlux a' b' (fun x => quaternionBoxFluxMul a b (fun u => K u x) h) =
      quaternionBoxFluxMul a b (fun u => quaternionBoxFlux a' b' (K u)) h := by
  set R : Fin 4 → Set (Fin 3 → ℝ) := fun i => Icc (a ∘ i.succAbove) (b ∘ i.succAbove)
  set R' : Fin 4 → Set (Fin 3 → ℝ) := fun l => Icc (a' ∘ l.succAbove) (b' ∘ l.succAbove)
  -- the four-fold terms
  set T : Fin 4 → ℝ → Fin 4 → ℝ → ℍ := fun i c l c' =>
    ∫ y in R i, (∫ y' in R' l, quaternionUnit l * K (i.insertNth c y) (l.insertNth c' y')) *
      (quaternionUnit i * h (i.insertNth c y))
  have hw : ∀ i, ∀ c ∈ ({a i, b i} : Set ℝ),
      ContinuousOn (fun y => quaternionUnit i * h (i.insertNth c y)) (R i) := fun i c hc =>
    continuousOn_const.mul (hh i c hc)
  have hF : ∀ i, ∀ c ∈ ({a i, b i} : Set ℝ), ∀ l, ∀ c' ∈ ({a' l, b' l} : Set ℝ),
      ContinuousOn (Function.uncurry fun y y' => K (i.insertNth c y) (l.insertNth c' y'))
        (R i ×ˢ R' l) := hK
  have hL : ∀ i, ∀ c ∈ ({a i, b i} : Set ℝ), ∀ l, ∀ c' ∈ ({a' l, b' l} : Set ℝ),
      ∫ y' in R' l, quaternionUnit l * ∫ y in R i,
        K (i.insertNth c y) (l.insertNth c' y') * quaternionUnit i * h (i.insertNth c y) =
        T i c l c' := fun i c hc l c' hc' => by
    simp only [mul_assoc]
    exact integral_mul_integral_swap isCompact_Icc isCompact_Icc (hF i c hc l c' hc') (hw i c hc) _
  have hIA : ∀ i, ∀ c ∈ ({a i, b i} : Set ℝ), ∀ l, ∀ c' ∈ ({a' l, b' l} : Set ℝ),
      IntegrableOn (fun y' => quaternionUnit l * ∫ y in R i,
        K (i.insertNth c y) (l.insertNth c' y') * quaternionUnit i * h (i.insertNth c y)) (R' l) :=
    fun i c hc l c' hc' => by
      simp only [mul_assoc]
      exact integrableOn_mul_integral isCompact_Icc isCompact_Icc (hF i c hc l c' hc') (hw i c hc) _
  have hIB : ∀ i, ∀ c ∈ ({a i, b i} : Set ℝ), ∀ l, ∀ c' ∈ ({a' l, b' l} : Set ℝ),
      IntegrableOn (fun y => (∫ y' in R' l, quaternionUnit l * K (i.insertNth c y) (l.insertNth c' y')) *
        (quaternionUnit i * h (i.insertNth c y))) (R i) :=
    fun i c hc l c' hc' =>
      integrableOn_integral_mul isCompact_Icc isCompact_Icc (hF i c hc l c' hc') (hw i c hc) _
  -- the left side
  have hLHS : quaternionBoxFlux a' b' (fun x => quaternionBoxFluxMul a b (fun u => K u x) h) =
      ∑ l, ((∑ i, (T i (b i) l (b' l) - T i (a i) l (b' l))) -
        ∑ i, (T i (b i) l (a' l) - T i (a i) l (a' l))) := by
    unfold quaternionBoxFlux
    unfold quaternionBoxFluxMul
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [one_mul, Finset.mul_sum, mul_sub]
    congr 1 <;>
    · rw [integral_finsetSum]
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [integral_sub (hIA i _ (Or.inr rfl) l _ (by simp)) (hIA i _ (Or.inl rfl) l _ (by simp)),
          hL i _ (Or.inr rfl) l _ (by simp), hL i _ (Or.inl rfl) l _ (by simp)]
      · exact fun i _ => (hIA i _ (Or.inr rfl) l _ (by simp)).sub (hIA i _ (Or.inl rfl) l _ (by simp))
  -- the right side
  have hRHS : quaternionBoxFluxMul a b (fun u => quaternionBoxFlux a' b' (K u)) h =
      ∑ i, ((∑ l, (T i (b i) l (b' l) - T i (b i) l (a' l))) -
        ∑ l, (T i (a i) l (b' l) - T i (a i) l (a' l))) := by
    unfold quaternionBoxFlux
    unfold quaternionBoxFluxMul
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [one_mul, mul_assoc, Finset.sum_mul, sub_mul]
    congr 1 <;>
    · rw [integral_finsetSum]
      · refine Finset.sum_congr rfl fun l _ => ?_
        rw [integral_sub (hIB i _ (by simp) l _ (Or.inr rfl)) (hIB i _ (by simp) l _ (Or.inl rfl))]
      · exact fun l _ => (hIB i _ (by simp) l _ (Or.inr rfl)).sub (hIB i _ (by simp) l _ (Or.inl rfl))
  rw [hLHS, hRHS]
  simp only [Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun l i => T i (b i) l (b' l)), Finset.sum_comm (f := fun l i => T i (a i) l (b' l)),
    Finset.sum_comm (f := fun l i => T i (b i) l (a' l)), Finset.sum_comm (f := fun l i => T i (a i) l (a' l))]
  abel

/-- `x ↦ g₁(u − x)` is left monogenic off `u`. -/
theorem quaternionDirac_quaternionKernel_one_const_sub {u x : EuclideanPoint 4} (hx : x ≠ u) :
    quaternionDirac (fun y => quaternionKernel 1 (u - y)) x = 0 := by
  have h := quaternionDirac_neg_quaternionKernel_one_const_sub (x := x) (y := u)
    (sub_ne_zero.2 (Ne.symm hx))
  have hfd : fderiv ℝ (fun y => quaternionKernel 1 (u - y)) x =
      -fderiv ℝ (fun y => -quaternionKernel 1 (u - y)) x := by
    rw [← fderiv_neg]
    congr 1
    funext y
    simp
  simp only [quaternionDirac, quaternionPartial] at h ⊢
  rw [hfd]
  simp only [neg_apply]
  rw [show ∀ p q r s : ℍ, -p + ⟨0, 1, 0, 0⟩ * -q + ⟨0, 0, 1, 0⟩ * -r + ⟨0, 0, 0, 1⟩ * -s =
    -(p + ⟨0, 1, 0, 0⟩ * q + ⟨0, 0, 1, 0⟩ * r + ⟨0, 0, 0, 1⟩ * s) from fun p q r s => by noncomm_ring,
    h, neg_zero]

/-- **Morera's theorem with the Cauchy kernel**, [BraMor, Proposition 4.2] for `k = 1`: `h`
continuous in `Ω` with `∫_{∂J} g₁(u − x) dσ_u h(u) = 0` for every `x ∈ Ω` and box `J ⊆ Ω ∖ {x}` is
smooth and left monogenic. -/
theorem contDiffOn_and_quaternionDirac_eqOn_zero_of_kernel_flux {Ω : Set (EuclideanPoint 4)}
    (hΩ : IsOpen Ω) {h : EuclideanPoint 4 → ℍ} (hc : ContinuousOn h Ω)
    (hJ : ∀ x ∈ Ω, ∀ p q, p ≤ q → Icc p q ⊆ Ω \ {x} →
      quaternionBoxFluxMul p q (fun u => quaternionKernel 1 (u - x)) h = 0) :
    ContDiffOn ℝ ∞ h Ω ∧ EqOn (quaternionDirac h) 0 Ω := by
  refine quaternion_morera hΩ hc fun a' b' hab' hsub' => ?_
  obtain ⟨δ, hδ, hthick⟩ := isCompact_Icc.exists_cthickening_subset_open hΩ hsub'
  set a : EuclideanPoint 4 := fun i => a' i - δ
  set b : EuclideanPoint 4 := fun i => b' i + δ
  have hab : a ≤ b := fun i => by simp only [a, b]; linarith [hab' i]
  have hbox : Icc a b ⊆ Ω := fun y hy => hthick (Metric.mem_cthickening_of_dist_le y
    (fun i => max (a' i) (min (y i) (b' i))) δ _
    ⟨fun i => le_max_left _ _, fun i => max_le (hab' i) (min_le_right _ _)⟩
    ((dist_pi_le_iff hδ.le).2 fun i => by
      rw [Real.dist_eq, abs_le]
      have h1 := hy.1 i; have h2 := hy.2 i
      simp only [a, b] at h1 h2
      constructor
      · rcases le_total (a' i) (min (y i) (b' i)) with h | h
        · rw [max_eq_right h]; rcases le_total (y i) (b' i) with h' | h'
          · rw [min_eq_left h']; linarith
          · rw [min_eq_right h']; linarith
        · rw [max_eq_left h]; linarith [min_le_left (y i) (b' i)]
      · rcases le_total (a' i) (min (y i) (b' i)) with h | h
        · rw [max_eq_right h]; rcases le_total (y i) (b' i) with h' | h'
          · rw [min_eq_left h']; linarith
          · rw [min_eq_right h']; linarith
        · rw [max_eq_left h]
          rcases min_le_iff.1 h with h' | h' <;> linarith [hab' i]))
  -- `h` is its own kernel flux over `[a, b]` on `[a', b']`
  have hrep : ∀ x ∈ Icc a' b', h x = quaternionBoxFluxMul a b
      (fun u => quaternionKernel 1 (u - x)) h := fun x hx =>
    (quaternionBoxFluxMul_kernel_eq_of_vanish (fun i => ⟨by simp only [a]; linarith [hx.1 i],
      by simp only [b]; linarith [hx.2 i]⟩) (hc.mono hbox) fun p q hpq hpqs hxpq =>
      hJ x (hbox ⟨fun i => by simp only [a]; linarith [hx.1 i],
        fun i => by simp only [b]; linarith [hx.2 i]⟩) p q hpq
        fun y hy => ⟨hbox (hpqs hy), fun h' => hxpq (h' ▸ hy)⟩).symm
  -- the faces of `[a, b]` avoid `[a', b']`
  have hface : ∀ i : Fin 4, ∀ c ∈ ({a i, b i} : Set ℝ), ∀ y, ∀ x ∈ Icc a' b', i.insertNth c y ≠ x := by
    intro i c hc y x hx he
    have := congrFun he i
    simp only [Fin.insertNth_apply_same] at this
    rcases hc with rfl | rfl
    · simp only [a] at this; linarith [hx.1 i]
    · simp only [b] at this; linarith [hx.2 i]
  have hK : ∀ i : Fin 4, ∀ c ∈ ({a i, b i} : Set ℝ), ∀ l : Fin 4, ∀ c' ∈ ({a' l, b' l} : Set ℝ),
      ContinuousOn (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) =>
          quaternionKernel 1 (i.insertNth c p.1 - l.insertNth c' p.2))
        (Icc (a ∘ i.succAbove) (b ∘ i.succAbove) ×ˢ Icc (a' ∘ l.succAbove) (b' ∘ l.succAbove)) := by
    intro i c hc l c' hc' 
    refine (contDiffOn_quaternionKernel 1).continuousOn.comp (Continuous.continuousOn (by fun_prop))
      fun p hp => sub_ne_zero.2 (hface i c hc p.1 _ ?_)
    have hc'' : c' ∈ Icc (a' l) (b' l) := by
      rcases hc' with rfl | rfl
      · exact ⟨le_rfl, hab' l⟩
      · exact ⟨hab' l, le_rfl⟩
    exact insertNth_mem_Icc l hc'' hp.2
  have hh : ∀ i : Fin 4, ∀ c ∈ ({a i, b i} : Set ℝ),
      ContinuousOn (fun y => h (i.insertNth c y)) (Icc (a ∘ i.succAbove) (b ∘ i.succAbove)) := by
    intro i c hcm
    have hc'' : c ∈ Icc (a i) (b i) := by
      rcases hcm with rfl | rfl
      · exact ⟨le_rfl, hab i⟩
      · exact ⟨hab i, le_rfl⟩
    exact (hc.mono hbox).comp (Continuous.continuousOn
      (f := fun y : Fin 3 → ℝ => (i.insertNth c y : EuclideanPoint 4)) (by fun_prop))
      fun y hy => insertNth_mem_Icc i hc'' hy
  have h1 : quaternionBoxFlux a' b' h = quaternionBoxFlux a' b' (fun x => quaternionBoxFluxMul a b
      (fun u => (fun u x => quaternionKernel 1 (u - x)) u x) h) :=
    quaternionBoxFluxMul_congr_right (h := fun _ => 1) hab' hrep
  rw [h1, quaternionBoxFlux_quaternionBoxFluxMul_swap hK hh]
  -- the inner fluxes vanish: `x ↦ g₁(u − x)` is monogenic on `[a', b']`
  have h0 : quaternionBoxFluxMul a b (fun u => quaternionBoxFlux a' b' fun x =>
      quaternionKernel 1 (u - x)) h = quaternionBoxFluxMul a b (fun _ => 0) h := by
    refine quaternionBoxFluxMul_congr_faces fun i c hc z => ⟨?_, rfl⟩
    have hU : Icc a' b' ⊆ {x | x ≠ i.insertNth c z} := fun x hx h' =>
      hface i c (by rcases hc with rfl | rfl <;> simp) z x hx h'.symm
    refine quaternionBoxFlux_eq_zero hab' isOpen_ne hU ?_ fun x hx =>
      quaternionDirac_quaternionKernel_one_const_sub hx
    exact (((contDiffOn_quaternionKernel 1).comp (contDiff_const.sub contDiff_id).contDiffOn
      fun x hx => sub_ne_zero.2 (Ne.symm hx)).of_le (by exact_mod_cast le_top))
  rw [h0]
  simp [quaternionBoxFluxMul]

/-- **[BraMor, Proposition 4.2]**: `f ∈ C_{k−1}(Ω)` with
`∑_{j<k} (−1)ʲ ∫_{∂J} g_{j+1}(u − x) dσ_u Dʲf(u) = 0` for every `x ∈ Ω` and box `J ⊆ Ω ∖ {x}` is
left `(k)`-monogenic in `Ω`. -/
theorem quaternionDirac_iterate_eqOn_zero_of_kernel_flux {k : ℕ} (hk : 0 < k)
    {Ω : Set (EuclideanPoint 4)} (hΩ : IsOpen Ω) {f : EuclideanPoint 4 → ℍ}
    (hf : ContDiffOn ℝ (k - 1 : ℕ) f Ω)
    (hJ : ∀ x ∈ Ω, ∀ a b, a ≤ b → Icc a b ⊆ Ω \ {x} →
      ∑ j ∈ Finset.range k, (-1 : ℝ) ^ j •
        quaternionBoxFluxMul a b (fun u => quaternionKernel (j + 1) (u - x))
          (quaternionDirac^[j] f) = 0) :
    ContDiffOn ℝ k f Ω ∧ EqOn (quaternionDirac^[k] f) 0 Ω := by
  have hcont : ∀ j < k, ContinuousOn (quaternionDirac^[j] f) Ω := fun j hj =>
    (contDiffOn_quaternionDirac_iterate (m := 0) j hΩ (hf.of_le (by norm_cast; omega))).continuousOn
  have hext : IsQuaternionExtendedMonogenic k (fun j => quaternionDirac^[j] f) Ω := by
    refine ⟨fun j hj a b hab hsub i => ⟨?_, ?_⟩, hJ⟩
    · exact integrableOn_face (n := 3) ((hcont j hj).mono hsub) i ⟨hab i, le_rfl⟩
    · exact integrableOn_face (n := 3) ((hcont j hj).mono hsub) i ⟨le_rfl, hab i⟩
  have h1 := hext.shift hΩ (m := k - 1) (by omega)
  rw [show k - (k - 1) = 1 by omega] at h1
  obtain ⟨hs, hD⟩ := contDiffOn_and_quaternionDirac_eqOn_zero_of_kernel_flux hΩ
    (hcont (k - 1) (by omega)) fun x hx p q hpq hsub => by
      have := h1.2 x hx p q hpq hsub
      simpa using this
  refine (quaternionDirac_iterate_eqOn_zero_iff_boxFlux hk hΩ).2 ⟨hf, fun a b hab hsub => ?_⟩
  exact quaternionBoxFlux_eq_zero hab hΩ hsub (hs.of_le (by exact_mod_cast le_top)) hD

/-- **[BraMor, Definition 4.1]**, the equivalence it asserts: `f` is left `(k)`-monogenic in `Ω`
iff `f ∈ C_{k−1}(Ω)` and the kernel fluxes vanish on the boxes `J ⊆ Ω ∖ {x}`, `x ∈ Ω`. -/
theorem quaternionDirac_iterate_eqOn_zero_iff_kernel_flux {k : ℕ} (hk : 0 < k)
    {Ω : Set (EuclideanPoint 4)} (hΩ : IsOpen Ω) {f : EuclideanPoint 4 → ℍ} :
    (ContDiffOn ℝ k f Ω ∧ EqOn (quaternionDirac^[k] f) 0 Ω) ↔
      ContDiffOn ℝ (k - 1 : ℕ) f Ω ∧ ∀ x ∈ Ω, ∀ a b, a ≤ b → Icc a b ⊆ Ω \ {x} →
        ∑ j ∈ Finset.range k, (-1 : ℝ) ^ j •
          quaternionBoxFluxMul a b (fun u => quaternionKernel (j + 1) (u - x))
            (quaternionDirac^[j] f) = 0 := by
  constructor
  · rintro ⟨hf, hD⟩
    exact ⟨hf.of_le (by norm_cast; omega), fun x hx a b hab hsub =>
      sum_quaternionBoxFluxMul_kernel_eq_zero hΩ hf hD hab (hsub.trans sdiff_subset)
        fun h => (hsub h).2 rfl⟩
  · rintro ⟨hf, hJ⟩
    exact quaternionDirac_iterate_eqOn_zero_of_kernel_flux hk hΩ hf hJ

end CliffordAnalysis
