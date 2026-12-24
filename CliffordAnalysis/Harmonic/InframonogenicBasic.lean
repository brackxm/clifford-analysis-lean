/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Smooth.Inframonogenic
public import CliffordAnalysis.Harmonic.PolymonogenicRegularity

/-!
# Inframonogenic functions: simple facts

[MPS10, §§1–2, pp. 2–6]: `Cl_{0,m}`-valued `C²` functions `f` on an open `Ω ⊆ ℝᵐ` with
`∂ₓ f ∂ₓ = 0` (`InframonogenicOn`, `Smooth/Inframonogenic.lean`).

* `InframonogenicOn.cliffordSmoothOn` — inframonogenic functions are smooth: `f∂ₓ` is `C¹` and
  monogenic, hence smooth, and `f` is a `C¹` solution of `f∂ₓ = g` with `g` smooth;
* **the four motivations** of p. 3: `InframonogenicOn.harmonic_of_real` (real-valued ones are
  harmonic), `SmoothMonogenicOnNhd.inframonogenicOn`, `SmoothRightMonogenicOnNhd.inframonogenicOn`
  (monogenic ones are inframonogenic), `InframonogenicOn.twoSided_three_monogenic`
  (`∂ₓ³f = 0 = f∂ₓ³`), `InframonogenicOn.biharmonic` (`Δₓ²f = 0`);
* **(1)**: `smoothDirac_smoothRightDirac_generator_mul`,
  `smoothDirac_smoothRightDirac_mul_generator`;
* **Proposition 1**: `InframonogenicOn.exists_eq_mul_position_add`,
  `InframonogenicOn.exists_eq_position_mul_add` — on a connected `Ω`; on a disconnected one the
  printed statement fails (`not_forall_inframonogenicOn_generator_mul_printed`);
* the remarks of p. 3 and p. 5 on products and on `h(x)eⱼ`:
  `inframonogenicOn_coordProduct`, `not_inframonogenicOn_generator_mul_coordProduct`,
  `InframonogenicOn.smoothPartial_smoothDirac_eq_zero_of_real`;
* **Proposition 2**: `SmoothTwoSidedMonogenicOnNhd.inframonogenicOn_smoothPosition`,
  `SmoothTwoSidedMonogenicOnNhd.inframonogenicOn_mul_position`, with the displays of the proof
  (`smoothRightDirac_smoothPosition_apply`, `smoothDirac_smoothRightDirac_smoothPosition`) and the
  harmonicity remark through **(4)**, **(5)** (`smoothLaplacian_smoothPosition`,
  `smoothLaplacian_mul_position`);
* the Almansi remark of p. 6: `smoothDirac_eq_of_eq_add_smoothPosition`,
  `inframonogenicOn_iff_of_eq_add_smoothPosition`, and for polynomials
  `exists_twoSided_of_harmonic_inframonogenic_polynomial`.

## The argument

Every identity is proved for a globally smooth function, where the coordinate derivatives commute
as functions, and moved to an open set by locality: the operators involved only see germs
(`IsGermLocal`), and a function smooth on `Ω` agrees near each point with a globally smooth one
(`CliffordSmoothOn.exists_cliffordSmooth_eventuallyEq`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Set ClassicalAnalysis

open scoped Topology ContDiff

namespace CliffordAnalysis

variable {m : ℕ}

local notation "ιₘ" => CliffordAlgebra.ι (euclideanQuadraticForm m)
local notation "𝐞" j:max => CliffordAlgebra.ι (euclideanQuadraticForm _) (standardBasisVector j)

/-! ### Locality -/

/-- An operator on `Cl_{0,m}`-valued functions **sees only germs**: its value at `x` depends only
on the germ of its argument at `x`. -/
def IsGermLocal (T : (EuclideanPoint m → EuclideanCliffordAlgebra m) →
    EuclideanPoint m → EuclideanCliffordAlgebra m) : Prop :=
  ∀ ⦃f g : EuclideanPoint m → EuclideanCliffordAlgebra m⦄ ⦃x : EuclideanPoint m⦄,
    f =ᶠ[𝓝 x] g → T f x = T g x

namespace IsGermLocal

variable {T U : (EuclideanPoint m → EuclideanCliffordAlgebra m) →
    EuclideanPoint m → EuclideanCliffordAlgebra m}

theorem eventuallyEq (hT : IsGermLocal T) {f g : EuclideanPoint m → EuclideanCliffordAlgebra m}
    {x : EuclideanPoint m} (h : f =ᶠ[𝓝 x] g) : T f =ᶠ[𝓝 x] T g := by
  filter_upwards [h.eventually_nhds] with y hy using hT hy

theorem id : IsGermLocal (m := m) fun f => f := fun _ _ _ h => h.eq_of_nhds

theorem comp (hT : IsGermLocal T) (hU : IsGermLocal U) : IsGermLocal fun f => T (U f) :=
  fun _ _ _ h => hT (hU.eventuallyEq h)

theorem iterate (hT : IsGermLocal T) (k : ℕ) : IsGermLocal fun f => T^[k] f := by
  induction k with
  | zero => exact id
  | succ k ih =>
    simp only [Function.iterate_succ_apply']
    exact hT.comp ih

theorem add (hT : IsGermLocal T) (hU : IsGermLocal U) : IsGermLocal fun f y => T f y + U f y :=
  fun _ _ _ h => by simp only [hT h, hU h]

theorem sub (hT : IsGermLocal T) (hU : IsGermLocal U) : IsGermLocal fun f y => T f y - U f y :=
  fun _ _ _ h => by simp only [hT h, hU h]

theorem mul_left (hT : IsGermLocal T) (a : EuclideanPoint m → EuclideanCliffordAlgebra m) :
    IsGermLocal fun f y => a y * T f y :=
  fun _ _ _ h => by simp only [hT h]

theorem mul_right (hT : IsGermLocal T) (a : EuclideanPoint m → EuclideanCliffordAlgebra m) :
    IsGermLocal fun f y => T f y * a y :=
  fun _ _ _ h => by simp only [hT h]

theorem smul (hT : IsGermLocal T) (c : ℝ) : IsGermLocal fun f y => c • T f y :=
  fun _ _ _ h => by simp only [hT h]

theorem const_mul (a : EuclideanCliffordAlgebra m) : IsGermLocal fun f y => a * f y :=
  id.mul_left fun _ => a

theorem mul_const (a : EuclideanCliffordAlgebra m) : IsGermLocal fun f y => f y * a :=
  id.mul_right fun _ => a

theorem smoothPartial (i : Fin m) : IsGermLocal (CliffordAnalysis.smoothPartial i) :=
  fun _ _ _ h => smoothPartial_congr_of_eventuallyEq i h

theorem smoothDirac : IsGermLocal (m := m) CliffordAnalysis.smoothDirac :=
  fun _ _ _ h => smoothDirac_congr_of_eventuallyEq h

theorem smoothRightDirac : IsGermLocal (m := m) CliffordAnalysis.smoothRightDirac :=
  fun _ _ _ h => Finset.sum_congr rfl fun i _ => by rw [smoothPartial_congr_of_eventuallyEq i h]

theorem smoothLaplacian : IsGermLocal (m := m) CliffordAnalysis.smoothLaplacian :=
  fun _ _ _ h => smoothLaplacian_congr_of_eventuallyEq h

theorem smoothEuler : IsGermLocal (m := m) CliffordAnalysis.smoothEuler :=
  fun _ _ _ h => smoothEuler_congr_of_eventuallyEq h

/-- **Transfer**: an identity between germ-local operators that holds on every globally smooth
function holds on `Ω` for every function smooth on the open `Ω`. -/
theorem eqOn (hT : IsGermLocal T) (hU : IsGermLocal U)
    (h : ∀ g, CliffordSmooth g → T g = U g) {f : EuclideanPoint m → EuclideanCliffordAlgebra m}
    {Ω : Set (EuclideanPoint m)} (hf : CliffordSmoothOn f Ω) (hΩ : IsOpen Ω) :
    EqOn (T f) (U f) Ω := fun x hx => by
  obtain ⟨g, hg, hfg⟩ := hf.exists_cliffordSmooth_eventuallyEq hΩ hx
  rw [hT hfg, hU hfg, h g hg]

end IsGermLocal

/-- On an open set, the right Dirac operator only sees the restriction of its argument. -/
theorem smoothRightDirac_eqOn_of_eqOn {f g : EuclideanPoint m → EuclideanCliffordAlgebra m}
    {Ω : Set (EuclideanPoint m)} (hΩ : IsOpen Ω) (h : EqOn f g Ω) :
    EqOn (smoothRightDirac f) (smoothRightDirac g) Ω := fun _ hx =>
  IsGermLocal.smoothRightDirac (eventuallyEq_of_mem (hΩ.mem_nhds hx) h)

/-! ### Identities on smooth functions -/

/-- `∂ᵢ (g a) = (∂ᵢ g) a` for a constant `a`. -/
theorem smoothPartial_mul_const (i : Fin m) {g : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hg : CliffordSmooth g) (a : EuclideanCliffordAlgebra m) :
    smoothPartial i (fun y => g y * a) = fun y => smoothPartial i g y * a :=
  smoothPartial_comp_linearMap i hg (LinearMap.mulRight ℝ a)

/-- `∂ᵢ (a g) = a ∂ᵢ g` for a constant `a`. -/
theorem smoothPartial_const_mul (i : Fin m) {g : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hg : CliffordSmooth g) (a : EuclideanCliffordAlgebra m) :
    smoothPartial i (fun y => a * g y) = fun y => a * smoothPartial i g y :=
  smoothPartial_comp_linearMap i hg (LinearMap.mulLeft ℝ a)

/-- `f ∂ₓ` is smooth where `f` is. -/
theorem CliffordSmooth.smoothRightDirac {g : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hg : CliffordSmooth g) : CliffordSmooth (CliffordAnalysis.smoothRightDirac g) :=
  CliffordSmooth.sum Finset.univ fun i _ => (hg.smoothPartial i).comp_linearMap (LinearMap.mulRight ℝ _)

/-- **`∂ₓ (f ∂ₓ) = (∂ₓ f) ∂ₓ`** on smooth functions. -/
theorem smoothDirac_smoothRightDirac_comm {g : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hg : CliffordSmooth g) :
    smoothDirac (smoothRightDirac g) = smoothRightDirac (smoothDirac g) := by
  funext x
  have hR : ∀ i, smoothPartial i (smoothRightDirac g) x =
      ∑ j, smoothPartial i (smoothPartial j g) x * 𝐞 j := fun i => by
    unfold CliffordAnalysis.smoothRightDirac
    rw [smoothPartial_sum i Finset.univ (g := fun j y => smoothPartial j g y * 𝐞 j)
      fun j _ => (hg.smoothPartial j).comp_linearMap (LinearMap.mulRight ℝ _)]
    exact Finset.sum_congr rfl fun j _ => by
      rw [smoothPartial_mul_const i (hg.smoothPartial j)]
  have hL : ∀ j, smoothPartial j (smoothDirac g) x =
      ∑ i, 𝐞 i * smoothPartial j (smoothPartial i g) x := fun j => by
    unfold CliffordAnalysis.smoothDirac
    rw [smoothPartial_sum j Finset.univ (g := fun i y => (𝐞 i) • smoothPartial i g y)
      fun i _ => (hg.smoothPartial i).clifford_smul _]
    exact Finset.sum_congr rfl fun i _ => by
      rw [smoothPartial_clifford_smul j (hg.smoothPartial i)]; rfl
  simp only [CliffordAnalysis.smoothDirac, CliffordAnalysis.smoothRightDirac, hR, hL,
    smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [smoothPartial_comm i j hg, mul_assoc]

/-- The right Dirac operator is reversion-conjugate to the left one, as functions. -/
theorem smoothRightDirac_eq_reverse {g : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hg : CliffordSmooth g) :
    smoothRightDirac g = fun y => CliffordAlgebra.reverse (smoothDirac (smoothReverse g) y) :=
  funext fun _ => smoothRightDirac_apply_eq_reverse (hg.differentiable_cliffordCoordinates _)

/-- `Δ` commutes with reversion of the values. -/
private theorem smoothLaplacian_smoothReverse {g : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hg : CliffordSmooth g) :
    smoothLaplacian (smoothReverse g) = smoothReverse (smoothLaplacian g) :=
  funext fun _ => smoothLaplacian_comp_linearMap_apply _
    ((hg.cliffordContDiff 2).contDiffAt)

theorem CliffordSmooth.smoothReverse {g : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hg : CliffordSmooth g) : CliffordSmooth (CliffordAnalysis.smoothReverse g) :=
  hg.comp_linearMap _

/-- **`(f ∂ₓ) ∂ₓ = −Δ f`** on smooth functions. -/
theorem smoothRightDirac_smoothRightDirac {g : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hg : CliffordSmooth g) : smoothRightDirac (smoothRightDirac g) = -smoothLaplacian g := by
  have hrev : smoothReverse (smoothRightDirac g) = smoothDirac (smoothReverse g) := by
    rw [smoothRightDirac_eq_reverse hg]
    funext y
    simp [CliffordAnalysis.smoothReverse]
  rw [smoothRightDirac_eq_reverse hg.smoothRightDirac, hrev, smoothDirac_sq hg.smoothReverse,
    smoothLaplacian_smoothReverse hg]
  funext y
  simp [CliffordAnalysis.smoothReverse]

/-- `eᵢ eⱼ a = −eⱼ eᵢ a − 2δᵢⱼ a`. -/
private theorem generator_mul_generator_mul (i j : Fin m) (a : EuclideanCliffordAlgebra m) :
    (𝐞 i) * ((𝐞 j) * a) = -((𝐞 j) * ((𝐞 i) * a)) + (if i = j then -2 * a else 0) := by
  have h := euclideanCliffordGenerator_anticommutator (n := m) i j
  unfold euclideanCliffordGenerator at h
  rw [← mul_assoc, ← mul_assoc, show (𝐞 i) * (𝐞 j) = (if i = j then -2 else 0) - (𝐞 j) * (𝐞 i)
    from by rw [← h]; abel]
  split_ifs <;> noncomm_ring

/-- `a eⱼ eᵢ = −a eᵢ eⱼ − 2δᵢⱼ a`. -/
private theorem mul_generator_mul_generator (i j : Fin m) (a : EuclideanCliffordAlgebra m) :
    a * (𝐞 j) * (𝐞 i) = -(a * (𝐞 i) * (𝐞 j)) + (if i = j then -2 * a else 0) := by
  have h := euclideanCliffordGenerator_anticommutator (n := m) i j
  unfold euclideanCliffordGenerator at h
  rw [mul_assoc, mul_assoc, show (𝐞 j) * (𝐞 i) = (if i = j then -2 else 0) - (𝐞 i) * (𝐞 j)
    from by rw [← h]; abel]
  split_ifs <;> noncomm_ring

/-- `∂ₓ (eⱼ G) = −eⱼ ∂ₓG − 2∂ⱼG`. -/
theorem smoothDirac_generator_mul (j : Fin m) {G : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hG : CliffordSmooth G) :
    smoothDirac (fun y => (𝐞 j) * G y) =
      fun y => -((𝐞 j) * smoothDirac G y) - 2 * smoothPartial j G y := by
  funext y
  simp only [smoothDirac, smoothPartial_const_mul _ hG, smul_eq_mul]
  rw [Finset.sum_congr rfl fun i _ => generator_mul_generator_mul i j _]
  simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  noncomm_ring

/-- `(G eⱼ) ∂ₓ = −(G∂ₓ) eⱼ − 2∂ⱼG`. -/
theorem smoothRightDirac_mul_generator (j : Fin m)
    {G : EuclideanPoint m → EuclideanCliffordAlgebra m} (hG : CliffordSmooth G) :
    smoothRightDirac (fun y => G y * (𝐞 j)) =
      fun y => -(smoothRightDirac G y * (𝐞 j)) - 2 * smoothPartial j G y := by
  funext y
  simp only [smoothRightDirac, smoothPartial_mul_const _ hG]
  rw [Finset.sum_congr rfl fun i _ => mul_generator_mul_generator i j _]
  simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.sum_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  noncomm_ring

/-- `(a g) ∂ₓ = a (g ∂ₓ)` for a constant `a`. -/
theorem smoothRightDirac_const_mul {g : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hg : CliffordSmooth g) (a : EuclideanCliffordAlgebra m) :
    smoothRightDirac (fun y => a * g y) = fun y => a * smoothRightDirac g y := by
  funext y
  simp only [smoothRightDirac, smoothPartial_const_mul _ hg, Finset.mul_sum, mul_assoc]

/-- `∂ₓ (g a) = (∂ₓ g) a` for a constant `a`. -/
theorem smoothDirac_mul_const {g : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hg : CliffordSmooth g) (a : EuclideanCliffordAlgebra m) :
    smoothDirac (fun y => g y * a) = fun y => smoothDirac g y * a := by
  funext y
  simp only [smoothDirac, smoothPartial_mul_const _ hg, smul_eq_mul, Finset.sum_mul, mul_assoc]

/-- **[MPS10, (1)], p. 3**, on smooth functions: `∂ₓ(eⱼ f)∂ₓ = −2∂_{xⱼ}(f∂ₓ) − eⱼ(∂ₓ f ∂ₓ)`. -/
theorem smoothDirac_smoothRightDirac_generator_mul_of_cliffordSmooth (j : Fin m)
    {g : EuclideanPoint m → EuclideanCliffordAlgebra m} (hg : CliffordSmooth g) :
    smoothDirac (smoothRightDirac fun y => (𝐞 j) * g y) = fun y =>
      -2 * smoothPartial j (smoothRightDirac g) y - (𝐞 j) * smoothDirac (smoothRightDirac g) y := by
  rw [smoothRightDirac_const_mul hg, smoothDirac_generator_mul j hg.smoothRightDirac]
  funext y
  noncomm_ring

/-- **[MPS10, (1)], p. 3**, on smooth functions: `∂ₓ(f eⱼ)∂ₓ = −2∂_{xⱼ}(∂ₓ f) − (∂ₓ f ∂ₓ)eⱼ`. -/
theorem smoothDirac_smoothRightDirac_mul_generator_of_cliffordSmooth (j : Fin m)
    {g : EuclideanPoint m → EuclideanCliffordAlgebra m} (hg : CliffordSmooth g) :
    smoothDirac (smoothRightDirac fun y => g y * (𝐞 j)) = fun y =>
      -2 * smoothPartial j (smoothDirac g) y - smoothDirac (smoothRightDirac g) y * (𝐞 j) := by
  rw [smoothDirac_smoothRightDirac_comm (show CliffordSmooth fun y => g y * 𝐞 j from
      hg.comp_linearMap (LinearMap.mulRight ℝ _)),
    smoothDirac_mul_const hg, smoothRightDirac_mul_generator j hg.smoothDirac,
    ← smoothDirac_smoothRightDirac_comm hg]
  funext y
  noncomm_ring

/-! ### Regularity -/

/-- `0 ∂ₓ = 0`. -/
theorem smoothRightDirac_zero :
    smoothRightDirac (0 : EuclideanPoint m → EuclideanCliffordAlgebra m) = 0 := by
  funext x
  simp [smoothRightDirac, show (0 : EuclideanPoint m → EuclideanCliffordAlgebra m) = fun _ => 0
    from rfl]

section Regularity

variable {f : EuclideanPoint m → EuclideanCliffordAlgebra m} {Ω : Set (EuclideanPoint m)}

theorem CliffordSmoothOn.smoothReverse (hf : CliffordSmoothOn f Ω) :
    CliffordSmoothOn (CliffordAnalysis.smoothReverse f) Ω :=
  hf.comp_linearMap _

/-- `f ∂ₓ` is `Cᵏ` on `Ω` open where `f` is `C^{k+1}`. -/
theorem CliffordContDiffOn.smoothRightDirac_of_succ {k : ℕ} (hΩ : IsOpen Ω)
    (hf : CliffordContDiffOn (k + 1) f Ω) : CliffordContDiffOn k (smoothRightDirac f) Ω := by
  have h := hf.smoothReverse.smoothDirac_of_succ hΩ
  have h' := h.smoothReverse
  unfold CliffordContDiffOn at h' ⊢
  refine h'.congr fun y hy => ?_
  have hd : DifferentiableAt ℝ (cliffordCoordinates f) y :=
    ((hf.contDiffAt (hΩ.mem_nhds hy)).differentiableAt (by simp))
  simp only [cliffordCoordinates_apply, smoothRightDirac_apply_eq_reverse hd]
  rfl

/-- `f ∂ₓ` is smooth on `Ω` open where `f` is. -/
theorem CliffordSmoothOn.smoothRightDirac (hf : CliffordSmoothOn f Ω) (hΩ : IsOpen Ω) :
    CliffordSmoothOn (CliffordAnalysis.smoothRightDirac f) Ω := by
  have h' := (hf.smoothReverse.smoothDirac hΩ).smoothReverse
  unfold CliffordSmoothOn at h' ⊢
  refine h'.congr fun y hy => ?_
  have hd : DifferentiableAt ℝ (cliffordCoordinates f) y :=
    ((hf.cliffordSmoothAt hΩ hy).differentiableAt (by simp))
  simp only [cliffordCoordinates_apply, smoothRightDirac_apply_eq_reverse hd]
  rfl

private theorem cliffordSmoothOn_zero_dim (f : EuclideanPoint 0 → EuclideanCliffordAlgebra 0)
    (Ω : Set (EuclideanPoint 0)) : CliffordSmoothOn f Ω := by
  unfold CliffordSmoothOn
  exact contDiffOn_const.congr fun y _ => by rw [Subsingleton.elim y 0]

/-- **Inframonogenic functions are smooth**: `f∂ₓ` is `C¹` with `∂ₓ(f∂ₓ) = 0`, hence smooth
(`cliffordSmoothOn_of_smoothDirac_eqOn`), and `f̃ = reverse ∘ f` is `C¹` with `∂ₓf̃ = (f∂ₓ)~`
smooth, hence smooth. -/
theorem InframonogenicOn.cliffordSmoothOn (hf : InframonogenicOn f Ω) (hΩ : IsOpen Ω) :
    CliffordSmoothOn f Ω := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact cliffordSmoothOn_zero_dim f Ω
  have hg1 : CliffordContDiffOn 1 (smoothRightDirac f) Ω :=
    CliffordContDiffOn.smoothRightDirac_of_succ (k := 1) hΩ hf.1
  have hg : CliffordSmoothOn (smoothRightDirac f) Ω :=
    cliffordSmoothOn_of_smoothDirac_eqOn hm hΩ hg1 (cliffordSmoothOn_const 0 Ω)
      fun y hy => hf.2 y hy
  have hr : CliffordSmoothOn (CliffordAnalysis.smoothReverse f) Ω := by
    refine cliffordSmoothOn_of_smoothDirac_eqOn hm hΩ (hf.1.smoothReverse.of_le (by norm_num))
      hg.smoothReverse fun y hy => ?_
    have hd : DifferentiableAt ℝ (cliffordCoordinates f) y :=
      ((hf.1.contDiffAt (hΩ.mem_nhds hy)).differentiableAt (by simp))
    have := reverse_smoothDirac_apply (differentiableAt_cliffordCoordinates_smoothReverse hd)
    rw [smoothReverse_smoothReverse] at this
    simp only [CliffordAnalysis.smoothReverse, ← this, CliffordAlgebra.reverse_reverse]
  have := hr.smoothReverse
  rwa [smoothReverse_smoothReverse] at this

end Regularity

/-! ### The motivations of p. 3 -/

section Motivations

variable {f : EuclideanPoint m → EuclideanCliffordAlgebra m} {Ω : Set (EuclideanPoint m)}

/-- **[MPS10, p. 3, item 2]**: left monogenic functions are inframonogenic. -/
theorem SmoothMonogenicOnNhd.inframonogenicOn (hf : SmoothMonogenicOnNhd f Ω) (hΩ : IsOpen Ω) :
    InframonogenicOn f Ω := by
  obtain ⟨hs, hD⟩ := (smoothMonogenicOnNhd_iff_of_isOpen hΩ).1 hf
  refine ⟨hs.cliffordContDiffOn 2, fun y hy => ?_⟩
  rw [(IsGermLocal.smoothDirac.comp IsGermLocal.smoothRightDirac).eqOn
    (IsGermLocal.smoothRightDirac.comp IsGermLocal.smoothDirac)
    (fun g hg => smoothDirac_smoothRightDirac_comm hg) hs hΩ hy]
  exact (smoothRightDirac_eqOn_of_eqOn (g := 0) hΩ (fun z hz => hD hz) hy).trans
    (by simp [smoothRightDirac_zero])

/-- **[MPS10, p. 3, item 2]**: right monogenic functions are inframonogenic. -/
theorem SmoothRightMonogenicOnNhd.inframonogenicOn (hf : SmoothRightMonogenicOnNhd f Ω)
    (hΩ : IsOpen Ω) : InframonogenicOn f Ω := by
  have hs : CliffordSmoothOn f Ω :=
    (cliffordSmoothOn_iff_forall_cliffordSmoothAt hΩ).2 fun y hy => (hf y hy).1
  refine ⟨hs.cliffordContDiffOn 2, fun y hy => ?_⟩
  exact (smoothDirac_eqOn_of_eqOn (g := 0) hΩ (fun z hz => (hf z hz).2) hy).trans
    (by simp [smoothDirac_zero])

/-- `∂ₓ³ g = (∂ₓ g ∂ₓ) ∂ₓ` on smooth functions. -/
theorem smoothDirac_iterate_three {g : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hg : CliffordSmooth g) :
    smoothDirac^[3] g = smoothRightDirac (smoothDirac (smoothRightDirac g)) := by
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [smoothDirac_sq hg.smoothDirac, smoothDirac_smoothRightDirac_comm hg,
    smoothRightDirac_smoothRightDirac hg.smoothDirac]

/-- `g ∂ₓ³ = ∂ₓ (∂ₓ g ∂ₓ)` on smooth functions. -/
theorem smoothRightDirac_iterate_three {g : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hg : CliffordSmooth g) :
    smoothRightDirac^[3] g = smoothDirac (smoothDirac (smoothRightDirac g)) := by
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [smoothRightDirac_smoothRightDirac hg.smoothRightDirac,
    smoothDirac_sq hg.smoothRightDirac]

/-- `Δ² g = ∂ₓ((∂ₓ g ∂ₓ) ∂ₓ)` on smooth functions. -/
theorem smoothLaplacian_iterate_two {g : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hg : CliffordSmooth g) :
    smoothLaplacian^[2] g = smoothDirac (smoothRightDirac (smoothDirac (smoothRightDirac g))) := by
  rw [← smoothDirac_iterate_three hg]
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [smoothDirac_sq hg.smoothDirac.smoothDirac, smoothDirac_sq hg]
  have hΔ : CliffordSmooth (smoothLaplacian g) := by
    have h := hg.smoothDirac.smoothDirac.comp_linearMap (-LinearMap.id)
    simp only [LinearMap.neg_apply, LinearMap.id_apply] at h
    convert h using 1
    funext y
    rw [smoothDirac_sq hg, Pi.neg_apply, neg_neg]
  funext y
  have h := smoothLaplacian_comp_linearMap_apply (-LinearMap.id) (x := y)
    ((hΔ.cliffordContDiff 2).contDiffAt)
  simp only [LinearMap.neg_apply, LinearMap.id_apply] at h
  rw [Pi.neg_apply, show (-smoothLaplacian g) = fun z => -smoothLaplacian g z from rfl, h, neg_neg]

/-- **[MPS10, p. 3, item 3]**: an inframonogenic function satisfies `∂ₓ³f = 0 = f∂ₓ³`: it is a
two-sided `3`-monogenic function (and `C³`, being smooth). -/
theorem InframonogenicOn.twoSided_three_monogenic (hf : InframonogenicOn f Ω) (hΩ : IsOpen Ω) :
    CliffordContDiffOn 3 f Ω ∧ ∀ y ∈ Ω, (smoothDirac^[3] f) y = 0 ∧
      (smoothRightDirac^[3] f) y = 0 := by
  have hs := hf.cliffordSmoothOn hΩ
  have h0 : EqOn (smoothDirac (smoothRightDirac f)) 0 Ω := fun y hy => hf.2 y hy
  refine ⟨hs.cliffordContDiffOn 3, fun y hy => ⟨?_, ?_⟩⟩
  · rw [(IsGermLocal.smoothDirac.iterate 3).eqOn
      (IsGermLocal.smoothRightDirac.comp (IsGermLocal.smoothDirac.comp IsGermLocal.smoothRightDirac))
      (fun g hg => smoothDirac_iterate_three hg) hs hΩ hy]
    exact (smoothRightDirac_eqOn_of_eqOn hΩ h0 hy).trans (by simp [smoothRightDirac_zero])
  · rw [(IsGermLocal.smoothRightDirac.iterate 3).eqOn
      (IsGermLocal.smoothDirac.comp (IsGermLocal.smoothDirac.comp IsGermLocal.smoothRightDirac))
      (fun g hg => smoothRightDirac_iterate_three hg) hs hΩ hy]
    exact (smoothDirac_eqOn_of_eqOn hΩ h0 hy).trans (by simp [smoothDirac_zero])

/-- **[MPS10, p. 3, item 4]**: an inframonogenic function is biharmonic, `Δₓ²f = 0`. The paper
assumes `f ∈ C⁴(Ω)`; inframonogenic functions are smooth, so no hypothesis beyond `C²` is
needed. -/
theorem InframonogenicOn.biharmonic (hf : InframonogenicOn f Ω) (hΩ : IsOpen Ω) :
    ∀ y ∈ Ω, (smoothLaplacian^[2] f) y = 0 := by
  have hs := hf.cliffordSmoothOn hΩ
  intro y hy
  rw [(IsGermLocal.smoothLaplacian.iterate 2).eqOn
    (IsGermLocal.smoothDirac.comp (IsGermLocal.smoothRightDirac.comp
      (IsGermLocal.smoothDirac.comp IsGermLocal.smoothRightDirac)))
    (fun g hg => smoothLaplacian_iterate_two hg) hs hΩ hy]
  have h0 : EqOn (smoothRightDirac (smoothDirac (smoothRightDirac f))) 0 Ω := fun z hz =>
    (smoothRightDirac_eqOn_of_eqOn hΩ (g := 0) (fun w hw => hf.2 w hw) hz).trans
      (by simp [smoothRightDirac_zero])
  exact (smoothDirac_eqOn_of_eqOn hΩ h0 hy).trans (by simp [smoothDirac_zero])

end Motivations

/-! ### Real-valued inframonogenic functions -/

/-- The coordinate derivatives of a real-valued function are real. -/
private theorem smoothPartial_algebraMap_comp (i : Fin m) (u : EuclideanPoint m → ℝ)
    (y : EuclideanPoint m) :
    smoothPartial i (fun z => algebraMap ℝ (EuclideanCliffordAlgebra m) (u z)) y =
      algebraMap ℝ (EuclideanCliffordAlgebra m)
        (deriv (fun t => u (Function.update y i t)) (y i)) := by
  have h : (fun s => deriv (fun t => euclideanCliffordCoordinateEquiv m
      (algebraMap ℝ (EuclideanCliffordAlgebra m) (u (Function.update y i t))) s) (y i)) =
      euclideanCliffordCoordinateEquiv m (algebraMap ℝ (EuclideanCliffordAlgebra m)
        (deriv (fun t => u (Function.update y i t)) (y i))) := by
    funext s
    simp only [Algebra.algebraMap_eq_smul_one, map_smul, Pi.smul_apply, smul_eq_mul]
    exact congrFun (deriv_mul_const_field' _) _
  simp only [smoothPartial]
  rw [h, LinearEquiv.symm_apply_apply]

/-- For a real-valued function, `f ∂ₓ = ∂ₓ f`. -/
theorem smoothRightDirac_algebraMap_comp (u : EuclideanPoint m → ℝ) :
    smoothRightDirac (fun z => algebraMap ℝ (EuclideanCliffordAlgebra m) (u z)) =
      smoothDirac (fun z => algebraMap ℝ (EuclideanCliffordAlgebra m) (u z)) := by
  funext y
  simp only [smoothRightDirac, smoothDirac, smoothPartial_algebraMap_comp, smul_eq_mul,
    Algebra.commutes]

/-- **[MPS10, p. 3, item 1]**: a real-valued inframonogenic function is harmonic. -/
theorem InframonogenicOn.harmonic_of_real {u : EuclideanPoint m → ℝ} {Ω : Set (EuclideanPoint m)}
    (hf : InframonogenicOn (fun z => algebraMap ℝ (EuclideanCliffordAlgebra m) (u z)) Ω)
    (hΩ : IsOpen Ω) :
    ∀ y ∈ Ω, smoothLaplacian (fun z => algebraMap ℝ (EuclideanCliffordAlgebra m) (u z)) y = 0 := by
  intro y hy
  have h := (hf.cliffordSmoothOn hΩ).smoothDirac_smoothDirac_eqOn hΩ hy
  rw [← smoothRightDirac_algebraMap_comp, hf.2 y hy, Pi.neg_apply] at h
  exact neg_eq_zero.1 h.symm

/-! ### (1) and Proposition 1 -/

section Proposition1

variable {f : EuclideanPoint m → EuclideanCliffordAlgebra m} {Ω : Set (EuclideanPoint m)}

/-- **[MPS10, (1)], p. 3**: `∂ₓ(eⱼ f)∂ₓ = −2∂_{xⱼ}(f∂ₓ) − eⱼ(∂ₓ f ∂ₓ)` on `Ω`, `f` smooth on
`Ω`. -/
theorem smoothDirac_smoothRightDirac_generator_mul (hf : CliffordSmoothOn f Ω) (hΩ : IsOpen Ω)
    (j : Fin m) :
    EqOn (smoothDirac (smoothRightDirac fun y => 𝐞 j * f y)) (fun y =>
      -2 * smoothPartial j (smoothRightDirac f) y - 𝐞 j * smoothDirac (smoothRightDirac f) y) Ω :=
  (IsGermLocal.smoothDirac.comp (IsGermLocal.smoothRightDirac.comp (IsGermLocal.const_mul _))).eqOn
    ((((IsGermLocal.smoothPartial j).comp IsGermLocal.smoothRightDirac).mul_left fun _ => -2).sub
      ((IsGermLocal.smoothDirac.comp IsGermLocal.smoothRightDirac).mul_left fun _ => 𝐞 j))
    (fun _ hg => smoothDirac_smoothRightDirac_generator_mul_of_cliffordSmooth j hg) hf hΩ

/-- **[MPS10, (1)], p. 3**: `∂ₓ(f eⱼ)∂ₓ = −2∂_{xⱼ}(∂ₓ f) − (∂ₓ f ∂ₓ)eⱼ` on `Ω`, `f` smooth on
`Ω`. -/
theorem smoothDirac_smoothRightDirac_mul_generator (hf : CliffordSmoothOn f Ω) (hΩ : IsOpen Ω)
    (j : Fin m) :
    EqOn (smoothDirac (smoothRightDirac fun y => f y * 𝐞 j)) (fun y =>
      -2 * smoothPartial j (smoothDirac f) y - smoothDirac (smoothRightDirac f) y * 𝐞 j) Ω :=
  (IsGermLocal.smoothDirac.comp (IsGermLocal.smoothRightDirac.comp (IsGermLocal.mul_const _))).eqOn
    ((((IsGermLocal.smoothPartial j).comp IsGermLocal.smoothDirac).mul_left fun _ => -2).sub
      ((IsGermLocal.smoothDirac.comp IsGermLocal.smoothRightDirac).mul_right fun _ => 𝐞 j))
    (fun _ hg => smoothDirac_smoothRightDirac_mul_generator_of_cliffordSmooth j hg) hf hΩ

private theorem eq_zero_of_neg_two_mul {a : EuclideanCliffordAlgebra m} (h : -2 * a = 0) :
    a = 0 := by
  have h' : ((-2 : ℝ) • a) = 0 := by
    rw [Algebra.smul_def, map_neg, map_ofNat]; exact h
  exact (smul_eq_zero.1 h').resolve_left (by norm_num)

/-- On a connected open set, a smooth function with vanishing coordinate derivatives is
constant. -/
private theorem eq_of_smoothPartial_eq_zero (hΩ : IsOpen Ω) (hΩc : IsPreconnected Ω)
    {h : EuclideanPoint m → EuclideanCliffordAlgebra m} (hh : CliffordSmoothOn h Ω)
    (h0 : ∀ y ∈ Ω, ∀ j, smoothPartial j h y = 0) {y z : EuclideanPoint m} (hy : y ∈ Ω)
    (hz : z ∈ Ω) : h y = h z := by
  have hd : DifferentiableOn ℝ (cliffordCoordinates h) Ω :=
    ContDiffOn.differentiableOn (f := cliffordCoordinates h) hh (by simp)
  have key := hΩ.is_const_of_fderiv_eq_zero hΩc hd (fun x hx => ?_) hy hz
  · exact (euclideanCliffordCoordinateEquiv m).injective key
  · have hdx : DifferentiableAt ℝ (fun y => euclideanCliffordCoordinateEquiv m (h y)) x :=
      hd.differentiableAt (hΩ.mem_nhds hx)
    refine ContinuousLinearMap.ext fun v => ?_
    rw [show v = ∑ i, v i • Pi.single i (1 : ℝ) from by ext j; simp [Pi.single_apply], map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [map_smul]
    have h1 := smoothPartial_eq_fderiv i hdx
    rw [h0 x hx i] at h1
    have h2 := congrArg (euclideanCliffordCoordinateEquiv m) h1
    rw [map_zero, LinearEquiv.apply_symm_apply] at h2
    change v i • (fderiv ℝ (fun y => euclideanCliffordCoordinateEquiv m (h y)) x) _ = _
    rw [← h2, smul_zero]

/-- `(c x) ∂ₓ = −m c`. -/
theorem smoothRightDirac_const_mul_position (c : EuclideanCliffordAlgebra m) :
    smoothRightDirac (fun y => c * ιₘ y) = fun _ => -((m : ℝ) • c) := by
  funext y
  have h : ∀ i, smoothPartial i (fun y => c * ιₘ y) y = c * 𝐞 i := fun i => by
    have := smoothPartial_linearMap i ((LinearMap.mulLeft ℝ c).comp ιₘ) y
    simpa using this
  simp only [smoothRightDirac, h, mul_assoc, gen_mul_gen_self, mul_neg, mul_one,
    Finset.sum_neg_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [Nat.cast_smul_eq_nsmul]

/-- `∂ₓ (x c) = −m c`. -/
theorem smoothDirac_position_mul_const (c : EuclideanCliffordAlgebra m) :
    smoothDirac (fun y => ιₘ y * c) = fun _ => -((m : ℝ) • c) := by
  funext y
  have h : ∀ i, smoothPartial i (fun y => ιₘ y * c) y = 𝐞 i * c := fun i => by
    have := smoothPartial_linearMap i ((LinearMap.mulRight ℝ c).comp ιₘ) y
    simpa using this
  simp only [smoothDirac, h, smul_eq_mul, ← mul_assoc, gen_mul_gen_self, neg_mul, one_mul,
    Finset.sum_neg_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [Nat.cast_smul_eq_nsmul]

private theorem smoothRightDirac_add_apply' {u v : EuclideanPoint m → EuclideanCliffordAlgebra m}
    {x : EuclideanPoint m} (hu : DifferentiableAt ℝ (cliffordCoordinates u) x)
    (hv : DifferentiableAt ℝ (cliffordCoordinates v) x) :
    smoothRightDirac (fun y => u y + v y) x = smoothRightDirac u x + smoothRightDirac v x := by
  simp only [smoothRightDirac, smoothPartial_add_apply _ hu hv, add_mul, Finset.sum_add_distrib]

/-- **[MPS10, Proposition 1], p. 3**, on a connected `Ω`: if `f` and every `eⱼ f` are
inframonogenic in `Ω`, then `f = c x + M` with `c` constant and `M` right monogenic in `Ω`. -/
theorem InframonogenicOn.exists_eq_mul_position_add (hΩ : IsOpen Ω) (hΩc : IsPreconnected Ω)
    (hf : InframonogenicOn f Ω) (hj : ∀ j, InframonogenicOn (fun y => 𝐞 j * f y) Ω) :
    ∃ (c : EuclideanCliffordAlgebra m) (M : EuclideanPoint m → EuclideanCliffordAlgebra m),
      SmoothRightMonogenicOnNhd M Ω ∧ ∀ y ∈ Ω, f y = c * ιₘ y + M y := by
  have hs := hf.cliffordSmoothOn hΩ
  have hR := hs.smoothRightDirac hΩ
  have h0 : ∀ y ∈ Ω, ∀ j, smoothPartial j (smoothRightDirac f) y = 0 := fun y hy j => by
    have h := smoothDirac_smoothRightDirac_generator_mul hs hΩ j hy
    beta_reduce at h
    rw [(hj j).2 y hy, hf.2 y hy, mul_zero, sub_zero] at h
    exact eq_zero_of_neg_two_mul h.symm
  rcases Ω.eq_empty_or_nonempty with rfl | ⟨y₀, hy₀⟩
  · exact ⟨0, f, fun _ h => h.elim, fun _ h => h.elim⟩
  set c : EuclideanCliffordAlgebra m := -((m : ℝ)⁻¹ • smoothRightDirac f y₀)
  have hι : CliffordSmooth fun y => -c * ιₘ y := cliffordSmooth_ι.clifford_smul (-c)
  refine ⟨c, fun y => f y + -c * ιₘ y, fun y hy => ⟨?_, ?_⟩, fun y _ => by noncomm_ring⟩
  · exact (hs.add (hι.cliffordSmoothOn Ω)).cliffordSmoothAt hΩ hy
  · rw [smoothRightDirac_add_apply' ((hs.cliffordSmoothAt hΩ hy).differentiableAt (by simp))
      (hι.differentiable_cliffordCoordinates y), smoothRightDirac_const_mul_position,
      eq_of_smoothPartial_eq_zero hΩ hΩc hR h0 hy hy₀]
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm; simp [smoothRightDirac]
    · simp only [c, neg_neg, smul_smul, mul_inv_cancel₀ (show (m : ℝ) ≠ 0 by positivity),
        one_smul, add_neg_cancel]

/-- **[MPS10, Proposition 1], p. 3**, the `resp.` case, on a connected `Ω`: if `f` and every
`f eⱼ` are inframonogenic in `Ω`, then `f = x c + M` with `c` constant and `M` left monogenic in
`Ω`. -/
theorem InframonogenicOn.exists_eq_position_mul_add (hΩ : IsOpen Ω) (hΩc : IsPreconnected Ω)
    (hf : InframonogenicOn f Ω) (hj : ∀ j, InframonogenicOn (fun y => f y * 𝐞 j) Ω) :
    ∃ (c : EuclideanCliffordAlgebra m) (M : EuclideanPoint m → EuclideanCliffordAlgebra m),
      SmoothMonogenicOnNhd M Ω ∧ ∀ y ∈ Ω, f y = ιₘ y * c + M y := by
  have hs := hf.cliffordSmoothOn hΩ
  have hD := hs.smoothDirac hΩ
  have h0 : ∀ y ∈ Ω, ∀ j, smoothPartial j (smoothDirac f) y = 0 := fun y hy j => by
    have h := smoothDirac_smoothRightDirac_mul_generator hs hΩ j hy
    beta_reduce at h
    rw [(hj j).2 y hy, hf.2 y hy, zero_mul, sub_zero] at h
    exact eq_zero_of_neg_two_mul h.symm
  rcases Ω.eq_empty_or_nonempty with rfl | ⟨y₀, hy₀⟩
  · exact ⟨0, f, fun _ h => h.elim, fun _ h => h.elim⟩
  set c : EuclideanCliffordAlgebra m := -((m : ℝ)⁻¹ • smoothDirac f y₀)
  have hι : CliffordSmooth fun y => ιₘ y * -c :=
    cliffordSmooth_ι.comp_linearMap (LinearMap.mulRight ℝ (-c))
  refine ⟨c, fun y => f y + ιₘ y * -c, fun y hy => ⟨?_, ?_⟩, fun y _ => by noncomm_ring⟩
  · exact (hs.add (hι.cliffordSmoothOn Ω)).cliffordSmoothAt hΩ hy
  · rw [smoothDirac_add_apply ((hs.cliffordSmoothAt hΩ hy).differentiableAt (by simp))
      (hι.differentiable_cliffordCoordinates y), smoothDirac_position_mul_const,
      eq_of_smoothPartial_eq_zero hΩ hΩc hD h0 hy hy₀]
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm; simp [smoothDirac]
    · simp only [c, neg_neg, smul_smul, mul_inv_cancel₀ (show (m : ℝ) ≠ 0 by positivity),
        one_smul, add_neg_cancel]

end Proposition1

/-! ### Proposition 1 as printed -/

private theorem smoothRightDirac_position :
    smoothRightDirac (fun y : EuclideanPoint m => ιₘ y) = fun _ => -((m : ℝ) • 1) := by
  have := smoothRightDirac_const_mul_position (m := m) 1
  simpa only [one_mul] using this

private theorem smoothDirac_const (a : EuclideanCliffordAlgebra m) :
    smoothDirac (fun _ : EuclideanPoint m => a) = 0 := by
  funext y
  simp [smoothDirac, smoothPartial_const]

private theorem inframonogenicOn_of_germ {f : EuclideanPoint m → EuclideanCliffordAlgebra m}
    {Ω : Set (EuclideanPoint m)} (hΩ : IsOpen Ω)
    (h : ∀ y ∈ Ω, ∃ g, CliffordSmooth g ∧ f =ᶠ[𝓝 y] g ∧ smoothDirac (smoothRightDirac g) y = 0) :
    InframonogenicOn f Ω := by
  refine ⟨CliffordSmoothOn.cliffordContDiffOn ((cliffordSmoothOn_iff_forall_cliffordSmoothAt hΩ).2
    fun y hy => ?_) 2, fun y hy => ?_⟩
  · obtain ⟨g, hg, hfg, -⟩ := h y hy
    exact ContDiffAt.congr_of_eventuallyEq (hg.cliffordSmoothAt y)
      (hfg.fun_comp (euclideanCliffordCoordinateEquiv m))
  · obtain ⟨g, -, hfg, h0⟩ := h y hy
    exact ((IsGermLocal.smoothDirac.comp IsGermLocal.smoothRightDirac) hfg).trans h0

/-- **[MPS10, Proposition 1], p. 3, as printed** — for an open `Ω` that need not be connected —
fails, `m ≥ 1`: on `Ω = {x₁ ≠ 0}`, `f = x` for `x₁ > 0` and `f = 0` for `x₁ < 0` is
inframonogenic with every `eⱼ f`, while `f∂ₓ` takes the two values `−m` and `0`, and
`(c x + M)∂ₓ = −m c` is constant. -/
theorem not_forall_inframonogenicOn_generator_mul_printed {n : ℕ} :
    ¬ ∀ (Ω : Set (EuclideanPoint (n + 1))) (f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)),
      IsOpen Ω → InframonogenicOn f Ω → (∀ j, InframonogenicOn (fun y => 𝐞 j * f y) Ω) →
      ∃ (c : EuclideanCliffordAlgebra (n + 1)) (M : EuclideanPoint (n + 1) →
          EuclideanCliffordAlgebra (n + 1)),
        SmoothRightMonogenicOnNhd M Ω ∧ ∀ y ∈ Ω, f y = c * CliffordAlgebra.ι (euclideanQuadraticForm (n + 1)) y + M y := by
  intro H
  set Ω : Set (EuclideanPoint (n + 1)) := {y | y 0 ≠ 0}
  set f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1) :=
    fun y => if 0 < y 0 then CliffordAlgebra.ι (euclideanQuadraticForm (n + 1)) y else 0
  have hΩ : IsOpen Ω := isOpen_ne_fun (continuous_apply 0) continuous_const
  have hpos : ∀ y : EuclideanPoint (n + 1), 0 < y 0 →
      f =ᶠ[𝓝 y] fun z => CliffordAlgebra.ι (euclideanQuadraticForm (n + 1)) z := fun y hy => by
    filter_upwards [(isOpen_lt continuous_const (continuous_apply 0)).mem_nhds hy] with z hz
    simp only [f, show (0 : ℝ) < z 0 from hz, ite_true]
  have hneg : ∀ y : EuclideanPoint (n + 1), y 0 < 0 → f =ᶠ[𝓝 y] fun _ => 0 := fun y hy => by
    filter_upwards [(isOpen_lt (continuous_apply 0) continuous_const).mem_nhds hy] with z hz
    simp only [f, show ¬ (0 : ℝ) < z 0 from not_lt.2 (le_of_lt hz), ite_false]
  have hgerm : ∀ (a : EuclideanCliffordAlgebra (n + 1)), InframonogenicOn (fun y => a * f y) Ω :=
    fun a => inframonogenicOn_of_germ hΩ fun y hy => by
      rcases lt_or_gt_of_ne hy with h | h
      · refine ⟨fun _ => 0, cliffordSmooth_const 0, ?_, ?_⟩
        · filter_upwards [hneg y h] with z hz; simp [hz]
        · rw [show (fun _ : EuclideanPoint (n + 1) => (0 : EuclideanCliffordAlgebra (n + 1))) = 0
            from rfl, smoothRightDirac_zero, smoothDirac_zero]; rfl
      · refine ⟨fun z => a * CliffordAlgebra.ι (euclideanQuadraticForm (n + 1)) z, cliffordSmooth_ι.clifford_smul a, ?_, ?_⟩
        · filter_upwards [hpos y h] with z hz; simp [hz]
        · rw [smoothRightDirac_const_mul_position, smoothDirac_const]; rfl
  have hf1 : InframonogenicOn f Ω := by
    have := hgerm 1
    simp only [one_mul] at this
    exact this
  obtain ⟨c, M, hM, hfM⟩ := H Ω f hΩ hf1 fun j => hgerm (𝐞 j)
  have hval : ∀ y ∈ Ω, smoothRightDirac f y = -(((n + 1 : ℕ) : ℝ) • c) := fun y hy => by
    have hev : f =ᶠ[𝓝 y] fun z => c * CliffordAlgebra.ι (euclideanQuadraticForm (n + 1)) z + M z :=
      eventuallyEq_of_mem (hΩ.mem_nhds hy) hfM
    have hcι : CliffordSmooth fun z => c * CliffordAlgebra.ι (euclideanQuadraticForm (n + 1)) z :=
      cliffordSmooth_ι.clifford_smul c
    rw [IsGermLocal.smoothRightDirac hev, smoothRightDirac_add_apply'
      (hcι.differentiable_cliffordCoordinates y)
      ((hM y hy).1.differentiableAt (by simp)), (hM y hy).2, add_zero,
      smoothRightDirac_const_mul_position]
  have h1 := hval (Pi.single 0 1) (by simp [Ω])
  have h2 := hval (Pi.single 0 (-1)) (by simp [Ω])
  rw [IsGermLocal.smoothRightDirac (hpos _ (by simp)), smoothRightDirac_position] at h1
  rw [IsGermLocal.smoothRightDirac (hneg _ (by simp)), show (fun _ : EuclideanPoint (n + 1) =>
    (0 : EuclideanCliffordAlgebra (n + 1))) = 0 from rfl, smoothRightDirac_zero] at h2
  have h3 := h1.trans h2.symm
  simp at h3
  linarith

private theorem IsGermLocal.neg {T : (EuclideanPoint m → EuclideanCliffordAlgebra m) →
    EuclideanPoint m → EuclideanCliffordAlgebra m} (hT : IsGermLocal T) :
    IsGermLocal fun f y => -T f y :=
  fun _ _ _ h => by simp only [hT h]

/-! ### Products and `h(x)eⱼ`: the remarks of pp. 3 and 5 -/

section CoordProduct

variable {n : ℕ}

local notation "ιₙ" => CliffordAlgebra.ι (euclideanQuadraticForm (n + 2))

/-- The real harmonic polynomial `x₁x₂` of `ℝ^{n+2}`, Clifford-valued. -/
def coordProduct (n : ℕ) : EuclideanPoint (n + 2) → EuclideanCliffordAlgebra (n + 2) :=
  fun y => algebraMap ℝ (EuclideanCliffordAlgebra (n + 2)) (y 0 * y 1)

private def coordLinear (k : Fin (n + 2)) : EuclideanPoint (n + 2) →ₗ[ℝ] EuclideanCliffordAlgebra (n + 2) :=
  (Algebra.linearMap ℝ (EuclideanCliffordAlgebra (n + 2))).comp (LinearMap.proj k)

private theorem coordLinear_apply (k : Fin (n + 2)) (y : EuclideanPoint (n + 2)) :
    coordLinear k y = algebraMap ℝ _ (y k) := rfl

private theorem coordProduct_eq :
    coordProduct n = fun y => coordLinear 0 y * coordLinear 1 y := by
  funext y
  simp [coordProduct, coordLinear_apply]

/-- `(x₁x₂)∂ₓ = x₂e₁ + x₁e₂`, as a linear map. -/
private def coordProductGrad : EuclideanPoint (n + 2) →ₗ[ℝ] EuclideanCliffordAlgebra (n + 2) :=
  (LinearMap.mulRight ℝ (𝐞 (0 : Fin (n + 2)))).comp (coordLinear 1) +
    (LinearMap.mulRight ℝ (𝐞 (1 : Fin (n + 2)))).comp (coordLinear 0)

private theorem coordLinear_single (k i : Fin (n + 2)) :
    coordLinear k (standardBasisVector i) = if i = k then 1 else 0 := by
  rw [coordLinear_apply, standardBasisVector, Pi.single_apply]
  split_ifs <;> simp_all [eq_comm]

private theorem smoothRightDirac_coordProduct :
    smoothRightDirac (coordProduct n) = fun y => coordProductGrad y := by
  funext y
  have hd : ∀ k, DifferentiableAt ℝ (cliffordCoordinates fun y => coordLinear k y) y :=
    fun k => differentiableAt_cliffordCoordinates_linearMap _ y
  simp only [smoothRightDirac, coordProduct_eq, smoothPartial_mul_apply _ (hd 0) (hd 1),
    smoothPartial_linearMap, coordLinear_single, add_mul, ite_mul, one_mul, zero_mul,
    Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true, mul_ite, mul_one,
    mul_zero, coordProductGrad, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.mulRight_apply]

private theorem smoothDirac_coordProductGrad :
    smoothDirac (fun y => coordProductGrad (n := n) y) = 0 := by
  funext y
  simp only [smoothDirac, smoothPartial_linearMap]
  simp only [coordProductGrad, LinearMap.add_apply,
    LinearMap.comp_apply, LinearMap.mulRight_apply, coordLinear_single, ite_mul, one_mul, zero_mul,
    smul_eq_mul, mul_add, mul_ite, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Pi.zero_apply]
  exact euclideanCliffordGenerator_anticommute (n := n + 2) (i := 1) (j := 0) (by simp)

private theorem cliffordSmooth_coordProduct : CliffordSmooth (coordProduct n) := by
  rw [cliffordSmooth_iff]
  have : cliffordCoordinates (coordProduct n) = fun y =>
      (y 0 * y 1) • euclideanCliffordCoordinateEquiv (n + 2) 1 := by
    funext y
    simp [cliffordCoordinates_apply, coordProduct, Algebra.algebraMap_eq_smul_one]
  rw [this]
  exact (by fun_prop : ContDiff ℝ ∞ fun y : EuclideanPoint (n + 2) => y 0 * y 1).smul contDiff_const

/-- **[MPS10, p. 3]**: `x₁x₂` is inframonogenic (and harmonic) in `ℝ^{n+2}`. -/
theorem inframonogenicOn_coordProduct : InframonogenicOn (coordProduct n) univ :=
  ⟨(cliffordSmooth_coordProduct.cliffordSmoothOn univ).cliffordContDiffOn 2, fun y _ => by
    rw [smoothRightDirac_coordProduct, smoothDirac_coordProductGrad]; rfl⟩

/-- `x₁x₂` is harmonic. -/
private theorem smoothRightDirac_coordProduct_eq :
    smoothRightDirac (coordProduct n) = smoothDirac (coordProduct n) :=
  smoothRightDirac_algebraMap_comp _

theorem smoothLaplacian_coordProduct : smoothLaplacian (coordProduct n) = 0 := by
  have h := smoothDirac_sq (cliffordSmooth_coordProduct (n := n))
  rw [← smoothRightDirac_coordProduct_eq, smoothRightDirac_coordProduct,
    smoothDirac_coordProductGrad] at h
  rw [← neg_eq_zero, ← h]

private theorem smoothPartial_zero_smoothRightDirac_coordProduct (y : EuclideanPoint (n + 2)) :
    smoothPartial 0 (smoothRightDirac (coordProduct n)) y = 𝐞 (1 : Fin (n + 2)) := by
  rw [smoothRightDirac_coordProduct, smoothPartial_linearMap]
  simp [coordProductGrad, coordLinear_single]

private theorem ιgen_ne_zero (i : Fin (n + 2)) : 𝐞 i ≠ 0 := fun h => by
  have := gen_mul_gen_self (n := n + 2) i
  rw [h, zero_mul] at this
  exact one_ne_zero (neg_eq_zero.1 this.symm)

/-- **[MPS10, p. 3]**: the product of two inframonogenic functions is in general not
inframonogenic, even if one factor is a constant: `x₁x₂` is inframonogenic in `ℝ^{n+2}`, and
`e₁ x₁x₂` is not, `∂ₓ(e₁x₁x₂)∂ₓ = −2e₂`. -/
theorem not_inframonogenicOn_generator_mul_coordProduct :
    ¬ InframonogenicOn (fun y => 𝐞 (0 : Fin (n + 2)) * coordProduct n y) univ := by
  intro h
  have h1 := congrFun (smoothDirac_smoothRightDirac_generator_mul_of_cliffordSmooth 0
    (cliffordSmooth_coordProduct (n := n))) 0
  rw [h.2 0 trivial, (inframonogenicOn_coordProduct (n := n)).2 0 trivial, mul_zero, sub_zero,
    smoothPartial_zero_smoothRightDirac_coordProduct] at h1
  exact ιgen_ne_zero 1 (eq_zero_of_neg_two_mul h1.symm)

/-- **[MPS10, p. 5]**: a `Cl_{0,m}`-valued harmonic function is in general not inframonogenic:
`x₁x₂ e₁` is harmonic and not inframonogenic, `∂_{x₁}(∂ₓ x₁x₂) = e₂ ≠ 0`. -/
theorem not_inframonogenicOn_coordProduct_mul_generator :
    smoothLaplacian (fun y => coordProduct n y * 𝐞 (0 : Fin (n + 2))) = 0 ∧
      ¬ InframonogenicOn (fun y => coordProduct n y * 𝐞 (0 : Fin (n + 2))) univ ∧
      smoothPartial 0 (smoothDirac (coordProduct n)) 0 ≠ 0 := by
  have hc : (fun y => coordProduct n y * 𝐞 (0 : Fin (n + 2))) =
      fun y => 𝐞 (0 : Fin (n + 2)) * coordProduct n y := by
    funext y
    change algebraMap ℝ _ (y 0 * y 1) * _ = _ * algebraMap ℝ _ (y 0 * y 1)
    exact Algebra.commutes (R := ℝ) (y 0 * y 1) (𝐞 (0 : Fin (n + 2)))
  refine ⟨?_, hc ▸ not_inframonogenicOn_generator_mul_coordProduct, ?_⟩
  · funext y
    have := smoothLaplacian_comp_linearMap_apply (LinearMap.mulRight ℝ (𝐞 (0 : Fin (n + 2))))
      (x := y) ((cliffordSmooth_coordProduct (n := n)).cliffordContDiff 2).contDiffAt
    simp only [LinearMap.mulRight_apply] at this
    simp [this, smoothLaplacian_coordProduct]
  · rw [← smoothRightDirac_coordProduct_eq, smoothPartial_zero_smoothRightDirac_coordProduct]
    exact ιgen_ne_zero 1

end CoordProduct

/-- **[MPS10, p. 5]**: if `h` is real-valued and harmonic and `h eⱼ` is inframonogenic in `Ω`,
then `∂ₓ h` does not depend on `xⱼ`: `∂_{xⱼ}(∂ₓ h) = 0` in `Ω`. -/
theorem smoothPartial_smoothDirac_eq_zero_of_real {u : EuclideanPoint m → ℝ}
    {Ω : Set (EuclideanPoint m)} (hΩ : IsOpen Ω)
    (hu : CliffordContDiffOn 2 (fun z => algebraMap ℝ (EuclideanCliffordAlgebra m) (u z)) Ω ∧
      ∀ y ∈ Ω, smoothLaplacian (fun z => algebraMap ℝ (EuclideanCliffordAlgebra m) (u z)) y = 0)
    (j : Fin m)
    (hj : InframonogenicOn (fun y => algebraMap ℝ (EuclideanCliffordAlgebra m) (u y) * 𝐞 j) Ω) :
    ∀ y ∈ Ω, smoothPartial j
      (smoothDirac fun z => algebraMap ℝ (EuclideanCliffordAlgebra m) (u z)) y = 0 := by
  have hinf : InframonogenicOn (fun z => algebraMap ℝ (EuclideanCliffordAlgebra m) (u z)) Ω :=
    ⟨hu.1, fun y hy => by
      rw [smoothRightDirac_algebraMap_comp, hu.1.smoothDirac_smoothDirac_eqOn hΩ hy, Pi.neg_apply,
        hu.2 y hy, neg_zero]⟩
  intro y hy
  have h := smoothDirac_smoothRightDirac_mul_generator (hinf.cliffordSmoothOn hΩ) hΩ j hy
  beta_reduce at h
  rw [hj.2 y hy, hinf.2 y hy, zero_mul, sub_zero] at h
  exact eq_zero_of_neg_two_mul h.symm

/-! ### Proposition 2, (4) and (5) -/

/-- `a ↦ ∑ⱼ eⱼ a eⱼ`. -/
def generatorSandwichSum (m : ℕ) : EuclideanCliffordAlgebra m →ₗ[ℝ] EuclideanCliffordAlgebra m :=
  ∑ j : Fin m, (LinearMap.mulLeft ℝ (𝐞 j)).comp (LinearMap.mulRight ℝ (𝐞 j))

theorem generatorSandwichSum_apply (a : EuclideanCliffordAlgebra m) :
    generatorSandwichSum m a = ∑ j : Fin m, 𝐞 j * a * 𝐞 j := by
  simp [generatorSandwichSum, mul_assoc]

/-- **[MPS10, proof of Proposition 2], p. 5**: `(x f)∂ₓ = x(f∂ₓ) + ∑ⱼ eⱼ f eⱼ`. -/
theorem smoothRightDirac_smoothPosition_apply {g : EuclideanPoint m → EuclideanCliffordAlgebra m}
    {y : EuclideanPoint m} (hg : DifferentiableAt ℝ (cliffordCoordinates g) y) :
    smoothRightDirac (smoothPosition g) y =
      ιₘ y * smoothRightDirac g y + ∑ j : Fin m, 𝐞 j * g y * 𝐞 j := by
  simp only [smoothRightDirac, smoothPartial_smoothPosition _ hg, add_mul, Finset.sum_add_distrib,
    Finset.mul_sum, mul_assoc]
  rw [add_comm]

/-- `∂ₓ(f x) = (∂ₓf) x + ∑ⱼ eⱼ f eⱼ`. -/
theorem smoothDirac_mul_position_apply {g : EuclideanPoint m → EuclideanCliffordAlgebra m}
    {y : EuclideanPoint m} (hg : DifferentiableAt ℝ (cliffordCoordinates g) y) :
    smoothDirac (fun z => g z * ιₘ z) y =
      smoothDirac g y * ιₘ y + ∑ j : Fin m, 𝐞 j * g y * 𝐞 j := by
  have h : ∀ j, smoothPartial j (fun z => g z * ιₘ z) y = smoothPartial j g y * ιₘ y + g y * 𝐞 j :=
    fun j => by
      rw [smoothPartial_mul_apply j hg (differentiableAt_cliffordCoordinates_linearMap ιₘ y)]
      rw [show (fun z => ιₘ z) = fun z => ιₘ z from rfl, smoothPartial_linearMap]
  simp only [smoothDirac, h, smul_eq_mul, mul_add, Finset.sum_add_distrib, Finset.sum_mul,
    mul_assoc]

/-- **[MPS10, proof of Proposition 2], p. 5**: `∂ₓ(∑ⱼ eⱼ g eⱼ) = −∑ⱼ eⱼ(∂ₓ g)eⱼ − 2g∂ₓ`, `g`
smooth. -/
theorem smoothDirac_generatorSandwichSum {g : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hg : CliffordSmooth g) :
    smoothDirac (fun y => generatorSandwichSum m (g y)) =
      fun y => -generatorSandwichSum m (smoothDirac g y) - 2 * smoothRightDirac g y := by
  funext y
  simp only [smoothDirac, smoothRightDirac, smoothPartial_comp_linearMap _ hg]
  simp only [generatorSandwichSum_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  have key : ∀ i j : Fin m, 𝐞 i * (𝐞 j * smoothPartial i g y * 𝐞 j) =
      -(𝐞 j * (𝐞 i * smoothPartial i g y) * 𝐞 j) +
        (if i = j then -2 * (smoothPartial i g y * 𝐞 i) else 0) := fun i j => by
    have := generator_mul_generator_mul i j (smoothPartial i g y * 𝐞 j)
    rw [mul_assoc (𝐞 j), this]
    split_ifs with hij
    · subst hij; noncomm_ring
    · noncomm_ring
  simp only [key, Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  rw [Finset.sum_comm]
  noncomm_ring
  simp only [Finset.smul_sum, smul_smul]
  norm_num

/-- `(∑ⱼ eⱼ g eⱼ)∂ₓ = −∑ⱼ eⱼ(g∂ₓ)eⱼ − 2∂ₓg`, `g` smooth. -/
theorem smoothRightDirac_generatorSandwichSum {g : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hg : CliffordSmooth g) :
    smoothRightDirac (fun y => generatorSandwichSum m (g y)) =
      fun y => -generatorSandwichSum m (smoothRightDirac g y) - 2 * smoothDirac g y := by
  funext y
  simp only [smoothRightDirac, smoothDirac, smoothPartial_comp_linearMap _ hg]
  simp only [generatorSandwichSum_apply, Finset.mul_sum, Finset.sum_mul, smul_eq_mul]
  rw [Finset.sum_comm]
  have key : ∀ i j : Fin m, 𝐞 j * smoothPartial i g y * 𝐞 j * 𝐞 i =
      -(𝐞 j * (smoothPartial i g y * 𝐞 i) * 𝐞 j) +
        (if i = j then -2 * (𝐞 i * smoothPartial i g y) else 0) := fun i j => by
    have := mul_generator_mul_generator i j (𝐞 j * smoothPartial i g y)
    rw [this]
    split_ifs with hij
    · subst hij; noncomm_ring
    · noncomm_ring
  simp only [key, Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  rw [Finset.sum_comm]
  noncomm_ring
  simp only [Finset.smul_sum, smul_smul]
  norm_num

/-- **[MPS10, (5)], p. 5**: `Δₓ(f x) = 2f∂ₓ + (Δₓ f)x` on smooth functions; **(4)** is
`smoothLaplacian_smoothPosition`. -/
theorem smoothLaplacian_mul_position {g : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hg : CliffordSmooth g) :
    smoothLaplacian (fun y => g y * ιₘ y) =
      fun y => (2 : ℝ) • smoothRightDirac g y + smoothLaplacian g y * ιₘ y := by
  have hrev : (fun y => g y * ιₘ y) =
      CliffordAnalysis.smoothReverse (smoothPosition (CliffordAnalysis.smoothReverse g)) := by
    funext y
    simp [CliffordAnalysis.smoothReverse, smoothPosition]
  have hX : CliffordSmooth (smoothPosition (CliffordAnalysis.smoothReverse g)) :=
    cliffordSmooth_smoothPosition hg.smoothReverse
  rw [hrev, smoothLaplacian_smoothReverse hX, smoothLaplacian_smoothPosition hg.smoothReverse,
    smoothLaplacian_smoothReverse hg, smoothRightDirac_eq_reverse hg]
  funext y
  simp [CliffordAnalysis.smoothReverse, smoothPosition]

/-- **[MPS10, (5)], p. 5**, on `Ω`. -/
theorem smoothLaplacian_mul_position_eqOn {f : EuclideanPoint m → EuclideanCliffordAlgebra m}
    {Ω : Set (EuclideanPoint m)} (hf : CliffordSmoothOn f Ω) (hΩ : IsOpen Ω) :
    EqOn (smoothLaplacian fun y => f y * ιₘ y)
      (fun y => (2 : ℝ) • smoothRightDirac f y + smoothLaplacian f y * ιₘ y) Ω :=
  (IsGermLocal.smoothLaplacian.comp (IsGermLocal.id.mul_right fun y => ιₘ y)).eqOn
    ((IsGermLocal.smoothRightDirac.smul 2).add
      (IsGermLocal.smoothLaplacian.mul_right fun y => ιₘ y))
    (fun _ hg => smoothLaplacian_mul_position hg) hf hΩ

private theorem IsGermLocal.smoothPosition : IsGermLocal (m := m) smoothPosition :=
  IsGermLocal.id.mul_left fun y => ιₘ y

private theorem IsGermLocal.generatorSandwichSum :
    IsGermLocal (m := m) fun f y => generatorSandwichSum m (f y) :=
  fun _ _ _ h => by simp only [h.eq_of_nhds]

section Proposition2

variable {f : EuclideanPoint m → EuclideanCliffordAlgebra m} {Ω : Set (EuclideanPoint m)}

/-- **[MPS10, Proposition 2], p. 5**: `x f` is inframonogenic where `f` is two-sided
monogenic. -/
theorem SmoothTwoSidedMonogenicOnNhd.inframonogenicOn_smoothPosition
    (hf : SmoothTwoSidedMonogenicOnNhd f Ω) (hΩ : IsOpen Ω) :
    InframonogenicOn (smoothPosition f) Ω := by
  have hs : CliffordSmoothOn f Ω :=
    (cliffordSmoothOn_iff_forall_cliffordSmoothAt hΩ).2 fun y hy => (hf y hy).1.1
  refine ⟨(cliffordSmoothOn_smoothPosition hs).cliffordContDiffOn 2, fun y hy => ?_⟩
  have hev : smoothRightDirac (smoothPosition f) =ᶠ[𝓝 y]
      fun z => generatorSandwichSum m (f z) := by
    filter_upwards [hΩ.mem_nhds hy] with z hz
    rw [smoothRightDirac_smoothPosition_apply ((hs.cliffordSmoothAt hΩ hz).differentiableAt
      (by simp)), (hf z hz).2, mul_zero, zero_add, generatorSandwichSum_apply]
  rw [IsGermLocal.smoothDirac hev, (IsGermLocal.smoothDirac.comp
    IsGermLocal.generatorSandwichSum).eqOn
    ((IsGermLocal.generatorSandwichSum.comp IsGermLocal.smoothDirac).neg.sub
      (IsGermLocal.smoothRightDirac.mul_left fun _ => 2))
    (fun _ hg => smoothDirac_generatorSandwichSum hg) hs hΩ hy]
  simp [(hf y hy).1.2, (hf y hy).2]

/-- **[MPS10, Proposition 2], p. 5**: `f x` is inframonogenic where `f` is two-sided
monogenic. -/
theorem SmoothTwoSidedMonogenicOnNhd.inframonogenicOn_mul_position
    (hf : SmoothTwoSidedMonogenicOnNhd f Ω) (hΩ : IsOpen Ω) :
    InframonogenicOn (fun z => f z * ιₘ z) Ω := by
  have hs : CliffordSmoothOn f Ω :=
    (cliffordSmoothOn_iff_forall_cliffordSmoothAt hΩ).2 fun y hy => (hf y hy).1.1
  have hfx : CliffordSmoothOn (fun z => f z * ιₘ z) Ω := by
    have := (cliffordSmoothOn_smoothPosition hs.smoothReverse).smoothReverse
    refine this.congr fun y _ => ?_
    simp [CliffordAnalysis.smoothReverse, smoothPosition]
  refine ⟨hfx.cliffordContDiffOn 2, fun y hy => ?_⟩
  rw [(IsGermLocal.smoothDirac.comp IsGermLocal.smoothRightDirac).eqOn
    (IsGermLocal.smoothRightDirac.comp IsGermLocal.smoothDirac)
    (fun g hg => smoothDirac_smoothRightDirac_comm hg) hfx hΩ hy]
  have hev : smoothDirac (fun z => f z * ιₘ z) =ᶠ[𝓝 y] fun z => generatorSandwichSum m (f z) := by
    filter_upwards [hΩ.mem_nhds hy] with z hz
    rw [smoothDirac_mul_position_apply ((hs.cliffordSmoothAt hΩ hz).differentiableAt (by simp)),
      (hf z hz).1.2, zero_mul, zero_add, generatorSandwichSum_apply]
  rw [IsGermLocal.smoothRightDirac hev, (IsGermLocal.smoothRightDirac.comp
    IsGermLocal.generatorSandwichSum).eqOn
    ((IsGermLocal.generatorSandwichSum.comp IsGermLocal.smoothRightDirac).neg.sub
      (IsGermLocal.smoothDirac.mul_left fun _ => 2))
    (fun _ hg => smoothRightDirac_generatorSandwichSum hg) hs hΩ hy]
  simp [(hf y hy).1.2, (hf y hy).2]

/-- **[MPS10, p. 5]**: the functions of Proposition 2 are also harmonic, by (4), (5) and the
harmonicity of monogenic functions. -/
theorem SmoothTwoSidedMonogenicOnNhd.smoothLaplacian_position_eq_zero
    (hf : SmoothTwoSidedMonogenicOnNhd f Ω) (hΩ : IsOpen Ω) :
    ∀ y ∈ Ω, smoothLaplacian (smoothPosition f) y = 0 ∧
      smoothLaplacian (fun z => f z * ιₘ z) y = 0 := by
  have hs : CliffordSmoothOn f Ω :=
    (cliffordSmoothOn_iff_forall_cliffordSmoothAt hΩ).2 fun y hy => (hf y hy).1.1
  have hΔ := SmoothMonogenicOnNhd.smoothLaplacian_eqOn_zero (fun y hy => (hf y hy).1) hΩ
  intro y hy
  refine ⟨?_, ?_⟩
  · rw [smoothLaplacian_smoothPosition_eqOn hs hΩ hy]
    simp [smoothPosition, (hf y hy).1.2, hΔ hy]
  · rw [smoothLaplacian_mul_position_eqOn hs hΩ hy]
    simp [(hf y hy).2, hΔ hy]

end Proposition2

/-! ### Harmonic and inframonogenic: the Almansi remark of p. 6 -/

section Almansi

variable {h f₁ f₂ : EuclideanPoint m → EuclideanCliffordAlgebra m} {Ω : Set (EuclideanPoint m)}

local notation "𝓡" => cliffordPolynomialRealize _

/-- **[MPS10, p. 6]**: for `h = f₁ + x f₂` with `f₁`, `f₂` left monogenic in `Ω`,
`∂ₓ h = −m f₂ − 2Eₓ f₂`. -/
theorem smoothDirac_eq_of_eq_add_smoothPosition (hΩ : IsOpen Ω) (h₁ : SmoothMonogenicOnNhd f₁ Ω)
    (h₂ : SmoothMonogenicOnNhd f₂ Ω) (hh : ∀ y ∈ Ω, h y = f₁ y + ιₘ y * f₂ y) :
    ∀ y ∈ Ω, smoothDirac h y = -((m : ℝ) • f₂ y) - (2 : ℝ) • smoothEuler f₂ y := by
  intro y hy
  have hd₁ : DifferentiableAt ℝ (cliffordCoordinates f₁) y := (h₁ y hy).1.differentiableAt (by simp)
  have hd₂ : DifferentiableAt ℝ (cliffordCoordinates f₂) y := (h₂ y hy).1.differentiableAt (by simp)
  have hs₂ : CliffordSmoothOn f₂ Ω :=
    (cliffordSmoothOn_iff_forall_cliffordSmoothAt hΩ).2 fun z hz => (h₂ z hz).1
  have hdx : DifferentiableAt ℝ (cliffordCoordinates (smoothPosition f₂)) y :=
    ((cliffordSmoothOn_smoothPosition hs₂).cliffordSmoothAt hΩ hy).differentiableAt (by simp)
  have hx := smoothDirac_smoothPosition_add hd₂
  rw [(h₂ y hy).2, mul_zero, add_zero] at hx
  rw [smoothDirac_eqOn_of_eqOn hΩ (g := fun z => f₁ z + smoothPosition f₂ z) hh hy,
    smoothDirac_add_apply hd₁ hdx, (h₁ y hy).2, zero_add, hx]
  abel

private theorem smoothRightDirac_neg_apply {G : EuclideanPoint m → EuclideanCliffordAlgebra m}
    {y : EuclideanPoint m} (hG : DifferentiableAt ℝ (cliffordCoordinates G) y) :
    smoothRightDirac (fun z => -G z) y = -smoothRightDirac G y := by
  simp only [smoothRightDirac, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have := smoothPartial_comp_linearMap_apply j (-LinearMap.id) hG
  simp only [LinearMap.neg_apply, LinearMap.id_apply] at this
  rw [this, neg_mul]

/-- **[MPS10, p. 6]**: for `h = f₁ + x f₂` with `f₁`, `f₂` left monogenic in `Ω` (the Almansi
decomposition of a harmonic `h`, `MR02.equation_6`), `h` is inframonogenic in `Ω` iff
`m f₂ + 2Eₓ f₂` is right monogenic in `Ω`. -/
theorem inframonogenicOn_iff_of_eq_add_smoothPosition (hΩ : IsOpen Ω)
    (h₁ : SmoothMonogenicOnNhd f₁ Ω) (h₂ : SmoothMonogenicOnNhd f₂ Ω)
    (hh : ∀ y ∈ Ω, h y = f₁ y + ιₘ y * f₂ y) :
    InframonogenicOn h Ω ↔
      SmoothRightMonogenicOnNhd (fun y => (m : ℝ) • f₂ y + (2 : ℝ) • smoothEuler f₂ y) Ω := by
  have hs₁ : CliffordSmoothOn f₁ Ω :=
    (cliffordSmoothOn_iff_forall_cliffordSmoothAt hΩ).2 fun z hz => (h₁ z hz).1
  have hs₂ : CliffordSmoothOn f₂ Ω :=
    (cliffordSmoothOn_iff_forall_cliffordSmoothAt hΩ).2 fun z hz => (h₂ z hz).1
  have hs : CliffordSmoothOn h Ω :=
    (hs₁.add (cliffordSmoothOn_smoothPosition hs₂)).congr fun y hy => (hh y hy).symm
  set G : EuclideanPoint m → EuclideanCliffordAlgebra m :=
    fun y => (m : ℝ) • f₂ y + (2 : ℝ) • smoothEuler f₂ y
  have hGs : CliffordSmoothOn G Ω := by
    have h1 := hs₂.comp_linearMap ((m : ℝ) • LinearMap.id)
    have h2 := (cliffordSmoothOn_smoothEuler hΩ hs₂).comp_linearMap ((2 : ℝ) • LinearMap.id)
    exact (h1.add h2).congr fun y _ => by simp [G]
  have key : ∀ y ∈ Ω, smoothDirac (smoothRightDirac h) y = -smoothRightDirac G y := by
    intro y hy
    rw [(IsGermLocal.smoothDirac.comp IsGermLocal.smoothRightDirac).eqOn
      (IsGermLocal.smoothRightDirac.comp IsGermLocal.smoothDirac)
      (fun g hg => smoothDirac_smoothRightDirac_comm hg) hs hΩ hy]
    have hev : smoothDirac h =ᶠ[𝓝 y] fun z => -G z := by
      filter_upwards [hΩ.mem_nhds hy] with z hz
      rw [smoothDirac_eq_of_eq_add_smoothPosition hΩ h₁ h₂ hh z hz]
      simp only [G]
      abel
    rw [IsGermLocal.smoothRightDirac hev,
      smoothRightDirac_neg_apply ((hGs.cliffordSmoothAt hΩ hy).differentiableAt (by simp))]
  constructor
  · intro hinf y hy
    refine ⟨hGs.cliffordSmoothAt hΩ hy, ?_⟩
    have := key y hy
    rw [hinf.2 y hy] at this
    exact neg_eq_zero.1 this.symm
  · intro hG
    exact ⟨hs.cliffordContDiffOn 2, fun y hy => by rw [key y hy, (hG y hy).2, neg_zero]⟩

/-- **[MPS10, p. 6]**: if `h` is a harmonic and inframonogenic homogeneous polynomial of degree
`k`, `m ≥ 1`, then in its Almansi decomposition `h = f₁ + x f₂` (`f₁`, `f₂` left monogenic in
`ℝᵐ`), `f₁` is a left monogenic homogeneous polynomial of degree `k` and `f₂` a two-sided monogenic
homogeneous polynomial of degree `k − 1`. -/
theorem exists_twoSided_of_harmonic_inframonogenic_polynomial (hm : 0 < m) {k : ℕ}
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousCliffordSubmodule m k)
    (hharm : ∀ y, smoothLaplacian (cliffordPolynomialRealize m P) y = 0)
    (hinf : InframonogenicOn (cliffordPolynomialRealize m P) univ)
    (h₁ : SmoothMonogenicOnNhd f₁ univ) (h₂ : SmoothMonogenicOnNhd f₂ univ)
    (hh : ∀ y, cliffordPolynomialRealize m P y = f₁ y + ιₘ y * f₂ y) :
    ∃ Q₁ ∈ homogeneousMonogenicSubmodule m k, ∃ Q₂ ∈ homogeneousMonogenicSubmodule m (k - 1),
      PolynomialTwoSidedMonogenic Q₂ ∧ f₁ = cliffordPolynomialRealize m Q₁ ∧
        f₂ = cliffordPolynomialRealize m Q₂ := by
  have hΔ : polynomialLaplacian P = 0 := by
    apply cliffordPolynomialRealize_injective m
    rw [← smoothLaplacian_cliffordPolynomialRealize, map_zero]
    exact funext hharm
  set c : ℝ := (m : ℝ) + 2 * (((k - 1 : ℕ) : ℝ))
  have hc : 0 < c := by positivity
  set Q₂ : CliffordPolynomial m := (-c⁻¹) • polynomialDirac P
  set Q₁ : CliffordPolynomial m := P - polynomialPosition Q₂
  have hQ₂h : Q₂ ∈ homogeneousCliffordSubmodule m (k - 1) :=
    Submodule.smul_of_tower_mem _ _ (polynomialDirac_mem_homogeneous hP)
  have hQ₂m : PolynomialMonogenic Q₂ := by
    show polynomialDirac ((-c⁻¹) • polynomialDirac P) = 0
    rw [← polynomialDiracLinearMap_apply, map_smul, polynomialDiracLinearMap_apply,
      polynomialDirac_sq, hΔ, neg_zero, smul_zero]
  have hk0 : k = 0 → polynomialDirac P = 0 := fun hk => by
    subst hk
    exact ((mem_homogeneousMonogenicSubmodule _).1 (mem_homogeneousMonogenicSubmodule_zero hP)).2
  -- `∂ₓ(x Q₂) = −c Q₂`
  have hxQ : ∀ y, 𝓡 (polynomialDirac (polynomialPosition Q₂)) y = -(c • 𝓡 Q₂ y) := fun y => by
    rw [← smoothDirac_cliffordPolynomialRealize, cliffordPolynomialRealize_polynomialPosition,
      smoothDirac_smoothPosition_of_homogeneous (lam := ((k - 1 : ℕ) : ℝ))
        (fun t _ => by rw [cliffordPolynomialRealize_smul_of_mem_homogeneous hQ₂h,
          Real.rpow_natCast])
        ((polynomialMonogenic_realize_smoothMonogenic hQ₂m).smoothMonogenicAt y)]
    congr 2
    simp only [c]
    ring
  have hQ₁m : PolynomialMonogenic Q₁ := by
    apply cliffordPolynomialRealize_injective m
    rw [map_zero]
    have e : polynomialDirac Q₁ = polynomialDirac P - polynomialDirac (polynomialPosition Q₂) := by
      simp only [Q₁, ← polynomialDiracLinearMap_apply, map_sub]
    rw [e, map_sub]
    funext y
    rw [Pi.sub_apply, hxQ y, Pi.zero_apply, sub_neg_eq_add]
    simp only [Q₂, map_smul, Pi.smul_apply, smul_smul]
    rcases Nat.eq_zero_or_pos k with hk | hk
    · simp [hk0 hk]
    · rw [mul_neg, mul_inv_cancel₀ hc.ne', neg_smul, one_smul, add_neg_cancel]
  have hQ₁h : Q₁ ∈ homogeneousCliffordSubmodule m k := by
    rcases Nat.eq_zero_or_pos k with hk | hk
    · simp [Q₁, Q₂, hk0 hk, hP, polynomialPosition_eq_sum]
    · refine Submodule.sub_mem _ hP ?_
      have := polynomialPosition_mem_homogeneous hQ₂h
      rwa [Nat.sub_add_cancel hk] at this
  -- uniqueness of the Almansi decomposition
  have hreal : ∀ y, 𝓡 P y = 𝓡 Q₁ y + ιₘ y * 𝓡 Q₂ y := fun y => by
    simp only [Q₁, map_sub, cliffordPolynomialRealize_polynomialPosition, Pi.sub_apply,
      smoothPosition, sub_add_cancel]
  set g : ℕ → EuclideanPoint m → EuclideanCliffordAlgebra m :=
    fun j => if j = 0 then fun y => f₁ y - 𝓡 Q₁ y else fun y => f₂ y - 𝓡 Q₂ y
  have hmono : ∀ {F : EuclideanPoint m → EuclideanCliffordAlgebra m} {Q : CliffordPolynomial m},
      SmoothMonogenicOnNhd F univ → PolynomialMonogenic Q →
        CliffordSmoothOn (fun y => F y - 𝓡 Q y) univ ∧
          ∀ y ∈ univ, smoothDirac (fun y => F y - 𝓡 Q y) y = 0 := fun {F Q} hF hQ => by
    obtain ⟨hFs, hFD⟩ := (smoothMonogenicOnNhd_iff_of_isOpen isOpen_univ).1 hF
    have hQs := (polynomialMonogenic_realize_smoothMonogenic hQ)
    have hneg : CliffordSmoothOn (fun y => -𝓡 Q y) univ :=
      (hQs.1.cliffordSmoothOn univ).comp_linearMap (-LinearMap.id)
    refine ⟨(hFs.add hneg).congr fun y _ => (sub_eq_add_neg _ _).symm, fun y hy => ?_⟩
    rw [show (fun y => F y - 𝓡 Q y) = fun y => F y + -𝓡 Q y from funext fun _ => sub_eq_add_neg _ _,
      smoothDirac_add_apply ((hFs.cliffordSmoothAt isOpen_univ hy).differentiableAt (by simp))
        ((hneg.cliffordSmoothAt isOpen_univ hy).differentiableAt (by simp)),
      smoothDirac_neg_apply ((hQs.1.cliffordSmoothAt y).differentiableAt (by simp)),
      hFD hy, hQs.2]
    simp
  have hg : ∀ j < 2, CliffordSmoothOn (g j) univ ∧ ∀ y ∈ univ, smoothDirac (g j) y = 0 :=
    fun j hj => by
      interval_cases j
      · exact hmono h₁ hQ₁m
      · exact hmono h₂ hQ₂m
  have h0 := eqOn_zero_of_sum_posPow hm isOpen_univ (starConvex_univ 0) 2 hg fun y _ => by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, g, posPow, pow_zero,
      one_mul, pow_one, ite_true, one_ne_zero, ite_false]
    have e := (hreal y).symm.trans (hh y)
    calc _ = (f₁ y + ιₘ y * f₂ y) - (𝓡 Q₁ y + ιₘ y * 𝓡 Q₂ y) := by noncomm_ring
      _ = 0 := by rw [e, sub_self]
  have hf₁ : f₁ = 𝓡 Q₁ := funext fun y => sub_eq_zero.1 (by simpa [g] using h0 0 (by norm_num) y trivial)
  have hf₂ : f₂ = 𝓡 Q₂ := funext fun y => sub_eq_zero.1 (by simpa [g] using h0 1 (by norm_num) y trivial)
  refine ⟨Q₁, (mem_homogeneousMonogenicSubmodule _).2 ⟨hQ₁h, hQ₁m⟩, Q₂,
    (mem_homogeneousMonogenicSubmodule _).2 ⟨hQ₂h, hQ₂m⟩, ⟨hQ₂m, ?_⟩, hf₁, hf₂⟩
  -- right monogenicity of `Q₂`, from the inframonogenicity of `h`
  have hG := (inframonogenicOn_iff_of_eq_add_smoothPosition isOpen_univ h₁ h₂ fun y _ => hh y).1 hinf
  have hE : ∀ y, smoothEuler f₂ y = ((k - 1 : ℕ) : ℝ) • f₂ y := fun y => by
    rw [hf₂]
    exact smoothEuler_eq_smul_of_homogeneous
      (fun t _ => by rw [cliffordPolynomialRealize_smul_of_mem_homogeneous hQ₂h, Real.rpow_natCast])
      ((cliffordPolynomialRealize_smooth Q₂).differentiable_cliffordCoordinates y)
  have hGc : (fun y => (m : ℝ) • f₂ y + (2 : ℝ) • smoothEuler f₂ y) = fun y => c • 𝓡 Q₂ y := by
    funext y
    rw [hE y, hf₂, smul_smul, ← add_smul]
  rw [hGc] at hG
  apply cliffordPolynomialRealize_injective m
  rw [← smoothRightDirac_cliffordPolynomialRealize, map_zero]
  funext y
  have h1 := (hG y trivial).2
  have h2 : smoothRightDirac (fun y => c • 𝓡 Q₂ y) y = c • smoothRightDirac (𝓡 Q₂) y := by
    simp only [smoothRightDirac, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := smoothPartial_comp_linearMap_apply j (c • LinearMap.id)
      ((cliffordPolynomialRealize_smooth Q₂).differentiable_cliffordCoordinates y)
    simp only [LinearMap.smul_apply, LinearMap.id_apply] at this
    rw [this, smul_mul_assoc]
  rw [h2] at h1
  exact (smul_eq_zero.1 h1).resolve_left hc.ne'

end Almansi

end CliffordAnalysis
