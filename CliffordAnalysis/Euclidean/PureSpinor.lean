/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Euclidean.FockHermitian

/-!
# Pure spinors under `Pin(2m)`

[DSS92, I.4.9.2, p. 128]: the annihilator `W_a = {v ∈ ℂ^{2m} : v a = 0}` of a nonzero spinor is
isotropic, of dimension at most `m` (`Euclidean/FockSpace.lean`); `a` is pure when the dimension is
`m` (`IsPureSpinor`), the vacuum `1` being one (`isPureSpinor_one`). For `s ∈ Pin(2m)`,
`v ↦ γ(s) v γ(s̄)` keeps complex vectors complex vectors (`cliffordFockHom_mul_fockVector_mem`,
from mathlib's `pinGroup.conjAct_smul_ι_mem_range_ι`), giving an injective linear map of `ℂ^{2m}`
(`fockVectorConj`, injective because a vector acting as `0` is `0`,
`eq_zero_of_fockVector_eq_zero`) that carries `W_a` into `W_{γ(s) a}`; with `s̄` the other way,
`dim W_{γ(s) a} = dim W_a` (`finrank_fockAnnihilator_cliffordFockHom`). So `Pin(2m)` maps pure
spinors to pure spinors (`IsPureSpinor.cliffordFockHom_apply`), and the orbit of the vacuum is pure
(`isPureSpinor_cliffordFockHom_one`): the step `a = g I` pure in the source's inverse map, for the
real group. The vacuum is determined by its annihilator: a spinor killed by `W_1` is a multiple
of `1` (`mem_span_one_of_fockAnnihilator_le`), `W_1` acting through the annihilation operators
(`fockVector_single_add_single`), whose common kernel is `ℂ · 1`
(`eq_smul_one_of_fockAnnihilate_eq_zero`); by covariance the same holds along the orbit
(`mem_span_cliffordFockHom_one`), so there the spinor up to scale is determined by its
annihilator, the source's map `P(S_pure) → IG_n` being injective on the orbit. Even Clifford
numbers keep the parity (`fockParity_mul_cliffordFockHom_of_mem_even`), so the `Spin(2m)`-orbit
of the vacuum consists of pure even forms, pure spinors in `S⁺` (`fockParity_cliffordFockHom_one`).

The source takes pure spinors among the half spinors `S⁺` and lets the complex group `Spin(2n, ℂ)`
act; here they are taken among all spinors and only the real `Pin(2m)` acts.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open CliffordAlgebra

namespace CliffordAnalysis

variable {m : ℕ}

/-- `v ↦ ∑ vₚ γₚ`, as a `ℂ`-linear map. -/
def fockVectorLin : (Fin 2 × Fin m → ℂ) →ₗ[ℂ] Module.End ℂ (FockSpace m) where
  toFun := fockVector
  map_add' v w := by simp only [fockVector, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [fockVector, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum,
      RingHom.id_apply]

/-- A complex vector acting as `0` is `0`: `v v' + v' v = −2 ⟨v, v'⟩`. -/
theorem eq_zero_of_fockVector_eq_zero {v : Fin 2 × Fin m → ℂ} (h : fockVector v = 0) : v = 0 := by
  funext p
  have h1 := fockVector_anticomm v (Pi.single p 1)
  rw [h, zero_mul, mul_zero, add_zero] at h1
  have h2 := (smul_eq_zero.mp h1.symm).resolve_right one_ne_zero
  simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true] at h2
  simpa using h2

theorem fockVectorLin_injective : Function.Injective (fockVectorLin (m := m)) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  exact fun v h => eq_zero_of_fockVector_eq_zero h

/-- A real vector `u` acts as the complex vector with the same coordinates. -/
theorem cliffordFockHom_ι (u : Fin (2 * m) → ℝ) :
    cliffordFockHom m (ι (euclideanQuadraticForm (2 * m)) u) =
      fockVector (fun p => (u (finProdFinEquiv p) : ℂ)) := by
  rw [cliffordFockHom, CliffordAlgebra.lift_ι_apply]
  change Fintype.linearCombination ℝ (fockGen m) u = _
  rw [Fintype.linearCombination_apply, fockVector]
  refine (Fintype.sum_equiv finProdFinEquiv.symm _ _ fun i => ?_)
  rw [← Complex.coe_smul, fockGen, Equiv.apply_symm_apply]

theorem cliffordFockHom_star_mul_self {s : EuclideanCliffordAlgebra (2 * m)}
    (hs : s ∈ pinGroup (euclideanQuadraticForm (2 * m))) :
    cliffordFockHom m (star s) * cliffordFockHom m s = 1 := by
  rw [← map_mul, pinGroup.star_mul_self_of_mem hs, map_one]

/-- **`Pin(2m)` keeps complex vectors complex vectors**: `γ(s) v γ(s̄)` is again a vector. -/
theorem cliffordFockHom_mul_fockVector_mem {s : EuclideanCliffordAlgebra (2 * m)}
    (hs : s ∈ pinGroup (euclideanQuadraticForm (2 * m))) (v : Fin 2 × Fin m → ℂ) :
    cliffordFockHom m s * fockVector v * cliffordFockHom m (star s) ∈
      LinearMap.range (fockVectorLin (m := m)) := by
  let x : (EuclideanCliffordAlgebra (2 * m))ˣ :=
    ⟨s, star s, pinGroup.mul_star_self_of_mem hs, pinGroup.star_mul_self_of_mem hs⟩
  have hgen : ∀ p : Fin 2 × Fin m, cliffordFockHom m s * fockPairGen p *
      cliffordFockHom m (star s) ∈ LinearMap.range (fockVectorLin (m := m)) := by
    intro p
    have h := pinGroup.conjAct_smul_ι_mem_range_ι (x := x) hs
      (standardBasisVector (finProdFinEquiv p))
    rw [ConjAct.units_smul_def, ConjAct.ofConjAct_toConjAct] at h
    obtain ⟨u, hu⟩ := h
    refine ⟨fun q => (u (finProdFinEquiv q) : ℂ), ?_⟩
    change fockVector _ = _
    rw [← cliffordFockHom_ι, hu]
    change cliffordFockHom m (s * _ * star s) = _
    rw [map_mul, map_mul, cliffordFockHom_gen, fockGen, Equiv.symm_apply_apply]
  rw [fockVector, Finset.mul_sum, Finset.sum_mul]
  refine Submodule.sum_mem _ fun p _ => ?_
  rw [mul_smul_comm, smul_mul_assoc]
  exact Submodule.smul_mem _ _ (hgen p)

theorem fockVectorLin_apply (v : Fin 2 × Fin m → ℂ) : fockVectorLin v = fockVector v := rfl

/-- `X ↦ γ(s) X γ(s̄)` on the operators of the Fock space. -/
def fockConjMap (s : EuclideanCliffordAlgebra (2 * m)) :
    Module.End ℂ (Module.End ℂ (FockSpace m)) :=
  LinearMap.mulLeft ℂ (cliffordFockHom m s) ∘ₗ LinearMap.mulRight ℂ (cliffordFockHom m (star s))

theorem fockConjMap_apply (s : EuclideanCliffordAlgebra (2 * m)) (X : Module.End ℂ (FockSpace m)) :
    fockConjMap s X = cliffordFockHom m s * X * cliffordFockHom m (star s) := by
  rw [fockConjMap, LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
    mul_assoc]

theorem fockConjMap_mem_range {s : EuclideanCliffordAlgebra (2 * m)}
    (hs : s ∈ pinGroup (euclideanQuadraticForm (2 * m))) (X : Module.End ℂ (FockSpace m))
    (hX : X ∈ LinearMap.range (fockVectorLin (m := m))) :
    fockConjMap s X ∈ LinearMap.range (fockVectorLin (m := m)) := by
  obtain ⟨v, rfl⟩ := hX
  rw [fockConjMap_apply, fockVectorLin_apply]
  exact cliffordFockHom_mul_fockVector_mem hs v

/-- The linear map `v ↦ v'` of `ℂ^{2m}` with `v' = γ(s) v γ(s̄)`. -/
def fockVectorConj {s : EuclideanCliffordAlgebra (2 * m)}
    (hs : s ∈ pinGroup (euclideanQuadraticForm (2 * m))) :
    (Fin 2 × Fin m → ℂ) →ₗ[ℂ] Fin 2 × Fin m → ℂ :=
  (LinearEquiv.ofInjective _ (fockVectorLin_injective (m := m))).symm.toLinearMap ∘ₗ
    (fockConjMap s).restrict (fockConjMap_mem_range hs) ∘ₗ
    (LinearEquiv.ofInjective _ (fockVectorLin_injective (m := m))).toLinearMap

theorem fockVector_fockVectorConj {s : EuclideanCliffordAlgebra (2 * m)}
    (hs : s ∈ pinGroup (euclideanQuadraticForm (2 * m))) (v : Fin 2 × Fin m → ℂ) :
    fockVector (fockVectorConj hs v) =
      cliffordFockHom m s * fockVector v * cliffordFockHom m (star s) := by
  set e := LinearEquiv.ofInjective _ (fockVectorLin_injective (m := m))
  have h := congrArg Subtype.val
    (e.apply_symm_apply ((fockConjMap s).restrict (fockConjMap_mem_range hs) (e v)))
  rw [← fockVectorLin_apply, ← fockConjMap_apply, ← fockVectorLin_apply]
  exact h

theorem fockVectorConj_injective {s : EuclideanCliffordAlgebra (2 * m)}
    (hs : s ∈ pinGroup (euclideanQuadraticForm (2 * m))) :
    Function.Injective (fockVectorConj hs) := by
  intro v w h
  have h' := congrArg (fun X => cliffordFockHom m (star s) * X * cliffordFockHom m s)
    (congrArg fockVector h)
  simp only [fockVector_fockVectorConj] at h'
  have hc := cliffordFockHom_star_mul_self hs
  simp only [← mul_assoc, hc, one_mul] at h'
  simp only [mul_assoc, hc, mul_one] at h'
  exact fockVectorLin_injective h'

/-- The annihilator `W_a = {v ∈ ℂ^{2m} : v a = 0}` of a spinor. -/
def fockAnnihilator (a : FockSpace m) : Submodule ℂ (Fin 2 × Fin m → ℂ) :=
  LinearMap.ker (LinearMap.applyₗ a ∘ₗ fockVectorLin)

theorem mem_fockAnnihilator {a : FockSpace m} {v : Fin 2 × Fin m → ℂ} :
    v ∈ fockAnnihilator a ↔ fockVector v a = 0 :=
  Iff.rfl

theorem map_fockVectorConj_le {s : EuclideanCliffordAlgebra (2 * m)}
    (hs : s ∈ pinGroup (euclideanQuadraticForm (2 * m))) (a : FockSpace m) :
    (fockAnnihilator a).map (fockVectorConj hs) ≤ fockAnnihilator (cliffordFockHom m s a) := by
  rintro _ ⟨v, hv, rfl⟩
  rw [SetLike.mem_coe, mem_fockAnnihilator] at hv
  rw [mem_fockAnnihilator]
  rw [fockVector_fockVectorConj, Module.End.mul_apply, Module.End.mul_apply,
    ← Module.End.mul_apply (cliffordFockHom m (star s)), cliffordFockHom_star_mul_self hs,
    Module.End.one_apply, hv, map_zero]

theorem finrank_fockAnnihilator_le {s : EuclideanCliffordAlgebra (2 * m)}
    (hs : s ∈ pinGroup (euclideanQuadraticForm (2 * m))) (a : FockSpace m) :
    Module.finrank ℂ (fockAnnihilator a) ≤
      Module.finrank ℂ (fockAnnihilator (cliffordFockHom m s a)) :=
  (Submodule.equivMapOfInjective _ (fockVectorConj_injective hs) _).finrank_eq.trans_le
    (Submodule.finrank_mono (map_fockVectorConj_le hs a))

/-- **`Pin(2m)` keeps the dimension of annihilators** [DSS92, I.4.9.2, p. 128]: `W_{s a}` is the
image of `W_a` under `v ↦ γ(s) v γ(s̄)`. -/
theorem finrank_fockAnnihilator_cliffordFockHom {s : EuclideanCliffordAlgebra (2 * m)}
    (hs : s ∈ pinGroup (euclideanQuadraticForm (2 * m))) (a : FockSpace m) :
    Module.finrank ℂ (fockAnnihilator (cliffordFockHom m s a)) =
      Module.finrank ℂ (fockAnnihilator a) := by
  refine le_antisymm ?_ (finrank_fockAnnihilator_le hs a)
  have h := finrank_fockAnnihilator_le (pinGroup.star_mem hs) (cliffordFockHom m s a)
  rwa [← Module.End.mul_apply, cliffordFockHom_star_mul_self hs, Module.End.one_apply] at h

/-- **`W_{γ(s) a}` is the image of `W_a`** under `v ↦ γ(s) v γ(s̄)` [DSS92, I.4.9.2, p. 128]. -/
theorem map_fockVectorConj_fockAnnihilator {s : EuclideanCliffordAlgebra (2 * m)}
    (hs : s ∈ pinGroup (euclideanQuadraticForm (2 * m))) (a : FockSpace m) :
    (fockAnnihilator a).map (fockVectorConj hs) = fockAnnihilator (cliffordFockHom m s a) :=
  Submodule.eq_of_le_of_finrank_eq (map_fockVectorConj_le hs a) (by
    rw [← (Submodule.equivMapOfInjective _ (fockVectorConj_injective hs) _).finrank_eq,
      finrank_fockAnnihilator_cliffordFockHom hs])

/-- A **pure spinor** [DSS92, I.4.9.2, p. 128]: a nonzero spinor whose annihilator has the maximal
dimension `m`. -/
def IsPureSpinor (a : FockSpace m) : Prop :=
  a ≠ 0 ∧ Module.finrank ℂ (fockAnnihilator a) = m

/-- **The vacuum is a pure spinor.** -/
theorem isPureSpinor_one : IsPureSpinor (1 : FockSpace m) := by
  refine ⟨one_ne_zero, ?_⟩
  have h : fockAnnihilator (1 : FockSpace m) = LinearMap.ker (vacuumConstraint (m := m)) :=
    Submodule.ext fun v => fockVector_one_eq_zero_iff_mem_ker v
  rw [h, finrank_ker_vacuumConstraint]

/-- **`Pin(2m)` maps pure spinors to pure spinors** [DSS92, I.4.9.2, p. 128]. -/
theorem IsPureSpinor.cliffordFockHom_apply {s : EuclideanCliffordAlgebra (2 * m)}
    (hs : s ∈ pinGroup (euclideanQuadraticForm (2 * m))) {a : FockSpace m}
    (ha : IsPureSpinor a) : IsPureSpinor (cliffordFockHom m s a) := by
  refine ⟨fun h0 => ha.1 ?_, by rw [finrank_fockAnnihilator_cliffordFockHom hs, ha.2]⟩
  have := congrArg (cliffordFockHom m (star s)) h0
  rwa [← Module.End.mul_apply, cliffordFockHom_star_mul_self hs, Module.End.one_apply,
    map_zero] at this

/-- **The `Pin(2m)`-orbit of the vacuum consists of pure spinors** [DSS92, I.4.9.2, p. 128]. -/
theorem isPureSpinor_cliffordFockHom_one {s : EuclideanCliffordAlgebra (2 * m)}
    (hs : s ∈ pinGroup (euclideanQuadraticForm (2 * m))) :
    IsPureSpinor (cliffordFockHom m s 1) :=
  isPureSpinor_one.cliffordFockHom_apply hs

/-- `v = w_{0j} + i w_{1j}` acts as `−2 aⱼ`. -/
theorem fockVector_single_add_single (j : Fin m) :
    fockVector (Pi.single (0, j) 1 + Pi.single (1, j) Complex.I) = (-2 : ℂ) • fockAnnihilate j := by
  rw [← fockVectorLin_apply, map_add, fockVectorLin_apply, fockVectorLin_apply, fockVector,
    fockVector, Finset.sum_eq_single (0, j), Finset.sum_eq_single (1, j)]
  · simp only [Pi.single_eq_same, fockPairGen, Fin.isValue, ↓reduceIte, one_ne_zero, one_smul]
    rw [smul_add, smul_smul, smul_smul, Complex.I_mul_I]
    module
  all_goals first
    | exact fun p _ hp => by simp [hp]
    | exact fun h => absurd (Finset.mem_univ _) h

/-- **The vacuum is determined by its annihilator** [DSS92, I.4.9.2, p. 128]: a spinor killed by
every `v ∈ W_1` is a multiple of `1`. -/
theorem mem_span_one_of_fockAnnihilator_le {b : FockSpace m}
    (h : fockAnnihilator (1 : FockSpace m) ≤ fockAnnihilator b) :
    b ∈ Submodule.span ℂ {(1 : FockSpace m)} := by
  have hj : ∀ j, fockAnnihilate j b = 0 := fun j => by
    have hv : Pi.single (0, j) 1 + Pi.single (1, j) Complex.I ∈
        fockAnnihilator (1 : FockSpace m) := by
      rw [mem_fockAnnihilator, fockVector_one_eq_zero_iff]
      intro k
      by_cases hk : k = j
      · subst hk
        simp [Complex.I_mul_I]
      · simp [hk]
    have := h hv
    rw [mem_fockAnnihilator, fockVector_single_add_single, LinearMap.smul_apply] at this
    exact (smul_eq_zero.mp this).resolve_left (by norm_num)
  rw [eq_smul_one_of_fockAnnihilate_eq_zero hj]
  exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)

/-- **A spinor of the vacuum orbit is determined by its annihilator** [DSS92, I.4.9.2, p. 128]:
for `s ∈ Pin(2m)`, a spinor killed by every `v ∈ W_{γ(s) 1}` is a multiple of `γ(s) 1`. -/
theorem mem_span_cliffordFockHom_one {s : EuclideanCliffordAlgebra (2 * m)}
    (hs : s ∈ pinGroup (euclideanQuadraticForm (2 * m))) {b : FockSpace m}
    (h : fockAnnihilator (cliffordFockHom m s 1) ≤ fockAnnihilator b) :
    b ∈ Submodule.span ℂ {cliffordFockHom m s 1} := by
  have hb : cliffordFockHom m (star s) b ∈ Submodule.span ℂ {(1 : FockSpace m)} := by
    refine mem_span_one_of_fockAnnihilator_le fun v hv => ?_
    have hv' := h (show fockVectorConj hs v ∈ fockAnnihilator (cliffordFockHom m s 1) by
      rw [mem_fockAnnihilator, fockVector_fockVectorConj, Module.End.mul_apply,
        Module.End.mul_apply, ← Module.End.mul_apply (cliffordFockHom m (star s)),
        cliffordFockHom_star_mul_self hs, Module.End.one_apply, (mem_fockAnnihilator).mp hv,
        map_zero])
    rw [mem_fockAnnihilator, fockVector_fockVectorConj] at hv'
    rw [mem_fockAnnihilator]
    have := congrArg (cliffordFockHom m (star s)) hv'
    rwa [map_zero, Module.End.mul_apply, Module.End.mul_apply, ← Module.End.mul_apply
      (cliffordFockHom m (star s)) (cliffordFockHom m s), cliffordFockHom_star_mul_self hs,
      Module.End.one_apply] at this
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hb
  have h1 : cliffordFockHom m (1 : EuclideanCliffordAlgebra (2 * m)) = 1 := map_one _
  have := congrArg (cliffordFockHom m s) hc
  rw [map_smul, ← Module.End.mul_apply, ← map_mul, pinGroup.mul_star_self_of_mem hs, h1,
    Module.End.one_apply] at this
  exact Submodule.mem_span_singleton.mpr ⟨c, this⟩

theorem fockParity_mul_cliffordFockHom_ι (u : Fin (2 * m) → ℝ) :
    fockParity m * cliffordFockHom m (ι (euclideanQuadraticForm (2 * m)) u) =
      -(cliffordFockHom m (ι (euclideanQuadraticForm (2 * m)) u) * fockParity m) := by
  rw [cliffordFockHom, CliffordAlgebra.lift_ι_apply]
  change fockParity m * Fintype.linearCombination ℝ (fockGen m) u =
    -(Fintype.linearCombination ℝ (fockGen m) u * fockParity m)
  simp only [Fintype.linearCombination_apply, Finset.mul_sum, Finset.sum_mul, mul_smul_comm,
    smul_mul_assoc, fockGen_mul_fockParity, smul_neg, Finset.sum_neg_distrib, neg_neg]

/-- **The parity twists the representation**: `ξ̂ ↦ γ(x) ξ` becomes `γ(x̂)`, `P γ(x) = γ(x̂) P`. -/
theorem fockParity_mul_cliffordFockHom (x : EuclideanCliffordAlgebra (2 * m)) :
    fockParity m * cliffordFockHom m x = cliffordFockHom m (involute x) * fockParity m := by
  induction x using CliffordAlgebra.induction with
  | algebraMap r => rw [involute.commutes, AlgHom.commutes, Algebra.commutes]
  | ι u =>
    rw [involute_ι, map_neg, fockParity_mul_cliffordFockHom_ι]
    exact LinearMap.ext fun ξ => rfl
  | mul x y hx hy =>
    refine LinearMap.ext fun ξ => ?_
    have hx' := fun y => LinearMap.congr_fun hx y
    have hy' := fun y => LinearMap.congr_fun hy y
    simp only [Module.End.mul_apply] at hx' hy'
    simp only [map_mul, Module.End.mul_apply, hx', hy']
  | add x y hx hy => rw [map_add, map_add, map_add, mul_add, add_mul, hx, hy]

/-- **Even Clifford numbers keep the parity**: `γ(x)` commutes with `ξ ↦ ξ̂` for `x` even. -/
theorem fockParity_mul_cliffordFockHom_of_mem_even {x : EuclideanCliffordAlgebra (2 * m)}
    (hx : x ∈ evenOdd (euclideanQuadraticForm (2 * m)) 0) :
    fockParity m * cliffordFockHom m x = cliffordFockHom m x * fockParity m := by
  rw [fockParity_mul_cliffordFockHom, involute_eq_of_mem_even hx]

/-- **The `Spin(2m)`-orbit of the vacuum consists of pure even forms** [DSS92, I.4.9.2, p. 128]:
pure spinors in `S⁺`, the parity fixing `γ(s) 1`. -/
theorem fockParity_cliffordFockHom_one {s : EuclideanCliffordAlgebra (2 * m)}
    (hs : s ∈ spinGroup (euclideanQuadraticForm (2 * m))) :
    fockParity m (cliffordFockHom m s 1) = cliffordFockHom m s 1 ∧
      IsPureSpinor (cliffordFockHom m s 1) := by
  refine ⟨?_, isPureSpinor_cliffordFockHom_one hs.1⟩
  have he : s ∈ evenOdd (euclideanQuadraticForm (2 * m)) 0 := by
    rw [← even_toSubmodule]
    exact hs.2
  rw [← Module.End.mul_apply, fockParity_mul_cliffordFockHom_of_mem_even he, Module.End.mul_apply]
  congr 1
  simp [fockParity]

end CliffordAnalysis
