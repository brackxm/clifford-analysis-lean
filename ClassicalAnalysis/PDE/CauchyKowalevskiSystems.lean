/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.PDE.CauchyKowalevski

/-!
# Cauchy–Kowalevski for first-order quasilinear systems

The corollaries of the order-`k` theorem `cauchyKowalevski` for `k = 1`. The jets of order one
are `h` itself (the index `(0, 0)`) and the space derivatives `∂_{xⱼ} h` (the indices
`(0, eⱼ)`), so the quasilinear system
`∂_t u = ∑ⱼ Aⱼ(x, t, u) ∂_{xⱼ} u + B(x, t, u)`, `u(x, 0) = u₀(x)`,
with `Aⱼ` matrix valued, is the system of order one with the nonlinearity
`F(x, t, Y) = ∑ⱼ Aⱼ(x, t, Y₍₀,₀₎) Y₍₀,eⱼ₎ + B(x, t, Y₍₀,₀₎)`, analytic at the base jet when the
`Aⱼ`, `B` are analytic at `(0, 0, u₀(0))`.

The benchmark form is the scalar equation `∂_t u = Du(F(x, t, u), 0) + f(x, t, u)` with
`F : ℝᵈ × ℝ × ℝ → ℝᵈ`, `f`, `u₀` analytic everywhere and the data given at an arbitrary base point
`x₀`: the problem "cauchy_kovalevskaya" of the Lean evaluation suite `lean-lang.org/eval`, after
O. Knill, *Some Fundamental Theorems in Mathematics*, §32. The directional derivative
`Du(p)(F, 0)` is `∑ⱼ Fⱼ ∂_{xⱼ} u` by linearity of `Du(p)` alone, and the base point is moved to
the origin by a translation.

* `ckJetZero`, `ckJetSpace` — the jet indices `(0, 0)` and `(0, eⱼ)` of order one.
* `quasilinearF`, `quasilinearScalarF` — the nonlinearity of a quasilinear system (equation).
* `cauchyKowalevski_quasilinear` — **the Cauchy–Kowalevski theorem for first-order quasilinear
  systems**.
* `cauchyKowalevski_quasilinear_scalar` — the scalar quasilinear equation.
* `clm_apply_prod_zero` — `L(w, 0) = ∑ⱼ wⱼ L(eⱼ, 0)`.
* `cauchy_kovalevskaya` — **the benchmark form**: base point `x₀`, transport term `Du(F, 0)`.

Clifford-free; part of the classical Cauchy–Kowalevski theorem
(`ClassicalAnalysis/PDE/CauchyKowalevski.lean`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

namespace ClassicalAnalysis

variable {n : ℕ}

/-! ## The jets of order one -/

/-- The jet index `(0, 0)` of `h` itself. -/
def ckJetZero (n : ℕ) : ckJetIndex n 1 := ⟨(0, 0), mem_ckJetIndex.2 ⟨one_pos, by simp⟩⟩

/-- The jet index `(0, eⱼ)` of `∂_{xⱼ} h`. -/
def ckJetSpace (j : Fin n) : ckJetIndex n 1 :=
  ⟨(0, Pi.single j 1), mem_ckJetIndex.2 ⟨one_pos, by simp⟩⟩

/-- The jet component `(0, 0)` of `h` is `h`. -/
theorem mixedPartial_ckJetZero {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (h : EuclideanSpace ℝ (Fin n) × ℝ → V) (p : EuclideanSpace ℝ (Fin n) × ℝ) :
    mixedPartial (ckJetZero n).1.1 (ckJetZero n).1.2 h p = h p := by
  change mixedPartial 0 0 h p = h p
  rw [mixedPartial_zero_zero]

/-- The jet component `(0, eⱼ)` of `h` is `Dh(p)(eⱼ, 0)`. -/
theorem mixedPartial_ckJetSpace {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (j : Fin n) (h : EuclideanSpace ℝ (Fin n) × ℝ → V) (p : EuclideanSpace ℝ (Fin n) × ℝ) :
    mixedPartial (ckJetSpace j).1.1 (ckJetSpace j).1.2 h p =
      fderiv ℝ h p (EuclideanSpace.single j 1, 0) :=
  mixedPartial_zero_single j h p

/-- The projection `(x, t, Y) ↦ (x, t, Y₍₀,₀₎)` of the jet space of order one. -/
def ckJetZeroProj (n : ℕ) (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W] :
    (EuclideanSpace ℝ (Fin n) × ℝ × (ckJetIndex n 1 → W)) →L[ℝ]
      (EuclideanSpace ℝ (Fin n) × ℝ × W) :=
  (ContinuousLinearMap.id ℝ _).prodMap ((ContinuousLinearMap.id ℝ ℝ).prodMap
    (ContinuousLinearMap.proj (ckJetZero n)))

/-- `ckJetZeroProj (x, t, Y) = (x, t, Y₍₀,₀₎)`. -/
@[simp] theorem ckJetZeroProj_apply {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (y : EuclideanSpace ℝ (Fin n) × ℝ × (ckJetIndex n 1 → W)) :
    ckJetZeroProj n W y = (y.1, y.2.1, y.2.2 (ckJetZero n)) := rfl

/-- The base jet of order one of the data `u₀` projects to `(0, 0, u₀(0))`. -/
theorem ckJetZeroProj_base {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (u₀ : EuclideanSpace ℝ (Fin n) → W) :
    ckJetZeroProj n W
        ((0 : EuclideanSpace ℝ (Fin n)), (0 : ℝ), fun ι : ckJetIndex n 1 =>
          dataPartial ι.1.2 ((fun _ : ℕ => u₀) ι.1.1) 0) = (0, 0, u₀ 0) := by
  rw [ckJetZeroProj_apply]
  change ((0 : EuclideanSpace ℝ (Fin n)), (0 : ℝ), dataPartial 0 u₀ 0) = _
  rw [dataPartial_zero]

/-! ## Quasilinear systems -/

variable {N : ℕ}

/-- The nonlinearity `F(x, t, Y) = ∑ⱼ Aⱼ(x, t, Y₍₀,₀₎) Y₍₀,eⱼ₎ + B(x, t, Y₍₀,₀₎)` of the
quasilinear system `∂_t u = ∑ⱼ Aⱼ(x, t, u) ∂_{xⱼ} u + B(x, t, u)`. -/
def quasilinearF (A : Fin n → EuclideanSpace ℝ (Fin n) × ℝ × (Fin N → ℝ) → (Fin N → Fin N → ℝ))
    (B : EuclideanSpace ℝ (Fin n) × ℝ × (Fin N → ℝ) → (Fin N → ℝ)) :
    EuclideanSpace ℝ (Fin n) × ℝ × (ckJetIndex n 1 → Fin N → ℝ) → (Fin N → ℝ) := fun y =>
  ∑ j, (fun i => ∑ l, A j (y.1, y.2.1, y.2.2 (ckJetZero n)) i l * y.2.2 (ckJetSpace j) l) +
    B (y.1, y.2.1, y.2.2 (ckJetZero n))

/-- `F` at the jet of `u` is the right-hand side of the quasilinear system. -/
theorem quasilinearF_jet
    (A : Fin n → EuclideanSpace ℝ (Fin n) × ℝ × (Fin N → ℝ) → (Fin N → Fin N → ℝ))
    (B : EuclideanSpace ℝ (Fin n) × ℝ × (Fin N → ℝ) → (Fin N → ℝ))
    (u : EuclideanSpace ℝ (Fin n) × ℝ → (Fin N → ℝ)) (p : EuclideanSpace ℝ (Fin n) × ℝ) :
    quasilinearF A B (p.1, p.2, fun ι => mixedPartial ι.1.1 ι.1.2 u p) =
      ∑ j, (fun i => ∑ l, A j (p.1, p.2, u p) i l *
        fderiv ℝ u p (EuclideanSpace.single j 1, 0) l) + B (p.1, p.2, u p) := by
  simp only [quasilinearF, mixedPartial_ckJetZero, mixedPartial_ckJetSpace]

/-- `F` is analytic at the base jet when the `Aⱼ` and `B` are analytic at `(0, 0, u₀(0))`. -/
theorem analyticAt_quasilinearF
    {A : Fin n → EuclideanSpace ℝ (Fin n) × ℝ × (Fin N → ℝ) → (Fin N → Fin N → ℝ)}
    {B : EuclideanSpace ℝ (Fin n) × ℝ × (Fin N → ℝ) → (Fin N → ℝ)}
    {u₀ : EuclideanSpace ℝ (Fin n) → (Fin N → ℝ)}
    (hA : ∀ j, AnalyticAt ℝ (A j) (0, 0, u₀ 0)) (hB : AnalyticAt ℝ B (0, 0, u₀ 0)) :
    AnalyticAt ℝ (quasilinearF A B)
      (0, 0, fun ι => dataPartial ι.1.2 ((fun _ : ℕ => u₀) ι.1.1) 0) := by
  set z := ((0 : EuclideanSpace ℝ (Fin n)), (0 : ℝ),
    fun ι : ckJetIndex n 1 => dataPartial ι.1.2 ((fun _ : ℕ => u₀) ι.1.1) 0)
  have hπ := ckJetZeroProj_base (n := n) u₀
  have hA' : ∀ j i l, AnalyticAt ℝ (fun y => A j (ckJetZeroProj n (Fin N → ℝ) y) i l) z :=
    fun j i l => (analyticAt_pi_iff.1 (analyticAt_pi_iff.1
      ((hA j).comp_of_eq ((ckJetZeroProj n (Fin N → ℝ)).analyticAt z) hπ) i) l)
  have hB' : AnalyticAt ℝ (fun y => B (ckJetZeroProj n (Fin N → ℝ) y)) z :=
    hB.comp_of_eq ((ckJetZeroProj n (Fin N → ℝ)).analyticAt z) hπ
  have hY : ∀ j l, AnalyticAt ℝ
      (fun y : EuclideanSpace ℝ (Fin n) × ℝ × (ckJetIndex n 1 → Fin N → ℝ) =>
        y.2.2 (ckJetSpace j) l) z := fun j l =>
    (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℝ) l).comp
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ckJetIndex n 1 => Fin N → ℝ)
        (ckJetSpace j)).comp
        ((ContinuousLinearMap.snd ℝ ℝ _).comp (ContinuousLinearMap.snd ℝ _ _)))).analyticAt z)
  refine AnalyticAt.add ?_ hB'
  refine Finset.analyticAt_fun_sum _ fun j _ => AnalyticAt.pi fun i => ?_
  exact Finset.analyticAt_fun_sum _ fun l _ => (hA' j i l).mul (hY j l)

/-- **The Cauchy–Kowalevski theorem for first-order quasilinear systems.** The system
`∂_t u = ∑ⱼ Aⱼ(x, t, u) ∂_{xⱼ} u + B(x, t, u)`, `u : ℝⁿ × ℝ → ℝᴺ`, with data `u(x, 0) = u₀(x)`,
the matrices `Aⱼ` and `B` analytic at `(0, 0, u₀(0))` and `u₀` analytic at `0`, has a solution
analytic on an open preconnected neighbourhood `U` of the origin, unique among the analytic
solutions on `U` with these data. -/
theorem cauchyKowalevski_quasilinear
    (A : Fin n → EuclideanSpace ℝ (Fin n) × ℝ × (Fin N → ℝ) → (Fin N → Fin N → ℝ))
    (B : EuclideanSpace ℝ (Fin n) × ℝ × (Fin N → ℝ) → (Fin N → ℝ))
    (u₀ : EuclideanSpace ℝ (Fin n) → (Fin N → ℝ))
    (hA : ∀ j, AnalyticAt ℝ (A j) (0, 0, u₀ 0)) (hB : AnalyticAt ℝ B (0, 0, u₀ 0))
    (hu₀ : AnalyticAt ℝ u₀ 0) :
    ∃ U, IsOpen U ∧ IsPreconnected U ∧ ((0 : EuclideanSpace ℝ (Fin n)), (0 : ℝ)) ∈ U ∧
      ∃ u : EuclideanSpace ℝ (Fin n) × ℝ → (Fin N → ℝ), AnalyticOnNhd ℝ u U ∧
        (∀ x, (x, (0 : ℝ)) ∈ U → u (x, 0) = u₀ x) ∧
        (∀ p ∈ U, fderiv ℝ u p (0, 1) = ∑ j, (fun i => ∑ l, A j (p.1, p.2, u p) i l *
            fderiv ℝ u p (EuclideanSpace.single j 1, 0) l) + B (p.1, p.2, u p)) ∧
        ∀ v, AnalyticOnNhd ℝ v U → (∀ x, (x, (0 : ℝ)) ∈ U → v (x, 0) = u₀ x) →
          (∀ p ∈ U, fderiv ℝ v p (0, 1) = ∑ j, (fun i => ∑ l, A j (p.1, p.2, v p) i l *
            fderiv ℝ v p (EuclideanSpace.single j 1, 0) l) + B (p.1, p.2, v p)) →
          Set.EqOn v u U := by
  obtain ⟨U, hUo, hUc, hU0, u, hu, hP, hD, huniq⟩ := cauchyKowalevski one_pos
    (quasilinearF A B) (fun _ => u₀) (fun _ _ => hu₀) (analyticAt_quasilinearF hA hB)
  refine ⟨U, hUo, hUc, hU0, u, hu, fun x hx => ?_, fun p hp => ?_, fun v hv hvD hvP => ?_⟩
  · simpa using hD x hx 0 one_pos
  · rw [← mixedPartial_one_zero, hP p hp, quasilinearF_jet]
  · refine huniq v hv (fun p hp => ?_) (fun x hx j hj => ?_)
    · rw [mixedPartial_one_zero, hvP p hp, quasilinearF_jet]
    · obtain rfl : j = 0 := by omega
      simpa using hvD x hx

/-! ## Scalar quasilinear equations -/

/-- The nonlinearity `F(x, t, Y) = ∑ⱼ Aⱼ(x, t, Y₍₀,₀₎) Y₍₀,eⱼ₎ + B(x, t, Y₍₀,₀₎)` of the scalar
quasilinear equation `∂_t u = ∑ⱼ Aⱼ(x, t, u) ∂_{xⱼ} u + B(x, t, u)`. -/
def quasilinearScalarF (A : Fin n → EuclideanSpace ℝ (Fin n) × ℝ × ℝ → ℝ)
    (B : EuclideanSpace ℝ (Fin n) × ℝ × ℝ → ℝ) :
    EuclideanSpace ℝ (Fin n) × ℝ × (ckJetIndex n 1 → ℝ) → ℝ := fun y =>
  ∑ j, A j (y.1, y.2.1, y.2.2 (ckJetZero n)) * y.2.2 (ckJetSpace j) +
    B (y.1, y.2.1, y.2.2 (ckJetZero n))

/-- `F` at the jet of `u` is the right-hand side of the scalar quasilinear equation. -/
theorem quasilinearScalarF_jet (A : Fin n → EuclideanSpace ℝ (Fin n) × ℝ × ℝ → ℝ)
    (B : EuclideanSpace ℝ (Fin n) × ℝ × ℝ → ℝ) (u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ)
    (p : EuclideanSpace ℝ (Fin n) × ℝ) :
    quasilinearScalarF A B (p.1, p.2, fun ι => mixedPartial ι.1.1 ι.1.2 u p) =
      ∑ j, A j (p.1, p.2, u p) * fderiv ℝ u p (EuclideanSpace.single j 1, 0) +
        B (p.1, p.2, u p) := by
  simp only [quasilinearScalarF, mixedPartial_ckJetZero, mixedPartial_ckJetSpace]

/-- The scalar `F` is analytic at the base jet when the `Aⱼ` and `B` are analytic at
`(0, 0, u₀(0))`. -/
theorem analyticAt_quasilinearScalarF {A : Fin n → EuclideanSpace ℝ (Fin n) × ℝ × ℝ → ℝ}
    {B : EuclideanSpace ℝ (Fin n) × ℝ × ℝ → ℝ} {u₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hA : ∀ j, AnalyticAt ℝ (A j) (0, 0, u₀ 0)) (hB : AnalyticAt ℝ B (0, 0, u₀ 0)) :
    AnalyticAt ℝ (quasilinearScalarF A B)
      (0, 0, fun ι => dataPartial ι.1.2 ((fun _ : ℕ => u₀) ι.1.1) 0) := by
  set z := ((0 : EuclideanSpace ℝ (Fin n)), (0 : ℝ),
    fun ι : ckJetIndex n 1 => dataPartial ι.1.2 ((fun _ : ℕ => u₀) ι.1.1) 0)
  have hπ := ckJetZeroProj_base (n := n) u₀
  have hY : ∀ j, AnalyticAt ℝ
      (fun y : EuclideanSpace ℝ (Fin n) × ℝ × (ckJetIndex n 1 → ℝ) => y.2.2 (ckJetSpace j)) z :=
    fun j => (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ckJetIndex n 1 => ℝ)
      (ckJetSpace j)).comp
        ((ContinuousLinearMap.snd ℝ ℝ _).comp (ContinuousLinearMap.snd ℝ _ _))).analyticAt z)
  refine AnalyticAt.add ?_ (hB.comp_of_eq ((ckJetZeroProj n ℝ).analyticAt z) hπ)
  exact Finset.analyticAt_fun_sum _ fun j _ =>
    ((hA j).comp_of_eq ((ckJetZeroProj n ℝ).analyticAt z) hπ).mul (hY j)

/-- **The Cauchy–Kowalevski theorem for a scalar quasilinear equation.** The equation
`∂_t u = ∑ⱼ Aⱼ(x, t, u) ∂_{xⱼ} u + B(x, t, u)`, `u : ℝⁿ × ℝ → ℝ`, with data `u(x, 0) = u₀(x)`,
the `Aⱼ` and `B` analytic at `(0, 0, u₀(0))` and `u₀` analytic at `0`, has a solution analytic on
an open preconnected neighbourhood `U` of the origin, unique among the analytic solutions on `U`
with these data. -/
theorem cauchyKowalevski_quasilinear_scalar (A : Fin n → EuclideanSpace ℝ (Fin n) × ℝ × ℝ → ℝ)
    (B : EuclideanSpace ℝ (Fin n) × ℝ × ℝ → ℝ) (u₀ : EuclideanSpace ℝ (Fin n) → ℝ)
    (hA : ∀ j, AnalyticAt ℝ (A j) (0, 0, u₀ 0)) (hB : AnalyticAt ℝ B (0, 0, u₀ 0))
    (hu₀ : AnalyticAt ℝ u₀ 0) :
    ∃ U, IsOpen U ∧ IsPreconnected U ∧ ((0 : EuclideanSpace ℝ (Fin n)), (0 : ℝ)) ∈ U ∧
      ∃ u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ, AnalyticOnNhd ℝ u U ∧
        (∀ x, (x, (0 : ℝ)) ∈ U → u (x, 0) = u₀ x) ∧
        (∀ p ∈ U, fderiv ℝ u p (0, 1) = ∑ j, A j (p.1, p.2, u p) *
            fderiv ℝ u p (EuclideanSpace.single j 1, 0) + B (p.1, p.2, u p)) ∧
        ∀ v, AnalyticOnNhd ℝ v U → (∀ x, (x, (0 : ℝ)) ∈ U → v (x, 0) = u₀ x) →
          (∀ p ∈ U, fderiv ℝ v p (0, 1) = ∑ j, A j (p.1, p.2, v p) *
            fderiv ℝ v p (EuclideanSpace.single j 1, 0) + B (p.1, p.2, v p)) →
          Set.EqOn v u U := by
  obtain ⟨U, hUo, hUc, hU0, u, hu, hP, hD, huniq⟩ := cauchyKowalevski_scalar one_pos
    (quasilinearScalarF A B) (fun _ => u₀) (fun _ _ => hu₀) (analyticAt_quasilinearScalarF hA hB)
  refine ⟨U, hUo, hUc, hU0, u, hu, fun x hx => ?_, fun p hp => ?_, fun v hv hvD hvP => ?_⟩
  · simpa using hD x hx 0 one_pos
  · rw [← mixedPartial_one_zero, hP p hp, quasilinearScalarF_jet]
  · refine huniq v hv (fun p hp => ?_) (fun x hx j hj => ?_)
    · rw [mixedPartial_one_zero, hvP p hp, quasilinearScalarF_jet]
    · obtain rfl : j = 0 := by omega
      simpa using hvD x hx

/-! ## The benchmark form -/

/-- `L(w, 0) = ∑ⱼ wⱼ L(eⱼ, 0)` for a continuous linear form `L` on `ℝⁿ × ℝ`. -/
theorem clm_apply_prod_zero (L : (EuclideanSpace ℝ (Fin n) × ℝ) →L[ℝ] ℝ)
    (w : EuclideanSpace ℝ (Fin n)) :
    L (w, 0) = ∑ j, w j * L (EuclideanSpace.single j 1, 0) := by
  have hw : ((w, 0) : EuclideanSpace ℝ (Fin n) × ℝ) =
      ∑ j, w j • ((EuclideanSpace.single j 1 : EuclideanSpace ℝ (Fin n)), (0 : ℝ)) := by
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_sum]
      simp only [Prod.smul_mk, smul_zero]
      conv_lhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr w]
      simp only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply]
    · rw [Prod.snd_sum]
      simp
  rw [hw, map_sum]
  simp only [map_smul, smul_eq_mul]

/-- **The Cauchy–Kowalevski theorem, benchmark form** (the problem "cauchy_kovalevskaya" of
`lean-lang.org/eval`, after O. Knill, *Some Fundamental Theorems in Mathematics*, §32). For
`F : ℝᵈ × ℝ × ℝ → ℝᵈ`, `f` and `u₀` analytic everywhere and a base point `x₀`, the equation
`∂_t u = Du(F(x, t, u), 0) + f(x, t, u)` with `u(x, 0) = u₀(x)` has a solution analytic on an open
neighbourhood `U` of `(x₀, 0)`, unique among the analytic solutions on `U` with these data. -/
theorem cauchy_kovalevskaya {d : ℕ}
    (F : EuclideanSpace ℝ (Fin d) × ℝ × ℝ → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) × ℝ × ℝ → ℝ) (u₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (hF : AnalyticOnNhd ℝ F Set.univ) (hf : AnalyticOnNhd ℝ f Set.univ)
    (hu₀ : AnalyticOnNhd ℝ u₀ Set.univ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    ∃ U u, (x₀, (0 : ℝ)) ∈ U ∧ IsOpen U ∧ AnalyticOnNhd ℝ u U ∧
      (∀ x, (x, (0 : ℝ)) ∈ U → u (x, 0) = u₀ x) ∧
      (∀ p ∈ U, fderiv ℝ u p (0, 1) = fderiv ℝ u p (F (p.1, p.2, u p), 0) + f (p.1, p.2, u p)) ∧
      (∀ v, AnalyticOnNhd ℝ v U → (∀ x, (x, (0 : ℝ)) ∈ U → v (x, 0) = u₀ x) →
        (∀ p ∈ U, fderiv ℝ v p (0, 1) = fderiv ℝ v p (F (p.1, p.2, v p), 0) +
          f (p.1, p.2, v p)) →
        ∀ p ∈ U, u p = v p) := by
  set c : EuclideanSpace ℝ (Fin d) × ℝ × ℝ := (x₀, 0, 0)
  set a : EuclideanSpace ℝ (Fin d) × ℝ := (x₀, 0)
  let A : Fin d → EuclideanSpace ℝ (Fin d) × ℝ × ℝ → ℝ := fun j y => F (y + c) j
  let B : EuclideanSpace ℝ (Fin d) × ℝ × ℝ → ℝ := fun y => f (y + c)
  let w₀ : EuclideanSpace ℝ (Fin d) → ℝ := fun x => u₀ (x + x₀)
  have hc : ∀ y : EuclideanSpace ℝ (Fin d) × ℝ × ℝ, y + c = (y.1 + x₀, y.2.1, y.2.2) := fun y => by
    simp [c, Prod.ext_iff]
  have hA : ∀ j, AnalyticAt ℝ (A j) (0, 0, w₀ 0) := fun j =>
    ((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).analyticAt _).comp
      ((hF _ (Set.mem_univ _)).comp (analyticAt_id.add analyticAt_const))
  have hB : AnalyticAt ℝ B (0, 0, w₀ 0) :=
    (hf _ (Set.mem_univ _)).comp (analyticAt_id.add analyticAt_const)
  have hw₀ : AnalyticAt ℝ w₀ 0 :=
    (hu₀ _ (Set.mem_univ _)).comp (analyticAt_id.add analyticAt_const)
  obtain ⟨W, hWo, -, hW0, w, hw, hwD, hwP, hwu⟩ :=
    cauchyKowalevski_quasilinear_scalar A B w₀ hA hB hw₀
  -- the transport term in coordinates
  have hT : ∀ (g : EuclideanSpace ℝ (Fin d) × ℝ → ℝ) (q : EuclideanSpace ℝ (Fin d) × ℝ),
      fderiv ℝ g q (F (q.1 + x₀, q.2, g q), 0) =
        ∑ j, A j (q.1, q.2, g q) * fderiv ℝ g q (EuclideanSpace.single j 1, 0) := fun g q => by
    rw [clm_apply_prod_zero]
    simp only [A, hc]
  have hmem : ∀ p : EuclideanSpace ℝ (Fin d) × ℝ, p ∈ (fun q => q - a) ⁻¹' W ↔ p - a ∈ W :=
    fun _ => Iff.rfl
  have hxa : ∀ x : EuclideanSpace ℝ (Fin d), (x, (0 : ℝ)) - a = (x - x₀, 0) := fun x => by
    simp [a]
  refine ⟨(fun q => q - a) ⁻¹' W, fun p => w (p - a), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hmem, sub_self]
    exact hW0
  · exact hWo.preimage (continuous_id.sub continuous_const)
  · intro p hp
    exact AnalyticAt.comp (g := w) (f := fun q => q - a) (hw _ hp)
      (analyticAt_id.sub analyticAt_const)
  · intro x hx
    rw [hmem, hxa] at hx
    simp only [hxa]
    rw [hwD _ hx]
    simp [w₀]
  · intro p hp
    rw [hmem] at hp
    simp only [fderiv_comp_sub]
    rw [hwP _ hp]
    have h := hT w (p - a)
    simp only [Prod.fst_sub, Prod.snd_sub, sub_add_cancel, a, sub_zero] at h ⊢
    rw [h]
    simp [B, hc]
  · intro v hv hvD hvP p hp
    rw [hmem] at hp
    have key := hwu (fun q => v (q + a)) (fun q hq => ?_) (fun x hx => ?_) (fun q hq => ?_) hp
    · simp only [sub_add_cancel] at key
      exact key.symm
    · refine AnalyticAt.comp (g := v) (f := fun q => q + a) (hv _ ?_)
        (analyticAt_id.add analyticAt_const)
      rw [hmem, add_sub_cancel_right]
      exact hq
    · have hx' : (x + x₀, (0 : ℝ)) ∈ (fun q => q - a) ⁻¹' W := by
        rw [hmem, hxa, add_sub_cancel_right]
        exact hx
      have h := hvD _ hx'
      simp only [a, Prod.mk_add_mk, add_zero]
      rw [h]
    · have hq' : q + a ∈ (fun q => q - a) ⁻¹' W := by
        rw [hmem, add_sub_cancel_right]
        exact hq
      simp only [fderiv_comp_add_right]
      rw [hvP _ hq']
      have h := hT (fun q => v (q + a)) q
      simp only [fderiv_comp_add_right] at h
      simp only [Prod.fst_add, Prod.snd_add, a, add_zero] at h ⊢
      rw [h]
      simp [B, hc]

end ClassicalAnalysis
