/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedTaylor.LaurentSeriesCKTerms
public import CliffordAnalysis.GeneralizedTaylor.MultiPowerSeriesOfAnalytic
public import CliffordAnalysis.CKSmooth.NormalNeighbourhood
public import CliffordAnalysis.Harmonic.PolymonogenicRegularity

/-!
# The monogenic CK extension in the Dirac model, from the hyperplane `X_m = 0`

[Bra10, Theorem 1, p. 4] states the Cauchy–Kovalevskaya extension for the Dirac operator
`∂ = ∑_{α=1}^m e_α ∂_{X_α}` of `ℝ^m`: a real-analytic `f̃` on an open `Ω̃ ⊆ ℝ^{m−1}`, identified
with `{X_m = 0}`, has a unique monogenic extension `f` to an open neighbourhood `Ω` of `Ω̃`, and if
`0 ∈ Ω̃`, then near the origin `f = exp(X_m e_m ∂̃)[f̃] = ∑_k (1/k!) X_m^k (e_m ∂̃)^k [f̃]`, `∂̃` the
restriction of `∂` to `ℝ^{m−1}`. Here `m = n + 1`, the points of `ℝ^{n+1}` are `Fin (n + 1) → ℝ`
with `X_m` the last coordinate, `x̃ ↦ (x̃, 0)` is `Fin.snoc x̃ 0`, and the values lie in
`Cl_{0,n+1} = EuclideanCliffordAlgebra (n + 1)`.

* `hyperplanePartial`, `hyperplaneDirac`, `hyperplaneCKOperator` — `∂̃ⱼ`, `∂̃ = ∑_{j<n} eⱼ ∂̃ⱼ` and
  `e_m ∂̃` on `Cl_{0,n+1}`-valued functions on `ℝⁿ`, coordinatewise as `smoothPartial`.
* `smoothPartial_castSucc_snoc` — the tangential derivatives of `f` on the hyperplane are those of
  its restriction; `smoothPartial_last_eq_of_smoothDirac_eq_zero` — `∂f = 0` gives
  `∂_m f = e_m ∑_{j<n} eⱼ ∂ⱼ f`.
* `IsLastNormalNhd` — the normal neighbourhoods for the last coordinate, [BDS82, 14.3] with
  `X_m` in place of `x₀`: every line `X + ℝ e_m` meets `Ω` in an interval through a point of
  `Ω̃ × {0}`; `isLastNormalNhd_iff_isX0NormalNhd` reads them in the `(x₀, x)` model.
* `IsLastNormalNhd.eqOn_of_smoothMonogenicOnNhd` — **uniqueness** on a normal neighbourhood.
* `exists_isLastNormalNhd_smoothMonogenicOnNhd_snoc_eq` — **[Bra10, Theorem 1], the extension**:
  `Ω` open and normal, `f` monogenic on `Ω` with `f(x̃, 0) = f̃(x̃)`, and every monogenic `g` on `Ω`
  with the same restriction is `f` on `Ω`.
* `smoothPartial_last_iterate_snoc` — `∂_m^k f (x̃, 0) = (e_m ∂̃)^k f̃ (x̃)`.
* `exists_mem_nhds_hasSum_hyperplaneCKOperator_iterate` — **[Bra10, Theorem 1], the series**:
  for `0 ∈ Ω̃`, near `0`, `f(X) = ∑_k X_m^k / k! · (e_m ∂̃)^k f̃ (X₁, …, X_{m−1})`, in coordinates;
  `exists_isLastNormalNhd_smoothMonogenicOnNhd_snoc_eq_hasSum` puts the two halves together.
* `hyperplaneCKOperator_hyperplaneCKOperator` — **`(e_m ∂̃)² = −Δ̃`** on smooth `f̃`
  (`hyperplaneLaplacian`), through the lift `f̃ ∘ init` (`hyperplaneLift`), on which `∂ = ∂̃` and
  `∂² = −Δ`; `hyperplaneCKOperator_iterate_even_odd` — [BDeSLS11, (4)], the scalar and bivector
  parts `(e_m ∂̃)^{2s} = (−Δ̃)^s`, `(e_m ∂̃)^{2s+1} = (e_m ∂̃)(−Δ̃)^s` of `exp(X_m e_m ∂̃)`.

The proof is the transfer to the `(x₀, x)` model: `axisLastPerm` and `permCliffordHom` move `X_m`
to the first place, `ckIdentification` and `ckPairEquiv` split a `Cl_{0,n+1}`-valued function
into two `Cl_{0,n}`-valued ones, `exists_isX0NormalNhd_smoothCKMonogenicOnNhd_eq` extends them,
and `IsX0NormalNhd.eqOn_of_smoothCKMonogenicOnNhd` gives the uniqueness. The series is the Taylor
series of the analytic `f` along `X + ℝ e_m` (`HasFPowerSeriesOnBall.changeOrigin`), whose
coefficients `∂_m^k f (x̃, 0)` are `(e_m ∂̃)^k f̃ (x̃)`: the derivatives `∂_m^k f` are monogenic, so
`∂_m^{k+1} f = e_m ∂̃ ∂_m^k f` on the hyperplane.

## Relation to the source

The source's `f` is `ℂ_m`-valued; here it is `ℝ_{0,m}`-valued. The complex case follows
componentwise, `ℂ_m = ℂ ⊗ ℝ_{0,m}`, the operators being real. Real-analytic is mathlib's
`AnalyticOnNhd ℝ` of the coordinates. The source's `m ≥ 2` is `n ≠ 0` here. The source's
"open neighbourhood" is taken normal, which the uniqueness needs: on an arbitrary open
neighbourhood the extension is unique only on the components meeting `Ω̃ × {0}`. The series is
stated in the coordinates `euclideanCliffordCoordinateEquiv`, the Clifford algebra carrying no
topology of its own (`Smooth/BasisIndependence.lean`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Set

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

local notation "ιₘ" => CliffordAlgebra.ι (euclideanQuadraticForm (n + 1))

/-! ## The operators on the hyperplane -/

/-- **`∂̃ⱼ`**, the `j`-th coordinate derivative of a `Cl_{0,n+1}`-valued function on `ℝⁿ`,
coordinatewise in the canonical basis, as `smoothPartial`. -/
def hyperplanePartial (j : Fin n) (g : EuclideanPoint n → EuclideanCliffordAlgebra (n + 1)) :
    EuclideanPoint n → EuclideanCliffordAlgebra (n + 1) :=
  fun x => (euclideanCliffordCoordinateEquiv (n + 1)).symm fun s =>
    deriv (fun t : ℝ => euclideanCliffordCoordinateEquiv (n + 1) (g (Function.update x j t)) s)
      (x j)

/-- **`∂̃ = ∑_{j<n} eⱼ ∂̃ⱼ`**, the Dirac operator of `ℝ^{n+1}` restricted to the hyperplane
`X_{n+1} = 0`, on `Cl_{0,n+1}`-valued functions on `ℝⁿ`. -/
def hyperplaneDirac (g : EuclideanPoint n → EuclideanCliffordAlgebra (n + 1)) :
    EuclideanPoint n → EuclideanCliffordAlgebra (n + 1) :=
  fun x => ∑ j : Fin n, ιₘ (standardBasisVector j.castSucc) * hyperplanePartial j g x

/-- **`e_m ∂̃`**, `e_m = e_{n+1}` the last generator, the operator of [Bra10, Theorem 1]. -/
def hyperplaneCKOperator (g : EuclideanPoint n → EuclideanCliffordAlgebra (n + 1)) :
    EuclideanPoint n → EuclideanCliffordAlgebra (n + 1) :=
  fun x => ιₘ (standardBasisVector (Fin.last n)) * hyperplaneDirac g x

/-- `∂̃ⱼ g` at `x` depends only on `g` near `x`. -/
theorem hyperplanePartial_congr_of_eventuallyEq (j : Fin n)
    {a b : EuclideanPoint n → EuclideanCliffordAlgebra (n + 1)} {x : EuclideanPoint n}
    (h : a =ᶠ[𝓝 x] b) : hyperplanePartial j a x = hyperplanePartial j b x := by
  have ht : Tendsto (fun t : ℝ => Function.update x j t) (𝓝 (x j)) (𝓝 x) := by
    have hc : Continuous (fun t : ℝ => Function.update x j t) :=
      continuous_const.update j continuous_id
    simpa using hc.tendsto (x j)
  unfold hyperplanePartial
  congr 1
  funext s
  exact Filter.EventuallyEq.deriv_eq ((ht.eventually h).mono fun t ht => by simp only [ht])

/-- `e_m ∂̃` respects equality on an open set. -/
theorem hyperplaneCKOperator_eqOn {S : Set (EuclideanPoint n)} (hS : IsOpen S)
    {a b : EuclideanPoint n → EuclideanCliffordAlgebra (n + 1)} (h : EqOn a b S) :
    EqOn (hyperplaneCKOperator a) (hyperplaneCKOperator b) S := fun x hx => by
  have he : a =ᶠ[𝓝 x] b := Filter.eventually_of_mem (hS.mem_nhds hx) h
  simp only [hyperplaneCKOperator, hyperplaneDirac, hyperplanePartial_congr_of_eventuallyEq _ he]

/-- **The tangential derivatives on the hyperplane are those of the restriction**:
`∂_j F (x̃, 0) = ∂̃ⱼ (F(·, 0)) (x̃)` for `j < n`, with no differentiability needed. -/
theorem smoothPartial_castSucc_snoc (j : Fin n)
    (F : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)) (x : EuclideanPoint n) :
    smoothPartial j.castSucc F (Fin.snoc x 0) =
      hyperplanePartial j (fun x' => F (Fin.snoc x' 0)) x := by
  unfold smoothPartial hyperplanePartial
  congr 1
  funext s
  rw [Fin.snoc_castSucc]
  congr 1
  funext t
  beta_reduce
  rw [Fin.snoc_update]

/-- **`∂F = 0` solves for `∂_m F`**: `∂_m F = e_m ∑_{j<n} eⱼ ∂ⱼ F` wherever `∂F = 0`. -/
theorem smoothPartial_last_eq_of_smoothDirac_eq_zero
    {F : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} {y : EuclideanPoint (n + 1)}
    (h : smoothDirac F y = 0) :
    smoothPartial (Fin.last n) F y = ιₘ (standardBasisVector (Fin.last n)) *
      ∑ j : Fin n, ιₘ (standardBasisVector j.castSucc) * smoothPartial j.castSucc F y := by
  simp only [smoothDirac, smul_eq_mul, Fin.sum_univ_castSucc] at h
  rw [eq_neg_of_add_eq_zero_left h, mul_neg, ← mul_assoc, gen_mul_gen_self, neg_one_mul, neg_neg]

/-! ## Normal neighbourhoods for the last coordinate -/

/-- **A normal neighbourhood of `Ω̃ × {0}` for the last coordinate** [BDS82, 14.3, p. 110], with
`X_{n+1}` in place of `x₀`: `Ω ⊆ ℝ^{n+1}` is open, contains `(x̃, 0)` for `x̃ ∈ Ω̃`, and every
`X ∈ Ω` has `(X₁, …, Xₙ) ∈ Ω̃` with the slice `{t : (X₁, …, Xₙ, t) ∈ Ω}` preconnected, so that the
line `X + ℝ e_{n+1}` meets `Ω` in an interval through `(X₁, …, Xₙ, 0)`. -/
def IsLastNormalNhd (Ω₀ : Set (EuclideanPoint n)) (Ω : Set (EuclideanPoint (n + 1))) : Prop :=
  IsOpen Ω ∧ (∀ x ∈ Ω₀, (Fin.snoc x 0 : EuclideanPoint (n + 1)) ∈ Ω) ∧
    ∀ z ∈ Ω, Fin.init z ∈ Ω₀ ∧
      IsPreconnected {t : ℝ | (Fin.snoc (Fin.init z) t : EuclideanPoint (n + 1)) ∈ Ω}

/-- `(x̃, t) ↦ (t, x̃)`: the `(x₀, x)` model of a point with last coordinate `t`. -/
theorem ckAxisLastMap_snoc (x : EuclideanPoint n) (t : ℝ) :
    ckAxisLastMap n (Fin.snoc x t) = (t, x) := by
  rw [ckAxisLastMap_apply]
  simp only [Fin.snoc_last, Fin.snoc_castSucc]

/-- `(t, x̃) ↦ (x̃, t)`: the point of `ℝ^{n+1}` of a point of the `(x₀, x)` model. -/
theorem ckAxisLastInv_mk (t : ℝ) (x : EuclideanPoint n) :
    ckAxisLastInv n (t, x) = Fin.snoc x t := by
  rw [← ckAxisLastMap_snoc, ckAxisLastInv_ckAxisLastMap]

/-- The change of model `ckAxisLastMap` is continuous. -/
theorem continuous_ckAxisLastMap : Continuous (ckAxisLastMap n) :=
  (ckAxisLastHomeomorph n).continuous

/-- **Normal neighbourhoods correspond**: `Ω` is normal for the last coordinate exactly when its
image in the `(x₀, x)` model is `x₀`-normal. -/
theorem isLastNormalNhd_iff_isX0NormalNhd {Ω₀ : Set (EuclideanPoint n)}
    {Ω : Set (EuclideanPoint (n + 1))} :
    IsLastNormalNhd Ω₀ Ω ↔ IsX0NormalNhd Ω₀ (ckAxisLastInv n ⁻¹' Ω) := by
  have hpre : ckAxisLastMap n ⁻¹' (ckAxisLastInv n ⁻¹' Ω) = Ω := by
    ext z; simp [ckAxisLastInv_ckAxisLastMap]
  have hslice : ∀ x : EuclideanPoint n,
      {t : ℝ | (Fin.snoc x t : EuclideanPoint (n + 1)) ∈ Ω} =
        {s : ℝ | (s, x) ∈ ckAxisLastInv n ⁻¹' Ω} := fun x => by
    ext t; simp [ckAxisLastInv_mk]
  rw [isX0NormalNhd_iff]
  constructor
  · rintro ⟨hΩ, h0, hz⟩
    refine ⟨hΩ.preimage (ckAxisLastHomeomorph n).symm.continuous, fun x hx => ?_, fun p hp => ?_⟩
    · simpa [ckAxisLastInv_mk] using h0 x hx
    · have h := hz _ hp
      have hp' : Fin.init (ckAxisLastInv n p) = p.2 := by
        obtain ⟨t, x⟩ := p
        rw [ckAxisLastInv_mk, Fin.init_snoc]
      rw [hp', hslice] at h
      exact h
  · rintro ⟨hU, h0, hp⟩
    refine ⟨?_, fun x hx => ?_, fun z hz => ?_⟩
    · rw [← hpre]; exact hU.preimage continuous_ckAxisLastMap
    · have := h0 x hx
      simpa [ckAxisLastInv_mk] using this
    · have hz' : ckAxisLastMap n z ∈ ckAxisLastInv n ⁻¹' Ω := by
        simpa [ckAxisLastInv_ckAxisLastMap] using hz
      have h := hp _ hz'
      rw [ckAxisLastMap_apply] at h
      rw [hslice]
      exact h

/-! ## The decomposition of the values -/

/-- `α(ψ(b) + ψ(c) e₀)` recovers a value from its `(x₀, x)` components. -/
theorem permCliffordHom_ckAxisLastComponents (a : EuclideanCliffordAlgebra (n + 1)) :
    permCliffordHom (axisLastPerm n)
        (ckIdentification n (ckAxisLastComponents n a).1 +
          ckIdentification n (ckAxisLastComponents n a).2 * ckE0 n) = a := by
  rw [← ckPairEquiv_apply, Prod.mk.eta]
  simp only [ckAxisLastComponents, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply, AlgHom.toLinearMap_apply]
  have := permCliffordHom_symm_apply (axisLastPerm n).symm a
  rwa [Equiv.symm_symm] at this

/-- The model function `α(ψ(F₁) + ψ(F₂) e₀)` of two functions of `(x₀, x)`, read on `ℝ^{n+1}`
with the axis last. -/
def ckAxisLastPair (F₁ F₂ : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n)
    (z : EuclideanPoint (n + 1)) : EuclideanCliffordAlgebra (n + 1) :=
  permCliffordHom (axisLastPerm n)
    (ckIdentification n (F₁ (ckAxisLastMap n z)) + ckIdentification n (F₂ (ckAxisLastMap n z)) *
      ckE0 n)

/-- **Two CK-monogenic functions give a monogenic function with the axis last.** -/
theorem SmoothCKMonogenicOnNhd.ckAxisLastPair
    {F₁ F₂ : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} {U : Set (ℝ × EuclideanPoint n)}
    (h₁ : SmoothCKMonogenicOnNhd F₁ U) (h₂ : SmoothCKMonogenicOnNhd F₂ U) :
    SmoothMonogenicOnNhd (ckAxisLastPair F₁ F₂) (ckAxisLastMap n ⁻¹' U) :=
  (smoothMonogenicOnNhd_ckIdentification_add_iff.2 ⟨h₁, h₂⟩).permCliffordHom_comp (axisLastPerm n)

/-! ## Uniqueness -/

/-- **Uniqueness of the CK extension on a normal neighbourhood** [Bra10, Theorem 1, p. 4],
`n ≥ 1`: two monogenic functions on a normal neighbourhood `Ω` of `Ω̃ × {0}` that agree on
`Ω̃ × {0}` agree on `Ω`. -/
theorem IsLastNormalNhd.eqOn_of_smoothMonogenicOnNhd (hn : n ≠ 0) {Ω₀ : Set (EuclideanPoint n)}
    {Ω : Set (EuclideanPoint (n + 1))} (hΩ : IsLastNormalNhd Ω₀ Ω)
    {f g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf : SmoothMonogenicOnNhd f Ω) (hg : SmoothMonogenicOnNhd g Ω)
    (h : ∀ x ∈ Ω₀, f (Fin.snoc x 0) = g (Fin.snoc x 0)) : EqOn f g Ω := by
  set U := ckAxisLastInv n ⁻¹' Ω
  have hU := isLastNormalNhd_iff_isX0NormalNhd.1 hΩ
  have hpre : ckAxisLastMap n ⁻¹' U = Ω := by
    ext z; simp [U, ckAxisLastInv_ckAxisLastMap]
  rw [← hpre] at hf hg
  obtain ⟨F₁, F₂, hF₁, hF₂, rfl⟩ := exists_ckAxisLast_add hf
  obtain ⟨G₁, G₂, hG₁, hG₂, rfl⟩ := exists_ckAxisLast_add hg
  have hb : ∀ x ∈ Ω₀, F₁ (0, x) = G₁ (0, x) ∧ F₂ (0, x) = G₂ (0, x) := fun x hx => by
    have hc := congrArg (ckAxisLastComponents n) (h x hx)
    simp only [ckAxisLastComponents_apply_permCliffordHom, ckAxisLastMap_snoc,
      Prod.mk.injEq] at hc
    exact hc
  have e₁ := hU.eqOn_of_smoothCKMonogenicOnNhd (Nat.one_le_iff_ne_zero.2 hn) hF₁ hG₁
    fun x hx => (hb x hx).1
  have e₂ := hU.eqOn_of_smoothCKMonogenicOnNhd (Nat.one_le_iff_ne_zero.2 hn) hF₂ hG₂
    fun x hx => (hb x hx).2
  intro z hz
  rw [← hpre] at hz
  simp only [e₁ hz, e₂ hz]

/-! ## Existence: [Bra10, Theorem 1] -/

/-- **The monogenic CK extension** [Bra10, Theorem 1, p. 4], `m = n + 1 ≥ 2`: a `Cl_{0,n+1}`-valued
`f̃`, real-analytic on an open `Ω̃ ⊆ ℝⁿ` (`ℝⁿ` the hyperplane `X_{n+1} = 0`), has a monogenic
extension `f` to an open neighbourhood `Ω` of `Ω̃ × {0}`, normal for the last coordinate, and `f`
is the only monogenic function on `Ω` equal to `f̃` on `Ω̃ × {0}`. -/
theorem exists_isLastNormalNhd_smoothMonogenicOnNhd_snoc_eq (hn : n ≠ 0)
    {Ω₀ : Set (EuclideanPoint n)} (hΩ₀ : IsOpen Ω₀)
    {f₀ : EuclideanPoint n → EuclideanCliffordAlgebra (n + 1)}
    (hf₀ : AnalyticOnNhd ℝ (fun x => euclideanCliffordCoordinateEquiv (n + 1) (f₀ x)) Ω₀) :
    ∃ Ω : Set (EuclideanPoint (n + 1)), IsLastNormalNhd Ω₀ Ω ∧
      ∃ f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
        SmoothMonogenicOnNhd f Ω ∧ (∀ x ∈ Ω₀, f (Fin.snoc x 0) = f₀ x) ∧
        ∀ g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
          SmoothMonogenicOnNhd g Ω → (∀ x ∈ Ω₀, g (Fin.snoc x 0) = f₀ x) → EqOn g f Ω := by
  set g₁ : EuclideanPoint n → EuclideanCliffordAlgebra n := fun x => (ckAxisLastComponents n (f₀ x)).1
  set g₂ : EuclideanPoint n → EuclideanCliffordAlgebra n := fun x => (ckAxisLastComponents n (f₀ x)).2
  have ha₁ : ∀ y ∈ Ω₀, HasMultiPowerSeriesAt g₁ y := fun y hy => by
    refine hasMultiPowerSeriesAt_of_analyticAt ?_
    have h := ((ckAxisLastFstCoord n).analyticAt _).comp (hf₀ y hy)
    refine h.congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [Function.comp_apply, ckAxisLastFstCoord_apply, g₁]
  have ha₂ : ∀ y ∈ Ω₀, HasMultiPowerSeriesAt g₂ y := fun y hy => by
    refine hasMultiPowerSeriesAt_of_analyticAt ?_
    have h := ((ckAxisLastSndCoord n).analyticAt _).comp (hf₀ y hy)
    refine h.congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [Function.comp_apply, ckAxisLastSndCoord_apply, g₂]
  obtain ⟨U₁, hU₁, F₁, hF₁, hF₁0⟩ := exists_isX0NormalNhd_smoothCKMonogenicOnNhd_eq hn hΩ₀ ha₁
  obtain ⟨U₂, hU₂, F₂, hF₂, hF₂0⟩ := exists_isX0NormalNhd_smoothCKMonogenicOnNhd_eq hn hΩ₀ ha₂
  obtain ⟨V, hVU, hV⟩ := exists_isX0NormalNhd_subset hΩ₀ (hU₁.1.inter hU₂.1)
    fun x hx => ⟨hU₁.2.1 x hx, hU₂.2.1 x hx⟩
  have hpre : ckAxisLastInv n ⁻¹' (ckAxisLastMap n ⁻¹' V) = V := by
    ext p; simp [ckAxisLastMap_ckAxisLastInv]
  have hΩ : IsLastNormalNhd Ω₀ (ckAxisLastMap n ⁻¹' V) := by
    rw [isLastNormalNhd_iff_isX0NormalNhd, hpre]; exact hV
  have hf : SmoothMonogenicOnNhd (ckAxisLastPair F₁ F₂) (ckAxisLastMap n ⁻¹' V) :=
    SmoothCKMonogenicOnNhd.ckAxisLastPair (fun p hp => hF₁ p (hVU hp).1)
      (fun p hp => hF₂ p (hVU hp).2)
  have hres : ∀ x ∈ Ω₀, ckAxisLastPair F₁ F₂ (Fin.snoc x 0) = f₀ x := fun x hx => by
    rw [ckAxisLastPair, ckAxisLastMap_snoc, hF₁0 x hx, hF₂0 x hx]
    exact permCliffordHom_ckAxisLastComponents (f₀ x)
  refine ⟨_, hΩ, ckAxisLastPair F₁ F₂, hf, hres, fun g hg hg0 => ?_⟩
  exact hΩ.eqOn_of_smoothMonogenicOnNhd hn hg hf fun x hx => by rw [hg0 x hx, hres x hx]

/-! ## The series: [Bra10, Theorem 1] near the origin -/

/-- **The derivatives `∂_m^k f` on the hyperplane** [Bra10, Theorem 1, p. 4]: for `f` monogenic on
an open `Ω ⊇ Ω̃ × {0}` with `f(x̃, 0) = f̃(x̃)` on the open `Ω̃`,
`∂_m^k f (x̃, 0) = (e_m ∂̃)^k f̃ (x̃)` on `Ω̃`. -/
theorem smoothPartial_last_iterate_snoc {Ω₀ : Set (EuclideanPoint n)} (hΩ₀ : IsOpen Ω₀)
    {Ω : Set (EuclideanPoint (n + 1))} (hΩ : IsOpen Ω)
    (hsub : ∀ x ∈ Ω₀, (Fin.snoc x 0 : EuclideanPoint (n + 1)) ∈ Ω)
    {f₀ : EuclideanPoint n → EuclideanCliffordAlgebra (n + 1)}
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf : SmoothMonogenicOnNhd f Ω) (hres : ∀ x ∈ Ω₀, f (Fin.snoc x 0) = f₀ x) (k : ℕ) :
    ∀ x ∈ Ω₀, (smoothPartial (Fin.last n))^[k] f (Fin.snoc x 0) =
      (hyperplaneCKOperator^[k] f₀) x := by
  have hg : ∀ k : ℕ, SmoothMonogenicOnNhd ((smoothPartial (Fin.last n))^[k] f) Ω := by
    intro k
    induction k with
    | zero => exact hf
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact smoothMonogenicOnNhd_smoothPartial ih hΩ _
  induction k with
  | zero => exact hres
  | succ k ih =>
    intro x hx
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      smoothPartial_last_eq_of_smoothDirac_eq_zero (hg k _ (hsub x hx)).2]
    simp only [smoothPartial_castSucc_snoc]
    exact hyperplaneCKOperator_eqOn hΩ₀ ih hx

/-- **[Bra10, Theorem 1, p. 4], the series near the origin**, `n ≥ 1`: if `0 ∈ Ω̃` and `f` is
monogenic on an open `Ω ⊇ Ω̃ × {0}` with `f(x̃, 0) = f̃(x̃)` on `Ω̃`, then for `X` near `0`,
`f(X) = exp(X_m e_m ∂̃)[f̃] = ∑_k X_m^k / k! · (e_m ∂̃)^k f̃ (X₁, …, X_{m−1})`, `m = n + 1`, in the
coordinates of `Cl_{0,n+1}`. -/
theorem exists_mem_nhds_hasSum_hyperplaneCKOperator_iterate (hn : n ≠ 0)
    {Ω₀ : Set (EuclideanPoint n)} (hΩ₀ : IsOpen Ω₀) (h0 : (0 : EuclideanPoint n) ∈ Ω₀)
    {Ω : Set (EuclideanPoint (n + 1))} (hΩ : IsOpen Ω)
    (hsub : ∀ x ∈ Ω₀, (Fin.snoc x 0 : EuclideanPoint (n + 1)) ∈ Ω)
    {f₀ : EuclideanPoint n → EuclideanCliffordAlgebra (n + 1)}
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf : SmoothMonogenicOnNhd f Ω) (hres : ∀ x ∈ Ω₀, f (Fin.snoc x 0) = f₀ x) :
    ∃ V ∈ 𝓝 (0 : EuclideanPoint (n + 1)), ∀ X ∈ V,
      HasSum (fun k : ℕ => (X (Fin.last n) ^ k / (k.factorial : ℝ)) •
          euclideanCliffordCoordinateEquiv (n + 1) ((hyperplaneCKOperator^[k] f₀) (Fin.init X)))
        (euclideanCliffordCoordinateEquiv (n + 1) (f X)) := by
  obtain ⟨hs, hD⟩ := (smoothMonogenicOnNhd_iff_of_isOpen hΩ).1 hf
  have h0Ω : (0 : EuclideanPoint (n + 1)) ∈ Ω := by
    have h := hsub 0 h0
    have h00 : (Fin.snoc (0 : EuclideanPoint n) 0 : EuclideanPoint (n + 1)) = 0 := by
      ext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
    rwa [h00] at h
  have hA := analyticOnNhd_cliffordCoordinates_of_smoothDirac_iterate (m := 1) (by omega) hΩ hs
    fun y hy => by simpa using hD hy
  obtain ⟨p, r, hp⟩ := hA 0 h0Ω
  obtain ⟨ε, hε, hεΩ⟩ := Metric.isOpen_iff.1 hΩ 0 h0Ω
  obtain ⟨δ, hδ0, hδr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hp.r_pos
  set ρ : ℝ := min (δ : ℝ) ε
  have hδ0' : (0 : ℝ) < δ := by exact_mod_cast hδ0
  have hρ : 0 < ρ := lt_min hδ0' hε
  have hinit : Continuous (Fin.init : EuclideanPoint (n + 1) → EuclideanPoint n) :=
    continuous_pi fun i => continuous_apply _
  have hinit0 : Fin.init (0 : EuclideanPoint (n + 1)) = 0 := rfl
  refine ⟨Metric.ball 0 (ρ / 2) ∩ Fin.init ⁻¹' Ω₀,
    Filter.inter_mem (Metric.ball_mem_nhds _ (by positivity))
      (hinit.continuousAt.preimage_mem_nhds (by rw [hinit0]; exact hΩ₀.mem_nhds h0)), ?_⟩
  rintro X ⟨hXb, hX0⟩
  set x₀ : EuclideanPoint (n + 1) := Fin.snoc (Fin.init X) 0 with hx₀
  set y : EuclideanPoint (n + 1) := X (Fin.last n) • Pi.single (Fin.last n) 1 with hy
  have hXy : X = x₀ + y := by
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [x₀, y]
    · simp [x₀, y, Fin.init, Fin.castSucc_ne_last]
  have hXn : ‖X‖ < ρ / 2 := by simpa using hXb
  have hx₀n : ‖x₀‖ ≤ ‖X‖ := by
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [x₀]
    · simpa [x₀, Fin.init] using norm_le_pi_norm X j.castSucc
  have hyn : ‖y‖ ≤ ‖X‖ := by
    rw [hy, norm_smul, Pi.norm_single, norm_one, mul_one]
    exact norm_le_pi_norm X _
  have hsumlt : ‖y‖ + ‖x₀‖ < δ := by
    have : ρ ≤ δ := min_le_left _ _
    linarith
  have hx₀r : (‖x₀‖₊ : ENNReal) < r := by
    refine lt_of_lt_of_le ?_ hδr.le
    exact_mod_cast (show ‖x₀‖ < δ by linarith [norm_nonneg y])
  have hq := hp.changeOrigin hx₀r
  rw [zero_add] at hq
  have hyb : y ∈ Metric.eball (0 : EuclideanPoint (n + 1)) (r - ‖x₀‖₊) := by
    rw [Metric.mem_eball, edist_zero_right]
    refine lt_tsub_iff_right.2 ?_
    refine lt_of_lt_of_le ?_ hδr.le
    rw [eNorm_eq_nnNorm, ← ENNReal.coe_add, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe,
      NNReal.coe_add, coe_nnNorm, coe_nnNorm]
    exact hsumlt
  have hsum := hq.hasSum hyb
  rw [← hXy] at hsum
  refine hsum.congr_fun fun k => ?_
  have hfac := hq.factorial_smul y k
  rw [← Nat.cast_smul_eq_nsmul ℝ] at hfac
  have hmul : (iteratedFDeriv ℝ k (cliffordCoordinates f) x₀ fun _ => y) =
      X (Fin.last n) ^ k • iteratedFDeriv ℝ k (cliffordCoordinates f) x₀
        (fun _ => Pi.single (Fin.last n) 1) := by
    have := (iteratedFDeriv ℝ k (cliffordCoordinates f) x₀).map_smul_univ
      (fun _ => X (Fin.last n)) (fun _ => Pi.single (Fin.last n) 1)
    simpa [Finset.prod_const] using this
  have hx₀Ω : x₀ ∈ Ω := hεΩ (by
    rw [Metric.mem_ball, dist_zero_right]
    have : ρ ≤ ε := min_le_right _ _
    linarith)
  have hpart := cliffordCoordinates_smoothPartialWord_ofFn hs hΩ (fun _ : Fin k => Fin.last n) hx₀Ω
  rw [smoothPartialWord_ofFn_const] at hpart
  have hit := smoothPartial_last_iterate_snoc hΩ₀ hΩ hsub hf hres k (Fin.init X) hX0
  rw [cliffordCoordinates_apply, hit] at hpart
  have hk : ((k.factorial : ℝ)) ≠ 0 := by positivity
  calc (X (Fin.last n) ^ k / (k.factorial : ℝ)) •
        euclideanCliffordCoordinateEquiv (n + 1) ((hyperplaneCKOperator^[k] f₀) (Fin.init X))
      = ((k.factorial : ℝ))⁻¹ • ((k.factorial : ℝ) • (p.changeOrigin x₀ k fun _ => y)) := by
        rw [hfac, hmul, hpart, smul_smul, div_eq_inv_mul]
    _ = p.changeOrigin x₀ k fun _ => y := by
        rw [smul_smul, inv_mul_cancel₀ hk, one_smul]

/-- **[Bra10, Theorem 1, p. 4]**, `m = n + 1 ≥ 2`: a `Cl_{0,n+1}`-valued `f̃`, real-analytic on an
open `Ω̃ ⊆ ℝⁿ` containing `0`, has a monogenic extension `f` to an open normal neighbourhood `Ω`
of `Ω̃ × {0}`, unique there, and near the origin
`f(X) = ∑_k X_m^k / k! · (e_m ∂̃)^k f̃ (X₁, …, X_{m−1})`, in coordinates. -/
theorem exists_isLastNormalNhd_smoothMonogenicOnNhd_snoc_eq_hasSum (hn : n ≠ 0)
    {Ω₀ : Set (EuclideanPoint n)} (hΩ₀ : IsOpen Ω₀) (h0 : (0 : EuclideanPoint n) ∈ Ω₀)
    {f₀ : EuclideanPoint n → EuclideanCliffordAlgebra (n + 1)}
    (hf₀ : AnalyticOnNhd ℝ (fun x => euclideanCliffordCoordinateEquiv (n + 1) (f₀ x)) Ω₀) :
    ∃ Ω : Set (EuclideanPoint (n + 1)), IsLastNormalNhd Ω₀ Ω ∧
      ∃ f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
        SmoothMonogenicOnNhd f Ω ∧ (∀ x ∈ Ω₀, f (Fin.snoc x 0) = f₀ x) ∧
        (∀ g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
          SmoothMonogenicOnNhd g Ω → (∀ x ∈ Ω₀, g (Fin.snoc x 0) = f₀ x) → EqOn g f Ω) ∧
        ∃ V ∈ 𝓝 (0 : EuclideanPoint (n + 1)), ∀ X ∈ V,
          HasSum (fun k : ℕ => (X (Fin.last n) ^ k / (k.factorial : ℝ)) •
              euclideanCliffordCoordinateEquiv (n + 1)
                ((hyperplaneCKOperator^[k] f₀) (Fin.init X)))
            (euclideanCliffordCoordinateEquiv (n + 1) (f X)) := by
  obtain ⟨Ω, hΩ, f, hf, hres, huniq⟩ :=
    exists_isLastNormalNhd_smoothMonogenicOnNhd_snoc_eq hn hΩ₀ hf₀
  exact ⟨Ω, hΩ, f, hf, hres, huniq,
    exists_mem_nhds_hasSum_hyperplaneCKOperator_iterate hn hΩ₀ h0 hΩ.1 hΩ.2.1 hf hres⟩

/-! ## The scalar and bivector parts of `exp(X_m e_m ∂̃)` -/

/-- **`Δ̃ = ∑_{j<n} ∂̃ⱼ²`**, the Laplacian of the hyperplane. -/
def hyperplaneLaplacian (g : EuclideanPoint n → EuclideanCliffordAlgebra (n + 1)) :
    EuclideanPoint n → EuclideanCliffordAlgebra (n + 1) :=
  fun x => ∑ j : Fin n, hyperplanePartial j (hyperplanePartial j g) x

/-- A function on the hyperplane as a function on `ℝ^{n+1}` independent of `X_{n+1}`. -/
def hyperplaneLift (g : EuclideanPoint n → EuclideanCliffordAlgebra (n + 1)) :
    EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1) :=
  fun x => g (Fin.init x)

theorem hyperplaneLift_injective : Function.Injective (@hyperplaneLift n) := by
  intro g h e
  funext x
  have := congrFun e (Fin.snoc x 0)
  simpa [hyperplaneLift, Fin.init_snoc] using this

theorem smoothPartial_castSucc_hyperplaneLift (j : Fin n)
    (g : EuclideanPoint n → EuclideanCliffordAlgebra (n + 1)) :
    smoothPartial j.castSucc (hyperplaneLift g) = hyperplaneLift (hyperplanePartial j g) := by
  funext x
  unfold smoothPartial hyperplanePartial hyperplaneLift
  congr 1
  funext s
  congr 1
  funext t
  rw [Fin.init_update_castSucc]

theorem smoothPartial_last_hyperplaneLift
    (g : EuclideanPoint n → EuclideanCliffordAlgebra (n + 1)) :
    smoothPartial (Fin.last n) (hyperplaneLift g) = fun _ => 0 := by
  funext x
  simp only [smoothPartial, hyperplaneLift, Fin.init_update_last, deriv_const]
  exact map_zero _

/-- **`∂ (f̃ ∘ init) = (∂̃ f̃) ∘ init`**, with no differentiability needed. -/
theorem smoothDirac_hyperplaneLift (g : EuclideanPoint n → EuclideanCliffordAlgebra (n + 1)) :
    smoothDirac (hyperplaneLift g) = hyperplaneLift (hyperplaneDirac g) := by
  funext x
  simp only [smoothDirac, Fin.sum_univ_castSucc, smoothPartial_castSucc_hyperplaneLift,
    smoothPartial_last_hyperplaneLift, smul_zero, add_zero]
  rfl

theorem hyperplaneLift_hyperplaneCKOperator
    (g : EuclideanPoint n → EuclideanCliffordAlgebra (n + 1)) :
    hyperplaneLift (hyperplaneCKOperator g) =
      fun x => ιₘ (standardBasisVector (Fin.last n)) • smoothDirac (hyperplaneLift g) x := by
  rw [smoothDirac_hyperplaneLift]
  rfl

theorem hyperplaneLift_hyperplaneLaplacian
    (g : EuclideanPoint n → EuclideanCliffordAlgebra (n + 1)) :
    hyperplaneLift (hyperplaneLaplacian g) =
      fun x => ∑ i, smoothPartial i (smoothPartial i (hyperplaneLift g)) x := by
  funext x
  simp only [Fin.sum_univ_castSucc, smoothPartial_castSucc_hyperplaneLift,
    smoothPartial_last_hyperplaneLift, smoothPartial_const, add_zero]
  rfl

open scoped ContDiff in
theorem cliffordSmooth_hyperplaneLift {g : EuclideanPoint n → EuclideanCliffordAlgebra (n + 1)}
    (hg : ContDiff ℝ ∞ (fun x => euclideanCliffordCoordinateEquiv (n + 1) (g x))) :
    CliffordSmooth (hyperplaneLift g) :=
  hg.comp (contDiff_pi.2 fun i => show ContDiff ℝ ∞ fun x : EuclideanPoint (n + 1) => x i.castSucc
    from contDiff_pi.1 contDiff_id i.castSucc)

theorem CliffordSmooth.hyperplaneLift_laplacian
    {g : EuclideanPoint n → EuclideanCliffordAlgebra (n + 1)}
    (hg : CliffordSmooth (hyperplaneLift g)) :
    CliffordSmooth (hyperplaneLift (hyperplaneLaplacian g)) := by
  rw [hyperplaneLift_hyperplaneLaplacian]
  exact CliffordSmooth.sum Finset.univ fun i _ => (hg.smoothPartial i).smoothPartial i

theorem CliffordSmooth.hyperplaneLift_ckOperator
    {g : EuclideanPoint n → EuclideanCliffordAlgebra (n + 1)}
    (hg : CliffordSmooth (hyperplaneLift g)) :
    CliffordSmooth (hyperplaneLift (hyperplaneCKOperator g)) := by
  rw [hyperplaneLift_hyperplaneCKOperator]
  exact hg.smoothDirac.clifford_smul _

theorem CliffordSmooth.hyperplaneLift_neg
    {g : EuclideanPoint n → EuclideanCliffordAlgebra (n + 1)}
    (hg : CliffordSmooth (hyperplaneLift g)) :
    CliffordSmooth (hyperplaneLift fun x => -g x) := by
  have := hg.clifford_smul (-1)
  show CliffordSmooth fun x => -g (Fin.init x)
  simpa [hyperplaneLift] using this

/-- **`(e_m ∂̃)² = −Δ̃`** on smooth functions on the hyperplane: `e_m eⱼ e_m = eⱼ` for `j < n`, and
`∂ ∂ = −Δ` on the lift, which does not depend on `X_m`. -/
theorem hyperplaneCKOperator_hyperplaneCKOperator
    {g : EuclideanPoint n → EuclideanCliffordAlgebra (n + 1)}
    (hg : CliffordSmooth (hyperplaneLift g)) :
    hyperplaneCKOperator (hyperplaneCKOperator g) = fun x => -hyperplaneLaplacian g x := by
  apply hyperplaneLift_injective
  set e := ιₘ (standardBasisVector (Fin.last n))
  have hH : CliffordSmooth (smoothDirac (hyperplaneLift g)) := hg.smoothDirac
  have hlast : smoothPartial (Fin.last n) (smoothDirac (hyperplaneLift g)) = fun _ => 0 := by
    rw [smoothDirac_hyperplaneLift, smoothPartial_last_hyperplaneLift]
  have hej : ∀ j : Fin n, e * ιₘ (standardBasisVector j.castSucc) * e =
      ιₘ (standardBasisVector j.castSucc) := fun j => by
    rw [ι_standardBasisVector_mul_comm (Fin.castSucc_lt_last j).ne', neg_mul, mul_assoc]
    have h2 : e * e = -1 := euclideanCliffordGenerator_sq (Fin.last n)
    rw [h2, mul_neg_one, neg_neg]
  rw [hyperplaneLift_hyperplaneCKOperator, hyperplaneLift_hyperplaneCKOperator]
  have hsq := smoothDirac_sq hg
  rw [smoothLaplacian_eq_sum hg] at hsq
  funext x
  have hL := congrFun (hyperplaneLift_hyperplaneLaplacian g) x
  have hx := congrFun hsq x
  simp only [Pi.neg_apply] at hx
  change e • smoothDirac (fun y => e • smoothDirac (hyperplaneLift g) y) x =
    -(hyperplaneLift (hyperplaneLaplacian g) x)
  rw [hL, ← hx, smoothDirac.eq_1 (fun y => e • smoothDirac (hyperplaneLift g) y),
    smoothDirac.eq_1 (smoothDirac (hyperplaneLift g))]
  simp only [smoothPartial_clifford_smul _ hH]
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, hlast]
  simp only [smul_eq_mul, mul_zero, add_zero, Finset.mul_sum, ← mul_assoc, hej]

/-- **[BDeSLS11, (4)], p. 3**, term by term: for `f̃` smooth on the hyperplane,
`(e_m ∂̃)^{2s} f̃ = (−Δ̃)^s f̃` and `(e_m ∂̃)^{2s+1} f̃ = (e_m ∂̃)(−Δ̃)^s f̃`, so
`exp(X_m e_m ∂̃) = ∑_s ((−1)^s/(2s)!) X_m^{2s} Δ̃^s + ((−1)^s/(2s+1)!) X_m^{2s+1} (e_m ∂̃) Δ̃^s`. -/
theorem hyperplaneCKOperator_iterate_even_odd
    {g : EuclideanPoint n → EuclideanCliffordAlgebra (n + 1)}
    (hg : CliffordSmooth (hyperplaneLift g)) (s : ℕ) :
    hyperplaneCKOperator^[2 * s] g = (fun h x => -hyperplaneLaplacian h x)^[s] g ∧
      hyperplaneCKOperator^[2 * s + 1] g =
        hyperplaneCKOperator ((fun h x => -hyperplaneLaplacian h x)^[s] g) := by
  have even : ∀ s (g : EuclideanPoint n → EuclideanCliffordAlgebra (n + 1)),
      CliffordSmooth (hyperplaneLift g) →
        hyperplaneCKOperator^[2 * s] g = (fun h x => -hyperplaneLaplacian h x)^[s] g := by
    intro s
    induction s with
    | zero => intro g _; rfl
    | succ s ih =>
      intro g hg
      rw [show 2 * (s + 1) = 2 * s + 2 by ring, Function.iterate_add_apply,
        show hyperplaneCKOperator^[2] g = hyperplaneCKOperator (hyperplaneCKOperator g) from rfl,
        hyperplaneCKOperator_hyperplaneCKOperator hg,
        ih _ hg.hyperplaneLift_laplacian.hyperplaneLift_neg, Function.iterate_succ_apply]
  refine ⟨even s g hg, ?_⟩
  rw [Function.iterate_succ_apply', even s g hg]

end CliffordAnalysis
