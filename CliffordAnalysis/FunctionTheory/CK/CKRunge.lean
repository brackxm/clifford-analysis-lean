/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.Polymonogenic.PolymonogenicRegularExtension

/-!
# Runge's theorem in the CK model

Runge's theorem with poles [BDS82, 18.7, p. 154] for the CK operator `D = ∂₀ + ∑ eᵢ∂ᵢ` on
`ℝ^{n+1}` and `Cl_{0,n}`-valued functions (`ckPointDirac`), read off the vector model `ℝ^{n+1}`
with `Cl_{0,n+1}` (`FunctionTheory/Runge.lean`).

* `ckOfVectorOdd` — the odd part transfer `Ψ : Cl_{0,n+1} → Cl_{0,n}`, with
  `Φ(Ψ a) = (a − â)/2` (`ckToVector_ckOfVectorOdd`) and `Ψ(Φ a) = a` (`ckOfVectorOdd_ckToVector`),
  `Φ = ckToVector`; in coordinates `ckOfVectorOddCoord`.
* `contDiffOn_ckOfVectorOdd`, `ckPointDirac_ckOfVectorOdd` — `Ψ` carries monogenic functions of
  the vector model to CK-monogenic ones.
* `exists_ck_norm_sub_lt_of_mem_connectedComponentIn` — **Runge's theorem with poles** in the CK
  model: for `K` compact, `S` meeting every bounded component of `ℝ^{n+1} ∖ K` and `f` CK-monogenic
  of class `C¹` near `K`, some `h` CK-monogenic off finitely many points of `S` is within `ε` of `f`
  on `K`.
* `exists_isCompact_superset_forall_isBounded_euclideanPoint` — a compact `K ⊆ Ω` lies in a compact
  `K' ⊆ Ω` whose bounded holes meet `ℝ^{n+1} ∖ Ω` [BDS82, 18.10 (i)], on `EuclideanPoint (n + 1)`.
* `exists_ckPolyFundamentalSolution_sub_norm_sub_lt` — for `K` compact whose bounded holes meet
  `ℝ^{n+1} ∖ Ω` and `a ∉ K`, the fundamental solution `g_{k+1}(x − a)` of `D^{k+1}` is,
  uniformly on `K`, a limit of `(k+1)`-monogenic functions in `Ω`.

## The argument

For `f` CK-monogenic, `Φ ∘ f` is monogenic in the vector model (`smoothDirac_ckToVector`,
`D(Φ f) = θ(D f)`); Runge's theorem there (`exists_norm_sub_lt_of_mem_connectedComponentIn`) gives
`g` monogenic off finitely many points with `g ≈ Φ ∘ f` on `K`. The approximant `g` need not take
values in the range `Cl⁻_{0,n+1}` of `Φ`; its odd part does, `e₀ (a − â)/2` being even and
`Φ = −e₀ θ`, and it stays monogenic since `D(ĝ) = −(D g)^`. So `h = Ψ ∘ g` is CK-monogenic, as
`θ(D h) = D(Φ h) = D((g − ĝ)/2) = 0` and `θ` is injective, and `Ψ(Φ f) = f` bounds `f − h` by
`‖Ψ‖ ‖Φ f − g‖`.

For `g_{k+1}(x − a) = ((x₀ − a₀)ᵏ/k!) g₁(x − a)`: `g₁(· − a)` is CK-monogenic off `a`, so close on
`K` to `h₁` monogenic off finitely many points outside `Ω`, and `((x₀ − a₀)ᵏ/k!) h₁` is
`(k+1)`-monogenic in `Ω` by the Leibniz rule (`ckPointDirac_ckAxisMonomial_smul`), and smooth there
(`contDiffOn_of_ckPointDirac_eqOn`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv
local notation "𝔼" => EuclideanSpace ℝ (Fin (n + 1))
local notation "𝔢" => euclideanSpaceEquiv (n + 1)

/-! ## The odd part transfer -/

/-- The odd part `(a − â)/2` of `a ∈ Cl_{0,n+1}`, `â` the grade involution. -/
def ckVectorOddPart (n : ℕ) :
    EuclideanCliffordAlgebra (n + 1) →ₗ[ℝ] EuclideanCliffordAlgebra (n + 1) :=
  (1 / 2 : ℝ) • (LinearMap.id -
    (CliffordAlgebra.involute (Q := euclideanQuadraticForm (n + 1))).toLinearMap)

/-- `(a − â)/2`, unfolded. -/
theorem ckVectorOddPart_apply (a : EuclideanCliffordAlgebra (n + 1)) :
    ckVectorOddPart n a = (1 / 2 : ℝ) • (a - CliffordAlgebra.involute a) :=
  rfl

/-- `e₀ (a − â)/2` is even. -/
theorem ckAxisGen_mul_ckVectorOddPart_mem_even (a : EuclideanCliffordAlgebra (n + 1)) :
    ckAxisGen n * ckVectorOddPart n a ∈ CliffordAlgebra.even (euclideanQuadraticForm (n + 1)) := by
  have htop := (CliffordAlgebra.evenOdd_isCompl (euclideanQuadraticForm (n + 1))).sup_eq_top
  have ha : a ∈ CliffordAlgebra.evenOdd (euclideanQuadraticForm (n + 1)) 0 ⊔
      CliffordAlgebra.evenOdd (euclideanQuadraticForm (n + 1)) 1 := by
    rw [htop]
    trivial
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp ha
  have he : ckVectorOddPart n (u + v) = v := by
    rw [ckVectorOddPart_apply, map_add, CliffordAlgebra.involute_eq_of_mem_even hu,
      CliffordAlgebra.involute_eq_of_mem_odd hv, show u + v - (u + -v) = (2 : ℝ) • v by module,
      smul_smul]
    norm_num
  rw [he, ← Subalgebra.mem_toSubmodule, CliffordAlgebra.even_toSubmodule]
  have h := CliffordAlgebra.evenOdd_mul_le (euclideanQuadraticForm (n + 1)) 1 1
    (Submodule.mul_mem_mul (CliffordAlgebra.ι_mem_evenOdd_one _ (Fin.cons 1 0)) hv)
  exact h

/-- **The odd part transfer** `Ψ : Cl_{0,n+1} → Cl_{0,n}`, `Ψ(a) = θ⁻¹(e₀ (a − â)/2)`, with
`Φ(Ψ a) = (a − â)/2` (`ckToVector_ckOfVectorOdd`) and `Ψ(Φ a) = a` (`ckOfVectorOdd_ckToVector`). -/
def ckOfVectorOdd (n : ℕ) : EuclideanCliffordAlgebra (n + 1) →ₗ[ℝ] EuclideanCliffordAlgebra n :=
  (euclideanEvenEquiv n).symm.toLinearMap.comp
    (((LinearMap.mulLeft ℝ (ckAxisGen n)).comp (ckVectorOddPart n)).codRestrict
      (CliffordAlgebra.even (euclideanQuadraticForm (n + 1))).toSubmodule
      ckAxisGen_mul_ckVectorOddPart_mem_even)

/-- `θ(Ψ a) = e₀ (a − â)/2`. -/
private theorem ckVectorAlgHom_ckOfVectorOdd (a : EuclideanCliffordAlgebra (n + 1)) :
    ckVectorAlgHom n (ckOfVectorOdd n a) = ckAxisGen n * ckVectorOddPart n a := by
  change ((euclideanEvenEquiv n ((euclideanEvenEquiv n).symm
    ⟨ckAxisGen n * ckVectorOddPart n a, ckAxisGen_mul_ckVectorOddPart_mem_even a⟩) :
      EuclideanCliffordAlgebra (n + 1))) = _
  rw [AlgEquiv.apply_symm_apply]

/-- **`Φ(Ψ a) = (a − â)/2`**: the odd part of `a` lies in the range of `Φ`. -/
theorem ckToVector_ckOfVectorOdd (a : EuclideanCliffordAlgebra (n + 1)) :
    ckToVector n (ckOfVectorOdd n a) = ckVectorOddPart n a := by
  rw [ckToVector_apply, ckVectorAlgHom_ckOfVectorOdd, ← mul_assoc, ckAxisGen_mul_self, neg_one_mul,
    neg_neg]

/-- `Φ(a)` is odd. -/
private theorem involute_ckToVector (a : EuclideanCliffordAlgebra n) :
    CliffordAlgebra.involute (ckToVector n a) = -ckToVector n a := by
  have he : CliffordAlgebra.involute (ckVectorAlgHom n a) = ckVectorAlgHom n a :=
    CliffordAlgebra.involute_eq_of_mem_even (euclideanEvenEquiv n a).prop
  rw [ckToVector_apply, map_neg, map_mul, he, ckAxisGen, CliffordAlgebra.involute_ι, neg_mul]

/-- **`Ψ(Φ a) = a`**. -/
theorem ckOfVectorOdd_ckToVector (a : EuclideanCliffordAlgebra n) :
    ckOfVectorOdd n (ckToVector n a) = a := by
  apply ckToVector_injective
  rw [ckToVector_ckOfVectorOdd, ckVectorOddPart_apply, involute_ckToVector, sub_neg_eq_add,
    ← two_smul ℝ, smul_smul]
  norm_num

/-- `Ψ` in coordinates. -/
def ckOfVectorOddCoord (n : ℕ) :
    EuclideanCliffordCoordinates (n + 1) →L[ℝ] EuclideanCliffordCoordinates n :=
  LinearMap.toContinuousLinearMap
    ((𝔈 n).toLinearMap ∘ₗ ckOfVectorOdd n ∘ₗ (𝔈 (n + 1)).symm.toLinearMap)

/-- `ckOfVectorOddCoord` is `Ψ` read in coordinates. -/
theorem ckOfVectorOddCoord_apply (a : EuclideanCliffordAlgebra (n + 1)) :
    ckOfVectorOddCoord n (𝔈 (n + 1) a) = 𝔈 n (ckOfVectorOdd n a) := by
  simp [ckOfVectorOddCoord]

/-- **`Ψ` preserves regularity**: `Ψ ∘ g` is `Cᵏ` in coordinates when `g` is. -/
theorem contDiffOn_ckOfVectorOdd {k : ℕ}
    {g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} {U : Set (EuclideanPoint (n + 1))}
    (hg : CliffordContDiffOn k g U) : ContDiffOn ℝ k (fun y => 𝔈 n (ckOfVectorOdd n (g y))) U :=
  ((ckOfVectorOddCoord n).contDiff.comp_contDiffOn hg).congr fun y _ => by
    simp only [Function.comp_apply, cliffordCoordinates_apply, ckOfVectorOddCoord_apply]

/-- **`Ψ` carries monogenic functions to CK-monogenic ones**, pointwise: for `g` differentiable at
`x` with `D g(x) = 0` in the vector model, `D(Ψ ∘ g)(x) = 0` for the CK operator. Indeed
`θ(D(Ψ ∘ g)) = D(Φ ∘ Ψ ∘ g) = D((g − ĝ)/2) = (D g + (D g)^)/2`. -/
theorem ckPointDirac_ckOfVectorOdd
    {g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} {x : EuclideanPoint (n + 1)}
    (hg : DifferentiableAt ℝ (cliffordCoordinates g) x) (hD : smoothDirac g x = 0) :
    ckPointDirac (fun y => ckOfVectorOdd n (g y)) x = 0 := by
  have hd : DifferentiableAt ℝ (fun y => 𝔈 n (ckOfVectorOdd n (g y))) x := by
    have h := (ckOfVectorOddCoord n).differentiableAt.comp x hg
    convert h using 1
    funext y
    simp only [Function.comp_apply, cliffordCoordinates_apply, ckOfVectorOddCoord_apply]
  apply ckVectorAlgHom_injective
  rw [← smoothDirac_ckToVector hd, map_zero]
  simp only [ckToVector_ckOfVectorOdd]
  have hi : ∀ i, smoothPartial i (fun y => ckVectorOddPart n (g y)) x =
      ckVectorOddPart n (smoothPartial i g x) := fun i =>
    smoothPartial_comp_linearMap_apply i _ hg
  have hinv : ∑ i : Fin (n + 1), CliffordAlgebra.ι (euclideanQuadraticForm (n + 1))
      (standardBasisVector i) * CliffordAlgebra.involute (smoothPartial i g x) = 0 := by
    have h := congrArg (fun a => CliffordAlgebra.involute (Q := euclideanQuadraticForm (n + 1)) a) hD
    simp only [smoothDirac, smul_eq_mul, map_sum, map_mul, CliffordAlgebra.involute_ι, neg_mul,
      Finset.sum_neg_distrib, map_zero, neg_eq_zero] at h
    exact h
  have hD' : ∑ i : Fin (n + 1), CliffordAlgebra.ι (euclideanQuadraticForm (n + 1))
      (standardBasisVector i) * smoothPartial i g x = 0 := by
    simpa only [smoothDirac, smul_eq_mul] using hD
  simp only [smoothDirac, smul_eq_mul, hi]
  simp only [ckVectorOddPart_apply, mul_smul_comm, mul_sub, ← Finset.smul_sum,
    Finset.sum_sub_distrib, hinv, hD', sub_zero, smul_zero]

/-! ## Runge's theorem with poles -/

/-- Holes of `K` meeting `S` give holes of `e⁻¹ K` meeting `e⁻¹ S`, for a linear homeomorphism
`e`. -/
private theorem forall_exists_mem_connectedComponentIn_preimage {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : E ≃L[ℝ] F) {K S : Set F}
    (hS : ∀ a ∉ K, Bornology.IsBounded (connectedComponentIn Kᶜ a) →
      ∃ s ∈ S, s ∈ connectedComponentIn Kᶜ a) :
    ∀ a ∉ e ⁻¹' K, Bornology.IsBounded (connectedComponentIn (e ⁻¹' K)ᶜ a) →
      ∃ s ∈ e ⁻¹' S, s ∈ connectedComponentIn (e ⁻¹' K)ᶜ a := by
  intro a ha hb
  have himg : e '' connectedComponentIn (e ⁻¹' K)ᶜ a = connectedComponentIn Kᶜ (e a) := by
    have h := e.toHomeomorph.image_connectedComponentIn (show a ∈ (e ⁻¹' K)ᶜ from ha)
    have hc : e.toHomeomorph '' (e ⁻¹' K)ᶜ = Kᶜ := by
      rw [← preimage_compl]
      exact e.toHomeomorph.image_preimage _
    rw [hc] at h
    exact h
  have hb' : Bornology.IsBounded (e '' connectedComponentIn (e ⁻¹' K)ᶜ a) :=
    (e : E →L[ℝ] F).lipschitzWith.isBounded_image hb
  obtain ⟨s, hsS, hs⟩ := hS (e a) ha (himg ▸ hb')
  rw [← himg] at hs
  obtain ⟨y, hy, rfl⟩ := hs
  exact ⟨y, hsS, hy⟩

/-- **Runge's theorem with poles in the CK model** [BDS82, 18.7, p. 154], `n ≥ 1`: for `K` compact,
`S` a set with a point in each bounded component of `ℝ^{n+1} ∖ K`, and `f` CK-monogenic of class
`C¹` on an open `U ⊇ K`, some `h` CK-monogenic of class `C¹` off finitely many points of `S` is
uniformly within `ε` of `f` on `K`: Runge's theorem in the vector model
(`exists_norm_sub_lt_of_mem_connectedComponentIn`) for `Φ ∘ f`, and the odd part transfer
`Ψ` (`ckOfVectorOdd`) back. -/
theorem exists_ck_norm_sub_lt_of_mem_connectedComponentIn (hn : 1 ≤ n)
    {K : Set (EuclideanPoint (n + 1))} (hK : IsCompact K) {S : Set (EuclideanPoint (n + 1))}
    (hS : ∀ a ∉ K, Bornology.IsBounded (connectedComponentIn Kᶜ a) →
      ∃ s ∈ S, s ∈ connectedComponentIn Kᶜ a)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} {U : Set (EuclideanPoint (n + 1))}
    (hU : IsOpen U) (hKU : K ⊆ U) (hf : ContDiffOn ℝ 1 (fun y => 𝔈 n (f y)) U)
    (hD : EqOn (ckPointDirac f) 0 U) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : Finset (EuclideanPoint (n + 1)), (T : Set (EuclideanPoint (n + 1))) ⊆ S ∧
      ∃ h : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n,
        ContDiffOn ℝ 1 (fun y => 𝔈 n (h y)) (↑T)ᶜ ∧ EqOn (ckPointDirac h) 0 (↑T)ᶜ ∧
          ∀ x ∈ K, ‖𝔈 n (f x) - 𝔈 n (h x)‖ < ε := by
  classical
  set C := ckOfVectorOddCoord n
  have hC : 0 < ‖C‖ + 1 := by positivity
  have hg1 : CliffordContDiffOn 1 (fun y => ckToVector n (f y)) U :=
    cliffordContDiffOn_ckLinearMap _ hf
  have hgD : EqOn (smoothDirac (fun y => ckToVector n (f y))) 0 U := fun y hy => by
    rw [smoothDirac_ckToVector ((hf.differentiableOn one_ne_zero).differentiableAt
      (hU.mem_nhds hy)), hD hy, Pi.zero_apply, map_zero, Pi.zero_apply]
  obtain ⟨T, hTS, g, hg, hgD', hgK⟩ := exists_norm_sub_lt_of_mem_connectedComponentIn (by omega)
    ((𝔢).toHomeomorph.isCompact_preimage.2 hK)
    (forall_exists_mem_connectedComponentIn_preimage 𝔢 hS) hU (fun x hx => hKU hx) hg1 hgD
    (div_pos hε hC)
  have hTo : IsOpen (𝔢 '' (T : Set 𝔼))ᶜ := ((T.finite_toSet.image _).isClosed).isOpen_compl
  refine ⟨T.image 𝔢, ?_, fun y => ckOfVectorOdd n (g y), ?_, ?_, fun x hx => ?_⟩
  · rw [Finset.coe_image]
    rintro _ ⟨t, ht, rfl⟩
    exact hTS ht
  · rw [Finset.coe_image]
    exact contDiffOn_ckOfVectorOdd hg
  · rw [Finset.coe_image]
    intro y hy
    exact ckPointDirac_ckOfVectorOdd
      ((hg.differentiableOn one_ne_zero).differentiableAt (hTo.mem_nhds hy)) (hgD' hy)
  · have h := hgK ((𝔢).symm x) (show 𝔢 ((𝔢).symm x) ∈ K by simpa using hx)
    simp only [cliffordCoordinatesL2, cliffordCoordinates_apply,
      ContinuousLinearEquiv.apply_symm_apply] at h
    have he : 𝔈 n (f x) - 𝔈 n (ckOfVectorOdd n (g x)) =
        C (𝔈 (n + 1) (ckToVector n (f x)) - 𝔈 (n + 1) (g x)) := by
      rw [map_sub, ckOfVectorOddCoord_apply, ckOfVectorOddCoord_apply, ckOfVectorOdd_ckToVector]
    rw [he]
    calc ‖C (𝔈 (n + 1) (ckToVector n (f x)) - 𝔈 (n + 1) (g x))‖
        ≤ ‖C‖ * ‖𝔈 (n + 1) (ckToVector n (f x)) - 𝔈 (n + 1) (g x)‖ := C.le_opNorm _
      _ ≤ (‖C‖ + 1) * ‖𝔈 (n + 1) (ckToVector n (f x)) - 𝔈 (n + 1) (g x)‖ := by
          gcongr
          linarith
      _ < (‖C‖ + 1) * (ε / (‖C‖ + 1)) := by gcongr
      _ = ε := by field_simp

/-- **A compact set inside an open `Ω` lies in one whose bounded holes reach outside `Ω`**
[BDS82, 18.10 (i), p. 156], on `EuclideanPoint (n + 1)`: `exists_isCompact_superset_forall_isBounded`
transported through `euclideanSpaceEquiv`. -/
theorem exists_isCompact_superset_forall_isBounded_euclideanPoint
    {K Ω : Set (EuclideanPoint (n + 1))} (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω) :
    ∃ K' : Set (EuclideanPoint (n + 1)), IsCompact K' ∧ K ⊆ K' ∧ K' ⊆ Ω ∧ ∀ a ∉ K',
      Bornology.IsBounded (connectedComponentIn K'ᶜ a) → ∃ p ∉ Ω, p ∈ connectedComponentIn K'ᶜ a := by
  obtain ⟨K'', hc, hKK, hKΩ', hh⟩ := exists_isCompact_superset_forall_isBounded
    ((𝔢).toHomeomorph.isCompact_preimage.2 hK) (hΩ.preimage (𝔢).continuous) (preimage_mono hKΩ)
  refine ⟨(𝔢).symm ⁻¹' K'', (𝔢).symm.toHomeomorph.isCompact_preimage.2 hc, fun x hx => ?_,
    fun x hx => ?_, fun a ha hb => ?_⟩
  · exact hKK (show 𝔢 ((𝔢).symm x) ∈ K by simpa using hx)
  · simpa using hKΩ' hx
  · obtain ⟨s, hs, hs'⟩ := forall_exists_mem_connectedComponentIn_preimage (𝔢).symm
      (S := (𝔢 ⁻¹' Ω)ᶜ) (fun b hb hbb => hh b hb hbb) a ha hb
    exact ⟨s, by simpa using hs, hs'⟩

/-! ## The fundamental solutions of `D^{k+1}` -/

/-- `D^{m+1}((x₀ − a₀)ᵐ/m! h) = 0` on an open set where `h` is `C¹` with `D h = 0`. -/
theorem ckPointDirac_iterate_ckAxisMonomial_sub_smul_eqOn {W : Set (EuclideanPoint (n + 1))}
    (hW : IsOpen W) {h : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hh : ContDiffOn ℝ 1 (fun y => 𝔈 n (h y)) W) (hD : EqOn (ckPointDirac h) 0 W)
    (a : EuclideanPoint (n + 1)) (m : ℕ) :
    EqOn (ckPointDirac^[m + 1] (fun y => ckAxisMonomial m (y - a) • h y)) 0 W := by
  induction m with
  | zero =>
    intro y hy
    simp only [zero_add, Function.iterate_one, ckAxisMonomial_zero, one_smul]
    exact hD hy
  | succ m ih =>
    intro y hy
    have heq : ckPointDirac (fun z => ckAxisMonomial (m + 1) (z - a) • h z) =ᶠ[𝓝 y]
        fun z => ckAxisMonomial m (z - a) • h z := by
      filter_upwards [hW.mem_nhds hy] with z hz
      rw [ckPointDirac_ckAxisMonomial_smul m a
        ((hh.differentiableOn one_ne_zero).differentiableAt (hW.mem_nhds hz)), hD hz,
        Pi.zero_apply, smul_zero, add_zero]
    rw [Function.iterate_succ_apply, (ckPointDirac_iterate_eventuallyEq (m + 1) heq).eq_of_nhds]
    exact ih hy

/-- **The fundamental solution of `D^{k+1}` is approximable by `(k+1)`-monogenic functions in
`Ω`** [BDS82, 18.9, p. 155], `n ≥ 1`: for `K` compact whose bounded holes meet
`ℝ^{n+1} ∖ Ω` and `a ∉ K`, some `h` of class `C^{k+1}` with `D^{k+1} h = 0` in `Ω` is uniformly
within `ε` of `g_{k+1}(x − a)` on `K`: `h = ((x₀ − a₀)ᵏ/k!) h₁`, `h₁` CK-monogenic off finitely
many points outside `Ω` and close to `g₁(x − a)` on `K`
(`exists_ck_norm_sub_lt_of_mem_connectedComponentIn`). -/
theorem exists_ckPolyFundamentalSolution_sub_norm_sub_lt (hn : 1 ≤ n) (k : ℕ)
    {Ω K : Set (EuclideanPoint (n + 1))} (hK : IsCompact K)
    (hholes : ∀ b ∉ K, Bornology.IsBounded (connectedComponentIn Kᶜ b) →
      ∃ p ∉ Ω, p ∈ connectedComponentIn Kᶜ b)
    {a : EuclideanPoint (n + 1)} (ha : a ∉ K) {ε : ℝ} (hε : 0 < ε) :
    ∃ h : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n,
      ContDiffOn ℝ (k + 1 : ℕ) (fun y => 𝔈 n (h y)) Ω ∧ EqOn (ckPointDirac^[k + 1] h) 0 Ω ∧
        ∀ x ∈ K, ‖𝔈 n (ckPolyFundamentalSolution n k (x - a)) - 𝔈 n (h x)‖ < ε := by
  have hA : Continuous fun x : EuclideanPoint (n + 1) => ckAxisMonomial k (x - a) :=
    (contDiff_ckAxisMonomial k).continuous.comp (continuous_id.sub continuous_const)
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hA.continuousOn
  have hM1 : 0 < |M| + 1 := by positivity
  have hf : ContDiffOn ℝ 1 (fun y => 𝔈 n (ckFundamentalSolution n (y - a))) {a}ᶜ := fun x hx =>
    (((contDiffAt_ckFundamentalSolution (sub_ne_zero.2 hx)).comp x
      (contDiffAt_id.sub contDiffAt_const)).of_le (by exact_mod_cast le_top)).contDiffWithinAt
  have hfD : EqOn (ckPointDirac fun y => ckFundamentalSolution n (y - a)) 0 {a}ᶜ := fun x hx => by
    simp only [ckPointDirac, ckPartial_comp_sub]
    exact ckPointDirac_ckFundamentalSolution (sub_ne_zero.2 hx)
  obtain ⟨T, hTS, h₁, hh₁, hh₁D, hh₁K⟩ := exists_ck_norm_sub_lt_of_mem_connectedComponentIn hn hK
    (S := Ωᶜ) (fun b hb hbb => hholes b hb hbb) isOpen_compl_singleton
    (fun x hx hxa => ha (by rwa [mem_singleton_iff.1 hxa] at hx)) hf hfD (div_pos hε hM1)
  have hW : IsOpen (T : Set (EuclideanPoint (n + 1)))ᶜ := T.finite_toSet.isClosed.isOpen_compl
  have hΩW : Ω ⊆ (T : Set (EuclideanPoint (n + 1)))ᶜ := fun x hx hxT => hTS hxT hx
  have hsm : ContDiffOn ℝ ∞ (fun y => 𝔈 n (h₁ y)) (T : Set (EuclideanPoint (n + 1)))ᶜ :=
    contDiffOn_of_ckPointDirac_eqOn hn hW hh₁ (g := 0)
      (by simpa only [Pi.zero_apply, map_zero] using contDiffOn_const) hh₁D
  refine ⟨fun x => ckAxisMonomial k (x - a) • h₁ x, ?_, fun y hy =>
    ckPointDirac_iterate_ckAxisMonomial_sub_smul_eqOn hW hh₁ hh₁D a k (hΩW hy), fun x hx => ?_⟩
  · have h := (((contDiff_ckAxisMonomial (n := n) k).comp
      (contDiff_id.sub (contDiff_const (c := a)))).contDiffOn.smul hsm).mono hΩW
    refine (h.of_le (by exact_mod_cast le_top)).congr fun y _ => ?_
    simp only [map_smul, id]
    rfl
  · have hd := hh₁K x hx
    have he : 𝔈 n (ckPolyFundamentalSolution n k (x - a)) - 𝔈 n (ckAxisMonomial k (x - a) • h₁ x) =
        ckAxisMonomial k (x - a) •
          (𝔈 n (ckFundamentalSolution n (x - a)) - 𝔈 n (h₁ x)) := by
      rw [ckPolyFundamentalSolution, map_smul, map_smul, smul_sub]
    rw [he, norm_smul]
    have hMx : ‖ckAxisMonomial k (x - a)‖ ≤ |M| + 1 :=
      (hM x hx).trans ((le_abs_self M).trans (by linarith))
    calc ‖ckAxisMonomial k (x - a)‖ * ‖𝔈 n (ckFundamentalSolution n (x - a)) - 𝔈 n (h₁ x)‖
        ≤ (|M| + 1) * ‖𝔈 n (ckFundamentalSolution n (x - a)) - 𝔈 n (h₁ x)‖ := by gcongr
      _ < (|M| + 1) * (ε / (|M| + 1)) := by gcongr
      _ = ε := by field_simp

end CliffordAnalysis
