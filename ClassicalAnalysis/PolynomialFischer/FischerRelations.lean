/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.PolynomialFischer.FischerKernel

/-!
# Fischer's algebraic relations between given functions: the Scharen `(M)`, `(N)`

[Fis18, §11 I, pp. 61–65]. For given `f₁(x), …, f_ν(x)` and a finite set `S` of exponents
`α ∈ ℕ^ν`, Fischer takes the two-row function `A(ξ; x) = ∑_{α ∈ S} ξ^α f^α(x) / α!` (p. 61)
(`fischerRelationKernel`), calls `(M)` its `x`-Schar and `(N)` its `ξ`-Schar, and `(G*)` the
Schar of the functions `∑_{α ∈ S} a_α ξ^α` (74) (p. 62). The operations `A`, `B` of (75) are
`fischerRelationA`, `fischerRelationB` of `PolynomialFischer/FischerIsobaricPolar.lean`; they are the
operations arising from `A(ξ; x)` and from the kernel with the rows exchanged
(`kernelOp_fischerRelationKernel`, `kernelOp_rename_fischerRelationKernel`). Here `(F)` is the
Schar of all functions of `x` and `(G)` that of all functions of `ξ`, which contain `(M)`, `(N)`.

* p. 62: `(N) ≤ (G*)` (`twoRowXiSchar_fischerRelationKernel_le`); `(M)` is the set of the
  functions `G*(f(x))`, `G*` in `(G*)` (`mem_twoRowXSchar_fischerRelationKernel_iff`); and
  `A(F) = (N)`, `B(G) = (M)` (`range_fischerRelationA`, `range_fischerRelationB`).
* p. 63: the null spaces: `A Φ = 0` exactly when `[f^α(∂) Φ]₀ = 0` for every `α ∈ S`
  (`fischerRelationA_eq_zero_iff`); `B Ψ = Ψ*(f(x))` is `fischerRelationB_eq_aeval`.
* p. 63, by Satz 16 with `(G) = (G*)`: a function (74) belongs to `(N)` exactly when its
  coefficients satisfy every linear relation `∑ w_α f^α / α! = 0` between the given functions,
  `∑ w_α a_α = 0` (`mem_twoRowXiSchar_fischerRelationKernel_iff_relations`); equivalently,
  `(N)` is the part of `(G*)` orthogonal to every `Ψ` of `(G*)` with `Ψ(f(x)) = 0`
  (`mem_twoRowXiSchar_fischerRelationKernel_iff`).
* p. 64, (77): a function (74) lies in `(N)` exactly when `a_α = [f^α(∂) F]₀ / α!` for some
  `F(x)` (`range_fischerRelationA`), and `F` can be chosen in `(M)` in one and only one way
  (`existsUnique_fischerRelationA_eq`); the representation `M = G*(f(x))` of a function of `(M)`
  has exactly one `G*` in `(N)` (`existsUnique_aeval_eq`).
* p. 64, by Satz 16 on `B(G) = (M)`: if `[F₀(∂) Φ]₀ = 0` for every `Φ` with
  `[f^α(∂) Φ]₀ = 0` (`α ∈ S`), then `F₀ = ∑ a_α f^α`, and conversely
  (`mem_twoRowXSchar_fischerRelationKernel_iff_orthogonal`).
* pp. 64–65, (78)–(79): every `F(x)` is in one and only one way `M + Φ` with `M` in `(M)` and
  `[f^α(∂) Φ]₀ = 0` for `α ∈ S` (`existsUnique_decomposition_fischerRelationA`), and every `G(ξ)`
  is in one and only one way `N + Ψ` with `N` in `(N)` and `Ψ*(f(x)) = 0`
  (`existsUnique_decomposition_fischerRelationB`).

Fischer's coefficients are complex, with `f̄` in one member of each pair; here they are real.
Fischer allows general Scharen `(F) ≥ (M)`, `(G) ≥ (N)`; here they are all functions of `x` and
all functions of `ξ`, the choice made for (77) and for (78)–(79). Not formalized: the symbolic
form (76) (Clebsch's language). The operations `R = BA`, `S = AB` with the constants
`a₁, …, a_r` giving the decompositions (78)–(79) (p. 65), and the isobaric case §11 II
(pp. 65–66), are `PolynomialFischer/FischerIsobaricRelations.lean`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

namespace ClassicalAnalysis

open MvPolynomial

variable {n ν : ℕ}

/-- **Fischer's two-row function of §11** [Fis18, §11 I, p. 61]:
`A(ξ; x) = ∑_{α ∈ S} ξ^α f^α(x) / α!`, with `f^α = f₁^{α₁} ⋯ f_ν^{α_ν}`. -/
def fischerRelationKernel (S : Finset (Fin ν →₀ ℕ)) (f : Fin ν → MvPolynomial (Fin n) ℝ) :
    MvPolynomial (Fin ν ⊕ Fin n) ℝ :=
  ∑ α ∈ S, (fischerWeight α)⁻¹ •
    (rename Sum.inl (monomial α (1 : ℝ)) * rename Sum.inr (aeval f (monomial α (1 : ℝ))))

/-- `A(p; x) = ∑_{α ∈ S} p^α f^α(x) / α!`. -/
theorem twoRowSpecRight_fischerRelationKernel (S : Finset (Fin ν →₀ ℕ))
    (f : Fin ν → MvPolynomial (Fin n) ℝ) (p : Fin ν → ℝ) :
    twoRowSpecRight (fischerRelationKernel S f) p =
      ∑ α ∈ S, (eval p (monomial α (1 : ℝ)) / fischerWeight α) • aeval f (monomial α (1 : ℝ)) := by
  rw [fischerRelationKernel, twoRowSpecRight, map_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [map_smul, ← twoRowSpecRight, twoRowSpecRight_rename_mul, smul_smul, inv_mul_eq_div]

/-- `A(ξ; q) = ∑_{α ∈ S} f^α(q) ξ^α / α!`. -/
theorem twoRowSpecLeft_fischerRelationKernel (S : Finset (Fin ν →₀ ℕ))
    (f : Fin ν → MvPolynomial (Fin n) ℝ) (q : Fin n → ℝ) :
    twoRowSpecLeft (fischerRelationKernel S f) q =
      ∑ α ∈ S, (eval q (aeval f (monomial α (1 : ℝ))) / fischerWeight α) •
        monomial α (1 : ℝ) := by
  rw [fischerRelationKernel, twoRowSpecLeft, map_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [map_smul, map_mul, aeval_rename, aeval_rename, Sum.elim_comp_inl, Sum.elim_comp_inr,
    aeval_X_left_apply, aeval_C_comp, mul_comm, ← smul_eq_C_mul, smul_smul, inv_mul_eq_div]

/-- **`A` arises from the kernel `A(ξ; x)`** [Fis18, §11 I, (75), p. 62]. -/
theorem kernelOp_fischerRelationKernel (S : Finset (Fin ν →₀ ℕ))
    (f : Fin ν → MvPolynomial (Fin n) ℝ) (F : MvPolynomial (Fin n) ℝ) :
    kernelOp (fischerRelationKernel S f) F = fischerRelationA S f F := by
  refine MvPolynomial.funext fun p => ?_
  rw [eval_kernelOp, twoRowSpecRight_fischerRelationKernel, fischerInner_sum_left,
    fischerRelationA, map_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [fischerInner_smul_left, coeff_zero_fischerOperator]
  simp only [eval_monomial]
  ring

/-- `Ψ = ∑_{α ∈ S} Ψ_α ξ^α` when the power products of `Ψ` all have exponents in `S`. -/
theorem eq_sum_monomial_coeff_of_support_subset {S : Finset (Fin ν →₀ ℕ)}
    {Ψ : MvPolynomial (Fin ν) ℝ} (hΨ : Ψ.support ⊆ S) :
    ∑ α ∈ S, monomial α (Ψ.coeff α) = Ψ := by
  conv_rhs => rw [Ψ.as_sum]
  exact (Finset.sum_subset hΨ fun α _ hα => by
    rw [notMem_support_iff.mp hα, monomial_zero]).symm

/-- The coefficient of `ξ^β`, `β ∈ S`, in `∑_{α ∈ S} c_α ξ^α`. -/
private theorem coeff_sum_monomial_of_mem {S : Finset (Fin ν →₀ ℕ)} (c : (Fin ν →₀ ℕ) → ℝ)
    {β : Fin ν →₀ ℕ} (hβ : β ∈ S) : (∑ α ∈ S, monomial α (c α)).coeff β = c β := by
  classical
  simp [coeff_monomial, hβ]

/-- The power products of `∑_{α ∈ S} c_α ξ^α` have exponents in `S`. -/
private theorem support_sum_monomial_subset (S : Finset (Fin ν →₀ ℕ))
    (c : (Fin ν →₀ ℕ) → ℝ) : (∑ α ∈ S, monomial α (c α)).support ⊆ S := fun β hβ =>
  Classical.byContradiction fun h => mem_support_iff.1 hβ (by
    classical
    simp [coeff_monomial, h])

/-- **`B` arises from the kernel with the rows exchanged** [Fis18, §11 I, (75), p. 62]. -/
theorem kernelOp_rename_fischerRelationKernel (S : Finset (Fin ν →₀ ℕ))
    (f : Fin ν → MvPolynomial (Fin n) ℝ) (G : MvPolynomial (Fin ν) ℝ) :
    kernelOp (rename (Equiv.sumComm (Fin ν) (Fin n)) (fischerRelationKernel S f)) G =
      fischerRelationB S f G := by
  refine MvPolynomial.funext fun q => ?_
  rw [eval_kernelOp, twoRowSpecRight_rename_sumComm, twoRowSpecLeft_fischerRelationKernel,
    fischerInner_sum_left, fischerRelationB_eq_aeval, map_sum, map_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [fischerInner_smul_left, fischerInner_monomial_one,
    show monomial α (G.coeff α) = G.coeff α • monomial α (1 : ℝ) by
      rw [smul_monomial, smul_eq_mul, mul_one],
    map_smul, smul_eval]
  have hw := fischerWeight_ne_zero α
  field_simp

/-! ### `(M)`, `(N)` and the ranges of `A`, `B` -/

/-- **`A(F) = (N)`** [Fis18, §11 I, p. 62]: the values of `A` on all functions of `x` form the
`ξ`-Schar `(N)` of `A(ξ; x)`. -/
theorem range_fischerRelationA (S : Finset (Fin ν →₀ ℕ)) (f : Fin ν → MvPolynomial (Fin n) ℝ) :
    Set.range (fischerRelationA S f) = twoRowXiSchar (fischerRelationKernel S f) := by
  have h := map_kernelOp_eq_twoRowXiSchar (S := ⊤) (A := fischerRelationKernel S f) le_top
  rw [Submodule.map_top] at h
  rw [← h, LinearMap.coe_range]
  exact congrArg Set.range (funext fun F => (kernelOp_fischerRelationKernel S f F).symm)

/-- **`B(G) = (M)`** [Fis18, §11 I, p. 62]: the values of `B` on all functions of `ξ` form the
`x`-Schar `(M)` of `A(ξ; x)`. -/
theorem range_fischerRelationB (S : Finset (Fin ν →₀ ℕ)) (f : Fin ν → MvPolynomial (Fin n) ℝ) :
    Set.range (fischerRelationB S f) = twoRowXSchar (fischerRelationKernel S f) := by
  have h := map_kernelOp_eq_twoRowXiSchar (S := ⊤)
    (A := rename (Equiv.sumComm (Fin ν) (Fin n)) (fischerRelationKernel S f)) le_top
  rw [Submodule.map_top, twoRowXiSchar_rename_sumComm] at h
  rw [← h, LinearMap.coe_range]
  exact congrArg Set.range (funext fun G => (kernelOp_rename_fischerRelationKernel S f G).symm)

/-- **`(N) ≤ (G*)`** [Fis18, §11 I, (74), p. 62]: the functions of `(N)` are built from the
power products `ξ^α`, `α ∈ S`. -/
theorem twoRowXiSchar_fischerRelationKernel_le (S : Finset (Fin ν →₀ ℕ))
    (f : Fin ν → MvPolynomial (Fin n) ℝ) :
    twoRowXiSchar (fischerRelationKernel S f) ≤ restrictSupport ℝ (S : Set (Fin ν →₀ ℕ)) := by
  intro N hN
  obtain ⟨F, rfl⟩ := (Set.ext_iff.1 (range_fischerRelationA S f) N).2 hN
  rw [mem_restrictSupport_iff]
  exact_mod_cast support_fischerRelationA_subset S f F

/-- `B Ψ = Ψ(f(x))` for `Ψ` in `(G*)`. -/
theorem fischerRelationB_of_support_subset {S : Finset (Fin ν →₀ ℕ)}
    (f : Fin ν → MvPolynomial (Fin n) ℝ) {Ψ : MvPolynomial (Fin ν) ℝ} (hΨ : Ψ.support ⊆ S) :
    fischerRelationB S f Ψ = aeval f Ψ := by
  rw [fischerRelationB_eq_aeval, eq_sum_monomial_coeff_of_support_subset hΨ]

/-- **`(M)` is the set of the `G*(f(x))`** [Fis18, §11 I, p. 62]: a function of `x` lies in the
`x`-Schar `(M)` of `A(ξ; x)` exactly when it is `G*(f(x))` for some `G*` of `(G*)`. -/
theorem mem_twoRowXSchar_fischerRelationKernel_iff (S : Finset (Fin ν →₀ ℕ))
    (f : Fin ν → MvPolynomial (Fin n) ℝ) (M : MvPolynomial (Fin n) ℝ) :
    M ∈ twoRowXSchar (fischerRelationKernel S f) ↔
      ∃ G : MvPolynomial (Fin ν) ℝ, G.support ⊆ S ∧ M = aeval f G := by
  rw [← SetLike.mem_coe, ← range_fischerRelationB]
  constructor
  · rintro ⟨G, rfl⟩
    exact ⟨_, support_sum_monomial_subset S G.coeff, fischerRelationB_eq_aeval S f G⟩
  · rintro ⟨G, hG, rfl⟩
    exact ⟨G, fischerRelationB_of_support_subset f hG⟩

/-- **The null space of `A`** [Fis18, §11 I, p. 63]: `A Φ = 0` exactly when
`[f^α(∂) Φ]₀ = 0` for every `α ∈ S`. -/
theorem fischerRelationA_eq_zero_iff (S : Finset (Fin ν →₀ ℕ))
    (f : Fin ν → MvPolynomial (Fin n) ℝ) (Φ : MvPolynomial (Fin n) ℝ) :
    fischerRelationA S f Φ = 0 ↔
      ∀ α ∈ S, (fischerOperator n (aeval f (monomial α (1 : ℝ))) Φ).coeff 0 = 0 := by
  constructor
  · intro h α hα
    have hc := congrArg (fun p => p.coeff α) h
    rw [fischerRelationA, coeff_sum_monomial_of_mem _ hα, AddMonoidAlgebra.coeff_zero] at hc
    exact (div_eq_zero_iff.mp hc).resolve_right (fischerWeight_ne_zero α)
  · intro h
    exact Finset.sum_eq_zero fun α hα => by rw [h α hα, zero_div, monomial_zero]

/-! ### `(N)` through the relations between the `f^α` -/

/-- **`(N)` is orthogonal to the null space of `B`** [Fis18, §11 I, p. 63, by Satz 16 with
`(G) = (G*)`]: `N` lies in `(N)` exactly when `N` lies in `(G*)` and `⟨N, Ψ⟩ = 0` for every
`Ψ` of `(G*)` with `Ψ(f(x)) = 0`. -/
theorem mem_twoRowXiSchar_fischerRelationKernel_iff (S : Finset (Fin ν →₀ ℕ))
    (f : Fin ν → MvPolynomial (Fin n) ℝ) (N : MvPolynomial (Fin ν) ℝ) :
    N ∈ twoRowXiSchar (fischerRelationKernel S f) ↔
      N.support ⊆ S ∧ ∀ Ψ : MvPolynomial (Fin ν) ℝ, Ψ.support ⊆ S → aeval f Ψ = 0 →
        fischerInner N Ψ = 0 := by
  set K := rename (Equiv.sumComm (Fin ν) (Fin n)) (fischerRelationKernel S f)
  have hK : twoRowXSchar K ≤ restrictSupport ℝ (S : Set (Fin ν →₀ ℕ)) := by
    rw [twoRowXSchar_rename_sumComm]
    exact twoRowXiSchar_fischerRelationKernel_le S f
  have h := mem_twoRowXSchar_iff hK N
  rw [twoRowXSchar_rename_sumComm] at h
  rw [h, mem_restrictSupport_iff, Finset.coe_subset]
  refine and_congr Iff.rfl (forall_congr' fun Ψ => ?_)
  rw [mem_restrictSupport_iff, Finset.coe_subset]
  exact imp_congr_right fun hΨ => by
    rw [kernelOp_rename_fischerRelationKernel, fischerRelationB_of_support_subset f hΨ]

/-- **The functions of `(N)` through the relations between the given functions**
[Fis18, §11 I, p. 63]: a function `∑_{α ∈ S} a_α ξ^α` (74) belongs to `(N)` exactly when every
linear relation `∑_α w_α f^α(x) / α! = 0` with constant coefficients between the given
functions entails `∑_α w_α a_α = 0` between its coefficients. -/
theorem mem_twoRowXiSchar_fischerRelationKernel_iff_relations (S : Finset (Fin ν →₀ ℕ))
    (f : Fin ν → MvPolynomial (Fin n) ℝ) {N : MvPolynomial (Fin ν) ℝ} (hN : N.support ⊆ S) :
    N ∈ twoRowXiSchar (fischerRelationKernel S f) ↔
      ∀ w : (Fin ν →₀ ℕ) → ℝ,
        ∑ α ∈ S, (w α / fischerWeight α) • aeval f (monomial α (1 : ℝ)) = 0 →
          ∑ α ∈ S, w α * N.coeff α = 0 := by
  rw [mem_twoRowXiSchar_fischerRelationKernel_iff, and_iff_right hN]
  have hinner : ∀ Ψ : MvPolynomial (Fin ν) ℝ,
      fischerInner N Ψ = ∑ α ∈ S, (fischerWeight α * Ψ.coeff α) * N.coeff α := fun Ψ => by
    rw [fischerInner_eq_sum hN]
    exact Finset.sum_congr rfl fun α _ => by ring
  have haeval : ∀ Ψ : MvPolynomial (Fin ν) ℝ, Ψ.support ⊆ S →
      aeval f Ψ = ∑ α ∈ S, Ψ.coeff α • aeval f (monomial α (1 : ℝ)) := by
    intro Ψ hΨ
    conv_lhs => rw [← eq_sum_monomial_coeff_of_support_subset hΨ, map_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [← map_smul, smul_monomial, smul_eq_mul, mul_one]
  constructor
  · intro h w hw
    set Ψ := ∑ α ∈ S, monomial α (w α / fischerWeight α)
    have hΨ : Ψ.support ⊆ S := support_sum_monomial_subset S _
    have h0 := h Ψ hΨ (by
      rw [haeval Ψ hΨ, ← hw]
      exact Finset.sum_congr rfl fun α hα => by rw [coeff_sum_monomial_of_mem _ hα])
    rw [← (hinner Ψ).symm.trans h0]
    refine Finset.sum_congr rfl fun α hα => ?_
    rw [coeff_sum_monomial_of_mem _ hα, mul_div_cancel₀ _ (fischerWeight_ne_zero α)]
  · intro h Ψ hΨ hf
    rw [hinner Ψ]
    refine h (fun α => fischerWeight α * Ψ.coeff α) ?_
    rw [← hf, haeval Ψ hΨ]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [mul_div_cancel_left₀ _ (fischerWeight_ne_zero α)]

/-! ### (77): unique representatives in `(M)` and in `(N)` -/

/-- **(77), uniqueness** [Fis18, §11 I, (77), p. 64]: every function of `(N)` is `A F` for one
and only one `F` of `(M)`. -/
theorem existsUnique_fischerRelationA_eq (S : Finset (Fin ν →₀ ℕ))
    (f : Fin ν → MvPolynomial (Fin n) ℝ) {N : MvPolynomial (Fin ν) ℝ}
    (hN : N ∈ twoRowXiSchar (fischerRelationKernel S f)) :
    ∃! F, F ∈ twoRowXSchar (fischerRelationKernel S f) ∧ fischerRelationA S f F = N := by
  set K := fischerRelationKernel S f
  rw [← map_twoRowXSchar_kernelOp] at hN
  obtain ⟨F, hF, rfl⟩ := hN
  refine ⟨F, ⟨hF, (kernelOp_fischerRelationKernel S f F).symm⟩, fun F' ⟨hF', hA⟩ => ?_⟩
  rw [← kernelOp_fischerRelationKernel] at hA
  refine sub_eq_zero.mp (eq_zero_of_mem_twoRowXSchar_of_kernelOp_eq_zero
    ((twoRowXSchar K).sub_mem hF' hF) ?_)
  rw [map_sub, hA, sub_self]

/-- **The representation `M = G*(f(x))` is unique in `(N)`** [Fis18, §11 I, p. 64]: every
function `M` of `(M)` is `G*(f(x))` for one and only one `G*` of `(N)`. -/
theorem existsUnique_aeval_eq (S : Finset (Fin ν →₀ ℕ))
    (f : Fin ν → MvPolynomial (Fin n) ℝ) {M : MvPolynomial (Fin n) ℝ}
    (hM : M ∈ twoRowXSchar (fischerRelationKernel S f)) :
    ∃! G, G ∈ twoRowXiSchar (fischerRelationKernel S f) ∧ aeval f G = M := by
  set K := rename (Equiv.sumComm (Fin ν) (Fin n)) (fischerRelationKernel S f)
  have hsupp : ∀ G ∈ twoRowXiSchar (fischerRelationKernel S f), kernelOp K G = aeval f G :=
    fun G hG => by
      rw [kernelOp_rename_fischerRelationKernel, fischerRelationB_of_support_subset f (by
        exact_mod_cast (mem_restrictSupport_iff ℝ).mp
          (twoRowXiSchar_fischerRelationKernel_le S f hG))]
  have hmap := map_twoRowXSchar_kernelOp K
  rw [twoRowXSchar_rename_sumComm, twoRowXiSchar_rename_sumComm] at hmap
  rw [← hmap] at hM
  obtain ⟨G, hG, rfl⟩ := hM
  refine ⟨G, ⟨hG, (hsupp G hG).symm⟩, fun G' ⟨hG', hA⟩ => ?_⟩
  have hG'' : G' ∈ twoRowXSchar K := by rwa [twoRowXSchar_rename_sumComm]
  refine sub_eq_zero.mp (eq_zero_of_mem_twoRowXSchar_of_kernelOp_eq_zero
    ((twoRowXSchar K).sub_mem hG'' (by rwa [twoRowXSchar_rename_sumComm])) ?_)
  rw [map_sub, hsupp G' hG', hA, hsupp G hG, sub_self]

/-! ### Satz 16 on `B(G) = (M)` and the decompositions (78)–(79) -/

/-- **The orthogonal complement of the null space of `A`** [Fis18, §11 I, p. 64, by Satz 16 on
`B(G) = (M)`]: if `⟨F₀, Φ⟩ = [F₀(∂) Φ]₀ = 0` for every `Φ` with `[f^α(∂) Φ]₀ = 0` for all
`α ∈ S`, then `F₀` lies in `(M)`, that is `F₀ = ∑_{α ∈ S} a_α f^α`; and conversely. -/
theorem mem_twoRowXSchar_fischerRelationKernel_iff_orthogonal (S : Finset (Fin ν →₀ ℕ))
    (f : Fin ν → MvPolynomial (Fin n) ℝ) (F₀ : MvPolynomial (Fin n) ℝ) :
    F₀ ∈ twoRowXSchar (fischerRelationKernel S f) ↔
      ∀ Φ : MvPolynomial (Fin n) ℝ, fischerRelationA S f Φ = 0 → fischerInner F₀ Φ = 0 := by
  rw [mem_twoRowXSchar_iff (S := ⊤) le_top]
  simp only [Submodule.mem_top, true_and, true_implies, kernelOp_fischerRelationKernel]

/-- **(78)** [Fis18, §11 I, (78), p. 64]: every function `F(x)` is in one and only one way
`M + Φ` with `M` in `(M)` and `Φ` satisfying `[f^α(∂) Φ]₀ = 0` for `α ∈ S`
(`fischerRelationA_eq_zero_iff`). -/
theorem existsUnique_decomposition_fischerRelationA (S : Finset (Fin ν →₀ ℕ))
    (f : Fin ν → MvPolynomial (Fin n) ℝ) (F : MvPolynomial (Fin n) ℝ) :
    ∃! M, M ∈ twoRowXSchar (fischerRelationKernel S f) ∧ fischerRelationA S f (F - M) = 0 := by
  set K := fischerRelationKernel S f
  obtain ⟨R, hR, hRF⟩ := exists_mem_twoRowXSchar_kernelOp_eq (S := ⊤) (A := K) le_top
    (Submodule.mem_top (x := F))
  refine ⟨R, ⟨hR, ?_⟩, fun M ⟨hM, hA⟩ => ?_⟩
  · rw [← kernelOp_fischerRelationKernel, map_sub, hRF, sub_self]
  · rw [← kernelOp_fischerRelationKernel] at hA
    have hA' : kernelOp K F = kernelOp K M := sub_eq_zero.mp ((map_sub _ _ _).symm.trans hA)
    refine sub_eq_zero.mp (eq_zero_of_mem_twoRowXSchar_of_kernelOp_eq_zero
      ((twoRowXSchar K).sub_mem hM hR) ?_)
    rw [map_sub, hRF, hA', sub_self]

/-- **(79)** [Fis18, §11 I, (79), pp. 64–65]: every function `G(ξ)` is in one and only one way
`N + Ψ` with `N` in `(N)` and `Ψ*(f(x)) = 0`, that is `B Ψ = 0` (`fischerRelationB_eq_aeval`). -/
theorem existsUnique_decomposition_fischerRelationB (S : Finset (Fin ν →₀ ℕ))
    (f : Fin ν → MvPolynomial (Fin n) ℝ) (G : MvPolynomial (Fin ν) ℝ) :
    ∃! N, N ∈ twoRowXiSchar (fischerRelationKernel S f) ∧ fischerRelationB S f (G - N) = 0 := by
  set K := rename (Equiv.sumComm (Fin ν) (Fin n)) (fischerRelationKernel S f)
  have hX : twoRowXSchar K = twoRowXiSchar (fischerRelationKernel S f) :=
    twoRowXSchar_rename_sumComm _
  obtain ⟨R, hR, hRG⟩ := exists_mem_twoRowXSchar_kernelOp_eq (S := ⊤) (A := K) le_top
    (Submodule.mem_top (x := G))
  refine ⟨R, ⟨hX ▸ hR, ?_⟩, fun N ⟨hN, hB⟩ => ?_⟩
  · rw [← kernelOp_rename_fischerRelationKernel, map_sub, hRG, sub_self]
  · rw [← kernelOp_rename_fischerRelationKernel] at hB
    have hB' : kernelOp K G = kernelOp K N := sub_eq_zero.mp ((map_sub _ _ _).symm.trans hB)
    refine sub_eq_zero.mp (eq_zero_of_mem_twoRowXSchar_of_kernelOp_eq_zero
      ((twoRowXSchar K).sub_mem (hX ▸ hN) hR) ?_)
    rw [map_sub, hRG, hB', sub_self]

end ClassicalAnalysis
