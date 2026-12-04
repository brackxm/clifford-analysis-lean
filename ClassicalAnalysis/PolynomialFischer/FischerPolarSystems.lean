/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.PolynomialFischer.FischerIsobaricPolar

/-!
# Systems of reciprocal pairs in `n + h + k` variables: Fischer's §3 IV–V, §7 III, §8 III

[Fis18, §3 II and IV–V, pp. 21–27; §7 III, (61)–(64), p. 49; §8 III, pp. 51–52]. A *Schar*
is a submodule of `ℝ[x]`, its *Faltung* here always the Fischer form, Fischer's *Hauptfaltung*
(`fischerInner`), as in `PolynomialFischer/FischerKernel.lean`.

* §3 II, Definition, (23)–(24), pp. 21–22: `A`, `B` are a *reciprocal pair* for `(F)`, `(G)`
  when `A(F) ≤ (G)`, `B(G) ≤ (F)` and `⟨A F, G⟩ = ⟨F, B G⟩` (`IsFischerReciprocal`).
* §3 IV, p. 25, the transfer to subschars: a reciprocal pair restricts to `(F*) ≤ (F)`,
  `(G*) ≤ (G)` whenever `A(F*) ≤ (G*)` and `B(G*) ≤ (F*)` (`IsFischerReciprocal.restrict`).
* §3 V, pp. 25–27: given Scharen `(F^{(i)})`, `(G^{(j)})` and reciprocal pairs `A_{ij}, B_{ij}`,
  in the `n + h + k` variables `x; λ; μ` (here `Fin (n + (h + k))`, `λᵢ` and `μⱼ` the adjoined
  variables `lamIdx i`, `muIdx j`) the Scharen `(F)` of the `∑ λᵢ F^{(i)}(x)` and `(G)` of the
  `∑ μⱼ G^{(j)}(x)` (`systemScharF`, `systemScharG`, built on `extraSum`, `extraSchar`); the
  Faltung `⟨∑ λᵢ Fᵢ, ∑ λᵢ F'ᵢ⟩ = ∑ ⟨Fᵢ, F'ᵢ⟩` of p. 26 is the Hauptfaltung in the `n + h + k`
  variables (`fischerInner_extraSum`), as §7 III remarks; the operations (26), (27),
  `A ∑ λᵢ Fᵢ = ∑ μⱼ A_{ij} Fᵢ`, `B ∑ μⱼ Gⱼ = ∑ λᵢ B_{ij} Gⱼ` (`systemOpA`, `systemOpB`,
  `systemOpA_extraSum`, `systemOpB_extraSum`), and Satz 18: they form a reciprocal pair
  (`systemOp_isFischerReciprocal`).
* §7 II, Satz 24, p. 48, in the language of §3: `f(x; ∂)` and its transpose are a reciprocal
  pair for `(Ω)`, `(Ω)` (`isFischerReciprocal_polarOperator`), Satz 23 restated.
* §7 III, (61)–(62), p. 49: for polar processes `A_{ij} = f_{ij}(x; ∂)`, `B_{ij} = f_{ij}(∂; x)`,
  the operations (26), (27) are on `(F)`, `(G)` the reciprocal polar processes
  `f(x; μ; ∂_x; ∂_λ)` and `f(∂_x; ∂_μ; x; λ)` of `f(ξ; μ; x; λ) = ∑ f_{ij}(ξ; x) λᵢ μⱼ` (61)
  (`systemPolarSymbol`, `polarOperator_systemPolarSymbol_extraSum`,
  `polarOperator_systemPolarSymbol_transpose_extraSum`), and these are a reciprocal pair for `(F)`,
  `(G)` (`systemPolarSymbol_isFischerReciprocal`). The computation rests on two rules for a letter
  adjoined to `f(y; z)`: `(g y_a)(x; ∂) = x_a g(x; ∂)` and `(g z_b)(x; ∂) = g(x; ∂) ∂_b`
  (`polarOperator_mul_X_inl`, `polarOperator_mul_X_inr`), and on adjoined variables not
  disturbing `p(∂)` and `f(x; ∂)` (`fischerOperator_rename`, `polarOperator_rename`).
* §7 III, (63)–(64), p. 49, with the operations (41) of §4 V, p. 32 (`idealOpA`, `idealOpB`): `A`,
  `B` are the processes `f(μ; ∂_x)`, `f(∂_μ; x)` of `f(μ; x) = ∑ μⱼ fⱼ(x)` (63) on the functions of
  `x` alone and on `(G)` (`idealPolarSymbol`, `polarOperator_idealPolarSymbol_rename`,
  `polarOperator_idealPolarSymbol_transpose_extraSum`), and Satz 20 follows from Satz 24 by the
  transfer of §3 IV (`idealOp_isFischerReciprocal`).
* §8 III, pp. 51–52: for isobaric `f_{ij}` with `f_{ij}(∂; x)` of weight `l_{ij} = sᵢ − tⱼ`,
  `(F^{(i)})`, `(G^{(j)})` the isobaric functions of weights `sᵢ`, `tⱼ`, and the weights `s − sᵢ`
  on `λᵢ`, `t − tⱼ` on `μⱼ` (`systemWeights`): `(F)`, `(G)` are isobaric of weights `s`, `t`, the
  processes (62) of weights `t − s`, `s − t`, and they form a reciprocal pair
  (`systemSchar_le_weightedHomogeneousSubmodule`, `isWeightedHomogeneous_systemPolarSymbol`,
  `isobaricSystem_isFischerReciprocal`); for `h_a > 0`, `s > sᵢ`, `t > tⱼ` the Scharen are
  finite (`finiteDimensional_systemSchar`). Likewise for `fⱼ` of weights `lⱼ`, `(F)` of weight
  `s` and the weights `lⱼ + 1` on `μⱼ` (`idealWeights`): `(G*)` of §6 II is isobaric of weight
  `s + 1`, the processes (64) of weights `1`, `−1`, and they are a reciprocal pair for `(F)` and
  `(G*)`, so §6 II falls under Satz 25 (`isobaricIdeal_isFischerReciprocal`); for `h_a > 0`,
  `lⱼ ≥ 0`, `(G*)` is finite (`finiteDimensional_idealSchar`).

Fischer's coefficients are complex, with `Ā_{ij}`, `f̄` in one member of each pair; here they are
real. Fischer allows any Faltungen of the `(F^{(i)})`, `(G^{(j)})` in §3 V; here they are the
Hauptfaltungen, the case §7 III and §8 III use. His operations are defined on the Scharen only;
here `A`, `B` of (26), (27), (41) are linear maps of all polynomials, extended through the
coefficient of `λᵢ` resp. `μⱼ` (`extraCoeff`: `∂_{λᵢ}`, then the adjoined variables set to `0`),
and only their values on the Scharen enter the statements. In §7 III Fischer takes all
`(F^{(i)}) = (G^{(j)}) = (Ω)`; here any Scharen mapped into each other by the `f_{ij}` are
allowed, `(Ω)` and the isobaric pieces of §8 III being cases. The reciprocity in §8 III holds
for any real weights; the positivity enters only the finiteness. In (63)–(64) `(Ω)` of the `n`
variables is regarded as the subschar of the functions of `x` alone in the `n + k` variables,
as the transfer of §3 IV requires. Not formalized: the remark on p. 27 that finite `A_{ij}`,
`B_{ij}` give finite `A`, `B`, the applications of Sätze 2, 3, 5, 9, 16 (p. 51), and the second
transfer of Satz 25 to subschars mentioned on p. 51.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

namespace ClassicalAnalysis

open MvPolynomial

/-! ### Reciprocal pairs for the Hauptfaltung, §3 II and IV -/

/-- **Reciprocal pair** [Fis18, §3 II, Definition, (23)–(24), pp. 21–22], for the
Hauptfaltung and real coefficients: `A` maps `(F)` into `(G)`, `B` maps `(G)` into `(F)`, and
`⟨A F, G⟩ = ⟨F, B G⟩` for `F` in `(F)`, `G` in `(G)`. -/
def IsFischerReciprocal {m m' : ℕ} (S : Submodule ℝ (MvPolynomial (Fin m) ℝ))
    (T : Submodule ℝ (MvPolynomial (Fin m') ℝ))
    (A : MvPolynomial (Fin m) ℝ →ₗ[ℝ] MvPolynomial (Fin m') ℝ)
    (B : MvPolynomial (Fin m') ℝ →ₗ[ℝ] MvPolynomial (Fin m) ℝ) : Prop :=
  (∀ F ∈ S, A F ∈ T) ∧ (∀ G ∈ T, B G ∈ S) ∧
    ∀ F ∈ S, ∀ G ∈ T, fischerInner (A F) G = fischerInner F (B G)

/-- **Transfer to subschars** [Fis18, §3 IV, p. 25]: if `A, B` is a reciprocal pair for
`(F)`, `(G)`, and `(F*) ≤ (F)`, `(G*) ≤ (G)` with `A(F*) ≤ (G*)`, `B(G*) ≤ (F*)`, the actions
`A*`, `B*` of `A`, `B` on `(F*)`, `(G*)` form a reciprocal pair for the induced Faltungen. -/
theorem IsFischerReciprocal.restrict {m m' : ℕ} {S S' : Submodule ℝ (MvPolynomial (Fin m) ℝ)}
    {T T' : Submodule ℝ (MvPolynomial (Fin m') ℝ)}
    {A : MvPolynomial (Fin m) ℝ →ₗ[ℝ] MvPolynomial (Fin m') ℝ}
    {B : MvPolynomial (Fin m') ℝ →ₗ[ℝ] MvPolynomial (Fin m) ℝ}
    (h : IsFischerReciprocal S T A B) (hS : S' ≤ S) (hT : T' ≤ T)
    (hA : ∀ F ∈ S', A F ∈ T') (hB : ∀ G ∈ T', B G ∈ S') : IsFischerReciprocal S' T' A B :=
  ⟨hA, hB, fun F hF G hG => h.2.2 F (hS hF) G (hT hG)⟩

/-- **Satz 24 of Fischer** [Fis18, §7 II, Satz 24, p. 48], with real coefficients: the polar
processes `f(x; ∂)` and `fᵀ(x; ∂)` form a reciprocal pair for `(Ω)`, `(Ω)` and the
Hauptfaltungen; this is Satz 23 (`fischerInner_polarOperator`). -/
theorem isFischerReciprocal_polarOperator {m : ℕ} (f : MvPolynomial (Fin m ⊕ Fin m) ℝ) :
    IsFischerReciprocal ⊤ ⊤ (polarOperator f)
      (polarOperator (rename (Equiv.sumComm (Fin m) (Fin m)) f)) :=
  ⟨fun _ _ => trivial, fun _ _ => trivial, fun F _ G _ => fischerInner_polarOperator f F G⟩

/-! ### Polar processes with one extra letter -/

section Polar

variable {m : ℕ}

theorem polarLeft_add_single_inl (d : Fin m ⊕ Fin m →₀ ℕ) (a : Fin m) :
    polarLeft (d + Finsupp.single (Sum.inl a) 1) = polarLeft d + Finsupp.single a 1 := by
  ext i
  simp [polarLeft_apply, Finsupp.single_apply]

theorem polarRight_add_single_inl (d : Fin m ⊕ Fin m →₀ ℕ) (a : Fin m) :
    polarRight (d + Finsupp.single (Sum.inl a) 1) = polarRight d := by
  ext i
  simp [polarRight_apply]

theorem polarLeft_add_single_inr (d : Fin m ⊕ Fin m →₀ ℕ) (b : Fin m) :
    polarLeft (d + Finsupp.single (Sum.inr b) 1) = polarLeft d := by
  ext i
  simp [polarLeft_apply]

theorem polarRight_add_single_inr (d : Fin m ⊕ Fin m →₀ ℕ) (b : Fin m) :
    polarRight (d + Finsupp.single (Sum.inr b) 1) = polarRight d + Finsupp.single b 1 := by
  ext i
  simp [polarRight_apply, Finsupp.single_apply]

/-- A multiplying letter `y_a` in `f(y; z)` multiplies by `x_a`:
`(g · y_a)(x; ∂) Q = x_a · g(x; ∂) Q`. -/
theorem polarOperator_mul_X_inl (g : MvPolynomial (Fin m ⊕ Fin m) ℝ) (a : Fin m)
    (Q : MvPolynomial (Fin m) ℝ) :
    polarOperator (g * X (Sum.inl a)) Q = X a * polarOperator g Q := by
  induction g using MvPolynomial.induction_on' with
  | monomial d c =>
    rw [X, monomial_mul_monomial, mul_one, polarOperator_monomial, polarOperator_monomial,
      LinearMap.smul_apply, LinearMap.smul_apply, polarMonomialOperator, polarMonomialOperator,
      LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
      LinearMap.mulLeft_apply, polarLeft_add_single_inl, polarRight_add_single_inl,
      monomial_add_single, pow_one, smul_eq_C_mul, smul_eq_C_mul]
    ring
  | add g g' hg hg' =>
    simp only [add_mul, polarOperator_add, LinearMap.add_apply, hg, hg', mul_add]

/-- A differentiating letter `z_b` in `f(y; z)` differentiates first:
`(g · z_b)(x; ∂) Q = g(x; ∂) ∂_b Q`. -/
theorem polarOperator_mul_X_inr (g : MvPolynomial (Fin m ⊕ Fin m) ℝ) (b : Fin m)
    (Q : MvPolynomial (Fin m) ℝ) :
    polarOperator (g * X (Sum.inr b)) Q = polarOperator g (pderiv b Q) := by
  induction g using MvPolynomial.induction_on' with
  | monomial d c =>
    rw [X, monomial_mul_monomial, mul_one, polarOperator_monomial, polarOperator_monomial,
      LinearMap.smul_apply, LinearMap.smul_apply, polarMonomialOperator, polarMonomialOperator,
      LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
      LinearMap.mulLeft_apply, polarLeft_add_single_inr, polarRight_add_single_inr,
      monomial_add_single, pow_one, fischerOperator_mul_apply, fischerOperator_X]
  | add g g' hg hg' =>
    simp only [add_mul, polarOperator_add, LinearMap.add_apply, hg, hg']

theorem polarOperator_C (c : ℝ) (Q : MvPolynomial (Fin m) ℝ) :
    polarOperator (C c : MvPolynomial (Fin m ⊕ Fin m) ℝ) Q = c • Q := by
  have h0 : polarLeft (0 : Fin m ⊕ Fin m →₀ ℕ) = 0 := by ext i; simp [polarLeft_apply]
  have h0' : polarRight (0 : Fin m ⊕ Fin m →₀ ℕ) = 0 := by ext i; simp [polarRight_apply]
  rw [C_apply, polarOperator_monomial, LinearMap.smul_apply, polarMonomialOperator,
    LinearMap.comp_apply, LinearMap.mulLeft_apply, h0, h0', ← C_apply, C_1, one_mul,
    ← C_1, fischerOperator_C, one_smul]

theorem polarOperator_sum {ι : Type*} (s : Finset ι)
    (g : ι → MvPolynomial (Fin m ⊕ Fin m) ℝ) :
    polarOperator (∑ i ∈ s, g i) = ∑ i ∈ s, polarOperator (g i) :=
  map_sum (AddMonoidHom.mk' polarOperator polarOperator_add) g s

/-- A process in the letters `z` alone is `p(∂)`. -/
theorem polarOperator_rename_inr (p : MvPolynomial (Fin m) ℝ) (Q : MvPolynomial (Fin m) ℝ) :
    polarOperator (rename Sum.inr p) Q = fischerOperator m p Q := by
  induction p using MvPolynomial.induction_on generalizing Q with
  | C c => rw [rename_C, polarOperator_C, fischerOperator_C]
  | add p q hp hq =>
    rw [map_add, polarOperator_add, LinearMap.add_apply, hp, hq, fischerOperator_add,
      LinearMap.add_apply]
  | mul_X p i ih =>
    rw [map_mul, rename_X, polarOperator_mul_X_inr, ih, fischerOperator_mul_apply,
      fischerOperator_X]

/-- A process in the letters `y` alone is multiplication by `p(x)`. -/
theorem polarOperator_rename_inl (p : MvPolynomial (Fin m) ℝ) (Q : MvPolynomial (Fin m) ℝ) :
    polarOperator (rename Sum.inl p) Q = p * Q := by
  induction p using MvPolynomial.induction_on generalizing Q with
  | C c => rw [rename_C, polarOperator_C, C_mul']
  | add p q hp hq => rw [map_add, polarOperator_add, LinearMap.add_apply, hp, hq, add_mul]
  | mul_X p i ih => rw [map_mul, rename_X, polarOperator_mul_X_inl, ih]; ring

end Polar

/-! ### Functions of `x` inside `n + r` variables -/

section Embed

variable {n r : ℕ}

/-- `p(∂)` commutes with adjoining variables: `(ι p)(∂)(ι F) = ι(p(∂) F)` for
`ι = rename c`, `c` injective. -/
theorem fischerOperator_rename {m : ℕ} {c : Fin n → Fin m} (hc : Function.Injective c)
    (p F : MvPolynomial (Fin n) ℝ) :
    fischerOperator m (rename c p) (rename c F) = rename c (fischerOperator n p F) := by
  induction p using MvPolynomial.induction_on generalizing F with
  | C a => rw [rename_C, fischerOperator_C, fischerOperator_C, map_smul]
  | add p q hp hq =>
    rw [map_add, fischerOperator_add, LinearMap.add_apply, hp, hq, fischerOperator_add,
      LinearMap.add_apply, map_add]
  | mul_X p i ih =>
    rw [map_mul, rename_X, fischerOperator_mul_apply, fischerOperator_X, pderiv_rename hc, ih,
      fischerOperator_mul_apply, fischerOperator_X]

/-- The Hauptfaltung does not see adjoined variables: `⟨ι F, ι G⟩ = ⟨F, G⟩`. -/
theorem fischerInner_rename {m : ℕ} {c : Fin n → Fin m} (hc : Function.Injective c)
    (F G : MvPolynomial (Fin n) ℝ) : fischerInner (rename c F) (rename c G) = fischerInner F G := by
  rw [← coeff_zero_fischerOperator, ← coeff_zero_fischerOperator, fischerOperator_rename hc,
    ← Finsupp.mapDomain_zero (f := c), coeff_rename_mapDomain _ hc]

/-- Polar processes commute with adjoining variables: `(ι f)(x; ∂)(ι F) = ι(f(x; ∂) F)`. -/
theorem polarOperator_rename {m : ℕ} {c : Fin n → Fin m} (hc : Function.Injective c)
    (g : MvPolynomial (Fin n ⊕ Fin n) ℝ) (F : MvPolynomial (Fin n) ℝ) :
    polarOperator (rename (Sum.map c c) g) (rename c F) = rename c (polarOperator g F) := by
  induction g using MvPolynomial.induction_on generalizing F with
  | C a => rw [rename_C, polarOperator_C, polarOperator_C, map_smul]
  | add p q hp hq =>
    rw [map_add, polarOperator_add, LinearMap.add_apply, hp, hq, polarOperator_add,
      LinearMap.add_apply, map_add]
  | mul_X p x ih =>
    rcases x with a | b
    · rw [map_mul, rename_X, Sum.map_inl, polarOperator_mul_X_inl, ih, polarOperator_mul_X_inl,
        map_mul, rename_X]
    · rw [map_mul, rename_X, Sum.map_inr, polarOperator_mul_X_inr, pderiv_rename hc, ih,
        polarOperator_mul_X_inr]

/-- Setting the adjoined variables to `0`: `x_a ↦ x_a`, the others `↦ 0`. -/
def xPart : MvPolynomial (Fin (n + r)) ℝ →ₐ[ℝ] MvPolynomial (Fin n) ℝ :=
  aeval (Fin.addCases X fun _ => 0)

theorem xPart_rename (F : MvPolynomial (Fin n) ℝ) :
    xPart (r := r) (rename (Fin.castAdd r) F) = F := by
  rw [xPart, aeval_rename]
  conv_rhs => rw [← aeval_X_left_apply F]
  congr 2
  funext a
  simp

theorem pderiv_natAdd_rename (u : Fin r) (F : MvPolynomial (Fin n) ℝ) :
    pderiv (Fin.natAdd n u) (rename (Fin.castAdd r) F) = 0 := by
  refine pderiv_eq_zero_of_notMem_vars fun h => ?_
  obtain ⟨a, -, ha⟩ := Finset.mem_image.mp (vars_rename _ _ h)
  exact castAdd_ne_natAdd a u ha

variable {ι : Type*} [Fintype ι]

/-- The functions `∑ᵢ v_i(x) Fᵢ(x)` of a Schar `(F)` of §3 V, with the adjoined letters
`v_i = x_{n + v i}` [Fis18, §3 V, p. 25]. -/
def extraSum (v : ι → Fin r) : (ι → MvPolynomial (Fin n) ℝ) →ₗ[ℝ] MvPolynomial (Fin (n + r)) ℝ where
  toFun F := ∑ i, X (Fin.natAdd n (v i)) * rename (Fin.castAdd r) (F i)
  map_add' F G := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c F := by simp [Finset.smul_sum]

theorem extraSum_apply (v : ι → Fin r) (F : ι → MvPolynomial (Fin n) ℝ) :
    extraSum v F = ∑ i, X (Fin.natAdd n (v i)) * rename (Fin.castAdd r) (F i) := rfl

theorem pderiv_extraSum {v : ι → Fin r} (hv : Function.Injective v)
    (F : ι → MvPolynomial (Fin n) ℝ) (i : ι) :
    pderiv (Fin.natAdd n (v i)) (extraSum v F) = rename (Fin.castAdd r) (F i) := by
  classical
  rw [extraSum_apply, map_sum]
  simp [Derivation.leibniz, pderiv_natAdd_rename, pderiv_X, Pi.single_apply,
    (Fin.natAdd_injective r n).eq_iff, hv.eq_iff]

/-- The Schar of §3 V: all `∑ᵢ v_i Fᵢ(x)` with `Fᵢ` in `(F^{(i)})` [Fis18, §3 V, p. 25]. -/
def extraSchar (v : ι → Fin r) (S : ι → Submodule ℝ (MvPolynomial (Fin n) ℝ)) :
    Submodule ℝ (MvPolynomial (Fin (n + r)) ℝ) :=
  (Submodule.pi Set.univ S).map (extraSum v)

theorem mem_extraSchar {v : ι → Fin r} {S : ι → Submodule ℝ (MvPolynomial (Fin n) ℝ)}
    {P : MvPolynomial (Fin (n + r)) ℝ} :
    P ∈ extraSchar v S ↔ ∃ F : ι → MvPolynomial (Fin n) ℝ, (∀ i, F i ∈ S i) ∧ extraSum v F = P := by
  simp [extraSchar, Submodule.mem_pi]

theorem extraSum_mem_extraSchar {v : ι → Fin r} {S : ι → Submodule ℝ (MvPolynomial (Fin n) ℝ)}
    {F : ι → MvPolynomial (Fin n) ℝ} (hF : ∀ i, F i ∈ S i) : extraSum v F ∈ extraSchar v S :=
  mem_extraSchar.mpr ⟨F, hF, rfl⟩

/-- **The Faltung of §3 V is the Hauptfaltung** [Fis18, §3 V, p. 26; §4 V, p. 31; §7 III,
p. 49]: in the `n + r` variables, `⟨∑ v_i Fᵢ, ∑ v_i F'ᵢ⟩ = ∑ᵢ ⟨Fᵢ, F'ᵢ⟩`. -/
theorem fischerInner_extraSum {v : ι → Fin r} (hv : Function.Injective v)
    (F G : ι → MvPolynomial (Fin n) ℝ) :
    fischerInner (extraSum v F) (extraSum v G) = ∑ i, fischerInner (F i) (G i) := by
  rw [extraSum_apply v F, fischerInner_sum_left]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [fischerInner_X_mul, pderiv_extraSum hv, fischerInner_rename (Fin.castAdd_injective n r)]

/-- The coefficient of `x_{n+u}`: `∂_{n+u}`, then the adjoined variables set to `0`. -/
def extraCoeff (u : Fin r) : MvPolynomial (Fin (n + r)) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ :=
  (xPart (r := r)).toLinearMap ∘ₗ (pderiv (Fin.natAdd n u)).toLinearMap

theorem extraCoeff_extraSum {v : ι → Fin r} (hv : Function.Injective v)
    (F : ι → MvPolynomial (Fin n) ℝ) (i : ι) : extraCoeff (v i) (extraSum v F) = F i := by
  change xPart (pderiv (Fin.natAdd n (v i)) (extraSum v F)) = F i
  rw [pderiv_extraSum hv, xPart_rename]

end Embed

/-! ### Satz 18: the system of `h k` reciprocal pairs, §3 V -/

section System

variable {n h k : ℕ}

/-- The index of `λᵢ` among the `h + k` adjoined variables `λ₁, …, λ_h, μ₁, …, μ_k`. -/
def lamIdx (i : Fin h) : Fin (h + k) := Fin.castAdd k i

/-- The index of `μⱼ` among the `h + k` adjoined variables. -/
def muIdx (j : Fin k) : Fin (h + k) := Fin.natAdd h j

theorem lamIdx_injective : Function.Injective (lamIdx (h := h) (k := k)) :=
  Fin.castAdd_injective h k

theorem muIdx_injective : Function.Injective (muIdx (h := h) (k := k)) :=
  Fin.natAdd_injective k h

/-- The Schar `(F)` of §3 V: `F(x; λ) = λ₁ F^{(1)}(x) + ⋯ + λ_h F^{(h)}(x)`, `F^{(i)}` in
`(F^{(i)})` [Fis18, §3 V, p. 25]. -/
def systemScharF (Fs : Fin h → Submodule ℝ (MvPolynomial (Fin n) ℝ)) :
    Submodule ℝ (MvPolynomial (Fin (n + (h + k))) ℝ) :=
  extraSchar lamIdx Fs

/-- The Schar `(G)` of §3 V: `G(x; μ) = μ₁ G^{(1)}(x) + ⋯ + μ_k G^{(k)}(x)`, `G^{(j)}` in
`(G^{(j)})` [Fis18, §3 V, pp. 25–26]. -/
def systemScharG (Gs : Fin k → Submodule ℝ (MvPolynomial (Fin n) ℝ)) :
    Submodule ℝ (MvPolynomial (Fin (n + (h + k))) ℝ) :=
  extraSchar muIdx Gs

/-- **The operation `A` of (26)** [Fis18, §3 V, (26), p. 26]:
`A (∑ᵢ λᵢ F^{(i)}) = ∑_{i,j} μⱼ A_{ij} F^{(i)}`; on all functions of the `n + h + k` variables it
is extended through the coefficients `F^{(i)}` of `λᵢ` (`extraCoeff`). -/
def systemOpA (A : Fin h → Fin k → Module.End ℝ (MvPolynomial (Fin n) ℝ)) :
    MvPolynomial (Fin (n + (h + k))) ℝ →ₗ[ℝ] MvPolynomial (Fin (n + (h + k))) ℝ :=
  extraSum muIdx ∘ₗ LinearMap.pi fun j => ∑ i, A i j ∘ₗ extraCoeff (lamIdx i)

/-- **The operation `B` of (27)** [Fis18, §3 V, (27), p. 26]:
`B (∑ⱼ μⱼ G^{(j)}) = ∑_{i,j} λᵢ B_{ij} G^{(j)}`. -/
def systemOpB (B : Fin h → Fin k → Module.End ℝ (MvPolynomial (Fin n) ℝ)) :
    MvPolynomial (Fin (n + (h + k))) ℝ →ₗ[ℝ] MvPolynomial (Fin (n + (h + k))) ℝ :=
  extraSum lamIdx ∘ₗ LinearMap.pi fun i => ∑ j, B i j ∘ₗ extraCoeff (muIdx j)

/-- (26) on `(F)`. -/
theorem systemOpA_extraSum (A : Fin h → Fin k → Module.End ℝ (MvPolynomial (Fin n) ℝ))
    (F : Fin h → MvPolynomial (Fin n) ℝ) :
    systemOpA A (extraSum lamIdx F) = extraSum muIdx fun j => ∑ i, A i j (F i) := by
  simp only [systemOpA, LinearMap.comp_apply]
  congr 1
  funext j
  simp [LinearMap.sum_apply, extraCoeff_extraSum lamIdx_injective]

/-- (27) on `(G)`. -/
theorem systemOpB_extraSum (B : Fin h → Fin k → Module.End ℝ (MvPolynomial (Fin n) ℝ))
    (G : Fin k → MvPolynomial (Fin n) ℝ) :
    systemOpB B (extraSum muIdx G) = extraSum lamIdx fun i => ∑ j, B i j (G j) := by
  simp only [systemOpB, LinearMap.comp_apply]
  congr 1
  funext i
  simp [LinearMap.sum_apply, extraCoeff_extraSum muIdx_injective]

/-- **Satz 18 of Fischer** [Fis18, §3 V, Satz 18, pp. 26–27], for the Hauptfaltungen and real
coefficients: if `A_{ij}, B_{ij}` is a reciprocal pair for `(F^{(i)})`, `(G^{(j)})` for every
`i ≤ h`, `j ≤ k`, the operations `A`, `B` of (26), (27) form a reciprocal pair for the Scharen
`(F)`, `(G)` in the `n + h + k` variables `x; λ; μ`, whose Faltungen are the Hauptfaltungen
(`fischerInner_extraSum`). -/
theorem systemOp_isFischerReciprocal {Fs : Fin h → Submodule ℝ (MvPolynomial (Fin n) ℝ)}
    {Gs : Fin k → Submodule ℝ (MvPolynomial (Fin n) ℝ)}
    {A B : Fin h → Fin k → Module.End ℝ (MvPolynomial (Fin n) ℝ)}
    (hAB : ∀ i j, IsFischerReciprocal (Fs i) (Gs j) (A i j) (B i j)) :
    IsFischerReciprocal (systemScharF (k := k) Fs) (systemScharG (h := h) Gs) (systemOpA A)
      (systemOpB B) := by
  refine ⟨fun P hP => ?_, fun Q hQ => ?_, fun P hP Q hQ => ?_⟩
  · obtain ⟨F, hF, rfl⟩ := mem_extraSchar.mp hP
    rw [systemOpA_extraSum]
    exact extraSum_mem_extraSchar fun j =>
      Submodule.sum_mem _ fun i _ => (hAB i j).1 _ (hF i)
  · obtain ⟨G, hG, rfl⟩ := mem_extraSchar.mp hQ
    rw [systemOpB_extraSum]
    exact extraSum_mem_extraSchar fun i =>
      Submodule.sum_mem _ fun j _ => (hAB i j).2.1 _ (hG j)
  · obtain ⟨F, hF, rfl⟩ := mem_extraSchar.mp hP
    obtain ⟨G, hG, rfl⟩ := mem_extraSchar.mp hQ
    rw [systemOpA_extraSum, systemOpB_extraSum, fischerInner_extraSum muIdx_injective,
      fischerInner_extraSum lamIdx_injective]
    simp_rw [fischerInner_sum_left, fischerInner_sum_right]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      (hAB i j).2.2 _ (hF i) _ (hG j)

end System

/-! ### §7 III, (61)–(62): the system realized by one pair of polar processes -/

section SystemPolar

variable {n h k : ℕ}

/-- **Fischer's (61)** [Fis18, §7 III, (61), p. 49], as the symbol of the first process (62):
from `f(ξ; μ; x; λ) = ∑_{i,j} f_{ij}(ξ; x) λᵢ μⱼ`, the polar process
`f(x; μ; ∂_x; ∂_λ) = ∑_{i,j} f_{ij}(x; ∂_x) μⱼ ∂_{λᵢ}` in the `n + h + k` variables; in the
library's encoding the letters `μⱼ` multiply (`Sum.inl`) and the `λᵢ` differentiate
(`Sum.inr`). -/
def systemPolarSymbol (f : Fin h → Fin k → MvPolynomial (Fin n ⊕ Fin n) ℝ) :
    MvPolynomial (Fin (n + (h + k)) ⊕ Fin (n + (h + k))) ℝ :=
  ∑ i, ∑ j, rename (Sum.map (Fin.castAdd (h + k)) (Fin.castAdd (h + k))) (f i j) *
    X (Sum.inl (Fin.natAdd n (muIdx j))) * X (Sum.inr (Fin.natAdd n (lamIdx i)))

theorem rename_sumComm_systemPolarSymbol (f : Fin h → Fin k → MvPolynomial (Fin n ⊕ Fin n) ℝ) :
    rename (Equiv.sumComm _ _) (systemPolarSymbol f) =
      ∑ i, ∑ j, rename (Sum.map (Fin.castAdd (h + k)) (Fin.castAdd (h + k)))
          (rename (Equiv.sumComm (Fin n) (Fin n)) (f i j)) *
        X (Sum.inr (Fin.natAdd n (muIdx j))) * X (Sum.inl (Fin.natAdd n (lamIdx i))) := by
  simp only [systemPolarSymbol, map_sum, map_mul, rename_X, rename_rename]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  congr 4
  funext x
  rcases x with a | a <;> rfl

/-- **(62), first process, on `(F)`** [Fis18, §7 III, (61)–(62), p. 49]:
`f(x; μ; ∂_x; ∂_λ) (∑ᵢ λᵢ Fᵢ) = ∑ⱼ μⱼ ∑ᵢ f_{ij}(x; ∂) Fᵢ`, the operation `A` of (26) for
`A_{ij} = f_{ij}(x; ∂)`. -/
theorem polarOperator_systemPolarSymbol_extraSum
    (f : Fin h → Fin k → MvPolynomial (Fin n ⊕ Fin n) ℝ) (F : Fin h → MvPolynomial (Fin n) ℝ) :
    polarOperator (systemPolarSymbol f) (extraSum lamIdx F) =
      extraSum muIdx fun j => ∑ i, polarOperator (f i j) (F i) := by
  rw [systemPolarSymbol, polarOperator_sum, LinearMap.sum_apply]
  simp_rw [polarOperator_sum, LinearMap.sum_apply, polarOperator_mul_X_inr,
    polarOperator_mul_X_inl, pderiv_extraSum lamIdx_injective,
    polarOperator_rename (Fin.castAdd_injective n (h + k))]
  rw [extraSum_apply]
  simp_rw [map_sum, Finset.mul_sum]
  exact Finset.sum_comm

/-- **(62), second process, on `(G)`** [Fis18, §7 III, (61)–(62), p. 49]:
`f(∂_x; ∂_μ; x; λ) (∑ⱼ μⱼ Gⱼ) = ∑ᵢ λᵢ ∑ⱼ f_{ij}(∂; x) Gⱼ`, the operation `B` of (27) for
`B_{ij} = f_{ij}(∂; x)`. -/
theorem polarOperator_systemPolarSymbol_transpose_extraSum
    (f : Fin h → Fin k → MvPolynomial (Fin n ⊕ Fin n) ℝ) (G : Fin k → MvPolynomial (Fin n) ℝ) :
    polarOperator (rename (Equiv.sumComm _ _) (systemPolarSymbol f)) (extraSum muIdx G) =
      extraSum lamIdx fun i => ∑ j, polarOperator (rename (Equiv.sumComm _ _) (f i j)) (G j) := by
  rw [rename_sumComm_systemPolarSymbol, polarOperator_sum, LinearMap.sum_apply]
  simp_rw [polarOperator_sum, LinearMap.sum_apply, polarOperator_mul_X_inl,
    polarOperator_mul_X_inr, pderiv_extraSum muIdx_injective,
    polarOperator_rename (Fin.castAdd_injective n (h + k))]
  rw [extraSum_apply]
  simp_rw [map_sum, Finset.mul_sum]

/-- **§7 III of Fischer** [Fis18, §7 III, (61)–(62), p. 49], with real coefficients: let
`f_{ij}(x; ∂)` and `f_{ij}(∂; x)` map `(F^{(i)})` into `(G^{(j)})` and back. On `(F)` and `(G)`
the reciprocal polar processes (62) built from (61) are the operations `A`, `B` of (26), (27)
for `A_{ij} = f_{ij}(x; ∂)`, `B_{ij} = f_{ij}(∂; x)`, and they form a reciprocal pair for
`(F)`, `(G)` and the Hauptfaltungen in the `n + h + k` variables, by Satz 24 there. Fischer's
case is `(F^{(i)}) = (G^{(j)}) = (Ω)`. -/
theorem systemPolarSymbol_isFischerReciprocal
    (f : Fin h → Fin k → MvPolynomial (Fin n ⊕ Fin n) ℝ)
    {Fs : Fin h → Submodule ℝ (MvPolynomial (Fin n) ℝ)}
    {Gs : Fin k → Submodule ℝ (MvPolynomial (Fin n) ℝ)}
    (hA : ∀ i j, ∀ F ∈ Fs i, polarOperator (f i j) F ∈ Gs j)
    (hB : ∀ i j, ∀ G ∈ Gs j, polarOperator (rename (Equiv.sumComm _ _) (f i j)) G ∈ Fs i) :
    IsFischerReciprocal (systemScharF (k := k) Fs) (systemScharG (h := h) Gs)
        (polarOperator (systemPolarSymbol f))
        (polarOperator (rename (Equiv.sumComm _ _) (systemPolarSymbol f))) ∧
      (∀ P ∈ systemScharF (k := k) Fs, polarOperator (systemPolarSymbol f) P =
        systemOpA (fun i j => polarOperator (f i j)) P) ∧
      ∀ Q ∈ systemScharG (h := h) Gs,
        polarOperator (rename (Equiv.sumComm _ _) (systemPolarSymbol f)) Q =
          systemOpB (fun i j => polarOperator (rename (Equiv.sumComm _ _) (f i j))) Q := by
  refine ⟨(isFischerReciprocal_polarOperator _).restrict le_top le_top
    (fun P hP => ?_) (fun Q hQ => ?_), fun P hP => ?_, fun Q hQ => ?_⟩
  · obtain ⟨F, hF, rfl⟩ := mem_extraSchar.mp hP
    rw [polarOperator_systemPolarSymbol_extraSum]
    exact extraSum_mem_extraSchar fun j =>
      Submodule.sum_mem _ fun i _ => hA i j _ (hF i)
  · obtain ⟨G, hG, rfl⟩ := mem_extraSchar.mp hQ
    rw [polarOperator_systemPolarSymbol_transpose_extraSum]
    exact extraSum_mem_extraSchar fun i =>
      Submodule.sum_mem _ fun j _ => hB i j _ (hG j)
  · obtain ⟨F, -, rfl⟩ := mem_extraSchar.mp hP
    rw [polarOperator_systemPolarSymbol_extraSum, systemOpA_extraSum]
  · obtain ⟨G, -, rfl⟩ := mem_extraSchar.mp hQ
    rw [polarOperator_systemPolarSymbol_transpose_extraSum, systemOpB_extraSum]

end SystemPolar

/-! ### §7 III, (63)–(64): the operations (41) of §4 V -/

section IdealPolar

variable {n k : ℕ}

/-- **Fischer's operation `A` of (41)** [Fis18, §4 V, (41), p. 32]:
`A F = μ₁ f₁(∂) F + ⋯ + μ_k f_k(∂) F`, from `(Ω)` in `n` variables to the functions of the
`n + k` variables `x; μ`. -/
def idealOpA (f : Fin k → MvPolynomial (Fin n) ℝ) :
    MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin (n + k)) ℝ :=
  extraSum id ∘ₗ LinearMap.pi fun j => fischerOperator n (f j)

/-- **Fischer's operation `B` of (41)** [Fis18, §4 V, (41), p. 32]:
`B (μ₁ G₁ + ⋯ + μ_k G_k) = f₁ G₁ + ⋯ + f_k G_k`, extended through the coefficients `Gⱼ` of
`μⱼ` (`extraCoeff`). -/
def idealOpB (f : Fin k → MvPolynomial (Fin n) ℝ) :
    MvPolynomial (Fin (n + k)) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ :=
  ∑ j, LinearMap.mulLeft ℝ (f j) ∘ₗ extraCoeff j

theorem idealOpA_apply (f : Fin k → MvPolynomial (Fin n) ℝ) (F : MvPolynomial (Fin n) ℝ) :
    idealOpA f F = extraSum id fun j => fischerOperator n (f j) F := rfl

theorem idealOpB_extraSum (f : Fin k → MvPolynomial (Fin n) ℝ)
    (G : Fin k → MvPolynomial (Fin n) ℝ) :
    idealOpB f (extraSum id G) = ∑ j, f j * G j := by
  simp only [idealOpB, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show extraCoeff j (extraSum id G) = G j from extraCoeff_extraSum Function.injective_id G j]

/-- **Fischer's (63)** [Fis18, §7 III, (63), p. 49], as the symbol of the first process (64):
from `f(μ; x) = μ₁ f₁(x) + ⋯ + μ_k f_k(x)`, the process `f(μ; ∂_x) = ∑ⱼ μⱼ fⱼ(∂)` in the
`n + k` variables. -/
def idealPolarSymbol (f : Fin k → MvPolynomial (Fin n) ℝ) :
    MvPolynomial (Fin (n + k) ⊕ Fin (n + k)) ℝ :=
  ∑ j, rename (Sum.inr ∘ Fin.castAdd k) (f j) * X (Sum.inl (Fin.natAdd n j))

/-- **(64), first process** [Fis18, §7 III, (63)–(64), p. 49]: on the functions of `x` alone,
`f(μ; ∂_x)` is the operation `A` of (41). -/
theorem polarOperator_idealPolarSymbol_rename (f : Fin k → MvPolynomial (Fin n) ℝ)
    (F : MvPolynomial (Fin n) ℝ) :
    polarOperator (idealPolarSymbol f) (rename (Fin.castAdd k) F) = idealOpA f F := by
  rw [idealPolarSymbol, polarOperator_sum, LinearMap.sum_apply, idealOpA_apply, extraSum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [polarOperator_mul_X_inl, ← rename_rename, polarOperator_rename_inr,
    fischerOperator_rename (Fin.castAdd_injective n k)]
  rfl

/-- **(64), second process** [Fis18, §7 III, (63)–(64), p. 49]: on `(G)`,
`f(∂_μ; x) (∑ⱼ μⱼ Gⱼ) = ∑ⱼ fⱼ(x) Gⱼ(x)`, the operation `B` of (41). -/
theorem polarOperator_idealPolarSymbol_transpose_extraSum (f : Fin k → MvPolynomial (Fin n) ℝ)
    (G : Fin k → MvPolynomial (Fin n) ℝ) :
    polarOperator (rename (Equiv.sumComm _ _) (idealPolarSymbol f)) (extraSum id G) =
      rename (Fin.castAdd k) (idealOpB f (extraSum id G)) := by
  rw [idealOpB_extraSum, idealPolarSymbol, map_sum, polarOperator_sum, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, rename_X, rename_rename, Equiv.sumComm_apply, Sum.swap_inl,
    polarOperator_mul_X_inr, show Fin.natAdd n j = Fin.natAdd n (id j) from rfl,
    pderiv_extraSum Function.injective_id,
    show (Sum.swap ∘ Sum.inr ∘ Fin.castAdd k : Fin n → Fin (n + k) ⊕ Fin (n + k)) =
      Sum.inl ∘ Fin.castAdd k from rfl,
    ← rename_rename, polarOperator_rename_inl, map_mul]

/-- The Schar `(G)` of §4 V: all `μ₁ G₁ + ⋯ + μ_k G_k`, `Gⱼ` in `(Gⱼ)` [Fis18, §4 V, p. 31;
§6 II, p. 39, as `(G*)`]. -/
abbrev idealSchar (Gs : Fin k → Submodule ℝ (MvPolynomial (Fin n) ℝ)) :
    Submodule ℝ (MvPolynomial (Fin (n + k)) ℝ) :=
  extraSchar id Gs

/-- **Satz 20 from Satz 24** [Fis18, §7 III, p. 49, last sentence; §4 V, Satz 20, p. 32]:
the processes (64) are a reciprocal pair for `(Ω)`, `(Ω)` in the `n + k` variables (Satz 24),
so by the transfer to subschars (§3 IV) for the functions of `x` alone and `(G)`; read back in
the `n` variables of `x`, the operations `A`, `B` of (41) form a reciprocal pair for `(Ω)`,
`(G)` and the Hauptfaltungen. -/
theorem idealOp_isFischerReciprocal (f : Fin k → MvPolynomial (Fin n) ℝ) :
    IsFischerReciprocal (LinearMap.range (rename (Fin.castAdd k) :
        MvPolynomial (Fin n) ℝ →ₐ[ℝ] MvPolynomial (Fin (n + k)) ℝ).toLinearMap)
        (idealSchar fun _ => ⊤) (polarOperator (idealPolarSymbol f))
        (polarOperator (rename (Equiv.sumComm _ _) (idealPolarSymbol f))) ∧
      IsFischerReciprocal ⊤ (idealSchar fun _ => ⊤) (idealOpA f) (idealOpB f) := by
  have h1 : IsFischerReciprocal (LinearMap.range (rename (Fin.castAdd k) :
        MvPolynomial (Fin n) ℝ →ₐ[ℝ] MvPolynomial (Fin (n + k)) ℝ).toLinearMap)
        (idealSchar fun _ => ⊤) (polarOperator (idealPolarSymbol f))
        (polarOperator (rename (Equiv.sumComm _ _) (idealPolarSymbol f))) := by
    refine (isFischerReciprocal_polarOperator _).restrict le_top le_top
      (fun P hP => ?_) (fun Q hQ => ?_)
    · obtain ⟨F, rfl⟩ := hP
      rw [AlgHom.toLinearMap_apply, polarOperator_idealPolarSymbol_rename, idealOpA_apply]
      exact extraSum_mem_extraSchar fun _ => Submodule.mem_top
    · obtain ⟨G, -, rfl⟩ := mem_extraSchar.mp hQ
      rw [polarOperator_idealPolarSymbol_transpose_extraSum]
      exact ⟨_, rfl⟩
  refine ⟨h1, fun _ _ => ?_, fun _ _ => Submodule.mem_top, fun F _ Q hQ => ?_⟩
  · rw [idealOpA_apply]
    exact extraSum_mem_extraSchar fun _ => Submodule.mem_top
  · obtain ⟨G, -, rfl⟩ := mem_extraSchar.mp hQ
    have := h1.2.2 (rename (Fin.castAdd k) F) ⟨F, rfl⟩ (extraSum id G)
      (extraSum_mem_extraSchar fun _ => Submodule.mem_top)
    rwa [polarOperator_idealPolarSymbol_rename, polarOperator_idealPolarSymbol_transpose_extraSum,
      fischerInner_rename (Fin.castAdd_injective n k)] at this

end IdealPolar

/-! ### §8 III: the isobaric case -/

section Isobaric

/-- Renaming the variables keeps a polynomial isobaric, for the pulled-back weights. -/
theorem isWeightedHomogeneous_rename_of_comp {σ τ : Type*} {c : σ → τ} {w : τ → ℝ}
    {φ : MvPolynomial σ ℝ} {m : ℝ} (hφ : φ.IsWeightedHomogeneous (w ∘ c) m) :
    (rename c φ).IsWeightedHomogeneous w m := by
  refine (mem_weightedHomogeneousSubmodule _ _ _ _).mp ?_
  rw [φ.as_sum, map_sum]
  refine Submodule.sum_mem _ fun d hd => ?_
  rw [rename_monomial, mem_weightedHomogeneousSubmodule]
  refine isWeightedHomogeneous_monomial _ _ _ ?_
  rw [← hφ (mem_support_iff.mp hd), Finsupp.weight_apply, Finsupp.weight_apply]
  exact Finsupp.sum_mapDomain_index (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)

/-- With the weights negated, an isobaric polynomial of weight `l` has weight `−l`. -/
theorem isWeightedHomogeneous_neg_weights {σ : Type*} {w : σ → ℝ} {φ : MvPolynomial σ ℝ}
    {m : ℝ} (hφ : φ.IsWeightedHomogeneous w m) :
    φ.IsWeightedHomogeneous (fun a => -w a) (-m) := by
  intro d hd
  rw [← hφ hd, Finsupp.weight_apply, Finsupp.weight_apply]
  simp [smul_neg, Finsupp.sum_neg]

variable {n r : ℕ} {ι : Type*} [Fintype ι]

/-- `∑ᵢ vᵢ Fᵢ` is isobaric of weight `s` when every `vᵢ Fᵢ` is. -/
theorem isWeightedHomogeneous_extraSum {W : Fin (n + r) → ℝ} {w : Fin n → ℝ}
    (hW : W ∘ Fin.castAdd r = w) {v : ι → Fin r} {F : ι → MvPolynomial (Fin n) ℝ} {a : ι → ℝ}
    {s : ℝ} (hF : ∀ i, (F i).IsWeightedHomogeneous w (a i))
    (hs : ∀ i, W (Fin.natAdd n (v i)) + a i = s) : (extraSum v F).IsWeightedHomogeneous W s := by
  refine (mem_weightedHomogeneousSubmodule _ _ _ _).mp ?_
  rw [extraSum_apply]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [mem_weightedHomogeneousSubmodule, ← hs i]
  exact (isWeightedHomogeneous_X ℝ W _).mul (isWeightedHomogeneous_rename_of_comp (hW ▸ hF i))

variable {h k : ℕ}

/-- The weights of §8 III [Fis18, §8 III, p. 51]: `h_a` on `x_a`, `s − sᵢ` on `λᵢ`, `t − tⱼ`
on `μⱼ`. -/
def systemWeights (w : Fin n → ℝ) (s : ℝ) (sv : Fin h → ℝ) (t : ℝ) (tv : Fin k → ℝ) :
    Fin (n + (h + k)) → ℝ :=
  Fin.addCases w (Fin.addCases (fun i => s - sv i) fun j => t - tv j)

theorem systemWeights_comp_castAdd (w : Fin n → ℝ) (s : ℝ) (sv : Fin h → ℝ) (t : ℝ)
    (tv : Fin k → ℝ) : systemWeights w s sv t tv ∘ Fin.castAdd (h + k) = w := by
  funext a
  simp [systemWeights]

theorem polarWeights_systemWeights_comp (w : Fin n → ℝ) (s : ℝ) (sv : Fin h → ℝ) (t : ℝ)
    (tv : Fin k → ℝ) :
    polarWeights (systemWeights w s sv t tv) ∘
        Sum.map (Fin.castAdd (h + k)) (Fin.castAdd (h + k)) = polarWeights w := by
  funext x
  rcases x with a | a <;> simp [polarWeights, systemWeights]

/-- **§8 III, the Scharen** [Fis18, §8 III, p. 51]: with `(F^{(i)})`, `(G^{(j)})` the isobaric
functions of weights `sᵢ`, `tⱼ` and the weights `s − sᵢ` on `λᵢ`, `t − tⱼ` on `μⱼ`, `(F)` and
`(G)` are isobaric Scharen of weights `s` and `t`. -/
theorem systemSchar_le_weightedHomogeneousSubmodule (w : Fin n → ℝ) (s : ℝ) (sv : Fin h → ℝ)
    (t : ℝ) (tv : Fin k → ℝ) :
    systemScharF (k := k) (fun i => weightedHomogeneousSubmodule ℝ w (sv i)) ≤
        weightedHomogeneousSubmodule ℝ (systemWeights w s sv t tv) s ∧
      systemScharG (h := h) (fun j => weightedHomogeneousSubmodule ℝ w (tv j)) ≤
        weightedHomogeneousSubmodule ℝ (systemWeights w s sv t tv) t := by
  refine ⟨fun P hP => ?_, fun P hP => ?_⟩ <;> obtain ⟨F, hF, rfl⟩ := mem_extraSchar.mp hP <;>
    exact isWeightedHomogeneous_extraSum (systemWeights_comp_castAdd w s sv t tv)
      (fun i => (mem_weightedHomogeneousSubmodule _ _ _ _).mp (hF i))
      fun i => by simp [systemWeights, lamIdx, muIdx]

/-- **§8 III, finiteness** [Fis18, §8 III, p. 51, "endliche Scharen"]: for positive weights
`h_a` and `s > sᵢ`, `t > tⱼ`, the Scharen `(F)`, `(G)` are finite-dimensional. -/
theorem finiteDimensional_systemSchar {w : Fin n → ℝ} (hw : ∀ a, 0 < w a) {s t : ℝ}
    {sv : Fin h → ℝ} {tv : Fin k → ℝ} (hs : ∀ i, sv i < s) (ht : ∀ j, tv j < t) :
    FiniteDimensional ℝ
        (systemScharF (k := k) fun i => weightedHomogeneousSubmodule ℝ w (sv i)) ∧
      FiniteDimensional ℝ
        (systemScharG (h := h) fun j => weightedHomogeneousSubmodule ℝ w (tv j)) := by
  have hW : ∀ a, 0 < systemWeights w s sv t tv a :=
    Fin.addCases (fun a => by simp [systemWeights, hw a])
      (Fin.addCases (fun i => by simp [systemWeights, hs i]) fun j => by simp [systemWeights, ht j])
  have := finiteDimensional_weightedHomogeneousSubmodule hW s
  have := finiteDimensional_weightedHomogeneousSubmodule hW t
  obtain ⟨hF, hG⟩ := systemSchar_le_weightedHomogeneousSubmodule (h := h) (k := k) w s sv t tv
  exact ⟨Submodule.finiteDimensional_of_le hF, Submodule.finiteDimensional_of_le hG⟩

/-- **§8 III, the processes** [Fis18, §8 III, p. 51]: if every `f_{ij}(x; ∂)` is isobaric of
weight `tⱼ − sᵢ`, that is `f_{ij}(∂; x)` of weight `l_{ij} = sᵢ − tⱼ`, the first process (62)
is isobaric of weight `t − s`, and the second of weight `s − t`. -/
theorem isWeightedHomogeneous_systemPolarSymbol {w : Fin n → ℝ} {s t : ℝ} {sv : Fin h → ℝ}
    {tv : Fin k → ℝ} {f : Fin h → Fin k → MvPolynomial (Fin n ⊕ Fin n) ℝ}
    (hf : ∀ i j, (f i j).IsWeightedHomogeneous (polarWeights w) (tv j - sv i)) :
    (systemPolarSymbol f).IsWeightedHomogeneous (polarWeights (systemWeights w s sv t tv)) (t - s) ∧
      (rename (Equiv.sumComm _ _) (systemPolarSymbol f)).IsWeightedHomogeneous
        (polarWeights (systemWeights w s sv t tv)) (s - t) := by
  have h1 : (systemPolarSymbol f).IsWeightedHomogeneous
      (polarWeights (systemWeights w s sv t tv)) (t - s) := by
    refine (mem_weightedHomogeneousSubmodule _ _ _ _).mp
      (Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => ?_)
    rw [mem_weightedHomogeneousSubmodule]
    have hr := isWeightedHomogeneous_rename_of_comp (c := Sum.map (Fin.castAdd (h + k))
      (Fin.castAdd (h + k))) ((polarWeights_systemWeights_comp w s sv t tv).symm ▸ hf i j)
    convert (hr.mul (isWeightedHomogeneous_X ℝ _ _)).mul (isWeightedHomogeneous_X ℝ _ _) using 1
    simp [polarWeights, systemWeights, muIdx, lamIdx]
  refine ⟨h1, ?_⟩
  convert h1.rename_sumComm using 1
  ring

/-- **§8 III of Fischer** [Fis18, §8 III, pp. 51–52], with real coefficients: let
`f_{ij}(x; ∂)` be isobaric of weight `tⱼ − sᵢ` (so `f_{ij}(∂; x)` of weight
`l_{ij} = sᵢ − tⱼ`), `(F^{(i)})`, `(G^{(j)})` the isobaric functions of weights `sᵢ`, `tⱼ`.
By §3 V and §7 III the processes (62) are a reciprocal pair for `(F)`, `(G)` in the
`n + h + k` variables and the Hauptfaltungen (`systemPolarSymbol_isFischerReciprocal`); with the
weights `s − sᵢ` on `λᵢ` and `t − tⱼ` on `μⱼ`, `(F)` and `(G)` are isobaric Scharen of weights
`s`, `t` and the processes isobaric of weights `t − s`, `s − t`; for positive weights they are
finite (`finiteDimensional_systemSchar`). -/
theorem isobaricSystem_isFischerReciprocal {w : Fin n → ℝ} (s t : ℝ) {sv : Fin h → ℝ}
    {tv : Fin k → ℝ} {f : Fin h → Fin k → MvPolynomial (Fin n ⊕ Fin n) ℝ}
    (hf : ∀ i j, (f i j).IsWeightedHomogeneous (polarWeights w) (tv j - sv i)) :
    IsFischerReciprocal
        (systemScharF (k := k) fun i => weightedHomogeneousSubmodule ℝ w (sv i))
        (systemScharG (h := h) fun j => weightedHomogeneousSubmodule ℝ w (tv j))
        (polarOperator (systemPolarSymbol f))
        (polarOperator (rename (Equiv.sumComm _ _) (systemPolarSymbol f))) ∧
      systemScharF (k := k) (fun i => weightedHomogeneousSubmodule ℝ w (sv i)) ≤
        weightedHomogeneousSubmodule ℝ (systemWeights w s sv t tv) s ∧
      systemScharG (h := h) (fun j => weightedHomogeneousSubmodule ℝ w (tv j)) ≤
        weightedHomogeneousSubmodule ℝ (systemWeights w s sv t tv) t ∧
      (systemPolarSymbol f).IsWeightedHomogeneous (polarWeights (systemWeights w s sv t tv))
        (t - s) ∧
      (rename (Equiv.sumComm _ _) (systemPolarSymbol f)).IsWeightedHomogeneous
        (polarWeights (systemWeights w s sv t tv)) (s - t) := by
  refine ⟨(systemPolarSymbol_isFischerReciprocal f (fun i j F hF => ?_) (fun i j G hG => ?_)).1,
    systemSchar_le_weightedHomogeneousSubmodule w s sv t tv |>.1,
    systemSchar_le_weightedHomogeneousSubmodule w s sv t tv |>.2,
    isWeightedHomogeneous_systemPolarSymbol hf⟩
  · rw [mem_weightedHomogeneousSubmodule] at hF ⊢
    have := (hf i j).polarOperator hF
    rwa [add_sub_cancel] at this
  · rw [mem_weightedHomogeneousSubmodule] at hG ⊢
    have := (hf i j).rename_sumComm.polarOperator hG
    rwa [neg_sub, add_sub_cancel] at this

/-- The weights of §8 III for (63)–(64) [Fis18, §8 III, pp. 51–52]: `h_a` on `x_a`, `lⱼ + 1` on
`μⱼ`. -/
def idealWeights (w : Fin n → ℝ) (l : Fin k → ℝ) : Fin (n + k) → ℝ :=
  Fin.addCases w fun j => l j + 1

/-- `(G*)` is isobaric of weight `s + 1` for the weights `lⱼ + 1` on `μⱼ`. -/
private theorem idealSchar_le_weightedHomogeneousSubmodule {w : Fin n → ℝ} {l : Fin k → ℝ}
    (s : ℝ) : idealSchar (fun j => weightedHomogeneousSubmodule ℝ w (s - l j)) ≤
      weightedHomogeneousSubmodule ℝ (idealWeights w l) (s + 1) := by
  intro Q hQ
  obtain ⟨G, hG, rfl⟩ := mem_extraSchar.mp hQ
  exact isWeightedHomogeneous_extraSum (w := w) (by funext a; simp [idealWeights])
    (fun j => (mem_weightedHomogeneousSubmodule _ _ _ _).mp (hG j))
    fun j => by simp [idealWeights]; ring

/-- **§8 III, (63)–(64)** [Fis18, §8 III, pp. 51–52], with real coefficients: for `fⱼ`
isobaric of weights `lⱼ`, `(F)` the isobaric functions of weight `s`, and the weights `lⱼ + 1`
on `μⱼ`, the Schar `(G*)` of the `∑ⱼ μⱼ Gⱼ`, `Gⱼ` of weight `s − lⱼ`, is isobaric of weight
`s + 1`; the processes (64) are isobaric of weights `1`, `−1`, and on the functions of weight
`s` of `x` alone and `(G*)` they form a reciprocal pair: §6 II falls under Satz 25 by the
transfer of §3 IV to subschars. For positive weights and `lⱼ ≥ 0`, `(G*)` is finite. -/
theorem isobaricIdeal_isFischerReciprocal {w : Fin n → ℝ} {l : Fin k → ℝ}
    {f : Fin k → MvPolynomial (Fin n) ℝ} (hf : ∀ j, (f j).IsWeightedHomogeneous w (l j)) (s : ℝ) :
    IsFischerReciprocal ((weightedHomogeneousSubmodule ℝ w s).map (rename (Fin.castAdd k) :
        MvPolynomial (Fin n) ℝ →ₐ[ℝ] MvPolynomial (Fin (n + k)) ℝ).toLinearMap)
        (idealSchar fun j => weightedHomogeneousSubmodule ℝ w (s - l j))
        (polarOperator (idealPolarSymbol f))
        (polarOperator (rename (Equiv.sumComm _ _) (idealPolarSymbol f))) ∧
      idealSchar (fun j => weightedHomogeneousSubmodule ℝ w (s - l j)) ≤
        weightedHomogeneousSubmodule ℝ (idealWeights w l) (s + 1) ∧
      (idealPolarSymbol f).IsWeightedHomogeneous (polarWeights (idealWeights w l)) 1 ∧
      (rename (Equiv.sumComm _ _) (idealPolarSymbol f)).IsWeightedHomogeneous
        (polarWeights (idealWeights w l)) (-1) := by
  have hsym : (idealPolarSymbol f).IsWeightedHomogeneous (polarWeights (idealWeights w l)) 1 := by
    refine (mem_weightedHomogeneousSubmodule _ _ _ _).mp (Submodule.sum_mem _ fun j _ => ?_)
    rw [mem_weightedHomogeneousSubmodule]
    have hc : polarWeights (idealWeights w l) ∘ (Sum.inr ∘ Fin.castAdd k) = fun a => -w a := by
      funext a; simp [polarWeights, idealWeights]
    have hr := isWeightedHomogeneous_rename_of_comp (c := Sum.inr ∘ Fin.castAdd k)
      (hc.symm ▸ isWeightedHomogeneous_neg_weights (hf j))
    convert hr.mul (isWeightedHomogeneous_X ℝ _ _) using 1
    simp [polarWeights, idealWeights]
  refine ⟨(isFischerReciprocal_polarOperator _).restrict le_top le_top
    (fun P hP => ?_) (fun Q hQ => ?_), idealSchar_le_weightedHomogeneousSubmodule s, hsym, ?_⟩
  · obtain ⟨F, hF, rfl⟩ := Submodule.mem_map.mp hP
    rw [AlgHom.toLinearMap_apply, polarOperator_idealPolarSymbol_rename, idealOpA_apply]
    refine extraSum_mem_extraSchar fun j => ?_
    rw [mem_weightedHomogeneousSubmodule] at hF ⊢
    exact (hf j).fischerOperator hF
  · obtain ⟨G, hG, rfl⟩ := mem_extraSchar.mp hQ
    rw [polarOperator_idealPolarSymbol_transpose_extraSum, idealOpB_extraSum]
    refine Submodule.mem_map_of_mem (Submodule.sum_mem _ fun j _ => ?_)
    have hGj := (mem_weightedHomogeneousSubmodule _ _ _ _).mp (hG j)
    rw [mem_weightedHomogeneousSubmodule]
    convert (hf j).mul hGj using 1
    ring
  · convert hsym.rename_sumComm using 1

/-- **§8 III, (63)–(64), finiteness** [Fis18, §8 III, pp. 51–52]: for `h_a > 0` and
`lⱼ ≥ 0`, so that the weights `lⱼ + 1` of the `μⱼ` are positive, `(G*)` is finite. -/
theorem finiteDimensional_idealSchar {w : Fin n → ℝ} (hw : ∀ a, 0 < w a) {l : Fin k → ℝ}
    (hl : ∀ j, 0 ≤ l j) (s : ℝ) :
    FiniteDimensional ℝ (idealSchar fun j => weightedHomogeneousSubmodule ℝ w (s - l j)) := by
  have hW : ∀ a, 0 < idealWeights w l a := by
    refine Fin.addCases (fun a => by simp [idealWeights, hw a]) fun j => ?_
    simp only [idealWeights, Fin.addCases_right]
    linarith [hl j]
  have := finiteDimensional_weightedHomogeneousSubmodule hW (s + 1)
  exact Submodule.finiteDimensional_of_le (idealSchar_le_weightedHomogeneousSubmodule s)

end Isobaric

end ClassicalAnalysis
