/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.DiracWeyl.HermitianMonogenicSplitting
public import ClassicalAnalysis.Algebra.WittIdempotent
public import Mathlib.Data.Nat.Choose.Cast

/-!
# Dimensions of the Hermitean pieces with values in a spinor space

[BDS10, §7]: on `ℂ[z, zᶜ] ⊗ A` with Clifford generators `𝔊` in `A` and an idempotent `I` of `A`,
the `S`-valued polynomials are those fixed by the right multiplication by `I` (`hSpinorVal`), and
`S^{(v)}` is the part of `S = A I` where `β = ∑ⱼ 𝔣ⱼ†𝔣ⱼ` acts as `n − v` (`spinorPart`).

* `finrank_eqLocus_map`: the fixed space of `p ⊗ q`, `p`, `q` projections, has dimension
  `rank p · rank q`;
* `finrank_hzBihom`: the polynomials of bidegree `(a, b)` have dimension `D_a D_b`,
  `D_a = C(n + a − 1, a)`;
* `finrank_hPolySpinS`: **`dim P^{(v)}_{a,b} = D_a D_b dim S^{(v)}`**;
* `finrank_hHarmSpinS`: **`dim H^{(v)}_{a,b} = (D_a D_b − D_{a−1} D_{b−1}) dim S^{(v)}`** for
  `n ≥ 1`, from `P^{(v)}_{a,b} = H^{(v)}_{a,b} ⊕ |z|² P^{(v)}_{a−1,b−1}`;
* `finrank_hHarmSpinS_eq_sum`: **(13) corrected**, `h^{(v)}_{a,b} = m^{(v)}_{a,b} +
  m^{(v−1)}_{a−1,b} + m^{(v+1)}_{a,b−1} + m^{(v)}_{a−1,b−1}`, the last term dropped when
  `b − 1 + v = 0` or `a − 1 + n − v = 0`, from (8) and the injectivity of its four maps;
* `finrank_hMonSpinS_eq_closedForm`: for `dim S^{(v)} = C(n, v)`, **the closed form**
  `m^{(v)}_{a,b} = (a + b + n)/(a + n − v) · C(b + v − 1, b) C(b + n − 1, n − v − 1) C(a + n − 1, a)`
  for `0 < v < n`, `m^{(0)}_{a,0} = D_a`, `m^{(n)}_{0,b} = D_b`, by induction on `a + b` through (13).

Clifford-free. See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MvPolynomial TensorProduct

namespace ClassicalAnalysis

/-! ## Linear algebra -/

section LinAlg

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- **The fixed space of a tensor product of projections**: for retractions `rP : V → P`,
`rQ : W → Q`, the vectors fixed by `p ⊗ q` (`p = ι ∘ rP`, `q = ι ∘ rQ`) are `P ⊗ Q`, of dimension
`dim P · dim Q`. -/
theorem finrank_eqLocus_map {P : Submodule K V} {Q : Submodule K W} (rP : V →ₗ[K] P)
    (rQ : W →ₗ[K] Q) (hP : ∀ x : P, rP x = x) (hQ : ∀ x : Q, rQ x = x) :
    Module.finrank K (LinearMap.eqLocus (TensorProduct.map (P.subtype ∘ₗ rP) (Q.subtype ∘ₗ rQ))
      LinearMap.id) = Module.finrank K P * Module.finrank K Q := by
  have heq : LinearMap.eqLocus (TensorProduct.map (P.subtype ∘ₗ rP) (Q.subtype ∘ₗ rQ))
      LinearMap.id = LinearMap.range (TensorProduct.map P.subtype Q.subtype) := by
    ext x
    constructor
    · intro hx
      refine ⟨TensorProduct.map rP rQ x, ?_⟩
      rw [← LinearMap.comp_apply, ← TensorProduct.map_comp]
      exact hx
    · rintro ⟨y, rfl⟩
      change TensorProduct.map _ _ (TensorProduct.map _ _ y) = TensorProduct.map _ _ y
      rw [← LinearMap.comp_apply, ← TensorProduct.map_comp]
      congr 2 <;> ext x <;> simp [hP, hQ]
  rw [heq, LinearMap.finrank_range_of_inj (TensorProduct.map_injective_of_flat_flat _ _
    P.injective_subtype Q.injective_subtype), Module.finrank_tensorProduct]

/-- `dim f(U) = dim U` when `g ∘ f` is the identity on `U`. -/
private theorem finrank_map_of_leftInverse {U : Submodule K V} [FiniteDimensional K U] (f : V →ₗ[K] W)
    (g : W →ₗ[K] V) (h : ∀ x ∈ U, g (f x) = x) :
    Module.finrank K (U.map f) = Module.finrank K U := by
  refine le_antisymm (Submodule.finrank_map_le f U) ?_
  have hU : (U.map f).map g = U := by
    ext x
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      rw [h y hy]; exact hy
    · intro hx
      exact ⟨f x, ⟨x, hx, rfl⟩, h x hx⟩
  calc Module.finrank K U = Module.finrank K ((U.map f).map g) := by rw [hU]
    _ ≤ _ := Submodule.finrank_map_le g _

/-- A projection `P` restricts a sum of `P`-stable submodules piece by piece. -/
private theorem sup_inf_range_of_stable {P : Module.End K V} (hP : P * P = P) {U₁ U₂ : Submodule K V}
    (h₁ : ∀ x ∈ U₁, P x ∈ U₁) (h₂ : ∀ x ∈ U₂, P x ∈ U₂) :
    (U₁ ⊔ U₂) ⊓ LinearMap.range P = U₁ ⊓ LinearMap.range P ⊔ U₂ ⊓ LinearMap.range P := by
  refine le_antisymm (fun x hx => ?_) (sup_le (inf_le_inf_right _ le_sup_left)
    (inf_le_inf_right _ le_sup_right))
  obtain ⟨hx, y, rfl⟩ := hx
  have hPP : ∀ z, P (P z) = P z := fun z => LinearMap.congr_fun hP z
  obtain ⟨u₁, hu₁, u₂, hu₂, e⟩ := Submodule.mem_sup.1 hx
  have : P y = P u₁ + P u₂ := by rw [← map_add, e, hPP]
  rw [this]
  exact Submodule.add_mem_sup ⟨h₁ _ hu₁, u₁, rfl⟩ ⟨h₂ _ hu₂, u₂, rfl⟩

/-- An operator commuting with a projection `P` maps the `P`-part of a `P`-stable submodule onto
the `P`-part of its image. -/
private theorem map_inf_range_of_commute {P T : Module.End K V} (hP : P * P = P) (hT : Commute P T)
    {U : Submodule K V} (hU : ∀ x ∈ U, P x ∈ U) :
    U.map T ⊓ LinearMap.range P = (U ⊓ LinearMap.range P).map T := by
  have hPP : ∀ z, P (P z) = P z := fun z => LinearMap.congr_fun hP z
  have hPT : ∀ z, P (T z) = T (P z) := fun z => LinearMap.congr_fun hT.eq z
  refine le_antisymm (fun x hx => ?_) ?_
  · obtain ⟨⟨u, hu, rfl⟩, y, hy⟩ := hx
    refine ⟨P u, ⟨hU u hu, u, rfl⟩, ?_⟩
    rw [← hPT, ← hy, hPP]
  · rintro _ ⟨u, ⟨hu, y, rfl⟩, rfl⟩
    exact ⟨⟨P y, hu, rfl⟩, T y, hPT y⟩

/-- Two independent submodules: the dimension of their sum is the sum of the dimensions. -/
theorem finrank_sup_of_disjoint {U₁ U₂ : Submodule K V} [FiniteDimensional K U₁]
    [FiniteDimensional K U₂] (h : Disjoint U₁ U₂) :
    Module.finrank K ↥(U₁ ⊔ U₂) = Module.finrank K U₁ + Module.finrank K U₂ := by
  have := Submodule.finrank_sup_add_finrank_inf_eq U₁ U₂
  rw [h.eq_bot, finrank_bot, add_zero] at this
  exact this

end LinAlg


/-! ## The polynomials of bidegree `(a, b)` -/

section Bihom

variable {n : ℕ}

/-- The exponents of bidegree `(a, b)`. -/
def bihomExps (n a b : ℕ) : Set (Fin (n + n) →₀ ℕ) := {μ | degZ μ = a ∧ degZc μ = b}

/-- **`ℂ[z, zᶜ]_{a,b}`**: the polynomials of bidegree `(a, b)`. -/
def hzBihom (n a b : ℕ) : Submodule ℂ (HZPoly n) := restrictSupport ℂ (bihomExps n a b)

/-- The projection of `ℂ[z, zᶜ]` onto `ℂ[z, zᶜ]_{a,b}`, keeping the monomials of bidegree
`(a, b)`. -/
def hzBihomProj (n a b : ℕ) : HZPoly n →ₗ[ℂ] HZPoly n :=
  (basisMonomials (Fin (n + n)) ℂ).constr ℂ fun μ =>
    if degZ μ = a ∧ degZc μ = b then monomial μ 1 else 0

theorem hzBihomProj_monomial (a b : ℕ) (μ : Fin (n + n) →₀ ℕ) :
    hzBihomProj n a b (monomial μ 1) =
      if degZ μ = a ∧ degZc μ = b then monomial μ 1 else 0 := by
  have : (monomial μ 1 : HZPoly n) = basisMonomials (Fin (n + n)) ℂ μ := by
    rw [coe_basisMonomials]
  rw [this, hzBihomProj, Module.Basis.constr_basis, ← this]

theorem hzBihomProj_mem (a b : ℕ) (p : HZPoly n) : hzBihomProj n a b p ∈ hzBihom n a b := by
  have : LinearMap.range (hzBihomProj n a b) ≤ hzBihom n a b := by
    rw [hzBihomProj, Module.Basis.constr_range, Submodule.span_le]
    rintro _ ⟨μ, rfl⟩
    simp only [SetLike.mem_coe]
    split_ifs with h
    · exact (monomial_mem_restrictSupport ℂ).2 (Or.inl h)
    · exact zero_mem _
  exact this ⟨p, rfl⟩

theorem hzBihomProj_of_mem {a b : ℕ} {p : HZPoly n} (hp : p ∈ hzBihom n a b) :
    hzBihomProj n a b p = p := by
  rw [hzBihom, restrictSupport_eq_span] at hp
  induction hp using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨μ, hμ, rfl⟩ := hx
    rw [hzBihomProj_monomial, ite_eq_left (show degZ μ = a ∧ degZc μ = b from hμ)]
  | zero => rw [map_zero]
  | add x y _ _ hx hy => rw [map_add, hx, hy]
  | smul c x _ hx => rw [map_smul, hx]

/-- The retraction onto `ℂ[z, zᶜ]_{a,b}`. -/
private def hzBihomRetract (n a b : ℕ) : HZPoly n →ₗ[ℂ] hzBihom n a b :=
  (hzBihomProj n a b).codRestrict _ (hzBihomProj_mem a b)

private theorem hzBihomRetract_of_mem (a b : ℕ) (p : hzBihom n a b) : hzBihomRetract n a b p = p :=
  Subtype.ext (hzBihomProj_of_mem p.2)

private theorem subtype_comp_hzBihomRetract (a b : ℕ) :
    (hzBihom n a b).subtype ∘ₗ hzBihomRetract n a b = hzBihomProj n a b := rfl

/-- The exponents of degree `d` in `n` variables are the elements of `Sym (Fin n) d`. -/
private def degreeEquivSym (n d : ℕ) : {α : Fin n →₀ ℕ // α.degree = d} ≃ Sym (Fin n) d :=
  (Equiv.subtypeEquiv (Equiv.refl _) (fun a => by
    change a.degree = d ↔ a.sum (fun _ => id) = d
    simp [Finsupp.degree_apply, Finsupp.sum])).trans (Sym.equivNatSum (Fin n) d).symm

/-- An exponent on `Fin (n + n)` is a pair of exponents on `Fin n`, those of `z` and of `zᶜ`. -/
private def expSplit (n : ℕ) : (Fin (n + n) →₀ ℕ) ≃ (Fin n →₀ ℕ) × (Fin n →₀ ℕ) :=
  Finsupp.equivFunOnFinite.trans ((Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl ℕ)).trans
    ((Equiv.sumArrowEquivProdArrow _ _ _).trans
      (Equiv.prodCongr Finsupp.equivFunOnFinite.symm Finsupp.equivFunOnFinite.symm)))

private theorem expSplit_fst_degree (μ : Fin (n + n) →₀ ℕ) : (expSplit n μ).1.degree = degZ μ := by
  rw [Finsupp.degree_eq_sum, degZ]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [expSplit, Equiv.sumArrowEquivProdArrow, Equiv.arrowCongr]

private theorem expSplit_snd_degree (μ : Fin (n + n) →₀ ℕ) : (expSplit n μ).2.degree = degZc μ := by
  rw [Finsupp.degree_eq_sum, degZc]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [expSplit, Equiv.sumArrowEquivProdArrow, Equiv.arrowCongr]

/-- The exponents of bidegree `(a, b)` are pairs of exponents of degrees `a` and `b`. -/
private def bihomExpsEquiv (n a b : ℕ) : bihomExps n a b ≃ Sym (Fin n) a × Sym (Fin n) b :=
  ((Equiv.subtypeEquiv (expSplit n) (fun μ => by
      simp only [bihomExps, Set.mem_ofPred_eq, expSplit_fst_degree, expSplit_snd_degree])).trans
    Equiv.subtypeProdEquivProd).trans ((degreeEquivSym n a).prodCongr (degreeEquivSym n b))

instance (a b : ℕ) : Finite (bihomExps n a b) := Finite.of_equiv _ (bihomExpsEquiv n a b).symm

instance (a b : ℕ) : FiniteDimensional ℂ (hzBihom n a b) :=
  Module.Finite.of_basis (basisRestrictSupport ℂ (bihomExps n a b))

/-- **`dim ℂ[z, zᶜ]_{a,b} = D_a D_b`**, `D_a = C(n + a − 1, a)`. -/
theorem finrank_hzBihom (a b : ℕ) :
    Module.finrank ℂ (hzBihom n a b) = (n + a - 1).choose a * (n + b - 1).choose b := by
  unfold hzBihom
  rw [Module.finrank_eq_nat_card_basis (basisRestrictSupport ℂ (bihomExps n a b)),
    Nat.card_congr (bihomExpsEquiv n a b), Nat.card_prod, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Sym.card_sym_eq_choose, Sym.card_sym_eq_choose, Fintype.card_fin]

end Bihom


/-! ## The spinor parts `S^{(v)}` -/

namespace CliffordGens

variable {A : Type*} [Ring A] [Algebra ℂ A] {n : ℕ} (𝔊 : CliffordGens A (n + n))

theorem wittDagger_mul_witt_idem (j : Fin n) :
    𝔊.wittDagger j * 𝔊.witt j * (𝔊.wittDagger j * 𝔊.witt j) = 𝔊.wittDagger j * 𝔊.witt j := by
  have e : 𝔊.witt j * 𝔊.wittDagger j = 1 - 𝔊.wittDagger j * 𝔊.witt j := by
    have h := 𝔊.witt_mul_wittDagger_add j j
    simp only [↓reduceIte] at h
    exact eq_sub_of_add_eq h
  calc 𝔊.wittDagger j * 𝔊.witt j * (𝔊.wittDagger j * 𝔊.witt j)
      = 𝔊.wittDagger j * (𝔊.witt j * 𝔊.wittDagger j) * 𝔊.witt j := by noncomm_ring
    _ = _ := by
      rw [e]
      simp only [mul_sub, sub_mul, mul_one, mul_assoc, 𝔊.witt_mul_self, mul_zero, sub_zero]

theorem commute_wittDagger_mul_witt (j k : Fin n) :
    Commute (𝔊.wittDagger j * 𝔊.witt j) (𝔊.wittDagger k * 𝔊.witt k) := by
  rcases eq_or_ne j k with rfl | hjk
  · exact Commute.refl _
  have hA : 𝔊.witt j * 𝔊.wittDagger k = -(𝔊.wittDagger k * 𝔊.witt j) := by
    rw [← sub_eq_zero, sub_neg_eq_add, 𝔊.witt_mul_wittDagger_add j k]; simp [hjk]
  have hD : 𝔊.wittDagger j * 𝔊.witt k = -(𝔊.witt k * 𝔊.wittDagger j) := by
    rw [← sub_eq_zero, sub_neg_eq_add, add_comm, 𝔊.witt_mul_wittDagger_add k j]; simp [hjk.symm]
  calc 𝔊.wittDagger j * 𝔊.witt j * (𝔊.wittDagger k * 𝔊.witt k)
      = 𝔊.wittDagger j * (𝔊.witt j * 𝔊.wittDagger k) * 𝔊.witt k := by noncomm_ring
    _ = -(𝔊.wittDagger j * 𝔊.wittDagger k * (𝔊.witt j * 𝔊.witt k)) := by rw [hA]; noncomm_ring
    _ = -(𝔊.wittDagger k * (𝔊.wittDagger j * 𝔊.witt k) * 𝔊.witt j) := by
        rw [𝔊.wittDagger_mul_wittDagger, 𝔊.witt_mul_witt]; noncomm_ring
    _ = _ := by rw [hD]; noncomm_ring

/-- **`β = ∑ⱼ 𝔣ⱼ†𝔣ⱼ` has the eigenvalues `0, …, n`** in `A`. -/
private theorem aeval_spinElt_nodal :
    Polynomial.aeval 𝔊.spinElt
      (Lagrange.nodal (Finset.range (n + 1)) fun i : ℕ => (i : ℂ)) = 0 := by
  classical
  have := aeval_sum_idem_nodal (fun j => 𝔊.wittDagger j * 𝔊.witt j) 𝔊.wittDagger_mul_witt_idem
    𝔊.commute_wittDagger_mul_witt Finset.univ
  rwa [Finset.card_univ, Fintype.card_fin] at this

end CliffordGens

section Spinor

variable {A : Type*} [Ring A] [Algebra ℂ A] {n : ℕ} (𝔊 : CliffordGens A (n + n)) (I : A)

/-- **`S^{(v)}`**: the part of the spinor space `S = A I` where `β = ∑ⱼ 𝔣ⱼ†𝔣ⱼ` acts as `n − v`. -/
def spinorPart (v : ℤ) : Submodule ℂ A :=
  LinearMap.range (LinearMap.mulRight ℂ I) ⊓
    Module.End.eigenspace (LinearMap.mulLeft ℂ 𝔊.spinElt) ((n : ℂ) - v)

/-- The Lagrange polynomial of the node `n − v` among `0, …, n`. -/
def spinLagrange (n : ℕ) (v : ℤ) : Polynomial ℂ :=
  Lagrange.basis (Finset.range (n + 1)) (fun i : ℕ => (i : ℂ)) (n - v).toNat

/-- **The projection onto `S^{(v)}`**: `x ↦ L(β) x I`, `L` the Lagrange polynomial of `n − v`. -/
def spinorProj (v : ℤ) : A →ₗ[ℂ] A :=
  LinearMap.mulLeft ℂ (Polynomial.aeval 𝔊.spinElt (spinLagrange n v)) ∘ₗ LinearMap.mulRight ℂ I

variable {𝔊 I}

private theorem spinorProj_apply (v : ℤ) (x : A) :
    spinorProj 𝔊 I v x = Polynomial.aeval 𝔊.spinElt (spinLagrange n v) * x * I := by
  simp [spinorProj, mul_assoc]

private theorem spinElt_mul_spinorProj {v : ℤ} (hv0 : 0 ≤ v) (hvn : v ≤ n) (x : A) :
    𝔊.spinElt * spinorProj 𝔊 I v x = ((n : ℂ) - v) • spinorProj 𝔊 I v x := by
  classical
  have hi : (n - v).toNat ∈ Finset.range (n + 1) := Finset.mem_range.2 (by omega)
  have hμ : (((n - v).toNat : ℕ) : ℂ) = (n : ℂ) - v := by
    have : (((n - v).toNat : ℕ) : ℤ) = n - v := Int.toNat_of_nonneg (by omega)
    exact_mod_cast this
  have key : (Polynomial.X - Polynomial.C (((n - v).toNat : ℕ) : ℂ)) * spinLagrange n v =
      Polynomial.C (Lagrange.nodalWeight (Finset.range (n + 1)) (fun i : ℕ => (i : ℂ))
        (n - v).toNat) * Lagrange.nodal (Finset.range (n + 1)) fun i : ℕ => (i : ℂ) := by
    rw [spinLagrange, Lagrange.basis_eq_prod_sub_inv_mul_nodal_div hi, mul_left_comm,
      EuclideanDomain.mul_div_cancel' (Polynomial.X_sub_C_ne_zero _)
        (Lagrange.X_sub_C_dvd_nodal _ hi)]
  have := congrArg (Polynomial.aeval 𝔊.spinElt) key
  rw [map_mul, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, Polynomial.aeval_C,
    𝔊.aeval_spinElt_nodal, mul_zero, hμ, Algebra.algebraMap_eq_smul_one, sub_mul, smul_mul_assoc,
    one_mul] at this
  rw [spinorProj_apply, ← sub_eq_zero]
  calc 𝔊.spinElt * (Polynomial.aeval 𝔊.spinElt (spinLagrange n v) * x * I) -
        ((n : ℂ) - v) • (Polynomial.aeval 𝔊.spinElt (spinLagrange n v) * x * I)
      = (𝔊.spinElt * Polynomial.aeval 𝔊.spinElt (spinLagrange n v) -
          ((n : ℂ) - v) • Polynomial.aeval 𝔊.spinElt (spinLagrange n v)) * x * I := by
        rw [sub_mul, sub_mul, smul_mul_assoc, smul_mul_assoc, mul_assoc, mul_assoc, mul_assoc]
    _ = 0 := by rw [this, zero_mul, zero_mul]

end Spinor


section Spinor2

variable {A : Type*} [Ring A] [Algebra ℂ A] {n : ℕ} {𝔊 : CliffordGens A (n + n)} {I : A}

private theorem spinorProj_mem {v : ℤ} (hv0 : 0 ≤ v) (hvn : v ≤ n) (x : A) :
    spinorProj 𝔊 I v x ∈ spinorPart 𝔊 I v := by
  refine ⟨⟨Polynomial.aeval 𝔊.spinElt (spinLagrange n v) * x, ?_⟩, ?_⟩
  · simp [spinorProj_apply]
  · rw [SetLike.mem_coe, Module.End.mem_eigenspace_iff, LinearMap.mulLeft_apply]
    exact spinElt_mul_spinorProj hv0 hvn x

private theorem spinorProj_of_mem (hI : I * I = I) {v : ℤ} (hv0 : 0 ≤ v) (hvn : v ≤ n) {x : A}
    (hx : x ∈ spinorPart 𝔊 I v) : spinorProj 𝔊 I v x = x := by
  obtain ⟨⟨y, rfl⟩, hy⟩ := hx
  have hyI : (LinearMap.mulRight ℂ I) y * I = (LinearMap.mulRight ℂ I) y := by
    simp [mul_assoc, hI]
  rw [spinorProj_apply, mul_assoc, hyI]
  set x := (LinearMap.mulRight ℂ I) y
  have hi : (n - v).toNat ∈ Finset.range (n + 1) := Finset.mem_range.2 (by omega)
  have hμ : (((n - v).toNat : ℕ) : ℂ) = (n : ℂ) - v := by
    have : (((n - v).toNat : ℕ) : ℤ) = n - v := Int.toNat_of_nonneg (by omega)
    exact_mod_cast this
  have h1 : Polynomial.eval ((n : ℂ) - v) (spinLagrange n v) = 1 := by
    rw [spinLagrange, ← hμ]
    exact Lagrange.eval_basis_self (fun i _ j _ h => by exact_mod_cast h) hi
  by_cases hx0 : x = 0
  · rw [hx0, mul_zero]
  have hev : Module.End.HasEigenvector (LinearMap.mulLeft ℂ 𝔊.spinElt) ((n : ℂ) - v) x :=
    Module.End.hasEigenvector_iff.2 ⟨hy, hx0⟩
  have := Module.End.aeval_apply_of_hasEigenvector (p := spinLagrange n v) hev
  rw [h1, one_smul] at this
  have e : Polynomial.aeval (LinearMap.mulLeft ℂ 𝔊.spinElt) (spinLagrange n v) =
      Algebra.lmul ℂ A (Polynomial.aeval 𝔊.spinElt (spinLagrange n v)) :=
    Polynomial.aeval_algHom_apply (Algebra.lmul ℂ A) _ _
  rw [e] at this
  exact this

/-- **The spinor parts are independent**: `S^{(v)}`, `v = 0, …, n`, lie in the distinct eigenspaces
of `x ↦ β x` ([BDeSL12, (6), p. 306]). -/
theorem iSupIndep_spinorPart : iSupIndep fun v : Fin (n + 1) => spinorPart 𝔊 I v := by
  have hinj : Function.Injective fun v : Fin (n + 1) => (n : ℂ) - ((v : ℕ) : ℤ) := by
    intro v w h
    simp only [Int.cast_natCast, sub_right_inj, Nat.cast_inj] at h
    exact Fin.ext h
  exact iSupIndep.mono (iSupIndep.comp
    (Module.End.eigenspaces_iSupIndep (LinearMap.mulLeft ℂ 𝔊.spinElt)) hinj) fun v => inf_le_right

/-- **`S = ⊕_{v=0}^n S^{(v)}`**: for an idempotent `I`, the spinor space `S = A I` is the sum of its
parts `S^{(v)}` ([BDeSL12, (6), p. 306]), through the Lagrange projections `spinorProj`. -/
theorem iSup_spinorPart (hI : I * I = I) :
    ⨆ v : Fin (n + 1), spinorPart 𝔊 I v = LinearMap.range (LinearMap.mulRight ℂ I) := by
  classical
  refine le_antisymm (iSup_le fun v => inf_le_left) ?_
  rintro x ⟨y, rfl⟩
  have hsum : ∑ v : Fin (n + 1), spinLagrange n v = 1 := by
    have h1 := Lagrange.sum_basis (s := Finset.range (n + 1)) (v := fun i : ℕ => (i : ℂ))
      (fun i _ j _ h => by simpa using h) ⟨0, by simp⟩
    rw [← h1, ← Fin.sum_univ_eq_sum_range (fun i => Lagrange.basis (Finset.range (n + 1))
      (fun i : ℕ => (i : ℂ)) i), ← Equiv.sum_comp Fin.revPerm]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [spinLagrange, Fin.revPerm_apply, Fin.val_rev]
    congr 1
    omega
  have hx : ∑ v : Fin (n + 1), spinorProj 𝔊 I v (y * I) = y * I := by
    simp only [spinorProj_apply, ← Finset.sum_mul, ← map_sum, hsum, map_one, one_mul, mul_assoc,
      hI]
  rw [LinearMap.mulRight_apply, ← hx]
  exact Submodule.sum_mem _ fun v _ => Submodule.mem_iSup_of_mem v
    (spinorProj_mem (by omega) (by have := v.isLt; omega) _)

end Spinor2

/-! ## The `S`-valued polynomials -/

section Poly

variable {A : Type*} [Ring A] [Algebra ℂ A] {n : ℕ} (𝔊 : CliffordGens A (n + n)) (I : A)

/-- The right multiplication of the values by `I`. -/
def coefRight : Module.End ℂ (HPoly A n) := (LinearMap.mulRight ℂ I).lTensor (HZPoly n)

/-- **The `S`-valued polynomials**, `S = A I`: the range of the right multiplication by `I`. -/
def hSpinorVal : Submodule ℂ (HPoly A n) := LinearMap.range (coefRight (n := n) I)

/-- `b ↦ coefOp b` as an algebra map. -/
private def coefOpAlgHom : A →ₐ[ℂ] Module.End ℂ (HPoly A n) :=
  (Module.End.lTensorAlgHom ℂ A (HZPoly n)).comp (Algebra.lmul ℂ A)

private theorem coefOpAlgHom_apply (b : A) : coefOpAlgHom (n := n) b = coefOp b := rfl

private theorem aeval_coefOp (b : A) (p : Polynomial ℂ) :
    Polynomial.aeval (coefOp (n := n) b) p = coefOp (Polynomial.aeval b p) := by
  rw [← coefOpAlgHom_apply, Polynomial.aeval_algHom_apply]; rfl

theorem spinEuler_hPolyDW : (hPolyDW 𝔊).spinEuler = coefOp 𝔊.spinElt := by
  simp only [DiracWeylSystem.spinEuler, hPolyDW_witt, hPolyDW_wittDagger, ← coefOp_mul,
    CliffordGens.spinElt, coefOp_sum]

variable {I}

theorem coefRight_mul_self (hI : I * I = I) : coefRight (n := n) I * coefRight I = coefRight I := by
  rw [coefRight, Module.End.mul_eq_comp, ← LinearMap.lTensor_comp]
  congr 1
  ext x
  simp [mul_assoc, hI]

variable (I)

private theorem commute_coefRight_coefOp (b : A) : Commute (coefRight (n := n) I) (coefOp b) := by
  rw [Commute, SemiconjBy, coefRight, coefOp, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
    ← LinearMap.lTensor_comp, ← LinearMap.lTensor_comp]
  congr 1
  ext x
  simp [mul_assoc]

private theorem commute_coefRight_hzPolyOp (T : Module.End ℂ (HZPoly n)) :
    Commute (coefRight (n := n) I) (hzPolyOp A T) := by
  rw [Commute, SemiconjBy, coefRight, hzPolyOp, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
    LinearMap.lTensor_comp_rTensor, LinearMap.rTensor_comp_lTensor]

private theorem commute_coefRight_hz : Commute (coefRight I) (hPolyDW 𝔊).hz :=
  Commute.sum_right _ _ _ fun j _ => by
    rw [hPolyDW_witt, zCoord_hPolyDW]
    exact (commute_coefRight_coefOp I _).mul_right (commute_coefRight_hzPolyOp I _)

private theorem commute_coefRight_hzDagger : Commute (coefRight I) (hPolyDW 𝔊).hzDagger :=
  Commute.sum_right _ _ _ fun j _ => by
    rw [hPolyDW_wittDagger, zcCoord_hPolyDW]
    exact (commute_coefRight_coefOp I _).mul_right (commute_coefRight_hzPolyOp I _)

private theorem commute_coefRight_hDirac : Commute (coefRight I) (hPolyDW 𝔊).hDirac :=
  Commute.sum_right _ _ _ fun j _ => by
    rw [hPolyDW_wittDagger, dz_hPolyDW]
    exact (commute_coefRight_coefOp I _).mul_right (commute_coefRight_hzPolyOp I _)

private theorem commute_coefRight_hDiracDagger : Commute (coefRight I) (hPolyDW 𝔊).hDiracDagger :=
  Commute.sum_right _ _ _ fun j _ => by
    rw [hPolyDW_witt, dzc_hPolyDW]
    exact (commute_coefRight_coefOp I _).mul_right (commute_coefRight_hzPolyOp I _)

private theorem commute_coefRight_spinEuler : Commute (coefRight I) (hPolyDW 𝔊).spinEuler := by
  rw [spinEuler_hPolyDW]; exact commute_coefRight_coefOp I _

end Poly


/-! ## `dim P^{(v)}_{a,b}(S) = D_a D_b dim S^{(v)}` -/

section Pieces

variable {A : Type*} [Ring A] [Algebra ℂ A] {n : ℕ} {𝔊 : CliffordGens A (n + n)} {I : A}

/-- An operator on the values keeps the bidegree. -/
theorem lTensor_mem_hPolyHom (f : A →ₗ[ℂ] A) {k l : ℤ} {x : HPoly A n}
    (hx : x ∈ hPolyHom A n k l) : f.lTensor (HZPoly n) x ∈ hPolyHom A n k l := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨μ, a, h1, h2, rfl⟩ := hy
    rw [LinearMap.lTensor_tmul]
    exact Submodule.subset_span ⟨μ, f a, h1, h2, rfl⟩
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx

theorem rTensor_hzBihomProj_of_mem {a b : ℕ} {x : HPoly A n} (hx : x ∈ hPolyHom A n a b) :
    (hzBihomProj n a b).rTensor A x = x := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨μ, c, h1, h2, rfl⟩ := hy
    rw [LinearMap.rTensor_tmul, hzBihomProj_monomial,
      ite_eq_left (show degZ μ = a ∧ degZc μ = b from ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩)]
  | zero => rw [map_zero]
  | add x y _ _ hx hy => rw [map_add, hx, hy]
  | smul c x _ hx => rw [map_smul, hx]

theorem rTensor_hzBihomProj_mem (a b : ℕ) (x : HPoly A n) :
    (hzBihomProj n a b).rTensor A x ∈ hPolyHom A n a b := by
  induction x using TensorProduct.inductionOn with
  | tmul p c =>
    rw [LinearMap.rTensor_tmul]
    have hp := hzBihomProj_mem a b p
    rw [hzBihom, restrictSupport_eq_span] at hp
    generalize hzBihomProj n a b p = q at hp ⊢
    induction hp using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨μ, hμ, rfl⟩ := hy
      exact monomial_tmul_mem_hPolyHom (by exact_mod_cast hμ.1) (by exact_mod_cast hμ.2) 1 c
    | zero => rw [zero_tmul]; exact zero_mem _
    | add x y _ _ hx hy => rw [add_tmul]; exact add_mem hx hy
    | smul d x _ hx => rw [← smul_tmul']; exact Submodule.smul_mem _ _ hx
  | add x y hx hy => rw [map_add]; exact add_mem hx hy

variable (𝔊 I) in
/-- `β (P x) = (n − v) P x`, `P` the projection `x ↦ L(β) x I` on the values. -/
private theorem spinEuler_lTensor_spinorProj {v : ℤ} (hv0 : 0 ≤ v) (hvn : v ≤ n) (x : HPoly A n) :
    (hPolyDW 𝔊).spinEuler ((spinorProj 𝔊 I v).lTensor (HZPoly n) x) =
      ((n : ℂ) - v) • (spinorProj 𝔊 I v).lTensor (HZPoly n) x := by
  have e : LinearMap.mulLeft ℂ 𝔊.spinElt ∘ₗ spinorProj 𝔊 I v = ((n : ℂ) - v) • spinorProj 𝔊 I v :=
    LinearMap.ext fun y => spinElt_mul_spinorProj hv0 hvn y
  rw [spinEuler_hPolyDW, coefOp, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp, e,
    LinearMap.lTensor_smul, LinearMap.smul_apply]

private theorem coefRight_lTensor_spinorProj (hI : I * I = I) {v : ℤ} (x : HPoly A n) :
    coefRight I ((spinorProj 𝔊 I v).lTensor (HZPoly n) x) =
      (spinorProj 𝔊 I v).lTensor (HZPoly n) x := by
  have e : LinearMap.mulRight ℂ I ∘ₗ spinorProj 𝔊 I v = spinorProj 𝔊 I v :=
    LinearMap.ext fun y => by simp [spinorProj_apply, mul_assoc, hI]
  rw [coefRight, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp, e]

private theorem coefRight_of_mem (hI : I * I = I) {x : HPoly A n} (hx : x ∈ hSpinorVal I) :
    coefRight I x = x := by
  obtain ⟨y, rfl⟩ := hx
  exact LinearMap.congr_fun (coefRight_mul_self hI) y

private theorem lTensor_spinorProj_of_mem (hI : I * I = I) {v : ℤ} (hv0 : 0 ≤ v) (hvn : v ≤ n)
    {x : HPoly A n} (h₁ : (hPolyDW 𝔊).spinEuler x = ((n : ℂ) - v) • x) (h₂ : x ∈ hSpinorVal I) :
    (spinorProj 𝔊 I v).lTensor (HZPoly n) x = x := by
  have e : spinorProj 𝔊 I v =
      LinearMap.mulLeft ℂ (Polynomial.aeval 𝔊.spinElt (spinLagrange n v)) ∘ₗ
        LinearMap.mulRight ℂ I := rfl
  rw [e, LinearMap.lTensor_comp, LinearMap.comp_apply, ← coefRight, coefRight_of_mem hI h₂,
    ← coefOp, ← aeval_coefOp, ← spinEuler_hPolyDW]
  have h1 : Polynomial.eval ((n : ℂ) - v) (spinLagrange n v) = 1 := by
    have hi : (n - v).toNat ∈ Finset.range (n + 1) := Finset.mem_range.2 (by omega)
    have hμ : (((n - v).toNat : ℕ) : ℂ) = (n : ℂ) - v := by
      have : (((n - v).toNat : ℕ) : ℤ) = n - v := Int.toNat_of_nonneg (by omega)
      exact_mod_cast this
    rw [spinLagrange, ← hμ]
    exact Lagrange.eval_basis_self (fun i _ j _ h => by exact_mod_cast h) hi
  by_cases hx0 : x = 0
  · rw [hx0, map_zero]
  have hev : Module.End.HasEigenvector (hPolyDW 𝔊).spinEuler ((n : ℂ) - v) x :=
    Module.End.hasEigenvector_iff.2 ⟨Module.End.mem_eigenspace_iff.2 h₁, hx0⟩
  rw [Module.End.aeval_apply_of_hasEigenvector hev, h1, one_smul]

variable (𝔊 I) in
/-- **`P^{(v)}_{a,b}(S)` is the fixed space of the product of the two projections**. -/
private theorem hPolySpin_inf_hSpinorVal (hI : I * I = I) {v : ℤ} (hv0 : 0 ≤ v) (hvn : v ≤ n)
    (a b : ℕ) :
    hPolySpin 𝔊 a b v ⊓ hSpinorVal I = LinearMap.eqLocus
      (TensorProduct.map (hzBihomProj n a b) (spinorProj 𝔊 I v)) LinearMap.id := by
  ext x
  rw [← LinearMap.rTensor_comp_lTensor]
  constructor
  · rintro ⟨hp, hr⟩
    obtain ⟨hh, he⟩ := (mem_hPolySpin 𝔊).1 hp
    change (hzBihomProj n a b).rTensor A ((spinorProj 𝔊 I v).lTensor (HZPoly n) x) = x
    rw [lTensor_spinorProj_of_mem hI hv0 hvn he hr, rTensor_hzBihomProj_of_mem hh]
  · intro hx
    change (hzBihomProj n a b).rTensor A ((spinorProj 𝔊 I v).lTensor (HZPoly n) x) = x at hx
    have hc : ∀ (f : A →ₗ[ℂ] A) (w : HPoly A n),
        f.lTensor (HZPoly n) ((hzBihomProj n a b).rTensor A w) =
          (hzBihomProj n a b).rTensor A (f.lTensor (HZPoly n) w) := fun f w => by
      change (f.lTensor (HZPoly n) ∘ₗ (hzBihomProj n a b).rTensor A) w =
        ((hzBihomProj n a b).rTensor A ∘ₗ f.lTensor (HZPoly n)) w
      rw [LinearMap.lTensor_comp_rTensor, LinearMap.rTensor_comp_lTensor]
    set y := (spinorProj 𝔊 I v).lTensor (HZPoly n) x
    refine ⟨(mem_hPolySpin 𝔊).2 ⟨hx ▸ rTensor_hzBihomProj_mem a b y, ?_⟩, ?_⟩
    · rw [← hx, spinEuler_hPolyDW, coefOp, hc, ← coefOp, ← spinEuler_hPolyDW,
        spinEuler_lTensor_spinorProj 𝔊 I hv0 hvn, map_smul]
    · rw [← hx]
      refine ⟨(hzBihomProj n a b).rTensor A y, ?_⟩
      rw [coefRight, hc, ← coefRight, coefRight_lTensor_spinorProj hI]

/-- The retraction onto `S^{(v)}`. -/
private def spinorRetract {v : ℤ} (hv0 : 0 ≤ v) (hvn : v ≤ n) :
    A →ₗ[ℂ] spinorPart 𝔊 I v :=
  (spinorProj 𝔊 I v).codRestrict _ (spinorProj_mem hv0 hvn)

/-- **`dim P^{(v)}_{a,b}(S) = D_a D_b dim S^{(v)}`** [BDS10, §7, p. 17]. -/
theorem finrank_hPolySpinS (hI : I * I = I) {v : ℤ} (hv0 : 0 ≤ v)
    (hvn : v ≤ n) (a b : ℕ) :
    Module.finrank ℂ ↥(hPolySpin 𝔊 a b v ⊓ hSpinorVal I) =
      (n + a - 1).choose a * (n + b - 1).choose b * Module.finrank ℂ (spinorPart 𝔊 I v) := by
  rw [hPolySpin_inf_hSpinorVal 𝔊 I hI hv0 hvn, ← subtype_comp_hzBihomRetract,
    show spinorProj 𝔊 I v = (spinorPart 𝔊 I v).subtype ∘ₗ spinorRetract hv0 hvn from rfl,
    finrank_eqLocus_map _ _ (hzBihomRetract_of_mem a b)
      (fun x => Subtype.ext (spinorProj_of_mem hI hv0 hvn x.2)), finrank_hzBihom]

end Pieces


/-! ## `dim H^{(v)}_{a,b}(S)`, from `P^{(v)}_{a,b} = H^{(v)}_{a,b} ⊕ |z|² P^{(v)}_{a−1,b−1}` -/

private theorem DiracWeylSystem.hLap_eq_sum {R : Type*} [Ring R] [Algebra ℂ R] {n : ℕ}
    (S : DiracWeylSystem R (n + n)) : S.hLap = ∑ j, S.dz j * S.dzc j := by
  rw [DiracWeylSystem.hLap, DiracWeylSystem.hDirac, DiracWeylSystem.hDiracDagger,
    DiracWeylSystem.sum_mul_sum_anticomm _ _ _ _ (fun j k => (S.witt_commute_dz k j).symm)
      (fun j k => (S.wittDagger_commute_dzc j k).symm) S.dz_mul_dzc]
  have h : ∀ j k, (S.wittDagger j * S.witt k + S.witt k * S.wittDagger j) * (S.dz j * S.dzc k) =
      if j = k then S.dz j * S.dzc j else 0 := by
    intro j k
    rw [add_comm, S.witt_mul_wittDagger_add k j]
    split_ifs with h1 h2 h2
    · subst h1; rw [one_mul]
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · rw [zero_mul]
  simp_rw [h, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

section Harm

variable {A : Type*} [Ring A] [Algebra ℂ A] {n : ℕ} {𝔊 : CliffordGens A (n + n)} {I : A}

variable (𝔊) in
theorem hLap_hPolyDW : (hPolyDW 𝔊).hLap = hzPolyOp A (hzLapOp n) := by
  rw [DiracWeylSystem.hLap_eq_sum, hzLapOp, hzPolyOp_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [dz_hPolyDW, dzc_hPolyDW, ← hzPolyOp_mul, zVarDer_comm]

variable (𝔊) in
theorem hNormSq_hPolyDW : (hPolyDW 𝔊).hNormSq = hzPolyOp A (hzNormSqOp n) := by
  rw [DiracWeylSystem.hNormSq, hzNormSqOp, hzPolyOp_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [zCoord_hPolyDW, zcCoord_hPolyDW, ← hzPolyOp_mul]

theorem commute_lTensor_hzPolyOp (f : A →ₗ[ℂ] A) (T : Module.End ℂ (HZPoly n)) :
    Commute (f.lTensor (HZPoly n)) (hzPolyOp A T) := by
  rw [Commute, SemiconjBy, hzPolyOp, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
    LinearMap.lTensor_comp_rTensor, LinearMap.rTensor_comp_lTensor]

private theorem lTensor_spinorProj_mul_self (hI : I * I = I) {v : ℤ} (hv0 : 0 ≤ v) (hvn : v ≤ n) :
    (spinorProj 𝔊 I v).lTensor (HZPoly n) * (spinorProj 𝔊 I v).lTensor (HZPoly n) =
      (spinorProj 𝔊 I v).lTensor (HZPoly n) := by
  rw [Module.End.mul_eq_comp, ← LinearMap.lTensor_comp]
  congr 1
  exact LinearMap.ext fun x => spinorProj_of_mem hI hv0 hvn (spinorProj_mem hv0 hvn x)

private theorem range_lTensor_spinorProj (hI : I * I = I) {v : ℤ} (hv0 : 0 ≤ v) (hvn : v ≤ n) :
    LinearMap.range ((spinorProj 𝔊 I v).lTensor (HZPoly n)) =
      Module.End.eigenspace (hPolyDW 𝔊).spinEuler ((n : ℂ) - v) ⊓ hSpinorVal I := by
  refine le_antisymm ?_ fun x hx => ⟨x, lTensor_spinorProj_of_mem hI hv0 hvn
    (Module.End.mem_eigenspace_iff.1 hx.1) hx.2⟩
  rintro _ ⟨y, rfl⟩
  exact ⟨Module.End.mem_eigenspace_iff.2 (spinEuler_lTensor_spinorProj 𝔊 I hv0 hvn y),
    _, coefRight_lTensor_spinorProj hI y⟩

private theorem hPolySpin_inf_hSpinorVal_eq (hI : I * I = I) {v : ℤ} (hv0 : 0 ≤ v) (hvn : v ≤ n)
    (a b : ℤ) : hPolySpin 𝔊 a b v ⊓ hSpinorVal I =
      hPolyHom A n a b ⊓ LinearMap.range ((spinorProj 𝔊 I v).lTensor (HZPoly n)) := by
  rw [range_lTensor_spinorProj hI hv0 hvn, hPolySpin, inf_assoc]

private theorem hHarmSpin_inf_hSpinorVal_eq (hI : I * I = I) {v : ℤ} (hv0 : 0 ≤ v) (hvn : v ≤ n)
    (a b : ℤ) : hHarmSpin 𝔊 a b v ⊓ hSpinorVal I =
      hPolyHarm A n a b ⊓ LinearMap.range ((spinorProj 𝔊 I v).lTensor (HZPoly n)) := by
  rw [range_lTensor_spinorProj hI hv0 hvn, hHarmSpin, hPolySpin, hPolyHarm, hLap_hPolyDW]
  ext x
  simp only [Submodule.mem_inf]
  tauto

variable {ι : Type*} [Fintype ι]

/-- **`P^{(v)}_{a,b}(S) = H^{(v)}_{a,b}(S) ⊕ |z|² P^{(v)}_{a−1,b−1}(S)`**, from (4) of [BDeSES10]. -/
theorem hPolySpinS_eq_harm_sup [FiniteDimensional ℂ A] (bA : Module.Basis ι ℂ A)
    (hI : I * I = I) {v : ℤ} (hv0 : 0 ≤ v) (hvn : v ≤ n) (a b : ℤ) :
    hPolySpin 𝔊 a b v ⊓ hSpinorVal I = hHarmSpin 𝔊 a b v ⊓ hSpinorVal I ⊔
        (hPolySpin 𝔊 (a - 1) (b - 1) v ⊓ hSpinorVal I).map (hPolyDW 𝔊).hNormSq ∧
      Disjoint (hHarmSpin 𝔊 a b v ⊓ hSpinorVal I)
        ((hPolySpin 𝔊 (a - 1) (b - 1) v ⊓ hSpinorVal I).map (hPolyDW 𝔊).hNormSq) := by
  set Pr := (spinorProj 𝔊 I v).lTensor (HZPoly n)
  have hPr := lTensor_spinorProj_mul_self (𝔊 := 𝔊) hI hv0 hvn
  obtain ⟨hsup, hdis⟩ := hPolyHarm_little A n bA a b
  have hc : ∀ (T : Module.End ℂ (HZPoly n)) z, Pr (hzPolyOp A T z) = hzPolyOp A T (Pr z) :=
    fun T z => LinearMap.congr_fun (commute_lTensor_hzPolyOp _ T).eq z
  have hHom : ∀ k l : ℤ, ∀ x ∈ hPolyHom A n k l, Pr x ∈ hPolyHom A n k l :=
    fun k l x hx => lTensor_mem_hPolyHom _ hx
  have hHarm : ∀ x ∈ hPolyHarm A n a b, Pr x ∈ hPolyHarm A n a b := by
    intro x hx
    refine ⟨hHom _ _ x hx.1, ?_⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, ← hc, LinearMap.mem_ker.1 hx.2, map_zero]
  have hMap : ∀ x ∈ (hPolyHom A n (a - 1) (b - 1)).map (hzPolyOp A (hzNormSqOp n)),
      Pr x ∈ (hPolyHom A n (a - 1) (b - 1)).map (hzPolyOp A (hzNormSqOp n)) := by
    rintro _ ⟨y, hy, rfl⟩
    refine ⟨Pr y, hHom _ _ y hy, ?_⟩
    exact (hc _ y).symm
  rw [hPolySpin_inf_hSpinorVal_eq hI hv0 hvn, hHarmSpin_inf_hSpinorVal_eq hI hv0 hvn,
    hPolySpin_inf_hSpinorVal_eq hI hv0 hvn, hNormSq_hPolyDW, ← hsup,
    sup_inf_range_of_stable hPr hHarm hMap,
    map_inf_range_of_commute hPr (commute_lTensor_hzPolyOp _ _) (hHom _ _)]
  exact ⟨rfl, hdis.mono inf_le_left (Submodule.map_mono inf_le_left)⟩

/-- **`dim P^{(v)}_{a,b}(S) = dim H^{(v)}_{a,b}(S) + dim P^{(v)}_{a−1,b−1}(S)`** for `n ≥ 1`. -/
private theorem finrank_hPolySpinS_eq_add [FiniteDimensional ℂ A] (bA : Module.Basis ι ℂ A) (hn : 0 < n)
    (hI : I * I = I) {v : ℤ} (hv0 : 0 ≤ v) (hvn : v ≤ n) (a b : ℤ) :
    Module.finrank ℂ ↥(hPolySpin 𝔊 a b v ⊓ hSpinorVal I) =
      Module.finrank ℂ ↥(hHarmSpin 𝔊 a b v ⊓ hSpinorVal I) +
        Module.finrank ℂ ↥(hPolySpin 𝔊 (a - 1) (b - 1) v ⊓ hSpinorVal I) := by
  obtain ⟨hsup, hdis⟩ := hPolySpinS_eq_harm_sup bA hI hv0 hvn a b (𝔊 := 𝔊)
  have : FiniteDimensional ℂ ↥(hHarmSpin 𝔊 a b v ⊓ hSpinorVal I) :=
    Submodule.finiteDimensional_of_le (inf_le_left.trans (inf_le_left.trans inf_le_left))
  have : FiniteDimensional ℂ ↥(hPolySpin 𝔊 (a - 1) (b - 1) v ⊓ hSpinorVal I) :=
    Submodule.finiteDimensional_of_le (inf_le_left.trans inf_le_left)
  rw [hsup, finrank_sup_of_disjoint hdis,
    (Submodule.equivMapOfInjective _ (hNormSq_hPolyDW_injective 𝔊 hn) _).finrank_eq.symm]

end Harm


/-! ## (13): `h^{(v)}_{a,b}` from (8) -/

section Thirteen

variable {A : Type*} [Ring A] [Algebra ℂ A] {n : ℕ} {𝔊 : CliffordGens A (n + n)} {I : A}

/-- The disjointness of the four summands of (8). -/
theorem hHarmSpin_disjoint (a b v : ℤ) :
    Disjoint (hMonSpin 𝔊 a b v) ((hMonSpin 𝔊 (a - 1) b (v - 1)).map (hPolyDW 𝔊).hz) ∧
    Disjoint (hMonSpin 𝔊 a b v ⊔ (hMonSpin 𝔊 (a - 1) b (v - 1)).map (hPolyDW 𝔊).hz)
      ((hMonSpin 𝔊 a (b - 1) (v + 1)).map (hPolyDW 𝔊).hzDagger) ∧
    Disjoint (hMonSpin 𝔊 a b v ⊔ (hMonSpin 𝔊 (a - 1) b (v - 1)).map (hPolyDW 𝔊).hz ⊔
        (hMonSpin 𝔊 a (b - 1) (v + 1)).map (hPolyDW 𝔊).hzDagger)
      ((hMonSpin 𝔊 (a - 1) (b - 1) v).map (hTop 𝔊 a b v)) := by
  refine ⟨Submodule.disjoint_def.2 fun x h1 h2 => ?_, Submodule.disjoint_def.2 fun x h1 h2 => ?_,
    Submodule.disjoint_def.2 fun x h1 h2 => ?_⟩
  · have := hHarmSpin_unique 𝔊 h1 (neg_mem h2) (zero_mem _) (zero_mem _) (by abel)
    exact this.1
  · obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := Submodule.mem_sup.1 h1
    have := hHarmSpin_unique 𝔊 hy₁ hy₂ (neg_mem h2) (zero_mem _) (by abel)
    rw [this.1, this.2.1, add_zero]
  · obtain ⟨y, hy, y₃, hy₃, rfl⟩ := Submodule.mem_sup.1 h1
    obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := Submodule.mem_sup.1 hy
    have := hHarmSpin_unique 𝔊 hy₁ hy₂ hy₃ (neg_mem h2) (by abel)
    rw [this.1, this.2.1, this.2.2.1, add_zero, add_zero]

private theorem coefRight_mem_hMonSpin {a b v : ℤ} {x : HPoly A n} (hx : x ∈ hMonSpin 𝔊 a b v) :
    coefRight I x ∈ hMonSpin 𝔊 a b v := by
  obtain ⟨hp, h1, h2⟩ := (mem_hMonSpin 𝔊).1 hx
  obtain ⟨hh, he⟩ := (mem_hPolySpin 𝔊).1 hp
  have c1 := LinearMap.congr_fun (commute_coefRight_hDirac 𝔊 I).eq x
  have c2 := LinearMap.congr_fun (commute_coefRight_hDiracDagger 𝔊 I).eq x
  have c3 := LinearMap.congr_fun (commute_coefRight_spinEuler 𝔊 I).eq x
  simp only [mul_apply_eq_comp] at c1 c2 c3
  refine (mem_hMonSpin 𝔊).2 ⟨(mem_hPolySpin 𝔊).2 ⟨lTensor_mem_hPolyHom _ hh, ?_⟩, ?_, ?_⟩
  · rw [← c3, he, map_smul]
  · rw [← c1, h1, map_zero]
  · rw [← c2, h2, map_zero]

private theorem commute_coefRight_hTop (a b v : ℤ) : Commute (coefRight I) (hTop 𝔊 a b v) := by
  have h1 := commute_coefRight_hz 𝔊 I
  have h2 := commute_coefRight_hzDagger 𝔊 I
  unfold hTop
  split_ifs
  · exact h1.mul_right h2
  · exact h2.mul_right h1
  · refine LinearMap.ext fun x => ?_
    have e1 := LinearMap.congr_fun (h1.mul_right h2).eq x
    have e2 := LinearMap.congr_fun (h2.mul_right h1).eq x
    simp only [mul_apply_eq_comp, LinearMap.sub_apply, LinearMap.smul_apply, map_sub,
      map_smul] at e1 e2 ⊢
    rw [e1, e2]

private theorem map_stable {T : Module.End ℂ (HPoly A n)} (hT : Commute (coefRight I) T)
    {U : Submodule ℂ (HPoly A n)} (hU : ∀ x ∈ U, coefRight I x ∈ U) :
    ∀ x ∈ U.map T, coefRight I x ∈ U.map T := by
  rintro _ ⟨y, hy, rfl⟩
  exact ⟨coefRight I y, hU y hy, (LinearMap.congr_fun hT.eq y).symm⟩

private theorem sup_stable {U₁ U₂ : Submodule ℂ (HPoly A n)} (h₁ : ∀ x ∈ U₁, coefRight I x ∈ U₁)
    (h₂ : ∀ x ∈ U₂, coefRight I x ∈ U₂) : ∀ x ∈ U₁ ⊔ U₂, coefRight I x ∈ U₁ ⊔ U₂ := by
  intro x hx
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hx
  rw [map_add]
  exact Submodule.add_mem_sup (h₁ y hy) (h₂ z hz)

variable [FiniteDimensional ℂ A]

instance (a b v : ℤ) : FiniteDimensional ℂ ↥(hMonSpin 𝔊 a b v ⊓ hSpinorVal I) :=
  Submodule.finiteDimensional_of_le (inf_le_left.trans ((hMonSpin_le 𝔊 a b v).trans inf_le_left))

/-- **(13), corrected**: for `a, b ≥ 0` and `0 ≤ v ≤ n`, `h^{(v)}_{a,b} = m^{(v)}_{a,b} +
m^{(v−1)}_{a−1,b} + m^{(v+1)}_{a,b−1} + m^{(v)}_{a−1,b−1}`, the last term counted only when
`b − 1 + v ≠ 0` and `a − 1 + n − v ≠ 0`, `S`-valued throughout (`m = dim M(S)`, `h = dim H(S)`). -/
theorem finrank_hHarmSpinS_eq_sum (hI : I * I = I) {a b v : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hv0 : 0 ≤ v) (hvn : v ≤ n) :
    Module.finrank ℂ ↥(hHarmSpin 𝔊 a b v ⊓ hSpinorVal I) =
      Module.finrank ℂ ↥(hMonSpin 𝔊 a b v ⊓ hSpinorVal I) +
        Module.finrank ℂ ↥(hMonSpin 𝔊 (a - 1) b (v - 1) ⊓ hSpinorVal I) +
        Module.finrank ℂ ↥(hMonSpin 𝔊 a (b - 1) (v + 1) ⊓ hSpinorVal I) +
        (if b - 1 + v = 0 ∨ a - 1 + n - v = 0 then 0
          else Module.finrank ℂ ↥(hMonSpin 𝔊 (a - 1) (b - 1) v ⊓ hSpinorVal I)) := by
  set R := coefRight (n := n) I
  have hR := coefRight_mul_self (n := n) hI
  have hst : ∀ a b v : ℤ, ∀ x ∈ hMonSpin 𝔊 a b v, R x ∈ hMonSpin 𝔊 a b v :=
    fun a b v x hx => coefRight_mem_hMonSpin hx
  have s2 := map_stable (commute_coefRight_hz 𝔊 I) (hst (a - 1) b (v - 1))
  have s3 := map_stable (commute_coefRight_hzDagger 𝔊 I) (hst a (b - 1) (v + 1))
  have s4 := map_stable (commute_coefRight_hTop (𝔊 := 𝔊) a b v) (hst (a - 1) (b - 1) v)
  obtain ⟨d1, d2, d3⟩ := hHarmSpin_disjoint (𝔊 := 𝔊) a b v
  have e : hHarmSpin 𝔊 a b v ⊓ hSpinorVal I = hMonSpin 𝔊 a b v ⊓ hSpinorVal I ⊔
      (hMonSpin 𝔊 (a - 1) b (v - 1) ⊓ hSpinorVal I).map (hPolyDW 𝔊).hz ⊔
      (hMonSpin 𝔊 a (b - 1) (v + 1) ⊓ hSpinorVal I).map (hPolyDW 𝔊).hzDagger ⊔
      (hMonSpin 𝔊 (a - 1) (b - 1) v ⊓ hSpinorVal I).map (hTop 𝔊 a b v) := by
    rw [hHarmSpin_eq, hSpinorVal,
      sup_inf_range_of_stable hR (sup_stable (sup_stable (hst a b v) s2) s3) s4,
      sup_inf_range_of_stable hR (sup_stable (hst a b v) s2) s3,
      sup_inf_range_of_stable hR (hst a b v) s2,
      map_inf_range_of_commute hR (commute_coefRight_hz 𝔊 I) (hst _ _ _),
      map_inf_range_of_commute hR (commute_coefRight_hzDagger 𝔊 I) (hst _ _ _),
      map_inf_range_of_commute hR (commute_coefRight_hTop (𝔊 := 𝔊) a b v) (hst _ _ _)]
  have f2 : Module.finrank ℂ ↥((hMonSpin 𝔊 (a - 1) b (v - 1) ⊓ hSpinorVal I).map
      (hPolyDW 𝔊).hz) = Module.finrank ℂ ↥(hMonSpin 𝔊 (a - 1) b (v - 1) ⊓ hSpinorVal I) :=
    finrank_map_of_leftInverse _ (((a : ℂ) + n - v)⁻¹ • (hPolyDW 𝔊).hDirac)
      fun x hx => (inv_smul_hDirac_hz 𝔊 hx.1 ha hvn).1
  have f3 : Module.finrank ℂ ↥((hMonSpin 𝔊 a (b - 1) (v + 1) ⊓ hSpinorVal I).map
      (hPolyDW 𝔊).hzDagger) = Module.finrank ℂ ↥(hMonSpin 𝔊 a (b - 1) (v + 1) ⊓ hSpinorVal I) :=
    finrank_map_of_leftInverse _ (((b : ℂ) + v)⁻¹ • (hPolyDW 𝔊).hDiracDagger)
      fun x hx => (inv_smul_hDiracDagger_hzDagger 𝔊 hx.1 hb hv0).1
  have f4 : Module.finrank ℂ ↥((hMonSpin 𝔊 (a - 1) (b - 1) v ⊓ hSpinorVal I).map
      (hTop 𝔊 a b v)) = if b - 1 + v = 0 ∨ a - 1 + n - v = 0 then 0
        else Module.finrank ℂ ↥(hMonSpin 𝔊 (a - 1) (b - 1) v ⊓ hSpinorVal I) := by
    split_ifs with hc
    · have hc' : (b : ℂ) - 1 + v = 0 ∨ (a : ℂ) - 1 + n - v = 0 := by
        rcases hc with hc | hc
        · left; exact_mod_cast hc
        · right; exact_mod_cast hc
      rw [show (hMonSpin 𝔊 (a - 1) (b - 1) v ⊓ hSpinorVal I).map (hTop 𝔊 a b v) = ⊥ from
        eq_bot_iff.2 fun _ ⟨u, hu, e⟩ => by rw [← e, (hTop_spec 𝔊 hu.1).2.2 hc']; rfl,
        finrank_bot]
    · push Not at hc
      have h2 : (b : ℂ) - 1 + v ≠ 0 := by exact_mod_cast hc.1
      have h1 : (a : ℂ) - 1 + n - v ≠ 0 := by exact_mod_cast hc.2
      refine finrank_map_of_leftInverse _
        (((a : ℂ) + b + n - 1)⁻¹ • ((hPolyDW 𝔊).hDiracDagger * (hPolyDW 𝔊).hDirac))
        fun u hu => ?_
      by_cases hab : a - 1 < 0 ∨ b - 1 < 0
      · rw [eq_zero_of_hPolySpin 𝔊 (hMonSpin_le 𝔊 _ _ _ hu.1) (by omega), map_zero, map_zero]
      have hk : (a : ℂ) + b + n - 1 ≠ 0 := by
        have : a + b + n - 1 ≠ 0 := by omega
        exact_mod_cast this
      rw [LinearMap.smul_apply, mul_apply_eq_comp, ((hTop_spec 𝔊 hu.1).2.1 h2 h1).2.2, smul_smul,
        inv_mul_cancel₀ hk, one_smul]
  rw [e, finrank_sup_of_disjoint (d3.mono (sup_le (sup_le
      (inf_le_left.trans le_sup_left |>.trans le_sup_left)
      ((Submodule.map_mono inf_le_left).trans le_sup_right |>.trans le_sup_left))
      ((Submodule.map_mono inf_le_left).trans le_sup_right)) (Submodule.map_mono inf_le_left)),
    finrank_sup_of_disjoint (d2.mono (sup_le (inf_le_left.trans le_sup_left)
      ((Submodule.map_mono inf_le_left).trans le_sup_right)) (Submodule.map_mono inf_le_left)),
    finrank_sup_of_disjoint (d1.mono inf_le_left (Submodule.map_mono inf_le_left)), f2, f3, f4]

end Thirteen


/-! ## The closed form of `m^{(v)}_{a,b}` and the recursion (13) -/

section Count

/-- `D_a = C(n + a − 1, a)`. -/
def bidegDim (n a : ℕ) : ℕ := (n + a - 1).choose a

private theorem bidegDim_succ {n : ℕ} (hn : 0 < n) (a : ℕ) :
    (bidegDim n (a + 1) : ℚ) * (a + 1) = bidegDim n a * (n + a) := by
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  have h := Nat.add_one_mul_choose_eq (N + a) a
  simp only [bidegDim, show N + 1 + (a + 1) - 1 = N + a + 1 by omega, show N + 1 + a - 1 = N + a by omega]
  have := congrArg (fun x : ℕ => (x : ℚ)) h
  push_cast at this
  push_cast
  linarith

private theorem choose_succ_mul_cast {n v : ℕ} (hv : v < n) :
    (n.choose (v + 1) : ℚ) * (v + 1) = n.choose v * (n - v) := by
  have h := Nat.choose_succ_right_eq n v
  have := congrArg (fun x : ℕ => (x : ℚ)) h
  push_cast [Nat.cast_sub hv.le] at this
  linarith

/-- The closed form of [BDS10, §7] for `m^{(v)}_{a,b}`. -/
def hMonDimForm (n a b v : ℕ) : ℚ :=
  if v = 0 then (if b = 0 then (bidegDim n a : ℚ) else 0)
  else if v = n then (if a = 0 then (bidegDim n b : ℚ) else 0)
  else if v < n then ((a : ℚ) + b + n) / ((a : ℚ) + n - v) * ((b + v - 1).choose b : ℚ) *
    ((b + n - 1).choose (n - v - 1) : ℚ) * ((a + n - 1).choose a : ℚ)
  else 0

/-- The printed closed form, rewritten. -/
theorem hMonDimForm_interior {n a b v : ℕ} (hv : 0 < v) (hvn : v < n) :
    hMonDimForm n a b v = n.choose v * bidegDim n a * bidegDim n b *
      (((a : ℚ) + b + n) * v * (n - v) / (n * ((a : ℚ) + n - v) * ((b : ℚ) + v))) := by
  obtain ⟨w, rfl⟩ : ∃ w, v = w + 1 := ⟨v - 1, by omega⟩
  obtain ⟨u, rfl⟩ : ∃ u, n = w + u + 2 := ⟨n - w - 2, by omega⟩
  rw [hMonDimForm, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hvn]
  simp only [bidegDim, show b + (w + 1) - 1 = b + w by omega,
    show b + (w + u + 2) - 1 = b + w + u + 1 by omega,
    show w + u + 2 - (w + 1) - 1 = u by omega, show w + u + 2 + b - 1 = b + w + u + 1 by omega,
    show w + u + 2 + a - 1 = a + w + u + 1 by omega,
    show a + (w + u + 2) - 1 = a + w + u + 1 by omega]
  rw [Nat.cast_choose ℚ (show b ≤ b + w by omega),
    Nat.cast_choose ℚ (show u ≤ b + w + u + 1 by omega),
    Nat.cast_choose ℚ (show w + 1 ≤ w + u + 2 by omega),
    Nat.cast_choose ℚ (show b ≤ b + w + u + 1 by omega)]
  simp only [show b + w - b = w by omega, show b + w + u + 1 - u = b + w + 1 by omega,
    show w + u + 2 - (w + 1) = u + 1 by omega, show b + w + u + 1 - b = w + u + 1 by omega]
  rw [Nat.factorial_succ (b + w), Nat.factorial_succ (w + u + 1), Nat.factorial_succ w,
    Nat.factorial_succ u]
  push_cast
  field_simp
  ring

private theorem bidegDim_zero (n : ℕ) : bidegDim n 0 = 1 := by simp [bidegDim]

private theorem bidegDim_succ' {n : ℕ} (hn : 0 < n) (a : ℕ) :
    (bidegDim n (a + 1) : ℚ) = bidegDim n a * (n + a) / (a + 1) := by
  rw [eq_div_iff (by positivity), bidegDim_succ hn]

private theorem choose_succ_cast {n k : ℕ} (h : k < n) :
    (n.choose (k + 1) : ℚ) = n.choose k * (n - k) / (k + 1) := by
  rw [eq_div_iff (by positivity), choose_succ_mul_cast h]

private theorem hMonDimForm_zero (n a b : ℕ) : hMonDimForm n a b 0 = if b = 0 then (bidegDim n a : ℚ) else 0 := by
  simp [hMonDimForm]

private theorem hMonDimForm_top {n : ℕ} (hn : 0 < n) (a b : ℕ) :
    hMonDimForm n a b n = if a = 0 then (bidegDim n b : ℚ) else 0 := by
  rw [hMonDimForm, ite_eq_right (by omega), ite_eq_left rfl]

/-- `h^{(v)}_{a,b} = C(n, v) (D_a D_b − D_{a−1} D_{b−1})`. -/
def hHarmDimForm (n a b v : ℕ) : ℚ :=
  n.choose v * (bidegDim n a * bidegDim n b - if 1 ≤ a ∧ 1 ≤ b then (bidegDim n (a - 1) * bidegDim n (b - 1) : ℚ) else 0)

/-- The right-hand side of (13), corrected, for the closed form. -/
def hMonDimRec (n a b v : ℕ) : ℚ :=
  hMonDimForm n a b v + (if 1 ≤ a ∧ 1 ≤ v then hMonDimForm n (a - 1) b (v - 1) else 0) +
    (if 1 ≤ b ∧ v + 1 ≤ n then hMonDimForm n a (b - 1) (v + 1) else 0) +
    (if 1 ≤ a ∧ 1 ≤ b ∧ b - 1 + v ≠ 0 ∧ a - 1 + n ≠ v then hMonDimForm n (a - 1) (b - 1) v else 0)

local macro "hdim_fin" : tactic => `(tactic| (
  simp (disch := omega) only [hHarmDimForm, hMonDimRec, hMonDimForm_zero, hMonDimForm_top, hMonDimForm_interior, ite_eq_left,
    ite_eq_right, ite_self, Nat.add_sub_cancel, Nat.sub_self, add_zero, zero_add,
    Nat.choose_self, Nat.choose_succ_self_right]
  try simp (disch := omega) only [bidegDim_succ', choose_succ_cast, bidegDim_zero, Nat.choose_zero_right,
    Nat.add_sub_cancel]
  try push_cast
  try ring_nf
  try field_simp
  try ring))

private theorem hMonDimRec_v0 {n : ℕ} (hn : 0 < n) (a b : ℕ) : hHarmDimForm n a b 0 = hMonDimRec n a b 0 := by
  rcases Nat.lt_or_ge 1 n with hn2 | hn1
  · obtain ⟨N, rfl⟩ : ∃ N, n = N + 2 := ⟨n - 2, by omega⟩
    rcases a with _ | a <;> rcases b with _ | b <;> hdim_fin
  · obtain rfl : n = 1 := by omega
    rcases a with _ | a <;> rcases b with _ | b <;> hdim_fin

private theorem hMonDimRec_vn {n : ℕ} (hn : 0 < n) (a b : ℕ) : hHarmDimForm n a b n = hMonDimRec n a b n := by
  obtain ⟨w, rfl⟩ : ∃ w, n = w + 1 := ⟨n - 1, by omega⟩
  rcases w with _ | w <;> rcases a with _ | a <;> rcases b with _ | b <;> hdim_fin

private theorem add_two_sub_one' (k : ℕ) : k + 2 - 1 = k + 1 := rfl

local macro "hdim_fin2" : tactic => `(tactic| (
  simp (disch := omega) only [hHarmDimForm, hMonDimRec, hMonDimForm_zero, hMonDimForm_top, hMonDimForm_interior, ite_eq_left,
    ite_eq_right, ite_self, Nat.add_sub_cancel, Nat.sub_self, add_zero, zero_add,
    Nat.choose_self, Nat.choose_succ_self_right, add_two_sub_one']
  try simp (disch := omega) only [bidegDim_succ', choose_succ_cast, bidegDim_zero, Nat.choose_zero_right,
    Nat.add_sub_cancel]
  try push_cast
  try field_simp (disch := (first | positivity | (apply ne_of_gt; ring_nf; positivity)))
  try ring))

private theorem choose_add_two_self' (m : ℕ) : ((m + 1 + 1).choose m : ℚ) = (m + 2) * (m + 1) / 2 := by
  rw [show m + 1 + 1 = m + 2 by rfl, Nat.choose_symm_add, Nat.cast_choose_two]
  push_cast; ring

local macro "hdim_fin4" : tactic => `(tactic| (
  simp (disch := omega) only [hHarmDimForm, hMonDimRec, hMonDimForm_zero, hMonDimForm_top, hMonDimForm_interior, ite_eq_left,
    ite_eq_right, ite_self, Nat.add_sub_cancel, Nat.sub_self, add_zero, zero_add, add_two_sub_one',
    Nat.choose_succ_self_right, choose_add_two_self']
  try simp (disch := omega) only [bidegDim_succ', bidegDim_zero]
  try push_cast
  try field_simp (disch := (first | positivity | (apply ne_of_gt; ring_nf; positivity)))
  try ring))

private theorem hMonDimRec_int (w u a b : ℕ) :
    hHarmDimForm (w + u + 4) a b (w + 2) = hMonDimRec (w + u + 4) a b (w + 2) := by
  rcases a with _ | a <;> rcases b with _ | b <;> hdim_fin2

private theorem hMonDimRec_one (u a b : ℕ) : hHarmDimForm (u + 3) a b 1 = hMonDimRec (u + 3) a b 1 := by
  rcases a with _ | a <;> rcases b with _ | b
  · hdim_fin2
  · hdim_fin2
  · hdim_fin2
  · hdim_fin2

private theorem hMonDimRec_top (w a b : ℕ) :
    hHarmDimForm (w + 1 + 1 + 1) a b (w + 1 + 1) = hMonDimRec (w + 1 + 1 + 1) a b (w + 1 + 1) := by
  rcases a with _ | a <;> rcases b with _ | b <;> hdim_fin4

private theorem hMonDimRec_two (a b : ℕ) : hHarmDimForm 2 a b 1 = hMonDimRec 2 a b 1 := by
  rcases a with _ | a <;> rcases b with _ | b <;> hdim_fin2

/-- **The closed form satisfies (13), corrected**, for `0 ≤ v ≤ n`, `n ≥ 1`. -/
theorem hHarmDimForm_eq_rec {n a b v : ℕ} (hn : 0 < n) (hv : v ≤ n) : hHarmDimForm n a b v = hMonDimRec n a b v := by
  rcases Nat.eq_zero_or_pos v with rfl | hv0
  · exact hMonDimRec_v0 hn a b
  rcases eq_or_lt_of_le hv with rfl | hvn
  · exact hMonDimRec_vn hn a b
  rcases eq_or_lt_of_le (show 1 ≤ v from hv0) with rfl | hv1
  · rcases eq_or_lt_of_le (show 2 ≤ n by omega) with rfl | hn3
    · exact hMonDimRec_two a b
    · obtain ⟨u, rfl⟩ : ∃ u, n = u + 3 := ⟨n - 3, by omega⟩
      exact hMonDimRec_one u a b
  · obtain ⟨w, rfl⟩ : ∃ w, v = w + 1 + 1 := ⟨v - 2, by omega⟩
    rcases eq_or_lt_of_le (show w + 1 + 1 + 1 ≤ n by omega) with rfl | hn4
    · exact hMonDimRec_top w a b
    · obtain ⟨u, rfl⟩ : ∃ u, n = w + u + 4 := ⟨n - w - 4, by omega⟩
      exact hMonDimRec_int w u a b

end Count

/-! ## The dimensions of the `S`-valued pieces -/

section Closed

variable {A : Type*} [Ring A] [Algebra ℂ A] {n : ℕ} {𝔊 : CliffordGens A (n + n)} {I : A}
  [FiniteDimensional ℂ A] {ι : Type*} [Fintype ι]

omit [FiniteDimensional ℂ A] in
private theorem finrank_hMonSpinS_eq_zero {a b v : ℤ} (h : a < 0 ∨ b < 0 ∨ v < 0 ∨ (n : ℤ) < v) :
    Module.finrank ℂ ↥(hMonSpin 𝔊 a b v ⊓ hSpinorVal I) = 0 := by
  rw [hMonSpin_eq_bot 𝔊 h, bot_inf_eq, finrank_bot]

omit [FiniteDimensional ℂ A] in
private theorem finrank_hPolySpinS_eq_zero {a b v : ℤ} (h : a < 0 ∨ b < 0 ∨ v < 0 ∨ (n : ℤ) < v) :
    Module.finrank ℂ ↥(hPolySpin 𝔊 a b v ⊓ hSpinorVal I) = 0 := by
  rw [hPolySpin_eq_bot 𝔊 h, bot_inf_eq, finrank_bot]

/-- **`h^{(v)}_{a,b} = (D_a D_b − D_{a−1} D_{b−1}) dim S^{(v)}`** [BDS10, §7, p. 18], the second
term only for `a, b ≥ 1`, for `n ≥ 1`. -/
theorem finrank_hHarmSpinS (bA : Module.Basis ι ℂ A) (hn : 0 < n) (hI : I * I = I) {v : ℕ}
    (hv : v ≤ n) (a b : ℕ) :
    Module.finrank ℂ ↥(hHarmSpin 𝔊 a b v ⊓ hSpinorVal I) + (if 1 ≤ a ∧ 1 ≤ b then
      bidegDim n (a - 1) * bidegDim n (b - 1) * Module.finrank ℂ (spinorPart 𝔊 I v) else 0) =
      bidegDim n a * bidegDim n b * Module.finrank ℂ (spinorPart 𝔊 I v) := by
  have e := finrank_hPolySpinS_eq_add (𝔊 := 𝔊) bA hn hI (Int.natCast_nonneg v)
    (by exact_mod_cast hv) a b
  rw [finrank_hPolySpinS hI (Int.natCast_nonneg v) (by exact_mod_cast hv)] at e
  simp only [bidegDim]
  rw [e]
  congr 1
  split_ifs with hab
  · have h1 : ((a : ℤ) - 1) = ((a - 1 : ℕ) : ℤ) := by omega
    have h2 : ((b : ℤ) - 1) = ((b - 1 : ℕ) : ℤ) := by omega
    rw [h1, h2, finrank_hPolySpinS hI (Int.natCast_nonneg v) (by exact_mod_cast hv)]
  · exact (finrank_hPolySpinS_eq_zero (𝔊 := 𝔊) (I := I) (a := (a : ℤ) - 1) (b := (b : ℤ) - 1)
      (v := (v : ℤ)) (by omega)).symm

/-- **The dimensions of the `h`-monogenic pieces**: for `n ≥ 1` and `dim S^{(v)} = C(n, v)`,
`m^{(v)}_{a,b}` is the closed form `hMonDimForm`, by induction on `a + b` through (13). -/
theorem finrank_hMonSpinS_eq_form (bA : Module.Basis ι ℂ A) (hn : 0 < n) (hI : I * I = I)
    (hs : ∀ v : ℕ, v ≤ n → Module.finrank ℂ (spinorPart 𝔊 I v) = n.choose v) :
    ∀ a b v : ℕ, v ≤ n →
      (Module.finrank ℂ ↥(hMonSpin 𝔊 a b v ⊓ hSpinorVal I) : ℚ) = hMonDimForm n a b v := by
  intro a b v hv
  induction hk : a + b using Nat.strong_induction_on generalizing a b v with
  | _ k ih =>
  have e13 := finrank_hHarmSpinS_eq_sum (𝔊 := 𝔊) hI (Int.natCast_nonneg a) (Int.natCast_nonneg b)
    (Int.natCast_nonneg v) (by exact_mod_cast hv)
  have eh := finrank_hHarmSpinS (𝔊 := 𝔊) bA hn hI hv a b
  rw [hs v hv] at eh
  have key := hHarmDimForm_eq_rec hn hv (a := a) (b := b)
  have t2 : (Module.finrank ℂ ↥(hMonSpin 𝔊 ((a : ℤ) - 1) b ((v : ℤ) - 1) ⊓ hSpinorVal I) : ℚ) =
      if 1 ≤ a ∧ 1 ≤ v then hMonDimForm n (a - 1) b (v - 1) else 0 := by
    split_ifs with h
    · have h1 : ((a : ℤ) - 1) = ((a - 1 : ℕ) : ℤ) := by omega
      have h2 : ((v : ℤ) - 1) = ((v - 1 : ℕ) : ℤ) := by omega
      rw [h1, h2]
      exact ih (a - 1 + b) (by omega) (a - 1) b (v - 1) (by omega) rfl
    · rw [finrank_hMonSpinS_eq_zero (by omega), Nat.cast_zero]
  have t3 : (Module.finrank ℂ ↥(hMonSpin 𝔊 (a : ℤ) ((b : ℤ) - 1) ((v : ℤ) + 1) ⊓ hSpinorVal I) :
      ℚ) = if 1 ≤ b ∧ v + 1 ≤ n then hMonDimForm n a (b - 1) (v + 1) else 0 := by
    split_ifs with h
    · have h1 : ((b : ℤ) - 1) = ((b - 1 : ℕ) : ℤ) := by omega
      have h2 : ((v : ℤ) + 1) = ((v + 1 : ℕ) : ℤ) := by omega
      rw [h1, h2]
      exact ih (a + (b - 1)) (by omega) a (b - 1) (v + 1) h.2 rfl
    · rw [finrank_hMonSpinS_eq_zero (by omega), Nat.cast_zero]
  have t4 : ((if (b : ℤ) - 1 + v = 0 ∨ (a : ℤ) - 1 + n - v = 0 then 0 else
      Module.finrank ℂ ↥(hMonSpin 𝔊 ((a : ℤ) - 1) ((b : ℤ) - 1) v ⊓ hSpinorVal I) : ℕ) : ℚ) =
      if 1 ≤ a ∧ 1 ≤ b ∧ b - 1 + v ≠ 0 ∧ a - 1 + n ≠ v then
        hMonDimForm n (a - 1) (b - 1) v else 0 := by
    by_cases hab : 1 ≤ a ∧ 1 ≤ b
    · have h1 : ((a : ℤ) - 1) = ((a - 1 : ℕ) : ℤ) := by omega
      have h2 : ((b : ℤ) - 1) = ((b - 1 : ℕ) : ℤ) := by omega
      by_cases hc : (b : ℤ) - 1 + v = 0 ∨ (a : ℤ) - 1 + n - v = 0
      · have hR : ¬(1 ≤ a ∧ 1 ≤ b ∧ b - 1 + v ≠ 0 ∧ a - 1 + n ≠ v) := by omega
        rw [ite_eq_left hc, ite_eq_right hR, Nat.cast_zero]
      · have hR : 1 ≤ a ∧ 1 ≤ b ∧ b - 1 + v ≠ 0 ∧ a - 1 + n ≠ v := by omega
        rw [ite_eq_right hc, ite_eq_left hR, h1, h2]
        exact ih (a - 1 + (b - 1)) (by omega) (a - 1) (b - 1) v hv rfl
    · have hR : ¬(1 ≤ a ∧ 1 ≤ b ∧ b - 1 + v ≠ 0 ∧ a - 1 + n ≠ v) := by omega
      rw [ite_eq_right hR]
      split_ifs
      · rfl
      · rw [finrank_hMonSpinS_eq_zero (by omega), Nat.cast_zero]
  rw [hHarmDimForm, hMonDimRec, ← t2, ← t3, ← t4] at key
  have e13' := congrArg (fun x : ℕ => (x : ℚ)) e13
  simp only [Nat.cast_add] at e13'
  by_cases hab : 1 ≤ a ∧ 1 ≤ b
  · rw [ite_eq_left hab] at key eh
    have eh' := congrArg (fun x : ℕ => (x : ℚ)) eh
    simp only [Nat.cast_add, Nat.cast_mul] at eh'
    linarith
  · rw [ite_eq_right hab] at key eh
    have eh' := congrArg (fun x : ℕ => (x : ℚ)) eh
    simp only [Nat.cast_mul, add_zero] at eh'
    linarith

/-- **The closed form of [BDS10, §7], p. 20, as printed**: for `0 < v < n`,
`m^{(v)}_{a,b} = (a + b + n)/(a + n − v) · C(b + v − 1, b) C(b + n − 1, n − v − 1) C(a + n − 1, a)`. -/
theorem finrank_hMonSpinS_closedForm (bA : Module.Basis ι ℂ A) (hn : 0 < n) (hI : I * I = I)
    (hs : ∀ v : ℕ, v ≤ n → Module.finrank ℂ (spinorPart 𝔊 I v) = n.choose v) {a b v : ℕ}
    (hv : 0 < v) (hvn : v < n) :
    (Module.finrank ℂ ↥(hMonSpin 𝔊 a b v ⊓ hSpinorVal I) : ℚ) =
      ((a : ℚ) + b + n) / ((a : ℚ) + n - v) * ((b + v - 1).choose b : ℚ) *
        ((b + n - 1).choose (n - v - 1) : ℚ) * ((a + n - 1).choose a : ℚ) := by
  rw [finrank_hMonSpinS_eq_form bA hn hI hs a b v hvn.le, hMonDimForm,
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hvn]

/-- **[BDS10, §7], p. 20: `m^{(0)}_{a,0} = D_a`, `m^{(n)}_{0,b} = D_b`**. -/
theorem finrank_hMonSpinS_zero_top (bA : Module.Basis ι ℂ A) (hn : 0 < n) (hI : I * I = I)
    (hs : ∀ v : ℕ, v ≤ n → Module.finrank ℂ (spinorPart 𝔊 I v) = n.choose v) (a b : ℕ) :
    Module.finrank ℂ ↥(hMonSpin 𝔊 a 0 0 ⊓ hSpinorVal I) = (a + n - 1).choose a ∧
      Module.finrank ℂ ↥(hMonSpin 𝔊 0 b n ⊓ hSpinorVal I) = (b + n - 1).choose b := by
  have h0 := finrank_hMonSpinS_eq_form bA hn hI hs a 0 0 (Nat.zero_le n)
  have h1 := finrank_hMonSpinS_eq_form bA hn hI hs 0 b n le_rfl
  rw [hMonDimForm_zero, ite_eq_left rfl] at h0
  rw [hMonDimForm_top hn, ite_eq_left rfl] at h1
  push_cast at h0 h1
  rw [bidegDim] at h0 h1
  rw [Nat.add_comm a n, Nat.add_comm b n]
  exact ⟨by exact_mod_cast h0, by exact_mod_cast h1⟩

/-- **(13) as printed fails**: at `a = b = 1`, `v = 0` the printed (13) also counts
`m^{(0)}_{0,0} = dim S^{(0)} = 1` for the summand `z z† M^{(0)}_{0,0}`, which is `{0}`. -/
theorem not_finrank_hHarmSpinS_eq_sum_printed (bA : Module.Basis ι ℂ A) (hn : 0 < n)
    (hI : I * I = I)
    (hs : ∀ v : ℕ, v ≤ n → Module.finrank ℂ (spinorPart 𝔊 I v) = n.choose v) :
    ¬ ∀ a b v : ℤ, 0 ≤ a → 0 ≤ b → 0 ≤ v → v ≤ n →
      Module.finrank ℂ ↥(hHarmSpin 𝔊 a b v ⊓ hSpinorVal I) =
        Module.finrank ℂ ↥(hMonSpin 𝔊 a b v ⊓ hSpinorVal I) +
          Module.finrank ℂ ↥(hMonSpin 𝔊 (a - 1) b (v - 1) ⊓ hSpinorVal I) +
          Module.finrank ℂ ↥(hMonSpin 𝔊 a (b - 1) (v + 1) ⊓ hSpinorVal I) +
          Module.finrank ℂ ↥(hMonSpin 𝔊 (a - 1) (b - 1) v ⊓ hSpinorVal I) := by
  intro h
  have e1 := h 1 1 0 (by norm_num) (by norm_num) le_rfl (Int.natCast_nonneg n)
  have e2 := finrank_hHarmSpinS_eq_sum (𝔊 := 𝔊) hI (a := 1) (b := 1) (v := 0) (by norm_num)
    (by norm_num) le_rfl (Int.natCast_nonneg n)
  rw [ite_eq_left (Or.inl (by norm_num))] at e2
  have h0 : Module.finrank ℂ ↥(hMonSpin 𝔊 ((1 : ℤ) - 1) ((1 : ℤ) - 1) 0 ⊓ hSpinorVal I) = 1 := by
    rw [show ((1 : ℤ) - 1) = ((0 : ℕ) : ℤ) by norm_num]
    simpa using (finrank_hMonSpinS_zero_top bA hn hI hs 0 0).1
  omega

end Closed

end ClassicalAnalysis
