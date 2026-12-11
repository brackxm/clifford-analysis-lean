/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.DiracWeyl.HermitianEmbeddingFactor

/-!
# The branching `U(n) ↓ U(n − 1)` of the bihomogeneous harmonics

[BDeSL15, (3)]: `H_{a,b}(ℂⁿ) = ⨁_{c ≤ a, d ≤ b} F^n_{a,b,c,d} H_{c,d}(ℂ^{n−1})`.

* `hzHarm n a b` — **the scalar harmonics** `H_{a,b}(ℂⁿ)`, the bihomogeneous polynomials of bidegree
  `(a, b)` killed by `∑ⱼ ∂_{zⱼ}∂_{zⱼᶜ}`; `dim H_{a,b} + D_{a−1} D_{b−1} = D_a D_b`,
  `D_a = C(n + a − 1, a)` (`finrank_hzHarm_add`), from `P_{a,b} = H_{a,b} ⊕ |z|² P_{a−1,b−1}`
  ([BDeSES10], `hPolyHarm_little`) read through `ℂ[z, zᶜ] ⊗ ℂ ≅ ℂ[z, zᶜ]`;
* `restrZ` — the restriction `z_n = z_nᶜ = 0`, a left inverse of `liftZ`;
* `embFactor_lift_independent` — **the directness of (3)**: `∑ F^n_{a,b,c,d} hc,d = 0` forces
  every `h_{c,d} = 0`, by applying `∂_{z_n}^{a−c}∂_{z_nᶜ}^{b−d}`, restricting to `z_n = 0` and
  inducting on `c + d`;
* `sum_finrank_hzHarm` — `∑_{c ≤ a, d ≤ b} dim H_{c,d}(ℂ^{n−1}) = dim H_{a,b}(ℂⁿ)`;
* `embFactor_lift_spanning` — **the spanning of (3)**.

Clifford-free. See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MvPolynomial TensorProduct

namespace ClassicalAnalysis

variable {n : ℕ}

/-! ## The bihomogeneous polynomials -/

theorem mem_hzBihom_iff {a b : ℕ} {p : HZPoly n} :
    p ∈ hzBihom n a b ↔ ∀ μ ∈ p.support, degZ μ = a ∧ degZc μ = b := by
  rw [hzBihom, mem_restrictSupport_iff]
  exact ⟨fun h μ hμ => h hμ, fun h μ hμ => h μ hμ⟩

theorem mul_mem_hzBihom {a b c d : ℕ} {p q : HZPoly n} (hp : p ∈ hzBihom n a b)
    (hq : q ∈ hzBihom n c d) : p * q ∈ hzBihom n (a + c) (b + d) := by
  classical
  rw [mem_hzBihom_iff] at *
  intro μ hμ
  obtain ⟨μ₁, h₁, μ₂, h₂, rfl⟩ := Finset.mem_add.1 (support_mul p q hμ)
  rw [degZ_add, degZc_add, (hp μ₁ h₁).1, (hp μ₁ h₁).2, (hq μ₂ h₂).1, (hq μ₂ h₂).2]
  exact ⟨rfl, rfl⟩

private theorem one_mem_hzBihom : (1 : HZPoly n) ∈ hzBihom n 0 0 := by
  classical
  rw [mem_hzBihom_iff]
  intro μ hμ
  rw [support_one, Finset.mem_singleton] at hμ
  subst hμ
  simp [degZ, degZc]

theorem pow_mem_hzBihom {a b : ℕ} {p : HZPoly n} (hp : p ∈ hzBihom n a b) (k : ℕ) :
    p ^ k ∈ hzBihom n (k * a) (k * b) := by
  induction k with
  | zero => simpa using one_mem_hzBihom
  | succ k ih =>
    rw [pow_succ, show (k + 1) * a = k * a + a by ring, show (k + 1) * b = k * b + b by ring]
    exact mul_mem_hzBihom ih hp

theorem X_castAdd_mem_hzBihom (j : Fin n) : (X (Fin.castAdd n j) : HZPoly n) ∈ hzBihom n 1 0 := by
  classical
  rw [mem_hzBihom_iff]
  intro μ hμ
  rw [support_X, Finset.mem_singleton] at hμ
  subst hμ
  exact ⟨degZ_single_castAdd j 1, degZc_single_castAdd j 1⟩

theorem X_natAdd_mem_hzBihom (j : Fin n) : (X (Fin.natAdd n j) : HZPoly n) ∈ hzBihom n 0 1 := by
  classical
  rw [mem_hzBihom_iff]
  intro μ hμ
  rw [support_X, Finset.mem_singleton] at hμ
  subst hμ
  exact ⟨degZ_single_natAdd j 1, degZc_single_natAdd j 1⟩

private theorem C_mul_mem_hzBihom {a b : ℕ} (x : ℂ) {p : HZPoly n} (hp : p ∈ hzBihom n a b) :
    C x * p ∈ hzBihom n a b := by
  rw [← smul_eq_C_mul]; exact Submodule.smul_mem _ x hp

variable {m : ℕ}

private theorem zlNormSq_mem_hzBihom : zlNormSq m ∈ hzBihom (m + 1) 1 1 :=
  Submodule.sum_mem _ fun _ _ => mul_mem_hzBihom (X_castAdd_mem_hzBihom _) (X_natAdd_mem_hzBihom _)

private theorem efMon_mem_hzBihom (i p q : ℕ) : efMon m i p q ∈ hzBihom (m + 1) p q := by
  by_cases h : i ≤ p ∧ i ≤ q
  · rw [efMon_of_le h.1 h.2]
    have := mul_mem_hzBihom (mul_mem_hzBihom (pow_mem_hzBihom zlNormSq_mem_hzBihom i)
      (pow_mem_hzBihom (X_castAdd_mem_hzBihom (Fin.last m)) (p - i)))
      (pow_mem_hzBihom (X_natAdd_mem_hzBihom (Fin.last m)) (q - i))
    convert this using 2 <;> omega
  · rw [efMon_eq_zero_of_not h]; exact zero_mem _

private theorem embF_mem_hzBihom (c d α β : ℕ) : embF m c d α β ∈ hzBihom (m + 1) α β :=
  Submodule.sum_mem _ fun i _ => C_mul_mem_hzBihom _ (efMon_mem_hzBihom i α β)

theorem embFactor_mem_hzBihom (a b c d : ℕ) :
    embFactor m a b c d ∈ hzBihom (m + 1) (a - c) (b - d) := by
  unfold embFactor
  split_ifs
  · exact embF_mem_hzBihom _ _ _ _
  · exact zero_mem _

theorem degZ_mapDomain_hckRestrictIdx (μ : Fin (m + m) →₀ ℕ) :
    degZ (Finsupp.mapDomain (hckRestrictIdx m) μ) = degZ μ := by
  have hinj := hckRestrictIdx_injective m
  simp only [degZ, Fin.sum_univ_castSucc]
  rw [Finsupp.mapDomain_of_notMem_range _ _ zLastVar_notMem, add_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show Fin.castAdd (m + 1) j.castSucc = hckRestrictIdx m (Fin.castAdd m j) from
    (hckRestrictIdx_castAdd j).symm]
  exact Finsupp.mapDomain_apply_of_injective hinj μ _

theorem degZc_mapDomain_hckRestrictIdx (μ : Fin (m + m) →₀ ℕ) :
    degZc (Finsupp.mapDomain (hckRestrictIdx m) μ) = degZc μ := by
  have hinj := hckRestrictIdx_injective m
  simp only [degZc, Fin.sum_univ_castSucc]
  rw [Finsupp.mapDomain_of_notMem_range _ _ zcLastVar_notMem, add_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show Fin.natAdd (m + 1) j.castSucc = hckRestrictIdx m (Fin.natAdd m j) from
    (hckRestrictIdx_natAdd j).symm]
  exact Finsupp.mapDomain_apply_of_injective hinj μ _

theorem liftZ_mem_hzBihom {a b : ℕ} {p : HZPoly m} (hp : p ∈ hzBihom m a b) :
    liftZ m p ∈ hzBihom (m + 1) a b := by
  classical
  rw [mem_hzBihom_iff] at *
  intro μ hμ
  rw [liftZ, support_rename_of_injective (hckRestrictIdx_injective m), Finset.mem_image] at hμ
  obtain ⟨ν, hν, rfl⟩ := hμ
  rw [degZ_mapDomain_hckRestrictIdx, degZc_mapDomain_hckRestrictIdx]
  exact hp ν hν

/-! ## The scalar harmonics `H_{a,b}(ℂⁿ)` -/

/-- **`H_{a,b}(ℂⁿ)`**: the polynomials of bidegree `(a, b)` with `∑ⱼ ∂_{zⱼ}∂_{zⱼᶜ} h = 0`. -/
def hzHarm (n a b : ℕ) : Submodule ℂ (HZPoly n) := hzBihom n a b ⊓ LinearMap.ker (hzLapOp n)

instance (a b : ℕ) : FiniteDimensional ℂ (hzHarm n a b) :=
  Submodule.finiteDimensional_of_le inf_le_left

/-- `ℂ[z, zᶜ] ⊗ ℂ ≅ ℂ[z, zᶜ]`. -/
abbrev hzRid (n : ℕ) : HPoly ℂ n ≃ₗ[ℂ] HZPoly n := TensorProduct.rid ℂ (HZPoly n)

theorem hzRid_hzPolyOp (T : Module.End ℂ (HZPoly n)) (x : HPoly ℂ n) :
    hzRid n (hzPolyOp ℂ T x) = T (hzRid n x) := by
  induction x using TensorProduct.inductionOn with
  | tmul p c => rw [hzPolyOp_tmul, rid_tmul, rid_tmul, map_smul]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

theorem map_hzRid_hPolyHom (a b : ℕ) :
    (hPolyHom ℂ n a b).map (hzRid n).toLinearMap = hzBihom n a b := by
  rw [hPolyHom, Submodule.map_span, hzBihom, restrictSupport_eq_span]
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨_, ⟨μ, c, h1, h2, rfl⟩, rfl⟩
    simp only [LinearEquiv.coe_coe, rid_tmul]
    exact Submodule.smul_mem _ c (Submodule.subset_span ⟨μ, ⟨by exact_mod_cast h1,
      by exact_mod_cast h2⟩, rfl⟩)
  · rintro _ ⟨μ, hμ, rfl⟩
    refine Submodule.subset_span ⟨monomial μ 1 ⊗ₜ (1 : ℂ),
      ⟨μ, 1, by exact_mod_cast hμ.1, by exact_mod_cast hμ.2, rfl⟩, ?_⟩
    simp

private theorem map_hzRid_ker (T : Module.End ℂ (HZPoly n)) :
    (LinearMap.ker (hzPolyOp ℂ T)).map (hzRid n).toLinearMap = LinearMap.ker T := by
  ext x
  rw [Submodule.mem_map_equiv, LinearMap.mem_ker, LinearMap.mem_ker]
  constructor
  · intro h
    have := congrArg (hzRid n) h
    rwa [hzRid_hzPolyOp, LinearEquiv.apply_symm_apply, map_zero] at this
  · intro h
    apply (hzRid n).injective
    rw [hzRid_hzPolyOp, LinearEquiv.apply_symm_apply, h, map_zero]

theorem map_hzRid_hPolyHarm (a b : ℕ) :
    (hPolyHarm ℂ n a b).map (hzRid n).toLinearMap = hzHarm n a b := by
  rw [hPolyHarm, Submodule.map_inf _ (hzRid n).injective, map_hzRid_hPolyHom, map_hzRid_ker]
  rfl

theorem hzHarm_eigen {a b : ℕ} {h : HZPoly n} (hh : h ∈ hzHarm n a b) :
    hzEulerOp n h = (a : ℂ) • h ∧ hzEulerDaggerOp n h = (b : ℂ) • h ∧ hzLapOp n h = 0 := by
  rw [← map_hzRid_hPolyHarm] at hh
  obtain ⟨x, hx, rfl⟩ := hh
  refine ⟨?_, ?_, ?_⟩
  · rw [LinearEquiv.coe_coe, ← hzRid_hzPolyOp, hzEulerOp_of_mem hx.1, map_smul]; norm_cast
  · rw [LinearEquiv.coe_coe, ← hzRid_hzPolyOp, hzEulerDaggerOp_of_mem hx.1, map_smul]; norm_cast
  · rw [LinearEquiv.coe_coe, ← hzRid_hzPolyOp, LinearMap.mem_ker.1 hx.2, map_zero]

/-- **`dim H_{a,b}(ℂⁿ) + D_{a−1} D_{b−1} = D_a D_b`**, `D_a = C(n + a − 1, a)`, the second term only
for `a, b ≥ 1`, `n ≥ 1`. -/
theorem finrank_hzHarm_add (hn : 0 < n) (a b : ℕ) :
    Module.finrank ℂ (hzHarm n a b) +
        (if 1 ≤ a ∧ 1 ≤ b then bidegDim n (a - 1) * bidegDim n (b - 1) else 0) =
      bidegDim n a * bidegDim n b := by
  obtain ⟨hsup, hdis⟩ := hPolyHarm_little ℂ n (Module.Basis.singleton Unit ℂ) a b
  have : FiniteDimensional ℂ (hPolyHarm ℂ n a b) :=
    Submodule.finiteDimensional_of_le inf_le_left
  have e1 : Module.finrank ℂ (hPolyHarm ℂ n a b) = Module.finrank ℂ (hzHarm n a b) := by
    rw [← map_hzRid_hPolyHarm, LinearEquiv.finrank_map_eq]
  have e2 : ∀ k l : ℕ, Module.finrank ℂ (hPolyHom ℂ n k l) = bidegDim n k * bidegDim n l := by
    intro k l
    rw [← LinearEquiv.finrank_map_eq (hzRid n), map_hzRid_hPolyHom, finrank_hzBihom]; rfl
  have := congrArg (fun U : Submodule ℂ (HPoly ℂ n) => Module.finrank ℂ U) hsup
  rw [finrank_sup_of_disjoint hdis, (Submodule.equivMapOfInjective _
    (hzPolyOp_hzNormSqOp_injective hn) _).finrank_eq.symm, e1, e2] at this
  rw [← this]
  congr 1
  split_ifs with h
  · rw [show (a : ℤ) - 1 = ((a - 1 : ℕ) : ℤ) by omega, show (b : ℤ) - 1 = ((b - 1 : ℕ) : ℤ) by omega,
      e2]
  · rcases not_and_or.1 h with h | h
    · rw [hPolyHom_eq_bot_of_neg_left (by omega), finrank_bot]
    · rw [hPolyHom_eq_bot_of_neg_right (by omega), finrank_bot]

theorem pderiv_iterate_smul {N : ℕ} (v : Fin N) (j : ℕ) (x : ℂ) (p : MvPolynomial (Fin N) ℂ) :
    (pderiv v)^[j] (x • p) = x • (pderiv v)^[j] p := by
  induction j generalizing p with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply, Derivation.map_smul, ih, Function.iterate_succ_apply]

theorem pderiv_iterate_mul_of_eq_zero {N : ℕ} (v : Fin N) (j : ℕ) (p q : MvPolynomial (Fin N) ℂ)
    (hq : pderiv v q = 0) : (pderiv v)^[j] (p * q) = (pderiv v)^[j] p * q := by
  induction j generalizing p with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply, Derivation.leibniz, hq, smul_zero, zero_add, smul_eq_mul,
      mul_comm, ih, Function.iterate_succ_apply]


/-- **`dim H_{a,b}(ℂⁿ) = C(n + a − 1, n − 1) C(n + b − 1, n − 1) − C(n + a − 2, n − 1) C(n + b − 2, n − 1)`**
([BDeSL15, p. 5]), `n = k + 2`. -/
theorem finrank_hzHarm_printed (k a b : ℕ) :
    Module.finrank ℂ (hzHarm (k + 2) a b) =
      (k + 2 + a - 1).choose (k + 2 - 1) * (k + 2 + b - 1).choose (k + 2 - 1) -
        (k + 2 + a - 2).choose (k + 2 - 1) * (k + 2 + b - 2).choose (k + 2 - 1) := by
  have h := finrank_hzHarm_add (n := k + 2) (by omega) a b
  have e : ∀ c : ℕ, bidegDim (k + 2) c = (k + 2 + c - 1).choose (k + 2 - 1) := fun c => by
    rw [bidegDim, show k + 2 + c - 1 = (k + 1) + c by omega, show k + 2 - 1 = k + 1 by omega,
      Nat.choose_symm_add]
  have e' : ∀ c : ℕ, (if 1 ≤ c then bidegDim (k + 2) (c - 1) else 0) =
      (k + 2 + c - 2).choose (k + 2 - 1) := fun c => by
    split_ifs with hc
    · rw [e, show k + 2 + (c - 1) - 1 = k + 2 + c - 2 by omega]
    · rw [Nat.choose_eq_zero_of_lt (by omega)]
  have e'' : (if 1 ≤ a ∧ 1 ≤ b then bidegDim (k + 2) (a - 1) * bidegDim (k + 2) (b - 1) else 0) =
      (k + 2 + a - 2).choose (k + 2 - 1) * (k + 2 + b - 2).choose (k + 2 - 1) := by
    rw [← e' a, ← e' b]
    by_cases ha : 1 ≤ a <;> by_cases hb : 1 ≤ b <;> simp [ha, hb]
  rw [e'', e, e] at h
  omega

/-! ## The restriction to `z_n = z_nᶜ = 0` -/

/-- The values of the variables under `z_n = z_nᶜ = 0`. -/
def restrZVal (m : ℕ) : Fin (m + 1 + (m + 1)) → HZPoly m :=
  Fin.addCases (Fin.lastCases 0 fun j => X (Fin.castAdd m j))
    (Fin.lastCases 0 fun j => X (Fin.natAdd m j))

/-- **The restriction `z_n = z_nᶜ = 0`** of a polynomial on `ℂⁿ` to `ℂ^{n−1}`. -/
def restrZ (m : ℕ) : HZPoly (m + 1) →ₐ[ℂ] HZPoly m := aeval (restrZVal m)

private theorem restrZVal_zlVar (j : Fin m) : restrZVal m (zlVar m j) = X (Fin.castAdd m j) := by
  rw [restrZVal, zlVar, Fin.addCases_left, Fin.lastCases_castSucc]

private theorem restrZVal_zlcVar (j : Fin m) : restrZVal m (zlcVar m j) = X (Fin.natAdd m j) := by
  rw [restrZVal, zlcVar, Fin.addCases_right, Fin.lastCases_castSucc]

theorem restrZ_liftZ (p : HZPoly m) : restrZ m (liftZ m p) = p := by
  have h : restrZVal m ∘ hckRestrictIdx m = X := by
    funext v
    induction v using Fin.addCases with
    | left j => rw [Function.comp_apply, hckRestrictIdx_castAdd, restrZVal_zlVar]
    | right j => rw [Function.comp_apply, hckRestrictIdx_natAdd, restrZVal_zlcVar]
  rw [restrZ, liftZ, aeval_rename, h, aeval_X_left_apply]

private theorem restrZ_zLast : restrZ m (X (zLastVar m)) = 0 := by
  rw [restrZ, aeval_X, restrZVal, zLastVar, Fin.addCases_left, Fin.lastCases_last]

private theorem restrZ_zcLast : restrZ m (X (zcLastVar m)) = 0 := by
  rw [restrZ, aeval_X, restrZVal, zcLastVar, Fin.addCases_right, Fin.lastCases_last]

/-- `|z|² = ∑ⱼ zⱼ zⱼᶜ` on `ℂ^m`. -/
def hzNormSq (m : ℕ) : HZPoly m := ∑ j : Fin m, X (Fin.castAdd m j) * X (Fin.natAdd m j)

private theorem restrZ_zlNormSq : restrZ m (zlNormSq m) = hzNormSq m := by
  simp only [zlNormSq, hzNormSq, map_sum, map_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [restrZ, aeval_X, aeval_X, restrZVal_zlVar, restrZVal_zlcVar]

private theorem restrZ_efMon (i p q : ℕ) :
    restrZ m (efMon m i p q) = if i = p ∧ i = q then hzNormSq m ^ i else 0 := by
  by_cases h : i ≤ p ∧ i ≤ q
  · rw [efMon_of_le h.1 h.2, map_mul, map_mul, map_pow, map_pow, map_pow, restrZ_zlNormSq,
      restrZ_zLast, restrZ_zcLast]
    split_ifs with h'
    · rw [h'.1, Nat.sub_self, ← h'.1, h'.2, Nat.sub_self]; simp
    · rcases not_and_or.1 h' with h' | h'
      · rw [zero_pow (n := p - i) (by omega)]; simp
      · rw [zero_pow (n := q - i) (by omega)]; simp
  · rw [efMon_eq_zero_of_not h, map_zero, ite_eq_right (by omega)]

private theorem pderiv_iterate_zLast_efMon (i p q j : ℕ) :
    (pderiv (zLastVar m))^[j] (efMon m i p q) = ((p - i).descFactorial j : ℂ) • efMon m i (p - j) q := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, Derivation.map_smul, pderiv_zLast_efMon, smul_smul,
      Nat.descFactorial_succ, Nat.sub_sub, Nat.sub_sub, show p - (j + i) = p - i - j by omega]
    push_cast
    ring_nf

private theorem pderiv_iterate_zcLast_efMon (i p q j : ℕ) :
    (pderiv (zcLastVar m))^[j] (efMon m i p q) = ((q - i).descFactorial j : ℂ) • efMon m i p (q - j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, Derivation.map_smul, pderiv_zcLast_efMon, smul_smul,
      Nat.descFactorial_succ, Nat.sub_sub, Nat.sub_sub, show q - (j + i) = q - i - j by omega]
    push_cast
    ring_nf

/-- `Φ_{P,Q} = (·)|_{z_n = 0} ∘ ∂_{z_n}^P ∂_{z_nᶜ}^Q`. -/
def restrDeriv (m P Q : ℕ) (x : HZPoly (m + 1)) : HZPoly m :=
  restrZ m ((pderiv (zLastVar m))^[P] ((pderiv (zcLastVar m))^[Q] x))

private theorem restrDeriv_smul (P Q : ℕ) (c : ℂ) (x : HZPoly (m + 1)) :
    restrDeriv m P Q (c • x) = c • restrDeriv m P Q x := by
  simp only [restrDeriv, pderiv_iterate_smul, map_smul]

private theorem pderiv_iterate_add {N : ℕ} (v : Fin N) (j : ℕ) (p q : MvPolynomial (Fin N) ℂ) :
    (pderiv v)^[j] (p + q) = (pderiv v)^[j] p + (pderiv v)^[j] q := by
  induction j generalizing p q with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply, map_add, ih, Function.iterate_succ_apply,
      Function.iterate_succ_apply]

private theorem restrDeriv_sum {ι : Type*} (s : Finset ι) (P Q : ℕ) (f : ι → HZPoly (m + 1)) :
    restrDeriv m P Q (∑ i ∈ s, f i) = ∑ i ∈ s, restrDeriv m P Q (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [restrDeriv, Function.iterate_fixed (map_zero (pderiv _))]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih]
    simp only [restrDeriv, pderiv_iterate_add, map_add]

private theorem restrDeriv_mul_liftZ (P Q : ℕ) (x : HZPoly (m + 1)) (h : HZPoly m) :
    restrDeriv m P Q (x * liftZ m h) = restrDeriv m P Q x * h := by
  rw [restrDeriv, pderiv_iterate_mul_of_eq_zero _ _ _ _ (pderiv_zcLast_liftZ h),
    pderiv_iterate_mul_of_eq_zero _ _ _ _ (pderiv_zLast_liftZ h), map_mul, restrZ_liftZ]; rfl

theorem restrDeriv_efMon (P Q i p q : ℕ) :
    restrDeriv m P Q (efMon m i p q) =
      if i + P = p ∧ i + Q = q then ((P.factorial * Q.factorial : ℕ) : ℂ) • hzNormSq m ^ i else 0 := by
  rw [restrDeriv, pderiv_iterate_zcLast_efMon, pderiv_iterate_smul, pderiv_iterate_zLast_efMon,
    smul_smul, map_smul, restrZ_efMon]
  split_ifs with h1 h2 h2
  · obtain ⟨rfl, rfl⟩ := h2
    rw [show i + P - i = P by omega, show i + Q - i = Q by omega, Nat.descFactorial_self,
      Nat.descFactorial_self]
    push_cast; ring_nf
  · have : (p - i).descFactorial P = 0 ∨ (q - i).descFactorial Q = 0 := by
      rw [Nat.descFactorial_eq_zero_iff_lt, Nat.descFactorial_eq_zero_iff_lt]; omega
    rcases this with h | h <;> simp [h]
  · omega
  · rw [smul_zero]

theorem restrDeriv_embFactor {a b c d c' d' : ℕ} (hc : c ≤ a) (hd : d ≤ b) (hc' : c' ≤ a)
    (hd' : d' ≤ b) :
    restrDeriv m (a - c) (b - d) (embFactor m a b c' d') =
      if c' ≤ c ∧ d' ≤ d ∧ c - c' = d - d' then
        (efCoef m c' d' (a - c') (b - d') (c - c') * (((a - c).factorial * (b - d).factorial : ℕ) : ℂ)) •
          hzNormSq m ^ (c - c')
      else 0 := by
  rw [embFactor_of_le hc' hd', embF, restrDeriv_sum]
  simp only [← smul_eq_C_mul, restrDeriv_smul, restrDeriv_efMon, smul_ite, smul_zero, smul_smul]
  rw [Finset.sum_eq_single (c - c')]
  · split_ifs <;> first | rfl | omega
  · intro i _ hi
    rw [ite_eq_right (by omega)]
  · intro h
    simp at h
    rw [ite_eq_right (by omega)]

private theorem efCoef_ne_zero (m c d α β i : ℕ) : efCoef m c d α β i ≠ 0 := by
  unfold efCoef
  refine div_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) ?_) ?_ <;>
    exact Nat.cast_ne_zero.2 (by positivity)

/-- **The directness of (3)** [BDeSL15, p. 6]: if `∑_{c ≤ a, d ≤ b} F^n_{a,b,c,d} h_{c,d} = 0` with
`h_{c,d}` polynomials on `ℂ^{n−1}`, then every `h_{c,d} = 0`. -/
theorem embFactor_lift_independent {a b : ℕ} (h : ℕ → ℕ → HZPoly m)
    (hsum : ∑ c ∈ Finset.range (a + 1), ∑ d ∈ Finset.range (b + 1),
      embFactor m a b c d * liftZ m (h c d) = 0) :
    ∀ c ≤ a, ∀ d ≤ b, h c d = 0 := by
  suffices H : ∀ s c d, c + d = s → c ≤ a → d ≤ b → h c d = 0 from
    fun c hc d hd => H _ c d rfl hc hd
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
  intro c d hs hc hd
  rw [← Finset.sum_product'] at hsum
  have e := congrArg (restrDeriv m (a - c) (b - d)) hsum
  rw [restrDeriv_sum] at e
  simp only [restrDeriv_mul_liftZ] at e
  rw [Finset.sum_eq_single (c, d)] at e
  · rw [restrDeriv_embFactor hc hd hc hd, ite_eq_left ⟨le_rfl, le_rfl, by omega⟩, Nat.sub_self,
      pow_zero, smul_one_mul] at e
    have h0 : restrDeriv m (a - c) (b - d) (0 : HZPoly (m + 1)) = 0 := by
      simp [restrDeriv, Function.iterate_fixed (map_zero (pderiv _))]
    rw [h0] at e
    exact (smul_eq_zero.1 e).resolve_left (mul_ne_zero (efCoef_ne_zero _ _ _ _ _ _)
      (Nat.cast_ne_zero.2 (by positivity)))
  · rintro ⟨c', d'⟩ hmem hne
    simp only [Finset.mem_product, Finset.mem_range] at hmem
    rw [restrDeriv_embFactor hc hd (by omega) (by omega)]
    split_ifs with hcd
    · rw [ih (c' + d') (by
        have : c' ≠ c ∨ d' ≠ d := by
          by_contra hh
          exact hne (Prod.ext (not_not.1 (not_or.1 hh).1) (not_not.1 (not_or.1 hh).2))
        omega) c' d' rfl (by omega) (by omega), mul_zero]
    · rw [zero_mul]
  · intro hn
    simp only [Finset.mem_product, Finset.mem_range, not_and_or, not_lt] at hn
    omega

/-! ## The spanning of (3) -/

/-- The summands of (3) lie in `H_{a,b}(ℂⁿ)`. -/
theorem embFactor_mul_liftZ_mem_hzHarm (k : ℕ) {a b c d : ℕ} (hc : c ≤ a) (hd : d ≤ b)
    {h : HZPoly (k + 1)} (hh : h ∈ hzHarm (k + 1) c d) :
    embFactor (k + 1) a b c d * liftZ (k + 1) h ∈ hzHarm (k + 1 + 1) a b := by
  obtain ⟨hE, hE', hL⟩ := hzHarm_eigen hh
  refine ⟨?_, ?_⟩
  · have := mul_mem_hzBihom (embFactor_mem_hzBihom (m := k + 1) a b c d) (liftZ_mem_hzBihom hh.1)
    rwa [Nat.sub_add_cancel hc, Nat.sub_add_cancel hd] at this
  · rw [SetLike.mem_coe, LinearMap.mem_ker, embFactor_of_le hc hd]
    exact hzLapOp_embF_mul k hE hE' hL _ _

/-- `∑_{c ≤ a} D^{m}_c = D^{m+1}_a`, `m ≥ 1` (the hockey stick). -/
theorem sum_bidegDim (k a : ℕ) :
    ∑ c ∈ Finset.range (a + 1), bidegDim (k + 1) c = bidegDim (k + 2) a := by
  simp only [bidegDim, show ∀ c, k + 1 + c - 1 = c + k from fun c => by omega,
    show k + 2 + a - 1 = a + k + 1 by omega]
  simp_rw [Nat.choose_symm_add]
  rw [Nat.sum_range_add_choose, show a + k + 1 = (k + 1) + a by ring, Nat.choose_symm_add]

/-- `[c ≥ 1] D_{c−1}`. -/
private def bidegDimPred (n c : ℕ) : ℕ := if 1 ≤ c then bidegDim n (c - 1) else 0

private theorem sum_bidegDimPred (k a : ℕ) :
    ∑ c ∈ Finset.range (a + 1), bidegDimPred (k + 1) c = bidegDimPred (k + 2) a := by
  rw [Finset.sum_range_succ', bidegDimPred, ite_eq_right (by omega), add_zero]
  simp only [bidegDimPred, Nat.le_add_left, ite_true, Nat.add_sub_cancel]
  rcases a with _ | a
  · simp
  · rw [sum_bidegDim, ite_eq_left (by omega), Nat.add_sub_cancel]

private theorem finrank_hzHarm_int (hn : 0 < n) (a b : ℕ) :
    (Module.finrank ℂ (hzHarm n a b) : ℤ) =
      bidegDim n a * bidegDim n b - bidegDimPred n a * bidegDimPred n b := by
  have h := finrank_hzHarm_add hn a b
  rw [eq_sub_iff_add_eq]
  simp only [bidegDimPred]
  split_ifs at h ⊢ <;> omega

/-- **`∑_{c ≤ a, d ≤ b} dim H_{c,d}(ℂ^{n−1}) = dim H_{a,b}(ℂⁿ)`**, `n = k + 2`. -/
theorem sum_finrank_hzHarm (k a b : ℕ) :
    ∑ c ∈ Finset.range (a + 1), ∑ d ∈ Finset.range (b + 1),
      Module.finrank ℂ (hzHarm (k + 1) c d) = Module.finrank ℂ (hzHarm (k + 1 + 1) a b) := by
  have := finrank_hzHarm_int (n := k + 1 + 1) (by omega) a b
  zify
  rw [this]
  simp only [finrank_hzHarm_int (n := k + 1) (by omega), Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul]
  exact_mod_cast (show _ = _ by
    rw [sum_bidegDim, sum_bidegDim, sum_bidegDimPred, sum_bidegDimPred])

theorem sum_fin_prod {M : Type*} [AddCommMonoid M] (a b : ℕ) (f : ℕ → ℕ → M) :
    ∑ i : Fin (a + 1) × Fin (b + 1), f i.1 i.2 =
      ∑ c ∈ Finset.range (a + 1), ∑ d ∈ Finset.range (b + 1), f c d := by
  rw [Fintype.sum_prod_type, Fin.sum_univ_eq_sum_range (fun c => ∑ d : Fin (b + 1), f c d)]
  exact Finset.sum_congr rfl fun c _ => Fin.sum_univ_eq_sum_range (f c) _

/-- The map `(h_{c,d})_{c ≤ a, d ≤ b} ↦ ∑ F^n_{a,b,c,d} h_{c,d}` of (3). -/
def branchMap (k a b : ℕ) :
    (∀ i : Fin (a + 1) × Fin (b + 1), hzHarm (k + 1) i.1 i.2) →ₗ[ℂ] HZPoly (k + 1 + 1) :=
  ∑ i : Fin (a + 1) × Fin (b + 1),
    (LinearMap.mulLeft ℂ (embFactor (k + 1) a b i.1 i.2)) ∘ₗ (liftZ (k + 1)).toLinearMap ∘ₗ
      (hzHarm (k + 1) i.1 i.2).subtype ∘ₗ LinearMap.proj i

private theorem branchMap_apply (k a b : ℕ) (h : ∀ i : Fin (a + 1) × Fin (b + 1), hzHarm (k + 1) i.1 i.2) :
    branchMap k a b h =
      ∑ i : Fin (a + 1) × Fin (b + 1), embFactor (k + 1) a b i.1 i.2 * liftZ (k + 1) (h i) := by
  simp [branchMap, LinearMap.sum_apply]

/-- The family `h_{c,d}`, extended by `0` outside `c ≤ a`, `d ≤ b`. -/
private def branchFam {k a b : ℕ} (h : ∀ i : Fin (a + 1) × Fin (b + 1), hzHarm (k + 1) i.1 i.2)
    (c d : ℕ) : HZPoly (k + 1) :=
  if hc : c < a + 1 then if hd : d < b + 1 then (h (⟨c, hc⟩, ⟨d, hd⟩) : HZPoly (k + 1)) else 0
  else 0

private theorem branchMap_eq_sum {k a b : ℕ} (h : ∀ i : Fin (a + 1) × Fin (b + 1), hzHarm (k + 1) i.1 i.2) :
    branchMap k a b h = ∑ c ∈ Finset.range (a + 1), ∑ d ∈ Finset.range (b + 1),
      embFactor (k + 1) a b c d * liftZ (k + 1) (branchFam h c d) := by
  rw [branchMap_apply, ← sum_fin_prod a b (fun c d =>
    embFactor (k + 1) a b c d * liftZ (k + 1) (branchFam h c d))]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [branchFam, i.1.2, i.2.2]

private theorem branchMap_injective (k a b : ℕ) : Function.Injective (branchMap k a b) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro h hh
  rw [branchMap_eq_sum] at hh
  have := embFactor_lift_independent _ hh
  funext i
  have hi := this i.1 (Nat.lt_succ_iff.1 i.1.2) i.2 (Nat.lt_succ_iff.1 i.2.2)
  simp only [branchFam, i.1.2, i.2.2, dite_true] at hi
  exact Subtype.ext hi

/-- **(3)** [BDeSL15, p. 6]: `H_{a,b}(ℂⁿ) = ⨁_{c ≤ a, d ≤ b} F^n_{a,b,c,d} H_{c,d}(ℂ^{n−1})`, `n = k + 2`:
the map `(h_{c,d}) ↦ ∑ F^n_{a,b,c,d} h_{c,d}` is injective with range `H_{a,b}(ℂⁿ)`. -/
theorem range_branchMap (k a b : ℕ) :
    LinearMap.range (branchMap k a b) = hzHarm (k + 1 + 1) a b := by
  refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
  · rintro _ ⟨h, rfl⟩
    rw [branchMap_apply]
    exact Submodule.sum_mem _ fun i _ => embFactor_mul_liftZ_mem_hzHarm k
      (Nat.lt_succ_iff.1 i.1.2) (Nat.lt_succ_iff.1 i.2.2) (h i).2
  · rw [LinearMap.finrank_range_of_inj (branchMap_injective k a b), Module.finrank_pi_fintype,
      ← sum_finrank_hzHarm, ← sum_fin_prod a b (fun c d => Module.finrank ℂ (hzHarm (k + 1) c d))]

/-- **The spanning of (3)**: every `G ∈ H_{a,b}(ℂⁿ)` is `∑_{c ≤ a, d ≤ b} F^n_{a,b,c,d} h_{c,d}` with
`h_{c,d} ∈ H_{c,d}(ℂ^{n−1})`. -/
theorem embFactor_lift_spanning (k a b : ℕ) {G : HZPoly (k + 1 + 1)}
    (hG : G ∈ hzHarm (k + 1 + 1) a b) :
    ∃ h : ℕ → ℕ → HZPoly (k + 1), (∀ c d, h c d ∈ hzHarm (k + 1) c d) ∧
      G = ∑ c ∈ Finset.range (a + 1), ∑ d ∈ Finset.range (b + 1),
        embFactor (k + 1) a b c d * liftZ (k + 1) (h c d) := by
  rw [← range_branchMap] at hG
  obtain ⟨h, rfl⟩ := hG
  refine ⟨branchFam h, fun c d => ?_, branchMap_eq_sum h⟩
  unfold branchFam
  split_ifs
  · exact (h _).2
  all_goals exact zero_mem _

end ClassicalAnalysis
