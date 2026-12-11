/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hermitian.WittBasis
public import CliffordAnalysis.Euclidean.FockHermitian
public import ClassicalAnalysis.DiracWeyl.HermitianDimension
public import ClassicalAnalysis.Algebra.WittVacuum

/-!
# The homogeneous parts of the spinor space of `ℂ_{2n}`

[BDS10, §7]: in `ℂ_{2n} = ℂ ⊗ Cl_{0,n+n}` with the Witt basis of `complexEucGens (n + n)` and the
primitive idempotent `I = I₁ ⋯ Iₙ` (`hermIdem`), the spinor space `S = ℂ_{2n} I` splits into the
parts `S^{(v)}` where `β = ∑ⱼ 𝔣ⱼ†𝔣ⱼ` acts as `n − v` (`spinorPart`), and **`dim S^{(v)} = C(n, v)`**
(`finrank_spinorPart_hermIdem`). The proof goes through the Fock space `Λ ℂⁿ`: `x ↦ x(1)` under
`hermFockHom` maps `S` isomorphically onto `Λ ℂⁿ`, `𝔣ⱼ ↦ −aⱼ`, `𝔣ⱼ† ↦ −a†ⱼ`, `I ↦` the vacuum
projector, `β ↦` the number operator `∑ⱼ a†ⱼ aⱼ`, which is `|A|` on the basis vector `w_A`.

With these dimensions the counts of `ClassicalAnalysis/DiracWeyl/HermitianDimension.lean` hold in
the model `ℂ[z, zᶜ] ⊗ ℂ_{2n}`: `dim P^{(v)}_{a,b}(S) = C(n, v) D_a D_b`, the harmonic and
`h`-monogenic dimensions, the closed form of `m^{(v)}_{a,b}` and the failure of (13) as printed.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open TensorProduct ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => complexEucGens (n + n)

/-! ## The Fock images of the Witt basis -/

private theorem hermFockHom_witt (j : Fin n) : hermFockHom ((𝔈).witt j) = -fockAnnihilate j := by
  rw [CliffordGens.witt_eq, map_smul, map_sub, map_smul, hermFockHom_gen, hermFockHom_gen]
  simp only [hermFockGen, hermFockIndex, hermFockSign, finSumFinEquiv_symm_apply_castAdd,
    finSumFinEquiv_symm_apply_natAdd, Sum.elim_inl, Sum.elim_inr, fockPairGen]
  simp only [↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, smul_add, smul_sub, smul_smul]
  herm_scalars

private theorem hermFockHom_wittDagger (j : Fin n) :
    hermFockHom ((𝔈).wittDagger j) = -fockCreate j := by
  rw [CliffordGens.wittDagger_eq, map_neg, map_smul, map_add, map_smul, hermFockHom_gen,
    hermFockHom_gen]
  simp only [hermFockGen, hermFockIndex, hermFockSign, finSumFinEquiv_symm_apply_castAdd,
    finSumFinEquiv_symm_apply_natAdd, Sum.elim_inl, Sum.elim_inr, fockPairGen]
  simp only [↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, smul_add, smul_smul]
  herm_scalars

/-- **`I ↦` the vacuum projector**. -/
theorem hermFockHom_hermIdem : hermFockHom (𝔈).hermIdem = fockVacuumProjector n := by
  rw [CliffordGens.hermIdem, map_list_prod, fockVacuumProjector, List.ofFn_eq_map, List.map_map]
  congr 1
  refine List.map_congr_left fun j _ => ?_
  simp only [Function.comp_apply, CliffordGens.wittIdem, map_mul, hermFockHom_witt,
    hermFockHom_wittDagger]
  exact LinearMap.ext fun ξ => by simp only [mul_apply_eq_comp, LinearMap.neg_apply, map_neg,
    neg_neg]

/-- The number operator `N = ∑ⱼ a†ⱼ aⱼ`. -/
def fockNumber (n : ℕ) : Module.End ℂ (FockSpace n) := ∑ j, fockCreate j * fockAnnihilate j

/-- **`β ↦ N`**. -/
theorem hermFockHom_spinElt : hermFockHom (𝔈).spinElt = fockNumber n := by
  simp only [CliffordGens.spinElt, map_sum, map_mul, hermFockHom_witt, hermFockHom_wittDagger,
    fockNumber]
  refine Finset.sum_congr rfl fun j _ => LinearMap.ext fun ξ => ?_
  simp only [mul_apply_eq_comp, LinearMap.neg_apply, map_neg, neg_neg]

private theorem fockCreate_mul_annihilate_fockBasis (j : Fin n) (A : Finset (Fin n)) :
    (fockCreate j * fockAnnihilate j) (fockBasis n A) = if j ∈ A then fockBasis n A else 0 := by
  have h := LinearMap.congr_fun (fockAnnihilate_create_add j j) (fockBasis n A)
  simp only [↓reduceIte, LinearMap.add_apply, one_apply_eq_self] at h
  rw [← sub_eq_of_eq_add' h.symm, fockAnnihilate_mul_create_fockBasis]
  split_ifs <;> simp

/-- **`N w_A = |A| w_A`**. -/
private theorem fockNumber_fockBasis (A : Finset (Fin n)) :
    fockNumber n (fockBasis n A) = (A.card : ℂ) • fockBasis n A := by
  rw [fockNumber, LinearMap.sum_apply]
  simp only [fockCreate_mul_annihilate_fockBasis]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, Nat.cast_smul_eq_nsmul]

private theorem repr_fockNumber (x : FockSpace n) (A : Finset (Fin n)) :
    (fockBasis n).repr (fockNumber n x) A = (A.card : ℂ) * (fockBasis n).repr x A := by
  have : ((Finsupp.lapply A).comp (fockBasis n).repr.toLinearMap).comp (fockNumber n) =
      (A.card : ℂ) • (Finsupp.lapply A).comp (fockBasis n).repr.toLinearMap := by
    refine (fockBasis n).ext fun B => ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, fockNumber_fockBasis, map_smul,
      Module.Basis.repr_self, Finsupp.lapply_apply, LinearMap.smul_apply,
      Finsupp.single_apply, smul_eq_mul]
    split_ifs with h
    · rw [h]
    · simp
  exact LinearMap.congr_fun this x

/-- **The eigenspace of `N` for `k` has dimension `C(n, k)`**: it is spanned by the `w_A`,
`|A| = k`. -/
theorem finrank_eigenspace_fockNumber (k : ℕ) :
    Module.finrank ℂ (Module.End.eigenspace (fockNumber n) (k : ℂ)) = n.choose k := by
  classical
  set w : {A : Finset (Fin n) // A.card = k} → FockSpace n := fun A => fockBasis n A.1
  have hspan : Module.End.eigenspace (fockNumber n) (k : ℂ) = Submodule.span ℂ (Set.range w) := by
    refine le_antisymm (fun x hx => ?_) (Submodule.span_le.2 ?_)
    · rw [Module.End.mem_eigenspace_iff] at hx
      have hc : ∀ A, (fockBasis n).repr x A ≠ 0 → A.card = k := by
        intro A hA
        have h1 := repr_fockNumber x A
        rw [hx, map_smul, Finsupp.smul_apply, smul_eq_mul] at h1
        have h2 : ((A.card : ℂ) - k) * (fockBasis n).repr x A = 0 := by
          rw [sub_mul, ← h1, sub_self]
        rcases mul_eq_zero.1 h2 with h | h
        · exact_mod_cast sub_eq_zero.1 h
        · exact absurd h hA
      rw [← (fockBasis n).sum_repr x]
      refine Submodule.sum_mem _ fun A _ => ?_
      by_cases hA : (fockBasis n).repr x A = 0
      · rw [hA, zero_smul]; exact zero_mem _
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨A, hc A hA⟩, rfl⟩)
    · rintro _ ⟨⟨A, hA⟩, rfl⟩
      rw [SetLike.mem_coe, Module.End.mem_eigenspace_iff, fockNumber_fockBasis, hA]
  rw [hspan, finrank_span_eq_card (b := w)
      ((fockBasis n).linearIndependent.comp _ Subtype.val_injective),
    Fintype.card_subtype, show (Finset.univ.filter fun A : Finset (Fin n) => A.card = k) =
      Finset.powersetCard k Finset.univ by ext; simp, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin]

/-! ## `ℂ_{2n} ≅ End(Λ ℂⁿ)` -/

private theorem injective_of_complexClifford_eq {k m : ℕ} (hk : k = 2 * m) {B : Type*} [Ring B]
    [Algebra ℂ B] [Nontrivial B] (f : ℂ ⊗[ℝ] EuclideanCliffordAlgebra k →ₐ[ℂ] B) :
    Function.Injective f := by
  subst hk; exact injective_of_complexClifford f

instance : FiniteDimensional ℂ (FockSpace n) := Module.Finite.of_basis (fockBasis n)

instance : Nontrivial (FockSpace n) := by
  rw [← Module.finrank_pos_iff (R := ℂ), finrank_fockSpace]
  positivity

theorem hermFockHom_bijective : Function.Bijective (hermFockHom (n := n)) := by
  have hinj : Function.Injective (hermFockHom (n := n)) :=
    injective_of_complexClifford_eq (two_mul n).symm _
  refine ⟨hinj, ?_⟩
  have : FiniteDimensional ℂ (ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + n)) :=
    Module.Finite.of_basis ((euclideanCliffordBasis (n + n)).baseChange ℂ)
  have hd : Module.finrank ℂ (ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + n)) =
      Module.finrank ℂ (Module.End ℂ (FockSpace n)) := by
    rw [Module.finrank_baseChange, finrank_euclideanCliffordAlgebra, Module.finrank_linearMap,
      finrank_fockSpace, pow_add]
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd
    (f := (hermFockHom (n := n)).toLinearMap)).mp hinj

/-! ## `dim S^{(v)} = C(n, v)` -/

/-- `x ↦ x(1)`, the value at the vacuum. -/
private def vacuumEval (n : ℕ) : (ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + n)) →ₗ[ℂ] FockSpace n :=
  (LinearMap.applyₗ (1 : FockSpace n)) ∘ₗ (hermFockHom (n := n)).toLinearMap

private theorem vacuumEval_apply (x : ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + n)) :
    vacuumEval n x = hermFockHom x 1 := rfl

private theorem fockVacuumProjector_one : fockVacuumProjector n (1 : FockSpace n) = 1 := by
  rw [fockVacuumProjector_apply, ← fockBasis_empty, Module.Basis.repr_self,
    Finsupp.single_eq_same, one_smul]

private theorem vacuumEval_mul_hermIdem (x : ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + n)) :
    vacuumEval n (x * (𝔈).hermIdem) = vacuumEval n x := by
  rw [vacuumEval_apply, vacuumEval_apply, map_mul, mul_apply_eq_comp, hermFockHom_hermIdem,
    fockVacuumProjector_one]

private theorem vacuumEval_injOn {x : ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + n)}
    (hx : x ∈ LinearMap.range (LinearMap.mulRight ℂ (𝔈).hermIdem)) (h0 : vacuumEval n x = 0) :
    x = 0 := by
  obtain ⟨y, rfl⟩ := hx
  refine hermFockHom_bijective.1 ?_
  rw [map_zero]
  refine LinearMap.ext fun ξ => ?_
  rw [LinearMap.mulRight_apply, map_mul, mul_apply_eq_comp, hermFockHom_hermIdem,
    fockVacuumProjector_apply, map_smul, LinearMap.zero_apply]
  rw [LinearMap.mulRight_apply, vacuumEval_mul_hermIdem, vacuumEval_apply] at h0
  rw [h0, smul_zero]

private theorem vacuumEval_spinElt (x : ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + n)) :
    vacuumEval n ((𝔈).spinElt * x) = fockNumber n (vacuumEval n x) := by
  rw [vacuumEval_apply, vacuumEval_apply, map_mul, mul_apply_eq_comp, hermFockHom_spinElt]

/-- **`dim S^{(v)} = C(n, v)`** [BDS10, §7, p. 17], `S^{(v)} = ℂ_{2n} I ∩ {β = n − v}`. -/
theorem finrank_spinorPart_hermIdem {v : ℕ} (hv : v ≤ n) :
    Module.finrank ℂ (spinorPart (𝔈) (𝔈).hermIdem v) = n.choose v := by
  set E := Module.End.eigenspace (fockNumber n) ((n : ℂ) - v)
  have hmap : ∀ x ∈ spinorPart (𝔈) (𝔈).hermIdem v, vacuumEval n x ∈ E := by
    intro x hx
    rw [Module.End.mem_eigenspace_iff, ← vacuumEval_spinElt,
      show (𝔈).spinElt * x = ((n : ℂ) - v) • x from Module.End.mem_eigenspace_iff.1 hx.2,
      map_smul]
  let f : spinorPart (𝔈) (𝔈).hermIdem v →ₗ[ℂ] E :=
    ((vacuumEval n).comp (spinorPart (𝔈) (𝔈).hermIdem v).subtype).codRestrict _
      fun x => hmap x x.2
  have hfx : ∀ x, (f x : FockSpace n) = vacuumEval n x := fun x => rfl
  have hf : Function.Bijective f := by
    refine ⟨fun x y hxy => ?_, fun ξ => ?_⟩
    · have h := congrArg Subtype.val hxy
      rw [hfx, hfx] at h
      refine Subtype.ext (sub_eq_zero.1 (vacuumEval_injOn (sub_mem x.2.1 y.2.1) ?_))
      rw [map_sub, h, sub_self]
    · obtain ⟨y, hy⟩ := hermFockHom_bijective.2
        ((LinearMap.toSpanSingleton ℂ _ ξ.1) ∘ₗ (fockBasis n).coord ∅)
      have hy1 : vacuumEval n y = ξ := by
        rw [vacuumEval_apply, hy, LinearMap.comp_apply, ← fockBasis_empty,
          Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same,
          LinearMap.toSpanSingleton_apply, one_smul]
      have hR : y * (𝔈).hermIdem ∈ LinearMap.range (LinearMap.mulRight ℂ (𝔈).hermIdem) :=
        ⟨y, rfl⟩
      have hξ : fockNumber n ξ = ((n : ℂ) - v) • (ξ : FockSpace n) :=
        Module.End.mem_eigenspace_iff.1 ξ.2
      have hev : (𝔈).spinElt * (y * (𝔈).hermIdem) = ((n : ℂ) - v) • (y * (𝔈).hermIdem) := by
        refine sub_eq_zero.1 (vacuumEval_injOn ?_ ?_)
        · refine sub_mem ⟨(𝔈).spinElt * y, by simp [mul_assoc]⟩ (Submodule.smul_mem _ _ hR)
        · rw [map_sub, vacuumEval_spinElt, map_smul, vacuumEval_mul_hermIdem, hy1, hξ, sub_self]
      refine ⟨⟨y * (𝔈).hermIdem, hR, Module.End.mem_eigenspace_iff.2 hev⟩, Subtype.ext ?_⟩
      rw [hfx, vacuumEval_mul_hermIdem, hy1]
  rw [(LinearEquiv.ofBijective f hf).finrank_eq]
  change Module.finrank ℂ (Module.End.eigenspace (fockNumber n) ((n : ℂ) - v)) = _
  rw [← Nat.cast_sub hv, finrank_eigenspace_fockNumber, Nat.choose_symm hv]

/-! ## The counts in the model `ℂ[z, zᶜ] ⊗ ℂ_{2n}` -/

instance : FiniteDimensional ℂ (ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + n)) :=
  Module.Finite.of_basis ((euclideanCliffordBasis (n + n)).baseChange ℂ)

/-- The basis `1 ⊗ e_A` of `ℂ_{2n}`. -/
def hermCliffordBasis (n : ℕ) :
    Module.Basis (Finset (Fin (n + n))) ℂ (ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + n)) :=
  (euclideanCliffordBasis (n + n)).baseChange ℂ

theorem hermIdem_mul_self : (𝔈).hermIdem * (𝔈).hermIdem = (𝔈).hermIdem :=
  (𝔈).hermIdem_mul_hermIdem

/-- **`dim P^{(v)}_{a,b}(ℝ^{2n}; S) = C(n, v) D_a D_b`** in the model. -/
theorem finrank_hPolySpinS_model {v : ℕ} (hv : v ≤ n) (a b : ℕ) :
    Module.finrank ℂ ↥(hPolySpin (𝔈) a b v ⊓ hSpinorVal (n := n) (𝔈).hermIdem) =
      (n + a - 1).choose a * (n + b - 1).choose b * n.choose v := by
  rw [finrank_hPolySpinS hermIdem_mul_self (Int.natCast_nonneg v) (by exact_mod_cast hv),
    finrank_spinorPart_hermIdem hv]

/-- **`h^{(v)}_{a,b} = C(n, v) (D_a D_b − D_{a−1} D_{b−1})`** in the model, `n ≥ 1`, `a, b > 0`. -/
theorem finrank_hHarmSpinS_model (hn : 0 < n) {v : ℕ} (hv : v ≤ n) {a b : ℕ} (ha : 0 < a)
    (hb : 0 < b) :
    Module.finrank ℂ ↥(hHarmSpin (𝔈) a b v ⊓ hSpinorVal (n := n) (𝔈).hermIdem) =
      n.choose v * ((n + a - 1).choose a * (n + b - 1).choose b -
        (n + (a - 1) - 1).choose (a - 1) * (n + (b - 1) - 1).choose (b - 1)) := by
  have e := finrank_hHarmSpinS (𝔊 := 𝔈) (hermCliffordBasis n) hn hermIdem_mul_self hv a b
  rw [ite_eq_left ⟨ha, hb⟩, finrank_spinorPart_hermIdem hv] at e
  simp only [bidegDim] at e
  rw [Nat.mul_sub, Nat.mul_comm (n.choose v), Nat.mul_comm (n.choose v)]
  exact Nat.eq_sub_of_add_eq e

/-- **The `h`-monogenic dimensions in the model**: the closed form `hMonDimForm` for all
`a, b ≥ 0`, `0 ≤ v ≤ n`, `n ≥ 1`. -/
theorem finrank_hMonSpinS_model (hn : 0 < n) {v : ℕ} (hv : v ≤ n) (a b : ℕ) :
    (Module.finrank ℂ ↥(hMonSpin (𝔈) a b v ⊓ hSpinorVal (n := n) (𝔈).hermIdem) : ℚ) =
      hMonDimForm n a b v :=
  finrank_hMonSpinS_eq_form (hermCliffordBasis n) hn hermIdem_mul_self
    (fun _ h => finrank_spinorPart_hermIdem h) a b v hv

/-- **Nonzero spherical `h`-monogenics of degree `(0, 0)`** in the model: `M^{(v)}_{0,0} ≠ 0` for
`0 < v < n`, its dimension being `n/(n − v) · C(n − 1, n − v − 1) > 0`. -/
theorem exists_ne_zero_hMonSpin_model (hn : 0 < n) {v : ℕ} (hv : 0 < v) (hvn : v < n) :
    ∃ g ∈ hMonSpin (𝔈) 0 0 v, g ≠ 0 := by
  have h := finrank_hMonSpinS_model hn hvn.le 0 0
  rw [show ((0 : ℕ) : ℤ) = 0 from rfl] at h
  have hpos : (0 : ℚ) < hMonDimForm n 0 0 v := by
    rw [hMonDimForm, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hvn]
    have hnv : (0 : ℚ) < (0 : ℚ) + n - v := by
      have : ((v : ℕ) : ℚ) < n := by exact_mod_cast hvn
      linarith
    have h1 : (0 : ℚ) < ((0 + n - 1).choose (n - v - 1) : ℕ) :=
      by exact_mod_cast Nat.choose_pos (by omega)
    have h4 : (0 : ℚ) < (0 : ℚ) + 0 + n := by
      have : (0 : ℚ) < n := by exact_mod_cast hn
      linarith
    refine mul_pos (mul_pos (mul_pos (div_pos h4 hnv) ?_) h1) ?_ <;> simp
  have hne : hMonSpin (𝔈) 0 0 v ⊓ hSpinorVal (n := n) (𝔈).hermIdem ≠ ⊥ := by
    intro hb
    rw [hb, finrank_bot] at h
    push_cast at h
    linarith
  obtain ⟨g, hg, hg0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  exact ⟨g, (Submodule.mem_inf.1 hg).1, hg0⟩

end CliffordAnalysis
