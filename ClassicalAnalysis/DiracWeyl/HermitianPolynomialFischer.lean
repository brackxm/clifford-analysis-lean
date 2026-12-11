/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.DiracWeyl.HermitianPolynomial

/-!
# The Hermitean Fischer decomposition

On the `A`-valued polynomials in `z`, `z^c` (`HPoly A n`,
`ClassicalAnalysis/DiracWeyl/HermitianPolynomial.lean`), `A` with a basis `b`, the Fischer form
`⟨R, S⟩ = ∑ᵢ ⟨Rᵢ, Sᵢ⟩`, `Rᵢ` the `i`-th coordinate of the values and `⟨·, ·⟩` the Hermitian
Fischer form of `ℂ[z, z^c]` (`hPolyFischerForm`): on monomials
`⟨z^μ x, z^ν y⟩ = δ_{μν} μ! (x, y)_b`, `(x, y)_b = ∑ᵢ x̄ᵢ yᵢ` (`hPolyFischerForm_tmul`). It is
Hermitian and positive definite (`hPolyFischerForm_conj`, `hPolyFischerForm_self_eq_zero`), and
when the `Gₐ` of `𝔊` are skew for `(·, ·)_b`:

* `hPolyFischerForm_hz`, `hPolyFischerForm_hzDagger` — **`z` is adjoint to `∂_z`, `z†` to `∂_z†`**;
* `hPolyFischer_little` — **the little Fischer decomposition**
  `P_{k,l} = M⁺_{k,l} ⊕⊥ (z P_{k−1,l} + z† P_{k,l−1})`, `M⁺_{k,l}` the `h`-monogenic polynomials
  of degree `(k, l)` (`hMonPoly`);
* `hzWordSpace`, `hPolyFischerForm_hzWordSpace_eq_zero` — the polynomials built from
  `h`-monogenics by `s` factors `z`, `z†` (`𝒲ₛ`), mutually orthogonal for different `s`;
* `hPolyFischer_split` — `z P_{k−1,l} + z† P_{k,l−1} = (z M⁺_{k−1,l} + z† M⁺_{k,l−1}) ⊕⊥
  (z z† P_{k−1,l−1} + z† z P_{k−1,l−1})`;
* `hPolyPiece`, `iSup_hPolyPiece`, `hPolyPiece_orthogonal` — **the orthogonal Fischer
  decomposition** `P_{k,l} = ⨁ₛ (wₛ M⁺ + w'ₛ M⁺)`, `wₛ = z z† z ⋯`, `w'ₛ = z† z z† ⋯` of
  length `s`.

Clifford-free. See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MvPolynomial TensorProduct

namespace ClassicalAnalysis

variable {n : ℕ} {A : Type*} [Ring A] [Algebra ℂ A] {ι : Type*} [Fintype ι]
  (b : Module.Basis ι ℂ A)

/-! ## The form -/

/-- **`⟨p, q⟩ = [p*(∂) q]₀`**: the Fischer form is the constant term of the Fischer dual of `p`
applied to `q`. -/
theorem hermFischer_eq_coeff_zero {m : ℕ} (p q : MvPolynomial (Fin m) ℂ) :
    hermFischer p q = (polyDiffOperator (map (starRingEnd ℂ) p) q).coeff 0 := by
  have h := hermFischer_mul_left_eq_polyDiffOperator p 1 q
  rw [mul_one] at h
  rw [h]
  simp [hermFischer, weightedFischer, fischerFactorial]


/-- The `i`-th coordinate of the values, a scalar polynomial. -/
def polyCoord (i : ι) : HPoly A n →ₗ[ℂ] HZPoly n :=
  (TensorProduct.rid ℂ (HZPoly n)).toLinearMap ∘ₗ (b.coord i).lTensor (HZPoly n)

omit [Fintype ι] in
theorem polyCoord_tmul (i : ι) (p : HZPoly n) (x : A) :
    polyCoord b i (p ⊗ₜ x) = b.coord i x • p := by
  rw [polyCoord, LinearMap.comp_apply, LinearMap.lTensor_tmul, LinearEquiv.coe_coe,
    TensorProduct.rid_tmul]

theorem sum_polyCoord_tmul (v : HPoly A n) : ∑ i, polyCoord b i v ⊗ₜ b i = v := by
  induction v using TensorProduct.inductionOn with
  | tmul p x =>
    simp_rw [polyCoord_tmul, smul_tmul, ← tmul_sum, Module.Basis.coord_apply, b.sum_repr]
  | add v w hv hw => simp only [map_add, add_tmul, Finset.sum_add_distrib, hv, hw]

omit [Fintype ι] in
theorem polyCoord_polyOp (i : ι) (T : Module.End ℂ (HZPoly n)) (v : HPoly A n) :
    polyCoord b i (hzPolyOp A T v) = T (polyCoord b i v) := by
  induction v using TensorProduct.inductionOn with
  | tmul p x => rw [hzPolyOp_tmul, polyCoord_tmul, polyCoord_tmul, map_smul]
  | add v w hv hw => rw [map_add, map_add, hv, hw, map_add, map_add]

/-- The inner product of the coordinates, `(x, y)_b = ∑ᵢ x̄ᵢ yᵢ`. -/
def basisInner (x y : A) : ℂ := ∑ i, starRingEnd ℂ (b.coord i x) * b.coord i y

private theorem basisInner_add_left (x x' y : A) :
    basisInner b (x + x') y = basisInner b x y + basisInner b x' y := by
  simp [basisInner, add_mul, Finset.sum_add_distrib]

private theorem basisInner_add_right (x y y' : A) :
    basisInner b x (y + y') = basisInner b x y + basisInner b x y' := by
  simp [basisInner, mul_add, Finset.sum_add_distrib]

private theorem basisInner_sub_left (x x' y : A) :
    basisInner b (x - x') y = basisInner b x y - basisInner b x' y := by
  simp [basisInner, sub_mul, Finset.sum_sub_distrib]

private theorem basisInner_sub_right (x y y' : A) :
    basisInner b x (y - y') = basisInner b x y - basisInner b x y' := by
  simp [basisInner, mul_sub, Finset.sum_sub_distrib]

private theorem basisInner_smul_left (c : ℂ) (x y : A) :
    basisInner b (c • x) y = starRingEnd ℂ c * basisInner b x y := by
  simp [basisInner, Finset.mul_sum, mul_assoc]

private theorem basisInner_smul_right (c : ℂ) (x y : A) :
    basisInner b x (c • y) = c * basisInner b x y := by
  simp [basisInner, Finset.mul_sum, mul_left_comm]

private theorem basisInner_neg_left (x y : A) : basisInner b (-x) y = -basisInner b x y := by
  simp [basisInner]

private theorem basisInner_neg_right (x y : A) : basisInner b x (-y) = -basisInner b x y := by
  simp [basisInner]

/-- **The Fischer form** `⟨R, S⟩ = ∑ᵢ ⟨Rᵢ, Sᵢ⟩` of `A`-valued polynomials. -/
def hPolyFischerForm : HPoly A n →ₗ⋆[ℂ] HPoly A n →ₗ[ℂ] ℂ :=
  ∑ i, ((hermFischerForm ℂ (n + n)).compl₂ (polyCoord b i)).comp (polyCoord b i)

private theorem hPolyFischerForm_apply (v w : HPoly A n) :
    hPolyFischerForm b v w = ∑ i, hermFischer (polyCoord b i v) (polyCoord b i w) := by
  simp [hPolyFischerForm, LinearMap.sum_apply]

/-- **`⟨p x, q y⟩ = ⟨p, q⟩ (x, y)_b`**. -/
theorem hPolyFischerForm_tmul (p q : HZPoly n) (x y : A) :
    hPolyFischerForm b (p ⊗ₜ x) (q ⊗ₜ y) = hermFischer p q * basisInner b x y := by
  simp only [hPolyFischerForm_apply, polyCoord_tmul, hermFischer_smul_left, hermFischer_smul_right,
    basisInner, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The form is Hermitian. -/
theorem hPolyFischerForm_conj (v w : HPoly A n) :
    starRingEnd ℂ (hPolyFischerForm b v w) = hPolyFischerForm b w v := by
  simp only [hPolyFischerForm_apply, map_sum, hermFischer_conj]

/-- The form is real and nonnegative on the diagonal. -/
theorem hPolyFischerForm_self_eq_ofReal (v : HPoly A n) :
    ∃ r : ℝ, 0 ≤ r ∧ hPolyFischerForm b v v = r := by
  refine ⟨∑ i, ∑ β ∈ (polyCoord b i v).support,
    (fischerFactorial β : ℝ) * ‖(polyCoord b i v).coeff β‖ ^ 2,
    Finset.sum_nonneg fun i _ => hermFischer_self_nonneg _, ?_⟩
  rw [hPolyFischerForm_apply]
  push_cast
  exact Finset.sum_congr rfl fun i _ => by rw [hermFischer_self_eq_ofReal]; push_cast; rfl

/-- **The form is positive definite.** -/
theorem hPolyFischerForm_self_eq_zero {v : HPoly A n} (h : hPolyFischerForm b v v = 0) : v = 0 := by
  rw [hPolyFischerForm_apply] at h
  have h0 := eq_zero_of_sum_hermFischer_self Finset.univ (fun i => polyCoord b i v) h
  rw [← sum_polyCoord_tmul b v]
  exact Finset.sum_eq_zero fun i hi => by rw [h0 i hi, zero_tmul]

private theorem hPolyFischerForm_add_self_eq_zero {v w : HPoly A n}
    (h : hPolyFischerForm b v v + hPolyFischerForm b w w = 0) : v = 0 ∧ w = 0 := by
  obtain ⟨r, hr, hv⟩ := hPolyFischerForm_self_eq_ofReal b v
  obtain ⟨s, hs, hw⟩ := hPolyFischerForm_self_eq_ofReal b w
  rw [hv, hw, ← Complex.ofReal_add, Complex.ofReal_eq_zero] at h
  have hr0 : r = 0 := by linarith
  have hs0 : s = 0 := by linarith
  exact ⟨hPolyFischerForm_self_eq_zero b (by rw [hv, hr0, Complex.ofReal_zero]),
    hPolyFischerForm_self_eq_zero b (by rw [hw, hs0, Complex.ofReal_zero])⟩

/-- A scalar operator `T` adjoint to `T'` for the scalar form stays so. -/
theorem hPolyFischerForm_polyOp {T T' : Module.End ℂ (HZPoly n)}
    (hT : ∀ p q, hermFischer (T p) q = hermFischer p (T' q)) (v w : HPoly A n) :
    hPolyFischerForm b (hzPolyOp A T v) w = hPolyFischerForm b v (hzPolyOp A T' w) := by
  simp only [hPolyFischerForm_apply, polyCoord_polyOp, hT]

/-- Left multiplication by `c` adjoint to `c'` for `(·, ·)_b` stays so. -/
private theorem hPolyFischerForm_coefOp {c c' : A} (hc : ∀ x y, basisInner b (c * x) y = basisInner b x (c' * y))
    (v w : HPoly A n) :
    hPolyFischerForm b (coefOp c v) w = hPolyFischerForm b v (coefOp c' w) := by
  induction v using TensorProduct.inductionOn with
  | add v v' hv hv' => simp only [map_add, LinearMap.add_apply, hv, hv']
  | tmul p x =>
    induction w using TensorProduct.inductionOn with
    | add w w' hw hw' => simp only [map_add, hw, hw']
    | tmul q y => rw [coefOp_tmul, coefOp_tmul, hPolyFischerForm_tmul, hPolyFischerForm_tmul, hc]

/-! ## `z` is adjoint to `∂_z` -/

section Adjoint

variable (𝔊 : CliffordGens A (n + n))
  (hG : ∀ a x y, basisInner b (𝔊.G a * x) y = -basisInner b x (𝔊.G a * y))

include hG

theorem basisInner_witt_mul (j : Fin n) (x y : A) :
    basisInner b (𝔊.witt j * x) y = basisInner b x (𝔊.wittDagger j * y) := by
  rw [CliffordGens.witt_eq, CliffordGens.wittDagger_eq]
  simp only [smul_mul_assoc, sub_mul, add_mul, neg_mul, basisInner_smul_left, basisInner_sub_left,
    basisInner_smul_right, basisInner_add_right, basisInner_neg_right, hG, map_div₀, map_one,
    map_ofNat, Complex.conj_I]
  ring

theorem basisInner_wittDagger_mul (j : Fin n) (x y : A) :
    basisInner b (𝔊.wittDagger j * x) y = basisInner b x (𝔊.witt j * y) := by
  rw [CliffordGens.witt_eq, CliffordGens.wittDagger_eq]
  simp only [smul_mul_assoc, sub_mul, add_mul, neg_mul, basisInner_smul_left, basisInner_add_left,
    basisInner_neg_left, basisInner_smul_right, basisInner_sub_right, hG, map_div₀, map_one,
    map_ofNat, Complex.conj_I]
  ring

/-- **`z` is adjoint to `∂_z`**: `⟨z R, S⟩ = ⟨R, ∂_z S⟩`. -/
theorem hPolyFischerForm_hz (v w : HPoly A n) :
    hPolyFischerForm b ((hPolyDW 𝔊).hz v) w = hPolyFischerForm b v ((hPolyDW 𝔊).hDirac w) := by
  rw [DiracWeylSystem.hz, DiracWeylSystem.hDirac, LinearMap.sum_apply, LinearMap.sum_apply, map_sum,
    LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_apply_eq_comp, mul_apply_eq_comp, hPolyDW_witt, hPolyDW_wittDagger, zCoord_hPolyDW,
    dz_hPolyDW, hPolyFischerForm_coefOp b (basisInner_witt_mul b 𝔊 hG j),
    hPolyFischerForm_polyOp b (fun p q => hermFischer_X_mul _ p q), ← mul_apply_eq_comp,
    ← mul_apply_eq_comp, coefOp_commute_polyOp]
  rfl

/-- **`z†` is adjoint to `∂_z†`**. -/
theorem hPolyFischerForm_hzDagger (v w : HPoly A n) :
    hPolyFischerForm b ((hPolyDW 𝔊).hzDagger v) w =
      hPolyFischerForm b v ((hPolyDW 𝔊).hDiracDagger w) := by
  rw [DiracWeylSystem.hzDagger, DiracWeylSystem.hDiracDagger, LinearMap.sum_apply,
    LinearMap.sum_apply, map_sum, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_apply_eq_comp, mul_apply_eq_comp, hPolyDW_witt, hPolyDW_wittDagger, zcCoord_hPolyDW,
    dzc_hPolyDW, hPolyFischerForm_coefOp b (basisInner_wittDagger_mul b 𝔊 hG j),
    hPolyFischerForm_polyOp b (fun p q => hermFischer_X_mul _ p q), ← mul_apply_eq_comp,
    ← mul_apply_eq_comp, coefOp_commute_polyOp]
  rfl

private theorem hPolyFischerForm_hDirac (v w : HPoly A n) :
    hPolyFischerForm b ((hPolyDW 𝔊).hDirac v) w = hPolyFischerForm b v ((hPolyDW 𝔊).hz w) := by
  rw [← hPolyFischerForm_conj, ← hPolyFischerForm_hz b 𝔊 hG, hPolyFischerForm_conj]

private theorem hPolyFischerForm_hDiracDagger (v w : HPoly A n) :
    hPolyFischerForm b ((hPolyDW 𝔊).hDiracDagger v) w =
      hPolyFischerForm b v ((hPolyDW 𝔊).hzDagger w) := by
  rw [← hPolyFischerForm_conj, ← hPolyFischerForm_hzDagger b 𝔊 hG, hPolyFischerForm_conj]

end Adjoint

/-! ## The little Fischer decomposition -/

variable (𝔊 : CliffordGens A (n + n))

/-- **`M⁺_{k,l}`**: the `h`-monogenic polynomials of degree `(k, l)`, `∂_z P = 0 = ∂_z† P`. -/
def hMonPoly (k l : ℤ) : Submodule ℂ (HPoly A n) :=
  hPolyHom A n k l ⊓ LinearMap.ker (hPolyDW 𝔊).hDirac ⊓ LinearMap.ker (hPolyDW 𝔊).hDiracDagger

/-- **`z P_{k−1,l} + z† P_{k,l−1}`**. -/
def hzRange (k l : ℤ) : Submodule ℂ (HPoly A n) :=
  (hPolyHom A n (k - 1) l).map (hPolyDW 𝔊).hz ⊔ (hPolyHom A n k (l - 1)).map (hPolyDW 𝔊).hzDagger

theorem hMonPoly_le (k l : ℤ) : hMonPoly 𝔊 k l ≤ hPolyHom A n k l := inf_le_left.trans inf_le_left

theorem hzRange_le (k l : ℤ) : hzRange 𝔊 k l ≤ hPolyHom A n k l := by
  refine sup_le ?_ ?_ <;> rintro _ ⟨v, hv, rfl⟩
  · simpa using hz_mem_hPolyHom 𝔊 hv
  · simpa using hzDagger_mem_hPolyHom 𝔊 hv

variable {𝔊} in
private theorem hPolyFischerForm_hMonPoly_hzRange
    (hG : ∀ a x y, basisInner b (𝔊.G a * x) y = -basisInner b x (𝔊.G a * y)) {k l : ℤ}
    {u w : HPoly A n} (hu : u ∈ hMonPoly 𝔊 k l) (hw : w ∈ hzRange 𝔊 k l) :
    hPolyFischerForm b u w = 0 := by
  obtain ⟨⟨-, hu1⟩, hu2⟩ := hu
  replace hu1 : (hPolyDW 𝔊).hDirac u = 0 := hu1
  replace hu2 : (hPolyDW 𝔊).hDiracDagger u = 0 := hu2
  obtain ⟨_, ⟨y, -, rfl⟩, _, ⟨z, -, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hw
  rw [map_add, ← hPolyFischerForm_hDirac b 𝔊 hG, ← hPolyFischerForm_hDiracDagger b 𝔊 hG, hu1, hu2]
  simp

/-- **The little Fischer decomposition** [BDeSS08b, Theorem 3]:
`P_{k,l} = M⁺_{k,l} ⊕⊥ (z P_{k−1,l} + z† P_{k,l−1})`. -/
theorem hPolyFischer_little [FiniteDimensional ℂ A]
    (hG : ∀ a x y, basisInner b (𝔊.G a * x) y = -basisInner b x (𝔊.G a * y)) (k l : ℤ) :
    hMonPoly 𝔊 k l ⊔ hzRange 𝔊 k l = hPolyHom A n k l ∧
      Disjoint (hMonPoly 𝔊 k l) (hzRange 𝔊 k l) ∧
      ∀ u ∈ hMonPoly 𝔊 k l, ∀ w ∈ hzRange 𝔊 k l, hPolyFischerForm b u w = 0 := by
  set B := hPolyFischerForm (n := n) b
  set P := HPoly A n
  set fst := LinearMap.fst ℂ P P
  set snd := LinearMap.snd ℂ P P
  set BN : P × P →ₗ⋆[ℂ] P × P →ₗ[ℂ] ℂ := (B.compl₂ fst).comp fst + (B.compl₂ snd).comp snd
  have hBN : ∀ x y : P × P, BN x y = B x.1 y.1 + B x.2 y.2 := fun x y => rfl
  set T : P →ₗ[ℂ] P × P := (hPolyDW 𝔊).hDirac.prod (hPolyDW 𝔊).hDiracDagger
  set S : P × P →ₗ[ℂ] P := (hPolyDW 𝔊).hz.coprod (hPolyDW 𝔊).hzDagger
  set W := (hPolyHom A n (k - 1) l).prod (hPolyHom A n k (l - 1))
  have hker : hPolyHom A n k l ⊓ LinearMap.ker T = hMonPoly 𝔊 k l := by
    rw [LinearMap.ker_prod, ← inf_assoc]; rfl
  have hmap : W.map S = hzRange 𝔊 k l := LinearMap.map_coprod_prod _ _ _ _
  have : FiniteDimensional ℂ W := by
    refine Submodule.finiteDimensional_of_le (S₂ := (hPolyHom A n (k - 1) l).map (LinearMap.inl ℂ P P) ⊔
      (hPolyHom A n k (l - 1)).map (LinearMap.inr ℂ P P)) ?_
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    exact Submodule.mem_sup.2 ⟨(x, 0), ⟨x, hx, rfl⟩, (0, y), ⟨y, hy, rfl⟩, by simp⟩
  have hST : ∀ v ∈ hPolyHom A n k l, ∀ w ∈ W, B (S w) v = BN w (T v) := by
    intro v _ w _
    change B ((hPolyDW 𝔊).hz w.1 + (hPolyDW 𝔊).hzDagger w.2) v =
      B w.1 ((hPolyDW 𝔊).hDirac v) + B w.2 ((hPolyDW 𝔊).hDiracDagger v)
    rw [map_add, LinearMap.add_apply, hPolyFischerForm_hz b 𝔊 hG, hPolyFischerForm_hzDagger b 𝔊 hG]
  refine ⟨?_, ?_, fun u hu w hw => hPolyFischerForm_hMonPoly_hzRange b hG hu hw⟩
  · rw [← hker, ← hmap]
    refine sup_ker_map_adjoint_eq B BN T S _ W (fun v _ h => hPolyFischerForm_self_eq_zero b h)
      (fun w _ h => Prod.ext_iff.2 (hPolyFischerForm_add_self_eq_zero b h)) ?_ hST ?_ ?_
    · intro v hv w hw
      rw [← hPolyFischerForm_conj, hST v hv w hw, hBN, hBN, map_add, hPolyFischerForm_conj,
        hPolyFischerForm_conj]
    · intro v hv
      exact ⟨hDirac_mem_hPolyHom 𝔊 hv, hDiracDagger_mem_hPolyHom 𝔊 hv⟩
    · rintro ⟨w₁, w₂⟩ ⟨h₁, h₂⟩
      exact hzRange_le 𝔊 k l (by rw [← hmap]; exact ⟨_, ⟨h₁, h₂⟩, rfl⟩)
  · rw [← hker, ← hmap]
    exact disjoint_ker_map_adjoint B BN T S _ W (fun v _ h => hPolyFischerForm_self_eq_zero b h) hST

/-! ## Polynomials built from `h`-monogenics by `s` factors `z`, `z†` -/

/-- **`𝒲ₛ`**: `𝒲₀` the `h`-monogenic polynomials, `𝒲ₛ₊₁ = z 𝒲ₛ + z† 𝒲ₛ`. -/
def hzWordSpace : ℕ → Submodule ℂ (HPoly A n)
  | 0 => LinearMap.ker (hPolyDW 𝔊).hDirac ⊓ LinearMap.ker (hPolyDW 𝔊).hDiracDagger
  | s + 1 => (hzWordSpace s).map (hPolyDW 𝔊).hz ⊔ (hzWordSpace s).map (hPolyDW 𝔊).hzDagger

theorem hz_mem_hzWordSpace {s : ℕ} {x : HPoly A n} (hx : x ∈ hzWordSpace 𝔊 s) :
    (hPolyDW 𝔊).hz x ∈ hzWordSpace 𝔊 (s + 1) :=
  Submodule.mem_sup_left ⟨x, hx, rfl⟩

theorem hzDagger_mem_hzWordSpace {s : ℕ} {x : HPoly A n} (hx : x ∈ hzWordSpace 𝔊 s) :
    (hPolyDW 𝔊).hzDagger x ∈ hzWordSpace 𝔊 (s + 1) :=
  Submodule.mem_sup_right ⟨x, hx, rfl⟩

private theorem mem_hzWordSpace_succ {s : ℕ} {x : HPoly A n} (hx : x ∈ hzWordSpace 𝔊 (s + 1)) :
    ∃ y ∈ hzWordSpace 𝔊 s, ∃ y' ∈ hzWordSpace 𝔊 s,
      x = (hPolyDW 𝔊).hz y + (hPolyDW 𝔊).hzDagger y' := by
  obtain ⟨_, ⟨y, hy, rfl⟩, _, ⟨y', hy', rfl⟩, rfl⟩ := Submodule.mem_sup.1 hx
  exact ⟨y, hy, y', hy', rfl⟩

/-- An operator `T` with `T z = z (T + c)`, `T z† = z† (T + c')` and keeping `𝒲₀` keeps every
`𝒲ₛ`. -/
private theorem mem_hzWordSpace_of_commute {T : Module.End ℂ (HPoly A n)} {c c' : ℂ}
    (hz : T * (hPolyDW 𝔊).hz = (hPolyDW 𝔊).hz * T + c • (hPolyDW 𝔊).hz)
    (hzd : T * (hPolyDW 𝔊).hzDagger = (hPolyDW 𝔊).hzDagger * T + c' • (hPolyDW 𝔊).hzDagger)
    (h0 : ∀ x ∈ hzWordSpace 𝔊 0, T x ∈ hzWordSpace 𝔊 0) :
    ∀ s, ∀ x ∈ hzWordSpace 𝔊 s, T x ∈ hzWordSpace 𝔊 s := by
  intro s
  induction s with
  | zero => exact h0
  | succ s ih =>
    intro x hx
    obtain ⟨y, hy, y', hy', rfl⟩ := mem_hzWordSpace_succ 𝔊 hx
    rw [map_add, ← mul_apply_eq_comp, ← mul_apply_eq_comp, hz, hzd]
    simp only [LinearMap.add_apply, mul_apply_eq_comp, LinearMap.smul_apply, ← map_smul]
    exact add_mem (add_mem (hz_mem_hzWordSpace 𝔊 (ih y hy)) (hz_mem_hzWordSpace 𝔊 (Submodule.smul_mem _ _ hy)))
      (add_mem (hzDagger_mem_hzWordSpace 𝔊 (ih y' hy'))
        (hzDagger_mem_hzWordSpace 𝔊 (Submodule.smul_mem _ _ hy')))

private theorem hEuler_mem_hzWordSpace (s : ℕ) {x : HPoly A n} (hx : x ∈ hzWordSpace 𝔊 s) :
    (hPolyDW 𝔊).hEuler x ∈ hzWordSpace 𝔊 s := by
  refine mem_hzWordSpace_of_commute 𝔊 (c := 1) (c' := 0) (by rw [one_smul, (hPolyDW 𝔊).hEuler_mul_hz])
    (by rw [zero_smul, add_zero, (hPolyDW 𝔊).hEuler_mul_hzDagger]) ?_ s x hx
  rintro x ⟨h1, h2⟩
  refine ⟨?_, ?_⟩
  · change (hPolyDW 𝔊).hDirac _ = 0
    rw [← mul_apply_eq_comp, (hPolyDW 𝔊).hDirac_mul_hEuler, LinearMap.add_apply, mul_apply_eq_comp,
      show (hPolyDW 𝔊).hDirac x = 0 from h1, map_zero, add_zero]
  · change (hPolyDW 𝔊).hDiracDagger _ = 0
    rw [← mul_apply_eq_comp, (hPolyDW 𝔊).hDiracDagger_mul_hEuler, mul_apply_eq_comp,
      show (hPolyDW 𝔊).hDiracDagger x = 0 from h2, map_zero]

private theorem hEulerDagger_mem_hzWordSpace (s : ℕ) {x : HPoly A n} (hx : x ∈ hzWordSpace 𝔊 s) :
    (hPolyDW 𝔊).hEulerDagger x ∈ hzWordSpace 𝔊 s := by
  refine mem_hzWordSpace_of_commute 𝔊 (c := 0) (c' := 1)
    (by rw [zero_smul, add_zero, (hPolyDW 𝔊).hEulerDagger_mul_hz])
    (by rw [one_smul, (hPolyDW 𝔊).hEulerDagger_mul_hzDagger]) ?_ s x hx
  rintro x ⟨h1, h2⟩
  refine ⟨?_, ?_⟩
  · change (hPolyDW 𝔊).hDirac _ = 0
    rw [← mul_apply_eq_comp, (hPolyDW 𝔊).hDirac_mul_hEulerDagger, mul_apply_eq_comp,
      show (hPolyDW 𝔊).hDirac x = 0 from h1, map_zero]
  · change (hPolyDW 𝔊).hDiracDagger _ = 0
    rw [← mul_apply_eq_comp, (hPolyDW 𝔊).hDiracDagger_mul_hEulerDagger, LinearMap.add_apply,
      mul_apply_eq_comp, show (hPolyDW 𝔊).hDiracDagger x = 0 from h2, map_zero, add_zero]

private theorem spinEuler_mem_hzWordSpace (s : ℕ) {x : HPoly A n} (hx : x ∈ hzWordSpace 𝔊 s) :
    (hPolyDW 𝔊).spinEuler x ∈ hzWordSpace 𝔊 s := by
  refine mem_hzWordSpace_of_commute 𝔊 (c := -1) (c' := 1)
    (by rw [(hPolyDW 𝔊).spinEuler_mul_hz, sub_eq_add_neg, ← neg_one_smul ℂ (hPolyDW 𝔊).hz])
    (by rw [one_smul, (hPolyDW 𝔊).spinEuler_mul_hzDagger]) ?_ s x hx
  rintro x ⟨h1, h2⟩
  have h1' : (hPolyDW 𝔊).hDirac x = 0 := h1
  have h2' : (hPolyDW 𝔊).hDiracDagger x = 0 := h2
  have e1 : (hPolyDW 𝔊).hDirac * (hPolyDW 𝔊).spinEuler =
      (hPolyDW 𝔊).spinEuler * (hPolyDW 𝔊).hDirac - (hPolyDW 𝔊).hDirac := by
    rw [(hPolyDW 𝔊).spinEuler_mul_hDirac]; abel
  have e2 : (hPolyDW 𝔊).hDiracDagger * (hPolyDW 𝔊).spinEuler =
      (hPolyDW 𝔊).spinEuler * (hPolyDW 𝔊).hDiracDagger + (hPolyDW 𝔊).hDiracDagger := by
    rw [(hPolyDW 𝔊).spinEuler_mul_hDiracDagger]; abel
  refine ⟨?_, ?_⟩
  · change (hPolyDW 𝔊).hDirac _ = 0
    rw [← mul_apply_eq_comp, e1, LinearMap.sub_apply, mul_apply_eq_comp, h1', map_zero, sub_zero]
  · change (hPolyDW 𝔊).hDiracDagger _ = 0
    rw [← mul_apply_eq_comp, e2, LinearMap.add_apply, mul_apply_eq_comp, h2', map_zero, add_zero]

/-- **`∂_z`, `∂_z†` lower `𝒲ₛ₊₁` into `𝒲ₛ`.** -/
private theorem hDirac_mem_hzWordSpace (s : ℕ) :
    ∀ x ∈ hzWordSpace 𝔊 (s + 1), (hPolyDW 𝔊).hDirac x ∈ hzWordSpace 𝔊 s ∧
      (hPolyDW 𝔊).hDiracDagger x ∈ hzWordSpace 𝔊 s := by
  set S := hPolyDW 𝔊
  -- `z ∂ y`, `z† ∂ y`, `z ∂† y`, `z† ∂† y` stay in `𝒲ₛ` for `y ∈ 𝒲ₛ`
  have low : ∀ s, (∀ x ∈ hzWordSpace 𝔊 (s + 1), S.hDirac x ∈ hzWordSpace 𝔊 s ∧
      S.hDiracDagger x ∈ hzWordSpace 𝔊 s) → ∀ y ∈ hzWordSpace 𝔊 (s + 1),
      S.hz (S.hDirac y) ∈ hzWordSpace 𝔊 (s + 1) ∧ S.hz (S.hDiracDagger y) ∈ hzWordSpace 𝔊 (s + 1) ∧
      S.hzDagger (S.hDirac y) ∈ hzWordSpace 𝔊 (s + 1) ∧
      S.hzDagger (S.hDiracDagger y) ∈ hzWordSpace 𝔊 (s + 1) := fun s ih y hy =>
    ⟨hz_mem_hzWordSpace 𝔊 (ih y hy).1, hz_mem_hzWordSpace 𝔊 (ih y hy).2,
      hzDagger_mem_hzWordSpace 𝔊 (ih y hy).1, hzDagger_mem_hzWordSpace 𝔊 (ih y hy).2⟩
  have e1 : ∀ y, S.hDirac (S.hz y) = S.spinEuler y + S.hEuler y - S.hz (S.hDirac y) := fun y => by
    rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← LinearMap.add_apply, ← S.hz_mul_hDirac_add]
    simp
  have e2 : ∀ y, S.hDirac (S.hzDagger y) = -S.hzDagger (S.hDirac y) := fun y => by
    have h := congrArg (fun T : Module.End ℂ (HPoly A n) => T y) S.hzDagger_mul_hDirac_add
    simp only [LinearMap.add_apply, mul_apply_eq_comp, LinearMap.zero_apply] at h
    exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans h)
  have e3 : ∀ y, S.hDiracDagger (S.hz y) = -S.hz (S.hDiracDagger y) := fun y => by
    have h := congrArg (fun T : Module.End ℂ (HPoly A n) => T y) S.hz_mul_hDiracDagger_add
    simp only [LinearMap.add_apply, mul_apply_eq_comp, LinearMap.zero_apply] at h
    exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans h)
  have e4 : ∀ y, S.hDiracDagger (S.hzDagger y) =
      (n : ℂ) • y - S.spinEuler y + S.hEulerDagger y - S.hzDagger (S.hDiracDagger y) := fun y => by
    have := S.hzDagger_mul_hDiracDagger_add
    rw [← mul_apply_eq_comp, ← mul_apply_eq_comp,
      show S.hDiracDagger * S.hzDagger = ((n : Module.End ℂ (HPoly A n)) - S.spinEuler) +
        S.hEulerDagger - S.hzDagger * S.hDiracDagger by rw [← this]; abel]
    simp [Nat.cast_smul_eq_nsmul]
  induction s with
  | zero =>
    intro x hx
    obtain ⟨y, hy, y', hy', rfl⟩ := mem_hzWordSpace_succ 𝔊 hx
    have hy0 : S.hDirac y = 0 := hy.1
    have hy1 : S.hDiracDagger y = 0 := hy.2
    have hy0' : S.hDirac y' = 0 := hy'.1
    have hy1' : S.hDiracDagger y' = 0 := hy'.2
    rw [map_add, map_add, e1, e2, e3, e4, hy0, hy1, hy0', hy1']
    simp only [map_zero, sub_zero, neg_zero, add_zero, zero_add]
    exact ⟨add_mem (spinEuler_mem_hzWordSpace 𝔊 0 hy) (hEuler_mem_hzWordSpace 𝔊 0 hy),
      add_mem (sub_mem (Submodule.smul_mem _ _ hy') (spinEuler_mem_hzWordSpace 𝔊 0 hy'))
        (hEulerDagger_mem_hzWordSpace 𝔊 0 hy')⟩
  | succ s ih =>
    intro x hx
    obtain ⟨y, hy, y', hy', rfl⟩ := mem_hzWordSpace_succ 𝔊 hx
    obtain ⟨a1, a2, a3, a4⟩ := low s ih y hy
    obtain ⟨b1, b2, b3, b4⟩ := low s ih y' hy'
    rw [map_add, map_add, e1, e2, e3, e4]
    exact ⟨add_mem (sub_mem (add_mem (spinEuler_mem_hzWordSpace 𝔊 _ hy)
      (hEuler_mem_hzWordSpace 𝔊 _ hy)) a1) (neg_mem b3),
      add_mem (neg_mem a2) (sub_mem (add_mem (sub_mem (Submodule.smul_mem _ _ hy')
        (spinEuler_mem_hzWordSpace 𝔊 _ hy')) (hEulerDagger_mem_hzWordSpace 𝔊 _ hy')) b4)⟩

variable {𝔊} in
/-- **`𝒲ₛ ⊥ 𝒲ₜ` for `s ≠ t`.** -/
theorem hPolyFischerForm_hzWordSpace_eq_zero
    (hG : ∀ a x y, basisInner b (𝔊.G a * x) y = -basisInner b x (𝔊.G a * y)) {s t : ℕ} (hst : s ≠ t)
    {x y : HPoly A n} (hx : x ∈ hzWordSpace 𝔊 t) (hy : y ∈ hzWordSpace 𝔊 s) :
    hPolyFischerForm b x y = 0 := by
  have key : ∀ s t, s < t → ∀ x ∈ hzWordSpace 𝔊 t, ∀ y ∈ hzWordSpace 𝔊 s,
      hPolyFischerForm b x y = 0 := by
    intro s
    induction s with
    | zero =>
      intro t ht x hx y hy
      obtain ⟨t, rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
      obtain ⟨u, -, u', -, rfl⟩ := mem_hzWordSpace_succ 𝔊 hx
      have hy0 : (hPolyDW 𝔊).hDirac y = 0 := hy.1
      have hy1 : (hPolyDW 𝔊).hDiracDagger y = 0 := hy.2
      rw [map_add, LinearMap.add_apply, hPolyFischerForm_hz b 𝔊 hG,
        hPolyFischerForm_hzDagger b 𝔊 hG, hy0, hy1, map_zero, map_zero, add_zero]
    | succ s ih =>
      intro t ht x hx y hy
      obtain ⟨t, rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
      obtain ⟨u, hu, u', hu', rfl⟩ := mem_hzWordSpace_succ 𝔊 hy
      have hl := hDirac_mem_hzWordSpace 𝔊 t x hx
      rw [map_add, ← hPolyFischerForm_hDirac b 𝔊 hG, ← hPolyFischerForm_hDiracDagger b 𝔊 hG,
        ih t (by omega) _ hl.1 u hu, ih t (by omega) _ hl.2 u' hu', add_zero]
  rcases Nat.lt_or_gt_of_ne hst with h | h
  · exact key s t h x hx y hy
  · rw [← hPolyFischerForm_conj, key t s h y hy x hx, map_zero]

/-! ## `z P + z† Q = 0` -/

private theorem hz_add_hzDagger_eq_zero {P Q : HPoly A n}
    (h : (hPolyDW 𝔊).hz P + (hPolyDW 𝔊).hzDagger Q = 0) :
    (hPolyDW 𝔊).hz P = 0 ∧ (hPolyDW 𝔊).hzDagger Q = 0 := by
  set S := hPolyDW 𝔊
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [S, DiracWeylSystem.hz, DiracWeylSystem.hzDagger]
  have hzz : ∀ x, S.hz (S.hz x) = 0 := fun x => by
    rw [← mul_apply_eq_comp, S.hz_mul_hz, LinearMap.zero_apply]
  have hdd : ∀ x, S.hzDagger (S.hzDagger x) = 0 := fun x => by
    rw [← mul_apply_eq_comp, S.hzDagger_mul_hzDagger, LinearMap.zero_apply]
  have hN : ∀ x, S.hNormSq x = S.hz (S.hzDagger x) + S.hzDagger (S.hz x) := fun x => by
    rw [← S.hz_mul_hzDagger_add, LinearMap.add_apply, mul_apply_eq_comp, mul_apply_eq_comp]
  have hu : S.hz P = -S.hzDagger Q := eq_neg_of_add_eq_zero_left h
  have hv : S.hzDagger Q = -S.hz P := eq_neg_of_add_eq_zero_left ((add_comm _ _).trans h)
  constructor
  · refine hNormSq_hPolyDW_injective 𝔊 hn ?_
    rw [map_zero, hN, hzz, map_zero, add_zero, hu, map_neg, hdd, neg_zero, map_zero]
  · refine hNormSq_hPolyDW_injective 𝔊 hn ?_
    rw [map_zero, hN, hdd, map_zero, zero_add, hv, map_neg, hzz, neg_zero, map_zero]

/-! ## The words `wₛ = z z† z ⋯`, `w'ₛ = z† z z† ⋯` -/

/-- `hzWord true s = z z† z ⋯` and `hzWord false s = z† z z† ⋯`, `s` factors. -/
def hzWord : Bool → ℕ → Module.End ℂ (HPoly A n)
  | _, 0 => 1
  | true, s + 1 => (hPolyDW 𝔊).hz * hzWord false s
  | false, s + 1 => (hPolyDW 𝔊).hzDagger * hzWord true s

/-- The degree in `z`, `z^c` added by `hzWord bb s`. -/
def hzWordDeg : Bool → ℕ → ℕ × ℕ
  | true, s => ((s + 1) / 2, s / 2)
  | false, s => (s / 2, (s + 1) / 2)

theorem hzWord_mem_hPolyHom (s : ℕ) :
    ∀ (bb : Bool) {k l : ℤ} {v : HPoly A n},
      v ∈ hPolyHom A n (k - (hzWordDeg bb s).1) (l - (hzWordDeg bb s).2) →
      hzWord 𝔊 bb s v ∈ hPolyHom A n k l := by
  induction s with
  | zero => intro bb k l v hv; cases bb <;> simpa [hzWord, hzWordDeg] using hv
  | succ s ih =>
    intro bb k l v hv
    cases bb
    · have h := ih true (k := k) (l := l - 1) (v := v) (by
        simp only [hzWordDeg] at hv ⊢; convert hv using 2; omega)
      simpa [hzWord] using hzDagger_mem_hPolyHom 𝔊 h
    · have h := ih false (k := k - 1) (l := l) (v := v) (by
        simp only [hzWordDeg] at hv ⊢; convert hv using 2; omega)
      simpa [hzWord] using hz_mem_hPolyHom 𝔊 h

theorem hzWord_mem_hzWordSpace (s : ℕ) :
    ∀ (bb : Bool) {v : HPoly A n}, v ∈ hzWordSpace 𝔊 0 → hzWord 𝔊 bb s v ∈ hzWordSpace 𝔊 s := by
  induction s with
  | zero => intro bb v hv; cases bb <;> exact hv
  | succ s ih =>
    intro bb v hv
    cases bb
    · exact hzDagger_mem_hzWordSpace 𝔊 (ih true hv)
    · exact hz_mem_hzWordSpace 𝔊 (ih false hv)

theorem hzWord_true_two_mul (p : ℕ) :
    hzWord 𝔊 true (2 * p) = ((hPolyDW 𝔊).hz * (hPolyDW 𝔊).hzDagger) ^ p := by
  induction p with
  | zero => rfl
  | succ p ih =>
    rw [show 2 * (p + 1) = 2 * p + 1 + 1 by ring, hzWord, hzWord, ih, pow_succ', mul_assoc]

theorem hzWord_false_two_mul (p : ℕ) :
    hzWord 𝔊 false (2 * p) = ((hPolyDW 𝔊).hzDagger * (hPolyDW 𝔊).hz) ^ p := by
  induction p with
  | zero => rfl
  | succ p ih =>
    rw [show 2 * (p + 1) = 2 * p + 1 + 1 by ring, hzWord, hzWord, ih, pow_succ', mul_assoc]

theorem hzWord_true_two_mul_add_one (p : ℕ) :
    hzWord 𝔊 true (2 * p + 1) = (hPolyDW 𝔊).hz * ((hPolyDW 𝔊).hzDagger * (hPolyDW 𝔊).hz) ^ p := by
  rw [hzWord, hzWord_false_two_mul]

private theorem hzWord_false_two_mul_add_one (p : ℕ) :
    hzWord 𝔊 false (2 * p + 1) =
      (hPolyDW 𝔊).hzDagger * ((hPolyDW 𝔊).hz * (hPolyDW 𝔊).hzDagger) ^ p := by
  rw [hzWord, hzWord_true_two_mul]

private theorem hz_mul_hzWord_true (s : ℕ) : (hPolyDW 𝔊).hz * hzWord 𝔊 true (s + 1) = 0 := by
  rw [hzWord, ← mul_assoc, (hPolyDW 𝔊).hz_mul_hz, zero_mul]

private theorem hzDagger_mul_hzWord_false (s : ℕ) :
    (hPolyDW 𝔊).hzDagger * hzWord 𝔊 false (s + 1) = 0 := by
  rw [hzWord, ← mul_assoc, (hPolyDW 𝔊).hzDagger_mul_hzDagger, zero_mul]

/-! ## The orthogonal Fischer decomposition -/

private theorem hMonPoly_congr {k l k' l' : ℤ} (hk : k = k') (hl : l = l') :
    hMonPoly 𝔊 k l = hMonPoly (n := n) 𝔊 k' l' := by
  subst hk hl; rfl

theorem hMonPoly_le_hzWordSpace (k l : ℤ) : hMonPoly 𝔊 k l ≤ hzWordSpace 𝔊 0 :=
  fun _ h => ⟨h.1.2, h.2⟩

/-- **The `s`-th piece** `wₛ M⁺ + w'ₛ M⁺` of `P_{k,l}`. -/
def hPolyPiece (k l : ℤ) (s : ℕ) : Submodule ℂ (HPoly A n) :=
  (hMonPoly 𝔊 (k - (hzWordDeg true s).1) (l - (hzWordDeg true s).2)).map (hzWord 𝔊 true s) ⊔
    (hMonPoly 𝔊 (k - (hzWordDeg false s).1) (l - (hzWordDeg false s).2)).map (hzWord 𝔊 false s)

theorem hPolyPiece_le_hPolyHom (k l : ℤ) (s : ℕ) : hPolyPiece 𝔊 k l s ≤ hPolyHom A n k l :=
  sup_le (by rintro _ ⟨v, hv, rfl⟩; exact hzWord_mem_hPolyHom 𝔊 s true (hMonPoly_le 𝔊 _ _ hv))
    (by rintro _ ⟨v, hv, rfl⟩; exact hzWord_mem_hPolyHom 𝔊 s false (hMonPoly_le 𝔊 _ _ hv))

private theorem hPolyPiece_le_hzWordSpace (k l : ℤ) (s : ℕ) : hPolyPiece 𝔊 k l s ≤ hzWordSpace 𝔊 s :=
  sup_le
    (by rintro _ ⟨v, hv, rfl⟩
        exact hzWord_mem_hzWordSpace 𝔊 s true (hMonPoly_le_hzWordSpace 𝔊 _ _ hv))
    (by rintro _ ⟨v, hv, rfl⟩
        exact hzWord_mem_hzWordSpace 𝔊 s false (hMonPoly_le_hzWordSpace 𝔊 _ _ hv))

private theorem hPolyPiece_zero (k l : ℤ) : hPolyPiece 𝔊 k l 0 = hMonPoly 𝔊 k l := by
  simp [hPolyPiece, hzWordDeg, hzWord, Module.End.one_eq_id]

private theorem hz_mem_hPolyPiece {k l : ℤ} {s : ℕ} {x : HPoly A n} (hx : x ∈ hPolyPiece 𝔊 (k - 1) l s) :
    (hPolyDW 𝔊).hz x ∈ hPolyPiece 𝔊 k l (s + 1) := by
  obtain ⟨_, ⟨P, hP, rfl⟩, _, ⟨Q, hQ, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hx
  rw [map_add]
  refine Submodule.mem_sup_left (add_mem ?_ ?_)
  · rcases s with _ | s
    · refine ⟨P, ?_, rfl⟩
      rw [hMonPoly_congr 𝔊 (k' := k - 1 - (hzWordDeg true 0).1) (l' := l - (hzWordDeg true 0).2)
        (by simp [hzWordDeg]) (by simp [hzWordDeg])]
      exact hP
    · rw [← mul_apply_eq_comp, hz_mul_hzWord_true, LinearMap.zero_apply]; exact zero_mem _
  · refine ⟨Q, ?_, rfl⟩
    rw [hMonPoly_congr 𝔊 (k' := k - 1 - (hzWordDeg false s).1) (l' := l - (hzWordDeg false s).2)
      (by simp only [hzWordDeg]; push_cast; omega) (by simp only [hzWordDeg])]
    exact hQ

private theorem hzDagger_mem_hPolyPiece {k l : ℤ} {s : ℕ} {x : HPoly A n}
    (hx : x ∈ hPolyPiece 𝔊 k (l - 1) s) : (hPolyDW 𝔊).hzDagger x ∈ hPolyPiece 𝔊 k l (s + 1) := by
  obtain ⟨_, ⟨P, hP, rfl⟩, _, ⟨Q, hQ, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hx
  rw [map_add]
  refine Submodule.mem_sup_right (add_mem ?_ ?_)
  · refine ⟨P, ?_, rfl⟩
    rw [hMonPoly_congr 𝔊 (k' := k - (hzWordDeg true s).1) (l' := l - 1 - (hzWordDeg true s).2)
      (by simp only [hzWordDeg]) (by simp only [hzWordDeg]; push_cast; omega)]
    exact hP
  · rcases s with _ | s
    · refine ⟨Q, ?_, rfl⟩
      rw [hMonPoly_congr 𝔊 (k' := k - (hzWordDeg false 0).1) (l' := l - 1 - (hzWordDeg false 0).2)
        (by simp [hzWordDeg]) (by simp [hzWordDeg])]
      exact hQ
    · rw [← mul_apply_eq_comp, hzDagger_mul_hzWord_false, LinearMap.zero_apply]; exact zero_mem _

variable {𝔊} in
/-- **The pieces span**: `P_{k,l} = ∑ₛ (wₛ M⁺ + w'ₛ M⁺)`. -/
theorem iSup_hPolyPiece [FiniteDimensional ℂ A]
    (hG : ∀ a x y, basisInner b (𝔊.G a * x) y = -basisInner b x (𝔊.G a * y)) (k l : ℤ) :
    ⨆ s, hPolyPiece 𝔊 k l s = hPolyHom A n k l := by
  refine le_antisymm (iSup_le fun s => hPolyPiece_le_hPolyHom 𝔊 k l s) ?_
  suffices h : ∀ N : ℕ, ∀ k l : ℤ, k + l ≤ N → hPolyHom A n k l ≤ ⨆ s, hPolyPiece 𝔊 k l s by
    exact h (k + l).toNat k l (by omega)
  intro N
  induction N with
  | zero =>
    intro k l hkl
    rcases lt_or_ge k 0 with hk | hk
    · rw [hPolyHom_eq_bot_of_neg_left hk]; exact bot_le
    rcases lt_or_ge l 0 with hl | hl
    · rw [hPolyHom_eq_bot_of_neg_right hl]; exact bot_le
    rw [← (hPolyFischer_little b 𝔊 hG k l).1, hzRange, hPolyHom_eq_bot_of_neg_left (by omega),
      hPolyHom_eq_bot_of_neg_right (by omega), Submodule.map_bot, Submodule.map_bot, sup_bot_eq,
      sup_bot_eq, ← hPolyPiece_zero]
    exact le_iSup (hPolyPiece 𝔊 k l) 0
  | succ N ih =>
    intro k l hkl
    rw [← (hPolyFischer_little b 𝔊 hG k l).1, hzRange]
    refine sup_le ?_ (sup_le ?_ ?_)
    · rw [← hPolyPiece_zero]; exact le_iSup (hPolyPiece 𝔊 k l) 0
    · rintro _ ⟨x, hx, rfl⟩
      have hx' := ih (k - 1) l (by push_cast at hkl ⊢; omega) hx
      refine Submodule.iSup_induction (hPolyPiece 𝔊 (k - 1) l)
        (motive := fun x => (hPolyDW 𝔊).hz x ∈ ⨆ s, hPolyPiece 𝔊 k l s) hx' ?_ ?_ ?_
      · exact fun s y hy => Submodule.mem_iSup_of_mem (s + 1) (hz_mem_hPolyPiece 𝔊 hy)
      · rw [map_zero]; exact zero_mem _
      · intro y y' hy hy'; rw [map_add]; exact add_mem hy hy'
    · rintro _ ⟨x, hx, rfl⟩
      have hx' := ih k (l - 1) (by push_cast at hkl ⊢; omega) hx
      refine Submodule.iSup_induction (hPolyPiece 𝔊 k (l - 1))
        (motive := fun x => (hPolyDW 𝔊).hzDagger x ∈ ⨆ s, hPolyPiece 𝔊 k l s) hx' ?_ ?_ ?_
      · exact fun s y hy => Submodule.mem_iSup_of_mem (s + 1) (hzDagger_mem_hPolyPiece 𝔊 hy)
      · rw [map_zero]; exact zero_mem _
      · intro y y' hy hy'; rw [map_add]; exact add_mem hy hy'

variable {𝔊} in
/-- **The pieces are mutually orthogonal.** -/
theorem hPolyPiece_orthogonal
    (hG : ∀ a x y, basisInner b (𝔊.G a * x) y = -basisInner b x (𝔊.G a * y)) (k l : ℤ) {s t : ℕ}
    (hst : s ≠ t) {x y : HPoly A n} (hx : x ∈ hPolyPiece 𝔊 k l s) (hy : y ∈ hPolyPiece 𝔊 k l t) :
    hPolyFischerForm b x y = 0 :=
  hPolyFischerForm_hzWordSpace_eq_zero b hG (Ne.symm hst) (hPolyPiece_le_hzWordSpace 𝔊 k l s hx)
    (hPolyPiece_le_hzWordSpace 𝔊 k l t hy)

/-! ## The splitting of `z P_{k−1,l} + z† P_{k,l−1}` -/

/-- **`z M⁺_{k−1,l} + z† M⁺_{k,l−1}`**. -/
def hzMonRange (k l : ℤ) : Submodule ℂ (HPoly A n) :=
  (hMonPoly 𝔊 (k - 1) l).map (hPolyDW 𝔊).hz ⊔ (hMonPoly 𝔊 k (l - 1)).map (hPolyDW 𝔊).hzDagger

/-- **`z z† P_{k−1,l−1} + z† z P_{k−1,l−1}`**. -/
def hzzRange (k l : ℤ) : Submodule ℂ (HPoly A n) :=
  (hPolyHom A n (k - 1) (l - 1)).map ((hPolyDW 𝔊).hz * (hPolyDW 𝔊).hzDagger) ⊔
    (hPolyHom A n (k - 1) (l - 1)).map ((hPolyDW 𝔊).hzDagger * (hPolyDW 𝔊).hz)

private theorem hzMonRange_le_hzWordSpace (k l : ℤ) : hzMonRange 𝔊 k l ≤ hzWordSpace 𝔊 1 :=
  sup_le (by rintro _ ⟨v, hv, rfl⟩; exact hz_mem_hzWordSpace 𝔊 (hMonPoly_le_hzWordSpace 𝔊 _ _ hv))
    (by rintro _ ⟨v, hv, rfl⟩; exact hzDagger_mem_hzWordSpace 𝔊 (hMonPoly_le_hzWordSpace 𝔊 _ _ hv))

variable {𝔊} in
private theorem hPolyFischerForm_hzMonRange_hzzRange
    (hG : ∀ a x y, basisInner b (𝔊.G a * x) y = -basisInner b x (𝔊.G a * y)) {k l : ℤ}
    {u w : HPoly A n} (hu : u ∈ hzMonRange 𝔊 k l) (hw : w ∈ hzzRange 𝔊 k l) :
    hPolyFischerForm b u w = 0 := by
  have h1 := hDirac_mem_hzWordSpace 𝔊 0 u (hzMonRange_le_hzWordSpace 𝔊 k l hu)
  have a1 : (hPolyDW 𝔊).hDiracDagger ((hPolyDW 𝔊).hDirac u) = 0 := h1.1.2
  have a2 : (hPolyDW 𝔊).hDirac ((hPolyDW 𝔊).hDiracDagger u) = 0 := h1.2.1
  obtain ⟨_, ⟨R, -, rfl⟩, _, ⟨R', -, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hw
  rw [map_add, mul_apply_eq_comp, mul_apply_eq_comp, ← hPolyFischerForm_hDirac b 𝔊 hG,
    ← hPolyFischerForm_hDiracDagger b 𝔊 hG, a1, ← hPolyFischerForm_hDiracDagger b 𝔊 hG,
    ← hPolyFischerForm_hDirac b 𝔊 hG, a2]
  simp

private theorem eq_zero_of_add_eq_zero_of_orthogonal {x y : HPoly A n} (h : x + y = 0)
    (horth : hPolyFischerForm b x y = 0) : x = 0 := by
  refine hPolyFischerForm_self_eq_zero b ?_
  have hy : y = -x := eq_neg_of_add_eq_zero_right h
  have : hPolyFischerForm b x y = -hPolyFischerForm b x x := by rw [hy, map_neg]
  rw [horth] at this
  exact neg_eq_zero.1 this.symm

theorem hzMonRange_sup_hzzRange_le (k l : ℤ) :
    hzMonRange 𝔊 k l ⊔ hzzRange 𝔊 k l ≤ hzRange 𝔊 k l := by
  refine sup_le (sup_le ?_ ?_) (sup_le ?_ ?_) <;> rintro _ ⟨v, hv, rfl⟩
  · exact Submodule.mem_sup_left ⟨v, hMonPoly_le 𝔊 _ _ hv, rfl⟩
  · exact Submodule.mem_sup_right ⟨v, hMonPoly_le 𝔊 _ _ hv, rfl⟩
  · refine Submodule.mem_sup_left ⟨(hPolyDW 𝔊).hzDagger v, ?_, rfl⟩
    simpa using hzDagger_mem_hPolyHom 𝔊 hv
  · refine Submodule.mem_sup_right ⟨(hPolyDW 𝔊).hz v, ?_, rfl⟩
    simpa using hz_mem_hPolyHom 𝔊 hv

variable {𝔊} in
/-- **The splitting** [BDeSS08b, Proposition 5]: `z P_{k−1,l} + z† P_{k,l−1} =
(z M⁺_{k−1,l} + z† M⁺_{k,l−1}) ⊕⊥ (z z† P_{k−1,l−1} + z† z P_{k−1,l−1})`. -/
theorem hPolyFischer_split [FiniteDimensional ℂ A]
    (hG : ∀ a x y, basisInner b (𝔊.G a * x) y = -basisInner b x (𝔊.G a * y)) (k l : ℤ) :
    hzMonRange 𝔊 k l ⊔ hzzRange 𝔊 k l = hzRange 𝔊 k l ∧
      Disjoint (hzMonRange 𝔊 k l) (hzzRange 𝔊 k l) ∧
      ∀ u ∈ hzMonRange 𝔊 k l, ∀ w ∈ hzzRange 𝔊 k l, hPolyFischerForm b u w = 0 := by
  set S := hPolyDW 𝔊
  refine ⟨le_antisymm ?_ ?_, ?_, fun u hu w hw => hPolyFischerForm_hzMonRange_hzzRange b hG hu hw⟩
  · exact hzMonRange_sup_hzzRange_le 𝔊 k l
  · refine sup_le ?_ ?_ <;> rintro _ ⟨R, hR, rfl⟩
    · rw [← (hPolyFischer_little b 𝔊 hG (k - 1) l).1] at hR
      obtain ⟨P, hP, _, hR', rfl⟩ := Submodule.mem_sup.1 hR
      obtain ⟨_, ⟨R₁, -, rfl⟩, _, ⟨R₂, hR₂, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hR'
      rw [map_add, map_add, ← mul_apply_eq_comp S.hz S.hz, S.hz_mul_hz, LinearMap.zero_apply, zero_add,
        ← mul_apply_eq_comp]
      exact add_mem (Submodule.mem_sup_left (Submodule.mem_sup_left ⟨P, hP, rfl⟩))
        (Submodule.mem_sup_right (Submodule.mem_sup_left ⟨R₂, by simpa using hR₂, rfl⟩))
    · rw [← (hPolyFischer_little b 𝔊 hG k (l - 1)).1] at hR
      obtain ⟨P, hP, _, hR', rfl⟩ := Submodule.mem_sup.1 hR
      obtain ⟨_, ⟨R₁, hR₁, rfl⟩, _, ⟨R₂, -, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hR'
      rw [map_add, map_add, ← mul_apply_eq_comp S.hzDagger S.hzDagger, S.hzDagger_mul_hzDagger,
        LinearMap.zero_apply, add_zero, ← mul_apply_eq_comp]
      exact add_mem (Submodule.mem_sup_left (Submodule.mem_sup_right ⟨P, hP, rfl⟩))
        (Submodule.mem_sup_right (Submodule.mem_sup_right ⟨R₁, by simpa using hR₁, rfl⟩))
  · rw [Submodule.disjoint_def]
    intro x hx hx'
    exact hPolyFischerForm_self_eq_zero b (hPolyFischerForm_hzMonRange_hzzRange b hG hx hx')

variable {𝔊} in
/-- **[BDeSS08b, Corollary 2]**, existence: `R = P + z P₁ + z† P₂ + z z† R₁ + z† z R₂`. -/
theorem hPolyFischer_corollary_exists [FiniteDimensional ℂ A]
    (hG : ∀ a x y, basisInner b (𝔊.G a * x) y = -basisInner b x (𝔊.G a * y)) {k l : ℤ}
    {R : HPoly A n} (hR : R ∈ hPolyHom A n k l) :
    ∃ P ∈ hMonPoly 𝔊 k l, ∃ P₁ ∈ hMonPoly 𝔊 (k - 1) l, ∃ P₂ ∈ hMonPoly 𝔊 k (l - 1),
      ∃ R₁ ∈ hPolyHom A n (k - 1) (l - 1), ∃ R₂ ∈ hPolyHom A n (k - 1) (l - 1),
        R = P + (hPolyDW 𝔊).hz P₁ + (hPolyDW 𝔊).hzDagger P₂ +
          ((hPolyDW 𝔊).hz * (hPolyDW 𝔊).hzDagger) R₁ + ((hPolyDW 𝔊).hzDagger * (hPolyDW 𝔊).hz) R₂ := by
  rw [← (hPolyFischer_little b 𝔊 hG k l).1, ← (hPolyFischer_split b hG k l).1] at hR
  obtain ⟨P, hP, _, hR', rfl⟩ := Submodule.mem_sup.1 hR
  obtain ⟨_, hu, _, hw, rfl⟩ := Submodule.mem_sup.1 hR'
  obtain ⟨_, ⟨P₁, hP₁, rfl⟩, _, ⟨P₂, hP₂, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hu
  obtain ⟨_, ⟨R₁, hR₁, rfl⟩, _, ⟨R₂, hR₂, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hw
  exact ⟨P, hP, P₁, hP₁, P₂, hP₂, R₁, hR₁, R₂, hR₂, by abel⟩

variable {𝔊} in
/-- **[BDeSS08b, Corollary 2]**, uniqueness of `P`, `z P₁` and `z† P₂`. -/
theorem hPolyFischer_corollary_unique
    (hG : ∀ a x y, basisInner b (𝔊.G a * x) y = -basisInner b x (𝔊.G a * y)) {k l : ℤ}
    {P P' P₁ P₁' P₂ P₂' R₁ R₁' R₂ R₂' : HPoly A n}
    (hP : P ∈ hMonPoly 𝔊 k l) (hP' : P' ∈ hMonPoly 𝔊 k l)
    (hP₁ : P₁ ∈ hMonPoly 𝔊 (k - 1) l) (hP₁' : P₁' ∈ hMonPoly 𝔊 (k - 1) l)
    (hP₂ : P₂ ∈ hMonPoly 𝔊 k (l - 1)) (hP₂' : P₂' ∈ hMonPoly 𝔊 k (l - 1))
    (hR₁ : R₁ ∈ hPolyHom A n (k - 1) (l - 1)) (hR₁' : R₁' ∈ hPolyHom A n (k - 1) (l - 1))
    (hR₂ : R₂ ∈ hPolyHom A n (k - 1) (l - 1)) (hR₂' : R₂' ∈ hPolyHom A n (k - 1) (l - 1))
    (h : P + (hPolyDW 𝔊).hz P₁ + (hPolyDW 𝔊).hzDagger P₂ +
          ((hPolyDW 𝔊).hz * (hPolyDW 𝔊).hzDagger) R₁ + ((hPolyDW 𝔊).hzDagger * (hPolyDW 𝔊).hz) R₂ =
        P' + (hPolyDW 𝔊).hz P₁' + (hPolyDW 𝔊).hzDagger P₂' +
          ((hPolyDW 𝔊).hz * (hPolyDW 𝔊).hzDagger) R₁' + ((hPolyDW 𝔊).hzDagger * (hPolyDW 𝔊).hz) R₂') :
    P = P' ∧ (hPolyDW 𝔊).hz P₁ = (hPolyDW 𝔊).hz P₁' ∧
      (hPolyDW 𝔊).hzDagger P₂ = (hPolyDW 𝔊).hzDagger P₂' := by
  set S := hPolyDW 𝔊
  set a := P - P'
  set u := S.hz (P₁ - P₁') + S.hzDagger (P₂ - P₂')
  set w := (S.hz * S.hzDagger) (R₁ - R₁') + (S.hzDagger * S.hz) (R₂ - R₂')
  have ha : a ∈ hMonPoly 𝔊 k l := sub_mem hP hP'
  have hu : u ∈ hzMonRange 𝔊 k l := add_mem (Submodule.mem_sup_left ⟨_, sub_mem hP₁ hP₁', rfl⟩)
    (Submodule.mem_sup_right ⟨_, sub_mem hP₂ hP₂', rfl⟩)
  have hw : w ∈ hzzRange 𝔊 k l := add_mem (Submodule.mem_sup_left ⟨_, sub_mem hR₁ hR₁', rfl⟩)
    (Submodule.mem_sup_right ⟨_, sub_mem hR₂ hR₂', rfl⟩)
  have hsum : a + (u + w) = 0 := by
    simp only [a, u, w, map_sub]
    rw [← sub_eq_zero] at h
    rw [← h]; abel
  have huw : u + w ∈ hzRange 𝔊 k l := by
    exact hzMonRange_sup_hzzRange_le 𝔊 k l (add_mem (Submodule.mem_sup_left hu) (Submodule.mem_sup_right hw))
  have ha0 : a = 0 := eq_zero_of_add_eq_zero_of_orthogonal b hsum
    (hPolyFischerForm_hMonPoly_hzRange b hG ha huw)
  rw [ha0, zero_add] at hsum
  have hu0 : u = 0 := eq_zero_of_add_eq_zero_of_orthogonal b hsum
    (hPolyFischerForm_hzMonRange_hzzRange b hG hu hw)
  obtain ⟨h1, h2⟩ := hz_add_hzDagger_eq_zero 𝔊 hu0
  rw [map_sub, sub_eq_zero] at h1 h2
  exact ⟨sub_eq_zero.1 ha0, h1, h2⟩

/-! ## The orthogonal Fischer decomposition of a polynomial -/

private theorem hPolyPiece_eq_bot {k l : ℤ} {s : ℕ} (hs : k + l < s) : hPolyPiece 𝔊 k l s = ⊥ := by
  have h : ∀ bb, hMonPoly 𝔊 (k - (hzWordDeg bb s).1) (l - (hzWordDeg bb s).2) = ⊥ := by
    intro bb
    refine eq_bot_iff.2 ((hMonPoly_le 𝔊 _ _).trans (le_of_eq ?_))
    have : (hzWordDeg bb s).1 + (hzWordDeg bb s).2 = s := by cases bb <;> simp only [hzWordDeg] <;> omega
    rcases lt_or_ge (k - (hzWordDeg bb s).1) 0 with h1 | h1
    · exact hPolyHom_eq_bot_of_neg_left h1
    · exact hPolyHom_eq_bot_of_neg_right (by omega)
  rw [hPolyPiece, h true, h false, Submodule.map_bot, Submodule.map_bot, sup_bot_eq]

variable {𝔊} in
/-- **[BDeSS08b, Theorem 4 (i)]**, existence, with the words `wₛ`, `w'ₛ`:
`R = ∑ₛ (wₛ Pₛ + w'ₛ Qₛ)`, `Pₛ`, `Qₛ` `h`-monogenic of the complementary degrees. -/
private theorem hPolyFischer_full_exists [FiniteDimensional ℂ A]
    (hG : ∀ a x y, basisInner b (𝔊.G a * x) y = -basisInner b x (𝔊.G a * y)) {k l : ℤ}
    {R : HPoly A n} (hR : R ∈ hPolyHom A n k l) (N : ℕ) (hN : k + l ≤ N) :
    ∃ P Q : ℕ → HPoly A n,
      (∀ s, P s ∈ hMonPoly 𝔊 (k - (hzWordDeg true s).1) (l - (hzWordDeg true s).2) ∧
        Q s ∈ hMonPoly 𝔊 (k - (hzWordDeg false s).1) (l - (hzWordDeg false s).2)) ∧
      R = ∑ s ∈ Finset.range (N + 1), (hzWord 𝔊 true s (P s) + hzWord 𝔊 false s (Q s)) := by
  classical
  rw [← iSup_hPolyPiece b hG k l, Submodule.mem_iSup_iff_exists_finsupp] at hR
  obtain ⟨f, hf, rfl⟩ := hR
  have hdec : ∀ s, ∃ P ∈ hMonPoly 𝔊 (k - (hzWordDeg true s).1) (l - (hzWordDeg true s).2),
      ∃ Q ∈ hMonPoly 𝔊 (k - (hzWordDeg false s).1) (l - (hzWordDeg false s).2),
        f s = hzWord 𝔊 true s P + hzWord 𝔊 false s Q := fun s => by
    obtain ⟨_, ⟨P, hP, rfl⟩, _, ⟨Q, hQ, rfl⟩, h⟩ := Submodule.mem_sup.1 (hf s)
    exact ⟨P, hP, Q, hQ, h.symm⟩
  choose P hP Q hQ hPQ using hdec
  refine ⟨P, Q, fun s => ⟨hP s, hQ s⟩, ?_⟩
  rw [Finsupp.sum, Finset.sum_subset (s₂ := Finset.range (N + 1))]
  · exact Finset.sum_congr rfl fun s _ => hPQ s
  · intro s hs
    rw [Finset.mem_range]
    by_contra hlt
    have := hf s
    rw [hPolyPiece_eq_bot 𝔊 (by omega), Submodule.mem_bot] at this
    exact Finsupp.mem_support_iff.1 hs this
  · intro s _ hs
    exact Finsupp.notMem_support_iff.1 hs

variable {𝔊} in
/-- The pieces of a sum are determined: `∑ₛ xₛ = ∑ₛ yₛ` with `xₛ, yₛ ∈ 𝒲ₛ` gives `xₛ = yₛ`. -/
private theorem eq_of_sum_hzWordSpace_eq
    (hG : ∀ a x y, basisInner b (𝔊.G a * x) y = -basisInner b x (𝔊.G a * y)) (N : ℕ)
    {x y : ℕ → HPoly A n} (hx : ∀ s, x s ∈ hzWordSpace 𝔊 s) (hy : ∀ s, y s ∈ hzWordSpace 𝔊 s)
    (h : ∑ s ∈ Finset.range N, x s = ∑ s ∈ Finset.range N, y s) :
    ∀ s ∈ Finset.range N, x s = y s := by
  intro t ht
  have hd : ∀ s, x s - y s ∈ hzWordSpace 𝔊 s := fun s => sub_mem (hx s) (hy s)
  have h0 : ∑ s ∈ Finset.range N, (x s - y s) = 0 := by rw [Finset.sum_sub_distrib, h, sub_self]
  have hself : hPolyFischerForm b (x t - y t) (x t - y t) = 0 := by
    have := congrArg (hPolyFischerForm b (x t - y t)) h0
    rw [map_sum, map_zero, Finset.sum_eq_single t (fun s _ hst =>
      hPolyFischerForm_hzWordSpace_eq_zero b hG hst (hd t) (hd s)) (fun h => absurd ht h)] at this
    exact this
  exact sub_eq_zero.1 (hPolyFischerForm_self_eq_zero b hself)

private theorem hNormSq_hPolyDW_smul_injective (hn : 0 < n) (v : HPoly A n)
    (h : (hPolyDW 𝔊).hNormSq • v = 0) : v = 0 :=
  hNormSq_hPolyDW_injective 𝔊 hn (by rw [map_zero]; exact h)

/-- For even `s = 2p + 2`: `w_s P + w'_s Q = 0` gives `z† P = 0` and `z Q = 0` (Lemma 24). -/
theorem hzWord_even_unique (p : ℕ) {P Q : HPoly A n}
    (h : hzWord 𝔊 true (2 * (p + 1)) P + hzWord 𝔊 false (2 * (p + 1)) Q = 0) :
    (hPolyDW 𝔊).hzDagger P = 0 ∧ (hPolyDW 𝔊).hz Q = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [DiracWeylSystem.hz, DiracWeylSystem.hzDagger]
  rw [hzWord_true_two_mul, hzWord_false_two_mul] at h
  exact (hPolyDW 𝔊).eq_zero_of_hz_hzDagger_pow_add (hNormSq_hPolyDW_smul_injective 𝔊 hn) p h

/-- For odd `s = 2p + 1`: `w_s P + w'_s Q = 0` gives `z P = 0` and `z† Q = 0` (Lemma 25). -/
theorem hzWord_odd_unique (p : ℕ) {P Q : HPoly A n}
    (h : hzWord 𝔊 true (2 * p + 1) P + hzWord 𝔊 false (2 * p + 1) Q = 0) :
    (hPolyDW 𝔊).hz P = 0 ∧ (hPolyDW 𝔊).hzDagger Q = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [DiracWeylSystem.hz, DiracWeylSystem.hzDagger]
  rw [hzWord_true_two_mul_add_one, hzWord_false_two_mul_add_one, add_comm] at h
  exact ((hPolyDW 𝔊).eq_zero_of_hzDagger_hz_hzDagger_pow_add
    (hNormSq_hPolyDW_smul_injective 𝔊 hn) p h).symm

/-! ## Theorem 4 (i) in the printed form -/

private theorem sum_range_two_mul_succ {M : Type*} [AddCommMonoid M] (f : ℕ → M) (N : ℕ) :
    ∑ s ∈ Finset.range (2 * N + 2), f s =
      f 0 + f 1 + ∑ p ∈ Finset.Icc 1 N, (f (2 * p) + f (2 * p + 1)) := by
  induction N with
  | zero => simp [Finset.sum_range_succ]
  | succ N ih =>
    rw [show 2 * (N + 1) + 2 = 2 * N + 2 + 1 + 1 by ring, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, Finset.sum_Icc_succ_top (by omega)]
    ring_nf
    abel

theorem hzDagger_mul_hNormSq_pow (q : ℕ) :
    (hPolyDW 𝔊).hzDagger * (hPolyDW 𝔊).hNormSq ^ q =
      (hPolyDW 𝔊).hNormSq ^ q * (hPolyDW 𝔊).hzDagger :=
  (Commute.pow_right ((hPolyDW 𝔊).hzDagger_mul_hNormSq) q).eq

theorem hz_mul_hNormSq_pow (q : ℕ) :
    (hPolyDW 𝔊).hz * (hPolyDW 𝔊).hNormSq ^ q = (hPolyDW 𝔊).hNormSq ^ q * (hPolyDW 𝔊).hz :=
  (Commute.pow_right ((hPolyDW 𝔊).hz_mul_hNormSq) q).eq

/-- The words in the printed form: `w₂ₚ = |z|^{2p−2} z z†`, `w'₂ₚ = |z|^{2p−2} z† z`,
`w₂ₚ₊₁ = |z|^{2p−2} z z† z`, `w'₂ₚ₊₁ = |z|^{2p−2} z† z z†`, `p ≥ 1`. -/
private theorem hzWord_printed (p : ℕ) (hp : 1 ≤ p) :
    hzWord 𝔊 true (2 * p) = (hPolyDW 𝔊).hNormSq ^ (p - 1) * ((hPolyDW 𝔊).hz * (hPolyDW 𝔊).hzDagger) ∧
    hzWord 𝔊 false (2 * p) =
      (hPolyDW 𝔊).hNormSq ^ (p - 1) * ((hPolyDW 𝔊).hzDagger * (hPolyDW 𝔊).hz) ∧
    hzWord 𝔊 true (2 * p + 1) = (hPolyDW 𝔊).hNormSq ^ (p - 1) *
      ((hPolyDW 𝔊).hz * (hPolyDW 𝔊).hzDagger * (hPolyDW 𝔊).hz) ∧
    hzWord 𝔊 false (2 * p + 1) = (hPolyDW 𝔊).hNormSq ^ (p - 1) *
      ((hPolyDW 𝔊).hzDagger * (hPolyDW 𝔊).hz * (hPolyDW 𝔊).hzDagger) := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  rw [Nat.add_sub_cancel, hzWord_true_two_mul, hzWord_false_two_mul, hzWord_true_two_mul_add_one,
    hzWord_false_two_mul_add_one, (hPolyDW 𝔊).hz_hzDagger_pow_succ,
    (hPolyDW 𝔊).hzDagger_hz_pow_succ]
  refine ⟨rfl, rfl, ?_, ?_⟩
  · rw [← mul_assoc, hz_mul_hNormSq_pow, mul_assoc, mul_assoc]
  · rw [← mul_assoc, hzDagger_mul_hNormSq_pow, mul_assoc, mul_assoc]

/-- A sum over the words, in the printed form of [BDeSS08b, Theorem 4 (i)]. -/
private theorem sum_hzWord_eq_printed (Pw Qw : ℕ → HPoly A n) (N : ℕ) :
    ∑ s ∈ Finset.range (2 * N + 2), (hzWord 𝔊 true s (Pw s) + hzWord 𝔊 false s (Qw s)) =
      Pw 0 + Qw 0 + (hPolyDW 𝔊).hz (Pw 1) + (hPolyDW 𝔊).hzDagger (Qw 1) +
      ∑ p ∈ Finset.Icc 1 N, ((hPolyDW 𝔊).hNormSq ^ (p - 1))
        (((hPolyDW 𝔊).hz * (hPolyDW 𝔊).hzDagger) (Pw (2 * p)) +
          ((hPolyDW 𝔊).hzDagger * (hPolyDW 𝔊).hz) (Qw (2 * p))) +
      ∑ p ∈ Finset.Icc 1 N, ((hPolyDW 𝔊).hNormSq ^ (p - 1))
        (((hPolyDW 𝔊).hzDagger * (hPolyDW 𝔊).hz * (hPolyDW 𝔊).hzDagger) (Qw (2 * p + 1)) +
          ((hPolyDW 𝔊).hz * (hPolyDW 𝔊).hzDagger * (hPolyDW 𝔊).hz) (Pw (2 * p + 1))) := by
  rw [sum_range_two_mul_succ, add_assoc _ (∑ p ∈ _, _), ← Finset.sum_add_distrib]
  have h0 : hzWord 𝔊 true 0 (Pw 0) + hzWord 𝔊 false 0 (Qw 0) = Pw 0 + Qw 0 := rfl
  have h1 : hzWord 𝔊 true 1 (Pw 1) + hzWord 𝔊 false 1 (Qw 1) =
      (hPolyDW 𝔊).hz (Pw 1) + (hPolyDW 𝔊).hzDagger (Qw 1) := rfl
  rw [h0, h1]
  refine congrArg₂ (· + ·) (by abel) (Finset.sum_congr rfl fun (p : ℕ) hp => ?_)
  obtain ⟨e1, e2, e3, e4⟩ := hzWord_printed 𝔊 p (Finset.mem_Icc.1 hp).1
  rw [e1, e2, e3, e4]
  simp only [mul_apply_eq_comp, map_add]
  abel

variable {𝔊} in
/-- **[BDeSS08b, Theorem 4 (i)]**, existence, as printed:
`R = P + z P̃ + z† P̃' + ∑ₚ |z|^{2p−2}(z z† Pₚ + z† z P̃ₚ) + ∑ₚ |z|^{2p−2}(z† z z† Pₚ' + z z† z P̃ₚ')`. -/
theorem hPolyFischer_full_printed_exists [FiniteDimensional ℂ A]
    (hG : ∀ a x y, basisInner b (𝔊.G a * x) y = -basisInner b x (𝔊.G a * y)) {k l : ℤ}
    {R : HPoly A n} (hR : R ∈ hPolyHom A n k l) (N : ℕ) (hN : k + l ≤ N) :
    ∃ (P₀ A₁ B₁ : HPoly A n) (P Q U V : ℕ → HPoly A n),
      P₀ ∈ hMonPoly 𝔊 k l ∧ A₁ ∈ hMonPoly 𝔊 (k - 1) l ∧ B₁ ∈ hMonPoly 𝔊 k (l - 1) ∧
      (∀ p : ℕ, P p ∈ hMonPoly 𝔊 (k - p) (l - p) ∧ Q p ∈ hMonPoly 𝔊 (k - p) (l - p) ∧
        U p ∈ hMonPoly 𝔊 (k - p) (l - p - 1) ∧ V p ∈ hMonPoly 𝔊 (k - p - 1) (l - p)) ∧
      R = P₀ + (hPolyDW 𝔊).hz A₁ + (hPolyDW 𝔊).hzDagger B₁ +
        ∑ p ∈ Finset.Icc 1 N, ((hPolyDW 𝔊).hNormSq ^ (p - 1))
          (((hPolyDW 𝔊).hz * (hPolyDW 𝔊).hzDagger) (P p) + ((hPolyDW 𝔊).hzDagger * (hPolyDW 𝔊).hz) (Q p)) +
        ∑ p ∈ Finset.Icc 1 N, ((hPolyDW 𝔊).hNormSq ^ (p - 1))
          (((hPolyDW 𝔊).hzDagger * (hPolyDW 𝔊).hz * (hPolyDW 𝔊).hzDagger) (U p) +
            ((hPolyDW 𝔊).hz * (hPolyDW 𝔊).hzDagger * (hPolyDW 𝔊).hz) (V p)) := by
  obtain ⟨Pw, Qw, hPQ, hR'⟩ := hPolyFischer_full_exists b hG hR (2 * N + 1) (by omega)
  refine ⟨Pw 0 + Qw 0, Pw 1, Qw 1, fun p => Pw (2 * p), fun p => Qw (2 * p),
    fun p => Qw (2 * p + 1), fun p => Pw (2 * p + 1), ?_, ?_, ?_, fun p => ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · exact add_mem (by simpa [hzWordDeg] using (hPQ 0).1) (by simpa [hzWordDeg] using (hPQ 0).2)
  · simpa [hzWordDeg] using (hPQ 1).1
  · simpa [hzWordDeg] using (hPQ 1).2
  · rw [hMonPoly_congr 𝔊 (k' := k - (hzWordDeg true (2 * p)).1) (l' := l - (hzWordDeg true (2 * p)).2)
      (by simp only [hzWordDeg]; omega) (by simp only [hzWordDeg]; omega)]
    exact (hPQ _).1
  · rw [hMonPoly_congr 𝔊 (k' := k - (hzWordDeg false (2 * p)).1)
      (l' := l - (hzWordDeg false (2 * p)).2) (by simp only [hzWordDeg]; omega)
      (by simp only [hzWordDeg]; omega)]
    exact (hPQ _).2
  · rw [hMonPoly_congr 𝔊 (k' := k - (hzWordDeg false (2 * p + 1)).1)
      (l' := l - (hzWordDeg false (2 * p + 1)).2) (by simp only [hzWordDeg]; omega)
      (by simp only [hzWordDeg]; omega)]
    exact (hPQ _).2
  · rw [hMonPoly_congr 𝔊 (k' := k - (hzWordDeg true (2 * p + 1)).1)
      (l' := l - (hzWordDeg true (2 * p + 1)).2) (by simp only [hzWordDeg]; omega)
      (by simp only [hzWordDeg]; omega)]
    exact (hPQ _).1
  · rw [hR', show 2 * N + 1 + 1 = 2 * N + 2 by ring, sum_hzWord_eq_printed]

variable {𝔊} in
/-- **[BDeSS08b, Theorem 4 (i)]**, uniqueness, as printed: `P`, `z P̃`, `z† P̃'`, and for
`p ≥ 1` `z† Pₚ`, `z P̃ₚ`, `z† Pₚ'`, `z P̃ₚ'` are determined by `R`. -/
theorem hPolyFischer_full_printed_unique
    (hG : ∀ a x y, basisInner b (𝔊.G a * x) y = -basisInner b x (𝔊.G a * y)) (N : ℕ)
    {P₀ A₁ B₁ P₀' A₁' B₁' : HPoly A n} {P Q U V P' Q' U' V' : ℕ → HPoly A n}
    (hP₀ : P₀ ∈ hzWordSpace 𝔊 0) (hA₁ : A₁ ∈ hzWordSpace 𝔊 0) (hB₁ : B₁ ∈ hzWordSpace 𝔊 0)
    (hP₀' : P₀' ∈ hzWordSpace 𝔊 0) (hA₁' : A₁' ∈ hzWordSpace 𝔊 0) (hB₁' : B₁' ∈ hzWordSpace 𝔊 0)
    (hP : ∀ p, P p ∈ hzWordSpace 𝔊 0 ∧ Q p ∈ hzWordSpace 𝔊 0 ∧ U p ∈ hzWordSpace 𝔊 0 ∧
      V p ∈ hzWordSpace 𝔊 0)
    (hP' : ∀ p, P' p ∈ hzWordSpace 𝔊 0 ∧ Q' p ∈ hzWordSpace 𝔊 0 ∧ U' p ∈ hzWordSpace 𝔊 0 ∧
      V' p ∈ hzWordSpace 𝔊 0)
    (h : P₀ + (hPolyDW 𝔊).hz A₁ + (hPolyDW 𝔊).hzDagger B₁ +
        ∑ p ∈ Finset.Icc 1 N, ((hPolyDW 𝔊).hNormSq ^ (p - 1))
          (((hPolyDW 𝔊).hz * (hPolyDW 𝔊).hzDagger) (P p) + ((hPolyDW 𝔊).hzDagger * (hPolyDW 𝔊).hz) (Q p)) +
        ∑ p ∈ Finset.Icc 1 N, ((hPolyDW 𝔊).hNormSq ^ (p - 1))
          (((hPolyDW 𝔊).hzDagger * (hPolyDW 𝔊).hz * (hPolyDW 𝔊).hzDagger) (U p) +
            ((hPolyDW 𝔊).hz * (hPolyDW 𝔊).hzDagger * (hPolyDW 𝔊).hz) (V p)) =
      P₀' + (hPolyDW 𝔊).hz A₁' + (hPolyDW 𝔊).hzDagger B₁' +
        ∑ p ∈ Finset.Icc 1 N, ((hPolyDW 𝔊).hNormSq ^ (p - 1))
          (((hPolyDW 𝔊).hz * (hPolyDW 𝔊).hzDagger) (P' p) +
            ((hPolyDW 𝔊).hzDagger * (hPolyDW 𝔊).hz) (Q' p)) +
        ∑ p ∈ Finset.Icc 1 N, ((hPolyDW 𝔊).hNormSq ^ (p - 1))
          (((hPolyDW 𝔊).hzDagger * (hPolyDW 𝔊).hz * (hPolyDW 𝔊).hzDagger) (U' p) +
            ((hPolyDW 𝔊).hz * (hPolyDW 𝔊).hzDagger * (hPolyDW 𝔊).hz) (V' p))) :
    P₀ = P₀' ∧ (hPolyDW 𝔊).hz A₁ = (hPolyDW 𝔊).hz A₁' ∧
      (hPolyDW 𝔊).hzDagger B₁ = (hPolyDW 𝔊).hzDagger B₁' ∧
      ∀ p ∈ Finset.Icc 1 N, (hPolyDW 𝔊).hzDagger (P p) = (hPolyDW 𝔊).hzDagger (P' p) ∧
        (hPolyDW 𝔊).hz (Q p) = (hPolyDW 𝔊).hz (Q' p) ∧
        (hPolyDW 𝔊).hzDagger (U p) = (hPolyDW 𝔊).hzDagger (U' p) ∧
        (hPolyDW 𝔊).hz (V p) = (hPolyDW 𝔊).hz (V' p) := by
  set S := hPolyDW 𝔊
  let pw : HPoly A n → HPoly A n → (ℕ → HPoly A n) → (ℕ → HPoly A n) → ℕ → HPoly A n :=
    fun P₀ A₁ P V s => if s = 0 then P₀ else if s = 1 then A₁ else if s % 2 = 0 then P (s / 2)
      else V (s / 2)
  let qw : HPoly A n → (ℕ → HPoly A n) → (ℕ → HPoly A n) → ℕ → HPoly A n :=
    fun B₁ Q U s => if s = 0 then 0 else if s = 1 then B₁ else if s % 2 = 0 then Q (s / 2)
      else U (s / 2)
  have hpw : ∀ {P₀ A₁ : HPoly A n} {P V : ℕ → HPoly A n}, P₀ ∈ hzWordSpace 𝔊 0 →
      A₁ ∈ hzWordSpace 𝔊 0 → (∀ p, P p ∈ hzWordSpace 𝔊 0) → (∀ p, V p ∈ hzWordSpace 𝔊 0) →
      ∀ s, pw P₀ A₁ P V s ∈ hzWordSpace 𝔊 0 := by
    intro P₀ A₁ P V h0 h1 hP hV s
    simp only [pw]; split_ifs <;> simp_all
  have hqw : ∀ {B₁ : HPoly A n} {Q U : ℕ → HPoly A n}, B₁ ∈ hzWordSpace 𝔊 0 →
      (∀ p, Q p ∈ hzWordSpace 𝔊 0) → (∀ p, U p ∈ hzWordSpace 𝔊 0) →
      ∀ s, qw B₁ Q U s ∈ hzWordSpace 𝔊 0 := by
    intro B₁ Q U h1 hQ hU s
    simp only [qw]; split_ifs <;> simp_all [zero_mem]
  have hsum : ∀ (P₀ A₁ B₁ : HPoly A n) (P Q U V : ℕ → HPoly A n),
      ∑ s ∈ Finset.range (2 * N + 2), (hzWord 𝔊 true s (pw P₀ A₁ P V s) +
        hzWord 𝔊 false s (qw B₁ Q U s)) =
      P₀ + S.hz A₁ + S.hzDagger B₁ +
        ∑ p ∈ Finset.Icc 1 N, (S.hNormSq ^ (p - 1)) ((S.hz * S.hzDagger) (P p) + (S.hzDagger * S.hz) (Q p)) +
        ∑ p ∈ Finset.Icc 1 N, (S.hNormSq ^ (p - 1))
          ((S.hzDagger * S.hz * S.hzDagger) (U p) + (S.hz * S.hzDagger * S.hz) (V p)) := by
    intro P₀ A₁ B₁ P Q U V
    rw [sum_hzWord_eq_printed]
    have e : ∀ p ∈ Finset.Icc 1 N, pw P₀ A₁ P V (2 * p) = P p ∧ qw B₁ Q U (2 * p) = Q p ∧
        pw P₀ A₁ P V (2 * p + 1) = V p ∧ qw B₁ Q U (2 * p + 1) = U p := by
      intro p hp
      have h1 := (Finset.mem_Icc.1 hp).1
      obtain ⟨a1, a2, a3, a4⟩ : 2 * p ≠ 0 ∧ 2 * p ≠ 1 ∧ 2 * p % 2 = 0 ∧ 2 * p / 2 = p := by omega
      obtain ⟨b1, b2, b3, b4⟩ : 2 * p + 1 ≠ 0 ∧ 2 * p + 1 ≠ 1 ∧ ¬(2 * p + 1) % 2 = 0 ∧
        (2 * p + 1) / 2 = p := by omega
      simp only [pw, qw, ↓reduceIte, a1, a2, a3, a4, b1, b2, b3, b4,
        and_self]
    simp only [pw, qw, ↓reduceIte, one_ne_zero, add_zero]
    congr 1
    · congr 1
      refine Finset.sum_congr rfl fun p hp => ?_
      obtain ⟨e1, e2, -, -⟩ := e p hp
      simp only [pw, qw] at e1 e2
      rw [e1, e2]
    · refine Finset.sum_congr rfl fun p hp => ?_
      obtain ⟨-, -, e3, e4⟩ := e p hp
      simp only [pw, qw] at e3 e4
      rw [e3, e4]
  rw [← hsum, ← hsum] at h
  have hx := eq_of_sum_hzWordSpace_eq b hG (2 * N + 2)
    (fun s => add_mem (hzWord_mem_hzWordSpace 𝔊 s true (hpw hP₀ hA₁ (fun p => (hP p).1)
      (fun p => (hP p).2.2.2) s)) (hzWord_mem_hzWordSpace 𝔊 s false
        (hqw hB₁ (fun p => (hP p).2.1) (fun p => (hP p).2.2.1) s)))
    (fun s => add_mem (hzWord_mem_hzWordSpace 𝔊 s true (hpw hP₀' hA₁' (fun p => (hP' p).1)
      (fun p => (hP' p).2.2.2) s)) (hzWord_mem_hzWordSpace 𝔊 s false
        (hqw hB₁' (fun p => (hP' p).2.1) (fun p => (hP' p).2.2.1) s))) h
  have hd : ∀ s < 2 * N + 2, hzWord 𝔊 true s (pw P₀ A₁ P V s - pw P₀' A₁' P' V' s) +
      hzWord 𝔊 false s (qw B₁ Q U s - qw B₁' Q' U' s) = 0 := fun s hs => by
    rw [map_sub, map_sub, sub_add_sub_comm, sub_eq_zero]
    exact hx s (Finset.mem_range.2 hs)
  refine ⟨?_, ?_, ?_, fun p hp => ?_⟩
  · have := hd 0 (by omega)
    simpa [pw, qw, hzWord, sub_eq_zero] using this
  · have := hz_add_hzDagger_eq_zero 𝔊 (hd 1 (by omega))
    simpa [pw, qw, sub_eq_zero] using this.1
  · have := hz_add_hzDagger_eq_zero 𝔊 (hd 1 (by omega))
    simpa [pw, qw, sub_eq_zero] using this.2
  · have hp1 := (Finset.mem_Icc.1 hp).1
    have hpN := (Finset.mem_Icc.1 hp).2
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
    have he := hzWord_even_unique 𝔊 q (hd (2 * (q + 1)) (by omega))
    have ho := hzWord_odd_unique 𝔊 (q + 1) (hd (2 * (q + 1) + 1) (by omega))
    obtain ⟨a1, a2, a3, a4⟩ : 2 * (q + 1) ≠ 0 ∧ 2 * (q + 1) ≠ 1 ∧ 2 * (q + 1) % 2 = 0 ∧
      2 * (q + 1) / 2 = q + 1 := by omega
    obtain ⟨b1, b2, b3, b4⟩ : 2 * (q + 1) + 1 ≠ 0 ∧ 2 * (q + 1) + 1 ≠ 1 ∧
      ¬(2 * (q + 1) + 1) % 2 = 0 ∧ (2 * (q + 1) + 1) / 2 = q + 1 := by omega
    have c1 : pw P₀ A₁ P V (2 * (q + 1)) - pw P₀' A₁' P' V' (2 * (q + 1)) = P (q + 1) - P' (q + 1) := by
      simp only [pw, ↓reduceIte, a1, a2, a3, a4]
    have c2 : qw B₁ Q U (2 * (q + 1)) - qw B₁' Q' U' (2 * (q + 1)) = Q (q + 1) - Q' (q + 1) := by
      simp only [qw, ↓reduceIte, a1, a2, a3, a4]
    have c3 : pw P₀ A₁ P V (2 * (q + 1) + 1) - pw P₀' A₁' P' V' (2 * (q + 1) + 1) =
        V (q + 1) - V' (q + 1) := by
      simp only [pw, ↓reduceIte, b1, b2, b3, b4]
    have c4 : qw B₁ Q U (2 * (q + 1) + 1) - qw B₁' Q' U' (2 * (q + 1) + 1) =
        U (q + 1) - U' (q + 1) := by
      simp only [qw, ↓reduceIte, b1, b2, b3, b4]
    rw [c1, c2, map_sub, map_sub, sub_eq_zero, sub_eq_zero] at he
    rw [c3, c4, map_sub, map_sub, sub_eq_zero, sub_eq_zero] at ho
    exact ⟨he.1, he.2, ho.2, ho.1⟩

end ClassicalAnalysis
