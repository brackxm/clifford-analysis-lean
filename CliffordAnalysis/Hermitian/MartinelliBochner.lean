/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hermitian.HermitianStokes

/-!
# The Martinelli–Bochner formula from the Hermitean Cauchy integral formula

[BDKDeSPS09, §5]. On a smooth domain `Γ⁺` of `ℝ^{2n}` (dimension `n + 1 + n + 1`, the paper's `n`
being `n + 1`), with the Witt basis `𝔣ⱼ`, `𝔣ⱼ†` and the primitive idempotent `I` of
`ℂ_{2n} = ℂ ⊗ ℝ_{0,2n}` (`complexEucGens`, `CliffordGens.witt`, `CliffordGens.hermIdem`):

* `topSpinor` — `𝔣₁† ⋯ 𝔣ₙ† I`, the generator of the homogeneous part `𝕊ₙ` of spinor space; it is
  nonzero (`(𝔣ₙ ⋯ 𝔣₁)(𝔣₁† ⋯ 𝔣ₙ† I) = I`), killed by every `𝔣ⱼ†`, and the vectors `𝔣ⱼ topSpinor`,
  `𝔣ⱼ𝔣ₖ topSpinor` (`j < k`) are independent (`eq_zero_of_sum_witt_mul_topSpinor`,
  `pair_symm_of_sum_witt_mul_witt_mul_topSpinor`);
* `hMonogenic_smul_topSpinor_iff` — **`g = gₙ 𝔣₁† ⋯ 𝔣ₙ† I` is h-monogenic iff `gₙ` is holomorphic**:
  `∂_X g = 2 Σⱼ ∂_{z̄ⱼ}gₙ 𝔣ⱼ topSpinor`, `∂_{X|} g = −2i Σⱼ ∂_{z̄ⱼ}gₙ 𝔣ⱼ topSpinor`;
* `hermZ_eq_sum`, `hermZDagger_eq_sum`, `hermSurface_eq_sum`, `hermSurfaceDagger_eq_sum` —
  `Z = Σⱼ zⱼ𝔣ⱼ`, `Z† = Σⱼ zⱼᶜ𝔣ⱼ†`, `dσ_Z = Σⱼ 𝔣ⱼ† dẑⱼ` and `dσ_{Z†} = Σⱼ 𝔣ⱼ dẑⱼᶜ` read on `∂Γ`,
  with the complex coefficients `dẑⱼᶜ = −½(−1)^{n(n+1)/2}(2i)ⁿ(νₓⱼ + iν_yⱼ) dS` (`dzcN`);
* `martinelliBochner` — **the Martinelli–Bochner formula**
  `(−1)^{n(n+1)/2} gₙ(Y) = −∫_{∂Γ} ((n − 1)!/(2πi)ⁿ) ρ^{−2n} Σⱼ (zⱼᶜ − vⱼᶜ) dẑⱼᶜ gₙ(X)` for `gₙ`
  holomorphic in `Γ⁺` and of class `C¹` near `closure Γ⁺`, `ρ = |Z − V|`, from the first entry of
  the Hermitean Cauchy integral formula (4.11) for `G₀ = diag(g, g)`, `g = gₙ 𝔣₁† ⋯ 𝔣ₙ† I`;
* `martinelliBochner_second`, `martinelliBochner_symm` — the second entry:
  `0 = −∫_{∂Γ} (2/(a_{2n}ρ^{2n})) Σ_{j≠k} (zⱼ − vⱼ) dẑₖᶜ gₙ 𝔣ⱼ𝔣ₖ𝔣₁† ⋯ 𝔣ₙ† I`, and so
  `∫_{∂Γ} (zⱼ − vⱼ)/ρ^{2n} dẑₖᶜ gₙ = ∫_{∂Γ} (zₖ − vₖ)/ρ^{2n} dẑⱼᶜ gₙ` for `j ≠ k`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set ClassicalAnalysis
open scoped TensorProduct

namespace CliffordAnalysis

variable {n : ℕ}

local notation "ℛ" => EuclideanCliffordAlgebra (n + 1 + n + 1)
local notation "𝔸" => ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + 1 + n + 1)
local notation "𝔼" => EuclideanPoint (n + 1 + n + 1)
local notation "𝔈" => euclideanCliffordCoordinateEquiv (n + 1 + n + 1)
local notation "𝔢" => euclideanSpaceEquiv (n + 1 + n + 1)
local notation "𝔖" => complexEucGens (n + 1 + (n + 1))
local notation "ι" => CliffordAlgebra.ι (euclideanQuadraticForm (n + 1 + n + 1))

/-! ## The generator `𝔣₁† ⋯ 𝔣ₙ† I` of `𝕊ₙ` -/

variable (n) in
/-- **`𝔣₁† 𝔣₂† ⋯ 𝔣ₙ† I`** [BDKDeSPS09, (5.2)], the generator of the homogeneous part `𝕊ₙ`. -/
def topSpinor : 𝔸 := (List.ofFn (𝔖).wittDagger).prod * (𝔖).hermIdem

/-- `a(bP) = 0` from `ab + ba = 0` and `aP = 0`. -/
private theorem mul_mul_eq_zero_of_anticomm {R : Type*} [Ring R] {a b P : R} (hab : a * b + b * a = 0)
    (hP : a * P = 0) : a * (b * P) = 0 := by
  calc a * (b * P) = (a * b + b * a) * P - b * (a * P) := by
        rw [add_mul, mul_assoc, mul_assoc, add_sub_cancel_right]
    _ = 0 := by rw [hab, zero_mul, hP, mul_zero, sub_zero]

private theorem wittDagger_mul_list_prod (j : Fin (n + 1)) :
    ∀ l : List (Fin (n + 1)), j ∈ l → (𝔖).wittDagger j * (l.map (𝔖).wittDagger).prod = 0
  | [], h => absurd h List.not_mem_nil
  | k :: l, h => by
    rw [List.map_cons, List.prod_cons]
    by_cases hjk : j = k
    · rw [hjk, ← mul_assoc, CliffordGens.wittDagger_mul_self, zero_mul]
    · exact mul_mul_eq_zero_of_anticomm ((𝔖).wittDagger_anticomm j k)
        (wittDagger_mul_list_prod j l ((List.mem_cons.1 h).resolve_left hjk))

/-- `𝔣ⱼ† 𝔣₁† ⋯ 𝔣ₙ† I = 0`. -/
theorem wittDagger_mul_topSpinor (j : Fin (n + 1)) : (𝔖).wittDagger j * topSpinor n = 0 := by
  have h := wittDagger_mul_list_prod j (List.ofFn id) (List.mem_ofFn.2 ⟨j, rfl⟩)
  rw [List.map_ofFn, Function.comp_id] at h
  rw [topSpinor, ← mul_assoc, h, zero_mul]

private theorem witt_mul_list_prod_hermIdem (j : Fin (n + 1)) :
    ∀ l : List (Fin (n + 1)), j ∉ l →
      (𝔖).witt j * ((l.map (𝔖).wittDagger).prod * (𝔖).hermIdem) = 0
  | [], _ => by simp [CliffordGens.witt_mul_hermIdem]
  | k :: l, h => by
    have hjk : j ≠ k := fun e => h (e ▸ List.mem_cons_self)
    have hl : j ∉ l := fun e => h (List.mem_cons_of_mem _ e)
    have hab := (𝔖).witt_mul_wittDagger_add j k
    simp only [hjk, ↓reduceIte] at hab
    rw [List.map_cons, List.prod_cons, mul_assoc ((𝔖).wittDagger k)]
    exact mul_mul_eq_zero_of_anticomm hab (witt_mul_list_prod_hermIdem j l hl)

theorem witt_mul_wittDagger_self (k : Fin (n + 1)) :
    (𝔖).witt k * (𝔖).wittDagger k = 1 - (𝔖).wittDagger k * (𝔖).witt k := by
  have h := (𝔖).witt_mul_wittDagger_add k k
  simp only [↓reduceIte] at h
  rw [← h, add_sub_cancel_right]

private theorem lower_mul_list_prod_hermIdem :
    ∀ l : List (Fin (n + 1)), l.Nodup →
      (l.reverse.map (𝔖).witt).prod * ((l.map (𝔖).wittDagger).prod * (𝔖).hermIdem) =
        (𝔖).hermIdem
  | [], _ => by simp
  | k :: l, h => by
    obtain ⟨hk, hl⟩ := List.nodup_cons.1 h
    have key : (𝔖).witt k * ((𝔖).wittDagger k * ((l.map (𝔖).wittDagger).prod * (𝔖).hermIdem)) =
        (l.map (𝔖).wittDagger).prod * (𝔖).hermIdem := by
      rw [← mul_assoc, witt_mul_wittDagger_self, sub_mul, one_mul, mul_assoc ((𝔖).wittDagger k),
        witt_mul_list_prod_hermIdem k l hk, mul_zero, sub_zero]
    have ih := lower_mul_list_prod_hermIdem l hl
    simp only [List.reverse_cons, List.map_append, List.prod_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, mul_assoc] at ih ⊢
    rw [key, ih]

/-- **`𝔣₁† ⋯ 𝔣ₙ† I ≠ 0`**: `(𝔣ₙ ⋯ 𝔣₁)(𝔣₁† ⋯ 𝔣ₙ† I) = I ≠ 0`. -/
theorem topSpinor_ne_zero : topSpinor n ≠ 0 := by
  intro h
  have h1 := lower_mul_list_prod_hermIdem (n := n) (List.ofFn id) (List.nodup_ofFn.2
    Function.injective_id)
  have e : List.map (𝔖).wittDagger (List.ofFn id) = List.ofFn (𝔖).wittDagger := by
    rw [List.map_ofFn, Function.comp_id]
  rw [e] at h1
  have h2 : ((List.ofFn id).reverse.map (𝔖).witt).prod * topSpinor n = (𝔖).hermIdem := h1
  rw [h, mul_zero] at h2
  exact hermIdem_ne_zero (n := n + 1) h2.symm

/-- `𝔣ⱼ† 𝔣ₖ 𝔣₁† ⋯ 𝔣ₙ† I = δⱼₖ 𝔣₁† ⋯ 𝔣ₙ† I`. -/
theorem wittDagger_mul_witt_mul_topSpinor (j k : Fin (n + 1)) :
    (𝔖).wittDagger j * ((𝔖).witt k * topSpinor n) = if k = j then topSpinor n else 0 := by
  rw [← mul_assoc, CliffordGens.wittDagger_mul_witt, sub_mul, mul_assoc,
    wittDagger_mul_topSpinor, mul_zero, sub_zero]
  split_ifs <;> simp

/-- **The vectors `𝔣ⱼ 𝔣₁† ⋯ 𝔣ₙ† I` are independent.** -/
theorem eq_zero_of_sum_witt_mul_topSpinor {c : Fin (n + 1) → ℂ}
    (h : ∑ j, c j • ((𝔖).witt j * topSpinor n) = 0) (k : Fin (n + 1)) : c k = 0 := by
  have h1 := congrArg (fun x => (𝔖).wittDagger k * x) h
  simp only [Finset.mul_sum, mul_smul_comm, wittDagger_mul_witt_mul_topSpinor, smul_ite,
    smul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_zero] at h1
  exact (smul_eq_zero.1 h1).resolve_right topSpinor_ne_zero

/-- `𝔣_q†𝔣_p† 𝔣ⱼ𝔣ₖ 𝔣₁† ⋯ 𝔣ₙ† I = (δ_{pj}δ_{qk} − δ_{pk}δ_{qj}) 𝔣₁† ⋯ 𝔣ₙ† I`. -/
theorem wittDagger_mul_wittDagger_mul_pair (p q j k : Fin (n + 1)) :
    (𝔖).wittDagger q * ((𝔖).wittDagger p * ((𝔖).witt j * ((𝔖).witt k * topSpinor n))) =
      (if j = p then (if k = q then topSpinor n else 0) else 0) -
        (if k = p then (if j = q then topSpinor n else 0) else 0) := by
  have e1 : (𝔖).wittDagger p * ((𝔖).witt j * ((𝔖).witt k * topSpinor n)) =
      (if j = p then (𝔖).witt k * topSpinor n else 0) -
        (if k = p then (𝔖).witt j * topSpinor n else 0) := by
    rw [← mul_assoc, CliffordGens.wittDagger_mul_witt, sub_mul, mul_assoc ((𝔖).witt j),
      wittDagger_mul_witt_mul_topSpinor]
    split_ifs <;> simp
  rw [e1, mul_sub]
  clear e1
  split_ifs <;> simp_all [wittDagger_mul_witt_mul_topSpinor]

/-! ## `∂_X` and `∂_{X|}` of a scalar function times a constant -/

private theorem cliffordCoordinates_reF_smul (φ : 𝔼 → ℂ) (A : 𝔸) :
    cliffordCoordinates (reF (fun y => φ y • A)) =
      fun y => (φ y).re • 𝔈 (complexifyRe A) - (φ y).im • 𝔈 (complexifyIm A) := by
  funext y; simp [cliffordCoordinates_apply, reF, complexifyRe_smul]

private theorem cliffordCoordinates_imF_smul (φ : 𝔼 → ℂ) (A : 𝔸) :
    cliffordCoordinates (imF (fun y => φ y • A)) =
      fun y => (φ y).re • 𝔈 (complexifyIm A) + (φ y).im • 𝔈 (complexifyRe A) := by
  funext y; simp [cliffordCoordinates_apply, imF, complexifyIm_smul]

private theorem hasFDerivAt_re_smul_sub {φ : 𝔼 → ℂ} {x : 𝔼} (hφ : DifferentiableAt ℝ φ x)
    (u v : EuclideanCliffordCoordinates (n + 1 + n + 1)) :
    HasFDerivAt (fun y => (φ y).re • u - (φ y).im • v)
      ((Complex.reCLM.comp (fderiv ℝ φ x)).smulRight u -
        (Complex.imCLM.comp (fderiv ℝ φ x)).smulRight v) x :=
  ((Complex.reCLM.hasFDerivAt.comp x hφ.hasFDerivAt).smul_const u).sub
    ((Complex.imCLM.hasFDerivAt.comp x hφ.hasFDerivAt).smul_const v)

/-- `∂ₖ` of `Re(φ A)`. -/
private theorem smoothPartial_reF_smul {φ : 𝔼 → ℂ} {x : 𝔼} (hφ : DifferentiableAt ℝ φ x) (A : 𝔸)
    (k : Fin (n + 1 + n + 1)) :
    smoothPartial k (reF (fun y => φ y • A)) x =
      (fderiv ℝ φ x (standardBasisVector k)).re • complexifyRe A -
        (fderiv ℝ φ x (standardBasisVector k)).im • complexifyIm A := by
  have h := hasFDerivAt_re_smul_sub hφ (𝔈 (complexifyRe A)) (𝔈 (complexifyIm A))
  apply (𝔈).injective
  rw [← cliffordCoordinates_apply, cliffordCoordinates_smoothPartial_apply k _ x
    (by rw [cliffordCoordinates_reF_smul]; exact h.differentiableAt), cliffordCoordinates_reF_smul,
    h.fderiv]
  simp [map_sub, map_smul]

/-- `∂ₖ` of `Im(φ A)`. -/
private theorem smoothPartial_imF_smul {φ : 𝔼 → ℂ} {x : 𝔼} (hφ : DifferentiableAt ℝ φ x) (A : 𝔸)
    (k : Fin (n + 1 + n + 1)) :
    smoothPartial k (imF (fun y => φ y • A)) x =
      (fderiv ℝ φ x (standardBasisVector k)).re • complexifyIm A +
        (fderiv ℝ φ x (standardBasisVector k)).im • complexifyRe A := by
  have h' : HasFDerivAt (fun y => (φ y).re • 𝔈 (complexifyIm A) + (φ y).im • 𝔈 (complexifyRe A))
      ((Complex.reCLM.comp (fderiv ℝ φ x)).smulRight (𝔈 (complexifyIm A)) +
        (Complex.imCLM.comp (fderiv ℝ φ x)).smulRight (𝔈 (complexifyRe A))) x :=
    ((Complex.reCLM.hasFDerivAt.comp x hφ.hasFDerivAt).smul_const _).add
      ((Complex.imCLM.hasFDerivAt.comp x hφ.hasFDerivAt).smul_const _)
  apply (𝔈).injective
  rw [← cliffordCoordinates_apply, cliffordCoordinates_smoothPartial_apply k _ x
    (by rw [cliffordCoordinates_imF_smul]; exact h'.differentiableAt), cliffordCoordinates_imF_smul,
    h'.fderiv]
  simp [map_add, map_smul]

/-- **`∂_X(φ A) = Σₖ (∂ₖφ) eₖ A`** for a complex-valued `φ` and a constant `A`. -/
theorem cDirac_smul_const {φ : 𝔼 → ℂ} {x : 𝔼} (hφ : DifferentiableAt ℝ φ x) (A : 𝔸) :
    cDirac (fun y => φ y • A) x =
      ∑ k, (fderiv ℝ φ x (standardBasisVector k)) • ((1 : ℂ) ⊗ₜ ι (standardBasisVector k) * A) := by
  refine complexify_ext ?_ ?_
  · simp only [cDirac, complexifyRe_cplx, smoothDirac, smoothPartial_reF_smul hφ, map_sum,
      complexifyRe_smul, complexifyRe_one_tmul_mul, complexifyIm_one_tmul_mul,
      smul_eq_mul, mul_sub, mul_smul_comm]
  · simp only [cDirac, complexifyIm_cplx, smoothDirac, smoothPartial_imF_smul hφ, map_sum,
      complexifyIm_smul, complexifyRe_one_tmul_mul, complexifyIm_one_tmul_mul,
      smul_eq_mul, mul_add, mul_smul_comm]

/-- **`∂_{X|}(φ A) = Σₖ (∂ₖφ) 𝒥[eₖ] A`**. -/
theorem cDiracJ_smul_const {φ : 𝔼 → ℂ} {x : 𝔼} (hφ : DifferentiableAt ℝ φ x) (A : 𝔸) :
    cDiracJ (fun y => φ y • A) x =
      ∑ k, (fderiv ℝ φ x (standardBasisVector k)) •
        ((1 : ℂ) ⊗ₜ cliffordJ (n + 1) (ι (standardBasisVector k)) * A) := by
  have hre : DifferentiableAt ℝ (cliffordCoordinates (reF (fun y => φ y • A))) x := by
    rw [cliffordCoordinates_reF_smul]
    exact (hasFDerivAt_re_smul_sub hφ _ _).differentiableAt
  have him : DifferentiableAt ℝ (cliffordCoordinates (imF (fun y => φ y • A))) x := by
    rw [cliffordCoordinates_imF_smul]
    exact ((Complex.reCLM.hasFDerivAt.comp x hφ.hasFDerivAt).smul_const _).add
      ((Complex.imCLM.hasFDerivAt.comp x hφ.hasFDerivAt).smul_const _) |>.differentiableAt
  refine complexify_ext ?_ ?_
  · simp only [cDiracJ, complexifyRe_cplx, rotDirac_sJSpin_eq_sum hre, smoothPartial_reF_smul hφ,
      map_sum, complexifyRe_smul, complexifyRe_one_tmul_mul,
      complexifyIm_one_tmul_mul, mul_sub, mul_smul_comm]
  · simp only [cDiracJ, complexifyIm_cplx, rotDirac_sJSpin_eq_sum him, smoothPartial_imF_smul hφ,
      map_sum, complexifyIm_smul, complexifyRe_one_tmul_mul,
      complexifyIm_one_tmul_mul, mul_add, mul_smul_comm]

/-! ## Vectors in the Witt basis -/

/-- `Σₖ cₖ eₖ = Σⱼ (c_{xⱼ}(𝔣ⱼ − 𝔣ⱼ†) + c_{yⱼ} i(𝔣ⱼ + 𝔣ⱼ†))`. -/
theorem sum_smul_G_eq (c : Fin (n + 1 + (n + 1)) → ℂ) :
    ∑ k, c k • (𝔖).G k = ∑ j : Fin (n + 1), (c (Fin.castAdd (n + 1) j) •
      ((𝔖).witt j - (𝔖).wittDagger j) +
        c (Fin.natAdd (n + 1) j) • (Complex.I • ((𝔖).witt j + (𝔖).wittDagger j))) := by
  rw [Fin.sum_univ_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [CliffordGens.G_castAdd_eq, CliffordGens.G_natAdd_eq]

/-- `Σₖ cₖ 𝒥[eₖ] = Σⱼ (−c_{xⱼ} i(𝔣ⱼ + 𝔣ⱼ†) + c_{yⱼ}(𝔣ⱼ − 𝔣ⱼ†))`. -/
theorem sum_smul_JG_eq (c : Fin (n + 1 + (n + 1)) → ℂ) :
    ∑ k, c k • ((1 : ℂ) ⊗ₜ cliffordJ (n + 1) (euclideanCliffordGenerator k)) =
      ∑ j : Fin (n + 1), ((-c (Fin.castAdd (n + 1) j)) •
        (Complex.I • ((𝔖).witt j + (𝔖).wittDagger j)) +
          c (Fin.natAdd (n + 1) j) • ((𝔖).witt j - (𝔖).wittDagger j)) := by
  rw [Fin.sum_univ_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [cliffordJ_generator_castAdd, cliffordJ_generator_natAdd, TensorProduct.tmul_neg]
  change c _ • -(𝔖).G (Fin.natAdd (n + 1) j) + c _ • (𝔖).G (Fin.castAdd (n + 1) j) = _
  rw [CliffordGens.G_castAdd_eq, CliffordGens.G_natAdd_eq]
  module

variable (n) in
/-- **The Cauchy–Riemann operator** `∂_{z̄ⱼ}φ = ½(∂_{xⱼ} + i∂_{yⱼ})φ`. -/
def dzbar (φ : 𝔼 → ℂ) (x : 𝔼) (j : Fin (n + 1)) : ℂ :=
  (1 / 2 : ℂ) * (fderiv ℝ φ x (standardBasisVector (Fin.castAdd (n + 1) j)) +
    Complex.I * fderiv ℝ φ x (standardBasisVector (Fin.natAdd (n + 1) j)))

/-- **`∂_X(gₙ 𝔣₁† ⋯ 𝔣ₙ† I) = 2 Σⱼ ∂_{z̄ⱼ}gₙ 𝔣ⱼ 𝔣₁† ⋯ 𝔣ₙ† I`**. -/
theorem cDirac_smul_topSpinor {φ : 𝔼 → ℂ} {x : 𝔼} (hφ : DifferentiableAt ℝ φ x) :
    cDirac (fun y => φ y • topSpinor n) x =
      ∑ j, (2 * dzbar n φ x j) • ((𝔖).witt j * topSpinor n) := by
  rw [cDirac_smul_const hφ]
  simp only [← smul_mul_assoc, ← Finset.sum_mul]
  have e := sum_smul_G_eq (n := n) fun k => fderiv ℝ φ x (standardBasisVector k)
  change (∑ k, _ • (𝔖).G k) * topSpinor n = _
  rw [e, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [add_mul, smul_mul_assoc, sub_mul, wittDagger_mul_topSpinor, sub_zero,
    add_zero, dzbar, smul_smul]
  module

/-- **`∂_{X|}(gₙ 𝔣₁† ⋯ 𝔣ₙ† I) = −2i Σⱼ ∂_{z̄ⱼ}gₙ 𝔣ⱼ 𝔣₁† ⋯ 𝔣ₙ† I`**. -/
theorem cDiracJ_smul_topSpinor {φ : 𝔼 → ℂ} {x : 𝔼} (hφ : DifferentiableAt ℝ φ x) :
    cDiracJ (fun y => φ y • topSpinor n) x =
      ∑ j, (-2 * Complex.I * dzbar n φ x j) • ((𝔖).witt j * topSpinor n) := by
  rw [cDiracJ_smul_const hφ]
  simp only [← smul_mul_assoc, ← Finset.sum_mul]
  have e := sum_smul_JG_eq (n := n) fun k => fderiv ℝ φ x (standardBasisVector k)
  change (∑ k, _ • ((1 : ℂ) ⊗ₜ cliffordJ (n + 1) (euclideanCliffordGenerator k))) * topSpinor n = _
  rw [e, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [add_mul, smul_mul_assoc, sub_mul, mul_assoc, wittDagger_mul_topSpinor,
    sub_zero, add_zero, dzbar, smul_smul]
  match_scalars
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- **[BDKDeSPS09, §5, p. 410]**: `g = gₙ 𝔣₁† ⋯ 𝔣ₙ† I` is h-monogenic at `x` iff `gₙ` satisfies the
Cauchy–Riemann equations `∂_{z̄ⱼ}gₙ = 0` there. -/
theorem hMonogenic_smul_topSpinor_iff {φ : 𝔼 → ℂ} {x : 𝔼} (hφ : DifferentiableAt ℝ φ x) :
    (cDirac (fun y => φ y • topSpinor n) x = 0 ∧ cDiracJ (fun y => φ y • topSpinor n) x = 0) ↔
      ∀ j, dzbar n φ x j = 0 := by
  rw [cDirac_smul_topSpinor hφ, cDiracJ_smul_topSpinor hφ]
  constructor
  · rintro ⟨h, -⟩ j
    have := eq_zero_of_sum_witt_mul_topSpinor h j
    simpa using this
  · intro h
    simp [h]

/-! ## `Z`, `Z†`, `dσ_Z`, `dσ_{Z†}` in the Witt basis -/

private theorem oneTmul_ι_eq (v : 𝔼) :
    (1 : ℂ) ⊗ₜ[ℝ] ι v = ∑ k : Fin (n + 1 + (n + 1)), (v k : ℂ) • (𝔖).G k := by
  change (1 : ℂ) ⊗ₜ[ℝ] CliffordAlgebra.ι (euclideanQuadraticForm (n + 1 + (n + 1))) v = _
  rw [ι_eq_sum_generator (N := n + 1) v, TensorProduct.tmul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [TensorProduct.tmul_smul]
  exact (Complex.coe_smul _ _).symm

private theorem oneTmul_Jι_eq (v : 𝔼) : (1 : ℂ) ⊗ₜ[ℝ] cliffordJ (n + 1) (ι v) =
    ∑ k : Fin (n + 1 + (n + 1)),
      (v k : ℂ) • ((1 : ℂ) ⊗ₜ[ℝ] cliffordJ (n + 1) (euclideanCliffordGenerator k)) := by
  change (1 : ℂ) ⊗ₜ[ℝ] cliffordJ (n + 1) (CliffordAlgebra.ι (euclideanQuadraticForm (n + 1 + (n + 1)))
    v) = _
  rw [ι_eq_sum_generator (N := n + 1) v, map_sum, TensorProduct.tmul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul (cliffordJ (n + 1)) (v k), TensorProduct.tmul_smul]
  exact (Complex.coe_smul _ _).symm

/-- `X + iX| = 2 Σⱼ zⱼ 𝔣ⱼ`. -/
private theorem oneTmul_ι_add_I_J (v : 𝔼) :
    (1 : ℂ) ⊗ₜ[ℝ] ι v + Complex.I • ((1 : ℂ) ⊗ₜ[ℝ] cliffordJ (n + 1) (ι v)) =
      ∑ j : Fin (n + 1), (2 * ((v (Fin.castAdd (n + 1) j) : ℂ) +
        Complex.I * v (Fin.natAdd (n + 1) j))) • (𝔖).witt j := by
  rw [oneTmul_ι_eq, oneTmul_Jι_eq, sum_smul_G_eq (fun k => (v k : ℂ)),
    sum_smul_JG_eq (fun k => (v k : ℂ)), Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  match_scalars <;> ring_nf <;> simp only [Complex.I_sq] <;> ring

/-- `X − iX| = −2 Σⱼ zⱼᶜ 𝔣ⱼ†`. -/
private theorem oneTmul_ι_sub_I_J (v : 𝔼) :
    (1 : ℂ) ⊗ₜ[ℝ] ι v - Complex.I • ((1 : ℂ) ⊗ₜ[ℝ] cliffordJ (n + 1) (ι v)) =
      ∑ j : Fin (n + 1), (-2 * ((v (Fin.castAdd (n + 1) j) : ℂ) -
        Complex.I * v (Fin.natAdd (n + 1) j))) • (𝔖).wittDagger j := by
  rw [oneTmul_ι_eq, oneTmul_Jι_eq, sum_smul_G_eq (fun k => (v k : ℂ)),
    sum_smul_JG_eq (fun k => (v k : ℂ)), Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  match_scalars <;> ring_nf <;> simp only [Complex.I_sq] <;> ring

variable (n) in
/-- `zⱼ = xⱼ + i yⱼ`. -/
def zC (j : Fin (n + 1)) (x : 𝔼) : ℂ := x (Fin.castAdd (n + 1) j) + Complex.I * x (Fin.natAdd (n + 1) j)

variable (n) in
/-- `zⱼᶜ = xⱼ − i yⱼ`. -/
def zbarC (j : Fin (n + 1)) (x : 𝔼) : ℂ :=
  x (Fin.castAdd (n + 1) j) - Complex.I * x (Fin.natAdd (n + 1) j)

/-- **`dẑⱼᶜ` read on `∂Γ`**: `dσ_{Z†} = Σⱼ 𝔣ⱼ dẑⱼᶜ` with `dẑⱼᶜ = −½(−1)^{n(n+1)/2}(2i)ⁿ(νₓⱼ + iν_yⱼ) dS`
(`hermSurfaceDagger_eq_sum`). -/
def dzcN (D : SmoothDomain (n + 1 + n + 1)) (j : Fin (n + 1))
    (ζ : EuclideanSpace ℝ (Fin (n + 1 + n + 1))) : ℂ :=
  (-(1 / 2 : ℂ) * hermConst n) * zC n j (𝔢 (D.normal ζ))

/-- **`dẑⱼ` read on `∂Γ`**: `dσ_Z = Σⱼ 𝔣ⱼ† dẑⱼ`, `dẑⱼ = ½(−1)^{n(n+1)/2}(2i)ⁿ(νₓⱼ − iν_yⱼ) dS`. -/
private def dzN (D : SmoothDomain (n + 1 + n + 1)) (j : Fin (n + 1))
    (ζ : EuclideanSpace ℝ (Fin (n + 1 + n + 1))) : ℂ :=
  ((1 / 2 : ℂ) * hermConst n) * zbarC n j (𝔢 (D.normal ζ))

/-- **`Z = Σⱼ zⱼ 𝔣ⱼ`**. -/
theorem hermZ_eq_sum (x : 𝔼) : hermZ x = ∑ j, zC n j x • (𝔖).witt j := by
  rw [hermZ, oneTmul_ι_add_I_J, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_smul, zC]; congr 1; ring

/-- **`Z† = Σⱼ zⱼᶜ 𝔣ⱼ†`**. -/
theorem hermZDagger_eq_sum (x : 𝔼) : hermZDagger x = ∑ j, zbarC n j x • (𝔖).wittDagger j := by
  rw [hermZDagger, oneTmul_ι_sub_I_J, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_smul, zbarC]; congr 1; ring

/-- **`dσ_Z = Σⱼ 𝔣ⱼ† dẑⱼ`** on `∂Γ`. -/
private theorem hermSurface_eq_sum (D : SmoothDomain (n + 1 + n + 1))
    (ζ : EuclideanSpace ℝ (Fin (n + 1 + n + 1))) :
    hermSurface D ζ = ∑ j, dzN D j ζ • (𝔖).wittDagger j := by
  rw [hermSurface, rotNormal, spinAd_sJSpin, cliffordNormal]
  change (_ : ℂ) • ((1 : ℂ) ⊗ₜ[ℝ] ι (𝔢 (D.normal ζ)) -
    Complex.I • ((1 : ℂ) ⊗ₜ[ℝ] cliffordJ (n + 1) (ι (𝔢 (D.normal ζ))))) = _
  rw [oneTmul_ι_sub_I_J, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_smul, dzN, zbarC]; congr 1; ring

/-- **`dσ_{Z†} = Σⱼ 𝔣ⱼ dẑⱼᶜ`** on `∂Γ`. -/
theorem hermSurfaceDagger_eq_sum (D : SmoothDomain (n + 1 + n + 1))
    (ζ : EuclideanSpace ℝ (Fin (n + 1 + n + 1))) :
    hermSurfaceDagger D ζ = ∑ j, dzcN D j ζ • (𝔖).witt j := by
  rw [hermSurfaceDagger, rotNormal, spinAd_sJSpin, cliffordNormal]
  change (_ : ℂ) • ((1 : ℂ) ⊗ₜ[ℝ] ι (𝔢 (D.normal ζ)) +
    Complex.I • ((1 : ℂ) ⊗ₜ[ℝ] cliffordJ (n + 1) (ι (𝔢 (D.normal ζ))))) = _
  rw [oneTmul_ι_add_I_J, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_smul, dzcN, zC]; congr 1; ring

/-! ## The entries of `𝓔 dΣ G₀` for `g = gₙ 𝔣₁† ⋯ 𝔣ₙ† I` -/

variable (D : SmoothDomain (n + 1 + n + 1))

theorem hermSurface_mul_topSpinor (ζ : EuclideanSpace ℝ (Fin (n + 1 + n + 1))) :
    hermSurface D ζ * topSpinor n = 0 := by
  rw [hermSurface_eq_sum, Finset.sum_mul]
  exact Finset.sum_eq_zero fun j _ => by rw [smul_mul_assoc, wittDagger_mul_topSpinor, smul_zero]

private theorem hermSurfaceDagger_mul_topSpinor (ζ : EuclideanSpace ℝ (Fin (n + 1 + n + 1))) :
    hermSurfaceDagger D ζ * topSpinor n = ∑ k, dzcN D k ζ • ((𝔖).witt k * topSpinor n) := by
  rw [hermSurfaceDagger_eq_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => smul_mul_assoc _ _ _

/-- `Z† dσ_{Z†} 𝔣₁† ⋯ 𝔣ₙ† I = Σⱼ zⱼᶜ dẑⱼᶜ 𝔣₁† ⋯ 𝔣ₙ† I`, by the duality of the Witt basis. -/
private theorem hermZDagger_mul_hermSurfaceDagger_mul (x : 𝔼) (ζ : EuclideanSpace ℝ (Fin (n + 1 + n + 1))) :
    hermZDagger x * (hermSurfaceDagger D ζ * topSpinor n) =
      (∑ j, zbarC n j x * dzcN D j ζ) • topSpinor n := by
  rw [hermSurfaceDagger_mul_topSpinor, hermZDagger_eq_sum, Finset.sum_mul, Finset.sum_smul]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Finset.mul_sum, smul_mul_assoc, mul_smul_comm, wittDagger_mul_witt_mul_topSpinor,
    smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, smul_smul, mul_comm]

/-- `Z dσ_{Z†} 𝔣₁† ⋯ 𝔣ₙ† I = Σⱼₖ zⱼ dẑₖᶜ 𝔣ⱼ𝔣ₖ 𝔣₁† ⋯ 𝔣ₙ† I`. -/
private theorem hermZ_mul_hermSurfaceDagger_mul (x : 𝔼) (ζ : EuclideanSpace ℝ (Fin (n + 1 + n + 1))) :
    hermZ x * (hermSurfaceDagger D ζ * topSpinor n) =
      ∑ j, ∑ k, (zC n j x * dzcN D k ζ) • ((𝔖).witt j * ((𝔖).witt k * topSpinor n)) := by
  rw [hermSurfaceDagger_mul_topSpinor, hermZ_eq_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Finset.mul_sum, smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm]

theorem mul_neg_tmul (a b : 𝔸) : a * -b = -(a * b) := mul_neg a b

/-- The radial factor `2/(a_{2n}|X|^{2n})` of `𝓔`, `𝓔†`. -/
def hermRadial (x : 𝔼) : ℂ :=
  ((2 / ((sphereMeasure (n + 1 + n + 1)).real univ * euclideanNorm x ^ (n + 1 + n + 1)) : ℝ) : ℂ)

/-- **The first entry of `𝓔(Z − V) dΣ G₀`** for `g = gₙ 𝔣₁† ⋯ 𝔣ₙ† I`:
`−𝓔†(Z − V) dσ_{Z†} g = −(2/(a_{2n}ρ^{2n})) Σⱼ (zⱼᶜ − vⱼᶜ) dẑⱼᶜ gₙ 𝔣₁† ⋯ 𝔣ₙ† I`. -/
theorem matrixIntegrand_topSpinor_fst (x : 𝔼) (ζ : EuclideanSpace ℝ (Fin (n + 1 + n + 1))) (c : ℂ) :
    (circMul (circMul (hermKernel x, hermKernelDagger x) (hermSurface D ζ, -hermSurfaceDagger D ζ))
      (c • topSpinor n, 0)).1 =
        (-(hermRadial x * c * ∑ j, zbarC n j x * dzcN D j ζ)) • topSpinor n := by
  simp only [circMul, mul_zero, add_zero, add_mul, mul_smul_comm, mul_assoc,
    hermSurface_mul_topSpinor, zero_add, neg_mul_tmul]
  rw [mul_neg_tmul, hermKernelDagger_eq, smul_mul_assoc, hermZDagger_mul_hermSurfaceDagger_mul,
    hermRadial]
  module

/-- **The second entry of `𝓔(Z − V) dΣ G₀`**: `−𝓔(Z − V) dσ_{Z†} g`. -/
theorem matrixIntegrand_topSpinor_snd (x : 𝔼) (ζ : EuclideanSpace ℝ (Fin (n + 1 + n + 1))) (c : ℂ) :
    (circMul (circMul (hermKernel x, hermKernelDagger x) (hermSurface D ζ, -hermSurfaceDagger D ζ))
      (c • topSpinor n, 0)).2 = ∑ j, ∑ k, (-(hermRadial x * c * (zC n j x * dzcN D k ζ))) •
        ((𝔖).witt j * ((𝔖).witt k * topSpinor n)) := by
  simp only [circMul, mul_zero, zero_add, add_mul, mul_smul_comm, mul_assoc,
    hermSurface_mul_topSpinor, add_zero, neg_mul_tmul]
  rw [mul_neg_tmul, hermKernel_eq, smul_mul_assoc, hermZ_mul_hermSurfaceDagger_mul, hermRadial]
  simp only [Finset.smul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  module

/-! ## Integrals of scalar multiples of a constant -/

variable {D}

theorem cInt_smul_const {α : Type*} [MeasurableSpace α] {μ : Measure α} {s : α → ℂ}
    (hs : Integrable s μ) (A : 𝔸) : cInt μ (fun a => s a • A) = (∫ a, s a ∂μ) • A := by
  have h1 : ∫ a, 𝔈 (reF (fun a => s a • A) a) ∂μ =
      (∫ a, s a ∂μ).re • 𝔈 (complexifyRe A) - (∫ a, s a ∂μ).im • 𝔈 (complexifyIm A) := by
    simp only [reF, complexifyRe_smul, map_sub, map_smul]
    have hre : Integrable (fun a => (s a).re) μ := hs.re
    have him : Integrable (fun a => (s a).im) μ := hs.im
    rw [integral_sub (hre.smul_const _) (him.smul_const _), integral_smul_const,
      integral_smul_const, show ∫ a, (s a).re ∂μ = (∫ a, s a ∂μ).re from integral_re hs,
      show ∫ a, (s a).im ∂μ = (∫ a, s a ∂μ).im from integral_im hs]
  have h2 : ∫ a, 𝔈 (imF (fun a => s a • A) a) ∂μ =
      (∫ a, s a ∂μ).re • 𝔈 (complexifyIm A) + (∫ a, s a ∂μ).im • 𝔈 (complexifyRe A) := by
    simp only [imF, complexifyIm_smul, map_add, map_smul]
    have hre : Integrable (fun a => (s a).re) μ := hs.re
    have him : Integrable (fun a => (s a).im) μ := hs.im
    rw [integral_add (hre.smul_const _) (him.smul_const _), integral_smul_const,
      integral_smul_const, show ∫ a, (s a).re ∂μ = (∫ a, s a ∂μ).re from integral_re hs,
      show ∫ a, (s a).im ∂μ = (∫ a, s a ∂μ).im from integral_im hs]
  rw [cInt, h1, h2]
  refine complexify_ext ?_ ?_ <;> simp [complexifyRe_smul, complexifyIm_smul]

theorem cInt_of_integrable_smul {α : Type*} [MeasurableSpace α] {μ : Measure α} {s : α → ℂ}
    (hs : Integrable s μ) (A : 𝔸) : CInt μ (fun a => s a • A) :=
  ⟨((hs.re.smul_const (𝔈 (complexifyRe A))).sub (hs.im.smul_const (𝔈 (complexifyIm A)))).congr
      (Eventually.of_forall fun a => by simp [reF, complexifyRe_smul]),
    ((hs.re.smul_const (𝔈 (complexifyIm A))).add (hs.im.smul_const (𝔈 (complexifyRe A)))).congr
      (Eventually.of_forall fun a => by simp [imF, complexifyIm_smul])⟩

theorem CInt.sum {α β : Type*} [MeasurableSpace α] {μ : Measure α} (t : Finset β)
    {F : β → α → 𝔸} (h : ∀ i, CInt μ (F i)) : CInt μ (fun a => ∑ i ∈ t, F i a) := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨by simp [reF], by simp [imF]⟩
  | insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

theorem cInt_sum {α β : Type*} [MeasurableSpace α] {μ : Measure α} (t : Finset β)
    {F : β → α → 𝔸} (h : ∀ i, CInt μ (F i)) :
    cInt μ (fun a => ∑ i ∈ t, F i a) = ∑ i ∈ t, cInt μ (F i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact cInt_eq_zero_of_ae (Eventually.of_forall fun _ => rfl)
  | insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    rw [cInt_add (h i) (CInt.sum t h), ih]

/-! ## Continuity on the boundary -/

private theorem continuousOn_hermRadial_trace {Y : 𝔼} (hY : Y ∉ domainBoundary D) :
    ContinuousOn (fun ζ => hermRadial (𝔢 ζ - Y)) D.boundary := by
  have ha := sphereMeasure_real_univ_pos (n := n + 1 + n + 1) (by omega)
  have hc : Continuous fun ζ : EuclideanSpace ℝ (Fin (n + 1 + n + 1)) => 𝔢 ζ - Y :=
    continuous_pi fun k => ((continuous_apply k).comp (𝔢).continuous).sub continuous_const
  refine Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.div
    ((continuous_const.mul ((continuous_euclideanNorm.comp hc).pow _)).continuousOn) fun ζ hζ => ?_)
  have hne : 𝔢 ζ - Y ≠ 0 := sub_ne_zero.2 fun h => hY (h ▸
    (mem_domainBoundary_euclideanSpaceEquiv D).2 hζ)
  exact mul_ne_zero ha.ne' (pow_ne_zero _ (euclideanNorm_ne_zero hne))

private theorem continuous_zC (j : Fin (n + 1)) : Continuous (zC n j) := by
  unfold zC; fun_prop

private theorem continuous_zbarC (j : Fin (n + 1)) : Continuous (zbarC n j) := by
  unfold zbarC; fun_prop

private theorem continuousOn_dzcN (j : Fin (n + 1)) : ContinuousOn (dzcN D j) D.boundary := by
  unfold dzcN
  exact continuousOn_const.mul ((continuous_zC j).comp_continuousOn ((𝔢).continuous.comp_continuousOn
    (D.continuousOn_normal.mono fun x hx => D.gradient_ne_zero x hx)))

private theorem continuousOn_trace_complex {φ : 𝔼 → ℂ} {U : Set (EuclideanPoint (n + 1 + n + 1))}
    (hsub : closure (domainInner D) ⊆ U) (hφ : ContinuousOn φ U) :
    ContinuousOn (fun ζ => φ (𝔢 ζ)) D.boundary :=
  hφ.comp (𝔢).continuous.continuousOn fun _ hζ =>
    hsub (domainBoundary_subset_closure_domainInner D
      ((mem_domainBoundary_euclideanSpaceEquiv D).2 hζ))

theorem partsContDiffOn_smul_const {φ : 𝔼 → ℂ} {U : Set (EuclideanPoint (n + 1 + n + 1))}
    (hφ : ContDiffOn ℝ 1 φ U) (A : 𝔸) : PartsContDiffOn (fun y => φ y • A) U := by
  have hre := Complex.reCLM.contDiff.comp_contDiffOn hφ
  have him := Complex.imCLM.contDiff.comp_contDiffOn hφ
  constructor
  · unfold CliffordContDiffOn
    rw [cliffordCoordinates_reF_smul]
    exact (hre.smul contDiffOn_const).sub (him.smul contDiffOn_const)
  · unfold CliffordContDiffOn
    rw [cliffordCoordinates_imF_smul]
    exact (hre.smul contDiffOn_const).add (him.smul contDiffOn_const)

/-! ## The Martinelli–Bochner formula -/

private theorem zbarC_sub (j : Fin (n + 1)) (x y : 𝔼) : zbarC n j (x - y) = zbarC n j x - zbarC n j y := by
  simp only [zbarC, Pi.sub_apply, Complex.ofReal_sub]; ring

private theorem zC_sub (j : Fin (n + 1)) (x y : 𝔼) : zC n j (x - y) = zC n j x - zC n j y := by
  simp only [zC, Pi.sub_apply, Complex.ofReal_sub]; ring

private theorem continuousOn_sub_trace (Y : 𝔼) :
    Continuous fun ζ : EuclideanSpace ℝ (Fin (n + 1 + n + 1)) => 𝔢 ζ - Y :=
  continuous_pi fun k => ((continuous_apply k).comp (𝔢).continuous).sub continuous_const

/-- The scalar integrand `−(2/(a_{2n}ρ^{2n})) gₙ Σⱼ (zⱼᶜ − vⱼᶜ) dẑⱼᶜ` of the first entry. -/
def mbScalar (D : SmoothDomain (n + 1 + n + 1)) (φ : 𝔼 → ℂ) (Y : 𝔼)
    (ζ : EuclideanSpace ℝ (Fin (n + 1 + n + 1))) : ℂ :=
  -(hermRadial (𝔢 ζ - Y) * φ (𝔢 ζ) * ∑ j, zbarC n j (𝔢 ζ - Y) * dzcN D j ζ)

theorem integrable_mbScalar {Y : 𝔼} (hY : Y ∉ domainBoundary D)
    {U : Set (EuclideanPoint (n + 1 + n + 1))} (hsub : closure (domainInner D) ⊆ U) {φ : 𝔼 → ℂ}
    (hφ : ContinuousOn φ U) : Integrable (mbScalar D φ Y) D.surfaceMeasure :=
  D.integrable_of_continuousOn (((continuousOn_hermRadial_trace hY).mul
    (continuousOn_trace_complex hsub hφ)).mul (continuousOn_finsetSum _ fun j _ =>
      ((continuous_zbarC j).comp (continuousOn_sub_trace Y)).continuousOn.mul
        (continuousOn_dzcN j))).neg

/-- **[BDKDeSPS09, §5, p. 412] (the Martinelli–Bochner formula)**: for `gₙ` holomorphic in `Γ⁺`
(`∂_{z̄ⱼ}gₙ = 0`) and of class `C¹` near `closure Γ⁺`, and `Y ∈ Γ⁺`,
`(−1)^{n(n+1)/2} gₙ(Y) = −∫_{∂Γ} ((n − 1)!/(2πi)ⁿ) ρ^{−2n} Σⱼ (zⱼᶜ − vⱼᶜ) dẑⱼᶜ gₙ(X)`, `ρ = |Z − V|`,
`dẑⱼᶜ` read on `∂Γ` (`dzcN`); the paper's `n` is `n + 1`. -/
theorem martinelliBochner {U : Set (EuclideanPoint (n + 1 + n + 1))} (hU : IsOpen U)
    (hsub : closure (domainInner D) ⊆ U) {φ : 𝔼 → ℂ} (hφ : ContDiffOn ℝ 1 φ U)
    (hhol : ∀ x ∈ domainInner D, ∀ j, dzbar n φ x j = 0) {Y : 𝔼} (hY : Y ∈ domainInner D) :
    (-1 : ℂ) ^ ((n + 1) * (n + 2) / 2) * φ Y =
      -∫ ζ, ((n.factorial : ℂ) / (2 * Real.pi * Complex.I) ^ (n + 1)) *
        ((1 / euclideanNorm (𝔢 ζ - Y) ^ (n + 1 + n + 1) : ℝ) : ℂ) *
          ∑ j, (zbarC n j (𝔢 ζ) - zbarC n j Y) * dzcN D j ζ * φ (𝔢 ζ) ∂D.surfaceMeasure := by
  have hg := partsContDiffOn_smul_const hφ (topSpinor n)
  have hmon : ∀ x ∈ domainInner D, cDirac (fun y => φ y • topSpinor n) x = 0 ∧
      cDiracJ (fun y => φ y • topSpinor n) x = 0 := fun x hx => by
    have hxU : x ∈ U := hsub (subset_closure hx)
    exact (hMonogenic_smul_topSpinor_iff ((hφ.differentiableOn one_ne_zero x hxU).differentiableAt
      (hU.mem_nhds hxU))).2 (hhol x hx)
  have h := matrixCauchy_eq_of_hMonogenic (Or.inl hY) hU hsub hg hmon
  simp only [hY, ↓reduceIte] at h
  have h1 := congrArg Prod.fst h
  simp only [matrixCauchy, matrixIntegrand_topSpinor_fst] at h1
  have hint := integrable_mbScalar (notMem_domainBoundary_of_mem_domainInner D hY) hsub
    hφ.continuousOn
  have h2 : (∫ ζ, mbScalar D φ Y ζ ∂D.surfaceMeasure) = hermConst n * φ Y := by
    refine smul_left_injective ℂ (topSpinor_ne_zero (n := n)) ?_
    simp only
    rw [← cInt_smul_const hint, ← hIntegral_eq_cInt, smul_smul] at *
    exact h1
  have ha : ((sphereMeasure (n + 1 + n + 1)).real univ : ℂ) ≠ 0 := by
    exact_mod_cast (sphereMeasure_real_univ_pos (by omega : 0 < n + 1 + n + 1)).ne'
  have e : ∀ ζ, ((n.factorial : ℂ) / (2 * Real.pi * Complex.I) ^ (n + 1)) *
      ((1 / euclideanNorm (𝔢 ζ - Y) ^ (n + 1 + n + 1) : ℝ) : ℂ) *
        ∑ j, (zbarC n j (𝔢 ζ) - zbarC n j Y) * dzcN D j ζ * φ (𝔢 ζ) =
      ((n.factorial : ℂ) / (2 * Real.pi * Complex.I) ^ (n + 1) *
        (((sphereMeasure (n + 1 + n + 1)).real univ : ℂ) / 2)) * -mbScalar D φ Y ζ := fun ζ => by
    simp only [mbScalar, hermRadial, zbarC_sub, neg_neg, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    field_simp
  rw [integral_congr_ae (Eventually.of_forall e), integral_const_mul, integral_neg, h2,
    hermConst, show (sphereMeasure (n + 1 + n + 1)).real univ = sphereArea (n + 1 + (n + 1)) from rfl,
    sphereArea_add_self (by omega : 0 < n + 1), Nat.add_sub_cancel]
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hf : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  push_cast
  field_simp
  ring

/-- The scalar integrands `−(2/(a_{2n}ρ^{2n})) gₙ (zⱼ − vⱼ) dẑₖᶜ` of the second entry. -/
def mbPair (D : SmoothDomain (n + 1 + n + 1)) (φ : 𝔼 → ℂ) (Y : 𝔼) (j k : Fin (n + 1))
    (ζ : EuclideanSpace ℝ (Fin (n + 1 + n + 1))) : ℂ :=
  -(hermRadial (𝔢 ζ - Y) * φ (𝔢 ζ) * (zC n j (𝔢 ζ - Y) * dzcN D k ζ))

theorem integrable_mbPair {Y : 𝔼} (hY : Y ∉ domainBoundary D)
    {U : Set (EuclideanPoint (n + 1 + n + 1))} (hsub : closure (domainInner D) ⊆ U) {φ : 𝔼 → ℂ}
    (hφ : ContinuousOn φ U) (j k : Fin (n + 1)) : Integrable (mbPair D φ Y j k) D.surfaceMeasure :=
  D.integrable_of_continuousOn (((continuousOn_hermRadial_trace hY).mul
    (continuousOn_trace_complex hsub hφ)).mul
      (((continuous_zC j).comp (continuousOn_sub_trace Y)).continuousOn.mul
        (continuousOn_dzcN k))).neg

/-- **[BDKDeSPS09, §5, pp. 412–413], the second statement**: the second entry of (4.11) for
`g = gₙ 𝔣₁† ⋯ 𝔣ₙ† I` is `0 = −∫_{∂Γ} (2/(a_{2n}ρ^{2n})) Σ_{j,k} (zⱼ − vⱼ) dẑₖᶜ gₙ 𝔣ⱼ𝔣ₖ𝔣₁† ⋯ 𝔣ₙ† I`
(the terms `j = k` vanish, `𝔣ⱼ² = 0`), which decomposes into
`∫_{∂Γ} (zⱼ − vⱼ)/ρ^{2n} dẑₖᶜ gₙ = ∫_{∂Γ} (zₖ − vₖ)/ρ^{2n} dẑⱼᶜ gₙ`. -/
theorem martinelliBochner_symm {U : Set (EuclideanPoint (n + 1 + n + 1))} (hU : IsOpen U)
    (hsub : closure (domainInner D) ⊆ U) {φ : 𝔼 → ℂ} (hφ : ContDiffOn ℝ 1 φ U)
    (hhol : ∀ x ∈ domainInner D, ∀ j, dzbar n φ x j = 0) {Y : 𝔼} (hY : Y ∈ domainInner D)
    (j k : Fin (n + 1)) :
    ∫ ζ, (zC n j (𝔢 ζ) - zC n j Y) / ((euclideanNorm (𝔢 ζ - Y) ^ (n + 1 + n + 1) : ℝ) : ℂ) *
        dzcN D k ζ * φ (𝔢 ζ) ∂D.surfaceMeasure =
      ∫ ζ, (zC n k (𝔢 ζ) - zC n k Y) / ((euclideanNorm (𝔢 ζ - Y) ^ (n + 1 + n + 1) : ℝ) : ℂ) *
        dzcN D j ζ * φ (𝔢 ζ) ∂D.surfaceMeasure := by
  have hg := partsContDiffOn_smul_const hφ (topSpinor n)
  have hmon : ∀ x ∈ domainInner D, cDirac (fun y => φ y • topSpinor n) x = 0 ∧
      cDiracJ (fun y => φ y • topSpinor n) x = 0 := fun x hx => by
    have hxU : x ∈ U := hsub (subset_closure hx)
    exact (hMonogenic_smul_topSpinor_iff ((hφ.differentiableOn one_ne_zero x hxU).differentiableAt
      (hU.mem_nhds hxU))).2 (hhol x hx)
  have h := matrixCauchy_eq_of_hMonogenic (Or.inl hY) hU hsub hg hmon
  simp only [hY, ↓reduceIte] at h
  have h1 := congrArg Prod.snd h
  simp only [matrixCauchy, matrixIntegrand_topSpinor_snd] at h1
  have hint := integrable_mbPair (notMem_domainBoundary_of_mem_domainInner D hY) hsub
    hφ.continuousOn
  have hc : ∀ p q, CInt D.surfaceMeasure
      (fun ζ => mbPair D φ Y p q ζ • ((𝔖).witt p * ((𝔖).witt q * topSpinor n))) :=
    fun p q => cInt_of_integrable_smul (hint p q) _
  have h2 : ∑ p, ∑ q, (∫ ζ, mbPair D φ Y p q ζ ∂D.surfaceMeasure) •
      ((𝔖).witt p * ((𝔖).witt q * topSpinor n)) = 0 := by
    rw [← h1, hIntegral_eq_cInt]
    change _ = cInt _ (fun ζ => ∑ p, ∑ q, mbPair D φ Y p q ζ •
      ((𝔖).witt p * ((𝔖).witt q * topSpinor n)))
    rw [cInt_sum _ fun p => CInt.sum _ fun q => hc p q]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [cInt_sum _ fun q => hc p q]
    exact Finset.sum_congr rfl fun q _ => (cInt_smul_const (hint p q) _).symm
  have h3 := congrArg (fun x => (𝔖).wittDagger k * ((𝔖).wittDagger j * x)) h2
  simp only [Finset.mul_sum, mul_smul_comm, wittDagger_mul_wittDagger_mul_pair, mul_zero,
    smul_sub, smul_ite, smul_zero, Finset.sum_sub_distrib] at h3
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    Finset.sum_ite_irrel, Finset.sum_const_zero] at h3
  rw [← sub_smul] at h3
  have h4 := sub_eq_zero.1 ((smul_eq_zero.1 h3).resolve_right topSpinor_ne_zero)
  have ha : ((sphereMeasure (n + 1 + n + 1)).real univ : ℂ) ≠ 0 := by
    exact_mod_cast (sphereMeasure_real_univ_pos (by omega : 0 < n + 1 + n + 1)).ne'
  have e : ∀ p q ζ, (zC n p (𝔢 ζ) - zC n p Y) /
      ((euclideanNorm (𝔢 ζ - Y) ^ (n + 1 + n + 1) : ℝ) : ℂ) * dzcN D q ζ * φ (𝔢 ζ) =
      (-(((sphereMeasure (n + 1 + n + 1)).real univ : ℂ) / 2)) * mbPair D φ Y p q ζ := by
    intro p q ζ
    simp only [mbPair, hermRadial, zC_sub]
    push_cast
    field_simp
  rw [integral_congr_ae (Eventually.of_forall (e j k)), integral_congr_ae
    (Eventually.of_forall (e k j)), integral_const_mul, integral_const_mul, h4]

end CliffordAnalysis
