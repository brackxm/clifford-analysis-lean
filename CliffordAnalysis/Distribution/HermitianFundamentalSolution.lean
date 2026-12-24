/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Algebra.CliffordGenerators
public import CliffordAnalysis.Distribution.FundamentalSolutionComponents

/-!
# The Hermitean Cauchy kernel as a fundamental solution of the Hermitean Dirac matrix

[BDKDeS08, §4, p. 9], [BDKDeSPS09, Theorem 4.1]. On `ℝ^{2n}` (dimension `n + n`), with distributions valued in `ℂ_{2n} = ℂ ⊗ ℝ_{0,2n}` (`CliffordDist`):

* `cliffordJD` — the complex structure `𝒥[eⱼ] = −e_{n+j}`, `𝒥[e_{n+j}] = eⱼ` on `ℂ_{2n}`, an algebra
  automorphism; `mapD` applies it to a distribution;
* `twistedDiracD` — `∂_{X|} = Σₖ 𝒥[eₖ] ∂ₖ`, with `∂_{X|} 𝒥[T] = 𝒥[∂_X T]`
  (`twistedDiracD_mapD`); `twistedFundamentalSolutionD` — `E| = 𝒥[E]`, and `∂_{X|} E| = δ`;
* `hermKernelD`, `hermKernelDaggerD` — `𝓔 = −(E + iE|)`, `𝓔† = E − iE|`; their values
  `⟨𝓔, φ⟩ = Σⱼ (∫ yⱼ φ/(a_{2n}|y|^{2n})) (eⱼ + i𝒥[eⱼ])` (`hermKernelD_apply`), i.e. the regular
  distribution of `2Z/(a_{2n}|Z|^{2n})`, and likewise for `𝓔†`;
* `hDiracZD`, `hDiracZDaggerD` — `∂_Z = −¼(∂_X − i∂_{X|})`, `∂_{Z†} = ¼(∂_X + i∂_{X|})`;
* `hermDiracMatrix_hermKernelD` — **`D_{(Z,Z†)} 𝓔 = δ`**: `∂_Z 𝓔 + ∂_{Z†} 𝓔† = δ` and
  `∂_{Z†} 𝓔 + ∂_Z 𝓔† = 0`, from `∂_X E = δ` and `∂_{X|} E| = δ` alone, the cross terms
  `∂_X E|`, `∂_{X|} E` cancelling.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped Distributions


namespace CliffordAnalysis

open ClassicalAnalysis

variable {n : ℕ}

local notation "ℂℓ" => ComplexClifford (n + n)

/-! ## The complex structure on `ℂ_{2n}` -/

variable (n) in
/-- `J(x, y) = (y, −x)` on `ℂ^{2n}`. -/
def complexJVec : (Fin (n + n) → ℂ) →ₗ[ℂ] (Fin (n + n) → ℂ) where
  toFun v := Fin.append (fun j : Fin n => v (Fin.natAdd n j))
    (fun j : Fin n => -v (Fin.castAdd n j))
  map_add' v w := by
    funext k
    refine Fin.addCases (fun j => ?_) (fun j => ?_) k
    · simp only [Fin.append_left, Pi.add_apply]
    · simp only [Fin.append_right, Pi.add_apply, neg_add]
  map_smul' c v := by
    funext k
    refine Fin.addCases (fun j => ?_) (fun j => ?_) k
    · simp only [Fin.append_left, Pi.smul_apply, RingHom.id_apply]
    · simp only [Fin.append_right, Pi.smul_apply, smul_neg, RingHom.id_apply]

/-- `(𝒥v)_{xⱼ} = v_{yⱼ}`. -/
theorem complexJVec_castAdd (v : Fin (n + n) → ℂ) (j : Fin n) :
    complexJVec n v (Fin.castAdd n j) = v (Fin.natAdd n j) := by
  simp [complexJVec]

/-- `(𝒥v)_{yⱼ} = −v_{xⱼ}`. -/
theorem complexJVec_natAdd (v : Fin (n + n) → ℂ) (j : Fin n) :
    complexJVec n v (Fin.natAdd n j) = -v (Fin.castAdd n j) := by
  simp only [complexJVec, LinearMap.coe_mk, AddHom.coe_mk]
  exact Fin.append_right _ _ _

theorem complexCliffordForm_complexJVec (v : Fin (n + n) → ℂ) :
    complexCliffordForm (n + n) (complexJVec n v) = complexCliffordForm (n + n) v := by
  simp only [complexCliffordForm, QuadraticMap.weightedSumSquares_apply, smul_eq_mul]
  rw [show (Finset.univ : Finset (Fin (n + n))) = Finset.univ from rfl]
  rw [Fin.sum_univ_add (fun k : Fin (n + n) => -1 * (complexJVec n v k * complexJVec n v k)),
    Fin.sum_univ_add (fun k : Fin (n + n) => -1 * (v k * v k))]
  simp only [complexJVec_castAdd, complexJVec_natAdd, neg_mul_neg]
  ring

variable (n) in
/-- `J` as an isometry of `Q(z) = −Σ zₖ²`. -/
def complexJIsometry :
    (complexCliffordForm (n + n)).Isometry (complexCliffordForm (n + n)) where
  toLinearMap := complexJVec n
  map_app' := complexCliffordForm_complexJVec

variable (n) in
/-- **The complex structure `𝒥` on `ℂ_{2n}`**, the algebra automorphism extending `J`. -/
def cliffordJD : ℂℓ →ₐ[ℂ] ℂℓ := CliffordAlgebra.map (complexJIsometry n)

private theorem cliffordJD_cliffordE_castAdd (j : Fin n) :
    cliffordJD n (cliffordE (Fin.castAdd n j)) = -cliffordE (Fin.natAdd n j) := by
  rw [cliffordJD, cliffordE, CliffordAlgebra.map_apply_ι, cliffordE, ← map_neg]
  congr 1
  funext k
  refine Fin.addCases (fun i => ?_) (fun i => ?_) k
  · show complexJVec n _ _ = _
    rw [complexJVec_castAdd]
    simp [Pi.single_apply, Fin.ext_iff]
    have := i.isLt
    have := j.isLt
    have h1 : ¬((i : ℕ) + n = j) := by omega
    have h2 : ¬((i : ℕ) = j + n) := by omega
    simp [h1, h2]
  · show complexJVec n _ _ = _
    rw [complexJVec_natAdd]
    simp [Pi.single_apply, Fin.ext_iff]

private theorem cliffordJD_cliffordE_natAdd (j : Fin n) :
    cliffordJD n (cliffordE (Fin.natAdd n j)) = cliffordE (Fin.castAdd n j) := by
  rw [cliffordJD, cliffordE, CliffordAlgebra.map_apply_ι, cliffordE]
  congr 1
  funext k
  refine Fin.addCases (fun i => ?_) (fun i => ?_) k
  · show complexJVec n _ _ = _
    rw [complexJVec_castAdd]
    simp [Pi.single_apply, Fin.ext_iff]
  · show complexJVec n _ _ = _
    rw [complexJVec_natAdd]
    simp [Pi.single_apply, Fin.ext_iff]
    have := i.isLt
    have := j.isLt
    have h1 : ¬((i : ℕ) + n = j) := by omega
    have h2 : ¬((i : ℕ) = j + n) := by omega
    simp [h1, h2]

/-! ## The twisted Dirac operator and `E|` -/

/-- A `ℂ`-algebra map applied to the values of a distribution. -/
def mapD {m : ℕ} (f : ComplexClifford m →ₐ[ℂ] ComplexClifford m) :
    CliffordDist m →ₗ[ℂ] CliffordDist m where
  toFun T := (f.toLinearMap.restrictScalars ℝ) ∘ₗ T
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

@[simp] theorem mapD_apply {m : ℕ} (f : ComplexClifford m →ₐ[ℂ] ComplexClifford m)
    (T : CliffordDist m) (φ : 𝓓(euclideanOpens m, ℝ)) : mapD f T φ = f (T φ) := rfl

variable (n) in
/-- **The twisted Dirac operator** `∂_{X|} = Σₖ 𝒥[eₖ] ∂ₖ` on distributions. -/
def twistedDiracD : CliffordDist (n + n) →ₗ[ℂ] CliffordDist (n + n) :=
  ∑ k, lmulD (cliffordJD n (cliffordE k)) ∘ₗ coordDerivD k

/-- **`∂_{X|} 𝒥[T] = 𝒥[∂_X T]`**. -/
theorem twistedDiracD_mapD (T : CliffordDist (n + n)) :
    twistedDiracD n (mapD (cliffordJD n) T) = mapD (cliffordJD n) (diracD T) := by
  ext φ
  simp [twistedDiracD, diracD_apply, map_sum, map_mul]

/-- `f[δ] = δ` for any algebra map `f`. -/
theorem mapD_deltaD {m : ℕ} (f : ComplexClifford m →ₐ[ℂ] ComplexClifford m) :
    mapD f (deltaD m) = deltaD m := by
  ext φ; simp only [mapD_apply, deltaD_apply, map_smul, map_one]

variable (n) in
/-- **`E| = 𝒥[E]`**, the fundamental solution of `∂_{X|}`. -/
def twistedFundamentalSolutionD : CliffordDist (n + n) :=
  mapD (cliffordJD n) (fundamentalSolutionD _)

/-- **`∂_{X|} E| = δ`**. -/
theorem twistedDiracD_twistedFundamentalSolutionD (hn : 0 < n) :
    twistedDiracD n (twistedFundamentalSolutionD n) = deltaD _ := by
  rw [twistedFundamentalSolutionD, twistedDiracD_mapD, diracD_fundamentalSolutionD (by omega),
    mapD_deltaD]

/-! ## The Hermitean kernels and Dirac operators -/

variable (n) in
/-- **`𝓔 = −(E + iE|)`** as a distribution. -/
def hermKernelD : CliffordDist (n + n) :=
  -(fundamentalSolutionD _ + Complex.I • twistedFundamentalSolutionD n)

variable (n) in
/-- **`𝓔† = E − iE|`** as a distribution. -/
def hermKernelDaggerD : CliffordDist (n + n) :=
  fundamentalSolutionD _ - Complex.I • twistedFundamentalSolutionD n

variable (n) in
/-- **`∂_Z = −¼(∂_X − i∂_{X|})`** on distributions. -/
def hDiracZD : CliffordDist (n + n) →ₗ[ℂ] CliffordDist (n + n) :=
  (-(1 / 4 : ℂ)) • (diracD - Complex.I • twistedDiracD n)

variable (n) in
/-- **`∂_{Z†} = ¼(∂_X + i∂_{X|})`** on distributions. -/
def hDiracZDaggerD : CliffordDist (n + n) →ₗ[ℂ] CliffordDist (n + n) :=
  (1 / 4 : ℂ) • (diracD + Complex.I • twistedDiracD n)

/-- **`D_{(Z,Z†)} 𝓔 = δ`** [BDKDeS08, §4, p. 9]: for the circulant matrices
`D_{(Z,Z†)} = [[∂_Z, ∂_{Z†}], [∂_{Z†}, ∂_Z]]` and `𝓔 = [[𝓔, 𝓔†], [𝓔†, 𝓔]]`, the first row of the
product is `(δ, 0)`: `∂_Z 𝓔 + ∂_{Z†} 𝓔† = δ` and `∂_{Z†} 𝓔 + ∂_Z 𝓔† = 0`. -/
theorem hermDiracMatrix_hermKernelD (hn : 0 < n) :
    hDiracZD n (hermKernelD n) + hDiracZDaggerD n (hermKernelDaggerD n) = deltaD _ ∧
      hDiracZDaggerD n (hermKernelD n) + hDiracZD n (hermKernelDaggerD n) = 0 := by
  have h1 := diracD_fundamentalSolutionD (m := n + n) (by omega)
  have h2 := twistedDiracD_twistedFundamentalSolutionD hn
  set a := diracD (twistedFundamentalSolutionD n)
  set b := twistedDiracD n (fundamentalSolutionD (n + n))
  simp only [hDiracZD, hDiracZDaggerD, hermKernelD, hermKernelDaggerD, LinearMap.smul_apply,
    LinearMap.sub_apply, LinearMap.add_apply, map_neg, map_add, map_sub, map_smul, h1, h2]
  constructor <;> match_scalars <;> ring_nf <;> simp only [Complex.I_sq] <;> ring

/-- **`𝓔` is the regular distribution of `2Z/(a_{2n}|Z|^{2n})`**:
`⟨𝓔, φ⟩ = Σⱼ (∫ yⱼ φ(y)/(a_{2n}|y|^{2n}) dy) (eⱼ + i𝒥[eⱼ])`, `Σⱼ yⱼ(eⱼ + i𝒥[eⱼ]) = X + iX| = 2Z`. -/
theorem hermKernelD_apply (hn : 0 < n) (φ : 𝓓(euclideanOpens (n + n), ℝ)) :
    hermKernelD n φ = ∑ j, ((∫ y, (1 / sphereArea (n + n)) *
      (y j / euclideanNorm y ^ (n + n)) * φ y : ℝ) : ℂ) •
        (cliffordE j + Complex.I • cliffordJD n (cliffordE j)) := by
  have hE : fundamentalSolutionD (n + n) φ = ∑ j, -((∫ y, (1 / sphereArea (n + n)) *
      (y j / euclideanNorm y ^ (n + n)) * φ y : ℝ) : ℂ) • cliffordE j := by
    rw [fundamentalSolutionD_eq_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [rmulD_apply, fundamentalSolutionCompD_apply (by omega), smul_mul_assoc, one_mul]
    congr 1
    rw [← Complex.ofReal_neg, ← integral_neg]
    congr 2
    funext y
    ring
  rw [hermKernelD, LinearMap.neg_apply, LinearMap.add_apply, LinearMap.smul_apply,
    twistedFundamentalSolutionD, mapD_apply, hE, map_sum, Finset.smul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, smul_comm Complex.I, ← smul_add, neg_smul, neg_neg]

/-- **`𝓔†` is the regular distribution of `2Z†/(a_{2n}|Z|^{2n})`**:
`⟨𝓔†, φ⟩ = Σⱼ (∫ yⱼ φ(y)/(a_{2n}|y|^{2n}) dy) (−(eⱼ − i𝒥[eⱼ]))`,
`−Σⱼ yⱼ(eⱼ − i𝒥[eⱼ]) = −(X − iX|) = 2Z†`. -/
theorem hermKernelDaggerD_apply (hn : 0 < n) (φ : 𝓓(euclideanOpens (n + n), ℝ)) :
    hermKernelDaggerD n φ = ∑ j, ((∫ y, (1 / sphereArea (n + n)) *
      (y j / euclideanNorm y ^ (n + n)) * φ y : ℝ) : ℂ) •
        -(cliffordE j - Complex.I • cliffordJD n (cliffordE j)) := by
  have hE : fundamentalSolutionD (n + n) φ = ∑ j, -((∫ y, (1 / sphereArea (n + n)) *
      (y j / euclideanNorm y ^ (n + n)) * φ y : ℝ) : ℂ) • cliffordE j := by
    rw [fundamentalSolutionD_eq_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [rmulD_apply, fundamentalSolutionCompD_apply (by omega), smul_mul_assoc, one_mul]
    congr 1
    rw [← Complex.ofReal_neg, ← integral_neg]
    congr 2
    funext y
    ring
  rw [hermKernelDaggerD, LinearMap.sub_apply, LinearMap.smul_apply, twistedFundamentalSolutionD,
    mapD_apply, hE, map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, smul_comm Complex.I]
  module

/-- Close a scalar goal (from `match_scalars`) by `ring`, modulo `i² = −1`, after cast
normalization and field simplification. -/
macro (name := iClose) "i_close" : tactic =>
  `(tactic| first | ring1 | (ring_nf; simp only [Complex.I_sq]; ring1) | (push_cast; ring1) |
    (push_cast; field_simp; ring1) | (push_cast; field_simp; ring_nf; simp only [Complex.I_sq]; ring1))

/-! ## Lemma 4.1 -/



/-- `f[S] = S` for a scalar distribution `S`. -/
theorem mapD_scalarD {m : ℕ} (g : ComplexClifford m →ₐ[ℂ] ComplexClifford m)
    (f : 𝓓(euclideanOpens m, ℝ) →ₗ[ℝ] ℂ) : mapD g (scalarD f) = scalarD f := by
  ext φ; simp

/-- The components `Eⱼ` of `E` are scalar distributions. -/
theorem fundamentalSolutionCompD_scalar {m : ℕ} (j : Fin m) :
    ∃ f, fundamentalSolutionCompD m j = scalarD f := by
  refine ⟨-((1 / sphereArea m : ℝ) : ℂ) • (tFunctional m (-(m : ℂ))).comp
    (testCoordMul m j).toLinearMap, ?_⟩
  ext φ
  simp [fundamentalSolutionCompD, distT, smul_smul]

/-- `f[aT] = f[a] f[T]`. -/
theorem mapD_lmulD {m : ℕ} (g : ComplexClifford m →ₐ[ℂ] ComplexClifford m) (a : ComplexClifford m)
    (T : CliffordDist m) : mapD g (lmulD a T) = lmulD (g a) (mapD g T) := by
  ext φ; simp

/-- **`∂_X E| = Σₖⱼ eₖ 𝒥[eⱼ] ∂ₖEⱼ`**. -/
private theorem diracD_twistedFundamentalSolutionD_eq :
    diracD (twistedFundamentalSolutionD n) = ∑ k, ∑ j,
      lmulD (cliffordE k * cliffordJD n (cliffordE j)) (coordDerivD k (fundamentalSolutionCompD _ j)) := by
  rw [twistedFundamentalSolutionD, fundamentalSolutionD_eq_sum, map_sum, diracD_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨f, hf⟩ := fundamentalSolutionCompD_scalar (m := n + n) j
  rw [hf, ← lmulD_scalarD, mapD_lmulD, mapD_scalarD, ← lmulD_coordDerivD, lmulD_lmulD]

/-- **`∂_{X|} E = Σₖⱼ 𝒥[eₖ] eⱼ ∂ₖEⱼ`**. -/
private theorem twistedDiracD_fundamentalSolutionD_eq :
    twistedDiracD n (fundamentalSolutionD (n + n)) = ∑ k, ∑ j,
      lmulD (cliffordJD n (cliffordE k) * cliffordE j) (coordDerivD k (fundamentalSolutionCompD _ j)) := by
  rw [fundamentalSolutionD_eq_sum]
  simp only [twistedDiracD, LinearMap.sum_apply, LinearMap.comp_apply, map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨f, hf⟩ := fundamentalSolutionCompD_scalar (m := n + n) j
  rw [hf, ← lmulD_scalarD, ← lmulD_coordDerivD, lmulD_lmulD]

variable (n) in
/-- `𝔣ⱼ = ½(eⱼ − i e_{n+j})` in `ℂ_{2n}`. -/
def wittD (j : Fin n) : ℂℓ :=
  (1 / 2 : ℂ) • (cliffordE (Fin.castAdd n j) - Complex.I • cliffordE (Fin.natAdd n j))

variable (n) in
/-- `𝔣ⱼ† = −½(eⱼ + i e_{n+j})` in `ℂ_{2n}`. -/
def wittDaggerD (j : Fin n) : ℂℓ :=
  -((1 / 2 : ℂ) • (cliffordE (Fin.castAdd n j) + Complex.I • cliffordE (Fin.natAdd n j)))

variable (n) in
/-- **The spin-Euler operator** `β = Σⱼ 𝔣ⱼ†𝔣ⱼ` of [BDeSS08b], `= ½Σⱼ(1 + i eⱼe_{n+j})`. -/
def spinEulerD : ℂℓ := ∑ j, wittDaggerD n j * wittD n j

private theorem wittDaggerD_mul_wittD (j : Fin n) :
    wittDaggerD n j * wittD n j = (1 / 2 : ℂ) • (1 + Complex.I •
      (cliffordE (Fin.castAdd n j) * cliffordE (Fin.natAdd n j))) := by
  have h1 := cliffordE_mul_self (Fin.castAdd n j)
  have h2 := cliffordE_mul_self (Fin.natAdd n j)
  have h3 := cliffordE_mul_comm_of_ne (CliffordGens.castAdd_ne_natAdd j j).symm
  simp only [wittDaggerD, wittD, neg_mul, add_mul, mul_sub, smul_mul_assoc,
    mul_smul_comm, h1, h2, h3]
  match_scalars <;> ring_nf
  simp only [Complex.I_sq]; ring

/-- `2β − n = i Σⱼ eⱼe_{n+j}`. -/
private theorem two_spinEulerD_sub :
    (2 : ℂ) • spinEulerD n - (n : ℂ) • (1 : ℂℓ) =
      Complex.I • ∑ j, cliffordE (Fin.castAdd n j) * cliffordE (Fin.natAdd n j) := by
  rw [show (n : ℂ) • (1 : ℂℓ) = ∑ _j : Fin n, (1 : ℂℓ) by
    simp [Finset.sum_const, Nat.cast_smul_eq_nsmul]]
  simp only [spinEulerD, wittDaggerD_mul_wittD, Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  module

/-- `Σₖ eₖ𝒥[eₖ] = 2i(2β − n)`. -/
private theorem sum_cliffordE_mul_cliffordJD :
    ∑ k, cliffordE k * cliffordJD n (cliffordE k) =
      (2 * Complex.I) • ((2 : ℂ) • spinEulerD n - (n : ℂ) • (1 : ℂℓ)) := by
  rw [two_spinEulerD_sub, smul_smul, Fin.sum_univ_add, ← Finset.sum_add_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [cliffordJD_cliffordE_castAdd, cliffordJD_cliffordE_natAdd,
    cliffordE_mul_comm_of_ne (CliffordGens.castAdd_ne_natAdd j j).symm, mul_neg,
    show 2 * Complex.I * Complex.I = -2 by rw [mul_assoc, Complex.I_mul_I]; ring]
  module

/-- `Σₖ 𝒥[eₖ]eₖ = −2i(2β − n)`. -/
private theorem sum_cliffordJD_mul_cliffordE :
    ∑ k, cliffordJD n (cliffordE k) * cliffordE k =
      (-(2 * Complex.I)) • ((2 : ℂ) • spinEulerD n - (n : ℂ) • (1 : ℂℓ)) := by
  rw [two_spinEulerD_sub, smul_smul, Fin.sum_univ_add, ← Finset.sum_add_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [cliffordJD_cliffordE_castAdd, cliffordJD_cliffordE_natAdd,
    neg_mul, cliffordE_mul_comm_of_ne (CliffordGens.castAdd_ne_natAdd j j).symm,
    show -(2 * Complex.I) * Complex.I = 2 by rw [neg_mul, mul_assoc, Complex.I_mul_I]; ring]
  module

private theorem sum_lmulD {m : ℕ} {ι : Type*} (s : Finset ι) (a : ι → ComplexClifford m) (T : CliffordDist m) :
    ∑ k ∈ s, lmulD (a k) T = lmulD (∑ k ∈ s, a k) T := by
  ext φ; simp [Finset.sum_mul]

private theorem lmulD_smul_left {m : ℕ} (c : ℂ) (a : ComplexClifford m) (T : CliffordDist m) :
    lmulD (c • a) T = c • lmulD a T := by
  ext φ; simp

variable (n) in
/-- **`Fp XX|/|X|^{2n+2}`** `= Σₖⱼ eₖ𝒥[eⱼ] xₖxⱼ T_{−2n−2}`. -/
def fpXXJ : CliffordDist (n + n) :=
  ∑ k, ∑ j, lmulD (cliffordE k * cliffordJD n (cliffordE j))
    (coordMulD k (coordMulD j (distT (n + n) (-((n + n : ℕ) : ℂ) - 2))))

variable (n) in
/-- **`Fp X|X/|X|^{2n+2}`** `= Σₖⱼ 𝒥[eₖ]eⱼ xₖxⱼ T_{−2n−2}`. -/
def fpXJX : CliffordDist (n + n) :=
  ∑ k, ∑ j, lmulD (cliffordJD n (cliffordE k) * cliffordE j)
    (coordMulD k (coordMulD j (distT (n + n) (-((n + n : ℕ) : ℂ) - 2))))

/-- The common shape: `Σₖⱼ cₖⱼ ∂ₖEⱼ = −(Σₖ cₖₖ)((1/m)δ + (1/a)T_{−m}) + (m/a) Σₖⱼ cₖⱼ xₖxⱼT_{−m−2}`. -/
private theorem sum_lmulD_coordDerivD_fundamentalSolutionCompD {m : ℕ} (hm : 0 < m)
    (c : Fin m → Fin m → ComplexClifford m) :
    ∑ k, ∑ j, lmulD (c k j) (coordDerivD k (fundamentalSolutionCompD m j)) =
      lmulD (∑ k, c k k) (-((1 / m : ℝ) : ℂ) • deltaD m - ((1 / sphereArea m : ℝ) : ℂ) •
        distT m (-(m : ℂ))) + ((m / sphereArea m : ℝ) : ℂ) • ∑ k, ∑ j,
          lmulD (c k j) (coordMulD k (coordMulD j (distT m (-(m : ℂ) - 2)))) := by
  simp only [coordDerivD_fundamentalSolutionCompD hm, map_add, Finset.sum_add_distrib, map_smul,
    Finset.smul_sum]
  congr 1
  rw [← sum_lmulD]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_eq_single k (fun j _ hj => by simp [hj]) (by simp)]
  simp

/-- **[BDKDeSPS09, Lemma 4.1, (4.5)]**: `∂_X E| = −(i/n)(2β − n)δ + 2n (1/a_{2n}) Fp XX|/|X|^{2n+2}
− 2i(2β − n)(1/a_{2n}) Fp 1/|X|^{2n}`, `β = Σⱼ𝔣ⱼ†𝔣ⱼ`. -/
theorem diracD_twistedFundamentalSolutionD (hn : 0 < n) :
    diracD (twistedFundamentalSolutionD n) =
      (-(Complex.I / n)) • lmulD ((2 : ℂ) • spinEulerD n - (n : ℂ) • 1) (deltaD _) +
        (((n + n : ℕ) / sphereArea (n + n) : ℝ) : ℂ) • fpXXJ n -
        (2 * Complex.I / sphereArea (n + n)) •
          lmulD ((2 : ℂ) • spinEulerD n - (n : ℂ) • 1) (distT (n + n) (-((n + n : ℕ) : ℂ))) := by
  have ha : (sphereArea (n + n) : ℂ) ≠ 0 := by
    exact_mod_cast (sphereMeasure_real_univ_pos (by omega : 0 < n + n)).ne'
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [diracD_twistedFundamentalSolutionD_eq, sum_lmulD_coordDerivD_fundamentalSolutionCompD
    (by omega), sum_cliffordE_mul_cliffordJD, lmulD_smul_left, map_sub, map_smul, map_smul, fpXXJ]
  match_scalars <;> i_close

/-- **[BDKDeSPS09, Lemma 4.1, (4.6)]**: `∂_{X|} E = (i/n)(2β − n)δ + 2n (1/a_{2n}) Fp X|X/|X|^{2n+2}
+ 2i(2β − n)(1/a_{2n}) Fp 1/|X|^{2n}`. -/
theorem twistedDiracD_fundamentalSolutionD (hn : 0 < n) :
    twistedDiracD n (fundamentalSolutionD (n + n)) =
      (Complex.I / n) • lmulD ((2 : ℂ) • spinEulerD n - (n : ℂ) • 1) (deltaD _) +
        (((n + n : ℕ) / sphereArea (n + n) : ℝ) : ℂ) • fpXJX n +
        (2 * Complex.I / sphereArea (n + n)) •
          lmulD ((2 : ℂ) • spinEulerD n - (n : ℂ) • 1) (distT (n + n) (-((n + n : ℕ) : ℂ))) := by
  have ha : (sphereArea (n + n) : ℂ) ≠ 0 := by
    exact_mod_cast (sphereMeasure_real_univ_pos (by omega : 0 < n + n)).ne'
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [twistedDiracD_fundamentalSolutionD_eq, sum_lmulD_coordDerivD_fundamentalSolutionCompD
    (by omega), sum_cliffordJD_mul_cliffordE, lmulD_smul_left, map_sub, map_smul, map_smul, fpXJX]
  match_scalars <;> i_close


/-! ## Lemma 4.1 as printed -/

variable (n) in
/-- **The printed spin-Euler operator** `½Σⱼ(1 − i eⱼe_{n+j}) = Σⱼ 𝔣ⱼ𝔣ⱼ†` [BDKDeSPS09, p. 406]. -/
def spinEulerPrintedD : ℂℓ := ∑ j, wittD n j * wittDaggerD n j

private theorem wittD_mul_wittDaggerD (j : Fin n) :
    wittD n j * wittDaggerD n j = (1 / 2 : ℂ) • (1 - Complex.I •
      (cliffordE (Fin.castAdd n j) * cliffordE (Fin.natAdd n j))) := by
  have h1 := cliffordE_mul_self (Fin.castAdd n j)
  have h2 := cliffordE_mul_self (Fin.natAdd n j)
  have h3 := cliffordE_mul_comm_of_ne (CliffordGens.castAdd_ne_natAdd j j).symm
  simp only [wittDaggerD, wittD, mul_neg, sub_mul, mul_add, smul_mul_assoc,
    mul_smul_comm, h1, h2, h3]
  match_scalars <;> ring_nf
  simp only [Complex.I_sq]; ring

/-- `2β' − n = −(2β − n)` for the printed `β' = Σⱼ𝔣ⱼ𝔣ⱼ†`. -/
theorem two_spinEulerPrintedD_sub :
    (2 : ℂ) • spinEulerPrintedD n - (n : ℂ) • (1 : ℂℓ) =
      -((2 : ℂ) • spinEulerD n - (n : ℂ) • (1 : ℂℓ)) := by
  rw [two_spinEulerD_sub, show (n : ℂ) • (1 : ℂℓ) = ∑ _j : Fin n, (1 : ℂℓ) by
    simp [Finset.sum_const, Nat.cast_smul_eq_nsmul]]
  simp only [spinEulerPrintedD, wittD_mul_wittDaggerD, Finset.smul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  module

/-- `Σⱼ eⱼe_{n+j} ≠ 0` for `n ≥ 1`: its commutator with `e₁` is `−2e_{n+1}`. -/
private theorem sum_cliffordE_castAdd_mul_natAdd_ne_zero (hn : 0 < n) :
    ∑ j : Fin n, cliffordE (Fin.castAdd n j) * cliffordE (Fin.natAdd n j) ≠ (0 : ℂℓ) := by
  intro h
  set j₀ : Fin n := ⟨0, hn⟩
  have hc : ∀ j, j ≠ j₀ → cliffordE (Fin.castAdd n j₀) *
      (cliffordE (Fin.castAdd n j) * cliffordE (Fin.natAdd n j)) =
        cliffordE (Fin.castAdd n j) * cliffordE (Fin.natAdd n j) * cliffordE (Fin.castAdd n j₀) :=
    fun j hj => by
      have h1 : Fin.castAdd n j₀ ≠ Fin.castAdd n j := fun h' => hj (Fin.castAdd_inj.1 h').symm
      rw [← mul_assoc, cliffordE_mul_comm_of_ne h1, neg_mul, mul_assoc,
        cliffordE_mul_comm_of_ne (CliffordGens.castAdd_ne_natAdd j₀ j), mul_neg, neg_neg, mul_assoc]
  have hcomm : cliffordE (Fin.castAdd n j₀) * (∑ j : Fin n, cliffordE (Fin.castAdd n j) *
      cliffordE (Fin.natAdd n j)) - (∑ j : Fin n, cliffordE (Fin.castAdd n j) *
        cliffordE (Fin.natAdd n j)) * cliffordE (Fin.castAdd n j₀) =
          -(2 : ℂ) • cliffordE (Fin.natAdd n j₀) := by
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib,
      Finset.sum_eq_single j₀ (fun j _ hj => by rw [hc j hj, sub_self]) (by simp)]
    have ha := cliffordE_mul_self (m := n + n) (Fin.castAdd n j₀)
    have hab := cliffordE_mul_comm_of_ne (CliffordGens.castAdd_ne_natAdd j₀ j₀).symm
    set a := cliffordE (m := n + n) (Fin.castAdd n j₀)
    set b := cliffordE (m := n + n) (Fin.natAdd n j₀)
    have e1 : a * (a * b) = -b := by rw [← mul_assoc, ha, neg_one_mul]
    have e2 : a * b * a = b := by rw [mul_assoc, hab, mul_neg, ← mul_assoc, ha, neg_one_mul, neg_neg]
    rw [e1, e2]; module
  rw [h, mul_zero, zero_mul, sub_zero] at hcomm
  have h0 : cliffordE (Fin.natAdd n j₀) = (0 : ℂℓ) :=
    (smul_eq_zero.1 hcomm.symm).resolve_left (by norm_num)
  have := cliffordE_mul_self (m := n + n) (Fin.natAdd n j₀)
  rw [h0, mul_zero] at this
  exact zero_ne_one (neg_eq_zero.1 this.symm).symm

/-- **[BDKDeSPS09, Lemma 4.1, (4.5)] as printed fails**: with the printed
`β = ½Σⱼ(1 − i eⱼe_{n+j})` (`spinEulerPrintedD`), the right-hand side differs from `∂_X E|` by
`(2β − n)((2i/n)δ + (4i/a_{2n}) Fp 1/|X|^{2n}) ≠ 0`, tested on a function vanishing near `0`. -/
theorem diracD_twistedFundamentalSolutionD_ne_printed (hn : 0 < n) :
    diracD (twistedFundamentalSolutionD n) ≠
      (-(Complex.I / n)) • lmulD ((2 : ℂ) • spinEulerPrintedD n - (n : ℂ) • 1) (deltaD _) +
        (((n + n : ℕ) / sphereArea (n + n) : ℝ) : ℂ) • fpXXJ n -
        (2 * Complex.I / sphereArea (n + n)) •
          lmulD ((2 : ℂ) • spinEulerPrintedD n - (n : ℂ) • 1) (distT (n + n) (-((n + n : ℕ) : ℂ))) := by
  intro h
  rw [diracD_twistedFundamentalSolutionD hn, two_spinEulerPrintedD_sub, two_spinEulerD_sub] at h
  have h1 := congrArg (fun T : CliffordDist (n + n) => T (annulusTest (n + n))) h
  have h0 : annulusTest (n + n) 0 = 0 := by
    show annulusBump (euclideanNormSq (0 : EuclideanPoint (n + n))) = 0
    exact annulusBump_eq_zero (Or.inl (by norm_num [euclideanNormSq]))
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, lmulD_apply,
    deltaD_apply, h0, distT_apply, Complex.ofReal_zero, zero_smul, mul_zero, smul_zero,
    zero_add, lmulD_neg, LinearMap.neg_apply] at h1
  set c := radialFamilyT (n + n) (-((n + n : ℕ) : ℂ)) (annulusTest (n + n))
  have hc : c ≠ 0 := fun hc => by
    have := radialFamilyT_annulusTest_pos (m := n + n) (by omega)
    rw [show radialFamilyT (n + n) (-((n + n : ℕ) : ℂ)) (annulusTest (n + n)) = c from rfl, hc,
      Complex.zero_re] at this
    exact lt_irrefl _ this
  have ha : (sphereArea (n + n) : ℂ) ≠ 0 := by
    exact_mod_cast (sphereMeasure_real_univ_pos (by omega : 0 < n + n)).ne'
  set s := ∑ j : Fin n, cliffordE (Fin.castAdd n j) * cliffordE (Fin.natAdd n j)
  have h2 : ((4 * c / sphereArea (n + n) : ℂ)) • s = 0 := by
    simp only [mul_smul_comm, mul_one, smul_smul] at h1
    linear_combination (norm := skip) h1
    rw [sub_eq_zero]
    match_scalars <;> i_close
  exact sum_cliffordE_castAdd_mul_natAdd_ne_zero hn
    ((smul_eq_zero.1 h2).resolve_left (by simp [hc, ha]))
/-! ## Anticommutators -/

@[simp] theorem lmulD_zero {m : ℕ} (T : CliffordDist m) : lmulD (0 : ComplexClifford m) T = 0 := by
  ext φ; simp

private theorem lmulD_two {m : ℕ} (T : CliffordDist m) : lmulD (2 : ComplexClifford m) T = (2 : ℂ) • T := by
  ext φ; simp [two_mul, two_smul]

private theorem lmulD_sub {m : ℕ} (a b : ComplexClifford m) (T : CliffordDist m) :
    lmulD (a - b) T = lmulD a T - lmulD b T := by
  ext φ; simp [sub_mul]

/-- **A sum against a symmetric family**: if `cⱼₖ + cₖⱼ = δⱼₖ d` and `Aⱼₖ = Aₖⱼ`, then
`2 Σⱼₖ cⱼₖ Aⱼₖ = Σⱼ d Aⱼⱼ`. -/
private theorem two_smul_sum_lmulD_of_anticomm {m : ℕ} {c : Fin m → Fin m → ComplexClifford m}
    {d : ComplexClifford m} {A : Fin m → Fin m → CliffordDist m} (hA : ∀ j k, A j k = A k j)
    (hc : ∀ j k, c j k + c k j = if j = k then d else 0) :
    (2 : ℂ) • ∑ j, ∑ k, lmulD (c j k) (A j k) = ∑ j, lmulD d (A j j) := by
  classical
  have hS : ∑ j, ∑ k, lmulD (c j k) (A j k) = ∑ j, ∑ k, lmulD (c k j) (A j k) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by rw [hA]
  rw [two_smul]
  conv_lhs => arg 2; rw [hS]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_add_distrib]
  simp_rw [← lmulD_add, hc]
  rw [Finset.sum_eq_single j (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp

/-- `𝒥` maps `eⱼeₖ + eₖeⱼ = −2δⱼₖ` to itself. -/
private theorem cliffordJD_anticomm (j k : Fin (n + n)) :
    cliffordJD n (cliffordE j) * cliffordJD n (cliffordE k) +
        cliffordJD n (cliffordE k) * cliffordJD n (cliffordE j) =
      if j = k then (-2 : ℂℓ) else 0 := by
  rw [← map_mul, ← map_mul, ← map_add, cliffordE_anticomm]
  split_ifs
  · rw [map_neg, map_ofNat]
  · rw [map_zero]

/-- **`eⱼ𝒥[eₖ] + 𝒥[eⱼ]eₖ` is antisymmetric in `j, k`** (`J` is): the vectors `X`, `X|` anticommute. -/
private theorem twistAnticomm_antisymm (j k : Fin (n + n)) :
    (cliffordE j * cliffordJD n (cliffordE k) + cliffordJD n (cliffordE j) * cliffordE k) +
      (cliffordE k * cliffordJD n (cliffordE j) + cliffordJD n (cliffordE k) * cliffordE j) = 0 := by
  have key : ∀ a b : Fin (n + n), cliffordE a * cliffordJD n (cliffordE b) +
      cliffordJD n (cliffordE b) * cliffordE a +
        (cliffordE b * cliffordJD n (cliffordE a) + cliffordJD n (cliffordE a) * cliffordE b) = 0 :=
    fun a b => by
      refine Fin.addCases (fun p => ?_) (fun p => ?_) a <;>
        refine Fin.addCases (fun q => ?_) (fun q => ?_) b <;>
        simp only [cliffordJD_cliffordE_castAdd, cliffordJD_cliffordE_natAdd, mul_neg, neg_mul,
          ← neg_add, cliffordE_anticomm, Fin.castAdd_inj, Fin.natAdd_inj,
          CliffordGens.castAdd_ne_natAdd, (CliffordGens.castAdd_ne_natAdd _ _).symm, ite_false, neg_zero, add_zero]
      all_goals split_ifs <;> simp_all
  rw [← key j k]
  abel

private theorem sum_lmulD_twistAnticomm_eq_zero {A : Fin (n + n) → Fin (n + n) → CliffordDist (n + n)}
    (hA : ∀ j k, A j k = A k j) :
    ∑ j, ∑ k, lmulD (cliffordE j * cliffordJD n (cliffordE k) +
      cliffordJD n (cliffordE j) * cliffordE k) (A j k) = 0 := by
  have h := two_smul_sum_lmulD_of_anticomm (c := fun j k => cliffordE j * cliffordJD n (cliffordE k) +
    cliffordJD n (cliffordE j) * cliffordE k) (d := 0) hA fun j k => by
    rw [twistAnticomm_antisymm]; split_ifs <;> rfl
  simp only [lmulD_zero, Finset.sum_const_zero] at h
  exact (smul_eq_zero.1 h).resolve_left two_ne_zero

/-- **`XX| + X|X = 0`**: `Fp XX|/|X|^{2n+2} + Fp X|X/|X|^{2n+2} = 0`. -/
private theorem fpXXJ_add_fpXJX : fpXXJ n + fpXJX n = 0 := by
  rw [fpXXJ, fpXJX, ← Finset.sum_add_distrib]
  simp_rw [← Finset.sum_add_distrib, ← lmulD_add]
  exact sum_lmulD_twistAnticomm_eq_zero fun j k => coordMulD_comm j k _

/-! ## Lemma 4.2 -/

variable (n) in
/-- **`Fp Z†Z/|Z|^{2n+2}`** `= ½ Fp 1/|X|^{2n} − (i/4)(Fp XX|/|X|^{2n+2} − Fp X|X/|X|^{2n+2})`, by
`Z†Z = ½|X|² − (i/4)(XX| − X|X)` (`hermZDagger_mul_hermZ_of`). -/
def fpZdZ : CliffordDist (n + n) :=
  (1 / 2 : ℂ) • distT (n + n) (-((n + n : ℕ) : ℂ)) - (Complex.I / 4) • (fpXXJ n - fpXJX n)

variable (n) in
/-- **`Fp ZZ†/|Z|^{2n+2}`** `= ½ Fp 1/|X|^{2n} + (i/4)(Fp XX|/|X|^{2n+2} − Fp X|X/|X|^{2n+2})`, by
`ZZ† = ½|X|² + (i/4)(XX| − X|X)`. -/
def fpZZd : CliffordDist (n + n) :=
  (1 / 2 : ℂ) • distT (n + n) (-((n + n : ℕ) : ℂ)) + (Complex.I / 4) • (fpXXJ n - fpXJX n)

/-- **`Z†Z = ½|X|² − (i/4)(XX| − X|X)`** and **`ZZ† = ½|X|² + (i/4)(XX| − X|X)`** for
`Z = ½(X + iX|)`, `Z† = −½(X − iX|)`, `X² = X|² = −|X|²`, in any complex algebra. -/
theorem hermZDagger_mul_hermZ_of {R : Type*} [Ring R] [Algebra ℂ R] {x xj : R} {r : ℂ}
    (hx : x * x = -(r • 1)) (hxj : xj * xj = -(r • 1)) :
    (-(1 / 2 : ℂ) • (x - Complex.I • xj)) * ((1 / 2 : ℂ) • (x + Complex.I • xj)) =
        (1 / 2 * r : ℂ) • 1 - (Complex.I / 4) • (x * xj - xj * x) ∧
      ((1 / 2 : ℂ) • (x + Complex.I • xj)) * (-(1 / 2 : ℂ) • (x - Complex.I • xj)) =
        (1 / 2 * r : ℂ) • 1 + (Complex.I / 4) • (x * xj - xj * x) := by
  simp only [mul_add, mul_sub, add_mul, sub_mul, smul_mul_assoc,
    mul_smul_comm, hx, hxj, smul_smul]
  constructor <;> match_scalars <;> i_close

/-- The cross terms: `∂_X E| + ∂_{X|} E = 0`. -/
private theorem diracD_twisted_add_twistedDiracD (hn : 0 < n) :
    diracD (twistedFundamentalSolutionD n) + twistedDiracD n (fundamentalSolutionD (n + n)) = 0 := by
  rw [diracD_twistedFundamentalSolutionD hn, twistedDiracD_fundamentalSolutionD hn]
  have h := fpXXJ_add_fpXJX (n := n)
  rw [← neg_eq_of_add_eq_zero_left h]
  module

/-- **[BDKDeSPS09, Lemma 4.2], first line**: `∂_Z 𝓔 = (1/n)βδ + (2/a_{2n})β Fp 1/r^{2n}
− (2/a_{2n}) n Fp Z†Z/r^{2n+2}`. -/
theorem hDiracZD_hermKernelD (hn : 0 < n) :
    hDiracZD n (hermKernelD n) = (1 / n : ℂ) • lmulD (spinEulerD n) (deltaD _) +
      (2 / sphereArea (n + n) : ℂ) • lmulD (spinEulerD n) (distT (n + n) (-((n + n : ℕ) : ℂ))) -
        (2 / sphereArea (n + n) * n : ℂ) • fpZdZ n := by
  have ha : (sphereArea (n + n) : ℂ) ≠ 0 := by
    exact_mod_cast (sphereMeasure_real_univ_pos (by omega : 0 < n + n)).ne'
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have h1 := diracD_fundamentalSolutionD (m := n + n) (by omega)
  have h2 := twistedDiracD_twistedFundamentalSolutionD hn
  simp only [hDiracZD, hermKernelD, LinearMap.smul_apply, LinearMap.sub_apply, map_neg, map_add,
    map_smul, h1, h2, diracD_twistedFundamentalSolutionD hn,
    twistedDiracD_fundamentalSolutionD hn, fpZdZ, lmulD_sub, lmulD_smul_left, lmulD_one]
  push_cast
  match_scalars <;> i_close

/-- **[BDKDeSPS09, Lemma 4.2], second line**: `∂_{Z†} 𝓔 = 0`. -/
theorem hDiracZDaggerD_hermKernelD (hn : 0 < n) : hDiracZDaggerD n (hermKernelD n) = 0 := by
  have h1 := diracD_fundamentalSolutionD (m := n + n) (by omega)
  have h2 := twistedDiracD_twistedFundamentalSolutionD hn
  have h3 := diracD_twisted_add_twistedDiracD hn
  simp only [hDiracZDaggerD, hermKernelD, LinearMap.smul_apply, LinearMap.add_apply, map_neg,
    map_add, map_smul, h1, h2]
  rw [← neg_eq_of_add_eq_zero_left h3]
  match_scalars <;> i_close

/-- **[BDKDeSPS09, Lemma 4.2], third line**: `∂_Z 𝓔† = 0`. -/
theorem hDiracZD_hermKernelDaggerD (hn : 0 < n) : hDiracZD n (hermKernelDaggerD n) = 0 := by
  have h1 := diracD_fundamentalSolutionD (m := n + n) (by omega)
  have h2 := twistedDiracD_twistedFundamentalSolutionD hn
  have h3 := diracD_twisted_add_twistedDiracD hn
  simp only [hDiracZD, hermKernelDaggerD, LinearMap.smul_apply, LinearMap.sub_apply, map_sub,
    map_smul, h1, h2]
  rw [← neg_eq_of_add_eq_zero_left h3]
  match_scalars <;> i_close

/-- **[BDKDeSPS09, Lemma 4.2], fourth line**: `∂_{Z†} 𝓔† = (1/n)(n − β)δ
+ (2/a_{2n})(n − β) Fp 1/r^{2n} − (2/a_{2n}) n Fp ZZ†/r^{2n+2}`. -/
theorem hDiracZDaggerD_hermKernelDaggerD (hn : 0 < n) :
    hDiracZDaggerD n (hermKernelDaggerD n) =
      (1 / n : ℂ) • lmulD ((n : ℂ) • 1 - spinEulerD n) (deltaD _) +
        (2 / sphereArea (n + n) : ℂ) •
          lmulD ((n : ℂ) • 1 - spinEulerD n) (distT (n + n) (-((n + n : ℕ) : ℂ))) -
        (2 / sphereArea (n + n) * n : ℂ) • fpZZd n := by
  have ha : (sphereArea (n + n) : ℂ) ≠ 0 := by
    exact_mod_cast (sphereMeasure_real_univ_pos (by omega : 0 < n + n)).ne'
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have h1 := diracD_fundamentalSolutionD (m := n + n) (by omega)
  have h2 := twistedDiracD_twistedFundamentalSolutionD hn
  simp only [hDiracZDaggerD, hermKernelDaggerD, LinearMap.smul_apply, LinearMap.add_apply,
    map_sub, map_smul, h1, h2, diracD_twistedFundamentalSolutionD hn,
    twistedDiracD_fundamentalSolutionD hn, fpZZd, lmulD_sub, lmulD_smul_left, lmulD_one]
  push_cast
  match_scalars <;> i_close

/-! ## Theorem 4.1 and `4𝓓𝓓† = diag(Δ, Δ)` -/

/-- **[BDKDeSPS09, Theorem 4.1]**: `D_{(Z,Z†)} 𝓔 = δ` for the circulant matrices
`D_{(Z,Z†)} = [[∂_Z, ∂_{Z†}], [∂_{Z†}, ∂_Z]]`, `𝓔 = [[𝓔, 𝓔†], [𝓔†, 𝓔]]`, `δ = diag(δ, δ)`: the
entries `(1,1)`, `(2,2)` are `∂_Z 𝓔 + ∂_{Z†} 𝓔† = δ` and `(1,2)`, `(2,1)` are
`∂_Z 𝓔† + ∂_{Z†} 𝓔 = 0` (each sum read in either order). -/
theorem hermDiracMatrix_hermKernelD' (hn : 0 < n) :
    hDiracZD n (hermKernelD n) + hDiracZDaggerD n (hermKernelDaggerD n) = deltaD _ ∧
      hDiracZD n (hermKernelDaggerD n) + hDiracZDaggerD n (hermKernelD n) = 0 := by
  obtain ⟨h1, h2⟩ := hermDiracMatrix_hermKernelD hn
  exact ⟨h1, (add_comm _ _).trans h2⟩

/-- `∂_{X|}∂_{X|} = −Δ`. -/
theorem twistedDiracD_twistedDiracD (T : CliffordDist (n + n)) :
    twistedDiracD n (twistedDiracD n T) = -lapD T := by
  simp only [twistedDiracD, LinearMap.sum_apply, LinearMap.comp_apply, map_sum,
    ← lmulD_coordDerivD, lmulD_lmulD]
  have h := two_smul_sum_lmulD_of_anticomm
    (c := fun j k => cliffordJD n (cliffordE j) * cliffordJD n (cliffordE k)) (d := (-2 : ℂℓ))
    (A := fun j k => coordDerivD j (coordDerivD k T)) (fun j k => coordDerivD_comm j k T)
    (cliffordJD_anticomm (n := n))
  have h2 : ∑ j, ∑ k, lmulD (cliffordJD n (cliffordE j) * cliffordJD n (cliffordE k))
      (coordDerivD j (coordDerivD k T)) =
        (1 / 2 : ℂ) • ∑ j, lmulD (-2 : ℂℓ) (coordDerivD j (coordDerivD j T)) := by
    rw [← h, smul_smul]; norm_num
  rw [Finset.sum_comm, h2, lapD_apply]
  simp only [lmulD_neg, lmulD_two, Finset.sum_neg_distrib, ← Finset.smul_sum]
  module

/-- `∂_X∂_{X|} + ∂_{X|}∂_X = 0`. -/
private theorem diracD_twistedDiracD_add (T : CliffordDist (n + n)) :
    diracD (twistedDiracD n T) + twistedDiracD n (diracD T) = 0 := by
  simp only [twistedDiracD, diracD_apply, LinearMap.sum_apply, LinearMap.comp_apply, map_sum,
    ← lmulD_coordDerivD, lmulD_lmulD]
  rw [← Finset.sum_add_distrib]
  simp_rw [← Finset.sum_add_distrib, ← lmulD_add]
  rw [Finset.sum_comm]
  exact sum_lmulD_twistAnticomm_eq_zero fun j k => coordDerivD_comm j k T

/-- **[BDKDeSPS09, §4, p. 408]**: `4 D_{(Z,Z†)} (D_{(Z,Z†)})† = diag(Δ, Δ)` with
`(D_{(Z,Z†)})† = [[∂_{Z†}, ∂_Z], [∂_Z, ∂_{Z†}]]`: the diagonal entries are
`4(∂_Z∂_{Z†} + ∂_{Z†}∂_Z) = Δ` and the off-diagonal ones `4(∂_Z∂_Z + ∂_{Z†}∂_{Z†}) = 0`. -/
theorem four_hermDiracMatrix_mul_dagger (T : CliffordDist (n + n)) :
    (4 : ℂ) • (hDiracZD n (hDiracZDaggerD n T) + hDiracZDaggerD n (hDiracZD n T)) = lapD T ∧
      (4 : ℂ) • (hDiracZD n (hDiracZD n T) + hDiracZDaggerD n (hDiracZDaggerD n T)) = 0 := by
  have h1 := diracD_diracD T
  have h2 := twistedDiracD_twistedDiracD T
  have h3 := diracD_twistedDiracD_add T
  simp only [hDiracZD, hDiracZDaggerD, LinearMap.smul_apply, LinearMap.sub_apply,
    LinearMap.add_apply, map_sub, map_add, map_smul, h1, h2]
  rw [← neg_eq_of_add_eq_zero_left h3]
  constructor <;> match_scalars <;> i_close

end CliffordAnalysis
