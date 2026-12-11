/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hermitian.IntegralRepresentation
public import CliffordAnalysis.Distribution.HermitianFundamentalSolution
public import CliffordAnalysis.Hardy.SzegoDiagonals.Theorems.LowerBound
public import ClassicalAnalysis.Operator.DirichletOperatorCalculus
public import Mathlib.LinearAlgebra.Matrix.Circulant

/-!
# Dirichlet type problems: the Hermitean matrix operators

The concrete operators of R. Abreu Blaya, J. Bory Reyes, F. Brackx, H. De Schepper, T. Moreno
García and F. Sommen, *Dirichlet type problems in Hermitian Clifford analysis* [ABBDeSMS14],
§§2–3, whose operator algebra is `ClassicalAnalysis/Operator/DirichletOperatorCalculus.lean`.

* the circulant `(2 × 2)` matrices over a ring with an anti-involution (`circMul`, `circConj`):
  closed under sums and products, an associative algebra, `(A†)† = A`, `(Aa)† = a†A†`,
  `(A + B)† = A† + B†`, `(AB)† = B†A†`;
* on `ℂ_{2n}`-valued distributions: the matrix Dirac operator
  `𝒟 = [[∂_Z, ∂_{Z†}], [∂_{Z†}, ∂_Z]]` (`hermMatDiracD`) and its conjugate `𝒟†`
  (`hermMatDiracDaggerD`), `𝒟† = σ𝒟 = 𝒟σ` with the swap `σ`, `4𝒟𝒟† = 4𝒟†𝒟 = Δ`, `4𝒟² = σΔ`; the
  kernel of `𝒟` is a right module over the constant circulant matrices, and its elements are
  harmonic;
* the matrix Teodorescu transform `T_Ω[G] = −∫_Ω 𝓔(Z − V) G dW` (`hermMatTeod`,
  `hermMatTeod_eq_integral`): `𝒟 T_Ω G = (−1)^{n(n+1)/2}(2i)ⁿ G` in `Ω`, `O` outside
  `closure Ω` (`hermMatTeod_spec`, `hermMatTeod_spec_outer`);
* on `L²(∂Ω)`: the operators `P⁺ = tr C`, `P⁻ = −tr⁻ C` of the Plemelj–Sokhotski formulae
  (`matPPlus`, `matPMinus`, `matPPlus_boundaryValue`): `P⁺ + P⁻ = (−1)^{n(n+1)/2}(2i)ⁿ`,
  `P^± P^∓ = 0`, `(P^±)² = (−1)^{n(n+1)/2}(2i)ⁿ P^±`, `im P⁺` the matrix Hardy space; and
  `(−1)^{n(n+1)/2}(2i)ⁿ ≠ 1` (`hermConst_ne_one`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set ClassicalAnalysis

open scoped TensorProduct

namespace CliffordAnalysis

/-! ## Circulant matrices over a ring with an anti-involution -/

section Circulant

variable {R : Type*} [Ring R]

/-- The circulant matrix `[[a₁, a₂], [a₂, a₁]]` of a first row (mathlib's `Matrix.circulant`). -/
def circMatrix (a : R × R) : Matrix (Fin 2) (Fin 2) R := Matrix.circulant ![a.1, a.2]

omit [Ring R] in
private theorem circMatrix_eq (a : R × R) : circMatrix a = !![a.1, a.2; a.2, a.1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [circMatrix, Matrix.circulant_apply]

theorem circMatrix_add (a b : R × R) : circMatrix a + circMatrix b = circMatrix (a + b) := by
  simp only [circMatrix_eq]; ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- **[ABBDeSMS14, §2, p. 3]**: the product of circulant matrices is circulant, with first row
`circMul`. -/
theorem circMatrix_mul (a b : R × R) : circMatrix a * circMatrix b = circMatrix (circMul a b) := by
  simp only [circMatrix_eq]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [circMul, Matrix.mul_apply, Fin.sum_univ_two, add_comm]

theorem circMul_assoc (a b c : R × R) : circMul (circMul a b) c = circMul a (circMul b c) := by
  simp only [circMul, Prod.mk.injEq, add_mul, mul_add, mul_assoc]
  constructor <;> abel

/-- **The componentwise conjugate** `A† = [[a₁†, a₂†], [a₂†, a₁†]]`. -/
def circConj (σ : R → R) (a : R × R) : R × R := (σ a.1, σ a.2)

variable {σ : R → R}

omit [Ring R] in
theorem circConj_circConj (hσ : ∀ x, σ (σ x) = x) (a : R × R) : circConj σ (circConj σ a) = a := by
  simp [circConj, hσ]

theorem circConj_add (hadd : ∀ x y, σ (x + y) = σ x + σ y) (a b : R × R) :
    circConj σ (a + b) = circConj σ a + circConj σ b := by
  simp [circConj, hadd]

theorem circConj_mul_right (hmul : ∀ x y, σ (x * y) = σ y * σ x) (a : R × R) (r : R) :
    circConj σ (a.1 * r, a.2 * r) = (σ r * σ a.1, σ r * σ a.2) := by
  simp [circConj, hmul]

theorem circConj_circMul (hadd : ∀ x y, σ (x + y) = σ x + σ y)
    (hmul : ∀ x y, σ (x * y) = σ y * σ x) (a b : R × R) :
    circConj σ (circMul a b) = circMul (circConj σ b) (circConj σ a) := by
  ext <;> simp [circConj, circMul, hadd, hmul, add_comm]

end Circulant

/-! ## The matrix Dirac operator on distributions -/

section Distributions

variable (n : ℕ)

local notation "𝒟'" => CliffordDist (n + n)

/-- **The matrix Dirac operator** `𝒟_{(Z,Z†)} = [[∂_Z, ∂_{Z†}], [∂_{Z†}, ∂_Z]]` [ABBDeSMS14, (1)], on
first rows: `(T₁, T₂) ↦ (∂_Z T₁ + ∂_{Z†} T₂, ∂_{Z†} T₁ + ∂_Z T₂)`. -/
def hermMatDiracD : (𝒟' × 𝒟') →ₗ[ℂ] (𝒟' × 𝒟') :=
  LinearMap.prod (hDiracZD n ∘ₗ LinearMap.fst ℂ _ _ + hDiracZDaggerD n ∘ₗ LinearMap.snd ℂ _ _)
    (hDiracZDaggerD n ∘ₗ LinearMap.fst ℂ _ _ + hDiracZD n ∘ₗ LinearMap.snd ℂ _ _)

/-- **Its conjugate** `(𝒟_{(Z,Z†)})† = [[∂_{Z†}, ∂_Z], [∂_Z, ∂_{Z†}]]`. -/
def hermMatDiracDaggerD : (𝒟' × 𝒟') →ₗ[ℂ] (𝒟' × 𝒟') :=
  LinearMap.prod (hDiracZDaggerD n ∘ₗ LinearMap.fst ℂ _ _ + hDiracZD n ∘ₗ LinearMap.snd ℂ _ _)
    (hDiracZD n ∘ₗ LinearMap.fst ℂ _ _ + hDiracZDaggerD n ∘ₗ LinearMap.snd ℂ _ _)

/-- The swap `[[T₁, T₂], [T₂, T₁]] ↦ [[T₂, T₁], [T₁, T₂]]`. -/
def circSwapD : (𝒟' × 𝒟') →ₗ[ℂ] (𝒟' × 𝒟') :=
  LinearMap.prod (LinearMap.snd ℂ _ _) (LinearMap.fst ℂ _ _)

/-- **The Hermitean Laplacian** `Δ = diag(Δ₂ₙ, Δ₂ₙ)`. -/
def hermMatLapD : (𝒟' × 𝒟') →ₗ[ℂ] (𝒟' × 𝒟') := LinearMap.prodMap lapD lapD

variable {n}

@[simp] theorem hermMatDiracD_apply (T : 𝒟' × 𝒟') :
    hermMatDiracD n T = (hDiracZD n T.1 + hDiracZDaggerD n T.2, hDiracZDaggerD n T.1 + hDiracZD n T.2) :=
  rfl

@[simp] theorem hermMatDiracDaggerD_apply (T : 𝒟' × 𝒟') :
    hermMatDiracDaggerD n T =
      (hDiracZDaggerD n T.1 + hDiracZD n T.2, hDiracZD n T.1 + hDiracZDaggerD n T.2) := rfl

@[simp] theorem circSwapD_apply (T : 𝒟' × 𝒟') : circSwapD n T = (T.2, T.1) := rfl

@[simp] theorem hermMatLapD_apply (T : 𝒟' × 𝒟') : hermMatLapD n T = (lapD T.1, lapD T.2) := rfl

private theorem circSwapD_circSwapD (T : 𝒟' × 𝒟') : circSwapD n (circSwapD n T) = T := rfl

/-- `(𝒟)† = 𝒟σ = σ𝒟`: the conjugate is the operator on the swapped matrix. -/
theorem hermMatDiracDaggerD_eq (T : 𝒟' × 𝒟') :
    hermMatDiracDaggerD n T = hermMatDiracD n (circSwapD n T) ∧
      hermMatDiracDaggerD n T = circSwapD n (hermMatDiracD n T) := by
  constructor <;> ext <;> simp [add_comm]

theorem four_hDiracZD_hDiracZDaggerD (T : 𝒟') :
    (4 : ℂ) • (hDiracZD n (hDiracZDaggerD n T) + hDiracZDaggerD n (hDiracZD n T)) = lapD T :=
  (four_hermDiracMatrix_mul_dagger T).1

theorem hDiracZD_sq_add (T : 𝒟') :
    hDiracZD n (hDiracZD n T) + hDiracZDaggerD n (hDiracZDaggerD n T) = 0 := by
  have h := (four_hermDiracMatrix_mul_dagger T).2
  exact (smul_eq_zero.1 h).resolve_left (by norm_num)

/-- **[ABBDeSMS14, §2, p. 3]**: `4𝒟(𝒟)† = 4(𝒟)†𝒟 = Δ`. -/
theorem four_hermMatDiracD_dagger (T : 𝒟' × 𝒟') :
    (4 : ℂ) • hermMatDiracD n (hermMatDiracDaggerD n T) = hermMatLapD n T ∧
      (4 : ℂ) • hermMatDiracDaggerD n (hermMatDiracD n T) = hermMatLapD n T := by
  have h1 := four_hDiracZD_hDiracZDaggerD (n := n) T.1
  have h2 := four_hDiracZD_hDiracZDaggerD (n := n) T.2
  have k1 := hDiracZD_sq_add (n := n) T.1
  have k2 := hDiracZD_sq_add (n := n) T.2
  simp only [hermMatDiracD_apply, hermMatDiracDaggerD_apply, hermMatLapD_apply, map_add,
    Prod.smul_mk, Prod.mk.injEq]
  rw [← h1, ← h2]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;>
  first
  | linear_combination (norm := module) (4 : ℂ) • k1
  | linear_combination (norm := module) (4 : ℂ) • k2

/-- **`4𝒟² = σΔ`**: `𝒟²` is a quarter of the Laplacian on the swapped matrix. -/
theorem four_hermMatDiracD_sq (T : 𝒟' × 𝒟') :
    (4 : ℂ) • hermMatDiracD n (hermMatDiracD n T) = circSwapD n (hermMatLapD n T) := by
  have h := (four_hermMatDiracD_dagger (circSwapD n T)).1
  rw [(hermMatDiracDaggerD_eq _).1, circSwapD_circSwapD] at h
  rw [h]; rfl

/-- **[ABBDeSMS14, §2, p. 4]**: an H-monogenic matrix distribution is harmonic, `ΔG = O`. -/
theorem hermMatLapD_eq_zero {T : 𝒟' × 𝒟'} (h : hermMatDiracD n T = 0) : hermMatLapD n T = 0 := by
  rw [← (four_hermMatDiracD_dagger T).2, h, map_zero, smul_zero]

private theorem twistedDiracD_rmulD (a : ComplexClifford (n + n)) (T : 𝒟') :
    twistedDiracD n (rmulD a T) = rmulD a (twistedDiracD n T) := by
  simp only [twistedDiracD, LinearMap.sum_apply, LinearMap.comp_apply, map_sum,
    ← rmulD_coordDerivD, lmulD_rmulD]

private theorem hDiracZD_rmulD (a : ComplexClifford (n + n)) (T : 𝒟') :
    hDiracZD n (rmulD a T) = rmulD a (hDiracZD n T) := by
  simp only [hDiracZD, LinearMap.smul_apply, LinearMap.sub_apply, diracD_rmulD,
    twistedDiracD_rmulD, map_sub, map_smul]

private theorem hDiracZDaggerD_rmulD (a : ComplexClifford (n + n)) (T : 𝒟') :
    hDiracZDaggerD n (rmulD a T) = rmulD a (hDiracZDaggerD n T) := by
  simp only [hDiracZDaggerD, LinearMap.smul_apply, LinearMap.add_apply, diracD_rmulD,
    twistedDiracD_rmulD, map_add, map_smul]

/-- The matrix distribution `G A` for a constant circulant `A = [[a₁, a₂], [a₂, a₁]]`, on first
rows. -/
def circRmulD (a : ComplexClifford (n + n) × ComplexClifford (n + n)) (T : 𝒟' × 𝒟') : 𝒟' × 𝒟' :=
  (rmulD a.1 T.1 + rmulD a.2 T.2, rmulD a.2 T.1 + rmulD a.1 T.2)

/-- **[ABBDeSMS14, §2, p. 3]**: `𝒟(GA) = (𝒟G)A` for a constant circulant `A`, so the H-monogenic
matrix distributions are a right module over `CM²ˣ²`. -/
theorem hermMatDiracD_circRmulD (a : ComplexClifford (n + n) × ComplexClifford (n + n))
    (T : 𝒟' × 𝒟') : hermMatDiracD n (circRmulD a T) = circRmulD a (hermMatDiracD n T) := by
  simp only [circRmulD, hermMatDiracD_apply, map_add, hDiracZD_rmulD, hDiracZDaggerD_rmulD,
    Prod.mk.injEq]
  constructor <;> abel

/-- **[ABBDeSMS14, §2, p. 3]**: `𝒟_{(Z,Z†)} 𝓔 = δ`, `𝓔 = [[𝓔, 𝓔†], [𝓔†, 𝓔]]`, on first rows. -/
theorem hermMatDiracD_hermKernelD (hn : 0 < n) :
    hermMatDiracD n (hermKernelD n, hermKernelDaggerD n) = (deltaD _, 0) := by
  obtain ⟨h1, h2⟩ := hermDiracMatrix_hermKernelD' hn
  simp only [hermMatDiracD_apply, h1, Prod.mk.injEq, true_and]
  exact (add_comm _ _).trans h2

end Distributions

/-! ## The constant -/

theorem norm_hermConst (n : ℕ) : ‖hermConst n‖ = 2 ^ (n + 1) := by
  simp [hermConst, norm_pow, Complex.norm_I]

/-- `(−1)^{n(n+1)/2}(2i)ⁿ ≠ 1` (the paper's `n ≥ 1`, here `n + 1`). -/
theorem hermConst_ne_one (n : ℕ) : hermConst n ≠ 1 := by
  intro h
  have := norm_hermConst n
  rw [h, norm_one] at this
  have : (1 : ℝ) < 2 ^ (n + 1) := one_lt_pow₀ (by norm_num) (by omega)
  linarith

theorem hermConst_sq_ne_one (n : ℕ) : hermConst n ^ 2 ≠ 1 := by
  intro h
  have := congrArg norm h
  rw [norm_pow, norm_hermConst, norm_one, ← pow_mul] at this
  have : (1 : ℝ) < 2 ^ ((n + 1) * 2) := one_lt_pow₀ (by norm_num) (by omega)
  linarith

/-! ## The matrix Teodorescu transform -/

section Teodorescu

variable {n : ℕ}

local notation "ℛ" => EuclideanCliffordAlgebra (n + 1 + n + 1)
local notation "𝔸" => ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + 1 + n + 1)
local notation "𝔼" => EuclideanPoint (n + 1 + n + 1)
local notation "𝔈" => euclideanCliffordCoordinateEquiv (n + 1 + n + 1)

/-- **The matrix Teodorescu transform** `T_Ω[G₁₂] = −∫_Ω 𝓔(Z − V) G₁₂ dW(Z, Z†)`
[ABBDeSMS14, §3 (ii)], on first rows: with `𝒯^{(1)}[u] = −∫_Ω 𝓔 u dW`, `𝒯^{(2)}[u] = −∫_Ω 𝓔† u dW`
([BDeSLES09]), the first row of `−∫_Ω [[𝓔, 𝓔†], [𝓔†, 𝓔]] [[g₁, g₂], [g₂, g₁]] dW` is
`(𝒯^{(1)}g₁ + 𝒯^{(2)}g₂, 𝒯^{(2)}g₁ + 𝒯^{(1)}g₂)` (`hermMatTeod_eq_integral`). -/
def hermMatTeod (Ω : Set 𝔼) (g₁ g₂ : 𝔼 → 𝔸) : (𝔼 → 𝔸) × (𝔼 → 𝔸) :=
  (fun x => hermTeod₁ Ω g₁ x + hermTeod₂ Ω g₂ x, fun x => hermTeod₂ Ω g₁ x + hermTeod₁ Ω g₂ x)

theorem hDiracZ_add {F G : 𝔼 → 𝔸} {x : 𝔼} (hF : PartsDifferentiableAt F x)
    (hG : PartsDifferentiableAt G x) :
    hDiracZ (fun y => F y + G y) x = hDiracZ F x + hDiracZ G x := by
  have e : (fun y => F y + G y) = fun y => (1 : ℂ) • F y + (1 : ℂ) • G y := by simp
  rw [hDiracZ, hDiracZ, hDiracZ, e, cDirac_smul_add hF hG, cDiracJ_smul_add hF hG]
  module

theorem hDiracZDagger_add {F G : 𝔼 → 𝔸} {x : 𝔼} (hF : PartsDifferentiableAt F x)
    (hG : PartsDifferentiableAt G x) :
    hDiracZDagger (fun y => F y + G y) x = hDiracZDagger F x + hDiracZDagger G x := by
  have e : (fun y => F y + G y) = fun y => (1 : ℂ) • F y + (1 : ℂ) • G y := by simp
  rw [hDiracZDagger, hDiracZDagger, hDiracZDagger, e, cDirac_smul_add hF hG,
    cDiracJ_smul_add hF hG]
  module

private theorem partsDifferentiableAt_hermTeod {Ω : Set 𝔼} (hΩ : IsOpen Ω) {u : 𝔼 → 𝔸}
    (hu : PartsContDiffOn u Ω) (hui : PartsIntegrableOn u Ω) {x : 𝔼} (hx : x ∈ Ω) :
    PartsDifferentiableAt (hermTeod₁ Ω u) x ∧ PartsDifferentiableAt (hermTeod₂ Ω u) x := by
  have hd := (cTeod_spec hΩ hu hui).1.partsDifferentiableAt hΩ hx
  have hdJ := (cTeodJ_spec hΩ hu hui).1.partsDifferentiableAt hΩ hx
  rw [hermTeod₁_eq_smul_add, hermTeod₂_eq_smul_add]
  exact ⟨hd.smul_add hdJ _ _, hd.smul_add hdJ _ _⟩

/-- **[ABBDeSMS14, Theorem 3], `Y ∈ Ω`**: for `G₁₂` of class `C¹` on an open `Ω` and integrable
there, `𝒟_{(Z,Z†)} T_Ω G₁₂ = (−1)^{n(n+1)/2}(2i)ⁿ G₁₂` in `Ω`, on first rows. -/
theorem hermMatTeod_spec {Ω : Set 𝔼} (hΩ : IsOpen Ω) {g₁ g₂ : 𝔼 → 𝔸}
    (hg₁ : PartsContDiffOn g₁ Ω) (hg₂ : PartsContDiffOn g₂ Ω) (hi₁ : PartsIntegrableOn g₁ Ω)
    (hi₂ : PartsIntegrableOn g₂ Ω) {x : 𝔼} (hx : x ∈ Ω) :
    (hDiracZ (hermMatTeod Ω g₁ g₂).1 x + hDiracZDagger (hermMatTeod Ω g₁ g₂).2 x,
        hDiracZDagger (hermMatTeod Ω g₁ g₂).1 x + hDiracZ (hermMatTeod Ω g₁ g₂).2 x) =
      (hermConst n • g₁ x, hermConst n • g₂ x) := by
  obtain ⟨d₁₁, d₂₁⟩ := partsDifferentiableAt_hermTeod hΩ hg₁ hi₁ hx
  obtain ⟨d₁₂, d₂₂⟩ := partsDifferentiableAt_hermTeod hΩ hg₂ hi₂ hx
  obtain ⟨a₁, b₁⟩ := hermTeod_spec hΩ hg₁ hi₁ hx
  obtain ⟨a₂, b₂⟩ := hermTeod_spec hΩ hg₂ hi₂ hx
  simp only [hermMatTeod]
  rw [hDiracZ_add d₁₁ d₂₂, hDiracZDagger_add d₂₁ d₁₂, hDiracZDagger_add d₁₁ d₂₂,
    hDiracZ_add d₂₁ d₁₂, Prod.mk.injEq]
  constructor
  · rw [← add_zero (hermConst n • g₁ x), ← a₁, ← b₂]; abel
  · rw [← zero_add (hermConst n • g₂ x), ← b₁, ← a₂]; abel

/-- The Teodorescu integrals only see `𝟏_Ω u`. -/
private theorem cInt_restrict_indicator {Ω Ω' : Set 𝔼} (hΩ : MeasurableSet Ω) (hsub : Ω ⊆ Ω')
    (F : 𝔼 → 𝔸) : cInt (volume.restrict Ω') (Ω.indicator F) = cInt (volume.restrict Ω) F := by
  have h₁ : (fun a => 𝔈 (reF (Ω.indicator F) a)) = Ω.indicator (fun a => 𝔈 (reF F a)) := by
    funext a; by_cases ha : a ∈ Ω <;> simp [reF, ha]
  have h₂ : (fun a => 𝔈 (imF (Ω.indicator F) a)) = Ω.indicator (fun a => 𝔈 (imF F a)) := by
    funext a; by_cases ha : a ∈ Ω <;> simp [imF, ha]
  rw [cInt, cInt, h₁, h₂, setIntegral_indicator hΩ, setIntegral_indicator hΩ,
    inter_eq_right.2 hsub]

private theorem hermTeod_indicator {Ω Ω' : Set 𝔼} (hΩ : MeasurableSet Ω) (hsub : Ω ⊆ Ω') (u : 𝔼 → 𝔸) :
    hermTeod₁ Ω' (Ω.indicator u) = hermTeod₁ Ω u ∧ hermTeod₂ Ω' (Ω.indicator u) = hermTeod₂ Ω u := by
  have e₁ : ∀ x, cTeod Ω' (Ω.indicator u) x = cTeod Ω u x := fun x => by
    rw [cTeod, cTeod, ← cInt_restrict_indicator hΩ hsub]
    congr 2; funext y; by_cases hy : y ∈ Ω <;> simp [hy]
  have e₂ : ∀ x, cTeodJ Ω' (Ω.indicator u) x = cTeodJ Ω u x := fun x => by
    rw [cTeodJ, cTeodJ, ← cInt_restrict_indicator hΩ hsub]
    congr 2; funext y; by_cases hy : y ∈ Ω <;> simp [hy]
  constructor <;> funext x <;> simp only [hermTeod₁, hermTeod₂, e₁, e₂]

private theorem cliffordContDiffOn_indicator_union {Ω Ω₀ : Set 𝔼} (hΩ : IsOpen Ω) (hΩ₀ : IsOpen Ω₀)
    (hd : Disjoint Ω Ω₀) {f : 𝔼 → ℛ} (hf : CliffordContDiffOn 1 f Ω) :
    CliffordContDiffOn 1 (Ω.indicator f) (Ω ∪ Ω₀) := by
  have hc : cliffordCoordinates (Ω.indicator f) = Ω.indicator (cliffordCoordinates f) := by
    funext x; by_cases hx : x ∈ Ω <;> simp [cliffordCoordinates_apply, hx]
  rw [CliffordContDiffOn, hc]
  refine contDiffOn_of_locally_contDiffOn fun x hx => ?_
  rcases hx with hx | hx
  · refine ⟨Ω, hΩ, hx, ?_⟩
    rw [inter_eq_right.2 subset_union_left]
    exact hf.congr fun y hy => indicator_of_mem hy _
  · refine ⟨Ω₀, hΩ₀, hx, ?_⟩
    rw [inter_eq_right.2 subset_union_right]
    exact contDiffOn_const.congr fun y hy => indicator_of_notMem (hd.notMem_of_mem_right hy) _

private theorem partsContDiffOn_indicator_union {Ω Ω₀ : Set 𝔼} (hΩ : IsOpen Ω) (hΩ₀ : IsOpen Ω₀)
    (hd : Disjoint Ω Ω₀) {u : 𝔼 → 𝔸} (hu : PartsContDiffOn u Ω) :
    PartsContDiffOn (Ω.indicator u) (Ω ∪ Ω₀) := by
  have hre : reF (Ω.indicator u) = Ω.indicator (reF u) := by
    funext x; by_cases hx : x ∈ Ω <;> simp [reF, hx]
  have him : imF (Ω.indicator u) = Ω.indicator (imF u) := by
    funext x; by_cases hx : x ∈ Ω <;> simp [imF, hx]
  exact ⟨hre ▸ cliffordContDiffOn_indicator_union hΩ hΩ₀ hd hu.re,
    him ▸ cliffordContDiffOn_indicator_union hΩ hΩ₀ hd hu.im⟩

private theorem partsIntegrableOn_indicator {Ω Ω' : Set 𝔼} (hsub : Ω ⊆ Ω') {u : 𝔼 → 𝔸}
    (hu : PartsIntegrableOn u Ω) : PartsIntegrableOn (Ω.indicator u) Ω' := by
  have hre : Ω'.indicator (cliffordCoordinates (reF (Ω.indicator u))) =
      Ω.indicator (cliffordCoordinates (reF u)) := by
    funext x; by_cases hx : x ∈ Ω
    · simp [cliffordCoordinates_apply, reF, hx, hsub hx]
    · by_cases hx' : x ∈ Ω' <;> simp [cliffordCoordinates_apply, reF, hx, hx']
  have him : Ω'.indicator (cliffordCoordinates (imF (Ω.indicator u))) =
      Ω.indicator (cliffordCoordinates (imF u)) := by
    funext x; by_cases hx : x ∈ Ω
    · simp [cliffordCoordinates_apply, imF, hx, hsub hx]
    · by_cases hx' : x ∈ Ω' <;> simp [cliffordCoordinates_apply, imF, hx, hx']
  exact ⟨hre ▸ hu.1, him ▸ hu.2⟩

/-- **[ABBDeSMS14, Theorem 3], `Y ∈ Ω⁻`**: for `G₁₂` of class `C¹` on an open `Ω` and integrable
there, `𝒟_{(Z,Z†)} T_Ω G₁₂ = O` on every open `Ω₀` disjoint from `Ω` (e.g. `Ω⁻`). -/
theorem hermMatTeod_spec_outer {Ω Ω₀ : Set 𝔼} (hΩ : IsOpen Ω) (hΩ₀ : IsOpen Ω₀)
    (hd : Disjoint Ω Ω₀) {g₁ g₂ : 𝔼 → 𝔸} (hg₁ : PartsContDiffOn g₁ Ω)
    (hg₂ : PartsContDiffOn g₂ Ω) (hi₁ : PartsIntegrableOn g₁ Ω) (hi₂ : PartsIntegrableOn g₂ Ω)
    {x : 𝔼} (hx : x ∈ Ω₀) :
    (hDiracZ (hermMatTeod Ω g₁ g₂).1 x + hDiracZDagger (hermMatTeod Ω g₁ g₂).2 x,
        hDiracZDagger (hermMatTeod Ω g₁ g₂).1 x + hDiracZ (hermMatTeod Ω g₁ g₂).2 x) = 0 := by
  have hsub : Ω ⊆ Ω ∪ Ω₀ := subset_union_left
  have e : hermMatTeod Ω g₁ g₂ = hermMatTeod (Ω ∪ Ω₀) (Ω.indicator g₁) (Ω.indicator g₂) := by
    obtain ⟨a₁, b₁⟩ := hermTeod_indicator hΩ.measurableSet hsub g₁
    obtain ⟨a₂, b₂⟩ := hermTeod_indicator hΩ.measurableSet hsub g₂
    simp only [hermMatTeod, a₁, b₁, a₂, b₂]
  rw [e, hermMatTeod_spec (hΩ.union hΩ₀) (partsContDiffOn_indicator_union hΩ hΩ₀ hd hg₁)
    (partsContDiffOn_indicator_union hΩ hΩ₀ hd hg₂) (partsIntegrableOn_indicator hsub hi₁)
    (partsIntegrableOn_indicator hsub hi₂) (subset_union_right hx),
    indicator_of_notMem (hd.notMem_of_mem_right hx), indicator_of_notMem (hd.notMem_of_mem_right hx)]
  simp

end Teodorescu

section TeodorescuIntegral

variable {n : ℕ} {D : SmoothDomain (n + 1 + n + 1)} {U : Set (EuclideanPoint (n + 1 + n + 1))}

local notation "𝔸" => ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + 1 + n + 1)
local notation "𝔼" => EuclideanPoint (n + 1 + n + 1)

private theorem cInt_hermKernel_mul {Y : 𝔼} (hsub : closure (domainInner D) ⊆ U) {u : 𝔼 → 𝔸}
    (hu : CCont U u) :
    CInt (volume.restrict (domainInner D)) (fun x => hermKernel (x - Y) * u x) := by
  have h₁ := cInt_kernel_mul (Y := Y) hsub hu
  have h₂ := cInt_kernelJ_mul (Y := Y) hsub hu
  refine ((h₁.smul (-1)).add (h₂.smul (-Complex.I))).congr fun x => ?_
  rw [hermKernel, neg_mul_tmul, add_mul, smul_mul_assoc]; module

private theorem cInt_hermKernelDagger_mul {Y : 𝔼} (hsub : closure (domainInner D) ⊆ U) {u : 𝔼 → 𝔸}
    (hu : CCont U u) :
    CInt (volume.restrict (domainInner D)) (fun x => hermKernelDagger (x - Y) * u x) := by
  have h₁ := cInt_kernel_mul (Y := Y) hsub hu
  have h₂ := cInt_kernelJ_mul (Y := Y) hsub hu
  refine ((h₁.smul 1).add (h₂.smul (-Complex.I))).congr fun x => ?_
  rw [hermKernelDagger, sub_mul, smul_mul_assoc]; module

/-- **[ABBDeSMS14, §3 (ii)]**: `T_Ω[G₁₂](Y) = −∫_Ω 𝓔(Z − V) G₁₂ dW(Z, Z†)`, the product of the
circulant kernel `[[𝓔, 𝓔†], [𝓔†, 𝓔]]` and `G₁₂` on first rows, for `G₁₂` continuous near
`closure Ω⁺`. -/
theorem hermMatTeod_eq_integral (hsub : closure (domainInner D) ⊆ U) {g₁ g₂ : 𝔼 → 𝔸}
    (hg₁ : CCont U g₁) (hg₂ : CCont U g₂) (Y : 𝔼) :
    (hermMatTeod (domainInner D) g₁ g₂).1 Y =
        -hVolW D (fun x => (circMul (hermKernel (x - Y), hermKernelDagger (x - Y))
          (g₁ x, g₂ x)).1) ∧
      (hermMatTeod (domainInner D) g₁ g₂).2 Y =
        -hVolW D (fun x => (circMul (hermKernel (x - Y), hermKernelDagger (x - Y))
          (g₁ x, g₂ x)).2) := by
  simp only [hermMatTeod, circMul]
  rw [hVolW_add (cInt_hermKernel_mul hsub hg₁) (cInt_hermKernelDagger_mul hsub hg₂),
    hVolW_add (cInt_hermKernel_mul hsub hg₂) (cInt_hermKernelDagger_mul hsub hg₁),
    hermTeod₁_eq_integral hsub hg₁, hermTeod₂_eq_integral hsub hg₂,
    hermTeod₁_eq_integral hsub hg₂, hermTeod₂_eq_integral hsub hg₁]
  constructor <;> abel

end TeodorescuIntegral

/-! ## The projections `P^±` on `L²(∂Γ)` -/

section Boundary

variable {n : ℕ}

local notation "𝔸" => ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + 1 + n + 1)

variable {D : SmoothDomain (n + 1 + n + 1)}

private theorem hsmul_hsmul (c d : ℂ) (f : HermL2 D) : hsmul c (hsmul d f) = hsmul (c * d) f := by
  refine circL_ext (Prod.ext ?_ ?_) <;> simp [hsmul, pairOf, Complex.mul_re, Complex.mul_im] <;>
    module

private theorem hsmul_one (f : HermL2 D) : hsmul 1 f = f := by
  refine circL_ext (Prod.ext ?_ ?_) <;> simp [hsmul, pairOf]

private theorem hsmul_sub_left (c d : ℂ) (f : HermL2 D) : hsmul (c - d) f = hsmul c f - hsmul d f := by
  refine circL_ext (Prod.ext ?_ ?_) <;> simp [hsmul, pairOf] <;> module

private theorem msmul_add (c : ℂ) (F G : HermMatL2 D) : msmul c (F + G) = msmul c F + msmul c G := by
  refine circL_ext (Prod.ext ?_ ?_) <;> simp [msmul, hsmul_add]

private theorem msmul_sub (c : ℂ) (F G : HermMatL2 D) : msmul c (F - G) = msmul c F - msmul c G := by
  refine circL_ext (Prod.ext ?_ ?_) <;> simp [msmul, hsmul_sub]

private theorem msmul_rsmul (c : ℂ) (r : ℝ) (F : HermMatL2 D) : msmul c (r • F) = r • msmul c F := by
  refine circL_ext (Prod.ext ?_ ?_) <;> simp [msmul, hsmul_smul]

private theorem msmul_msmul (c d : ℂ) (F : HermMatL2 D) : msmul c (msmul d F) = msmul (c * d) F := by
  refine circL_ext (Prod.ext ?_ ?_) <;> simp [msmul, hsmul_hsmul]

private theorem msmul_one (F : HermMatL2 D) : msmul 1 F = F := by
  refine circL_ext (Prod.ext ?_ ?_) <;> simp [msmul, hsmul_one]

private theorem msmul_zero (c : ℂ) : msmul c (0 : HermMatL2 D) = 0 := by
  have := msmul_sub c (0 : HermMatL2 D) 0
  rwa [sub_self, sub_self] at this

private theorem msmul_sub_left (c d : ℂ) (F : HermMatL2 D) : msmul (c - d) F = msmul c F - msmul d F := by
  refine circL_ext (Prod.ext ?_ ?_) <;> simp [msmul, hsmul_sub_left]

private theorem eq_zero_of_msmul_eq_self {c : ℂ} (hc : c ≠ 1) {F : HermMatL2 D} (h : msmul c F = F) :
    F = 0 := by
  have h0 : msmul (c - 1) F = 0 := by rw [msmul_sub_left, h, msmul_one, sub_self]
  have := congrArg (msmul (c - 1)⁻¹) h0
  rwa [msmul_msmul, inv_mul_cancel₀ (sub_ne_zero.2 hc), msmul_one, msmul_zero] at this

variable (D) in
/-- **`P⁺_Γ = tr_Γ C_Γ = (−1)^{n(n+1)/2}(2i)ⁿ(½I + ½𝐇)`** [ABBDeSMS14, §3.1, p. 7], on
`L²(∂Γ)` (the boundary value of Theorem 4, `matPPlus_boundaryValue`). -/
def matPPlus (G : HermMatL2 D) : HermMatL2 D :=
  msmul (hermConst n) ((1 / 2 : ℝ) • (G + (matrixHilbertData D).H G))

variable (D) in
/-- **`P⁻_Γ = −tr⁻_Γ C_Γ = (−1)^{n(n+1)/2}(2i)ⁿ(½I − ½𝐇)`** [ABBDeSMS14, §3.1, p. 7]
(`matPMinus_boundaryValue`). -/
def matPMinus (G : HermMatL2 D) : HermMatL2 D :=
  msmul (hermConst n) ((1 / 2 : ℝ) • (G - (matrixHilbertData D).H G))

theorem matPPlus_boundaryValue (G : HermMatL2 D) :
    (pairOf (matPPlus D G)).1 =
        hsmul (hermConst n) ((1 / 2 : ℝ) • ((pairOf G).1 + (pairOf ((matrixHilbertData D).H G)).1)) ∧
      (pairOf (matPPlus D G)).2 =
        hsmul (hermConst n) ((1 / 2 : ℝ) • ((pairOf G).2 + (pairOf ((matrixHilbertData D).H G)).2)) :=
  ⟨rfl, rfl⟩

theorem matPMinus_boundaryValue (G : HermMatL2 D) :
    -(pairOf (matPMinus D G)).1 = hsmul (hermConst n) ((-(1 / 2) : ℝ) • (pairOf G).1 +
        (1 / 2 : ℝ) • (pairOf ((matrixHilbertData D).H G)).1) ∧
      -(pairOf (matPMinus D G)).2 = hsmul (hermConst n) ((-(1 / 2) : ℝ) • (pairOf G).2 +
        (1 / 2 : ℝ) • (pairOf ((matrixHilbertData D).H G)).2) := by
  constructor <;>
  · simp only [matPMinus, msmul, pairOf, WithLp.ofLp_toLp, WithLp.ofLp_smul, WithLp.ofLp_sub,
      Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, ← hsmul_neg]
    congr 1
    module

private theorem matrixHilbert_matPPlus (G : HermMatL2 D) :
    (matrixHilbertData D).H (matPPlus D G) = matPPlus D G := by
  rw [matPPlus, matrixHilbert_msmul, map_smul, map_add, (matrixHilbertData D).H_H]
  exact congrArg (fun F => msmul (hermConst n) ((1 / 2 : ℝ) • F)) (add_comm _ _)

private theorem matrixHilbert_matPMinus (G : HermMatL2 D) :
    (matrixHilbertData D).H (matPMinus D G) = -matPMinus D G := by
  rw [matPMinus, matrixHilbert_msmul, map_smul, map_sub, (matrixHilbertData D).H_H, ← neg_sub,
    smul_neg, ← neg_one_smul ℝ (_ • _), msmul_rsmul, neg_one_smul]

/-- **`P⁺ + P⁻ = (−1)^{n(n+1)/2}(2i)ⁿ I`**. -/
theorem matPPlus_add_matPMinus (G : HermMatL2 D) :
    matPPlus D G + matPMinus D G = msmul (hermConst n) G := by
  rw [matPPlus, matPMinus, ← msmul_add]
  congr 1
  module

private theorem matPPlus_of_H_eq_neg {F : HermMatL2 D} (h : (matrixHilbertData D).H F = -F) :
    matPPlus D F = 0 := by
  rw [matPPlus, h, add_neg_cancel, smul_zero, msmul_zero]

private theorem matPMinus_of_H_eq {F : HermMatL2 D} (h : (matrixHilbertData D).H F = F) :
    matPMinus D F = 0 := by
  rw [matPMinus, h, sub_self, smul_zero, msmul_zero]

/-- **`P⁺P⁻ = P⁻P⁺ = 0`**. -/
theorem matPPlus_matPMinus (G : HermMatL2 D) :
    matPPlus D (matPMinus D G) = 0 ∧ matPMinus D (matPPlus D G) = 0 :=
  ⟨matPPlus_of_H_eq_neg (matrixHilbert_matPMinus G), matPMinus_of_H_eq (matrixHilbert_matPPlus G)⟩

/-- **`(P⁺)² = (−1)^{n(n+1)/2}(2i)ⁿ P⁺`** and **`(P⁻)² = (−1)^{n(n+1)/2}(2i)ⁿ P⁻`**. -/
theorem matPPlus_matPPlus (G : HermMatL2 D) :
    matPPlus D (matPPlus D G) = msmul (hermConst n) (matPPlus D G) ∧
      matPMinus D (matPMinus D G) = msmul (hermConst n) (matPMinus D G) := by
  constructor
  · show msmul _ ((1 / 2 : ℝ) • (matPPlus D G + (matrixHilbertData D).H (matPPlus D G))) = _
    rw [matrixHilbert_matPPlus, ← two_smul ℝ, smul_smul]
    norm_num
  · show msmul _ ((1 / 2 : ℝ) • (matPMinus D G - (matrixHilbertData D).H (matPMinus D G))) = _
    rw [matrixHilbert_matPMinus, sub_neg_eq_add, ← two_smul ℝ, smul_smul]
    norm_num

/-- **`im P⁺` is the matrix Hardy space `H²(∂Γ)`**: `P⁺` maps into it, and on it `P⁺` is
multiplication by `(−1)^{n(n+1)/2}(2i)ⁿ`, an invertible map of `H²(∂Γ)`. -/
theorem matPPlus_mem_hardy (G : HermMatL2 D) :
    matPPlus D G ∈ (matrixHilbertData D).hardyPlus ∧
      (G ∈ (matrixHilbertData D).hardyPlus → matPPlus D G = msmul (hermConst n) G) := by
  refine ⟨((matrixHilbertData D).mem_hardyPlus_iff).2 (matrixHilbert_matPPlus G), fun hG => ?_⟩
  rw [matPPlus, ((matrixHilbertData D).mem_hardyPlus_iff).1 hG, ← two_smul ℝ, smul_smul]
  norm_num

/-- **`im P⁻` is `ker(𝐇 + I)`**, the boundary values of the matrix functions H-monogenic in
`Γ⁻` (`matrixHardyBoundary` for the outer domain). -/
theorem matPMinus_mem_hardyMinus (G : HermMatL2 D) :
    matPMinus D G ∈ (matrixHilbertData D).hardyMinus ∧
      (G ∈ (matrixHilbertData D).hardyMinus → matPMinus D G = msmul (hermConst n) G) := by
  refine ⟨((matrixHilbertData D).mem_hardyMinus_iff).2 (matrixHilbert_matPMinus G), fun hG => ?_⟩
  rw [matPMinus, ((matrixHilbertData D).mem_hardyMinus_iff).1 hG, sub_neg_eq_add, ← two_smul ℝ,
    smul_smul]
  norm_num

variable (D) in
/-- `L²(∂Γ)` of the circulant matrices is not `0`: the constant `1` has norm `σ(∂Γ)^{1/2} > 0`. -/
theorem exists_hermMatL2_ne_zero : ∃ G : HermMatL2 D, G ≠ 0 := by
  obtain ⟨x₀, hx₀⟩ := D.exists_neg
  have hx : euclideanSpaceEquiv _ x₀ ∈ domainInner D := by
    simpa [domainInner, SmoothDomain.inner] using hx₀
  have hpos := SzegoDiagonals.ExistingLowerBound.surface_area_pos D (by omega) hx
  rw [SzegoDiagonals.ExistingLowerBound.surface_area_eq_boundary, ← norm_boundaryL2_one_sq] at hpos
  have hb : (boundaryL2 D fun _ => (1 : EuclideanCliffordAlgebra (n + 1 + n + 1))) ≠ 0 := by
    intro h; rw [h, norm_zero] at hpos; norm_num at hpos
  refine ⟨WithLp.toLp 2 (WithLp.toLp 2 (boundaryL2 D fun _ => 1, 0), 0), fun h => hb ?_⟩
  have := congrArg (fun G : HermMatL2 D => (pairOf (pairOf G).1).1) h
  simpa [pairOf] using this

/-- **[ABBDeSMS14, §3.1, p. 7] as printed fails**: `P⁺_Γ + P⁻_Γ = I` does not hold on
`L²(∂Γ)`. -/
theorem matPPlus_add_matPMinus_printed : ¬ ∀ G : HermMatL2 D, matPPlus D G + matPMinus D G = G := by
  intro h
  obtain ⟨G, hG⟩ := exists_hermMatL2_ne_zero D
  have := h G
  rw [matPPlus_add_matPMinus] at this
  exact hG (eq_zero_of_msmul_eq_self (hermConst_ne_one n) this)

/-- **[ABBDeSMS14, §3.1, p. 7] as printed fails**: `[P⁺_Γ]² = P⁺_Γ` and `[P⁻_Γ]² = P⁻_Γ` do not
both hold on `L²(∂Γ)`. -/
theorem matPPlus_sq_printed :
    ¬ ∀ G : HermMatL2 D, matPPlus D (matPPlus D G) = matPPlus D G ∧
      matPMinus D (matPMinus D G) = matPMinus D G := by
  intro h
  obtain ⟨G, hG⟩ := exists_hermMatL2_ne_zero D
  obtain ⟨h₁, h₂⟩ := h G
  obtain ⟨k₁, k₂⟩ := matPPlus_matPPlus G
  have e₁ := eq_zero_of_msmul_eq_self (hermConst_ne_one n) (k₁.symm.trans h₁)
  have e₂ := eq_zero_of_msmul_eq_self (hermConst_ne_one n) (k₂.symm.trans h₂)
  have := matPPlus_add_matPMinus G
  rw [e₁, e₂, add_zero] at this
  have h0 := congrArg (msmul (hermConst n)⁻¹) this
  rw [msmul_msmul, inv_mul_cancel₀ hermConst_ne_zero, msmul_one, msmul_zero] at h0
  exact hG h0.symm

end Boundary

end CliffordAnalysis
