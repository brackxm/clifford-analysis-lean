/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.DiracWeyl.HermitianKernelFischer

/-!
# The `h`-monogenic projection operator

[BDeSES08b]: on `ℂ[z, zᶜ] ⊗ A` (`hPolyDW 𝔊`), `P^k_{a,b}` the polynomials of bidegree `(a, b)`
on which `β = ∑ⱼ 𝔣ⱼ†𝔣ⱼ` is `k` (`hPolySpin 𝔊 a b (n − k)`, the spinor degree `v = n − k` of
[BDS10]):

* **(6)** (`hMonProj`, `hMonProj_spec`, `hMonProj_unique`): the `h`-monogenic projection
  `π^{h-mon} = 1 + ∑_{j=1}^{a+b} (α₁₁ (Z)_j (∂_Z)_j + α₁₂ (Z)_j (∂_Z†)_j + α₂₁ (Z†)_j (∂_Z)_j +
  α₂₂ (Z†)_j (∂_Z†)_j)` with the printed coefficients (`hAlpha11`, …, `(Z)_j = Z Z† Z ⋯` is
  `altWord`) maps `P^k_{a,b}` into `M^k_{a,b}`, `P − π P ∈ Z P^{k+1}_{a−1,b} + Z† P^{k−1}_{a,b−1}`
  (`hzRangeSpin`), and is the only such `h`-monogenic (for `A` with a basis in which the generators
  are skew, by the Fischer form). The proof is the paper's "expressing the required
  `h`-monogenicity": `D` on the words (`ProjRel.D_altWord_Z_odd`, …) for any `Z`, `Z†`, `D`, `D†`,
  `A`, `B` with the relations `ProjRel`, the linear relations of the coefficients
  (`hProjCoeff_r`, …) and a telescoping sum (`ProjRel.D_projSum`); `D†` by the symmetry
  `Z ↔ Z†`, `D ↔ D†`, `A ↔ B` (`projSum_swap`, `hProjCoeff_swap`);
* **(1)** (`radialPiece`, `iSup_radialPiece`, `iSupIndep_radialPiece`):
  `P^k_{a,b} = ⨁ₗ |Z|^{2l} H^k_{a−l,b−l}`, from the bidegree decomposition (`iSup_hPolyRadial`)
  through the components of `P^{(v)}_{a,b}`;
* **(2)** (`harmCoeff`, `harmProj`, `harmProj_spec`): the harmonic projection
  `P + ∑_{l=1}^{min(a,b)} α_l |Z|^{2l} Δ^l P`, `α_l = (−1)^l/(4^l l! ∏_{i<l}(n + a + b − 2 − i))`,
  from the `𝔰𝔩(2)` of `(|z|², Δ)` (`IsSlTwoTriple.Y_sum`);
* **(3)** (`hTopC`, `hHarmSpin_eq_hTopC`, `hHarmSpin_unique_hTopC`): [BDS10, (8)] with the last
  operator `c₁ Z Z† − c₂ Z† Z`, `c₁ = a − 1 + k`, `c₂ = b − 1 + n − k`;
* **(4)** (`hHarmSpin_formulae`): the four `h`-monogenic pieces of `H`, with `1/(1 + c₁)`,
  `1/(1 + c₂)` and `1 − Z∂_Z/(1 + c₁) − Z†∂_Z†/(1 + c₂)` for the printed `1/c₁`, `1/c₂` and
  `1 − (1/c₁) Z Z† − (1/c₂) ∂_Z∂_Z†`, which fail (`not_hFormula_one_printed`,
  `not_hFormula_two_printed`, `not_hFormula_four_printed`, given a nonzero `M^{(1)}_{0,0}`,
  `M^{(2)}_{0,0}`, `n ≥ 3`);
* **(5)** (`fischerHPiece`, `iSup_fischerHPiece`, `iSupIndep_fischerHPiece`): the Hermitean
  Fischer decomposition `P^k_{a,b} = ⨁ₗ |Z|^{2l} (M + Z M + Z† M + (c₁ Z Z† − c₂ Z† Z) M)`.

Clifford-free. See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Finset

namespace ClassicalAnalysis

/-! ## Alternating words -/

section Word

variable {R : Type*} [Monoid R]

/-- **The alternating word** `X Y X ⋯` with `j` factors. -/
def altWord (X Y : R) : ℕ → R
  | 0 => 1
  | j + 1 => X * altWord Y X j

@[simp] theorem altWord_zero (X Y : R) : altWord X Y 0 = 1 := rfl

private theorem altWord_succ (X Y : R) (j : ℕ) : altWord X Y (j + 1) = X * altWord Y X j := rfl

theorem altWord_two_mul (X Y : R) (m : ℕ) : altWord X Y (2 * m) = (X * Y) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, altWord_succ, altWord_succ, ih, pow_succ',
      mul_assoc]

theorem altWord_two_mul_add_one (X Y : R) (m : ℕ) :
    altWord X Y (2 * m + 1) = (X * Y) ^ m * X := by
  induction m with
  | zero => simp [altWord_succ]
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = 2 * m + 1 + 1 + 1 by ring, altWord_succ, altWord_succ, ih,
      pow_succ', mul_assoc, mul_assoc]

end Word

section Abstract

variable {M : Type*} [AddCommGroup M] [Module ℂ M]

/-- An alternating word in `X`, `Y` shifts the eigenvalues of `A` by `p` per `X` and `q` per `Y`
when `[A, X] = p X`, `[A, Y] = q Y`. -/
theorem altWord_eigen {A : Module.End ℂ M} (j : ℕ) :
    ∀ (X Y : Module.End ℂ M) (p q : ℂ), A * X = X * A + p • X → A * Y = Y * A + q • Y →
      ∀ {x : M} {μ : ℂ}, A x = μ • x →
        A (altWord X Y j x) = (μ + p * ((j + 1) / 2 : ℕ) + q * (j / 2 : ℕ)) • altWord X Y j x := by
  induction j with
  | zero => intro X Y p q _ _ x μ hx; simpa using hx
  | succ j ih =>
    intro X Y p q hX hY x μ hx
    have e := ih Y X q p hY hX hx
    rw [altWord_succ, mul_apply_eq_comp, ← mul_apply_eq_comp, hX, LinearMap.add_apply,
      LinearMap.smul_apply, mul_apply_eq_comp, e, map_smul, ← add_smul]
    congr 1
    rw [show (j + 1 + 1) / 2 = j / 2 + 1 by omega]
    push_cast; ring

private theorem altWord_apply_succ (X Y : Module.End ℂ M) (j : ℕ) (x : M) :
    altWord X Y (j + 1) x = X (altWord Y X j x) := rfl

omit [Module ℂ M] in
/-- `x₀ + F 0 = 0`, `G m + F (m + 1) = 0` and `G (L − 1) = 0` telescope
`x₀ + ∑_{m < L} (F m + G m)` to `0`. -/
theorem add_sum_telescope (x₀ : M) (F G : ℕ → M) (L : ℕ) (h0 : x₀ + F 0 = 0)
    (hFG : ∀ m, m + 1 < L → G m + F (m + 1) = 0) (hL : ∀ m, m + 1 = L → G m = 0)
    (hz : L = 0 → x₀ = 0) : x₀ + ∑ m ∈ range L, (F m + G m) = 0 := by
  rcases L with _ | L
  · simp [hz rfl]
  rw [sum_add_distrib, sum_range_succ', sum_range_succ G, hL L rfl, add_zero]
  have e : ∑ m ∈ range L, F (m + 1) + ∑ m ∈ range L, G m = 0 := by
    rw [← sum_add_distrib]
    exact sum_eq_zero fun m hm => by rw [add_comm]; exact hFG m (by simp at hm; omega)
  calc x₀ + (∑ m ∈ range L, F (m + 1) + F 0 + ∑ m ∈ range L, G m)
      = (x₀ + F 0) + (∑ m ∈ range L, F (m + 1) + ∑ m ∈ range L, G m) := by abel
    _ = 0 := by rw [h0, e, add_zero]

/-- **The relations behind the `h`-monogenic projection**: `(Z, Z†, D, A)` and `(Z†, Z, D†, B)`
satisfy `KerRel` (`Z² = Z†² = 0`, `{D, Z} = A`, `{D, Z†} = 0`, `[A, Z†] = Z†`), `D² = D†² = 0`,
`[A, D] = 0`, `[A, D†] = −D†`, `[B, D†] = 0`, `[B, D] = −D`. -/
structure ProjRel (Z Zd D Dd A B : Module.End ℂ M) : Prop where
  ker : KerRel Z Zd D A
  kerDagger : KerRel Zd Z Dd B
  D_sq : D * D = 0
  Dd_sq : Dd * Dd = 0
  A_D : A * D = D * A
  A_Dd : A * Dd = Dd * A - Dd
  B_Dd : B * Dd = Dd * B
  B_D : B * D = D * B - D

variable {Z Zd D Dd A B : Module.End ℂ M}

theorem ProjRel.symm (h : ProjRel Z Zd D Dd A B) : ProjRel Zd Z Dd D B A :=
  ⟨h.kerDagger, h.ker, h.Dd_sq, h.D_sq, h.B_Dd, h.B_D, h.A_D, h.A_Dd⟩

theorem KerRel.A_Z {Z Zd D A : Module.End ℂ M} (h : KerRel Z Zd D A) : A * Z = Z * A := by
  rw [← h.anti_Z]
  have e1 : (D * Z + Z * D) * Z = D * (Z * Z) + Z * D * Z := by noncomm_ring
  have e2 : Z * (D * Z + Z * D) = Z * D * Z + (Z * Z) * D := by noncomm_ring
  rw [e1, e2, h.Z_sq, mul_zero, zero_mul, zero_add, add_zero]

section Rel

variable (h : ProjRel Z Zd D Dd A B)
include h

private theorem ProjRel.A_Z' : A * Z = Z * A + (0 : ℂ) • Z := by rw [zero_smul, add_zero, h.ker.A_Z]

private theorem ProjRel.A_Zd' : A * Zd = Zd * A + (1 : ℂ) • Zd := by rw [one_smul, h.ker.comm_A]

private theorem ProjRel.A_D' : A * D = D * A + (0 : ℂ) • D := by rw [zero_smul, add_zero, h.A_D]

private theorem ProjRel.A_Dd' : A * Dd = Dd * A + (-1 : ℂ) • Dd := by
  rw [neg_one_smul, h.A_Dd, sub_eq_add_neg]

private theorem ProjRel.D_Z_apply (y : M) : D (Z y) = A y - Z (D y) := by
  have := LinearMap.congr_fun h.ker.anti_Z y
  simp only [LinearMap.add_apply, mul_apply_eq_comp] at this
  rw [← this, add_sub_cancel_right]

private theorem ProjRel.D_Zd_apply (y : M) : D (Zd y) = -Zd (D y) := by
  have := LinearMap.congr_fun h.ker.anti_Zd y
  simp only [LinearMap.add_apply, mul_apply_eq_comp, LinearMap.zero_apply] at this
  exact eq_neg_of_add_eq_zero_left this

private theorem ProjRel.Z_Z_apply (y : M) : Z (Z y) = 0 := by
  simpa [mul_apply_eq_comp] using LinearMap.congr_fun h.ker.Z_sq y

private theorem ProjRel.Zd_Zd_apply (y : M) : Zd (Zd y) = 0 := by
  simpa [mul_apply_eq_comp] using LinearMap.congr_fun h.ker.Zd_sq y

private theorem ProjRel.D_D_apply (y : M) : D (D y) = 0 := by
  simpa [mul_apply_eq_comp] using LinearMap.congr_fun h.D_sq y

private theorem ProjRel.A_Zd_apply (y : M) : A (Zd y) = Zd (A y) + Zd y := by
  simpa [mul_apply_eq_comp] using LinearMap.congr_fun h.ker.comm_A y

private theorem ProjRel.A_D_apply (y : M) : A (D y) = D (A y) := by
  simpa [mul_apply_eq_comp] using LinearMap.congr_fun h.A_D y

/-- `D w'_{2m+1} y = −w'_{2m+1} D y`, `w' = Z† Z Z† ⋯`. -/
theorem ProjRel.D_altWord_Zd_odd (y : M) (m : ℕ) :
    D (altWord Zd Z (2 * m + 1) y) = -altWord Zd Z (2 * m + 1) (D y) := by
  induction m with
  | zero => simpa [altWord_apply_succ] using h.D_Zd_apply y
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = 2 * m + 1 + 1 + 1 by ring, altWord_apply_succ, altWord_apply_succ,
      altWord_apply_succ, altWord_apply_succ, h.D_Zd_apply, h.D_Z_apply, ← altWord_apply_succ Zd Z,
      ih]
    obtain ⟨w, hw⟩ : ∃ w, altWord Zd Z (2 * m + 1) y = Zd w :=
      ⟨altWord Z Zd (2 * m) y, altWord_apply_succ _ _ _ _⟩
    rw [hw, h.A_Zd_apply, map_sub, map_add, h.Zd_Zd_apply, h.Zd_Zd_apply, zero_add, zero_sub,
      neg_neg, map_neg, map_neg, altWord_apply_succ Z Zd (2 * m + 1)]

section Eigen

variable {x : M} {μ : ℂ} (hx : A x = μ • x)
include hx

private theorem ProjRel.A_altWord_Zd (j : ℕ) :
    A (altWord Zd Z j x) = (μ + ((j + 1) / 2 : ℕ)) • altWord Zd Z j x := by
  simpa using altWord_eigen j Zd Z 1 0 h.A_Zd' h.A_Z' hx

/-- `D w_{2m+3} x = (μ + m + 1) w'_{2m+2} x + μ w_{2m+2} x − w_{2m+3} D x` for `A x = μ x`,
`w = Z Z† Z ⋯`, `w' = Z† Z Z† ⋯`. -/
theorem ProjRel.D_altWord_Z_odd (m : ℕ) :
    D (altWord Z Zd (2 * m + 3) x) = (μ + (m + 1)) • altWord Zd Z (2 * m + 2) x +
      μ • altWord Z Zd (2 * m + 2) x - altWord Z Zd (2 * m + 3) (D x) := by
  induction m with
  | zero =>
    have e1 := h.A_altWord_Zd hx 2
    simp only [altWord_apply_succ, altWord_zero, one_apply_eq_self] at e1 ⊢
    rw [h.D_Z_apply, h.D_Zd_apply, h.D_Z_apply, hx, e1]
    rw [map_neg, map_sub, map_sub, map_smul, map_smul]
    norm_num
    module
  | succ m ih =>
    have e1 := h.A_altWord_Zd hx (2 * m + 4)
    rw [show 2 * (m + 1) + 3 = 2 * m + 3 + 1 + 1 by ring, altWord_apply_succ, altWord_apply_succ,
      h.D_Z_apply, h.D_Zd_apply, ← altWord_apply_succ Zd Z, show 2 * m + 3 + 1 = 2 * m + 4 by ring,
      e1, ih, show 2 * (m + 1) + 2 = 2 * m + 4 by ring, show 2 * m + 4 = 2 * m + 2 + 1 + 1 by ring]
    simp only [altWord_apply_succ, map_neg, map_sub, map_add, map_smul, h.Zd_Zd_apply, smul_zero,
      zero_add]
    rw [show (2 * m + 2 + 1 + 1 + 1) / 2 = m + 2 by omega]
    push_cast
    module

/-- `D w_{2m+2} x = (μ + m + 1) w'_{2m+1} x + w_{2m+2} D x` for `A x = μ x`. -/
theorem ProjRel.D_altWord_Z_even (m : ℕ) :
    D (altWord Z Zd (2 * m + 2) x) =
      (μ + (m + 1)) • altWord Zd Z (2 * m + 1) x + altWord Z Zd (2 * m + 2) (D x) := by
  induction m with
  | zero =>
    simp only [mul_zero, zero_add, altWord_apply_succ, altWord_zero, one_apply_eq_self]
    rw [h.D_Z_apply, h.D_Zd_apply, h.A_Zd_apply, hx]
    simp only [map_smul, map_neg]
    push_cast
    module
  | succ m ih =>
    have e1 := h.A_altWord_Zd hx (2 * m + 3)
    rw [show 2 * (m + 1) + 2 = 2 * m + 2 + 1 + 1 by ring, altWord_apply_succ, altWord_apply_succ,
      h.D_Z_apply, h.D_Zd_apply, ← altWord_apply_succ Zd Z, show 2 * m + 2 + 1 = 2 * m + 3 by ring,
      e1, ih, show 2 * (m + 1) + 1 = 2 * m + 3 by ring]
    simp only [altWord_apply_succ, map_neg, map_add, map_smul, h.Zd_Zd_apply, smul_zero,
      zero_add]
    rw [show (2 * m + 3 + 1) / 2 = m + 2 by omega]
    push_cast
    module

theorem ProjRel.D_altWord_Z_one : D (altWord Z Zd 1 x) = μ • x - Z (D x) := by
  simp only [altWord_apply_succ, altWord_zero, one_apply_eq_self]
  rw [h.D_Z_apply, hx]

/-- `D w'_{2m+2} x = −μ w'_{2m+1} x + w'_{2m+2} D x` for `A x = μ x`. -/
theorem ProjRel.D_altWord_Zd_even (m : ℕ) :
    D (altWord Zd Z (2 * m + 2) x) =
      (-μ) • altWord Zd Z (2 * m + 1) x + altWord Zd Z (2 * m + 2) (D x) := by
  rw [show 2 * m + 2 = 2 * m + 1 + 1 by ring, altWord_apply_succ, h.D_Zd_apply]
  rcases m with _ | m
  · rw [h.D_altWord_Z_one hx]
    simp only [mul_zero, zero_add, altWord_apply_succ, altWord_zero, one_apply_eq_self, map_sub,
      map_smul]
    module
  · rw [show 2 * (m + 1) + 1 = 2 * m + 3 by ring, h.D_altWord_Z_odd hx]
    rw [show 2 * m + 2 = 2 * m + 1 + 1 by ring, show 2 * m + 3 = 2 * m + 2 + 1 by ring]
    simp only [altWord_apply_succ, map_sub, map_add, map_smul, h.Zd_Zd_apply, smul_zero,
      zero_add]
    module

end Eigen

theorem ProjRel.A_altWord_D {x : M} {α : ℂ} (hx : A x = α • x) (j : ℕ) :
    A (altWord D Dd j x) = (α - (j / 2 : ℕ)) • altWord D Dd j x := by
  have := altWord_eigen j D Dd 0 (-1) h.A_D' h.A_Dd' hx
  rw [this]; congr 1; ring

theorem ProjRel.A_altWord_Dd {x : M} {α : ℂ} (hx : A x = α • x) (j : ℕ) :
    A (altWord Dd D j x) = (α - ((j + 1) / 2 : ℕ)) • altWord Dd D j x := by
  have := altWord_eigen j Dd D (-1) 0 h.A_Dd' h.A_D' hx
  rw [this]; congr 1; ring

private theorem ProjRel.D_altWord_D (j : ℕ) (x : M) : D (altWord D Dd (j + 1) x) = 0 := by
  rw [altWord_apply_succ, h.D_D_apply]

end Rel

/-! ## The operator `π` -/

/-- **The coefficients of `π`** at `ℓ = m + 1`: of `w_{2ℓ−1} d_{2ℓ−1}`, `w'_{2ℓ−1} e_{2ℓ−1}`,
`w_{2ℓ} d_{2ℓ}`, `w_{2ℓ} e_{2ℓ}`, `w'_{2ℓ} d_{2ℓ}`, `w'_{2ℓ} e_{2ℓ}`, where `w = Z Z† ⋯`,
`w' = Z† Z ⋯`, `d = D D† ⋯`, `e = D† D ⋯`. -/
structure ProjCoeff where
  /-- of `w_{2ℓ−1} d_{2ℓ−1}` -/
  o11 : ℕ → ℂ
  /-- of `w'_{2ℓ−1} e_{2ℓ−1}` -/
  o22 : ℕ → ℂ
  /-- of `w_{2ℓ} d_{2ℓ}` -/
  e11 : ℕ → ℂ
  /-- of `w_{2ℓ} e_{2ℓ}` -/
  e12 : ℕ → ℂ
  /-- of `w'_{2ℓ} d_{2ℓ}` -/
  e21 : ℕ → ℂ
  /-- of `w'_{2ℓ} e_{2ℓ}` -/
  e22 : ℕ → ℂ

/-- The coefficients with the roles of `Z`, `D` and `Z†`, `D†` exchanged. -/
def ProjCoeff.swap (c : ProjCoeff) : ProjCoeff := ⟨c.o22, c.o11, c.e22, c.e21, c.e12, c.e11⟩

/-- The six terms of `π` at `ℓ = m + 1`. -/
def projTerm (Z Zd D Dd : Module.End ℂ M) (c : ProjCoeff) (m : ℕ) (x : M) : M :=
  c.o11 m • altWord Z Zd (2 * m + 1) (altWord D Dd (2 * m + 1) x) +
    c.o22 m • altWord Zd Z (2 * m + 1) (altWord Dd D (2 * m + 1) x) +
    c.e11 m • altWord Z Zd (2 * m + 2) (altWord D Dd (2 * m + 2) x) +
    c.e12 m • altWord Z Zd (2 * m + 2) (altWord Dd D (2 * m + 2) x) +
    c.e21 m • altWord Zd Z (2 * m + 2) (altWord D Dd (2 * m + 2) x) +
    c.e22 m • altWord Zd Z (2 * m + 2) (altWord Dd D (2 * m + 2) x)

/-- **`π x = x + ∑_{ℓ=1}^{L} (…)`**, the words of length `2ℓ − 1` and `2ℓ`. -/
def projSum (Z Zd D Dd : Module.End ℂ M) (c : ProjCoeff) (L : ℕ) (x : M) : M :=
  x + ∑ m ∈ range L, projTerm Z Zd D Dd c m x

theorem projTerm_swap (c : ProjCoeff) (m : ℕ) (x : M) :
    projTerm Zd Z Dd D c.swap m x = projTerm Z Zd D Dd c m x := by
  simp only [projTerm, ProjCoeff.swap]; abel

theorem projSum_swap (c : ProjCoeff) (L : ℕ) (x : M) :
    projSum Zd Z Dd D c.swap L x = projSum Z Zd D Dd c L x := by
  simp only [projSum, projTerm_swap]

section Kill

variable (h : ProjRel Z Zd D Dd A B)
include h

/-- **`D π x = 0`**: for `A x = α x`, when the coefficients satisfy the linear relations
obtained from `D` acting on the words, up to vectors that vanish. -/
theorem ProjRel.D_projSum {x : M} {α : ℂ} (hx : A x = α • x) (c : ProjCoeff) (L : ℕ)
    (h0 : (1 + α * c.o11 0) • D x = 0)
    (hr : ∀ m < L, (-c.o22 m + α * c.e11 m - (α - (m + 1)) * c.e21 m) •
      altWord Zd Z (2 * m + 1) (altWord D Dd (2 * m + 2) x) = 0)
    (hs : ∀ m < L, (α * c.e12 m - (α - (m + 1)) * c.e22 m) •
      altWord Zd Z (2 * m + 1) (altWord Dd D (2 * m + 2) x) = 0)
    (hp : ∀ m, m + 1 < L → ((α - (m + 1)) * c.o11 (m + 1) + c.e12 m) •
      altWord Z Zd (2 * m + 2) (altWord D Dd (2 * m + 3) x) = 0)
    (hq : ∀ m, m + 1 < L → (α * c.o11 (m + 1) + c.e22 m) •
      altWord Zd Z (2 * m + 2) (altWord D Dd (2 * m + 3) x) = 0)
    (htop : altWord D Dd (2 * L + 1) x = 0) :
    D (projSum Z Zd D Dd c L x) = 0 := by
  set F : ℕ → M := fun m => c.o11 m • D (altWord Z Zd (2 * m + 1) (altWord D Dd (2 * m + 1) x))
  set G : ℕ → M := fun m => c.e12 m • altWord Z Zd (2 * m + 2) (altWord D Dd (2 * m + 3) x) +
    c.e22 m • altWord Zd Z (2 * m + 2) (altWord D Dd (2 * m + 3) x)
  have hD1 : altWord D Dd 1 x = D x := rfl
  have hterm : ∀ m < L, D (projTerm Z Zd D Dd c m x) = F m + G m := by
    intro m hm
    have e2 := h.D_altWord_Zd_odd (altWord Dd D (2 * m + 1) x) m
    have e3 := h.D_altWord_Z_even (h.A_altWord_D hx (2 * m + 2)) m
    have e4 := h.D_altWord_Z_even (h.A_altWord_Dd hx (2 * m + 2)) m
    have e5 := h.D_altWord_Zd_even (h.A_altWord_D hx (2 * m + 2)) m
    have e6 := h.D_altWord_Zd_even (h.A_altWord_Dd hx (2 * m + 2)) m
    have z3 := h.D_altWord_D (2 * m + 1) x
    rw [show (2 * m + 2) / 2 = m + 1 by omega] at e3 e5
    rw [show (2 * m + 2 + 1) / 2 = m + 1 by omega] at e4 e6
    rw [show 2 * m + 1 + 1 = 2 * m + 2 by ring] at z3
    rw [z3, map_zero, add_zero] at e3 e5
    have hDe : D (altWord Dd D (2 * m + 2) x) = altWord D Dd (2 * m + 3) x := rfl
    have hDe' : D (altWord Dd D (2 * m + 1) x) = altWord D Dd (2 * m + 2) x := rfl
    rw [hDe] at e4 e6
    rw [hDe'] at e2
    simp only [projTerm, map_add, map_smul, e2, e3, e4, e5, e6, F, G]
    push_cast at *
    linear_combination (norm := module) (hr m hm) + (hs m hm)
  have hF0 : D x + F 0 = 0 := by
    simp only [F, mul_zero, zero_add]
    rw [h.D_altWord_Z_one (h.A_altWord_D hx 1), show (1 / 2 : ℕ) = 0 by rfl, h.D_altWord_D 0,
      map_zero, sub_zero, hD1]
    rw [← h0]; push_cast; module
  have hFG : ∀ m, m + 1 < L → G m + F (m + 1) = 0 := by
    intro m hm
    have e := h.D_altWord_Z_odd (h.A_altWord_D hx (2 * m + 3)) m
    rw [show (2 * m + 3) / 2 = m + 1 by omega, show 2 * m + 3 = (2 * m + 2) + 1 by ring,
      h.D_altWord_D, map_zero, sub_zero] at e
    simp only [F, G, show 2 * (m + 1) + 1 = 2 * m + 2 + 1 by ring, e]
    linear_combination (norm := module) (hp m hm) + (hq m hm)
  have hL : ∀ m, m + 1 = L → G m = 0 := by
    intro m hm
    simp only [G, show 2 * m + 3 = 2 * L + 1 by omega, htop, map_zero, smul_zero, add_zero]
  have hz : L = 0 → D x = 0 := by
    intro hL0; subst hL0; rw [← hD1]; simpa using htop
  rw [projSum, map_add, map_sum, sum_congr rfl fun m hm => hterm m (mem_range.1 hm)]
  exact add_sum_telescope _ F G L hF0 hFG hL hz

end Kill

end Abstract

/-! ## The coefficients `α_{ij}` -/

/-- **The coefficients of (6)** at `ℓ = m + 1`, for `A = α`, `B = β`, `N = n + a + b`:
`α₁₁^{(2ℓ−1)} = (−1)^ℓ/(ℓ − 1)! · 1/α · (N − ℓ)!/(N − 1)!`, `α₂₂^{(2ℓ−1)}` with `β`,
`α₁₁^{(2ℓ)} = α₂₂^{(2ℓ)} = (−1)^ℓ/ℓ! · (N − ℓ − 1)!/(N − 1)!`,
`α₁₂^{(2ℓ)} = (−1)^ℓ/ℓ! · (α − ℓ)/α · (N − ℓ − 1)!/(N − 1)!` and `α₂₁^{(2ℓ)}` with `β`. -/
def hProjCoeff (α β : ℂ) (N : ℕ) : ProjCoeff where
  o11 m := (-1 : ℂ) ^ (m + 1) / (m.factorial : ℂ) * (1 / α) *
    ((N - (m + 1)).factorial / (N - 1).factorial : ℂ)
  o22 m := (-1 : ℂ) ^ (m + 1) / (m.factorial : ℂ) * (1 / β) *
    ((N - (m + 1)).factorial / (N - 1).factorial : ℂ)
  e11 m := (-1 : ℂ) ^ (m + 1) / ((m + 1).factorial : ℂ) *
    ((N - (m + 1) - 1).factorial / (N - 1).factorial : ℂ)
  e12 m := (-1 : ℂ) ^ (m + 1) / ((m + 1).factorial : ℂ) * ((α - (m + 1 : ℕ)) / α) *
    ((N - (m + 1) - 1).factorial / (N - 1).factorial : ℂ)
  e21 m := (-1 : ℂ) ^ (m + 1) / ((m + 1).factorial : ℂ) * ((β - (m + 1 : ℕ)) / β) *
    ((N - (m + 1) - 1).factorial / (N - 1).factorial : ℂ)
  e22 m := (-1 : ℂ) ^ (m + 1) / ((m + 1).factorial : ℂ) *
    ((N - (m + 1) - 1).factorial / (N - 1).factorial : ℂ)

theorem hProjCoeff_swap (α β : ℂ) (N : ℕ) : (hProjCoeff α β N).swap = hProjCoeff β α N := rfl

section Identities

variable {α β : ℂ} {N : ℕ}

theorem hProjCoeff_zero (hα : α ≠ 0) : 1 + α * (hProjCoeff α β N).o11 0 = 0 := by
  simp only [hProjCoeff, zero_add, pow_one, Nat.factorial_zero, Nat.cast_one]
  have : ((N - 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  field_simp
  ring

theorem hProjCoeff_r (hβ : β ≠ 0) (hN : α + β = N) (m : ℕ) (hm : m + 2 ≤ N) :
    -(hProjCoeff α β N).o22 m + α * (hProjCoeff α β N).e11 m -
      (α - (m + 1)) * (hProjCoeff α β N).e21 m = 0 := by
  simp only [hProjCoeff]
  obtain ⟨t, rfl⟩ : ∃ t, N = t + m + 2 := ⟨N - m - 2, by omega⟩
  rw [show t + m + 2 - (m + 1) = t + 1 by omega, show t + 1 - 1 = t by omega,
    show t + m + 2 - 1 = t + m + 1 by omega, Nat.factorial_succ t, Nat.factorial_succ m]
  have h1 : ((t + m + 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have h2 : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have h3 : (t.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  push_cast at hN ⊢
  have hβ' : β = (t : ℂ) + m + 2 - α := by linear_combination hN
  rw [hβ'] at hβ ⊢
  field_simp
  ring

theorem hProjCoeff_s (hα : α ≠ 0) (m : ℕ) :
    α * (hProjCoeff α β N).e12 m - (α - (m + 1)) * (hProjCoeff α β N).e22 m = 0 := by
  simp only [hProjCoeff]
  push_cast
  field_simp
  ring

theorem hProjCoeff_p (hα : α ≠ 0) (m : ℕ) :
    (α - (m + 1)) * (hProjCoeff α β N).o11 (m + 1) + (hProjCoeff α β N).e12 m = 0 := by
  simp only [hProjCoeff]
  rw [show N - (m + 1 + 1) = N - (m + 1) - 1 by omega, Nat.factorial_succ m]
  have h2 : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  push_cast
  field_simp
  ring

theorem hProjCoeff_q (hα : α ≠ 0) (m : ℕ) :
    α * (hProjCoeff α β N).o11 (m + 1) + (hProjCoeff α β N).e22 m = 0 := by
  simp only [hProjCoeff]
  rw [show N - (m + 1 + 1) = N - (m + 1) - 1 by omega, Nat.factorial_succ m]
  have h2 : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  push_cast
  field_simp
  ring

end Identities

/-! ## The Hermitean Dirac–Weyl system -/

namespace DiracWeylSystem

variable {M : Type*} [AddCommGroup M] [Module ℂ M] {n : ℕ}
  (S : DiracWeylSystem (Module.End ℂ M) (n + n))

/-- **`(z, z†, ∂_z, ∂_z†)` with `A = E_z + β`, `B = E_{zᶜ} + n − β`** satisfy the relations of
the projection. -/
theorem projRel : ProjRel S.hz S.hzDagger S.hDirac S.hDiracDagger (S.spinEuler + S.hEuler)
    (((n : Module.End ℂ M) - S.spinEuler) + S.hEulerDagger) where
  ker := S.kerRel
  kerDagger := S.kerRelDagger
  D_sq := S.hDirac_mul_hDirac
  Dd_sq := S.hDiracDagger_mul_hDiracDagger
  A_D := by
    rw [add_mul, S.spinEuler_mul_hDirac, eq_sub_of_add_eq S.hDirac_mul_hEuler.symm, mul_add]
    abel
  A_Dd := by
    rw [add_mul, S.spinEuler_mul_hDiracDagger, ← S.hDiracDagger_mul_hEuler, mul_add]
    abel
  B_Dd := by
    have h1 : (n : Module.End ℂ M) * S.hDiracDagger = S.hDiracDagger * n :=
      (Nat.cast_commute n _).eq
    rw [add_mul, sub_mul, S.spinEuler_mul_hDiracDagger, h1,
      eq_sub_of_add_eq S.hDiracDagger_mul_hEulerDagger.symm, mul_add, mul_sub]
    abel
  B_D := by
    have h1 : (n : Module.End ℂ M) * S.hDirac = S.hDirac * n := (Nat.cast_commute n _).eq
    rw [add_mul, sub_mul, S.spinEuler_mul_hDirac, h1, ← S.hDirac_mul_hEulerDagger, mul_add,
      mul_sub]
    abel

end DiracWeylSystem

/-! ## The printed coefficients and `π^{h-mon}` on `ℂ[z, zᶜ] ⊗ A` -/

/-- **`α₁₁^{(j)}`** as printed: `(−1)^ℓ/ℓ! · (n + a + b − ℓ − 1)!/(n + a + b − 1)!` for `j = 2ℓ`,
`(−1)^ℓ/(ℓ − 1)! · 1/(a + k) · (n + a + b − ℓ)!/(n + a + b − 1)!` for `j = 2ℓ − 1`. -/
def hAlpha11 (n a b k j : ℕ) : ℂ :=
  if Even j then (-1 : ℂ) ^ (j / 2) / ((j / 2).factorial : ℂ) *
    ((n + a + b - j / 2 - 1).factorial / (n + a + b - 1).factorial : ℂ)
  else (-1 : ℂ) ^ ((j + 1) / 2) / (((j + 1) / 2 - 1).factorial : ℂ) * (1 / ((a : ℂ) + k)) *
    ((n + a + b - (j + 1) / 2).factorial / (n + a + b - 1).factorial : ℂ)

/-- **`α₂₂^{(j)}`** as printed: `α₁₁^{(2ℓ)}` for `j = 2ℓ`,
`(−1)^ℓ/(ℓ − 1)! · 1/(n + b − k) · (n + a + b − ℓ)!/(n + a + b − 1)!` for `j = 2ℓ − 1`. -/
def hAlpha22 (n a b k j : ℕ) : ℂ :=
  if Even j then (-1 : ℂ) ^ (j / 2) / ((j / 2).factorial : ℂ) *
    ((n + a + b - j / 2 - 1).factorial / (n + a + b - 1).factorial : ℂ)
  else (-1 : ℂ) ^ ((j + 1) / 2) / (((j + 1) / 2 - 1).factorial : ℂ) *
    (1 / ((n : ℂ) + b - k)) * ((n + a + b - (j + 1) / 2).factorial / (n + a + b - 1).factorial : ℂ)

/-- **`α₁₂^{(j)}`** as printed: `(−1)^ℓ/ℓ! · (a + k − ℓ)/(a + k) · (n + a + b − ℓ − 1)!/(n + a + b − 1)!`
for `j = 2ℓ`, `0` for `j` odd. -/
def hAlpha12 (n a b k j : ℕ) : ℂ :=
  if Even j then (-1 : ℂ) ^ (j / 2) / ((j / 2).factorial : ℂ) *
    (((a : ℂ) + k - (j / 2 : ℕ)) / ((a : ℂ) + k)) *
    ((n + a + b - j / 2 - 1).factorial / (n + a + b - 1).factorial : ℂ)
  else 0

/-- **`α₂₁^{(j)}`** as printed: `(−1)^ℓ/ℓ! · (n + b − k − ℓ)/(n + b − k) ·
(n + a + b − ℓ − 1)!/(n + a + b − 1)!` for `j = 2ℓ`, `0` for `j` odd. -/
def hAlpha21 (n a b k j : ℕ) : ℂ :=
  if Even j then (-1 : ℂ) ^ (j / 2) / ((j / 2).factorial : ℂ) *
    (((n : ℂ) + b - k - (j / 2 : ℕ)) / ((n : ℂ) + b - k)) *
    ((n + a + b - j / 2 - 1).factorial / (n + a + b - 1).factorial : ℂ)
  else 0

section Odd

variable (n a b k m : ℕ)

theorem hAlpha_odd :
    hAlpha11 n a b k (2 * m + 1) =
        (hProjCoeff ((a : ℂ) + k) ((n : ℂ) + b - k) (n + a + b)).o11 m ∧
      hAlpha22 n a b k (2 * m + 1) =
        (hProjCoeff ((a : ℂ) + k) ((n : ℂ) + b - k) (n + a + b)).o22 m ∧
      hAlpha12 n a b k (2 * m + 1) = 0 ∧ hAlpha21 n a b k (2 * m + 1) = 0 := by
  have he : ¬ Even (2 * m + 1) := Nat.not_even_two_mul_add_one m
  simp only [hAlpha11, hAlpha22, hAlpha12, hAlpha21, hProjCoeff, he, ite_false,
    show (2 * m + 1 + 1) / 2 = m + 1 by omega, Nat.add_sub_cancel, and_self]

theorem hAlpha_even :
    hAlpha11 n a b k (2 * m + 2) =
        (hProjCoeff ((a : ℂ) + k) ((n : ℂ) + b - k) (n + a + b)).e11 m ∧
      hAlpha22 n a b k (2 * m + 2) =
        (hProjCoeff ((a : ℂ) + k) ((n : ℂ) + b - k) (n + a + b)).e22 m ∧
      hAlpha12 n a b k (2 * m + 2) =
        (hProjCoeff ((a : ℂ) + k) ((n : ℂ) + b - k) (n + a + b)).e12 m ∧
      hAlpha21 n a b k (2 * m + 2) =
        (hProjCoeff ((a : ℂ) + k) ((n : ℂ) + b - k) (n + a + b)).e21 m := by
  have he : Even (2 * m + 2) := ⟨m + 1, by ring⟩
  simp only [hAlpha11, hAlpha22, hAlpha12, hAlpha21, hProjCoeff, he, ite_true,
    show (2 * m + 2) / 2 = m + 1 by omega, and_self]

/-- **The coefficients of (6) for `j = 2ℓ` as printed**. -/
theorem hAlpha_two_mul (ℓ : ℕ) :
    hAlpha11 n a b k (2 * ℓ) = (-1 : ℂ) ^ ℓ / (ℓ.factorial : ℂ) *
        ((n + a + b - ℓ - 1).factorial / (n + a + b - 1).factorial : ℂ) ∧
      hAlpha22 n a b k (2 * ℓ) = hAlpha11 n a b k (2 * ℓ) ∧
      hAlpha12 n a b k (2 * ℓ) = (-1 : ℂ) ^ ℓ / (ℓ.factorial : ℂ) *
        (((a : ℂ) + k - ℓ) / ((a : ℂ) + k)) *
        ((n + a + b - ℓ - 1).factorial / (n + a + b - 1).factorial : ℂ) ∧
      hAlpha21 n a b k (2 * ℓ) = (-1 : ℂ) ^ ℓ / (ℓ.factorial : ℂ) *
        (((n : ℂ) + b - k - ℓ) / ((n : ℂ) + b - k)) *
        ((n + a + b - ℓ - 1).factorial / (n + a + b - 1).factorial : ℂ) := by
  have he : Even (2 * ℓ) := even_two_mul ℓ
  simp only [hAlpha11, hAlpha22, hAlpha12, hAlpha21, he, ite_true,
    Nat.mul_div_cancel_left ℓ two_pos, and_self]

/-- **The coefficients of (6) for `j = 2ℓ − 1` as printed**. -/
theorem hAlpha_two_mul_sub_one {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    hAlpha11 n a b k (2 * ℓ - 1) = (-1 : ℂ) ^ ℓ / ((ℓ - 1).factorial : ℂ) * (1 / ((a : ℂ) + k)) *
        ((n + a + b - ℓ).factorial / (n + a + b - 1).factorial : ℂ) ∧
      hAlpha22 n a b k (2 * ℓ - 1) = (-1 : ℂ) ^ ℓ / ((ℓ - 1).factorial : ℂ) *
        (1 / ((n : ℂ) + b - k)) * ((n + a + b - ℓ).factorial / (n + a + b - 1).factorial : ℂ) ∧
      hAlpha12 n a b k (2 * ℓ - 1) = 0 ∧ hAlpha21 n a b k (2 * ℓ - 1) = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 1 := ⟨ℓ - 1, by omega⟩
  rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega]
  have he : ¬ Even (2 * m + 1) := Nat.not_even_two_mul_add_one m
  simp only [hAlpha11, hAlpha22, hAlpha12, hAlpha21, he, ite_false,
    show (2 * m + 1 + 1) / 2 = m + 1 by omega, and_self]

end Odd

theorem sum_Icc_two_mul {M : Type*} [AddCommMonoid M] (f : ℕ → M) (L : ℕ) :
    ∑ j ∈ Icc 1 (2 * L), f j = ∑ m ∈ range L, (f (2 * m + 1) + f (2 * m + 2)) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [show 2 * (L + 1) = 2 * L + 1 + 1 by ring, sum_Icc_succ_top (by omega),
      sum_Icc_succ_top (by omega), ih, sum_range_succ, add_assoc]

section Poly

variable {A : Type*} [Ring A] [Algebra ℂ A] {n : ℕ} (𝔊 : CliffordGens A (n + n))

/-- **`π^{h-mon}`** of (6) on `P^k_{a,b}`:
`1 + ∑_{j=1}^{a+b} (α₁₁ (Z)_j (∂_Z)_j + α₁₂ (Z)_j (∂_Z†)_j + α₂₁ (Z†)_j (∂_Z)_j +
α₂₂ (Z†)_j (∂_Z†)_j)`, `(Z)_j = Z Z† Z ⋯`, `(∂_Z)_j = ∂_Z ∂_Z† ∂_Z ⋯`, `j` factors. -/
def hMonProj (a b k : ℕ) : Module.End ℂ (HPoly A n) :=
  1 + ∑ j ∈ Icc 1 (a + b),
    (hAlpha11 n a b k j • (altWord (hPolyDW 𝔊).hz (hPolyDW 𝔊).hzDagger j *
        altWord (hPolyDW 𝔊).hDirac (hPolyDW 𝔊).hDiracDagger j) +
      hAlpha12 n a b k j • (altWord (hPolyDW 𝔊).hz (hPolyDW 𝔊).hzDagger j *
        altWord (hPolyDW 𝔊).hDiracDagger (hPolyDW 𝔊).hDirac j) +
      hAlpha21 n a b k j • (altWord (hPolyDW 𝔊).hzDagger (hPolyDW 𝔊).hz j *
        altWord (hPolyDW 𝔊).hDirac (hPolyDW 𝔊).hDiracDagger j) +
      hAlpha22 n a b k j • (altWord (hPolyDW 𝔊).hzDagger (hPolyDW 𝔊).hz j *
        altWord (hPolyDW 𝔊).hDiracDagger (hPolyDW 𝔊).hDirac j))

variable {𝔊}

/-- The words `(∂_Z)_j`, `(∂_Z†)_j` lower the pieces `P^{(v)}_{a,b}`. -/
theorem altWord_hDirac_mem (j : ℕ) : ∀ {a b v : ℤ} {f : HPoly A n}, f ∈ hPolySpin 𝔊 a b v →
    altWord (hPolyDW 𝔊).hDirac (hPolyDW 𝔊).hDiracDagger j f ∈
      hPolySpin 𝔊 (a - ((j + 1) / 2 : ℕ)) (b - (j / 2 : ℕ)) (v - ((j + 1) / 2 : ℕ) + (j / 2 : ℕ)) ∧
    altWord (hPolyDW 𝔊).hDiracDagger (hPolyDW 𝔊).hDirac j f ∈
      hPolySpin 𝔊 (a - (j / 2 : ℕ)) (b - ((j + 1) / 2 : ℕ)) (v + ((j + 1) / 2 : ℕ) - (j / 2 : ℕ)) := by
  induction j with
  | zero => intro a b v f hf; simpa using hf
  | succ j ih =>
    intro a b v f hf
    obtain ⟨h1, h2⟩ := ih hf
    refine ⟨mem_hPolySpin_of_eq 𝔊 (hDirac_mem_hPolySpin 𝔊 h2) ?_ ?_ ?_,
      mem_hPolySpin_of_eq 𝔊 (hDiracDagger_mem_hPolySpin 𝔊 h1) ?_ ?_ ?_⟩ <;> omega

theorem altWord_hDirac_eq_zero {a b v : ℤ} {f : HPoly A n} (hf : f ∈ hPolySpin 𝔊 a b v) {j : ℕ}
    (h : a < ((j + 1) / 2 : ℕ) ∨ b < (j / 2 : ℕ)) :
    altWord (hPolyDW 𝔊).hDirac (hPolyDW 𝔊).hDiracDagger j f = 0 :=
  eq_zero_of_hPolySpin 𝔊 (altWord_hDirac_mem j hf).1 (by omega)

theorem altWord_hDiracDagger_eq_zero {a b v : ℤ} {f : HPoly A n} (hf : f ∈ hPolySpin 𝔊 a b v)
    {j : ℕ} (h : a < (j / 2 : ℕ) ∨ b < ((j + 1) / 2 : ℕ)) :
    altWord (hPolyDW 𝔊).hDiracDagger (hPolyDW 𝔊).hDirac j f = 0 :=
  eq_zero_of_hPolySpin 𝔊 (altWord_hDirac_mem j hf).2 (by omega)

/-- The words `(Z)_j`, `(Z†)_j` raise the pieces `P^{(v)}_{a,b}`. -/
theorem altWord_hz_mem (j : ℕ) : ∀ {a b v : ℤ} {f : HPoly A n}, f ∈ hPolySpin 𝔊 a b v →
    altWord (hPolyDW 𝔊).hz (hPolyDW 𝔊).hzDagger j f ∈
      hPolySpin 𝔊 (a + ((j + 1) / 2 : ℕ)) (b + (j / 2 : ℕ)) (v + ((j + 1) / 2 : ℕ) - (j / 2 : ℕ)) ∧
    altWord (hPolyDW 𝔊).hzDagger (hPolyDW 𝔊).hz j f ∈
      hPolySpin 𝔊 (a + (j / 2 : ℕ)) (b + ((j + 1) / 2 : ℕ)) (v - ((j + 1) / 2 : ℕ) + (j / 2 : ℕ)) := by
  induction j with
  | zero => intro a b v f hf; simpa using hf
  | succ j ih =>
    intro a b v f hf
    obtain ⟨h1, h2⟩ := ih hf
    refine ⟨mem_hPolySpin_of_eq 𝔊 (hz_mem_hPolySpin 𝔊 h2) ?_ ?_ ?_,
      mem_hPolySpin_of_eq 𝔊 (hzDagger_mem_hPolySpin 𝔊 h1) ?_ ?_ ?_⟩ <;> omega

variable (𝔊) in
/-- **`Z P^{(v−1)}_{a−1,b} + Z† P^{(v+1)}_{a,b−1}`**: the polynomials of `P^{(v)}_{a,b}` built
with a left factor `Z` or `Z†`. -/
def hzRangeSpin (a b v : ℤ) : Submodule ℂ (HPoly A n) :=
  (hPolySpin 𝔊 (a - 1) b (v - 1)).map (hPolyDW 𝔊).hz ⊔
    (hPolySpin 𝔊 a (b - 1) (v + 1)).map (hPolyDW 𝔊).hzDagger

theorem hzRangeSpin_le (a b v : ℤ) : hzRangeSpin 𝔊 a b v ≤ hPolySpin 𝔊 a b v := by
  refine sup_le ?_ ?_ <;> rintro _ ⟨g, hg, rfl⟩
  · simpa using hz_mem_hPolySpin 𝔊 hg
  · simpa using hzDagger_mem_hPolySpin 𝔊 hg

theorem projTerm_mem_hzRangeSpin {a b v : ℤ} {f : HPoly A n} (hf : f ∈ hPolySpin 𝔊 a b v)
    (c : ProjCoeff) (m : ℕ) :
    projTerm (hPolyDW 𝔊).hz (hPolyDW 𝔊).hzDagger (hPolyDW 𝔊).hDirac (hPolyDW 𝔊).hDiracDagger c m f ∈
      hzRangeSpin 𝔊 a b v := by
  have mZ : ∀ y ∈ hPolySpin 𝔊 (a - 1) b (v - 1), (hPolyDW 𝔊).hz y ∈ hzRangeSpin 𝔊 a b v :=
    fun y hy => Submodule.mem_sup_left ⟨y, hy, rfl⟩
  have mZd : ∀ y ∈ hPolySpin 𝔊 a (b - 1) (v + 1), (hPolyDW 𝔊).hzDagger y ∈ hzRangeSpin 𝔊 a b v :=
    fun y hy => Submodule.mem_sup_right ⟨y, hy, rfl⟩
  simp only [projTerm]
  refine add_mem (add_mem (add_mem (add_mem (add_mem ?_ ?_) ?_) ?_) ?_) ?_ <;>
    refine Submodule.smul_mem _ _ ?_
  · exact mZ _ (mem_hPolySpin_of_eq 𝔊
      (altWord_hz_mem (2 * m) (altWord_hDirac_mem (2 * m + 1) hf).1).2 (by omega) (by omega)
      (by omega))
  · exact mZd _ (mem_hPolySpin_of_eq 𝔊
      (altWord_hz_mem (2 * m) (altWord_hDirac_mem (2 * m + 1) hf).2).1 (by omega) (by omega)
      (by omega))
  · exact mZ _ (mem_hPolySpin_of_eq 𝔊
      (altWord_hz_mem (2 * m + 1) (altWord_hDirac_mem (2 * m + 2) hf).1).2 (by omega) (by omega)
      (by omega))
  · exact mZ _ (mem_hPolySpin_of_eq 𝔊
      (altWord_hz_mem (2 * m + 1) (altWord_hDirac_mem (2 * m + 2) hf).2).2 (by omega) (by omega)
      (by omega))
  · exact mZd _ (mem_hPolySpin_of_eq 𝔊
      (altWord_hz_mem (2 * m + 1) (altWord_hDirac_mem (2 * m + 2) hf).1).1 (by omega) (by omega)
      (by omega))
  · exact mZd _ (mem_hPolySpin_of_eq 𝔊
      (altWord_hz_mem (2 * m + 1) (altWord_hDirac_mem (2 * m + 2) hf).2).1 (by omega) (by omega)
      (by omega))

/-- **`π^{h-mon}` as printed is the sum over `ℓ`** of the words of lengths `2ℓ − 1`, `2ℓ`; the
words longer than `a + b` vanish on `P^{(v)}_{a,b}`. -/
theorem hMonProj_eq_projSum {a b k : ℕ} {v : ℤ} {f : HPoly A n}
    (hf : f ∈ hPolySpin 𝔊 a b v) :
    hMonProj 𝔊 a b k f = projSum (hPolyDW 𝔊).hz (hPolyDW 𝔊).hzDagger (hPolyDW 𝔊).hDirac
      (hPolyDW 𝔊).hDiracDagger (hProjCoeff ((a : ℂ) + k) ((n : ℂ) + b - k) (n + a + b))
      (a + b) f := by
  set g : ℕ → HPoly A n := fun j =>
    hAlpha11 n a b k j • altWord (hPolyDW 𝔊).hz (hPolyDW 𝔊).hzDagger j (altWord (hPolyDW 𝔊).hDirac (hPolyDW 𝔊).hDiracDagger j f) +
      hAlpha12 n a b k j • altWord (hPolyDW 𝔊).hz (hPolyDW 𝔊).hzDagger j (altWord (hPolyDW 𝔊).hDiracDagger (hPolyDW 𝔊).hDirac j f) +
      hAlpha21 n a b k j • altWord (hPolyDW 𝔊).hzDagger (hPolyDW 𝔊).hz j (altWord (hPolyDW 𝔊).hDirac (hPolyDW 𝔊).hDiracDagger j f) +
      hAlpha22 n a b k j • altWord (hPolyDW 𝔊).hzDagger (hPolyDW 𝔊).hz j (altWord (hPolyDW 𝔊).hDiracDagger (hPolyDW 𝔊).hDirac j f)
  have hsum : hMonProj 𝔊 a b k f = f + ∑ j ∈ Icc 1 (a + b), g j := by
    simp only [hMonProj, LinearMap.add_apply, one_apply_eq_self, LinearMap.sum_apply, LinearMap.smul_apply, mul_apply_eq_comp, g]
  have hbig : ∑ j ∈ Icc 1 (a + b), g j = ∑ j ∈ Icc 1 (2 * (a + b)), g j := by
    refine sum_subset (Icc_subset_Icc le_rfl (by omega)) fun j hj hj' => ?_
    simp only [mem_Icc] at hj hj'
    have h1 := altWord_hDirac_eq_zero hf (j := j) (by omega)
    have h2 := altWord_hDiracDagger_eq_zero hf (j := j) (by omega)
    simp only [g, h1, h2, map_zero, smul_zero, add_zero]
  rw [hsum, hbig, sum_Icc_two_mul, projSum]
  congr 1
  refine sum_congr rfl fun m _ => ?_
  obtain ⟨o1, o2, o3, o4⟩ := hAlpha_odd n a b k m
  obtain ⟨e1, e2, e3, e4⟩ := hAlpha_even n a b k m
  simp only [g, projTerm, o1, o2, o3, o4, e1, e2, e3, e4, zero_smul, add_zero]
  abel

/-- **The `h`-monogenic projection (6)**: for `P ∈ P^k_{a,b}` (`k ≤ n`, spinor degree
`v = n − k`), `π^{h-mon} P` is `h`-monogenic, in `M^k_{a,b}`, and
`P − π^{h-mon} P ∈ Z P^{k+1}_{a−1,b} + Z† P^{k−1}_{a,b−1}`. -/
theorem hMonProj_spec {a b k : ℕ} (hk : k ≤ n) {f : HPoly A n}
    (hf : f ∈ hPolySpin 𝔊 a b ((n : ℤ) - k)) :
    hMonProj 𝔊 a b k f ∈ hMonSpin 𝔊 a b ((n : ℤ) - k) ∧
      f - hMonProj 𝔊 a b k f ∈ hzRangeSpin 𝔊 a b ((n : ℤ) - k) := by
  set S := hPolyDW 𝔊
  set α : ℂ := (a : ℂ) + k
  set β : ℂ := (n : ℂ) + b - k
  set c := hProjCoeff α β (n + a + b)
  have hN : α + β = ((n + a + b : ℕ) : ℂ) := by simp only [α, β]; push_cast; ring
  have hβ : 1 ≤ b → β ≠ 0 := fun _ => by
    have : ((n - k + b : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    rwa [Nat.cast_add, Nat.cast_sub hk, show (n : ℂ) - k + b = β by simp only [β]; ring] at this
  have hα : 1 ≤ a → α ≠ 0 := fun _ => by
    have : ((a + k : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    rwa [Nat.cast_add] at this
  have hA : (S.spinEuler + S.hEuler) f = α • f := by
    rw [kerA_apply_sub (r := (k : ℤ)) hf]; simp only [α]; push_cast; ring_nf
  have hB : (((n : Module.End ℂ (HPoly A n)) - S.spinEuler) + S.hEulerDagger) f = β • f := by
    rw [kerB_apply_sub (r := (k : ℤ)) hf]; simp only [β]; push_cast; ring_nf
  have hR := S.projRel
  have zD : ∀ j : ℕ, ((a : ℤ) < ((j + 1) / 2 : ℕ) ∨ (b : ℤ) < (j / 2 : ℕ)) →
      altWord S.hDirac S.hDiracDagger j f = 0 := fun j hj => altWord_hDirac_eq_zero hf hj
  have zDd : ∀ j : ℕ, ((a : ℤ) < (j / 2 : ℕ) ∨ (b : ℤ) < ((j + 1) / 2 : ℕ)) →
      altWord S.hDiracDagger S.hDirac j f = 0 := fun j hj => altWord_hDiracDagger_eq_zero hf hj
  have hD : S.hDirac (projSum S.hz S.hzDagger S.hDirac S.hDiracDagger c (a + b) f) = 0 := by
    refine hR.D_projSum hA c (a + b) ?_ ?_ ?_ ?_ ?_ (zD _ (by omega))
    · by_cases ha : 1 ≤ a
      · rw [hProjCoeff_zero (hα ha), zero_smul]
      · rw [show S.hDirac f = altWord S.hDirac S.hDiracDagger 1 f from rfl, zD 1 (by omega),
          smul_zero]
    · intro m hm
      by_cases hab : m + 1 ≤ a ∧ m + 1 ≤ b
      · rw [hProjCoeff_r (hβ (by omega)) hN m (by omega), zero_smul]
      · rw [zD (2 * m + 2) (by omega), map_zero, smul_zero]
    · intro m hm
      by_cases hab : m + 1 ≤ a
      · rw [hProjCoeff_s (hα (by omega)) m, zero_smul]
      · rw [zDd (2 * m + 2) (by omega), map_zero, smul_zero]
    · intro m hm
      by_cases hab : m + 2 ≤ a
      · rw [hProjCoeff_p (hα (by omega)) m, zero_smul]
      · rw [zD (2 * m + 3) (by omega), map_zero, smul_zero]
    · intro m hm
      by_cases hab : m + 2 ≤ a
      · rw [hProjCoeff_q (hα (by omega)) m, zero_smul]
      · rw [zD (2 * m + 3) (by omega), map_zero, smul_zero]
  have hDd : S.hDiracDagger (projSum S.hz S.hzDagger S.hDirac S.hDiracDagger c (a + b) f) = 0 := by
    rw [← projSum_swap, hProjCoeff_swap]
    have hN' : β + α = ((n + a + b : ℕ) : ℂ) := by rw [add_comm]; exact hN
    refine hR.symm.D_projSum hB _ (a + b) ?_ ?_ ?_ ?_ ?_ (zDd _ (by omega))
    · by_cases hb : 1 ≤ b
      · rw [hProjCoeff_zero (hβ hb), zero_smul]
      · rw [show S.hDiracDagger f = altWord S.hDiracDagger S.hDirac 1 f from rfl,
          zDd 1 (by omega), smul_zero]
    · intro m hm
      by_cases hab : m + 1 ≤ a ∧ m + 1 ≤ b
      · rw [hProjCoeff_r (hα (by omega)) hN' m (by omega), zero_smul]
      · rw [zDd (2 * m + 2) (by omega), map_zero, smul_zero]
    · intro m hm
      by_cases hab : m + 1 ≤ b
      · rw [hProjCoeff_s (hβ (by omega)) m, zero_smul]
      · rw [zD (2 * m + 2) (by omega), map_zero, smul_zero]
    · intro m hm
      by_cases hab : m + 2 ≤ b
      · rw [hProjCoeff_p (hβ (by omega)) m, zero_smul]
      · rw [zDd (2 * m + 3) (by omega), map_zero, smul_zero]
    · intro m hm
      by_cases hab : m + 2 ≤ b
      · rw [hProjCoeff_q (hβ (by omega)) m, zero_smul]
      · rw [zDd (2 * m + 3) (by omega), map_zero, smul_zero]
  have hrange : f - projSum S.hz S.hzDagger S.hDirac S.hDiracDagger c (a + b) f ∈
      hzRangeSpin 𝔊 a b ((n : ℤ) - k) := by
    rw [projSum, sub_add_cancel_left]
    exact neg_mem (Submodule.sum_mem _ fun m _ => projTerm_mem_hzRangeSpin hf c m)
  rw [hMonProj_eq_projSum hf]
  refine ⟨(mem_hMonSpin 𝔊).2 ⟨?_, hD, hDd⟩, hrange⟩
  have := hzRangeSpin_le (𝔊 := 𝔊) a b ((n : ℤ) - k) hrange
  simpa using sub_mem hf this

/-! ## Uniqueness: `M^k_{a,b} ∩ (Z P + Z† P) = 0` -/

section Unique

variable [FiniteDimensional ℂ A] {ι : Type*} [Fintype ι] (bA : Module.Basis ι ℂ A)
  (hG : ∀ a x y, basisInner bA (𝔊.G a * x) y = -basisInner bA x (𝔊.G a * y))
include bA hG

theorem disjoint_hMonSpin_hzRangeSpin (a b v : ℤ) :
    Disjoint (hMonSpin 𝔊 a b v) (hzRangeSpin 𝔊 a b v) := by
  refine (hPolyFischer_little bA 𝔊 hG a b).2.1.mono inf_le_left (sup_le_sup ?_ ?_)
  · exact Submodule.map_mono inf_le_left
  · exact Submodule.map_mono inf_le_left

/-- **The `h`-monogenic component is unique**: an `h`-monogenic `M` with
`P − M ∈ Z P^{k+1}_{a−1,b} + Z† P^{k−1}_{a,b−1}` is `π^{h-mon} P`. -/
theorem hMonProj_unique {a b k : ℕ} (hk : k ≤ n) {f M : HPoly A n}
    (hf : f ∈ hPolySpin 𝔊 a b ((n : ℤ) - k)) (hM : M ∈ hMonSpin 𝔊 a b ((n : ℤ) - k))
    (hfM : f - M ∈ hzRangeSpin 𝔊 a b ((n : ℤ) - k)) : M = hMonProj 𝔊 a b k f := by
  obtain ⟨h1, h2⟩ := hMonProj_spec hk hf
  have hd := Submodule.disjoint_def.1 (disjoint_hMonSpin_hzRangeSpin bA hG a b ((n : ℤ) - k))
    (M - hMonProj 𝔊 a b k f) (sub_mem hM h1)
    (by simpa using sub_mem h2 hfM)
  exact sub_eq_zero.1 hd

end Unique

/-! ## (1): `P^k_{a,b} = ⨁ₗ |Z|^{2l} H^k_{a−l,b−l}` -/

theorem hLap_mem_hPolySpin {a b v : ℤ} {f : HPoly A n} (hf : f ∈ hPolySpin 𝔊 a b v) :
    (hPolyDW 𝔊).hLap f ∈ hPolySpin 𝔊 (a - 1) (b - 1) v := by
  rw [DiracWeylSystem.hLap_apply]
  refine add_mem (mem_hPolySpin_of_eq 𝔊
    (hDirac_mem_hPolySpin 𝔊 (hDiracDagger_mem_hPolySpin 𝔊 hf)) rfl rfl (by ring))
    (mem_hPolySpin_of_eq 𝔊 (hDiracDagger_mem_hPolySpin 𝔊 (hDirac_mem_hPolySpin 𝔊 hf)) rfl rfl
      (by ring))

theorem hHarmSpin_le_hPolyHarm (a b v : ℤ) : hHarmSpin 𝔊 a b v ≤ hPolyHarm A n a b := by
  intro f hf
  obtain ⟨hP, hL⟩ := Submodule.mem_inf.1 hf
  refine Submodule.mem_inf.2 ⟨(Submodule.mem_inf.1 hP).1, ?_⟩
  rw [LinearMap.mem_ker, ← hLap_hPolyDW]
  exact hL

variable (𝔊) in
/-- **The pieces of (1)**: `|Z|^{2l} H^{(v)}_{a−l,b−l}`. -/
def radialPiece (a b v : ℤ) (l : ℕ) : Submodule ℂ (HPoly A n) :=
  (hHarmSpin 𝔊 (a - l) (b - l) v).map ((hPolyDW 𝔊).hNormSq ^ l)

theorem radialPiece_le (a b v : ℤ) (l : ℕ) : radialPiece 𝔊 a b v l ≤ hPolySpin 𝔊 a b v := by
  rintro _ ⟨h, hh, rfl⟩
  exact mem_hPolySpin_of_eq 𝔊 (hNormSq_pow_mem_hPolySpin 𝔊 (Submodule.mem_inf.1 hh).1 l)
    (by ring) (by ring) rfl

theorem radialPiece_eq_bot {a b v : ℤ} {l : ℕ} (hl : min a b < l) : radialPiece 𝔊 a b v l = ⊥ := by
  rw [radialPiece, eq_bot_iff]
  rintro _ ⟨h, hh, rfl⟩
  rw [eq_zero_of_hPolySpin 𝔊 (Submodule.mem_inf.1 hh).1 (by omega), map_zero]
  exact zero_mem _

theorem hComp_hNormSq_pow (a b v : ℤ) (l : ℕ) (f : HPoly A n) :
    hComp 𝔊 (a, b, v) (((hPolyDW 𝔊).hNormSq ^ l) f) =
      ((hPolyDW 𝔊).hNormSq ^ l) (hComp 𝔊 (a - l, b - l, v) f) := by
  have := hComp_map 𝔊 (Equiv.addRight ((l : ℤ), (l : ℤ), (0 : ℤ))) ((hPolyDW 𝔊).hNormSq ^ l)
    (fun x g hg => by
      simpa using hNormSq_pow_mem_hPolySpin 𝔊 hg l) (a - l, b - l, v) f
  simpa using this

theorem hComp_hLap (a b v : ℤ) (f : HPoly A n) :
    hComp 𝔊 (a - 1, b - 1, v) ((hPolyDW 𝔊).hLap f) = (hPolyDW 𝔊).hLap (hComp 𝔊 (a, b, v) f) := by
  have := hComp_map 𝔊 (Equiv.addRight ((-1 : ℤ), (-1 : ℤ), (0 : ℤ))) (hPolyDW 𝔊).hLap
    (fun x g hg => by
      simpa [sub_eq_add_neg] using hLap_mem_hPolySpin hg) (a, b, v) f
  simpa [sub_eq_add_neg] using this

theorem hComp_mem_hHarmSpin (a b v : ℤ) {h : HPoly A n} (hL : (hPolyDW 𝔊).hLap h = 0) :
    hComp 𝔊 (a, b, v) h ∈ hHarmSpin 𝔊 a b v := by
  refine Submodule.mem_inf.2 ⟨hComp_mem 𝔊 (a, b, v) h, LinearMap.mem_ker.2 ?_⟩
  rw [← hComp_hLap, hL, map_zero]

section Radial

variable [FiniteDimensional ℂ A] {ι : Type*} [Fintype ι] (bA : Module.Basis ι ℂ A)
include bA

/-- **(1), the sum**: `P^{(v)}_{a,b} = ∑ₗ |Z|^{2l} H^{(v)}_{a−l,b−l}`. -/
theorem iSup_radialPiece (a b v : ℤ) : ⨆ l, radialPiece 𝔊 a b v l = hPolySpin 𝔊 a b v := by
  refine le_antisymm (iSup_le fun l => radialPiece_le a b v l) fun x hx => ?_
  have hx' : x ∈ ⨆ p : ℕ, hPolyRadial A n p (a - p) (b - p) := by
    rw [iSup_hPolyRadial bA]; exact (Submodule.mem_inf.1 hx).1
  have key : ∀ y ∈ ⨆ p : ℕ, hPolyRadial A n p (a - p) (b - p),
      hComp 𝔊 (a, b, v) y ∈ ⨆ l, radialPiece 𝔊 a b v l := by
    intro y hy
    induction hy using Submodule.iSup_induction' with
    | mem p y hy =>
      obtain ⟨h, hh, rfl⟩ := hy
      have e : (hzPolyOp A (hzNormSqOp n) ^ p) h = ((hPolyDW 𝔊).hNormSq ^ p) h := by
        rw [hNormSq_hPolyDW]
      have hL : (hPolyDW 𝔊).hLap h = 0 := by
        rw [hLap_hPolyDW]; exact LinearMap.mem_ker.1 (Submodule.mem_inf.1 hh).2
      have hc := hComp_mem_hHarmSpin (a - p) (b - p) v hL
      rw [e, hComp_hNormSq_pow]
      exact Submodule.mem_iSup_of_mem p (Submodule.mem_map_of_mem hc)
    | zero => simp
    | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
  have := key x hx'
  rwa [hComp_of_mem 𝔊 (x := (a, b, v)) hx, ite_eq_left rfl] at this

/-- **(1), the uniqueness**: the pieces `|Z|^{2l} H^{(v)}_{a−l,b−l}` are independent (`n ≥ 1`). -/
theorem iSupIndep_radialPiece (hn : 0 < n) (a b v : ℤ) : iSupIndep (radialPiece 𝔊 a b v) :=
  (iSupIndep_hPolyRadial bA hn a b).mono fun l => by
    intro x hx
    obtain ⟨h, hh, rfl⟩ := hx
    have e : ((hPolyDW 𝔊).hNormSq ^ l) h = (hzPolyOp A (hzNormSqOp n) ^ l) h := by
      rw [hNormSq_hPolyDW]
    rw [e]
    exact Submodule.mem_map_of_mem (hHarmSpin_le_hPolyHarm _ _ v hh)

end Radial

end Poly

/-! ## (2): the harmonic projection -/

section SlTwo

variable {M : Type*} [AddCommGroup M] [Module ℂ M] {H X Y : Module.End ℂ M}

theorem IsSlTwoTriple.Y_X_pow_succ_apply (h : IsSlTwoTriple H X Y) {u : M} {c : ℂ}
    (hu : H u = c • u) (l : ℕ) :
    Y ((X ^ (l + 1)) u) = (X ^ (l + 1)) (Y u) - (((l : ℂ) + 1) * (c + l)) • (X ^ l) u := by
  have hxy : ∀ y, Y (X y) = X (Y y) - H y := fun y => by
    have := LinearMap.congr_fun h.xy y
    simp only [LinearMap.sub_apply, mul_apply_eq_comp] at this
    rw [← this]; abel
  induction l with
  | zero => simp [hxy, hu]
  | succ l ih =>
    rw [pow_succ' X (l + 1), mul_apply_eq_comp, hxy, ih, h.H_X_pow hu, map_sub, map_smul,
      ← mul_apply_eq_comp X (X ^ l), ← pow_succ', ← mul_apply_eq_comp X, ← pow_succ']
    push_cast
    module

theorem IsSlTwoTriple.H_Y_pow (h : IsSlTwoTriple H X Y) {w : M} {c : ℂ} (hw : H w = c • w)
    (j : ℕ) : H ((Y ^ j) w) = (c - 2 * j) • (Y ^ j) w := by
  induction j with
  | zero => simpa using hw
  | succ j ih =>
    have hy := LinearMap.congr_fun h.hy ((Y ^ j) w)
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, mul_apply_eq_comp] at hy
    rw [pow_succ', mul_apply_eq_comp, eq_add_of_sub_eq hy, ih, map_smul]
    push_cast
    module

/-- **`Y` on `∑ₗ γₗ Xˡ Yˡ w`** telescopes: for `H w = c w`,
`Y ∑_{l ≤ L} γₗ Xˡ Yˡ w = ∑_{m < L} (γₘ − (m + 1)(c − m − 2) γₘ₊₁) Xᵐ Yᵐ⁺¹ w + γ_L X^L Y^{L+1} w`. -/
theorem IsSlTwoTriple.Y_sum (h : IsSlTwoTriple H X Y) {w : M} {c : ℂ} (hw : H w = c • w)
    (γ : ℕ → ℂ) (L : ℕ) :
    Y (∑ l ∈ range (L + 1), γ l • (X ^ l) ((Y ^ l) w)) =
      ∑ m ∈ range L, (γ m - γ (m + 1) * ((m + 1) * (c - m - 2))) • (X ^ m) ((Y ^ (m + 1)) w) +
        γ L • (X ^ L) ((Y ^ (L + 1)) w) := by
  induction L with
  | zero => simp [pow_one]
  | succ L ih =>
    rw [sum_range_succ, map_add, ih, map_smul, h.Y_X_pow_succ_apply (h.H_Y_pow hw (L + 1)) L,
      sum_range_succ, ← mul_apply_eq_comp Y, ← pow_succ']
    push_cast
    module

end SlTwo

theorem sum_Icc_one_eq_sum_range {M : Type*} [AddCommMonoid M] (g : ℕ → M) (L : ℕ) :
    ∑ l ∈ Icc 1 L, g l = ∑ l ∈ range L, g (l + 1) := by
  induction L with
  | zero => simp
  | succ L ih => rw [sum_Icc_succ_top (by omega), ih, sum_range_succ]

/-- **The coefficients of the harmonic projection (2)**:
`α_l = (−1)^l/(4^l l! (N − 2)(N − 3)⋯(N − l − 1))`, `N = n + a + b`. -/
def harmCoeff (N l : ℕ) : ℂ :=
  (-1 : ℂ) ^ l / ((4 : ℂ) ^ l * (l.factorial : ℂ) * ∏ i ∈ range l, ((N : ℂ) - 2 - i))

section Harm

variable {A : Type*} [Ring A] [Algebra ℂ A] {n : ℕ} (𝔊 : CliffordGens A (n + n))

/-- **`π^{harm}` of (2)**: `1 + ∑_{l=1}^{min(a,b)} α_l |Z|^{2l} Δ^l`. -/
def harmProj (a b : ℕ) : Module.End ℂ (HPoly A n) :=
  1 + ∑ l ∈ Icc 1 (min a b),
    harmCoeff (n + a + b) l • ((hPolyDW 𝔊).hNormSq ^ l * (hPolyDW 𝔊).laplacian ^ l)

variable {𝔊}

theorem hLap_pow_mem_hPolySpin {a b v : ℤ} {f : HPoly A n} (hf : f ∈ hPolySpin 𝔊 a b v) (l : ℕ) :
    ((hPolyDW 𝔊).hLap ^ l) f ∈ hPolySpin 𝔊 (a - l) (b - l) v := by
  induction l with
  | zero => simpa using hf
  | succ l ih =>
    rw [pow_succ', mul_apply_eq_comp]
    exact mem_hPolySpin_of_eq 𝔊 (hLap_mem_hPolySpin ih) (by push_cast; ring) (by push_cast; ring)
      rfl

theorem laplacian_hPolyDW_pow (l : ℕ) :
    (hPolyDW 𝔊).laplacian ^ l = (4 : ℂ) ^ l • (hPolyDW 𝔊).hLap ^ l := by
  rw [(hPolyDW 𝔊).laplacian_eq, smul_pow]; rfl

/-- **(2): the harmonic projection** of `P ∈ P^{(v)}_{a,b}` (`n ≥ 1`):
`H = P + ∑_{l=1}^{min(a,b)} α_l |Z|^{2l} Δ^l P` is harmonic, in `H^{(v)}_{a,b}`, and
`H − P ∈ |Z|² P^{(v)}_{a−1,b−1}`, so that `H` is the `l = 0` term of (1). -/
theorem harmProj_spec (hn : 0 < n) {a b : ℕ} {v : ℤ} {f : HPoly A n}
    (hf : f ∈ hPolySpin 𝔊 a b v) :
    harmProj 𝔊 a b f ∈ hHarmSpin 𝔊 a b v ∧
      harmProj 𝔊 a b f - f ∈ (hPolySpin 𝔊 (a - 1) (b - 1) v).map (hPolyDW 𝔊).hNormSq := by
  set S := hPolyDW 𝔊
  set L := min a b
  set c : ℂ := ((n + a + b : ℕ) : ℂ)
  set γ : ℕ → ℂ := fun l => 1 / ((l.factorial : ℂ) * ∏ i ∈ range l, (c - 2 - i))
  have hT := S.isSlTwoTriple_howe
  have hE := hEuler_hPolyDW_of_mem 𝔊 (Submodule.mem_inf.1 hf).1
  have hE' := hEulerDagger_hPolyDW_of_mem 𝔊 (Submodule.mem_inf.1 hf).1
  have hw : ((2 : ℂ) • S.howeH) f = c • f := by
    rw [LinearMap.smul_apply, S.howeH_apply, hE, hE', smul_smul, ← add_smul, ← add_smul,
      smul_smul]
    simp only [c]; push_cast; ring_nf
  have hY : ∀ j, (S.howeEm ^ j) f = (-2 : ℂ) ^ j • (S.hLap ^ j) f := fun j => by
    rw [DiracWeylSystem.howeEm, smul_pow]; rfl
  have hXY : ∀ l, (S.howeEp ^ l) ((S.howeEm ^ l) f) =
      (-1 : ℂ) ^ l • (S.hNormSq ^ l) ((S.hLap ^ l) f) := fun l => by
    rw [hY, DiracWeylSystem.howeEp, smul_pow, LinearMap.smul_apply, map_smul, smul_smul,
      ← mul_pow]
    norm_num
  have hzero : ∀ j, L < j → (S.hLap ^ j) f = 0 := fun j hj =>
    eq_zero_of_hPolySpin 𝔊 (hLap_pow_mem_hPolySpin hf j) (by omega)
  -- the operator as `∑_{l ≤ L} γ_l Xˡ Yˡ`
  have hsum : harmProj 𝔊 a b f =
      ∑ l ∈ range (L + 1), γ l • (S.howeEp ^ l) ((S.howeEm ^ l) f) := by
    rw [sum_range_succ', harmProj, LinearMap.add_apply, one_apply_eq_self, LinearMap.sum_apply,
      sum_Icc_one_eq_sum_range, add_comm]
    simp only [hXY, pow_zero, one_apply_eq_self, smul_smul, γ, Nat.factorial_zero,
      Finset.prod_range_zero, Nat.cast_one, mul_one, div_one, one_smul]
    congr 1
    refine sum_congr rfl fun l _ => ?_
    rw [LinearMap.smul_apply, mul_apply_eq_comp, laplacian_hPolyDW_pow, LinearMap.smul_apply,
      map_smul, smul_smul]
    congr 1
    simp only [harmCoeff]
    have h4 : (4 : ℂ) ^ (l + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
    rw [show c = ((n + a + b : ℕ) : ℂ) from rfl]
    by_cases hp : ∏ i ∈ range (l + 1), (((n + a + b : ℕ) : ℂ) - 2 - i) = 0
    · rw [hp]; simp
    have hfac : ((l + 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    field_simp
  have hYf : S.hLap (harmProj 𝔊 a b f) = 0 := by
    have e := hT.Y_sum hw γ L
    rw [← hsum] at e
    have hL0 : S.howeEm (harmProj 𝔊 a b f) = 0 := by
      rw [e, show S.howeEm ^ (L + 1) = S.howeEm ^ (L + 1) from rfl, hY, hzero (L + 1) (by omega),
        smul_zero, map_zero, smul_zero, add_zero]
      refine sum_eq_zero fun m hm => ?_
      by_cases hmL : m + 1 ≤ L
      · have hc : c - 2 - m ≠ 0 := by
          have : (((n + a + b - 2 - m : ℕ) : ℂ)) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
          rwa [Nat.cast_sub (by omega), Nat.cast_sub (by omega)] at this
        have hfac : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
        have hγ : γ m - γ (m + 1) * ((m + 1) * (c - m - 2)) = 0 := by
          simp only [γ, prod_range_succ, Nat.factorial_succ]
          by_cases hp : ∏ i ∈ range m, (c - 2 - i) = 0
          · simp [hp]
          push_cast
          field_simp
          ring
        rw [hγ, zero_smul]
      · rw [hY, hzero (m + 1) (by omega), smul_zero, map_zero, smul_zero]
    rw [DiracWeylSystem.howeEm, LinearMap.smul_apply] at hL0
    exact (smul_eq_zero.1 hL0).resolve_left (by norm_num)
  have hterm : ∀ l ∈ Icc 1 L, harmCoeff (n + a + b) l •
      (S.hNormSq ^ l * S.laplacian ^ l) f ∈ (hPolySpin 𝔊 (a - 1) (b - 1) v).map S.hNormSq := by
    intro l hl
    obtain ⟨t, rfl⟩ : ∃ t, l = t + 1 := ⟨l - 1, by simp at hl; omega⟩
    refine Submodule.smul_mem _ _ ⟨(S.hNormSq ^ t) ((S.laplacian ^ (t + 1)) f), ?_, ?_⟩
    · rw [laplacian_hPolyDW_pow, LinearMap.smul_apply, map_smul]
      refine Submodule.smul_mem _ _ (mem_hPolySpin_of_eq 𝔊
        (hNormSq_pow_mem_hPolySpin 𝔊 (hLap_pow_mem_hPolySpin hf (t + 1)) t) ?_ ?_ rfl) <;>
        push_cast <;> ring
    · rw [mul_apply_eq_comp, pow_succ' S.hNormSq, mul_apply_eq_comp]
  have hdiff : harmProj 𝔊 a b f - f ∈ (hPolySpin 𝔊 (a - 1) (b - 1) v).map S.hNormSq := by
    rw [harmProj, LinearMap.add_apply, one_apply_eq_self, add_sub_cancel_left,
      LinearMap.sum_apply]
    exact Submodule.sum_mem _ fun l hl => by rw [LinearMap.smul_apply]; exact hterm l hl
  refine ⟨Submodule.mem_inf.2 ⟨?_, LinearMap.mem_ker.2 hYf⟩, hdiff⟩
  have h1 : (hPolySpin 𝔊 (a - 1) (b - 1) v).map S.hNormSq ≤ hPolySpin 𝔊 a b v := by
    rintro _ ⟨g, hg, rfl⟩
    exact mem_hPolySpin_of_eq 𝔊 (by simpa using hNormSq_pow_mem_hPolySpin 𝔊 hg 1) (by ring)
      (by ring) rfl
  simpa using add_mem (h1 hdiff) hf

end Harm

/-! ## (3)–(4): the splitting of `H^{(v)}_{a,b}` with `c₁ = a − 1 + k`, `c₂ = b − 1 + n − k` -/

section Split

variable {A : Type*} [Ring A] [Algebra ℂ A] {n : ℕ} (𝔊 : CliffordGens A (n + n))

/-- **`c₁ Z Z† − c₂ Z† Z`** of (3), `c₁ = a − 1 + n − v`, `c₂ = b − 1 + v` (`k = n − v`). -/
def hTopC (a b v : ℤ) : Module.End ℂ (HPoly A n) :=
  ((a : ℂ) - 1 + n - v) • ((hPolyDW 𝔊).hz * (hPolyDW 𝔊).hzDagger) -
    ((b : ℂ) - 1 + v) • ((hPolyDW 𝔊).hzDagger * (hPolyDW 𝔊).hz)

variable {𝔊}

/-- `c₁ = a − l − 1 + k`, `c₂ = b − l − 1 + n − k` for `H_{a−l,b−l,k}` (`v = n − k`). -/
theorem hTopC_sub (a b l k : ℤ) :
    hTopC 𝔊 (a - l) (b - l) (n - k) =
      ((a : ℂ) - l - 1 + k) • ((hPolyDW 𝔊).hz * (hPolyDW 𝔊).hzDagger) -
        ((b : ℂ) - l - 1 + n - k) • ((hPolyDW 𝔊).hzDagger * (hPolyDW 𝔊).hz) := by
  rw [hTopC]; push_cast; ring_nf

/-- `(c₁ Z Z† − c₂ Z† Z) u = c₁ c₂ T u`, `T` the normalized operator of [BDS10, (8)]. -/
theorem hTopC_apply {a b v : ℤ} {u : HPoly A n} (hu : u ∈ hMonSpin 𝔊 (a - 1) (b - 1) v) :
    hTopC 𝔊 a b v u = (((a : ℂ) - 1 + n - v) * ((b : ℂ) - 1 + v)) • hTop 𝔊 a b v u := by
  obtain ⟨-, -, hdeg⟩ := hTop_spec 𝔊 hu
  by_cases h2 : (b : ℂ) - 1 + v = 0
  · have e := hdeg (Or.inl h2)
    rw [hTop, ite_eq_left h2] at e
    rw [hTopC, h2]; simp [e]
  by_cases h1 : (a : ℂ) - 1 + n - v = 0
  · have e := hdeg (Or.inr h1)
    rw [hTop, ite_eq_right h2, ite_eq_left h1] at e
    rw [hTopC, h1]; simp [e]
  rw [hTop, ite_eq_right h2, ite_eq_right h1, hTopC]
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_sub, smul_smul]
  congr 2 <;> field_simp

theorem map_hTopC {a b v : ℤ} :
    (hMonSpin 𝔊 (a - 1) (b - 1) v).map (hTopC 𝔊 a b v) =
      (hMonSpin 𝔊 (a - 1) (b - 1) v).map (hTop 𝔊 a b v) := by
  refine le_antisymm ?_ ?_ <;> rintro _ ⟨u, hu, rfl⟩
  · rw [hTopC_apply hu]; exact Submodule.smul_mem _ _ ⟨u, hu, rfl⟩
  · by_cases hc : ((a : ℂ) - 1 + n - v) * ((b : ℂ) - 1 + v) = 0
    · have hdeg := (hTop_spec 𝔊 hu).2.2
      rw [hdeg (by rcases mul_eq_zero.1 hc with h | h; exacts [Or.inr h, Or.inl h])]
      exact zero_mem _
    · refine ⟨(((a : ℂ) - 1 + n - v) * ((b : ℂ) - 1 + v))⁻¹ • u, Submodule.smul_mem _ _ hu, ?_⟩
      rw [map_smul, hTopC_apply hu, smul_smul, inv_mul_cancel₀ hc, one_smul]

/-- **(3)**: `H^{(v)}_{a,b} = M^{(v)}_{a,b} + Z M^{(v−1)}_{a−1,b} + Z† M^{(v+1)}_{a,b−1} +
(c₁ Z Z† − c₂ Z† Z) M^{(v)}_{a−1,b−1}`. -/
theorem hHarmSpin_eq_hTopC (a b v : ℤ) :
    hHarmSpin 𝔊 a b v = hMonSpin 𝔊 a b v ⊔ (hMonSpin 𝔊 (a - 1) b (v - 1)).map (hPolyDW 𝔊).hz ⊔
      (hMonSpin 𝔊 a (b - 1) (v + 1)).map (hPolyDW 𝔊).hzDagger ⊔
        (hMonSpin 𝔊 (a - 1) (b - 1) v).map (hTopC 𝔊 a b v) := by
  rw [map_hTopC]; exact hHarmSpin_eq 𝔊

/-- **(3) is direct.** -/
theorem hHarmSpin_unique_hTopC {a b v : ℤ} {x₁ x₂ x₃ x₄ : HPoly A n} (h₁ : x₁ ∈ hMonSpin 𝔊 a b v)
    (h₂ : x₂ ∈ (hMonSpin 𝔊 (a - 1) b (v - 1)).map (hPolyDW 𝔊).hz)
    (h₃ : x₃ ∈ (hMonSpin 𝔊 a (b - 1) (v + 1)).map (hPolyDW 𝔊).hzDagger)
    (h₄ : x₄ ∈ (hMonSpin 𝔊 (a - 1) (b - 1) v).map (hTopC 𝔊 a b v))
    (h : x₁ + x₂ + x₃ + x₄ = 0) : x₁ = 0 ∧ x₂ = 0 ∧ x₃ = 0 ∧ x₄ = 0 := by
  rw [map_hTopC] at h₄; exact hHarmSpin_unique 𝔊 h₁ h₂ h₃ h₄ h

/-- **The formulae (4), corrected**: for `H ∈ H^{(v)}_{a,b}` with `c₁ = a − 1 + n − v ≠ 0`,
`c₂ = b − 1 + v ≠ 0`, `K = (1 + (c₁ Z Z† − c₂ Z† Z)/(c₁c₂(1 + c₁ + c₂)) ∂_Z∂_Z†) H`:
`M₄ = −∂_Z∂_Z† H/(c₁c₂(1 + c₁ + c₂)) ∈ M^{(v)}_{a−1,b−1}`, `M₁ = ∂_Z K/(1 + c₁) ∈ M^{(v−1)}_{a−1,b}`,
`M₂ = ∂_Z† K/(1 + c₂) ∈ M^{(v+1)}_{a,b−1}`, `M = (1 − Z∂_Z/(1 + c₁) − Z†∂_Z†/(1 + c₂)) K ∈
M^{(v)}_{a,b}` and `H = M + Z M₁ + Z† M₂ + (c₁ Z Z† − c₂ Z† Z) M₄`. -/
theorem hHarmSpin_formulae {a b v : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hv0 : 0 ≤ v) (hvn : v ≤ n)
    (hc₁ : (a : ℂ) - 1 + n - v ≠ 0) (hc₂ : (b : ℂ) - 1 + v ≠ 0) {H : HPoly A n}
    (hH : H ∈ hHarmSpin 𝔊 a b v) :
    let c₁ : ℂ := (a : ℂ) - 1 + n - v
    let c₂ : ℂ := (b : ℂ) - 1 + v
    let K := H + (c₁ * c₂ * (1 + c₁ + c₂))⁻¹ • hTopC 𝔊 a b v ((hPolyDW 𝔊).hDirac ((hPolyDW 𝔊).hDiracDagger H))
    (-(c₁ * c₂ * (1 + c₁ + c₂))⁻¹) • (hPolyDW 𝔊).hDirac ((hPolyDW 𝔊).hDiracDagger H) ∈ hMonSpin 𝔊 (a - 1) (b - 1) v ∧
      (1 + c₁)⁻¹ • (hPolyDW 𝔊).hDirac K ∈ hMonSpin 𝔊 (a - 1) b (v - 1) ∧
      (1 + c₂)⁻¹ • (hPolyDW 𝔊).hDiracDagger K ∈ hMonSpin 𝔊 a (b - 1) (v + 1) ∧
      K - (1 + c₁)⁻¹ • (hPolyDW 𝔊).hz ((hPolyDW 𝔊).hDirac K) - (1 + c₂)⁻¹ • (hPolyDW 𝔊).hzDagger ((hPolyDW 𝔊).hDiracDagger K) ∈
        hMonSpin 𝔊 a b v ∧
      H = (K - (1 + c₁)⁻¹ • (hPolyDW 𝔊).hz ((hPolyDW 𝔊).hDirac K) - (1 + c₂)⁻¹ • (hPolyDW 𝔊).hzDagger ((hPolyDW 𝔊).hDiracDagger K)) +
        (hPolyDW 𝔊).hz ((1 + c₁)⁻¹ • (hPolyDW 𝔊).hDirac K) + (hPolyDW 𝔊).hzDagger ((1 + c₂)⁻¹ • (hPolyDW 𝔊).hDiracDagger K) +
        hTopC 𝔊 a b v ((-(c₁ * c₂ * (1 + c₁ + c₂))⁻¹) • (hPolyDW 𝔊).hDirac ((hPolyDW 𝔊).hDiracDagger H)) := by
  intro c₁ c₂ K
  rw [hHarmSpin_eq_hTopC] at hH
  obtain ⟨y₁, hy₁, x₄, ⟨u, hu, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hH
  obtain ⟨y₂, hy₂, x₃, ⟨g₂, hg₂, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hy₁
  obtain ⟨M, hM, x₂, ⟨g₁, hg₁, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hy₂
  obtain ⟨-, hMD, hMDd⟩ := (mem_hMonSpin 𝔊).1 hM
  obtain ⟨z1, z1'⟩ := inv_smul_hDirac_hz 𝔊 hg₁ ha hvn
  obtain ⟨z2, z2'⟩ := inv_smul_hDiracDagger_hzDagger 𝔊 hg₂ hb hv0
  have hg₂D : (hPolyDW 𝔊).hDirac g₂ = 0 := ((mem_hMonSpin 𝔊).1 hg₂).2.1
  have hN : (1 : ℂ) + c₁ + c₂ = (a : ℂ) + b + n - 1 := by simp only [c₁, c₂]; ring
  -- `∂_Z∂_Z† H = −c₁ c₂ (1 + c₁ + c₂) u`
  obtain ⟨d1, -, -, -, -, -⟩ := hDirac_hz_hzDagger 𝔊 hu
  obtain ⟨-, ht, -⟩ := hTop_spec 𝔊 hu
  obtain ⟨-, t2, -⟩ := ht hc₂ hc₁
  have hTu : hTopC 𝔊 a b v u = (c₁ * c₂) • hTop 𝔊 a b v u := hTopC_apply hu
  have e₂ : (hPolyDW 𝔊).hDiracDagger ((hPolyDW 𝔊).hz g₁) = 0 := z1'
  have e3 : (hPolyDW 𝔊).hDiracDagger ((hPolyDW 𝔊).hzDagger g₂) = ((b : ℂ) + v) • g₂ := by
    obtain ⟨-, -, -, e4⟩ := hDirac_hz_of_hMon 𝔊 hg₂.1 (Module.End.mem_eigenspace_iff.1 hg₂.2)
    rw [e4]; congr 1; push_cast; ring
  have ez1 : (hPolyDW 𝔊).hDirac ((hPolyDW 𝔊).hz g₁) = ((a : ℂ) + n - v) • g₁ := by
    obtain ⟨e1, -, -, -⟩ := hDirac_hz_of_hMon 𝔊 hg₁.1 (Module.End.mem_eigenspace_iff.1 hg₁.2)
    rw [e1]; congr 1; push_cast; ring
  have hDDH : (hPolyDW 𝔊).hDirac ((hPolyDW 𝔊).hDiracDagger
      (M + (hPolyDW 𝔊).hz g₁ + (hPolyDW 𝔊).hzDagger g₂ + hTopC 𝔊 a b v u)) =
      (-(c₁ * c₂ * (1 + c₁ + c₂))) • u := by
    simp only [map_add]
    rw [hMDd, e₂, e3, hTu]
    simp only [map_smul, map_zero, smul_zero, t2, hg₂D, d1, zero_add, smul_smul]
    congr 1
    rw [hN]; simp only [c₁, c₂]; field_simp
  have hc : c₁ * c₂ * (1 + c₁ + c₂) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero hc₁ hc₂) ?_
    rw [hN]
    have h1 : a - 1 + n - v ≠ 0 := fun h0 => hc₁ (by exact_mod_cast h0)
    have h2 : b - 1 + v ≠ 0 := fun h0 => hc₂ (by exact_mod_cast h0)
    have : a + b + n - 1 ≠ 0 := by omega
    exact_mod_cast this
  have hM4 : (-(c₁ * c₂ * (1 + c₁ + c₂))⁻¹) •
      (hPolyDW 𝔊).hDirac ((hPolyDW 𝔊).hDiracDagger (M + (hPolyDW 𝔊).hz g₁ + (hPolyDW 𝔊).hzDagger g₂ + hTopC 𝔊 a b v u)) = u := by
    rw [hDDH, smul_smul, neg_mul_neg, inv_mul_cancel₀ hc, one_smul]
  have hK : K = M + (hPolyDW 𝔊).hz g₁ + (hPolyDW 𝔊).hzDagger g₂ := by
    simp only [K]
    rw [hDDH, map_smul, smul_smul, mul_neg, inv_mul_cancel₀ hc, neg_smul, one_smul]
    abel
  have hDK : (hPolyDW 𝔊).hDirac K = ((a : ℂ) + n - v) • g₁ := by
    rw [hK]; simp only [map_add]; rw [hMD, ez1, z2', zero_add, add_zero]
  have hDdK : (hPolyDW 𝔊).hDiracDagger K = ((b : ℂ) + v) • g₂ := by
    rw [hK]; simp only [map_add]; rw [hMDd, z1', e3, zero_add, zero_add]
  have h1c : 1 + c₁ = (a : ℂ) + n - v := by simp only [c₁]; ring
  have h2c : 1 + c₂ = (b : ℂ) + v := by simp only [c₂]; ring
  have hG1 : (1 + c₁)⁻¹ • (hPolyDW 𝔊).hDirac K = g₁ := by
    rw [hDK, smul_smul, h1c]
    by_cases h0 : (a : ℂ) + n - v = 0
    · have : a + n - v = 0 := by exact_mod_cast h0
      rw [eq_zero_of_hPolySpin 𝔊 (hMonSpin_le 𝔊 _ _ _ hg₁) (by omega), smul_zero]
    · rw [inv_mul_cancel₀ h0, one_smul]
  have hG2 : (1 + c₂)⁻¹ • (hPolyDW 𝔊).hDiracDagger K = g₂ := by
    rw [hDdK, smul_smul, h2c]
    by_cases h0 : (b : ℂ) + v = 0
    · have : b + v = 0 := by exact_mod_cast h0
      rw [eq_zero_of_hPolySpin 𝔊 (hMonSpin_le 𝔊 _ _ _ hg₂) (by omega), smul_zero]
    · rw [inv_mul_cancel₀ h0, one_smul]
  have hMK : K - (1 + c₁)⁻¹ • (hPolyDW 𝔊).hz ((hPolyDW 𝔊).hDirac K) - (1 + c₂)⁻¹ • (hPolyDW 𝔊).hzDagger ((hPolyDW 𝔊).hDiracDagger K) =
      M := by
    have e1 : (1 + c₁)⁻¹ • (hPolyDW 𝔊).hz ((hPolyDW 𝔊).hDirac K) = (hPolyDW 𝔊).hz g₁ := by
      rw [← hG1, map_smul]
    have e2 : (1 + c₂)⁻¹ • (hPolyDW 𝔊).hzDagger ((hPolyDW 𝔊).hDiracDagger K) =
        (hPolyDW 𝔊).hzDagger g₂ := by
      rw [← hG2, map_smul]
    rw [e1, e2, hK]; abel
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hM4]; exact hu
  · rw [hG1]; exact hg₁
  · rw [hG2]; exact hg₂
  · rw [hMK]; exact hM
  · rw [hMK, hG1, hG2, hM4]

end Split

/-! ## (5): the Hermitean Fischer decomposition -/

section Five

variable {A : Type*} [Ring A] [Algebra ℂ A] {n : ℕ} (𝔊 : CliffordGens A (n + n))

/-- **The pieces of (5)**: `(l, 0)` is `|Z|^{2l} M^{(v)}_{a−l,b−l}`, `(l, 1)` is
`|Z|^{2l} Z M^{(v−1)}_{a−l−1,b−l}`, `(l, 2)` is `|Z|^{2l} Z† M^{(v+1)}_{a−l,b−l−1}` and `(l, 3)` is
`|Z|^{2l} (c₁ Z Z† − c₂ Z† Z) M^{(v)}_{a−l−1,b−l−1}`, `c₁ = a − l − 1 + k`, `c₂ = b − l − 1 + n − k`
(`|Z|²` commutes with `Z`, `Z†`, so `|Z|^{2l} Z = Z |Z|^{2l}` as printed). -/
def fischerHPiece (a b v : ℤ) (x : ℕ × Fin 4) : Submodule ℂ (HPoly A n) :=
  ![(hMonSpin 𝔊 (a - x.1) (b - x.1) v).map ((hPolyDW 𝔊).hNormSq ^ x.1),
    (hMonSpin 𝔊 (a - x.1 - 1) (b - x.1) (v - 1)).map ((hPolyDW 𝔊).hNormSq ^ x.1 * (hPolyDW 𝔊).hz),
    (hMonSpin 𝔊 (a - x.1) (b - x.1 - 1) (v + 1)).map
      ((hPolyDW 𝔊).hNormSq ^ x.1 * (hPolyDW 𝔊).hzDagger),
    (hMonSpin 𝔊 (a - x.1 - 1) (b - x.1 - 1) v).map
      ((hPolyDW 𝔊).hNormSq ^ x.1 * hTopC 𝔊 (a - x.1) (b - x.1) v)] x.2

variable {𝔊}

theorem iSup_fin_four {α : Type*} [CompleteLattice α] (f : Fin 4 → α) :
    ⨆ i, f i = f 0 ⊔ f 1 ⊔ f 2 ⊔ f 3 := by
  refine le_antisymm (iSup_le fun i => ?_) (sup_le (sup_le (sup_le (le_iSup f 0) (le_iSup f 1))
    (le_iSup f 2)) (le_iSup f 3))
  fin_cases i
  · exact le_sup_left.trans (le_sup_left.trans le_sup_left)
  · exact le_sup_right.trans (le_sup_left.trans le_sup_left)
  · exact le_sup_right.trans le_sup_left
  · exact le_sup_right

theorem iSup_fischerHPiece_fiber (a b v : ℤ) (l : ℕ) :
    ⨆ i, fischerHPiece 𝔊 a b v (l, i) = radialPiece 𝔊 a b v l := by
  rw [iSup_fin_four, radialPiece, hHarmSpin_eq_hTopC, Submodule.map_sup, Submodule.map_sup,
    Submodule.map_sup, ← Submodule.map_comp, ← Submodule.map_comp, ← Submodule.map_comp]
  simp only [fischerHPiece, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Module.End.mul_eq_comp]
  rfl

theorem fischerHPiece_zero (a b v : ℤ) : fischerHPiece 𝔊 a b v (0, 0) = hMonSpin 𝔊 a b v := by
  simp [fischerHPiece, Module.End.one_eq_id]

/-- **The pieces of (5) other than `M^{(v)}_{a,b}` are built with a left factor `Z` or `Z†`.** -/
theorem fischerHPiece_le_hzRangeSpin {a b v : ℤ} {x : ℕ × Fin 4} (hx : x ≠ (0, 0)) :
    fischerHPiece 𝔊 a b v x ≤ hzRangeSpin 𝔊 a b v := by
  obtain ⟨l, i⟩ := x
  have mZ : ∀ y ∈ hPolySpin 𝔊 (a - 1) b (v - 1), (hPolyDW 𝔊).hz y ∈ hzRangeSpin 𝔊 a b v :=
    fun y hy => Submodule.mem_sup_left ⟨y, hy, rfl⟩
  have mZd : ∀ y ∈ hPolySpin 𝔊 a (b - 1) (v + 1), (hPolyDW 𝔊).hzDagger y ∈ hzRangeSpin 𝔊 a b v :=
    fun y hy => Submodule.mem_sup_right ⟨y, hy, rfl⟩
  have cz : ∀ y, ((hPolyDW 𝔊).hNormSq ^ l) ((hPolyDW 𝔊).hz y) =
      (hPolyDW 𝔊).hz (((hPolyDW 𝔊).hNormSq ^ l) y) := fun y => by
    rw [← mul_apply_eq_comp, ← hz_mul_hNormSq_pow, mul_apply_eq_comp]
  have czd : ∀ y, ((hPolyDW 𝔊).hNormSq ^ l) ((hPolyDW 𝔊).hzDagger y) =
      (hPolyDW 𝔊).hzDagger (((hPolyDW 𝔊).hNormSq ^ l) y) := fun y => by
    rw [← mul_apply_eq_comp, ← hzDagger_mul_hNormSq_pow, mul_apply_eq_comp]
  intro y hy
  fin_cases i
  · simp only [fischerHPiece, Fin.zero_eta, Matrix.cons_val_zero] at hy
    obtain ⟨m, hm, rfl⟩ := hy
    have hp := hMonSpin_le 𝔊 _ _ _ hm
    rcases l with _ | l
    · exact absurd rfl hx
    simp only [pow_succ', mul_apply_eq_comp, hNormSq_apply_eq]
    refine add_mem (mZ _ ?_) (mZd _ ?_)
    · exact mem_hPolySpin_of_eq 𝔊 (hzDagger_mem_hPolySpin 𝔊 (hNormSq_pow_mem_hPolySpin 𝔊 hp l))
        (by push_cast; ring) (by push_cast; ring) (by ring)
    · exact mem_hPolySpin_of_eq 𝔊 (hz_mem_hPolySpin 𝔊 (hNormSq_pow_mem_hPolySpin 𝔊 hp l))
        (by push_cast; ring) (by push_cast; ring) (by ring)
  · simp only [fischerHPiece, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero] at hy
    obtain ⟨m, hm, rfl⟩ := hy
    have hp := hMonSpin_le 𝔊 _ _ _ hm
    simp only [mul_apply_eq_comp, cz]
    exact mZ _ (mem_hPolySpin_of_eq 𝔊 (hNormSq_pow_mem_hPolySpin 𝔊 hp l) (by ring) (by ring) rfl)
  · simp only [fischerHPiece] at hy
    obtain ⟨m, hm, rfl⟩ := hy
    have hp := hMonSpin_le 𝔊 _ _ _ hm
    simp only [mul_apply_eq_comp, czd]
    exact mZd _ (mem_hPolySpin_of_eq 𝔊 (hNormSq_pow_mem_hPolySpin 𝔊 hp l) (by ring) (by ring) rfl)
  · simp only [fischerHPiece] at hy
    obtain ⟨m, hm, rfl⟩ := hy
    have hp := hMonSpin_le 𝔊 _ _ _ hm
    have h1 : ((hPolyDW 𝔊).hNormSq ^ l) ((hPolyDW 𝔊).hzDagger m) ∈ hPolySpin 𝔊 (a - 1) b (v - 1) :=
      mem_hPolySpin_of_eq 𝔊 (hNormSq_pow_mem_hPolySpin 𝔊 (hzDagger_mem_hPolySpin 𝔊 hp) l)
        (by ring) (by ring) (by ring)
    have h2 : ((hPolyDW 𝔊).hNormSq ^ l) ((hPolyDW 𝔊).hz m) ∈ hPolySpin 𝔊 a (b - 1) (v + 1) :=
      mem_hPolySpin_of_eq 𝔊 (hNormSq_pow_mem_hPolySpin 𝔊 (hz_mem_hPolySpin 𝔊 hp) l)
        (by ring) (by ring) (by ring)
    have e : ((hPolyDW 𝔊).hNormSq ^ l * hTopC 𝔊 (a - l) (b - l) v) m =
        (((a - l : ℤ) : ℂ) - 1 + n - v) •
            (hPolyDW 𝔊).hz (((hPolyDW 𝔊).hNormSq ^ l) ((hPolyDW 𝔊).hzDagger m)) -
          (((b - l : ℤ) : ℂ) - 1 + v) •
            (hPolyDW 𝔊).hzDagger (((hPolyDW 𝔊).hNormSq ^ l) ((hPolyDW 𝔊).hz m)) := by
      rw [mul_apply_eq_comp, hTopC, LinearMap.sub_apply, LinearMap.smul_apply,
        LinearMap.smul_apply, mul_apply_eq_comp, mul_apply_eq_comp, map_sub, map_smul, map_smul]
      simp only [cz, czd]
    rw [e]
    exact sub_mem (Submodule.smul_mem _ _ (mZ _ h1)) (Submodule.smul_mem _ _ (mZd _ h2))

theorem fischerHPiece_four_eq_zero (hn : 0 < n) {a b v : ℤ} {l : ℕ} {x : Fin 4 → HPoly A n}
    (hx : ∀ i, x i ∈ fischerHPiece 𝔊 a b v (l, i)) (h : x 0 + x 1 + x 2 + x 3 = 0) :
    ∀ i, x i = 0 := by
  have hinj : Function.Injective ((hPolyDW 𝔊).hNormSq ^ l) := by
    rw [FunLike.coe_pow_eq_iterate]; exact (hNormSq_hPolyDW_injective 𝔊 hn).iterate l
  obtain ⟨y₀, hy₀, e₀⟩ := hx 0
  obtain ⟨y₁, hy₁, e₁⟩ := hx 1
  obtain ⟨y₂, hy₂, e₂⟩ := hx 2
  obtain ⟨y₃, hy₃, e₃⟩ := hx 3
  simp only [mul_apply_eq_comp] at e₀ e₁ e₂ e₃
  have hsum : ((hPolyDW 𝔊).hNormSq ^ l) (y₀ + (hPolyDW 𝔊).hz y₁ + (hPolyDW 𝔊).hzDagger y₂ +
      hTopC 𝔊 (a - l) (b - l) v y₃) = ((hPolyDW 𝔊).hNormSq ^ l) 0 := by
    simp only [map_add, map_zero]; rw [e₀, e₁, e₂, e₃]; exact h
  obtain ⟨z₀, z₁, z₂, z₃⟩ := hHarmSpin_unique_hTopC hy₀
    (by rw [show a - l - 1 = a - l - 1 from rfl] at hy₁; exact ⟨y₁, by
      simpa only [sub_right_comm _ (1 : ℤ) (l : ℤ)] using hy₁, rfl⟩)
    ⟨y₂, by simpa only [sub_right_comm _ (1 : ℤ) (l : ℤ)] using hy₂, rfl⟩
    ⟨y₃, by simpa only [sub_right_comm _ (1 : ℤ) (l : ℤ)] using hy₃, rfl⟩ (hinj hsum)
  have x₀ : x 0 = 0 := by rw [← e₀, z₀, map_zero]
  have x₁ : x 1 = 0 := by rw [← e₁, z₁, map_zero]
  have x₂ : x 2 = 0 := by rw [← e₂, z₂, map_zero]
  have x₃ : x 3 = 0 := by rw [← e₃, z₃, map_zero]
  intro i
  fin_cases i
  exacts [x₀, x₁, x₂, x₃]

section Basis

variable [FiniteDimensional ℂ A] {ι : Type*} [Fintype ι] (bA : Module.Basis ι ℂ A)
include bA

/-- **(5)**: `P^{(v)}_{a,b} = ∑ₗ |Z|^{2l} (M + Z M + Z† M + (c₁ Z Z† − c₂ Z† Z) M)`, the sum. -/
theorem iSup_fischerHPiece (a b v : ℤ) : ⨆ x, fischerHPiece 𝔊 a b v x = hPolySpin 𝔊 a b v := by
  rw [iSup_prod]
  simp only [iSup_fischerHPiece_fiber]
  exact iSup_radialPiece bA a b v

/-- **(5) is direct** (`n ≥ 1`). -/
theorem iSupIndep_fischerHPiece (hn : 0 < n) (a b v : ℤ) :
    iSupIndep (fischerHPiece 𝔊 a b v) := by
  refine iSupIndep_of_fiber Prod.fst (iSupIndep_radialPiece (𝔊 := 𝔊) bA hn a b v)
    (fun x => ?_) (fun l => ?_)
  · rw [← iSup_fischerHPiece_fiber]; exact le_iSup (fun i => fischerHPiece 𝔊 a b v (x.1, i)) x.2
  have h4 : iSupIndep fun i : Fin 4 => fischerHPiece 𝔊 a b v (l, i) := by
    classical
    rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
    intro s w hw hs i hi
    set w' : Fin 4 → HPoly A n := fun j => if j ∈ s then w j else 0
    have hw' : ∀ j, w' j ∈ fischerHPiece 𝔊 a b v (l, j) := fun j => by
      simp only [w']; split_ifs with hj
      · exact hw j hj
      · exact zero_mem _
    have hsum : w' 0 + w' 1 + w' 2 + w' 3 = 0 := by
      rw [← Fin.sum_univ_four, ← hs]
      simp only [w', Finset.sum_ite_mem, Finset.univ_inter]
    have := fischerHPiece_four_eq_zero hn hw' hsum i
    simpa [w', hi] using this
  have hinj : Function.Injective fun x : {x : ℕ × Fin 4 // x.1 = l} => x.1.2 := by
    rintro ⟨⟨l₁, i₁⟩, h₁⟩ ⟨⟨l₂, i₂⟩, h₂⟩ h
    simp only at h₁ h₂ h
    subst h₁ h₂ h
    rfl
  convert h4.comp hinj using 1
  ext ⟨⟨l', i⟩, hl⟩ : 1
  simp only at hl
  subst hl
  rfl

end Basis

end Five

/-! ## The printed formulae of (4) -/

section Printed

variable {A : Type*} [Ring A] [Algebra ℂ A] {n : ℕ} {𝔊 : CliffordGens A (n + n)}

/-- `K = (1 + (c₁ Z Z† − c₂ Z† Z)/(c₁c₂(1 + c₁ + c₂)) ∂_Z∂_Z†) H` of (4). -/
def hFormK (𝔊 : CliffordGens A (n + n)) (a b v : ℤ) (H : HPoly A n) : HPoly A n :=
  H + ((((a : ℂ) - 1 + n - v) * ((b : ℂ) - 1 + v)) * (1 + ((a : ℂ) - 1 + n - v) + ((b : ℂ) - 1 + v)))⁻¹ •
    hTopC 𝔊 a b v ((hPolyDW 𝔊).hDirac ((hPolyDW 𝔊).hDiracDagger H))

/-- **The formulae (4), corrected**, with `K = hFormK 𝔊 a b v H`: `hHarmSpin_formulae` without
`let`. -/
theorem hHarmSpin_formulae_explicit {a b v : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hv0 : 0 ≤ v)
    (hvn : v ≤ n) (hc₁ : (a : ℂ) - 1 + n - v ≠ 0) (hc₂ : (b : ℂ) - 1 + v ≠ 0) {H : HPoly A n}
    (hH : H ∈ hHarmSpin 𝔊 a b v) :
    (-((((a : ℂ) - 1 + n - v) * ((b : ℂ) - 1 + v)) *
        (1 + ((a : ℂ) - 1 + n - v) + ((b : ℂ) - 1 + v)))⁻¹) •
        (hPolyDW 𝔊).hDirac ((hPolyDW 𝔊).hDiracDagger H) ∈ hMonSpin 𝔊 (a - 1) (b - 1) v ∧
      (1 + ((a : ℂ) - 1 + n - v))⁻¹ • (hPolyDW 𝔊).hDirac (hFormK 𝔊 a b v H) ∈
        hMonSpin 𝔊 (a - 1) b (v - 1) ∧
      (1 + ((b : ℂ) - 1 + v))⁻¹ • (hPolyDW 𝔊).hDiracDagger (hFormK 𝔊 a b v H) ∈
        hMonSpin 𝔊 a (b - 1) (v + 1) ∧
      hFormK 𝔊 a b v H -
          (1 + ((a : ℂ) - 1 + n - v))⁻¹ • (hPolyDW 𝔊).hz ((hPolyDW 𝔊).hDirac (hFormK 𝔊 a b v H)) -
          (1 + ((b : ℂ) - 1 + v))⁻¹ •
            (hPolyDW 𝔊).hzDagger ((hPolyDW 𝔊).hDiracDagger (hFormK 𝔊 a b v H)) ∈
        hMonSpin 𝔊 a b v ∧
      H = (hFormK 𝔊 a b v H -
          (1 + ((a : ℂ) - 1 + n - v))⁻¹ • (hPolyDW 𝔊).hz ((hPolyDW 𝔊).hDirac (hFormK 𝔊 a b v H)) -
          (1 + ((b : ℂ) - 1 + v))⁻¹ •
            (hPolyDW 𝔊).hzDagger ((hPolyDW 𝔊).hDiracDagger (hFormK 𝔊 a b v H))) +
        (hPolyDW 𝔊).hz ((1 + ((a : ℂ) - 1 + n - v))⁻¹ • (hPolyDW 𝔊).hDirac (hFormK 𝔊 a b v H)) +
        (hPolyDW 𝔊).hzDagger
          ((1 + ((b : ℂ) - 1 + v))⁻¹ • (hPolyDW 𝔊).hDiracDagger (hFormK 𝔊 a b v H)) +
        hTopC 𝔊 a b v ((-((((a : ℂ) - 1 + n - v) * ((b : ℂ) - 1 + v)) *
          (1 + ((a : ℂ) - 1 + n - v) + ((b : ℂ) - 1 + v)))⁻¹) •
            (hPolyDW 𝔊).hDirac ((hPolyDW 𝔊).hDiracDagger H)) :=
  hHarmSpin_formulae ha hb hv0 hvn hc₁ hc₂ hH

private theorem hFormK_of_hDiracDagger {a b v : ℤ} {H : HPoly A n} (h : (hPolyDW 𝔊).hDiracDagger H = 0) :
    hFormK 𝔊 a b v H = H := by
  rw [hFormK, h, map_zero, map_zero, smul_zero, add_zero]

private theorem hFormK_of_hDirac {a b v : ℤ} {H : HPoly A n} {g : HPoly A n}
    (h : (hPolyDW 𝔊).hDiracDagger H = g) (hg : (hPolyDW 𝔊).hDirac g = 0) :
    hFormK 𝔊 a b v H = H := by
  rw [hFormK, h, hg, map_zero, smul_zero, add_zero]

/-- **The printed `M_{a−l−1,b−l,k+1} = (1/c₁) ∂_Z K` fails**: for `n ≥ 3` and `g ≠ 0` in
`M^{(1)}_{0,0}`, `H = Z g ∈ H^{(2)}_{1,0}` has the component `g`, while `(1/c₁) ∂_Z K =
(n − 1)/(n − 2) g`. -/
theorem not_hFormula_one_printed (hn : 3 ≤ n) (hex : ∃ g ∈ hMonSpin 𝔊 0 0 1, g ≠ 0) :
    ¬ ∀ (a b v : ℤ) (H g : HPoly A n), H ∈ hHarmSpin 𝔊 a b v → (a : ℂ) - 1 + n - v ≠ 0 →
      (b : ℂ) - 1 + v ≠ 0 → g ∈ hMonSpin 𝔊 (a - 1) b (v - 1) → H = (hPolyDW 𝔊).hz g →
        ((a : ℂ) - 1 + n - v)⁻¹ • (hPolyDW 𝔊).hDirac (hFormK 𝔊 a b v H) = g := by
  intro h
  obtain ⟨g, hg, hg0⟩ := hex
  have hg' : g ∈ hMonSpin 𝔊 (1 - 1) 0 (2 - 1) := by simpa using hg
  obtain ⟨z1, z1'⟩ := inv_smul_hDirac_hz 𝔊 hg' (by norm_num) (by omega)
  have hH : (hPolyDW 𝔊).hz g ∈ hHarmSpin 𝔊 1 0 2 := by
    rw [hHarmSpin_eq_hTopC]
    exact Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_sup_right ⟨g, hg', rfl⟩))
  have hn' : ((n : ℂ) - 1) ≠ 0 := by
    have : ((n - 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    rwa [Nat.cast_sub (by omega), Nat.cast_one] at this
  have hn'' : ((n : ℂ) - 2) ≠ 0 := by
    have : ((n - 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    rwa [Nat.cast_sub (by omega), Nat.cast_two] at this
  have e := h 1 0 2 _ g hH (by push_cast; rw [show (1 : ℂ) - 1 + n - 2 = n - 2 by ring]; exact hn'') (by norm_num) hg' rfl
  rw [hFormK_of_hDiracDagger z1'] at e
  have hD : (hPolyDW 𝔊).hDirac ((hPolyDW 𝔊).hz g) = ((n : ℂ) - 1) • g := by
    obtain ⟨e1, -, -, -⟩ := hDirac_hz_of_hMon 𝔊 hg.1 (Module.End.mem_eigenspace_iff.1 hg.2)
    rw [e1]; push_cast; ring_nf
  rw [hD, smul_smul] at e
  apply hg0
  have e2 : ((((1 : ℤ) : ℂ) - 1 + n - ((2 : ℤ) : ℂ))⁻¹ * ((n : ℂ) - 1) - 1) • g = 0 := by
    linear_combination (norm := module) e
  refine (smul_eq_zero.1 e2).resolve_left ?_
  push_cast
  rw [show (1 : ℂ) - 1 + n - 2 = n - 2 by ring]
  intro h0
  rw [sub_eq_zero, inv_mul_eq_one₀ hn''] at h0
  exact absurd (by linear_combination h0 : (-1 : ℂ) = 0) (by norm_num)

/-- **The printed `M_{a−l,b−l−1,k−1} = (1/c₂) ∂_Z† K` fails**: for `n ≥ 3` and `g ≠ 0` in
`M^{(2)}_{0,0}`, `H = Z† g ∈ H^{(1)}_{0,1}` has the component `g`, while `(1/c₂) ∂_Z† K = 2g`. -/
theorem not_hFormula_two_printed (hn : 3 ≤ n) (hex : ∃ g ∈ hMonSpin 𝔊 0 0 2, g ≠ 0) :
    ¬ ∀ (a b v : ℤ) (H g : HPoly A n), H ∈ hHarmSpin 𝔊 a b v → (a : ℂ) - 1 + n - v ≠ 0 →
      (b : ℂ) - 1 + v ≠ 0 → g ∈ hMonSpin 𝔊 a (b - 1) (v + 1) → H = (hPolyDW 𝔊).hzDagger g →
        ((b : ℂ) - 1 + v)⁻¹ • (hPolyDW 𝔊).hDiracDagger (hFormK 𝔊 a b v H) = g := by
  intro h
  obtain ⟨g, hg, hg0⟩ := hex
  have hg' : g ∈ hMonSpin 𝔊 0 (1 - 1) (1 + 1) := by simpa using hg
  obtain ⟨z2, z2'⟩ := inv_smul_hDiracDagger_hzDagger 𝔊 hg' (by norm_num) (by norm_num)
  have hgD : (hPolyDW 𝔊).hDirac g = 0 := ((mem_hMonSpin 𝔊).1 hg').2.1
  have hH : (hPolyDW 𝔊).hzDagger g ∈ hHarmSpin 𝔊 0 1 1 := by
    rw [hHarmSpin_eq_hTopC]
    exact Submodule.mem_sup_left (Submodule.mem_sup_right ⟨g, hg', rfl⟩)
  have hn'' : ((n : ℂ) - 2) ≠ 0 := by
    have : ((n - 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    rwa [Nat.cast_sub (by omega), Nat.cast_two] at this
  have hDd : (hPolyDW 𝔊).hDiracDagger ((hPolyDW 𝔊).hzDagger g) = (2 : ℂ) • g := by
    obtain ⟨-, -, -, e4⟩ := hDirac_hz_of_hMon 𝔊 hg.1 (Module.End.mem_eigenspace_iff.1 hg.2)
    rw [e4]; push_cast; norm_num
  have e := h 0 1 1 _ g hH (by push_cast; rw [show (0 : ℂ) - 1 + n - 1 = n - 2 by ring]; exact hn'') (by norm_num) hg' rfl
  rw [hFormK_of_hDirac hDd (by rw [map_smul, hgD, smul_zero]), hDd, smul_smul] at e
  apply hg0
  have e2 : ((((1 : ℤ) : ℂ) - 1 + ((1 : ℤ) : ℂ))⁻¹ * 2 - 1) • g = 0 := by
    linear_combination (norm := module) e
  refine (smul_eq_zero.1 e2).resolve_left ?_
  norm_num

/-- **The printed (4), `M = (1 − (1/c₁) Z Z† − (1/c₂) ∂_Z∂_Z†) K`, fails**: for `n ≥ 3` and
`g ≠ 0` in `M^{(1)}_{0,0}`, `H = Z g ∈ H^{(2)}_{1,0}` has `h`-monogenic component `0`, while
the printed operator gives `Z g − (1/c₁) Z Z† Z g ≠ 0`. -/
theorem not_hFormula_four_printed (hn : 3 ≤ n) (hex : ∃ g ∈ hMonSpin 𝔊 0 0 1, g ≠ 0) :
    ¬ ∀ (a b v : ℤ) (H g : HPoly A n), H ∈ hHarmSpin 𝔊 a b v → (a : ℂ) - 1 + n - v ≠ 0 →
      (b : ℂ) - 1 + v ≠ 0 → g ∈ hMonSpin 𝔊 (a - 1) b (v - 1) → H = (hPolyDW 𝔊).hz g →
        hFormK 𝔊 a b v H - ((a : ℂ) - 1 + n - v)⁻¹ •
            (hPolyDW 𝔊).hz ((hPolyDW 𝔊).hzDagger (hFormK 𝔊 a b v H)) -
          ((b : ℂ) - 1 + v)⁻¹ •
            (hPolyDW 𝔊).hDirac ((hPolyDW 𝔊).hDiracDagger (hFormK 𝔊 a b v H)) = 0 := by
  intro h
  obtain ⟨g, hg, hg0⟩ := hex
  have hg' : g ∈ hMonSpin 𝔊 (1 - 1) 0 (2 - 1) := by simpa using hg
  obtain ⟨z1, z1'⟩ := inv_smul_hDirac_hz 𝔊 hg' (by norm_num) (by omega)
  have hH : (hPolyDW 𝔊).hz g ∈ hHarmSpin 𝔊 1 0 2 := by
    rw [hHarmSpin_eq_hTopC]
    exact Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_sup_right ⟨g, hg', rfl⟩))
  have hn'' : ((n : ℂ) - 2) ≠ 0 := by
    have : ((n - 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    rwa [Nat.cast_sub (by omega), Nat.cast_two] at this
  have e := h 1 0 2 _ g hH (by push_cast; rw [show (1 : ℂ) - 1 + n - 2 = n - 2 by ring]; exact hn'') (by norm_num) hg' rfl
  rw [hFormK_of_hDiracDagger z1', z1', map_zero, smul_zero, sub_zero] at e
  -- `Z g ∈ P_{1,0}` and `Z Z† Z g ∈ P_{2,1}`
  have hp := (mem_hPolySpin 𝔊).1 (hMonSpin_le 𝔊 _ _ _ hg')
  have h1 : (hPolyDW 𝔊).hz g ∈ hPolyHom A n 1 0 := by
    simpa using hz_mem_hPolyHom 𝔊 hp.1
  have h2 : (hPolyDW 𝔊).hz ((hPolyDW 𝔊).hzDagger ((hPolyDW 𝔊).hz g)) ∈ hPolyHom A n 2 1 := by
    simpa using hz_mem_hPolyHom 𝔊 (hzDagger_mem_hPolyHom 𝔊 h1)
  have hz0 : (hPolyDW 𝔊).hz g = 0 := by
    refine Submodule.disjoint_def.1 (disjoint_hPolyHom (k := 1) (l := 0) (k' := 2) (l' := 1)
      (by simp)) _ h1 ?_
    rw [sub_eq_zero.1 e]
    exact Submodule.smul_mem _ _ h2
  apply hg0
  have := z1
  rw [hz0, map_zero, smul_zero] at this
  exact this.symm

end Printed

end ClassicalAnalysis
