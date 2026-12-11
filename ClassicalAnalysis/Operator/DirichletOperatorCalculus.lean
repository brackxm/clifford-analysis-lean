/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import Mathlib.Analysis.Complex.Basic

/-!
# The operator calculus of a Dirac operator on a bounded domain and its Dirichlet problems

The Clifford-free skeleton of R. Abreu Blaya, J. Bory Reyes, F. Brackx, H. De Schepper,
T. Moreno García and F. Sommen, *Dirichlet type problems in Hermitian Clifford analysis*
[ABBDeSMS14], §§3–4. The paper works in the Sobolev spaces `W₂ᵏ(Ω)` of circulant matrix functions
on a bounded smooth domain `Ω ⊂ ℝ²ⁿ` and their trace spaces `W₂^{k−½}(Γ)`, with the matrix Dirac
operator `𝒟`, the Teodorescu transform `T_Ω`, the Cauchy integral `C_Γ`, the trace `tr_Γ` and the
Hilbert transform `H_Γ`; it quotes their analytic properties (its Theorems 1–4 and Remark, from
Gürlebeck–Sprössig and Michlin–Prößdorf) and derives everything else from them by operator
algebra. `DirichletCalculus` records exactly those quoted properties, with the paper's constant
`c = (−1)^{n(n+1)/2}(2i)ⁿ`, and this file proves the paper's own statements from them:

* the operators `P⁺ = tr C`, `P⁻ = −tr⁻ C` (`pPlus`, `pMinus`): `P⁺ + P⁻ = c`, `P^± P^∓ = 0`,
  `(P^±)² = c P^±`, `im P^± = ker P^∓`;
* Proposition 1 (`inf_ker_eq_bot`), Proposition 2 (`ker_sup_eq`, `ip_ker_dirac_eq_zero`,
  `mem_diracImage_iff`): `W^k = (W^k ∩ ker 𝒟) ⊕ 𝒟(W̊¹ ∩ W^{k+1})`, orthogonal for the pairing; the
  projections `P`, `Q` (`bergman`, `bergmanCompl`);
* Proposition 3 (`tr_T_eq_zero_iff`): `tr T F = 0 ⟺ F ∈ im Q`;
* Theorem 5 (`exists_solution_iff`, `solution_unique`, `solution_eq`): the first-order problem
  `𝒟Ξ = F`, `tr Ξ = G` is solvable iff `P⁻G = tr T F`, and then `Ξ = c⁻¹(C G + T F)`;
* the second-order problems (7)–(8), (9)–(10) and Theorem 6 (`dirichlet2_solution`,
  `dirichlet2_unique`): `Ξ = c⁻¹(C G + T P 𝒟 H) + c⁻² T Q T F`;
* Proposition 4 (`bijOn_trTC`): `tr T C` maps `W^{k+½}(Γ) ∩ im P⁺` bijectively onto
  `W^{k+3/2}(Γ) ∩ im P⁻`;
* Theorem 7 (`bergman_eq`): `P = C (tr T C)⁻¹ tr T` on `W^k`, `k ≥ 1`;
* the printed normalizations refuted for `c ≠ 1` (`pPlus_add_pMinus_printed`,
  `solution_printed`, `dirichlet2_printed`).

The index conventions: `W k` is `W₂ᵏ(Ω)`, `Wb k` is `W₂^{k−½}(Γ)` (so `Wb (k + 1)` is
`W₂^{k+½}(Γ)`); the elements of `V` are the paper's matrix functions on `Ω` (distributions, so that
`𝒟` and `Δ` are everywhere defined), those of `B` the ones on `Γ`; `σ` is the swap
`[[g₁, g₂], [g₂, g₁]] ↦ [[g₂, g₁], [g₁, g₂]]`, through which `4𝒟² = σΔ` (`(𝒟)† = σ𝒟`), the
identity the Hermitean layer proves for the matrix Dirac operator on distributions.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

namespace ClassicalAnalysis

open Function Set

/-- **The operator calculus of [ABBDeSMS14, §3]**: the Sobolev scale `W k` (`W₂ᵏ(Ω)`) and the trace
scale `Wb k` (`W₂^{k−½}(Γ)`), the Dirac operator `D`, the Laplacian `Δ` and the swap `σ` with
`4D² = σΔ`, the Teodorescu transform `T`, the Cauchy integral `C`, the trace `tr` and the exterior
trace `trExt = tr⁻ C` of the Cauchy integral, the Hilbert transform `H`, the constant `c` and a
pairing `ip` (the `CM²ˣ²`-valued `⟨U, V⟩ = ∫_Ω U† V dW`), with the properties the paper quotes:
the mapping properties of its Remark (§3) and of the trace, the Borel–Pompeiu formula (Theorem 2),
the inversion `D T = c` (Theorem 3), the monogenicity of the Cauchy integral, the
Plemelj–Sokhotski formulae (Theorem 4), `H² = 1`, Stokes' formula against a function with
vanishing trace (Theorem 1), the definiteness of the pairing, and the Dirichlet problem for the
Laplacian (uniqueness in `W₂¹`, existence in `W̊₂¹ ∩ W₂^{k+1}`). -/
structure DirichletCalculus (V B M : Type*) [AddCommGroup V] [Module ℂ V]
    [AddCommGroup B] [Module ℂ B] [AddCommGroup M] where
  /-- `W₂ᵏ(Ω)`. -/
  W : ℕ → Submodule ℂ V
  /-- `W₂^{k−½}(Γ)`. -/
  Wb : ℕ → Submodule ℂ B
  /-- The Dirac operator `𝒟_{(Z,Z†)}`. -/
  D : V →ₗ[ℂ] V
  /-- The Laplacian `Δ = diag(Δ₂ₙ, Δ₂ₙ)`. -/
  Δ : V →ₗ[ℂ] V
  /-- The swap of the two entries of a circulant matrix. -/
  σ : V →ₗ[ℂ] V
  /-- The Teodorescu transform `T_Ω`. -/
  T : V →ₗ[ℂ] V
  /-- The Cauchy integral `C_Γ` in `Ω`. -/
  C : B →ₗ[ℂ] V
  /-- The trace `tr_Γ`. -/
  tr : V →ₗ[ℂ] B
  /-- The exterior trace of the Cauchy integral, `g ↦ tr⁻_Γ C_Γ g`. -/
  trExt : B →ₗ[ℂ] B
  /-- The Hilbert transform `H_Γ`. -/
  H : B →ₗ[ℂ] B
  /-- The constant `(−1)^{n(n+1)/2}(2i)ⁿ`. -/
  c : ℂ
  /-- The pairing `⟨U, V⟩ = ∫_Ω U† V dW`. -/
  ip : V →+ V →+ M
  c_ne_zero : c ≠ 0
  W_succ_le : ∀ k, W (k + 1) ≤ W k
  σ_σ : ∀ u, σ (σ u) = u
  four_D_D : ∀ u, (4 : ℂ) • D (D u) = σ (Δ u)
  D_mem : ∀ k, ∀ u ∈ W (k + 1), D u ∈ W k
  T_mem : ∀ k, ∀ u ∈ W k, T u ∈ W (k + 1)
  C_mem : ∀ k, ∀ g ∈ Wb (k + 1), C g ∈ W (k + 1)
  tr_mem : ∀ k, ∀ u ∈ W (k + 1), tr u ∈ Wb (k + 1)
  exists_tr : ∀ k, ∀ g ∈ Wb (k + 1), ∃ u ∈ W (k + 1), tr u = g
  borelPompeiu : ∀ u ∈ W 1, C (tr u) + T (D u) = c • u
  D_T : ∀ u ∈ W 0, D (T u) = c • u
  D_C : ∀ g ∈ Wb 1, D (C g) = 0
  tr_C : ∀ g ∈ Wb 1, tr (C g) = c • ((1 / 2 : ℂ) • g + (1 / 2 : ℂ) • H g)
  trExt_eq : ∀ g ∈ Wb 1, trExt g = c • (-(1 / 2 : ℂ) • g + (1 / 2 : ℂ) • H g)
  H_H : ∀ g, H (H g) = g
  green : ∀ u ∈ W 0, D u = 0 → ∀ s ∈ W 1, tr s = 0 → ip u (D s) = 0
  ip_self : ∀ u ∈ W 0, ip u u = 0 → u = 0
  laplace_unique : ∀ u ∈ W 1, tr u = 0 → Δ u = 0 → u = 0
  laplace_exists : ∀ k, ∀ u ∈ W k, ∃ z ∈ W (k + 1), tr z = 0 ∧ Δ z = (4 : ℂ) • σ (D u)

namespace DirichletCalculus

variable {V B M : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup B] [Module ℂ B]
  [AddCommGroup M] (S : DirichletCalculus V B M)

/-! ## The scales -/

private theorem W_le {k l : ℕ} (h : k ≤ l) : S.W l ≤ S.W k := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact (S.W_succ_le _).trans ih

private theorem mem_W_of_le {k l : ℕ} (h : k ≤ l) {u : V} (hu : u ∈ S.W l) : u ∈ S.W k := S.W_le h hu

/-! ## The Dirichlet problem for `𝒟²` -/

/-- `𝒟²u = 0` and `tr u = 0` force `u = 0` for `u ∈ W₂¹(Ω)` ([ABBDeSMS14, proof of Theorem 6]:
`𝒟²Ξ = 0` implies `ΔΞ = 0`). -/
private theorem eq_zero_of_D_D {u : V} (hu : u ∈ S.W 1) (htr : S.tr u = 0) (hD : S.D (S.D u) = 0) :
    u = 0 := by
  refine S.laplace_unique u hu htr ?_
  have h := S.four_D_D u
  rw [hD, smul_zero] at h
  rw [← S.σ_σ (S.Δ u), ← h, map_zero]

/-- The Dirichlet problem `𝒟²z = 𝒟u`, `tr z = 0` is solvable in `W̊₂¹ ∩ W₂^{k+1}`. -/
private theorem exists_D_D_eq {k : ℕ} {u : V} (hu : u ∈ S.W k) :
    ∃ z ∈ S.W (k + 1), S.tr z = 0 ∧ S.D (S.D z) = S.D u := by
  obtain ⟨z, hz, htr, hΔ⟩ := S.laplace_exists k u hu
  refine ⟨z, hz, htr, ?_⟩
  have h := S.four_D_D z
  rw [hΔ, map_smul, S.σ_σ] at h
  exact smul_right_injective V (by norm_num : (4 : ℂ) ≠ 0) h

/-! ## The projections `P^±` ([ABBDeSMS14, §3.1, p. 7]) -/

/-- `P⁺ = c(½ + ½H)`, which is `tr_Γ C_Γ` (`pPlus_eq`). -/
def pPlus : B →ₗ[ℂ] B := S.c • ((1 / 2 : ℂ) • LinearMap.id + (1 / 2 : ℂ) • S.H)

/-- `P⁻ = c(½ − ½H)`, which is `−tr⁻_Γ C_Γ` (`pMinus_eq`). -/
def pMinus : B →ₗ[ℂ] B := S.c • ((1 / 2 : ℂ) • LinearMap.id - (1 / 2 : ℂ) • S.H)

private theorem pPlus_apply (g : B) : S.pPlus g = S.c • ((1 / 2 : ℂ) • g + (1 / 2 : ℂ) • S.H g) := rfl

private theorem pMinus_apply (g : B) : S.pMinus g = S.c • ((1 / 2 : ℂ) • g - (1 / 2 : ℂ) • S.H g) := rfl

theorem pPlus_eq {g : B} (hg : g ∈ S.Wb 1) : S.pPlus g = S.tr (S.C g) := (S.tr_C g hg).symm

theorem pMinus_eq {g : B} (hg : g ∈ S.Wb 1) : S.pMinus g = -S.trExt g := by
  rw [S.trExt_eq g hg, pMinus_apply, ← smul_neg]
  congr 1
  rw [neg_add, neg_smul, neg_neg, sub_eq_add_neg, add_comm, ← neg_smul]

/-- **`P⁺ + P⁻ = c`**. -/
theorem pPlus_add_pMinus (g : B) : S.pPlus g + S.pMinus g = S.c • g := by
  rw [pPlus_apply, pMinus_apply, ← smul_add]
  congr 1
  rw [add_add_sub_cancel, ← add_smul]
  norm_num

theorem pPlus_pMinus (g : B) : S.pPlus (S.pMinus g) = 0 := by
  simp only [pPlus_apply, pMinus_apply, map_smul, map_sub, S.H_H]
  module

theorem pMinus_pPlus (g : B) : S.pMinus (S.pPlus g) = 0 := by
  simp only [pPlus_apply, pMinus_apply, map_smul, map_add, S.H_H]
  module

/-- **`(P⁺)² = c P⁺`**. -/
theorem pPlus_pPlus (g : B) : S.pPlus (S.pPlus g) = S.c • S.pPlus g := by
  have h := congrArg S.pPlus (S.pPlus_add_pMinus g)
  rw [map_add, pPlus_pMinus, add_zero, map_smul] at h
  exact h

/-- **`(P⁻)² = c P⁻`**. -/
theorem pMinus_pMinus (g : B) : S.pMinus (S.pMinus g) = S.c • S.pMinus g := by
  have h := congrArg S.pMinus (S.pPlus_add_pMinus g)
  rw [map_add, pMinus_pPlus, zero_add, map_smul] at h
  exact h

/-- `im P⁺ = ker P⁻`. -/
theorem mem_range_pPlus {g : B} : g ∈ LinearMap.range S.pPlus ↔ S.pMinus g = 0 := by
  constructor
  · rintro ⟨h, rfl⟩; exact S.pMinus_pPlus h
  · intro hg
    refine ⟨S.c⁻¹ • g, ?_⟩
    have h := S.pPlus_add_pMinus (S.c⁻¹ • g)
    rw [map_smul S.pMinus, hg, smul_zero, add_zero, smul_smul, mul_inv_cancel₀ S.c_ne_zero,
      one_smul] at h
    exact h

/-- `im P⁻ = ker P⁺`. -/
theorem mem_range_pMinus {g : B} : g ∈ LinearMap.range S.pMinus ↔ S.pPlus g = 0 := by
  constructor
  · rintro ⟨h, rfl⟩; exact S.pPlus_pMinus h
  · intro hg
    refine ⟨S.c⁻¹ • g, ?_⟩
    have h := S.pPlus_add_pMinus (S.c⁻¹ • g)
    rw [map_smul S.pPlus, hg, smul_zero, zero_add, smul_smul, mul_inv_cancel₀ S.c_ne_zero,
      one_smul] at h
    exact h

/-- **[ABBDeSMS14, §3.1, p. 7] as printed fails**: with `c ≠ 1`, `P⁺ + P⁻ = I` holds only at `0`. -/
private theorem pPlus_add_pMinus_printed (hc : S.c ≠ 1) {g : B} (h : S.pPlus g + S.pMinus g = g) :
    g = 0 := by
  rw [pPlus_add_pMinus] at h
  have : (S.c - 1) • g = 0 := by rw [sub_smul, h, one_smul, sub_self]
  exact (smul_eq_zero_iff_right (sub_ne_zero.2 hc)).1 this

/-- **[ABBDeSMS14, §3.1, p. 7] as printed fails**: with `c ≠ 1`, `(P⁺)² = P⁺` holds only where
`P⁺` vanishes. -/
private theorem pPlus_pPlus_printed (hc : S.c ≠ 1) {g : B} (h : S.pPlus (S.pPlus g) = S.pPlus g) :
    S.pPlus g = 0 := by
  rw [pPlus_pPlus] at h
  have : (S.c - 1) • S.pPlus g = 0 := by rw [sub_smul, h, one_smul, sub_self]
  exact (smul_eq_zero_iff_right (sub_ne_zero.2 hc)).1 this

/-! ## Cauchy's formula ([ABBDeSMS14, Corollary 1]) -/

/-- **Corollary 1**: `C_Γ tr G = c G` for `G ∈ W₂¹(Ω) ∩ ker 𝒟`. -/
private theorem C_tr_of_D_eq_zero {u : V} (hu : u ∈ S.W 1) (hD : S.D u = 0) : S.C (S.tr u) = S.c • u := by
  have h := S.borelPompeiu u hu
  rwa [hD, map_zero, add_zero] at h

private theorem tr_mem_one {u : V} (hu : u ∈ S.W 1) : S.tr u ∈ S.Wb 1 := S.tr_mem 0 u hu

/-- The trace of a monogenic `G ∈ W₂¹(Ω)` lies in `im P⁺`. -/
private theorem pMinus_tr_of_D_eq_zero {u : V} (hu : u ∈ S.W 1) (hD : S.D u = 0) :
    S.pMinus (S.tr u) = 0 := by
  have h := S.pPlus_add_pMinus (S.tr u)
  rw [S.pPlus_eq (S.tr_mem_one hu), S.C_tr_of_D_eq_zero hu hD, map_smul] at h
  exact (add_eq_left.1 h)

/-- A `C_Γ g` with vanishing trace vanishes. -/
private theorem C_eq_zero_of_pPlus {g : B} (hg : g ∈ S.Wb 1) (h : S.pPlus g = 0) : S.C g = 0 := by
  have hC : S.C g ∈ S.W 1 := S.C_mem 0 g hg
  have := S.C_tr_of_D_eq_zero hC (S.D_C g hg)
  rw [← S.pPlus_eq hg, h, map_zero] at this
  exact (smul_eq_zero_iff_right S.c_ne_zero).1 this.symm

/-- The trace of `T u` lies in `im P⁻`: `P⁺ tr T u = 0`. -/
private theorem pPlus_tr_T {u : V} (hu : u ∈ S.W 0) : S.pPlus (S.tr (S.T u)) = 0 := by
  have hT : S.T u ∈ S.W 1 := S.T_mem 0 u hu
  have h := S.borelPompeiu _ hT
  rw [S.D_T u hu, map_smul, add_eq_right] at h
  have h1 : S.tr (S.T u) ∈ S.Wb 1 := S.tr_mem_one hT
  rw [S.pPlus_eq h1, h, map_zero]

/-! ## The orthogonal decomposition ([ABBDeSMS14, §3.2]) -/

/-- `W₂ᵏ(Ω) ∩ ker 𝒟`. -/
def kerW (k : ℕ) : Submodule ℂ V := S.W k ⊓ LinearMap.ker S.D

/-- `𝒟(W̊₂¹(Ω) ∩ W₂^{k+1}(Ω))`. -/
def diracImage (k : ℕ) : Submodule ℂ V := (S.W (k + 1) ⊓ LinearMap.ker S.tr).map S.D

private theorem mem_kerW {k : ℕ} {u : V} : u ∈ S.kerW k ↔ u ∈ S.W k ∧ S.D u = 0 := Iff.rfl

private theorem mem_diracImage {k : ℕ} {u : V} :
    u ∈ S.diracImage k ↔ ∃ v ∈ S.W (k + 1), S.tr v = 0 ∧ S.D v = u := by
  simp [diracImage, and_assoc]

private theorem diracImage_le_W (k : ℕ) : S.diracImage k ≤ S.W k := by
  intro u hu
  obtain ⟨v, hv, -, rfl⟩ := S.mem_diracImage.1 hu
  exact S.D_mem k v hv

private theorem kerW_anti {k l : ℕ} (h : k ≤ l) : S.kerW l ≤ S.kerW k :=
  inf_le_inf_right _ (S.W_le h)

private theorem diracImage_anti {k l : ℕ} (h : k ≤ l) : S.diracImage l ≤ S.diracImage k :=
  Submodule.map_mono (inf_le_inf_right _ (S.W_le (by omega)))

/-- **[ABBDeSMS14, Proposition 1], p. 7**:
`(W₂ᵏ(Ω) ∩ ker 𝒟) ∩ 𝒟(W̊₂¹(Ω) ∩ W₂^{k+1}(Ω)) = {0}`. -/
theorem inf_ker_eq_bot (k : ℕ) : S.kerW k ⊓ S.diracImage k = ⊥ := by
  rw [eq_bot_iff]
  rintro u ⟨⟨-, hDu⟩, hu⟩
  obtain ⟨v, hv, htr, rfl⟩ := S.mem_diracImage.1 hu
  have hv0 : v = 0 := S.eq_zero_of_D_D (S.mem_W_of_le (by omega) hv) htr hDu
  simp [hv0]

/-- **[ABBDeSMS14, Proposition 2], p. 7, the sum**:
`W₂ᵏ(Ω) = (W₂ᵏ(Ω) ∩ ker 𝒟) + 𝒟(W̊₂¹(Ω) ∩ W₂^{k+1}(Ω))`. -/
theorem exists_decomp {k : ℕ} {u : V} (hu : u ∈ S.W k) :
    ∃ a ∈ S.kerW k, ∃ b ∈ S.diracImage k, u = a + b := by
  obtain ⟨z, hz, htr, hDD⟩ := S.exists_D_D_eq hu
  have hb : S.D z ∈ S.diracImage k := S.mem_diracImage.2 ⟨z, hz, htr, rfl⟩
  refine ⟨u - S.D z, ⟨Submodule.sub_mem _ hu (S.diracImage_le_W k hb), ?_⟩, S.D z, hb,
    (sub_add_cancel _ _).symm⟩
  simp [LinearMap.mem_ker, map_sub, hDD]

theorem ker_sup_eq (k : ℕ) : S.kerW k ⊔ S.diracImage k = S.W k := by
  apply le_antisymm (sup_le inf_le_left (S.diracImage_le_W k))
  intro u hu
  obtain ⟨a, ha, b, hb, rfl⟩ := S.exists_decomp hu
  exact Submodule.add_mem_sup ha hb

/-- **[ABBDeSMS14, Proposition 2], p. 7, the orthogonality**: `⟨U, 𝒟S⟩ = 0` for `U ∈ ker 𝒟`,
`S ∈ W̊₂¹(Ω) ∩ W₂^{k+1}(Ω)`. -/
theorem ip_ker_dirac_eq_zero {k : ℕ} {a b : V} (ha : a ∈ S.kerW k) (hb : b ∈ S.diracImage k) :
    S.ip a b = 0 := by
  obtain ⟨v, hv, htr, rfl⟩ := S.mem_diracImage.1 hb
  exact S.green a (S.mem_W_of_le (Nat.zero_le k) ha.1) ha.2 v
    (S.mem_W_of_le (by omega) hv) htr

/-- **[ABBDeSMS14, Proposition 2], p. 7, the complement**: `𝒟(W̊₂¹(Ω) ∩ W₂^{k+1}(Ω))` is the
orthogonal complement of `W₂ᵏ(Ω) ∩ ker 𝒟` in `W₂ᵏ(Ω)`. -/
theorem mem_diracImage_iff {k : ℕ} {u : V} :
    u ∈ S.diracImage k ↔ u ∈ S.W k ∧ ∀ a ∈ S.kerW k, S.ip a u = 0 := by
  refine ⟨fun hu => ⟨S.diracImage_le_W k hu, fun a ha => S.ip_ker_dirac_eq_zero ha hu⟩, ?_⟩
  rintro ⟨hu, horth⟩
  obtain ⟨a, ha, b, hb, rfl⟩ := S.exists_decomp hu
  have h := horth a ha
  rw [map_add, S.ip_ker_dirac_eq_zero ha hb, add_zero] at h
  rw [S.ip_self a (S.mem_W_of_le (Nat.zero_le k) ha.1) h, zero_add]
  exact hb

/-- The decomposition is unique. -/
private theorem decomp_unique {k : ℕ} {a a' b b' : V} (ha : a ∈ S.kerW k) (ha' : a' ∈ S.kerW k)
    (hb : b ∈ S.diracImage k) (hb' : b' ∈ S.diracImage k) (h : a + b = a' + b') : a = a' := by
  have hm : a - a' ∈ S.kerW k ⊓ S.diracImage k := by
    refine ⟨Submodule.sub_mem _ ha ha', ?_⟩
    have : a - a' = b' - b := by rw [sub_eq_sub_iff_add_eq_add, h, add_comm]
    rw [this]; exact Submodule.sub_mem _ hb' hb
  rw [S.inf_ker_eq_bot k, Submodule.mem_bot, sub_eq_zero] at hm
  exact hm

open Classical in
/-- **The projection `P`** onto `W₂⁰(Ω) ∩ ker 𝒟` along `𝒟 W̊₂¹(Ω)` (the Hermitean Bergman
projection of [ABBDeSMS14, §3.2]), `0` off `L₂(Ω)`. -/
def bergman (u : V) : V :=
  if h : u ∈ S.W 0 then (S.exists_decomp h).choose else 0

/-- **The projection `Q = I − P`**. -/
def bergmanCompl (u : V) : V := u - S.bergman u

private theorem bergman_spec {u : V} (hu : u ∈ S.W 0) :
    S.bergman u ∈ S.kerW 0 ∧ S.bergmanCompl u ∈ S.diracImage 0 := by
  have e : S.bergman u = (S.exists_decomp hu).choose := by simp [bergman, hu]
  obtain ⟨ha, b, hb, hub⟩ := (S.exists_decomp hu).choose_spec
  refine ⟨e ▸ ha, ?_⟩
  have : S.bergmanCompl u = b := by
    rw [bergmanCompl, e]; nth_rw 1 [hub]; abel
  rw [this]; exact hb

/-- `P u` is the kernel part of any decomposition of `u`. -/
private theorem bergman_eq_of {k : ℕ} {u a : V} (hu : u ∈ S.W k) (ha : a ∈ S.kerW k)
    (hb : u - a ∈ S.diracImage k) : S.bergman u = a := by
  have hu0 : u ∈ S.W 0 := S.mem_W_of_le (Nat.zero_le k) hu
  obtain ⟨h1, h2⟩ := S.bergman_spec hu0
  exact S.decomp_unique h1 (S.kerW_anti (Nat.zero_le k) ha) h2
    (S.diracImage_anti (Nat.zero_le k) hb) (by simp [bergmanCompl])

/-- `P` and `Q` keep `W₂ᵏ(Ω)`: `P u ∈ W₂ᵏ(Ω) ∩ ker 𝒟`, `Q u ∈ 𝒟(W̊₂¹(Ω) ∩ W₂^{k+1}(Ω))`. -/
theorem bergman_mem {k : ℕ} {u : V} (hu : u ∈ S.W k) :
    S.bergman u ∈ S.kerW k ∧ S.bergmanCompl u ∈ S.diracImage k := by
  obtain ⟨a, ha, b, hb, rfl⟩ := S.exists_decomp hu
  have hP : S.bergman (a + b) = a := S.bergman_eq_of hu ha (by simpa using hb)
  refine ⟨by rw [hP]; exact ha, ?_⟩
  simpa [bergmanCompl, hP] using hb

theorem bergman_add_compl (u : V) : S.bergman u + S.bergmanCompl u = u := by
  simp [bergmanCompl]

private theorem D_bergman {u : V} (hu : u ∈ S.W 0) : S.D (S.bergman u) = 0 := (S.bergman_spec hu).1.2

/-! ## Proposition 3 -/

/-- `tr T F = 0` for `F ∈ 𝒟(W̊₂¹(Ω) ∩ W₂^{k+1}(Ω))`. -/
private theorem tr_T_of_mem_diracImage {k : ℕ} {u : V} (hu : u ∈ S.diracImage k) :
    S.tr (S.T u) = 0 := by
  obtain ⟨v, hv, htr, rfl⟩ := S.mem_diracImage.1 hu
  have h := S.borelPompeiu v (S.mem_W_of_le (by omega) hv)
  rw [htr, map_zero, zero_add] at h
  rw [h, map_smul, htr, smul_zero]

/-- **[ABBDeSMS14, Proposition 3], p. 9**: for `F ∈ L₂(Ω)`, `tr_Γ T_Ω F = 0` iff `F ∈ im Q`. -/
theorem tr_T_eq_zero_iff {u : V} (hu : u ∈ S.W 0) : S.tr (S.T u) = 0 ↔ u ∈ S.diracImage 0 := by
  refine ⟨fun h => ?_, S.tr_T_of_mem_diracImage⟩
  obtain ⟨hP, hQ⟩ := S.bergman_spec hu
  have hQ0 := S.tr_T_of_mem_diracImage hQ
  have hP0 : S.tr (S.T (S.bergman u)) = 0 := by
    have := congrArg (fun v => S.tr (S.T v)) (S.bergman_add_compl u)
    simp only [map_add, hQ0, add_zero] at this
    rw [this, h]
  have hTP : S.T (S.bergman u) ∈ S.W 1 := S.T_mem 0 _ hP.1
  have hTP0 : S.T (S.bergman u) = 0 := S.eq_zero_of_D_D hTP hP0 (by
    rw [S.D_T _ hP.1, map_smul, hP.2, smul_zero])
  have hPu : S.bergman u = 0 := by
    have := S.D_T _ hP.1
    rw [hTP0, map_zero] at this
    exact (smul_eq_zero_iff_right S.c_ne_zero).1 this.symm
  have : u = S.bergmanCompl u := by simp [bergmanCompl, hPu]
  rw [this]; exact hQ

/-! ## Theorem 5: the first-order problem (2)–(3) -/

/-- **[ABBDeSMS14, Theorem 5], p. 10, uniqueness**: two solutions in `W₂¹(Ω)` of `𝒟Ξ = F`,
`tr Ξ = G` agree. -/
theorem solution_unique {Ξ₁ Ξ₂ F : V} {G : B} (h₁ : Ξ₁ ∈ S.W 1) (h₂ : Ξ₂ ∈ S.W 1)
    (hD₁ : S.D Ξ₁ = F) (hD₂ : S.D Ξ₂ = F) (ht₁ : S.tr Ξ₁ = G) (ht₂ : S.tr Ξ₂ = G) : Ξ₁ = Ξ₂ := by
  have h := S.borelPompeiu (Ξ₁ - Ξ₂) (Submodule.sub_mem _ h₁ h₂)
  simp only [map_sub, hD₁, hD₂, ht₁, ht₂, sub_self, map_zero, add_zero] at h
  exact sub_eq_zero.1 ((smul_eq_zero_iff_right S.c_ne_zero).1 h.symm)

/-- **[ABBDeSMS14, Theorem 5], p. 10, the representation**: a solution in `W₂¹(Ω)` is
`Ξ = c⁻¹(C_Γ G + T_Ω F)`. -/
theorem solution_eq {Ξ F : V} {G : B} (hΞ : Ξ ∈ S.W 1) (hD : S.D Ξ = F) (ht : S.tr Ξ = G) :
    Ξ = S.c⁻¹ • (S.C G + S.T F) := by
  rw [← ht, ← hD, S.borelPompeiu Ξ hΞ, smul_smul, inv_mul_cancel₀ S.c_ne_zero, one_smul]

/-- **[ABBDeSMS14, Theorem 5], p. 10**: for `F ∈ W₂ᵏ(Ω)`, `G ∈ W₂^{k−½}(Γ)`, `k ≥ 1`, the problem
`𝒟Ξ = F` in `Ω`, `Ξ = G` on `Γ` has a solution in `W₂¹(Ω)` iff `P⁻_Γ G = tr_Γ T_Ω F` (6); the
solution is `c⁻¹(C_Γ G + T_Ω F) ∈ W₂ᵏ(Ω)`. -/
theorem exists_solution_iff {k : ℕ} {F : V} {G : B} (hF : F ∈ S.W (k + 1))
    (hG : G ∈ S.Wb (k + 1)) :
    (∃ Ξ ∈ S.W 1, S.D Ξ = F ∧ S.tr Ξ = G) ↔ S.pMinus G = S.tr (S.T F) := by
  have hG1 : G ∈ S.Wb 1 := by
    obtain ⟨u, hu, rfl⟩ := S.exists_tr k G hG
    exact S.tr_mem_one (S.mem_W_of_le (by omega) hu)
  have hF0 : F ∈ S.W 0 := S.mem_W_of_le (Nat.zero_le _) hF
  constructor
  · rintro ⟨Ξ, hΞ, hD, ht⟩
    have h := S.borelPompeiu Ξ hΞ
    rw [hD, ht] at h
    have h2 := congrArg S.tr h
    rw [map_add, map_smul, ht, ← S.pPlus_eq hG1, ← S.pPlus_add_pMinus G] at h2
    exact (add_left_cancel h2).symm
  · intro h6
    refine ⟨S.c⁻¹ • (S.C G + S.T F), ?_, ?_, ?_⟩
    · exact Submodule.smul_mem _ _ (Submodule.add_mem _ (S.C_mem 0 G hG1) (S.T_mem 0 F hF0))
    · rw [map_smul, map_add, S.D_C G hG1, zero_add, S.D_T F hF0, smul_smul,
        inv_mul_cancel₀ S.c_ne_zero, one_smul]
    · rw [map_smul, map_add, ← S.pPlus_eq hG1, ← h6, S.pPlus_add_pMinus, smul_smul,
        inv_mul_cancel₀ S.c_ne_zero, one_smul]

/-- The solution of Theorem 5 lies in `W₂ᵏ(Ω)`. -/
theorem solution_mem {k : ℕ} {Ξ F : V} {G : B} (hΞ : Ξ ∈ S.W 1) (hD : S.D Ξ = F)
    (ht : S.tr Ξ = G) (hF : F ∈ S.W (k + 1)) (hG : G ∈ S.Wb (k + 1)) : Ξ ∈ S.W (k + 1) := by
  rw [S.solution_eq hΞ hD ht]
  exact Submodule.smul_mem _ _ (Submodule.add_mem _ (S.C_mem k G hG)
    (S.W_succ_le _ (S.T_mem _ F hF)))

/-- The solution of Theorem 5 lies in `W₂^{k+1}(Ω)` iff `G ∈ W₂^{k+½}(Γ)`. -/
theorem solution_mem_succ_iff {k : ℕ} {Ξ F : V} {G : B} (hΞ : Ξ ∈ S.W 1) (hD : S.D Ξ = F)
    (ht : S.tr Ξ = G) (hF : F ∈ S.W (k + 1)) :
    Ξ ∈ S.W (k + 2) ↔ G ∈ S.Wb (k + 2) := by
  constructor
  · intro h; rw [← ht]; exact S.tr_mem _ _ h
  · intro hG
    rw [S.solution_eq hΞ hD ht]
    exact Submodule.smul_mem _ _ (Submodule.add_mem _ (S.C_mem _ G hG) (S.T_mem _ F hF))

/-- **[ABBDeSMS14, Theorem 5], p. 10, as printed fails**: with `c ≠ 1`, the printed representation
`Ξ = C_Γ G + T_Ω F` holds only for the zero solution. -/
theorem solution_printed (hc : S.c ≠ 1) {Ξ F : V} {G : B} (hΞ : Ξ ∈ S.W 1) (hD : S.D Ξ = F)
    (ht : S.tr Ξ = G) (h : Ξ = S.C G + S.T F) : Ξ = 0 := by
  have h2 := S.borelPompeiu Ξ hΞ
  rw [hD, ht, ← h] at h2
  have : (S.c - 1) • Ξ = 0 := by rw [sub_smul, ← h2, one_smul, sub_self]
  exact (smul_eq_zero_iff_right (sub_ne_zero.2 hc)).1 this

/-! ## The second-order problems (7)–(10) and Theorem 6 -/

/-- `𝒟²(T Q T F) = c²F`. -/
private theorem D_D_TQT {F : V} (hF : F ∈ S.W 0) :
    S.D (S.D (S.T (S.bergmanCompl (S.T F)))) = S.c ^ 2 • F := by
  have hTF : S.T F ∈ S.W 0 := S.mem_W_of_le (Nat.zero_le 1) (S.T_mem 0 F hF)
  have hQ : S.bergmanCompl (S.T F) ∈ S.W 0 := S.diracImage_le_W 0 (S.bergman_spec hTF).2
  rw [S.D_T _ hQ, map_smul, bergmanCompl, map_sub, S.D_bergman hTF, sub_zero, S.D_T F hF,
    smul_smul, sq]

/-- **[ABBDeSMS14, (7)–(8)], pp. 10–11**: for `F ∈ W₂ᵏ(Ω)`, `Ξ = c⁻² T_Ω Q T_Ω F ∈ W₂^{k+2}(Ω)`
solves `𝒟²Ξ = F` in `Ω`, `Ξ = 0` on `Γ`. -/
theorem dirichlet2_zero {k : ℕ} {F : V} (hF : F ∈ S.W k) :
    (S.c⁻¹) ^ 2 • S.T (S.bergmanCompl (S.T F)) ∈ S.W (k + 2) ∧
      S.tr ((S.c⁻¹) ^ 2 • S.T (S.bergmanCompl (S.T F))) = 0 ∧
      S.D (S.D ((S.c⁻¹) ^ 2 • S.T (S.bergmanCompl (S.T F)))) = F := by
  have hF0 : F ∈ S.W 0 := S.mem_W_of_le (Nat.zero_le k) hF
  have hTF : S.T F ∈ S.W (k + 1) := S.T_mem k F hF
  have hQ := (S.bergman_mem hTF).2
  refine ⟨Submodule.smul_mem _ _ (S.T_mem _ _ (S.diracImage_le_W _ hQ)), ?_, ?_⟩
  · rw [map_smul, S.tr_T_of_mem_diracImage hQ, smul_zero]
  · rw [map_smul, map_smul, S.D_D_TQT hF0, smul_smul, ← mul_pow,
      inv_mul_cancel₀ S.c_ne_zero, one_pow, one_smul]

/-- **[ABBDeSMS14, (7)–(8)], p. 11, as printed fails**: with `c² ≠ 1`, `𝒟²(T_Ω Q T_Ω F) = F` only
for `F = 0`. -/
theorem dirichlet2_zero_printed (hc : S.c ^ 2 ≠ 1) {F : V} (hF : F ∈ S.W 0)
    (h : S.D (S.D (S.T (S.bergmanCompl (S.T F)))) = F) : F = 0 := by
  rw [S.D_D_TQT hF] at h
  have : (S.c ^ 2 - 1) • F = 0 := by rw [sub_smul, h, one_smul, sub_self]
  exact (smul_eq_zero_iff_right (sub_ne_zero.2 hc)).1 this

/-- **[ABBDeSMS14, (9)–(10)], p. 11**: for `G ∈ W₂^{k+3/2}(Γ)` and an extension `H ∈ W₂^{k+2}(Ω)`,
`tr H = G`, `Ξ = c⁻¹(C_Γ G + T_Ω P 𝒟H) ∈ W₂^{k+2}(Ω)` solves `𝒟²Ξ = 0` in `Ω`, `Ξ = G` on `Γ`. -/
theorem dirichlet2_boundary {k : ℕ} {G : B} {Hx : V} (hH : Hx ∈ S.W (k + 2))
    (htr : S.tr Hx = G) :
    S.c⁻¹ • (S.C G + S.T (S.bergman (S.D Hx))) ∈ S.W (k + 2) ∧
      S.tr (S.c⁻¹ • (S.C G + S.T (S.bergman (S.D Hx)))) = G ∧
      S.D (S.D (S.c⁻¹ • (S.C G + S.T (S.bergman (S.D Hx))))) = 0 := by
  have hG : G ∈ S.Wb (k + 2) := htr ▸ S.tr_mem _ _ hH
  have hG1 : G ∈ S.Wb 1 := htr ▸ S.tr_mem_one (S.mem_W_of_le (by omega) hH)
  have hDH : S.D Hx ∈ S.W (k + 1) := S.D_mem _ _ hH
  have hDH0 : S.D Hx ∈ S.W 0 := S.mem_W_of_le (Nat.zero_le _) hDH
  obtain ⟨hP, hQ⟩ := S.bergman_mem hDH
  have hP0 : S.bergman (S.D Hx) ∈ S.W 0 := S.mem_W_of_le (Nat.zero_le _) hP.1
  refine ⟨Submodule.smul_mem _ _ (Submodule.add_mem _ (S.C_mem _ G hG) (S.T_mem _ _ hP.1)),
    ?_, ?_⟩
  · -- `c⁻¹(C G + T P 𝒟H) − H = −c⁻¹ T Q 𝒟H`, whose trace vanishes (Proposition 3)
    have hBP := S.borelPompeiu Hx (S.mem_W_of_le (by omega) hH)
    rw [htr] at hBP
    have key : S.c⁻¹ • (S.C G + S.T (S.bergman (S.D Hx))) =
        Hx - S.c⁻¹ • S.T (S.bergmanCompl (S.D Hx)) := by
      rw [bergmanCompl, map_sub, eq_sub_of_add_eq hBP, smul_add, smul_sub, smul_sub, smul_smul,
        inv_mul_cancel₀ S.c_ne_zero, one_smul]
      abel
    rw [key, map_sub, map_smul, S.tr_T_of_mem_diracImage hQ, smul_zero, sub_zero, htr]
  · rw [map_smul, map_smul, map_add, map_add, S.D_C G hG1, S.D_T _ hP0, map_zero, map_smul,
      hP.2, smul_zero, zero_add, smul_zero]

/-- **[ABBDeSMS14, Theorem 6], p. 12, existence**: for `F ∈ W₂ᵏ(Ω)`, `G ∈ W₂^{k+3/2}(Γ)` and a
`W₂^{k+2}(Ω)`-extension `H` of `G`,
`Ξ = c⁻¹(C_Γ G + T_Ω P 𝒟H) + c⁻² T_Ω Q T_Ω F ∈ W₂^{k+2}(Ω)` solves `𝒟²Ξ = F` in `Ω`, `Ξ = G` on `Γ`. -/
theorem dirichlet2_solution {k : ℕ} {F : V} {G : B} {Hx : V} (hF : F ∈ S.W k)
    (hH : Hx ∈ S.W (k + 2)) (htr : S.tr Hx = G) :
    S.c⁻¹ • (S.C G + S.T (S.bergman (S.D Hx))) + (S.c⁻¹) ^ 2 • S.T (S.bergmanCompl (S.T F)) ∈
        S.W (k + 2) ∧
      S.tr (S.c⁻¹ • (S.C G + S.T (S.bergman (S.D Hx))) +
        (S.c⁻¹) ^ 2 • S.T (S.bergmanCompl (S.T F))) = G ∧
      S.D (S.D (S.c⁻¹ • (S.C G + S.T (S.bergman (S.D Hx))) +
        (S.c⁻¹) ^ 2 • S.T (S.bergmanCompl (S.T F)))) = F := by
  obtain ⟨h1, h2, h3⟩ := S.dirichlet2_boundary hH htr
  obtain ⟨h4, h5, h6⟩ := S.dirichlet2_zero hF
  exact ⟨Submodule.add_mem _ h1 h4, by rw [map_add, h2, h5, add_zero],
    by rw [map_add, map_add, h3, h6, zero_add]⟩

/-- **[ABBDeSMS14, Theorem 6], p. 12, uniqueness**: two solutions in `W₂¹(Ω)` of `𝒟²Ξ = F`,
`tr Ξ = G` agree. -/
theorem dirichlet2_unique {Ξ₁ Ξ₂ F : V} {G : B} (h₁ : Ξ₁ ∈ S.W 1) (h₂ : Ξ₂ ∈ S.W 1)
    (hD₁ : S.D (S.D Ξ₁) = F) (hD₂ : S.D (S.D Ξ₂) = F) (ht₁ : S.tr Ξ₁ = G) (ht₂ : S.tr Ξ₂ = G) :
    Ξ₁ = Ξ₂ :=
  sub_eq_zero.1 (S.eq_zero_of_D_D (Submodule.sub_mem _ h₁ h₂) (by rw [map_sub, ht₁, ht₂, sub_self])
    (by rw [map_sub, map_sub, hD₁, hD₂, sub_self]))

/-- **[ABBDeSMS14, Theorem 6], p. 12, as printed fails**: with `c² ≠ 1`,
`Ξ = C_Γ G + T_Ω P 𝒟H + T_Ω Q T_Ω F` solves `𝒟²Ξ = F` only for `F = 0`. -/
theorem dirichlet2_printed (hc : S.c ^ 2 ≠ 1) {k : ℕ} {F : V} {G : B} {Hx : V} (hF : F ∈ S.W k)
    (hH : Hx ∈ S.W (k + 2)) (htr : S.tr Hx = G)
    (h : S.D (S.D (S.C G + S.T (S.bergman (S.D Hx)) + S.T (S.bergmanCompl (S.T F)))) = F) :
    F = 0 := by
  obtain ⟨-, -, h3⟩ := S.dirichlet2_boundary hH htr
  rw [map_smul, map_smul] at h3
  have h3' := (smul_eq_zero_iff_right (inv_ne_zero S.c_ne_zero)).1 h3
  rw [map_add, map_add, h3', zero_add] at h
  exact S.dirichlet2_zero_printed hc (S.mem_W_of_le (Nat.zero_le k) hF) h

/-! ## Proposition 4 and Theorem 7 -/

/-- `tr_Γ T_Ω C_Γ`. -/
def trTC (g : B) : B := S.tr (S.T (S.C g))

/-- `W₂^{k+½}(Γ) ∩ im P⁺`. -/
def plusSpace (k : ℕ) : Set B := {g | g ∈ S.Wb (k + 1) ∧ g ∈ LinearMap.range S.pPlus}

/-- `W₂^{k+3/2}(Γ) ∩ im P⁻`. -/
def minusSpace (k : ℕ) : Set B := {g | g ∈ S.Wb (k + 2) ∧ g ∈ LinearMap.range S.pMinus}

private theorem Wb_one_of {k : ℕ} {g : B} (hg : g ∈ S.Wb (k + 1)) : g ∈ S.Wb 1 := by
  obtain ⟨u, hu, rfl⟩ := S.exists_tr k g hg
  exact S.tr_mem_one (S.mem_W_of_le (by omega) hu)

private theorem trTC_mem {k : ℕ} {g : B} (hg : g ∈ S.Wb (k + 1)) : S.trTC g ∈ S.minusSpace k := by
  have hC : S.C g ∈ S.W (k + 1) := S.C_mem k g hg
  have hT : S.T (S.C g) ∈ S.W (k + 2) := S.T_mem _ _ hC
  exact ⟨S.tr_mem _ _ hT, S.mem_range_pMinus.2
    (S.pPlus_tr_T (S.mem_W_of_le (Nat.zero_le _) hC))⟩

private theorem trTC_injOn (k : ℕ) : InjOn S.trTC (S.plusSpace k) := by
  intro g hg g' hg' h
  have hg1 := S.Wb_one_of hg.1
  have hg1' := S.Wb_one_of hg'.1
  set e := g - g'
  have he1 : e ∈ S.Wb 1 := Submodule.sub_mem _ hg1 hg1'
  have heP : S.pMinus e = 0 := by
    rw [map_sub, S.mem_range_pPlus.1 hg.2, S.mem_range_pPlus.1 hg'.2, sub_self]
  have htr : S.trTC e = 0 := by simp only [trTC, e, map_sub]; exact sub_eq_zero.2 h
  have hC : S.C e ∈ S.W 1 := S.C_mem 0 e he1
  have hT : S.T (S.C e) ∈ S.W 1 := S.mem_W_of_le (by omega) (S.T_mem _ _ hC)
  have hT0 : S.T (S.C e) = 0 := S.eq_zero_of_D_D hT htr (by
    rw [S.D_T _ (S.mem_W_of_le (Nat.zero_le _) hC), map_smul, S.D_C e he1, smul_zero])
  have hC0 : S.C e = 0 := by
    have := S.D_T _ (S.mem_W_of_le (Nat.zero_le _) hC)
    rw [hT0, map_zero] at this
    exact (smul_eq_zero_iff_right S.c_ne_zero).1 this.symm
  have hPp : S.pPlus e = 0 := by rw [S.pPlus_eq he1, hC0, map_zero]
  have := S.pPlus_add_pMinus e
  rw [hPp, heP, add_zero] at this
  exact sub_eq_zero.1 ((smul_eq_zero_iff_right S.c_ne_zero).1 this.symm)

private theorem trTC_surjOn (k : ℕ) : SurjOn S.trTC (S.plusSpace k) (S.minusSpace k) := by
  rintro v ⟨hv, hvm⟩
  have hv1 : v ∈ S.Wb 1 := S.Wb_one_of hv
  have hPv : S.pPlus v = 0 := S.mem_range_pMinus.1 hvm
  obtain ⟨Hx, hH, htr⟩ := S.exists_tr (k + 1) v hv
  have hDH : S.D Hx ∈ S.W (k + 1) := S.D_mem _ _ hH
  obtain ⟨hP, -⟩ := S.bergman_mem hDH
  set K := S.bergman (S.D Hx)
  have hK1 : K ∈ S.W 1 := S.mem_W_of_le (by omega) hP.1
  have hK0 : K ∈ S.W 0 := S.mem_W_of_le (Nat.zero_le _) hP.1
  -- `Ξ = c⁻¹ T P 𝒟H` has trace `v` (the solution of (9)–(10) with `C_Γ v = 0`)
  obtain ⟨-, htrΞ, -⟩ := S.dirichlet2_boundary hH htr
  rw [S.C_eq_zero_of_pPlus hv1 hPv, zero_add] at htrΞ
  refine ⟨(S.c⁻¹) ^ 2 • S.tr K, ⟨Submodule.smul_mem _ _ (S.tr_mem _ _ hP.1), ?_⟩, ?_⟩
  · rw [S.mem_range_pPlus, map_smul, S.pMinus_tr_of_D_eq_zero hK1 hP.2, smul_zero]
  · rw [trTC, map_smul, S.C_tr_of_D_eq_zero hK1 hP.2, smul_smul, map_smul, map_smul, ← htrΞ,
      map_smul, sq, mul_assoc, inv_mul_cancel₀ S.c_ne_zero, mul_one]

/-- **[ABBDeSMS14, Proposition 4], p. 12**: `tr_Γ T_Ω C_Γ` maps `W₂^{k+½}(Γ) ∩ im P⁺_Γ`
bijectively onto `W₂^{k+3/2}(Γ) ∩ im P⁻_Γ` (it is linear). -/
theorem bijOn_trTC (k : ℕ) : BijOn S.trTC (S.plusSpace k) (S.minusSpace k) :=
  ⟨fun _ hg => S.trTC_mem hg.1, S.trTC_injOn k, S.trTC_surjOn k⟩

open Classical in
/-- `(tr_Γ T_Ω C_Γ)⁻¹ : W₂^{k+3/2}(Γ) ∩ im P⁻ → W₂^{k+½}(Γ) ∩ im P⁺`. -/
def trTCInv (k : ℕ) (v : B) : B := invFunOn S.trTC (S.plusSpace k) v

private theorem trTCInv_spec {k : ℕ} {v : B} (hv : v ∈ S.minusSpace k) :
    S.trTCInv k v ∈ S.plusSpace k ∧ S.trTC (S.trTCInv k v) = v :=
  ⟨invFunOn_mem (S.trTC_surjOn k hv), invFunOn_eq (S.trTC_surjOn k hv)⟩

/-- **[ABBDeSMS14, Theorem 7], p. 13**: for `Ξ ∈ W₂ᵏ(Ω)`, `k ≥ 1`,
`P[Ξ] = C_Γ (tr_Γ T_Ω C_Γ)⁻¹ tr_Γ T_Ω [Ξ] ∈ W₂ᵏ(Ω)` and
`Q[Ξ] = (I − C_Γ (tr_Γ T_Ω C_Γ)⁻¹ tr_Γ T_Ω)[Ξ] ∈ W₂ᵏ(Ω)`. -/
theorem bergman_eq {k : ℕ} {u : V} (hu : u ∈ S.W (k + 1)) :
    S.bergman u = S.C (S.trTCInv k (S.tr (S.T u))) ∧
      S.bergmanCompl u = u - S.C (S.trTCInv k (S.tr (S.T u))) ∧
      S.C (S.trTCInv k (S.tr (S.T u))) ∈ S.W (k + 1) := by
  have hu0 : u ∈ S.W 0 := S.mem_W_of_le (Nat.zero_le _) hu
  have hTu : S.T u ∈ S.W (k + 2) := S.T_mem _ _ hu
  have hv : S.tr (S.T u) ∈ S.minusSpace k :=
    ⟨S.tr_mem _ _ hTu, S.mem_range_pMinus.2 (S.pPlus_tr_T hu0)⟩
  obtain ⟨⟨hg, -⟩, hgv⟩ := S.trTCInv_spec hv
  set g := S.trTCInv k (S.tr (S.T u))
  have hg1 := S.Wb_one_of hg
  have hCg : S.C g ∈ S.W (k + 1) := S.C_mem k g hg
  have hP : S.bergman u = S.C g := by
    refine S.bergman_eq_of hu ⟨hCg, S.D_C g hg1⟩ ?_
    have hm : u - S.C g ∈ S.W 0 :=
      Submodule.sub_mem _ hu0 (S.mem_W_of_le (Nat.zero_le _) hCg)
    have h0 := (S.tr_T_eq_zero_iff hm).1 (by rw [map_sub, map_sub, ← trTC, hgv, sub_self])
    exact (S.mem_diracImage_iff.2 ⟨Submodule.sub_mem _ hu hCg, fun a ha =>
      (S.mem_diracImage_iff.1 h0).2 a (S.kerW_anti (Nat.zero_le _) ha)⟩)
  exact ⟨hP, by rw [bergmanCompl, hP], hCg⟩

end DirichletCalculus

namespace DirichletCalculus

/-! ## A model -/

/-- **A model of the hypotheses**, with any constant `c ≠ 0`: `V = ℂ`, `B = 0`, `D = 1`, `T = c`,
`Δ = 4`, `σ = 1`, `C = 0`, `tr = 0`, `⟨u, v⟩ = uv`. It shows the hypotheses consistent with
`c ≠ 1`, where the printed normalizations fail (`model_solution_ne_printed`). -/
def model (c : ℂ) (hc : c ≠ 0) : DirichletCalculus ℂ Unit ℂ where
  W _ := ⊤
  Wb _ := ⊤
  D := LinearMap.id
  Δ := (4 : ℂ) • LinearMap.id
  σ := LinearMap.id
  T := c • LinearMap.id
  C := 0
  tr := 0
  trExt := 0
  H := 0
  c := c
  ip := AddMonoidHom.mul
  c_ne_zero := hc
  W_succ_le _ := le_rfl
  σ_σ _ := rfl
  four_D_D _ := rfl
  D_mem _ _ _ := trivial
  T_mem _ _ _ := trivial
  C_mem _ _ _ := trivial
  tr_mem _ _ _ := trivial
  exists_tr _ _ _ := ⟨0, trivial, Subsingleton.elim _ _⟩
  borelPompeiu u _ := by simp
  D_T u _ := by simp
  D_C _ _ := by simp
  tr_C _ _ := Subsingleton.elim _ _
  trExt_eq _ _ := Subsingleton.elim _ _
  H_H _ := Subsingleton.elim _ _
  green u _ hu _ _ _ := by simp_all
  ip_self u _ h := by simpa using h
  laplace_unique u _ _ h := by simpa using h
  laplace_exists _ u _ := ⟨u, trivial, Subsingleton.elim _ _, by simp⟩

/-- In the model with `c ≠ 1` the problem `𝒟Ξ = 1`, `tr Ξ = 0` has the solution `Ξ = 1`, and the
printed representation `C_Γ G + T_Ω F = c` is not it. -/
theorem model_solution_ne_printed {c : ℂ} (hc : c ≠ 0) (hc1 : c ≠ 1) :
    ((1 : ℂ) ∈ (model c hc).W 1 ∧ (model c hc).D 1 = 1 ∧ (model c hc).tr 1 = 0) ∧
      (1 : ℂ) ≠ (model c hc).C 0 + (model c hc).T 1 := by
  refine ⟨⟨trivial, rfl, rfl⟩, ?_⟩
  simp only [model, LinearMap.zero_apply, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul,
    mul_one, zero_add]
  exact fun h => hc1 h.symm

end DirichletCalculus

end ClassicalAnalysis
