/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.DiracWeyl.HermitianSpinorAppell
public import Mathlib.LinearAlgebra.TensorProduct.Pi

/-!
# The monomial bases of `M^{n,0}_{0,b}` and `M^{n,n}_{a,0}`

[BDeSL15, Proposition 7], its first two items: for a vacuum `I` with a projection `ρ` onto the
spinors (`SpinVacuum`),

* `monZero_basis` — `M^{n,0}_{0,b}` has the basis `z̲ᶜ^k I`, `|k| = b`: the values of its polynomials
  are killed by every `𝔣ⱼ`, hence multiples of `I`;
* `monTop_basis` — `M^{n,n}_{a,0}` has the basis `z^k 𝔣†_top`, `|k| = a`, `𝔣†_top = 𝔣_n† ⋯ 𝔣₁† I`
  the spinor of the only chain `ν = (n, n − 1, …, 1)` (`spNu` of the only pattern of
  `SGTP k (k + 1) 0 0`): the values are killed by every `𝔣ⱼ†`, so lie in `S^n`, one-dimensional by
  Remark 4.

Clifford-free. See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MvPolynomial TensorProduct

namespace ClassicalAnalysis

variable {A : Type*} [Ring A] [Algebra ℂ A]

/-- **An `A`-valued polynomial whose values satisfy finitely many linear conditions, under which a
vector is a multiple of `T`, is `p ⊗ T`**, by the flatness of `ℂ[z, zᶜ]`. -/
theorem exists_eq_tmul_of_ker {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : ι → A →ₗ[ℂ] A) (T : A) (hT : ∀ v, (∀ i, g i v = 0) → ∃ c : ℂ, v = c • T)
    {G : HPoly A n} (hG : ∀ i, (g i).lTensor _ G = 0) : ∃ p : HZPoly n, G = p ⊗ₜ[ℂ] T := by
  set f : A →ₗ[ℂ] (ι → A) := LinearMap.pi g
  have hex := Module.Flat.lTensor_exact (HZPoly n) (LinearMap.exact_subtype_ker_map f)
  obtain ⟨y, rfl⟩ : G ∈ Set.range ((LinearMap.ker f).subtype.lTensor (HZPoly n)) := by
    refine (hex G).1 ?_
    apply (TensorProduct.piRight ℂ ℂ (HZPoly n) (fun _ : ι => A)).injective
    rw [map_zero]
    have e : ∀ z : HPoly A n, TensorProduct.piRight ℂ ℂ (HZPoly n) (fun _ : ι => A) (f.lTensor _ z) =
        fun i => (g i).lTensor _ z := by
      intro z
      induction z using TensorProduct.inductionOn with
      | tmul p a => funext i; simp [f]
      | add u v hu hv => rw [map_add, map_add, hu, hv]; funext i; simp
    rw [e]
    funext i
    exact hG i
  clear hG
  induction y using TensorProduct.inductionOn with
  | tmul p v =>
    obtain ⟨v, hv⟩ := v
    obtain ⟨c, hc⟩ := hT v fun i => congrFun (LinearMap.mem_ker.1 hv) i
    refine ⟨c • p, ?_⟩
    change p ⊗ₜ v = _
    rw [hc, tmul_smul, smul_tmul']
  | add u w hu hw =>
    obtain ⟨p, hp⟩ := hu
    obtain ⟨q, hq⟩ := hw
    exact ⟨p + q, by rw [map_add, hp, hq, add_tmul]⟩

/-- **The monomials of bidegree `(a, b)` times a nonzero `T`**: they span the `p ⊗ T` with
`p ∈ ℂ[z, zᶜ]_{a,b}` and are linearly independent. -/
theorem monomial_tmul_basis {n a b : ℕ} {T : A} (hT : T ≠ 0) :
    LinearIndependent ℂ (fun μ : {μ : Fin (n + n) →₀ ℕ // degZ μ = a ∧ degZc μ = b} =>
      (monomial μ.1 1 : HZPoly n) ⊗ₜ[ℂ] T) ∧
    ∀ p ∈ hzBihom n a b, p ⊗ₜ[ℂ] T ∈ Submodule.span ℂ (Set.range fun μ : {μ : Fin (n + n) →₀ ℕ //
      degZ μ = a ∧ degZc μ = b} => (monomial μ.1 1 : HZPoly n) ⊗ₜ[ℂ] T) := by
  set φ : HZPoly n →ₗ[ℂ] HPoly A n := (TensorProduct.mk ℂ (HZPoly n) A).flip T
  have hφ : LinearMap.ker φ = ⊥ :=
    LinearMap.ker_eq_bot'.2 fun p hp => eq_zero_of_tmul_eq_zero (n := n) hT hp
  refine ⟨?_, fun p hp => ?_⟩
  · have h := ((basisMonomials (Fin (n + n)) ℂ).linearIndependent.comp
      (Subtype.val : {μ : Fin (n + n) →₀ ℕ // degZ μ = a ∧ degZc μ = b} → _)
      Subtype.val_injective).map' φ hφ
    convert h using 1
    funext μ
    simp [φ, coe_basisMonomials]
  · rw [p.as_sum, sum_tmul]
    refine Submodule.sum_mem _ fun μ hμ => ?_
    obtain ⟨h1, h2⟩ := mem_hzBihom_iff.1 hp μ hμ
    rw [show (monomial μ (p.coeff μ) : HZPoly n) = p.coeff μ • monomial μ 1 by
      rw [smul_monomial, smul_eq_mul, mul_one], ← smul_tmul']
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨μ, h1, h2⟩, rfl⟩)

private theorem pderiv_monomial_one_eq_zero {N : ℕ} {i : Fin N} {μ : Fin N →₀ ℕ} (h : μ i = 0) :
    pderiv i (monomial μ (1 : ℂ)) = 0 := by
  rw [pderiv_monomial, h, Nat.cast_zero, mul_zero, monomial_zero]

/-! ## `r = 0` -/

variable {n : ℕ} {𝔊 : CliffordGens A (n + n)} {I : A} {ρ : A →ₗ[ℂ] A}

theorem witt_eq_zero_of_mem_hMonSpin_zero {a b : ℕ} {G : HPoly A n}
    (hG : G ∈ hMonSpin 𝔊 a b ((n : ℤ) - (0 : ℕ))) (l : Fin n) : (hPolyDW 𝔊).witt l G = 0 := by
  set S := hPolyDW 𝔊
  have hβ := (mem_hMonSpin_iff_r'.1 hG).2.1
  rw [Nat.cast_zero, zero_smul] at hβ
  exact S.eq_zero_of_spinEuler_eq_smul (c := -1)
    (by rw [S.spinEuler_witt_apply_of_eigen l (c := 0) (by rw [hβ, zero_smul])]; simp)
    fun i _ h => by
      have : ((i : ℕ) : ℝ) = -1 := by exact_mod_cast congrArg Complex.re h.symm
      linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]

/-- **[BDeSL15, Proposition 7], `r = 0`**: `M^{n,0}_{0,b}` (values in the range of `ρ`) has the basis
`z̲ᶜ^k I`, `|k| = b`. -/
theorem monZero_basis (hV : SpinVacuum 𝔊 I ρ) (b : ℕ) :
    (∀ μ : {μ : Fin (n + n) →₀ ℕ // degZ μ = 0 ∧ degZc μ = b},
      (monomial μ.1 1 : HZPoly n) ⊗ₜ[ℂ] I ∈ hMonSpin 𝔊 (0 : ℕ) b ((n : ℤ) - (0 : ℕ)) ∧
        ρ.lTensor _ ((monomial μ.1 1 : HZPoly n) ⊗ₜ[ℂ] I) = (monomial μ.1 1 : HZPoly n) ⊗ₜ[ℂ] I) ∧
    LinearIndependent ℂ (fun μ : {μ : Fin (n + n) →₀ ℕ // degZ μ = 0 ∧ degZc μ = b} =>
      (monomial μ.1 1 : HZPoly n) ⊗ₜ[ℂ] I) ∧
    ∀ G ∈ hMonSpin 𝔊 (0 : ℕ) b ((n : ℤ) - (0 : ℕ)), ρ.lTensor _ G = G →
      G ∈ Submodule.span ℂ (Set.range fun μ : {μ : Fin (n + n) →₀ ℕ // degZ μ = 0 ∧ degZc μ = b} =>
        (monomial μ.1 1 : HZPoly n) ⊗ₜ[ℂ] I) := by
  classical
  obtain ⟨hli, hspan⟩ := monomial_tmul_basis (n := n) (a := 0) (b := b) hV.I_ne
  refine ⟨fun ⟨μ, h1, h2⟩ => ⟨mem_hMonSpin_iff_r'.2 ⟨monomial_tmul_mem_hPolyHom
    (by exact_mod_cast h1) (by exact_mod_cast h2) 1 I, ?_, ?_, ?_⟩, ?_⟩, hli, fun G hG hρ => ?_⟩
  · rw [spinEuler_tmul]
    simp [CliffordGens.spinElt, Finset.sum_mul, mul_assoc, hV.witt_I]
  · rw [hDirac_tmul]
    refine Finset.sum_eq_zero fun j _ => ?_
    have : μ (Fin.castAdd n j) = 0 := by
      have := Finset.sum_eq_zero_iff.1 (show degZ μ = 0 from h1) j (Finset.mem_univ _)
      exact this
    rw [pderiv_monomial_one_eq_zero this, zero_tmul]
  · rw [hDiracDagger_tmul]
    simp [hV.witt_I]
  · rw [LinearMap.lTensor_tmul, hV.ρ_I]
  · obtain ⟨p, rfl⟩ := exists_eq_tmul_of_ker (n := n) (G := G) (ι := Option (Fin n))
      (fun i => i.elim (ρ - LinearMap.id) fun j => LinearMap.mulLeft ℂ (𝔊.witt j)) I
      (fun v hv => by
        have h0 : ρ v = v := sub_eq_zero.1 (hv none)
        have := hV.vac v fun j => by rw [h0]; exact hv (some j)
        rwa [h0] at this)
      (fun i => by
        cases i with
        | none => simp [LinearMap.lTensor_sub, hρ]
        | some j =>
          have := witt_eq_zero_of_mem_hMonSpin_zero hG j
          rwa [hPolyDW_witt] at this)
    exact hspan p (mem_hzBihom_of_tmul (n := n) hV.I_ne (mem_hMonSpin_iff_r'.1 hG).1)

/-! ## `r = n` -/

/-- **There is one chain `ν` with `r_n = n`**: `ν = (n, n − 1, …, 1)`. -/
theorem card_SGTP_top : ∀ k : ℕ, Fintype.card (SGTP k (k + 1) 0 0) = 1
  | 0 => by
    change Fintype.card {_u : Unit // (0 + 1 = 0 ∧ 0 = 0) ∨ (0 + 1 = 1 ∧ 0 = 0)} = 1
    simp
  | k + 1 => by
    change Fintype.card (Σ x : Fin (0 + 1) × Fin (0 + 1) × Fin 2,
      {_p : SGTP k (k + 1 + 1 - x.2.2) x.1 x.2.1 //
        (x.2.2 : ℕ) ≤ k + 1 + 1 ∧ (k + 1 + 1 = 0 → 0 = 0) ∧ (k + 1 + 1 = k + 2 → 0 = 0)}) = 1
    rw [Fintype.card_sigma, Fintype.sum_prod_type, Fin.sum_univ_one, Fintype.sum_prod_type,
      Fin.sum_univ_one, Fin.sum_univ_two]
    have h0 : Fintype.card {_p : SGTP k (k + 1 + 1 - ((0 : Fin 2) : ℕ)) ((0 : Fin (0 + 1)) : ℕ)
        ((0 : Fin (0 + 1)) : ℕ) // ((0 : Fin 2) : ℕ) ≤ k + 1 + 1 ∧ (k + 1 + 1 = 0 → 0 = 0) ∧
          (k + 1 + 1 = k + 2 → 0 = 0)} = 0 :=
      Fintype.card_eq_zero_iff.2 ⟨fun q => absurd (SGTP.r_le q.1) (by simp)⟩
    rw [h0, zero_add, Fintype.card_subtype, Finset.filter_true_of_mem (fun _ _ => by simp),
      Finset.card_univ]
    exact card_SGTP_top k

theorem wittDagger_eq_zero_of_mem_hMonSpin_top {a b : ℕ} {G : HPoly A n}
    (hG : G ∈ hMonSpin 𝔊 a b ((n : ℤ) - (n : ℕ))) (l : Fin n) :
    (hPolyDW 𝔊).wittDagger l G = 0 := by
  have hβ := (mem_hMonSpin_iff_r'.1 hG).2.1
  exact (hPolyDW 𝔊).eq_zero_of_spinEuler_eq_smul
    ((hPolyDW 𝔊).spinEuler_wittDagger_apply_of_eigen l hβ) fun i hi h => by
      have hi' := Finset.mem_range.1 hi
      have : ((n + 1 : ℕ) : ℂ) = (i : ℂ) := by push_cast; exact h
      have := Nat.cast_injective this
      omega

/-- **[BDeSL15, Proposition 7], `r = n`**: with `𝔣†_top` the spinor of the only chain
`ν = (n, …, 1)`, `M^{n,n}_{a,0}` (values in the range of `ρ`) has the basis `z^k 𝔣†_top`, `|k| = a`. -/
theorem monTop_basis {k : ℕ} {𝔊 : CliffordGens A (k + 1 + (k + 1))} (hV : SpinVacuum 𝔊 I ρ)
    (a : ℕ) (y : SGTP k (k + 1) 0 0) :
    (∀ μ : {μ : Fin (k + 1 + (k + 1)) →₀ ℕ // degZ μ = a ∧ degZc μ = 0},
      (monomial μ.1 1 : HZPoly (k + 1)) ⊗ₜ[ℂ] spNu 𝔊 I y ∈
        hMonSpin 𝔊 a (0 : ℕ) (((k + 1 : ℕ) : ℤ) - (k + 1 : ℕ)) ∧
      ρ.lTensor _ ((monomial μ.1 1 : HZPoly (k + 1)) ⊗ₜ[ℂ] spNu 𝔊 I y) =
        (monomial μ.1 1 : HZPoly (k + 1)) ⊗ₜ[ℂ] spNu 𝔊 I y) ∧
    LinearIndependent ℂ (fun μ : {μ : Fin (k + 1 + (k + 1)) →₀ ℕ // degZ μ = a ∧ degZc μ = 0} =>
      (monomial μ.1 1 : HZPoly (k + 1)) ⊗ₜ[ℂ] spNu 𝔊 I y) ∧
    ∀ G ∈ hMonSpin 𝔊 a (0 : ℕ) (((k + 1 : ℕ) : ℤ) - (k + 1 : ℕ)), ρ.lTensor _ G = G →
      G ∈ Submodule.span ℂ (Set.range fun μ : {μ : Fin (k + 1 + (k + 1)) →₀ ℕ //
        degZ μ = a ∧ degZc μ = 0} => (monomial μ.1 1 : HZPoly (k + 1)) ⊗ₜ[ℂ] spNu 𝔊 I y) := by
  classical
  set T := spNu 𝔊 I y
  have huniq : ∀ z : SGTP k (k + 1) 0 0, z = y := fun z => by
    obtain ⟨w, hw⟩ := Fintype.card_eq_one_iff.1 (card_SGTP_top k)
    rw [hw z, hw y]
  have hT0 : T ≠ 0 := (spNu_linearIndependent hV (k + 1)).ne_zero y
  have hTmem : T ∈ LinearMap.range ρ ⊓ Module.End.eigenspace (LinearMap.mulLeft ℂ 𝔊.spinElt)
      ((k + 1 : ℕ) : ℂ) := by
    rw [← span_spNu hV (k + 1)]; exact Submodule.subset_span ⟨y, rfl⟩
  obtain ⟨⟨z, hz⟩, hβT⟩ := hTmem
  have hρT : ρ T = T := by rw [← hz, hV.ρ_idem]
  rw [SetLike.mem_coe, Module.End.mem_eigenspace_iff, LinearMap.mulLeft_apply] at hβT
  have hfT : ∀ j, 𝔊.wittDagger j * T = 0 := fun j => by
    have hG0 : (1 : HZPoly (k + 1)) ⊗ₜ[ℂ] T ∈ hMonSpin 𝔊 (0 : ℕ) (0 : ℕ)
        (((k + 1 : ℕ) : ℤ) - (k + 1 : ℕ)) := by
      refine mem_hMonSpin_iff_r'.2 ⟨?_, by rw [spinEuler_tmul, hβT, tmul_smul], ?_, ?_⟩
      · rw [show (1 : HZPoly (k + 1)) = monomial 0 1 from rfl]
        exact monomial_tmul_mem_hPolyHom (by simp [degZ]) (by simp [degZc]) 1 _
      · simp [hDirac_tmul]
      · simp [hDiracDagger_tmul]
    have := wittDagger_eq_zero_of_mem_hMonSpin_top hG0 j
    rw [hPolyDW_wittDagger, coefOp_tmul] at this
    simpa [hConst_one_tmul] using congrArg (hConst A (k + 1)) this
  obtain ⟨hli, hspan⟩ := monomial_tmul_basis (n := k + 1) (a := a) (b := 0) hT0
  refine ⟨fun ⟨μ, h1, h2⟩ => ⟨mem_hMonSpin_iff_r'.2 ⟨monomial_tmul_mem_hPolyHom
    (by exact_mod_cast h1) (by exact_mod_cast h2) 1 T, ?_, ?_, ?_⟩, ?_⟩, hli, fun G hG hρ => ?_⟩
  · rw [spinEuler_tmul, hβT, tmul_smul]
  · rw [hDirac_tmul]; simp [hfT]
  · rw [hDiracDagger_tmul]
    refine Finset.sum_eq_zero fun j _ => ?_
    have : μ (Fin.natAdd (k + 1) j) = 0 :=
      Finset.sum_eq_zero_iff.1 (show degZc μ = 0 from h2) j (Finset.mem_univ _)
    rw [pderiv_monomial_one_eq_zero this, zero_tmul]
  · rw [LinearMap.lTensor_tmul, hρT]
  · obtain ⟨p, rfl⟩ := exists_eq_tmul_of_ker (n := k + 1) (G := G) (ι := Option (Fin (k + 1)))
      (fun i => i.elim (ρ - LinearMap.id) fun j => LinearMap.mulLeft ℂ (𝔊.wittDagger j)) T
      (fun v hv => by
        have h0 : ρ v = v := sub_eq_zero.1 (hv none)
        have hd : ∀ j, 𝔊.wittDagger j * v = 0 := fun j => hv (some j)
        have hβ : 𝔊.spinElt * v = ((k + 1 : ℕ) : ℂ) • v := by
          have : ∀ j, 𝔊.wittDagger j * 𝔊.witt j * v = v := fun j => by
            have h := 𝔊.witt_mul_wittDagger_add j j
            rw [ite_eq_left rfl] at h
            rw [eq_sub_of_add_eq' h, sub_mul, one_mul, mul_assoc, hd, mul_zero, sub_zero]
          simp [CliffordGens.spinElt, Finset.sum_mul, this, Algebra.smul_def]
        have hmem : v ∈ Submodule.span ℂ (Set.range fun z : SGTP k (k + 1) 0 0 => spNu 𝔊 I z) := by
          rw [span_spNu hV (k + 1)]
          exact ⟨⟨v, h0⟩, by rw [SetLike.mem_coe, Module.End.mem_eigenspace_iff,
            LinearMap.mulLeft_apply, hβ]⟩
        rw [show (Set.range fun z : SGTP k (k + 1) 0 0 => spNu 𝔊 I z) = {T} by
          ext w; simp only [Set.mem_range, Set.mem_singleton_iff]
          exact ⟨fun ⟨z, hz⟩ => by rw [← hz, huniq z], fun h => ⟨y, h.symm⟩⟩,
          Submodule.mem_span_singleton] at hmem
        obtain ⟨c, hc⟩ := hmem
        exact ⟨c, hc.symm⟩)
      (fun i => by
        cases i with
        | none => simp [LinearMap.lTensor_sub, hρ]
        | some j =>
          have := wittDagger_eq_zero_of_mem_hMonSpin_top hG j
          rwa [hPolyDW_wittDagger] at this)
    exact hspan p (mem_hzBihom_of_tmul (n := k + 1) hT0 (mem_hMonSpin_iff_r'.1 hG).1)

end ClassicalAnalysis
