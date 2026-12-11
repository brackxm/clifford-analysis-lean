/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Harmonic.Analyticity
public import ClassicalAnalysis.Algebra.CliffordGenerators

/-!
# Dirac systems in coordinates: harmonicity and the Taylor terms

A function `F = ∑_ν u_ν s_ν` with complex coefficients `u_ν` on an open set of `ℝ^N` and constant
values `s_ν` in an algebra `A` with Clifford generators `Gₐ`, killed by the Dirac operator
`∂ = ∑ₐ Gₐ ∂_{xₐ}`: `∑_ν ∑ₐ ∂ₐu_ν Gₐ s_ν = 0`.

* `sum_sum_smul_G_mul_G` — `∑ₐ,ᵦ Hₐᵦ Gᵦ Gₐ x = −(∑ₐ Hₐₐ) x` for a symmetric `H`;
* `harmonicOnNhd_of_dirac_system` — **the coefficients are harmonic** when they are `C²` and the
  `s_ν` are linearly independent: `∂² = −Δ` coefficientwise;
* `sum_iteratedFDeriv_snoc_eq_zero` — **the Taylor terms satisfy the system**: a first-order system
  `∑ c_{ν,a} ∂ₐu_ν = 0` with constant coefficients near `y₀` gives
  `∑ c_{ν,a} D^{k+1}u_ν(y₀)(v, …, v, eₐ) = 0` for analytic `u_ν`.

Clifford-free in content; it lives here with the analyticity of harmonic functions. See the
reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Set

open scoped ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis

variable {N : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin N)

local notation "𝐞" a => EuclideanSpace.single a (1 : ℝ)

/-- **`∑ₐ,ᵦ Hₐᵦ Gᵦ Gₐ x = −(∑ₐ Hₐₐ) x`** for symmetric `H`. -/
theorem sum_sum_smul_G_mul_G {A : Type*} [Ring A] [Algebra ℂ A] (𝔊 : CliffordGens A N)
    {H : Fin N → Fin N → ℂ} (hH : ∀ a b, H a b = H b a) (x : A) :
    ∑ a, ∑ b, H a b • (𝔊.G b * (𝔊.G a * x)) = -((∑ a, H a a) • x) := by
  classical
  have h2 : ∀ a b, 𝔊.G b * (𝔊.G a * x) + 𝔊.G a * (𝔊.G b * x) =
      if a = b then (-2 : ℂ) • x else 0 := by
    intro a b
    split_ifs with h
    · subst h
      rw [← mul_assoc, 𝔊.G_sq, neg_one_mul, ← two_smul ℂ (-x), smul_neg, neg_smul]
    · rw [← mul_assoc, ← mul_assoc, ← add_mul, 𝔊.G_anticomm b a (Ne.symm h)]
      simp
  set S := ∑ a, ∑ b, H a b • (𝔊.G b * (𝔊.G a * x))
  have hS : S = ∑ a, ∑ b, H a b • (𝔊.G a * (𝔊.G b * x)) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [hH]
  have h2S : S + S = (-2 : ℂ) • ∑ a, H a a • x := by
    conv_lhs => arg 2; rw [hS]
    rw [← Finset.sum_add_distrib]
    simp_rw [← Finset.sum_add_distrib, ← smul_add, h2, smul_ite, smul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, Finset.smul_sum, smul_comm (H _ _) (-2 : ℂ)]
  rw [Finset.sum_smul]
  have : (2 : ℂ) • S = (2 : ℂ) • -∑ a, H a a • x := by
    rw [two_smul, h2S, smul_neg, ← neg_smul]
  exact smul_right_injective A (two_ne_zero) this

theorem fderiv_apply_const_fderiv {u : 𝔼 → ℂ} {x : 𝔼} (h : DifferentiableAt ℝ (fderiv ℝ u) x)
    (v w : 𝔼) : fderiv ℝ (fun y => fderiv ℝ u y w) x v = fderiv ℝ (fderiv ℝ u) x v w := by
  rw [fderiv_clm_apply h (differentiableAt_const w)]
  simp

/-- **The coefficients of a `C²` solution of a Dirac system are harmonic**, the `s_ν` linearly
independent: differentiating `∑_ν ∑ₐ ∂ₐu_ν Gₐ s_ν = 0` and multiplying by `Gᵦ` gives
`∑_ν Δu_ν s_ν = 0`. -/
theorem harmonicOnNhd_of_dirac_system {A : Type*} [Ring A] [Algebra ℂ A] {ι : Type*} [Fintype ι]
    (𝔊 : CliffordGens A N) {s : ι → A} (hs : LinearIndependent ℂ s) {u : ι → 𝔼 → ℂ} {Ω : Set 𝔼}
    (hΩ : IsOpen Ω) (hu : ∀ ν, ContDiffOn ℝ 2 (u ν) Ω)
    (hD : ∀ x ∈ Ω, ∑ ν, ∑ a, fderiv ℝ (u ν) x (𝐞 a) • (𝔊.G a * s ν) = 0) (ν : ι) :
    InnerProductSpace.HarmonicOnNhd (u ν) Ω := by
  classical
  have hC : ∀ y ∈ Ω, ∀ ν, ContDiffAt ℝ 2 (u ν) y := fun y hy ν => (hu ν).contDiffAt (hΩ.mem_nhds hy)
  have hdf : ∀ y ∈ Ω, ∀ ν, DifferentiableAt ℝ (fderiv ℝ (u ν)) y := fun y hy ν =>
    ((hC y hy ν).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have key : ∀ y ∈ Ω, ∑ ν, (∑ a, fderiv ℝ (fderiv ℝ (u ν)) y (𝐞 a) (𝐞 a)) • s ν = 0 := by
    intro y hy
    -- the derivative of the system in the direction `e_b`
    have hb : ∀ b, ∑ ν, ∑ a, fderiv ℝ (fderiv ℝ (u ν)) y (𝐞 b) (𝐞 a) • (𝔊.G a * s ν) = 0 := by
      intro b
      refine (Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun ℓ => ?_
      set ψ : 𝔼 → ℂ := fun z => ∑ ν, ∑ a, ℓ (𝔊.G a * s ν) * fderiv ℝ (u ν) z (𝐞 a)
      have hψ : ψ =ᶠ[𝓝 y] fun _ => 0 := by
        filter_upwards [hΩ.mem_nhds hy] with z hz
        have := congrArg ℓ (hD z hz)
        simpa [ψ, map_sum, map_smul, mul_comm] using this
      have hd : ∀ ν a, DifferentiableAt ℝ (fun z => ℓ (𝔊.G a * s ν) * fderiv ℝ (u ν) z (𝐞 a)) y :=
        fun ν a => ((hdf y hy ν).clm_apply (differentiableAt_const _)).const_mul _
      have h0 : fderiv ℝ ψ y (𝐞 b) = 0 := by rw [hψ.fderiv_eq]; simp
      rw [show ψ = fun z => ∑ ν, ∑ a, ℓ (𝔊.G a * s ν) * fderiv ℝ (u ν) z (𝐞 a) from rfl,
        fderiv_fun_sum fun ν _ => DifferentiableAt.fun_sum fun a _ => hd ν a] at h0
      simp only [FunLike.coe_sum, Finset.sum_apply] at h0
      rw [map_sum]
      refine Eq.trans ?_ h0
      refine Finset.sum_congr rfl fun ν _ => ?_
      rw [fderiv_fun_sum fun a _ => hd ν a, map_sum]
      simp only [FunLike.coe_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [fderiv_const_mul (((hdf y hy ν).clm_apply (differentiableAt_const _))),
        smul_apply, fderiv_apply_const_fderiv (hdf y hy ν), map_smul,
        smul_eq_mul, smul_eq_mul, mul_comm]
    have hsum : ∑ ν, ∑ a, ∑ b, fderiv ℝ (fderiv ℝ (u ν)) y (𝐞 a) (𝐞 b) •
        (𝔊.G b * (𝔊.G a * s ν)) = 0 := by
      calc ∑ ν, ∑ a, ∑ b, fderiv ℝ (fderiv ℝ (u ν)) y (𝐞 a) (𝐞 b) • (𝔊.G b * (𝔊.G a * s ν))
          = ∑ ν, ∑ b, ∑ a, fderiv ℝ (fderiv ℝ (u ν)) y (𝐞 b) (𝐞 a) • (𝔊.G b * (𝔊.G a * s ν)) :=
            Finset.sum_congr rfl fun ν _ => by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by
                rw [(hC y hy ν).isSymmSndFDerivAt (by simp) (𝐞 a) (𝐞 b)]
        _ = ∑ b, ∑ ν, ∑ a, fderiv ℝ (fderiv ℝ (u ν)) y (𝐞 b) (𝐞 a) • (𝔊.G b * (𝔊.G a * s ν)) :=
            Finset.sum_comm
        _ = ∑ b, 𝔊.G b * ∑ ν, ∑ a, fderiv ℝ (fderiv ℝ (u ν)) y (𝐞 b) (𝐞 a) • (𝔊.G a * s ν) := by
            simp only [Finset.mul_sum, mul_smul_comm]
        _ = 0 := Finset.sum_eq_zero fun b _ => by rw [hb b, mul_zero]
    have : ∀ ν, ∑ a, ∑ b, fderiv ℝ (fderiv ℝ (u ν)) y (𝐞 a) (𝐞 b) • (𝔊.G b * (𝔊.G a * s ν)) =
        -((∑ a, fderiv ℝ (fderiv ℝ (u ν)) y (𝐞 a) (𝐞 a)) • s ν) := fun ν =>
      sum_sum_smul_G_mul_G 𝔊 (fun a b => (hC y hy ν).isSymmSndFDerivAt (by simp) _ _) _
    simp only [this, Finset.sum_neg_distrib, neg_eq_zero] at hsum
    exact hsum
  intro x hx
  refine ⟨hC x hx ν, ?_⟩
  filter_upwards [hΩ.mem_nhds hx] with y hy
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
    (EuclideanSpace.basisFun (Fin N) ℝ)]
  simp only [iteratedFDeriv_two_apply, EuclideanSpace.basisFun_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Pi.zero_apply]
  exact (Fintype.linearIndependent_iff.1 hs _ (key y hy)) ν

/-- **The Taylor terms satisfy the system**: if `∑_ν ∑ₐ ∂ₐu_ν(y) c_{ν,a} = 0` near `y₀`, with the
`u_ν` analytic at `y₀`, then `∑_ν ∑ₐ D^{k+1}u_ν(y₀)(v₁, …, v_k, eₐ) c_{ν,a} = 0`. -/
theorem sum_iteratedFDeriv_snoc_eq_zero {A : Type*} [AddCommGroup A] [Module ℂ A] {ι : Type*}
    [Fintype ι] {u : ι → 𝔼 → ℂ} {y₀ : 𝔼} (hu : ∀ ν, ContDiffAt ℝ ω (u ν) y₀)
    {c : ι → Fin N → A} (hD : ∀ᶠ y in 𝓝 y₀, ∑ ν, ∑ a, fderiv ℝ (u ν) y (𝐞 a) • c ν a = 0)
    (k : ℕ) (v : Fin k → 𝔼) :
    ∑ ν, ∑ a, iteratedFDeriv ℝ (k + 1) (u ν) y₀ (Fin.snoc v (𝐞 a)) • c ν a = 0 := by
  refine (Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun ℓ => ?_
  have hF : ∀ ν, ContDiffAt ℝ k (fderiv ℝ (u ν)) y₀ := fun ν =>
    ((hu ν).fderiv_right (m := ω) (by simp)).of_le (by simp)
  have hT : ∀ ν a, ContDiffAt ℝ k (fun y => ℓ (c ν a) * fderiv ℝ (u ν) y (𝐞 a)) y₀ :=
    fun ν a => ((hF ν).clm_apply contDiffAt_const).const_smul (ℓ (c ν a))
  set ψ : 𝔼 → ℂ := fun y => ∑ ν, ∑ a, ℓ (c ν a) * fderiv ℝ (u ν) y (𝐞 a)
  have hψ : ψ =ᶠ[𝓝 y₀] fun _ => 0 := by
    filter_upwards [hD] with y hy
    have := congrArg ℓ hy
    simpa [ψ, map_sum, map_smul, mul_comm] using this
  have h0 := congrArg (fun L => L v) (hψ.iteratedFDeriv ℝ k).eq_of_nhds
  simp only [iteratedFDeriv_fun_zero, Pi.zero_apply, zero_apply] at h0
  rw [show ψ = fun y => ∑ ν, ∑ a, ℓ (c ν a) * fderiv ℝ (u ν) y (𝐞 a) from rfl,
    iteratedFDeriv_fun_sum_apply fun ν _ => ContDiffAt.sum fun a _ => hT ν a] at h0
  simp only [sum_apply] at h0
  simp only [map_sum, map_smul, smul_eq_mul]
  refine Eq.trans ?_ h0
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [iteratedFDeriv_fun_sum_apply fun a _ => hT ν a, sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  have e2 : (fun y => ℓ (c ν a) * fderiv ℝ (u ν) y (𝐞 a)) =
      fun y => ℓ (c ν a) • fderiv ℝ (u ν) y (𝐞 a) := rfl
  rw [e2, iteratedFDeriv_const_smul_apply' ((hF ν).clm_apply contDiffAt_const),
    smul_apply, smul_eq_mul, mul_comm]
  congr 1
  have e : (fun y => fderiv ℝ (u ν) y (𝐞 a)) =
      (ContinuousLinearMap.apply ℝ ℂ (𝐞 a)) ∘ fderiv ℝ (u ν) := rfl
  rw [e, (ContinuousLinearMap.apply ℝ ℂ (𝐞 a)).iteratedFDeriv_comp_left (hF ν) le_rfl,
    iteratedFDeriv_succ_apply_right, Fin.init_snoc, Fin.snoc_last]
  rfl

end CliffordAnalysis
