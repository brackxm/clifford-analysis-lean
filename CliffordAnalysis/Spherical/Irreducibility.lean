/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Spherical.ZonalCircle

/-!
# `H_k` is an irreducible representation of `O(n)`

For `n ≥ 2`, a nonzero subspace of the spherical harmonics `H_k ⊆ L²(S^{n−1})` invariant under every
rotation is all of `H_k` (`eq_top_of_orthogonal_invariant` for `n ≥ 3`,
`eq_top_of_orthogonal_invariant_two` for the circle); the result is classical.

## The argument

Let `V ≠ 0` be invariant and `P` the orthogonal projection onto it; `P` commutes with the unitary
action (`starProjection_sphericalHarmonicOrthogonal`, for any `G ⊆ O(n)` closed under inverses
`starProjection_sphericalHarmonicOrthogonal_of_mem`).  `W_ω = P Z_ω` represents evaluation at `ω`
on `V` and satisfies `A W_ω = W_{Aω}`, so it is invariant under the rotations fixing `ω`.  The
harmonics invariant about `ω` are the multiples of one profile of `⟨·, ω⟩` —
`C_k^μ/C_k^μ(1)` for `n ≥ 3` (`eq_gegenbauerPolynomial_of_invariant`), `T_k` on the circle
(`eq_chebyshev_T_of_invariant`) — and `Z_ω` is one of them, so `W_ω` is a multiple of `Z_ω`
(`eq_top_of_orthogonal_invariant_of_profile`; for a transitive `G ⊆ O(n)` closed under inverses,
`eq_top_of_invariant_of_profile`).
Some `W_ω` is nonzero, since `V ≠ 0`; then `Z_ω ∈ V`, so every `Z_η = A Z_ω` lies in `V`, and a
harmonic orthogonal to every `Z_η` vanishes at every point.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology InnerProductSpace

namespace CliffordAnalysis

open ClassicalAnalysis

variable {n : ℕ}


/-- A spherical harmonic whose continuous representative vanishes is zero. -/
theorem eq_zero_of_sphericalHarmonicEval_eq_zero {k : ℕ} {f : sphericalHarmonicLp n k}
    (hf : ∀ ω, sphericalHarmonicEval n k ω f = 0) : f = 0 := by
  refine Subtype.ext (Lp.ext ?_)
  filter_upwards [sphericalHarmonicEval_ae_eq k f,
    Lp.coeFn_zero ℝ 2 (sphereMeasure n)] with ω h1 h2
  rw [h1, hf ω]
  simp only [Submodule.coe_zero] at h2 ⊢
  rw [h2]; rfl

/-- The action of `O(n)` on `H_k` commutes with subtraction. -/
theorem sphericalHarmonicOrthogonal_sub (k : ℕ) (A : Matrix.orthogonalGroup (Fin n) ℝ)
    (f g : sphericalHarmonicLp n k) :
    sphericalHarmonicOrthogonal k A (f - g) =
      sphericalHarmonicOrthogonal k A f - sphericalHarmonicOrthogonal k A g :=
  Subtype.ext (map_sub (sphereOrthogonalLp A) (f : Lp ℝ 2 (sphereMeasure n)) g)

/-- The action of `O(n)` on `H_k` preserves the `L²(σ)` inner product. -/
theorem inner_sphericalHarmonicOrthogonal (k : ℕ) (A : Matrix.orthogonalGroup (Fin n) ℝ)
    (f g : sphericalHarmonicLp n k) :
    inner ℝ (sphericalHarmonicOrthogonal k A f) (sphericalHarmonicOrthogonal k A g) =
      inner ℝ f g := by
  rw [Submodule.coe_inner, Submodule.coe_inner]
  exact inner_sphereOrthogonalLp A f g

/-- `A · (A⁻¹ · f) = f`. -/
theorem sphericalHarmonicOrthogonal_inv (k : ℕ) (A : Matrix.orthogonalGroup (Fin n) ℝ)
    (f : sphericalHarmonicLp n k) :
    sphericalHarmonicOrthogonal k A (sphericalHarmonicOrthogonal k A⁻¹ f) = f :=
  Subtype.ext (by
    change sphereOrthogonalLp A (sphereOrthogonalLp A⁻¹ f) = (f : Lp ℝ 2 (sphereMeasure n))
    rw [← sphereOrthogonalLp_mul, mul_inv_cancel, sphereOrthogonalLp_one])

/-- The orthogonal projection onto a subspace invariant under a set `G ⊆ O(n)` closed under
inverses commutes with the action of `G`. -/
theorem starProjection_sphericalHarmonicOrthogonal_of_mem {k : ℕ}
    {G : Matrix.orthogonalGroup (Fin n) ℝ → Prop} (hGinv : ∀ A, G A → G A⁻¹)
    (V : Submodule ℝ (sphericalHarmonicLp n k)) [V.HasOrthogonalProjection]
    (hV : ∀ A, G A → ∀ f ∈ V, sphericalHarmonicOrthogonal k A f ∈ V)
    {A : Matrix.orthogonalGroup (Fin n) ℝ} (hA : G A) (x : sphericalHarmonicLp n k) :
    V.starProjection (sphericalHarmonicOrthogonal k A x) =
      sphericalHarmonicOrthogonal k A (V.starProjection x) := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (hV A hA _ (V.starProjection_apply_mem x)) fun w hw => ?_
  rw [← sphericalHarmonicOrthogonal_sub, ← sphericalHarmonicOrthogonal_inv k A w,
    inner_sphericalHarmonicOrthogonal]
  exact Submodule.starProjection_inner_eq_zero x _ (hV A⁻¹ (hGinv A hA) w hw)

/-- The orthogonal projection onto an invariant subspace commutes with the action. -/
theorem starProjection_sphericalHarmonicOrthogonal {k : ℕ}
    (V : Submodule ℝ (sphericalHarmonicLp n k)) [V.HasOrthogonalProjection]
    (hV : ∀ (A : Matrix.orthogonalGroup (Fin n) ℝ) f, f ∈ V → sphericalHarmonicOrthogonal k A f ∈ V)
    (A : Matrix.orthogonalGroup (Fin n) ℝ) (x : sphericalHarmonicLp n k) :
    V.starProjection (sphericalHarmonicOrthogonal k A x) =
      sphericalHarmonicOrthogonal k A (V.starProjection x) :=
  starProjection_sphericalHarmonicOrthogonal_of_mem (G := fun _ => True) (fun _ _ => trivial) V
    (fun A _ => hV A) trivial x

/-- **Irreducibility from the uniqueness of the zonal profile, for a transitive `G ⊆ O(n)`**: for
`G` closed under inverses and transitive on the sphere, if, for every pole `ω`, the spherical
harmonics of degree `k` invariant under the elements of `G` fixing `ω` are all
`ζ ↦ Y(ω) P(⟨ζ, ω⟩)` for one function `P`, then a nonzero `G`-invariant subspace of `H_k` is all
of `H_k`. -/
theorem eq_top_of_invariant_of_profile {k : ℕ} {G : Matrix.orthogonalGroup (Fin n) ℝ → Prop}
    (hGinv : ∀ A, G A → G A⁻¹)
    (hGtrans : ∀ ω η : unitSphere n, ∃ A, G A ∧ orthogonalSphereHomeomorph A ω = η)
    (hP : ∀ ω : unitSphere n, ∃ P : ℝ → ℝ, ∀ Y ∈ sphericalHarmonicSubmodule n k,
      (∀ A, G A → orthogonalSphereHomeomorph A ω = ω →
        ∀ ζ, Y (orthogonalSphereHomeomorph A ζ) = Y ζ) →
      ∀ ζ, Y ζ = Y ω * P (inner ℝ (ζ : EuclideanSpace ℝ (Fin n)) ω))
    (V : Submodule ℝ (sphericalHarmonicLp n k))
    (hV : ∀ A, G A → ∀ f ∈ V, sphericalHarmonicOrthogonal k A f ∈ V)
    (hV0 : V ≠ ⊥) : V = ⊤ := by
  set W : unitSphere n → sphericalHarmonicLp n k := fun ω => V.starProjection (zonalHarmonic n k ω)
  have hW : ∀ A, G A → ∀ ω,
      sphericalHarmonicOrthogonal k A (W ω) = W (orthogonalSphereHomeomorph A ω) :=
    fun A hA ω => by
      simp only [W]
      rw [← starProjection_sphericalHarmonicOrthogonal_of_mem hGinv V hV hA,
        sphericalHarmonicOrthogonal_zonalHarmonic]
  -- the reproducing property in `V`
  have hrep : ∀ ω, ∀ f ∈ V, sphericalHarmonicEval n k ω f = inner ℝ (W ω) f := fun ω f hf => by
    rw [← inner_zonalHarmonic]
    have h0 := Submodule.starProjection_inner_eq_zero (zonalHarmonic n k ω) f hf
    rw [inner_sub_left] at h0
    linarith
  -- some `W ω` is nonzero
  obtain ⟨ω, hω⟩ : ∃ ω, W ω ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hV0
    rw [Submodule.eq_bot_iff]
    intro f hf
    exact eq_zero_of_sphericalHarmonicEval_eq_zero fun ζ => by rw [hrep ζ f hf, hall ζ, inner_zero_left]
  obtain ⟨P, hPω⟩ := hP ω
  have hstab : ∀ A : Matrix.orthogonalGroup (Fin n) ℝ, orthogonalSphereHomeomorph A ω = ω →
      orthogonalSphereHomeomorph A⁻¹ ω = ω := fun A hA => by
    conv_lhs => rw [← hA]
    rw [← orthogonalSphereHomeomorph_mul, inv_mul_cancel, orthogonalSphereHomeomorph_one]
  -- `W ω` follows the profile
  set Y : unitSphere n → ℝ := fun ζ => sphericalHarmonicEval n k ζ (W ω)
  have hY : ∀ ζ, Y ζ = Y ω * P (inner ℝ (ζ : EuclideanSpace ℝ (Fin n)) ω) := by
    refine hPω Y ?_ fun A hG hA ζ => ?_
    · obtain ⟨p, hp, hpY⟩ := exists_sphericalHarmonicEval_eq k (W ω)
      exact ⟨p, hp, funext fun ζ => (hpY ζ).symm⟩
    · have h1 : sphericalHarmonicOrthogonal k A⁻¹ (W ω) = W ω := by
        rw [hW _ (hGinv A hG), hstab A hA]
      simp only [Y]
      conv_rhs => rw [← h1]
      rw [sphericalHarmonicEval_sphericalHarmonicOrthogonal, inv_inv]
  -- and so does `Z_ω`
  set Z : unitSphere n → ℝ := fun ζ => zonalKernel n k ω ζ
  have hZ : ∀ ζ, Z ζ = Z ω * P (inner ℝ (ζ : EuclideanSpace ℝ (Fin n)) ω) := by
    refine hPω Z ?_ fun A _ hA ζ => ?_
    · obtain ⟨p, hp, hpY⟩ := exists_sphericalHarmonicEval_eq k (zonalHarmonic n k ω)
      exact ⟨p, hp, funext fun ζ => (hpY ζ).symm⟩
    · simp only [Z]
      conv_lhs => rw [← hA]
      exact zonalKernel_orthogonalSphereHomeomorph k A ω ζ
  have hZω : Z ω ≠ 0 := by
    intro h0
    apply hω
    have hZ0 : zonalHarmonic n k ω = 0 :=
      eq_zero_of_sphericalHarmonicEval_eq_zero fun ζ => by
        change Z ζ = 0
        rw [hZ ζ, h0, zero_mul]
    simp only [W, hZ0, map_zero]
  set t : ℝ := Y ω / Z ω
  have hWZ : W ω = t • zonalHarmonic n k ω := by
    rw [← sub_eq_zero]
    refine eq_zero_of_sphericalHarmonicEval_eq_zero fun ζ => ?_
    rw [map_sub, map_smul, smul_eq_mul]
    change Y ζ - t * Z ζ = 0
    rw [hY ζ, hZ ζ]
    simp only [t]
    field_simp
    ring
  have ht : t ≠ 0 := fun h0 => hω (by rw [hWZ, h0, zero_smul])
  have hZmem : zonalHarmonic n k ω ∈ V := by
    have : zonalHarmonic n k ω = t⁻¹ • W ω := by rw [hWZ, smul_smul, inv_mul_cancel₀ ht, one_smul]
    rw [this]
    exact V.smul_mem _ (V.starProjection_apply_mem _)
  have hZall : ∀ η, zonalHarmonic n k η ∈ V := fun η => by
    obtain ⟨A, hG, hA⟩ := hGtrans ω η
    rw [← hA, ← sphericalHarmonicOrthogonal_zonalHarmonic]
    exact hV A hG _ hZmem
  rw [eq_top_iff]
  intro f _
  have hg : f - V.starProjection f = 0 := eq_zero_of_sphericalHarmonicEval_eq_zero fun η => by
    rw [← inner_zonalHarmonic, real_inner_comm]
    exact Submodule.starProjection_inner_eq_zero f _ (hZall η)
  rw [sub_eq_zero] at hg
  rw [hg]
  exact V.starProjection_apply_mem f

/-- **Irreducibility from the uniqueness of the zonal profile**: if, for every pole `ω`, the
spherical harmonics of degree `k` invariant under the rotations fixing `ω` are all
`ζ ↦ Y(ω) P(⟨ζ, ω⟩)` for one function `P`, then a nonzero `O(n)`-invariant subspace of `H_k` is
all of `H_k`. -/
theorem eq_top_of_orthogonal_invariant_of_profile {k : ℕ}
    (hP : ∀ ω : unitSphere n, ∃ P : ℝ → ℝ, ∀ Y ∈ sphericalHarmonicSubmodule n k,
      (∀ A : Matrix.orthogonalGroup (Fin n) ℝ, orthogonalSphereHomeomorph A ω = ω →
        ∀ ζ, Y (orthogonalSphereHomeomorph A ζ) = Y ζ) →
      ∀ ζ, Y ζ = Y ω * P (inner ℝ (ζ : EuclideanSpace ℝ (Fin n)) ω))
    (V : Submodule ℝ (sphericalHarmonicLp n k))
    (hV : ∀ (A : Matrix.orthogonalGroup (Fin n) ℝ) f, f ∈ V → sphericalHarmonicOrthogonal k A f ∈ V)
    (hV0 : V ≠ ⊥) : V = ⊤ :=
  eq_top_of_invariant_of_profile (G := fun _ => True) (fun _ _ => trivial)
    (fun ω η => (exists_orthogonal_apply_eq ω η).imp fun _ h => ⟨trivial, h.1⟩)
    (fun ω => (hP ω).imp fun _ hPω Y hY hinv => hPω Y hY fun A => hinv A trivial) V
    (fun A _ => hV A) hV0

/-- **The spherical harmonics of degree `k` are an irreducible representation of `O(n)`**, `n ≥ 3`:
a nonzero subspace of `H_k` invariant under every rotation is all of `H_k`.  The profile is
`C_k^μ(t)/C_k^μ(1)` (`eq_gegenbauerPolynomial_of_invariant`). -/
theorem eq_top_of_orthogonal_invariant (hn : 3 ≤ n) {k : ℕ}
    (V : Submodule ℝ (sphericalHarmonicLp n k))
    (hV : ∀ (A : Matrix.orthogonalGroup (Fin n) ℝ) f, f ∈ V → sphericalHarmonicOrthogonal k A f ∈ V)
    (hV0 : V ≠ ⊥) : V = ⊤ :=
  eq_top_of_orthogonal_invariant_of_profile (fun ω =>
    ⟨fun t => (gegenbauerPolynomial (((n : ℝ) - 2) / 2) k).eval t /
      (gegenbauerPolynomial (((n : ℝ) - 2) / 2) k).eval 1,
      fun _ hY hinv ζ => by
        rw [eq_gegenbauerPolynomial_of_invariant hn hY ω hinv ζ]⟩) V hV hV0

/-- **On the circle too**: for `n = 2` and every `k`, a nonzero `O(2)`-invariant subspace of `H_k` is
all of `H_k`.  The profile is `T_k` (`eq_chebyshev_T_of_invariant`). -/
theorem eq_top_of_orthogonal_invariant_two {k : ℕ} (V : Submodule ℝ (sphericalHarmonicLp 2 k))
    (hV : ∀ (A : Matrix.orthogonalGroup (Fin 2) ℝ) f, f ∈ V → sphericalHarmonicOrthogonal k A f ∈ V)
    (hV0 : V ≠ ⊥) : V = ⊤ :=
  eq_top_of_orthogonal_invariant_of_profile (fun ω =>
    ⟨fun t => (Polynomial.Chebyshev.T ℝ k).eval t,
      fun _ hY hinv ζ => eq_chebyshev_T_of_invariant hY ω hinv ζ⟩) V hV hV0

end CliffordAnalysis
