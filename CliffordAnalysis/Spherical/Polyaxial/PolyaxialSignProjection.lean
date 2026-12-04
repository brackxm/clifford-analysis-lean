/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Spherical.Polyaxial.PolySphereSupBound

/-!
# The pieces `x^σ A^σ_{(k)}` of `Π_{(k)}`

[DSS92, II.2.3.4, (2.6)–(2.7), p. 238] writes `Π_{(k)} f = ∑_σ ω^σ A^σ_{(k)}`, with
`A^σ_{(k)}(r_1ω_1, …, r_nω_n) ∈ M_{(k)}` for fixed radii and `Γ_{ω_j}` acting on `ω^σ A^σ_{(k)}`
by `−k_j` (`σ_j = 0`) or `k_j + m_j − 1` (`σ_j = 1`). For polynomials, `ω^σ A^σ_{(k)}` is the
projection `Π^σ_{(k)}` of the block Fischer decomposition `f = ∑ r^{2i} x^τ P_{i,τ,(l)}` onto the
pieces with `τ = σ` and `(l) = (k)`.

* `polyaxialSignProjection`, `polyaxialSignProjection_piece` — `Π^σ_{(k)}` on polynomials, for
  any disjoint nonempty blocks.
* `sum_polyaxialSignProjection` — `Π_{(k)} = ∑_σ Π^σ_{(k)}`;
  `polyaxialSignProjection_polyaxialProjection` — `Π^σ_{(k)} Π_{(k)} = Π^σ_{(k)}`.
* `blockAngular_polyaxialSignProjection` — **(2.7)**:
  `Γ_{ω_j} Π^σ_{(k)} f = ((−1)^{σ_j+1} k_j + σ_j (m_j − 1)) Π^σ_{(k)} f`.
* `exists_polySphereRadialRestrictCoord_polyaxialSignProjection` — **(2.6) for polynomials**: on
  the product of spheres of radii `ρ_j`, `Π^σ_{(k)} f = ω^σ P(ω)` with `P ∈ M⁺_{(k)}`.
* `starProjection_polySpherePieceL2_polySphereRadialRestrictL2` — at fixed radii, `Π^σ_{(k)}` is
  the orthogonal projection of `L₂(S; V)` onto `M^σ_{(k)}` (the projection `P^σ_{(k)}` of (2.3),
  p. 232).
* `norm_polySphereRadialRestrictCoord_polyaxialSignProjection_le` — the pointwise bound
  `|(Π^σ_{(k)} f)(ρ_1ω_1, …, ρ_Nω_N)| ≤ K_{(k)} ‖f(ρ·)|_S‖`, `K_{(k)}` the constant `polySupConst`
  of `Spherical/Polyaxial/PolySphereSupBound.lean`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory

open ClassicalAnalysis

namespace CliffordAnalysis

section Polynomials

variable {n N : ℕ}

open Classical in
/-- **`Π^σ_{(k)}` on polynomials**: the projection of the block Fischer decomposition
`f = ∑ r^{2i} x^τ P_{i,τ,(l)}` onto the pieces with `τ = σ` and `(l) = (k)`, so that
`Π_{(k)} f = ∑_σ x^σ A^σ_{(k)}` with `x^σ A^σ_{(k)} = Π^σ_{(k)} f` ([DSS92, II.2.3.4, p. 238]).
It is `0` when the decomposition is not direct. -/
def polyaxialSignProjection (M : Fin N → Finset (Fin n)) (σ : Fin N → Bool) (k : Fin N → ℕ) :
    CliffordPolynomial n →ₗ[ℝ] CliffordPolynomial n :=
  if h : DirectSum.IsInternal (polyaxialFischerSpace M) then
    DirectSum.toModule ℝ (PolyaxialIndex N) (CliffordPolynomial n)
        (fun t => if t.2 = (σ, k) then (polyaxialFischerSpace M t).subtype else 0) ∘ₗ
      (LinearEquiv.ofBijective (DirectSum.coeLinearMap (polyaxialFischerSpace M))
        h).symm.toLinearMap
  else 0

/-- **`Π^σ_{(k)}` on a piece**: `Π^σ_{(k)}(r^{2i} x^τ P) = r^{2i} x^τ P` for `P ∈ M⁺_{(l)}` if
`(τ, (l)) = (σ, (k))`, and `0` otherwise. -/
theorem polyaxialSignProjection_piece {M : Fin N → Finset (Fin n)}
    (hdisj : ∀ j j', j ≠ j' → Disjoint (M j) (M j')) (hne : ∀ j, (M j).Nonempty)
    (σ : Fin N → Bool) (k l : Fin N → ℕ) (i : Fin N →₀ ℕ) (s : Fin N → Bool)
    {P : CliffordPolynomial n} (hP : P ∈ blockMonogenicSubmodule M l) :
    polyaxialSignProjection M σ k (polyaxialFischerPiece M i s P) =
      if (s, l) = (σ, k) then polyaxialFischerPiece M i s P else 0 := by
  have h : DirectSum.IsInternal (polyaxialFischerSpace M) :=
    polyaxialFischer_isInternal M hdisj hne
  have hx : polyaxialFischerPiece M i s P ∈ polyaxialFischerSpace M (i, s, l) := ⟨P, hP, rfl⟩
  have he : (LinearEquiv.ofBijective (DirectSum.coeLinearMap (polyaxialFischerSpace M)) h).symm
      (polyaxialFischerPiece M i s P) =
        DirectSum.lof ℝ (PolyaxialIndex N) (fun t => polyaxialFischerSpace M t) (i, s, l)
          ⟨_, hx⟩ := by
    rw [LinearEquiv.symm_apply_eq]
    exact (DirectSum.coeLinearMap_lof (R := ℝ) (polyaxialFischerSpace M) (i, s, l) ⟨_, hx⟩).symm
  simp only [polyaxialSignProjection, h, ↓reduceDIte]
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe, he, DirectSum.toModule_lof]
  split_ifs <;> rfl

/-- **`Π_{(k)} = ∑_σ Π^σ_{(k)}`**: `Π_{(k)} f = ∑_σ x^σ A^σ_{(k)}` ([DSS92, II.2.3.4, p. 238]). -/
theorem sum_polyaxialSignProjection {M : Fin N → Finset (Fin n)}
    (hdisj : ∀ j j', j ≠ j' → Disjoint (M j) (M j')) (hne : ∀ j, (M j).Nonempty)
    (k : Fin N → ℕ) (f : CliffordPolynomial n) :
    ∑ σ, polyaxialSignProjection M σ k f = polyaxialProjection M k f := by
  induction f using polyaxialFischer_induction hdisj hne with
  | piece i s l P hP =>
      simp only [polyaxialSignProjection_piece hdisj hne _ k l i s hP,
        polyaxialProjection_piece hdisj hne k l i s hP, Prod.mk.injEq]
      by_cases hl : l = k
      · simp [hl, eq_comm (a := s)]
      · simp [hl]
  | zero => simp
  | add f g hf hg => simp only [map_add, Finset.sum_add_distrib, hf, hg]

/-- `Π^σ_{(k)} Π_{(k)} = Π^σ_{(k)}`. -/
theorem polyaxialSignProjection_polyaxialProjection {M : Fin N → Finset (Fin n)}
    (hdisj : ∀ j j', j ≠ j' → Disjoint (M j) (M j')) (hne : ∀ j, (M j).Nonempty)
    (σ : Fin N → Bool) (k : Fin N → ℕ) (f : CliffordPolynomial n) :
    polyaxialSignProjection M σ k (polyaxialProjection M k f) =
      polyaxialSignProjection M σ k f := by
  induction f using polyaxialFischer_induction hdisj hne with
  | piece i s l P hP =>
      rw [polyaxialProjection_piece hdisj hne k l i s hP,
        polyaxialSignProjection_piece hdisj hne σ k l i s hP]
      by_cases hl : l = k
      · simp only [hl, ↓reduceIte]
        rw [← hl, polyaxialSignProjection_piece hdisj hne σ _ l i s hP]
      · simp [hl]
  | zero => simp
  | add f g hf hg => simp only [map_add, hf, hg]

/-- **(2.7) for polynomials**: `Γ_{ω_j}` acts on `x^σ A^σ_{(k)} = Π^σ_{(k)} f` by
`(−1)^{σ_j + 1} k_j + σ_j (m_j − 1)`, `m_j = #M_j` ([DSS92, II.2.3.4, (2.7), p. 238]). -/
theorem blockAngular_polyaxialSignProjection {M : Fin N → Finset (Fin n)}
    (hdisj : ∀ j j', j ≠ j' → Disjoint (M j) (M j')) (hne : ∀ j, (M j).Nonempty)
    (σ : Fin N → Bool) (k : Fin N → ℕ) (j : Fin N) (f : CliffordPolynomial n) :
    blockAngular (M j) (polyaxialSignProjection M σ k f) =
      ((-1 : ℝ) ^ ((σ j).toNat + 1) * k j + (σ j).toNat * ((M j).card - 1)) •
        polyaxialSignProjection M σ k f := by
  induction f using polyaxialFischer_induction hdisj hne with
  | piece i s l P hP =>
      rw [polyaxialSignProjection_piece hdisj hne σ k l i s hP]
      split_ifs with h
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        exact blockAngular_polyaxialFischerPiece hdisj l (fun j => (hP j).1) (fun j => (hP j).2)
          i s j
      · simp
  | zero => simp
  | add f g hf hg => simp only [map_add, hf, hg, smul_add]

end Polynomials

/-! ## On products of spheres -/

section Spheres

variable {N : ℕ} {m : Fin N → ℕ}

/-- **At radii `ρ_j`, `Π^σ_{(k)} f = ω^σ P(ω)` on `S`** with `P ∈ M⁺_{(k)}`: the pieces
`r^{2i} x^σ P` are homogeneous in each block, so their radial factors are constants there
([DSS92, II.2.3.4, (2.6), p. 238]: `A^σ_{(k)}(r_1ω_1, …, r_nω_n) ∈ M_{(k)}` for fixed radii). -/
theorem exists_polySphereRadialRestrictCoord_polyaxialSignProjection (hm : ∀ j, 0 < m j)
    (ρ : Fin N → ℝ) (σ : Fin N → Bool) (k : Fin N → ℕ) (f : CliffordPolynomial (polyDim m)) :
    ∃ P ∈ blockMonogenicSubmodule (polyBlock m) k,
      polySphereRadialRestrictCoord m ρ (polyaxialSignProjection (polyBlock m) σ k f) =
        polySphereRestrictCoord m (polyaxialFischerPiece (polyBlock m) 0 σ P) := by
  have hcongr : ∀ i τ Q, polySphereRestrictCoord m (polyaxialFischerPiece (polyBlock m) i τ Q) =
      polySphereRestrictCoord m (polyaxialFischerPiece (polyBlock m) 0 τ Q) := fun i τ Q =>
    ContinuousMap.ext fun p => by
      rw [polySphereRestrictCoord_apply, polySphereRestrictCoord_apply,
        polySphereRestrict_polyaxialFischerPiece, polySphereRestrict_polyaxialFischerPiece]
  induction f using polyaxialFischer_induction (polyBlock_disjoint m) (polyBlock_nonempty hm) with
  | piece i s l Q hQ =>
      rw [polyaxialSignProjection_piece (polyBlock_disjoint m) (polyBlock_nonempty hm) σ k l i s
        hQ]
      split_ifs with h
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        refine ⟨(∏ j, ρ j ^ (2 * i j + (s j).toNat + l j)) • Q, Submodule.smul_mem _ _ hQ, ?_⟩
        rw [polySphereRadialRestrictCoord_of_blockEuler ρ
          (d := fun j => 2 * i j + (s j).toNat + l j)
          (blockEuler_polyaxialFischerPiece (polyBlock_disjoint m) l (fun j => (hQ j).2) i s),
          hcongr, map_smul, map_smul]
      · exact ⟨0, zero_mem _, by simp⟩
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | add f g hf hg =>
      obtain ⟨P, hP, h⟩ := hf
      obtain ⟨P', hP', h'⟩ := hg
      exact ⟨P + P', add_mem hP hP', by simp only [map_add, h, h']⟩

/-- **`Π^σ_{(k)}` acts on the sphere variables for fixed radii**, `m_j ≥ 1`: the class of
`ω ↦ (Π^σ_{(k)} f)(ρ_1ω_1, …, ρ_Nω_N)` in `L₂(S; V)` is the orthogonal projection onto
`M^σ_{(k)}` of the class of `ω ↦ f(ρ_1ω_1, …, ρ_Nω_N)` ([DSS92, II.2.2, (2.3), p. 232]). -/
theorem starProjection_polySpherePieceL2_polySphereRadialRestrictL2 (hm : ∀ j, 0 < m j)
    (ρ : Fin N → ℝ) (σ : Fin N → Bool) (k : Fin N → ℕ) (f : CliffordPolynomial (polyDim m)) :
    (polySpherePieceL2 m σ k).starProjection (polySphereRadialRestrictL2 m ρ f) =
      polySphereRadialRestrictL2 m ρ (polyaxialSignProjection (polyBlock m) σ k f) := by
  induction f using polyaxialFischer_induction (polyBlock_disjoint m) (polyBlock_nonempty hm) with
  | piece i s l P hP =>
      have hmem : polySphereRadialRestrictL2 m ρ (polyaxialFischerPiece (polyBlock m) i s P) ∈
          polySpherePieceL2 m s l := by
        rw [polySphereRadialRestrictL2_of_blockEuler ρ
          (blockEuler_polyaxialFischerPiece (polyBlock_disjoint m) l (fun j => (hP j).2) i s)]
        exact Submodule.smul_mem _ _ (mem_polySpherePieceL2.2
          ⟨P, hP, (polySphereRestrictL2_polyaxialFischerPiece i s P).symm⟩)
      rw [polyaxialSignProjection_piece (polyBlock_disjoint m) (polyBlock_nonempty hm) σ k l i s
        hP]
      split_ifs with h
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        exact Submodule.starProjection_eq_self_iff.2 hmem
      · rw [map_zero]
        have hne : s ≠ σ ∨ l ≠ k := by
          by_contra! h'
          exact h (by rw [h'.1, h'.2])
        exact (Submodule.starProjection_apply_eq_zero_iff _).2
          ((polySpherePieceL2_isOrtho hm hne).le hmem)
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, hf, hg, map_add, map_add]

/-- **The pointwise bound for `Π^σ_{(k)}` at radii `ρ_1, …, ρ_N`**, `m_j ≥ 1`: the coordinate
vector of `(Π^σ_{(k)} f)(ρ_1ω_1, …, ρ_Nω_N)` has Euclidean norm at most
`K_{(k)} ‖f(ρ_1·, …, ρ_N·)|_S‖_{L₂(S; V)}`, `K_{(k)}` the constant `polySupConst` of the bound for
`Π_{(k)}`. -/
theorem norm_polySphereRadialRestrictCoord_polyaxialSignProjection_le (hm : ∀ j, 0 < m j)
    (ρ : Fin N → ℝ) (σ : Fin N → Bool) (k : Fin N → ℕ) (f : CliffordPolynomial (polyDim m))
    (p : PolySphere m) :
    ‖cliffordCoordinatesEuclideanEquiv (polyDim m)
        (polySphereRadialRestrictCoord m ρ (polyaxialSignProjection (polyBlock m) σ k f) p)‖ ≤
      polySupConst m k * ‖polySphereRadialRestrictL2 m ρ f‖ := by
  obtain ⟨P, hP, h⟩ := exists_polySphereRadialRestrictCoord_polyaxialSignProjection hm ρ σ k f
  have hx : polySphereRestrictCoord m (polyaxialFischerPiece (polyBlock m) 0 σ P) =
      polySphereRestrictCoord m (blockPositionMonomial (polyBlock m) σ P) :=
    ContinuousMap.ext fun p => by
      rw [polySphereRestrictCoord_apply, polySphereRestrictCoord_apply,
        polySphereRestrict_polyaxialFischerPiece]
  have hL2 : polySphereRestrictL2 m (blockPositionMonomial (polyBlock m) σ P) =
      polySphereRadialRestrictL2 m ρ (polyaxialSignProjection (polyBlock m) σ k f) := by
    simp only [polySphereRestrictL2, polySphereRadialRestrictL2, LinearMap.comp_apply, h, hx]
  have hproj : ‖polySphereRestrictL2 m (blockPositionMonomial (polyBlock m) σ P)‖ ≤
      ‖polySphereRadialRestrictL2 m ρ f‖ := by
    rw [hL2, ← starProjection_polySpherePieceL2_polySphereRadialRestrictL2 hm]
    exact Submodule.norm_starProjection_apply_le _ _
  have hC : 0 ≤ ∏ j, sphericalHarmonicSupConst (m j) (k j + (σ j).toNat) :=
    Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _
  have hCK : ∏ j, sphericalHarmonicSupConst (m j) (k j + (σ j).toNat) ≤ polySupConst m k :=
    Finset.single_le_sum (f := fun τ : Fin N → Bool =>
      ∏ j, sphericalHarmonicSupConst (m j) (k j + (τ j).toNat))
      (fun τ _ => Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _) (Finset.mem_univ σ)
  have hw : ‖cliffordCoordinatesEuclideanEquiv (polyDim m)
      (polySphereRestrictCoord m (blockPositionMonomial (polyBlock m) σ P) p)‖ ≤
      (∏ j, sphericalHarmonicSupConst (m j) (k j + (σ j).toNat)) *
        ‖polySphereRestrictL2 m (blockPositionMonomial (polyBlock m) σ P)‖ := by
    have h := sum_sq_eval_polySpherePoint_piece_le hP σ p
    rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _)) two_ne_zero,
      ← real_inner_self_eq_norm_sq, inner_cliffordCoordinatesEuclideanEquiv]
    simp only [polySphereRestrictCoord_apply_apply, ← sq]
    rw [mul_pow, ← Finset.prod_pow]
    exact h
  rw [h, hx]
  exact hw.trans (mul_le_mul hCK hproj (norm_nonneg _) (polySupConst_nonneg k))

end Spheres

end CliffordAnalysis
