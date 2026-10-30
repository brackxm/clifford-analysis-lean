/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Harmonic.Polyaxial.PolySphereAngularSymmetry
public import CliffordAnalysis.Spherical.Polyaxial.PolyaxialSignLaurent
public import CliffordAnalysis.Polynomial.HarmonicScalarPart

/-!
# `Γ_{ω_j}` is symmetric on a product of spheres

[DSS92, II.2.3.2, proof of the Lemma (iii), p. 237] uses that `Π_{(k)}` commutes with the
spherical Dirac operator `Γ_{ω_j}` of each block. On functions of class `C¹` near the product of
spheres of radii `ρ_j` this file proves the symmetry behind it,
`∫_S [\overline{Γ_{ω_j} f} g]₀ dΣ = ∫_S [f̄ Γ_{ω_j} g]₀ dΣ`:

* `smoothPartial_eq_fderiv` — the coordinate derivative `∂_i f` is `Df(x)(e_i)` where `f` is
  differentiable.
* `polyAngularDeriv`, `smoothBlockAngular_eq_sum_polyAngularDeriv` — **`Γ_S` through the angular
  derivatives**: `Γ_S f = −½ ∑_{a, b ∈ S} e_a e_b L_{ab} f`, `L_{ab} f = x_a ∂_b f − x_b ∂_a f`.
* `integral_scalar_polyAngularDeriv` — `∫_S [\overline{L_{ab} f} c g]₀ = −∫_S [f̄ c L_{ab} g]₀`
  (`integral_fderiv_polyAngularField_eq_zero`).
* `integral_scalar_smoothBlockAngular` — **the symmetry of `Γ_{ω_j}`**.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace CliffordAnalysis

section Partial

variable {n : ℕ}

/-- **The coordinate derivative is the Fréchet derivative along `e_i`.** -/
theorem smoothPartial_eq_fderiv (i : Fin n) {f : EuclideanPoint n → EuclideanCliffordAlgebra n}
    {x : EuclideanPoint n}
    (hf : DifferentiableAt ℝ (fun y => euclideanCliffordCoordinateEquiv n (f y)) x) :
    smoothPartial i f x = (euclideanCliffordCoordinateEquiv n).symm
      (fderiv ℝ (fun y => euclideanCliffordCoordinateEquiv n (f y)) x (Pi.single i 1)) := by
  unfold smoothPartial
  congr 1
  funext s
  have hx : Function.update x i (x i) = x := Function.update_eq_self i x
  have h1 : HasDerivAt (fun t => euclideanCliffordCoordinateEquiv n (f (Function.update x i t)))
      (fderiv ℝ (fun y => euclideanCliffordCoordinateEquiv n (f y)) x (Pi.single i 1)) (x i) := by
    have := (hx ▸ hf).hasFDerivAt.comp_hasDerivAt (x i) (hasDerivAt_update x i (x i))
    rw [hx] at this
    exact this
  exact (hasDerivAt_pi.1 h1 s).deriv

/-- **The angular derivative** `L_{ab} f(x) = Df(x)(x_a e_b − x_b e_a)`, in Clifford values. -/
def polyAngularDeriv (a b : Fin n) (f : EuclideanPoint n → EuclideanCliffordAlgebra n)
    (x : EuclideanPoint n) : EuclideanCliffordAlgebra n :=
  (euclideanCliffordCoordinateEquiv n).symm
    (fderiv ℝ (fun y => euclideanCliffordCoordinateEquiv n (f y)) x (polyAngularField a b x))

theorem polyAngularDeriv_eq {a b : Fin n} {f : EuclideanPoint n → EuclideanCliffordAlgebra n}
    {x : EuclideanPoint n}
    (hf : DifferentiableAt ℝ (fun y => euclideanCliffordCoordinateEquiv n (f y)) x) :
    polyAngularDeriv a b f x = x a • smoothPartial b f x - x b • smoothPartial a f x := by
  rw [polyAngularDeriv, polyAngularField, map_sub, map_smul, map_smul, map_sub, map_smul,
    map_smul, ← smoothPartial_eq_fderiv b hf, ← smoothPartial_eq_fderiv a hf]

/-- **`Γ_S` through the angular derivatives**: where `f` is differentiable,
`Γ_S f = −½ ∑_{a, b ∈ S} e_a e_b L_{ab} f`. -/
theorem smoothBlockAngular_eq_sum_polyAngularDeriv (S : Finset (Fin n))
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} {x : EuclideanPoint n}
    (hf : DifferentiableAt ℝ (fun y => euclideanCliffordCoordinateEquiv n (f y)) x) :
    smoothBlockAngular S f x = -(1 / 2 : ℝ) • ∑ a ∈ S, ∑ b ∈ S,
      euclideanCliffordGenerator a * euclideanCliffordGenerator b * polyAngularDeriv a b f x := by
  simp only [polyAngularDeriv_eq hf]
  obtain ⟨p, hp⟩ : ∃ p : Fin n → EuclideanCliffordAlgebra n, p = fun i => smoothPartial i f x :=
    ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e : Fin n → EuclideanCliffordAlgebra n, e = euclideanCliffordGenerator :=
    ⟨_, rfl⟩
  have hp' : ∀ i, smoothPartial i f x = p i := fun i => by rw [hp]
  simp only [hp', ← he]
  have hswap : ∀ a b, e b * e a = -(e a * e b) + (if a = b then (-2 : ℝ) else 0) • 1 :=
    fun a b => by
      have := euclideanCliffordGenerator_anticommutator a b
      rw [← he] at this
      rw [eq_neg_add_iff_add_eq, this]
      split_ifs <;> simp [two_smul, one_add_one_eq_two]
  -- the left side
  have hL : smoothBlockAngular S f x = -∑ a ∈ S, ∑ b ∈ S, x a • (e a * e b * p b) -
      ∑ a ∈ S, x a • p a := by
    simp only [smoothBlockAngular, smoothBlockPosition, smoothBlockDirac, smoothBlockEuler,
      Finset.mul_sum, Finset.smul_sum, hp', ← he, mul_assoc]
  -- the right side
  have hR : ∑ a ∈ S, ∑ b ∈ S, e a * e b * (x a • p b - x b • p a) =
      (2 : ℝ) • ∑ a ∈ S, ∑ b ∈ S, x a • (e a * e b * p b) + (2 : ℝ) • ∑ a ∈ S, x a • p a := by
    have hB : ∑ a ∈ S, ∑ b ∈ S, x b • (e a * e b * p a) =
        ∑ a ∈ S, ∑ b ∈ S, x a • (e b * e a * p b) := Finset.sum_comm
    have hC : ∀ a ∈ S, ∑ b ∈ S, x a • (e b * e a * p b) =
        -∑ b ∈ S, x a • (e a * e b * p b) + (x a * -2) • p a := fun a ha => by
      have : ∀ b, x a • (e b * e a * p b) =
          -(x a • (e a * e b * p b)) + (x a * if a = b then (-2 : ℝ) else 0) • p b := fun b => by
        rw [hswap, add_mul, neg_mul, smul_mul_assoc, one_mul, smul_add, smul_neg, smul_smul]
      simp only [this, Finset.sum_add_distrib, Finset.sum_neg_distrib, mul_ite, mul_zero,
        ite_smul, zero_smul, Finset.sum_ite_eq, ha, ↓reduceIte]
    simp only [mul_sub, mul_smul_comm, Finset.sum_sub_distrib]
    rw [hB, Finset.sum_congr rfl hC, Finset.sum_add_distrib, Finset.sum_neg_distrib]
    have hD : ∑ a ∈ S, (x a * -2) • p a = -((2 : ℝ) • ∑ a ∈ S, x a • p a) := by
      rw [Finset.smul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      module
    rw [hD]
    module
  rw [hL, hR, smul_add, smul_smul, smul_smul]
  norm_num
  rw [sub_eq_add_neg]

end Partial

/-! ## Integration by parts for `L_{ab}` -/

section Pairing

variable {n : ℕ}

/-- The pairing `(u, v) ↦ [ū c v]₀` in coordinates, a continuous bilinear form. -/
def scalarPairingCLM (c : EuclideanCliffordAlgebra n) :
    EuclideanCliffordCoordinates n →L[ℝ] EuclideanCliffordCoordinates n →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap ((LinearMap.toContinuousLinearMap :
    (EuclideanCliffordCoordinates n →ₗ[ℝ] ℝ) ≃ₗ[ℝ] _).toLinearMap ∘ₗ
    LinearMap.mk₂ ℝ (fun u v => cliffordScalarCoord n
      (cliffordConj ((euclideanCliffordCoordinateEquiv n).symm u) *
        (c * (euclideanCliffordCoordinateEquiv n).symm v)))
      (fun u u' v => by simp [add_mul])
      (fun r u v => by simp)
      (fun u v v' => by simp [mul_add])
      (fun r u v => by simp))

theorem scalarPairingCLM_apply (c : EuclideanCliffordAlgebra n)
    (u v : EuclideanCliffordCoordinates n) :
    scalarPairingCLM c u v = cliffordScalarCoord n
      (cliffordConj ((euclideanCliffordCoordinateEquiv n).symm u) *
        (c * (euclideanCliffordCoordinateEquiv n).symm v)) :=
  rfl

end Pairing

section Sphere

variable {N : ℕ} {m : Fin N → ℕ}

/-- `L_{ab}` integrated against a `C¹` pairing: `∫_S [\overline{L_{ab} f} c g]₀ =
−∫_S [f̄ c L_{ab} g]₀` over the product of spheres of radii `ρ_j`, `a, b` in one block. -/
theorem integral_scalar_polyAngularDeriv {f g : EuclideanPoint (polyDim m) →
      EuclideanCliffordAlgebra (polyDim m)} {U : Set (EuclideanPoint (polyDim m))}
    (hU : IsOpen U)
    (hf : ContDiffOn ℝ 1 (fun y => euclideanCliffordCoordinateEquiv (polyDim m) (f y)) U)
    (hg : ContDiffOn ℝ 1 (fun y => euclideanCliffordCoordinateEquiv (polyDim m) (g y)) U)
    (ρ : Fin N → ℝ) (hS : ∀ q, polySphereRadialPoint m ρ q ∈ U) (j : Fin N) (a b : Fin (m j))
    (c : EuclideanCliffordAlgebra (polyDim m)) :
    ∫ q, cliffordScalarCoord (polyDim m) (cliffordConj (polyAngularDeriv (polyIndex m j a)
        (polyIndex m j b) f (polySphereRadialPoint m ρ q)) *
          (c * g (polySphereRadialPoint m ρ q))) ∂polySphereMeasure m =
      -∫ q, cliffordScalarCoord (polyDim m) (cliffordConj (f (polySphereRadialPoint m ρ q)) *
        (c * polyAngularDeriv (polyIndex m j a) (polyIndex m j b) g
          (polySphereRadialPoint m ρ q))) ∂polySphereMeasure m := by
  obtain ⟨F, hF⟩ : ∃ F, F = fun y => euclideanCliffordCoordinateEquiv (polyDim m) (f y) :=
    ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G, G = fun y => euclideanCliffordCoordinateEquiv (polyDim m) (g y) :=
    ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = polySphereRadialPoint m ρ := ⟨_, rfl⟩
  rw [← hF] at hf
  rw [← hG] at hg
  rw [← hP] at hS ⊢
  have hcP : Continuous P := hP ▸ continuous_polySphereRadialPoint ρ
  have hFc : Continuous fun q => F (P q) := hf.continuousOn.comp_continuous hcP hS
  have hGc : Continuous fun q => G (P q) := hg.continuousOn.comp_continuous hcP hS
  have hF'c : Continuous fun q => fderiv ℝ F (P q) := (hf.continuousOn_fderiv_of_isOpen hU
    le_rfl).comp_continuous hcP hS
  have hG'c : Continuous fun q => fderiv ℝ G (P q) := (hg.continuousOn_fderiv_of_isOpen hU
    le_rfl).comp_continuous hcP hS
  have hV : Continuous fun q => polyAngularField (polyIndex m j a) (polyIndex m j b) (P q) :=
    (continuous_polyAngularField _ _).comp hcP
  have hdF : ∀ q, polyAngularDeriv (polyIndex m j a) (polyIndex m j b) f (P q) =
      (euclideanCliffordCoordinateEquiv (polyDim m)).symm (fderiv ℝ F (P q)
        (polyAngularField (polyIndex m j a) (polyIndex m j b) (P q))) := fun q => by
    rw [hF]; rfl
  have hdG : ∀ q, polyAngularDeriv (polyIndex m j a) (polyIndex m j b) g (P q) =
      (euclideanCliffordCoordinateEquiv (polyDim m)).symm (fderiv ℝ G (P q)
        (polyAngularField (polyIndex m j a) (polyIndex m j b) (P q))) := fun q => by
    rw [hG]; rfl
  have hfy : ∀ q, f (P q) = (euclideanCliffordCoordinateEquiv (polyDim m)).symm (F (P q)) :=
    fun q => by simp [hF]
  have hgy : ∀ q, g (P q) = (euclideanCliffordCoordinateEquiv (polyDim m)).symm (G (P q)) :=
    fun q => by simp [hG]
  simp only [hdF, hdG, hfy, hgy, ← scalarPairingCLM_apply]
  have hint₁ : Integrable (fun q => scalarPairingCLM c (fderiv ℝ F (P q)
      (polyAngularField (polyIndex m j a) (polyIndex m j b) (P q))) (G (P q)))
      (polySphereMeasure m) :=
    (((scalarPairingCLM c).continuous.comp (hF'c.clm_apply hV)).clm_apply
      hGc).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint₂ : Integrable (fun q => scalarPairingCLM c (F (P q)) (fderiv ℝ G (P q)
      (polyAngularField (polyIndex m j a) (polyIndex m j b) (P q)))) (polySphereMeasure m) :=
    (((scalarPairingCLM c).continuous.comp hFc).clm_apply
      (hG'c.clm_apply hV)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [eq_neg_iff_add_eq_zero, ← integral_add hint₁ hint₂]
  by_cases hab : a = b
  · subst hab
    simp [polyAngularField]
  have hH : ContDiffOn ℝ 1 (fun y => scalarPairingCLM c (F y) (G y)) U :=
    ((scalarPairingCLM c).contDiff.comp_contDiffOn hf).clm_apply hg
  have key := integral_fderiv_polyAngularField_eq_zero hU hH ρ (hP ▸ hS) j hab
  rw [← hP] at key
  rw [← key]
  refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
  have hFd : DifferentiableAt ℝ F (P q) :=
    (hf.contDiffAt (hU.mem_nhds (hS q))).differentiableAt one_ne_zero
  have hGd : DifferentiableAt ℝ G (P q) :=
    (hg.contDiffAt (hU.mem_nhds (hS q))).differentiableAt one_ne_zero
  dsimp only
  rw [((scalarPairingCLM c).hasFDerivAt_of_bilinear hFd.hasFDerivAt hGd.hasFDerivAt).fderiv]
  simp only [ContinuousLinearMap.precompR, ContinuousLinearMap.precompL, add_apply,
    ContinuousLinearMap.compL_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply]
  rw [add_comm]

theorem polyAngularDeriv_swap {n : ℕ} (a b : Fin n) (f : EuclideanPoint n →
    EuclideanCliffordAlgebra n) (x : EuclideanPoint n) :
    polyAngularDeriv b a f x = -polyAngularDeriv a b f x := by
  have h : polyAngularField b a x = -polyAngularField a b x := by
    simp only [polyAngularField, neg_sub]
  rw [polyAngularDeriv, polyAngularDeriv, h, map_neg, map_neg]

theorem scalarPairingCLM_eq {n : ℕ} (c u v : EuclideanCliffordAlgebra n) :
    cliffordScalarCoord n (cliffordConj u * (c * v)) = scalarPairingCLM c
      (euclideanCliffordCoordinateEquiv n u) (euclideanCliffordCoordinateEquiv n v) := by
  simp [scalarPairingCLM_apply]

/-- **`Γ_{ω_j}` is symmetric on the product of spheres** ([DSS92, II.2.3.2, proof of the Lemma
(iii), p. 237]): for `f`, `g` of class `C¹` on an open set containing the product of spheres of
radii `ρ_j`, `∫_S [\overline{Γ_{ω_j} f} g]₀ dΣ = ∫_S [f̄ Γ_{ω_j} g]₀ dΣ` on that product. -/
theorem integral_scalar_smoothBlockAngular {f g : EuclideanPoint (polyDim m) →
      EuclideanCliffordAlgebra (polyDim m)} {U : Set (EuclideanPoint (polyDim m))}
    (hU : IsOpen U)
    (hf : ContDiffOn ℝ 1 (fun y => euclideanCliffordCoordinateEquiv (polyDim m) (f y)) U)
    (hg : ContDiffOn ℝ 1 (fun y => euclideanCliffordCoordinateEquiv (polyDim m) (g y)) U)
    (ρ : Fin N → ℝ) (hS : ∀ q, polySphereRadialPoint m ρ q ∈ U) (j : Fin N) :
    ∫ q, cliffordScalarCoord (polyDim m) (cliffordConj (smoothBlockAngular (polyBlock m j) f
        (polySphereRadialPoint m ρ q)) * g (polySphereRadialPoint m ρ q)) ∂polySphereMeasure m =
      ∫ q, cliffordScalarCoord (polyDim m) (cliffordConj (f (polySphereRadialPoint m ρ q)) *
        smoothBlockAngular (polyBlock m j) g (polySphereRadialPoint m ρ q))
          ∂polySphereMeasure m := by
  obtain ⟨P, hP⟩ : ∃ P, P = polySphereRadialPoint m ρ := ⟨_, rfl⟩
  rw [← hP] at hS ⊢
  have hcP : Continuous P := hP ▸ continuous_polySphereRadialPoint ρ
  have hdf : ∀ q, DifferentiableAt ℝ (fun y => euclideanCliffordCoordinateEquiv (polyDim m)
      (f y)) (P q) := fun q => (hf.contDiffAt (hU.mem_nhds (hS q))).differentiableAt one_ne_zero
  have hdg : ∀ q, DifferentiableAt ℝ (fun y => euclideanCliffordCoordinateEquiv (polyDim m)
      (g y)) (P q) := fun q => (hg.contDiffAt (hU.mem_nhds (hS q))).differentiableAt one_ne_zero
  obtain ⟨e, he⟩ : ∃ e : Fin (m j) → EuclideanCliffordAlgebra (polyDim m),
      e = fun a => euclideanCliffordGenerator (polyIndex m j a) := ⟨_, rfl⟩
  -- continuity of the pieces
  have hFc : Continuous fun q => euclideanCliffordCoordinateEquiv (polyDim m) (f (P q)) :=
    hf.continuousOn.comp_continuous hcP hS
  have hGc : Continuous fun q => euclideanCliffordCoordinateEquiv (polyDim m) (g (P q)) :=
    hg.continuousOn.comp_continuous hcP hS
  have hLc : ∀ (h : EuclideanPoint (polyDim m) → EuclideanCliffordAlgebra (polyDim m)),
      ContDiffOn ℝ 1 (fun y => euclideanCliffordCoordinateEquiv (polyDim m) (h y)) U →
      ∀ a b : Fin (m j), Continuous fun q => euclideanCliffordCoordinateEquiv (polyDim m)
        (polyAngularDeriv (polyIndex m j a) (polyIndex m j b) h (P q)) := by
    intro h hh a b
    simp only [polyAngularDeriv, LinearEquiv.apply_symm_apply]
    exact ((hh.continuousOn_fderiv_of_isOpen hU le_rfl).comp_continuous hcP hS).clm_apply
      ((continuous_polyAngularField _ _).comp hcP)
  have hint : ∀ c (X Y : PolySphere m → EuclideanCliffordAlgebra (polyDim m)),
      (Continuous fun q => euclideanCliffordCoordinateEquiv (polyDim m) (X q)) →
      (Continuous fun q => euclideanCliffordCoordinateEquiv (polyDim m) (Y q)) →
      Integrable (fun q => cliffordScalarCoord (polyDim m) (cliffordConj (X q) * (c * Y q)))
        (polySphereMeasure m) := fun c X Y hX hY => by
    simp only [scalarPairingCLM_eq]
    exact (((scalarPairingCLM c).continuous.comp hX).clm_apply hY).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  -- the block sum as a sum over `Fin (m j)`
  have hsum : ∀ (h : EuclideanPoint (polyDim m) → EuclideanCliffordAlgebra (polyDim m)) q,
      DifferentiableAt ℝ (fun y => euclideanCliffordCoordinateEquiv (polyDim m) (h y)) (P q) →
      smoothBlockAngular (polyBlock m j) h (P q) = -(1 / 2 : ℝ) • ∑ a, ∑ b,
        e a * e b * polyAngularDeriv (polyIndex m j a) (polyIndex m j b) h (P q) := by
    intro h q hh
    rw [smoothBlockAngular_eq_sum_polyAngularDeriv _ hh, polyBlock, Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk, Finset.sum_map, he]
  have hconj : ∀ a b, cliffordConj (e a * e b) = e b * e a := fun a b => by
    simp [he, cliffordConj_mul]
  -- the left side
  have hL : ∀ q, cliffordScalarCoord (polyDim m) (cliffordConj (smoothBlockAngular
      (polyBlock m j) f (P q)) * g (P q)) = -(1 / 2 : ℝ) * ∑ a, ∑ b,
        cliffordScalarCoord (polyDim m) (cliffordConj (polyAngularDeriv (polyIndex m j a)
          (polyIndex m j b) f (P q)) * (e b * e a * g (P q))) := fun q => by
    rw [hsum f q (hdf q), map_smul, map_sum, smul_mul_assoc, map_smul, smul_eq_mul]
    have hce : ∀ a, cliffordConj (e a) = -e a := fun a => by simp [he]
    simp only [map_sum, Finset.sum_mul, cliffordConj_mul, hce, mul_assoc, neg_mul, mul_neg,
      neg_neg]
  have hR : ∀ q, cliffordScalarCoord (polyDim m) (cliffordConj (f (P q)) *
      smoothBlockAngular (polyBlock m j) g (P q)) = -(1 / 2 : ℝ) * ∑ a, ∑ b,
        cliffordScalarCoord (polyDim m) (cliffordConj (f (P q)) * (e a * e b *
          polyAngularDeriv (polyIndex m j a) (polyIndex m j b) g (P q))) := fun q => by
    rw [hsum g q (hdg q), mul_smul_comm, map_smul, smul_eq_mul]
    simp only [Finset.mul_sum, map_sum]
  simp only [hL, hR]
  rw [integral_const_mul, integral_const_mul]
  congr 1
  rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ =>
      hint _ _ _ (hLc f hf a b) hGc,
    integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ =>
      hint _ _ _ hFc (hLc g hg a b)]
  simp only [fun a => integral_finsetSum (μ := polySphereMeasure m) Finset.univ fun b _ =>
      hint (e b * e a) _ _ (hLc f hf a b) hGc,
    fun a => integral_finsetSum (μ := polySphereMeasure m) Finset.univ fun b _ =>
      hint (e a * e b) _ _ hFc (hLc g hg a b)]
  simp only [hP] at hS
  have hS' : ∀ q, polySphereRadialPoint m ρ q ∈ U := hS
  subst hP
  simp only [integral_scalar_polyAngularDeriv hU hf hg ρ hS' j, Finset.sum_neg_distrib]
  conv_lhs => rw [Finset.sum_comm]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← integral_neg]
  refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
  simp only [polyAngularDeriv_swap (polyIndex m j b), mul_neg, map_neg]

end Sphere

end CliffordAnalysis
