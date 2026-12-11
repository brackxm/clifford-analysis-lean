/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hermitian.SpinorL2Orthogonality

/-!
# The spinors `𝔣†_ν I` are orthogonal with equal norms, and the coordinates in them

[BDeSL15, Remark 4] for the form `(x, y)_b = ∑ᵢ x̄ᵢ yᵢ` (in `ℂ_{2n}`, the `h`-inner product `[x†y]₀`):
for a vacuum `I` with a projection onto the spinors and generators skew for `(·, ·)_b`,

* `basisInner_spNu_self` — `(𝔣†_ν I, 𝔣†_ν I)_b = (I, I)_b` (`𝔣ⱼ𝔣ⱼ† = 1` on the vectors killed by
  `𝔣ⱼ`);
* `basisInner_spNu_eq_zero` — `(𝔣†_ν I, 𝔣†_ν' I)_b = 0` for `ν ≠ ν'`, from the orthogonality of the
  constant `g^ν = 𝔣†_ν I` (`hSphereForm_spB_eq_zero`) through the Gaussian;
* `spNuPoly` — the coordinate `G_ν` of an `S^r`-valued polynomial `G = ∑_ν G_ν 𝔣†_ν I`, and
  `eq_sum_spNuPoly`, `hPolyForm_eq_sum_spNuPoly` — `⟨G, G'⟩ = (I, I)_b ∑_ν φ(G_ν, G'_ν)` for any
  scalar form `φ`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MvPolynomial TensorProduct

open ClassicalAnalysis

namespace CliffordAnalysis

variable {A : Type*} [Ring A] [Algebra ℂ A] {ι : Type*} [Fintype ι] (b : Module.Basis ι ℂ A)

/-! ## The form on `A` -/

theorem basisInner_self_eq_zero {x : A} (h : basisInner b x x = 0) : x = 0 := by
  classical
  have hs : ∀ i, starRingEnd ℂ (b.coord i x) * b.coord i x = ((Complex.normSq (b.coord i x) : ℝ) : ℂ) :=
    fun i => by rw [mul_comm, Complex.mul_conj]
  have hfin : (Finset.univ : Finset ι).Nonempty ∨ (Finset.univ : Finset ι) = ∅ :=
    (Finset.univ.eq_empty_or_nonempty).symm
  rw [basisInner] at h
  simp only [hs] at h
  norm_cast at h
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => Complex.normSq_nonneg _).1 h
  refine b.ext_elem fun i => ?_
  have := h0 i (Finset.mem_univ i)
  rw [Complex.normSq_eq_zero] at this
  simpa using this

/-- `y ↦ (x, y)_b` as a linear functional. -/
def basisInnerL (x : A) : A →ₗ[ℂ] ℂ := ∑ i, starRingEnd ℂ (b.coord i x) • b.coord i

private theorem basisInnerL_apply (x y : A) : basisInnerL b x y = basisInner b x y := by
  simp [basisInnerL, basisInner, LinearMap.sum_apply]

/-! ## The spinors `𝔣†_ν I` -/

section Spinors

variable {b}

theorem witt_last_mul_spNu_restrict {k r : ℕ} {𝔊 : CliffordGens A (k + 1 + 1 + (k + 1 + 1))} {I : A}
    {ρ : A →ₗ[ℂ] A} (hV : SpinVacuum 𝔊 I ρ) (p : SGTP k r 0 0) :
    𝔊.witt (Fin.last (k + 1)) * spNu (hckRestrictGens 𝔊) I p = 0 := by
  obtain ⟨-, hfix⟩ := spB_mem hV.restrict p
  have h := (restrictProj_fixed hV hfix).1
  rw [spB_zero_zero, coefOp_tmul] at h
  simpa [hConst_one_tmul] using congrArg (hConst A (k + 1)) h

theorem basisInner_wittDagger_mul_self {n : ℕ} {𝔊 : CliffordGens A (n + n)}
    (hG : ∀ a x y, basisInner b (𝔊.G a * x) y = -basisInner b x (𝔊.G a * y)) (j : Fin n) {x : A}
    (hx : 𝔊.witt j * x = 0) :
    basisInner b (𝔊.wittDagger j * x) (𝔊.wittDagger j * x) = basisInner b x x := by
  rw [basisInner_wittDagger_mul b 𝔊 hG, ← mul_assoc]
  have h := 𝔊.witt_mul_wittDagger_add j j
  rw [ite_eq_left rfl] at h
  rw [show 𝔊.witt j * 𝔊.wittDagger j = 1 - 𝔊.wittDagger j * 𝔊.witt j by rw [← h]; abel, sub_mul,
    one_mul, mul_assoc, hx, mul_zero, sub_zero]

/-- **The spinors `𝔣†_ν I` have the norm of `I`.** -/
theorem basisInner_spNu_self :
    ∀ {k r : ℕ} {𝔊 : CliffordGens A (k + 1 + (k + 1))} {I : A} {ρ : A →ₗ[ℂ] A},
      SpinVacuum 𝔊 I ρ → (∀ a x y, basisInner b (𝔊.G a * x) y = -basisInner b x (𝔊.G a * y)) →
      ∀ ν : SGTP k r 0 0, basisInner b (spNu 𝔊 I ν) (spNu 𝔊 I ν) = basisInner b I I
  | 0, r, 𝔊, I, ρ, hV, hG, ν => by
    simp only [spNu]
    split_ifs
    · rfl
    · exact basisInner_wittDagger_mul_self hG 0 (hV.witt_I 0)
  | k + 1, r, 𝔊, I, ρ, hV, hG, ⟨x, ⟨p, h⟩⟩ => by
    obtain ⟨⟨c, hc⟩, ⟨d, hd⟩, e⟩ := x
    obtain rfl : c = 0 := by omega
    obtain rfl : d = 0 := by omega
    have ih := basisInner_spNu_self hV.restrict (fun _ => hG _) p
    simp only [spNu]
    split_ifs
    · exact ih
    · rw [basisInner_wittDagger_mul_self hG _ (witt_last_mul_spNu_restrict hV p), ih]

variable (b)

theorem hzGaussL_one {n : ℕ} : hzGaussL n 1 = ((Real.sqrt (2 * Real.pi) ^ (n + n) : ℝ) : ℂ) := by
  rw [hzGaussL_apply, ← integral_gaussian_eq, ← integral_complex_ofReal]
  congr 1; funext x
  simp [hzFn]

/-- **The spinors `𝔣†_ν I` of different chains are orthogonal.** -/
theorem basisInner_spNu_eq_zero {k r : ℕ} {𝔊 : CliffordGens A (k + 1 + (k + 1))} {I : A}
    {ρ : A →ₗ[ℂ] A} (hV : SpinVacuum 𝔊 I ρ)
    (hG : ∀ a x y, basisInner b (𝔊.G a * x) y = -basisInner b x (𝔊.G a * y)) {ν ν' : SGTP k r 0 0}
    (h : ν ≠ ν') : basisInner b (spNu 𝔊 I ν) (spNu 𝔊 I ν') = 0 := by
  have h0 := hSphereForm_spB_eq_zero b k hV hG ν ν' h
  have hP := ((mem_hPolySpin 𝔊).1 ((mem_hMonSpin 𝔊).1 (spB_mem hV ν).1).1).1
  have hQ := ((mem_hPolySpin 𝔊).1 ((mem_hMonSpin 𝔊).1 (spB_mem hV ν').1).1).1
  rw [← hGaussForm_eq_zero_iff b (by omega) hP hQ, spB_zero_zero, spB_zero_zero, hPolyForm_tmul,
    hzConjForm_apply, map_one, one_mul, hzGaussL_one] at h0
  refine (mul_eq_zero.1 h0).resolve_left ?_
  exact_mod_cast (pow_pos (Real.sqrt_pos.2 (by positivity)) _).ne'

/-! ## Coordinates -/

/-- **The coordinate `G_ν`** of `G = ∑_ν G_ν 𝔣†_ν I`: `(𝔣†_ν I, G)_b/(I, I)_b`. -/
def spNuPoly {k r : ℕ} (𝔊 : CliffordGens A (k + 1 + (k + 1))) (I : A) (ν : SGTP k r 0 0) :
    HPoly A (k + 1) →ₗ[ℂ] HZPoly (k + 1) :=
  (TensorProduct.rid ℂ (HZPoly (k + 1))).toLinearMap ∘ₗ
    ((basisInner b I I)⁻¹ • basisInnerL b (spNu 𝔊 I ν)).lTensor (HZPoly (k + 1))

theorem spNuPoly_tmul {k r : ℕ} (𝔊 : CliffordGens A (k + 1 + (k + 1))) (I : A) (ν : SGTP k r 0 0)
    (p : HZPoly (k + 1)) (y : A) :
    spNuPoly b 𝔊 I ν (p ⊗ₜ y) = ((basisInner b I I)⁻¹ * basisInner b (spNu 𝔊 I ν) y) • p := by
  simp [spNuPoly, basisInnerL_apply, smul_smul]

variable {k r : ℕ} {𝔊 : CliffordGens A (k + 1 + (k + 1))} {I : A} {ρ : A →ₗ[ℂ] A}
  (hV : SpinVacuum 𝔊 I ρ) (hG : ∀ a x y, basisInner b (𝔊.G a * x) y = -basisInner b x (𝔊.G a * y))

include hV hG

omit hG in
theorem basisInner_I_ne_zero : basisInner b I I ≠ 0 := fun h => hV.I_ne (basisInner_self_eq_zero b h)

open Classical in
theorem basisInner_spNu {ν ν' : SGTP k r 0 0} :
    basisInner b (spNu 𝔊 I ν) (spNu 𝔊 I ν') = if ν = ν' then basisInner b I I else 0 := by
  split_ifs with h
  · subst h; exact basisInner_spNu_self hV hG ν
  · exact basisInner_spNu_eq_zero b hV hG h

theorem spNuPoly_sum (G : SGTP k r 0 0 → HZPoly (k + 1)) (ν : SGTP k r 0 0) :
    spNuPoly b 𝔊 I ν (∑ ν', G ν' ⊗ₜ spNu 𝔊 I ν') = G ν := by
  classical
  simp only [map_sum, spNuPoly_tmul, basisInner_spNu b hV hG, mul_ite, mul_zero,
    inv_mul_cancel₀ (basisInner_I_ne_zero b hV), ite_smul, zero_smul, one_smul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- **An `S^r`-valued polynomial is `∑_ν G_ν 𝔣†_ν I` with `G_ν` its coordinates.** -/
theorem eq_sum_spNuPoly {G : HPoly A (k + 1)} (hρ : ρ.lTensor _ G = G)
    (hβ : (hPolyDW 𝔊).spinEuler G = (r : ℂ) • G) :
    G = ∑ ν : SGTP k r 0 0, spNuPoly b 𝔊 I ν G ⊗ₜ spNu 𝔊 I ν := by
  obtain ⟨Gν, rfl⟩ := exists_eq_sum_spNu hV hρ hβ
  simp only [spNuPoly_sum b hV hG]

/-- **`⟨∑ G_ν 𝔣†_ν I, ∑ G'_ν 𝔣†_ν I⟩ = (I, I)_b ∑_ν φ(G_ν, G'_ν)`.** -/
theorem hPolyForm_sum_spNu (φ : HZPoly (k + 1) →ₗ⋆[ℂ] HZPoly (k + 1) →ₗ[ℂ] ℂ)
    (G G' : SGTP k r 0 0 → HZPoly (k + 1)) :
    hPolyForm b φ (∑ ν, G ν ⊗ₜ spNu 𝔊 I ν) (∑ ν, G' ν ⊗ₜ spNu 𝔊 I ν) =
      basisInner b I I * ∑ ν, φ (G ν) (G' ν) := by
  classical
  simp only [map_sum, LinearMap.sum_apply, hPolyForm_tmul, basisInner_spNu b hV hG, mul_ite,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.mul_sum]
  exact Finset.sum_congr rfl fun ν _ => mul_comm _ _

end Spinors

end CliffordAnalysis
