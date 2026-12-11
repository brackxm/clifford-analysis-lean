/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Transform.TwoIndexCliffordHermite
public import ClassicalAnalysis.DiracWeyl.HermitianCliffordHermiteRecurrence

/-!
# The Hermitean Clifford–Hermite polynomials

[BDeSS05c, §8]: on `ℝ^{2n}` the Rodrigues operators `D_{2p+1}^{(1)} = ∂_z† Δᵖ`,
`D_{2p+1}^{(2)} = ∂_z Δᵖ`, `D_{2p+2}^{(1)} = ∂_z ∂_z† Δᵖ`, `D_{2p+2}^{(2)} = ∂_z† ∂_z Δᵖ` applied to
the Gaussian `e^{−|z|²/2}` give `H(z, z†) e^{−|z|²/2}` with `H` a `ℂ_{2n}`-valued polynomial, the
**`h`-Clifford–Hermite polynomials** of Definition 8.1. Built on the smooth `ℂ_{2n}`-valued
functions (`smoothDiracWeylC`):

* `smoothDiracWeylC_D_mul_gaussianMulC` — `∂ⱼ e^{−|ξ|²/2} = e^{−|ξ|²/2} (∂ⱼ − ξⱼ)`, so the Gaussian
  carries every operator of the system to the same operator of the shifted system
  (`DiracWeylSystem.gaussShift`, `ClassicalAnalysis/DiracWeyl/HermitianGaussShift.lean`);
* `hCliffordHermiteOdd₁`, `hCliffordHermiteOdd₂`, `hCliffordHermiteEven₁`, `hCliffordHermiteEven₂` —
  `H_{2p+1}^{(1)} = (∂_z† − ½z) Δ'ᵖ 1`, `H_{2p+1}^{(2)} = (∂_z − ½z†) Δ'ᵖ 1`,
  `H_{2p+2}^{(1)} = (∂_z − ½z†)(∂_z† − ½z) Δ'ᵖ 1`, `H_{2p+2}^{(2)} = (∂_z† − ½z)(∂_z − ½z†) Δ'ᵖ 1`,
  `Δ' = ∑ⱼ (∂ⱼ − ξⱼ)²`;
* `hCliffordHermite_rodrigues` — the four Rodrigues formulae `D(e^{−|z|²/2}) = H e^{−|z|²/2}`;
* `hCliffordHermite_mem_clifPolyFun` — `H_{2p+1}` and `H_{2p+2}` are polynomials of degree
  `≤ 2p + 1`, `≤ 2p + 2` (`clifPolyFun`);
* `hCliffordHermite_sub_lead_mem_clifPolyFun` — their leading terms `−½ z |z|^{2p}`,
  `−½ z† |z|^{2p}`, `¼ z† z |z|^{2p}`, `¼ z z† |z|^{2p}`: the differences have lower degree;
* `hCliffordHermiteOdd₁_zero`, … — the low degree examples `H₁^{(1)} = −½ z`, `H₁^{(2)} = −½ z†`,
  `H₂^{(1)} = −½(β − ½ z† z)`, `H₂^{(2)} = −½(n − β − ½ z z†)`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open ClassicalAnalysis ClassicalAnalysis.DiracWeylSystem

namespace CliffordAnalysis

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "V" => CliffordCoordVec m
local notation "𝔖" => smoothDiracWeylC m

/-! ## The Gaussian -/

/-- **`∂ⱼ e^{−|ξ|²/2} = e^{−|ξ|²/2} (∂ⱼ − ξⱼ)`**. -/
theorem smoothDiracWeylC_D_mul_gaussianMulC (j : Fin m) :
    (𝔖).D j * gaussianMulC m = gaussianMulC m * ((𝔖).D j - (𝔖).X j) := by
  have hd : ∀ u : ℝ, deriv (fun u : ℝ => Real.exp (-u / 2)) u = -(Real.exp (-u / 2) / 2) :=
    fun u => ((Real.hasDerivAt_exp _).comp u ((hasDerivAt_id u).neg.div_const 2)).deriv.trans
      (by simp; ring)
  rw [gaussianMulC, smoothDiracWeylC_D_mul_radialMul]
  refine LinearMap.ext fun g => cliffordSmoothFun.ext fun ξ => ?_
  simp only [LinearMap.add_apply, LinearMap.smul_apply, mul_apply_eq_comp, map_sub,
    cliffordSmoothFun.add_apply, cliffordSmoothFun.sub_apply, cliffordSmoothFun.smul_apply,
    smoothRadialMulC_apply, smoothDiracWeylC_X_apply, hd, smul_smul, LinearMap.sub_apply]
  rw [sub_eq_add_neg, ← neg_smul]
  congr 2
  push_cast
  ring

theorem smoothDiracWeylC_G_mul_gaussianMulC (j : Fin m) :
    (𝔖).G j * gaussianMulC m = gaussianMulC m * (𝔖).G j :=
  smoothDiracWeylC_G_mul_radialMul _ _ j

/-! ## Polynomials of bounded degree -/

/-- `g` is a polynomial of degree `≤ d` (`clifPolyFun`). -/
def PolyLE (g : cliffordSmoothFun m) (d : ℕ) : Prop := (g : E → V) ∈ clifPolyFun m d

namespace PolyLE

variable {g h : cliffordSmoothFun m} {d e : ℕ}

theorem mono (hg : PolyLE g d) (hde : d ≤ e) : PolyLE g e := clifPolyFun_mono hde hg

theorem zero (d : ℕ) : PolyLE (0 : cliffordSmoothFun m) d := (clifPolyFun m d).zero_mem

theorem add (hg : PolyLE g d) (hh : PolyLE h d) : PolyLE (g + h) d := by
  unfold PolyLE; rw [Submodule.coe_add]; exact add_mem hg hh

theorem sub (hg : PolyLE g d) (hh : PolyLE h d) : PolyLE (g - h) d := by
  unfold PolyLE; rw [Submodule.coe_sub]; exact sub_mem hg hh

theorem smul (c : ℂ) (hg : PolyLE g d) : PolyLE (c • g) d := by
  unfold PolyLE; rw [Submodule.coe_smul]; exact Submodule.smul_mem _ c hg

theorem sum {ι : Type*} (s : Finset ι) {F : ι → cliffordSmoothFun m}
    (hF : ∀ i ∈ s, PolyLE (F i) d) : PolyLE (∑ i ∈ s, F i) d := by
  unfold PolyLE; rw [Submodule.coe_sum]; exact Submodule.sum_mem _ hF

theorem one (d : ℕ) : PolyLE (smoothOneC m) d := const_mem_clifPolyFun d _

theorem D (j : Fin m) (hg : PolyLE g d) : PolyLE ((𝔖).D j g) (d - 1) :=
  fderiv_apply_mem_clifPolyFun _ hg

theorem X (j : Fin m) (hg : PolyLE g d) : PolyLE ((𝔖).X j g) (d + 1) :=
  coord_smul_mem_clifPolyFun j hg

theorem G (j : Fin m) (hg : PolyLE g d) : PolyLE ((𝔖).G j g) d :=
  clm_comp_mem_clifPolyFun _ hg

/-- `Xₐ Dᵦ` keeps the degree. -/
private theorem X_D (a b : Fin m) (hg : PolyLE g d) : PolyLE ((𝔖).X a ((𝔖).D b g)) d := by
  rcases d with _ | d
  · have h0 : (𝔖).D b g = 0 := cliffordSmoothFun.ext fun ξ =>
      fderiv_eq_zero_of_mem_clifPolyFun_zero hg ξ _
    rw [h0, map_zero]; exact zero 0
  · simpa using X a (D b hg)

end PolyLE

/-! ## The Hermitean operators and the degree -/

variable {n : ℕ}

local notation "𝒮" => smoothDiracWeylC (n + n)

namespace PolyLE

variable {g : cliffordSmoothFun (n + n)} {d : ℕ}

theorem zCoord (j : Fin n) (hg : PolyLE g d) : PolyLE ((𝒮).zCoord j g) (d + 1) := by
  simp only [DiracWeylSystem.zCoord, LinearMap.add_apply, LinearMap.smul_apply]
  exact (X _ hg).add ((X _ hg).smul _)

theorem zcCoord (j : Fin n) (hg : PolyLE g d) : PolyLE ((𝒮).zcCoord j g) (d + 1) := by
  simp only [DiracWeylSystem.zcCoord, LinearMap.sub_apply, LinearMap.smul_apply]
  exact (X _ hg).sub ((X _ hg).smul _)

theorem dz (j : Fin n) (hg : PolyLE g d) : PolyLE ((𝒮).dz j g) (d - 1) := by
  simp only [DiracWeylSystem.dz, LinearMap.sub_apply, LinearMap.smul_apply]
  exact ((D _ hg).sub ((D _ hg).smul _)).smul _

theorem dzc (j : Fin n) (hg : PolyLE g d) : PolyLE ((𝒮).dzc j g) (d - 1) := by
  simp only [DiracWeylSystem.dzc, LinearMap.add_apply, LinearMap.smul_apply]
  exact ((D _ hg).add ((D _ hg).smul _)).smul _

theorem witt (j : Fin n) (hg : PolyLE g d) : PolyLE ((𝒮).witt j g) d := by
  rw [DiracWeylSystem.witt_eq]
  simp only [LinearMap.sub_apply, LinearMap.smul_apply]
  exact ((G _ hg).sub ((G _ hg).smul _)).smul _

theorem wittDagger (j : Fin n) (hg : PolyLE g d) : PolyLE ((𝒮).wittDagger j g) d := by
  rw [DiracWeylSystem.wittDagger_eq]
  simp only [LinearMap.neg_apply, LinearMap.add_apply, LinearMap.smul_apply]
  rw [← neg_one_smul ℂ]
  exact (((G _ hg).add ((G _ hg).smul _)).smul _).smul _

theorem hz (hg : PolyLE g d) : PolyLE ((𝒮).hz g) (d + 1) := by
  simp only [DiracWeylSystem.hz, LinearMap.sum_apply, mul_apply_eq_comp]
  exact sum _ fun j _ => witt j (zCoord j hg)

theorem hzDagger (hg : PolyLE g d) : PolyLE ((𝒮).hzDagger g) (d + 1) := by
  simp only [DiracWeylSystem.hzDagger, LinearMap.sum_apply, mul_apply_eq_comp]
  exact sum _ fun j _ => wittDagger j (zcCoord j hg)

theorem hDirac (hg : PolyLE g d) : PolyLE ((𝒮).hDirac g) (d - 1) := by
  simp only [DiracWeylSystem.hDirac, LinearMap.sum_apply, mul_apply_eq_comp]
  exact sum _ fun j _ => wittDagger j (dz j hg)

theorem hDiracDagger (hg : PolyLE g d) : PolyLE ((𝒮).hDiracDagger g) (d - 1) := by
  simp only [DiracWeylSystem.hDiracDagger, LinearMap.sum_apply, mul_apply_eq_comp]
  exact sum _ fun j _ => witt j (dzc j hg)

theorem hNormSq (hg : PolyLE g d) : PolyLE ((𝒮).hNormSq g) (d + 2) := by
  simp only [DiracWeylSystem.hNormSq, LinearMap.sum_apply, mul_apply_eq_comp]
  exact sum _ fun j _ => (zCoord j (zcCoord j hg)).mono (by omega)

theorem hNormSq_pow (p : ℕ) (hg : PolyLE g d) : PolyLE (((𝒮).hNormSq ^ p) g) (d + 2 * p) := by
  induction p with
  | zero => simpa using hg
  | succ p ih =>
    rw [pow_succ', mul_apply_eq_comp]
    exact (hNormSq ih).mono (by omega)

/-- `Δ' − |z|²` keeps the degree. -/
private theorem shiftLap_sub (hg : PolyLE g d) :
    PolyLE (((𝒮).gaussShift.laplacian - (𝒮).hNormSq) g) d := by
  rw [← normSq_eq_hNormSq, gaussShift_laplacian_sub_normSq, LinearMap.sum_apply]
  refine sum _ fun a _ => ?_
  simp only [LinearMap.sub_apply, mul_apply_eq_comp]
  refine ((D a (D a hg)).mono (by omega)).sub ((D a (X a hg)).mono (by omega)) |>.sub (X_D a a hg)

/-- `Δ'` raises the degree by at most two. -/
private theorem shiftLap (hg : PolyLE g d) : PolyLE ((𝒮).gaussShift.laplacian g) (d + 2) := by
  have h := ((shiftLap_sub hg).mono (by omega : d ≤ d + 2)).add (hNormSq hg)
  rwa [LinearMap.sub_apply, sub_add_cancel] at h

end PolyLE

/-! ## The `h`-Clifford–Hermite polynomials -/

variable (n) in
/-- **`H_{2p+1}^{(1)}`** [BDeSS05c, Definition 8.1]: `(∂_z† − ½z) Δ'ᵖ 1`. -/
def hCliffordHermiteOdd₁ (p : ℕ) : cliffordSmoothFun (n + n) :=
  ((𝒮).gaussShift.hDiracDagger * (𝒮).gaussShift.laplacian ^ p) (smoothOneC (n + n))

variable (n) in
/-- **`H_{2p+1}^{(2)}`** [BDeSS05c, Definition 8.1]: `(∂_z − ½z†) Δ'ᵖ 1`. -/
def hCliffordHermiteOdd₂ (p : ℕ) : cliffordSmoothFun (n + n) :=
  ((𝒮).gaussShift.hDirac * (𝒮).gaussShift.laplacian ^ p) (smoothOneC (n + n))

variable (n) in
/-- **`H_{2p+2}^{(1)}`** [BDeSS05c, Definition 8.1]: `(∂_z − ½z†)(∂_z† − ½z) Δ'ᵖ 1`. -/
def hCliffordHermiteEven₁ (p : ℕ) : cliffordSmoothFun (n + n) :=
  ((𝒮).gaussShift.hDirac * (𝒮).gaussShift.hDiracDagger * (𝒮).gaussShift.laplacian ^ p)
    (smoothOneC (n + n))

variable (n) in
/-- **`H_{2p+2}^{(2)}`** [BDeSS05c, Definition 8.1]: `(∂_z† − ½z)(∂_z − ½z†) Δ'ᵖ 1`. -/
def hCliffordHermiteEven₂ (p : ℕ) : cliffordSmoothFun (n + n) :=
  ((𝒮).gaussShift.hDiracDagger * (𝒮).gaussShift.hDirac * (𝒮).gaussShift.laplacian ^ p)
    (smoothOneC (n + n))

/-- **The Rodrigues formulae** [BDeSS05c, Definition 8.1]: `∂_z† Δᵖ e^{−|z|²/2} = H_{2p+1}^{(1)}
e^{−|z|²/2}`, `∂_z Δᵖ e^{−|z|²/2} = H_{2p+1}^{(2)} e^{−|z|²/2}`, `∂_z ∂_z† Δᵖ e^{−|z|²/2} =
H_{2p+2}^{(1)} e^{−|z|²/2}`, `∂_z† ∂_z Δᵖ e^{−|z|²/2} = H_{2p+2}^{(2)} e^{−|z|²/2}`. -/
theorem hCliffordHermite_rodrigues (p : ℕ) :
    ((𝒮).hDiracDagger * (𝒮).laplacian ^ p) (gaussianMulC _ (smoothOneC (n + n))) =
      gaussianMulC _ (hCliffordHermiteOdd₁ n p) ∧
    ((𝒮).hDirac * (𝒮).laplacian ^ p) (gaussianMulC _ (smoothOneC (n + n))) =
      gaussianMulC _ (hCliffordHermiteOdd₂ n p) ∧
    ((𝒮).hDirac * (𝒮).hDiracDagger * (𝒮).laplacian ^ p) (gaussianMulC _ (smoothOneC (n + n))) =
      gaussianMulC _ (hCliffordHermiteEven₁ n p) ∧
    ((𝒮).hDiracDagger * (𝒮).hDirac * (𝒮).laplacian ^ p) (gaussianMulC _ (smoothOneC (n + n))) =
      gaussianMulC _ (hCliffordHermiteEven₂ n p) := by
  obtain ⟨h1, h2, h3, h4⟩ := (𝒮).rodrigues_semiconj smoothDiracWeylC_D_mul_gaussianMulC
    smoothDiracWeylC_G_mul_gaussianMulC p
  exact ⟨LinearMap.congr_fun h1 _, LinearMap.congr_fun h2 _, LinearMap.congr_fun h3 _,
    LinearMap.congr_fun h4 _⟩

/-- `Δ'ᵖ 1` has degree `≤ 2p`, and `Δ'ᵖ 1 − |z|^{2p}` degree `≤ 2p − 1`. -/
private theorem shiftLap_pow_one (p : ℕ) :
    PolyLE (((𝒮).gaussShift.laplacian ^ p) (smoothOneC (n + n))) (2 * p) ∧
    PolyLE (((𝒮).gaussShift.laplacian ^ p) (smoothOneC (n + n)) -
      ((𝒮).hNormSq ^ p) (smoothOneC (n + n))) (2 * p - 1) := by
  induction p with
  | zero => simpa using ⟨PolyLE.one 0, PolyLE.zero 0⟩
  | succ p ih =>
    obtain ⟨h1, h2⟩ := ih
    refine ⟨by rw [pow_succ', mul_apply_eq_comp]; exact (PolyLE.shiftLap h1).mono (by omega), ?_⟩
    have e : ((𝒮).gaussShift.laplacian ^ (p + 1)) (smoothOneC (n + n)) -
        ((𝒮).hNormSq ^ (p + 1)) (smoothOneC (n + n)) =
        ((𝒮).gaussShift.laplacian - (𝒮).hNormSq) (((𝒮).gaussShift.laplacian ^ p) (smoothOneC (n + n))) +
          (𝒮).hNormSq (((𝒮).gaussShift.laplacian ^ p) (smoothOneC (n + n)) -
            ((𝒮).hNormSq ^ p) (smoothOneC (n + n))) := by
      rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, LinearMap.sub_apply, map_sub]
      abel
    rw [e]
    rcases p with _ | p
    · have h0 : ((𝒮).gaussShift.laplacian ^ 0) (smoothOneC (n + n)) -
          ((𝒮).hNormSq ^ 0) (smoothOneC (n + n)) = 0 := by simp
      rw [h0, map_zero, add_zero]
      exact (PolyLE.shiftLap_sub h1).mono (by omega)
    · exact ((PolyLE.shiftLap_sub h1).mono (by omega)).add ((PolyLE.hNormSq h2).mono (by omega))

/-- **`H_{2p+1}`, `H_{2p+2}` are polynomials of degree `≤ 2p + 1`, `≤ 2p + 2`**. -/
theorem hCliffordHermite_mem_clifPolyFun (p : ℕ) :
    PolyLE (hCliffordHermiteOdd₁ n p) (2 * p + 1) ∧ PolyLE (hCliffordHermiteOdd₂ n p) (2 * p + 1) ∧
    PolyLE (hCliffordHermiteEven₁ n p) (2 * p + 2) ∧
    PolyLE (hCliffordHermiteEven₂ n p) (2 * p + 2) := by
  have h := (shiftLap_pow_one (n := n) p).1
  have hA : ∀ {g : cliffordSmoothFun (n + n)} {d : ℕ}, PolyLE g d →
      PolyLE ((𝒮).gaussShift.hDiracDagger g) (d + 1) := fun hg => by
    rw [gaussShift_hDiracDagger, LinearMap.sub_apply, LinearMap.smul_apply]
    exact ((PolyLE.hDiracDagger hg).mono (by omega)).sub ((PolyLE.hz hg).smul _)
  have hB : ∀ {g : cliffordSmoothFun (n + n)} {d : ℕ}, PolyLE g d →
      PolyLE ((𝒮).gaussShift.hDirac g) (d + 1) := fun hg => by
    rw [gaussShift_hDirac, LinearMap.sub_apply, LinearMap.smul_apply]
    exact ((PolyLE.hDirac hg).mono (by omega)).sub ((PolyLE.hzDagger hg).smul _)
  refine ⟨hA h, hB h, ?_, ?_⟩
  · simpa [hCliffordHermiteEven₁, mul_apply_eq_comp] using hB (hA h)
  · simpa [hCliffordHermiteEven₂, mul_apply_eq_comp] using hA (hB h)

/-- `(∂_z† − ½z) g − (−½ z h) = ∂_z† g − ½ z (g − h)`. -/
private theorem shiftA_sub (g h : cliffordSmoothFun (n + n)) :
    (𝒮).gaussShift.hDiracDagger g - (-(1 / 2 : ℂ)) • (𝒮).hz h =
      (𝒮).hDiracDagger g - (1 / 2 : ℂ) • (𝒮).hz (g - h) := by
  rw [gaussShift_hDiracDagger, LinearMap.sub_apply, LinearMap.smul_apply, map_sub]
  module

private theorem shiftB_sub (g h : cliffordSmoothFun (n + n)) :
    (𝒮).gaussShift.hDirac g - (-(1 / 2 : ℂ)) • (𝒮).hzDagger h =
      (𝒮).hDirac g - (1 / 2 : ℂ) • (𝒮).hzDagger (g - h) := by
  rw [gaussShift_hDirac, LinearMap.sub_apply, LinearMap.smul_apply, map_sub]
  module

private theorem shiftBA_sub (g h : cliffordSmoothFun (n + n)) :
    (𝒮).gaussShift.hDirac ((𝒮).gaussShift.hDiracDagger g) -
        (1 / 4 : ℂ) • (𝒮).hzDagger ((𝒮).hz h) =
      (𝒮).hDirac ((𝒮).hDiracDagger g) - (1 / 2 : ℂ) • (𝒮).hDirac ((𝒮).hz g) -
        (1 / 2 : ℂ) • (𝒮).hzDagger ((𝒮).hDiracDagger g) +
        (1 / 4 : ℂ) • (𝒮).hzDagger ((𝒮).hz (g - h)) := by
  rw [gaussShift_hDirac, gaussShift_hDiracDagger]
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, map_sub, map_smul]
  module

private theorem shiftAB_sub (g h : cliffordSmoothFun (n + n)) :
    (𝒮).gaussShift.hDiracDagger ((𝒮).gaussShift.hDirac g) -
        (1 / 4 : ℂ) • (𝒮).hz ((𝒮).hzDagger h) =
      (𝒮).hDiracDagger ((𝒮).hDirac g) - (1 / 2 : ℂ) • (𝒮).hDiracDagger ((𝒮).hzDagger g) -
        (1 / 2 : ℂ) • (𝒮).hz ((𝒮).hDirac g) +
        (1 / 4 : ℂ) • (𝒮).hz ((𝒮).hzDagger (g - h)) := by
  rw [gaussShift_hDirac, gaussShift_hDiracDagger]
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, map_sub, map_smul]
  module

/-- **The leading terms** [BDeSS05c, Definition 8.1, "of degree `2p + 1`", "of degree `2p + 2`"]:
`H_{2p+1}^{(1)} + ½ z |z|^{2p}` and `H_{2p+1}^{(2)} + ½ z† |z|^{2p}` have degree `≤ 2p`,
`H_{2p+2}^{(1)} − ¼ z† z |z|^{2p}` and `H_{2p+2}^{(2)} − ¼ z z† |z|^{2p}` degree `≤ 2p + 1`. -/
theorem hCliffordHermite_sub_lead_mem_clifPolyFun (p : ℕ) :
    PolyLE (hCliffordHermiteOdd₁ n p -
      (-(1 / 2 : ℂ)) • (𝒮).hz (((𝒮).hNormSq ^ p) (smoothOneC (n + n)))) (2 * p) ∧
    PolyLE (hCliffordHermiteOdd₂ n p -
      (-(1 / 2 : ℂ)) • (𝒮).hzDagger (((𝒮).hNormSq ^ p) (smoothOneC (n + n)))) (2 * p) ∧
    PolyLE (hCliffordHermiteEven₁ n p -
      (1 / 4 : ℂ) • (𝒮).hzDagger ((𝒮).hz (((𝒮).hNormSq ^ p) (smoothOneC (n + n))))) (2 * p + 1) ∧
    PolyLE (hCliffordHermiteEven₂ n p -
      (1 / 4 : ℂ) • (𝒮).hz ((𝒮).hzDagger (((𝒮).hNormSq ^ p) (smoothOneC (n + n))))) (2 * p + 1) := by
  obtain ⟨h1, h2⟩ := shiftLap_pow_one (n := n) p
  set L := ((𝒮).gaussShift.laplacian ^ p) (smoothOneC (n + n)) with hL
  set N := ((𝒮).hNormSq ^ p) (smoothOneC (n + n))
  have hr : ∀ {T : Module.End ℂ (cliffordSmoothFun (n + n))} {e : ℕ},
      (∀ {g : cliffordSmoothFun (n + n)} {d : ℕ}, PolyLE g d → PolyLE (T g) (d + e)) →
      PolyLE (T (L - N)) (2 * p - 1 + e) ∧ (p = 0 → T (L - N) = 0) := fun hT =>
    ⟨hT h2, fun hp => by subst hp; simp [hL, N]⟩
  have hz1 := hr (T := (𝒮).hz) (e := 1) PolyLE.hz
  have hzd1 := hr (T := (𝒮).hzDagger) (e := 1) PolyLE.hzDagger
  have hzz := hr (T := (𝒮).hzDagger * (𝒮).hz) (e := 2) fun hg => by
    rw [mul_apply_eq_comp]; exact (PolyLE.hzDagger (PolyLE.hz hg)).mono (by omega)
  have hzz' := hr (T := (𝒮).hz * (𝒮).hzDagger) (e := 2) fun hg => by
    rw [mul_apply_eq_comp]; exact (PolyLE.hz (PolyLE.hzDagger hg)).mono (by omega)
  have fix : ∀ {w : cliffordSmoothFun (n + n)} {e d : ℕ}, PolyLE w (2 * p - 1 + e) →
      (p = 0 → w = 0) → 2 * p - 1 + e ≤ d ∨ p = 0 → PolyLE w d := fun hw h0 hd => by
    rcases hd with hd | hd
    · exact hw.mono hd
    · rw [h0 hd]; exact PolyLE.zero _
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hCliffordHermiteOdd₁, mul_apply_eq_comp, ← hL, shiftA_sub]
    exact ((PolyLE.hDiracDagger h1).mono (by omega)).sub
      ((fix (d := 2 * p) hz1.1 hz1.2 (by omega)).smul _)
  · rw [hCliffordHermiteOdd₂, mul_apply_eq_comp, ← hL, shiftB_sub]
    exact ((PolyLE.hDirac h1).mono (by omega)).sub
      ((fix (d := 2 * p) hzd1.1 hzd1.2 (by omega)).smul _)
  · rw [hCliffordHermiteEven₁, mul_apply_eq_comp, mul_apply_eq_comp, ← hL, shiftBA_sub]
    have h4 : PolyLE ((𝒮).hzDagger ((𝒮).hz (L - N))) (2 * p + 1) := by
      have := fix (d := 2 * p + 1) hzz.1 hzz.2 (by omega); rwa [mul_apply_eq_comp] at this
    exact ((((PolyLE.hDirac (PolyLE.hDiracDagger h1)).mono (by omega)).sub
      (((PolyLE.hDirac (PolyLE.hz h1)).mono (by omega)).smul _)).sub
      (((PolyLE.hzDagger (PolyLE.hDiracDagger h1)).mono (by omega)).smul _)).add (h4.smul _)
  · rw [hCliffordHermiteEven₂, mul_apply_eq_comp, mul_apply_eq_comp, ← hL, shiftAB_sub]
    have h4 : PolyLE ((𝒮).hz ((𝒮).hzDagger (L - N))) (2 * p + 1) := by
      have := fix (d := 2 * p + 1) hzz'.1 hzz'.2 (by omega); rwa [mul_apply_eq_comp] at this
    exact ((((PolyLE.hDiracDagger (PolyLE.hDirac h1)).mono (by omega)).sub
      (((PolyLE.hDiracDagger (PolyLE.hzDagger h1)).mono (by omega)).smul _)).sub
      (((PolyLE.hz (PolyLE.hDirac h1)).mono (by omega)).smul _)).add (h4.smul _)

/-! ## Low degree -/

theorem D_smoothOneC (j : Fin m) : (𝔖).D j (smoothOneC m) = 0 :=
  cliffordSmoothFun.ext fun ξ => by
    rw [smoothDiracWeylC_D_apply]
    show fderiv ℝ (fun _ : E => cliffordC m 1) ξ (unitVec j) = 0
    simp

private theorem hDirac_smoothOneC : (𝒮).hDirac (smoothOneC (n + n)) = 0 := by
  simp [DiracWeylSystem.hDirac, LinearMap.sum_apply, DiracWeylSystem.dz, D_smoothOneC]

private theorem hDiracDagger_smoothOneC : (𝒮).hDiracDagger (smoothOneC (n + n)) = 0 := by
  simp [DiracWeylSystem.hDiracDagger, LinearMap.sum_apply, DiracWeylSystem.dzc, D_smoothOneC]

private theorem hEuler_smoothOneC : (𝒮).hEuler (smoothOneC (n + n)) = 0 := by
  simp [DiracWeylSystem.hEuler, LinearMap.sum_apply, DiracWeylSystem.dz, D_smoothOneC]

private theorem hEulerDagger_smoothOneC : (𝒮).hEulerDagger (smoothOneC (n + n)) = 0 := by
  simp [DiracWeylSystem.hEulerDagger, LinearMap.sum_apply, DiracWeylSystem.dzc, D_smoothOneC]

/-- **The low degree examples** [BDeSS05c, §8]: `H₁^{(1)} = −½ z`, `H₁^{(2)} = −½ z†`,
`H₂^{(1)} = −½(β − ½ z† z)`, `H₂^{(2)} = −½(n − β − ½ z z†)`. -/
theorem hCliffordHermite_zero :
    hCliffordHermiteOdd₁ n 0 = (-(1 / 2 : ℂ)) • (𝒮).hz (smoothOneC (n + n)) ∧
    hCliffordHermiteOdd₂ n 0 = (-(1 / 2 : ℂ)) • (𝒮).hzDagger (smoothOneC (n + n)) ∧
    hCliffordHermiteEven₁ n 0 = (-(1 / 2 : ℂ)) •
      ((𝒮).spinEuler - (1 / 2 : ℂ) • ((𝒮).hzDagger * (𝒮).hz)) (smoothOneC (n + n)) ∧
    hCliffordHermiteEven₂ n 0 = (-(1 / 2 : ℂ)) •
      ((n : Module.End ℂ (cliffordSmoothFun (n + n))) - (𝒮).spinEuler -
        (1 / 2 : ℂ) • ((𝒮).hz * (𝒮).hzDagger)) (smoothOneC (n + n)) := by
  have e1 := LinearMap.congr_fun (𝒮).hz_mul_hDirac_add (smoothOneC (n + n))
  have e2 := LinearMap.congr_fun (𝒮).hzDagger_mul_hDiracDagger_add (smoothOneC (n + n))
  simp only [LinearMap.add_apply, mul_apply_eq_comp, hDirac_smoothOneC, hDiracDagger_smoothOneC,
    hEuler_smoothOneC, hEulerDagger_smoothOneC, map_zero, zero_add, add_zero, LinearMap.sub_apply]
    at e1 e2
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [hCliffordHermiteOdd₁, gaussShift_hDiracDagger, hDiracDagger_smoothOneC]
    module
  · simp [hCliffordHermiteOdd₂, gaussShift_hDirac, hDirac_smoothOneC]
    module
  · simp only [hCliffordHermiteEven₁, pow_zero, mul_one, mul_apply_eq_comp, gaussShift_hDirac,
      gaussShift_hDiracDagger, LinearMap.sub_apply, LinearMap.smul_apply, hDiracDagger_smoothOneC,
      zero_sub, map_neg, map_smul, e1]
    module
  · simp only [hCliffordHermiteEven₂, pow_zero, mul_one, mul_apply_eq_comp, gaussShift_hDirac,
      gaussShift_hDiracDagger, LinearMap.sub_apply, LinearMap.smul_apply, hDirac_smoothOneC,
      zero_sub, map_neg, map_smul, e2]
    module

/-- **The recurrences** [BDeSDeSS07, §4, (4.3) and after]: `H_{2p+2}^{(3)} = (−½z† + ∂_z)H_{2p+1}^{(1)}`,
`H_{2p+2}^{(4)} = (−½z + ∂_z†)H_{2p+1}^{(2)}`, `H_{2p+3}^{(1)} = 4(−½z + ∂_z†)H_{2p+2}^{(3)}`,
`H_{2p+3}^{(2)} = 4(−½z† + ∂_z)H_{2p+2}^{(4)}`, the recurrences within each type, and (4.7),
`H_{2p+2}^{(3)} + H_{2p+2}^{(4)} = ¼Δ'^{p+1}1` (types III, IV are `hCliffordHermiteEven₁`,
`hCliffordHermiteEven₂`). -/
theorem hCliffordHermite_recurrence (p : ℕ) :
    hCliffordHermiteEven₁ n p = (𝒮).gaussShift.hDirac (hCliffordHermiteOdd₁ n p) ∧
    hCliffordHermiteEven₂ n p = (𝒮).gaussShift.hDiracDagger (hCliffordHermiteOdd₂ n p) ∧
    hCliffordHermiteOdd₁ n (p + 1) = (4 : ℂ) • (𝒮).gaussShift.hDiracDagger (hCliffordHermiteEven₁ n p) ∧
    hCliffordHermiteOdd₂ n (p + 1) = (4 : ℂ) • (𝒮).gaussShift.hDirac (hCliffordHermiteEven₂ n p) ∧
    hCliffordHermiteOdd₁ n (p + 1) = (4 : ℂ) •
      ((𝒮).gaussShift.hDiracDagger * (𝒮).gaussShift.hDirac) (hCliffordHermiteOdd₁ n p) ∧
    hCliffordHermiteOdd₂ n (p + 1) = (4 : ℂ) •
      ((𝒮).gaussShift.hDirac * (𝒮).gaussShift.hDiracDagger) (hCliffordHermiteOdd₂ n p) ∧
    hCliffordHermiteEven₁ n (p + 1) = (4 : ℂ) •
      ((𝒮).gaussShift.hDirac * (𝒮).gaussShift.hDiracDagger) (hCliffordHermiteEven₁ n p) ∧
    hCliffordHermiteEven₂ n (p + 1) = (4 : ℂ) •
      ((𝒮).gaussShift.hDiracDagger * (𝒮).gaussShift.hDirac) (hCliffordHermiteEven₂ n p) ∧
    hCliffordHermiteEven₁ n p + hCliffordHermiteEven₂ n p =
      (1 / 4 : ℂ) • (((𝒮).gaussShift.laplacian ^ (p + 1)) (smoothOneC (n + n))) := by
  set T := (𝒮).gaussShift
  have h1 := LinearMap.congr_fun (T.hDiracDagger_mul_laplacian_pow_succ p) (smoothOneC (n + n))
  have h2 := LinearMap.congr_fun (T.hDirac_mul_laplacian_pow_succ p) (smoothOneC (n + n))
  have h3 := LinearMap.congr_fun (T.hDiracDagger_mul_laplacian_pow_succ' p) (smoothOneC (n + n))
  have h4 := LinearMap.congr_fun (T.hDirac_mul_laplacian_pow_succ' p) (smoothOneC (n + n))
  have h5 := LinearMap.congr_fun (T.hDirac_mul_hDiracDagger_mul_laplacian_pow_succ p)
    (smoothOneC (n + n))
  have h6 := LinearMap.congr_fun (T.hDiracDagger_mul_hDirac_mul_laplacian_pow_succ p)
    (smoothOneC (n + n))
  have h7 := LinearMap.congr_fun (T.hDirac_mul_hDiracDagger_add_mul_laplacian_pow p)
    (smoothOneC (n + n))
  simp only [LinearMap.smul_apply, LinearMap.add_apply] at h1 h2 h3 h4 h5 h6 h7
  refine ⟨?_, ?_, h1, h2, h3, h4, h5, h6, h7⟩ <;>
    simp only [hCliffordHermiteEven₁, hCliffordHermiteEven₂, hCliffordHermiteOdd₁,
      hCliffordHermiteOdd₂, mul_assoc, mul_apply_eq_comp, T]

/-- **(4.2)** [BDeSDeSS07, §4]: with the radial `H_{2p} = (−∂'_X)^{2p} 1 = ∂'^{2p}_X 1`, `∂'_X = ∂_X − X` the
Gaussian shift of `∂_X`, `H_{2p+1}^{(1)} = (−1)ᵖ(−½z + ∂_z†)H_{2p}`, `H_{2p+1}^{(2)} = (−1)ᵖ(−½z† + ∂_z)H_{2p}`,
`H_{2p+2}^{(3)} = (−1)ᵖ(−½z† + ∂_z)(−½z + ∂_z†)H_{2p}`, `H_{2p+2}^{(4)} = (−1)ᵖ(−½z + ∂_z†)(−½z† + ∂_z)H_{2p}`. -/
theorem hCliffordHermite_radial (p : ℕ) :
    hCliffordHermiteOdd₁ n p = ((-1 : ℂ) ^ p) • ((𝒮).gaussShift.hDiracDagger
      ((((𝒮).gaussShift.dirac) ^ (2 * p)) (smoothOneC (n + n)))) ∧
    hCliffordHermiteOdd₂ n p = ((-1 : ℂ) ^ p) • ((𝒮).gaussShift.hDirac
      ((((𝒮).gaussShift.dirac) ^ (2 * p)) (smoothOneC (n + n)))) ∧
    hCliffordHermiteEven₁ n p = ((-1 : ℂ) ^ p) • (((𝒮).gaussShift.hDirac * (𝒮).gaussShift.hDiracDagger)
      ((((𝒮).gaussShift.dirac) ^ (2 * p)) (smoothOneC (n + n)))) ∧
    hCliffordHermiteEven₂ n p = ((-1 : ℂ) ^ p) • (((𝒮).gaussShift.hDiracDagger * (𝒮).gaussShift.hDirac)
      ((((𝒮).gaussShift.dirac) ^ (2 * p)) (smoothOneC (n + n)))) := by
  have e : (((𝒮).gaussShift.dirac) ^ (2 * p)) = ((-1 : ℂ) ^ p) • (𝒮).gaussShift.laplacian ^ p := by
    rw [pow_mul, sq, dirac_mul_dirac, ← neg_one_smul ℂ (𝒮).gaussShift.laplacian, smul_pow]
  simp only [e, LinearMap.smul_apply, map_smul, smul_smul, ← mul_pow,
    show (-1 : ℂ) * -1 = 1 by norm_num, one_pow, one_smul]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [hCliffordHermiteEven₁, hCliffordHermiteEven₂, hCliffordHermiteOdd₁,
      hCliffordHermiteOdd₂, mul_apply_eq_comp]

end CliffordAnalysis
