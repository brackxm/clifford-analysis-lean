/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hermitian.HermitianCliffordHermiteWavelets

/-!
# The Hermitean Clifford–Hermite continuous wavelet transforms on `ℋ^±`

[BDeSDeSS08b, §§5–7]: the transforms `T_{(i)}[g](a, b) = ∫ (ψ^{(i) a,b})† g` of `g ∈ L²(ℝ^{2n}; ℂ_{2n})`
(`cliffordWaveletTransform (hchWaveletᵢ n p)`, the translation `b ∈ ℝ^{2n}` the paper's `B = b − b†`),
on the decomposition `L² = ℋ⁺ ⊕ ℋ⁻`, `ℋ^± = {g | ℙ_h^± g = g}` of `Hermitian/HermitianHeaviside.lean`:

* `cliffordWaveletTransform_eq_zero_of_mem_hPlus` — **the kernels**: `T_{(1)}[g⁺] = T_{(4)}[g⁺] = 0`,
  `T_{(2)}[g⁻] = T_{(3)}[g⁻] = 0` (`w† Ψ_h^+ = 0`, …), so `T_{(1)}[g] = T_{(1)}[g⁻]`, … (`hchCWT_pMinus`);
* `hchWavelet₁_sub_hchWavelet₂`, `hchWavelet₃_add_hchWavelet₄` — the radial Clifford–Hermite wavelets
  `ψ_{2p+1}(X) = 2(−1)^{p−1}(ψ^{(1)} − ψ^{(2)})`, `ψ_{2p+2}(X) = 4(−1)^{p−1}(ψ^{(3)} + ψ^{(4)})` of §7, so that
  on `ℋ⁻` the transform `T_{(1)}` is `(−1)^{p+1}/2` times the admissible Clifford–Hermite transform
  `T_{2p+1}` of [BS00] (`cliffordWaveletAdmissible_cliffordHermiteWaveletC`), and the same for the other
  types; **the Parseval formulae** (5.5), (6.1) and their analogues for types three and four,
  `[T_{(i)}h, T_{(i)}g] = C ∫ h†g` for `g ∈ ℋ^∓` and every `h ∈ L²` (`hchCWT_parseval`), with
  `C_{(1)} = (2π)^{2n}(2p)!/8`, `C_{(3)} = (2π)^{2n}(2p+1)!/32` and `[F, G] = ∫ F†G a^{−(2n+1)} da db`
  (the measure `cliffordWaveletMeasure (n + n) 1`), which is the isometry and, tested against `h`, the
  reconstruction formulae (5.6);
* `hchWavelet_admissibility_odd`, `hchWavelet_admissibility_even` — the admissibility kernels (5.4) and
  §6.2: `∫₀^∞ F[ψ^{(1)}](aw)(F[ψ^{(1)}](aw))† da/a = (2p)!/8 Ψ_h^−`, `… F[ψ^{(3)}] … = (2p+1)!/32 Ψ_h^+`;
* `hchCWT_frequency` — the frequency forms (5.2) of the four transforms of a Schwartz signal,
  `T_{(1)}[g](a, b) = (−1)^{p+1}(i/2) a^{n+2p+1} ∫ e^{i⟨b,u⟩} |u|^{2p} e^{−a²|u|²/2} w† F[g](u) dV(U)`, …;
* `hchCWT_refines` — §7: `G_{2p+1} = 2(−1)^{p−1}(T_{(1)}[g⁻] − T_{(2)}[g⁺])`,
  `G_{2p+2} = 4(−1)^{p−1}(T_{(3)}[g⁺] + T_{(4)}[g⁻])`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ClassicalAnalysis ClassicalAnalysis.DiracWeylSystem ClassicalAnalysis.AnticommInvolutions
  SchwartzMap FourierTransform
open scoped ComplexInnerProductSpace TensorProduct

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔚" => schwartzDiracWeyl (n + n)
local notation "𝔈" => complexEucGens (n + n)
local notation "𝔼" => EuclideanSpace ℝ (Fin (n + n))
local notation "V" => CliffordCoordVec (n + n)
local notation "L2" => Lp (CliffordCoordVec (n + n)) 2 (volume : Measure (EuclideanSpace ℝ (Fin (n + n))))

/-! ## The radial Clifford–Hermite wavelets (§7) -/

private theorem cliffordHermiteWaveletC_eq_dirac_pow (ℓ : ℕ) :
    cliffordHermiteWaveletC (n + n) ℓ = ((-1 : ℂ) ^ ℓ) • (((𝔚).dirac ^ ℓ) (gaussianC (n + n))) := by
  ext x : 1
  rw [cliffordHermiteWaveletC_apply, smul_apply, dirac_pow_gaussianC_apply, smul_smul, ← mul_assoc, ← mul_pow,
    show (-1 : ℂ) * (-1) = 1 by norm_num, one_pow, one_mul, cliffordHermiteWavelet, map_smul,
    norm_sq_eq_euclideanNormSq_ofLp, Complex.coe_smul, neg_div]

/-- `∂_X^{2p+1} = (−1)ᵖ 2 (∂_z† − ∂_z) Δᵖ`. -/
private theorem dirac_pow_two_mul_add_one (p : ℕ) :
    (𝔚).dirac ^ (2 * p + 1) = ((2 : ℂ) * (-1) ^ p) • (((𝔚).hDiracDagger - (𝔚).hDirac) * (𝔚).laplacian ^ p) := by
  rw [pow_succ', pow_mul, sq, dirac_mul_dirac, ← neg_one_smul ℂ (𝔚).laplacian, smul_pow, mul_smul_comm,
    dirac_eq, smul_mul_assoc, smul_smul, mul_comm]

/-- `∂_{X|}^{2p+1} = (−1)ᵖ (−2i) (∂_z† + ∂_z) Δᵖ`. -/
private theorem twistedDirac_pow_two_mul_add_one (p : ℕ) :
    (𝔚).twistedDirac ^ (2 * p + 1) =
      ((-2 * Complex.I) * (-1) ^ p) • (((𝔚).hDiracDagger + (𝔚).hDirac) * (𝔚).laplacian ^ p) := by
  rw [pow_succ', pow_mul, sq, twistedDirac_mul_twistedDirac, ← neg_one_smul ℂ (𝔚).laplacian, smul_pow,
    mul_smul_comm, twistedDirac_eq, smul_mul_assoc, smul_smul, mul_comm]

private theorem neg_one_pow_two_mul (p : ℕ) : (-1 : ℂ) ^ (2 * p) = 1 := Even.neg_one_pow ⟨p, by ring⟩

/-- `∂_X^{2p+2} = ∂_{X|}^{2p+2} = (−1)^{p+1} Δ^{p+1}`. -/
private theorem dirac_pow_two_mul_add_two (p : ℕ) :
    (𝔚).dirac ^ (2 * p + 2) = ((-1 : ℂ) ^ (p + 1)) • (𝔚).laplacian ^ (p + 1) ∧
      (𝔚).twistedDirac ^ (2 * p + 2) = ((-1 : ℂ) ^ (p + 1)) • (𝔚).laplacian ^ (p + 1) := by
  rw [show 2 * p + 2 = 2 * (p + 1) by ring, pow_mul (𝔚).dirac, pow_mul (𝔚).twistedDirac, sq, sq,
    dirac_mul_dirac, twistedDirac_mul_twistedDirac, ← neg_one_smul ℂ (𝔚).laplacian, smul_pow]
  exact ⟨rfl, rfl⟩

/-- **[BDeSDeSS08b, §7]**: `ψ_{2p+1}(X) = 2(−1)^{p−1}(ψ_{2p+1}^{(1)} − ψ_{2p+1}^{(2)})`. -/
theorem cliffordHermiteWaveletC_odd (p : ℕ) :
    cliffordHermiteWaveletC (n + n) (2 * p + 1) =
      ((2 : ℂ) * (-1) ^ (p + 1)) • (hchWavelet₁ n p - hchWavelet₂ n p) := by
  rw [cliffordHermiteWaveletC_eq_dirac_pow, dirac_pow_two_mul_add_one, LinearMap.smul_apply, sub_mul,
    LinearMap.sub_apply, smul_smul, hchWavelet₁, hchWavelet₂, pow_succ, neg_one_pow_two_mul]
  congr 1
  ring

/-- **[BDeSDeSS08b, §7]**: `ψ_{2p+2}(X) = 4(−1)^{p−1}(ψ_{2p+2}^{(3)} + ψ_{2p+2}^{(4)})`. -/
theorem cliffordHermiteWaveletC_even (p : ℕ) :
    cliffordHermiteWaveletC (n + n) (2 * p + 2) =
      ((4 : ℂ) * (-1) ^ (p + 1)) • (hchWavelet₃ n p + hchWavelet₄ n p) := by
  rw [cliffordHermiteWaveletC_eq_dirac_pow, (dirac_pow_two_mul_add_two p).1, hchWavelet₃, hchWavelet₄,
    ← LinearMap.add_apply, hDirac_mul_hDiracDagger_add_mul_laplacian_pow, LinearMap.smul_apply,
    LinearMap.smul_apply, smul_smul, smul_smul, show 2 * p + 2 = 2 * (p + 1) by ring, neg_one_pow_two_mul]
  congr 1
  ring

variable (n) in
/-- **The wavelets `ψ_ℓ(X|) = (−1)^ℓ ∂_{X|}^ℓ e^{−|X|²/2}`** of §7. -/
def twistedWavelet (ℓ : ℕ) : CliffordSchwartz (n + n) :=
  ((-1 : ℂ) ^ ℓ) • (((𝔚).twistedDirac ^ ℓ) (gaussianC (n + n)))

/-- **[BDeSDeSS08b, §7]**: `ψ_{2p+1}(X|) = (2/i)(−1)^{p−1}(ψ_{2p+1}^{(1)} + ψ_{2p+1}^{(2)})`. -/
theorem twistedWavelet_odd (p : ℕ) :
    twistedWavelet n (2 * p + 1) = ((2 / Complex.I) * (-1) ^ (p + 1)) • (hchWavelet₁ n p + hchWavelet₂ n p) := by
  rw [twistedWavelet, twistedDirac_pow_two_mul_add_one, LinearMap.smul_apply, add_mul, LinearMap.add_apply,
    smul_smul, hchWavelet₁, hchWavelet₂, pow_succ, neg_one_pow_two_mul, div_eq_mul_inv, Complex.inv_I]
  congr 1
  ring

/-- **[BDeSDeSS08b, §7]**: `ψ_{2p+2}(X|) = ψ_{2p+2}(X)`. -/
theorem twistedWavelet_even (p : ℕ) :
    twistedWavelet n (2 * p + 2) = cliffordHermiteWaveletC (n + n) (2 * p + 2) := by
  rw [twistedWavelet, cliffordHermiteWaveletC_eq_dirac_pow, (dirac_pow_two_mul_add_two p).1,
    (dirac_pow_two_mul_add_two p).2]

/-! ## The transform on `L²`: linearity and the `ℂ_m`-valued Parseval formula -/

section General

variable {m : ℕ}

private theorem cliffordWaveletTransform_add_L2 (ψ : 𝓢(EuclideanSpace ℝ (Fin m), CliffordCoordVec m)) {a : ℝ}
    (ha : 0 < a) (b : EuclideanSpace ℝ (Fin m))
    (f g : Lp (CliffordCoordVec m) 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))) :
    cliffordWaveletTransform ψ (f + g : Lp (CliffordCoordVec m) 2 volume) a b =
      cliffordWaveletTransform ψ f a b + cliffordWaveletTransform ψ g a b := by
  simp only [cliffordWaveletTransform_eq_sum_inner ψ ha b, inner_add_right, add_smul, Finset.sum_add_distrib]

private theorem integrable_cliffordPairingC_family (ψ : 𝓢(EuclideanSpace ℝ (Fin m), CliffordCoordVec m)) {a : ℝ}
    (ha : 0 < a) (b : EuclideanSpace ℝ (Fin m))
    (g : Lp (CliffordCoordVec m) 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))) :
    Integrable fun x => cliffordPairingC m (cliffordWaveletFamily ψ a b x) ((g : EuclideanSpace ℝ (Fin m) →
      CliffordCoordVec m) x) := by
  have h := (cliffordWaveletFamilySchwartz m ψ ha b).memLp 2 (μ := (volume : Measure (EuclideanSpace ℝ (Fin m))))
  exact integrable_cliffordPairingC_of_memLp h (Lp.memLp g)

/-- `T_{ψ−φ} g = T_ψ g − T_φ g`. -/
private theorem cliffordWaveletTransform_sub_left (ψ φ : 𝓢(EuclideanSpace ℝ (Fin m), CliffordCoordVec m)) {a : ℝ}
    (ha : 0 < a) (b : EuclideanSpace ℝ (Fin m))
    (g : Lp (CliffordCoordVec m) 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))) :
    cliffordWaveletTransform (ψ - φ) g a b = cliffordWaveletTransform ψ g a b - cliffordWaveletTransform φ g a b := by
  rw [cliffordWaveletTransform, cliffordWaveletTransform, cliffordWaveletTransform,
    ← integral_sub (integrable_cliffordPairingC_family ψ ha b g) (integrable_cliffordPairingC_family φ ha b g)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [cliffordWaveletFamily, sub_apply, smul_sub, map_sub]

/-- `T_{ψ+φ} g = T_ψ g + T_φ g`. -/
private theorem cliffordWaveletTransform_add_left (ψ φ : 𝓢(EuclideanSpace ℝ (Fin m), CliffordCoordVec m)) {a : ℝ}
    (ha : 0 < a) (b : EuclideanSpace ℝ (Fin m))
    (g : Lp (CliffordCoordVec m) 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))) :
    cliffordWaveletTransform (ψ + φ) g a b = cliffordWaveletTransform ψ g a b + cliffordWaveletTransform φ g a b := by
  rw [cliffordWaveletTransform, cliffordWaveletTransform, cliffordWaveletTransform,
    ← integral_add (integrable_cliffordPairingC_family ψ ha b g) (integrable_cliffordPairingC_family φ ha b g)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [cliffordWaveletFamily, add_apply, smul_add, map_add]

/-- `T_{cψ} g = c̄ T_ψ g`. -/
private theorem cliffordWaveletTransform_smul_left (c : ℂ) (ψ : 𝓢(EuclideanSpace ℝ (Fin m), CliffordCoordVec m))
    (a : ℝ) (b : EuclideanSpace ℝ (Fin m)) (g : EuclideanSpace ℝ (Fin m) → CliffordCoordVec m) :
    cliffordWaveletTransform (c • ψ) g a b = starRingEnd ℂ c • cliffordWaveletTransform ψ g a b := by
  rw [cliffordWaveletTransform, cliffordWaveletTransform, ← integral_smul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [cliffordWaveletFamily, smul_apply]
  rw [smul_comm, cliffordPairingC_smul_left]

/-- **The `ℂ_m`-valued Parseval formula on `L²`** for an admissible `ψ`:
`∫ (T_ψ f)† T_ψ g d(C^{−1} a^{−(m+1)} da db) = ∫ f† g` for `f, g ∈ L²`. -/
private theorem integral_cliffordPairingC_cliffordWaveletTransform_L2 (hm : 0 < m)
    {ψ : 𝓢(EuclideanSpace ℝ (Fin m), CliffordCoordVec m)} {C : ℝ} (hC : 0 < C)
    (hψ : CliffordWaveletAdmissible ψ C)
    (f g : Lp (CliffordCoordVec m) 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))) :
    ∫ p, cliffordPairingC m (cliffordWaveletTransform ψ f p.1 p.2) (cliffordWaveletTransform ψ g p.1 p.2)
        ∂cliffordWaveletMeasure m C =
      ∫ x, cliffordPairingC m ((f : EuclideanSpace ℝ (Fin m) → CliffordCoordVec m) x)
        ((g : EuclideanSpace ℝ (Fin m) → CliffordCoordVec m) x) := by
  set T := cliffordWaveletL2 hm hC hψ
  have hint : ∫ p, cliffordPairingC m (cliffordWaveletTransform ψ f p.1 p.2)
      (cliffordWaveletTransform ψ g p.1 p.2) ∂cliffordWaveletMeasure m C =
      ∫ p, cliffordPairingC m ((T f : ℝ × EuclideanSpace ℝ (Fin m) → CliffordCoordVec m) p)
        ((T g : ℝ × EuclideanSpace ℝ (Fin m) → CliffordCoordVec m) p) ∂cliffordWaveletMeasure m C := by
    refine integral_congr_ae ?_
    filter_upwards [cliffordWaveletL2_ae_eq hm hC hψ f, cliffordWaveletL2_ae_eq hm hC hψ g] with p h1 h2
    rw [h1, h2]
  rw [hint, (integral_cliffordPairingC_eq_sum_inner _ _).2, (integral_cliffordPairingC_eq_sum_inner _ _).2]
  refine Finset.sum_congr rfl fun B _ => ?_
  rw [← cliffordWaveletL2_mulUnitLp hm hC hψ, LinearIsometry.inner_map_map]

/-- `∫ G d(a^{−(m+1)} da db) = C ∫ G d(C^{−1} a^{−(m+1)} da db)`. -/
private theorem integral_cliffordWaveletMeasure_one {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {C : ℝ}
    (hC : 0 < C) (G : ℝ × EuclideanSpace ℝ (Fin m) → F) :
    ∫ p, G p ∂cliffordWaveletMeasure m 1 = C • ∫ p, G p ∂cliffordWaveletMeasure m C := by
  rw [integral_cliffordWaveletMeasure one_pos, integral_cliffordWaveletMeasure hC, ← integral_smul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  dsimp only
  rw [smul_smul]
  congr 1
  field_simp

end General

/-! ## The kernels of the transforms -/

/-- `ψ̂(cξ)` of the four types, `c ∈ ℝ`. -/
private theorem cliffordHat_hchWavelet_smul (hn : 0 < n) (p : ℕ) (c : ℝ) (ξ : 𝔼) :
    (∃ k : ℂ, cliffordHat (hchWavelet₁ n p) (c • ξ) = k • coordOf ((𝔈).hvec (zAt ξ))) ∧
      (∃ k : ℂ, cliffordHat (hchWavelet₂ n p) (c • ξ) = k • coordOf ((𝔈).hvecDagger (zAt ξ))) ∧
      (∃ k : ℂ, cliffordHat (hchWavelet₃ n p) (c • ξ) =
        k • coordOf ((𝔈).hvecDagger (zAt ξ) * (𝔈).hvec (zAt ξ))) ∧
      (∃ k : ℂ, cliffordHat (hchWavelet₄ n p) (c • ξ) =
        k • coordOf ((𝔈).hvec (zAt ξ) * (𝔈).hvecDagger (zAt ξ))) := by
  obtain ⟨h1, h2, h3, h4⟩ := unitaryFourier_hchWavelet (n := n) hn p (c • ξ)
  simp only [HermHeaviside.hvec_zAt_smul, HermHeaviside.hvecDagger_zAt_smul, smul_mul_smul_comm,
    coordOf_smul, smul_smul] at h1 h2 h3 h4
  have he : ∀ (r : ℝ) (k : ℂ) (v : V), ∃ k' : ℂ, r • (k • v) = k' • v :=
    fun r k v => ⟨(r : ℂ) * k, by rw [mul_smul, Complex.coe_smul]⟩
  simp only [cliffordHat_eq_unitaryFourier, h1, h2, h3, h4]
  exact ⟨he _ _ _, he _ _ _, he _ _ _, he _ _ _⟩

private theorem cliffordHat_familySchwartz (ψ : 𝓢(𝔼, V)) {a : ℝ} (ha : 0 < a) (b : 𝔼) (u : 𝔼) :
    cliffordHat (cliffordWaveletFamilySchwartz (n + n) ψ ha b) u =
      (a ^ (((n + n : ℕ) : ℝ) / 2)) • (Complex.exp (-(Complex.I * (inner ℝ b u : ℝ))) • cliffordHat ψ (a • u)) :=
  (cliffordHat_cliffordWaveletFamily ψ ha b u).2

/-- **A transform whose wavelet spectrum `Ψ_h^+` kills vanishes on `ℋ⁺`**. -/
private theorem cliffordWaveletTransform_eq_zero_of_pPlus (hn : 0 < n) {ψ : 𝓢(𝔼, V)}
    (hψ : ∀ ξ : 𝔼, ξ ≠ 0 → ∀ c : ℝ, 0 < c → symL (psiPlus ξ) (cliffordHat ψ (c • ξ)) = 0)
    {g : L2} (hg : pPlus (hTildeC n) g = g) {a : ℝ} (ha : 0 < a) (b : 𝔼) :
    cliffordWaveletTransform ψ g a b = 0 := by
  rw [cliffordWaveletTransform_eq_sum_inner ψ ha b g]
  refine Finset.sum_eq_zero fun B _ => ?_
  have hu : pPlus (hTildeC n) ((schwartzMulUnit (cliffordWaveletFamilySchwartz (n + n) ψ ha b) B).toLp 2) = 0 := by
    refine pPlus_hTildeC_toLp_eq_zero hn fun ξ hξ => ?_
    rw [schwartzMulUnit, fourier_postcompCLM, fourier_eq_cliffordHat, symL_cliffordMulRightCC,
      cliffordHat_familySchwartz, ContinuousLinearMap.map_smul_of_tower (symL _), map_smul (symL _), smul_smul,
      hψ ξ hξ _ (by positivity), smul_zero, smul_zero, map_zero]
  have h0 : ⟪(schwartzMulUnit (cliffordWaveletFamilySchwartz (n + n) ψ ha b) B).toLp 2, g⟫ = 0 := by
    rw [← hg, ← inner_pPlus_hTildeC hn, hu, inner_zero_left]
  rw [h0, zero_smul]

/-- **A transform whose wavelet spectrum `Ψ_h^−` kills vanishes on `ℋ⁻`**. -/
private theorem cliffordWaveletTransform_eq_zero_of_pMinus (hn : 0 < n) {ψ : 𝓢(𝔼, V)}
    (hψ : ∀ ξ : 𝔼, ξ ≠ 0 → ∀ c : ℝ, 0 < c → symL (psiMinus ξ) (cliffordHat ψ (c • ξ)) = 0)
    {g : L2} (hg : pMinus (hTildeC n) g = g) {a : ℝ} (ha : 0 < a) (b : 𝔼) :
    cliffordWaveletTransform ψ g a b = 0 := by
  rw [cliffordWaveletTransform_eq_sum_inner ψ ha b g]
  refine Finset.sum_eq_zero fun B _ => ?_
  have hu : pMinus (hTildeC n) ((schwartzMulUnit (cliffordWaveletFamilySchwartz (n + n) ψ ha b) B).toLp 2) = 0 := by
    refine pMinus_hTildeC_toLp_eq_zero hn fun ξ hξ => ?_
    rw [schwartzMulUnit, fourier_postcompCLM, fourier_eq_cliffordHat, symL_cliffordMulRightCC,
      cliffordHat_familySchwartz, ContinuousLinearMap.map_smul_of_tower (symL _), map_smul (symL _), smul_smul,
      hψ ξ hξ _ (by positivity), smul_zero, smul_zero, map_zero]
  have h0 : ⟪(schwartzMulUnit (cliffordWaveletFamilySchwartz (n + n) ψ ha b) B).toLp 2, g⟫ = 0 := by
    rw [← hg, ← inner_pMinus_hTildeC hn, hu, inner_zero_left]
  rw [h0, zero_smul]

private theorem symL_coordOf_eq_zero {lam μ : ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + n)} (h : lam * μ = 0) (k : ℂ) :
    symL lam (k • coordOf μ) = 0 := by
  rw [map_smul, symL_apply, cliffordMulCC_coordOf, h, coordOf_zero, smul_zero]

/-- **[BDeSDeSS08b, §§5–6]: the kernels**: `T_{(1)}[g⁺] = 0`, `T_{(4)}[g⁺] = 0` (`w†Ψ_h^+ = 0`) and
`T_{(2)}[g⁻] = 0`, `T_{(3)}[g⁻] = 0`, for `g⁺ ∈ ℋ⁺`, `g⁻ ∈ ℋ⁻`. -/
theorem hchCWT_kernel (hn : 0 < n) (p : ℕ) {a : ℝ} (ha : 0 < a) (b : 𝔼) {g : L2} :
    (pPlus (hTildeC n) g = g → cliffordWaveletTransform (hchWavelet₁ n p) g a b = 0 ∧
      cliffordWaveletTransform (hchWavelet₄ n p) g a b = 0) ∧
    (pMinus (hTildeC n) g = g → cliffordWaveletTransform (hchWavelet₂ n p) g a b = 0 ∧
      cliffordWaveletTransform (hchWavelet₃ n p) g a b = 0) := by
  refine ⟨fun hg => ⟨?_, ?_⟩, fun hg => ⟨?_, ?_⟩⟩
  · refine cliffordWaveletTransform_eq_zero_of_pPlus hn (fun ξ _ c _ => ?_) hg ha b
    obtain ⟨k, hk⟩ := (cliffordHat_hchWavelet_smul hn p c ξ).1
    rw [hk]; exact symL_coordOf_eq_zero (HermHeaviside.psiP_mul_hvec _ ξ) k
  · refine cliffordWaveletTransform_eq_zero_of_pPlus hn (fun ξ _ c _ => ?_) hg ha b
    obtain ⟨k, hk⟩ := (cliffordHat_hchWavelet_smul hn p c ξ).2.2.2
    rw [hk]; exact symL_coordOf_eq_zero (HermHeaviside.psiP_mul_hvec_mul_hvecDagger _ ξ) k
  · refine cliffordWaveletTransform_eq_zero_of_pMinus hn (fun ξ _ c _ => ?_) hg ha b
    obtain ⟨k, hk⟩ := (cliffordHat_hchWavelet_smul hn p c ξ).2.1
    rw [hk]; exact symL_coordOf_eq_zero (HermHeaviside.psiM_mul_hvecDagger _ ξ) k
  · refine cliffordWaveletTransform_eq_zero_of_pMinus hn (fun ξ _ c _ => ?_) hg ha b
    obtain ⟨k, hk⟩ := (cliffordHat_hchWavelet_smul hn p c ξ).2.2.1
    rw [hk]; exact symL_coordOf_eq_zero (HermHeaviside.psiM_mul_hvecDagger_mul_hvec _ ξ) k

/-! ## The transforms on `ℋ^±` and the Parseval formulae -/

theorem hTildeC_decomp (hn : 0 < n) (g : L2) :
    g = pPlus (hTildeC n) g + pMinus (hTildeC n) g ∧ pPlus (hTildeC n) (pPlus (hTildeC n) g) = pPlus (hTildeC n) g ∧
      pMinus (hTildeC n) (pMinus (hTildeC n) g) = pMinus (hTildeC n) g :=
  have h := anticommInvolutions_hilbertXC hn
  ⟨(h.kOp_decomp g).1, h.pPlus_kOp_idem g, h.pMinus_kOp_idem g⟩

/-- **`T_{(1)}[g] = T_{(1)}[g⁻]`, `T_{(2)}[g] = T_{(2)}[g⁺]`, `T_{(3)}[g] = T_{(3)}[g⁺]`,
`T_{(4)}[g] = T_{(4)}[g⁻]`** for `g ∈ L²`, `g^± = ℙ_h^± g`. -/
theorem hchCWT_eq_proj (hn : 0 < n) (p : ℕ) {a : ℝ} (ha : 0 < a) (b : 𝔼) (g : L2) :
    cliffordWaveletTransform (hchWavelet₁ n p) g a b =
        cliffordWaveletTransform (hchWavelet₁ n p) (pMinus (hTildeC n) g) a b ∧
      cliffordWaveletTransform (hchWavelet₂ n p) g a b =
        cliffordWaveletTransform (hchWavelet₂ n p) (pPlus (hTildeC n) g) a b ∧
      cliffordWaveletTransform (hchWavelet₃ n p) g a b =
        cliffordWaveletTransform (hchWavelet₃ n p) (pPlus (hTildeC n) g) a b ∧
      cliffordWaveletTransform (hchWavelet₄ n p) g a b =
        cliffordWaveletTransform (hchWavelet₄ n p) (pMinus (hTildeC n) g) a b := by
  obtain ⟨hd, h1, h2⟩ := hTildeC_decomp hn g
  have k1 := (hchCWT_kernel hn p ha b (g := pPlus (hTildeC n) g)).1 h1
  have k2 := (hchCWT_kernel hn p ha b (g := pMinus (hTildeC n) g)).2 h2
  have e : ∀ ψ : 𝓢(𝔼, V), cliffordWaveletTransform ψ g a b =
      cliffordWaveletTransform ψ (pPlus (hTildeC n) g) a b +
        cliffordWaveletTransform ψ (pMinus (hTildeC n) g) a b := fun ψ => by
    rw [← cliffordWaveletTransform_add_L2 ψ ha b, ← hd]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (e _).trans (add_eq_right.2 k1.1)
  · exact (e _).trans (add_eq_left.2 k2.1)
  · exact (e _).trans (add_eq_left.2 k2.2)
  · exact (e _).trans (add_eq_right.2 k1.2)

/-- The Parseval formula for a transform equal to `α T_ℓ` on `(0, ∞) × ℝ^{2n}`, `T_ℓ` the
Clifford–Hermite transform of order `ℓ ≥ 1`. -/
private theorem integral_pairing_of_cliffordHermite {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hn : 0 < n) (α : ℂ)
    {F G : ℝ × 𝔼 → V} (h' g' : L2)
    (hF : ∀ q : ℝ × 𝔼, 0 < q.1 → F q = α • cliffordWaveletTransform (cliffordHermiteWaveletC (n + n) ℓ) h' q.1 q.2)
    (hG : ∀ q : ℝ × 𝔼, 0 < q.1 → G q = α • cliffordWaveletTransform (cliffordHermiteWaveletC (n + n) ℓ) g' q.1 q.2) :
    ∫ q, cliffordPairingC (n + n) (F q) (G q) ∂cliffordWaveletMeasure (n + n) 1 =
      (‖α‖ ^ 2 * cliffordHermiteAdmissibility (n + n) ℓ) •
        ∫ x, cliffordPairingC (n + n) ((h' : 𝔼 → V) x) ((g' : 𝔼 → V) x) := by
  have hC := cliffordHermiteAdmissibility_pos (m := n + n) (by omega) hℓ
  rw [integral_cliffordWaveletMeasure_one hC]
  have hs : ∫ q, cliffordPairingC (n + n) (F q) (G q) ∂cliffordWaveletMeasure (n + n)
      (cliffordHermiteAdmissibility (n + n) ℓ) =
      (‖α‖ ^ 2 : ℝ) • ∫ q, cliffordPairingC (n + n)
        (cliffordWaveletTransform (cliffordHermiteWaveletC (n + n) ℓ) h' q.1 q.2)
        (cliffordWaveletTransform (cliffordHermiteWaveletC (n + n) ℓ) g' q.1 q.2)
          ∂cliffordWaveletMeasure (n + n) (cliffordHermiteAdmissibility (n + n) ℓ) := by
    rw [← integral_smul]
    refine integral_congr_ae ?_
    filter_upwards [ae_pos_fst_cliffordWaveletMeasure (m := n + n) (cliffordHermiteAdmissibility (n + n) ℓ)]
      with q hq
    rw [hF q hq, hG q hq, cliffordPairingC_smul_left, ContinuousLinearMap.map_smul, smul_smul,
      Complex.conj_mul', ← Complex.ofReal_pow, Complex.coe_smul]
  rw [hs, integral_cliffordPairingC_cliffordWaveletTransform_L2 (by omega) hC
    (cliffordWaveletAdmissible_cliffordHermiteWaveletC (by omega) hℓ), smul_smul, mul_comm]

private theorem conj_two_mul_neg_one_pow (p : ℕ) : starRingEnd ℂ ((2 : ℂ) * (-1) ^ (p + 1)) = 2 * (-1) ^ (p + 1) := by
  simp [map_mul, map_pow, map_neg, map_one, map_ofNat]

private theorem conj_four_mul_neg_one_pow (p : ℕ) : starRingEnd ℂ ((4 : ℂ) * (-1) ^ (p + 1)) = 4 * (-1) ^ (p + 1) := by
  simp [map_mul, map_pow, map_neg, map_one, map_ofNat]

private theorem norm_two_mul_neg_one_pow (p : ℕ) : ‖((2 : ℂ) * (-1) ^ (p + 1))⁻¹‖ ^ 2 = 1 / 4 := by
  rw [norm_inv, norm_mul, norm_pow, norm_neg, norm_one, one_pow, mul_one, Complex.norm_ofNat]; norm_num

private theorem norm_four_mul_neg_one_pow (p : ℕ) : ‖((4 : ℂ) * (-1) ^ (p + 1))⁻¹‖ ^ 2 = 1 / 16 := by
  rw [norm_inv, norm_mul, norm_pow, norm_neg, norm_one, one_pow, mul_one, Complex.norm_ofNat]; norm_num

private theorem two_mul_neg_one_pow_ne_zero (p : ℕ) : (2 : ℂ) * (-1) ^ (p + 1) ≠ 0 :=
  mul_ne_zero two_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero))

private theorem four_mul_neg_one_pow_ne_zero (p : ℕ) : (4 : ℂ) * (-1) ^ (p + 1) ≠ 0 :=
  mul_ne_zero (by norm_num) (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero))

/-- On `ℋ⁻`, `T_{(1)} = ((2(−1)^{p+1})⁻¹)‾ T_{2p+1}`; on `ℋ⁺`, `T_{(2)} = ((−2(−1)^{p+1})⁻¹)‾ T_{2p+1}`;
on `ℋ⁺`, `T_{(3)} = ((4(−1)^{p+1})⁻¹)‾ T_{2p+2}`; on `ℋ⁻`, `T_{(4)} = ((4(−1)^{p+1})⁻¹)‾ T_{2p+2}`. -/
private theorem hchCWT_eq_cliffordHermite (hn : 0 < n) (p : ℕ) {a : ℝ} (ha : 0 < a) (b : 𝔼) {f : L2} :
    (pMinus (hTildeC n) f = f → cliffordWaveletTransform (hchWavelet₁ n p) f a b =
        starRingEnd ℂ (((2 : ℂ) * (-1) ^ (p + 1))⁻¹) •
          cliffordWaveletTransform (cliffordHermiteWaveletC (n + n) (2 * p + 1)) f a b ∧
      cliffordWaveletTransform (hchWavelet₄ n p) f a b =
        starRingEnd ℂ (((4 : ℂ) * (-1) ^ (p + 1))⁻¹) •
          cliffordWaveletTransform (cliffordHermiteWaveletC (n + n) (2 * p + 2)) f a b) ∧
    (pPlus (hTildeC n) f = f → cliffordWaveletTransform (hchWavelet₂ n p) f a b =
        starRingEnd ℂ ((-((2 : ℂ) * (-1) ^ (p + 1)))⁻¹) •
          cliffordWaveletTransform (cliffordHermiteWaveletC (n + n) (2 * p + 1)) f a b ∧
      cliffordWaveletTransform (hchWavelet₃ n p) f a b =
        starRingEnd ℂ (((4 : ℂ) * (-1) ^ (p + 1))⁻¹) •
          cliffordWaveletTransform (cliffordHermiteWaveletC (n + n) (2 * p + 2)) f a b) := by
  have ho : hchWavelet₁ n p - hchWavelet₂ n p =
      ((2 : ℂ) * (-1) ^ (p + 1))⁻¹ • cliffordHermiteWaveletC (n + n) (2 * p + 1) := by
    rw [cliffordHermiteWaveletC_odd, smul_smul, inv_mul_cancel₀ (two_mul_neg_one_pow_ne_zero p), one_smul]
  have ho' : hchWavelet₂ n p - hchWavelet₁ n p =
      (-((2 : ℂ) * (-1) ^ (p + 1)))⁻¹ • cliffordHermiteWaveletC (n + n) (2 * p + 1) := by
    rw [inv_neg, neg_smul, ← ho, neg_sub]
  have he : hchWavelet₃ n p + hchWavelet₄ n p =
      ((4 : ℂ) * (-1) ^ (p + 1))⁻¹ • cliffordHermiteWaveletC (n + n) (2 * p + 2) := by
    rw [cliffordHermiteWaveletC_even, smul_smul, inv_mul_cancel₀ (four_mul_neg_one_pow_ne_zero p), one_smul]
  refine ⟨fun hf => ⟨?_, ?_⟩, fun hf => ⟨?_, ?_⟩⟩
  · have h2 := ((hchCWT_kernel hn p ha b).2 hf).1
    rw [← sub_zero (cliffordWaveletTransform (hchWavelet₁ n p) f a b), ← h2,
      ← cliffordWaveletTransform_sub_left _ _ ha, ho, cliffordWaveletTransform_smul_left]
  · have h3 := ((hchCWT_kernel hn p ha b).2 hf).2
    rw [← zero_add (cliffordWaveletTransform (hchWavelet₄ n p) f a b), ← h3,
      ← cliffordWaveletTransform_add_left _ _ ha, he, cliffordWaveletTransform_smul_left]
  · have h1 := ((hchCWT_kernel hn p ha b).1 hf).1
    rw [← sub_zero (cliffordWaveletTransform (hchWavelet₂ n p) f a b), ← h1,
      ← cliffordWaveletTransform_sub_left _ _ ha, ho', cliffordWaveletTransform_smul_left]
  · have h4 := ((hchCWT_kernel hn p ha b).1 hf).2
    rw [← add_zero (cliffordWaveletTransform (hchWavelet₃ n p) f a b), ← h4,
      ← cliffordWaveletTransform_add_left _ _ ha, he, cliffordWaveletTransform_smul_left]

private theorem hchCWT_admissibility (hn : 0 < n) (p : ℕ) :
    (1 / 4 : ℝ) * cliffordHermiteAdmissibility (n + n) (2 * p + 1) = (2 * Real.pi) ^ (n + n) * (2 * p).factorial / 8 ∧
      (1 / 16 : ℝ) * cliffordHermiteAdmissibility (n + n) (2 * p + 2) =
        (2 * Real.pi) ^ (n + n) * (2 * p + 1).factorial / 32 := by
  rw [cliffordHermiteAdmissibility_eq (by omega) (by omega), cliffordHermiteAdmissibility_eq (by omega) (by omega)]
  constructor
  · rw [show 2 * p + 1 - 1 = 2 * p by omega]; ring
  · rw [show 2 * p + 2 - 1 = 2 * p + 1 by omega]; ring

/-- **[BDeSDeSS08b, (5.5), (6.1) and §§6.2–6.3]: the Parseval formulae**, with the reconstruction formulae
(5.6) in the weak form: for `g` in `ℋ⁻` (types one and four) or in `ℋ⁺` (types two and three) and every
`h ∈ L²`, `∫∫ (T_{(i)}h)† T_{(i)}g a^{−(2n+1)} da db = C_{(i)} ∫ h† g`, `C_{(1)} = C_{(2)} = (2π)^{2n}(2p)!/8`,
`C_{(3)} = C_{(4)} = (2π)^{2n}(2p+1)!/32`. -/
theorem hchCWT_parseval (hn : 0 < n) (p : ℕ) (h g : L2) :
    (pMinus (hTildeC n) g = g →
      ∫ q, cliffordPairingC (n + n) (cliffordWaveletTransform (hchWavelet₁ n p) h q.1 q.2)
          (cliffordWaveletTransform (hchWavelet₁ n p) g q.1 q.2) ∂cliffordWaveletMeasure (n + n) 1 =
        ((2 * Real.pi) ^ (n + n) * (2 * p).factorial / 8 : ℝ) •
          ∫ x, cliffordPairingC (n + n) ((h : 𝔼 → V) x) ((g : 𝔼 → V) x)) ∧
    (pPlus (hTildeC n) g = g →
      ∫ q, cliffordPairingC (n + n) (cliffordWaveletTransform (hchWavelet₂ n p) h q.1 q.2)
          (cliffordWaveletTransform (hchWavelet₂ n p) g q.1 q.2) ∂cliffordWaveletMeasure (n + n) 1 =
        ((2 * Real.pi) ^ (n + n) * (2 * p).factorial / 8 : ℝ) •
          ∫ x, cliffordPairingC (n + n) ((h : 𝔼 → V) x) ((g : 𝔼 → V) x)) ∧
    (pPlus (hTildeC n) g = g →
      ∫ q, cliffordPairingC (n + n) (cliffordWaveletTransform (hchWavelet₃ n p) h q.1 q.2)
          (cliffordWaveletTransform (hchWavelet₃ n p) g q.1 q.2) ∂cliffordWaveletMeasure (n + n) 1 =
        ((2 * Real.pi) ^ (n + n) * (2 * p + 1).factorial / 32 : ℝ) •
          ∫ x, cliffordPairingC (n + n) ((h : 𝔼 → V) x) ((g : 𝔼 → V) x)) ∧
    (pMinus (hTildeC n) g = g →
      ∫ q, cliffordPairingC (n + n) (cliffordWaveletTransform (hchWavelet₄ n p) h q.1 q.2)
          (cliffordWaveletTransform (hchWavelet₄ n p) g q.1 q.2) ∂cliffordWaveletMeasure (n + n) 1 =
        ((2 * Real.pi) ^ (n + n) * (2 * p + 1).factorial / 32 : ℝ) •
          ∫ x, cliffordPairingC (n + n) ((h : 𝔼 → V) x) ((g : 𝔼 → V) x)) := by
  obtain ⟨-, hPP, hMM⟩ := hTildeC_decomp hn h
  obtain ⟨hA1, hA3⟩ := hchCWT_admissibility hn p
  have hc2 : ‖starRingEnd ℂ ((-((2 : ℂ) * (-1) ^ (p + 1)))⁻¹)‖ ^ 2 = 1 / 4 := by
    rw [Complex.norm_conj, inv_neg, norm_neg, norm_two_mul_neg_one_pow]
  refine ⟨fun hg => ?_, fun hg => ?_, fun hg => ?_, fun hg => ?_⟩
  · rw [integral_pairing_of_cliffordHermite (by omega) hn _ (pMinus (hTildeC n) h) g
      (fun q hq => by rw [(hchCWT_eq_proj hn p hq q.2 h).1]; exact ((hchCWT_eq_cliffordHermite hn p hq q.2).1 hMM).1)
      (fun q hq => ((hchCWT_eq_cliffordHermite hn p hq q.2).1 hg).1),
      integral_cliffordPairingC_pMinus hn, hg, Complex.norm_conj, norm_two_mul_neg_one_pow, hA1]
  · rw [integral_pairing_of_cliffordHermite (by omega) hn _ (pPlus (hTildeC n) h) g
      (fun q hq => by rw [(hchCWT_eq_proj hn p hq q.2 h).2.1]; exact ((hchCWT_eq_cliffordHermite hn p hq q.2).2 hPP).1)
      (fun q hq => ((hchCWT_eq_cliffordHermite hn p hq q.2).2 hg).1),
      integral_cliffordPairingC_pPlus hn, hg, hc2, hA1]
  · rw [integral_pairing_of_cliffordHermite (by omega) hn _ (pPlus (hTildeC n) h) g
      (fun q hq => by rw [(hchCWT_eq_proj hn p hq q.2 h).2.2.1]; exact ((hchCWT_eq_cliffordHermite hn p hq q.2).2 hPP).2)
      (fun q hq => ((hchCWT_eq_cliffordHermite hn p hq q.2).2 hg).2),
      integral_cliffordPairingC_pPlus hn, hg, Complex.norm_conj, norm_four_mul_neg_one_pow, hA3]
  · rw [integral_pairing_of_cliffordHermite (by omega) hn _ (pMinus (hTildeC n) h) g
      (fun q hq => by rw [(hchCWT_eq_proj hn p hq q.2 h).2.2.2]; exact ((hchCWT_eq_cliffordHermite hn p hq q.2).1 hMM).2)
      (fun q hq => ((hchCWT_eq_cliffordHermite hn p hq q.2).1 hg).2),
      integral_cliffordPairingC_pMinus hn, hg, Complex.norm_conj, norm_four_mul_neg_one_pow, hA3]

/-- **[BDeSDeSS08b, §7]: the Hermitean transforms refine the Clifford–Hermite transforms**:
`G_{2p+1}(a, B) = 2(−1)^{p−1}(T_{(1)}[g⁻](a, b) − T_{(2)}[g⁺](a, b))` and
`G_{2p+2}(a, B) = 4(−1)^{p−1}(T_{(3)}[g⁺](a, b) + T_{(4)}[g⁻](a, b))`. -/
theorem hchCWT_refines (hn : 0 < n) (p : ℕ) {a : ℝ} (ha : 0 < a) (b : 𝔼) (g : L2) :
    cliffordWaveletTransform (cliffordHermiteWaveletC (n + n) (2 * p + 1)) g a b =
        ((2 : ℂ) * (-1) ^ (p + 1)) • (cliffordWaveletTransform (hchWavelet₁ n p) (pMinus (hTildeC n) g) a b -
          cliffordWaveletTransform (hchWavelet₂ n p) (pPlus (hTildeC n) g) a b) ∧
      cliffordWaveletTransform (cliffordHermiteWaveletC (n + n) (2 * p + 2)) g a b =
        ((4 : ℂ) * (-1) ^ (p + 1)) • (cliffordWaveletTransform (hchWavelet₃ n p) (pPlus (hTildeC n) g) a b +
          cliffordWaveletTransform (hchWavelet₄ n p) (pMinus (hTildeC n) g) a b) := by
  obtain ⟨h1, h2, h3, h4⟩ := hchCWT_eq_proj hn p ha b g
  constructor
  · rw [cliffordHermiteWaveletC_odd, cliffordWaveletTransform_smul_left, cliffordWaveletTransform_sub_left _ _ ha,
      conj_two_mul_neg_one_pow, ← h1, ← h2]
  · rw [cliffordHermiteWaveletC_even, cliffordWaveletTransform_smul_left, cliffordWaveletTransform_add_left _ _ ha,
      conj_four_mul_neg_one_pow, ← h3, ← h4]

/-! ## The admissibility kernels (5.4), §6.2 -/

/-- `∫₀^∞ a^{−1} (a r)^{2N} e^{−(ar)²} da = Γ(N)/2` for `r = |ξ| > 0`, `N ≥ 1`. -/
private theorem integral_inv_mul_norm_pow_mul_exp {N : ℕ} (hN : 1 ≤ N) {ξ : 𝔼} (hξ : ξ ≠ 0) :
    ∫ a in Set.Ioi (0 : ℝ), a⁻¹ * ((a * ‖ξ‖) ^ (2 * N) * Real.exp (-(a * ‖ξ‖) ^ 2)) = Real.Gamma N / 2 := by
  have h2π : (2 * Real.pi) ≠ 0 := by positivity
  have hξ' : (2 * Real.pi)⁻¹ • ξ ≠ 0 := smul_ne_zero (inv_ne_zero h2π) hξ
  rw [← integral_reconstructionKernel (m := n + n) hN hξ']
  refine setIntegral_congr_fun measurableSet_Ioi fun a (ha : 0 < a) => ?_
  simp only [reconstructionKernel]
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
  have hp : a ^ (2 * N) = a ^ (2 * N - 1) * a := by rw [← pow_succ, show 2 * N - 1 + 1 = 2 * N by omega]
  have key : (2 * Real.pi) ^ (2 * N) * ((2 * Real.pi)⁻¹ * ‖ξ‖) ^ (2 * N) = ‖ξ‖ ^ (2 * N) := by
    rw [← mul_pow, ← mul_assoc, mul_inv_cancel₀ h2π, one_mul]
  have he : -(4 * Real.pi ^ 2 * ((2 * Real.pi)⁻¹ * ‖ξ‖) ^ 2) * a ^ 2 = -(a * ‖ξ‖) ^ 2 := by
    field_simp; ring
  rw [he, key, mul_pow a, hp]
  field_simp

/-- **[BDeSDeSS08b, (5.4)]: the admissibility kernel of type one**:
`F[ψ_{2p+1}^{(1)}](rξ)(F[ψ_{2p+1}^{(1)}](rξ))† = ¼ r^{4p+2} e^{−r²} ξξ†`, `|ξ| = 1`, and
`∫₀^∞ F[ψ^{(1)}](aw)(F[ψ^{(1)}](aw))† da/a = (2p)!/8 Ψ_h^−`; for type two `Ψ_h^+`. -/
theorem hchWavelet_admissibility_odd (hn : 0 < n) (p : ℕ) {ξ : 𝔼} (hξ : ξ ≠ 0) :
    (∀ a : ℝ, 0 < a → cliffordCoordMul (unitaryFourier _ _ (hchWavelet₁ n p) (a • ξ))
        (cliffordDagger (n + n) (unitaryFourier _ _ (hchWavelet₁ n p) (a • ξ))) =
      ((1 / 4 * ((a * ‖ξ‖) ^ (4 * p + 2) * Real.exp (-(a * ‖ξ‖) ^ 2)) : ℝ) : ℂ) • coordOf (psiMinus ξ)) ∧
    ∫ a in Set.Ioi (0 : ℝ), a⁻¹ • cliffordCoordMul (unitaryFourier _ _ (hchWavelet₁ n p) (a • ξ))
        (cliffordDagger (n + n) (unitaryFourier _ _ (hchWavelet₁ n p) (a • ξ))) =
      (((2 * p).factorial / 8 : ℝ) : ℂ) • coordOf (psiMinus ξ) := by
  have hr : (‖ξ‖ ^ 2 : ℝ) ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hξ)
  have hw : coordOf ((𝔈).hvec (zAt ξ) * (𝔈).hvecDagger (zAt ξ)) =
      ((‖ξ‖ ^ 2 : ℝ) : ℂ) • coordOf (psiMinus ξ) := by
    rw [psiMinus, HermHeaviside.psiM, coordOf_smul, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hr,
      Complex.ofReal_one, one_smul]
  have hpt : ∀ a : ℝ, 0 < a → cliffordCoordMul (unitaryFourier _ _ (hchWavelet₁ n p) (a • ξ))
      (cliffordDagger (n + n) (unitaryFourier _ _ (hchWavelet₁ n p) (a • ξ))) =
      ((1 / 4 * ((a * ‖ξ‖) ^ (4 * p + 2) * Real.exp (-(a * ‖ξ‖) ^ 2)) : ℝ) : ℂ) • coordOf (psiMinus ξ) := by
    intro a ha
    rw [(unitaryFourier_hchWavelet hn p (a • ξ)).1, HermHeaviside.hvec_zAt_smul, coordOf_smul, smul_smul,
      cliffordDagger_smul, cliffordDagger_coordOf_hvec, cliffordCoordMul_smul_left,
      cliffordCoordMul_smul_right, ← coordOf_mul, hw, smul_smul, smul_smul, norm_smul, Real.norm_eq_abs,
      abs_of_pos ha]
    congr 1
    set k : ℂ := (-1 : ℂ) ^ p * (Complex.I / 2) with hk
    set c : ℝ := ((a * ‖ξ‖) ^ 2) ^ p * Real.exp (-(a * ‖ξ‖) ^ 2 / 2)
    have hc2 : c ^ 2 * (a * ‖ξ‖) ^ 2 = (a * ‖ξ‖) ^ (4 * p + 2) * Real.exp (-(a * ‖ξ‖) ^ 2) := by
      simp only [c, mul_pow, ← pow_mul, ← Real.exp_nat_mul]
      ring_nf
    have hI : starRingEnd ℂ k * k = 1 / 4 := by
      simp only [hk, map_mul, map_pow, map_neg, map_one, map_div₀, Complex.conj_I, map_ofNat]
      ring_nf
      rw [Complex.I_sq, show p * 2 = 2 * p by ring, neg_one_pow_two_mul]
      ring
    have hc2' := congrArg (fun x : ℝ => (x : ℂ)) hc2
    simp only [map_mul, Complex.conj_ofReal]
    push_cast at hc2' ⊢
    linear_combination ((c : ℂ) * a * ‖ξ‖) ^ 2 * hI + (1 / 4 : ℂ) * hc2'
  refine ⟨hpt, ?_⟩
  have hint : ∀ a ∈ Set.Ioi (0 : ℝ), a⁻¹ • cliffordCoordMul (unitaryFourier _ _ (hchWavelet₁ n p) (a • ξ))
      (cliffordDagger (n + n) (unitaryFourier _ _ (hchWavelet₁ n p) (a • ξ))) =
      (((a⁻¹ * (1 / 4 * ((a * ‖ξ‖) ^ (4 * p + 2) * Real.exp (-(a * ‖ξ‖) ^ 2)))) : ℝ) : ℂ) •
        coordOf (psiMinus ξ) := fun a ha => by
    rw [hpt a ha, ← Complex.coe_smul, smul_smul, ← Complex.ofReal_mul]
  rw [setIntegral_congr_fun measurableSet_Ioi hint, integral_smul_const, integral_complex_ofReal]
  congr 2
  have h1 := integral_inv_mul_norm_pow_mul_exp (n := n) (N := 2 * p + 1) (by omega) hξ
  rw [show 2 * (2 * p + 1) = 4 * p + 2 by ring] at h1
  simp_rw [mul_left_comm _ (1 / 4 : ℝ)]
  rw [integral_const_mul, h1, show ((2 * p + 1 : ℕ) : ℝ) = (2 * p : ℕ) + 1 by push_cast; ring,
    Real.Gamma_nat_eq_factorial]
  ring

/-! ## (2.6): the `ℂ_m`-valued Parseval formula of the Fourier transform -/

private theorem unitaryFourierL2_mulUnitLp {m : ℕ} (B : Finset (Fin m))
    (f : Lp (CliffordCoordVec m) 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))) :
    unitaryFourierL2 _ _ (mulUnitLp B f) = mulUnitLp B (unitaryFourierL2 _ _ f) := by
  have hc : Continuous (mulUnitLp (m := m) (μ := (volume : Measure (EuclideanSpace ℝ (Fin m)))) B) :=
    ((cliffordMulRightCC (cliffordUnit B)).compLpL 2 _).continuous
  refine denseRange_toLpCLM_complex.induction_on f
    (isClosed_eq ((unitaryFourierL2 _ _).continuous.comp hc) (hc.comp (unitaryFourierL2 _ _).continuous))
    fun u => ?_
  change unitaryFourierL2 _ _ (ptwL2 _ (u.toLp 2)) = ptwL2 _ (unitaryFourierL2 _ _ (u.toLp 2))
  rw [ptwL2_toLp_schwartz, unitaryFourierL2_toLp, unitaryFourierL2_toLp, ptwL2_toLp_schwartz,
    unitaryFourier_postcompCLM]

/-- **[BDeSDeSS08b, (2.6)]: the Parseval formula** `⟨f, g⟩ = ⟨F[f], F[g]⟩` for the `ℂ_m`-valued inner
product `⟨f, g⟩ = ∫ f†g` on `L²`. -/
theorem integral_cliffordPairingC_unitaryFourierL2 {m : ℕ}
    (f g : Lp (CliffordCoordVec m) 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))) :
    ∫ x, cliffordPairingC m ((unitaryFourierL2 _ _ f : EuclideanSpace ℝ (Fin m) → CliffordCoordVec m) x)
        ((unitaryFourierL2 _ _ g : EuclideanSpace ℝ (Fin m) → CliffordCoordVec m) x) =
      ∫ x, cliffordPairingC m ((f : EuclideanSpace ℝ (Fin m) → CliffordCoordVec m) x)
        ((g : EuclideanSpace ℝ (Fin m) → CliffordCoordVec m) x) := by
  rw [(integral_cliffordPairingC_eq_sum_inner _ _).2, (integral_cliffordPairingC_eq_sum_inner _ _).2]
  refine Finset.sum_congr rfl fun B _ => ?_
  rw [← unitaryFourierL2_mulUnitLp, LinearIsometryEquiv.inner_map_map]

/-! ## The Fourier transform in the Hermitean variables (§2) -/

/-- `⟨U, X⟩ = 2 Re (w, z)`, `(w, z) = ½ ∑ⱼ w̄ⱼ zⱼ` the scalar part of `w†z`. -/
theorem re_sum_conj_zAt_mul_zAt (u x : 𝔼) :
    2 * ((1 / 2 : ℂ) * ∑ j, starRingEnd ℂ (zAt u j) * zAt x j).re = inner ℝ u x := by
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.re_ofReal_mul, Complex.re_sum,
    PiLp.inner_apply, Fin.sum_univ_add, ← Finset.sum_add_distrib, ← mul_assoc, Finset.mul_sum]
  norm_num
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [zAt, Complex.mul_re]
  ring

/-- The constant of the Hermitean form of the Fourier transform: `iⁿ/(4π)ⁿ · (−2i)ⁿ = (2π)^{−n}`,
`dz ∧ dz† = (−2i)ⁿ dV(X)`. -/
theorem fourier_hermitean_constant :
    Complex.I ^ n / (4 * (Real.pi : ℂ)) ^ n * (-2 * Complex.I) ^ n = 1 / (2 * (Real.pi : ℂ)) ^ n := by
  rw [div_mul_eq_mul_div, ← mul_pow, show Complex.I * (-2 * Complex.I) = 2 by
    rw [show Complex.I * (-2 * Complex.I) = -2 * (Complex.I * Complex.I) by ring, Complex.I_mul_I]; ring,
    show (4 * (Real.pi : ℂ)) = 2 * (2 * Real.pi) by ring, mul_pow, div_mul_cancel_left₀ (pow_ne_zero _ two_ne_zero),
    one_div]

/-! ## The admissibility kernel of type three and the frequency forms (5.2) -/

/-- **[BDeSDeSS08b, §6.2], pp. 103–104: the admissibility kernel of type three**:
`F[ψ_{2p+2}^{(3)}](rξ)(F[ψ_{2p+2}^{(3)}](rξ))† = (1/16) r^{4p+4} e^{−r²} (ξ†ξ)² = (1/16) r^{4p+4} e^{−r²} Ψ_h^+`,
`|ξ| = 1`, and `∫₀^∞ F[ψ^{(3)}](aw)(F[ψ^{(3)}](aw))† da/a = (2p+1)!/32 Ψ_h^+`. -/
theorem hchWavelet_admissibility_even (hn : 0 < n) (p : ℕ) {ξ : 𝔼} (hξ : ξ ≠ 0) :
    (∀ a : ℝ, 0 < a → cliffordCoordMul (unitaryFourier _ _ (hchWavelet₃ n p) (a • ξ))
        (cliffordDagger (n + n) (unitaryFourier _ _ (hchWavelet₃ n p) (a • ξ))) =
      ((1 / 16 * ((a * ‖ξ‖) ^ (4 * p + 4) * Real.exp (-(a * ‖ξ‖) ^ 2)) : ℝ) : ℂ) • coordOf (psiPlus ξ)) ∧
    ∫ a in Set.Ioi (0 : ℝ), a⁻¹ • cliffordCoordMul (unitaryFourier _ _ (hchWavelet₃ n p) (a • ξ))
        (cliffordDagger (n + n) (unitaryFourier _ _ (hchWavelet₃ n p) (a • ξ))) =
      (((2 * p + 1).factorial / 32 : ℝ) : ℂ) • coordOf (psiPlus ξ) := by
  have hr : (‖ξ‖ ^ 2 : ℝ) ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hξ)
  set w := (𝔈).hvec (zAt ξ)
  set wd := (𝔈).hvecDagger (zAt ξ)
  have hw : coordOf (wd * w) = ((‖ξ‖ ^ 2 : ℝ) : ℂ) • coordOf (psiPlus ξ) := by
    rw [psiPlus, HermHeaviside.psiP, coordOf_smul, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hr,
      Complex.ofReal_one, one_smul]
  have hX2 : wd * w * (wd * w) = ((‖ξ‖ ^ 2 : ℝ) : ℂ) • (wd * w) := by
    have h := hvec_mul_hvecDagger_add_zAt (n := n) ξ
    have h' : w * wd = ((‖ξ‖ ^ 2 : ℝ) : ℂ) • (1 : ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + n)) - wd * w :=
      eq_sub_of_add_eq h
    rw [mul_assoc, ← mul_assoc w, h', sub_mul, smul_mul_assoc, one_mul, mul_sub, mul_assoc wd w w,
      HermHeaviside.hvec_mul_self, mul_zero, mul_zero, sub_zero, mul_smul_comm]
  have hd : cliffordDagger (n + n) (coordOf (wd * w)) = coordOf (wd * w) := by
    rw [cliffordDagger_coordOf_mul, cliffordDagger_coordOf_hvec, cliffordDagger_coordOf_hvecDagger,
      ← coordOf_mul]
  have hpt : ∀ a : ℝ, 0 < a → cliffordCoordMul (unitaryFourier _ _ (hchWavelet₃ n p) (a • ξ))
      (cliffordDagger (n + n) (unitaryFourier _ _ (hchWavelet₃ n p) (a • ξ))) =
      ((1 / 16 * ((a * ‖ξ‖) ^ (4 * p + 4) * Real.exp (-(a * ‖ξ‖) ^ 2)) : ℝ) : ℂ) • coordOf (psiPlus ξ) := by
    intro a ha
    rw [(unitaryFourier_hchWavelet hn p (a • ξ)).2.2.1, HermHeaviside.hvec_zAt_smul,
      HermHeaviside.hvecDagger_zAt_smul, smul_mul_smul_comm, coordOf_smul, smul_smul,
      cliffordDagger_smul, hd, cliffordCoordMul_smul_left, cliffordCoordMul_smul_right, ← coordOf_mul, hX2,
      coordOf_smul, hw, smul_smul, smul_smul, smul_smul, norm_smul, Real.norm_eq_abs, abs_of_pos ha]
    congr 1
    set k : ℂ := (-1 : ℂ) ^ (p + 1) * (1 / 4) with hk
    set c : ℝ := ((a * ‖ξ‖) ^ 2) ^ p * Real.exp (-(a * ‖ξ‖) ^ 2 / 2)
    have hc2 : c ^ 2 * (a * ‖ξ‖) ^ 4 = (a * ‖ξ‖) ^ (4 * p + 4) * Real.exp (-(a * ‖ξ‖) ^ 2) := by
      simp only [c, mul_pow, ← pow_mul, ← Real.exp_nat_mul]
      ring_nf
    have hI : starRingEnd ℂ k * k = 1 / 16 := by
      simp only [hk, map_mul, map_pow, map_neg, map_one, map_div₀, map_ofNat]
      ring_nf
      rw [show p * 2 = 2 * p by ring, neg_one_pow_two_mul]
      ring
    have hc2' := congrArg (fun x : ℝ => (x : ℂ)) hc2
    simp only [map_mul, Complex.conj_ofReal]
    push_cast at hc2' ⊢
    linear_combination ((c : ℂ) * a ^ 2 * ‖ξ‖ ^ 2) ^ 2 * hI + (1 / 16 : ℂ) * hc2'
  refine ⟨hpt, ?_⟩
  have hint : ∀ a ∈ Set.Ioi (0 : ℝ), a⁻¹ • cliffordCoordMul (unitaryFourier _ _ (hchWavelet₃ n p) (a • ξ))
      (cliffordDagger (n + n) (unitaryFourier _ _ (hchWavelet₃ n p) (a • ξ))) =
      (((a⁻¹ * (1 / 16 * ((a * ‖ξ‖) ^ (4 * p + 4) * Real.exp (-(a * ‖ξ‖) ^ 2)))) : ℝ) : ℂ) •
        coordOf (psiPlus ξ) := fun a ha => by
    rw [hpt a ha, ← Complex.coe_smul, smul_smul, ← Complex.ofReal_mul]
  rw [setIntegral_congr_fun measurableSet_Ioi hint, integral_smul_const, integral_complex_ofReal]
  congr 2
  have h1 := integral_inv_mul_norm_pow_mul_exp (n := n) (N := 2 * p + 2) (by omega) hξ
  rw [show 2 * (2 * p + 2) = 4 * p + 4 by ring] at h1
  simp_rw [mul_left_comm _ (1 / 16 : ℝ)]
  rw [integral_const_mul, h1, show ((2 * p + 2 : ℕ) : ℝ) = (2 * p + 1 : ℕ) + 1 by push_cast; ring,
    Real.Gamma_nat_eq_factorial]
  ring

theorem cliffordWaveletTransform_eq_unitaryFourier_of {ψ g : CliffordSchwartz (n + n)} {a : ℝ} (ha : 0 < a)
    (b : 𝔼) {k : ℂ} {ρ : 𝔼 → ℝ} {M M' : 𝔼 → ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + n)}
    (hψ : ∀ u, unitaryFourier _ _ ψ (a • u) = (k * ρ u) • coordOf (M u))
    (hM : ∀ u, cliffordDagger (n + n) (coordOf (M u)) = coordOf (M' u)) :
    cliffordWaveletTransform ψ g a b = (starRingEnd ℂ k * (a ^ n : ℝ)) • ∫ u,
      Complex.exp (Complex.I * inner ℝ b u) • (ρ u : ℂ) •
        cliffordCoordMul (coordOf (M' u)) (unitaryFourier _ _ g u) := by
  rw [cliffordWaveletTransform_eq_unitaryHat _ _ ha b]
  have h2 : ∀ (f : CliffordSchwartz (n + n)) (v : 𝔼),
      ((2 * Real.pi) ^ (-((n + n : ℕ) : ℝ) / 2)) • cliffordHat f v = unitaryFourier _ _ f v := by
    intro f v
    rw [cliffordHat_eq_unitaryFourier, smul_smul, ← Real.rpow_add (by positivity),
      show -((n + n : ℕ) : ℝ) / 2 + ((n + n : ℕ) : ℝ) / 2 = 0 by ring, Real.rpow_zero, one_smul]
  have ha' : a ^ (((n + n : ℕ) : ℝ) / 2) = a ^ n := by
    rw [show ((n + n : ℕ) : ℝ) / 2 = (n : ℕ) by push_cast; ring, Real.rpow_natCast]
  simp_rw [h2, hψ, cliffordDagger_smul, hM, cliffordCoordMul_smul_left, ha']
  rw [← integral_smul, ← integral_smul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  simp only [smul_smul, map_mul, Complex.conj_ofReal, ← Complex.coe_smul]
  congr 1
  push_cast
  ring

/-- **[BDeSDeSS08b, (5.2)] and its analogues for types two to four**: for a Schwartz signal `g`,
`T_{(1)}[g](a, b) = (−1)^{p+1} (i/2) a^{n+2p+1} ∫ e^{i⟨b,u⟩} |u|^{2p} e^{−a²|u|²/2} w† F[g](u) dV(U)`,
`T_{(2)}`: the same with `w`; `T_{(3)}[g](a, b) = (−1)^{p+1}/4 a^{n+2p+2} ∫ e^{i⟨b,u⟩} |u|^{2p} e^{−a²|u|²/2}
(w†w) F[g](u) dV(U)`, `T_{(4)}`: the same with `w w†` (`⟨b, u⟩ = 2 Re(w, b)`, `re_sum_conj_zAt_mul_zAt`). -/
theorem hchCWT_frequency (hn : 0 < n) (p : ℕ) {a : ℝ} (ha : 0 < a) (b : 𝔼) (g : CliffordSchwartz (n + n)) :
    cliffordWaveletTransform (hchWavelet₁ n p) g a b =
        ((-1 : ℂ) ^ (p + 1) * (Complex.I / 2) * (a ^ (n + 2 * p + 1) : ℝ)) • ∫ u,
          Complex.exp (Complex.I * inner ℝ b u) • ((((‖u‖ ^ 2) ^ p * Real.exp (-(a ^ 2 * ‖u‖ ^ 2) / 2)) : ℝ) : ℂ) •
            cliffordCoordMul (coordOf ((𝔈).hvecDagger (zAt u))) (unitaryFourier _ _ g u) ∧
      cliffordWaveletTransform (hchWavelet₂ n p) g a b =
        ((-1 : ℂ) ^ (p + 1) * (Complex.I / 2) * (a ^ (n + 2 * p + 1) : ℝ)) • ∫ u,
          Complex.exp (Complex.I * inner ℝ b u) • ((((‖u‖ ^ 2) ^ p * Real.exp (-(a ^ 2 * ‖u‖ ^ 2) / 2)) : ℝ) : ℂ) •
            cliffordCoordMul (coordOf ((𝔈).hvec (zAt u))) (unitaryFourier _ _ g u) ∧
      cliffordWaveletTransform (hchWavelet₃ n p) g a b =
        ((-1 : ℂ) ^ (p + 1) * (1 / 4) * (a ^ (n + 2 * p + 2) : ℝ)) • ∫ u,
          Complex.exp (Complex.I * inner ℝ b u) • ((((‖u‖ ^ 2) ^ p * Real.exp (-(a ^ 2 * ‖u‖ ^ 2) / 2)) : ℝ) : ℂ) •
            cliffordCoordMul (coordOf ((𝔈).hvecDagger (zAt u) * (𝔈).hvec (zAt u))) (unitaryFourier _ _ g u) ∧
      cliffordWaveletTransform (hchWavelet₄ n p) g a b =
        ((-1 : ℂ) ^ (p + 1) * (1 / 4) * (a ^ (n + 2 * p + 2) : ℝ)) • ∫ u,
          Complex.exp (Complex.I * inner ℝ b u) • ((((‖u‖ ^ 2) ^ p * Real.exp (-(a ^ 2 * ‖u‖ ^ 2) / 2)) : ℝ) : ℂ) •
            cliffordCoordMul (coordOf ((𝔈).hvec (zAt u) * (𝔈).hvecDagger (zAt u))) (unitaryFourier _ _ g u) := by
  have hρ : ∀ u : 𝔼, (‖a • u‖ ^ 2) ^ p * Real.exp (-(‖a • u‖ ^ 2) / 2) =
      a ^ (2 * p) * ((‖u‖ ^ 2) ^ p * Real.exp (-(a ^ 2 * ‖u‖ ^ 2) / 2)) := fun u => by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha, mul_pow, mul_pow, pow_mul]; ring_nf
  have hd3 : ∀ u : 𝔼, cliffordDagger (n + n) (coordOf ((𝔈).hvecDagger (zAt u) * (𝔈).hvec (zAt u))) =
      coordOf ((𝔈).hvecDagger (zAt u) * (𝔈).hvec (zAt u)) := fun u => by
    rw [cliffordDagger_coordOf_mul, cliffordDagger_coordOf_hvec, cliffordDagger_coordOf_hvecDagger,
      ← coordOf_mul]
  have hd4 : ∀ u : 𝔼, cliffordDagger (n + n) (coordOf ((𝔈).hvec (zAt u) * (𝔈).hvecDagger (zAt u))) =
      coordOf ((𝔈).hvec (zAt u) * (𝔈).hvecDagger (zAt u)) := fun u => by
    rw [cliffordDagger_coordOf_mul, cliffordDagger_coordOf_hvec, cliffordDagger_coordOf_hvecDagger,
      ← coordOf_mul]
  have hc1 : starRingEnd ℂ ((-1 : ℂ) ^ p * (Complex.I / 2) * (a ^ (2 * p + 1) : ℝ)) * (a ^ n : ℝ) =
      (-1 : ℂ) ^ (p + 1) * (Complex.I / 2) * (a ^ (n + 2 * p + 1) : ℝ) := by
    simp only [map_mul, map_pow, map_neg, map_one, map_div₀, Complex.conj_I, map_ofNat, Complex.conj_ofReal]
    push_cast; ring
  have hc3 : starRingEnd ℂ ((-1 : ℂ) ^ (p + 1) * (1 / 4) * (a ^ (2 * p + 2) : ℝ)) * (a ^ n : ℝ) =
      (-1 : ℂ) ^ (p + 1) * (1 / 4) * (a ^ (n + 2 * p + 2) : ℝ) := by
    simp only [map_mul, map_pow, map_neg, map_one, map_div₀, map_ofNat, Complex.conj_ofReal]
    push_cast; ring
  have h1 := fun ξ => (unitaryFourier_hchWavelet (n := n) hn p ξ).1
  have h2 := fun ξ => (unitaryFourier_hchWavelet (n := n) hn p ξ).2.1
  have h3 := fun ξ => (unitaryFourier_hchWavelet (n := n) hn p ξ).2.2.1
  have h4 := fun ξ => (unitaryFourier_hchWavelet (n := n) hn p ξ).2.2.2
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← hc1]
    refine cliffordWaveletTransform_eq_unitaryFourier_of ha b (M := fun u => (𝔈).hvec (zAt u)) (fun u => ?_) fun u => cliffordDagger_coordOf_hvec _
    rw [h1, HermHeaviside.hvec_zAt_smul, coordOf_smul, smul_smul, hρ]
    congr 1; push_cast; ring
  · rw [← hc1]
    refine cliffordWaveletTransform_eq_unitaryFourier_of ha b (M := fun u => (𝔈).hvecDagger (zAt u)) (fun u => ?_) fun u => cliffordDagger_coordOf_hvecDagger _
    rw [h2, HermHeaviside.hvecDagger_zAt_smul, coordOf_smul, smul_smul, hρ]
    congr 1; push_cast; ring
  · rw [← hc3]
    refine cliffordWaveletTransform_eq_unitaryFourier_of ha b (fun u => ?_) hd3
    rw [h3, HermHeaviside.hvec_zAt_smul, HermHeaviside.hvecDagger_zAt_smul, smul_mul_smul_comm, coordOf_smul,
      smul_smul, hρ]
    congr 1; push_cast; ring
  · rw [← hc3]
    refine cliffordWaveletTransform_eq_unitaryFourier_of ha b (fun u => ?_) hd4
    rw [h4, HermHeaviside.hvec_zAt_smul, HermHeaviside.hvecDagger_zAt_smul, smul_mul_smul_comm, coordOf_smul,
      smul_smul, hρ]
    congr 1; push_cast; ring

end CliffordAnalysis
