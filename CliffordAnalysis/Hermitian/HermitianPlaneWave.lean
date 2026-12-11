/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hermitian.SmoothBihomogeneous

/-!
# Plane waves of Hermitean type

[BDeSS05c, §7]: on `ℝ^{2n} = ℂⁿ`, with parameters `u† = ∑ⱼ ūⱼ 𝔣ⱼ†` and `v = ∑ⱼ vⱼ 𝔣ⱼ`, the two
complex plane wave variables `α = {z, u†} = ∑ⱼ zⱼ ūⱼ` and `β = {z†, v} = ∑ⱼ z̄ⱼ vⱼ`
(`alphaCLM c`, `betaCLM d`, `cⱼ = ūⱼ`, `dⱼ = vⱼ`, fully independent). For `g` holomorphic on `ℂ²`
(here `ContDiff ℂ ∞`) and a constant `w`, the plane wave `ξ ↦ g(α, β) w` (`hPlaneWave`) satisfies

* `hDirac_planeWave_apply`, `hDiracDagger_planeWave_apply` — `∂_z g(α, β) = u† ∂_α g(α, β)`,
  `∂_z† g(α, β) = v ∂_β g(α, β)`;
* `uDag_mul_uDag`, `vVec_mul_vVec`, `vVec_mul_uDag_add` — `u†² = 0 = v²`, `{v, u†} = ∑ⱼ vⱼūⱼ`;
* `hMonogenic_planeWave` — for a Hermitean orthogonal two-frame, `∑ⱼ vⱼūⱼ = 0`, the functions
  `u† v h(α, β)` are `h`-monogenic, and `u† v = −v u† = u† ∧ v` (`uDag_mul_vVec_eq`);
  the `h`-monogenic exponential `u† v exp(α + β)` (`hMonogenic_exp_planeWave`);
* the second type: `τ = ∑ⱼ (eⱼtⱼ + e_{n+j}sⱼ)`, `τ| = ∑ⱼ (eⱼsⱼ − e_{n+j}tⱼ)` with `tⱼ, sⱼ ∈ ℂ`:
  `τ = v − u†`, `τ| = −i(v + u†)` for `vⱼ = tⱼ + isⱼ`, `ūⱼ = tⱼ − isⱼ` (`tau_eq`, `tauBar_eq`),
  `⟨X, τ⟩ = ½(α + β)`, `⟨X, τ|⟩ = (i/2)(α − β)` (`inner_tau_eq`, `inner_tauBar_eq`),
  `⟨X, τ⟩ = −½{X, τ}` (`inner_tau_anticomm`), `τ τ| = 2i u† ∧ v` (`tau_mul_tauBar`),
  `τ² = −{v, u†}` (`tau_mul_tau`), so that `τ² = 0` gives `τ τ| = 2i u† v`, and
  `τ τ| h(⟨X, τ⟩, ⟨X, τ|⟩)` is then a null solution of `∂_X` and `∂_{X|}` (`hMonogenic_tau_planeWave`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open ClassicalAnalysis ClassicalAnalysis.DiracWeylSystem Finset

open scoped TensorProduct

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝒮" => smoothDiracWeylC (n + n)
local notation "𝔼ℂ" => EuclideanSpace ℝ (Fin (n + n))
local notation "𝔊" => complexEucGens (n + n)

/-! ## The Witt vectors `u†`, `v` -/

/-- `u† = ∑ⱼ cⱼ 𝔣ⱼ†`, `cⱼ = ūⱼ`. -/
def uDag (c : Fin n → ℂ) : ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + n) := ∑ j, c j • (𝔊).wittDagger j

/-- `v = ∑ⱼ dⱼ 𝔣ⱼ`. -/
def vVec (d : Fin n → ℂ) : ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + n) := ∑ j, d j • (𝔊).witt j

/-- **`u†² = 0`**. -/
theorem uDag_mul_uDag (c : Fin n → ℂ) : uDag c * uDag c = 0 := by
  unfold uDag
  exact sum_mul_self_eq_zero_of_anticomm fun j k => by
    simp only [smul_mul_smul_comm, ← smul_add, mul_comm (c k)]
    rw [smul_add, ← smul_add, (𝔊).wittDagger_anticomm, smul_zero]

/-- **`v² = 0`**. -/
theorem vVec_mul_vVec (d : Fin n → ℂ) : vVec d * vVec d = 0 := by
  unfold vVec
  exact sum_mul_self_eq_zero_of_anticomm fun j k => by
    simp only [smul_mul_smul_comm, mul_comm (d k)]
    rw [← smul_add, (𝔊).witt_anticomm, smul_zero]

/-- **`{v, u†} = ∑ⱼ vⱼ ūⱼ`**. -/
theorem vVec_mul_uDag_add (c d : Fin n → ℂ) :
    vVec d * uDag c + uDag c * vVec d = (∑ j, d j * c j) • (1 : ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + n)) := by
  simp only [vVec, uDag, sum_mul_sum, smul_mul_smul_comm]
  rw [sum_comm (f := fun j k => (c j * d k) • ((𝔊).wittDagger j * (𝔊).witt k)), ← sum_add_distrib,
    sum_smul]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_add_distrib]
  simp only [mul_comm (c _) (d j), ← smul_add, (𝔊).witt_mul_wittDagger_add]
  rw [sum_eq_single j (fun k _ hk => by simp [Ne.symm hk]) (by simp)]
  simp

/-- **`u† v = −v u† = u† ∧ v`** for a Hermitean orthogonal two-frame, `∑ⱼ vⱼ ūⱼ = 0`. -/
theorem uDag_mul_vVec_eq {c d : Fin n → ℂ} (h : ∑ j, d j * c j = 0) :
    uDag c * vVec d = -(vVec d * uDag c) ∧ uDag c * vVec d = CliffordGens.wedgeProd (uDag c) (vVec d) := by
  have e := vVec_mul_uDag_add c d
  simp only [h, zero_smul] at e
  have e' : uDag c * vVec d = -(vVec d * uDag c) := eq_neg_of_add_eq_zero_right e
  refine ⟨e', ?_⟩
  rw [CliffordGens.wedgeProd, e']
  module

/-! ## The plane wave variables -/

/-- **`α = {z, u†} = ∑ⱼ zⱼ cⱼ`**, `cⱼ = ūⱼ`. -/
def alphaCLM (c : Fin n → ℂ) : 𝔼ℂ →L[ℝ] ℂ := ∑ j, c j • zAtCLM j

/-- **`β = {z†, v} = ∑ⱼ z̄ⱼ dⱼ`**, `dⱼ = vⱼ`. -/
def betaCLM (d : Fin n → ℂ) : 𝔼ℂ →L[ℝ] ℂ :=
  ∑ j, d j • (Complex.conjCLE.toContinuousLinearMap.comp (zAtCLM j))

private theorem alphaCLM_apply (c : Fin n → ℂ) (ξ : 𝔼ℂ) : alphaCLM c ξ = ∑ j, c j * zAt ξ j := by
  simp [alphaCLM, zAtCLM_apply]

private theorem betaCLM_apply (d : Fin n → ℂ) (ξ : 𝔼ℂ) :
    betaCLM d ξ = ∑ j, d j * starRingEnd ℂ (zAt ξ j) := by
  simp [betaCLM, zAtCLM_apply]

private theorem alphaCLM_unitVec_castAdd (c : Fin n → ℂ) (k : Fin n) :
    alphaCLM c (unitVec (Fin.castAdd n k)) = c k := by
  simp [alphaCLM, zAtCLM_unitVec_castAdd]

private theorem alphaCLM_unitVec_natAdd (c : Fin n → ℂ) (k : Fin n) :
    alphaCLM c (unitVec (Fin.natAdd n k)) = c k * Complex.I := by
  simp [alphaCLM, -Fin.natAdd_eq_addNat, zAtCLM_unitVec_natAdd]

private theorem betaCLM_unitVec_castAdd (d : Fin n → ℂ) (k : Fin n) :
    betaCLM d (unitVec (Fin.castAdd n k)) = d k := by
  simp [betaCLM, zAtCLM_unitVec_castAdd]

private theorem betaCLM_unitVec_natAdd (d : Fin n → ℂ) (k : Fin n) :
    betaCLM d (unitVec (Fin.natAdd n k)) = -(d k * Complex.I) := by
  simp [betaCLM, -Fin.natAdd_eq_addNat, zAtCLM_unitVec_natAdd, apply_ite (starRingEnd ℂ),
    Complex.conj_I]

/-! ## The plane waves `g(α, β) w` -/

/-- **The plane wave** `ξ ↦ g(α(ξ), β(ξ)) w`, `g` holomorphic on `ℂ²`. -/
def hPlaneWave (g : ℂ × ℂ → ℂ) (hg : ContDiff ℂ ⊤ g) (c d : Fin n → ℂ)
    (w : CliffordCoordVec (n + n)) : cliffordSmoothFun (n + n) :=
  ⟨fun ξ => g (alphaCLM c ξ, betaCLM d ξ) • w, by
    have hg' : ContDiff ℝ ⊤ g := hg.restrict_scalars ℝ
    have hc : ContDiff ℝ ⊤ (fun ξ : 𝔼ℂ => g (alphaCLM c ξ, betaCLM d ξ)) :=
      hg'.comp ((alphaCLM c).prod (betaCLM d)).contDiff
    exact mem_cliffordSmoothFun.2 ((hc.smul contDiff_const).of_le le_top)⟩

private theorem planeWave_apply (g : ℂ × ℂ → ℂ) (hg : ContDiff ℂ ⊤ g) (c d : Fin n → ℂ)
    (w : CliffordCoordVec (n + n)) (ξ : 𝔼ℂ) :
    hPlaneWave g hg c d w ξ = g (alphaCLM c ξ, betaCLM d ξ) • w := rfl

/-- `∂_α g`, `∂_β g`. -/
def dAlpha (g : ℂ × ℂ → ℂ) (q : ℂ × ℂ) : ℂ := fderiv ℂ g q (1, 0)

/-- `∂_β g`. -/
def dBeta (g : ℂ × ℂ → ℂ) (q : ℂ × ℂ) : ℂ := fderiv ℂ g q (0, 1)

theorem planeWave_D_apply (g : ℂ × ℂ → ℂ) (hg : ContDiff ℂ ⊤ g) (c d : Fin n → ℂ)
    (w : CliffordCoordVec (n + n)) (ξ : 𝔼ℂ) (a : Fin (n + n)) :
    (𝒮).D a (hPlaneWave g hg c d w) ξ =
      (alphaCLM c (unitVec a) * dAlpha g (alphaCLM c ξ, betaCLM d ξ) +
        betaCLM d (unitVec a) * dBeta g (alphaCLM c ξ, betaCLM d ξ)) • w := by
  rw [smoothDiracWeylC_D_apply]
  set L : 𝔼ℂ →L[ℝ] ℂ × ℂ := (alphaCLM c).prod (betaCLM d)
  have hd : DifferentiableAt ℂ g (L ξ) := (hg.differentiable (by simp)) _
  have hc := (hd.hasFDerivAt.restrictScalars ℝ).comp ξ L.hasFDerivAt
  change fderiv ℝ (fun y => (g ∘ L) y • w) ξ (unitVec a) = _
  rw [(hc.smul_const w).fderiv]
  simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_comp,
    Function.comp_apply, ContinuousLinearMap.coe_restrictScalars', L,
    ContinuousLinearMap.prod_apply, dAlpha, dBeta]
  congr 1
  have e : ((alphaCLM c (unitVec a), betaCLM d (unitVec a)) : ℂ × ℂ) =
      alphaCLM c (unitVec a) • ((1 : ℂ), (0 : ℂ)) + betaCLM d (unitVec a) • ((0 : ℂ), (1 : ℂ)) := by
    ext <;> simp
  rw [e, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

private theorem planeWave_dz_dzc_apply (g : ℂ × ℂ → ℂ) (hg : ContDiff ℂ ⊤ g) (c d : Fin n → ℂ)
    (w : CliffordCoordVec (n + n)) (ξ : 𝔼ℂ) (k : Fin n) :
    (𝒮).dz k (hPlaneWave g hg c d w) ξ = (c k * dAlpha g (alphaCLM c ξ, betaCLM d ξ)) • w ∧
    (𝒮).dzc k (hPlaneWave g hg c d w) ξ = (d k * dBeta g (alphaCLM c ξ, betaCLM d ξ)) • w := by
  simp only [DiracWeylSystem.dz, DiracWeylSystem.dzc, LinearMap.smul_apply, LinearMap.sub_apply,
    LinearMap.add_apply, cliffordSmoothFun.smul_apply, cliffordSmoothFun.sub_apply,
    cliffordSmoothFun.add_apply, planeWave_D_apply, alphaCLM_unitVec_castAdd,
    alphaCLM_unitVec_natAdd, betaCLM_unitVec_castAdd, betaCLM_unitVec_natAdd, smul_smul,
    ← sub_smul, ← add_smul]
  constructor <;> congr 1 <;> ring_nf <;> simp only [Complex.I_sq] <;> ring

/-- **`∂_z g(α, β) = u† ∂_α g(α, β)`** [BDeSS05c, §7]. -/
theorem hDirac_planeWave_apply (g : ℂ × ℂ → ℂ) (hg : ContDiff ℂ ⊤ g) (c d : Fin n → ℂ)
    (w : CliffordCoordVec (n + n)) (ξ : 𝔼ℂ) :
    (𝒮).hDirac (hPlaneWave g hg c d w) ξ =
      dAlpha g (alphaCLM c ξ, betaCLM d ξ) • cliffordMulCC (uDag c) w := by
  simp only [DiracWeylSystem.hDirac, LinearMap.sum_apply, mul_apply_eq_comp,
    cliffordSmoothFun.sum_apply, ← smoothCliffordOpCC_wittDagger, smoothCliffordOpCC_apply,
    (planeWave_dz_dzc_apply _ _ _ _ _ _ _).1, map_smul, uDag, map_sum, LinearMap.sum_apply,
    smul_sum, smul_smul, LinearMap.smul_apply]
  exact sum_congr rfl fun k _ => by rw [mul_comm]

/-- **`∂_z† g(α, β) = v ∂_β g(α, β)`** [BDeSS05c, §7]. -/
theorem hDiracDagger_planeWave_apply (g : ℂ × ℂ → ℂ) (hg : ContDiff ℂ ⊤ g) (c d : Fin n → ℂ)
    (w : CliffordCoordVec (n + n)) (ξ : 𝔼ℂ) :
    (𝒮).hDiracDagger (hPlaneWave g hg c d w) ξ =
      dBeta g (alphaCLM c ξ, betaCLM d ξ) • cliffordMulCC (vVec d) w := by
  simp only [DiracWeylSystem.hDiracDagger, LinearMap.sum_apply, mul_apply_eq_comp,
    cliffordSmoothFun.sum_apply, ← smoothCliffordOpCC_witt, smoothCliffordOpCC_apply,
    (planeWave_dz_dzc_apply _ _ _ _ _ _ _).2, map_smul, vVec, map_sum, LinearMap.sum_apply,
    smul_sum, smul_smul, LinearMap.smul_apply]
  exact sum_congr rfl fun k _ => by rw [mul_comm]

/-- **The `h`-monogenic plane waves `u† v h(α, β)`** [BDeSS05c, §7]: for a Hermitean orthogonal
two-frame, `∑ⱼ vⱼ ūⱼ = 0`, and any constant `a` on the right. -/
theorem hMonogenic_planeWave (g : ℂ × ℂ → ℂ) (hg : ContDiff ℂ ⊤ g) {c d : Fin n → ℂ}
    (h : ∑ j, d j * c j = 0) (a : ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + n)) :
    (𝒮).hDirac (hPlaneWave g hg c d (coordOf (uDag c * vVec d * a))) = 0 ∧
      (𝒮).hDiracDagger (hPlaneWave g hg c d (coordOf (uDag c * vVec d * a))) = 0 := by
  have e := vVec_mul_uDag_add c d
  simp only [h, zero_smul] at e
  have hv : vVec d * (uDag c * vVec d * a) = 0 := by
    have h3 : vVec d * (uDag c * vVec d * a) = (vVec d * uDag c + uDag c * vVec d) * vVec d * a -
        uDag c * (vVec d * vVec d) * a := by noncomm_ring
    rw [h3, e, vVec_mul_vVec]
    simp
  have hu : uDag c * (uDag c * vVec d * a) = 0 := by
    rw [← mul_assoc, ← mul_assoc, uDag_mul_uDag, zero_mul, zero_mul]
  constructor <;> refine cliffordSmoothFun.ext fun ξ => ?_
  · rw [hDirac_planeWave_apply, cliffordMulCC_coordOf, hu, coordOf_zero, smul_zero]; rfl
  · rw [hDiracDagger_planeWave_apply, cliffordMulCC_coordOf, hv, coordOf_zero, smul_zero]; rfl

theorem contDiff_exp_add : ContDiff ℂ ⊤ (fun q : ℂ × ℂ => Complex.exp (q.1 + q.2)) :=
  Complex.contDiff_exp.comp (contDiff_fst.add contDiff_snd)

/-- **The `h`-monogenic exponential `u† v exp({z, u†} + {z†, v})`** [BDeSS05c, §7]. -/
theorem hMonogenic_exp_planeWave {c d : Fin n → ℂ} (h : ∑ j, d j * c j = 0) :
    (∀ ξ, hPlaneWave _ contDiff_exp_add c d (coordOf (uDag c * vVec d * 1)) ξ =
      Complex.exp (alphaCLM c ξ + betaCLM d ξ) • coordOf (uDag c * vVec d)) ∧
    (𝒮).hDirac (hPlaneWave _ contDiff_exp_add c d (coordOf (uDag c * vVec d * 1))) = 0 ∧
      (𝒮).hDiracDagger (hPlaneWave _ contDiff_exp_add c d (coordOf (uDag c * vVec d * 1))) = 0 :=
  ⟨fun ξ => by rw [planeWave_apply, mul_one], hMonogenic_planeWave _ _ h 1⟩

/-! ## The second type: `τ`, `τ|` -/

/-- `τ = ∑ⱼ (eⱼtⱼ + e_{n+j}sⱼ)`. -/
def tauVec (t s : Fin n → ℂ) : ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + n) := (𝔊).vecG (Fin.append t s)

/-- `τ| = ∑ⱼ (eⱼsⱼ − e_{n+j}tⱼ)`. -/
def tauBarVec (t s : Fin n → ℂ) : ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + n) :=
  (𝔊).vecG (Fin.append s (-t))

/-- **`τ = v − u†`**, `vⱼ = tⱼ + isⱼ`, `ūⱼ = tⱼ − isⱼ`. -/
theorem tau_eq (t s : Fin n → ℂ) :
    tauVec t s = vVec (t + Complex.I • s) - uDag (t - Complex.I • s) := by
  simp only [tauVec, vVec, uDag, CliffordGens.vecG_append, CliffordGens.witt_eq,
    CliffordGens.wittDagger_eq, ← sum_sub_distrib, ← sum_add_distrib, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul]
  refine sum_congr rfl fun j _ => ?_
  match_scalars <;> ring_nf
  simp only [Complex.I_sq]
  ring

/-- **`τ| = −i(v + u†)`**. -/
theorem tauBar_eq (t s : Fin n → ℂ) :
    tauBarVec t s = (-Complex.I) • (vVec (t + Complex.I • s) + uDag (t - Complex.I • s)) := by
  simp only [tauBarVec, vVec, uDag, CliffordGens.vecG_append, CliffordGens.witt_eq,
    CliffordGens.wittDagger_eq, ← sum_add_distrib, smul_sum, Pi.add_apply, Pi.sub_apply,
    Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
  refine sum_congr rfl fun j _ => ?_
  match_scalars <;> ring_nf <;> simp only [Complex.I_sq] <;> ring

/-- **`τ² = −{v, u†}`**: `τ² = 0` iff `{v, u†} = ∑ⱼ vⱼūⱼ = 0`. -/
theorem tau_mul_tau (t s : Fin n → ℂ) :
    tauVec t s * tauVec t s = (-∑ j, (t + Complex.I • s) j * (t - Complex.I • s) j) •
      (1 : ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + n)) := by
  rw [tau_eq, sub_mul, mul_sub, mul_sub, vVec_mul_vVec, uDag_mul_uDag, zero_sub, sub_zero,
    ← neg_add', vVec_mul_uDag_add, neg_smul]

/-- **`τ τ| = −i(v − u†)(v + u†) = i(u†v − vu†) = 2i u† ∧ v`**, and `= 2i u†v` when `τ² = 0`. -/
theorem tau_mul_tauBar (t s : Fin n → ℂ) :
    tauVec t s * tauBarVec t s = ((2 : ℂ) * Complex.I) •
        CliffordGens.wedgeProd (uDag (t - Complex.I • s)) (vVec (t + Complex.I • s)) ∧
      (∑ j, (t + Complex.I • s) j * (t - Complex.I • s) j = 0 →
        tauVec t s * tauBarVec t s = ((2 : ℂ) * Complex.I) •
          (uDag (t - Complex.I • s) * vVec (t + Complex.I • s))) := by
  have e : tauVec t s * tauBarVec t s = Complex.I • (uDag (t - Complex.I • s) * vVec (t + Complex.I • s) -
      vVec (t + Complex.I • s) * uDag (t - Complex.I • s)) := by
    rw [tau_eq, tauBar_eq, mul_smul_comm, sub_mul, mul_add, mul_add, vVec_mul_vVec, uDag_mul_uDag]
    module
  refine ⟨?_, fun h => ?_⟩
  · rw [e, CliffordGens.wedgeProd, smul_smul]; congr 1; ring
  · rw [(uDag_mul_vVec_eq h).2, e, CliffordGens.wedgeProd, smul_smul]; congr 1; ring

/-- `⟨X, τ⟩ = ∑ⱼ (xⱼtⱼ + yⱼsⱼ)`. -/
def innerTau (t s : Fin n → ℂ) (ξ : 𝔼ℂ) : ℂ :=
  ∑ j, ((ξ (Fin.castAdd n j) : ℂ) * t j + (ξ (Fin.natAdd n j) : ℂ) * s j)

/-- **`⟨X, τ⟩ = ½({z, u†} + {z†, v})`**. -/
theorem inner_tau_eq (t s : Fin n → ℂ) (ξ : 𝔼ℂ) :
    innerTau t s ξ = (1 / 2 : ℂ) * (alphaCLM (t - Complex.I • s) ξ + betaCLM (t + Complex.I • s) ξ) := by
  rw [innerTau, alphaCLM_apply, betaCLM_apply, ← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [zAt, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul,
    Complex.conj_ofReal, Complex.conj_I]
  ring_nf; rw [Complex.I_sq]; ring

/-- **`⟨X, τ|⟩ = (i/2)({z, u†} − {z†, v})`**. -/
theorem inner_tauBar_eq (t s : Fin n → ℂ) (ξ : 𝔼ℂ) :
    innerTau s (-t) ξ =
      (Complex.I / 2) * (alphaCLM (t - Complex.I • s) ξ - betaCLM (t + Complex.I • s) ξ) := by
  rw [innerTau, alphaCLM_apply, betaCLM_apply, ← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [zAt, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, map_add,
    map_mul, Complex.conj_ofReal, Complex.conj_I]
  ring_nf; rw [Complex.I_sq]; ring

/-- **`⟨X, τ⟩ = −½{X, τ}`**, `X = ∑ ξₐ eₐ`. -/
theorem inner_tau_anticomm (t s : Fin n → ℂ) (ξ : 𝔼ℂ) :
    (𝔊).vecG (fun a => (ξ a : ℂ)) * tauVec t s + tauVec t s * (𝔊).vecG (fun a => (ξ a : ℂ)) =
      (-2 * innerTau t s ξ) • (1 : ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + n)) := by
  rw [tauVec, CliffordGens.vecG_anticomm, innerTau, Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right, ← sum_add_distrib, mul_sum]
  congr 1
  rw [← sum_neg_distrib]
  exact sum_congr rfl fun i _ => by ring

/-- `(α, β) ↦ h(½(α + β), (i/2)(α − β))`. -/
theorem contDiff_tauComp {h : ℂ × ℂ → ℂ} (hh : ContDiff ℂ ⊤ h) :
    ContDiff ℂ ⊤ (fun q : ℂ × ℂ =>
      h ((1 / 2 : ℂ) * (q.1 + q.2), (Complex.I / 2) * (q.1 - q.2))) :=
  hh.comp ((contDiff_const.mul (contDiff_fst.add contDiff_snd)).prodMk
    (contDiff_const.mul (contDiff_fst.sub contDiff_snd)))

/-- **The plane waves `τ τ| h(⟨X, τ⟩, ⟨X, τ|⟩)`** [BDeSS05c, §7], `τ² = 0`, i.e. `{v, u†} = 0`
(`tau_mul_tau`), `h` holomorphic on `ℂ²`:
the function is `ξ ↦ h(⟨ξ, τ⟩, ⟨ξ, τ|⟩) τ τ|`, it is `2i u† v w(α, β)` with
`w(α, β) = h(½(α + β), (i/2)(α − β))`, and it is a null solution of `∂_X` and `∂_{X|}`. -/
theorem hMonogenic_tau_planeWave {h : ℂ × ℂ → ℂ} (hh : ContDiff ℂ ⊤ h) {t s : Fin n → ℂ}
    (h0 : ∑ j, (t + Complex.I • s) j * (t - Complex.I • s) j = 0) :
    let F := hPlaneWave _ (contDiff_tauComp hh) (t - Complex.I • s) (t + Complex.I • s)
      (coordOf (tauVec t s * tauBarVec t s))
    (∀ ξ, F ξ = h (innerTau t s ξ, innerTau s (-t) ξ) • coordOf (tauVec t s * tauBarVec t s)) ∧
      ((𝒮).dirac F = 0 ∧ (𝒮).twistedDirac F = 0) := by
  intro F
  refine ⟨fun ξ => by rw [planeWave_apply, inner_tau_eq, inner_tauBar_eq], ?_⟩
  have e : coordOf (tauVec t s * tauBarVec t s) =
      coordOf (uDag (t - Complex.I • s) * vVec (t + Complex.I • s) * ((2 * Complex.I : ℂ) • 1)) := by
    rw [(tau_mul_tauBar t s).2 h0, mul_smul_comm, mul_one]
  have hm := hMonogenic_planeWave _ (contDiff_tauComp hh) h0 ((2 * Complex.I : ℂ) • 1)
  rw [← e] at hm
  exact (dirac_twistedDirac_eq_zero_iff (S := (𝒮)) F).2 hm

end CliffordAnalysis
