/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.Quaternion.QuaternionLaurentUnique

/-!
# Principal parts and the order of a pole

[Bra76b, §5]: a principal part of order `p`,
`G(y) = ∑_{d<p} ∑_{j<k} ∑_{s ∈ {1,2,3}ᵈ} (y₀ʲ/j!) Q_s(y) b_{d,j,s}` (`quaternionPrincipalPart`),
taken at `a` as `x ↦ G(x − a)`, is left-`(k)`-monogenic off `a`; and if `f = G(· − a) + h` on a ball
about `a`, `h` left-`(k)`-monogenic there and `a` a non-left-`(k)`-monogenic point of `G(· − a)`, then
`a` is a left-`(k)`-pole of order `p` of `f` (`isQuaternionPole_of_eqOn`).

## The argument

The term of degree `d` of the second series of `f` on the sphere `|u| = ρ` is
`∫ T_d(u) dσ_u G^{(m)}(u)` with `T_d(u) = ∑_s Q_s(x) z_s(u)`, the `d`-th Taylor term of
`u ↦ g₁(u − x)` and so right monogenic and homogeneous of degree `d`
(`quaternionSecondSeriesTerm_zero_eq_flux`).  The data of `h` are left monogenic in the ball, and their
flux vanishes by Stokes' theorem (`quaternionBallFlux_eq_zero_of_ball`); the data of `G` collapse to
`∑_{d'<p} ∑_s Q_s(u) b_{d',m,s}` (`quaternionOuterData_quaternionPrincipalPart`), and `∫ T_d dσ Q_s b`
vanishes for `d ≠ |s|`: it does not depend on the radius, and scales as `ρ^{d−|s|}`
(`quaternionBallFlux_homogeneous_outerFunction`).  The general centre `a` is reached by translation
(`quaternionSecondSeriesTerm_comp_add`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis

local notation "ℍ" => Quaternion ℝ
local notation "𝔢" => euclideanSpaceEquiv 4

/-- **A principal part of order `p`** [Bra76b, Theorem 5.2]:
`G(y) = ∑_{d<p} ∑_{j<k} ∑_{s ∈ {1,2,3}ᵈ} (y₀ʲ/j!) Q_s(y) b_{d,j,s}`. -/
def quaternionPrincipalPart (k p : ℕ) (b : (d : ℕ) → ℕ → (Fin d → Fin 3) → ℍ)
    (y : EuclideanPoint 4) : ℍ :=
  ∑ d ∈ Finset.range p, ∑ j ∈ Finset.range k, ∑ s : Fin d → Fin 3,
    axisPower j (y 0) • (quaternionOuterFunction s y * b d j s)

/-! ## A principal part is monogenic off its centre -/

theorem contDiff_axisPower_zero (j : ℕ) :
    ContDiff ℝ ∞ fun x : EuclideanPoint 4 => axisPower j (x 0) := by
  simp only [axisPower]; fun_prop

theorem contDiffOn_quaternionOuterFunction_mul {d : ℕ} (s : Fin d → Fin 3) (c : ℍ) :
    ContDiffOn ℝ ∞ (fun x => quaternionOuterFunction s x * c) {x | x ≠ 0} :=
  (contDiffOn_quaternionOuterFunction s).mul contDiffOn_const

theorem contDiffOn_outerTerm (j : ℕ) {d : ℕ} (s : Fin d → Fin 3) (c : ℍ) :
    ContDiffOn ℝ ∞ (fun x => axisPower j (x 0) • (quaternionOuterFunction s x * c)) {x | x ≠ 0} :=
  ContDiffOn.smul (f := fun x : EuclideanPoint 4 => axisPower j (x 0))
    (contDiff_axisPower_zero j).contDiffOn (contDiffOn_quaternionOuterFunction_mul s c)

theorem contDiffOn_quaternionPrincipalPart (k p : ℕ) (b : (d : ℕ) → ℕ → (Fin d → Fin 3) → ℍ) :
    ContDiffOn ℝ ∞ (quaternionPrincipalPart k p b) {x | x ≠ 0} :=
  ContDiffOn.sum fun d _ => ContDiffOn.sum fun j _ => ContDiffOn.sum fun s _ =>
    contDiffOn_outerTerm j s (b d j s)

/-- `Dʲ` of a principal part, term by term, off `0`. -/
theorem quaternionDirac_iterate_quaternionPrincipalPart (k p : ℕ)
    (b : (d : ℕ) → ℕ → (Fin d → Fin 3) → ℍ) (i : ℕ) :
    EqOn (quaternionDirac^[i] (quaternionPrincipalPart k p b))
      (fun y => ∑ d ∈ Finset.range p, ∑ j ∈ Finset.range k, ∑ s : Fin d → Fin 3,
        (quaternionDirac^[i] fun x => axisPower j (x 0) • (quaternionOuterFunction s x * b d j s)) y)
      {x | x ≠ 0} := by
  intro y hy
  have hV : IsOpen {x : EuclideanPoint 4 | x ≠ 0} := isOpen_ne
  change (quaternionDirac^[i] fun y => ∑ d ∈ Finset.range p, ∑ j ∈ Finset.range k,
    ∑ s : Fin d → Fin 3, axisPower j (y 0) • (quaternionOuterFunction s y * b d j s)) y = _
  rw [quaternionDirac_iterate_finset_sum hV (fun d _ => ContDiffOn.sum
    fun j _ => ContDiffOn.sum fun s _ => contDiffOn_outerTerm j s (b d j s)) i hy]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [quaternionDirac_iterate_finset_sum hV (fun j _ => ContDiffOn.sum fun s _ =>
    contDiffOn_outerTerm j s (b d j s)) i hy]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [quaternionDirac_iterate_finset_sum hV (fun s _ => contDiffOn_outerTerm j s (b d j s)) i hy]

/-- **A principal part is left-`(k)`-monogenic off `0`.** -/
theorem quaternionDirac_iterate_quaternionPrincipalPart_eqOn_zero (k p : ℕ)
    (b : (d : ℕ) → ℕ → (Fin d → Fin 3) → ℍ) :
    EqOn (quaternionDirac^[k] (quaternionPrincipalPart k p b)) 0 {x | x ≠ 0} := by
  intro y hy
  rw [quaternionDirac_iterate_quaternionPrincipalPart k p b k hy]
  refine Finset.sum_eq_zero fun d _ => Finset.sum_eq_zero fun j hj => Finset.sum_eq_zero fun s _ => ?_
  exact quaternionDirac_iterate_axisPower_smul_eqOn_zero isOpen_ne
    (contDiffOn_quaternionOuterFunction_mul s (b d j s))
    (fun x hx => quaternionDirac_quaternionOuterFunction_mul s (b d j s) hx)
    (Finset.mem_range.1 hj) hy

/-- A principal part at `a` is smooth off `a`. -/
theorem contDiffOn_quaternionPrincipalPart_sub (k p : ℕ) (b : (d : ℕ) → ℕ → (Fin d → Fin 3) → ℍ)
    (a : EuclideanPoint 4) :
    ContDiffOn ℝ ∞ (fun x => quaternionPrincipalPart k p b (x - a)) {x | x ≠ a} :=
  (contDiffOn_quaternionPrincipalPart k p b).comp (contDiff_id.sub contDiff_const).contDiffOn
    fun _ hx => sub_ne_zero.2 hx

/-- **A principal part at `a` is left-`(k)`-monogenic off `a`.** -/
theorem quaternionDirac_iterate_quaternionPrincipalPart_sub_eqOn_zero (k p : ℕ)
    (b : (d : ℕ) → ℕ → (Fin d → Fin 3) → ℍ) (a : EuclideanPoint 4) :
    EqOn (quaternionDirac^[k] fun x => quaternionPrincipalPart k p b (x - a)) 0 {x | x ≠ a} := by
  intro x hx
  rw [quaternionDirac_iterate_comp_sub a]
  exact quaternionDirac_iterate_quaternionPrincipalPart_eqOn_zero k p b (sub_ne_zero.2 hx)

/-- **The data of a principal part collapse**: for `m < k`, off `0`,
`G^{(m)}(u) = ∑_{d<p} ∑_s Q_s(u) b_{d,m,s}`. -/
theorem quaternionOuterData_quaternionPrincipalPart {k m : ℕ} (hm : m < k) (p : ℕ)
    (b : (d : ℕ) → ℕ → (Fin d → Fin 3) → ℍ) :
    EqOn (quaternionOuterData k (fun j => quaternionDirac^[j] (quaternionPrincipalPart k p b)) m)
      (fun u => ∑ d ∈ Finset.range p, ∑ s : Fin d → Fin 3, quaternionOuterFunction s u * b d m s)
      {x | x ≠ 0} := by
  intro u hu
  have hV : IsOpen {x : EuclideanPoint 4 | x ≠ 0} := isOpen_ne
  simp only [quaternionOuterData]
  simp only [quaternionDirac_iterate_quaternionPrincipalPart k p b _ hu, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  have hterm : ∀ j ∈ Finset.range k, ∀ s : Fin d → Fin 3,
      ∑ i ∈ Finset.Ico m k, ((-u 0) ^ (i - m) / ((i - m).factorial : ℝ)) •
        (quaternionDirac^[i] fun x => axisPower j (x 0) • (quaternionOuterFunction s x * b d j s)) u =
      if m = j then quaternionOuterFunction s u * b d j s else 0 := fun j hj s =>
    outerData_axisPower_smul hV (contDiffOn_quaternionOuterFunction_mul s (b d j s))
      (fun x hx => quaternionDirac_quaternionOuterFunction_mul s (b d j s) hx)
      (Finset.mem_range.1 hj) m hu
  rw [Finset.sum_comm]
  calc _ = ∑ j ∈ Finset.range k, ∑ s : Fin d → Fin 3,
        (if m = j then quaternionOuterFunction s u * b d j s else 0) :=
        Finset.sum_congr rfl fun j hj => by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun s _ => hterm j hj s
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_ite_eq]
      simp only [Finset.mem_range.2 hm, ↓reduceIte]

/-! ## Fluxes against right monogenic homogeneous polynomials -/

theorem quaternionBallFlux_add_right {c : EuclideanPoint 4} {ρ : ℝ} {φ ψ ψ' : EuclideanPoint 4 → ℍ}
    (hφ : Continuous fun u : unitSphere 4 => φ (c + ρ • 𝔢 u))
    (hψ : Continuous fun u : unitSphere 4 => ψ (c + ρ • 𝔢 u))
    (hψ' : Continuous fun u : unitSphere 4 => ψ' (c + ρ • 𝔢 u)) :
    quaternionBallFlux c ρ φ (fun y => ψ y + ψ' y) =
      quaternionBallFlux c ρ φ ψ + quaternionBallFlux c ρ φ ψ' := by
  have : CompactSpace (unitSphere 4) := isCompact_iff_compactSpace.1 (isCompact_sphere 0 1)
  have hi : ∀ χ : EuclideanPoint 4 → ℍ, (Continuous fun u : unitSphere 4 => χ (c + ρ • 𝔢 u)) →
      Integrable (fun u : unitSphere 4 =>
        ρ ^ 3 • (φ (c + ρ • 𝔢 u) * quaternionPoint (𝔢 u) * χ (c + ρ • 𝔢 u))) (sphereMeasure 4) :=
    fun χ hχ => Continuous.integrable_of_hasCompactSupport
      (((hφ.mul continuous_quaternionPoint_sphere).mul hχ).const_smul (ρ ^ 3) :
        Continuous fun u : unitSphere 4 =>
          ρ ^ 3 • (φ (c + ρ • 𝔢 u) * quaternionPoint (𝔢 u) * χ (c + ρ • 𝔢 u)))
      (HasCompactSupport.of_compactSpace _)
  simp only [quaternionBallFlux, mul_add, smul_add]
  exact integral_add (hi ψ hψ) (hi ψ' hψ')

/-- `∫ (∑_s c_s φ_s) dσ ψ = ∑_s c_s ∫ φ_s dσ ψ`, all continuous on the sphere. -/
theorem quaternionBallFlux_sum_mul_left {ι : Type*} (t : Finset ι) {c : EuclideanPoint 4} {ρ : ℝ}
    (q : ι → ℍ) {φ : ι → EuclideanPoint 4 → ℍ} {ψ : EuclideanPoint 4 → ℍ}
    (hφ : ∀ i ∈ t, Continuous fun u : unitSphere 4 => φ i (c + ρ • 𝔢 u))
    (hψ : Continuous fun u : unitSphere 4 => ψ (c + ρ • 𝔢 u)) :
    quaternionBallFlux c ρ (fun y => ∑ i ∈ t, q i * φ i y) ψ =
      ∑ i ∈ t, q i * quaternionBallFlux c ρ (φ i) ψ := by
  have : CompactSpace (unitSphere 4) := isCompact_iff_compactSpace.1 (isCompact_sphere 0 1)
  simp only [quaternionBallFlux, Finset.sum_mul, Finset.smul_sum]
  rw [integral_finsetSum _ fun i hi => ?_]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [← smul_eq_mul, ← integral_smul]
    congr 1
    funext u
    rw [smul_eq_mul, mul_smul_comm, mul_assoc, mul_assoc, mul_assoc]
  · exact Continuous.integrable_of_hasCompactSupport
      (((((continuous_const (y := q i)).mul (hφ i hi)).mul continuous_quaternionPoint_sphere).mul
        hψ).const_smul (ρ ^ 3) : Continuous fun u : unitSphere 4 =>
          ρ ^ 3 • (q i * φ i (c + ρ • 𝔢 u) * quaternionPoint (𝔢 u) * ψ (c + ρ • 𝔢 u)))
      (HasCompactSupport.of_compactSpace _)

/-- **Stokes on a ball**: for `P` smooth and right monogenic and `W` left monogenic in `B(0, r)`,
`∫_{|u|=ρ} P dσ W = 0`, `0 < ρ < r`. -/
theorem quaternionBallFlux_eq_zero_of_ball {P W : EuclideanPoint 4 → ℍ} {r ρ : ℝ} (hρ : 0 < ρ)
    (hρr : ρ < r) (hP : ContDiff ℝ ∞ P) (hPD : ∀ x, quaternionRightDirac P x = 0)
    (hW : ContDiffOn ℝ 1 W (euclideanBall 0 r)) (hWD : EqOn (quaternionDirac W) 0 (euclideanBall 0 r)) :
    quaternionBallFlux 0 ρ P W = 0 := by
  have hsub : euclideanClosedBall (0 : EuclideanPoint 4) ρ ⊆ euclideanBall 0 r :=
    fun y hy => lt_of_le_of_lt hy hρr
  rw [quaternionBallFlux_eq_integral hρ (isOpen_euclideanBall 0 r) hsub
      (hP.contDiffOn.of_le (by exact_mod_cast le_top)) hW,
    setIntegral_congr_fun (g := fun _ => 0) (measurableSet_euclideanBall 0 ρ) fun y hy => by
      have hy' : y ∈ euclideanBall (0 : EuclideanPoint 4) r := lt_trans hy hρr
      simp [hPD y, hWD hy']]
  simp

/-- **`∫_{|u|=ρ} P dσ_u Q_t(u) b = 0`** for `P` smooth, right monogenic and homogeneous of degree
`d ≠ |t|`: the flux does not depend on `ρ` and scales as `ρ^{d−|t|}`. -/
theorem quaternionBallFlux_homogeneous_outerFunction {d e : ℕ} (hde : d ≠ e)
    {P : EuclideanPoint 4 → ℍ} (hP : ContDiff ℝ ∞ P) (hh : QuaternionHomogeneous d P)
    (hPD : ∀ x, quaternionRightDirac P x = 0) (t : Fin e → Fin 3) (b : ℍ) {ρ : ℝ} (hρ : 0 < ρ) :
    quaternionBallFlux 0 ρ P (fun u => quaternionOuterFunction t u * b) = 0 := by
  set F : ℝ → ℍ := fun ρ => quaternionBallFlux 0 ρ P (fun u => quaternionOuterFunction t u * b)
  set U : Set (EuclideanPoint 4) := {x | x ≠ 0}
  have hq : ContDiffOn ℝ 1 (fun u => quaternionOuterFunction t u * b) U :=
    (contDiffOn_quaternionOuterFunction_mul t b).of_le (by exact_mod_cast le_top)
  have hDq : EqOn (quaternionDirac fun u => quaternionOuterFunction t u * b) 0 U :=
    fun u hu => quaternionDirac_quaternionOuterFunction_mul t b hu
  have hind : ∀ R₁ R₂, 0 < R₁ → R₁ < R₂ → F R₂ = F R₁ := fun R₁ R₂ h1 h12 =>
    quaternionBallFlux_eq_of_annulus h1 h12 isOpen_ne (fun y hy h0 => by
        have := hy.1
        rw [h0, sub_zero, show (0 : EuclideanPoint 4) = 𝔢 0 from (map_zero _).symm,
          euclideanNorm_euclideanSpaceEquiv, norm_zero] at this
        linarith)
      (hP.contDiffOn.of_le (by exact_mod_cast le_top)) hq (fun x _ => hPD x) hDq
  have hscale : ∀ ρ, 0 < ρ → F ρ = (ρ ^ d / ρ ^ e) • F 1 := by
    intro ρ hρ
    simp only [F, quaternionBallFlux, zero_add, one_smul, one_pow]
    rw [← integral_smul]
    congr 1
    funext u
    rw [hh, quaternionOuterFunction_smul t hρ]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
    congr 1
    field_simp
    ring
  have h2 := hind 1 2 one_pos one_lt_two
  rw [hscale 2 two_pos] at h2
  have hne : (2 : ℝ) ^ d / 2 ^ e ≠ 1 := by
    rw [ne_eq, div_eq_one_iff_eq (by positivity)]
    exact fun h => hde (Nat.pow_right_injective le_rfl (by exact_mod_cast h))
  have h1 : F 1 = 0 := by
    have : ((2 : ℝ) ^ d / 2 ^ e - 1) • F 1 = 0 := by rw [sub_smul, h2, one_smul, sub_self]
    exact (smul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hne)
  change F ρ = 0
  rw [hscale ρ hρ, h1, smul_zero]

/-! ## The second series in terms of Taylor terms of the kernel -/

/-- **The term of degree `d` of the second series about `0` is a flux**: for `x ≠ 0`,
`∑_s Q_s(x) ∫ z_s(u) dσ_u G^{(m)}(u) = ∫ T_d(u) dσ_u G^{(m)}(u)`, `T_d` the `d`-th Taylor term of
`u ↦ g₁(u − x)` at `0`. -/
theorem quaternionSecondSeriesTerm_zero_eq_flux (k : ℕ) (f : EuclideanPoint 4 → ℍ) {ρ : ℝ} (m d : ℕ)
    {x : EuclideanPoint 4} (hx : x ≠ 0)
    (hψ : Continuous fun u : unitSphere 4 =>
      quaternionOuterData k (fun j => quaternionDirac^[j] f) m ((0 : EuclideanPoint 4) + ρ • 𝔢 u)) :
    quaternionSecondSeriesTerm k f 0 ρ m d x = quaternionBallFlux 0 ρ
      (quaternionTaylorTerm (fun u => quaternionKernel 1 (u - x)) 0 d)
      (quaternionOuterData k (fun j => quaternionDirac^[j] f) m) := by
  have hT : quaternionTaylorTerm (fun u => quaternionKernel 1 (u - x)) 0 d =
      fun u => ∑ s : Fin d → Fin 3, quaternionOuterFunction s x * fueterProduct s u :=
    funext (quaternionTaylorTerm_quaternionKernel_one_sub hx d)
  have hdata : (fun u : EuclideanPoint 4 => ∑ j ∈ Finset.Ico m k,
      ((-(u 0 - (0 : EuclideanPoint 4) 0)) ^ (j - m) / ((j - m).factorial : ℝ)) •
        (quaternionDirac^[j] f) u) = quaternionOuterData k (fun j => quaternionDirac^[j] f) m := by
    funext u; simp [quaternionOuterData]
  rw [hT, quaternionBallFlux_sum_mul_left _ _ (fun s _ =>
    (contDiff_fueterProduct s).continuous.comp (continuous_sphere_point ρ)) hψ]
  simp only [quaternionSecondSeriesTerm, sub_zero, hdata]

/-! ## Poles from principal parts -/

/-- `Dʲ(F + G) = DʲF + DʲG` on an open set where both are smooth. -/
theorem quaternionDirac_iterate_add_eqOn {W : Set (EuclideanPoint 4)} (hW : IsOpen W)
    {F G : EuclideanPoint 4 → ℍ} (hF : ContDiffOn ℝ ∞ F W) (hG : ContDiffOn ℝ ∞ G W) (j : ℕ) :
    EqOn (quaternionDirac^[j] fun y => F y + G y)
      (fun y => (quaternionDirac^[j] F) y + (quaternionDirac^[j] G) y) W := by
  intro y hy
  have h := quaternionDirac_iterate_finset_sum (s := Finset.univ) hW
    (F := fun i : Fin 2 => ![F, G] i) (fun i _ => by fin_cases i <;> simpa) j hy
  simpa [Fin.sum_univ_two] using h

/-- **The second series of `G + h` breaks off at `p`**: for `f = G + h` on `B(0, r)`, `G` a principal
part of order `p ≤ d` and `h` left-`(k)`-monogenic there, the term of degree `d` of the second series
of `f` vanishes on every sphere `|u| = ρ < r`. -/
theorem quaternionSecondSeriesTerm_eq_zero_of_eqOn {k p m d : ℕ} (hm : m < k) (hpd : p ≤ d)
    {b : (d : ℕ) → ℕ → (Fin d → Fin 3) → ℍ} {f h : EuclideanPoint 4 → ℍ} {r ρ : ℝ} (hρ : 0 < ρ)
    (hρr : ρ < r) (hh : ContDiffOn ℝ ∞ h (euclideanBall 0 r))
    (hhD : EqOn (quaternionDirac^[k] h) 0 (euclideanBall 0 r))
    (hf : EqOn f (fun y => quaternionPrincipalPart k p b y + h y) (euclideanBall 0 r))
    {x : EuclideanPoint 4} (hx : x ≠ 0) :
    quaternionSecondSeriesTerm k f 0 ρ m d x = 0 := by
  set G := quaternionPrincipalPart k p b
  set B := euclideanBall (0 : EuclideanPoint 4) r
  have hB : IsOpen B := isOpen_euclideanBall 0 r
  set W := B ∩ {y | y ≠ 0}
  have hW : IsOpen W := hB.inter isOpen_ne
  have hG : ContDiffOn ℝ ∞ G W := (contDiffOn_quaternionPrincipalPart k p b).mono inter_subset_right
  have hhW : ContDiffOn ℝ ∞ h W := hh.mono inter_subset_left
  have hDf : ∀ j, EqOn (quaternionDirac^[j] f)
      (fun y => (quaternionDirac^[j] G) y + (quaternionDirac^[j] h) y) W := fun j =>
    (quaternionDirac_iterate_eqOn_of_eqOn hW (hf.mono inter_subset_left) j).trans
      (quaternionDirac_iterate_add_eqOn hW hG hhW j)
  have hsph : ∀ u : unitSphere 4, (0 : EuclideanPoint 4) + ρ • 𝔢 u ∈ W := fun u => by
    have hn := euclideanNorm_zero_add_smul_sphere hρ.le u
    refine ⟨show euclideanNorm (_ - 0) < r by rw [sub_zero, hn]; exact hρr, fun h0 => ?_⟩
    rw [h0, show (0 : EuclideanPoint 4) = 𝔢 0 from (map_zero _).symm,
      euclideanNorm_euclideanSpaceEquiv, norm_zero] at hn
    exact hρ.ne' hn.symm
  -- continuity of the data on the sphere
  have hcont : ∀ H : EuclideanPoint 4 → ℍ, ContDiffOn ℝ ∞ H W →
      Continuous fun u : unitSphere 4 =>
        quaternionOuterData k (fun j => quaternionDirac^[j] H) m ((0 : EuclideanPoint 4) + ρ • 𝔢 u) := by
    intro H hH
    simp only [quaternionOuterData]
    refine continuous_finsetSum _ fun j _ => Continuous.smul
      (f := fun u : unitSphere 4 =>
        (-((0 : EuclideanPoint 4) + ρ • 𝔢 u) 0) ^ (j - m) / ((j - m).factorial : ℝ))
      (g := fun u : unitSphere 4 => (quaternionDirac^[j] H) ((0 : EuclideanPoint 4) + ρ • 𝔢 u)) ?_ ?_
    · exact (((continuous_apply 0).comp (continuous_sphere_point ρ)).neg.pow _).div_const _
    · exact (contDiffOn_quaternionDirac_iterate (m := 0) j hW
        (hH.of_le (by exact_mod_cast le_top))).continuousOn.comp_continuous
          (continuous_sphere_point ρ) hsph
  have hfW : ContDiffOn ℝ ∞ f W := (hG.add hhW).congr fun y hy => hf hy.1
  have hsplit : ∀ u : unitSphere 4,
      quaternionOuterData k (fun j => quaternionDirac^[j] f) m ((0 : EuclideanPoint 4) + ρ • 𝔢 u) =
        quaternionOuterData k (fun j => quaternionDirac^[j] G) m ((0 : EuclideanPoint 4) + ρ • 𝔢 u) +
        quaternionOuterData k (fun j => quaternionDirac^[j] h) m ((0 : EuclideanPoint 4) + ρ • 𝔢 u) := by
    intro u
    simp only [quaternionOuterData, hDf _ (hsph u), smul_add, Finset.sum_add_distrib]
  -- the Taylor term `T_d`
  set T := quaternionTaylorTerm (fun u => quaternionKernel 1 (u - x)) 0 d
  have hTs : ContDiff ℝ ∞ T := contDiff_quaternionTaylorTerm _ 0 d
  have hTD : ∀ y, quaternionRightDirac T y = 0 := quaternionRightDirac_quaternionTaylorTerm_eq_zero
    isOpen_ne (analyticOnNhd_quaternionKernel_one_sub x) (quaternionRightDirac_quaternionKernel_one_sub x)
    (show (0 : EuclideanPoint 4) ∈ {u | u ≠ x} from fun h0 => hx h0.symm) d
  rw [quaternionSecondSeriesTerm_zero_eq_flux k f m d hx (hcont f hfW),
    quaternionBallFlux_congr_right _ (ψ' := fun y =>
      quaternionOuterData k (fun j => quaternionDirac^[j] G) m y +
        quaternionOuterData k (fun j => quaternionDirac^[j] h) m y) hsplit,
    quaternionBallFlux_add_right (hTs.continuous.comp (continuous_sphere_point ρ)) (hcont G hG)
      (hcont h hhW)]
  -- the data of `h` are left monogenic in the ball
  have hh0 : quaternionBallFlux 0 ρ T (quaternionOuterData k (fun j => quaternionDirac^[j] h) m) = 0 := by
    have hdat : quaternionOuterData k (fun j => quaternionDirac^[j] h) m = fun u =>
        ∑ j ∈ Finset.Ico m k, ((0 - u 0) ^ (j - m) / ((j - m).factorial : ℝ)) •
          (quaternionDirac^[j] h) u := by
      funext u; simp [quaternionOuterData]
    refine quaternionBallFlux_eq_zero_of_ball hρ hρr hTs hTD ?_ ?_
    · rw [hdat]
      exact ContDiffOn.sum fun j _ => ContDiffOn.smul
        (f := fun u : EuclideanPoint 4 => (0 - u 0) ^ (j - m) / ((j - m).factorial : ℝ))
        (g := quaternionDirac^[j] h)
        (by fun_prop : ContDiff ℝ 1 fun u : EuclideanPoint 4 =>
          (0 - u 0) ^ (j - m) / ((j - m).factorial : ℝ)).contDiffOn
        (by simpa using (contDiffOn_quaternionDirac_iterate (m := 1) j hB
          (hh.of_le (by exact_mod_cast le_top))))
    · rw [hdat]; exact quaternionDirac_outerData_eqOn_zero hB hh hhD 0 m
  rw [hh0, add_zero]
  -- the data of `G` collapse
  have hcol : ∀ u : unitSphere 4,
      quaternionOuterData k (fun j => quaternionDirac^[j] G) m ((0 : EuclideanPoint 4) + ρ • 𝔢 u) =
        (fun u => ∑ d ∈ Finset.range p, ∑ s : Fin d → Fin 3, quaternionOuterFunction s u * b d m s)
          ((0 : EuclideanPoint 4) + ρ • 𝔢 u) := fun u =>
    quaternionOuterData_quaternionPrincipalPart hm p b (hsph u).2
  have hQc : ∀ {d' : ℕ} (s : Fin d' → Fin 3), Continuous fun u : unitSphere 4 =>
      quaternionOuterFunction s ((0 : EuclideanPoint 4) + ρ • 𝔢 u) * b d' m s := fun s =>
    ((contDiffOn_quaternionOuterFunction_mul s (b _ m s)).continuousOn.comp_continuous
      (continuous_sphere_point ρ) fun u => (hsph u).2)
  rw [quaternionBallFlux_congr_right _ (ψ' := fun u => ∑ d ∈ Finset.range p,
      ∑ s : Fin d → Fin 3, quaternionOuterFunction s u * b d m s) hcol,
    quaternionBallFlux_sum_right _ (hTs.continuous.comp (continuous_sphere_point ρ))
      fun d' _ => continuous_finsetSum _ fun s _ => hQc s]
  refine Finset.sum_eq_zero fun d' hd' => ?_
  rw [quaternionBallFlux_sum_right _ (hTs.continuous.comp (continuous_sphere_point ρ))
    fun s _ => hQc s]
  refine Finset.sum_eq_zero fun s _ => ?_
  exact quaternionBallFlux_homogeneous_outerFunction (by have := Finset.mem_range.1 hd'; omega)
    hTs (quaternionHomogeneous_quaternionTaylorTerm _ 0 d) hTD s (b d' m s) hρ

/-- **The second series is translation invariant**: the terms about `a` of `f` are those about `0`
of `y ↦ f(y + a)`, at `x − a`. -/
theorem quaternionSecondSeriesTerm_comp_add (k : ℕ) (f : EuclideanPoint 4 → ℍ) (a : EuclideanPoint 4)
    (ρ : ℝ) (m d : ℕ) (x : EuclideanPoint 4) :
    quaternionSecondSeriesTerm k f a ρ m d x =
      quaternionSecondSeriesTerm k (fun y => f (y + a)) 0 ρ m d (x - a) := by
  have hT : ∀ j, (quaternionDirac^[j] fun y => f (a + y)) = fun y => (quaternionDirac^[j] f) (a + y) :=
    fun j => by simpa [sub_neg_eq_add, add_comm] using quaternionDirac_iterate_comp_sub (-a) f j
  simp only [hT, quaternionSecondSeriesTerm, quaternionBallFlux, sub_zero, zero_add,
    add_sub_cancel_left, Pi.add_apply, Pi.zero_apply, add_comm _ a]

/-- **A principal part makes a pole** [Bra76b, §5]: if `f = G(· − a) + h` on `B(a, r)`, `G` a
principal part of order `p > 0`, `h` left-`(k)`-monogenic in the ball and `a` a
non-left-`(k)`-monogenic point of `G(· − a)`, then `a` is a left-`(k)`-pole of order `p` of `f`. -/
theorem isQuaternionPole_of_eqOn {k p : ℕ} (hp : 0 < p) {b : (d : ℕ) → ℕ → (Fin d → Fin 3) → ℍ}
    {f h : EuclideanPoint 4 → ℍ} {a : EuclideanPoint 4} {r : ℝ} (hr : 0 < r)
    (hh : ContDiffOn ℝ ∞ h (euclideanBall a r))
    (hhD : EqOn (quaternionDirac^[k] h) 0 (euclideanBall a r))
    (hf : EqOn f (fun x => quaternionPrincipalPart k p b (x - a) + h x) (euclideanBall a r))
    (hG : IsQuaternionNonMonogenicPoint k (fun x => quaternionPrincipalPart k p b (x - a)) a) :
    IsQuaternionPole k f a p := by
  set Ga : EuclideanPoint 4 → ℍ := fun x => quaternionPrincipalPart k p b (x - a)
  set B := euclideanBall a r
  have hB : IsOpen B := isOpen_euclideanBall a r
  have haB : a ∈ B := show euclideanNorm (a - a) < r by
    rw [sub_self, show (0 : EuclideanPoint 4) = 𝔢 0 from (map_zero _).symm,
      euclideanNorm_euclideanSpaceEquiv, norm_zero]; exact hr
  refine ⟨hp, ?_, r, ⟨hr, fun ρ hρ hρr => ?_⟩, fun ρ hρ hρr m hm d hd x hx => ?_⟩
  · -- `a` is a non-monogenic point of `f`
    rintro ⟨V, hV, haV, hfV, hDfV⟩
    apply hG
    have hV' : IsOpen (V ∩ B) := hV.inter hB
    have hfs : ContDiffOn ℝ ∞ f V := contDiffOn_of_quaternionDirac_iterate_eqOn_zero hV hfV hDfV
    have heq : EqOn Ga (fun x => f x - h x) (V ∩ B) := fun x hx => by
      show Ga x = f x - h x
      rw [hf hx.2]; simp [Ga]
    refine ⟨V ∩ B, hV', ⟨haV, haB⟩, (((hfs.mono inter_subset_left).sub
      (hh.mono inter_subset_right)).congr heq).of_le (by exact_mod_cast le_top), fun x hx => ?_⟩
    rw [quaternionDirac_iterate_eqOn_of_eqOn hV' heq k hx,
      quaternionDirac_iterate_sub_eqOn hV' (hfs.mono inter_subset_left) (hh.mono inter_subset_right) k hx]
    simp only [hDfV hx.1, hhD hx.2, Pi.zero_apply, sub_zero]
  · -- `f` is left-`(k)`-monogenic in the annuli
    set W := B ∩ {y | y ≠ a}
    have hW : IsOpen W := hB.inter isOpen_ne
    have hGa : ContDiffOn ℝ ∞ Ga W :=
      (contDiffOn_quaternionPrincipalPart_sub k p b a).mono inter_subset_right
    have hAW : euclideanAnnulus a ρ r ⊆ W := fun y hy => ⟨hy.2, fun h0 => by
      have := hy.1
      rw [h0, sub_self, show (0 : EuclideanPoint 4) = 𝔢 0 from (map_zero _).symm,
        euclideanNorm_euclideanSpaceEquiv, norm_zero] at this
      linarith⟩
    have hfW : ContDiffOn ℝ ∞ f W :=
      (hGa.add (hh.mono inter_subset_left)).congr fun y hy => hf hy.1
    refine ⟨(hfW.of_le (by exact_mod_cast le_top)).mono hAW, fun y hy => ?_⟩
    have hG0 : (quaternionDirac^[k] Ga) y = 0 :=
      quaternionDirac_iterate_quaternionPrincipalPart_sub_eqOn_zero k p b a (hAW hy).2
    rw [quaternionDirac_iterate_eqOn_of_eqOn hW (hf.mono inter_subset_left) k (hAW hy),
      quaternionDirac_iterate_add_eqOn hW hGa (hh.mono inter_subset_left) k (hAW hy)]
    simp only [hG0, hhD (hAW hy).1, Pi.zero_apply, add_zero]
  · -- the second series breaks off
    rw [quaternionSecondSeriesTerm_comp_add]
    have hmem : ∀ y, y ∈ euclideanBall (0 : EuclideanPoint 4) r → y + a ∈ B := fun y hy => by
      change euclideanNorm (y + a - a) < r
      rw [add_sub_cancel_right]; simpa [euclideanBall] using hy
    have hT : (quaternionDirac^[k] fun y => h (y + a)) = fun y => (quaternionDirac^[k] h) (y + a) := by
      simpa [sub_neg_eq_add] using quaternionDirac_iterate_comp_sub (-a) h k
    refine quaternionSecondSeriesTerm_eq_zero_of_eqOn (b := b) (h := fun y => h (y + a)) hm hd hρ hρr
      (hh.comp (contDiff_id.add contDiff_const).contDiffOn fun y hy => hmem y hy)
      (fun y hy => by rw [hT]; exact hhD (hmem y hy)) (fun y hy => ?_) (sub_ne_zero.2 hx)
    simp only [hf (hmem y hy), add_sub_cancel_right]

end CliffordAnalysis
