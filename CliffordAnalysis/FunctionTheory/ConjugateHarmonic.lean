/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.CK.CKPrimitive
public import CliffordAnalysis.Harmonic.PolymonogenicRegularity

/-!
# Smooth conjugate harmonic functions

[BDS02, Theorem 1, p. 1559]: for `U` harmonic on an open `Ω ⊂ ℝ^{m+1}` normal with respect to the
`e₀`-direction, there is a harmonic `V` conjugate to `U`: `U + e₀V` is monogenic, that is
[BDS02, (7), p. 1558]

`∂₀ V + D U = 0`,   `D V + ∂₀ U = 0`.

In the CK model (`CK/ConjugatePotential.lean`, where the polynomial case is proved, explains the
reading of `e₀`) this is `exists_conjugateHarmonic_smooth`, `n + 1 ≥ 2`, on every open `Ω` containing
with each `(t, x)` the segment from `(0, x)` — the source's normal domains with `x₀* = 0` — for `U`
with harmonic coordinates; `V` is harmonic and `U + V` monogenic. Two conjugates differ by a `W`
with `∂₀ W = 0` and `D W = 0` (`smoothCKTimeDerivative_sub_eq_zero_of_conjugate`), the source's
remark on p. 1558.

The proof is not the source's. It splits `U = F₁ + F₂` with `(∂₀ + D) F₁ = 0` and `(∂₀ − D) F₂ = 0`
[BDS82, 28.2] (`exists_eq_add_smoothCKMonogenicOnNhd_smoothCKConjugateDirac_eq_zero`) and takes
`V = F₁ − F₂`: then `∂₀ V + D U = (∂₀ + D) F₁ − (∂₀ − D) F₂` and `D V + ∂₀ U = (∂₀ + D) F₁ + (∂₀ − D) F₂`.
The source's potential is constructed too, on its normal domains with any `x₀*` (every slice
`{t : (t, x) ∈ Ω}` connected and containing `x₀*`), given `h` with `Δₓh = ∂₀U(x₀*, ·)`:
`H = ∫_{x₀*}^{x₀} U − h` is smooth, `∂₀H = U` and `∂_vH = ∫ ∂_vU − ∂_vh` (`ckTimePotential_fderiv`,
through `contDiffOn_intervalIntegral_ckTime`), so `ΔₓH = −∫_{x₀*}^{x₀} ∂₀²U − ∂₀U(x₀*, ·) = −∂₀U` and
`H` is harmonic (`harmonicOnNhd_ckTimePotential`, [BDS02, Theorem 1 (i)]); `V = −DH` solves (7), and
smooth solutions of (7) are harmonic with `U + V` monogenic, `U + V` being monogenic and `U − V`
conjugate-monogenic (`harmonicOnNhd_of_conjugateSystem`, [BDS02, §2]), whence Theorem 1 (ii)–(iii)
(`ckTimePotential_conjugate`) and, for `U = u` real, Corollary 1 with `V` a vector
(`ckTimePotential_real`). `V + W(x)` is again conjugate for `W` monogenic in `x`
(`harmonicOnNhd_add_snd_of_conjugate`), and the examples of Definition 2 hold as corrected
(`isPreconnected_slice_Ioo_prod_and_convex`).

For `U = u` real, [BDS02, Corollary 1, p. 1560] gives a conjugate that is a vector at every point
(`exists_conjugateHarmonic_smooth_vector`), `V = P − u` for the monogenic primitive `P` of `(∂₀ − D) u` built with
`ψ = u(0, ·) + D φ`, `Δ φ = ∂₀ u(0, ·)` real (`smoothCKMonogenicOnNhd_integral_add`): the scalar part of `P` is
`∫₀ᵗ ∂₀ u + u(0, ·) = u`, and `(∂₀ − D) u`, `u` and `D φ` have no part of grade above `1`. This is the source's
potential `H = ∫ u − φ` in the form `V = −D H` takes on the primitive.
-/

@[expose] public section

noncomputable section

open Filter Topology Set InnerProductSpace

namespace CliffordAnalysis

open ClassicalAnalysis

variable {n : ℕ}

/-- `D` of the slices in coordinates. -/
theorem euclideanCliffordCoordinateEquiv_smoothCKSpatialDirac
    {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} {p : ℝ × EuclideanPoint n}
    (hF : DifferentiableAt ℝ (ckCoordinates F) p) :
    euclideanCliffordCoordinateEquiv n (smoothCKSpatialDirac F p) =
      ∑ j, cliffordCoordinateMulι j
        (fderiv ℝ (ckCoordinates F) p ((0 : ℝ), standardBasisVector j)) := by
  have h := euclideanCliffordCoordinateEquiv_smoothCKDirac hF
  rw [smoothCKDirac, map_add, euclideanCliffordCoordinateEquiv_smoothCKTimeDerivative hF] at h
  exact add_left_cancel h

/-- Coordinates of a difference. -/
theorem ckCoordinates_sub (F G : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n) :
    ckCoordinates (fun q => F q - G q) = ckCoordinates F - ckCoordinates G := by
  funext q; simp [ckCoordinates]

/-- Coordinates of a real multiple. -/
theorem ckCoordinates_smul (c : ℝ) (F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n) :
    ckCoordinates (fun q => c • F q) = c • ckCoordinates F := by
  funext q; simp [ckCoordinates]

/-- `∂₀` is additive at points of differentiability. -/
theorem smoothCKTimeDerivative_sub_apply {F G : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    {p : ℝ × EuclideanPoint n} (hF : DifferentiableAt ℝ (ckCoordinates F) p)
    (hG : DifferentiableAt ℝ (ckCoordinates G) p) :
    smoothCKTimeDerivative (fun q => F q - G q) p =
      smoothCKTimeDerivative F p - smoothCKTimeDerivative G p := by
  have hFG : DifferentiableAt ℝ (ckCoordinates (fun q => F q - G q)) p := by
    rw [ckCoordinates_sub]; exact hF.sub hG
  apply (euclideanCliffordCoordinateEquiv n).injective
  rw [map_sub, euclideanCliffordCoordinateEquiv_smoothCKTimeDerivative hFG,
    euclideanCliffordCoordinateEquiv_smoothCKTimeDerivative hF,
    euclideanCliffordCoordinateEquiv_smoothCKTimeDerivative hG, ckCoordinates_sub,
    fderiv_sub hF hG]
  rfl

/-- `D` of the slices is additive at points of differentiability. -/
theorem smoothCKSpatialDirac_sub_apply {F G : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    {p : ℝ × EuclideanPoint n} (hF : DifferentiableAt ℝ (ckCoordinates F) p)
    (hG : DifferentiableAt ℝ (ckCoordinates G) p) :
    smoothCKSpatialDirac (fun q => F q - G q) p =
      smoothCKSpatialDirac F p - smoothCKSpatialDirac G p := by
  have hFG : DifferentiableAt ℝ (ckCoordinates (fun q => F q - G q)) p := by
    rw [ckCoordinates_sub]; exact hF.sub hG
  apply (euclideanCliffordCoordinateEquiv n).injective
  rw [map_sub, euclideanCliffordCoordinateEquiv_smoothCKSpatialDirac hFG,
    euclideanCliffordCoordinateEquiv_smoothCKSpatialDirac hF,
    euclideanCliffordCoordinateEquiv_smoothCKSpatialDirac hG, ← Finset.sum_sub_distrib,
    ckCoordinates_sub, fderiv_sub hF hG]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [sub_apply, map_sub]

/-- Coordinates of a sum. -/
theorem ckCoordinates_add (F G : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n) :
    ckCoordinates (fun q => F q + G q) = ckCoordinates F + ckCoordinates G := by
  funext q; simp [ckCoordinates]

/-- `∂₀` of a sum, at points of differentiability. -/
theorem smoothCKTimeDerivative_add_apply {F G : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    {p : ℝ × EuclideanPoint n} (hF : DifferentiableAt ℝ (ckCoordinates F) p)
    (hG : DifferentiableAt ℝ (ckCoordinates G) p) :
    smoothCKTimeDerivative (fun q => F q + G q) p =
      smoothCKTimeDerivative F p + smoothCKTimeDerivative G p := by
  have hFG : DifferentiableAt ℝ (ckCoordinates (fun q => F q + G q)) p := by
    rw [ckCoordinates_add]; exact hF.add hG
  apply (euclideanCliffordCoordinateEquiv n).injective
  rw [map_add, euclideanCliffordCoordinateEquiv_smoothCKTimeDerivative hFG,
    euclideanCliffordCoordinateEquiv_smoothCKTimeDerivative hF,
    euclideanCliffordCoordinateEquiv_smoothCKTimeDerivative hG, ckCoordinates_add,
    fderiv_add hF hG]
  rfl

/-- `D` of the slices of a sum, at points of differentiability. -/
theorem smoothCKSpatialDirac_add_apply {F G : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    {p : ℝ × EuclideanPoint n} (hF : DifferentiableAt ℝ (ckCoordinates F) p)
    (hG : DifferentiableAt ℝ (ckCoordinates G) p) :
    smoothCKSpatialDirac (fun q => F q + G q) p =
      smoothCKSpatialDirac F p + smoothCKSpatialDirac G p := by
  have hFG : DifferentiableAt ℝ (ckCoordinates (fun q => F q + G q)) p := by
    rw [ckCoordinates_add]; exact hF.add hG
  apply (euclideanCliffordCoordinateEquiv n).injective
  rw [map_add, euclideanCliffordCoordinateEquiv_smoothCKSpatialDirac hFG,
    euclideanCliffordCoordinateEquiv_smoothCKSpatialDirac hF,
    euclideanCliffordCoordinateEquiv_smoothCKSpatialDirac hG, ← Finset.sum_add_distrib,
    ckCoordinates_add, fderiv_add hF hG]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [add_apply, map_add]

/-- **The differentiated conjugate-monogenicity identity**: if the coordinates `G` of `F` are smooth
and `(∂₀ − D) F = 0` on an open `Ω`, then at `p ∈ Ω`, for every direction `w`,
`D²G(p)(w, d₀) − ∑ⱼ Mⱼ D²G(p)(w, dⱼ) = 0`. -/
theorem fderiv_fderiv_ckCoordinates_conjugate_identity
    {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (ℝ × EuclideanPoint n)}
    (hΩ : IsOpen Ω) (hsm : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (ckCoordinates F) Ω)
    (hD : EqOn (smoothCKConjugateDirac F) 0 Ω) {p : ℝ × EuclideanPoint n} (hp : p ∈ Ω)
    (w : ℝ × EuclideanPoint n) :
    fderiv ℝ (fderiv ℝ (ckCoordinates F)) p w ((1 : ℝ), (0 : EuclideanPoint n)) -
      ∑ j, cliffordCoordinateMulι j
        (fderiv ℝ (fderiv ℝ (ckCoordinates F)) p w ((0 : ℝ), standardBasisVector j)) = 0 := by
  set G := ckCoordinates F
  set d₀ : ℝ × EuclideanPoint n := ((1 : ℝ), (0 : EuclideanPoint n))
  set d : Fin n → ℝ × EuclideanPoint n := fun j => ((0 : ℝ), standardBasisVector j)
  have hΦ : ∀ q ∈ Ω, fderiv ℝ G q d₀ - ∑ j, cliffordCoordinateMulι j (fderiv ℝ G q (d j)) = 0 :=
    fun q hq => by
      rw [← euclideanCliffordCoordinateEquiv_smoothCKConjugateDirac
        ((hsm.contDiffAt (hΩ.mem_nhds hq)).differentiableAt (by simp)), hD hq, Pi.zero_apply,
        map_zero]
  have hG : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G p := hsm.contDiffAt (hΩ.mem_nhds hp)
  have hS : HasFDerivAt (fderiv ℝ G) (fderiv ℝ (fderiv ℝ G) p) p :=
    ((hG.fderiv_right (m := 1) (by norm_cast)).differentiableAt (by simp)).hasFDerivAt
  have hap : ∀ v, HasFDerivAt (fun q => fderiv ℝ G q v)
      ((ContinuousLinearMap.apply ℝ (EuclideanCliffordCoordinates n) v).comp
        (fderiv ℝ (fderiv ℝ G) p)) p := fun v =>
    (ContinuousLinearMap.apply ℝ (EuclideanCliffordCoordinates n) v).hasFDerivAt.comp p hS
  have hsum := (hap d₀).sub (HasFDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) =>
    (cliffordCoordinateMulι j).hasFDerivAt.comp p (hap (d j)))
  have hzero : HasFDerivAt (fun q => fderiv ℝ G q d₀ -
      ∑ j, cliffordCoordinateMulι j (fderiv ℝ G q (d j))) (0 : _ →L[ℝ] _) p :=
    (hasFDerivAt_const (0 : EuclideanCliffordCoordinates n) p).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hΩ.mem_nhds hp) hΦ)
  have h := congrArg (fun L : (ℝ × EuclideanPoint n) →L[ℝ] EuclideanCliffordCoordinates n => L w)
    (hsum.unique hzero)
  simpa using h

/-- **Conjugate-monogenic functions of `(x₀, x)` are harmonic**: if `F` is smooth with
`(∂₀ − D) F = 0` on an open `Ω`, its coordinates are harmonic on the copy of `Ω`. -/
theorem harmonicOnNhd_ckCoordinates_comp_of_conjugate
    {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (ℝ × EuclideanPoint n)}
    (hΩ : IsOpen Ω) (hsm : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (ckCoordinates F) Ω)
    (hD : EqOn (smoothCKConjugateDirac F) 0 Ω) :
    HarmonicOnNhd (ckCoordinates F ∘ ckSpaceEquiv n) (ckSpaceEquiv n ⁻¹' Ω) := by
  have hΩ' : IsOpen (ckSpaceEquiv n ⁻¹' Ω) := hΩ.preimage (ckSpaceEquiv n).continuous
  intro y hy
  refine ⟨((hsm.contDiffAt (hΩ.mem_nhds hy)).comp y
    (ckSpaceEquiv n).contDiff.contDiffAt).of_le (by norm_cast), ?_⟩
  filter_upwards [hΩ'.mem_nhds hy] with z hz
  rw [laplacian_comp_ckSpaceEquiv, Pi.zero_apply]
  have hsymm := (hsm.contDiffAt (hΩ.mem_nhds hz)).isSymmSndFDerivAt (by simp)
  have hI := fderiv_fderiv_ckCoordinates_conjugate_identity hΩ hsm hD hz
  refine ck_laplacian_eq_zero_of_symm
    (B := fun k => -fderiv ℝ (fderiv ℝ (ckCoordinates F)) (ckSpaceEquiv n z)
      ((1 : ℝ), (0 : EuclideanPoint n)) ((0 : ℝ), standardBasisVector k))
    (C := fun k j => fderiv ℝ (fderiv ℝ (ckCoordinates F)) (ckSpaceEquiv n z)
      ((0 : ℝ), standardBasisVector k) ((0 : ℝ), standardBasisVector j))
    (fun j k => hsymm _ _) ?_ fun k => ?_
  · simp only [map_neg, Finset.sum_neg_distrib, ← sub_eq_add_neg]
    exact hI _
  · rw [hsymm, neg_add_eq_zero, ← sub_eq_zero]
    exact hI _

/-- A function with harmonic coordinates on the copy of an open `Ω` is `C²` at each point of `Ω`. -/
theorem contDiffAt_two_ckCoordinates_of_harmonicOnNhd
    {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (ℝ × EuclideanPoint n)}
    (hF : HarmonicOnNhd (ckCoordinates F ∘ ckSpaceEquiv n) (ckSpaceEquiv n ⁻¹' Ω))
    {p : ℝ × EuclideanPoint n} (hp : p ∈ Ω) : ContDiffAt ℝ 2 (ckCoordinates F) p := by
  have hy : (ckSpaceEquiv n).symm p ∈ ckSpaceEquiv n ⁻¹' Ω := by simpa using hp
  have h := (hF _ hy).1.comp p (ckSpaceEquiv n).symm.contDiff.contDiffAt
  rwa [show (ckCoordinates F ∘ ckSpaceEquiv n) ∘ (ckSpaceEquiv n).symm = ckCoordinates F from
    funext fun x => by simp] at h

/-- **Solutions of (7) are harmonic and conjugate** [BDS02, §2, p. 1558]: smooth `U`, `V` with
`∂₀V + DU = 0`, `DV + ∂₀U = 0` on an open `Ω` are harmonic there and `U + V` is monogenic, for
`U + V` is monogenic and `U − V` conjugate-monogenic. -/
theorem harmonicOnNhd_of_conjugateSystem {Ω : Set (ℝ × EuclideanPoint n)} (hΩ : IsOpen Ω)
    {U V : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hU : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (ckCoordinates U) Ω)
    (hV : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (ckCoordinates V) Ω)
    (h7 : ∀ p ∈ Ω, smoothCKTimeDerivative V p + smoothCKSpatialDirac U p = 0 ∧
      smoothCKSpatialDirac V p + smoothCKTimeDerivative U p = 0) :
    HarmonicOnNhd (ckCoordinates U ∘ ckSpaceEquiv n) (ckSpaceEquiv n ⁻¹' Ω) ∧
      HarmonicOnNhd (ckCoordinates V ∘ ckSpaceEquiv n) (ckSpaceEquiv n ⁻¹' Ω) ∧
      SmoothCKMonogenicOnNhd (fun p => U p + V p) Ω := by
  have hdU : ∀ p ∈ Ω, DifferentiableAt ℝ (ckCoordinates U) p := fun p hp =>
    (hU.contDiffAt (hΩ.mem_nhds hp)).differentiableAt (by simp)
  have hdV : ∀ p ∈ Ω, DifferentiableAt ℝ (ckCoordinates V) p := fun p hp =>
    (hV.contDiffAt (hΩ.mem_nhds hp)).differentiableAt (by simp)
  have hS : SmoothCKMonogenicOnNhd (fun p => U p + V p) Ω := by
    refine (smoothCKMonogenicOnNhd_iff_of_isOpen hΩ).2 ⟨by rw [ckCoordinates_add]; exact hU.add hV,
      fun p hp => ?_⟩
    obtain ⟨e₁, e₂⟩ := h7 p hp
    rw [Pi.zero_apply, smoothCKDirac, smoothCKTimeDerivative_add_apply (hdU p hp) (hdV p hp),
      smoothCKSpatialDirac_add_apply (hdU p hp) (hdV p hp)]
    calc _ = (smoothCKTimeDerivative V p + smoothCKSpatialDirac U p) +
          (smoothCKSpatialDirac V p + smoothCKTimeDerivative U p) := by abel
      _ = 0 := by rw [e₁, e₂, add_zero]
  have hT : HarmonicOnNhd (ckCoordinates (fun p => U p - V p) ∘ ckSpaceEquiv n)
      (ckSpaceEquiv n ⁻¹' Ω) := by
    refine harmonicOnNhd_ckCoordinates_comp_of_conjugate hΩ
      (by rw [ckCoordinates_sub]; exact hU.sub hV) fun p hp => ?_
    obtain ⟨e₁, e₂⟩ := h7 p hp
    rw [Pi.zero_apply, smoothCKConjugateDirac,
      smoothCKTimeDerivative_sub_apply (hdU p hp) (hdV p hp),
      smoothCKSpatialDirac_sub_apply (hdU p hp) (hdV p hp)]
    calc _ = (smoothCKSpatialDirac V p + smoothCKTimeDerivative U p) -
          (smoothCKTimeDerivative V p + smoothCKSpatialDirac U p) := by abel
      _ = 0 := by rw [e₁, e₂, sub_zero]
  have hSh := harmonicOnNhd_ckCoordinates_comp hΩ hS
  rw [ckCoordinates_add] at hSh
  rw [ckCoordinates_sub] at hT
  refine ⟨?_, ?_, hS⟩
  · have h := (hSh.add hT).const_smul (c := (1 / 2 : ℝ))
    convert h using 1
    funext y; simp only [Function.comp_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply]
    module
  · have h := (hSh.sub hT).const_smul (c := (1 / 2 : ℝ))
    convert h using 1
    funext y; simp only [Function.comp_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply]
    module

/-- **The conjugate is not unique** [BDS02, §2, p. 1558]: if `V` is conjugate harmonic to `U` on an
open `Ω`, so is `V(x₀, x) + W(x)` for every `W` monogenic (`C¹` with `D W = 0`) on the projection
`Ω̃`: `W` is smooth (`cliffordSmoothOn_of_smoothDirac_eqOn`), and `(x₀, x) ↦ W(x)` monogenic. -/
theorem harmonicOnNhd_add_snd_of_conjugate {Ω : Set (ℝ × EuclideanPoint n)} (hΩ : IsOpen Ω)
    {U V : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hV : HarmonicOnNhd (ckCoordinates V ∘ ckSpaceEquiv n) (ckSpaceEquiv n ⁻¹' Ω))
    (h7 : ∀ p ∈ Ω, smoothCKTimeDerivative V p + smoothCKSpatialDirac U p = 0 ∧
      smoothCKSpatialDirac V p + smoothCKTimeDerivative U p = 0)
    {W : EuclideanPoint n → EuclideanCliffordAlgebra n} (hW : CliffordContDiffOn 1 W (Prod.snd '' Ω))
    (hDW : ∀ x ∈ Prod.snd '' Ω, smoothDirac W x = 0) :
    HarmonicOnNhd (ckCoordinates (fun p => V p + W p.2) ∘ ckSpaceEquiv n) (ckSpaceEquiv n ⁻¹' Ω) ∧
      ∀ p ∈ Ω, smoothCKTimeDerivative (fun q => V q + W q.2) p + smoothCKSpatialDirac U p = 0 ∧
        smoothCKSpatialDirac (fun q => V q + W q.2) p + smoothCKTimeDerivative U p = 0 := by
  have hΩ₂ : IsOpen (Prod.snd '' Ω) := isOpenMap_snd Ω hΩ
  have hWs : CliffordSmoothOn W (Prod.snd '' Ω) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have h : cliffordCoordinates W = fun _ => cliffordCoordinates W 0 :=
        funext fun x => by rw [Subsingleton.elim x 0]
      rw [cliffordSmoothOn_iff, h]
      exact contDiffOn_const
    · exact cliffordSmoothOn_of_smoothDirac_eqOn hn hΩ₂ hW (cliffordSmoothOn_const 0 _)
        fun x hx => hDW x hx
  have hck : ckCoordinates (fun q : ℝ × EuclideanPoint n => W q.2) =
      cliffordCoordinates W ∘ Prod.snd := rfl
  have hWck : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (ckCoordinates fun q : ℝ × EuclideanPoint n => W q.2) Ω := by
    rw [hck]; exact hWs.comp contDiffOn_snd fun p hp => mem_image_of_mem _ hp
  have hT : ∀ p : ℝ × EuclideanPoint n, smoothCKTimeDerivative (fun q => W q.2) p = 0 := fun p => by
    show (euclideanCliffordCoordinateEquiv n).symm
      (fun s => deriv (fun _ : ℝ => euclideanCliffordCoordinateEquiv n (W p.2) s) p.1) = 0
    simp only [deriv_const]
    exact map_zero _
  have hWm : SmoothCKMonogenicOnNhd (fun q : ℝ × EuclideanPoint n => W q.2) Ω :=
    (smoothCKMonogenicOnNhd_iff_of_isOpen hΩ).2 ⟨hWck, fun p hp => by
      rw [Pi.zero_apply, smoothCKDirac, hT, zero_add]
      exact hDW p.2 (mem_image_of_mem _ hp)⟩
  have hdV : ∀ p ∈ Ω, DifferentiableAt ℝ (ckCoordinates V) p := fun p hp =>
    (contDiffAt_two_ckCoordinates_of_harmonicOnNhd hV hp).differentiableAt (by simp)
  have hdW : ∀ p ∈ Ω, DifferentiableAt ℝ (ckCoordinates fun q : ℝ × EuclideanPoint n => W q.2) p :=
    fun p hp => (hWck.contDiffAt (hΩ.mem_nhds hp)).differentiableAt (by simp)
  refine ⟨?_, fun p hp => ?_⟩
  · rw [ckCoordinates_add]
    exact hV.add (harmonicOnNhd_ckCoordinates_comp hΩ hWm)
  · obtain ⟨e₁, e₂⟩ := h7 p hp
    rw [smoothCKTimeDerivative_add_apply (hdV p hp) (hdW p hp),
      smoothCKSpatialDirac_add_apply (hdV p hp) (hdW p hp), hT, add_zero]
    refine ⟨e₁, ?_⟩
    rw [show smoothCKSpatialDirac (fun q : ℝ × EuclideanPoint n => W q.2) p = smoothDirac W p.2
      from rfl, hDW p.2 (mem_image_of_mem _ hp), add_zero, e₂]

/-- **Smooth conjugate harmonic functions** [BDS02, Theorem 1, p. 1559], in the CK model,
`n + 1 ≥ 2`: for `U` with harmonic coordinates on an open `Ω ⊆ ℝ × ℝ^{n+1}` containing with each
`(t, x)` the segment from `(0, x)` — the source's normal domains with `x₀* = 0` — there is `V`, harmonic
on `Ω`, with the system [BDS02, (7), p. 1558]
`∂₀ V + D U = 0`, `D V + ∂₀ U = 0`, and `U + V` monogenic. With `U = F₁ + F₂`, `F₁` monogenic and `F₂`
conjugate-monogenic (`exists_eq_add_smoothCKMonogenicOnNhd_smoothCKConjugateDirac_eq_zero`),
`V = F₁ − F₂`. -/
theorem exists_conjugateHarmonic_smooth (hn : 2 ≤ n + 1) {Ω : Set (ℝ × EuclideanPoint (n + 1))}
    (hΩ : IsOpen Ω) (hseg : ∀ p ∈ Ω, ∀ s ∈ uIcc (0 : ℝ) p.1, (s, p.2) ∈ Ω)
    {U : ℝ × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hU : HarmonicOnNhd (ckCoordinates U ∘ ckSpaceEquiv (n + 1)) (ckSpaceEquiv (n + 1) ⁻¹' Ω)) :
    ∃ V : ℝ × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      HarmonicOnNhd (ckCoordinates V ∘ ckSpaceEquiv (n + 1)) (ckSpaceEquiv (n + 1) ⁻¹' Ω) ∧
      SmoothCKMonogenicOnNhd (fun p => U p + V p) Ω ∧
      ∀ p ∈ Ω, smoothCKTimeDerivative V p + smoothCKSpatialDirac U p = 0 ∧
        smoothCKSpatialDirac V p + smoothCKTimeDerivative U p = 0 := by
  obtain ⟨F₁, F₂, hF₁, hF₂, hUF⟩ :=
    exists_eq_add_smoothCKMonogenicOnNhd_smoothCKConjugateDirac_eq_zero hn hΩ hseg hU
  have hUfun : U = fun p => F₁ p + F₂ p := funext hUF
  have hF₂fun : F₂ = fun p => U p - F₁ p := funext fun p => by rw [hUF p, add_sub_cancel_left]
  obtain ⟨hs₁, hD₁⟩ := (smoothCKMonogenicOnNhd_iff_of_isOpen hΩ).1 hF₁
  have hdU : ∀ p ∈ Ω, DifferentiableAt ℝ (ckCoordinates U) p := fun p hp => by
    have hy : (ckSpaceEquiv (n + 1)).symm p ∈ ckSpaceEquiv (n + 1) ⁻¹' Ω := by simpa using hp
    have h := (contDiffAt_of_harmonicAt_pi (by omega) (hU _ hy)).comp p
      (ckSpaceEquiv (n + 1)).symm.contDiff.contDiffAt
    rw [show (ckCoordinates U ∘ ckSpaceEquiv (n + 1)) ∘ (ckSpaceEquiv (n + 1)).symm =
      ckCoordinates U from funext fun x => by simp] at h
    exact h.differentiableAt (by simp)
  have hd₁ : ∀ p ∈ Ω, DifferentiableAt ℝ (ckCoordinates F₁) p := fun p hp =>
    (hs₁.contDiffAt (hΩ.mem_nhds hp)).differentiableAt (by simp)
  have hd₂ : ∀ p ∈ Ω, DifferentiableAt ℝ (ckCoordinates F₂) p := fun p hp => by
    rw [hF₂fun, ckCoordinates_sub]; exact (hdU p hp).sub (hd₁ p hp)
  refine ⟨fun p => F₁ p - F₂ p, ?_, ?_, fun p hp => ?_⟩
  · -- `V = 2 F₁ − U`
    have hV : ckCoordinates (fun p => F₁ p - F₂ p) ∘ ckSpaceEquiv (n + 1) =
        (2 : ℝ) • (ckCoordinates F₁ ∘ ckSpaceEquiv (n + 1)) - ckCoordinates U ∘ ckSpaceEquiv (n + 1) := by
      funext y
      simp only [Function.comp_apply, ckCoordinates, Pi.sub_apply, Pi.smul_apply, hF₂fun, map_sub]
      rw [two_smul]; abel
    rw [hV]
    exact ((harmonicOnNhd_ckCoordinates_comp hΩ hF₁).const_smul).sub hU
  · have h2 : (fun p => U p + (F₁ p - F₂ p)) = fun p => (2 : ℝ) • F₁ p := by
      funext p; rw [hUF p, two_smul]; abel
    rw [h2]
    exact hF₁.const_smul hΩ 2
  · have e₁ : smoothCKTimeDerivative F₁ p + smoothCKSpatialDirac F₁ p = 0 := hD₁ hp
    have e₂ : smoothCKTimeDerivative F₂ p - smoothCKSpatialDirac F₂ p = 0 := hF₂ p hp
    have hT : smoothCKTimeDerivative F₂ p = smoothCKTimeDerivative U p - smoothCKTimeDerivative F₁ p := by
      rw [hF₂fun]; exact smoothCKTimeDerivative_sub_apply (hdU p hp) (hd₁ p hp)
    have hS : smoothCKSpatialDirac F₂ p = smoothCKSpatialDirac U p - smoothCKSpatialDirac F₁ p := by
      rw [hF₂fun]; exact smoothCKSpatialDirac_sub_apply (hdU p hp) (hd₁ p hp)
    rw [smoothCKTimeDerivative_sub_apply (hd₁ p hp) (hd₂ p hp),
      smoothCKSpatialDirac_sub_apply (hd₁ p hp) (hd₂ p hp)]
    constructor
    · calc smoothCKTimeDerivative F₁ p - smoothCKTimeDerivative F₂ p + smoothCKSpatialDirac U p
          = (smoothCKTimeDerivative F₁ p + smoothCKSpatialDirac F₁ p) -
              (smoothCKTimeDerivative F₂ p - smoothCKSpatialDirac F₂ p) := by rw [hS]; abel
        _ = 0 := by rw [e₁, e₂, sub_zero]
    · calc smoothCKSpatialDirac F₁ p - smoothCKSpatialDirac F₂ p + smoothCKTimeDerivative U p
          = (smoothCKTimeDerivative F₁ p + smoothCKSpatialDirac F₁ p) +
              (smoothCKTimeDerivative F₂ p - smoothCKSpatialDirac F₂ p) := by rw [hT]; abel
        _ = 0 := by rw [e₁, e₂, add_zero]

/-- **The conjugate is unique up to a function monogenic in `x` and constant in `x₀`**
[BDS02, p. 1558]: two solutions `V`, `V'` of [BDS02, (7)] for the same `U` differ by `W = V − V'` with
`∂₀ W = 0` and `D W = 0`. -/
theorem smoothCKTimeDerivative_sub_eq_zero_of_conjugate
    {U V V' : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} {p : ℝ × EuclideanPoint n}
    (hV : DifferentiableAt ℝ (ckCoordinates V) p) (hV' : DifferentiableAt ℝ (ckCoordinates V') p)
    (h₁ : smoothCKTimeDerivative V p + smoothCKSpatialDirac U p = 0)
    (h₁' : smoothCKTimeDerivative V' p + smoothCKSpatialDirac U p = 0)
    (h₂ : smoothCKSpatialDirac V p + smoothCKTimeDerivative U p = 0)
    (h₂' : smoothCKSpatialDirac V' p + smoothCKTimeDerivative U p = 0) :
    smoothCKTimeDerivative (fun q => V q - V' q) p = 0 ∧
      smoothCKSpatialDirac (fun q => V q - V' q) p = 0 := by
  rw [smoothCKTimeDerivative_sub_apply hV hV', smoothCKSpatialDirac_sub_apply hV hV']
  constructor
  · rw [eq_neg_of_add_eq_zero_left h₁, eq_neg_of_add_eq_zero_left h₁', sub_self]
  · rw [eq_neg_of_add_eq_zero_left h₂, eq_neg_of_add_eq_zero_left h₂', sub_self]

/-! ## The vector-valued conjugate of a real harmonic function [BDS02, Corollary 1] -/

/-- **The printed example "open convex regions" fails** [BDS02, after Definition 2, p. 1558]: a region
normal w.r.t. the `e₀`-direction has one `x₀*` with `(x₀*, x) ∈ Ω` for every `x` in the projection
`Ω̃`; the convex strip `|x₀ − x₁| < 1` in `ℝ²` has none, `(t₀ + 2, t₀ + 2)` lying in it and
`(t₀, t₀ + 2)` not. -/
theorem exists_convex_not_normal_printed :
    ∃ Ω : Set (ℝ × EuclideanPoint 1), IsOpen Ω ∧ Convex ℝ Ω ∧ Ω.Nonempty ∧
      ¬ ∃ t₀ : ℝ, ∀ x ∈ Prod.snd '' Ω, {t | (t, x) ∈ Ω}.Nonempty ∧
        IsConnected {t | (t, x) ∈ Ω} ∧ (t₀, x) ∈ Ω := by
  let f : (ℝ × EuclideanPoint 1) →ₗ[ℝ] ℝ := LinearMap.fst ℝ _ _ -
    (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).comp (LinearMap.snd ℝ _ _)
  refine ⟨f ⁻¹' Metric.ball 0 1, Metric.isOpen_ball.preimage f.continuous_of_finiteDimensional,
    (convex_ball 0 1).linear_preimage f, ⟨0, by simp⟩, ?_⟩
  rintro ⟨t₀, ht⟩
  have := (ht (fun _ => t₀ + 2) ⟨(t₀ + 2, fun _ => t₀ + 2), by simp [f], rfl⟩).2.2
  simp [f] at this

/-- **The examples of normal regions** [BDS02, Definition 2, p. 1558], corrected: `]a, b[ × Ω̃` is
normal w.r.t. the `e₀`-direction with every `x₀*` in `]a, b[`, and an open convex `Ω` is normal with
`x₀*` when it contains `(x₀*, x)` for every `x` in `Ω̃`: its slices are convex. The printed form,
every open convex region, fails (`exists_convex_not_normal_printed`). -/
theorem isPreconnected_slice_Ioo_prod_and_convex {m : ℕ} :
    (∀ {a b x₀s : ℝ} {Ω' : Set (EuclideanPoint m)}, x₀s ∈ Ioo a b →
      ∀ x ∈ Prod.snd '' (Ioo a b ×ˢ Ω'),
        IsPreconnected {t : ℝ | (t, x) ∈ Ioo a b ×ˢ Ω'} ∧ (x₀s, x) ∈ Ioo a b ×ˢ Ω') ∧
    ∀ {Ω : Set (ℝ × EuclideanPoint m)} {x₀s : ℝ}, Convex ℝ Ω →
      (∀ x ∈ Prod.snd '' Ω, (x₀s, x) ∈ Ω) →
      ∀ x ∈ Prod.snd '' Ω, IsPreconnected {t : ℝ | (t, x) ∈ Ω} ∧ (x₀s, x) ∈ Ω := by
  refine ⟨fun {a b x₀s Ω'} hx x ⟨q, hq, hqx⟩ => ?_, fun {Ω x₀s} hc h0 x hx => ⟨?_, h0 x hx⟩⟩
  · subst hqx
    have hslice : {t : ℝ | (t, q.2) ∈ Ioo a b ×ˢ Ω'} = Ioo a b := by
      ext t; simp [mem_prod, hq.2]
    rw [hslice]
    exact ⟨isPreconnected_Ioo, hx, hq.2⟩
  · refine Convex.isPreconnected fun t₁ h₁ t₂ h₂ a b ha hb hab => ?_
    have h := hc h₁ h₂ ha hb hab
    simp only [Prod.smul_mk, Prod.mk_add_mk, ← add_smul, hab, one_smul] at h
    exact h

section Vector

open scoped ContDiff

/-- The coordinates of `1`: `e_∅`. -/
theorem euclideanCliffordCoordinateEquiv_one (n : ℕ) :
    euclideanCliffordCoordinateEquiv n 1 = Pi.single ∅ 1 := by
  classical
  rw [← euclideanCliffordBasis_empty]
  funext s
  rw [show euclideanCliffordCoordinateEquiv n (euclideanCliffordBasis n ∅) s =
      (euclideanCliffordBasis n).repr (euclideanCliffordBasis n ∅) s from rfl, Module.Basis.repr_self,
    Finsupp.single_apply, Pi.single_apply]
  simp [eq_comm]

/-- The coordinates of `eᵢ`: `e_{{i}}`. -/
theorem euclideanCliffordCoordinateEquiv_ι_standardBasisVector {n : ℕ} (i : Fin n) :
    euclideanCliffordCoordinateEquiv n (CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i)) =
      Pi.single {i} 1 := by
  classical
  rw [← euclideanCliffordBasis_singleton]
  funext s
  rw [show euclideanCliffordCoordinateEquiv n (euclideanCliffordBasis n {i}) s =
      (euclideanCliffordBasis n).repr (euclideanCliffordBasis n {i}) s from rfl, Module.Basis.repr_self,
    Finsupp.single_apply, Pi.single_apply]
  simp [eq_comm]

/-- `∂ᵢ (c 1) = (∂ᵢ c) 1` for a real function `c`. -/
theorem smoothPartial_smul_one {n : ℕ} (c : EuclideanPoint n → ℝ) (i : Fin n) (x : EuclideanPoint n) :
    smoothPartial i (fun y => c y • (1 : EuclideanCliffordAlgebra n)) x =
      deriv (fun t => c (Function.update x i t)) (x i) • (1 : EuclideanCliffordAlgebra n) := by
  classical
  apply (euclideanCliffordCoordinateEquiv n).injective
  rw [smoothPartial, LinearEquiv.apply_symm_apply, map_smul, euclideanCliffordCoordinateEquiv_one]
  funext s
  simp only [map_smul, euclideanCliffordCoordinateEquiv_one, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
  split_ifs <;> simp

/-- **`D` of a real function is a vector**: its coordinates off the singletons vanish. -/
theorem euclideanCliffordCoordinateEquiv_smoothDirac_smul_one {n : ℕ} (c : EuclideanPoint n → ℝ)
    (x : EuclideanPoint n) {s : Finset (Fin n)} (hs : s.card ≠ 1) :
    euclideanCliffordCoordinateEquiv n (smoothDirac (fun y => c y • (1 : EuclideanCliffordAlgebra n)) x) s = 0 := by
  classical
  simp only [smoothDirac, smoothPartial_smul_one, smul_eq_mul, mul_smul_comm, mul_one, map_sum, map_smul,
    euclideanCliffordCoordinateEquiv_ι_standardBasisVector, Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [ite_eq_right (fun h => hs (by rw [h, Finset.card_singleton])), mul_zero]

/-- The coordinates of `∂₀ (u 1)` for a real `u`: `∂₀u` at `∅`, `0` elsewhere. -/
theorem euclideanCliffordCoordinateEquiv_smoothCKTimeDerivative_smul_one {n : ℕ} (u : ℝ × EuclideanPoint n → ℝ)
    (p : ℝ × EuclideanPoint n) (s : Finset (Fin n)) :
    euclideanCliffordCoordinateEquiv n (smoothCKTimeDerivative (fun q => u q • (1 : EuclideanCliffordAlgebra n)) p) s =
      if s = ∅ then deriv (fun t => u (t, p.2)) p.1 else 0 := by
  classical
  rw [smoothCKTimeDerivative, LinearEquiv.apply_symm_apply]
  simp only [map_smul, euclideanCliffordCoordinateEquiv_one, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
  split_ifs <;> simp

/-- **The scalar part commutes with the Laplacian** at a point where the coordinates are `C²`. -/
theorem smoothLaplacian_cliffordScalarCoord_smul_one {n : ℕ} {f : EuclideanPoint n → EuclideanCliffordAlgebra n}
    {x : EuclideanPoint n}
    (hf : ContDiffAt ℝ 2 (cliffordCoordinatesL2 f) ((euclideanSpaceEquiv n).symm x)) :
    smoothLaplacian (fun y => cliffordScalarCoord n (f y) • (1 : EuclideanCliffordAlgebra n)) x =
      cliffordScalarCoord n (smoothLaplacian f x) • (1 : EuclideanCliffordAlgebra n) := by
  classical
  obtain ⟨L, hL⟩ : ∃ L : EuclideanCliffordCoordinates n →L[ℝ] EuclideanCliffordCoordinates n,
      L = (ContinuousLinearMap.proj (∅ : Finset (Fin n))).smulRight (Pi.single ∅ 1 : EuclideanCliffordCoordinates n) :=
    ⟨_, rfl⟩
  have hsc : ∀ a : EuclideanCliffordAlgebra n, cliffordScalarCoord n a = euclideanCliffordCoordinateEquiv n a ∅ :=
    fun a => rfl
  have hcomp : cliffordCoordinatesL2 (fun y => cliffordScalarCoord n (f y) • (1 : EuclideanCliffordAlgebra n)) =
      L ∘ cliffordCoordinatesL2 f := by
    funext y
    simp [cliffordCoordinatesL2, cliffordCoordinates_apply, hL, hsc, euclideanCliffordCoordinateEquiv_one]
  apply (euclideanCliffordCoordinateEquiv n).injective
  rw [smoothLaplacian, LinearEquiv.apply_symm_apply, hcomp, hf.laplacian_CLM_comp_left, map_smul,
    euclideanCliffordCoordinateEquiv_one, hL, hsc, smoothLaplacian, LinearEquiv.apply_symm_apply]
  rfl

/-- **The vector-valued conjugate of a real harmonic function** [BDS02, Corollary 1, p. 1560], `n + 1 ≥ 2`: for `u`
real and harmonic on an open `Ω` containing with each `(t, x)` the segment from `(0, x)`, there is `V`, a vector at
every point of `Ω`, solving [BDS02, (7)] with `U = u`, and `u + V` is monogenic. As the source, `V = P − u` for the
monogenic primitive `P = ∫₀ᵗ (∂₀ − D) u + ψ` of `(∂₀ − D) u` with `ψ = u(0, ·) + D φ`, `Δ φ = ∂₀ u(0, ·)` real: the
scalar part of `P` is `u`, and no part of higher grade occurs. -/
theorem exists_conjugateHarmonic_smooth_vector (hn : 2 ≤ n + 1) {Ω : Set (ℝ × EuclideanPoint (n + 1))}
    (hΩ : IsOpen Ω) (hseg : ∀ p ∈ Ω, ∀ s ∈ uIcc (0 : ℝ) p.1, (s, p.2) ∈ Ω)
    {u : ℝ × EuclideanPoint (n + 1) → ℝ}
    (hu : HarmonicOnNhd (ckCoordinates (fun p => u p • (1 : EuclideanCliffordAlgebra (n + 1))) ∘
      ckSpaceEquiv (n + 1)) (ckSpaceEquiv (n + 1) ⁻¹' Ω)) :
    ∃ V : ℝ × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      (∀ p ∈ Ω, ∀ s : Finset (Fin (n + 1)), s.card ≠ 1 → euclideanCliffordCoordinateEquiv (n + 1) (V p) s = 0) ∧
      SmoothCKMonogenicOnNhd (fun p => u p • (1 : EuclideanCliffordAlgebra (n + 1)) + V p) Ω ∧
      ∀ p ∈ Ω, smoothCKTimeDerivative V p +
          smoothCKSpatialDirac (fun q => u q • (1 : EuclideanCliffordAlgebra (n + 1))) p = 0 ∧
        smoothCKSpatialDirac V p +
          smoothCKTimeDerivative (fun q => u q • (1 : EuclideanCliffordAlgebra (n + 1))) p = 0 := by
  classical
  obtain ⟨U, hUdef⟩ : ∃ U : ℝ × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      U = fun q => u q • (1 : EuclideanCliffordAlgebra (n + 1)) := ⟨_, rfl⟩
  rw [← hUdef] at hu ⊢
  set 𝔈' := euclideanCliffordCoordinateEquiv (n + 1)
  -- smoothness of `U`
  have hsmU : ∀ p ∈ Ω, ContDiffAt ℝ ∞ (ckCoordinates U) p := fun p hp => by
    have hy : (ckSpaceEquiv (n + 1)).symm p ∈ ckSpaceEquiv (n + 1) ⁻¹' Ω := by simpa using hp
    have h := (contDiffAt_of_harmonicAt_pi (by omega) (hu _ hy)).comp p
      (ckSpaceEquiv (n + 1)).symm.contDiff.contDiffAt
    rwa [show (ckCoordinates U ∘ ckSpaceEquiv (n + 1)) ∘ (ckSpaceEquiv (n + 1)).symm = ckCoordinates U from
      funext fun x => by simp] at h
  have hdU : ∀ p ∈ Ω, DifferentiableAt ℝ (ckCoordinates U) p := fun p hp =>
    (hsmU p hp).differentiableAt (by simp)
  have hUs : ContDiffOn ℝ ∞ (ckCoordinates U) Ω := fun p hp => (hsmU p hp).contDiffWithinAt
  have hU0 : ∀ q, 𝔈' (U q) ∅ = u q := fun q => by
    simp [hUdef, 𝔈', euclideanCliffordCoordinateEquiv_one]
  have hUs' : ∀ q (s : Finset (Fin (n + 1))), s ≠ ∅ → 𝔈' (U q) s = 0 := fun q s hs => by
    simp [hUdef, 𝔈', euclideanCliffordCoordinateEquiv_one, hs]
  -- `G = (∂₀ − D) U`, monogenic
  obtain ⟨G, hGdef⟩ : ∃ G, G = smoothCKConjugateDirac U := ⟨_, rfl⟩
  have hG : SmoothCKMonogenicOnNhd G Ω := hGdef ▸ smoothCKMonogenicOnNhd_smoothCKConjugateDirac (by omega) hΩ hu
  -- the slice
  obtain ⟨Ω₀, hΩ₀def⟩ : ∃ Ω₀ : Set (EuclideanPoint (n + 1)), Ω₀ = (fun x => ((0 : ℝ), x)) ⁻¹' Ω := ⟨_, rfl⟩
  have hΩ₀ : IsOpen Ω₀ := hΩ₀def ▸ hΩ.preimage (continuous_const.prodMk continuous_id)
  have hsl : ContDiffOn ℝ ∞ (fun x : EuclideanPoint (n + 1) => ((0 : ℝ), x)) Ω₀ :=
    (contDiffOn_const.prodMk contDiffOn_id)
  have hslm : MapsTo (fun x : EuclideanPoint (n + 1) => ((0 : ℝ), x)) Ω₀ Ω := fun x hx => by
    rw [hΩ₀def] at hx; exact hx
  -- `h = ∂₀ U(0, ·)`, scalar and smooth
  obtain ⟨h, hhdef⟩ : ∃ h : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      h = fun x => smoothCKTimeDerivative U ((0 : ℝ), x) := ⟨_, rfl⟩
  have hhs : CliffordSmoothOn h Ω₀ := by
    rw [cliffordSmoothOn_iff]
    have hfd : ContDiffOn ℝ ∞ (fun q => fderiv ℝ (ckCoordinates U) q ((1 : ℝ), (0 : EuclideanPoint (n + 1)))) Ω :=
      (ContinuousLinearMap.apply ℝ _ ((1 : ℝ), (0 : EuclideanPoint (n + 1)))).contDiff.comp_contDiffOn
        (hUs.fderiv_of_isOpen hΩ (by simp))
    refine (hfd.comp hsl hslm).congr fun x hx => ?_
    simp only [cliffordCoordinates_apply, hhdef, Function.comp_apply]
    exact euclideanCliffordCoordinateEquiv_smoothCKTimeDerivative (hdU _ (hslm hx))
  have hhscal : ∀ x, cliffordScalarCoord (n + 1) (h x) • (1 : EuclideanCliffordAlgebra (n + 1)) = h x := fun x => by
    apply 𝔈'.injective
    funext s
    have h1 := euclideanCliffordCoordinateEquiv_smoothCKTimeDerivative_smul_one u ((0 : ℝ), x) s
    have h0 := euclideanCliffordCoordinateEquiv_smoothCKTimeDerivative_smul_one u ((0 : ℝ), x) ∅
    rw [← hUdef] at h1 h0
    simp only [map_smul, euclideanCliffordCoordinateEquiv_one, Pi.smul_apply, Pi.single_apply, smul_eq_mul,
      hhdef, 𝔈']
    rw [show cliffordScalarCoord (n + 1) (smoothCKTimeDerivative U ((0 : ℝ), x)) =
      euclideanCliffordCoordinateEquiv (n + 1) (smoothCKTimeDerivative U ((0 : ℝ), x)) ∅ from rfl, h0, h1]
    split_ifs <;> simp_all
  -- `φ` real with `Δ φ = h`
  obtain ⟨φt, hφts, hφtΔ⟩ := exists_smoothLaplacian_eqOn_of_cliffordSmoothOn hn hΩ₀ hhs
  obtain ⟨φ, hφdef⟩ : ∃ φ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      φ = fun x => cliffordScalarCoord (n + 1) (φt x) • (1 : EuclideanCliffordAlgebra (n + 1)) := ⟨_, rfl⟩
  have hφs : CliffordSmoothOn φ Ω₀ := by
    rw [cliffordSmoothOn_iff]
    have : cliffordCoordinates φ = fun x => (cliffordCoordinates φt x ∅) • 𝔈' 1 := by
      funext x; simp [hφdef, cliffordCoordinates_apply, 𝔈']; rfl
    rw [this]
    exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Finset (Fin (n + 1)) => ℝ) ∅).contDiff.comp_contDiffOn
      hφts).smul contDiffOn_const
  have hφΔ : EqOn (smoothLaplacian φ) h Ω₀ := fun x hx => by
    have hc : ContDiffAt ℝ 2 (cliffordCoordinatesL2 φt) ((euclideanSpaceEquiv (n + 1)).symm x) := by
      have h0 : ContDiffAt ℝ ∞ (cliffordCoordinates φt) x := hφts.contDiffAt (hΩ₀.mem_nhds hx)
      have h1 : ContDiffAt ℝ 2 (cliffordCoordinates φt) (euclideanSpaceEquiv (n + 1)
          ((euclideanSpaceEquiv (n + 1)).symm x)) := by
        rw [ContinuousLinearEquiv.apply_symm_apply]; exact h0.of_le (by simp)
      exact h1.comp ((euclideanSpaceEquiv (n + 1)).symm x) (euclideanSpaceEquiv (n + 1)).contDiff.contDiffAt
    rw [hφdef, smoothLaplacian_cliffordScalarCoord_smul_one hc, hφtΔ hx, hhscal]
  -- `ψ = U(0, ·) + D φ`
  obtain ⟨ψ, hψdef⟩ : ∃ ψ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      ψ = fun x => U ((0 : ℝ), x) + smoothDirac φ x := ⟨_, rfl⟩
  have hU0s : CliffordSmoothOn (fun x => U ((0 : ℝ), x)) Ω₀ := by
    rw [cliffordSmoothOn_iff]
    exact hUs.comp hsl hslm
  have hDφs : CliffordSmoothOn (smoothDirac φ) Ω₀ := hφs.smoothDirac hΩ₀
  have hψs : CliffordSmoothOn ψ ((fun x => ((0 : ℝ), x)) ⁻¹' Ω) := by
    rw [← hΩ₀def, hψdef]
    exact hU0s.add hDφs
  have hψD : ∀ x ∈ (fun x => ((0 : ℝ), x)) ⁻¹' Ω, smoothDirac ψ x = -G ((0 : ℝ), x) := by
    intro x hx
    rw [← hΩ₀def] at hx
    have hd1 : DifferentiableAt ℝ (cliffordCoordinates fun y => U ((0 : ℝ), y)) x :=
      (hU0s.contDiffAt (hΩ₀.mem_nhds hx)).differentiableAt (by simp)
    have hd2 : DifferentiableAt ℝ (cliffordCoordinates (smoothDirac φ)) x :=
      (hDφs.contDiffAt (hΩ₀.mem_nhds hx)).differentiableAt (by simp)
    rw [hψdef, smoothDirac_add_apply hd1 hd2, hφs.smoothDirac_smoothDirac_eqOn hΩ₀ hx, Pi.neg_apply, hφΔ hx,
      hGdef, smoothCKConjugateDirac, hhdef]
    simp only [smoothCKSpatialDirac]
    abel
  -- the primitive
  obtain ⟨hPm, hPt⟩ := smoothCKMonogenicOnNhd_integral_add hΩ hseg hG hψs hψD
  set P := fun p : ℝ × EuclideanPoint (n + 1) => (𝔈').symm ((∫ s in (0 : ℝ)..p.1, ckCoordinates G (s, p.2)) +
    cliffordCoordinates ψ p.2) with hPdef
  obtain ⟨hPs, hPD⟩ := (smoothCKMonogenicOnNhd_iff_of_isOpen hΩ).1 hPm
  have hdP : ∀ p ∈ Ω, DifferentiableAt ℝ (ckCoordinates P) p := fun p hp =>
    (hPs.contDiffAt (hΩ.mem_nhds hp)).differentiableAt (by simp)
  refine ⟨fun p => P p - U p, fun p hp s hs => ?_, ?_, fun p hp => ?_⟩
  · -- `V` is a vector
    obtain ⟨t, x⟩ := p
    have hsegp : ∀ r ∈ uIcc (0 : ℝ) t, (r, x) ∈ Ω := fun r hr => hseg (t, x) hp r hr
    have hGc : ContinuousOn (ckCoordinates G) Ω :=
      ((smoothCKMonogenicOnNhd_iff_of_isOpen hΩ).1 hG).1.continuousOn
    have hGseg : ContinuousOn (fun r => ckCoordinates G (r, x)) (uIcc 0 t) :=
      hGc.comp (continuous_id.prodMk continuous_const).continuousOn fun r hr => hsegp r hr
    have hint : IntervalIntegrable (fun r => ckCoordinates G (r, x)) MeasureTheory.volume 0 t :=
      hGseg.intervalIntegrable
    -- the coordinates of `G`
    have hGcoord : ∀ q, ckCoordinates G q s =
        (if s = ∅ then deriv (fun r => u (r, q.2)) q.1 else 0) := fun q => by
      have h1 := euclideanCliffordCoordinateEquiv_smoothCKTimeDerivative_smul_one u q s
      rw [← hUdef] at h1
      have h2 : 𝔈' (smoothCKSpatialDirac U q) s = 0 := by
        rw [smoothCKSpatialDirac, hUdef]
        exact euclideanCliffordCoordinateEquiv_smoothDirac_smul_one (fun y => u (q.1, y)) q.2 hs
      simp only [ckCoordinates, hGdef, smoothCKConjugateDirac, map_sub, Pi.sub_apply]
      rw [h1, show euclideanCliffordCoordinateEquiv (n + 1) (smoothCKSpatialDirac U q) s = 0 from h2, sub_zero]
    have hψcoord : 𝔈' (ψ x) s = 𝔈' (U ((0 : ℝ), x)) s := by
      have h3 : 𝔈' (smoothDirac φ x) s = 0 := by
        rw [hφdef]
        exact euclideanCliffordCoordinateEquiv_smoothDirac_smul_one (fun y => cliffordScalarCoord (n + 1) (φt y)) x hs
      rw [hψdef]
      simp only [map_add, Pi.add_apply]
      rw [h3, add_zero]
    have hPcoord : 𝔈' (P (t, x)) s = (∫ r in (0 : ℝ)..t, ckCoordinates G (r, x) s) + 𝔈' (U ((0 : ℝ), x)) s := by
      rw [hPdef]
      simp only [LinearEquiv.apply_symm_apply, Pi.add_apply]
      have hc := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Finset (Fin (n + 1)) => ℝ) s).intervalIntegral_comp_comm
        hint
      simp only [ContinuousLinearMap.proj_apply] at hc
      rw [← hc, cliffordCoordinates_apply, hψcoord]
    simp only [map_sub, Pi.sub_apply]
    rw [hPcoord]
    by_cases hs0 : s = ∅
    · subst hs0
      have hfun : (fun r => ckCoordinates G (r, x) ∅) = fun r => deriv (fun r' => u (r', x)) r :=
        funext fun r => by rw [hGcoord]; simp
      have hint0 : IntervalIntegrable (fun r => ckCoordinates G (r, x) ∅) MeasureTheory.volume 0 t :=
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Finset (Fin (n + 1)) => ℝ) ∅).continuous.comp_continuousOn
          hGseg).intervalIntegrable
      have hftc : ∫ r in (0 : ℝ)..t, ckCoordinates G (r, x) ∅ = u (t, x) - u (0, x) := by
        rw [hfun] at hint0 ⊢
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun r => u (r, x)) (fun r hr => ?_) hint0
        have h1 : DifferentiableAt ℝ (fun q => ckCoordinates U q ∅) (r, x) :=
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Finset (Fin (n + 1)) => ℝ) ∅).differentiableAt).comp
            (r, x) (hdU _ (hsegp r hr))
        have hl : DifferentiableAt ℝ (fun r' : ℝ => (r', x)) r :=
          differentiableAt_id.prodMk (differentiableAt_const x)
        have h2 := h1.comp r hl
        have hd : DifferentiableAt ℝ (fun r' => u (r', x)) r := by
          refine h2.congr_of_eventuallyEq (Eventually.of_forall fun r' => ?_)
          simp only [Function.comp_apply, ckCoordinates]
          exact (hU0 _).symm
        exact hd.hasDerivAt
      rw [hftc, hU0, hU0]
      ring
    · simp only [hGcoord, hs0, ite_false, intervalIntegral.integral_zero, zero_add, hUs' _ _ hs0, sub_self]
  · have : (fun p => u p • (1 : EuclideanCliffordAlgebra (n + 1)) + (fun p => P p - U p) p) = P :=
      funext fun p => by simp only [hUdef]; abel
    rw [this]; exact hPm
  · have hT := smoothCKTimeDerivative_sub_apply (hdP p hp) (hdU p hp)
    have hS := smoothCKSpatialDirac_sub_apply (hdP p hp) (hdU p hp)
    have hD0 : smoothCKTimeDerivative P p + smoothCKSpatialDirac P p = 0 := hPD hp
    have hGp : G p = smoothCKTimeDerivative U p - smoothCKSpatialDirac U p := by rw [hGdef]; rfl
    rw [hT, hS, hPt p hp]
    constructor
    · rw [hGp]; abel
    · rw [eq_neg_of_add_eq_zero_right hD0, hPt p hp, hGp]; abel

end Vector

/-! ## The potential of [BDS02, Theorem 1] on normal domains -/

section Potential

open scoped ContDiff unitInterval
open MeasureTheory

variable {m : ℕ}

/-- The second derivative applied to `w, v` is the derivative along `w` of the first one applied
to `v`. -/
theorem fderiv_fderiv_apply_eq_fderiv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {G : E → F} {q : E}
    (hG : DifferentiableAt ℝ (fderiv ℝ G) q) (w v : E) :
    fderiv ℝ (fderiv ℝ G) q w v = fderiv ℝ (fun r => fderiv ℝ G r v) q w := by
  rw [fderiv_clm_apply hG (differentiableAt_const v)]
  simp

/-- **The Laplacian in coordinates on an open set**: for `h` `C²` on an open `Ω`, the coordinates of
`Δh(x)` are `∑ᵢ D²h(x)(eᵢ, eᵢ)`, through a local `C²` extension. -/
theorem euclideanCliffordCoordinateEquiv_smoothLaplacian_eq_sum_fderiv
    {Ω : Set (EuclideanPoint m)} (hΩ : IsOpen Ω) {h : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hh : CliffordContDiffOn 2 h Ω) {x : EuclideanPoint m} (hx : x ∈ Ω) :
    euclideanCliffordCoordinateEquiv m (smoothLaplacian h x) =
      ∑ i, fderiv ℝ (fderiv ℝ (cliffordCoordinates h)) x
        (standardBasisVector i) (standardBasisVector i) := by
  obtain ⟨g, hg, hhg⟩ := hh.exists_cliffordContDiff_eventuallyEq hΩ hx
  have hc : cliffordCoordinates h =ᶠ[𝓝 x] cliffordCoordinates g := by
    filter_upwards [hhg] with y hy
    rw [cliffordCoordinates_apply, cliffordCoordinates_apply, hy]
  rw [smoothLaplacian_congr_of_eventuallyEq hhg, smoothLaplacian, LinearEquiv.apply_symm_apply,
    laplacian_cliffordCoordinatesL2_of_cliffordContDiff hg, hc.fderiv.fderiv_eq]

/-- On a domain normal w.r.t. the `e₀`-direction with `x₀*` [BDS02, Definition 2, p. 1558], each
`(t, x) ∈ Ω` has the segment from `(x₀*, x)` in `Ω`: the slice is an interval containing `x₀*`. -/
theorem mem_of_mem_uIcc_of_normal {Ω : Set (ℝ × EuclideanPoint m)} {x₀s : ℝ}
    (hnormal : ∀ x ∈ Prod.snd '' Ω, IsPreconnected {t : ℝ | (t, x) ∈ Ω} ∧ (x₀s, x) ∈ Ω)
    {p : ℝ × EuclideanPoint m} (hp : p ∈ Ω) {s : ℝ} (hs : s ∈ uIcc x₀s p.1) : (s, p.2) ∈ Ω := by
  obtain ⟨hc, h0⟩ := hnormal p.2 (mem_image_of_mem _ hp)
  exact hc.ordConnected.uIcc_subset h0 (show p.1 ∈ {t : ℝ | (t, p.2) ∈ Ω} from hp) hs

/-- `∫₀¹ (t − a) g(a + (t − a)u) du = ∫ₐᵗ g`. -/
theorem integral_unitInterval_smul_comp_affine {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (g : ℝ → V) (a t : ℝ) :
    ∫ u : I, (t - a) • g (a + (t - a) * u) = ∫ s in a..t, g s := by
  have h := integral_unitInterval_smul_comp_mul (fun s => g (a + s)) (t - a)
  rw [h, intervalIntegral.integral_comp_add_left (fun s => g s) a, add_zero, add_sub_cancel]

/-- **The time primitive on a normal domain**: for `G` smooth on an open `Ω` containing with each
`(t, x)` the segment from `(x₀*, x)`, `Φ(t, x) = ∫_{x₀*}^t G(s, x) ds` is smooth on `Ω`, `∂₀Φ = G`,
and `Φ` is differentiated in `x` under the integral, `∂_vΦ = ∫_{x₀*}^t ∂_v G`: the argument of
`smoothCKMonogenicOnNhd_integral_add` from `x₀*` in place of `0`. -/
theorem contDiffOn_intervalIntegral_ckTime {Ω : Set (ℝ × EuclideanPoint m)} (hΩ : IsOpen Ω)
    {x₀s : ℝ} (hseg : ∀ p ∈ Ω, ∀ s ∈ uIcc x₀s p.1, (s, p.2) ∈ Ω)
    {G : ℝ × EuclideanPoint m → EuclideanCliffordCoordinates m} (hGs : ContDiffOn ℝ ∞ G Ω) :
    ContDiffOn ℝ ∞ (fun p : ℝ × EuclideanPoint m => ∫ s in x₀s..p.1, G (s, p.2)) Ω ∧
      (∀ p ∈ Ω, fderiv ℝ (fun p : ℝ × EuclideanPoint m => ∫ s in x₀s..p.1, G (s, p.2)) p
        ((1 : ℝ), (0 : EuclideanPoint m)) = G p) ∧
      ∀ p ∈ Ω, ∀ v : EuclideanPoint m,
        fderiv ℝ (fun p : ℝ × EuclideanPoint m => ∫ s in x₀s..p.1, G (s, p.2)) p ((0 : ℝ), v) =
          ∫ s in x₀s..p.1, fderiv ℝ G (s, p.2) ((0 : ℝ), v) := by
  obtain ⟨Φ, hΦdef⟩ : ∃ Φ : ℝ × EuclideanPoint m → EuclideanCliffordCoordinates m,
      Φ = fun p => ∫ s in x₀s..p.1, G (s, p.2) := ⟨_, rfl⟩
  rw [← hΦdef]
  have hsegu : ∀ p ∈ Ω, ∀ u : I, (x₀s + (p.1 - x₀s) * u, p.2) ∈ Ω := fun p hp u => by
    refine hseg p hp _ ?_
    have hu0 := u.2.1
    have hu1 := u.2.2
    rw [mem_uIcc]
    rcases le_total x₀s p.1 with h | h
    · exact Or.inl ⟨by nlinarith, by nlinarith⟩
    · exact Or.inr ⟨by nlinarith, by nlinarith⟩
  have hrep : ∀ (H : ℝ × EuclideanPoint m → EuclideanCliffordCoordinates m) (p : ℝ × EuclideanPoint m),
      ∫ u : I, (p.1 - x₀s) • H (x₀s + (p.1 - x₀s) * u, p.2) = ∫ s in x₀s..p.1, H (s, p.2) :=
    fun H p => integral_unitInterval_smul_comp_affine (fun s => H (s, p.2)) x₀s p.1
  have hΦrep : ∀ p, Φ p = ∫ u : I, (p.1 - x₀s) • G (x₀s + (p.1 - x₀s) * u, p.2) := fun p => by
    rw [hΦdef]; exact (hrep G p).symm
  have hGcont : ContinuousOn G Ω := hGs.continuousOn
  have hdG : ContinuousOn (fderiv ℝ G) Ω := hGs.continuousOn_fderiv_of_isOpen hΩ (by simp)
  have hdiffG : ∀ q ∈ Ω, HasFDerivAt G (fderiv ℝ G q) q := fun q hq =>
    ((hGs.contDiffAt (hΩ.mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt
  have hcontu : ∀ {W : Type} [TopologicalSpace W] {H : ℝ × EuclideanPoint m → W}, ContinuousOn H Ω →
      ∀ p ∈ Ω, Continuous fun u : I => H (x₀s + (p.1 - x₀s) * u, p.2) := fun hH p hp =>
    hH.comp_continuous (f := fun u : I => (x₀s + (p.1 - x₀s) * (u : ℝ), p.2)) (by fun_prop)
      (hsegu p hp)
  have hint : ∀ p ∈ Ω, Integrable (fun u : I => (p.1 - x₀s) • G (x₀s + (p.1 - x₀s) * u, p.2)) :=
    fun p hp => ((hcontu hGcont p hp).const_smul (p.1 - x₀s)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  -- `Φ` is smooth on `Ω`
  have hΦs : ContDiffOn ℝ ∞ Φ Ω := by
    rw [contDiffOn_pi]
    intro s
    obtain ⟨K, hKdef⟩ : ∃ K : (ℝ × EuclideanPoint m) × ℝ → ℝ,
        K = fun q => (q.1.1 - x₀s) * G (x₀s + (q.1.1 - x₀s) * q.2, q.1.2) s := ⟨_, rfl⟩
    have hm : ContDiff ℝ ∞ fun q : (ℝ × EuclideanPoint m) × ℝ =>
        (x₀s + (q.1.1 - x₀s) * q.2, q.1.2) := by fun_prop
    have hW : IsOpen {q : (ℝ × EuclideanPoint m) × ℝ | (x₀s + (q.1.1 - x₀s) * q.2, q.1.2) ∈ Ω} :=
      hΩ.preimage hm.continuous
    have hK : ContDiffOn ℝ ∞ K
        {q : (ℝ × EuclideanPoint m) × ℝ | (x₀s + (q.1.1 - x₀s) * q.2, q.1.2) ∈ Ω} := by
      rw [hKdef]
      have h2 : ContDiffOn ℝ ∞
          (fun q : (ℝ × EuclideanPoint m) × ℝ => G (x₀s + (q.1.1 - x₀s) * q.2, q.1.2) s)
          {q : (ℝ × EuclideanPoint m) × ℝ | (x₀s + (q.1.1 - x₀s) * q.2, q.1.2) ∈ Ω} :=
        (ContinuousLinearMap.proj s : EuclideanCliffordCoordinates m →L[ℝ] ℝ).contDiff.comp_contDiffOn
          (hGs.comp hm.contDiffOn fun q hq => hq)
      exact ((by fun_prop : ContDiff ℝ ∞ fun q : (ℝ × EuclideanPoint m) × ℝ =>
        q.1.1 - x₀s).contDiffOn).mul h2
    have h := contDiffOn_integral_of_contDiffOn (μ := (volume : Measure I)) hW hK
      (j := Subtype.val) continuous_subtype_val (c := fun _ => (1 : ℝ)) continuous_const hΩ
      (fun p hp u => hsegu p hp u)
    refine h.congr fun p hp => ?_
    rw [hΦrep p]
    have := (ContinuousLinearMap.proj s : EuclideanCliffordCoordinates m →L[ℝ] ℝ).integral_comp_comm
      (hint p hp)
    simp only [ContinuousLinearMap.proj_apply] at this
    rw [← this]
    simp [hKdef]
  -- `∂₀ Φ = G`
  have hΦt : ∀ p ∈ Ω, HasDerivAt (fun t => Φ (t, p.2)) (G p) p.1 := fun p hp => by
    have hO : IsOpen {s : ℝ | (s, p.2) ∈ Ω} := hΩ.preimage (continuous_id.prodMk continuous_const)
    have hc : ContinuousOn (fun s => G (s, p.2)) {s : ℝ | (s, p.2) ∈ Ω} :=
      hGcont.comp (continuous_id.prodMk continuous_const).continuousOn fun s hs => hs
    have hsub : uIcc x₀s p.1 ⊆ {s : ℝ | (s, p.2) ∈ Ω} := fun s hs => hseg p hp s hs
    have hp' : p.1 ∈ {s : ℝ | (s, p.2) ∈ Ω} := by simpa using hp
    rw [hΦdef]
    exact intervalIntegral.integral_hasDerivAt_right ((hc.mono hsub).intervalIntegrable)
      (hc.stronglyMeasurableAtFilter hO p.1 hp') (hc.continuousAt (hO.mem_nhds hp'))
  have hΦd : ∀ p ∈ Ω, HasFDerivAt Φ (fderiv ℝ Φ p) p := fun p hp =>
    ((hΦs.contDiffAt (hΩ.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
  refine ⟨hΦs, fun p hp => ?_, fun p hp v => ?_⟩
  · have hΦd' : HasFDerivAt Φ (fderiv ℝ Φ p) (p.1, p.2) := hΦd p hp
    have hl : HasDerivAt (fun t : ℝ => (t, p.2)) ((1 : ℝ), (0 : EuclideanPoint m)) p.1 :=
      (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
    exact (hΦd'.comp_hasDerivAt p.1 hl).unique (hΦt p hp)
  -- the spatial derivatives, under the integral
  have hSc : IsCompact (range fun u : I => (x₀s + (p.1 - x₀s) * (u : ℝ), p.2)) :=
    isCompact_range (by fun_prop)
  obtain ⟨δ, hδ, hδΩ⟩ := hSc.exists_thickening_subset_open hΩ
    (range_subset_iff.2 fun u => hsegu p hp u)
  have hUb : ∀ y ∈ Metric.ball p.2 δ, ∀ u : I, (x₀s + (p.1 - x₀s) * u, y) ∈ Ω := fun y hy u =>
    hδΩ (Metric.mem_thickening_iff.2 ⟨_, ⟨u, rfl⟩, by
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]; exact hy⟩)
  obtain ⟨F', hF'def⟩ : ∃ F' : EuclideanPoint m → I →
      EuclideanPoint m →L[ℝ] EuclideanCliffordCoordinates m,
      F' = fun y (u : I) => (p.1 - x₀s) • (fderiv ℝ G (x₀s + (p.1 - x₀s) * (u : ℝ), y)).comp
        (ContinuousLinearMap.inr ℝ ℝ (EuclideanPoint m)) := ⟨_, rfl⟩
  have hd : ∀ y ∈ Metric.ball p.2 δ, ∀ u : I,
      HasFDerivAt (fun z => (p.1 - x₀s) • G (x₀s + (p.1 - x₀s) * u, z)) (F' y u) y :=
    fun y hy u => by
      rw [hF'def]
      exact ((hdiffG _ (hUb y hy u)).comp y
        (hasFDerivAt_prodMk_right (x₀s + (p.1 - x₀s) * (u : ℝ)) y)).const_smul (p.1 - x₀s)
  have hFc : ∀ y ∈ Metric.ball p.2 δ,
      Continuous fun u : I => (p.1 - x₀s) • G (x₀s + (p.1 - x₀s) * u, y) := fun y hy =>
    (hGcont.comp_continuous (f := fun u : I => (x₀s + (p.1 - x₀s) * (u : ℝ), y)) (by fun_prop)
      (hUb y hy)).const_smul (p.1 - x₀s)
  have hF'c : ContinuousOn (fun q : EuclideanPoint m × I => F' q.1 q.2)
      (Metric.ball p.2 δ ×ˢ univ) := by
    rw [hF'def]
    refine ContinuousOn.const_smul (ContinuousOn.clm_comp ?_ continuousOn_const) (p.1 - x₀s)
    exact hdG.comp (Continuous.continuousOn (by fun_prop)) fun q hq => hUb q.1 hq.1 q.2
  have h := hasFDerivAt_integral_of_continuousOn (μ := (volume : Measure I)) Metric.isOpen_ball
    hFc hF'c hd (Metric.mem_ball_self hδ)
  have hslice : (fun y => ∫ u : I, (p.1 - x₀s) • G (x₀s + (p.1 - x₀s) * u, y)) =
      fun y => Φ (p.1, y) := funext fun y => (hΦrep (p.1, y)).symm
  rw [hslice] at h
  have hΦd' : HasFDerivAt Φ (fderiv ℝ Φ p) (p.1, p.2) := hΦd p hp
  have h2 := hΦd'.comp p.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1 p.2)
  have heq := congrArg (fun L => L v) (h.unique h2)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply] at heq
  rw [← heq, ContinuousLinearMap.integral_apply, ← hrep (fun q => fderiv ℝ G q ((0 : ℝ), v)) p]
  · simp [hF'def]
  · exact (ContinuousOn.comp_continuous hF'c (f := fun u : I => (p.2, u)) (by fun_prop)
      fun u => ⟨Metric.mem_ball_self hδ, mem_univ _⟩).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

/-- A function with harmonic coordinates on the copy of an open `Ω`, `m ≥ 1`, has smooth
coordinates on `Ω`. -/
theorem contDiffOn_ckCoordinates_of_harmonicOnNhd (hm : 1 ≤ m) {Ω : Set (ℝ × EuclideanPoint m)}
    {F : ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hF : HarmonicOnNhd (ckCoordinates F ∘ ckSpaceEquiv m) (ckSpaceEquiv m ⁻¹' Ω)) :
    ContDiffOn ℝ ∞ (ckCoordinates F) Ω := fun p hp => by
  have hy : (ckSpaceEquiv m).symm p ∈ ckSpaceEquiv m ⁻¹' Ω := by simpa using hp
  have h := (contDiffAt_of_harmonicAt_pi (by omega) (hF _ hy)).comp p
    (ckSpaceEquiv m).symm.contDiff.contDiffAt
  rw [show (ckCoordinates F ∘ ckSpaceEquiv m) ∘ (ckSpaceEquiv m).symm = ckCoordinates F from
    funext fun x => by simp] at h
  exact h.contDiffWithinAt

/-- The Laplacian of harmonic coordinates, in the coordinates of `ℝ × ℝᵐ`, at a point of `Ω`. -/
theorem fderiv_fderiv_ckCoordinates_laplacian_eq_zero {Ω : Set (ℝ × EuclideanPoint m)}
    {F : ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hF : HarmonicOnNhd (ckCoordinates F ∘ ckSpaceEquiv m) (ckSpaceEquiv m ⁻¹' Ω))
    {r : ℝ × EuclideanPoint m} (hr : r ∈ Ω) :
    fderiv ℝ (fderiv ℝ (ckCoordinates F)) r ((1 : ℝ), (0 : EuclideanPoint m))
        ((1 : ℝ), (0 : EuclideanPoint m)) +
      ∑ j, fderiv ℝ (fderiv ℝ (ckCoordinates F)) r ((0 : ℝ), standardBasisVector j)
        ((0 : ℝ), standardBasisVector j) = 0 := by
  have hy : (ckSpaceEquiv m).symm r ∈ ckSpaceEquiv m ⁻¹' Ω := by simpa using hr
  have h0 := (hF _ hy).2.self_of_nhds
  rw [laplacian_comp_ckSpaceEquiv, ContinuousLinearEquiv.apply_symm_apply] at h0
  exact h0

/-- The potential `H(x₀, x) = ∫_{x₀*}^{x₀} U(t, x) dt − h(x)` of [BDS02, Theorem 1], on an open `Ω`
containing with each `(t, x)` the segment from `(x₀*, x)`, for `U` and `h` smooth: `H` is smooth,
`∂₀H = U`, and `∂_vH = ∫_{x₀*}^{x₀} ∂_vU − ∂_vh` (`contDiffOn_intervalIntegral_ckTime`). -/
theorem ckTimePotential_fderiv {Ω : Set (ℝ × EuclideanPoint m)} (hΩ : IsOpen Ω) {x₀s : ℝ}
    (hseg : ∀ p ∈ Ω, ∀ s ∈ uIcc x₀s p.1, (s, p.2) ∈ Ω)
    {U : ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m} (hUs : ContDiffOn ℝ ∞ (ckCoordinates U) Ω)
    {h : EuclideanPoint m → EuclideanCliffordAlgebra m} (hh : CliffordSmoothOn h (Prod.snd '' Ω)) :
    ContDiffOn ℝ ∞ (ckCoordinates (fun p => (euclideanCliffordCoordinateEquiv m).symm
        (∫ t in x₀s..p.1, ckCoordinates U (t, p.2)) - h p.2)) Ω ∧
      (∀ r ∈ Ω, fderiv ℝ (ckCoordinates (fun p => (euclideanCliffordCoordinateEquiv m).symm
        (∫ t in x₀s..p.1, ckCoordinates U (t, p.2)) - h p.2)) r ((1 : ℝ), (0 : EuclideanPoint m)) =
          ckCoordinates U r) ∧
      ∀ r ∈ Ω, ∀ v : EuclideanPoint m,
        fderiv ℝ (ckCoordinates (fun p => (euclideanCliffordCoordinateEquiv m).symm
          (∫ t in x₀s..p.1, ckCoordinates U (t, p.2)) - h p.2)) r ((0 : ℝ), v) =
          (∫ s in x₀s..r.1, fderiv ℝ (ckCoordinates U) (s, r.2) ((0 : ℝ), v)) -
            fderiv ℝ (cliffordCoordinates h) r.2 v := by
  have hΩ₂ : IsOpen (Prod.snd '' Ω) := isOpenMap_snd Ω hΩ
  have hp₂ : ∀ p ∈ Ω, p.2 ∈ Prod.snd '' Ω := fun p hp => mem_image_of_mem _ hp
  obtain ⟨Uc, hUcdef⟩ : ∃ Uc, Uc = ckCoordinates U := ⟨_, rfl⟩
  obtain ⟨hc, hhcdef⟩ : ∃ hc, hc = cliffordCoordinates h := ⟨_, rfl⟩
  rw [← hUcdef] at hUs
  have hhs : ContDiffOn ℝ ∞ hc (Prod.snd '' Ω) := by rw [hhcdef]; exact hh
  obtain ⟨Φ, hΦdef⟩ : ∃ Φ : ℝ × EuclideanPoint m → EuclideanCliffordCoordinates m,
      Φ = fun p => ∫ s in x₀s..p.1, Uc (s, p.2) := ⟨_, rfl⟩
  obtain ⟨hΦs, hΦt, hΦx⟩ := contDiffOn_intervalIntegral_ckTime hΩ hseg hUs
  rw [← hΦdef] at hΦs hΦt hΦx
  have hG : ckCoordinates (fun p => (euclideanCliffordCoordinateEquiv m).symm
      (∫ t in x₀s..p.1, ckCoordinates U (t, p.2)) - h p.2) = fun p => Φ p - hc p.2 := by
    funext p; simp [ckCoordinates, hΦdef, hUcdef, hhcdef, cliffordCoordinates_apply]
  rw [hG, ← hUcdef, ← hhcdef]
  have hhd : ∀ r ∈ Ω, HasFDerivAt (fun p : ℝ × EuclideanPoint m => hc p.2)
      ((fderiv ℝ hc r.2).comp (ContinuousLinearMap.snd ℝ ℝ (EuclideanPoint m))) r := fun r hr =>
    ((hhs.contDiffAt (hΩ₂.mem_nhds (hp₂ r hr))).differentiableAt (by simp)).hasFDerivAt.comp r
      hasFDerivAt_snd
  have hGd : ∀ r ∈ Ω, fderiv ℝ (fun p => Φ p - hc p.2) r =
      fderiv ℝ Φ r - (fderiv ℝ hc r.2).comp (ContinuousLinearMap.snd ℝ ℝ (EuclideanPoint m)) :=
    fun r hr => (((hΦs.contDiffAt (hΩ.mem_nhds hr)).differentiableAt (by simp)).hasFDerivAt.sub
      (hhd r hr)).fderiv
  refine ⟨hΦs.sub (hhs.comp contDiffOn_snd fun p hp => hp₂ p hp), fun r hr => ?_, fun r hr v => ?_⟩
  · rw [hGd r hr, sub_apply, hΦt r hr]; simp
  · rw [hGd r hr, sub_apply, hΦx r hr v]; simp

/-- **[BDS02, Theorem 1 (i)], p. 1559**, `m ≥ 1`: on an open `Ω` normal w.r.t. the `e₀`-direction
with `x₀*`, for `U` with harmonic coordinates and `h` smooth on `Ω̃` with `Δₓh(x) = ∂₀U(x₀*, x)`,
`H(x₀, x) = ∫_{x₀*}^{x₀} U(t, x) dt − h(x)` is harmonic: `∂₀²H = ∂₀U`, and
`ΔₓH = ∫ ΔₓU − Δₓh = −∫ ∂₀²U − ∂₀U(x₀*, ·) = −∂₀U`. -/
theorem harmonicOnNhd_ckTimePotential (hm : 1 ≤ m) {Ω : Set (ℝ × EuclideanPoint m)}
    (hΩ : IsOpen Ω) {x₀s : ℝ}
    (hnormal : ∀ x ∈ Prod.snd '' Ω, IsPreconnected {t : ℝ | (t, x) ∈ Ω} ∧ (x₀s, x) ∈ Ω)
    {U : ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hU : HarmonicOnNhd (ckCoordinates U ∘ ckSpaceEquiv m) (ckSpaceEquiv m ⁻¹' Ω))
    {h : EuclideanPoint m → EuclideanCliffordAlgebra m} (hh : CliffordSmoothOn h (Prod.snd '' Ω))
    (hΔ : ∀ x ∈ Prod.snd '' Ω, smoothLaplacian h x = smoothCKTimeDerivative U (x₀s, x)) :
    HarmonicOnNhd (ckCoordinates (fun p => (euclideanCliffordCoordinateEquiv m).symm
        (∫ t in x₀s..p.1, ckCoordinates U (t, p.2)) - h p.2) ∘ ckSpaceEquiv m)
      (ckSpaceEquiv m ⁻¹' Ω) := by
  have hseg : ∀ p ∈ Ω, ∀ s ∈ uIcc x₀s p.1, (s, p.2) ∈ Ω := fun p hp s hs =>
    mem_of_mem_uIcc_of_normal hnormal hp hs
  have hΩ₂ : IsOpen (Prod.snd '' Ω) := isOpenMap_snd Ω hΩ
  have hp₂ : ∀ p ∈ Ω, p.2 ∈ Prod.snd '' Ω := fun p hp => mem_image_of_mem _ hp
  have hUlap := fun r (hr : r ∈ Ω) => fderiv_fderiv_ckCoordinates_laplacian_eq_zero hU hr
  have hUs' := contDiffOn_ckCoordinates_of_harmonicOnNhd hm hU
  obtain ⟨hGs, hGd0, hGdv⟩ := ckTimePotential_fderiv hΩ hseg hUs' hh
  obtain ⟨G, hGdef⟩ : ∃ G, G = ckCoordinates (fun p => (euclideanCliffordCoordinateEquiv m).symm
      (∫ t in x₀s..p.1, ckCoordinates U (t, p.2)) - h p.2) := ⟨_, rfl⟩
  rw [← hGdef] at hGs hGd0 hGdv ⊢
  obtain ⟨Uc, hUcdef⟩ : ∃ Uc, Uc = ckCoordinates U := ⟨_, rfl⟩
  obtain ⟨hc, hhcdef⟩ : ∃ hc, hc = cliffordCoordinates h := ⟨_, rfl⟩
  rw [← hUcdef] at hUlap hUs' hGd0 hGdv
  rw [← hhcdef] at hGdv
  have hUs : ContDiffOn ℝ ∞ Uc Ω := hUs'
  have hhs : ContDiffOn ℝ ∞ hc (Prod.snd '' Ω) := by rw [hhcdef]; exact hh
  -- the second derivatives of `U`
  have hdUs : ContDiffOn ℝ ∞ (fderiv ℝ Uc) Ω := hUs.fderiv_of_isOpen hΩ (by simp)
  have hUd2 : ∀ r ∈ Ω, HasFDerivAt (fderiv ℝ Uc) (fderiv ℝ (fderiv ℝ Uc) r) r := fun r hr =>
    ((hdUs.contDiffAt (hΩ.mem_nhds hr)).differentiableAt (by simp)).hasFDerivAt
  have hd2c : ContinuousOn (fderiv ℝ (fderiv ℝ Uc)) Ω :=
    hdUs.continuousOn_fderiv_of_isOpen hΩ (by simp)
  have hUjs : ∀ v : EuclideanPoint m, ContDiffOn ℝ ∞ (fun r => fderiv ℝ Uc r ((0 : ℝ), v)) Ω :=
    fun v => (ContinuousLinearMap.apply ℝ (EuclideanCliffordCoordinates m)
      ((0 : ℝ), v)).contDiff.comp_contDiffOn hdUs
  -- the Laplacian at a point of `Ω`
  have hΩ' : IsOpen (ckSpaceEquiv m ⁻¹' Ω) := hΩ.preimage (ckSpaceEquiv m).continuous
  intro y hy
  refine ⟨((hGs.contDiffAt (hΩ.mem_nhds hy)).comp y
    (ckSpaceEquiv m).contDiff.contDiffAt).of_le (by norm_cast), ?_⟩
  filter_upwards [hΩ'.mem_nhds hy] with z hz
  rw [laplacian_comp_ckSpaceEquiv, Pi.zero_apply]
  obtain ⟨q, hqz⟩ : ∃ q, q = ckSpaceEquiv m z := ⟨_, rfl⟩
  rw [← hqz]
  have hq : q ∈ Ω := hqz ▸ hz
  have hdd : DifferentiableAt ℝ (fderiv ℝ G) q :=
    ((hGs.contDiffAt (hΩ.mem_nhds hq)).fderiv_right (m := 1) (by norm_cast)).differentiableAt
      (by simp)
  have h00 : fderiv ℝ (fderiv ℝ G) q ((1 : ℝ), (0 : EuclideanPoint m))
      ((1 : ℝ), (0 : EuclideanPoint m)) = fderiv ℝ Uc q ((1 : ℝ), (0 : EuclideanPoint m)) := by
    have hev : (fun r => fderiv ℝ G r ((1 : ℝ), (0 : EuclideanPoint m)))
        =ᶠ[𝓝 q] Uc := Filter.eventually_of_mem (hΩ.mem_nhds hq) hGd0
    rw [fderiv_fderiv_apply_eq_fderiv hdd, hev.fderiv_eq]
  have hhc2 : ContDiffAt ℝ ∞ hc q.2 := hhs.contDiffAt (hΩ₂.mem_nhds (hp₂ q hq))
  have hdhc : DifferentiableAt ℝ (fderiv ℝ hc) q.2 :=
    (hhc2.fderiv_right (m := 1) (by norm_cast)).differentiableAt (by simp)
  have hjj : ∀ j, fderiv ℝ (fderiv ℝ G) q ((0 : ℝ), standardBasisVector j)
      ((0 : ℝ), standardBasisVector j) =
      (∫ s in x₀s..q.1, fderiv ℝ (fderiv ℝ Uc) (s, q.2) ((0 : ℝ), standardBasisVector j)
        ((0 : ℝ), standardBasisVector j)) -
        fderiv ℝ (fderiv ℝ hc) q.2 (standardBasisVector j) (standardBasisVector j) := fun j => by
    obtain ⟨hPs, -, hPx⟩ := contDiffOn_intervalIntegral_ckTime hΩ hseg (hUjs (standardBasisVector j))
    rw [fderiv_fderiv_apply_eq_fderiv hdd]
    have hev : (fun r => fderiv ℝ G r ((0 : ℝ), standardBasisVector j)) =ᶠ[𝓝 q]
        fun r => (∫ s in x₀s..r.1, fderiv ℝ Uc (s, r.2) ((0 : ℝ), standardBasisVector j)) -
          fderiv ℝ hc r.2 (standardBasisVector j) :=
      Filter.eventually_of_mem (hΩ.mem_nhds hq) fun r hr => hGdv r hr _
    have hd1 : DifferentiableAt ℝ (fun r : ℝ × EuclideanPoint m =>
        ∫ s in x₀s..r.1, fderiv ℝ Uc (s, r.2) ((0 : ℝ), standardBasisVector j)) q :=
      (hPs.contDiffAt (hΩ.mem_nhds hq)).differentiableAt (by simp)
    have hdh : HasFDerivAt (fun x => fderiv ℝ hc x (standardBasisVector j))
        (fderiv ℝ (fun x => fderiv ℝ hc x (standardBasisVector j)) q.2) q.2 :=
      (hdhc.clm_apply (differentiableAt_const _)).hasFDerivAt
    have hd2 : HasFDerivAt (fun r : ℝ × EuclideanPoint m => fderiv ℝ hc r.2 (standardBasisVector j))
        ((fderiv ℝ (fun x => fderiv ℝ hc x (standardBasisVector j)) q.2).comp
          (ContinuousLinearMap.snd ℝ ℝ (EuclideanPoint m))) q :=
      hdh.comp q hasFDerivAt_snd
    rw [hev.fderiv_eq, fderiv_fun_sub hd1 hd2.differentiableAt, sub_apply, hPx q hq,
      hd2.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
      ← fderiv_fderiv_apply_eq_fderiv hdhc]
    congr 1
    refine intervalIntegral.integral_congr fun s hs => ?_
    exact (fderiv_fderiv_apply_eq_fderiv (hUd2 _ (hseg q hq s hs)).differentiableAt _ _).symm
  -- `∑ⱼ ∫ ∂ⱼ²U = −∫ ∂₀²U = ∂₀U(x₀*, x) − ∂₀U(x₀, x)`
  have hcont : ∀ w v : ℝ × EuclideanPoint m,
      ContinuousOn (fun s => fderiv ℝ (fderiv ℝ Uc) (s, q.2) w v) (uIcc x₀s q.1) := fun w v =>
    ((hd2c.comp (continuous_id.prodMk continuous_const).continuousOn fun s hs => hseg q hq s hs).clm_apply
      continuousOn_const).clm_apply continuousOn_const
  have hsumint : ∑ j, (∫ s in x₀s..q.1, fderiv ℝ (fderiv ℝ Uc) (s, q.2)
      ((0 : ℝ), standardBasisVector j) ((0 : ℝ), standardBasisVector j)) =
      -(fderiv ℝ Uc q ((1 : ℝ), (0 : EuclideanPoint m)) -
        fderiv ℝ Uc (x₀s, q.2) ((1 : ℝ), (0 : EuclideanPoint m))) := by
    rw [← intervalIntegral.integral_finsetSum fun j _ => (hcont _ _).intervalIntegrable]
    rw [intervalIntegral.integral_congr (g := fun s => -fderiv ℝ (fderiv ℝ Uc) (s, q.2)
      ((1 : ℝ), (0 : EuclideanPoint m)) ((1 : ℝ), (0 : EuclideanPoint m))) fun s hs =>
        eq_neg_of_add_eq_zero_right (hUlap _ (hseg q hq s hs)), intervalIntegral.integral_neg]
    congr 1
    have hd : ∀ s ∈ uIcc x₀s q.1, HasDerivAt (fun s => fderiv ℝ Uc (s, q.2) ((1 : ℝ), (0 : EuclideanPoint m)))
        (fderiv ℝ (fderiv ℝ Uc) (s, q.2) ((1 : ℝ), (0 : EuclideanPoint m))
          ((1 : ℝ), (0 : EuclideanPoint m))) s := fun s hs => by
      have h1 := ((ContinuousLinearMap.apply ℝ (EuclideanCliffordCoordinates m)
        ((1 : ℝ), (0 : EuclideanPoint m))).hasFDerivAt.comp _ (hUd2 _ (hseg q hq s hs))).comp_hasDerivAt s
          ((hasDerivAt_id s).prodMk (hasDerivAt_const s q.2))
      simpa [Function.comp_def] using h1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont _ _).intervalIntegrable]
  -- `Δₓh = ∂₀U(x₀*, ·)`
  have h0q : ((x₀s, q.2) : ℝ × EuclideanPoint m) ∈ Ω := (hnormal q.2 (hp₂ q hq)).2
  have hlaph : ∑ j, fderiv ℝ (fderiv ℝ hc) q.2 (standardBasisVector j) (standardBasisVector j) =
      fderiv ℝ Uc (x₀s, q.2) ((1 : ℝ), (0 : EuclideanPoint m)) := by
    have hdU : DifferentiableAt ℝ (ckCoordinates U) (x₀s, q.2) := by
      rw [← hUcdef]; exact (hUs.contDiffAt (hΩ.mem_nhds h0q)).differentiableAt (by simp)
    rw [hhcdef, ← euclideanCliffordCoordinateEquiv_smoothLaplacian_eq_sum_fderiv hΩ₂
      (hh.cliffordContDiffOn 2) (hp₂ q hq), hΔ q.2 (hp₂ q hq),
      euclideanCliffordCoordinateEquiv_smoothCKTimeDerivative hdU, hUcdef]
  rw [h00, Finset.sum_congr rfl fun j _ => hjj j, Finset.sum_sub_distrib, hsumint, hlaph]
  abel

/-- **[BDS02, Theorem 1 (ii)–(iii)], p. 1559**, `m ≥ 1`: in the setting of
`harmonicOnNhd_ckTimePotential`, `V = −DH` is harmonic and solves (7), since `∂₀DH = D∂₀H = DU`
and `D²H = −ΔₓH = ∂₀²H = ∂₀U`; and `U + V = (∂₀ − D)H` is monogenic
(`harmonicOnNhd_of_conjugateSystem`). -/
theorem ckTimePotential_conjugate (hm : 1 ≤ m) {Ω : Set (ℝ × EuclideanPoint m)} (hΩ : IsOpen Ω)
    {x₀s : ℝ} (hnormal : ∀ x ∈ Prod.snd '' Ω, IsPreconnected {t : ℝ | (t, x) ∈ Ω} ∧ (x₀s, x) ∈ Ω)
    {U : ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hU : HarmonicOnNhd (ckCoordinates U ∘ ckSpaceEquiv m) (ckSpaceEquiv m ⁻¹' Ω))
    {h : EuclideanPoint m → EuclideanCliffordAlgebra m} (hh : CliffordSmoothOn h (Prod.snd '' Ω))
    (hΔ : ∀ x ∈ Prod.snd '' Ω, smoothLaplacian h x = smoothCKTimeDerivative U (x₀s, x)) :
    (HarmonicOnNhd (ckCoordinates (fun p => -smoothCKSpatialDirac (fun q =>
        (euclideanCliffordCoordinateEquiv m).symm (∫ t in x₀s..q.1, ckCoordinates U (t, q.2)) -
          h q.2) p) ∘ ckSpaceEquiv m) (ckSpaceEquiv m ⁻¹' Ω) ∧
      ∀ p ∈ Ω,
        smoothCKTimeDerivative (fun p => -smoothCKSpatialDirac (fun q =>
          (euclideanCliffordCoordinateEquiv m).symm (∫ t in x₀s..q.1, ckCoordinates U (t, q.2)) -
            h q.2) p) p + smoothCKSpatialDirac U p = 0 ∧
        smoothCKSpatialDirac (fun p => -smoothCKSpatialDirac (fun q =>
          (euclideanCliffordCoordinateEquiv m).symm (∫ t in x₀s..q.1, ckCoordinates U (t, q.2)) -
            h q.2) p) p + smoothCKTimeDerivative U p = 0) ∧
    (SmoothCKMonogenicOnNhd (fun p => U p + -smoothCKSpatialDirac (fun q =>
        (euclideanCliffordCoordinateEquiv m).symm (∫ t in x₀s..q.1, ckCoordinates U (t, q.2)) -
          h q.2) p) Ω ∧
      ∀ p ∈ Ω, U p + -smoothCKSpatialDirac (fun q =>
          (euclideanCliffordCoordinateEquiv m).symm (∫ t in x₀s..q.1, ckCoordinates U (t, q.2)) -
            h q.2) p =
        smoothCKConjugateDirac (fun q =>
          (euclideanCliffordCoordinateEquiv m).symm (∫ t in x₀s..q.1, ckCoordinates U (t, q.2)) -
            h q.2) p) := by
  have hseg : ∀ p ∈ Ω, ∀ s ∈ uIcc x₀s p.1, (s, p.2) ∈ Ω := fun p hp s hs =>
    mem_of_mem_uIcc_of_normal hnormal hp hs
  have hHh := harmonicOnNhd_ckTimePotential hm hΩ hnormal hU hh hΔ
  have hUs := contDiffOn_ckCoordinates_of_harmonicOnNhd hm hU
  obtain ⟨hGs, hGd0, -⟩ := ckTimePotential_fderiv hΩ hseg hUs hh
  obtain ⟨H, hHdef⟩ : ∃ H : ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m,
      H = fun p => (euclideanCliffordCoordinateEquiv m).symm
        (∫ t in x₀s..p.1, ckCoordinates U (t, p.2)) - h p.2 := ⟨_, rfl⟩
  rw [← hHdef] at hHh hGs hGd0 ⊢
  have hHlap := fun r (hr : r ∈ Ω) => fderiv_fderiv_ckCoordinates_laplacian_eq_zero hHh hr
  obtain ⟨V, hVdef⟩ : ∃ V : ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m,
      V = fun p => -smoothCKSpatialDirac H p := ⟨_, rfl⟩
  rw [← hVdef]
  obtain ⟨G, hGdef⟩ : ∃ G, G = ckCoordinates H := ⟨_, rfl⟩
  obtain ⟨Uc, hUcdef⟩ : ∃ Uc, Uc = ckCoordinates U := ⟨_, rfl⟩
  rw [← hGdef] at hGs hGd0 hHlap
  rw [← hUcdef] at hGd0 hUs
  have hdG : ∀ r ∈ Ω, DifferentiableAt ℝ G r := fun r hr =>
    (hGs.contDiffAt (hΩ.mem_nhds hr)).differentiableAt (by simp)
  have hdd : ∀ r ∈ Ω, DifferentiableAt ℝ (fderiv ℝ G) r := fun r hr =>
    ((hGs.contDiffAt (hΩ.mem_nhds hr)).fderiv_right (m := 1) (by norm_cast)).differentiableAt
      (by simp)
  have hsymm : ∀ r ∈ Ω, IsSymmSndFDerivAt ℝ G r := fun r hr =>
    (hGs.contDiffAt (hΩ.mem_nhds hr)).isSymmSndFDerivAt (by simp)
  -- `D²G(r)(v, d₀) = ∂_v U`
  have hd0 : ∀ r ∈ Ω, ∀ v : ℝ × EuclideanPoint m,
      fderiv ℝ (fderiv ℝ G) r v ((1 : ℝ), (0 : EuclideanPoint m)) = fderiv ℝ Uc r v := fun r hr v => by
    have hev : (fun r => fderiv ℝ G r ((1 : ℝ), (0 : EuclideanPoint m))) =ᶠ[𝓝 r] Uc :=
      Filter.eventually_of_mem (hΩ.mem_nhds hr) hGd0
    rw [fderiv_fderiv_apply_eq_fderiv (hdd r hr), hev.fderiv_eq]
  -- the coordinates of `V` and their derivatives
  have hVc : EqOn (ckCoordinates V) (fun r => -∑ j, cliffordCoordinateMulι j
      (fderiv ℝ G r ((0 : ℝ), standardBasisVector j))) Ω := fun r hr => by
    show euclideanCliffordCoordinateEquiv m (V r) = _
    simp only [hVdef]
    rw [map_neg, euclideanCliffordCoordinateEquiv_smoothCKSpatialDirac (hGdef ▸ hdG r hr), hGdef]
  have hfd : ContDiffOn ℝ ∞ (fderiv ℝ G) Ω := hGs.fderiv_of_isOpen hΩ (by simp)
  have hVs : ContDiffOn ℝ ∞ (ckCoordinates V) Ω := by
    refine ContDiffOn.congr ?_ hVc
    exact (ContDiffOn.sum fun j _ => (cliffordCoordinateMulι j).contDiff.comp_contDiffOn
      ((ContinuousLinearMap.apply ℝ (EuclideanCliffordCoordinates m)
        ((0 : ℝ), standardBasisVector j)).contDiff.comp_contDiffOn hfd)).neg
  have hVd : ∀ r ∈ Ω, ∀ w, fderiv ℝ (ckCoordinates V) r w =
      -∑ j, cliffordCoordinateMulι j (fderiv ℝ (fderiv ℝ G) r w ((0 : ℝ), standardBasisVector j)) :=
    fun r hr w => by
      have hS : HasFDerivAt (fderiv ℝ G) (fderiv ℝ (fderiv ℝ G) r) r := (hdd r hr).hasFDerivAt
      have hap : ∀ v, HasFDerivAt (fun q => fderiv ℝ G q v)
          ((ContinuousLinearMap.apply ℝ (EuclideanCliffordCoordinates m) v).comp
            (fderiv ℝ (fderiv ℝ G) r)) r := fun v =>
        (ContinuousLinearMap.apply ℝ (EuclideanCliffordCoordinates m) v).hasFDerivAt.comp r hS
      have hsum : HasFDerivAt (fun r => -∑ j, cliffordCoordinateMulι j
          (fderiv ℝ G r ((0 : ℝ), standardBasisVector j)))
          (-∑ j, (cliffordCoordinateMulι j).comp ((ContinuousLinearMap.apply ℝ
            (EuclideanCliffordCoordinates m) ((0 : ℝ), standardBasisVector j)).comp
              (fderiv ℝ (fderiv ℝ G) r))) r :=
        (HasFDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) =>
          (cliffordCoordinateMulι j).hasFDerivAt.comp r (hap ((0 : ℝ), standardBasisVector j))).neg
      have hev : ckCoordinates V =ᶠ[𝓝 r] fun r => -∑ j, cliffordCoordinateMulι j
          (fderiv ℝ G r ((0 : ℝ), standardBasisVector j)) :=
        Filter.eventually_of_mem (hΩ.mem_nhds hr) hVc
      rw [hev.fderiv_eq, hsum.fderiv]
      simp
  have hdV : ∀ r ∈ Ω, DifferentiableAt ℝ (ckCoordinates V) r := fun r hr =>
    (hVs.contDiffAt (hΩ.mem_nhds hr)).differentiableAt (by simp)
  have hdU : ∀ r ∈ Ω, DifferentiableAt ℝ (ckCoordinates U) r := fun r hr => by
    rw [← hUcdef]; exact (hUs.contDiffAt (hΩ.mem_nhds hr)).differentiableAt (by simp)
  have h7 : ∀ p ∈ Ω, smoothCKTimeDerivative V p + smoothCKSpatialDirac U p = 0 ∧
      smoothCKSpatialDirac V p + smoothCKTimeDerivative U p = 0 := fun p hp => by
    constructor
    · apply (euclideanCliffordCoordinateEquiv m).injective
      rw [map_add, map_zero, euclideanCliffordCoordinateEquiv_smoothCKTimeDerivative (hdV p hp),
        hVd p hp, euclideanCliffordCoordinateEquiv_smoothCKSpatialDirac (hdU p hp), ← hUcdef,
        neg_add_eq_zero]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [(hsymm p hp).eq, hd0 p hp]
    · apply (euclideanCliffordCoordinateEquiv m).injective
      rw [map_add, map_zero, euclideanCliffordCoordinateEquiv_smoothCKSpatialDirac (hdV p hp),
        euclideanCliffordCoordinateEquiv_smoothCKTimeDerivative (hdU p hp), ← hUcdef]
      simp only [hVd p hp, map_neg, map_sum, Finset.sum_neg_distrib]
      rw [sum_sum_cliffordCoordinateMulι_of_symm
        (fun k j => fderiv ℝ (fderiv ℝ G) p ((0 : ℝ), standardBasisVector k)
          ((0 : ℝ), standardBasisVector j)) (fun j k => (hsymm p hp).eq _ _), neg_neg,
        ← hd0 p hp]
      rw [add_comm]
      exact hHlap p hp
  obtain ⟨-, hVh, hmono⟩ := harmonicOnNhd_of_conjugateSystem hΩ (hUcdef ▸ hUs) hVs h7
  refine ⟨⟨hVh, h7⟩, by simpa only [hVdef] using hmono, fun p hp => ?_⟩
  have hT : smoothCKTimeDerivative H p = U p := by
    apply (euclideanCliffordCoordinateEquiv m).injective
    rw [euclideanCliffordCoordinateEquiv_smoothCKTimeDerivative (hGdef ▸ hdG p hp), ← hGdef,
      hGd0 p hp, hUcdef]
    rfl
  rw [smoothCKConjugateDirac, hT, sub_eq_add_neg]

/-- **[BDS02, Corollary 1], p. 1560**, `m ≥ 1`: for `u` real and harmonic on an open `Ω` normal
w.r.t. the `e₀`-direction with `x₀*`, and `h` real and smooth on `Ω̃` with
`Δₓh(x) = ∂₀u(x₀*, x)`, `H = ∫_{x₀*}^{x₀} u − h` is real and harmonic, `V = −DH` is a vector at every
point, harmonic and conjugate to `u`, and `(∂₀ − D)H` is monogenic: Theorem 1 for `U = u`, `D` of a
real function being a vector (`euclideanCliffordCoordinateEquiv_smoothDirac_smul_one`). -/
theorem ckTimePotential_real (hm : 1 ≤ m) {Ω : Set (ℝ × EuclideanPoint m)} (hΩ : IsOpen Ω)
    {x₀s : ℝ} (hnormal : ∀ x ∈ Prod.snd '' Ω, IsPreconnected {t : ℝ | (t, x) ∈ Ω} ∧ (x₀s, x) ∈ Ω)
    {u : ℝ × EuclideanPoint m → ℝ}
    (hu : HarmonicOnNhd (ckCoordinates (fun p => u p • (1 : EuclideanCliffordAlgebra m)) ∘
      ckSpaceEquiv m) (ckSpaceEquiv m ⁻¹' Ω))
    {h : EuclideanPoint m → ℝ} (hh : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h (Prod.snd '' Ω))
    (hΔ : ∀ x ∈ Prod.snd '' Ω, smoothLaplacian (fun y => h y • (1 : EuclideanCliffordAlgebra m)) x =
      smoothCKTimeDerivative (fun q => u q • (1 : EuclideanCliffordAlgebra m)) (x₀s, x)) :
    HarmonicOnNhd (ckCoordinates (fun p => ((∫ t in x₀s..p.1, u (t, p.2)) - h p.2) •
        (1 : EuclideanCliffordAlgebra m)) ∘ ckSpaceEquiv m) (ckSpaceEquiv m ⁻¹' Ω) ∧
    (∀ p ∈ Ω, ∀ s : Finset (Fin m), s.card ≠ 1 →
      euclideanCliffordCoordinateEquiv m (-smoothCKSpatialDirac (fun q =>
        ((∫ t in x₀s..q.1, u (t, q.2)) - h q.2) • (1 : EuclideanCliffordAlgebra m)) p) s = 0) ∧
    HarmonicOnNhd (ckCoordinates (fun p => -smoothCKSpatialDirac (fun q =>
        ((∫ t in x₀s..q.1, u (t, q.2)) - h q.2) • (1 : EuclideanCliffordAlgebra m)) p) ∘
      ckSpaceEquiv m) (ckSpaceEquiv m ⁻¹' Ω) ∧
    (∀ p ∈ Ω,
      smoothCKTimeDerivative (fun p => -smoothCKSpatialDirac (fun q =>
          ((∫ t in x₀s..q.1, u (t, q.2)) - h q.2) • (1 : EuclideanCliffordAlgebra m)) p) p +
          smoothCKSpatialDirac (fun q => u q • (1 : EuclideanCliffordAlgebra m)) p = 0 ∧
        smoothCKSpatialDirac (fun p => -smoothCKSpatialDirac (fun q =>
          ((∫ t in x₀s..q.1, u (t, q.2)) - h q.2) • (1 : EuclideanCliffordAlgebra m)) p) p +
          smoothCKTimeDerivative (fun q => u q • (1 : EuclideanCliffordAlgebra m)) p = 0) ∧
    SmoothCKMonogenicOnNhd (smoothCKConjugateDirac (fun q =>
        ((∫ t in x₀s..q.1, u (t, q.2)) - h q.2) • (1 : EuclideanCliffordAlgebra m))) Ω := by
  have hvec : ∀ p ∈ Ω, ∀ s : Finset (Fin m), s.card ≠ 1 →
      euclideanCliffordCoordinateEquiv m (-smoothCKSpatialDirac (fun q =>
        ((∫ t in x₀s..q.1, u (t, q.2)) - h q.2) • (1 : EuclideanCliffordAlgebra m)) p) s = 0 :=
    fun p _ s hs => by
      rw [map_neg, Pi.neg_apply, show smoothCKSpatialDirac (fun q =>
          ((∫ t in x₀s..q.1, u (t, q.2)) - h q.2) • (1 : EuclideanCliffordAlgebra m)) p =
        smoothDirac (fun x => ((∫ t in x₀s..p.1, u (t, x)) - h x) •
          (1 : EuclideanCliffordAlgebra m)) p.2 from rfl,
        euclideanCliffordCoordinateEquiv_smoothDirac_smul_one _ _ hs, neg_zero]
  have hh' : CliffordSmoothOn (fun y => h y • (1 : EuclideanCliffordAlgebra m)) (Prod.snd '' Ω) := by
    have hc : cliffordCoordinates (fun y => h y • (1 : EuclideanCliffordAlgebra m)) =
        fun y => h y • euclideanCliffordCoordinateEquiv m 1 := by
      funext y; simp [cliffordCoordinates_apply]
    rw [cliffordSmoothOn_iff, hc]
    exact hh.smul contDiffOn_const
  have hHeq : (fun p : ℝ × EuclideanPoint m => ((∫ t in x₀s..p.1, u (t, p.2)) - h p.2) •
      (1 : EuclideanCliffordAlgebra m)) = fun p => (euclideanCliffordCoordinateEquiv m).symm
        (∫ t in x₀s..p.1, ckCoordinates (fun q => u q • (1 : EuclideanCliffordAlgebra m)) (t, p.2)) -
          h p.2 • (1 : EuclideanCliffordAlgebra m) := by
    funext p
    simp only [ckCoordinates, map_smul, intervalIntegral.integral_smul_const,
      LinearEquiv.symm_apply_apply, sub_smul]
  have hH := harmonicOnNhd_ckTimePotential hm hΩ hnormal hu hh' hΔ
  obtain ⟨hV, -⟩ := ckTimePotential_conjugate hm hΩ hnormal hu hh' hΔ
  rw [← hHeq] at hH hV
  exact ⟨hH, hvec, hV.1, hV.2,
    smoothCKMonogenicOnNhd_smoothCKConjugateDirac (by omega) hΩ hH⟩

end Potential

end CliffordAnalysis
