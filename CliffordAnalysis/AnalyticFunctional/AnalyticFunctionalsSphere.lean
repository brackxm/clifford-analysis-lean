/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.AnalyticFunctional.AnalyticFunctionalsBidual
public import CliffordAnalysis.Harmonic.SphereUniqueness

/-!
# Analytic functionals on the unit sphere: `⟨T_f, φ⟩` and its Cauchy transform

The part of the source's representation of the left analytic functionals on the unit sphere
`S^n ⊂ ℝ^{n+1}` [BDS82, 28.6, pp. 217–218] that lives at the level of functions and pairings, in
the model `ℝ^{n+1}` with `Cl_{0,n+1}`. A function `f` left monogenic in `ℝ^{n+1} ∖ S^n` and
vanishing at infinity (the source's `M_(r)(ℝ^{m+1} ∖ S^m; A)_{→0}`) defines on the functions `φ`
right monogenic in an annulus `1 − ε < |x| < 1 + ε` (the Cauchy–Kowalewski extensions of the
elements of `a_(l)(S^m; A)` [BDS82, 28.5, p. 216]) the pairing
`⟨T_f, φ⟩ = ∫_{|x| = 1 + η} φ(x) dσ_x f(x) − ∫_{|x| = 1 − η} φ(x) dσ_x f(x)`
(`sphereAnalyticPairing`), and the Cauchy transform
`T̂(x) = ⟨T_ω, E(x − ω)⟩` of (28.1) recovers `f`: `T̂_f = f` [BDS82, 28.6, pp. 217–218].

## Main results

* `ballFluxMul_eq_ballFluxMul_of_monogenicOnNhd` — Cauchy's theorem on a shell: the flux
  `∫_{|x − c| = R} φ dσ f` of `φ` right and `f` left monogenic does not depend on `R`.
* `sphereAnalyticPairing_eq` — **`⟨T_f, φ⟩` does not depend on `η`**, `0 < η < ε ≤ 1`: the
  source's "`0 < η < 1` being suitably chosen and depending upon `φ`" [BDS82, 28.6, p. 217].
* `sphereAnalyticPairing_congr` — **`⟨T_f, φ⟩` only depends on `φ` on `S^n`**, `n + 1 ≥ 2`: two
  functions right monogenic in an annulus about `S^n` that agree on `S^n` give the same pairing, so
  `T_f` is a functional on `a_(l)(S^n)` and not only on its extensions — through the uniqueness
  of the Cauchy–Kowalewski extension [BDS82, 28.4–28.5, p. 216] (`eqOn_of_sphere_annulus`).
* `sphereAnalyticPairing_fundamentalSolution_sub` — **the Cauchy transform of `T_f` is `f`**
  [BDS82, 28.6, pp. 217–218, (28.1)]: `⟨T_f, E(x − ·)⟩ = f(x)` for `|x| < 1 − η` or `|x| > 1 + η`,
  that is `T̂_f = f` — Cauchy's integral formula on the inner ball and Cauchy's theorem on the
  outer sphere inside, Cauchy's integral formula outside a ball with limit `0` at infinity and
  the vanishing of the flux through large spheres outside.
* `eqOn_of_forall_sphereAnalyticPairing_eq` — **`f ↦ T_f` is injective** on the functions
  monogenic off `S^n` and vanishing at infinity: if `⟨T_{f₁}, φ⟩ = ⟨T_{f₂}, φ⟩` for every `φ`,
  then `f₁ = f₂` off `S^n`.
* `exists_printedSphereAnalyticPairing_ne` — **the printed `T_f` fails**: for `f` right monogenic
  off `S²` (the printed `M_(l)`), `y₀ + y₁ e₀e₁` inside and `0` outside, and the inner radius
  `1 − ε` printed, `φ = 1` gets different values for the edges `ε = 1/2` and `ε = 1/4`.

## Deviations from the source

The source's `E(x − ω) = (x̄ − ω̄)/(ω_{m+1} |x − ω|^{m+1})` is the library's `fundamentalSolution`.
The spaces `a_(l)(S^m; A)`, `a*_(l)(S^m; A)`, their topologies and the inductive limit of 28.5 are
not formalized: `φ` enters through a function right monogenic in an annulus about `S^n` (its
Cauchy–Kowalewski extension), and an analytic functional through the pairing `sphereAnalyticPairing`
of a function `f`. So only the direction "conversely, if `f ∈ M(ℝ^{m+1} ∖ S^m; A)_{→0}` then `T_f` …
and `T̂_f = f`" of 28.6 is formalized here, with the injectivity of `f ↦ T_f`. The Cauchy transform
`T̂` of an abstract functional on germs, its monogenicity and limit `0`, and the representation `⟨T,
φ⟩ = ∫_{∂B(0,1+η)} φ dσ T̂ − ∫_{∂B(0,1−η)} φ dσ T̂`, so the surjectivity of `f ↦ T_f`, are
`AnalyticFunctional/SphereAnalyticFunctionals.lean` and
`AnalyticFunctional/SphereAnalyticFunctionalsRepresentation.lean`, and the Laurent decomposition of
`T̂` through the kernels `K_{k,m+1,ω}` of (28.2) is
`AnalyticFunctional/SphereAnalyticFunctionalsLaurent.lean`; not formalized is the continuity of the
isomorphism for the strong topology. The sphere is `S^n ⊂ ℝ^{n+1}` (the source's `m` is `n`), with
`Cl_{0,n+1}` for `A`; `|x|` is the Euclidean norm. The pairing is defined for every `f` (it is a
difference of two fluxes); its properties ask `f` left monogenic off `S^n`, and the Cauchy transform
asks `f → 0` at infinity. The independence of `η` asks `ε ≤ 1` (the inner sphere is `|x| = 1 − η`);
the restriction statement asks `n + 1 ≥ 2`, as 28.4–28.5 in the library.

Source notes: the space of `f` is printed `M_(r)(ℝ^{m+1} ∖ S^m; A)_{→0}`, "the right `A`-module
of all left monogenic functions", in the first and last sentences of 28.6, but
`f ∈ M_(l)(ℝ^{m+1} ∖ S^m; A)_{→0}` in "Conversely, …" [BDS82, 28.6, p. 217]; the pairing
`∫ φ dσ f` with `φ` right monogenic (`a_(l)`, [BDS82, 28.5, p. 216]) and `T̂ = f` left monogenic
need `M_(r)`, which is used here. The second integral defining `⟨T_f, φ⟩` is printed over
`∂B(0, 1 − ε)`, where the first display of the representation has `∂B(0, 1 − η)`; the radius
`1 − η` is used here (`1 − ε` lies on the boundary of the annulus of `φ`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Metric Set

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

/-- **The pairing `⟨T_f, φ⟩`** [BDS82, 28.6, p. 217], in coordinates:
`∫_{|x| = 1 + η} φ(x) dσ_x f(x) − ∫_{|x| = 1 − η} φ(x) dσ_x f(x)`, for `f` left monogenic off the
unit sphere and `φ` right monogenic in an annulus `1 − ε < |x| < 1 + ε`, `0 < η < ε`. -/
def sphereAnalyticPairing (η : ℝ)
    (f φ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)) :
    EuclideanCliffordCoordinates (n + 1) :=
  ballFluxMul 0 (1 + η) φ f - ballFluxMul 0 (1 - η) φ f

/-- A right monogenic function on an open set is of class `C¹` there, with `φ D = 0`. -/
theorem SmoothRightMonogenicOnNhd.cliffordContDiffOn_eqOn {U : Set (EuclideanPoint (n + 1))}
    (hU : IsOpen U) {φ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hφ : SmoothRightMonogenicOnNhd φ U) :
    CliffordContDiffOn 1 φ U ∧ EqOn (smoothRightDirac φ) 0 U :=
  ⟨((cliffordSmoothOn_iff_forall_cliffordSmoothAt hU).2 fun x hx => (hφ x hx).1).cliffordContDiffOn
    1, fun x hx => (hφ x hx).2⟩

/-- A left monogenic function on an open set is of class `C¹` there, with `D f = 0`. -/
theorem SmoothMonogenicOnNhd.cliffordContDiffOn_eqOn {U : Set (EuclideanPoint (n + 1))}
    (hU : IsOpen U) {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf : SmoothMonogenicOnNhd f U) :
    CliffordContDiffOn 1 f U ∧ EqOn (smoothDirac f) 0 U := by
  obtain ⟨hs, hD⟩ := (smoothMonogenicOnNhd_iff_of_isOpen hU).1 hf
  exact ⟨hs.cliffordContDiffOn 1, hD⟩

/-- **Cauchy's theorem on a shell**: for `φ` right and `f` left monogenic on an open `U`
containing the closed annulus `R₁ ≤ |x − c| ≤ R₂`, `0 < R₁ ≤ R₂`,
`∫_{|x − c| = R₂} φ dσ f = ∫_{|x − c| = R₁} φ dσ f`. -/
theorem ballFluxMul_eq_ballFluxMul_of_monogenicOnNhd {c : EuclideanPoint (n + 1)} {R₁ R₂ : ℝ}
    {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U) (h1 : 0 < R₁) (h12 : R₁ ≤ R₂)
    (hsub : euclideanClosedAnnulus c R₁ R₂ ⊆ U)
    {φ f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hφ : SmoothRightMonogenicOnNhd φ U) (hf : SmoothMonogenicOnNhd f U) :
    ballFluxMul c R₂ φ f = ballFluxMul c R₁ φ f := by
  rcases h12.eq_or_lt with h | hlt
  · rw [h]
  obtain ⟨hφc, hDφ⟩ := hφ.cliffordContDiffOn_eqOn hU
  obtain ⟨hfc, hDf⟩ := hf.cliffordContDiffOn_eqOn hU
  have h := ballFluxMul_sub_ballFluxMul_eq_integral h1 hlt hU hsub hφc hfc
  rw [setIntegral_congr_fun (g := fun _ => 0) (isOpen_euclideanAnnulus c R₁ R₂).measurableSet
    fun x hx => by
      have hx' := hsub (euclideanAnnulus_subset c R₁ R₂ hx)
      simp [cliffordCoordinates_apply, hDφ hx', hDf hx'], integral_zero] at h
  exact sub_eq_zero.1 h

/-- **`⟨T_f, φ⟩` does not depend on `η`** [BDS82, 28.6, p. 217]: for `f` left monogenic off the
unit sphere and `φ` right monogenic in the annulus `1 − ε < |x| < 1 + ε`, `0 < ε ≤ 1`, the
pairings for `0 < η₁, η₂ < ε` agree — Cauchy's theorem on the shells between the spheres
`|x| = 1 ± η₁` and `|x| = 1 ± η₂`. -/
theorem sphereAnalyticPairing_eq {ε η₁ η₂ : ℝ} (hε : ε ≤ 1) (hη₁ : 0 < η₁) (hη₁ε : η₁ < ε)
    (hη₂ : 0 < η₂) (hη₂ε : η₂ < ε)
    {f φ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf : SmoothMonogenicOnNhd f {x | euclideanNorm x ≠ 1})
    (hφ : SmoothRightMonogenicOnNhd φ (euclideanAnnulus 0 (1 - ε) (1 + ε))) :
    sphereAnalyticPairing η₁ f φ = sphereAnalyticPairing η₂ f φ := by
  -- it suffices to compare `η₁ ≤ η₂`
  suffices key : ∀ a b : ℝ, 0 < a → a < ε → 0 < b → b < ε → a ≤ b →
      sphereAnalyticPairing a f φ = sphereAnalyticPairing b f φ by
    rcases le_total η₁ η₂ with h | h
    · exact key η₁ η₂ hη₁ hη₁ε hη₂ hη₂ε h
    · exact (key η₂ η₁ hη₂ hη₂ε hη₁ hη₁ε h).symm
  intro a b ha haε hb hbε hab
  have hout : ballFluxMul 0 (1 + b) φ f = ballFluxMul 0 (1 + a) φ f := by
    refine ballFluxMul_eq_ballFluxMul_of_monogenicOnNhd (isOpen_euclideanAnnulus 0 1 (1 + ε))
      (by linarith) (by linarith) (fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩)
      (fun x hx => hφ x ⟨by linarith [hx.1], hx.2⟩) fun x hx => hf x ?_
    have h := hx.1
    rw [sub_zero] at h
    exact h.ne'
  have hin : ballFluxMul 0 (1 - a) φ f = ballFluxMul 0 (1 - b) φ f := by
    refine ballFluxMul_eq_ballFluxMul_of_monogenicOnNhd (isOpen_euclideanAnnulus 0 (1 - ε) 1)
      (by linarith) (by linarith) (fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩)
      (fun x hx => hφ x ⟨hx.1, by linarith [hx.2]⟩) fun x hx => hf x ?_
    have h := hx.2
    rw [sub_zero] at h
    exact h.ne
  rw [sphereAnalyticPairing, sphereAnalyticPairing, hout, hin]

/-- **`⟨T_f, φ⟩` only depends on `φ` on the unit sphere** [BDS82, 28.6, p. 217, with 28.4–28.5,
p. 216], `n + 1 ≥ 2`: for `φ₁`, `φ₂` right monogenic in the annulus `1 − ε < |x| < 1 + ε`,
`0 < ε ≤ 1`, equal on `|x| = 1`, and `0 < η < ε`, `⟨T_f, φ₁⟩ = ⟨T_f, φ₂⟩` for every `f`:
`φ₁ = φ₂` on the annulus by the uniqueness of the Cauchy–Kowalewski extension, applied to the
reverses. So `T_f` is a functional on the analytic functions on the sphere. -/
theorem sphereAnalyticPairing_congr (hn : 2 ≤ n + 1) {ε η : ℝ} (hε : ε ≤ 1) (hη : 0 < η)
    (hηε : η < ε) {φ₁ φ₂ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hφ₁ : SmoothRightMonogenicOnNhd φ₁ (euclideanAnnulus 0 (1 - ε) (1 + ε)))
    (hφ₂ : SmoothRightMonogenicOnNhd φ₂ (euclideanAnnulus 0 (1 - ε) (1 + ε)))
    (hφ : ∀ x, euclideanNormSq x = 1 → φ₁ x = φ₂ x)
    (f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)) :
    sphereAnalyticPairing η f φ₁ = sphereAnalyticPairing η f φ₂ := by
  have hrev := eqOn_of_sphere_annulus hn (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith)
    (smoothRightMonogenicOnNhd_iff_smoothMonogenicOnNhd_smoothReverse.1 hφ₁)
    (smoothRightMonogenicOnNhd_iff_smoothMonogenicOnNhd_smoothReverse.1 hφ₂)
    (fun x hx => by simp only [smoothReverse, hφ x hx])
  have heq : ∀ R, 1 - η ≤ R → R ≤ 1 + η → ∀ u : unitSphere (n + 1),
      φ₁ (0 + R • euclideanSpaceEquiv (n + 1) u) = φ₂ (0 + R • euclideanSpaceEquiv (n + 1) u) := by
    intro R hR1 hR2 u
    have hnorm := euclideanNorm_sphere_point (c := 0) (by linarith) u
    have hmem : (0 + R • euclideanSpaceEquiv (n + 1) u) ∈
        euclideanAnnulus 0 (max (1 - ε) (1 - ε)) (min (1 + ε) (1 + ε)) :=
      ⟨by rw [hnorm]; exact max_lt (by linarith) (by linarith),
        by rw [hnorm]; exact lt_min (by linarith) (by linarith)⟩
    have h := congrArg CliffordAlgebra.reverse (hrev hmem)
    simpa [smoothReverse] using h
  rw [sphereAnalyticPairing, sphereAnalyticPairing,
    ballFluxMul_congr fun u => ⟨heq (1 + η) (by linarith) le_rfl u, rfl⟩,
    ballFluxMul_congr fun u => ⟨heq (1 - η) le_rfl (by linarith) u, rfl⟩]

/-- `E(x − ·)` is right monogenic off `x`. -/
theorem smoothRightMonogenicOnNhd_fundamentalSolution_sub {x : EuclideanPoint (n + 1)}
    {U : Set (EuclideanPoint (n + 1))} (hxU : x ∉ U) :
    SmoothRightMonogenicOnNhd (fun t => fundamentalSolution (n + 1) (x - t)) U := fun _ ht =>
  ⟨cliffordSmoothAt_fundamentalSolution_sub fun h => hxU (h ▸ ht),
    smoothRightDirac_fundamentalSolution_sub fun h => hxU (h ▸ ht)⟩

/-- The flux of `E(x − ·)` is minus that of `E(· − x)`: `E` is odd. -/
theorem ballFluxMul_fundamentalSolution_sub_comm (c x : EuclideanPoint (n + 1)) (R : ℝ)
    (f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)) :
    ballFluxMul c R (fun t => fundamentalSolution (n + 1) (x - t)) f =
      -ballFluxMul c R (fun t => fundamentalSolution (n + 1) (t - x)) f := by
  have h : (fun t => fundamentalSolution (n + 1) (x - t)) =
      fun t => (-1 : ℝ) • fundamentalSolution (n + 1) (t - x) := by
    funext t
    apply (euclideanCliffordCoordinateEquiv (n + 1)).injective
    have h' := cliffordCoordinates_fundamentalSolution_neg (n := n + 1) (t - x)
    rw [neg_sub, cliffordCoordinates_apply, cliffordCoordinates_apply] at h'
    rw [h', map_smul, neg_one_smul]
  rw [h, ballFluxMul_smul_left, neg_one_smul]

/-- **The Cauchy transform of `T_f` is `f`** [BDS82, 28.6, pp. 217–218, (28.1)]: for `f` left
monogenic off the unit sphere with `f → 0` at infinity, `0 < η < 1` and `x` off the closed
annulus `1 − η ≤ |x| ≤ 1 + η`, `T̂_f(x) = ⟨T_f, E(x − ·)⟩ = f(x)`. Inside, the inner flux is
`−f(x)` by Cauchy's integral formula and the outer one vanishes, being the flux through any
larger sphere, which tends to `0`; outside, the outer flux is `f(x)` by Cauchy's integral
formula outside a ball and the inner one vanishes by Cauchy's theorem. -/
theorem sphereAnalyticPairing_fundamentalSolution_sub {η : ℝ} (hη : 0 < η) (hη1 : η < 1)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf : SmoothMonogenicOnNhd f {x | euclideanNorm x ≠ 1})
    (hlim : Tendsto (cliffordCoordinates f) (cocompact _) (𝓝 0)) {x : EuclideanPoint (n + 1)}
    (hx : euclideanNorm x < 1 - η ∨ 1 + η < euclideanNorm x) :
    sphereAnalyticPairing η f (fun t => fundamentalSolution (n + 1) (x - t)) =
      cliffordCoordinates f x := by
  set φ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1) :=
    fun t => fundamentalSolution (n + 1) (x - t) with hφdef
  -- the inner ball `|y| < 1` and the exterior `|y| > 1`
  set B : Set (EuclideanPoint (n + 1)) := euclideanBall 0 1 with hBdef
  set X : Set (EuclideanPoint (n + 1)) := {y | 1 < euclideanNorm (y - 0)} with hXdef
  have hBo : IsOpen B := isOpen_euclideanBall 0 1
  have hXo : IsOpen X :=
    isOpen_lt continuous_const (continuous_euclideanNorm.comp (continuous_id.sub continuous_const))
  have hfB : SmoothMonogenicOnNhd f B := fun y hy => hf y (by
    have h : euclideanNorm (y - 0) < 1 := hy
    rw [sub_zero] at h
    exact h.ne)
  have hfX : SmoothMonogenicOnNhd f X := fun y hy => hf y (by
    have h : 1 < euclideanNorm (y - 0) := hy
    rw [sub_zero] at h
    exact h.ne')
  obtain ⟨hfBc, hfBD⟩ := hfB.cliffordContDiffOn_eqOn hBo
  obtain ⟨hfXc, hfXD⟩ := hfX.cliffordContDiffOn_eqOn hXo
  have hx0 : euclideanNorm (x - 0) = euclideanNorm x := by rw [sub_zero]
  rcases hx with hx | hx
  · -- `x` inside: the inner flux is `−f(x)`, the outer one `0`
    have hxB : x ∈ euclideanBall 0 (1 - η) := show euclideanNorm (x - 0) < 1 - η by
      rw [hx0]; exact hx
    have hin : ballFluxMul 0 (1 - η) φ f = -cliffordCoordinates f x := by
      rw [hφdef, ballFluxMul_fundamentalSolution_sub_comm,
        ballFluxMul_fundamentalSolution_sub hxB hBo
          (fun y hy => show euclideanNorm (y - 0) < 1 by
            have h : euclideanNorm (y - 0) ≤ 1 - η := hy
            linarith)
          hfBc hfBD]
    have hxX : x ∉ X := fun h => by
      have h' : 1 < euclideanNorm (x - 0) := h
      rw [hx0] at h'
      linarith
    have hφX := smoothRightMonogenicOnNhd_fundamentalSolution_sub hxX
    have hconst : ∀ ρ, 1 + η ≤ ρ → ballFluxMul 0 ρ φ f = ballFluxMul 0 (1 + η) φ f :=
      fun ρ hρ => ballFluxMul_eq_ballFluxMul_of_monogenicOnNhd hXo (by linarith) hρ
        (fun y hy => show 1 < euclideanNorm (y - 0) by linarith [hy.1]) hφX hfX
    have hto : Tendsto (fun ρ => ballFluxMul 0 ρ φ f) atTop (𝓝 0) := by
      have h := (tendsto_ballFluxMul_fundamentalSolution_atTop 0 x hlim).neg
      rw [neg_zero] at h
      refine h.congr fun ρ => ?_
      rw [hφdef, ballFluxMul_fundamentalSolution_sub_comm]
    have hto' : Tendsto (fun ρ => ballFluxMul 0 ρ φ f) atTop (𝓝 (ballFluxMul 0 (1 + η) φ f)) :=
      tendsto_const_nhds.congr' (by
        filter_upwards [eventually_ge_atTop (1 + η)] with ρ hρ
        exact (hconst ρ hρ).symm)
    have hout : ballFluxMul 0 (1 + η) φ f = 0 := tendsto_nhds_unique hto' hto
    rw [sphereAnalyticPairing, hout, hin, zero_sub, neg_neg]
  · -- `x` outside: the outer flux is `f(x)`, the inner one `0`
    have hxB : x ∉ B := fun h => by
      have h' : euclideanNorm (x - 0) < 1 := h
      rw [hx0] at h'
      linarith
    obtain ⟨hφBc, hφBD⟩ :=
      (smoothRightMonogenicOnNhd_fundamentalSolution_sub hxB).cliffordContDiffOn_eqOn hBo
    have hin : ballFluxMul 0 (1 - η) φ f = 0 :=
      ballFluxMul_eq_zero (by linarith) hBo
        (fun y hy => show euclideanNorm (y - 0) < 1 by
          have h : euclideanNorm (y - 0) ≤ 1 - η := hy
          linarith)
        hφBc hfBc hφBD hfBD
    have hlim' : Tendsto (cliffordCoordinates f) (cocompact _)
        (𝓝 (euclideanCliffordCoordinateEquiv (n + 1) 0)) := by
      rw [map_zero]; exact hlim
    have hcf := cliffordCoordinates_eq_sub_ballFluxMul_of_tendsto (c := 0) (R := 1 + η)
      (by linarith) (by rw [hx0]; exact hx) hXo
      (fun y hy => show 1 < euclideanNorm (y - 0) by
        have h : 1 + η ≤ euclideanNorm (y - 0) := hy
        linarith)
      hfXc hfXD hlim'
    rw [map_zero, zero_sub] at hcf
    rw [sphereAnalyticPairing, hin, sub_zero, hφdef, ballFluxMul_fundamentalSolution_sub_comm,
      hcf]

/-- **`f ↦ T_f` is injective** [BDS82, 28.6, pp. 217–218]: for `f₁`, `f₂` left monogenic off the
unit sphere and vanishing at infinity, if `⟨T_{f₁}, φ⟩ = ⟨T_{f₂}, φ⟩` for every `0 < η < 1` and
every `φ` right monogenic in the annulus `1 − η < |x| < 1 + η`, then `f₁ = f₂` off the sphere:
their Cauchy transforms `⟨T_{fᵢ}, E(x − ·)⟩` are `fᵢ(x)`. -/
theorem eqOn_of_forall_sphereAnalyticPairing_eq
    {f₁ f₂ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf₁ : SmoothMonogenicOnNhd f₁ {x | euclideanNorm x ≠ 1})
    (hf₂ : SmoothMonogenicOnNhd f₂ {x | euclideanNorm x ≠ 1})
    (hlim₁ : Tendsto (cliffordCoordinates f₁) (cocompact _) (𝓝 0))
    (hlim₂ : Tendsto (cliffordCoordinates f₂) (cocompact _) (𝓝 0))
    (h : ∀ η, 0 < η → η < 1 → ∀ φ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      SmoothRightMonogenicOnNhd φ (euclideanAnnulus 0 (1 - η) (1 + η)) →
        sphereAnalyticPairing η f₁ φ = sphereAnalyticPairing η f₂ φ) :
    EqOn f₁ f₂ {x | euclideanNorm x ≠ 1} := by
  intro x hx
  have hx1 : euclideanNorm x ≠ 1 := hx
  set η := min (|euclideanNorm x - 1| / 2) (1 / 2) with hηdef
  have hd : 0 < |euclideanNorm x - 1| := abs_pos.2 (sub_ne_zero.2 hx1)
  have hη : 0 < η := lt_min (by positivity) (by norm_num)
  have hη1 : η < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hηd : η ≤ |euclideanNorm x - 1| / 2 := min_le_left _ _
  have hside : euclideanNorm x < 1 - η ∨ 1 + η < euclideanNorm x := by
    rcases lt_or_gt_of_ne hx1 with hlt | hgt
    · left
      rw [abs_of_neg (by linarith)] at hηd
      linarith
    · right
      rw [abs_of_pos (by linarith)] at hηd
      linarith
  have hxA : x ∉ euclideanAnnulus 0 (1 - η) (1 + η) := fun hA => by
    have h1 : 1 - η < euclideanNorm (x - 0) := hA.1
    have h2 : euclideanNorm (x - 0) < 1 + η := hA.2
    rw [sub_zero] at h1 h2
    rcases hside with h' | h' <;> linarith
  have hc := h η hη hη1 _ (smoothRightMonogenicOnNhd_fundamentalSolution_sub hxA)
  rw [sphereAnalyticPairing_fundamentalSolution_sub hη hη1 hf₁ hlim₁ hside,
    sphereAnalyticPairing_fundamentalSolution_sub hη hη1 hf₂ hlim₂ hside,
    cliffordCoordinates_apply, cliffordCoordinates_apply] at hc
  exact (euclideanCliffordCoordinateEquiv (n + 1)).injective hc

/-! ### The printed `T_f` -/

section Printed

local notation "𝐞" i:max => CliffordAlgebra.ι (euclideanQuadraticForm 3) (standardBasisVector i)

/-- `y ↦ y₀ + y₁ e₀e₁` on `ℝ³`, right monogenic: `e₀ + e₀e₁e₁ = 0`, with `∂_x = 2e₀`. -/
def printedPairingLinear : EuclideanPoint 3 →ₗ[ℝ] EuclideanCliffordAlgebra 3 :=
  (LinearMap.proj 0).smulRight 1 + (LinearMap.proj 1).smulRight (𝐞 0 * 𝐞 1)

/-- **The witness**: `y₀ + y₁ e₀e₁` inside the unit sphere, `0` outside; right monogenic off `S²`
and `0` at infinity, an element of the printed `M_(l)(ℝ³ ∖ S²; A)_{→0}`. -/
def printedPairingWitness (y : EuclideanPoint 3) : EuclideanCliffordAlgebra 3 :=
  if euclideanNorm y < 1 then printedPairingLinear y else 0

theorem printedPairingLinear_std :
    printedPairingLinear (standardBasisVector 0) = 1 ∧
      printedPairingLinear (standardBasisVector 1) = 𝐞 0 * 𝐞 1 ∧
      printedPairingLinear (standardBasisVector 2) = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [printedPairingLinear, standardBasisVector]

theorem smoothRightMonogenicOnNhd_printedPairingWitness :
    SmoothRightMonogenicOnNhd printedPairingWitness {x | euclideanNorm x ≠ 1} := by
  intro x hx
  have hc : Continuous (euclideanNorm (n := 3)) := continuous_euclideanNorm
  rcases lt_or_gt_of_ne (show euclideanNorm x ≠ 1 from hx) with h | h
  · have hG : SmoothRightMonogenicAt (fun y => printedPairingLinear y) x := by
      refine ⟨(contDiff_cliffordCoordinates_linearMap _).contDiffAt, ?_⟩
      obtain ⟨h0, h1, h2⟩ := printedPairingLinear_std
      rw [smoothRightDirac, Fin.sum_univ_three, smoothPartial_linearMap, smoothPartial_linearMap,
        smoothPartial_linearMap, h0, h1, h2, mul_assoc, gen_mul_gen_self]
      simp
    rw [smoothRightMonogenicAt_iff_smoothMonogenicAt_smoothReverse] at hG ⊢
    refine hG.congr_of_eventuallyEq (Filter.mem_of_superset
      ((isOpen_lt hc continuous_const).mem_nhds h) fun y hy => ?_)
    have hy' : euclideanNorm y < 1 := hy
    show _ = _
    simp only [smoothReverse, printedPairingWitness, hy', ite_true]
  · have hZ : SmoothRightMonogenicAt (fun _ => (0 : EuclideanCliffordAlgebra 3)) x :=
      ⟨contDiffAt_const, by simp [smoothRightDirac, smoothPartial_const]⟩
    rw [smoothRightMonogenicAt_iff_smoothMonogenicAt_smoothReverse] at hZ ⊢
    refine hZ.congr_of_eventuallyEq (Filter.mem_of_superset
      ((isOpen_lt continuous_const hc).mem_nhds h) fun y hy => ?_)
    have : ¬ euclideanNorm y < 1 := not_lt.2 (le_of_lt hy)
    show _ = _
    simp only [smoothReverse, printedPairingWitness, this, ite_false]

theorem tendsto_printedPairingWitness :
    Tendsto (cliffordCoordinates printedPairingWitness) (cocompact _) (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [(isCompact_euclideanClosedBall (0 : EuclideanPoint 3) 1).compl_mem_cocompact]
    with y hy
  have : ¬ euclideanNorm y < 1 := fun h => hy (by
    show euclideanNorm (y - 0) ≤ 1
    rw [sub_zero]; exact h.le)
  simp [cliffordCoordinates_apply, printedPairingWitness, this]

/-- Inside the unit sphere the flux `∫_{|y|=r} dσ f` of the witness is `vol(B_r) · 2e₀`. -/
theorem ballFluxMul_one_printedPairingWitness {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    ballFluxMul 0 r (fun _ => 1) printedPairingWitness =
      volume.real (euclideanBall (0 : EuclideanPoint 3) r) •
        euclideanCliffordCoordinateEquiv 3 ((2 : ℝ) • 𝐞 0) := by
  have hcongr : ballFluxMul 0 r (fun _ => 1) printedPairingWitness =
      ballFluxMul 0 r (fun _ => 1) (fun y => printedPairingLinear y) :=
    ballFluxMul_congr fun u => ⟨rfl, by
      have h := euclideanNorm_sphere_point (c := (0 : EuclideanPoint 3)) hr.le u
      rw [sub_zero] at h
      simp only [printedPairingWitness, h, hr1, ite_true]⟩
  rw [hcongr, ballFluxMul_eq_integral hr isOpen_univ (subset_univ _)
    ((cliffordSmoothOn_const 1 univ).cliffordContDiffOn 1)
    ((contDiff_cliffordCoordinates_linearMap _).contDiffOn.of_le (by exact_mod_cast le_top))]
  have hD : ∀ y : EuclideanPoint 3, smoothRightDirac (fun _ => (1 : EuclideanCliffordAlgebra 3)) y *
      printedPairingLinear y + 1 * smoothDirac (fun y => printedPairingLinear y) y =
      (2 : ℝ) • 𝐞 0 := fun y => by
    obtain ⟨h0, h1, h2⟩ := printedPairingLinear_std
    have key : 𝐞 1 * (𝐞 0 * 𝐞 1) = 𝐞 0 := by
      rw [← mul_assoc, ι_standardBasisVector_mul_comm (by decide : (1 : Fin 3) ≠ 0), neg_mul,
        mul_assoc, gen_mul_gen_self, mul_neg_one, neg_neg]
    rw [smoothDirac, Fin.sum_univ_three, smoothPartial_linearMap, smoothPartial_linearMap,
      smoothPartial_linearMap, h0, h1, h2]
    simp [smoothRightDirac, smoothPartial_const, two_smul, key]
  simp only [cliffordCoordinates_apply, hD, setIntegral_const]

/-- **The printed `T_f` is not well defined** [BDS82, 28.6, p. 217]: with `f` in the printed
`M_(l)(ℝ³ ∖ S²; A)_{→0}` (right monogenic off `S²`, `0` at infinity) and
`⟨T_f, φ⟩ = ∫_{∂B(0,1+η)} φ dσ f − ∫_{∂B(0,1−ε)} φ dσ f`, `ε` an edge of the annulus of `φ`, the
value for `φ = 1` changes with the edge, `ε = 1/2` or `ε = 1/4`, `η = 1/8`: the inner fluxes are
`vol(B_{1−ε}) · 2e₀`, `∂_x f = 2e₀` inside. For `f` left monogenic both are `0`
(`sphereAnalyticPairing_eq`). -/
theorem exists_printedSphereAnalyticPairing_ne :
    ∃ f : EuclideanPoint 3 → EuclideanCliffordAlgebra 3,
      SmoothRightMonogenicOnNhd f {x | euclideanNorm x ≠ 1} ∧
        Tendsto (cliffordCoordinates f) (cocompact _) (𝓝 0) ∧
        SmoothRightMonogenicOnNhd (fun _ => (1 : EuclideanCliffordAlgebra 3))
          (euclideanAnnulus 0 (1 - 1 / 2) (1 + 1 / 2)) ∧
        SmoothRightMonogenicOnNhd (fun _ => (1 : EuclideanCliffordAlgebra 3))
          (euclideanAnnulus 0 (1 - 1 / 4) (1 + 1 / 4)) ∧
        ballFluxMul 0 (1 + 1 / 8) (fun _ => 1) f - ballFluxMul 0 (1 - 1 / 2) (fun _ => 1) f ≠
          ballFluxMul 0 (1 + 1 / 8) (fun _ => 1) f - ballFluxMul 0 (1 - 1 / 4) (fun _ => 1) f := by
  have h1 : ∀ s : Set (EuclideanPoint 3),
      SmoothRightMonogenicOnNhd (fun _ => (1 : EuclideanCliffordAlgebra 3)) s := fun s x _ =>
    ⟨contDiffAt_const, by simp [smoothRightDirac, smoothPartial_const]⟩
  refine ⟨printedPairingWitness, smoothRightMonogenicOnNhd_printedPairingWitness,
    tendsto_printedPairingWitness, h1 _, h1 _, ?_⟩
  rw [ballFluxMul_one_printedPairingWitness (r := 1 - 1 / 2) (by norm_num) (by norm_num),
    ballFluxMul_one_printedPairingWitness (r := 1 - 1 / 4) (by norm_num) (by norm_num),
    volume_real_euclideanBall (by norm_num) _ (by norm_num),
    volume_real_euclideanBall (by norm_num) _ (by norm_num)]
  intro h
  have hσ := sphereMeasure_real_univ_pos (n := 3) (by norm_num)
  have h0 := sub_eq_zero.2 (sub_right_injective h)
  rw [← sub_smul] at h0
  rcases smul_eq_zero.1 h0 with h2 | h2
  · push_cast at h2
    nlinarith
  · rw [LinearEquiv.map_eq_zero_iff] at h2
    have h3 := congrArg (𝐞 0 * ·) h2
    simp only [mul_smul_comm, gen_mul_gen_self, mul_zero] at h3
    apply euclideanClifford_one_ne_zero (n := 3)
    calc (1 : EuclideanCliffordAlgebra 3) = (-1 / 2 : ℝ) • ((2 : ℝ) • -1) := by
          rw [smul_smul]; norm_num
      _ = 0 := by rw [h3, smul_zero]

end Printed

end CliffordAnalysis
