/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hardy.Cauchy
public import CliffordAnalysis.Hardy.PoissonCauchyKernel
public import CliffordAnalysis.Spherical.HilbertRieszCasimir
public import ClassicalAnalysis.Operator.DiagonalFunctionalCalculus

/-!
# The Hilbert transform on the unit sphere, the Cauchy transforms and the Szegő kernel

[BDeS09, §§3–7]: on `L²(S^{m−1}; Cl_{0,m})` the Hilbert transform of the paper is
`H = Π₊ − Π₋` (`sphereHilbert`), the negative of the Hilbert–Riesz transform of [DSS92, II.1.8.3]
(`sphereHilbert_eq_neg_hilbertRiesz`), and the Cauchy transforms are `C^± = ±½ + ½H`
(`sphereCauchyPlus`, `sphereCauchyMinus`). The paper defines `H` on smooth functions as a principal
value and extends it to `L²` by density; on `L²` it is the operator whose eigenspaces are the
Hardy spaces `H₂^± = M², M_{0,2}` [BDeS09, Theorem 4.1 (v), (6.5)], which is how it is defined here.

* `sphereCauchyPlus_eq_hardyProjection`, `sphereCauchyMinus_eq_neg_hardyOuterProjection` —
  `C⁺ = P`, `C⁻ = −P^⊥`: the Cauchy transforms are the Szegő projections [BDeS09, §4, p. 8].
* `sphereHilbert_sphereHilbert`, `norm_sphereHilbert`, `isSelfAdjoint_sphereHilbert` — `H² = 1`,
  `H` unitary and self-adjoint [BDeS09, Theorem 4.1 (iii)–(iv), p. 6].
* `mem_hardyL2_iff_sphereCauchy`, `mem_hardyOuterL2_iff_sphereCauchy` — the characterizations of
  `H₂^±` by `C^±` and `H` [BDeS09, Lemmas 4.2–4.3, p. 6].
* `cauchyTransform_boundaryValues` — the Cauchy integral of `f ∈ L²` is monogenic in `B^±`,
  vanishes at infinity, and has the radial `L²` boundary values `C^± f`, `m ≥ 3`
  [BDeS09, Theorem 4.1 (i)].
* `spherePosition_decomposition` — `f = P[f] − ζP[ζf]`, `H[f] = P[f] + ζP[ζf]`,
  `C⁻[f] = ζP[ζf]` [BDeS09, §5, pp. 10–11].
* `hasSum_sphereHilbert` — `H f = ∑ P_k f − ∑ Q_k f` [BDeS09, (6.5), p. 16].
* The kernels of §§4–5 as identities in `Cl_{0,m}`: the Garabedian kernel `L = ζS = E(x − ζ)`
  (`ι_mul_szegoKernel`), `P = S − Lx` (`algebraMap_poisson_eq_szego_sub`), `S + Lx = Q̄`
  (`szego_add_garabedian_mul`), `½P + ½Q̄ = C` (`half_poisson_add_half_conj`), their exterior forms,
  the Hermitean symmetry of `S` and `S(x, x) = (1 − |x|²)^{1−m}`, all without the factor `1/a_m`.
* `sphereMultiplierL2`, `sphereInteriorHilbert`, `sphereExteriorHilbert` — the interior and
  exterior Hilbert transforms `H^±` of §7, multipliers along `⨁̂ M_k ⊕ ⨁̂ ω M_k`, bounded, linear and
  self-adjoint for `m ≥ 2` [BDeS09, Definitions 7.1, 7.3, Propositions 7.2–7.4 (i), (iii)].

The paper's own statements: `Literature/BrackxDeSchepper2009HilbertTransformSphere.lean`.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace CliffordAnalysis

open ClassicalAnalysis

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)
local notation "ιₙ" => CliffordAlgebra.ι (euclideanQuadraticForm n)

/-! ## The Hilbert transform and the Cauchy transforms on `L²` -/

/-- **The Hilbert transform** `H = Π₊ − Π₋` on `L²(S^{n−1}; Cl_{0,n})` [BDeS09, (3.4), Theorem 4.1]:
`1` on the Hardy space `H₂⁺ = M²`, `−1` on `H₂⁻ = M_{0,2}`. -/
def sphereHilbert (n : ℕ) : CliffordSphereL2 n →L[ℝ] CliffordSphereL2 n :=
  hardyProjection n - hardyOuterProjection n

theorem sphereHilbert_apply (f : CliffordSphereL2 n) :
    sphereHilbert n f = hardyProjection n f - hardyOuterProjection n f :=
  rfl

/-- `H = −H_{DSS}`: the paper's Hilbert transform is the negative of the Hilbert–Riesz transform. -/
theorem sphereHilbert_eq_neg_hilbertRiesz (f : CliffordSphereL2 n) :
    sphereHilbert n f = -hilbertRiesz n f := by
  rw [sphereHilbert_apply, hilbertRiesz, sub_apply, neg_sub]

/-- **The Cauchy transform** `C⁺ = ½ + ½H` [BDeS09, §3, p. 5]. -/
def sphereCauchyPlus (n : ℕ) : CliffordSphereL2 n →L[ℝ] CliffordSphereL2 n :=
  (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ _ + sphereHilbert n)

/-- **The Cauchy transform** `C⁻ = −½ + ½H` [BDeS09, §3, p. 5]. -/
def sphereCauchyMinus (n : ℕ) : CliffordSphereL2 n →L[ℝ] CliffordSphereL2 n :=
  (1 / 2 : ℝ) • (-ContinuousLinearMap.id ℝ _ + sphereHilbert n)

theorem sphereCauchyPlus_apply (f : CliffordSphereL2 n) :
    sphereCauchyPlus n f = (1 / 2 : ℝ) • f + (1 / 2 : ℝ) • sphereHilbert n f := by
  simp [sphereCauchyPlus, smul_add]

theorem sphereCauchyMinus_apply (f : CliffordSphereL2 n) :
    sphereCauchyMinus n f = -((1 / 2 : ℝ) • f) + (1 / 2 : ℝ) • sphereHilbert n f := by
  simp [sphereCauchyMinus, smul_add]

/-- **`C⁺ = P`**, the Szegő projection onto `H₂⁺` [BDeS09, §4, p. 8]. -/
theorem sphereCauchyPlus_eq_hardyProjection (f : CliffordSphereL2 n) :
    sphereCauchyPlus n f = hardyProjection n f := by
  rw [sphereCauchyPlus_apply, sphereHilbert_apply,
    eq_sub_of_add_eq' (hardyProjection_add_hardyOuterProjection f)]
  module

/-- **`C⁻ = −P^⊥`** [BDeS09, §4, p. 8]. -/
theorem sphereCauchyMinus_eq_neg_hardyOuterProjection (f : CliffordSphereL2 n) :
    sphereCauchyMinus n f = -hardyOuterProjection n f := by
  rw [sphereCauchyMinus_apply, sphereHilbert_apply,
    eq_sub_of_add_eq (hardyProjection_add_hardyOuterProjection f)]
  module

/-- **`f = C⁺f − C⁻f` and `Hf = C⁺f + C⁻f`** [BDeS09, §3, p. 5; (4.1), p. 7]. -/
theorem sphereCauchyPlus_sub_sphereCauchyMinus (f : CliffordSphereL2 n) :
    f = sphereCauchyPlus n f - sphereCauchyMinus n f ∧
      sphereHilbert n f = sphereCauchyPlus n f + sphereCauchyMinus n f := by
  rw [sphereCauchyPlus_apply, sphereCauchyMinus_apply]
  constructor <;> module

/-- **`H² = 1`** [BDeS09, Theorem 4.1 (iv), p. 6]. -/
theorem sphereHilbert_sphereHilbert (f : CliffordSphereL2 n) :
    sphereHilbert n (sphereHilbert n f) = f := by
  rw [sphereHilbert_eq_neg_hilbertRiesz, sphereHilbert_eq_neg_hilbertRiesz, map_neg, neg_neg,
    hilbertRiesz_hilbertRiesz]

/-- `H` is onto [BDeS09, Theorem 4.1 (iii), p. 6]. -/
theorem sphereHilbert_surjective : Function.Surjective (sphereHilbert n) :=
  fun f => ⟨sphereHilbert n f, sphereHilbert_sphereHilbert f⟩

/-- **`H` is unitary**: `‖H f‖ = ‖f‖` [BDeS09, §4, p. 6]. -/
theorem norm_sphereHilbert (f : CliffordSphereL2 n) : ‖sphereHilbert n f‖ = ‖f‖ := by
  rw [sphereHilbert_eq_neg_hilbertRiesz, norm_neg, norm_hilbertRiesz]

/-- **`H* = H`** [BDeS09, §4, p. 6]. -/
theorem isSelfAdjoint_sphereHilbert : IsSelfAdjoint (sphereHilbert n) := by
  unfold sphereHilbert hardyOuterProjection hardyProjection
  have h1 := isSelfAdjoint_starProjection (hardyL2 n)
  have h2 := isSelfAdjoint_starProjection (hardyL2 n)ᗮ
  exact h1.sub h2

/-- `C⁺` as an operator is the Szegő projection `P`. -/
theorem sphereCauchyPlus_eq : sphereCauchyPlus n = hardyProjection n :=
  ContinuousLinearMap.ext sphereCauchyPlus_eq_hardyProjection

/-- `C⁻` as an operator is `−P^⊥`. -/
theorem sphereCauchyMinus_eq : sphereCauchyMinus n = -hardyOuterProjection n :=
  ContinuousLinearMap.ext sphereCauchyMinus_eq_neg_hardyOuterProjection

/-- **`H` is self-adjoint and unitary, and so are `C^±` self-adjoint** [BDeS09, §4, p. 6]. -/
theorem sphereHilbert_selfAdjoint_unitary :
    IsSelfAdjoint (sphereHilbert n) ∧ (∀ f, ‖sphereHilbert n f‖ = ‖f‖) ∧
      IsSelfAdjoint (sphereCauchyPlus n) ∧ IsSelfAdjoint (sphereCauchyMinus n) := by
  refine ⟨isSelfAdjoint_sphereHilbert, norm_sphereHilbert, ?_, ?_⟩
  · rw [sphereCauchyPlus_eq]; exact isSelfAdjoint_starProjection _
  · have h := isSelfAdjoint_starProjection (hardyL2 n)ᗮ
    rw [sphereCauchyMinus_eq]; exact h.neg

/-- **`C^±` map into `H₂^±`, with norm at most `1`** [BDeS09, Theorem 4.1 (ii), p. 5]. -/
theorem sphereCauchy_mem_hardy (f : CliffordSphereL2 n) :
    sphereCauchyPlus n f ∈ hardyL2 n ∧ sphereCauchyMinus n f ∈ hardyOuterL2 n ∧
      ‖sphereCauchyPlus n f‖ ≤ ‖f‖ ∧ ‖sphereCauchyMinus n f‖ ≤ ‖f‖ := by
  rw [sphereCauchyPlus_eq_hardyProjection, sphereCauchyMinus_eq_neg_hardyOuterProjection, norm_neg]
  refine ⟨Submodule.starProjection_apply_mem _ _, ?_, Submodule.norm_starProjection_apply_le _ _,
    Submodule.norm_starProjection_apply_le _ _⟩
  rw [← orthogonal_hardyL2]
  exact Submodule.neg_mem _ (Submodule.starProjection_apply_mem _ _)

/-- **`H` is onto and `H² = 1`** [BDeS09, Theorem 4.1 (iii)–(iv), p. 6]. -/
theorem sphereHilbert_surjective_involutive :
    Function.Surjective (sphereHilbert n) ∧ ∀ f, sphereHilbert n (sphereHilbert n f) = f :=
  ⟨sphereHilbert_surjective, sphereHilbert_sphereHilbert⟩

theorem sub_sub_eq_iff {E : Type*} [AddCommGroup E] [Module ℝ E] (a f : E) :
    a - (f - a) = f ↔ a = f := by
  rw [← sub_eq_zero, show a - (f - a) - f = (2 : ℝ) • (a - f) by module, smul_eq_zero,
    sub_eq_zero, or_iff_right two_ne_zero]

theorem sub_sub_eq_neg_iff {E : Type*} [AddCommGroup E] [Module ℝ E] (a f : E) :
    a - (f - a) = -f ↔ a = 0 := by
  rw [← sub_eq_zero, show a - (f - a) - -f = (2 : ℝ) • a by module, smul_eq_zero,
    or_iff_right two_ne_zero]

/-- **`H₂⁺` is the eigenspace of `H` for `1`** [BDeS09, Theorem 4.1 (v), p. 6]. -/
theorem sphereHilbert_eq_self_iff {f : CliffordSphereL2 n} :
    sphereHilbert n f = f ↔ f ∈ hardyL2 n := by
  rw [sphereHilbert_apply, eq_sub_of_add_eq' (hardyProjection_add_hardyOuterProjection f)]
  exact (sub_sub_eq_iff _ _).trans Submodule.starProjection_eq_self_iff

/-- **`H₂⁻` is the eigenspace of `H` for `−1`** [BDeS09, Theorem 4.1 (v), p. 6]. -/
theorem sphereHilbert_eq_neg_iff {f : CliffordSphereL2 n} :
    sphereHilbert n f = -f ↔ f ∈ hardyOuterL2 n := by
  rw [sphereHilbert_apply, eq_sub_of_add_eq' (hardyProjection_add_hardyOuterProjection f),
    ← orthogonal_hardyL2]
  exact (sub_sub_eq_neg_iff _ _).trans (Submodule.starProjection_apply_eq_zero_iff _)

/-- **`H₂^±` are the eigenspaces of `H` for `±1`** [BDeS09, Theorem 4.1 (v), p. 6]. -/
theorem sphereHilbert_eigenspaces :
    (∀ f : CliffordSphereL2 n, sphereHilbert n f = f ↔ f ∈ hardyL2 n) ∧
      ∀ f : CliffordSphereL2 n, sphereHilbert n f = -f ↔ f ∈ hardyOuterL2 n :=
  ⟨fun _ => sphereHilbert_eq_self_iff, fun _ => sphereHilbert_eq_neg_iff⟩

/-- **The Cauchy transforms are the Szegő projections**: `C⁺ = P`, `C⁻ = −P^⊥`
[BDeS09, §4, p. 8]. -/
theorem sphereCauchy_eq_szegoProjections :
    sphereCauchyPlus n = (hardyL2 n).starProjection ∧
      sphereCauchyMinus n = -(hardyL2 n)ᗮ.starProjection :=
  ⟨sphereCauchyPlus_eq, sphereCauchyMinus_eq⟩

/-- **[BDeS09, Lemma 4.2]**: `g ∈ H₂⁺` iff `C⁺g = g`, iff `C⁻g = 0`, iff `Hg = g`. -/
theorem mem_hardyL2_iff_sphereCauchy {g : CliffordSphereL2 n} :
    (g ∈ hardyL2 n ↔ sphereCauchyPlus n g = g) ∧ (g ∈ hardyL2 n ↔ sphereCauchyMinus n g = 0) ∧
      (g ∈ hardyL2 n ↔ sphereHilbert n g = g) := by
  refine ⟨?_, ?_, sphereHilbert_eq_self_iff.symm⟩
  · rw [sphereCauchyPlus_eq_hardyProjection]
    exact Submodule.starProjection_eq_self_iff.symm
  · rw [sphereCauchyMinus_eq_neg_hardyOuterProjection, neg_eq_zero]
    change _ ↔ (hardyL2 n)ᗮ.starProjection g = 0
    rw [Submodule.starProjection_apply_eq_zero_iff, Submodule.orthogonal_orthogonal]

/-- **[BDeS09, Lemma 4.3]**: `h ∈ H₂⁻` iff `C⁻h = −h`, iff `C⁺h = 0`, iff `Hh = −h`. -/
theorem mem_hardyOuterL2_iff_sphereCauchy {h : CliffordSphereL2 n} :
    (h ∈ hardyOuterL2 n ↔ sphereCauchyMinus n h = -h) ∧
      (h ∈ hardyOuterL2 n ↔ sphereCauchyPlus n h = 0) ∧
      (h ∈ hardyOuterL2 n ↔ sphereHilbert n h = -h) := by
  refine ⟨?_, ?_, sphereHilbert_eq_neg_iff.symm⟩
  · rw [sphereCauchyMinus_eq_neg_hardyOuterProjection, neg_inj, ← orthogonal_hardyL2]
    exact Submodule.starProjection_eq_self_iff.symm
  · rw [sphereCauchyPlus_eq_hardyProjection, ← orthogonal_hardyL2]
    exact (Submodule.starProjection_apply_eq_zero_iff _).symm

/-- **[BDeS09, Proposition 4.4]**: `H₂⁺ᗮ = H₂⁻` and `H₂⁻ᗮ = H₂⁺`. -/
theorem orthogonal_hardyL2_and_hardyOuterL2 :
    (hardyL2 n)ᗮ = hardyOuterL2 n ∧ (hardyOuterL2 n)ᗮ = hardyL2 n := by
  refine ⟨orthogonal_hardyL2, ?_⟩
  rw [← orthogonal_hardyL2, Submodule.orthogonal_orthogonal]

/-- **`H₂⁺ᗮ = ζ H₂⁺ = H₂⁻`** [BDeS09, §4 (iv), p. 10]. -/
theorem orthogonal_hardyL2_eq_map_spherePosition :
    (hardyL2 n)ᗮ = (hardyL2 n).map
        ((spherePositionL2 n).toLinearEquiv : CliffordSphereL2 n →ₗ[ℝ] CliffordSphereL2 n) ∧
      (hardyL2 n).map
        ((spherePositionL2 n).toLinearEquiv : CliffordSphereL2 n →ₗ[ℝ] CliffordSphereL2 n) =
        hardyOuterL2 n := by
  rw [map_spherePositionL2_hardyL2, orthogonal_hardyL2]
  exact ⟨rfl, rfl⟩

/-! ## The Cauchy integral and its boundary values -/

/-- **[BDeS09, Theorem 4.1 (i)]**, `n ≥ 3`: the Cauchy integral of `f ∈ L²` is monogenic in the ball,
monogenic outside it and vanishing at infinity, and its traces on the spheres `|x| = r` converge in
`L²` to `C⁺ f = ½f + ½Hf` as `r → 1⁻` and to `C⁻ f = −½f + ½Hf` as `r → 1⁺` (`exists_tendsto_cauchyTransform`). -/
theorem cauchyTransform_boundaryValues (hn : 3 ≤ n) (f : CliffordSphereL2 n) :
    (CliffordContDiffOn 2 (cauchyTransform n f) {y | euclideanNorm y < 1} ∧
      Set.EqOn (smoothDirac (cauchyTransform n f)) 0 {y | euclideanNorm y < 1}) ∧
    (CliffordContDiffOn 2 (cauchyTransform n f) {y | 1 < euclideanNorm y} ∧
      Set.EqOn (smoothDirac (cauchyTransform n f)) 0 {y | 1 < euclideanNorm y} ∧
      Tendsto (cliffordCoordinates (cauchyTransform n f)) (Filter.cocompact _) (𝓝 0)) ∧
    (∃ F : ℝ → C(unitSphere n, EuclideanCliffordCoordinates n),
      (∀ r, 0 < r → r < 1 → ∀ ω : unitSphere n, F r ω = euclideanCliffordCoordinateEquiv n
        (cauchyTransform n f (euclideanSpaceEquiv n (r • (ω : 𝔼))))) ∧
      Tendsto (fun r => sphereContinuousL2 n (F r)) (𝓝[<] 1) (𝓝 (sphereCauchyPlus n f))) ∧
    (∃ F : ℝ → C(unitSphere n, EuclideanCliffordCoordinates n),
      (∀ r, 1 < r → ∀ ω : unitSphere n, F r ω = euclideanCliffordCoordinateEquiv n
        (cauchyTransform n f (euclideanSpaceEquiv n (r • (ω : 𝔼))))) ∧
      Tendsto (fun r => sphereContinuousL2 n (F r)) (𝓝[>] 1) (𝓝 (sphereCauchyMinus n f))) := by
  obtain ⟨⟨F, hF, hFl⟩, ⟨G, hG, hGl⟩, -⟩ := exists_tendsto_cauchyTransform hn f
  refine ⟨cauchyTransform_monogenic_ball hn f, cauchyTransform_monogenic_outer hn f,
    ⟨F, fun r h0 h1 ω => by rw [hF r h0 h1 ω, cauchyTransform_smul], ?_⟩,
    ⟨G, fun r h1 ω => by rw [hG r h1 ω, cauchyTransform_smul], ?_⟩⟩
  · rw [sphereCauchyPlus_eq_hardyProjection]; exact hFl
  · rw [sphereCauchyMinus_eq_neg_hardyOuterProjection]; exact hGl

/-- **`C[f] = C[P f]` in the ball** [BDeS09, §4, p. 8], `n ≥ 3`: the Szegő kernel reproduces the Szegő
projection. -/
theorem cauchyTransform_sphereCauchyPlus (hn : 3 ≤ n) (f : CliffordSphereL2 n)
    {x : EuclideanPoint n} (hx : euclideanNorm x < 1) :
    cauchyTransform n (sphereCauchyPlus n f) x = cauchyTransform n f x := by
  obtain ⟨ω, r, hr0, hrx, rfl⟩ := exists_eq_euclideanSpaceEquiv_smul (by omega) x
  have hr : |r| < 1 := by rw [abs_of_nonneg hr0, hrx]; exact hx
  rw [sphereCauchyPlus_eq_hardyProjection, cauchyTransform_smul, cauchyTransform_smul,
    sphereIntegral_cauchyKernel_mul_hardyProjection hn f ω hr]

/-! ## The decomposition through `ζ` -/

/-- `P^⊥ f = −ζ P[ζ f]`. -/
theorem hardyOuterProjection_eq_neg_spherePosition (f : CliffordSphereL2 n) :
    hardyOuterProjection n f =
      -spherePositionL2 n (hardyProjection n (spherePositionL2 n f)) := by
  have h := hardyOuterProjection_spherePositionL2 (spherePositionL2 n f)
  rw [spherePositionL2_spherePositionL2, map_neg] at h
  rw [← h, neg_neg]

/-- `P f = −ζ P^⊥[ζ f]`. -/
theorem hardyProjection_eq_neg_spherePosition (f : CliffordSphereL2 n) :
    hardyProjection n f =
      -spherePositionL2 n (hardyOuterProjection n (spherePositionL2 n f)) := by
  have h := hardyProjection_spherePositionL2 (spherePositionL2 n f)
  rw [spherePositionL2_spherePositionL2, map_neg] at h
  rw [← h, neg_neg]

/-- **[BDeS09, §5, pp. 10–11]**: `f = P[f] − ζP[ζf] = −ζP^⊥[ζf] + P^⊥[f]`,
`H[f] = P[f] + ζP[ζf] = −ζP^⊥[ζf] − P^⊥[f]`, `C⁺[f] = −ζP^⊥[ζf]` and `C⁻[f] = ζP[ζf]`. -/
theorem spherePosition_decomposition (f : CliffordSphereL2 n) :
    f = hardyProjection n f - spherePositionL2 n (hardyProjection n (spherePositionL2 n f)) ∧
    f = -spherePositionL2 n (hardyOuterProjection n (spherePositionL2 n f)) +
      hardyOuterProjection n f ∧
    sphereHilbert n f =
      hardyProjection n f + spherePositionL2 n (hardyProjection n (spherePositionL2 n f)) ∧
    sphereHilbert n f =
      -spherePositionL2 n (hardyOuterProjection n (spherePositionL2 n f)) -
        hardyOuterProjection n f ∧
    sphereCauchyPlus n f = -spherePositionL2 n (hardyOuterProjection n (spherePositionL2 n f)) ∧
    sphereCauchyMinus n f = spherePositionL2 n (hardyProjection n (spherePositionL2 n f)) := by
  have hf := (hardyProjection_add_hardyOuterProjection f).symm
  have h1 := hardyOuterProjection_eq_neg_spherePosition f
  have h2 := hardyProjection_eq_neg_spherePosition f
  rw [sphereCauchyPlus_eq_hardyProjection, sphereCauchyMinus_eq_neg_hardyOuterProjection,
    sphereHilbert_apply]
  refine ⟨?_, ?_, ?_, ?_, h2, ?_⟩
  · conv_lhs => rw [hf]
    rw [h1, sub_eq_add_neg]
  · conv_lhs => rw [hf]
    rw [h2]
  · rw [h1, sub_neg_eq_add]
  · rw [h2]
  · rw [h1, neg_neg]

/-- **[BDeS09, (6.5), p. 16]**: `H[f] = ∑ₖ P_k[f] − ∑ₖ Q_k[f]` along
`L² = ⨁̂ M_k ⊕ ⨁̂ ω M_k`. -/
theorem hasSum_sphereHilbert (f : CliffordSphereL2 n) :
    HasSum (fun i : ℕ ⊕ ℕ => Sum.elim (fun k => (sphericalDiracPiece n (.inl k)).starProjection f)
      (fun k => -(sphericalDiracPiece n (.inr k)).starProjection f) i) (sphereHilbert n f) := by
  have h := hasSum_starProjection_of_isHilbertSum (sphericalDiracPiece_isHilbertSum (n := n))
    (sphereHilbert n f)
  convert h using 1
  funext i
  cases i <;>
    simp [sphereHilbert_eq_neg_hilbertRiesz, starProjection_sphericalDiracPiece_hilbertRiesz,
      hilbertRieszSign]

/-! ## Constants and the normal `ζ` -/

/-- The constant `a` on the sphere is a spherical monogenic of degree `0`. -/
theorem sphereRestrictL2_ofClifford_mem (a : EuclideanCliffordAlgebra n) :
    sphereRestrictL2 n (CliffordPolynomial.ofClifford a) ∈ sphericalMonogenicL2 n 0 :=
  ⟨_, (mem_homogeneousMonogenicSubmodule _).2
    ⟨CliffordPolynomial.ofClifford_mem_degree_zero a, polynomialDirac_ofClifford a⟩, rfl⟩

/-- The constant function `1` on the sphere is not `0` in `L²`, `n ≥ 1`. -/
theorem sphereRestrictL2_one_ne_zero (hn : 1 ≤ n) :
    sphereRestrictL2 n (CliffordPolynomial.ofClifford 1) ≠ 0 := by
  intro h
  have h' := sphereRestrict_eq_of_sphereRestrictL2_eq
    (P := CliffordPolynomial.ofClifford (1 : EuclideanCliffordAlgebra n)) (Q := 0)
    (by rw [h, map_zero])
  rw [map_zero] at h'
  have h0 := eq_zero_of_sphereRestrict_eq_zero (by omega)
    (CliffordPolynomial.ofClifford_mem_degree_zero 1) h'
  have h1 := congrFun (congrArg (cliffordPolynomialRealize n) h0) 0
  simp [CliffordPolynomial.ofClifford, cliffordPolynomialRealize_tmul] at h1

/-- The unit normal `ω = ζ · 1` lies in the piece `ω M₀`. -/
theorem spherePositionL2_one_mem :
    spherePositionL2 n (sphereRestrictL2 n (CliffordPolynomial.ofClifford 1)) ∈
      sphericalDiracPiece n (.inr 0) := by
  change _ ∈ sphericalMonogenicPositionL2 n 0
  rw [← map_spherePositionL2_sphericalMonogenicL2]
  exact ⟨_, sphereRestrictL2_ofClifford_mem 1, rfl⟩

/-- **[BDeS09, §4, pp. 6, 9]**: the constant `1` lies in `H₂⁺`, `H[1] = C⁺[1] = 1`, `C⁻[1] = 0`; the
normal `ζ` lies in `H₂⁻`, `C⁺[−ζ] = 0`, `C⁻[−ζ] = ζ` and `H[−ζ] = ζ`. -/
theorem sphereHilbert_one_normal {one : CliffordSphereL2 n}
    (hone : one = sphereRestrictL2 n (CliffordPolynomial.ofClifford 1)) :
    one ∈ hardyL2 n ∧ sphereHilbert n one = one ∧ sphereCauchyPlus n one = one ∧
      sphereCauchyMinus n one = 0 ∧
      spherePositionL2 n one ∈ hardyOuterL2 n ∧
      sphereCauchyPlus n (-spherePositionL2 n one) = 0 ∧
      sphereCauchyMinus n (-spherePositionL2 n one) = spherePositionL2 n one ∧
      sphereHilbert n (-spherePositionL2 n one) = spherePositionL2 n one := by
  have h1 : one ∈ hardyL2 n := by
    rw [hone]; exact sphericalMonogenicL2_le_hardyL2 0 (sphereRestrictL2_ofClifford_mem 1)
  have hζ : spherePositionL2 n one ∈ hardyOuterL2 n := by
    rw [← map_spherePositionL2_hardyL2]; exact ⟨one, h1, rfl⟩
  have hζ' : -spherePositionL2 n one ∈ hardyOuterL2 n := Submodule.neg_mem _ hζ
  obtain ⟨hp1, hm1, hH1⟩ := mem_hardyL2_iff_sphereCauchy (g := one)
  obtain ⟨hm2, hp2, hH2⟩ := mem_hardyOuterL2_iff_sphereCauchy (h := -spherePositionL2 n one)
  refine ⟨h1, hH1.1 h1, hp1.1 h1, hm1.1 h1, hζ, hp2.1 hζ', ?_, ?_⟩
  · rw [hm2.1 hζ', neg_neg]
  · rw [hH2.1 hζ', neg_neg]

/-! ## The Szegő, Garabedian, Poisson and conjugate Poisson kernels -/

/-- `x² = −|x|²` with `|x|² = euclideanNormSq x`. -/
theorem ι_mul_ι_self_eq_neg_normSq (x : EuclideanPoint n) :
    ιₙ x * ιₙ x = -(euclideanNormSq x) • (1 : EuclideanCliffordAlgebra n) := by
  rw [CliffordAlgebra.ι_sq_scalar, Algebra.algebraMap_eq_smul_one]
  congr 1
  simp only [euclideanQuadraticForm, QuadraticMap.weightedSumSquares_apply, smul_eq_mul,
    euclideanNormSq, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **The Cauchy kernel on the sphere** [BDeS09, §3, p. 3]: `(x − ζ) ζ = 1 + x ζ` for `|ζ| = 1`. -/
theorem ι_sub_mul_ι_of_normSq_eq_one {ζ : EuclideanPoint n} (hζ : euclideanNormSq ζ = 1)
    (x : EuclideanPoint n) : ιₙ (x - ζ) * ιₙ ζ = 1 + ιₙ x * ιₙ ζ := by
  rw [map_sub, sub_mul, ι_mul_ι_self_of_euclideanNormSq_eq_one hζ, sub_neg_eq_add, add_comm]

/-- **The Garabedian kernel** [BDeS09, §4 (v), p. 10]: `L(ζ, x) = ζ S(ζ, x) = (ζ − x)/|ζ − x|ᵐ`,
`S(ζ, x) = (1 + ζx)/|ζ − x|ᵐ`, for `|ζ| = 1`. -/
theorem ι_mul_szegoKernel {ζ : EuclideanPoint n} (hζ : euclideanNormSq ζ = 1)
    (x : EuclideanPoint n) :
    ιₙ ζ * ((euclideanNorm (ζ - x) ^ n)⁻¹ • (1 + ιₙ ζ * ιₙ x)) =
      (euclideanNorm (ζ - x) ^ n)⁻¹ • ιₙ (ζ - x) := by
  rw [mul_smul_comm, mul_add, mul_one, ← mul_assoc, ι_mul_ι_self_of_euclideanNormSq_eq_one hζ,
    neg_one_mul, ← sub_eq_add_neg, ← map_sub]

/-- The anti-symmetry of the extended Garabedian kernel, `L(y, x) = −L(x, y)` [BDeS09, §4 (v), p. 10]. -/
theorem garabedianKernel_antisymm (x y : EuclideanPoint n) :
    (euclideanNorm (y - x) ^ n)⁻¹ • ιₙ (y - x) = -((euclideanNorm (x - y) ^ n)⁻¹ • ιₙ (x - y)) := by
  rw [euclideanNorm_sub_comm y x, ← smul_neg, ← map_neg, neg_sub]

/-- **`P(x, ζ) = S(ζ, x) − L(ζ, x) x`** [BDeS09, §5, p. 12], for every `ζ`, not only `|ζ| = 1`. -/
theorem algebraMap_poisson_eq_szego_sub (ζ x : EuclideanPoint n) :
    algebraMap ℝ (EuclideanCliffordAlgebra n)
        ((1 - euclideanNormSq x) / euclideanNorm (ζ - x) ^ n) =
      (euclideanNorm (ζ - x) ^ n)⁻¹ • (1 + ιₙ ζ * ιₙ x) -
        ((euclideanNorm (ζ - x) ^ n)⁻¹ • ιₙ (ζ - x)) * ιₙ x := by
  rw [smul_mul_assoc, map_sub, sub_mul, ι_mul_ι_self_eq_neg_normSq,
    Algebra.algebraMap_eq_smul_one, div_eq_mul_inv]
  module

/-- **`S(ζ, x) + L(ζ, x) x = Q̄(x, ζ)`** [BDeS09, §5, p. 12], `Q(x, ζ) = (1 − x² + 2xζ)/|ζ − x|ᵐ`,
for every `ζ`. -/
theorem szego_add_garabedian_mul (ζ x : EuclideanPoint n) :
    (euclideanNorm (ζ - x) ^ n)⁻¹ • (1 + ιₙ ζ * ιₙ x) +
        ((euclideanNorm (ζ - x) ^ n)⁻¹ • ιₙ (ζ - x)) * ιₙ x =
      cliffordConj ((euclideanNorm (ζ - x) ^ n)⁻¹ •
        (1 - ιₙ x * ιₙ x + (2 : ℝ) • (ιₙ x * ιₙ ζ))) := by
  simp only [map_smul, map_add, map_sub, cliffordConj_one, cliffordConj_mul, cliffordConj_ι,
    neg_mul_neg, smul_mul_assoc, sub_mul]
  module

/-- **`½ P(x, ζ) + ½ Q̄(x, ζ) = C(ζ, x)`** [BDeS09, §5, p. 13], for every `ζ`. -/
theorem half_poisson_add_half_conj (ζ x : EuclideanPoint n) :
    (1 / 2 : ℝ) • algebraMap ℝ (EuclideanCliffordAlgebra n)
        ((1 - euclideanNormSq x) / euclideanNorm (ζ - x) ^ n) +
      (1 / 2 : ℝ) • cliffordConj ((euclideanNorm (ζ - x) ^ n)⁻¹ •
        (1 - ιₙ x * ιₙ x + (2 : ℝ) • (ιₙ x * ιₙ ζ))) =
      (euclideanNorm (ζ - x) ^ n)⁻¹ • (1 + ιₙ ζ * ιₙ x) := by
  rw [← szego_add_garabedian_mul, algebraMap_poisson_eq_szego_sub]
  module

/-- **Outside the ball** [BDeS09, §5, p. 13]: `ζ C(ζ, x) x − C(ζ, x) = −P(x, ζ)` and
`ζ C(ζ, x) x + C(ζ, x) = Q̄(x, ζ)`, with `|1 + ζx| = |ζ − x|`, for `|ζ| = 1`. -/
theorem exterior_kernels {ζ : EuclideanPoint n} (hζ : euclideanNormSq ζ = 1) (x : EuclideanPoint n) :
    ιₙ ζ * ((euclideanNorm (ζ - x) ^ n)⁻¹ • (1 + ιₙ ζ * ιₙ x)) * ιₙ x -
        (euclideanNorm (ζ - x) ^ n)⁻¹ • (1 + ιₙ ζ * ιₙ x) =
      -algebraMap ℝ (EuclideanCliffordAlgebra n)
        ((1 - euclideanNormSq x) / euclideanNorm (ζ - x) ^ n) ∧
    ιₙ ζ * ((euclideanNorm (ζ - x) ^ n)⁻¹ • (1 + ιₙ ζ * ιₙ x)) * ιₙ x +
        (euclideanNorm (ζ - x) ^ n)⁻¹ • (1 + ιₙ ζ * ιₙ x) =
      cliffordConj ((euclideanNorm (ζ - x) ^ n)⁻¹ •
        (1 - ιₙ x * ιₙ x + (2 : ℝ) • (ιₙ x * ιₙ ζ))) := by
  rw [ι_mul_szegoKernel hζ, ← szego_add_garabedian_mul, algebraMap_poisson_eq_szego_sub]
  constructor <;> module

/-- **The Hermitean symmetry of the Szegő kernel** [BDeS09, §4, p. 8]:
`S(y, x)‾ = S(x, y)` with `S(y, x) = (1 + yx)/|y − x|ᵐ`. -/
theorem cliffordConj_szegoKernel (x y : EuclideanPoint n) :
    cliffordConj ((euclideanNorm (y - x) ^ n)⁻¹ • (1 + ιₙ y * ιₙ x)) =
      (euclideanNorm (x - y) ^ n)⁻¹ • (1 + ιₙ x * ιₙ y) := by
  rw [map_smul, map_add, cliffordConj_one, cliffordConj_mul, cliffordConj_ι, cliffordConj_ι,
    neg_mul_neg, euclideanNorm_sub_comm]

/-- **`S(x, x) = (1 − |x|²)^{1−m}`** [BDeS09, §4, p. 8], for `|x| < 1`, `n ≥ 1`, with
`|1 + x x| = 1 − |x|²`. -/
theorem szegoKernel_self (hn : 1 ≤ n) {x : EuclideanPoint n} (hx : euclideanNormSq x < 1) :
    ((1 - euclideanNormSq x) ^ n)⁻¹ • (1 + ιₙ x * ιₙ x) =
      algebraMap ℝ (EuclideanCliffordAlgebra n) (1 / (1 - euclideanNormSq x) ^ (n - 1)) := by
  have hs : 0 < 1 - euclideanNormSq x := by linarith
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [ι_mul_ι_self_eq_neg_normSq, Algebra.algebraMap_eq_smul_one, Nat.add_sub_cancel,
    show (1 : EuclideanCliffordAlgebra (k + 1)) + -euclideanNormSq x • 1 =
      (1 - euclideanNormSq x) • (1 : EuclideanCliffordAlgebra (k + 1)) by module, smul_smul]
  congr 1
  rw [pow_succ]
  field_simp

/-! ## The interior and exterior Hilbert transforms -/

/-- **A multiplier along `L² = ⨁̂ M_k ⊕ ⨁̂ ω M_k`**: `f ↦ ∑ᵢ νᵢ Pᵢ f`. -/
def sphereMultiplierL2 (ν : ℕ ⊕ ℕ → ℝ) (f : CliffordSphereL2 n) : CliffordSphereL2 n :=
  ∑' i, ν i • (sphericalDiracPiece n i).starProjection f

theorem abs_clamp_le {C : ℝ} (hC : 0 ≤ C) (t : ℝ) : |max (-C) (min C t)| ≤ C :=
  abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

theorem sphereMultiplierL2_eq_diagonalCalc {ν : ℕ ⊕ ℕ → ℝ} {C : ℝ} (hν : ∀ i, |ν i| ≤ C)
    (f : CliffordSphereL2 n) :
    sphereMultiplierL2 ν f =
      diagonalCalc (sphericalDiracPiece n) ν (fun t => max (-C) (min C t)) f := by
  refine tsum_congr fun i => ?_
  simp only [calcTerm]
  rw [min_eq_right (abs_le.1 (hν i)).2, max_eq_right (abs_le.1 (hν i)).1]

section Multiplier

variable {ν : ℕ ⊕ ℕ → ℝ} {C : ℝ}

theorem hasSum_sphereMultiplierL2 (hν : ∀ i, |ν i| ≤ C) (f : CliffordSphereL2 n) :
    HasSum (fun i => ν i • (sphericalDiracPiece n i).starProjection f) (sphereMultiplierL2 ν f) := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (hν (.inl 0))
  rw [sphereMultiplierL2_eq_diagonalCalc hν]
  convert hasSum_diagonalCalc sphericalDiracPiece_isHilbertSum ν (abs_clamp_le hC) f using 1
  funext i
  simp only [calcTerm]
  rw [min_eq_right (abs_le.1 (hν i)).2, max_eq_right (abs_le.1 (hν i)).1]

/-- `Pⱼ (T f) = νⱼ Pⱼ f`. -/
theorem starProjection_sphereMultiplierL2 (hν : ∀ i, |ν i| ≤ C) (f : CliffordSphereL2 n)
    (j : ℕ ⊕ ℕ) :
    (sphericalDiracPiece n j).starProjection (sphereMultiplierL2 ν f) =
      ν j • (sphericalDiracPiece n j).starProjection f :=
  starProjection_eq_of_hasSum sphericalDiracPiece_isHilbertSum.OrthogonalFamily
    (fun _ => Submodule.smul_mem _ _ (Submodule.starProjection_apply_mem _ _))
    (hasSum_sphereMultiplierL2 hν f) j

/-- **A bounded multiplier is a bounded, linear, self-adjoint operator**: `‖T f‖ ≤ C ‖f‖`,
`⟪T f, g⟫ = ⟪f, T g⟫`. -/
theorem sphereMultiplierL2_bounded_selfAdjoint (hν : ∀ i, |ν i| ≤ C) :
    (∀ f g : CliffordSphereL2 n, sphereMultiplierL2 ν (f + g) =
      sphereMultiplierL2 ν f + sphereMultiplierL2 ν g) ∧
    (∀ (c : ℝ) (f : CliffordSphereL2 n), sphereMultiplierL2 ν (c • f) =
      c • sphereMultiplierL2 ν f) ∧
    (∀ f : CliffordSphereL2 n, ‖sphereMultiplierL2 ν f‖ ≤ C * ‖f‖) ∧
    (∀ f g : CliffordSphereL2 n,
      inner ℝ (sphereMultiplierL2 ν f) g = inner ℝ f (sphereMultiplierL2 ν g)) := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (hν (.inl 0))
  have hH := sphericalDiracPiece_isHilbertSum (n := n)
  refine ⟨fun f g => eq_of_starProjection_eq hH fun j => ?_,
    fun c f => eq_of_starProjection_eq hH fun j => ?_, fun f => ?_, fun f g => ?_⟩
  · rw [map_add, starProjection_sphereMultiplierL2 hν, starProjection_sphereMultiplierL2 hν,
      starProjection_sphereMultiplierL2 hν, map_add, smul_add]
  · rw [map_smul, starProjection_sphereMultiplierL2 hν, starProjection_sphereMultiplierL2 hν,
      map_smul, smul_comm]
  · rw [sphereMultiplierL2_eq_diagonalCalc hν]
    exact norm_diagonalCalc_le hH ν (abs_clamp_le hC) f
  · rw [sphereMultiplierL2_eq_diagonalCalc hν, sphereMultiplierL2_eq_diagonalCalc hν]
    exact inner_diagonalCalc_left hH ν (abs_clamp_le hC) f g

/-- `T f = νⱼ f` for `f` in the piece `j`. -/
theorem sphereMultiplierL2_of_mem (hν : ∀ i, |ν i| ≤ C) {j : ℕ ⊕ ℕ} {f : CliffordSphereL2 n}
    (hf : f ∈ sphericalDiracPiece n j) : sphereMultiplierL2 ν f = ν j • f := by
  have hH := sphericalDiracPiece_isHilbertSum (n := n)
  refine eq_of_starProjection_eq hH fun i => ?_
  rw [starProjection_sphereMultiplierL2 hν, map_smul]
  by_cases hij : i = j
  · subst hij
    rw [Submodule.starProjection_eq_self_iff.2 hf]
  · rw [starProjection_eq_zero_of_mem hH.OrthogonalFamily (Ne.symm hij) hf]
    simp only [smul_zero]

end Multiplier

/-- An `L²` function without components in the `ω M_k` lies in `H₂⁺ = M²`. -/
theorem mem_hardyL2_of_forall_inr {g : CliffordSphereL2 n}
    (h : ∀ k, (sphericalDiracPiece n (.inr k)).starProjection g = 0) : g ∈ hardyL2 n := by
  refine isClosed_hardyL2.mem_of_tendsto
    (hasSum_starProjection_of_isHilbertSum sphericalDiracPiece_isHilbertSum g)
    (Eventually.of_forall fun s => Submodule.sum_mem _ fun i _ => ?_)
  cases i with
  | inl k => exact sphericalMonogenicL2_le_hardyL2 k (Submodule.starProjection_apply_mem _ _)
  | inr k => rw [h k]; exact Submodule.zero_mem _

/-- An `L²` function without components in the `M_k` lies in `H₂⁻ = M_{0,2}`. -/
theorem mem_hardyOuterL2_of_forall_inl {g : CliffordSphereL2 n}
    (h : ∀ k, (sphericalDiracPiece n (.inl k)).starProjection g = 0) : g ∈ hardyOuterL2 n := by
  refine isClosed_hardyOuterL2.mem_of_tendsto
    (hasSum_starProjection_of_isHilbertSum sphericalDiracPiece_isHilbertSum g)
    (Eventually.of_forall fun s => Submodule.sum_mem _ fun i _ => ?_)
  cases i with
  | inl k => rw [h k]; exact Submodule.zero_mem _
  | inr k =>
    exact sphericalMonogenicPositionL2_le_hardyOuterL2 k (Submodule.starProjection_apply_mem _ _)

/-- The multipliers of the interior Hilbert transform: `k/(n + k − 2)` on `M_k`, `−1` on `ω M_k`. -/
def sphereInteriorHilbertCoeff (n : ℕ) : ℕ ⊕ ℕ → ℝ
  | .inl k => (k : ℝ) / ((n : ℝ) + k - 2)
  | .inr _ => -1

/-- The multipliers of the exterior Hilbert transform: `−1` on `M_k`, `(n + j − 1)/(j + 1)` on
`ω M_j`. -/
def sphereExteriorHilbertCoeff (n : ℕ) : ℕ ⊕ ℕ → ℝ
  | .inl _ => -1
  | .inr j => ((n : ℝ) + j - 1) / ((j : ℝ) + 1)

/-- **The interior Hilbert transform** `H⁺[f] = ∑_{k≥1} (k/(m + k − 2)) P_k[f] − Q_{k−1}[f]`
[BDeS09, Definition 7.1, (7.1), p. 20]. -/
def sphereInteriorHilbert (n : ℕ) (f : CliffordSphereL2 n) : CliffordSphereL2 n :=
  sphereMultiplierL2 (sphereInteriorHilbertCoeff n) f

/-- **The exterior Hilbert transform** `H⁻[f] = −P₀[f] + ∑_{k≥1} −P_k[f] + ((m + k − 2)/k) Q_{k−1}[f]`
[BDeS09, Definition 7.3, (7.2), p. 21]. -/
def sphereExteriorHilbert (n : ℕ) (f : CliffordSphereL2 n) : CliffordSphereL2 n :=
  sphereMultiplierL2 (sphereExteriorHilbertCoeff n) f

theorem abs_sphereInteriorHilbertCoeff_le (hn : 2 ≤ n) (i : ℕ ⊕ ℕ) :
    |sphereInteriorHilbertCoeff n i| ≤ 1 := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  cases i with
  | inl k =>
    have hk : (0 : ℝ) ≤ k := k.cast_nonneg
    simp only [sphereInteriorHilbertCoeff]
    rw [abs_of_nonneg (div_nonneg hk (by linarith))]
    exact div_le_one_of_le₀ (by linarith) (by linarith)
  | inr k => simp [sphereInteriorHilbertCoeff]

theorem abs_sphereExteriorHilbertCoeff_le (hn : 2 ≤ n) (i : ℕ ⊕ ℕ) :
    |sphereExteriorHilbertCoeff n i| ≤ n := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  cases i with
  | inl k => simp only [sphereExteriorHilbertCoeff, abs_neg, abs_one]; linarith
  | inr j =>
    have hj : (0 : ℝ) ≤ j := j.cast_nonneg
    simp only [sphereExteriorHilbertCoeff]
    rw [abs_of_nonneg (div_nonneg (by linarith) (by linarith)), div_le_iff₀ (by linarith)]
    nlinarith

/-- **[BDeS09, (7.1)]**: `H⁺[f] = ∑ₖ (k/(m + k − 2)) P_k[f] − ∑ₖ Q_k[f]`, `n ≥ 2`. -/
theorem hasSum_sphereInteriorHilbert (hn : 2 ≤ n) (f : CliffordSphereL2 n) :
    HasSum (fun i : ℕ ⊕ ℕ => Sum.elim
      (fun k : ℕ => ((k : ℝ) / ((n : ℝ) + k - 2)) •
        (sphericalDiracPiece n (.inl k)).starProjection f)
      (fun k : ℕ => -(sphericalDiracPiece n (.inr k)).starProjection f) i)
      (sphereInteriorHilbert n f) := by
  unfold sphereInteriorHilbert
  convert hasSum_sphereMultiplierL2 (abs_sphereInteriorHilbertCoeff_le hn) f using 1
  funext i
  cases i <;> simp [sphereInteriorHilbertCoeff]

/-- **[BDeS09, (7.2)]**: `H⁻[f] = −∑ₖ P_k[f] + ∑ⱼ ((m + j − 1)/(j + 1)) Q_j[f]`, `n ≥ 2`. -/
theorem hasSum_sphereExteriorHilbert (hn : 2 ≤ n) (f : CliffordSphereL2 n) :
    HasSum (fun i : ℕ ⊕ ℕ => Sum.elim
      (fun k : ℕ => -(sphericalDiracPiece n (.inl k)).starProjection f)
      (fun j : ℕ => (((n : ℝ) + j - 1) / ((j : ℝ) + 1)) •
        (sphericalDiracPiece n (.inr j)).starProjection f) i)
      (sphereExteriorHilbert n f) := by
  unfold sphereExteriorHilbert
  convert hasSum_sphereMultiplierL2 (abs_sphereExteriorHilbertCoeff_le hn) f using 1
  funext i
  cases i <;> simp [sphereExteriorHilbertCoeff]

/-- **[BDeS09, Proposition 7.2 (i)]**: `H⁺` is a bounded, linear, self-adjoint operator on `L²`,
`‖H⁺ f‖ ≤ ‖f‖`, `n ≥ 2`. -/
theorem sphereInteriorHilbert_bounded_selfAdjoint (hn : 2 ≤ n) :
    (∀ f g : CliffordSphereL2 n, sphereInteriorHilbert n (f + g) =
      sphereInteriorHilbert n f + sphereInteriorHilbert n g) ∧
    (∀ (c : ℝ) (f : CliffordSphereL2 n), sphereInteriorHilbert n (c • f) =
      c • sphereInteriorHilbert n f) ∧
    (∀ f : CliffordSphereL2 n, ‖sphereInteriorHilbert n f‖ ≤ ‖f‖) ∧
    (∀ f g : CliffordSphereL2 n,
      inner ℝ (sphereInteriorHilbert n f) g = inner ℝ f (sphereInteriorHilbert n g)) := by
  obtain ⟨h1, h2, h3, h4⟩ := sphereMultiplierL2_bounded_selfAdjoint (n := n)
    (abs_sphereInteriorHilbertCoeff_le hn)
  exact ⟨h1, h2, fun f => (h3 f).trans_eq (one_mul _), h4⟩

/-- **[BDeS09, Proposition 7.4 (i)]**: `H⁻` is a bounded, linear, self-adjoint operator on `L²`,
`‖H⁻ f‖ ≤ n ‖f‖`, `n ≥ 2`. -/
theorem sphereExteriorHilbert_bounded_selfAdjoint (hn : 2 ≤ n) :
    (∀ f g : CliffordSphereL2 n, sphereExteriorHilbert n (f + g) =
      sphereExteriorHilbert n f + sphereExteriorHilbert n g) ∧
    (∀ (c : ℝ) (f : CliffordSphereL2 n), sphereExteriorHilbert n (c • f) =
      c • sphereExteriorHilbert n f) ∧
    (∀ f : CliffordSphereL2 n, ‖sphereExteriorHilbert n f‖ ≤ n * ‖f‖) ∧
    (∀ f g : CliffordSphereL2 n,
      inner ℝ (sphereExteriorHilbert n f) g = inner ℝ f (sphereExteriorHilbert n g)) :=
  sphereMultiplierL2_bounded_selfAdjoint (abs_sphereExteriorHilbertCoeff_le hn)

/-- **[BDeS09, Proposition 7.2 (iii)]**: the interior Hilbert transform of a constant is `0`. -/
theorem sphereInteriorHilbert_const (hn : 2 ≤ n) (a : EuclideanCliffordAlgebra n) :
    sphereInteriorHilbert n (sphereRestrictL2 n (CliffordPolynomial.ofClifford a)) = 0 := by
  rw [sphereInteriorHilbert, sphereMultiplierL2_of_mem (abs_sphereInteriorHilbertCoeff_le hn)
    (j := .inl 0) (sphereRestrictL2_ofClifford_mem a)]
  simp [sphereInteriorHilbertCoeff]

/-- **[BDeS09, Proposition 7.4 (iii)]**: the exterior Hilbert transform of `1` is `−1`. -/
theorem sphereExteriorHilbert_one (hn : 2 ≤ n) :
    sphereExteriorHilbert n (sphereRestrictL2 n (CliffordPolynomial.ofClifford 1)) =
      -sphereRestrictL2 n (CliffordPolynomial.ofClifford 1) := by
  rw [sphereExteriorHilbert, sphereMultiplierL2_of_mem (abs_sphereExteriorHilbertCoeff_le hn)
    (j := .inl 0) (sphereRestrictL2_ofClifford_mem 1)]
  simp [sphereExteriorHilbertCoeff]

/-- **The alternative analytic signals** [BDeS09, §7, p. 22]: `f + H⁺[f] ∈ H₂⁺` and
`f + H⁻[f] ∈ H₂⁻`, `n ≥ 2`. -/
theorem add_sphereInteriorHilbert_mem (hn : 2 ≤ n) (f : CliffordSphereL2 n) :
    f + sphereInteriorHilbert n f ∈ hardyL2 n ∧ f + sphereExteriorHilbert n f ∈ hardyOuterL2 n := by
  refine ⟨mem_hardyL2_of_forall_inr fun k => ?_, mem_hardyOuterL2_of_forall_inl fun k => ?_⟩
  · rw [map_add, sphereInteriorHilbert,
      starProjection_sphereMultiplierL2 (abs_sphereInteriorHilbertCoeff_le hn)]
    simp [sphereInteriorHilbertCoeff]
  · rw [map_add, sphereExteriorHilbert,
      starProjection_sphereMultiplierL2 (abs_sphereExteriorHilbertCoeff_le hn)]
    simp [sphereExteriorHilbertCoeff]

end CliffordAnalysis
