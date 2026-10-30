/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.AnalyticFunctional.SphereAnalyticModule
public import Mathlib.Algebra.Colimit.Module

/-!
# The inductive limit of monogenic germs about the sphere

[BDS82, 28.5, p. 216]: `M(S^m) = lim ind_{1 > ε > 0} M(B(0, 1 + ε) ∖ B̄(0, 1 − ε))`, and the
analytic functions `a(S^m)` and `M(S^m)` are isomorphic right `A`-modules, here
`A = Cl_{0,n+1}` acting through its opposite algebra, `n ≥ 1`. The inductive limit is mathlib's
`Module.DirectLimit` over the cofinal radii `ε_k = 1/(k + 2)`.

* `germRadius`, `germRadius_anti` — the radii `ε_k = 1/(k + 2)`, decreasing to `0`.
* `SphereGerm n k` — the functions monogenic on `1 − ε_k < |x| < 1 + ε_k` modulo the kernel of
  the trace, which is the functions vanishing there (`mem_ker_sphereTraceMap_iff`); and
  `sphereGermRestrict` — the restrictions to smaller annuli.
* `SphereGermLimit n` — **`M(S^n)`**, the direct limit of the germ spaces.
* `sphereGermTrace`, `sphereGermTrace_injective`, `sphereGermTrace_restrict` — the trace of a
  germ into `a(S^n)` (`analyticSphereSubmodule`), injective and compatible with restriction.
* `sphereGermLimitTrace`, `sphereGermLimitTrace_bijective` — the induced trace on the limit is
  bijective: injective since each trace is (`Module.DirectLimit.lift_injective`), surjective by
  the Cauchy–Kowalewski extension (`mem_analyticSphereSubmodule_iff`) and cofinality of `ε_k`.
* `sphereGermLimitEquiv` — **`M(S^n) ≃ a(S^n)`** as right `Cl_{0,n+1}`-modules [BDS82, 28.5].
* `sphereGermLimit_of_eq_iff` — two functions on two annuli define the same element of the limit
  exactly when they agree on the smaller annulus, by the uniqueness theorem.

## Deviations from the source

The limit runs over the countable cofinal family `ε_k = 1/(k + 2)` rather than over all
`0 < ε < 1`; the limits agree, every annulus containing one of these. The germ spaces are
quotients by the kernel of the trace, which is the functions vanishing on the annulus, so that
the transition maps are injective as in the source. The inductive-limit topology is not
formalized.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set

namespace CliffordAnalysis

variable {n : ℕ}

/-- The radii `ε_k = 1/(k + 2)`, decreasing to `0`. -/
def germRadius (k : ℕ) : ℝ := 1 / (k + 2)

theorem germRadius_pos (k : ℕ) : 0 < germRadius k := by unfold germRadius; positivity

theorem germRadius_lt_one (k : ℕ) : germRadius k < 1 := by
  unfold germRadius
  rw [div_lt_one (by positivity)]
  have := k.cast_nonneg (α := ℝ)
  linarith

theorem germRadius_anti {k l : ℕ} (h : k ≤ l) : germRadius l ≤ germRadius k := by
  unfold germRadius
  gcongr

/-- The germs on the annulus `1 − ε_k < |x| < 1 + ε_k`: the functions monogenic there modulo
the kernel of the trace, which is the functions vanishing there (`mem_ker_sphereTraceMap_iff`). -/
abbrev SphereGerm (n k : ℕ) : Type :=
  monogenicAnnulusSubmodule n (germRadius k) ⧸ LinearMap.ker (sphereTraceMap n (germRadius k))

/-- The restriction of germs to a smaller annulus. -/
def sphereGermRestrict (n : ℕ) (k l : ℕ) (h : k ≤ l) :
    SphereGerm n k →ₗ[(EuclideanCliffordAlgebra (n + 1))ᵐᵒᵖ] SphereGerm n l :=
  Submodule.mapQ _ _ (Submodule.inclusion (monogenicAnnulusSubmodule_anti (germRadius_anti h)))
    (by
      intro F hF
      rw [Submodule.mem_comap, LinearMap.mem_ker, ← LinearMap.comp_apply,
        sphereTraceMap_comp_inclusion (germRadius_anti h)]
      exact hF)

/-- **`M(S^n)`**, the inductive limit of the germ spaces as `ε ↓ 0` [BDS82, 28.5, p. 216]. -/
abbrev SphereGermLimit (n : ℕ) : Type :=
  Module.DirectLimit (SphereGerm n) (sphereGermRestrict n)

/-- The trace of a germ, into `a(S^n)`. -/
def sphereGermTrace (n : ℕ) (k : ℕ) (hn : n ≠ 0) :
    SphereGerm n k →ₗ[(EuclideanCliffordAlgebra (n + 1))ᵐᵒᵖ] analyticSphereSubmodule n :=
  LinearMap.codRestrict _ ((LinearMap.ker (sphereTraceMap n (germRadius k))).liftQ
      (sphereTraceMap n (germRadius k)) le_rfl)
    (fun x => by
      induction x using Submodule.Quotient.induction_on with
      | H F =>
        rw [Submodule.liftQ_apply]
        exact range_sphereTraceMap_le hn (germRadius_pos k) ⟨F, rfl⟩)

theorem sphereGermTrace_injective (hn : n ≠ 0) (k : ℕ) :
    Function.Injective (sphereGermTrace n k hn) := by
  intro x y hxy
  have h : (LinearMap.ker (sphereTraceMap n (germRadius k))).liftQ
      (sphereTraceMap n (germRadius k)) le_rfl x =
      (LinearMap.ker (sphereTraceMap n (germRadius k))).liftQ
      (sphereTraceMap n (germRadius k)) le_rfl y := congrArg Subtype.val hxy
  exact LinearMap.ker_eq_bot.1 (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl) h

theorem sphereGermTrace_restrict (hn : n ≠ 0) (k l : ℕ) (h : k ≤ l) (x : SphereGerm n k) :
    sphereGermTrace n l hn (sphereGermRestrict n k l h x) = sphereGermTrace n k hn x := by
  induction x using Submodule.Quotient.induction_on with
  | H F => rfl

/-- **The trace on the inductive limit.** -/
def sphereGermLimitTrace (n : ℕ) (hn : n ≠ 0) :
    SphereGermLimit n →ₗ[(EuclideanCliffordAlgebra (n + 1))ᵐᵒᵖ] analyticSphereSubmodule n :=
  Module.DirectLimit.lift _ ℕ (SphereGerm n) (sphereGermRestrict n) (sphereGermTrace n · hn)
    (sphereGermTrace_restrict hn)

theorem sphereGermLimitTrace_bijective (hn : n ≠ 0) :
    Function.Bijective (sphereGermLimitTrace n hn) := by
  refine ⟨Module.DirectLimit.lift_injective _ _ (sphereGermTrace_injective hn), fun g => ?_⟩
  obtain ⟨ε, hε0, -, ⟨F, hF⟩⟩ := (mem_analyticSphereSubmodule_iff hn).1 g.2
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε0
  have hle : germRadius k ≤ ε := by
    unfold germRadius
    refine le_trans ?_ hk.le
    gcongr
    linarith
  refine ⟨Module.DirectLimit.of _ ℕ (SphereGerm n) (sphereGermRestrict n) k
    (Submodule.Quotient.mk (Submodule.inclusion (monogenicAnnulusSubmodule_anti hle) F)), ?_⟩
  rw [sphereGermLimitTrace, Module.DirectLimit.lift_of]
  exact Subtype.ext hF

/-- **`a(S^n) ≅ M(S^n)`** [BDS82, 28.5, p. 216], `n ≥ 1`: the trace is an isomorphism of right
`Cl_{0,n+1}`-modules from the inductive limit of the germs of monogenic functions about the
sphere onto the functions analytic on the sphere manifold. -/
def sphereGermLimitEquiv (n : ℕ) (hn : n ≠ 0) :
    SphereGermLimit n ≃ₗ[(EuclideanCliffordAlgebra (n + 1))ᵐᵒᵖ] analyticSphereSubmodule n :=
  LinearEquiv.ofBijective (sphereGermLimitTrace n hn) (sphereGermLimitTrace_bijective hn)

theorem sphereGermLimitTrace_of (hn : n ≠ 0) (k : ℕ)
    (F : monogenicAnnulusSubmodule n (germRadius k)) :
    (sphereGermLimitTrace n hn (Module.DirectLimit.of _ ℕ (SphereGerm n) (sphereGermRestrict n) k
      (Submodule.Quotient.mk F))).1 = sphereTraceMap n (germRadius k) F := by
  rw [sphereGermLimitTrace, Module.DirectLimit.lift_of]
  rfl

/-- **Equality in the inductive limit is equality of germs** [BDS82, 28.5, p. 216], `n ≥ 1`:
two functions monogenic on the annuli of radii `ε_k`, `ε_l` define the same element of `M(S^n)`
exactly when they agree on the smaller annulus. -/
theorem sphereGermLimit_of_eq_iff (hn : n ≠ 0) {k l : ℕ}
    (F : monogenicAnnulusSubmodule n (germRadius k))
    (G : monogenicAnnulusSubmodule n (germRadius l)) :
    Module.DirectLimit.of _ ℕ (SphereGerm n) (sphereGermRestrict n) k (Submodule.Quotient.mk F) =
        Module.DirectLimit.of _ ℕ (SphereGerm n) (sphereGermRestrict n) l
          (Submodule.Quotient.mk G) ↔
      EqOn (F : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)) G
        (euclideanAnnulus 0 (1 - min (germRadius k) (germRadius l))
          (1 + min (germRadius k) (germRadius l))) := by
  constructor
  · intro h
    have ht := congrArg (fun z => (sphereGermLimitTrace n hn z).1) h
    simp only [sphereGermLimitTrace_of] at ht
    exact eqOn_of_sphereTraceMap_eq hn (germRadius_pos k) (germRadius_lt_one k).le
      (germRadius_pos l) F G ht
  · intro h
    refine (sphereGermLimitTrace_bijective hn).1 (Subtype.ext ?_)
    rw [sphereGermLimitTrace_of, sphereGermLimitTrace_of]
    funext v
    exact h (mem_euclideanAnnulus_of_euclideanNormSq_eq_one
      (lt_min (germRadius_pos k) (germRadius_pos l))
      (euclideanNormSq_euclideanSpaceEquiv_unitSphere v))

end CliffordAnalysis
