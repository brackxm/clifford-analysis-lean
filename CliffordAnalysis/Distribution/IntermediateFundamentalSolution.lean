/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Distribution.HermitianFundamentalSolution

/-!
# The fundamental solutions `E` and `E|` in the intermediate space `ℝ^{2n+1}`

[BDKDeS09, §4, p. 9, (4.1)–(4.2)]. On `ℝ^{2n+1}` with coordinates `(x₀, X)`, `x₀` the coordinate
`0` and `e₀` the generator `0`, with distributions valued in `ℂ_{2n+1}` (`CliffordDist`):

* `complexJ1Vec`, `cliffordJ1D` — the complex structure `J` of `ℝ^{2n}` extended by `e₀ ↦ e₀`, an
  isometry of `−Σ zₖ²` and so an algebra automorphism of `ℂ_{2n+1}`;
* `twistedDirac1D` — `e₀∂_{y₀} + ∂_X| = Σₖ J[eₖ]∂ₖ` (the first coordinate read as `y₀`), with
  `(e₀∂_{y₀} + ∂_X|) J[T] = J[(e₀∂_{x₀} + ∂_X) T]` (`twistedDirac1D_mapD`);
* `twistedDirac1D_twistedFundamentalSolution1D` — **`(e₀∂_{y₀} + ∂_X|) E| = δ`** for
  `E| = J[E]`, next to the library's `(e₀∂_{x₀} + ∂_X) E = δ` (`diracD_fundamentalSolutionD`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open scoped Distributions

namespace CliffordAnalysis

open ClassicalAnalysis

variable {n : ℕ}

variable (n) in
/-- `J₁(z₀, z) = (z₀, J z)` on `ℂ^{1+2n}`. -/
def complexJ1Vec : (Fin (n + n + 1) → ℂ) →ₗ[ℂ] (Fin (n + n + 1) → ℂ) where
  toFun v := Fin.cons (v 0) (complexJVec n (Fin.tail v))
  map_add' v w := by
    funext k
    refine Fin.cases ?_ (fun j => ?_) k
    · simp
    · simp only [Fin.cons_succ]
      rw [show Fin.tail (v + w) = Fin.tail v + Fin.tail w from rfl, map_add]
      rfl
  map_smul' c v := by
    funext k
    refine Fin.cases ?_ (fun j => ?_) k
    · simp
    · simp only [Fin.cons_succ]
      rw [show Fin.tail (c • v) = c • Fin.tail v from rfl, map_smul]
      rfl

theorem complexCliffordForm_complexJ1Vec (v : Fin (n + n + 1) → ℂ) :
    complexCliffordForm (n + n + 1) (complexJ1Vec n v) = complexCliffordForm (n + n + 1) v := by
  have h := complexCliffordForm_complexJVec (Fin.tail v)
  simp only [complexCliffordForm, QuadraticMap.weightedSumSquares_apply, smul_eq_mul] at h ⊢
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ (fun i => -1 * (v i * v i))]
  simp only [complexJ1Vec, LinearMap.coe_mk, AddHom.coe_mk, Fin.cons_zero, Fin.cons_succ]
  rw [h]
  rfl

variable (n) in
/-- `J₁` as an isometry of `Q(z) = −Σ zₖ²`. -/
def complexJ1Isometry :
    (complexCliffordForm (n + n + 1)).Isometry (complexCliffordForm (n + n + 1)) where
  toLinearMap := complexJ1Vec n
  map_app' := complexCliffordForm_complexJ1Vec

variable (n) in
/-- **`J` on `ℂ_{2n+1}`**, fixing `e₀`: the algebra automorphism extending `J₁`. -/
def cliffordJ1D : ComplexClifford (n + n + 1) →ₐ[ℂ] ComplexClifford (n + n + 1) :=
  CliffordAlgebra.map (complexJ1Isometry n)

/-- `J[e₀] = e₀`. -/
private theorem cliffordJ1D_cliffordE_zero : cliffordJ1D n (cliffordE 0) = cliffordE 0 := by
  rw [cliffordJ1D, cliffordE, CliffordAlgebra.map_apply_ι]
  congr 1
  funext k
  refine Fin.cases ?_ (fun j => ?_) k
  · change complexJ1Vec n (Pi.single 0 1) 0 = (Pi.single (0 : Fin (n + n + 1)) (1 : ℂ) : Fin (n + n + 1) → ℂ) 0
    simp [complexJ1Vec]
  · change complexJ1Vec n (Pi.single 0 1) j.succ =
      (Pi.single (0 : Fin (n + n + 1)) (1 : ℂ) : Fin (n + n + 1) → ℂ) j.succ
    have h : Fin.tail (Pi.single 0 1 : Fin (n + n + 1) → ℂ) = 0 :=
      funext fun i => by simp [Fin.tail, Fin.succ_ne_zero]
    simp [complexJ1Vec, h, Fin.succ_ne_zero]

variable (n) in
/-- **The twisted Dirac operator** `e₀∂_{y₀} + ∂_X| = Σₖ J[eₖ]∂ₖ` of `ℝ^{2n+1}`. -/
def twistedDirac1D : CliffordDist (n + n + 1) →ₗ[ℂ] CliffordDist (n + n + 1) :=
  ∑ k, lmulD (cliffordJ1D n (cliffordE k)) ∘ₗ coordDerivD k

/-- **`(e₀∂_{y₀} + ∂_X|) J[T] = J[(e₀∂_{x₀} + ∂_X) T]`**. -/
theorem twistedDirac1D_mapD (T : CliffordDist (n + n + 1)) :
    twistedDirac1D n (mapD (cliffordJ1D n) T) = mapD (cliffordJ1D n) (diracD T) := by
  ext φ
  simp [twistedDirac1D, diracD_apply, map_sum, map_mul]

/-- `J[δ] = δ`. -/
private theorem mapD_cliffordJ1D_deltaD : mapD (cliffordJ1D n) (deltaD (n + n + 1)) = deltaD _ := by
  ext φ; simp only [mapD_apply, deltaD_apply, map_smul, map_one]

variable (n) in
/-- **`E| = J[E]`** in `ℝ^{2n+1}`, the values of `E` rotated by `J`. -/
def twistedFundamentalSolution1D : CliffordDist (n + n + 1) :=
  mapD (cliffordJ1D n) (fundamentalSolutionD _)

/-- **(4.2) of [BDKDeS09]**: `(e₀∂_{y₀} + ∂_X|) E| = δ`. -/
theorem twistedDirac1D_twistedFundamentalSolution1D :
    twistedDirac1D n (twistedFundamentalSolution1D n) = deltaD _ := by
  rw [twistedFundamentalSolution1D, twistedDirac1D_mapD, diracD_fundamentalSolutionD (by omega),
    mapD_cliffordJ1D_deltaD]

end CliffordAnalysis
