/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Polyaxial.Block.BlockRadialCoefficientBound

/-!
# Bounds for the derivatives of the radial coefficients up to the block axes

For `f` monogenic near `B(0, R)` in `ℝ^m = ℝ^{m_1} × ⋯ × ℝ^{m_N}`, the polynomial radial
coefficients `G_{d,i}` of the Taylor pieces `Q_d = Π^σ_{(k)} f_d` ([DSS92, II.2.3.4, p. 239];
`Polyaxial/Block/BlockRadialSeries.lean`) are bounded up to the block axes by `C (d + 2)^m q^d`
(`exists_abs_eval_polySignTaylorCoeff_le`). This file proves the same for their partial
derivatives `∂_j G_{d,i}`. With `h(ρ) = Q_d(ρω) = ρ^c V_d(ρ, ω)`, `c_j = k_j + σ_j`, and
`W(ρ, ω) = ω^σ ∑_i (∂_j G_{d,i})(ρ²) P_i(ω)`, the Euler-type combination
`h₁ = ρ_j ∂_{ρ_j} h − c_j h = 2 ρ^{c + 2e_j} W` has derivatives
`∂^{c + 2e_j} h₁ = ρ_j ∂^{c + 3e_j} h + 2 ∂^{c + 2e_j} h`, bounded by the interior estimates, and
the division by `ρ^{c + 2e_j}` (`abs_le_of_abs_iteratedDirDeriv_weight_mul_le`) bounds `W`.

* `iteratedDirDeriv_mul_of_invariant`, `iteratedDirDeriv_add`, `iteratedDirDeriv_const_mul`,
  `iteratedDirDeriv_replicate_coord_mul` — linearity, factors constant along the directions, and
  the Leibniz rule `∂_{e_j}^{b+1}(y_j g) = y_j ∂_{e_j}^{b+1} g + (b + 1) ∂_{e_j}^b g`.
* `contDiff_eval_sq`, `contDiff_sum_eval_sq`, `fderiv_sum_eval_sq` —
  `∂_{ρ_j} ∑_i G_i(ρ²) a_i = 2 ρ_j ∑_i (∂_j G_i)(ρ²) a_i`.
* `weightList_eq_prod`, `weightList_congr`, `dirList_congr`, `mem_dirList` — the weights and
  directions of `Polyaxial/Block/BlockSignDivisionAll.lean` in any order of the variables.
* `polySignTaylorDerivValue`, `exists_abs_polySignTaylorDerivValue_le` — the frame `W_d` of the
  radial derivatives is bounded up to the axes.
* `exists_abs_eval_pderiv_polySignTaylorCoeff_le` — **the derivative bound up to the axes**: for
  `r < R` and a variable `j` there are `C ≥ 0`, `0 ≤ q < 1` with
  `|(∂_j G_{d,i})(s)| ≤ C (d + 2)^m q^d` for every `d`, `i` and `s` with all `s_j ≥ 0`,
  `√(∑_j s_j) ≤ r`.

## Deviations from the source

The source does not discuss the regularity of the `A^σ_{(k)}` at the block axes. The bound is the
estimate needed for the radial coefficients to be `C¹` up to the axes; the passage from the
bounds to differentiability of the sum `∑_d G_{d,i}` within the closed orthant is not done here.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Metric Set
open scoped ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis

/-! ## Calculus of iterated directional derivatives -/

section Calculus

variable {n : ℕ}

/-- `∂_{vs}(w g) = w ∂_{vs} g` when `w` is constant along every direction of `vs`. -/
theorem iteratedDirDeriv_mul_of_invariant {w g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw : ContDiff ℝ ∞ w) (hg : ContDiff ℝ ∞ g) :
    ∀ (vs : List (EuclideanSpace ℝ (Fin n))), (∀ v ∈ vs, ∀ y (t : ℝ), w (y + t • v) = w y) →
      ∀ x, iteratedDirDeriv vs (fun y => w y * g y) x = w x * iteratedDirDeriv vs g x
  | [], _, x => rfl
  | v :: vs, hinv, x => by
    rw [iteratedDirDeriv_cons, iteratedDirDeriv_cons]
    have h : iteratedDirDeriv vs (fun y => w y * g y) = w * iteratedDirDeriv vs g :=
      funext fun y => iteratedDirDeriv_mul_of_invariant hw hg vs
        (fun v' hv' => hinv v' (List.mem_cons_of_mem _ hv')) y
    simp only [h]
    have hwd : DifferentiableAt ℝ w x := (hw.differentiable (by simp)) x
    have hgd : DifferentiableAt ℝ (iteratedDirDeriv vs g) x :=
      ((contDiff_iteratedDirDeriv hg _).differentiable (by simp)) x
    rw [fderiv_mul hwd hgd]
    have hw0 : fderiv ℝ w x v = 0 := by
      have h2 : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
      have hw' : HasFDerivAt w (fderiv ℝ w x) (x + (0 : ℝ) • v) := by
        simpa using hwd.hasFDerivAt
      have h1 : HasDerivAt (fun t : ℝ => w (x + t • v)) (fderiv ℝ w x v) 0 := by
        simpa [Function.comp_def] using hw'.comp_hasDerivAt (0 : ℝ) h2
      have h4 : HasDerivAt (fun t : ℝ => w (x + t • v)) 0 0 := by
        simp only [hinv v List.mem_cons_self x]
        exact hasDerivAt_const _ _
      exact h1.unique h4
    simp [hw0]

/-- `∂_{vs}(f + g) = ∂_{vs} f + ∂_{vs} g` for smooth `f`, `g`. -/
theorem iteratedDirDeriv_add {f g : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) :
    ∀ (vs : List (EuclideanSpace ℝ (Fin n))) (x),
      iteratedDirDeriv vs (fun y => f y + g y) x =
        iteratedDirDeriv vs f x + iteratedDirDeriv vs g x
  | [], x => rfl
  | v :: vs, x => by
    rw [iteratedDirDeriv_cons, iteratedDirDeriv_cons, iteratedDirDeriv_cons]
    have h : iteratedDirDeriv vs (fun y => f y + g y) =
        fun y => iteratedDirDeriv vs f y + iteratedDirDeriv vs g y :=
      funext fun y => iteratedDirDeriv_add hf hg vs y
    simp only [h]
    have hfd := ((contDiff_iteratedDirDeriv hf vs).differentiable (by simp)) x
    have hgd := ((contDiff_iteratedDirDeriv hg vs).differentiable (by simp)) x
    rw [fderiv_fun_add hfd hgd]
    rfl

/-- `∂_{vs}(a g) = a ∂_{vs} g` for smooth `g`. -/
theorem iteratedDirDeriv_const_mul (a : ℝ) {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ContDiff ℝ ∞ g) :
    ∀ (vs : List (EuclideanSpace ℝ (Fin n))) (x),
      iteratedDirDeriv vs (fun y => a * g y) x = a * iteratedDirDeriv vs g x
  | [], x => rfl
  | v :: vs, x => by
    rw [iteratedDirDeriv_cons, iteratedDirDeriv_cons]
    have h : iteratedDirDeriv vs (fun y => a * g y) = fun y => a * iteratedDirDeriv vs g y :=
      funext fun y => iteratedDirDeriv_const_mul a hg vs y
    simp only [h]
    have hgd := ((contDiff_iteratedDirDeriv hg vs).differentiable (by simp)) x
    rw [(hgd.hasFDerivAt.const_mul a).fderiv]
    rfl

/-- **Leibniz for a coordinate factor**: with `e = e_j`,
`∂_e^{b+1}(y_j g) = y_j ∂_e^{b+1} g + (b + 1) ∂_e^b g`. -/
theorem iteratedDirDeriv_replicate_coord_mul {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ContDiff ℝ ∞ g) (j : Fin n) :
    ∀ (b : ℕ) (x : EuclideanSpace ℝ (Fin n)),
      iteratedDirDeriv (List.replicate (b + 1) (EuclideanSpace.single j 1))
          (fun y => y j * g y) x =
        x j * iteratedDirDeriv (List.replicate (b + 1) (EuclideanSpace.single j 1)) g x +
          (b + 1) * iteratedDirDeriv (List.replicate b (EuclideanSpace.single j 1)) g x
  | 0, x => by
    simp only [zero_add, List.replicate_one, iteratedDirDeriv_cons, List.replicate_zero,
      Nat.cast_zero, one_mul]
    have hgd : DifferentiableAt ℝ g x := (hg.differentiable (by simp)) x
    have hp : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) => y j)
        (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) j) x :=
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) j).hasFDerivAt
    show fderiv ℝ (fun y => y j * g y) x _ = _
    rw [(hp.fun_mul hgd.hasFDerivAt).fderiv]
    simp [iteratedDirDeriv]
  | b + 1, x => by
    rw [List.replicate_succ, iteratedDirDeriv_cons]
    have h : iteratedDirDeriv (List.replicate (b + 1) (EuclideanSpace.single j 1))
        (fun y => y j * g y) = fun y =>
          y j * iteratedDirDeriv (List.replicate (b + 1) (EuclideanSpace.single j 1)) g y +
            (b + 1) * iteratedDirDeriv (List.replicate b (EuclideanSpace.single j 1)) g y :=
      funext fun y => iteratedDirDeriv_replicate_coord_mul hg j b y
    simp only [h]
    have hd1 := ((contDiff_iteratedDirDeriv hg
      (List.replicate (b + 1) (EuclideanSpace.single j (1 : ℝ)))).differentiable (by simp)) x
    have hd0 := ((contDiff_iteratedDirDeriv hg
      (List.replicate b (EuclideanSpace.single j (1 : ℝ)))).differentiable (by simp)) x
    have hp : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) => y j)
        (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) j) x :=
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) j).hasFDerivAt
    have hsum : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) =>
        y j * iteratedDirDeriv (List.replicate (b + 1) (EuclideanSpace.single j 1)) g y +
          ((b : ℝ) + 1) * iteratedDirDeriv (List.replicate b (EuclideanSpace.single j 1)) g y)
        ((x j • fderiv ℝ (iteratedDirDeriv (List.replicate (b + 1)
            (EuclideanSpace.single j 1)) g) x +
          iteratedDirDeriv (List.replicate (b + 1) (EuclideanSpace.single j 1)) g x •
            PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) j) +
          ((b : ℝ) + 1) • fderiv ℝ (iteratedDirDeriv (List.replicate b
            (EuclideanSpace.single j 1)) g) x) x :=
      (hp.fun_mul hd1.hasFDerivAt).add (hd0.hasFDerivAt.const_mul ((b : ℝ) + 1))
    have hb : fderiv ℝ (iteratedDirDeriv (List.replicate b (EuclideanSpace.single j 1)) g) x
        (EuclideanSpace.single j 1) =
        iteratedDirDeriv (List.replicate (b + 1) (EuclideanSpace.single j 1)) g x := by
      rw [List.replicate_succ, iteratedDirDeriv_cons]
    rw [hsum.fderiv, iteratedDirDeriv_cons]
    simp only [add_apply, smul_apply, smul_eq_mul, PiLp.proj_apply, hb]
    simp
    ring

end Calculus

/-! ## The derivative of `∑_i G_i(ρ²) a_i` -/

section SquareEval

variable {N : ℕ}

/-- `x ↦ G(x²)` is smooth. -/
theorem contDiff_eval_sq (G : MvPolynomial (Fin N) ℝ) :
    ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin N) => MvPolynomial.eval (fun l => x l ^ 2) G := by
  have h1 : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin N) => (fun l => x l ^ 2 : Fin N → ℝ) :=
    contDiff_pi.2 fun l => ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin N => ℝ) l).contDiff.pow 2)
  exact (ClassicalAnalysis.contDiff_eval_mvPolynomial G).comp h1

/-- `x ↦ ∑_i G_i(x²) a_i` is smooth. -/
theorem contDiff_sum_eval_sq {ι : Type*} [Fintype ι] (G : ι → MvPolynomial (Fin N) ℝ)
    (a : ι → ℝ) :
    ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin N) =>
      ∑ i, MvPolynomial.eval (fun l => x l ^ 2) (G i) * a i :=
  ContDiff.sum fun i _ => (contDiff_eval_sq (G i)).mul contDiff_const

/-- `∂_{ρ_j} ∑_i G_i(ρ²) a_i = 2 ρ_j ∑_i (∂_j G_i)(ρ²) a_i`. -/
theorem fderiv_sum_eval_sq {ι : Type*} [Fintype ι] (G : ι → MvPolynomial (Fin N) ℝ)
    (a : ι → ℝ) (j : Fin N) (y : EuclideanSpace ℝ (Fin N)) :
    fderiv ℝ (fun x : EuclideanSpace ℝ (Fin N) =>
        ∑ i, MvPolynomial.eval (fun l => x l ^ 2) (G i) * a i) y
        (EuclideanSpace.single j 1) =
      2 * y j * ∑ i, MvPolynomial.eval (fun l => y l ^ 2) (MvPolynomial.pderiv j (G i)) * a i := by
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : EuclideanSpace ℝ (Fin N) → ℝ, Φ = fun x =>
      ∑ i, MvPolynomial.eval (fun l => x l ^ 2) (G i) * a i := ⟨_, rfl⟩
  rw [← hΦ]
  have hΦs : ContDiff ℝ ∞ Φ := by rw [hΦ]; exact contDiff_sum_eval_sq G a
  obtain ⟨e, he⟩ : ∃ e : EuclideanSpace ℝ (Fin N), e = EuclideanSpace.single j 1 := ⟨_, rfl⟩
  rw [← he]
  have h2 : HasDerivAt (fun t : ℝ => y + t • e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add y
  have hΦ' : HasFDerivAt Φ (fderiv ℝ Φ y) (y + (0 : ℝ) • e) := by
    simpa using ((hΦs.differentiable (by simp)) y).hasFDerivAt
  have h1 : HasDerivAt (fun t : ℝ => Φ (y + t • e)) (fderiv ℝ Φ y e) 0 := by
    simpa [Function.comp_def] using hΦ'.comp_hasDerivAt (0 : ℝ) h2
  have hline : ∀ t : ℝ, (fun l => (y + t • e) l ^ 2) =
      Function.update (fun l => y l ^ 2) j ((y j + t) ^ 2) := fun t => by
    funext l
    by_cases hl : l = j
    · subst hl; simp [he]
    · simp [he, hl]
  have h3 : HasDerivAt (fun t : ℝ => Φ (y + t • e))
      (∑ i, MvPolynomial.eval (fun l => y l ^ 2) (MvPolynomial.pderiv j (G i)) *
        (2 * y j) * a i) 0 := by
    have hfun : (fun t : ℝ => Φ (y + t • e)) = fun t => ∑ i, MvPolynomial.eval
        (Function.update (fun l => y l ^ 2) j ((y j + t) ^ 2)) (G i) * a i := by
      funext t
      rw [hΦ]
      simp only [hline]
    rw [hfun]
    refine HasDerivAt.fun_sum fun i _ => HasDerivAt.mul_const ?_ (a i)
    have hp := mvPolynomial_hasDerivAt_update (G i) j (fun l => y l ^ 2)
    have hq : HasDerivAt (fun t : ℝ => (y j + t) ^ 2) (2 * y j) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_add (y j)).fun_pow 2
    have hp' : HasDerivAt (fun u => MvPolynomial.eval
        (Function.update (fun l => y l ^ 2) j u) (G i))
        (MvPolynomial.eval (fun l => y l ^ 2) (MvPolynomial.pderiv j (G i)))
        ((y j + 0) ^ 2) := by simpa using hp
    exact hp'.comp (0 : ℝ) hq
  rw [h1.unique h3, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

end SquareEval

/-! ## The weights in a permuted order -/

section Weights

variable {N : ℕ}

theorem weightList_eq_prod (c : Fin N → ℕ) (js : List (Fin N)) (y : EuclideanSpace ℝ (Fin N)) :
    weightList c js y = (js.map fun j => y j ^ c j).prod := by
  induction js with
  | nil => rfl
  | cons l js ih => simp [weightList, ih]

theorem weightList_congr {c c' : Fin N → ℕ} {js : List (Fin N)} (h : ∀ l ∈ js, c l = c' l)
    (y : EuclideanSpace ℝ (Fin N)) : weightList c js y = weightList c' js y := by
  rw [weightList_eq_prod, weightList_eq_prod]
  congr 1
  exact List.map_congr_left fun l hl => by rw [h l hl]

theorem dirList_congr {c c' : Fin N → ℕ} {js : List (Fin N)} (h : ∀ l ∈ js, c l = c' l) :
    dirList c js = dirList c' js := by
  induction js with
  | nil => rfl
  | cons l js ih =>
    simp only [dirList, ih fun l' hl' => h l' (List.mem_cons_of_mem _ hl'),
      h l List.mem_cons_self]

/-- The directions of `dirList c js` are the `e_l`, `l ∈ js`. -/
theorem mem_dirList {c : Fin N → ℕ} {js : List (Fin N)} {v : EuclideanSpace ℝ (Fin N)}
    (hv : v ∈ dirList c js) : ∃ l ∈ js, v = EuclideanSpace.single l 1 := by
  induction js with
  | nil => simp [dirList] at hv
  | cons l js ih =>
    rcases List.mem_append.1 hv with h1 | h1
    · obtain ⟨l', hl', rfl⟩ := ih h1
      exact ⟨l', List.mem_cons_of_mem _ hl', rfl⟩
    · exact ⟨l, List.mem_cons_self, List.eq_of_mem_replicate h1⟩

end Weights

/-! ## The bound -/

variable {N : ℕ} {m : Fin N → ℕ}

/-- The frame of the radial derivatives `(∂_j G_{d,i})(ρ²)`:
`W_d(ρ, ω) = ω^σ ∑_i (∂_j G_{d,i})(ρ²) P_i(ω)`. -/
def polySignTaylorDerivValue (m : Fin N → ℕ)
    (f : EuclideanPoint (polyDim m) → EuclideanCliffordAlgebra (polyDim m)) (σ : Fin N → Bool)
    (k : Fin N → ℕ) (d : ℕ) (j : Fin N) (ρ : Fin N → ℝ) (q : PolySphere m) :
    EuclideanCliffordAlgebra (polyDim m) :=
  polySignFrame m σ k (fun i => MvPolynomial.eval (fun l => ρ l ^ 2)
    (MvPolynomial.pderiv j (polySignTaylorCoeff m f σ k d i))) q

section Expansion

variable (hm : ∀ j, 0 < m j) (hn : 2 ≤ polyDim m)
  {f : EuclideanPoint (polyDim m) → EuclideanCliffordAlgebra (polyDim m)}
  {Ω : Set (EuclideanPoint (polyDim m))} (hΩ : IsOpen Ω) (hf : CliffordContDiffOn 2 f Ω)
  (hD : Set.EqOn (smoothDirac f) 0 Ω) {R : ℝ}
  (hB : ball (0 : EuclideanSpace ℝ (Fin (polyDim m))) R ⊆ euclideanSpaceEquiv (polyDim m) ⁻¹' Ω)
include hm hn hΩ hf hD hB

/-- **The frame of the radial derivatives is bounded up to the axes**: for `r < R` and a variable
`j` there are `C ≥ 0`, `0 ≤ q < 1` with `|W_d(ρ, ω)_s| ≤ C (d + 2)^m q^d` for every `d`,
coordinate `s`, `ω ∈ S` and `ρ` with all `ρ_l ≥ 0`, `√(∑_l ρ_l²) ≤ r`. -/
theorem exists_abs_polySignTaylorDerivValue_le (σ : Fin N → Bool) (k : Fin N → ℕ) (j : Fin N)
    {r : ℝ} (hr : r < R) :
    ∃ C q : ℝ, 0 ≤ C ∧ 0 ≤ q ∧ q < 1 ∧ ∀ (d : ℕ) (s : Finset (Fin (polyDim m)))
      (p : PolySphere m) (ρ : Fin N → ℝ), (∀ l, 0 ≤ ρ l) → Real.sqrt (∑ l, ρ l ^ 2) ≤ r →
      |euclideanCliffordCoordinateEquiv (polyDim m) (polySignTaylorDerivValue m f σ k d j ρ p) s|
        ≤ C * ((d : ℝ) + 2) ^ polyDim m * q ^ d := by
  classical
  obtain ⟨c, hc⟩ : ∃ c : Fin N → ℕ, c = fun l => k l + (σ l).toNat := ⟨_, rfl⟩
  obtain ⟨rest, hrest⟩ : ∃ rest : List (Fin N), rest = (List.finRange N).erase j := ⟨_, rfl⟩
  have hperm : (List.finRange N).Perm (j :: rest) := by
    rw [hrest]; exact List.perm_cons_erase (List.mem_finRange j)
  have hnd : (j :: rest).Nodup := hperm.nodup_iff.1 (List.nodup_finRange N)
  have hjrest : j ∉ rest := (List.nodup_cons.1 hnd).1
  have hall : ∀ l, l ∈ j :: rest := fun l => hperm.subset (List.mem_finRange l)
  have hjs : ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin N) => y j :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin N => ℝ) j).contDiff
  obtain ⟨c', hc'⟩ : ∃ c' : Fin N → ℕ, c' = Function.update c j (c j + 2) := ⟨_, rfl⟩
  have hcc' : ∀ l ∈ rest, c l = c' l := fun l hl => by
    have hlj : l ≠ j := fun h => hjrest (by rw [← h]; exact hl)
    rw [hc', Function.update_of_ne hlj]
  obtain ⟨e, he⟩ : ∃ e : EuclideanSpace ℝ (Fin N), e = EuclideanSpace.single j 1 := ⟨_, rfl⟩
  obtain ⟨L2, hL2⟩ : ∃ L2 : ℕ, L2 = (dirList c rest).length + (c j + 2) := ⟨_, rfl⟩
  obtain ⟨C2, q2, hC2, hq20, hq21, hbd2⟩ := exists_abs_iteratedDirDeriv_polyaxialSignProjection_le
    hm hn hΩ hf hD hB σ k hr L2
  obtain ⟨C3, q3, hC3, hq30, hq31, hbd3⟩ := exists_abs_iteratedDirDeriv_polyaxialSignProjection_le
    hm hn hΩ hf hD hB σ k hr (L2 + 1)
  refine ⟨|r| * C3 + 2 * C2, max q2 q3, by positivity, le_max_of_le_left hq20,
    max_lt hq21 hq31, fun d s p ρ hρ0 hρ => ?_⟩
  -- the functions of `ρ`
  obtain ⟨u, hu⟩ : ∃ u : EuclideanSpace ℝ (Fin (polyDim m)) → ℝ, u = fun v =>
      cliffordCoordinatesL2 (cliffordPolynomialRealize (polyDim m)
        (polyaxialSignProjection (polyBlock m) σ k (taylorPolynomial f 0 d))) v s := ⟨_, rfl⟩
  have hus : ContDiff ℝ ∞ u := by
    rw [hu]
    exact (contDiff_apply ℝ (fun _ => ℝ) s).comp (((cliffordPolynomialRealize_smooth _).of_le
      (by exact_mod_cast le_top)).comp (euclideanSpaceEquiv (polyDim m)).contDiff)
  obtain ⟨a, ha⟩ : ∃ a : Fin (polySignDim m k) → ℝ, a = fun i =>
      euclideanCliffordCoordinateEquiv (polyDim m) (cliffordPolynomialRealize (polyDim m)
        (polySignPoly m σ k i) (polySpherePoint m p)) s := ⟨_, rfl⟩
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : EuclideanSpace ℝ (Fin N) → ℝ, Ψ = fun x =>
      ∑ i, MvPolynomial.eval (fun l => x l ^ 2) (polySignTaylorCoeff m f σ k d i) * a i :=
    ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : EuclideanSpace ℝ (Fin N) → ℝ, W = fun x =>
      ∑ i, MvPolynomial.eval (fun l => x l ^ 2)
        (MvPolynomial.pderiv j (polySignTaylorCoeff m f σ k d i)) * a i := ⟨_, rfl⟩
  have hΨs : ContDiff ℝ ∞ Ψ := hΨ ▸ contDiff_sum_eval_sq _ a
  have hWs : ContDiff ℝ ∞ W := hW ▸ contDiff_sum_eval_sq _ a
  have hcoord : ∀ (P : Fin (polySignDim m k) → ℝ),
      euclideanCliffordCoordinateEquiv (polyDim m) (polySignFrame m σ k P p) s =
        ∑ i, P i * a i := fun P => by
    rw [ha, polySignFrame_apply_eq_sum]
    simp [map_sum, map_smul, Finset.sum_apply]
  -- `h = u ∘ L = weight · Ψ`
  obtain ⟨h, hh⟩ : ∃ h : EuclideanSpace ℝ (Fin N) → ℝ,
      h = fun y => u (polyRadialCLM m p y) := ⟨_, rfl⟩
  have hhs : ContDiff ℝ ∞ h := by rw [hh]; exact hus.comp (polyRadialCLM m p).contDiff
  have hweight : ∀ (c₀ : Fin N → ℕ) (y : EuclideanSpace ℝ (Fin N)),
      weightList c₀ (j :: rest) y = ∏ l, y l ^ c₀ l := fun c₀ y => by
    rw [weightList_eq_prod, Fin.prod_univ_def]
    exact ((hperm.map _).prod_eq).symm
  have hhw : ∀ y, h y = weightList c (j :: rest) y * Ψ y := fun y => by
    rw [hweight]
    simp only [hh, hu, hΨ, polyRadialCLM_apply]
    simp only [cliffordCoordinatesL2, cliffordCoordinates, ContinuousLinearEquiv.apply_symm_apply,
      cliffordPolynomialRealize_polyaxialSignProjection_taylorPolynomial hm,
      polySignFrame_polySignTaylorTerm, map_smul, Pi.smul_apply, smul_eq_mul, hc]
    rw [polySignTaylorValue, hcoord]
  -- `∂_e h = w (c_j y_j^{c_j − 1} Ψ + y_j^{c_j} · 2 y_j W)`
  obtain ⟨w, hw⟩ : ∃ w : EuclideanSpace ℝ (Fin N) → ℝ, w = weightList c rest := ⟨_, rfl⟩
  have hws : ContDiff ℝ ∞ w := by rw [hw]; exact contDiff_weightList c rest
  have hwinv : ∀ y (t : ℝ), w (y + t • e) = w y := fun y t => by
    rw [hw, he]; exact weightList_add_smul_single c hjrest y t
  have hhfun : h = fun y => w y * (y j ^ c j * Ψ y) := by
    funext y
    rw [hhw, hw]
    simp only [weightList]
    ring
  have hpowΨ : ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin N) => y j ^ c j * Ψ y :=
    (hjs.pow _).mul hΨs
  have hdh : ∀ y, fderiv ℝ h y e = w y * ((c j : ℝ) * y j ^ (c j - 1) * Ψ y +
      y j ^ c j * (2 * y j * W y)) := fun y => by
    have h1 := iteratedDirDeriv_mul_of_invariant hws hpowΨ [e]
      (fun v hv y t => by rw [List.mem_singleton.1 hv]; exact hwinv y t) y
    change fderiv ℝ (fun y => w y * (y j ^ c j * Ψ y)) y e =
      w y * fderiv ℝ (fun y => y j ^ c j * Ψ y) y e at h1
    rw [hhfun, h1]
    congr 1
    have hpd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin N) => y j ^ c j)
        (((c j : ℝ) * y j ^ (c j - 1)) • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin N => ℝ) j) y := by
      have := ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin N => ℝ) j).hasFDerivAt (x := y)).pow (c j)
      simpa using this
    have hΨd := ((hΨs.differentiable (by simp)) y).hasFDerivAt
    rw [(hpd.fun_mul hΨd).fderiv]
    have hfd : fderiv ℝ Ψ y e = 2 * y j * W y := by
      rw [hΨ, hW, he]; exact fderiv_sum_eval_sq _ a j y
    simp only [add_apply, smul_apply, smul_eq_mul, hfd]
    simp [he]
    ring
  -- `h₁ = y_j ∂_e h − c_j h = weight' · 2W`
  obtain ⟨h₁, hh₁⟩ : ∃ h₁ : EuclideanSpace ℝ (Fin N) → ℝ,
      h₁ = fun y => y j * fderiv ℝ h y e + (-(c j : ℝ)) * h y := ⟨_, rfl⟩
  have hh₁w : (fun y => weightList c' (j :: rest) y * (2 * W y)) = h₁ := by
    funext y
    simp only [hh₁]
    rw [hdh, hhw]
    simp only [weightList, ← weightList_congr hcc' y, ← hw]
    rw [hc', Function.update_self]
    have hnat := natCast_mul_pow_pred_mul (c j) (y j)
    linear_combination (-(w y * Ψ y)) * hnat
  -- the derivatives of `h₁`
  have hH1 : ContDiff ℝ ∞ (iteratedDirDeriv [e] h) := contDiff_iteratedDirDeriv hhs _
  have hd1 : ∀ x, iteratedDirDeriv (dirList c' (j :: rest)) h₁ x =
      x j * iteratedDirDeriv (dirList c rest ++ List.replicate (c j + 3) e) h x +
        2 * iteratedDirDeriv (dirList c rest ++ List.replicate (c j + 2) e) h x := by
    intro x
    have hdl : dirList c' (j :: rest) = dirList c rest ++ List.replicate (c j + 2) e := by
      show dirList c' rest ++ List.replicate (c' j) (EuclideanSpace.single j 1) = _
      rw [← dirList_congr hcc', hc', Function.update_self, he]
    have hinner : iteratedDirDeriv (List.replicate (c j + 2) e) h₁ = fun y =>
        y j * iteratedDirDeriv (List.replicate (c j + 3) e) h y +
          2 * iteratedDirDeriv (List.replicate (c j + 2) e) h y := by
      funext y
      have hh₁' : h₁ = fun y => (y j * iteratedDirDeriv [e] h y) +
          (-(c j : ℝ)) * h y := by rw [hh₁]; rfl
      rw [hh₁', iteratedDirDeriv_add (f := fun y => y j * iteratedDirDeriv [e] h y)
        (g := fun y => (-(c j : ℝ)) * h y) (hjs.mul hH1) (contDiff_const.mul hhs),
        iteratedDirDeriv_const_mul _ hhs]
      rw [he] at hH1 ⊢
      rw [show c j + 2 = (c j + 1) + 1 from rfl, iteratedDirDeriv_replicate_coord_mul hH1 j]
      have hrep : ∀ b, iteratedDirDeriv (List.replicate b (EuclideanSpace.single j (1 : ℝ)))
          (iteratedDirDeriv [EuclideanSpace.single j 1] h) =
          iteratedDirDeriv (List.replicate (b + 1) (EuclideanSpace.single j 1)) h := fun b => by
        rw [← iteratedDirDeriv_append, ← List.replicate_succ']
      rw [hrep, hrep]
      push_cast
      ring
    rw [hdl, iteratedDirDeriv_append, hinner]
    have hA : ∀ v ∈ dirList c rest, ∀ y (t : ℝ), (y + t • v) j = y j := by
      intro v hv y t
      obtain ⟨l, hl, rfl⟩ := mem_dirList hv
      have hlj : j ≠ l := fun h' => hjrest (by rw [h']; exact hl)
      simp [hlj]
    have h3s := contDiff_iteratedDirDeriv hhs (List.replicate (c j + 3) e)
    have h2s := contDiff_iteratedDirDeriv hhs (List.replicate (c j + 2) e)
    rw [iteratedDirDeriv_add (hjs.mul h3s) (contDiff_const.mul h2s),
      iteratedDirDeriv_mul_of_invariant hjs h3s _ hA, iteratedDirDeriv_const_mul _ h2s,
      iteratedDirDeriv_append, iteratedDirDeriv_append]
  -- the division by `ρ^{c + 2e_j}`
  obtain ⟨ρE, hρE⟩ : ∃ ρE : EuclideanSpace ℝ (Fin N), ρE = WithLp.toLp 2 ρ := ⟨_, rfl⟩
  have hρEj : ∀ l, ρE l = ρ l := fun l => by rw [hρE]
  have key := abs_le_of_abs_iteratedDirDeriv_weight_mul_le c' (j :: rest) hnd
    (contDiff_const.mul hWs) ρE (|r| * C3 * ((d : ℝ) + 2) ^ polyDim m * q3 ^ d +
      2 * (C2 * ((d : ℝ) + 2) ^ polyDim m * q2 ^ d))
    (fun l _ => by rw [hρEj]; exact hρ0 l) fun x hxbox _ => by
      rw [hh₁w, hd1]
      have hxn : ‖polyRadialCLM m p x‖ ≤ r := by
        rw [polyRadialCLM_apply, norm_symm_polySphereRadialPoint]
        refine le_trans (Real.sqrt_le_sqrt (Finset.sum_le_sum fun l _ => ?_)) hρ
        have hx := hxbox l (hall l)
        rw [hρEj] at hx
        exact pow_le_pow_left₀ hx.1 hx.2 2
      have hxj : |x j| ≤ |r| := by
        have hx := hxbox j (hall j)
        rw [hρEj] at hx
        have hρj : ρ j ≤ r := by
          refine le_trans ?_ hρ
          rw [show ρ j = Real.sqrt (ρ j ^ 2) from (Real.sqrt_sq (hρ0 j)).symm]
          exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun l => ρ l ^ 2)
            (fun l _ => sq_nonneg _) (Finset.mem_univ j))
        rw [abs_of_nonneg hx.1]
        exact hx.2.trans (hρj.trans (le_abs_self r))
      have hprod : ∀ vs : List (EuclideanSpace ℝ (Fin N)), (∀ v ∈ vs, ∃ l : Fin N,
          v = EuclideanSpace.single l 1) →
          ((vs.map (polyRadialCLM m p)).map fun v => ‖v‖).prod = 1 := by
        intro vs hvs
        refine List.prod_eq_one fun z hz => ?_
        simp only [List.map_map, List.mem_map, Function.comp_apply] at hz
        obtain ⟨v, hv, rfl⟩ := hz
        obtain ⟨l, rfl⟩ := hvs v hv
        exact norm_polyRadialCLM_single p l
      have hdirs : ∀ b, ∀ v ∈ dirList c rest ++ List.replicate b e, ∃ l : Fin N,
          v = EuclideanSpace.single l 1 := by
        intro b v hv
        rcases List.mem_append.1 hv with h1 | h1
        · obtain ⟨l, -, rfl⟩ := mem_dirList h1; exact ⟨l, rfl⟩
        · exact ⟨j, by rw [List.eq_of_mem_replicate h1, he]⟩
      have hb3 := hbd3 d ((dirList c rest ++ List.replicate (c j + 3) e).map
        (polyRadialCLM m p)) (by simp [hL2]; ring) s _ hxn
      have hb2 := hbd2 d ((dirList c rest ++ List.replicate (c j + 2) e).map
        (polyRadialCLM m p)) (by simp [hL2]) s _ hxn
      rw [hprod _ (hdirs _), mul_one] at hb3 hb2
      rw [hh, iteratedDirDeriv_comp_clm hus, iteratedDirDeriv_comp_clm hus]
      rw [hu]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_two]
      have hfin := add_le_add (mul_le_mul hxj hb3 (abs_nonneg _) (abs_nonneg r))
        (mul_le_mul_of_nonneg_left hb2 (by norm_num : (0 : ℝ) ≤ 2))
      refine hfin.trans (le_of_eq ?_)
      ring
  -- conclusion
  have hWρ : W ρE = euclideanCliffordCoordinateEquiv (polyDim m)
      (polySignTaylorDerivValue m f σ k d j ρ p) s := by
    rw [hW, polySignTaylorDerivValue, hcoord]
    simp only [hρEj]
  rw [← hWρ]
  have hq2 : q2 ^ d ≤ max q2 q3 ^ d := pow_le_pow_left₀ hq20 (le_max_left _ _) d
  have hq3 : q3 ^ d ≤ max q2 q3 ^ d := pow_le_pow_left₀ hq30 (le_max_right _ _) d
  calc |W ρE| ≤ |2 * W ρE| := by rw [abs_mul, abs_two]; linarith [abs_nonneg (W ρE)]
    _ ≤ _ := key
    _ ≤ |r| * C3 * ((d : ℝ) + 2) ^ polyDim m * max q2 q3 ^ d +
        2 * (C2 * ((d : ℝ) + 2) ^ polyDim m * max q2 q3 ^ d) := by
      gcongr
    _ = (|r| * C3 + 2 * C2) * ((d : ℝ) + 2) ^ polyDim m * max q2 q3 ^ d := by ring

/-- **The derivatives of the polynomial radial coefficients are bounded up to the block axes**
([DSS92, II.2.3.4, p. 239]): for `r < R` and a variable `j` there are `C ≥ 0`, `0 ≤ q < 1` with
`|(∂_j G_{d,i})(s)| ≤ C (d + 2)^m q^d` for every `d`, `i` and `s` with all `s_l ≥ 0` and
`√(∑_l s_l) ≤ r`. -/
theorem exists_abs_eval_pderiv_polySignTaylorCoeff_le (σ : Fin N → Bool) (k : Fin N → ℕ)
    (j : Fin N) {r : ℝ} (hr : r < R) :
    ∃ C q : ℝ, 0 ≤ C ∧ 0 ≤ q ∧ q < 1 ∧ ∀ (d : ℕ) (i : Fin (polySignDim m k))
      (s : Fin N → ℝ), (∀ l, 0 ≤ s l) → Real.sqrt (∑ l, s l) ≤ r →
      |MvPolynomial.eval s (MvPolynomial.pderiv j (polySignTaylorCoeff m f σ k d i))| ≤
        C * ((d : ℝ) + 2) ^ polyDim m * q ^ d :=
  exists_abs_eval_le_of_abs_polySignFrame_le hm σ k
    (fun d i => MvPolynomial.pderiv j (polySignTaylorCoeff m f σ k d i))
    (exists_abs_polySignTaylorDerivValue_le hm hn hΩ hf hD hB σ k j hr)

end Expansion

end CliffordAnalysis
