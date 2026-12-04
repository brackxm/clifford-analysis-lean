/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Polyaxial.Block.BlockSignDivision

/-!
# Dividing the Taylor pieces by `r^{σ+k}` in all blocks at once

`Polyaxial/Block/BlockSignDivision.lean` divides `Q_d(ρω) = ρ^{σ+k} V_d(ρ, ω)` by `ρ_l^{c_l}` for one
block `l`. This file divides by all the `ρ_j^{c_j}` at once, `c_j = k_j + σ_j`, with a bound
`C (d + 2)^m q^d` uniform up to the block axes ([DSS92, II.2.3.4, p. 239]): the division by `t^c`
(`abs_le_of_abs_iteratedDeriv_pow_mul_le`) is applied in one variable after the other, to the
mixed derivatives `∂_{ρ_1}^{c_1} ⋯ ∂_{ρ_N}^{c_N}` of `ρ ↦ Q_d(ρω)`, which are directional
derivatives of order `|c|` of the harmonic `Q_d` and so are bounded by the interior estimates
(`exists_abs_iteratedDirDeriv_polyaxialSignProjection_le`).

* `contDiff_iteratedDirDeriv`, `iteratedDirDeriv_append`, `iteratedDirDeriv_comp_clm`,
  `iteratedDirDeriv_replicate_mul_of_invariant` — calculus of iterated directional derivatives:
  smoothness, composition of lists, linear changes of variables, and factors constant along the
  direction.
* `weightList`, `dirList`, `abs_le_of_abs_iteratedDirDeriv_weight_mul_le` — **division by
  `∏_{j ∈ js} x_j^{c_j}`**: for `Ψ` smooth and `ρ_j ≥ 0`, if the derivative
  `∂^{c}(∏_j x_j^{c_j} Ψ)` is bounded by `B` on the box `0 ≤ x_j ≤ ρ_j`, then `|Ψ(ρ)| ≤ B`.
* `polyRadialCLM` — `ρ ↦ (ρ_1ω_1, …, ρ_Nω_N)` as a continuous linear map.
* `exists_abs_polySignTaylorValue_le` — **the division bound in all blocks**: for `r < R` there
  are `C ≥ 0`, `0 ≤ q < 1` with `|V_d(ρ, ω)_s| ≤ C (d + 2)^m q^d` for every `d`, coordinate `s`,
  `ω ∈ S` and `ρ` with all `ρ_j ≥ 0`, `√(∑_j ρ_j²) ≤ r`, the block axes included.

## Deviations from the source

The source does not estimate the pieces degree by degree. `V_d(ρ, ω) = ω^σ ∑_i G_{d,i}(ρ²) P_i(ω)`
is bounded uniformly in `ρ` up to the axes; the bound for the polynomial radial coefficients
`G_{d,i}` themselves (through a left inverse of the frame) and for their derivatives, and the
summation over `d`, are not done here.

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

/-- Iterated directional derivatives of a smooth function are smooth. -/
theorem contDiff_iteratedDirDeriv {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ ∞ u) :
    ∀ vs : List (EuclideanSpace ℝ (Fin n)), ContDiff ℝ ∞ (iteratedDirDeriv vs u)
  | [] => hu
  | v :: vs => by
    rw [iteratedDirDeriv_cons]
    exact ((contDiff_iteratedDirDeriv hu vs).fderiv_right (m := ∞) le_rfl).clm_apply
      contDiff_const

/-- `∂_{vs ++ ws} u = ∂_{vs} ∂_{ws} u`. -/
theorem iteratedDirDeriv_append (vs ws : List (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    iteratedDirDeriv (vs ++ ws) u = iteratedDirDeriv vs (iteratedDirDeriv ws u) := by
  simp only [iteratedDirDeriv, List.foldr_append]

/-- **Linear change of variables**: `∂_{vs}(u ∘ L)(x) = ∂_{L vs} u(L x)` for `u` smooth. -/
theorem iteratedDirDeriv_comp_clm {N : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiff ℝ ∞ u) (L : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    ∀ (vs : List (EuclideanSpace ℝ (Fin N))) (x : EuclideanSpace ℝ (Fin N)),
      iteratedDirDeriv vs (fun y => u (L y)) x = iteratedDirDeriv (vs.map L) u (L x)
  | [], x => rfl
  | v :: vs, x => by
    rw [iteratedDirDeriv_cons, List.map_cons, iteratedDirDeriv_cons]
    have h : iteratedDirDeriv vs (fun y => u (L y)) = iteratedDirDeriv (vs.map L) u ∘ L :=
      funext fun y => iteratedDirDeriv_comp_clm hu L vs y
    simp only [h]
    rw [fderiv_comp x (((contDiff_iteratedDirDeriv hu _).differentiable (by simp)) _)
      L.differentiableAt, L.fderiv]
    rfl

/-- **A factor constant along the direction**: if `w(y + t e) = w(y)`, then
`∂_e^k (w g) = w ∂_e^k g` for `w`, `g` smooth. -/
theorem iteratedDirDeriv_replicate_mul_of_invariant {w g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw : ContDiff ℝ ∞ w) (hg : ContDiff ℝ ∞ g) (e : EuclideanSpace ℝ (Fin n))
    (hinv : ∀ y (t : ℝ), w (y + t • e) = w y) :
    ∀ (k : ℕ) (x : EuclideanSpace ℝ (Fin n)),
      iteratedDirDeriv (List.replicate k e) (fun y => w y * g y) x =
        w x * iteratedDirDeriv (List.replicate k e) g x
  | 0, x => rfl
  | k + 1, x => by
    rw [List.replicate_succ, iteratedDirDeriv_cons, iteratedDirDeriv_cons]
    have h : iteratedDirDeriv (List.replicate k e) (fun y => w y * g y) =
        w * iteratedDirDeriv (List.replicate k e) g :=
      funext fun y => iteratedDirDeriv_replicate_mul_of_invariant hw hg e hinv k y
    simp only [h]
    have hwd : DifferentiableAt ℝ w x := (hw.differentiable (by simp)) x
    have hgd : DifferentiableAt ℝ (iteratedDirDeriv (List.replicate k e) g) x :=
      ((contDiff_iteratedDirDeriv hg _).differentiable (by simp)) x
    rw [fderiv_mul hwd hgd]
    have hw0 : fderiv ℝ w x e = 0 := by
      have h1 : HasDerivAt (fun t : ℝ => w (x + t • e)) (fderiv ℝ w x e) 0 := by
        have h2 : HasDerivAt (fun t : ℝ => x + t • e) e 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x
        have hw' : HasFDerivAt w (fderiv ℝ w x) (x + (0 : ℝ) • e) := by
          simpa using hwd.hasFDerivAt
        have h3 := hw'.comp_hasDerivAt (0 : ℝ) h2
        simpa [Function.comp_def] using h3
      have h4 : HasDerivAt (fun t : ℝ => w (x + t • e)) 0 0 := by
        simp only [hinv x]
        exact hasDerivAt_const _ _
      exact h1.unique h4
    simp [hw0]

end Calculus

/-! ## Division in several variables -/

section Division

variable {N : ℕ}

/-- The weight `∏_{j ∈ js} x_j^{c_j}`. -/
def weightList (c : Fin N → ℕ) : List (Fin N) → EuclideanSpace ℝ (Fin N) → ℝ
  | [], _ => 1
  | l :: js, y => y l ^ c l * weightList c js y

/-- The directions `e_j`, each `c_j` times, `j ∈ js`. -/
def dirList (c : Fin N → ℕ) : List (Fin N) → List (EuclideanSpace ℝ (Fin N))
  | [] => []
  | l :: js => dirList c js ++ List.replicate (c l) (EuclideanSpace.single l 1)

theorem length_dirList (c : Fin N → ℕ) :
    ∀ js : List (Fin N), (dirList c js).length = (js.map c).sum
  | [] => rfl
  | l :: js => by
    rw [dirList, List.length_append, length_dirList c js, List.length_replicate, List.map_cons,
      List.sum_cons, add_comm]

theorem contDiff_weightList (c : Fin N → ℕ) :
    ∀ js : List (Fin N), ContDiff ℝ ∞ (weightList c js)
  | [] => contDiff_const
  | l :: js => by
    have h : weightList c (l :: js) = fun y => y l ^ c l * weightList c js y := rfl
    rw [h]
    exact ((PiLp.proj 2 (fun _ : Fin N => ℝ) l).contDiff.pow _).mul (contDiff_weightList c js)

/-- The weight of `js` does not see the variable `l ∉ js`. -/
theorem weightList_add_smul_single (c : Fin N → ℕ) {l : Fin N} :
    ∀ {js : List (Fin N)}, l ∉ js → ∀ (y : EuclideanSpace ℝ (Fin N)) (t : ℝ),
      weightList c js (y + t • EuclideanSpace.single l 1) = weightList c js y
  | [], _, _, _ => rfl
  | j :: js, hl, y, t => by
    have hj : j ≠ l := fun h => hl (h ▸ List.mem_cons_self)
    have hl' : l ∉ js := fun h => hl (List.mem_cons_of_mem _ h)
    simp only [weightList, weightList_add_smul_single c hl' y t, PiLp.add_apply,
      PiLp.smul_apply, PiLp.single_apply, hj, ↓reduceIte, smul_zero, add_zero]

/-- **Division by `∏_{j ∈ js} x_j^{c_j}`**: for `Ψ` smooth, `ρ_j ≥ 0` (`j ∈ js`) and a bound
`|∂^{c}(∏_{j ∈ js} x_j^{c_j} Ψ)(x)| ≤ B` on the box `0 ≤ x_j ≤ ρ_j` (`j ∈ js`), `x_j = ρ_j`
otherwise, `|Ψ(ρ)| ≤ B`. -/
theorem abs_le_of_abs_iteratedDirDeriv_weight_mul_le (c : Fin N → ℕ) :
    ∀ (js : List (Fin N)), js.Nodup → ∀ {Ψ : EuclideanSpace ℝ (Fin N) → ℝ},
      ContDiff ℝ ∞ Ψ → ∀ (ρ : EuclideanSpace ℝ (Fin N)) (B : ℝ), (∀ j ∈ js, 0 ≤ ρ j) →
      (∀ x : EuclideanSpace ℝ (Fin N), (∀ j ∈ js, 0 ≤ x j ∧ x j ≤ ρ j) →
        (∀ j ∉ js, x j = ρ j) →
        |iteratedDirDeriv (dirList c js) (fun y => weightList c js y * Ψ y) x| ≤ B) →
      |Ψ ρ| ≤ B
  | [], _, Ψ, _, ρ, B, _, hB => by
    have h := hB ρ (by simp) (fun _ _ => rfl)
    simpa [dirList, weightList, iteratedDirDeriv] using h
  | l :: js, hnd, Ψ, hΨ, ρ, B, hρ, hB => by
    have hl : l ∉ js := (List.nodup_cons.1 hnd).1
    have hnd' : js.Nodup := (List.nodup_cons.1 hnd).2
    obtain ⟨e, he⟩ : ∃ e : EuclideanSpace ℝ (Fin N), e = EuclideanSpace.single l 1 := ⟨_, rfl⟩
    obtain ⟨G, hG⟩ : ∃ G : EuclideanSpace ℝ (Fin N) → ℝ, G = fun y => y l ^ c l * Ψ y :=
      ⟨_, rfl⟩
    have hGs : ContDiff ℝ ∞ G := by
      rw [hG]
      exact ((PiLp.proj 2 (fun _ : Fin N => ℝ) l).contDiff.pow _).mul hΨ
    obtain ⟨Ψl, hΨl⟩ : ∃ Ψl : EuclideanSpace ℝ (Fin N) → ℝ,
        Ψl = iteratedDirDeriv (List.replicate (c l) e) G := ⟨_, rfl⟩
    have hΨls : ContDiff ℝ ∞ Ψl := by rw [hΨl]; exact contDiff_iteratedDirDeriv hGs _
    obtain ⟨x0, hx0⟩ : ∃ x0 : EuclideanSpace ℝ (Fin N), x0 = ρ - ρ l • e := ⟨_, rfl⟩
    have hx0l : ∀ t : ℝ, (x0 + t • e) l = t := fun t => by
      rw [hx0, he]; simp
    have hx0j : ∀ (t : ℝ) (j : Fin N), j ≠ l → (x0 + t • e) j = ρ j := fun t j hj => by
      rw [hx0, he]; simp [hj]
    -- the induction hypothesis bounds `Ψ_l` on the segment `x0 + [0, ρ_l] e`
    have hseg : ∀ u ∈ Icc 0 (ρ l), |Ψl (x0 + u • e)| ≤ B := by
      intro u hu
      refine abs_le_of_abs_iteratedDirDeriv_weight_mul_le c js hnd' hΨls (x0 + u • e) B
        (fun j hj => by
          rw [hx0j u j (fun h => hl (h ▸ hj))]; exact hρ j (List.mem_cons_of_mem _ hj))
        fun x hxbox hxoff => ?_
      have hfun : (fun y => weightList c js y * Ψl y) =
          iteratedDirDeriv (List.replicate (c l) e)
            (fun y => weightList c (l :: js) y * Ψ y) := by
        funext y
        rw [hΨl, ← iteratedDirDeriv_replicate_mul_of_invariant (contDiff_weightList c js) hGs e
          (fun y t => by rw [he]; exact weightList_add_smul_single c hl y t)]
        congr 1
        funext z
        rw [hG]
        simp only [weightList]
        ring
      rw [hfun, ← iteratedDirDeriv_append,
        show dirList c js ++ List.replicate (c l) e = dirList c (l :: js) by rw [he]; rfl]
      refine hB x (fun j hj => ?_) (fun j hj => ?_)
      · rcases List.mem_cons.1 hj with rfl | hj'
        · rw [hxoff j hl, hx0l]; exact hu
        · have := hxbox j hj'
          rw [hx0j u j (fun h => hl (h ▸ hj'))] at this
          exact this
      · have hjl : j ≠ l := fun h => hj (h ▸ List.mem_cons_self)
        have hjs : j ∉ js := fun h => hj (List.mem_cons_of_mem _ h)
        rw [hxoff j hjs, hx0j u j hjl]
    -- the division by `t^{c_l}` along the segment
    have hψs : ContDiff ℝ ∞ fun t : ℝ => Ψ (x0 + t • e) :=
      hΨ.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
    have hres := abs_le_of_abs_iteratedDeriv_pow_mul_le (c l) hψs (hρ l List.mem_cons_self)
      (B := B) fun u hu => by
        have hfun : (fun t : ℝ => t ^ c l * Ψ (x0 + t • e)) = fun t => G (x0 + t • e) := by
          funext t; rw [hG]; beta_reduce; rw [hx0l]
        rw [hfun, iteratedDeriv_comp_add_smul hGs x0 e (c l) u, ← hΨl]
        exact hseg u hu
    have hρeq : x0 + ρ l • e = ρ := by rw [hx0]; abel
    rwa [hρeq] at hres

end Division

/-! ## The bound for `V_d` -/

variable {N : ℕ} {m : Fin N → ℕ}

/-- `ρ ↦ (ρ_1ω_1, …, ρ_Nω_N)`, as a continuous linear map. -/
def polyRadialCLM (m : Fin N → ℕ) (q : PolySphere m) :
    EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin (polyDim m)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun ρ => (euclideanSpaceEquiv (polyDim m)).symm
        (polySphereRadialPoint m (fun j => ρ j) q)
      map_add' := fun ρ ρ' => by
        rw [← map_add]
        congr 1
        funext i
        obtain ⟨j, r, rfl⟩ := exists_polyIndex_eq m i
        simp only [Pi.add_apply, polySphereRadialPoint_polyIndex, PiLp.add_apply]
        ring
      map_smul' := fun a ρ => by
        rw [RingHom.id_apply, ← map_smul]
        congr 1
        funext i
        obtain ⟨j, r, rfl⟩ := exists_polyIndex_eq m i
        simp only [Pi.smul_apply, polySphereRadialPoint_polyIndex, PiLp.smul_apply,
          smul_eq_mul]
        ring }

theorem polyRadialCLM_apply (q : PolySphere m) (ρ : EuclideanSpace ℝ (Fin N)) :
    polyRadialCLM m q ρ =
      (euclideanSpaceEquiv (polyDim m)).symm (polySphereRadialPoint m (fun j => ρ j) q) := rfl

/-- The directions `e_j` go to unit vectors. -/
theorem norm_polyRadialCLM_single (q : PolySphere m) (l : Fin N) :
    ‖polyRadialCLM m q (EuclideanSpace.single l 1)‖ = 1 := by
  have h : (fun j => (EuclideanSpace.single l (1 : ℝ) : EuclideanSpace ℝ (Fin N)) j) =
      Pi.single l 1 := by
    funext j
    simp [PiLp.single_apply, Pi.single_apply]
  rw [polyRadialCLM_apply, h, norm_symm_polySphereRadialPoint_single]

section Expansion

variable (hm : ∀ j, 0 < m j) (hn : 2 ≤ polyDim m)
  {f : EuclideanPoint (polyDim m) → EuclideanCliffordAlgebra (polyDim m)}
  {Ω : Set (EuclideanPoint (polyDim m))} (hΩ : IsOpen Ω) (hf : CliffordContDiffOn 2 f Ω)
  (hD : Set.EqOn (smoothDirac f) 0 Ω) {R : ℝ}
  (hB : ball (0 : EuclideanSpace ℝ (Fin (polyDim m))) R ⊆ euclideanSpaceEquiv (polyDim m) ⁻¹' Ω)
include hm hn hΩ hf hD hB

/-- **The division bound in all blocks** ([DSS92, II.2.3.4, p. 239]): for `r < R` there are
`C ≥ 0`, `0 ≤ q < 1` such that `|V_d(ρ, ω)_s| ≤ C (d + 2)^m q^d` for every `d`, coordinate `s`,
`ω ∈ S` and `ρ` with all `ρ_j ≥ 0` and `√(∑_j ρ_j²) ≤ r`, the block axes included:
`Q_d(ρω) = ρ^{σ+k} V_d(ρ, ω)` is divided by `ρ^{σ+k}` uniformly in `d`. -/
theorem exists_abs_polySignTaylorValue_le (σ : Fin N → Bool) (k : Fin N → ℕ) {r : ℝ}
    (hr : r < R) :
    ∃ C q : ℝ, 0 ≤ C ∧ 0 ≤ q ∧ q < 1 ∧ ∀ (d : ℕ) (s : Finset (Fin (polyDim m)))
      (p : PolySphere m) (ρ : Fin N → ℝ), (∀ j, 0 ≤ ρ j) → Real.sqrt (∑ j, ρ j ^ 2) ≤ r →
      |euclideanCliffordCoordinateEquiv (polyDim m) (polySignTaylorValue m f σ k d ρ p) s| ≤
        C * ((d : ℝ) + 2) ^ polyDim m * q ^ d := by
  obtain ⟨c, hc⟩ : ∃ c : Fin N → ℕ, c = fun j => k j + (σ j).toNat := ⟨_, rfl⟩
  obtain ⟨C, q, hC, hq0, hq1, hbd⟩ := exists_abs_iteratedDirDeriv_polyaxialSignProjection_le hm
    hn hΩ hf hD hB σ k hr ((List.finRange N).map c).sum
  refine ⟨C, q, hC, hq0, hq1, fun d s p ρ hρ0 hρ => ?_⟩
  obtain ⟨u, hu⟩ : ∃ u : EuclideanSpace ℝ (Fin (polyDim m)) → ℝ, u = fun v =>
      cliffordCoordinatesL2 (cliffordPolynomialRealize (polyDim m)
        (polyaxialSignProjection (polyBlock m) σ k (taylorPolynomial f 0 d))) v s := ⟨_, rfl⟩
  have hus : ContDiff ℝ ∞ u := by
    rw [hu]
    exact (contDiff_apply ℝ (fun _ => ℝ) s).comp (((cliffordPolynomialRealize_smooth _).of_le
      (by exact_mod_cast le_top)).comp (euclideanSpaceEquiv (polyDim m)).contDiff)
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : EuclideanSpace ℝ (Fin N) → ℝ, Ψ = fun x =>
      euclideanCliffordCoordinateEquiv (polyDim m)
        (polySignTaylorValue m f σ k d (fun j => x j) p) s := ⟨_, rfl⟩
  have hΨs : ContDiff ℝ ∞ Ψ := by
    rw [hΨ]
    exact (contDiff_coord_polySignTaylorValue f σ k d p s).comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N => ℝ)).contDiff
  have hweight : ∀ (js : List (Fin N)) (y : EuclideanSpace ℝ (Fin N)),
      weightList c js y = (js.map fun j => y j ^ c j).prod := by
    intro js y
    induction js with
    | nil => rfl
    | cons l js ih => simp [weightList, ih]
  have hwfull : ∀ y : EuclideanSpace ℝ (Fin N),
      weightList c (List.finRange N) y = ∏ j, y j ^ (k j + (σ j).toNat) := by
    intro y
    rw [hweight, ← Fin.prod_univ_def, hc]
  have hh : (fun y => weightList c (List.finRange N) y * Ψ y) =
      fun y => u (polyRadialCLM m p y) := by
    funext y
    rw [hwfull, hu, hΨ, polyRadialCLM_apply]
    simp only [cliffordCoordinatesL2, cliffordCoordinates, ContinuousLinearEquiv.apply_symm_apply,
      cliffordPolynomialRealize_polyaxialSignProjection_taylorPolynomial hm,
      polySignFrame_polySignTaylorTerm, map_smul, Pi.smul_apply, smul_eq_mul]
  obtain ⟨ρE, hρE⟩ : ∃ ρE : EuclideanSpace ℝ (Fin N), ρE = WithLp.toLp 2 ρ := ⟨_, rfl⟩
  have hρEj : ∀ j, ρE j = ρ j := fun j => by rw [hρE]
  have hfin : (fun j => ρE j) = ρ := funext hρEj
  have key := abs_le_of_abs_iteratedDirDeriv_weight_mul_le c (List.finRange N)
    (List.nodup_finRange N) hΨs ρE (C * ((d : ℝ) + 2) ^ polyDim m * q ^ d)
    (fun j _ => by rw [hρEj]; exact hρ0 j) fun x hxbox _ => by
      rw [hh, iteratedDirDeriv_comp_clm hus]
      have hxn : ‖polyRadialCLM m p x‖ ≤ r := by
        rw [polyRadialCLM_apply, norm_symm_polySphereRadialPoint]
        refine le_trans (Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ => ?_)) hρ
        have hx := hxbox j (List.mem_finRange j)
        rw [hρEj] at hx
        exact pow_le_pow_left₀ hx.1 hx.2 2
      have h := hbd d ((dirList c (List.finRange N)).map (polyRadialCLM m p))
        (by rw [List.length_map, length_dirList]) s _ hxn
      have hprod : (((dirList c (List.finRange N)).map (polyRadialCLM m p)).map
          fun v => ‖v‖).prod = 1 := by
        refine List.prod_eq_one fun a ha => ?_
        simp only [List.map_map, List.mem_map, Function.comp_apply] at ha
        obtain ⟨v, hv, rfl⟩ := ha
        have hvs : ∀ js : List (Fin N), v ∈ dirList c js →
            ∃ l, v = EuclideanSpace.single l 1 := by
          intro js
          induction js with
          | nil => simp [dirList]
          | cons l js ih =>
            intro hv'
            rcases List.mem_append.1 hv' with h1 | h1
            · exact ih h1
            · exact ⟨l, List.eq_of_mem_replicate h1⟩
        obtain ⟨l, rfl⟩ := hvs _ hv
        exact norm_polyRadialCLM_single p l
      rw [hprod, mul_one] at h
      simpa only [hu] using h
  rw [hΨ] at key
  simpa only [hfin] using key

end Expansion

end CliffordAnalysis
