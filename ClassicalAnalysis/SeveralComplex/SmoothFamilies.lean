/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.SeveralComplex.KoszulFamilies
public import ClassicalAnalysis.SeveralComplex.PolydiscExhaustion
public import ClassicalAnalysis.Algebra.WeylSystem

/-!
# Smooth functions on an open set of `ℂⁿ` and the `∂̄`-problem for coefficient families

The fourth step of the `∂̄`-problem. The smooth functions on an open set `U ⊆ ℂⁿ` are
realized as functions on `ℂⁿ` smooth on `U` and `0` off `U` (`smoothOn U`), so that the partial
derivatives, taken on `U` and set to `0` off it, are endomorphisms satisfying their relations
exactly:

* `smoothDirOp U v` — the derivative in the real direction `v`; `smoothWeylOn U` — with the
  multiplications by the real coordinates, the Weyl relations on `ℝ^{2n}` (`WeylSystem`), the
  directions `eⱼ`, `i eⱼ`;
* `smoothDz U j`, `smoothDzc U j` — `∂_{zⱼ} = ½(∂_{xⱼ} − i∂_{yⱼ})`, `∂_{z̄ⱼ} = ½(∂_{xⱼ} + i∂_{yⱼ})`,
  pairwise commuting, with `∑ⱼ ∂_{zⱼ}∂_{z̄ⱼ} = ¼Δ` (`sum_smoothDz_mul_smoothDzc`);
* `smoothConj` — complex conjugation of the values, with `conj ∂_{zⱼ} = ∂_{z̄ⱼ} conj`;
* on the families `Finset (Fin n) → smoothOn U` (forms `∑_K f_K w_K`), the four Koszul operators
  `xDel U = ∑ w_k ∧ ∂_{z_k}`, `xDbar U = ∑ w_k ∧ ∂_{z̄_k}`, `yDel U = ∑ w_k*⌋ ∂_{z_k}`,
  `yDbar U = ∑ w_k*⌋ ∂_{z̄_k}` of `KoszulFamilies.lean`;
* `DbarSolvable U` — the `∂̄`-problem on `U` for `(0, q)`-forms in the form of
  `PolydiscExhaustion.lean`, true on open polydiscs and on `ℂⁿ` (`dbarSolvable_openPolydisc`,
  `dbarSolvable_univ`, [Hör90, Theorem 2.3.3]);
* **the four Poincaré lemmata of the families** on such a `U`: a `w ∧ ∂̄`-closed family of degree
  `d + 1` is `xDbar U α` with `α` of degree `d` (`exists_xDbar_eq`), the `∂` version by conjugation
  (`exists_xDel_eq`), and the contraction versions through the complement map `⋆`, which turns
  `w*⌋` into `w ∧` (`exists_yDbar_eq`, `exists_yDel_eq`, degree `d < n`);
* **the harmonic refinements**, for `U` on which `Δ` is onto (`LapSurj U`): the primitives can be
  taken in the kernel of the adjoint operator (`exists_xDel_eq_yDbar_eq_zero` and its three
  companions), the algebra of [BDeSLS13, Theorem 5'].

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Set Complex TopologicalSpace
open scoped ContDiff Classical ComplexConjugate

namespace ClassicalAnalysis.SeveralComplex

variable {n : ℕ}

/-! ## The smooth functions on `U` -/

/-- **The smooth functions on an open `U ⊆ ℂⁿ`**, as functions on `ℂⁿ` vanishing off `U`. -/
def smoothOn (U : Opens (Fin n → ℂ)) : Submodule ℂ ((Fin n → ℂ) → ℂ) where
  carrier := {f | ContDiffOn ℝ ∞ f U ∧ ∀ z ∉ U, f z = 0}
  add_mem' {f g} hf hg := ⟨hf.1.add hg.1, fun z hz => by simp [hf.2 z hz, hg.2 z hz]⟩
  zero_mem' := ⟨contDiffOn_const, fun _ _ => rfl⟩
  smul_mem' c f hf := ⟨hf.1.const_smul c, fun z hz => by simp [hf.2 z hz]⟩

/-- The elements of `smoothOn U`, a type of its own so that its additive structure has one
source (the tensor products of `FockFamilies.lean` need it). -/
def SmoothOn (U : Opens (Fin n → ℂ)) := ↥(smoothOn U)

instance (U : Opens (Fin n → ℂ)) : AddCommGroup (SmoothOn U) := Submodule.addCommGroup _

instance (U : Opens (Fin n → ℂ)) : Module ℂ (SmoothOn U) := Submodule.module _

instance (U : Opens (Fin n → ℂ)) : CoeFun (SmoothOn U) (fun _ => (Fin n → ℂ) → ℂ) :=
  ⟨fun f => (show ↥(smoothOn U) from f).1⟩

/-- An element of `SmoothOn U` from a function smooth on `U` and `0` off `U`. -/
def SmoothOn.mk {U : Opens (Fin n → ℂ)} (f : (Fin n → ℂ) → ℂ) (hf : ContDiffOn ℝ ∞ f U)
    (h0 : ∀ z ∉ U, f z = 0) : SmoothOn U :=
  (⟨f, hf, h0⟩ : ↥(smoothOn U))

@[simp]
theorem SmoothOn.mk_apply {U : Opens (Fin n → ℂ)} (f : (Fin n → ℂ) → ℂ) (hf : ContDiffOn ℝ ∞ f U)
    (h0 : ∀ z ∉ U, f z = 0) (z : Fin n → ℂ) : SmoothOn.mk f hf h0 z = f z := rfl

namespace SmoothOn

variable {U : Opens (Fin n → ℂ)}

theorem contDiffOn (f : SmoothOn U) : ContDiffOn ℝ ∞ f U := (show ↥(smoothOn U) from f).2.1

theorem eq_zero (f : SmoothOn U) {z : Fin n → ℂ} (hz : z ∉ U) : f z = 0 :=
  (show ↥(smoothOn U) from f).2.2 z hz

theorem contDiffAt (f : SmoothOn U) {z : Fin n → ℂ} (hz : z ∈ U) : ContDiffAt ℝ ∞ f z :=
  f.contDiffOn.contDiffAt (U.isOpen.mem_nhds hz)

theorem differentiableAt (f : SmoothOn U) {z : Fin n → ℂ} (hz : z ∈ U) :
    DifferentiableAt ℝ f z :=
  (f.contDiffAt hz).differentiableAt (by simp)

@[ext]
theorem ext {f g : SmoothOn U} (h : ∀ z, f z = g z) : f = g :=
  Subtype.ext (p := fun f => f ∈ smoothOn U) (funext h)

@[simp] theorem add_apply (f g : SmoothOn U) (z : Fin n → ℂ) : (f + g) z = f z + g z := rfl
@[simp] theorem sub_apply (f g : SmoothOn U) (z : Fin n → ℂ) : (f - g) z = f z - g z := rfl
@[simp] theorem neg_apply (f : SmoothOn U) (z : Fin n → ℂ) : (-f) z = -f z := rfl
@[simp] theorem zero_apply (z : Fin n → ℂ) : (0 : SmoothOn U) z = 0 := rfl
@[simp] theorem smul_apply (c : ℂ) (f : SmoothOn U) (z : Fin n → ℂ) : (c • f) z = c * f z := rfl

@[simp] theorem sum_apply {ι : Type*} (s : Finset ι) (f : ι → SmoothOn U) (z : Fin n → ℂ) :
    (∑ i ∈ s, f i) z = ∑ i ∈ s, f i z := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]

/-- A function smooth on `U`, cut off to `0` off `U`. -/
def ofContDiffOn (f : (Fin n → ℂ) → ℂ) (hf : ContDiffOn ℝ ∞ f U) : SmoothOn U :=
  SmoothOn.mk (fun z => if z ∈ U then f z else 0) (hf.congr fun _ hz => ite_eq_left hz)
    fun _ hz => ite_eq_right hz

theorem ofContDiffOn_apply (f : (Fin n → ℂ) → ℂ) (hf : ContDiffOn ℝ ∞ f U) (z : Fin n → ℂ) :
    ofContDiffOn f hf z = if z ∈ U then f z else 0 := rfl

theorem ofContDiffOn_eventuallyEq (f : (Fin n → ℂ) → ℂ) (hf : ContDiffOn ℝ ∞ f U) {z : Fin n → ℂ}
    (hz : z ∈ U) : (ofContDiffOn f hf : (Fin n → ℂ) → ℂ) =ᶠ[𝓝 z] f :=
  eventually_of_mem (U.isOpen.mem_nhds hz) fun _ hy => ite_eq_left hy

end SmoothOn

/-! ## Derivatives -/

/-- **The derivative in the real direction `v`** on `smoothOn U`. -/
def smoothDirOp (U : Opens (Fin n → ℂ)) (v : Fin n → ℂ) : Module.End ℂ (SmoothOn U) where
  toFun f := SmoothOn.ofContDiffOn (fun z => fderiv ℝ f z v)
    ((f.contDiffOn.fderiv_of_isOpen U.isOpen (m := ∞) le_rfl).clm_apply contDiffOn_const)
  map_add' f g := SmoothOn.ext fun z => by
    simp only [SmoothOn.ofContDiffOn_apply, SmoothOn.add_apply]
    split_ifs with hz
    · show fderiv ℝ (fun y => f y + g y) z v = _
      rw [fderiv_fun_add (f.differentiableAt hz) (g.differentiableAt hz)]
      rfl
    · simp
  map_smul' c f := SmoothOn.ext fun z => by
    simp only [SmoothOn.ofContDiffOn_apply, SmoothOn.smul_apply, RingHom.id_apply]
    split_ifs with hz
    · show fderiv ℝ (fun y => c • f y) z v = _
      rw [fderiv_fun_const_smul (f.differentiableAt hz)]
      rfl
    · simp

theorem smoothDirOp_apply (U : Opens (Fin n → ℂ)) (v : Fin n → ℂ) (f : SmoothOn U)
    (z : Fin n → ℂ) : smoothDirOp U v f z = if z ∈ U then fderiv ℝ f z v else 0 := rfl

/-- The second derivatives on `U`. -/
theorem smoothDirOp_smoothDirOp_apply {U : Opens (Fin n → ℂ)} (v w : Fin n → ℂ) (f : SmoothOn U)
    {z : Fin n → ℂ} (hz : z ∈ U) :
    smoothDirOp U v (smoothDirOp U w f) z = fderiv ℝ (fderiv ℝ f) z v w := by
  rw [smoothDirOp_apply, ite_eq_left hz]
  have hev : (smoothDirOp U w f : (Fin n → ℂ) → ℂ) =ᶠ[𝓝 z] fun y => fderiv ℝ f y w :=
    eventually_of_mem (U.isOpen.mem_nhds hz) fun y hy => by
      have hy' : y ∈ U := hy
      rw [smoothDirOp_apply, ite_eq_left hy']
  rw [hev.fderiv_eq]
  have hD : DifferentiableAt ℝ (fderiv ℝ f) z :=
    ((f.contDiffAt hz).fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
  rw [fderiv_clm_apply hD (differentiableAt_const w)]
  simp

/-- The derivatives commute. -/
theorem smoothDirOp_comm (U : Opens (Fin n → ℂ)) (v w : Fin n → ℂ) :
    Commute (smoothDirOp U v) (smoothDirOp U w) := by
  refine LinearMap.ext fun f => SmoothOn.ext fun z => ?_
  simp only [mul_apply_eq_comp]
  by_cases hz : z ∈ U
  · rw [smoothDirOp_smoothDirOp_apply _ _ _ hz, smoothDirOp_smoothDirOp_apply _ _ _ hz]
    exact ((f.contDiffAt hz).isSymmSndFDerivAt (by simp)) v w
  · rw [smoothDirOp_apply, smoothDirOp_apply, ite_eq_right hz, ite_eq_right hz]

/-- The real directions `eⱼ`, `i eⱼ` of `ℂⁿ = ℝ^{2n}`. -/
def realDir : Fin (n + n) → (Fin n → ℂ) :=
  Fin.addCases (fun j => Pi.single j 1) (fun j => Pi.single j I)

/-- The real coordinates `xⱼ = Re zⱼ`, `yⱼ = Im zⱼ`. -/
def realCoord (i : Fin (n + n)) : (Fin n → ℂ) →L[ℝ] ℝ :=
  Fin.addCases (fun j => reCLM.comp (ContinuousLinearMap.proj j))
    (fun j => imCLM.comp (ContinuousLinearMap.proj j)) i

theorem realDir_castAdd (j : Fin n) : realDir (Fin.castAdd n j) = Pi.single j 1 :=
  Fin.addCases_left _

theorem realDir_natAdd (j : Fin n) : realDir (Fin.natAdd n j) = Pi.single j I :=
  Fin.addCases_right _

theorem realCoord_castAdd (j : Fin n) (z : Fin n → ℂ) :
    realCoord (Fin.castAdd n j) z = (z j).re := by
  rw [realCoord, Fin.addCases_left]; rfl

theorem realCoord_natAdd (j : Fin n) (z : Fin n → ℂ) :
    realCoord (Fin.natAdd n j) z = (z j).im := by
  rw [realCoord, Fin.addCases_right]; rfl

theorem realCoord_realDir (i k : Fin (n + n)) :
    realCoord i (realDir k) = if k = i then 1 else 0 := by
  induction i using Fin.addCases with
  | left a =>
    induction k using Fin.addCases with
    | left b =>
      rw [realCoord_castAdd, realDir_castAdd]
      by_cases h : b = a
      · subst h; simp
      · simp [Ne.symm h, h]
    | right b =>
      have : Fin.natAdd n b ≠ Fin.castAdd n a := by simp [Fin.ext_iff]; omega
      rw [realCoord_castAdd, realDir_natAdd, ite_eq_right this]
      by_cases h : a = b
      · subst h; simp
      · simp [h]
  | right a =>
    induction k using Fin.addCases with
    | left b =>
      have : Fin.castAdd n b ≠ Fin.natAdd n a := by simp [Fin.ext_iff]; omega
      rw [realCoord_natAdd, realDir_castAdd, ite_eq_right this]
      by_cases h : a = b
      · subst h; simp
      · simp [h]
    | right b =>
      rw [realCoord_natAdd, realDir_natAdd]
      by_cases h : b = a
      · subst h; simp
      · simp [Ne.symm h, h]

/-- The multiplication by the real coordinate `xᵢ`. -/
def smoothCoordOp (U : Opens (Fin n → ℂ)) (i : Fin (n + n)) : Module.End ℂ (SmoothOn U) where
  toFun f := SmoothOn.mk (fun z => (realCoord i z : ℂ) * f z)
    ((ofRealCLM.contDiff.comp (realCoord i).contDiff).contDiffOn.mul f.contDiffOn)
    fun z hz => by simp [f.eq_zero hz]
  map_add' f g := SmoothOn.ext fun z => by
    show (realCoord i z : ℂ) * (f z + g z) = (realCoord i z : ℂ) * f z + (realCoord i z : ℂ) * g z
    ring
  map_smul' c f := SmoothOn.ext fun z => by
    show (realCoord i z : ℂ) * (c * f z) = c * ((realCoord i z : ℂ) * f z)
    ring

private theorem smoothCoordOp_apply (U : Opens (Fin n → ℂ)) (i : Fin (n + n)) (f : SmoothOn U)
    (z : Fin n → ℂ) : smoothCoordOp U i f z = (realCoord i z : ℂ) * f z := rfl

/-- **The Weyl relations on `smoothOn U`**: `∂ᵢ`, `xᵢ` in the coordinates `x₁, …, xₙ, y₁, …, yₙ`. -/
def smoothWeylOn (U : Opens (Fin n → ℂ)) : WeylSystem (Module.End ℂ (SmoothOn U)) (n + n) where
  D i := smoothDirOp U (realDir i)
  X i := smoothCoordOp U i
  D_comm i j := smoothDirOp_comm U _ _
  X_comm i j := LinearMap.ext fun f => SmoothOn.ext fun z => by
    simp only [mul_apply_eq_comp, smoothCoordOp_apply]; ring
  D_X i j := LinearMap.ext fun f => SmoothOn.ext fun z => by
    simp only [LinearMap.add_apply, mul_apply_eq_comp, SmoothOn.add_apply, smoothDirOp_apply,
      smoothCoordOp_apply]
    by_cases hz : z ∈ U
    · rw [ite_eq_left hz, ite_eq_left hz]
      change fderiv ℝ (fun y => (realCoord j y : ℂ) * f y) z (realDir i) = _
      have hc : DifferentiableAt ℝ (fun y => (realCoord j y : ℂ)) z :=
        (ofRealCLM.comp (realCoord j)).differentiableAt
      rw [fderiv_fun_mul hc (f.differentiableAt hz)]
      have hd : fderiv ℝ (fun y => (realCoord j y : ℂ)) z = ofRealCLM.comp (realCoord j) :=
        (ofRealCLM.comp (realCoord j)).fderiv
      simp only [add_apply, smul_apply, hd,
        ContinuousLinearMap.comp_apply, ofRealCLM_apply, realCoord_realDir, smul_eq_mul]
      split_ifs <;> simp
    · rw [ite_eq_right hz, ite_eq_right hz]
      split_ifs <;> simp [f.eq_zero hz]

/-- **`∂_{zⱼ} = ½(∂_{xⱼ} − i∂_{yⱼ})`** on `smoothOn U`. -/
def smoothDz (U : Opens (Fin n → ℂ)) (j : Fin n) : Module.End ℂ (SmoothOn U) :=
  (1 / 2 : ℂ) • (smoothDirOp U (Pi.single j 1) - I • smoothDirOp U (Pi.single j I))

/-- **`∂_{z̄ⱼ} = ½(∂_{xⱼ} + i∂_{yⱼ})`** on `smoothOn U`. -/
def smoothDzc (U : Opens (Fin n → ℂ)) (j : Fin n) : Module.End ℂ (SmoothOn U) :=
  (1 / 2 : ℂ) • (smoothDirOp U (Pi.single j 1) + I • smoothDirOp U (Pi.single j I))

/-- The partial Wirtinger derivative `∂ⱼf(z) = ½(∂_{xⱼ}f − i∂_{yⱼ}f)(z)` on `ℂⁿ`. -/
def partialDel (f : (Fin n → ℂ) → ℂ) (j : Fin n) (z : Fin n → ℂ) : ℂ :=
  (2 : ℂ)⁻¹ * (fderiv ℝ f z (Pi.single j 1) - I * fderiv ℝ f z (Pi.single j I))

theorem smoothDz_apply (U : Opens (Fin n → ℂ)) (j : Fin n) (f : SmoothOn U)
    (z : Fin n → ℂ) :
    smoothDz U j f z = if z ∈ U then partialDel f j z else 0 := by
  simp only [smoothDz, LinearMap.smul_apply, LinearMap.sub_apply, SmoothOn.smul_apply,
    SmoothOn.sub_apply, smoothDirOp_apply, partialDel]
  split_ifs <;> ring

theorem smoothDzc_apply (U : Opens (Fin n → ℂ)) (j : Fin n) (f : SmoothOn U)
    (z : Fin n → ℂ) :
    smoothDzc U j f z = if z ∈ U then partialDbar f j z else 0 := by
  simp only [smoothDzc, LinearMap.smul_apply, LinearMap.add_apply, SmoothOn.smul_apply,
    SmoothOn.add_apply, smoothDirOp_apply, partialDbar]
  split_ifs <;> ring

theorem smoothWeylOn_D_castAdd (U : Opens (Fin n → ℂ)) (j : Fin n) :
    (smoothWeylOn U).D (Fin.castAdd n j) = smoothDirOp U (Pi.single j 1) := by
  rw [← realDir_castAdd]; rfl

theorem smoothWeylOn_D_natAdd (U : Opens (Fin n → ℂ)) (j : Fin n) :
    (smoothWeylOn U).D (Fin.natAdd n j) = smoothDirOp U (Pi.single j I) := by
  rw [← realDir_natAdd]; rfl

private theorem commute_lin {M : Type*} [AddCommGroup M] [Module ℂ M] {a b c d : Module.End ℂ M}
    (hac : Commute a c) (had : Commute a d) (hbc : Commute b c) (hbd : Commute b d) (s t u w : ℂ) :
    Commute (s • (a + t • b)) (u • (c + w • d)) :=
  (((hac.add_right (had.smul_right w)).add_left
    ((hbc.add_right (hbd.smul_right w)).smul_left t)).smul_left s).smul_right u

private theorem smoothDz_eq (U : Opens (Fin n → ℂ)) (j : Fin n) :
    smoothDz U j =
      (1 / 2 : ℂ) • (smoothDirOp U (Pi.single j 1) + (-I) • smoothDirOp U (Pi.single j I)) := by
  rw [smoothDz]; module

theorem commute_smoothDz_smoothDzc (U : Opens (Fin n → ℂ)) (j k : Fin n) :
    Commute (smoothDz U j) (smoothDzc U k) := by
  rw [smoothDz_eq, smoothDzc]
  exact commute_lin (smoothDirOp_comm U _ _) (smoothDirOp_comm U _ _) (smoothDirOp_comm U _ _)
    (smoothDirOp_comm U _ _) _ _ _ _

theorem commute_smoothDz (U : Opens (Fin n → ℂ)) (j k : Fin n) :
    Commute (smoothDz U j) (smoothDz U k) := by
  rw [smoothDz_eq, smoothDz_eq]
  exact commute_lin (smoothDirOp_comm U _ _) (smoothDirOp_comm U _ _) (smoothDirOp_comm U _ _)
    (smoothDirOp_comm U _ _) _ _ _ _

theorem commute_smoothDzc (U : Opens (Fin n → ℂ)) (j k : Fin n) :
    Commute (smoothDzc U j) (smoothDzc U k) := by
  rw [smoothDzc, smoothDzc]
  exact commute_lin (smoothDirOp_comm U _ _) (smoothDirOp_comm U _ _) (smoothDirOp_comm U _ _)
    (smoothDirOp_comm U _ _) _ _ _ _

private theorem half_mul_half {M : Type*} [AddCommGroup M] [Module ℂ M] (A B : Module.End ℂ M)
    (hc : A * B = B * A) :
    ((1 / 2 : ℂ) • (A - I • B)) * ((1 / 2 : ℂ) • (A + I • B)) = (1 / 4 : ℂ) • (A * A + B * B) := by
  rw [smul_mul_smul_comm, sub_mul, mul_add, mul_add, smul_mul_assoc, mul_smul_comm, smul_mul_assoc,
    mul_smul_comm, smul_smul, I_mul_I, hc]
  module

/-- **`∂_{zⱼ}∂_{z̄ⱼ} = ¼(∂²_{xⱼ} + ∂²_{yⱼ})`**. -/
private theorem smoothDz_mul_smoothDzc (U : Opens (Fin n → ℂ)) (j : Fin n) :
    smoothDz U j * smoothDzc U j = (1 / 4 : ℂ) • ((smoothWeylOn U).D (Fin.castAdd n j) *
      (smoothWeylOn U).D (Fin.castAdd n j) +
        (smoothWeylOn U).D (Fin.natAdd n j) * (smoothWeylOn U).D (Fin.natAdd n j)) := by
  rw [smoothWeylOn_D_castAdd, smoothWeylOn_D_natAdd, smoothDz, smoothDzc]
  exact half_mul_half _ _ (smoothDirOp_comm U _ _).eq

/-- **`∑ⱼ ∂_{zⱼ}∂_{z̄ⱼ} = ¼Δ`**. -/
theorem sum_smoothDz_mul_smoothDzc (U : Opens (Fin n → ℂ)) :
    ∑ j, smoothDz U j * smoothDzc U j = (1 / 4 : ℂ) • (smoothWeylOn U).laplacian := by
  simp only [smoothDz_mul_smoothDzc, WeylSystem.laplacian, Fin.sum_univ_add, ← Finset.smul_sum,
    Finset.sum_add_distrib]

/-! ## Conjugation -/

/-- **Complex conjugation of the values**, a conjugate-linear map. -/
def smoothConj (U : Opens (Fin n → ℂ)) : SmoothOn U →ₗ⋆[ℂ] SmoothOn U where
  toFun f := SmoothOn.mk (fun z => conj (f z))
    (conjCLE.toContinuousLinearMap.contDiff.comp_contDiffOn f.contDiffOn : _)
    fun z hz => by simp [f.eq_zero hz]
  map_add' f g := SmoothOn.ext fun z => by
    show conj (f z + g z) = conj (f z) + conj (g z)
    simp
  map_smul' c f := SmoothOn.ext fun z => by
    show conj (c * f z) = conj c * conj (f z)
    simp

private theorem smoothConj_apply (U : Opens (Fin n → ℂ)) (f : SmoothOn U) (z : Fin n → ℂ) :
    smoothConj U f z = conj (f z) := rfl

private theorem smoothConj_smoothConj (U : Opens (Fin n → ℂ)) (f : SmoothOn U) :
    smoothConj U (smoothConj U f) = f :=
  SmoothOn.ext fun z => by simp [smoothConj_apply]

private theorem fderiv_conj_apply {U : Opens (Fin n → ℂ)} (f : SmoothOn U) {z : Fin n → ℂ}
    (hz : z ∈ U) (v : Fin n → ℂ) : fderiv ℝ (smoothConj U f) z v = conj (fderiv ℝ f z v) := by
  have h : HasFDerivAt (fun y => conj (f y))
      (conjCLE.toContinuousLinearMap.comp (fderiv ℝ f z)) z :=
    conjCLE.toContinuousLinearMap.hasFDerivAt.comp z (f.differentiableAt hz).hasFDerivAt
  exact congrArg (· v) h.fderiv

/-- **`conj ∂_{zⱼ} = ∂_{z̄ⱼ} conj`**. -/
private theorem smoothConj_smoothDz (U : Opens (Fin n → ℂ)) (j : Fin n) (f : SmoothOn U) :
    smoothConj U (smoothDz U j f) = smoothDzc U j (smoothConj U f) := by
  refine SmoothOn.ext fun z => ?_
  rw [smoothConj_apply, smoothDz_apply, smoothDzc_apply]
  split_ifs with hz
  · simp only [partialDel, partialDbar, fderiv_conj_apply f hz, map_mul, map_sub, map_inv₀,
      map_ofNat, conj_I]
    ring
  · simp

/-! ## The Koszul operators on the families -/

/-- The forms `∑_K f_K w_K` with coefficients smooth on `U`. -/
abbrev SmoothFam (U : Opens (Fin n → ℂ)) := Finset (Fin n) → SmoothOn U

/-- `∑ w_k ∧ ∂_{z_k}`. -/
def xDel (U : Opens (Fin n → ℂ)) : Module.End ℂ (SmoothFam U) :=
  ∑ k, kWedge k * famL (smoothDz U k)

/-- `∑ w_k ∧ ∂_{z̄_k}`: `∂̄` on `(0, q)`-forms. -/
def xDbar (U : Opens (Fin n → ℂ)) : Module.End ℂ (SmoothFam U) :=
  ∑ k, kWedge k * famL (smoothDzc U k)

/-- `∑ w_k*⌋ ∂_{z_k}`. -/
def yDel (U : Opens (Fin n → ℂ)) : Module.End ℂ (SmoothFam U) :=
  ∑ k, kContr k * famL (smoothDz U k)

/-- `∑ w_k*⌋ ∂_{z̄_k}`. -/
def yDbar (U : Opens (Fin n → ℂ)) : Module.End ℂ (SmoothFam U) :=
  ∑ k, kContr k * famL (smoothDzc U k)

private theorem xDel_sq (U : Opens (Fin n → ℂ)) : xDel U * xDel U = 0 :=
  koszul_sq_eq_zero _ fun j k => (commute_smoothDz U j k).eq

private theorem xDbar_sq (U : Opens (Fin n → ℂ)) : xDbar U * xDbar U = 0 :=
  koszul_sq_eq_zero _ fun j k => (commute_smoothDzc U j k).eq

private theorem yDel_sq (U : Opens (Fin n → ℂ)) : yDel U * yDel U = 0 :=
  koszulContr_sq_eq_zero _ fun j k => (commute_smoothDz U j k).eq

private theorem yDbar_sq (U : Opens (Fin n → ℂ)) : yDbar U * yDbar U = 0 :=
  koszulContr_sq_eq_zero _ fun j k => (commute_smoothDzc U j k).eq

/-- `{∑ w ∧ ∂, ∑ w*⌋ ∂̄} = ¼Δ`. -/
private theorem xDel_mul_yDbar_add (U : Opens (Fin n → ℂ)) :
    xDel U * yDbar U + yDbar U * xDel U = famL ((1 / 4 : ℂ) • (smoothWeylOn U).laplacian) := by
  rw [xDel, yDbar, koszul_mul_add _ _ fun j k => (commute_smoothDz_smoothDzc U j k).eq.symm,
    sum_smoothDz_mul_smoothDzc]

/-- `{∑ w ∧ ∂̄, ∑ w*⌋ ∂} = ¼Δ`. -/
private theorem xDbar_mul_yDel_add (U : Opens (Fin n → ℂ)) :
    xDbar U * yDel U + yDel U * xDbar U = famL ((1 / 4 : ℂ) • (smoothWeylOn U).laplacian) := by
  rw [xDbar, yDel, koszul_mul_add _ _ fun j k => (commute_smoothDz_smoothDzc U k j).eq,
    ← sum_smoothDz_mul_smoothDzc]
  congr 1
  exact Finset.sum_congr rfl fun j _ => (commute_smoothDz_smoothDzc U j j).eq.symm

/-- Conjugation of the coefficients. -/
private def famConj (U : Opens (Fin n → ℂ)) : SmoothFam U →ₗ⋆[ℂ] SmoothFam U where
  toFun f K := smoothConj U (f K)
  map_add' _ _ := funext fun _ => map_add _ _ _
  map_smul' _ _ := funext fun _ => (smoothConj U).map_smulₛₗ _ _

private theorem famConj_famConj (U : Opens (Fin n → ℂ)) (f : SmoothFam U) :
    famConj U (famConj U f) = f := funext fun K => smoothConj_smoothConj U (f K)

private theorem conj_koszulSign (k : Fin n) (K : Finset (Fin n)) :
    conj (koszulSign k K) = koszulSign k K := by
  simp [koszulSign]

private theorem famConj_kWedge (U : Opens (Fin n → ℂ)) (k : Fin n) (f : SmoothFam U) :
    famConj U (kWedge k f) = kWedge k (famConj U f) := funext fun K => by
  change smoothConj U (kWedge k f K) = _
  rw [kWedge_apply, kWedge_apply]
  split_ifs
  · rw [(smoothConj U).map_smulₛₗ, conj_koszulSign]; rfl
  · exact map_zero _

private theorem famConj_kContr (U : Opens (Fin n → ℂ)) (k : Fin n) (f : SmoothFam U) :
    famConj U (kContr k f) = kContr k (famConj U f) := funext fun K => by
  change smoothConj U (kContr k f K) = _
  rw [kContr_apply, kContr_apply]
  split_ifs
  · exact map_zero _
  · rw [(smoothConj U).map_smulₛₗ, conj_koszulSign]; rfl

private theorem famConj_xDel (U : Opens (Fin n → ℂ)) (f : SmoothFam U) :
    famConj U (xDel U f) = xDbar U (famConj U f) := by
  simp only [xDel, xDbar, LinearMap.sum_apply, map_sum, mul_apply_eq_comp, famConj_kWedge]
  refine Finset.sum_congr rfl fun k _ => congrArg _ (funext fun K => ?_)
  exact smoothConj_smoothDz U k (f K)

private theorem famConj_yDel (U : Opens (Fin n → ℂ)) (f : SmoothFam U) :
    famConj U (yDel U f) = yDbar U (famConj U f) := by
  simp only [yDel, yDbar, LinearMap.sum_apply, map_sum, mul_apply_eq_comp, famConj_kContr]
  refine Finset.sum_congr rfl fun k _ => congrArg _ (funext fun K => ?_)
  exact smoothConj_smoothDz U k (f K)

private theorem isDeg_famConj (U : Opens (Fin n → ℂ)) {d : ℕ} {f : SmoothFam U} (hf : IsDeg d f) :
    IsDeg d (famConj U f) := fun K hK => by
  change smoothConj U (f K) = 0
  rw [hf K hK, map_zero]

/-! ## The `∂̄`-problem on `U` -/

/-- **The `∂̄`-problem is solvable on `U`**: a `∂̄`-closed form smooth on `U` with no component of
degree `0` is `∂̄u` on `U` for a form `u` smooth on `U`. -/
def DbarSolvable (U : Opens (Fin n → ℂ)) : Prop :=
  ∀ f : DbarForm n, (∀ K, ContDiffOn ℝ ∞ (f K) U) → EqOn (f ∅) 0 U →
    (∀ K, EqOn (dbarForm f K) 0 U) →
    ∃ u : DbarForm n, (∀ K, ContDiffOn ℝ ∞ (u K) U) ∧ ∀ K, EqOn (dbarForm u K) (f K) U

/-- The open polydisc as an open set. -/
def openPolydiscOpens (c : Fin n → ℂ) (R : Fin n → ℝ) : Opens (Fin n → ℂ) :=
  ⟨openPolydisc c R, isOpen_openPolydisc c R⟩

/-- **The `∂̄`-problem on a polydisc** [Hör90, Theorem 2.3.3]. -/
theorem dbarSolvable_openPolydisc {c : Fin n → ℂ} {R : Fin n → ℝ} (hR : ∀ i, 0 < R i) :
    DbarSolvable (openPolydiscOpens c R) := fun _ hf hf0 hcl =>
  exists_dbarForm_eq_on_openPolydisc hR hf hf0 hcl

/-- **The `∂̄`-problem on `ℂⁿ`** [Hör90, Theorem 2.3.3]. -/
theorem dbarSolvable_univ : DbarSolvable (⊤ : Opens (Fin n → ℂ)) := by
  intro f hf hf0 hcl
  simp only [Opens.coe_top, contDiffOn_univ, eqOn_univ] at hf hf0 hcl
  obtain ⟨u, hu, hdu⟩ := exists_dbarForm_eq_univ hf (funext fun z => congrFun hf0 z)
    (fun K => funext fun z => congrFun (hcl K) z)
  exact ⟨u, fun K => (hu K).contDiffOn, fun K z _ => congrFun (hdu K) z⟩

/-- `xDbar` is `∂̄` of the coefficient functions, on `U`. -/
private theorem xDbar_apply (U : Opens (Fin n → ℂ)) (f : SmoothFam U) (K : Finset (Fin n))
    (z : Fin n → ℂ) :
    xDbar U f K z = if z ∈ U then dbarForm (fun L => (f L : (Fin n → ℂ) → ℂ)) K z else 0 := by
  simp only [xDbar, LinearMap.sum_apply, Finset.sum_apply, SmoothOn.sum_apply, mul_apply_eq_comp,
    kWedge_apply, famL_apply, dbarForm]
  have e : ∀ k, ((if k ∈ K then koszulSign k K • smoothDzc U k (f (K.erase k)) else 0 :
      SmoothOn U) : (Fin n → ℂ) → ℂ) z = if k ∈ K then koszulSign k K *
        (if z ∈ U then partialDbar (f (K.erase k)) k z else 0) else 0 := fun k => by
    split_ifs <;> simp [smoothDzc_apply, *]
  simp only [e, Finset.sum_ite_mem, Finset.univ_inter]
  split_ifs with hz
  · simp
  · simp

/-- **The Poincaré lemma for `∑ w ∧ ∂̄`** on a `U` where the `∂̄`-problem is solvable. -/
theorem exists_xDbar_eq {U : Opens (Fin n → ℂ)} (hU : DbarSolvable U) {d : ℕ} {φ : SmoothFam U}
    (hφ : IsDeg (d + 1) φ) (hcl : xDbar U φ = 0) : ∃ α, IsDeg d α ∧ xDbar U α = φ := by
  classical
  obtain ⟨u, hu, hdu⟩ := hU (fun K => φ K) (fun K => (φ K).contDiffOn)
    (fun z _ => by simp [hφ ∅ (by simp)])
    (fun K z hz => by
      have h := congrArg (fun g : SmoothFam U => (g K : SmoothOn U) z) hcl
      have hz' : z ∈ U := hz
      simp only [xDbar_apply, Pi.zero_apply, SmoothOn.zero_apply] at h
      simpa [hz'] using h)
  set α₀ : SmoothFam U := fun K => SmoothOn.ofContDiffOn (u K) (hu K)
  have hα₀ : xDbar U α₀ = φ := funext fun K => SmoothOn.ext fun z => by
    rw [xDbar_apply]
    split_ifs with hz
    · rw [dbarForm_congr fun L => SmoothOn.ofContDiffOn_eventuallyEq (u L) (hu L) hz]
      exact hdu K hz
    · exact ((φ K).eq_zero hz).symm
  refine ⟨degProj d α₀, isDeg_degProj d α₀, ?_⟩
  rw [← mul_apply_eq_comp, xDbar, koszul_mul_degProj, mul_apply_eq_comp, ← xDbar, hα₀,
    (isDeg_iff_degProj _ _).1 hφ]

/-- **The Poincaré lemma for `∑ w ∧ ∂`**, by conjugation. -/
theorem exists_xDel_eq {U : Opens (Fin n → ℂ)} (hU : DbarSolvable U) {d : ℕ} {φ : SmoothFam U}
    (hφ : IsDeg (d + 1) φ) (hcl : xDel U φ = 0) : ∃ α, IsDeg d α ∧ xDel U α = φ := by
  obtain ⟨α, hα, hα'⟩ := exists_xDbar_eq hU (isDeg_famConj U hφ)
    (by rw [← famConj_xDel, hcl, map_zero])
  refine ⟨famConj U α, isDeg_famConj U hα, ?_⟩
  have h := famConj_xDel U (famConj U α)
  rw [famConj_famConj, hα'] at h
  rw [← famConj_famConj U (xDel U _), h, famConj_famConj]

/-- `⋆ ∑ w*⌋ ∂̄ = ∑ w ∧ ∂̄ ⋆`. -/
private theorem kComp_yDbar (U : Opens (Fin n → ℂ)) (f : SmoothFam U) :
    kComp (yDbar U f) = xDbar U (kComp f) := by
  simp only [yDbar, xDbar, LinearMap.sum_apply, map_sum, mul_apply_eq_comp]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← mul_apply_eq_comp kComp, kComp_mul_kContr, mul_apply_eq_comp, ← mul_apply_eq_comp kComp,
    kComp_mul_famL, mul_apply_eq_comp]

/-- **The Poincaré lemma for `∑ w*⌋ ∂̄`**, through the complement map: a closed family of degree
`d < n` is `yDbar U α` with `α` of degree `d + 1`. -/
theorem exists_yDbar_eq {U : Opens (Fin n → ℂ)} (hU : DbarSolvable U) {d : ℕ} (hd : d + 1 ≤ n)
    {φ : SmoothFam U} (hφ : IsDeg d φ) (hcl : yDbar U φ = 0) :
    ∃ α, IsDeg (d + 1) α ∧ yDbar U α = φ := by
  have hc : IsDeg (n - d - 1 + 1) (kComp φ) := by
    rw [show n - d - 1 + 1 = n - d by omega]; exact isDeg_kComp hφ
  obtain ⟨β, hβ, hβ'⟩ := exists_xDbar_eq hU hc (by rw [← kComp_yDbar, hcl, map_zero])
  refine ⟨compSign (Finset.univ : Finset (Fin n)) • kComp β, ?_, ?_⟩
  · intro K hK
    rw [Pi.smul_apply, isDeg_kComp hβ K (by omega), smul_zero]
  · apply kComp_injective (V := SmoothOn U)
    rw [map_smul, map_smul, kComp_yDbar, kComp_kComp, map_smul, hβ', smul_smul,
      compSign_mul_self, one_smul]

/-- **The Poincaré lemma for `∑ w*⌋ ∂`**, by conjugation. -/
theorem exists_yDel_eq {U : Opens (Fin n → ℂ)} (hU : DbarSolvable U) {d : ℕ} (hd : d + 1 ≤ n)
    {φ : SmoothFam U} (hφ : IsDeg d φ) (hcl : yDel U φ = 0) :
    ∃ α, IsDeg (d + 1) α ∧ yDel U α = φ := by
  obtain ⟨α, hα, hα'⟩ := exists_yDbar_eq hU hd (isDeg_famConj U hφ)
    (by rw [← famConj_yDel, hcl, map_zero])
  refine ⟨famConj U α, isDeg_famConj U hα, ?_⟩
  have h := famConj_yDel U (famConj U α)
  rw [famConj_famConj, hα'] at h
  rw [← famConj_famConj U (yDel U _), h, famConj_famConj]

/-! ## The harmonic primitives -/

/-- **`Δ` is onto** the smooth functions on `U`. -/
def LapSurj (U : Opens (Fin n → ℂ)) : Prop := Function.Surjective (smoothWeylOn U).laplacian

private theorem famL_surjective {V : Type*} [AddCommGroup V] [Module ℂ V] {a : Module.End ℂ V}
    (ha : Function.Surjective a) :
    Function.Surjective (famL a : Module.End ℂ (Finset (Fin n) → V)) := fun f =>
  ⟨fun K => (ha (f K)).choose, funext fun K => (ha (f K)).choose_spec⟩

private theorem famL_lap_surjective {U : Opens (Fin n → ℂ)} (hL : LapSurj U) :
    Function.Surjective (famL ((1 / 4 : ℂ) • (smoothWeylOn U).laplacian) :
      Module.End ℂ (SmoothFam U)) := by
  refine famL_surjective fun f => ?_
  obtain ⟨g, hg⟩ := hL ((4 : ℂ) • f)
  exact ⟨g, by rw [LinearMap.smul_apply, hg, smul_smul]; norm_num⟩

private theorem degProj_mul_famL (d : ℕ) (a : Module.End ℂ (SmoothOn U)) :
    (degProj d * famL a : Module.End ℂ (SmoothFam U)) = famL a * degProj d :=
  (famL_mul_degProj a d).symm

private theorem degProj_idem (d : ℕ) :
    (degProj d * degProj d : Module.End ℂ (SmoothFam U)) = degProj d :=
  LinearMap.ext fun f => (isDeg_iff_degProj d _).1 (isDeg_degProj d f)

/-- **`∑ w ∧ ∂`-primitives in the kernel of `∑ w*⌋ ∂̄`** ([BDeSLS13, Theorem 5'] for
`(p, 0)`-forms; Theorem 7 for spinors). -/
theorem exists_xDel_eq_yDbar_eq_zero {U : Opens (Fin n → ℂ)} (hU : DbarSolvable U)
    (hL : LapSurj U) {d : ℕ} {φ : SmoothFam U} (hφ : IsDeg (d + 1) φ) (hcl : xDel U φ = 0) :
    ∃ ψ, IsDeg d ψ ∧ xDel U ψ = φ ∧ yDbar U ψ = 0 := by
  obtain ⟨α, hα, hα'⟩ := exists_xDel_eq hU hφ hcl
  obtain ⟨ψ, h1, h2, h3⟩ := exists_harmonic_primitive (P := degProj d) (xDel_sq U) (yDbar_sq U)
    (by rw [xDel_mul_yDbar_add]; exact famL_lap_surjective hL) (degProj_idem d)
    (by rw [xDel_mul_yDbar_add, degProj_mul_famL])
    (fun x hx => (isDeg_iff_degProj d _).1 (isDeg_koszul_koszulContr _ _
      ((isDeg_iff_degProj d x).2 hx))) hα' ((isDeg_iff_degProj d α).1 hα)
  exact ⟨ψ, (isDeg_iff_degProj d ψ).2 h1, h2, h3⟩

/-- **`∑ w ∧ ∂̄`-primitives in the kernel of `∑ w*⌋ ∂`** ([BDeSLS13, Theorem 5]). -/
theorem exists_xDbar_eq_yDel_eq_zero {U : Opens (Fin n → ℂ)} (hU : DbarSolvable U)
    (hL : LapSurj U) {d : ℕ} {φ : SmoothFam U} (hφ : IsDeg (d + 1) φ) (hcl : xDbar U φ = 0) :
    ∃ ψ, IsDeg d ψ ∧ xDbar U ψ = φ ∧ yDel U ψ = 0 := by
  obtain ⟨α, hα, hα'⟩ := exists_xDbar_eq hU hφ hcl
  obtain ⟨ψ, h1, h2, h3⟩ := exists_harmonic_primitive (P := degProj d) (xDbar_sq U) (yDel_sq U)
    (by rw [xDbar_mul_yDel_add]; exact famL_lap_surjective hL) (degProj_idem d)
    (by rw [xDbar_mul_yDel_add, degProj_mul_famL])
    (fun x hx => (isDeg_iff_degProj d _).1 (isDeg_koszul_koszulContr _ _
      ((isDeg_iff_degProj d x).2 hx))) hα' ((isDeg_iff_degProj d α).1 hα)
  exact ⟨ψ, (isDeg_iff_degProj d ψ).2 h1, h2, h3⟩

/-- **`∑ w*⌋ ∂̄`-primitives in the kernel of `∑ w ∧ ∂`** ([BDeSLS13, Theorem 6'] for
`(p, 0)`-forms; Theorem 7' for spinors). -/
theorem exists_yDbar_eq_xDel_eq_zero {U : Opens (Fin n → ℂ)} (hU : DbarSolvable U)
    (hL : LapSurj U) {d : ℕ} (hd : d + 1 ≤ n) {φ : SmoothFam U} (hφ : IsDeg d φ)
    (hcl : yDbar U φ = 0) : ∃ ψ, IsDeg (d + 1) ψ ∧ yDbar U ψ = φ ∧ xDel U ψ = 0 := by
  obtain ⟨α, hα, hα'⟩ := exists_yDbar_eq hU hd hφ hcl
  obtain ⟨ψ, h1, h2, h3⟩ := exists_harmonic_primitive (P := degProj (d + 1)) (yDbar_sq U)
    (xDel_sq U)
    (by rw [add_comm (yDbar U * xDel U), xDel_mul_yDbar_add]; exact famL_lap_surjective hL)
    (degProj_idem _) (by rw [add_comm (yDbar U * xDel U), xDel_mul_yDbar_add, degProj_mul_famL])
    (fun x hx => (isDeg_iff_degProj _ _).1 (isDeg_koszulContr_koszul _ _
      ((isDeg_iff_degProj _ x).2 hx))) hα' ((isDeg_iff_degProj _ α).1 hα)
  exact ⟨ψ, (isDeg_iff_degProj _ ψ).2 h1, h2, h3⟩

/-- **`∑ w*⌋ ∂`-primitives in the kernel of `∑ w ∧ ∂̄`** ([BDeSLS13, Theorem 6]). -/
theorem exists_yDel_eq_xDbar_eq_zero {U : Opens (Fin n → ℂ)} (hU : DbarSolvable U)
    (hL : LapSurj U) {d : ℕ} (hd : d + 1 ≤ n) {φ : SmoothFam U} (hφ : IsDeg d φ)
    (hcl : yDel U φ = 0) : ∃ ψ, IsDeg (d + 1) ψ ∧ yDel U ψ = φ ∧ xDbar U ψ = 0 := by
  obtain ⟨α, hα, hα'⟩ := exists_yDel_eq hU hd hφ hcl
  obtain ⟨ψ, h1, h2, h3⟩ := exists_harmonic_primitive (P := degProj (d + 1)) (yDel_sq U)
    (xDbar_sq U)
    (by rw [add_comm (yDel U * xDbar U), xDbar_mul_yDel_add]; exact famL_lap_surjective hL)
    (degProj_idem _) (by rw [add_comm (yDel U * xDbar U), xDbar_mul_yDel_add, degProj_mul_famL])
    (fun x hx => (isDeg_iff_degProj _ _).1 (isDeg_koszulContr_koszul _ _
      ((isDeg_iff_degProj _ x).2 hx))) hα' ((isDeg_iff_degProj _ α).1 hα)
  exact ⟨ψ, (isDeg_iff_degProj _ ψ).2 h1, h2, h3⟩

end ClassicalAnalysis.SeveralComplex
