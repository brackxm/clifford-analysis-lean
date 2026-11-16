/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Spherical.CliffordHermiteFunctions
public import ClassicalAnalysis.DiracWeylIntertwining
public import ClassicalAnalysis.IteratedFDerivSymmetric

/-!
# The Dirac–Weyl system on smooth `ℂ_m`-valued functions

On the smooth `ℂ_m`-valued functions on `ℝᵐ` (`cliffordSmoothFun m`, not necessarily Schwartz) the
partial derivatives `∂ⱼ`, the multiplications by the coordinates `ξⱼ` and the left multiplications
by the generators `eⱼ` satisfy the relations of `ClassicalAnalysis/DiracWeylAlgebra.lean`
(`smoothDiracWeylC`), so `∂`, `x`, `E`, `Γ`, `Δ`, `r²`, `𝓗` act on smooth functions — such as
integral transforms that are only known to be smooth — with every identity of that file.

* `smoothDiracWeylC_dirac_apply`, `smoothDiracWeylC_pos_apply`, `smoothDiracWeylC_euler_apply`,
  `smoothDiracWeylC_gamma_apply` — `∂g(ξ) = ∑ eⱼ ∂ⱼg(ξ)`, `xg(ξ) = ∑ ξⱼ eⱼ g(ξ)`,
  `Eg(ξ) = g'(ξ)ξ`, `Γg(ξ) = −∑_{i<j} eᵢeⱼ(ξᵢ∂ⱼ − ξⱼ∂ᵢ)g(ξ)`;
* `toSmoothC`, `toSmoothC_dirac`, `toSmoothC_pos`, `toSmoothC_euler`, `toSmoothC_gamma`,
  `toSmoothC_oscillator` — the inclusion `𝓢(ℝᵐ; ℂ_m) ⊂ C^∞(ℝᵐ; ℂ_m)` intertwines the operators of
  `schwartzDiracWeyl` (`Spherical/CliffordHermiteFunctions.lean`) and of `smoothDiracWeylC`
  (through `IntertwinesC.diracWeyl`, `ClassicalAnalysis/DiracWeylIntertwining.lean`);
* `smoothReflectC`, `schwartzReflect` — the antipodal map `g ↦ g(−·)`, with `S² = 1`, `S∂ = −∂S`,
  `Sx = −xS`, `SE = ES`, `SΓ = ΓS` (`diracWeyl_reflection`);
* `smoothRadialMulC` — multiplication by `ρ(|ξ|²)`, with `Γρ(|ξ|²) = ρ(|ξ|²)Γ` and
  `∂ρ(|ξ|²) = 2ρ'(|ξ|²)x + ρ(|ξ|²)∂` (`smoothDiracWeylC_multiplier`), so
  `∂[e^{±|ξ|²/2} g] = e^{±|ξ|²/2}(∂ ± x)g` (`smoothDiracWeylC_dirac_expHalf`,
  `smoothDiracWeylC_dirac_expNegHalf`);
* `cliffordSmoothFun_homogeneous_of_euler` — a smooth solution of `g'(ξ)ξ = k g(ξ)` satisfies
  `g(tξ) = tᵏ g(ξ)` for `t > 0`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open scoped ContDiff

namespace CliffordAnalysis

open ClassicalAnalysis

variable {m : ℕ}

/-! ## The smooth functions -/

variable (m) in
/-- **The smooth `ℂ_m`-valued functions** on `ℝᵐ`. -/
def cliffordSmoothFun : Submodule ℂ (EuclideanSpace ℝ (Fin m) → CliffordCoordVec m) where
  carrier := {g | ContDiff ℝ ∞ g}
  add_mem' {_ _} (hg : ContDiff ℝ ∞ _) (hh : ContDiff ℝ ∞ _) := hg.add hh
  zero_mem' := (contDiff_const : ContDiff ℝ ∞ fun _ : EuclideanSpace ℝ (Fin m) =>
    (0 : CliffordCoordVec m))
  smul_mem' c _ (hg : ContDiff ℝ ∞ _) := hg.const_smul c

/-- Membership in `cliffordSmoothFun m` is smoothness. -/
theorem mem_cliffordSmoothFun {g : EuclideanSpace ℝ (Fin m) → CliffordCoordVec m} :
    g ∈ cliffordSmoothFun m ↔ ContDiff ℝ ∞ g := Iff.rfl

/-- Elements of `cliffordSmoothFun m` are functions. -/
instance : CoeFun (cliffordSmoothFun m) (fun _ => EuclideanSpace ℝ (Fin m) → CliffordCoordVec m) :=
  ⟨Subtype.val⟩

namespace cliffordSmoothFun

/-- Elements of `cliffordSmoothFun m` are smooth. -/
theorem contDiff (g : cliffordSmoothFun m) : ContDiff ℝ ∞ g := g.2

/-- Elements of `cliffordSmoothFun m` are differentiable. -/
theorem differentiable (g : cliffordSmoothFun m) : Differentiable ℝ g :=
  (contDiff g).differentiable (by simp)

/-- Smooth functions agreeing pointwise are equal. -/
@[ext]
theorem ext {g h : cliffordSmoothFun m} (hgh : ∀ ξ, g ξ = h ξ) : g = h :=
  Subtype.ext (funext hgh)

/-- Pointwise sum. -/
@[simp]
theorem add_apply (g h : cliffordSmoothFun m) (ξ : EuclideanSpace ℝ (Fin m)) :
    (g + h) ξ = g ξ + h ξ := rfl

/-- Pointwise difference. -/
@[simp]
theorem sub_apply (g h : cliffordSmoothFun m) (ξ : EuclideanSpace ℝ (Fin m)) :
    (g - h) ξ = g ξ - h ξ := rfl

/-- Pointwise negation. -/
@[simp]
theorem neg_apply (g : cliffordSmoothFun m) (ξ : EuclideanSpace ℝ (Fin m)) :
    (-g) ξ = -g ξ := rfl

/-- The zero function. -/
@[simp]
theorem zero_apply (ξ : EuclideanSpace ℝ (Fin m)) : (0 : cliffordSmoothFun m) ξ = 0 := rfl

/-- Pointwise complex multiple. -/
@[simp]
theorem smul_apply (c : ℂ) (g : cliffordSmoothFun m) (ξ : EuclideanSpace ℝ (Fin m)) :
    (c • g) ξ = c • g ξ := rfl

/-- Pointwise finite sum. -/
@[simp]
theorem sum_apply {ι : Type*} (s : Finset ι) (g : ι → cliffordSmoothFun m)
    (ξ : EuclideanSpace ℝ (Fin m)) : (∑ i ∈ s, g i) ξ = ∑ i ∈ s, g i ξ := by
  show ((∑ i ∈ s, g i : cliffordSmoothFun m) : EuclideanSpace ℝ (Fin m) → _) ξ = _
  rw [Submodule.coe_sum, Finset.sum_apply]

/-- The derivative of a smooth function at `ξ` in the direction `v`, through `HasFDerivAt`. -/
theorem hasFDerivAt (g : cliffordSmoothFun m) (ξ : EuclideanSpace ℝ (Fin m)) :
    HasFDerivAt g (fderiv ℝ g ξ) ξ :=
  (differentiable g ξ).hasFDerivAt

end cliffordSmoothFun

/-- The coordinate `ξⱼ` as a real-linear form with complex values. -/
def smoothCoordFormC (j : Fin m) : EuclideanSpace ℝ (Fin m) →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (EuclideanSpace.proj j)

/-- `smoothCoordFormC j ξ = ξⱼ`. -/
theorem smoothCoordFormC_apply (j : Fin m) (ξ : EuclideanSpace ℝ (Fin m)) :
    smoothCoordFormC j ξ = ((ξ j : ℝ) : ℂ) := rfl

/-! ## The operators `xⱼ`, `∂ⱼ`, `b` -/

/-- **Multiplication by the coordinate `ξⱼ`** on smooth functions. -/
def smoothCoordOpC (j : Fin m) : Module.End ℂ (cliffordSmoothFun m) where
  toFun g := ⟨fun ξ => ((ξ j : ℝ) : ℂ) • g ξ, mem_cliffordSmoothFun.2 <|
    (smoothCoordFormC j).contDiff.smul (cliffordSmoothFun.contDiff g)⟩
  map_add' g h := cliffordSmoothFun.ext fun ξ => by simp [smul_add]
  map_smul' c g := cliffordSmoothFun.ext fun ξ => by simp [smul_comm c]

/-- **The partial derivative `∂ⱼ`** on smooth functions. -/
def smoothDerivOpC (j : Fin m) : Module.End ℂ (cliffordSmoothFun m) where
  toFun g := ⟨fun ξ => fderiv ℝ g ξ (unitVec j), mem_cliffordSmoothFun.2
    ((contDiff_infty_iff_fderiv.1 (cliffordSmoothFun.contDiff g)).2.clm_apply contDiff_const)⟩
  map_add' g h := cliffordSmoothFun.ext fun ξ => by
    show fderiv ℝ (fun x => g x + h x) ξ (unitVec j) = _
    rw [fderiv_fun_add (cliffordSmoothFun.differentiable g ξ)
      (cliffordSmoothFun.differentiable h ξ)]
    rfl
  map_smul' c g := cliffordSmoothFun.ext fun ξ => by
    show fderiv ℝ (fun x => c • g x) ξ (unitVec j) = _
    rw [fderiv_fun_const_smul (cliffordSmoothFun.differentiable g ξ)]
    rfl

/-- **Left multiplication by `b ∈ ℝ_{0,m}`** on smooth functions. -/
def smoothCliffordOpC (b : EuclideanCliffordAlgebra m) : Module.End ℂ (cliffordSmoothFun m) where
  toFun g := ⟨fun ξ => cliffordMulC b (g ξ), mem_cliffordSmoothFun.2 <|
    ((cliffordMulC b).restrictScalars ℝ).contDiff.comp (cliffordSmoothFun.contDiff g)⟩
  map_add' g h := cliffordSmoothFun.ext fun ξ => by simp
  map_smul' c g := cliffordSmoothFun.ext fun ξ => by simp

/-- `(xⱼ g)(ξ) = ξⱼ g(ξ)`. -/
@[simp]
theorem smoothCoordOpC_apply (j : Fin m) (g : cliffordSmoothFun m) (ξ : EuclideanSpace ℝ (Fin m)) :
    smoothCoordOpC j g ξ = ((ξ j : ℝ) : ℂ) • g ξ := rfl

/-- `(∂ⱼ g)(ξ) = g'(ξ) eⱼ`. -/
@[simp]
theorem smoothDerivOpC_apply (j : Fin m) (g : cliffordSmoothFun m) (ξ : EuclideanSpace ℝ (Fin m)) :
    smoothDerivOpC j g ξ = fderiv ℝ g ξ (unitVec j) := rfl

/-- `(b g)(ξ) = b g(ξ)`. -/
@[simp]
theorem smoothCliffordOpC_apply (b : EuclideanCliffordAlgebra m) (g : cliffordSmoothFun m)
    (ξ : EuclideanSpace ℝ (Fin m)) : smoothCliffordOpC b g ξ = cliffordMulC b (g ξ) := rfl

/-- Left multiplications compose as `b c`. -/
theorem smoothCliffordOpC_mul (b c : EuclideanCliffordAlgebra m) :
    smoothCliffordOpC b * smoothCliffordOpC c = smoothCliffordOpC (b * c) :=
  LinearMap.ext fun g => cliffordSmoothFun.ext fun ξ => by
    rw [Module.End.mul_apply, smoothCliffordOpC_apply, smoothCliffordOpC_apply,
      smoothCliffordOpC_apply, ← cliffordMulC_mul, ContinuousLinearMap.comp_apply]

/-- Left multiplication by `−b`. -/
theorem smoothCliffordOpC_neg (b : EuclideanCliffordAlgebra m) :
    smoothCliffordOpC (-b) = -smoothCliffordOpC b :=
  LinearMap.ext fun g => cliffordSmoothFun.ext fun ξ => by
    rw [smoothCliffordOpC_apply, cliffordMulC_neg]; rfl

/-- Left multiplication by `1`. -/
theorem smoothCliffordOpC_one : smoothCliffordOpC (1 : EuclideanCliffordAlgebra m) = 1 :=
  LinearMap.ext fun g => cliffordSmoothFun.ext fun ξ => by
    rw [smoothCliffordOpC_apply, cliffordMulC_one]; rfl

/-- The derivative of `ξ ↦ φ(ξ) • g(ξ)` for a real-valued differentiable `φ`. -/
theorem smoothFun_fderiv_real_smul_apply {φ : EuclideanSpace ℝ (Fin m) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin m)}
    (hφ : DifferentiableAt ℝ φ ξ) (g : cliffordSmoothFun m) (v : EuclideanSpace ℝ (Fin m)) :
    fderiv ℝ (fun x => ((φ x : ℝ) : ℂ) • g x) ξ v =
      ((φ ξ : ℝ) : ℂ) • fderiv ℝ g ξ v + ((fderiv ℝ φ ξ v : ℝ) : ℂ) • g ξ := by
  simp only [Complex.coe_smul]
  rw [fderiv_fun_smul hφ (cliffordSmoothFun.differentiable g ξ)]
  rfl

/-- The derivative of `ξ ↦ b g(ξ)`. -/
theorem smoothFun_fderiv_cliffordMulC_apply (b : EuclideanCliffordAlgebra m)
    (g : cliffordSmoothFun m)
    (ξ v : EuclideanSpace ℝ (Fin m)) :
    fderiv ℝ (fun x => cliffordMulC b (g x)) ξ v = cliffordMulC b (fderiv ℝ g ξ v) := by
  show fderiv ℝ (⇑((cliffordMulC b).restrictScalars ℝ) ∘ g) ξ v = _
  rw [(((cliffordMulC b).restrictScalars ℝ).hasFDerivAt.comp ξ
    (cliffordSmoothFun.hasFDerivAt g ξ)).fderiv]
  rfl

variable (m) in
/-- **The relations of `∂ⱼ`, `xⱼ`, `eⱼ` on smooth functions**. -/
def smoothDiracWeylC : DiracWeylSystem (Module.End ℂ (cliffordSmoothFun m)) m where
  D := smoothDerivOpC
  X := smoothCoordOpC
  G j := smoothCliffordOpC (euclideanCliffordGenerator j)
  D_comm i j := LinearMap.ext fun g => cliffordSmoothFun.ext fun ξ => by
    show fderiv ℝ (fun x => fderiv ℝ g x (unitVec j)) ξ (unitVec i) =
      fderiv ℝ (fun x => fderiv ℝ g x (unitVec i)) ξ (unitVec j)
    exact fderiv_fderiv_apply_comm (cliffordSmoothFun.contDiff g) (by simp) ξ _ _
  X_comm i j := LinearMap.ext fun g => cliffordSmoothFun.ext fun ξ => by
    simp only [Module.End.mul_apply, smoothCoordOpC_apply, smul_comm ((ξ i : ℝ) : ℂ)]
  D_X i j := LinearMap.ext fun g => cliffordSmoothFun.ext fun ξ => by
    show fderiv ℝ
      (fun ξ => (((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) ξ : ℝ) : ℂ) • g ξ)
      ξ (unitVec i) = ((ξ j : ℝ) : ℂ) • fderiv ℝ g ξ (unitVec i) + (if i = j then 1 else 0 :
        Module.End ℂ (cliffordSmoothFun m)) g ξ
    rw [smoothFun_fderiv_real_smul_apply (EuclideanSpace.proj j).differentiableAt,
      ContinuousLinearMap.fderiv]
    split_ifs with h
    · subst h; simp
    · simp [Ne.symm h]
  G_D i j := LinearMap.ext fun g => cliffordSmoothFun.ext fun ξ => by
    simp only [Module.End.mul_apply, smoothDerivOpC_apply, smoothCliffordOpC_apply]
    exact (smoothFun_fderiv_cliffordMulC_apply _ g ξ _).symm
  G_X i j := LinearMap.ext fun g => cliffordSmoothFun.ext fun ξ => by
    simp only [Module.End.mul_apply, smoothCliffordOpC_apply, smoothCoordOpC_apply, map_smul]
  G_sq i := by rw [smoothCliffordOpC_mul, euclideanCliffordGenerator_sq, smoothCliffordOpC_neg,
    smoothCliffordOpC_one]
  G_anticomm i j h := by
    rw [smoothCliffordOpC_mul, smoothCliffordOpC_mul, ← smoothCliffordOpC_neg,
      eq_neg_of_add_eq_zero_left (euclideanCliffordGenerator_anticommute h)]

/-- The `Dⱼ` of `smoothDiracWeylC` are the partial derivatives. -/
theorem smoothDiracWeylC_D (j : Fin m) : (smoothDiracWeylC m).D j = smoothDerivOpC j := rfl

/-- The `Xⱼ` of `smoothDiracWeylC` are the coordinate multiplications. -/
theorem smoothDiracWeylC_X (j : Fin m) : (smoothDiracWeylC m).X j = smoothCoordOpC j := rfl

/-- The `Gⱼ` of `smoothDiracWeylC` are the left multiplications by `eⱼ`. -/
theorem smoothDiracWeylC_G (j : Fin m) :
    (smoothDiracWeylC m).G j = smoothCliffordOpC (euclideanCliffordGenerator j) := rfl

/-- `(Dⱼ g)(ξ) = g'(ξ) eⱼ`. -/
@[simp]
theorem smoothDiracWeylC_D_apply (j : Fin m) (g : cliffordSmoothFun m)
    (ξ : EuclideanSpace ℝ (Fin m)) : (smoothDiracWeylC m).D j g ξ = fderiv ℝ g ξ (unitVec j) := rfl

/-- `(Xⱼ g)(ξ) = ξⱼ g(ξ)`. -/
@[simp]
theorem smoothDiracWeylC_X_apply (j : Fin m) (g : cliffordSmoothFun m)
    (ξ : EuclideanSpace ℝ (Fin m)) : (smoothDiracWeylC m).X j g ξ = ((ξ j : ℝ) : ℂ) • g ξ := rfl

/-- `(Gⱼ g)(ξ) = eⱼ g(ξ)`. -/
@[simp]
theorem smoothDiracWeylC_G_apply (j : Fin m) (g : cliffordSmoothFun m)
    (ξ : EuclideanSpace ℝ (Fin m)) :
    (smoothDiracWeylC m).G j g ξ = cliffordMulC (euclideanCliffordGenerator j) (g ξ) := rfl

/-- **`∂g(ξ) = ∑ⱼ eⱼ ∂ⱼg(ξ)`**. -/
theorem smoothDiracWeylC_dirac_apply (g : cliffordSmoothFun m) (ξ : EuclideanSpace ℝ (Fin m)) :
    (smoothDiracWeylC m).dirac g ξ =
      ∑ j, cliffordMulC (euclideanCliffordGenerator j) (fderiv ℝ g ξ (unitVec j)) := by
  simp [DiracWeylSystem.dirac, LinearMap.sum_apply, Module.End.mul_apply]

/-- **`x g(ξ) = ∑ⱼ ξⱼ eⱼ g(ξ)`**. -/
theorem smoothDiracWeylC_pos_apply (g : cliffordSmoothFun m) (ξ : EuclideanSpace ℝ (Fin m)) :
    (smoothDiracWeylC m).pos g ξ =
      ∑ j, ((ξ j : ℝ) : ℂ) • cliffordMulC (euclideanCliffordGenerator j) (g ξ) := by
  simp [DiracWeylSystem.pos, LinearMap.sum_apply, Module.End.mul_apply]

/-- `ξ = ∑ⱼ ξⱼ eⱼ`. -/
theorem sum_coord_smul_unitVec (ξ : EuclideanSpace ℝ (Fin m)) : ∑ j, ξ j • unitVec j = ξ := by
  simpa [EuclideanSpace.basisFun_apply] using (EuclideanSpace.basisFun (Fin m) ℝ).sum_repr ξ

/-- **`E g(ξ) = g'(ξ) ξ`**. -/
theorem smoothDiracWeylC_euler_apply (g : cliffordSmoothFun m) (ξ : EuclideanSpace ℝ (Fin m)) :
    (smoothDiracWeylC m).euler g ξ = fderiv ℝ g ξ ξ := by
  conv_rhs => arg 2; rw [← sum_coord_smul_unitVec ξ]
  simp [WeylSystem.euler, LinearMap.sum_apply, Module.End.mul_apply, Complex.coe_smul]

/-- **`Γg(ξ) = −∑_{i<j} eᵢeⱼ (ξᵢ ∂ⱼ − ξⱼ ∂ᵢ) g(ξ)`**. -/
theorem smoothDiracWeylC_gamma_apply (g : cliffordSmoothFun m) (ξ : EuclideanSpace ℝ (Fin m)) :
    (smoothDiracWeylC m).gamma g ξ =
      -∑ i, ∑ j ∈ Finset.Ioi i,
        cliffordMulC (euclideanCliffordGenerator i * euclideanCliffordGenerator j)
          (((ξ i : ℝ) : ℂ) • fderiv ℝ g ξ (unitVec j) -
            ((ξ j : ℝ) : ℂ) • fderiv ℝ g ξ (unitVec i)) := by
  simp [DiracWeylSystem.gamma, LinearMap.sum_apply, Module.End.mul_apply, ← cliffordMulC_mul]

/-! ## The inclusion `𝓢(ℝᵐ; ℂ_m) ⊂ C^∞(ℝᵐ; ℂ_m)` -/

/-- **The inclusion of the Schwartz functions** into the smooth functions. -/
def toSmoothC : CliffordSchwartz m →ₗ[ℂ] cliffordSmoothFun m where
  toFun f := ⟨f, mem_cliffordSmoothFun.2 (f.smooth ⊤)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The inclusion is the identity on values. -/
@[simp]
theorem toSmoothC_apply (f : CliffordSchwartz m) (ξ : EuclideanSpace ℝ (Fin m)) :
    toSmoothC f ξ = f ξ := rfl

/-- The inclusion is the identity on functions. -/
theorem coe_toSmoothC (f : CliffordSchwartz m) :
    (toSmoothC f : EuclideanSpace ℝ (Fin m) → CliffordCoordVec m) = f := rfl

/-- The inclusion is injective. -/
theorem toSmoothC_injective : Function.Injective (toSmoothC (m := m)) := fun f g h =>
  SchwartzMap.ext fun ξ => by rw [← toSmoothC_apply, h, toSmoothC_apply]

/-- The inclusion intertwines the partial derivatives. -/
theorem intertwinesC_toSmoothC_D (j : Fin m) :
    IntertwinesC toSmoothC ((schwartzDiracWeyl m).D j) ((smoothDiracWeylC m).D j) :=
  IntertwinesC.of_apply fun f => cliffordSmoothFun.ext fun ξ => by
    rw [toSmoothC_apply, smoothDiracWeylC_D_apply, coe_toSmoothC]
    change LineDeriv.lineDerivOp (unitVec j) f ξ = _
    rw [SchwartzMap.lineDerivOp_apply]
    exact f.differentiableAt.lineDeriv_eq_fderiv

/-- The inclusion intertwines the coordinate multiplications. -/
theorem intertwinesC_toSmoothC_X (j : Fin m) :
    IntertwinesC toSmoothC ((schwartzDiracWeyl m).X j) ((smoothDiracWeylC m).X j) :=
  IntertwinesC.of_apply fun f => cliffordSmoothFun.ext fun ξ => by
    rw [toSmoothC_apply, smoothDiracWeylC_X_apply]
    exact schwartzCoordOp_apply j f ξ

/-- The inclusion intertwines the left multiplications by `eⱼ`. -/
theorem intertwinesC_toSmoothC_G (j : Fin m) :
    IntertwinesC toSmoothC ((schwartzDiracWeyl m).G j) ((smoothDiracWeylC m).G j) :=
  IntertwinesC.of_apply fun _ => rfl

/-- **The inclusion intertwines** `∂`, `x`, `E`, `Γ`, `Δ`, `r²` and `𝓗`. -/
theorem intertwinesC_toSmoothC :
    IntertwinesC toSmoothC (schwartzDiracWeyl m).dirac (smoothDiracWeylC m).dirac ∧
      IntertwinesC toSmoothC (schwartzDiracWeyl m).pos (smoothDiracWeylC m).pos ∧
      IntertwinesC toSmoothC (schwartzDiracWeyl m).euler (smoothDiracWeylC m).euler ∧
      IntertwinesC toSmoothC (schwartzDiracWeyl m).gamma (smoothDiracWeylC m).gamma ∧
      IntertwinesC toSmoothC (schwartzDiracWeyl m).laplacian (smoothDiracWeylC m).laplacian ∧
      IntertwinesC toSmoothC (schwartzDiracWeyl m).normSq (smoothDiracWeylC m).normSq ∧
      IntertwinesC toSmoothC (schwartzDiracWeyl m).oscillator (smoothDiracWeylC m).oscillator :=
  IntertwinesC.diracWeyl intertwinesC_toSmoothC_D intertwinesC_toSmoothC_X intertwinesC_toSmoothC_G

/-- `∂ⱼ` on Schwartz functions is `∂ⱼ` on smooth functions. -/
theorem toSmoothC_D (j : Fin m) (f : CliffordSchwartz m) :
    toSmoothC ((schwartzDiracWeyl m).D j f) = (smoothDiracWeylC m).D j (toSmoothC f) :=
  (intertwinesC_toSmoothC_D j).apply f

/-- `xⱼ` on Schwartz functions is `xⱼ` on smooth functions. -/
theorem toSmoothC_X (j : Fin m) (f : CliffordSchwartz m) :
    toSmoothC ((schwartzDiracWeyl m).X j f) = (smoothDiracWeylC m).X j (toSmoothC f) :=
  (intertwinesC_toSmoothC_X j).apply f

/-- `eⱼ` on Schwartz functions is `eⱼ` on smooth functions. -/
theorem toSmoothC_G (j : Fin m) (f : CliffordSchwartz m) :
    toSmoothC ((schwartzDiracWeyl m).G j f) = (smoothDiracWeylC m).G j (toSmoothC f) :=
  (intertwinesC_toSmoothC_G j).apply f

/-- **`∂` on Schwartz functions is `∂` on smooth functions**. -/
theorem toSmoothC_dirac (f : CliffordSchwartz m) :
    toSmoothC ((schwartzDiracWeyl m).dirac f) = (smoothDiracWeylC m).dirac (toSmoothC f) :=
  intertwinesC_toSmoothC.1.apply f

/-- **`x` on Schwartz functions is `x` on smooth functions**. -/
theorem toSmoothC_pos (f : CliffordSchwartz m) :
    toSmoothC ((schwartzDiracWeyl m).pos f) = (smoothDiracWeylC m).pos (toSmoothC f) :=
  intertwinesC_toSmoothC.2.1.apply f

/-- **`E` on Schwartz functions is `E` on smooth functions**. -/
theorem toSmoothC_euler (f : CliffordSchwartz m) :
    toSmoothC ((schwartzDiracWeyl m).euler f) = (smoothDiracWeylC m).euler (toSmoothC f) :=
  intertwinesC_toSmoothC.2.2.1.apply f

/-- **`Γ` on Schwartz functions is `Γ` on smooth functions**. -/
theorem toSmoothC_gamma (f : CliffordSchwartz m) :
    toSmoothC ((schwartzDiracWeyl m).gamma f) = (smoothDiracWeylC m).gamma (toSmoothC f) :=
  intertwinesC_toSmoothC.2.2.2.1.apply f

/-- **`Δ` on Schwartz functions is `Δ` on smooth functions**. -/
theorem toSmoothC_laplacian (f : CliffordSchwartz m) :
    toSmoothC ((schwartzDiracWeyl m).laplacian f) = (smoothDiracWeylC m).laplacian (toSmoothC f) :=
  intertwinesC_toSmoothC.2.2.2.2.1.apply f

/-- **`r²` on Schwartz functions is `r²` on smooth functions**. -/
theorem toSmoothC_normSq (f : CliffordSchwartz m) :
    toSmoothC ((schwartzDiracWeyl m).normSq f) = (smoothDiracWeylC m).normSq (toSmoothC f) :=
  intertwinesC_toSmoothC.2.2.2.2.2.1.apply f

/-- **`𝓗` on Schwartz functions is `𝓗` on smooth functions**. -/
theorem toSmoothC_oscillator (f : CliffordSchwartz m) :
    toSmoothC ((schwartzDiracWeyl m).oscillator f) =
      (smoothDiracWeylC m).oscillator (toSmoothC f) :=
  intertwinesC_toSmoothC.2.2.2.2.2.2.apply f

/-! ## The antipodal map -/

/-- **The antipodal map** `g ↦ g(−·)` on smooth functions. -/
def smoothReflectC : Module.End ℂ (cliffordSmoothFun m) where
  toFun g := ⟨fun ξ => g (-ξ), mem_cliffordSmoothFun.2 <|
    (cliffordSmoothFun.contDiff g).comp contDiff_neg⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- `(S g)(ξ) = g(−ξ)`. -/
@[simp]
theorem smoothReflectC_apply (g : cliffordSmoothFun m) (ξ : EuclideanSpace ℝ (Fin m)) :
    smoothReflectC g ξ = g (-ξ) := rfl

/-- The derivative of `ξ ↦ g(−ξ)`. -/
theorem smoothFun_fderiv_comp_neg_apply (g : cliffordSmoothFun m) (ξ v : EuclideanSpace ℝ (Fin m)) :
    fderiv ℝ (fun x => g (-x)) ξ v = -fderiv ℝ g (-ξ) v := by
  have h := ((cliffordSmoothFun.hasFDerivAt g (-ξ)).comp ξ (hasFDerivAt_id ξ).neg).fderiv
  rw [show (fun x => g (-x)) = (⇑g ∘ Neg.neg) from rfl, h]
  simp

/-- **`S² = 1`**. -/
theorem smoothReflectC_mul_self : smoothReflectC * smoothReflectC = (1 : Module.End ℂ
    (cliffordSmoothFun m)) :=
  LinearMap.ext fun g => cliffordSmoothFun.ext fun ξ => by simp

/-- **`S ∂ⱼ = −∂ⱼ S`**. -/
theorem smoothReflectC_mul_D (j : Fin m) :
    smoothReflectC * (smoothDiracWeylC m).D j = -((smoothDiracWeylC m).D j * smoothReflectC) :=
  LinearMap.ext fun g => cliffordSmoothFun.ext fun ξ => by
    simp only [Module.End.mul_apply, LinearMap.neg_apply, cliffordSmoothFun.neg_apply,
      smoothReflectC_apply, smoothDiracWeylC_D_apply]
    rw [show ((smoothReflectC g : cliffordSmoothFun m) : EuclideanSpace ℝ (Fin m) → _) =
      fun x => g (-x) from rfl, smoothFun_fderiv_comp_neg_apply, neg_neg]

/-- **`S xⱼ = −xⱼ S`**. -/
theorem smoothReflectC_mul_X (j : Fin m) :
    smoothReflectC * (smoothDiracWeylC m).X j = -((smoothDiracWeylC m).X j * smoothReflectC) :=
  LinearMap.ext fun g => cliffordSmoothFun.ext fun ξ => by simp

/-- **`S eⱼ = eⱼ S`**. -/
theorem smoothReflectC_mul_G (j : Fin m) :
    smoothReflectC * (smoothDiracWeylC m).G j = (smoothDiracWeylC m).G j * smoothReflectC :=
  LinearMap.ext fun _ => rfl

/-- **`S ∂ = −∂ S`**. -/
theorem smoothReflectC_mul_dirac :
    smoothReflectC * (smoothDiracWeylC m).dirac = -((smoothDiracWeylC m).dirac * smoothReflectC) :=
  (diracWeyl_reflection _ smoothReflectC_mul_G smoothReflectC_mul_D smoothReflectC_mul_X).1

/-- **`S x = −x S`**. -/
theorem smoothReflectC_mul_pos :
    smoothReflectC * (smoothDiracWeylC m).pos = -((smoothDiracWeylC m).pos * smoothReflectC) :=
  (diracWeyl_reflection _ smoothReflectC_mul_G smoothReflectC_mul_D smoothReflectC_mul_X).2.1

/-- **`S E = E S`**. -/
theorem smoothReflectC_mul_euler :
    smoothReflectC * (smoothDiracWeylC m).euler = (smoothDiracWeylC m).euler * smoothReflectC :=
  (diracWeyl_reflection _ smoothReflectC_mul_G smoothReflectC_mul_D smoothReflectC_mul_X).2.2.1

/-- **`S Γ = Γ S`**. -/
theorem smoothReflectC_mul_gamma :
    smoothReflectC * (smoothDiracWeylC m).gamma = (smoothDiracWeylC m).gamma * smoothReflectC :=
  (diracWeyl_reflection _ smoothReflectC_mul_G smoothReflectC_mul_D smoothReflectC_mul_X).2.2.2

variable (m) in
/-- **The antipodal map on Schwartz functions**, `f ↦ f(−·)`. -/
def schwartzReflect : CliffordSchwartz m →L[ℂ] CliffordSchwartz m :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.neg ℝ)

/-- `(S f)(x) = f(−x)`. -/
theorem schwartzReflect_apply (f : CliffordSchwartz m) (x : EuclideanSpace ℝ (Fin m)) :
    schwartzReflect m f x = f (-x) := by
  rw [schwartzReflect, SchwartzMap.compCLMOfContinuousLinearEquiv_apply]
  rfl

/-- The antipodal maps on Schwartz and on smooth functions agree. -/
theorem toSmoothC_schwartzReflect (f : CliffordSchwartz m) :
    toSmoothC (schwartzReflect m f) = smoothReflectC (toSmoothC f) :=
  cliffordSmoothFun.ext fun ξ => by
    rw [toSmoothC_apply, schwartzReflect_apply, smoothReflectC_apply, toSmoothC_apply]

/-! ## Radial multipliers -/

/-- A smooth profile has a smooth derivative. -/
theorem contDiff_deriv_infty {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) : ContDiff ℝ ∞ (deriv ρ) :=
  (contDiff_infty_iff_deriv.1 hρ).2

/-- **Multiplication by `ρ(|ξ|²)`** on smooth functions, for a smooth profile `ρ`. -/
def smoothRadialMulC (ρ : ℝ → ℝ) (hρ : ContDiff ℝ ∞ ρ) : Module.End ℂ (cliffordSmoothFun m) where
  toFun g := ⟨fun ξ => ((ρ (‖ξ‖ ^ 2) : ℝ) : ℂ) • g ξ, mem_cliffordSmoothFun.2 <|
    (Complex.ofRealCLM.contDiff.comp (hρ.comp (contDiff_norm_sq ℝ))).smul
      (cliffordSmoothFun.contDiff g)⟩
  map_add' g h := cliffordSmoothFun.ext fun ξ => by simp [smul_add]
  map_smul' c g := cliffordSmoothFun.ext fun ξ => by simp [smul_comm c]

/-- `(ρ(|ξ|²) g)(ξ) = ρ(|ξ|²) g(ξ)`. -/
@[simp]
theorem smoothRadialMulC_apply (ρ : ℝ → ℝ) (hρ : ContDiff ℝ ∞ ρ) (g : cliffordSmoothFun m)
    (ξ : EuclideanSpace ℝ (Fin m)) :
    smoothRadialMulC ρ hρ g ξ = ((ρ (‖ξ‖ ^ 2) : ℝ) : ℂ) • g ξ := rfl

/-- The derivative of `ξ ↦ ρ(|ξ|²)` in the direction `eⱼ` is `2ρ'(|ξ|²) ξⱼ`. -/
theorem fderiv_radial_unitVec {ρ : ℝ → ℝ} (hρ : Differentiable ℝ ρ) (ξ : EuclideanSpace ℝ (Fin m))
    (j : Fin m) :
    fderiv ℝ (fun x : EuclideanSpace ℝ (Fin m) => ρ (‖x‖ ^ 2)) ξ (unitVec j) =
      2 * deriv ρ (‖ξ‖ ^ 2) * ξ j := by
  have h := ((hρ _).hasDerivAt.comp_hasFDerivAt ξ (hasFDerivAt_id ξ).norm_sq).fderiv
  rw [show (fun x : EuclideanSpace ℝ (Fin m) => ρ (‖x‖ ^ 2)) =
    (ρ ∘ fun x => ‖id x‖ ^ 2) from rfl, h]
  simp [inner_unitVec]
  ring

/-- **`∂ⱼ ρ(|ξ|²) = ρ(|ξ|²) ∂ⱼ + 2ρ'(|ξ|²) ξⱼ`**. -/
theorem smoothDiracWeylC_D_mul_radialMul (ρ : ℝ → ℝ) (hρ : ContDiff ℝ ∞ ρ) (j : Fin m) :
    (smoothDiracWeylC m).D j * smoothRadialMulC ρ hρ = smoothRadialMulC ρ hρ *
      (smoothDiracWeylC m).D j +
      (2 : ℂ) • (smoothRadialMulC (deriv ρ) (contDiff_deriv_infty hρ) * (smoothDiracWeylC m).X j) :=
  LinearMap.ext fun g => cliffordSmoothFun.ext fun ξ => by
    simp only [Module.End.mul_apply, LinearMap.add_apply, LinearMap.smul_apply,
      cliffordSmoothFun.add_apply, cliffordSmoothFun.smul_apply, smoothRadialMulC_apply,
      smoothDiracWeylC_D_apply, smoothDiracWeylC_X_apply]
    rw [show ((smoothRadialMulC ρ hρ g : cliffordSmoothFun m) : EuclideanSpace ℝ (Fin m) → _) =
      fun x => ((ρ (‖x‖ ^ 2) : ℝ) : ℂ) • g x from rfl,
      smoothFun_fderiv_real_smul_apply (φ := fun x => ρ (‖x‖ ^ 2))
        (((hρ.differentiable (by simp)).comp
          ((contDiff_norm_sq ℝ (n := ∞)).differentiable (by simp))) ξ),
      fderiv_radial_unitVec (hρ.differentiable (by simp)), smul_smul, smul_smul]
    congr 2
    push_cast
    ring

/-- `xⱼ` commutes with `ρ(|ξ|²)`. -/
theorem smoothDiracWeylC_X_mul_radialMul (ρ : ℝ → ℝ) (hρ : ContDiff ℝ ∞ ρ) (j : Fin m) :
    (smoothDiracWeylC m).X j * smoothRadialMulC ρ hρ = smoothRadialMulC ρ hρ *
      (smoothDiracWeylC m).X j :=
  LinearMap.ext fun g => cliffordSmoothFun.ext fun ξ => by simp [smul_comm ((ξ j : ℝ) : ℂ)]

/-- `eⱼ` commutes with `ρ(|ξ|²)`. -/
theorem smoothDiracWeylC_G_mul_radialMul (ρ : ℝ → ℝ) (hρ : ContDiff ℝ ∞ ρ) (j : Fin m) :
    (smoothDiracWeylC m).G j * smoothRadialMulC ρ hρ = smoothRadialMulC ρ hρ *
      (smoothDiracWeylC m).G j :=
  LinearMap.ext fun g => cliffordSmoothFun.ext fun ξ => by simp

/-- **`∂ ρ(|ξ|²) = 2ρ'(|ξ|²) x + ρ(|ξ|²) ∂` and `Γ ρ(|ξ|²) = ρ(|ξ|²) Γ`**. -/
theorem smoothDiracWeylC_multiplier (ρ : ℝ → ℝ) (hρ : ContDiff ℝ ∞ ρ) :
    (smoothDiracWeylC m).dirac * smoothRadialMulC ρ hρ =
      (2 : ℂ) • smoothRadialMulC (deriv ρ) (contDiff_deriv_infty hρ) * (smoothDiracWeylC m).pos +
        smoothRadialMulC ρ hρ * (smoothDiracWeylC m).dirac ∧
    (smoothDiracWeylC m).gamma * smoothRadialMulC ρ hρ =
      smoothRadialMulC ρ hρ * (smoothDiracWeylC m).gamma :=
  diracWeyl_multiplier _ (fun j => by rw [smoothDiracWeylC_D_mul_radialMul, smul_mul_assoc])
    (smoothDiracWeylC_X_mul_radialMul ρ hρ)
    (fun j => by rw [mul_smul_comm, smul_mul_assoc, smoothDiracWeylC_X_mul_radialMul])
    (smoothDiracWeylC_G_mul_radialMul ρ hρ)
    (fun j => by rw [mul_smul_comm, smul_mul_assoc, smoothDiracWeylC_G_mul_radialMul])

/-- **`Γ` commutes with multiplication by `ρ(|ξ|²)`**. -/
theorem smoothDiracWeylC_gamma_mul_radialMul (ρ : ℝ → ℝ) (hρ : ContDiff ℝ ∞ ρ) :
    (smoothDiracWeylC m).gamma * smoothRadialMulC ρ hρ =
      smoothRadialMulC ρ hρ * (smoothDiracWeylC m).gamma :=
  (smoothDiracWeylC_multiplier ρ hρ).2

/-- **`∂[ρ(|ξ|²) g] = 2ρ'(|ξ|²) x g + ρ(|ξ|²) ∂g`**, as operators. -/
theorem smoothDiracWeylC_dirac_mul_radialMul (ρ : ℝ → ℝ) (hρ : ContDiff ℝ ∞ ρ) :
    (smoothDiracWeylC m).dirac * smoothRadialMulC ρ hρ =
      (2 : ℂ) • (smoothRadialMulC (deriv ρ) (contDiff_deriv_infty hρ) * (smoothDiracWeylC m).pos) +
        smoothRadialMulC ρ hρ * (smoothDiracWeylC m).dirac := by
  rw [(smoothDiracWeylC_multiplier ρ hρ).1, smul_mul_assoc]

/-- **`∂[ρ(|ξ|²) g] = 2ρ'(|ξ|²) x g + ρ(|ξ|²) ∂g`**. -/
theorem smoothDiracWeylC_dirac_radialMul (ρ : ℝ → ℝ) (hρ : ContDiff ℝ ∞ ρ)
    (g : cliffordSmoothFun m) :
    (smoothDiracWeylC m).dirac (smoothRadialMulC ρ hρ g) =
      (2 : ℂ) • smoothRadialMulC (deriv ρ) (contDiff_deriv_infty hρ) ((smoothDiracWeylC m).pos g) +
        smoothRadialMulC ρ hρ ((smoothDiracWeylC m).dirac g) := by
  rw [← Module.End.mul_apply, smoothDiracWeylC_dirac_mul_radialMul]
  rfl

/-- **`Γ[ρ(|ξ|²) g] = ρ(|ξ|²) Γg`**. -/
theorem smoothDiracWeylC_gamma_radialMul (ρ : ℝ → ℝ) (hρ : ContDiff ℝ ∞ ρ)
    (g : cliffordSmoothFun m) :
    (smoothDiracWeylC m).gamma (smoothRadialMulC ρ hρ g) =
      smoothRadialMulC ρ hρ ((smoothDiracWeylC m).gamma g) := by
  rw [← Module.End.mul_apply, smoothDiracWeylC_gamma_mul_radialMul]
  rfl

/-- `u ↦ e^{u/2}` is smooth. -/
theorem contDiff_exp_half : ContDiff ℝ ∞ fun u : ℝ => Real.exp (u / 2) :=
  Real.contDiff_exp.comp (contDiff_id.div_const 2)

/-- `u ↦ e^{−u/2}` is smooth. -/
theorem contDiff_exp_neg_half : ContDiff ℝ ∞ fun u : ℝ => Real.exp (-u / 2) :=
  Real.contDiff_exp.comp (contDiff_id.neg.div_const 2)

/-- **`∂[e^{|ξ|²/2} g] = e^{|ξ|²/2} (x + ∂) g`**. -/
theorem smoothDiracWeylC_dirac_expHalf (g : cliffordSmoothFun m) :
    (smoothDiracWeylC m).dirac (smoothRadialMulC _ contDiff_exp_half g) =
      smoothRadialMulC _ contDiff_exp_half
        ((smoothDiracWeylC m).pos g + (smoothDiracWeylC m).dirac g) := by
  have hd : ∀ u : ℝ, deriv (fun u : ℝ => Real.exp (u / 2)) u = Real.exp (u / 2) / 2 := fun u =>
    ((Real.hasDerivAt_exp _).comp u ((hasDerivAt_id u).div_const 2)).deriv.trans (by simp; ring)
  rw [smoothDiracWeylC_dirac_radialMul]
  refine cliffordSmoothFun.ext fun ξ => ?_
  simp only [cliffordSmoothFun.add_apply, cliffordSmoothFun.smul_apply, smoothRadialMulC_apply,
    hd, smul_add, smul_smul]
  congr 2
  push_cast
  ring

/-- **`∂[e^{−|ξ|²/2} g] = e^{−|ξ|²/2} (∂ − x) g`**. -/
theorem smoothDiracWeylC_dirac_expNegHalf (g : cliffordSmoothFun m) :
    (smoothDiracWeylC m).dirac (smoothRadialMulC _ contDiff_exp_neg_half g) =
      smoothRadialMulC _ contDiff_exp_neg_half
        ((smoothDiracWeylC m).dirac g - (smoothDiracWeylC m).pos g) := by
  have hd : ∀ u : ℝ, deriv (fun u : ℝ => Real.exp (-u / 2)) u = -(Real.exp (-u / 2) / 2) :=
    fun u => ((Real.hasDerivAt_exp _).comp u ((hasDerivAt_id u).neg.div_const 2)).deriv.trans
      (by simp; ring)
  rw [smoothDiracWeylC_dirac_radialMul]
  refine cliffordSmoothFun.ext fun ξ => ?_
  simp only [cliffordSmoothFun.add_apply, cliffordSmoothFun.sub_apply,
    cliffordSmoothFun.smul_apply, smoothRadialMulC_apply, hd, smul_sub, smul_smul]
  rw [sub_eq_neg_add, ← neg_smul]
  congr 2
  push_cast
  ring

/-! ## Homogeneity from the Euler equation -/

/-- **A smooth solution of `E g = k g` is homogeneous of degree `k` on rays**:
`g(tξ) = tᵏ g(ξ)` for `t > 0`. -/
theorem cliffordSmoothFun_homogeneous_of_euler {g : cliffordSmoothFun m} {k : ℕ}
    (hE : ∀ ξ, fderiv ℝ g ξ ξ = (k : ℂ) • g ξ) {t : ℝ} (ht : 0 < t)
    (ξ : EuclideanSpace ℝ (Fin m)) : g (t • ξ) = ((t ^ k : ℝ) : ℂ) • g ξ := by
  set ψ : ℝ → CliffordCoordVec m := fun s => (s ^ k)⁻¹ • g (s • ξ) with hψ
  have hderiv : ∀ s : ℝ, 0 < s → HasDerivAt ψ 0 s := by
    intro s hs
    have h1 : HasDerivAt (fun s : ℝ => g (s • ξ)) (fderiv ℝ g (s • ξ) ξ) s := by
      have := (cliffordSmoothFun.hasFDerivAt g (s • ξ)).comp_hasDerivAt s
        ((hasDerivAt_id s).smul_const ξ)
      rw [one_smul] at this
      exact this
    have h2 : HasDerivAt (fun s : ℝ => (s ^ k)⁻¹) (-(k * s ^ (k - 1)) / (s ^ k) ^ 2) s :=
      (hasDerivAt_pow k s).fun_inv (pow_ne_zero _ hs.ne')
    have hE' : fderiv ℝ g (s • ξ) ξ = (s⁻¹ * k) • g (s • ξ) := by
      have h := hE (s • ξ)
      rw [map_smul] at h
      rw [mul_smul, Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℂ, ← h, smul_smul,
        inv_mul_cancel₀ hs.ne', one_smul]
    convert h2.smul h1 using 1
    rw [hE', smul_smul, ← add_smul]
    symm
    convert zero_smul ℝ (g (s • ξ)) using 2
    have := hs.ne'
    rcases k with _ | k
    · simp
    · rw [Nat.add_sub_cancel, pow_succ]
      field_simp
      ring
  have hconst := IsOpen.is_const_of_deriv_eq_zero isOpen_Ioi (convex_Ioi 0).isPreconnected
    (fun s hs => (hderiv s hs).differentiableAt.differentiableWithinAt)
    (fun s hs => (hderiv s hs).deriv) (Set.mem_Ioi.2 ht) (Set.mem_Ioi.2 one_pos)
  simp only [hψ, one_pow, inv_one, one_smul] at hconst
  rw [← hconst, Complex.coe_smul, smul_smul, mul_inv_cancel₀ (pow_ne_zero _ ht.ne'), one_smul]

end CliffordAnalysis
