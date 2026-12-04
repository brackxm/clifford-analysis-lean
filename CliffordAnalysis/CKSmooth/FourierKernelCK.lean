/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.CKSmooth.PlaneWaveCK

/-!
# The CK extension of the Fourier kernel

[DSS92, II.0.2.4, Example (3.2), p. 154] extends `e^{i⟨x, t⟩}` to
`e^{i⟨x, t⟩} (ch(x₀ |t|) − i (t/|t|) sh(x₀ |t|))`, in `ℂ ⊗ Cl_{0,n}` with a central `i`. The
library's algebra is real, and `ψ_ω(i) = −ω` does not model a central `i`, so the example is
taken through its real and imaginary parts. For a unit vector `ω`, `r ∈ ℝ` (so `t = r ω`) and
`u = ⟨x, ω⟩`:

* `planeWaveHom_cos` — `ψ_ω(cos(r(u + i x₀))) = cos(r u) ch(r x₀) + sin(r u) sh(r x₀) ω`;
* `planeWaveHom_sin` — `ψ_ω(sin(r(u + i x₀))) = sin(r u) ch(r x₀) − cos(r u) sh(r x₀) ω`;
* `smoothCKMonogenicOnNhd_planeWaveCos`, `smoothCKMonogenicOnNhd_planeWaveSin` — both are
  monogenic on `ℝ^{n+1}`;
* `eqOn_planeWaveCos`, `eqOn_planeWaveSin` — for `n ≥ 1` they are the CK extensions of
  `cos(r⟨x, ω⟩)` and `sin(r⟨x, ω⟩)`: the only monogenic functions on `ℝ^{n+1}` with these values
  on `x₀ = 0`.

The first plus `i` times the second is the source's formula, `e^{iru}(ch(r x₀) − i ω sh(r x₀))`,
for `t = r ω`. Both come from the CK extension of a plane wave (`CKSmooth/PlaneWaveCK.lean`) with
`f = cos(r ·)` and `f = sin(r ·)`, entire and real on the real axis.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Complex

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-- `cos(a + b i) = cos a ch b − (sin a sh b) i` for real `a`, `b`. -/
theorem cos_ofReal_add_ofReal_mul_I (a b : ℝ) :
    Complex.cos (a + b * I) =
      ((Real.cos a * Real.cosh b : ℝ) : ℂ) - ((Real.sin a * Real.sinh b : ℝ) : ℂ) * I := by
  rw [cos_add_mul_I, ← ofReal_cos, ← ofReal_cosh, ← ofReal_sin, ← ofReal_sinh]
  push_cast; ring

/-- `sin(a + b i) = sin a ch b + (cos a sh b) i` for real `a`, `b`. -/
theorem sin_ofReal_add_ofReal_mul_I (a b : ℝ) :
    Complex.sin (a + b * I) =
      ((Real.sin a * Real.cosh b : ℝ) : ℂ) + ((Real.cos a * Real.sinh b : ℝ) : ℂ) * I := by
  rw [sin_add_mul_I, ← ofReal_cos, ← ofReal_cosh, ← ofReal_sin, ← ofReal_sinh]
  push_cast; ring

/-- `r(⟨x, ω⟩ + i x₀) = r⟨x, ω⟩ + i r x₀`. -/
theorem ofReal_mul_planeWaveCoord (η : unitSphere n) (r : ℝ) (p : ℝ × EuclideanPoint n) :
    (r : ℂ) * planeWaveCoord η p = ((r * ∑ j, p.2 j * euclideanSpaceEquiv n (η : 𝔼) j : ℝ) : ℂ) +
      ((r * p.1 : ℝ) : ℂ) * I := by
  rw [planeWaveCoord_apply]; push_cast; ring

/-- **The CK extension of `cos(r⟨x, ω⟩)`, explicitly** [DSS92, II.0.2.4, Example (3.2), p. 154,
real part]: `ψ_ω(cos(r(⟨x, ω⟩ + i x₀))) = cos(r⟨x, ω⟩) ch(r x₀) + sin(r⟨x, ω⟩) sh(r x₀) ω`. -/
theorem planeWaveHom_cos (η : unitSphere n) (r : ℝ) (p : ℝ × EuclideanPoint n) :
    planeWaveHom η (Complex.cos (r * planeWaveCoord η p)) =
      (Real.cos (r * ∑ j, p.2 j * euclideanSpaceEquiv n (η : 𝔼) j) * Real.cosh (r * p.1)) • 1 +
        (Real.sin (r * ∑ j, p.2 j * euclideanSpaceEquiv n (η : 𝔼) j) * Real.sinh (r * p.1)) •
          CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n η) := by
  rw [ofReal_mul_planeWaveCoord, cos_ofReal_add_ofReal_mul_I, planeWaveHom_apply,
    Algebra.algebraMap_eq_smul_one]
  simp only [sub_re, sub_im, ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im]
  module

/-- **The CK extension of `sin(r⟨x, ω⟩)`, explicitly** [DSS92, II.0.2.4, Example (3.2), p. 154,
imaginary part]: `ψ_ω(sin(r(⟨x, ω⟩ + i x₀))) = sin(r⟨x, ω⟩) ch(r x₀) − cos(r⟨x, ω⟩) sh(r x₀) ω`. -/
theorem planeWaveHom_sin (η : unitSphere n) (r : ℝ) (p : ℝ × EuclideanPoint n) :
    planeWaveHom η (Complex.sin (r * planeWaveCoord η p)) =
      (Real.sin (r * ∑ j, p.2 j * euclideanSpaceEquiv n (η : 𝔼) j) * Real.cosh (r * p.1)) • 1 -
        (Real.cos (r * ∑ j, p.2 j * euclideanSpaceEquiv n (η : 𝔼) j) * Real.sinh (r * p.1)) •
          CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n η) := by
  rw [ofReal_mul_planeWaveCoord, sin_ofReal_add_ofReal_mul_I, planeWaveHom_apply,
    Algebra.algebraMap_eq_smul_one]
  simp only [add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im]
  module

/-- `cos(r ·)` is entire. -/
theorem differentiableOn_cos_mul (r : ℝ) :
    DifferentiableOn ℂ (fun z : ℂ => Complex.cos (r * z)) Set.univ :=
  (Complex.differentiable_cos.comp (differentiable_id.const_mul _)).differentiableOn

/-- `sin(r ·)` is entire. -/
theorem differentiableOn_sin_mul (r : ℝ) :
    DifferentiableOn ℂ (fun z : ℂ => Complex.sin (r * z)) Set.univ :=
  (Complex.differentiable_sin.comp (differentiable_id.const_mul _)).differentiableOn

/-- `cos(r⟨x, ω⟩) ch(r x₀) + sin(r⟨x, ω⟩) sh(r x₀) ω` is monogenic on `ℝ^{n+1}`
[DSS92, II.0.2.4, Example (3.2), p. 154]. -/
theorem smoothCKMonogenicOnNhd_planeWaveCos (η : unitSphere n) (r : ℝ) :
    SmoothCKMonogenicOnNhd (fun p : ℝ × EuclideanPoint n =>
      (Real.cos (r * ∑ j, p.2 j * euclideanSpaceEquiv n (η : 𝔼) j) * Real.cosh (r * p.1)) • 1 +
        (Real.sin (r * ∑ j, p.2 j * euclideanSpaceEquiv n (η : 𝔼) j) * Real.sinh (r * p.1)) •
          CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n η)) Set.univ := by
  have h := smoothCKMonogenicOnNhd_monogenicPlaneWave η isOpen_univ (differentiableOn_cos_mul r)
  simp only [Set.preimage_univ, planeWaveHom_cos] at h
  exact h

/-- `sin(r⟨x, ω⟩) ch(r x₀) − cos(r⟨x, ω⟩) sh(r x₀) ω` is monogenic on `ℝ^{n+1}`
[DSS92, II.0.2.4, Example (3.2), p. 154]. -/
theorem smoothCKMonogenicOnNhd_planeWaveSin (η : unitSphere n) (r : ℝ) :
    SmoothCKMonogenicOnNhd (fun p : ℝ × EuclideanPoint n =>
      (Real.sin (r * ∑ j, p.2 j * euclideanSpaceEquiv n (η : 𝔼) j) * Real.cosh (r * p.1)) • 1 -
        (Real.cos (r * ∑ j, p.2 j * euclideanSpaceEquiv n (η : 𝔼) j) * Real.sinh (r * p.1)) •
          CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n η)) Set.univ := by
  have h := smoothCKMonogenicOnNhd_monogenicPlaneWave η isOpen_univ (differentiableOn_sin_mul r)
  simp only [Set.preimage_univ, planeWaveHom_sin] at h
  exact h

/-- **The CK extension of `cos(r⟨x, ω⟩)`** [DSS92, II.0.2.4, Example (3.2), p. 154], `n ≥ 1`:
a monogenic function on `ℝ^{n+1}` equal to `cos(r⟨x, ω⟩)` on `x₀ = 0` is
`cos(r⟨x, ω⟩) ch(r x₀) + sin(r⟨x, ω⟩) sh(r x₀) ω`. -/
theorem eqOn_planeWaveCos (hn : 1 ≤ n) (η : unitSphere n) (r : ℝ)
    {G : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hG : SmoothCKMonogenicOnNhd G Set.univ)
    (h0 : ∀ x : EuclideanPoint n,
      G (0, x) = Real.cos (r * ∑ j, x j * euclideanSpaceEquiv n (η : 𝔼) j) • 1) (p) :
    G p = (Real.cos (r * ∑ j, p.2 j * euclideanSpaceEquiv n (η : 𝔼) j) * Real.cosh (r * p.1)) • 1 +
      (Real.sin (r * ∑ j, p.2 j * euclideanSpaceEquiv n (η : 𝔼) j) * Real.sinh (r * p.1)) •
        CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n η) := by
  have hreal : ∀ u : ℝ, (Complex.cos (r * u)).im = 0 := fun u => by
    rw [← ofReal_mul, ← ofReal_cos, ofReal_im]
  have h := eqOn_monogenicPlaneWave hn η isOpen_univ (differentiableOn_cos_mul r) hreal
    isOpen_univ isPreconnected_univ (Set.subset_univ _) hG (Set.mem_univ ((0 : ℝ), 0)) rfl
    (fun x _ => by rw [h0, ← ofReal_mul, ← ofReal_cos, ofReal_re]) (Set.mem_univ p)
  rw [h]; exact planeWaveHom_cos η r p

/-- **The CK extension of `sin(r⟨x, ω⟩)`** [DSS92, II.0.2.4, Example (3.2), p. 154], `n ≥ 1`:
a monogenic function on `ℝ^{n+1}` equal to `sin(r⟨x, ω⟩)` on `x₀ = 0` is
`sin(r⟨x, ω⟩) ch(r x₀) − cos(r⟨x, ω⟩) sh(r x₀) ω`. -/
theorem eqOn_planeWaveSin (hn : 1 ≤ n) (η : unitSphere n) (r : ℝ)
    {G : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hG : SmoothCKMonogenicOnNhd G Set.univ)
    (h0 : ∀ x : EuclideanPoint n,
      G (0, x) = Real.sin (r * ∑ j, x j * euclideanSpaceEquiv n (η : 𝔼) j) • 1) (p) :
    G p = (Real.sin (r * ∑ j, p.2 j * euclideanSpaceEquiv n (η : 𝔼) j) * Real.cosh (r * p.1)) • 1 -
      (Real.cos (r * ∑ j, p.2 j * euclideanSpaceEquiv n (η : 𝔼) j) * Real.sinh (r * p.1)) •
        CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n η) := by
  have hreal : ∀ u : ℝ, (Complex.sin (r * u)).im = 0 := fun u => by
    rw [← ofReal_mul, ← ofReal_sin, ofReal_im]
  have h := eqOn_monogenicPlaneWave hn η isOpen_univ (differentiableOn_sin_mul r) hreal
    isOpen_univ isPreconnected_univ (Set.subset_univ _) hG (Set.mem_univ ((0 : ℝ), 0)) rfl
    (fun x _ => by rw [h0, ← ofReal_mul, ← ofReal_sin, ofReal_re]) (Set.mem_univ p)
  rw [h]; exact planeWaveHom_sin η r p

end CliffordAnalysis
