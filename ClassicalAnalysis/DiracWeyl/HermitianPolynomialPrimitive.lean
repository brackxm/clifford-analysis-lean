/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.DiracWeyl.HermitianKernelFischer

/-!
# Polynomial primitives for the Hermitean Dirac operators

[BDeSLS13, §5, Theorems 8 and 8']: on `ℂ[z, zᶜ] ⊗ A` (`hPolyDW 𝔊`), with `P^r_{a,b}` the
polynomials of bidegree `(a, b)` and spinor degree `r` (`hPolySpin 𝔊 a b (n − r)`):

* **Theorem 8** (`exists_hDirac_primitive`): for `1 ≤ r` and `P ∈ P^r_{a,b}` with `∂_z P = 0` there
  is `Q ∈ P^{r−1}_{a+1,b}` with `∂_z Q = P` and `∂_z† Q = 0`;
* **Theorem 8'** (`exists_hDiracDagger_primitive`): for `r + 1 ≤ n` and `P ∈ P^r_{a,b}` with
  `∂_z† P = 0` there is `Q ∈ P^{r+1}_{a,b+1}` with `∂_z† Q = P` and `∂_z Q = 0`;
* in both, `Q` is unique up to an `h`-monogenic polynomial of its space.

As in the paper, `P` is split by the Fischer decomposition of `Ker ∂_z` ([BDeSLS10, Theorem 1],
`iSup_kerDzPiece`) and each piece is hit by an element of a piece of `Ker ∂_z†`, from the
commutators of `∂_z` with `|z|^{2j}`, `(z z†)^{j+1}`, `(z†z)^{j+1}` (`KerRel.hDirac_word_apply`,
`KerRel.hDirac_normSq_pow_hz_apply`): `∂_z(z M) = (a + r) M`,
`∂_z |z|^{2j}(z z† + c z†z) N = (λ + j + 1 − cλ) |z|^{2j} z† N` and
`∂_z |z|^{2j+2} z N = |z|^{2j}((λ + j + 1) z†z + λ z z†) N`, `λ` the eigenvalue of `E_z + β`
on `N`.

Clifford-free. See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

namespace ClassicalAnalysis

section Words

variable {M : Type*} [AddCommGroup M] [Module ℂ M] {Z Zd D A : Module.End ℂ M}
  (h : KerRel Z Zd D A)
include h

/-- `D (Z m) = λ m` for `D m = 0`, `A m = λ m`. -/
theorem KerRel.hDirac_hz_apply {m : M} {lam : ℂ} (hD : D m = 0) (hA : A m = lam • m) :
    D (Z m) = lam • m := by
  have := LinearMap.congr_fun h.anti_Z m
  rw [LinearMap.add_apply, mul_apply_eq_comp, mul_apply_eq_comp, hD, map_zero, add_zero] at this
  rw [this, hA]

/-- `D N^j(Z Z† + c Z†Z) m = (λ + j + 1 − cλ) N^j Z† m` for `D m = 0`, `A m = λ m`. -/
theorem KerRel.hDirac_word_apply {m : M} {lam : ℂ} (hD : D m = 0) (hA : A m = lam • m)
    (j : ℕ) (c : ℂ) :
    D (((Z * Zd + Zd * Z) ^ j * (Z * Zd + c • (Zd * Z))) m) =
      (lam + (j + 1) - c * lam) • (((Z * Zd + Zd * Z) ^ j * Zd) m) := by
  have e : (Z * Zd + Zd * Z) ^ j * (Z * Zd + c • (Zd * Z)) =
      (Z * Zd) ^ (j + 1) + c • (Zd * Z) ^ (j + 1) := by
    rw [h.ZZd_pow, h.ZdZ_pow, mul_add, mul_smul_comm]
  have h1 := LinearMap.congr_fun (h.comm_ZZd_pow j) m
  have h2 := LinearMap.congr_fun (h.comm_ZdZ_pow j) m
  simp only [LinearMap.sub_apply, mul_apply_eq_comp, hD, map_zero, sub_zero, LinearMap.neg_apply,
    LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self, hA, map_smul] at h1 h2
  rw [e, LinearMap.add_apply, map_add, LinearMap.smul_apply, map_smul, h1, h2]
  simp only [mul_apply_eq_comp, map_add, map_smul]
  push_cast
  module

/-- `D N^{j+1} Z m = (λ + j + 1) N^j Z†Z m + λ N^j Z Z† m` for `D m = 0`, `A m = λ m`. -/
theorem KerRel.hDirac_normSq_pow_hz_apply {m : M} {lam : ℂ} (hD : D m = 0)
    (hA : A m = lam • m) (j : ℕ) :
    D (((Z * Zd + Zd * Z) ^ (j + 1) * Z) m) =
      (lam + (j + 1)) • (((Z * Zd + Zd * Z) ^ j * (Zd * Z)) m) +
        lam • (((Z * Zd + Zd * Z) ^ j * (Z * Zd)) m) := by
  have h1 := LinearMap.congr_fun (h.comm_N_pow (j + 1)) (Z m)
  simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply,
    Nat.add_sub_cancel] at h1
  rw [mul_apply_eq_comp, eq_add_of_sub_eq h1, h.hDirac_hz_apply hD hA, map_smul, pow_succ]
  simp only [mul_apply_eq_comp, LinearMap.add_apply, map_add]
  push_cast
  module

end Words

section Poly

variable {A : Type*} [Ring A] [Algebra ℂ A] {n : ℕ} (𝔊 : CliffordGens A (n + n))

theorem hMonSpin_congr {a b v a' b' v' : ℤ} (ha : a = a') (hb : b = b') (hv : v = v') :
    hMonSpin 𝔊 a b v = hMonSpin 𝔊 a' b' v' := by
  subst ha hb hv; rfl

variable {ι : Type*} [Fintype ι] (bA : Module.Basis ι ℂ A)
  (hG : ∀ a x y, basisInner bA (𝔊.G a * x) y = -basisInner bA x (𝔊.G a * y))
include hG

theorem mem_kerDzD_of_mem_piece [FiniteDimensional ℂ A] {a b v : ℤ} (hc : (b : ℂ) + v ≠ 0)
    (i : Option (Bool × ℕ)) {x : HPoly A n} (hx : x ∈ kerDzDPiece 𝔊 a b v i) :
    x ∈ kerDzD 𝔊 a b v :=
  (iSup_kerDzDPiece 𝔊 bA hG hc).le (Submodule.mem_iSup_of_mem i hx)

theorem mem_kerDz_of_mem_piece [FiniteDimensional ℂ A] {a b v : ℤ} (hc : (a : ℂ) + n - v ≠ 0)
    (i : Option (Bool × ℕ)) {x : HPoly A n} (hx : x ∈ kerDzPiece 𝔊 a b v i) :
    x ∈ kerDz 𝔊 a b v :=
  (iSup_kerDzPiece 𝔊 bA hG hc).le (Submodule.mem_iSup_of_mem i hx)

/-- The image under `∂_z` of `Ker^{r−1}_{a+1,b} ∂_z†` contains `Ker^r_{a,b} ∂_z`, `1 ≤ r ≤ n`. -/
theorem kerDz_le_map_kerDzD [FiniteDimensional ℂ A] (a b r : ℕ) (hr : 1 ≤ r) (hrn : r ≤ n) :
    kerDz 𝔊 a b (n - r) ≤ (kerDzD 𝔊 (a + 1) b (n - r + 1)).map (hPolyDW 𝔊).hDirac := by
  set S := hPolyDW 𝔊
  have hR := S.kerRel
  have hc := natCast_add_sub_ne_zero (n := n) (a := a) hr
  have hD1 : (b : ℂ) + ((n : ℂ) - r + 1) ≠ 0 := by
    have : ((b + (n - r) + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : b + (n - r) + 1 ≠ 0)
    convert this using 1; push_cast [Nat.cast_sub hrn]; ring
  have hc' : (((b : ℤ) : ℂ)) + ((((n : ℤ) - r + 1 : ℤ)) : ℂ) ≠ 0 := by
    convert hD1 using 1; push_cast; ring
  have hN := hNormSq_eq_add 𝔊
  rw [← iSup_kerDzPiece 𝔊 bA hG hc]
  refine iSup_le fun i => ?_
  rintro x hx
  rcases i with _ | ⟨_ | _, j⟩
  · -- `x ∈ M^r_{a,b}`: `x = ∂_z (z x)/(a + r)`
    have hx' : x ∈ hMonSpin 𝔊 a b (n - r) := hx
    obtain ⟨hp, hD, -⟩ := (mem_hMonSpin 𝔊).1 hx'
    refine ⟨((((a : ℤ) : ℂ) + n - (((n : ℤ) - r : ℤ) : ℂ))⁻¹) • ((S.hNormSq ^ 0 * S.hz) x),
      mem_kerDzD_of_mem_piece 𝔊 bA hG hc' (some (false, 0)) (Submodule.smul_mem _ _
        (Submodule.mem_map_of_mem ?_)), ?_⟩
    · rw [hMonSpin_congr 𝔊 (a' := a) (b' := b) (v' := n - r) (by push_cast; ring)
        (by push_cast; ring) (by ring)]
      exact hx'
    · rw [map_smul, pow_zero, one_mul, hR.hDirac_hz_apply hD (kerA_apply hp), smul_smul,
        inv_mul_cancel₀ hc, one_smul]
  · -- `x = |z|^{2j} z† m`
    obtain ⟨m, hm, rfl⟩ := Submodule.mem_map.1 hx
    by_cases hj : (b : ℤ) - j - 1 < 0
    · rw [hMonSpin_eq_bot 𝔊 (Or.inr (Or.inl hj)), Submodule.mem_bot] at hm
      subst hm
      exact ⟨0, Submodule.zero_mem _, by simp⟩
    obtain ⟨hp, hD, -⟩ := (mem_hMonSpin 𝔊).1 hm
    set lam : ℂ := (a : ℂ) - j + n - ((n : ℂ) - r + 1)
    set c : ℂ := ((b : ℂ) - j - 1 + ((n : ℂ) - r + 1)) / ((b : ℂ) + ((n : ℂ) - r + 1))
    have hk : lam + (j + 1) - c * lam ≠ 0 := by
      have e : (lam + (j + 1) - c * lam) * ((b : ℂ) + ((n : ℂ) - r + 1)) =
          ((j : ℂ) + 1) * ((a : ℂ) + b + n - j) := by
        simp only [lam, c]
        field_simp
        ring
      intro h0
      rw [h0, zero_mul] at e
      have hjb : j + 1 ≤ b := by omega
      have h1 : ((j : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
      have h2 : ((a : ℂ) + b + n - j) ≠ 0 := by
        have : ((a + b + n - j : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : a + b + n - j ≠ 0)
        convert this using 1; push_cast [Nat.cast_sub (by omega : j ≤ a + b + n)]; ring
      exact mul_ne_zero h1 h2 e.symm
    have hA : (S.spinEuler + S.hEuler) m = lam • m := by
      rw [kerA_apply hp]; congr 1; simp only [lam]; push_cast; ring
    refine ⟨(lam + (j + 1) - c * lam)⁻¹ • ((S.hNormSq ^ j * (S.hz * S.hzDagger +
        c • (S.hzDagger * S.hz))) m),
      mem_kerDzD_of_mem_piece 𝔊 bA hG hc' (some (true, j)) (Submodule.smul_mem _ _ ?_), ?_⟩
    · refine Submodule.mem_map.2 ⟨m, ?_, ?_⟩
      · rw [hMonSpin_congr 𝔊 (a' := (a : ℤ) - j) (b' := (b : ℤ) - j - 1) (v' := n - r + 1)
          (by ring) (by ring) (by ring)]
        exact hm
      · simp only [c]
        congr 4
        push_cast
        ring
    · rw [map_smul, hN, hR.hDirac_word_apply hD hA, smul_smul, inv_mul_cancel₀ hk, one_smul]
  · -- `x = |z|^{2j}(z†z + c z z†) m`
    obtain ⟨m, hm, rfl⟩ := Submodule.mem_map.1 hx
    obtain ⟨hp, hD, -⟩ := (mem_hMonSpin 𝔊).1 hm
    set mu : ℂ := ((a : ℤ) : ℂ) + n - (((n : ℤ) - r : ℤ) : ℂ)
    set lam : ℂ := ((((a : ℤ) - j - 1 : ℤ)) : ℂ) + n - (((n : ℤ) - r : ℤ) : ℂ)
    have hlm : lam + (j + 1) = mu := by simp only [lam, mu]; push_cast; ring
    have hA : (S.spinEuler + S.hEuler) m = lam • m := kerA_apply hp
    refine ⟨mu⁻¹ • ((S.hNormSq ^ (j + 1) * S.hz) m),
      mem_kerDzD_of_mem_piece 𝔊 bA hG hc' (some (false, j + 1)) (Submodule.smul_mem _ _
        (Submodule.mem_map_of_mem ?_)), ?_⟩
    · rw [hMonSpin_congr 𝔊 (a' := (a : ℤ) - j - 1) (b' := (b : ℤ) - j - 1) (v' := n - r)
        (by push_cast; ring) (by push_cast; ring) (by ring)]
      exact hm
    · rw [map_smul, hN, hR.hDirac_normSq_pow_hz_apply hD hA, hlm, ← hN, mul_add, mul_smul_comm,
        LinearMap.add_apply, LinearMap.smul_apply, smul_add, smul_smul, smul_smul,
        inv_mul_cancel₀ hc, one_smul, inv_mul_eq_div]
      congr 2
      simp only [lam, mu]
      push_cast
      ring

/-- **[BDeSLS13, Theorem 8]**: for `1 ≤ r` and `P ∈ P^r_{a,b}` with `∂_z P = 0` there is
`Q ∈ P^{r−1}_{a+1,b}` with `∂_z Q = P` and `∂_z† Q = 0`. -/
theorem exists_hDirac_primitive [FiniteDimensional ℂ A] (a b r : ℕ) (hr : 1 ≤ r)
    {P : HPoly A n} (hP : P ∈ hPolySpin 𝔊 a b (n - r)) (hDP : (hPolyDW 𝔊).hDirac P = 0) :
    ∃ Q ∈ hPolySpin 𝔊 (a + 1) b (n - r + 1),
      (hPolyDW 𝔊).hDirac Q = P ∧ (hPolyDW 𝔊).hDiracDagger Q = 0 := by
  by_cases hrn : r ≤ n
  · obtain ⟨Q, hQ, rfl⟩ := kerDz_le_map_kerDzD 𝔊 bA hG a b r hr hrn ⟨hP, hDP⟩
    exact ⟨Q, hQ.1, rfl, hQ.2⟩
  · rw [hPolySpin_eq_bot 𝔊 (Or.inr (Or.inr (Or.inl (by omega)))), Submodule.mem_bot] at hP
    exact ⟨0, Submodule.zero_mem _, by simp [hP], by simp⟩

/-- The image under `∂_z†` of `Ker^{r+1}_{a,b+1} ∂_z` contains `Ker^r_{a,b} ∂_z†`, `r + 1 ≤ n`. -/
theorem kerDzD_le_map_kerDz [FiniteDimensional ℂ A] (a b r : ℕ) (hrn : r + 1 ≤ n) :
    kerDzD 𝔊 a b (n - r) ≤ (kerDz 𝔊 a (b + 1) (n - r - 1)).map (hPolyDW 𝔊).hDiracDagger := by
  set S := hPolyDW 𝔊
  have hR := S.kerRelDagger
  have hc : ((b : ℤ) : ℂ) + (((n : ℤ) - r : ℤ) : ℂ) ≠ 0 := by
    have : ((b + (n - r) : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : b + (n - r) ≠ 0)
    convert this using 1; push_cast [Nat.cast_sub (by omega : r ≤ n)]; ring
  have hD1 : (a : ℂ) + r + 1 ≠ 0 := by exact_mod_cast (by omega : a + r + 1 ≠ 0)
  have hc' : (((a : ℤ) : ℂ)) + n - ((((n : ℤ) - r - 1 : ℤ)) : ℂ) ≠ 0 := by
    convert hD1 using 1; push_cast; ring
  have hN := hNormSq_eq_add' 𝔊
  rw [← iSup_kerDzDPiece 𝔊 bA hG hc]
  refine iSup_le fun i => ?_
  rintro x hx
  rcases i with _ | ⟨_ | _, j⟩
  · -- `x ∈ M^r_{a,b}`: `x = ∂_z† (z† x)/(b + n − r)`
    have hx' : x ∈ hMonSpin 𝔊 a b (n - r) := hx
    obtain ⟨hp, -, hD⟩ := (mem_hMonSpin 𝔊).1 hx'
    refine ⟨((((b : ℤ) : ℂ) + (((n : ℤ) - r : ℤ) : ℂ))⁻¹) • ((S.hNormSq ^ 0 * S.hzDagger) x),
      mem_kerDz_of_mem_piece 𝔊 bA hG hc' (some (false, 0)) (Submodule.smul_mem _ _
        (Submodule.mem_map_of_mem ?_)), ?_⟩
    · rw [hMonSpin_congr 𝔊 (a' := a) (b' := b) (v' := n - r) (by push_cast; ring)
        (by push_cast; ring) (by ring)]
      exact hx'
    · rw [map_smul, pow_zero, one_mul, hR.hDirac_hz_apply hD (kerB_apply hp), smul_smul,
        inv_mul_cancel₀ hc, one_smul]
  · -- `x = |z|^{2j} z m`
    obtain ⟨m, hm, rfl⟩ := Submodule.mem_map.1 hx
    by_cases hj : (a : ℤ) - j - 1 < 0
    · rw [hMonSpin_eq_bot 𝔊 (Or.inl hj), Submodule.mem_bot] at hm
      subst hm
      exact ⟨0, Submodule.zero_mem _, by simp⟩
    obtain ⟨hp, -, hD⟩ := (mem_hMonSpin 𝔊).1 hm
    set lam : ℂ := (b : ℂ) - j + ((n : ℂ) - r - 1)
    set c : ℂ := ((a : ℂ) - j - 1 + r + 1) / ((a : ℂ) + r + 1)
    have hk : lam + (j + 1) - c * lam ≠ 0 := by
      have e : (lam + (j + 1) - c * lam) * ((a : ℂ) + r + 1) =
          ((j : ℂ) + 1) * ((a : ℂ) + b + n - j) := by
        simp only [lam, c]
        field_simp
        ring
      intro h0
      rw [h0, zero_mul] at e
      have hja : j + 1 ≤ a := by omega
      have h1 : ((j : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
      have h2 : ((a : ℂ) + b + n - j) ≠ 0 := by
        have : ((a + b + n - j : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : a + b + n - j ≠ 0)
        convert this using 1; push_cast [Nat.cast_sub (by omega : j ≤ a + b + n)]; ring
      exact mul_ne_zero h1 h2 e.symm
    have hA : (((n : Module.End ℂ (HPoly A n)) - S.spinEuler) + S.hEulerDagger) m = lam • m := by
      rw [kerB_apply hp]; congr 1; simp only [lam]; push_cast; ring
    refine ⟨(lam + (j + 1) - c * lam)⁻¹ • ((S.hNormSq ^ j * (S.hzDagger * S.hz +
        c • (S.hz * S.hzDagger))) m),
      mem_kerDz_of_mem_piece 𝔊 bA hG hc' (some (true, j)) (Submodule.smul_mem _ _ ?_), ?_⟩
    · refine Submodule.mem_map.2 ⟨m, ?_, ?_⟩
      · rw [hMonSpin_congr 𝔊 (a' := (a : ℤ) - j - 1) (b' := (b : ℤ) - j) (v' := n - r - 1)
          (by ring) (by ring) (by ring)]
        exact hm
      · simp only [c]
        congr 4
        push_cast
        ring
    · rw [map_smul, hN, hR.hDirac_word_apply hD hA, smul_smul, inv_mul_cancel₀ hk, one_smul]
  · -- `x = |z|^{2j}(z z† + c z†z) m`
    obtain ⟨m, hm, rfl⟩ := Submodule.mem_map.1 hx
    obtain ⟨hp, -, hD⟩ := (mem_hMonSpin 𝔊).1 hm
    set mu : ℂ := ((b : ℤ) : ℂ) + (((n : ℤ) - r : ℤ) : ℂ)
    set lam : ℂ := ((((b : ℤ) - j - 1 : ℤ)) : ℂ) + (((n : ℤ) - r : ℤ) : ℂ)
    have hlm : lam + (j + 1) = mu := by simp only [lam, mu]; push_cast; ring
    have hA : (((n : Module.End ℂ (HPoly A n)) - S.spinEuler) + S.hEulerDagger) m = lam • m :=
      kerB_apply hp
    refine ⟨mu⁻¹ • ((S.hNormSq ^ (j + 1) * S.hzDagger) m),
      mem_kerDz_of_mem_piece 𝔊 bA hG hc' (some (false, j + 1)) (Submodule.smul_mem _ _
        (Submodule.mem_map_of_mem ?_)), ?_⟩
    · rw [hMonSpin_congr 𝔊 (a' := (a : ℤ) - j - 1) (b' := (b : ℤ) - j - 1) (v' := n - r)
        (by push_cast; ring) (by push_cast; ring) (by ring)]
      exact hm
    · rw [map_smul, hN, hR.hDirac_normSq_pow_hz_apply hD hA, hlm, ← hN, mul_add, mul_smul_comm,
        LinearMap.add_apply, LinearMap.smul_apply, smul_add, smul_smul, smul_smul,
        inv_mul_cancel₀ hc, one_smul, inv_mul_eq_div]
      congr 2
      simp only [lam, mu]
      push_cast
      ring

/-- **[BDeSLS13, Theorem 8']**: for `r + 1 ≤ n` and `P ∈ P^r_{a,b}` with `∂_z† P = 0` there is
`Q ∈ P^{r+1}_{a,b+1}` with `∂_z† Q = P` and `∂_z Q = 0`. -/
theorem exists_hDiracDagger_primitive [FiniteDimensional ℂ A] (a b r : ℕ) (hrn : r + 1 ≤ n)
    {P : HPoly A n} (hP : P ∈ hPolySpin 𝔊 a b (n - r))
    (hDP : (hPolyDW 𝔊).hDiracDagger P = 0) :
    ∃ Q ∈ hPolySpin 𝔊 a (b + 1) (n - r - 1),
      (hPolyDW 𝔊).hDiracDagger Q = P ∧ (hPolyDW 𝔊).hDirac Q = 0 := by
  obtain ⟨Q, hQ, rfl⟩ := kerDzD_le_map_kerDz 𝔊 bA hG a b r hrn ⟨hP, hDP⟩
  exact ⟨Q, hQ.1, rfl, hQ.2⟩

end Poly

/-- **Theorem 8, uniqueness**: two such `Q` differ by an `h`-monogenic polynomial of
`P^{r−1}_{a+1,b}`. -/
theorem hDirac_primitive_sub_mem {A : Type*} [Ring A] [Algebra ℂ A] {n : ℕ}
    (𝔊 : CliffordGens A (n + n)) {a b v : ℤ} {P Q Q' : HPoly A n}
    (hQ : Q ∈ hPolySpin 𝔊 a b v) (hQ' : Q' ∈ hPolySpin 𝔊 a b v)
    (h1 : (hPolyDW 𝔊).hDirac Q = P ∧ (hPolyDW 𝔊).hDiracDagger Q = 0)
    (h2 : (hPolyDW 𝔊).hDirac Q' = P ∧ (hPolyDW 𝔊).hDiracDagger Q' = 0) :
    Q - Q' ∈ hMonSpin 𝔊 a b v :=
  (mem_hMonSpin 𝔊).2 ⟨Submodule.sub_mem _ hQ hQ', by rw [map_sub, h1.1, h2.1, sub_self],
    by rw [map_sub, h1.2, h2.2, sub_self]⟩

/-- **Theorem 8', uniqueness**: two such `Q` differ by an `h`-monogenic polynomial of
`P^{r+1}_{a,b+1}`. -/
theorem hDiracDagger_primitive_sub_mem {A : Type*} [Ring A] [Algebra ℂ A] {n : ℕ}
    (𝔊 : CliffordGens A (n + n)) {a b v : ℤ} {P Q Q' : HPoly A n}
    (hQ : Q ∈ hPolySpin 𝔊 a b v) (hQ' : Q' ∈ hPolySpin 𝔊 a b v)
    (h1 : (hPolyDW 𝔊).hDiracDagger Q = P ∧ (hPolyDW 𝔊).hDirac Q = 0)
    (h2 : (hPolyDW 𝔊).hDiracDagger Q' = P ∧ (hPolyDW 𝔊).hDirac Q' = 0) :
    Q - Q' ∈ hMonSpin 𝔊 a b v :=
  (mem_hMonSpin 𝔊).2 ⟨Submodule.sub_mem _ hQ hQ', by rw [map_sub, h1.2, h2.2, sub_self],
    by rw [map_sub, h1.1, h2.1, sub_self]⟩

end ClassicalAnalysis
