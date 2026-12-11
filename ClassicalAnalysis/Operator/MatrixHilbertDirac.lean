/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Operator.AnticommutingInvolutions

/-!
# The matrix Hermitean Hilbert–Dirac operator

The algebra behind F. Brackx–B. De Knock–H. De Schepper, *The Hermitean Hilbert–Dirac connection*
[BDKDeS09], §§3–4. In a complex algebra `A`, two anticommuting involutions `h`, `k` (the symbols of
the Hilbert transforms `H_X`, `H_X|`) and a central `t` (the symbol of `(−Δ)^{1/2}`) with the Dirac
symbols `d = t h`, `d| = t k` (`HilbertDiracSymbols`):

* `hZ = ½(h + ik)`, `hZd = −½(h − ik)` (`hZ`, `hZd`) are isotropic, `hZ hZd + hZd hZ = −1`,
  `hZ hZd − hZd hZ = i h k`; `∂_Z = −¼(d − id|)`, `∂_{Z†} = ¼(d + id|)` (`dZ`, `dZd`) are
  isotropic with `∂_Z ∂_{Z†} + ∂_{Z†} ∂_Z = −¼t²`, the symbol of `¼Δ`;
* **(3.1) of [BDKDeS09]**: `hZ ∂_Z + hZd ∂_{Z†} = −½ t` (`hZ_mul_dZ_add`) and
  `hZ ∂_{Z†} + hZd ∂_Z = 0` (`hZ_mul_dZd_add`), and `h d = d h = t`;
* the circulant matrices `!![a, b; b, a]` (`circ`), `𝐇 = circ hZ hZd`, `𝐃 = circ ∂_Z ∂_{Z†}`:
  `𝐇𝐃 = 𝐃𝐇 = circ (−½t) 0` (`circ_hZ_mul_circ_dZ`, `circ_dZ_mul_circ_hZ`), `𝐇² = circ 0 (−1)`,
  `𝐃² = circ 0 (−¼t²)`, `(𝐇𝐃)² = 𝐇²𝐃² = circ (¼t²) 0`, `𝐇𝐇† = 𝐇†𝐇 = −1` with
  `𝐇† = circ hZd hZ`, and `circ a b circ b a = circ (ab + ba) 0` for isotropic `a`, `b`
  (`circ_mul_circ_swap_of_sq`), which is `4𝐃𝐃† = 4𝐃†𝐃 = diag(Δ, Δ)`;
* on a complex inner product space with anticommuting self-adjoint involutions `U`, `V`: the
  circulant operator `𝐇(g₁, g₂) = (H_Z g₁ + H_{Z†} g₂, H_{Z†} g₁ + H_Z g₂)` on first rows
  (`circOp`, `matHilbert`), `𝐇𝐇† = 𝐇†𝐇 = −1` (`matHilbert_matHilbertDagger`), the circulant inner
  product `⟨F, G⟩ = (⟨f₁, g₁⟩ + ⟨f₂, g₂⟩, ⟨f₁, g₂⟩ + ⟨f₂, g₁⟩)` (`circInner`), with
  `⟨𝐇F, G⟩ = ⟨F, −𝐇†G⟩` (`circInner_matHilbert_left`); on a nonzero space neither `H_Z` nor
  `H_{Z†}` is self-adjoint (`not_forall_inner_hZOp_eq`, `not_forall_inner_hZdOp_eq`), nor is `𝐇`
  (`not_forall_circInner_matHilbert_eq`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Complex

namespace ClassicalAnalysis

/-- Scalar normalization for the symbol identities. -/
local macro "hd_scalars" : tactic =>
  `(tactic| (match_scalars <;> (try ring_nf) <;> (try simp only [Complex.I_sq]) <;> (try ring_nf) <;>
    (try norm_num)))

/-! ## Symbols in a complex algebra -/

section Algebra

variable {A : Type*} [Ring A] [Algebra ℂ A]

/-- `hZ = ½(h + ik)`. -/
def hZ (h k : A) : A := (1 / 2 : ℂ) • (h + I • k)

/-- `hZd = −½(h − ik)`. -/
def hZd (h k : A) : A := (-1 / 2 : ℂ) • (h - I • k)

/-- `∂_Z = −¼(d − id|)`. -/
def dZ (d e : A) : A := (-1 / 4 : ℂ) • (d - I • e)

/-- `∂_{Z†} = ¼(d + id|)`. -/
def dZd (d e : A) : A := (1 / 4 : ℂ) • (d + I • e)

/-- **The symbols of [BDKDeS09]**: anticommuting involutions `h`, `k` and a `t` commuting with
both. -/
structure HilbertDiracSymbols (h k t : A) : Prop where
  h_h : h * h = 1
  k_k : k * k = 1
  h_k : h * k = -(k * h)
  t_h : t * h = h * t
  t_k : t * k = k * t

/-- The circulant matrix `[[a, b], [b, a]]`. -/
def circ (a b : A) : Matrix (Fin 2) (Fin 2) A := !![a, b; b, a]

omit [Algebra ℂ A] in
theorem circ_mul_circ (a b c d : A) : circ a b * circ c d = circ (a * c + b * d) (a * d + b * c) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [circ, Matrix.mul_apply, Fin.sum_univ_two] <;> abel

theorem smul_circ (c : ℂ) (a b : A) : c • circ a b = circ (c • a) (c • b) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [circ]

omit [Algebra ℂ A] in
/-- **`[[a, b], [b, a]] [[b, a], [a, b]] = (ab + ba) I`** for `a² = b² = 0`: with
`4(D_Z D_{Z†} + D_{Z†} D_Z) = Δ`, `4𝐃𝐃† = diag(Δ, Δ)`. -/
theorem circ_mul_circ_swap_of_sq {a b : A} (ha : a * a = 0) (hb : b * b = 0) :
    circ a b * circ b a = circ (a * b + b * a) 0 := by
  rw [circ_mul_circ, ha, hb, add_zero]

variable {h k t : A}

namespace HilbertDiracSymbols

variable (s : HilbertDiracSymbols h k t)
include s

/-- `hZ² = 0`. -/
theorem hZ_sq : hZ h k * hZ h k = 0 := by
  have e : hZ h k * hZ h k = (1 / 4 : ℂ) • (h * h - k * k + I • (h * k + k * h)) := by
    simp only [hZ, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add,
      smul_smul]
    hd_scalars
  rw [e, s.h_h, s.k_k, s.h_k]; simp

/-- `hZd² = 0`. -/
private theorem hZd_sq : hZd h k * hZd h k = 0 := by
  have e : hZd h k * hZd h k = (1 / 4 : ℂ) • (h * h - k * k - I • (h * k + k * h)) := by
    simp only [hZd, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_sub,
      smul_smul]
    hd_scalars
  rw [e, s.h_h, s.k_k, s.h_k]; simp

/-- `hZ hZd + hZd hZ = −1`. -/
theorem hZ_hZd_add : hZ h k * hZd h k + hZd h k * hZ h k = -1 := by
  have e : hZ h k * hZd h k + hZd h k * hZ h k = (-1 / 2 : ℂ) • (h * h + k * k) := by
    simp only [hZ, hZd, add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc,
      mul_smul_comm, smul_add, smul_sub, smul_smul]
    hd_scalars
  rw [e, s.h_h, s.k_k]; module

/-- `hZ hZd − hZd hZ = i h k`. -/
theorem hZ_hZd_sub : hZ h k * hZd h k - hZd h k * hZ h k = I • (h * k) := by
  have e : hZ h k * hZd h k - hZd h k * hZ h k = (1 / 2 : ℂ) • (I • (h * k) - I • (k * h)) := by
    simp only [hZ, hZd, add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc,
      mul_smul_comm, smul_add, smul_sub, smul_smul]
    hd_scalars
  rw [e, s.h_k]; module

omit [Algebra ℂ A] in
/-- `h d = t`, `d = t h`. -/
theorem h_mul_d : h * (t * h) = t := by rw [s.t_h, ← mul_assoc, s.h_h, one_mul]

omit [Algebra ℂ A] in
/-- `d h = t`. -/
theorem d_mul_h : t * h * h = t := by rw [mul_assoc, s.h_h, mul_one]

omit [Algebra ℂ A] in
/-- `k d| = t`. -/
private theorem k_mul_e : k * (t * k) = t := by rw [s.t_k, ← mul_assoc, s.k_k, one_mul]

omit [Algebra ℂ A] in
/-- `d| k = t`. -/
private theorem e_mul_k : t * k * k = t := by rw [mul_assoc, s.k_k, mul_one]

/-- **(3.1), corrected**: `hZ ∂_Z + hZd ∂_{Z†} = −½ t`. -/
theorem hZ_mul_dZ_add :
    hZ h k * dZ (t * h) (t * k) + hZd h k * dZd (t * h) (t * k) = (-1 / 2 : ℂ) • t := by
  have e : hZ h k * dZ (t * h) (t * k) + hZd h k * dZd (t * h) (t * k) =
      (-1 / 4 : ℂ) • (h * (t * h) + k * (t * k)) := by
    simp only [hZ, hZd, dZ, dZd, add_mul, mul_add, sub_mul, mul_sub,
      smul_mul_assoc, mul_smul_comm, smul_add, smul_sub, smul_smul]
    hd_scalars
  rw [e, s.h_mul_d, s.k_mul_e]; module

/-- **(3.1)**: `hZ ∂_{Z†} + hZd ∂_Z = 0`. -/
theorem hZ_mul_dZd_add :
    hZ h k * dZd (t * h) (t * k) + hZd h k * dZ (t * h) (t * k) = 0 := by
  have e : hZ h k * dZd (t * h) (t * k) + hZd h k * dZ (t * h) (t * k) =
      (1 / 4 : ℂ) • (h * (t * h) - k * (t * k)) := by
    simp only [hZ, hZd, dZ, dZd, add_mul, mul_add, sub_mul, mul_sub,
      smul_mul_assoc, mul_smul_comm, smul_add, smul_sub, smul_smul]
    hd_scalars
  rw [e, s.h_mul_d, s.k_mul_e]; simp

/-- `∂_Z hZ + ∂_{Z†} hZd = −½ t`: the operators commute in (3.1). -/
private theorem dZ_mul_hZ_add :
    dZ (t * h) (t * k) * hZ h k + dZd (t * h) (t * k) * hZd h k = (-1 / 2 : ℂ) • t := by
  have e : dZ (t * h) (t * k) * hZ h k + dZd (t * h) (t * k) * hZd h k =
      (-1 / 4 : ℂ) • (t * h * h + t * k * k) := by
    simp only [hZ, hZd, dZ, dZd, add_mul, mul_add, sub_mul, mul_sub,
      smul_mul_assoc, mul_smul_comm, smul_add, smul_sub, smul_smul]
    hd_scalars
  rw [e, s.d_mul_h, s.e_mul_k]; module

/-- `∂_Z hZd + ∂_{Z†} hZ = 0`. -/
private theorem dZ_mul_hZd_add :
    dZ (t * h) (t * k) * hZd h k + dZd (t * h) (t * k) * hZ h k = 0 := by
  have e : dZ (t * h) (t * k) * hZd h k + dZd (t * h) (t * k) * hZ h k =
      (1 / 4 : ℂ) • (t * h * h - t * k * k) := by
    simp only [hZ, hZd, dZ, dZd, add_mul, mul_add, sub_mul, mul_sub,
      smul_mul_assoc, mul_smul_comm, smul_add, smul_sub, smul_smul]
    hd_scalars
  rw [e, s.d_mul_h, s.e_mul_k]; simp

/-- `∂_Z² = 0`. -/
private theorem dZ_sq : dZ (t * h) (t * k) * dZ (t * h) (t * k) = 0 := by
  have e : dZ (t * h) (t * k) * dZ (t * h) (t * k) = (1 / 16 : ℂ) •
      (t * h * (t * h) - t * k * (t * k) - I • (t * h * (t * k) + t * k * (t * h))) := by
    simp only [dZ, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_sub,
      smul_smul]
    hd_scalars
  have h1 : t * h * (t * h) = t * t := by rw [mul_assoc, s.h_mul_d]
  have h2 : t * k * (t * k) = t * t := by rw [mul_assoc, s.k_mul_e]
  have h3 : t * h * (t * k) + t * k * (t * h) = 0 := by
    rw [mul_assoc, mul_assoc, ← mul_assoc h, ← mul_assoc k, ← s.t_h, ← s.t_k, mul_assoc t h,
      mul_assoc t k, s.h_k, mul_neg, mul_neg, neg_add_cancel]
  rw [e, h1, h2, h3]; simp

/-- `∂_{Z†}² = 0`. -/
private theorem dZd_sq : dZd (t * h) (t * k) * dZd (t * h) (t * k) = 0 := by
  have e : dZd (t * h) (t * k) * dZd (t * h) (t * k) = (1 / 16 : ℂ) •
      (t * h * (t * h) - t * k * (t * k) + I • (t * h * (t * k) + t * k * (t * h))) := by
    simp only [dZd, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add,
      smul_smul]
    hd_scalars
  have h1 : t * h * (t * h) = t * t := by rw [mul_assoc, s.h_mul_d]
  have h2 : t * k * (t * k) = t * t := by rw [mul_assoc, s.k_mul_e]
  have h3 : t * h * (t * k) + t * k * (t * h) = 0 := by
    rw [mul_assoc, mul_assoc, ← mul_assoc h, ← mul_assoc k, ← s.t_h, ← s.t_k, mul_assoc t h,
      mul_assoc t k, s.h_k, mul_neg, mul_neg, neg_add_cancel]
  rw [e, h1, h2, h3]; simp

/-- `∂_Z ∂_{Z†} + ∂_{Z†} ∂_Z = −¼ t²`, the symbol of `¼Δ`. -/
theorem dZ_dZd_add :
    dZ (t * h) (t * k) * dZd (t * h) (t * k) + dZd (t * h) (t * k) * dZ (t * h) (t * k) =
      (-1 / 4 : ℂ) • (t * t) := by
  have e : dZ (t * h) (t * k) * dZd (t * h) (t * k) + dZd (t * h) (t * k) * dZ (t * h) (t * k) =
      (-1 / 8 : ℂ) • (t * h * (t * h) + t * k * (t * k)) := by
    simp only [dZ, dZd, add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc,
      mul_smul_comm, smul_add, smul_sub, smul_smul]
    hd_scalars
  have h1 : t * h * (t * h) = t * t := by rw [mul_assoc, s.h_mul_d]
  have h2 : t * k * (t * k) = t * t := by rw [mul_assoc, s.k_mul_e]
  rw [e, h1, h2]; module

/-! ### The circulant matrices -/

/-- **`𝐇𝐃 = ½ diag(−t, −t)`**, the matrix Hermitean Hilbert–Dirac operator (corrected sign). -/
theorem circ_hZ_mul_circ_dZ :
    circ (hZ h k) (hZd h k) * circ (dZ (t * h) (t * k)) (dZd (t * h) (t * k)) =
      circ ((-1 / 2 : ℂ) • t) 0 := by
  rw [circ_mul_circ, s.hZ_mul_dZ_add, s.hZ_mul_dZd_add]

/-- **`𝐃𝐇 = 𝐇𝐃`**. -/
theorem circ_dZ_mul_circ_hZ :
    circ (dZ (t * h) (t * k)) (dZd (t * h) (t * k)) * circ (hZ h k) (hZd h k) =
      circ ((-1 / 2 : ℂ) • t) 0 := by
  rw [circ_mul_circ, s.dZ_mul_hZ_add, s.dZ_mul_hZd_add]

/-- **`𝐇² = [[0, −1], [−1, 0]]`**. -/
theorem circ_hZ_sq : circ (hZ h k) (hZd h k) * circ (hZ h k) (hZd h k) = circ 0 (-1) := by
  rw [circ_mul_circ, s.hZ_sq, s.hZd_sq, s.hZ_hZd_add, add_zero]

/-- **`𝐃² = [[0, ∂_{Z†}∂_Z + ∂_Z∂_{Z†}], …]`**, `= [[0, −¼t²], …]`. -/
theorem circ_dZ_sq :
    circ (dZ (t * h) (t * k)) (dZd (t * h) (t * k)) *
        circ (dZ (t * h) (t * k)) (dZd (t * h) (t * k)) = circ 0 ((-1 / 4 : ℂ) • (t * t)) := by
  rw [circ_mul_circ, s.dZ_sq, s.dZd_sq, s.dZ_dZd_add, add_zero]

/-- **`(𝐇𝐃)² = 𝐇²𝐃² = ¼ diag(t², t²)`**, i.e. `−¼ diag(Δ, Δ)`. -/
theorem circ_hZ_dZ_sq :
    (circ (hZ h k) (hZd h k) * circ (dZ (t * h) (t * k)) (dZd (t * h) (t * k))) ^ 2 =
      circ (hZ h k) (hZd h k) ^ 2 * circ (dZ (t * h) (t * k)) (dZd (t * h) (t * k)) ^ 2 ∧
    circ (hZ h k) (hZd h k) ^ 2 * circ (dZ (t * h) (t * k)) (dZd (t * h) (t * k)) ^ 2 =
      circ ((1 / 4 : ℂ) • (t * t)) 0 := by
  have hc : circ (dZ (t * h) (t * k)) (dZd (t * h) (t * k)) * circ (hZ h k) (hZd h k) =
      circ (hZ h k) (hZd h k) * circ (dZ (t * h) (t * k)) (dZd (t * h) (t * k)) := by
    rw [s.circ_dZ_mul_circ_hZ, s.circ_hZ_mul_circ_dZ]
  refine ⟨?_, ?_⟩
  · simp only [sq, mul_assoc]
    rw [← mul_assoc (circ (dZ _ _) _) (circ (hZ h k) _), hc, mul_assoc]
  · rw [sq, sq, s.circ_hZ_sq, s.circ_dZ_sq, circ_mul_circ]
    congr 1
    · simp only [zero_mul, zero_add, neg_one_mul, ← neg_smul]; norm_num
    · simp

/-- **`𝐇𝐇† = 𝐇†𝐇 = −𝐈`** with `𝐇† = [[hZd, hZ], [hZ, hZd]]`. -/
theorem circ_hZ_mul_circ_hZd :
    circ (hZ h k) (hZd h k) * circ (hZd h k) (hZ h k) = circ (-1) 0 ∧
      circ (hZd h k) (hZ h k) * circ (hZ h k) (hZd h k) = circ (-1) 0 := by
  refine ⟨?_, ?_⟩
  · rw [circ_mul_circ, s.hZ_sq, s.hZd_sq, add_zero, s.hZ_hZd_add]
  · rw [circ_mul_circ, s.hZ_sq, s.hZd_sq, add_zero, add_comm, s.hZ_hZd_add]

end HilbertDiracSymbols

end Algebra

/-! ## Circulant operators on a complex inner product space -/

section Operators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {U V : E →L[ℂ] E}

open scoped InnerProductSpace

/-- **The circulant operator** `[[A, B], [B, A]]` on first rows: `(g₁, g₂) ↦ (A g₁ + B g₂,
B g₁ + A g₂)`. -/
def circOp (A B : E →L[ℂ] E) : E × E →L[ℂ] E × E := (A.coprod B).prod (B.coprod A)

@[simp] theorem circOp_apply (A B : E →L[ℂ] E) (g : E × E) :
    circOp A B g = (A g.1 + B g.2, B g.1 + A g.2) := rfl

/-- **The matrix Hermitean Hilbert transform** `𝐇 = [[H_Z, H_{Z†}], [H_{Z†}, H_Z]]`. -/
def matHilbert (U V : E →L[ℂ] E) : E × E →L[ℂ] E × E := circOp (hZOp U V) (hZdOp U V)

/-- **`𝐇† = [[H_{Z†}, H_Z], [H_Z, H_{Z†}]]`**. -/
def matHilbertDagger (U V : E →L[ℂ] E) : E × E →L[ℂ] E × E := circOp (hZdOp U V) (hZOp U V)

/-- **The circulant `ℂ^{2×2}`-valued inner product** on first rows:
`⟨F, G⟩ = (⟨f₁, g₁⟩ + ⟨f₂, g₂⟩, ⟨f₁, g₂⟩ + ⟨f₂, g₁⟩)`, the first row of `F† G`. -/
def circInner (F G : E × E) : ℂ × ℂ := (⟪F.1, G.1⟫_ℂ + ⟪F.2, G.2⟫_ℂ, ⟪F.1, G.2⟫_ℂ + ⟪F.2, G.1⟫_ℂ)

/-- On `G₀ = diag(g, g)` (first row `(g, 0)`) it is `diag(⟨f, g⟩, ⟨f, g⟩)`. -/
theorem circInner_diag (f g : E) : circInner (f, 0) (g, 0) = (⟪f, g⟫_ℂ, 0) := by
  simp [circInner]

/-- `𝐇[G₀] = [[H_Z g, H_{Z†} g], [H_{Z†} g, H_Z g]]`. -/
theorem matHilbert_diag (g : E) : matHilbert U V (g, 0) = (hZOp U V g, hZdOp U V g) := by
  simp [matHilbert]

namespace AnticommInvolutions

variable (h : AnticommInvolutions U V)
include h

/-- `H_{Z†}* = −H_Z` for the Hermitian inner product. -/
theorem inner_hZdOp (f g : E) : ⟪hZdOp U V f, g⟫_ℂ = ⟪f, -hZOp U V g⟫_ℂ := by
  simp only [hZOp_apply, hZdOp_apply, inner_smul_left, inner_smul_right, inner_add_right,
    inner_sub_left, inner_neg_right, h.inner_U, h.inner_V, Complex.conj_I, map_div₀, map_one,
    map_ofNat, map_neg]
  ring

/-- **`𝐇𝐇† = 𝐇†𝐇 = −1`**. -/
theorem matHilbert_matHilbertDagger (G : E × E) :
    matHilbert U V (matHilbertDagger U V G) = -G ∧ matHilbertDagger U V (matHilbert U V G) = -G := by
  have a := h.hZOp_hZOp; have b := h.hZdOp_hZdOp; have c := h.hZOp_hZdOp_add
  simp only [matHilbert, matHilbertDagger, circOp_apply, map_add, a, b, Prod.ext_iff, Prod.fst_neg,
    Prod.snd_neg]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [← c G.1]; abel
  · rw [← c G.2]; abel
  · rw [← c G.1]; abel
  · rw [← c G.2]; abel

/-- **`⟨𝐇F, G⟩ = ⟨F, −𝐇†G⟩`**, from `H_Z* = −H_{Z†}`, `H_{Z†}* = −H_Z`. -/
theorem circInner_matHilbert_left (F G : E × E) :
    circInner (matHilbert U V F) G = circInner F (-matHilbertDagger U V G) := by
  refine Prod.ext ?_ ?_ <;>
  simp only [circInner, matHilbert, matHilbertDagger, circOp_apply, inner_add_left,
    h.inner_hZOp, h.inner_hZdOp, Prod.fst_neg, Prod.snd_neg, inner_neg_right,
    inner_add_right, neg_add] <;> ring

omit h in
/-- An isotropic self-adjoint operator vanishes. -/
private theorem eq_zero_of_inner_self_adjoint_of_sq {T : E →L[ℂ] E} (hT : ∀ f g, ⟪T f, g⟫_ℂ = ⟪f, T g⟫_ℂ)
    (hT2 : ∀ f, T (T f) = 0) (f : E) : T f = 0 := by
  rw [← inner_self_eq_zero (𝕜 := ℂ), hT, hT2, inner_zero_right]

/-- **`H_Z` is not self-adjoint** on a nonzero space: `H_Z* = H_Z` with `H_Z² = 0` forces
`H_Z = 0`, against `H_Z H_{Z†} + H_{Z†} H_Z = −1`. -/
theorem not_forall_inner_hZOp_eq [Nontrivial E] :
    ¬ ∀ f g, ⟪hZOp U V f, g⟫_ℂ = ⟪f, hZOp U V g⟫_ℂ := by
  intro hs
  obtain ⟨f, hf⟩ := exists_ne (0 : E)
  have h0 := eq_zero_of_inner_self_adjoint_of_sq hs h.hZOp_hZOp
  apply hf
  have := h.hZOp_hZdOp_add f
  rw [h0, h0, map_zero, add_zero] at this
  exact neg_eq_zero.1 this.symm

/-- **`H_{Z†}` is not self-adjoint** on a nonzero space. -/
theorem not_forall_inner_hZdOp_eq [Nontrivial E] :
    ¬ ∀ f g, ⟪hZdOp U V f, g⟫_ℂ = ⟪f, hZdOp U V g⟫_ℂ := by
  intro hs
  obtain ⟨f, hf⟩ := exists_ne (0 : E)
  have h0 := eq_zero_of_inner_self_adjoint_of_sq hs h.hZdOp_hZdOp
  apply hf
  have := h.hZOp_hZdOp_add f
  rw [h0, h0, map_zero, zero_add] at this
  exact neg_eq_zero.1 this.symm

/-- **`𝐇` is not self-adjoint** for the circulant inner product on a nonzero space: on first rows
`(f, 0)`, `(g, 0)` the first entry of `⟨𝐇F, G⟩ = ⟨F, 𝐇G⟩` is `⟨H_Z f, g⟩ = ⟨f, H_Z g⟩`. -/
theorem not_forall_circInner_matHilbert_eq [Nontrivial E] :
    ¬ ∀ F G, circInner (matHilbert U V F) G = circInner F (matHilbert U V G) := by
  intro hs
  refine h.not_forall_inner_hZOp_eq fun f g => ?_
  have := congrArg Prod.fst (hs (f, 0) (g, 0))
  simpa [circInner, matHilbert] using this

end AnticommInvolutions

end Operators

end ClassicalAnalysis
