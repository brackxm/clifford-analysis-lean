/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Algebra.CliffordCartanDieudonne
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Eigenspace.Zero
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.CharP.Invertible

/-!
# The Cartan–Dieudonné theorem

**Every isometry of a nondegenerate real quadratic space of dimension `n` is a product of at most
`n` reflections in non-null vectors** [DSS92, I.1.10.1, p. 70].  This file proves:

* `quadReflection_sub_apply`: if `Q y = Q x` and `Q(y − x) ≠ 0` then `s_{y − x}(y) = x`;
* `det_eq_one_and_even_finrank_of_exceptional`: **the exceptional case**: if `f` fixes the
  orthogonal complement of a nondegenerate subspace `W`, and no non-null `x ∈ W` has `f x = x` or
  `Q(f x − x) ≠ 0`, then `(f − 1)² = 0`, so `det f = 1`, and `dim W` is even (the fixed vectors in
  `W` are exactly `(f − 1) M`, a totally isotropic subspace of half the dimension);
* `exists_quadReflectionProd_eq_of_finrank`: the induction on `dim W`: an isometry fixing `W^⊥` is
  a product of at most `dim W` reflections;
* `exists_quadReflectionProd_eq_of_nondegenerate`: **the Cartan–Dieudonné theorem**;
* `exists_twistedActionHom_eq_of_nondegenerate`: hence every isometry is `ρ(v₁ ⋯ v_k)` for a
  product of at most `n` non-null vectors in the Lipschitz group.

Source pin: [DSS92, I.1.10.1, p. 70].

## Deviations from the source

* The source invokes the theorem without proof and without a bound ("a finite number of
  reflections"); the proof here is the classical one: reduce by one reflection when some
  non-null `x` has `f x = x` or `Q(f x − x) ≠ 0`, and otherwise show `det f = 1` and `dim W`
  even, so that after one reflection the parity of the count saves one step.  It is carried out
  inside the fixed space `M`: the induction runs over nondegenerate subspaces `W` with `f` the
  identity on `W^⊥`, so no restriction of forms to subspaces is needed.
* Stated over `ℝ` (the exceptional case uses three distinct scalars).

See the reference key in `references.md`.
-/

@[expose] public section

open QuadraticMap Module LinearMap.BilinForm

namespace CliffordAnalysis

open ClassicalAnalysis

variable {M : Type*} [AddCommGroup M] [Module ℝ M] {Q : QuadraticForm ℝ M}

/-- **Witt's step with one reflection**: if `Q y = Q x` and `Q(y − x) ≠ 0` then
`s_{y − x}(y) = x`. -/
theorem quadReflection_sub_apply {x y : M} (hxy : Q y = Q x) (hs : Q (y - x) ≠ 0) :
    quadReflection Q (y - x) y = x := by
  have hpol_sub : Q (y - x) = 2 * Q x - polar Q x y := by
    have := quadraticForm_add_smul (Q := Q) x y (-1)
    rw [neg_one_smul, ← sub_eq_add_neg] at this
    rw [this, polar_comm, hxy]
    ring
  have h2y : polar Q y y = 2 * Q x := by rw [polar_self, nsmul_eq_mul, Nat.cast_ofNat, hxy]
  have : polar Q (y - x) y = Q (y - x) := by
    rw [polar_sub_left, h2y, hpol_sub]
  rw [quadReflection_apply, this, inv_mul_cancel₀ hs, one_smul]
  abel

theorem polarBilin_isRefl (Q : QuadraticForm ℝ M) : (polarBilin Q).IsRefl := fun x y h => by
  rw [polarBilin_apply_apply] at h ⊢
  rwa [polar_comm]

theorem mem_polarOrthogonal_iff {W : Submodule ℝ M} {z : M} :
    z ∈ orthogonal (polarBilin Q) W ↔ ∀ w ∈ W, polar Q w z = 0 := by
  exact Iff.rfl

theorem eq_zero_of_forall_polar (hQ : (polarBilin Q).Nondegenerate) {z : M}
    (h : ∀ y, polar Q z y = 0) : z = 0 :=
  hQ.1 z fun y => by rw [polarBilin_apply_apply]; exact h y

/-- A nonzero nondegenerate subspace contains a non-null vector. -/
theorem exists_mem_ne_zero_of_disjoint {W : Submodule ℝ M}
    (hW : Disjoint W (orthogonal (polarBilin Q) W)) (h : W ≠ ⊥) :
    ∃ z ∈ W, Q z ≠ 0 := by
  by_contra hcon
  push Not at hcon
  apply h
  rw [eq_bot_iff]
  intro w hw
  refine (Submodule.disjoint_def.1 hW) w hw (mem_polarOrthogonal_iff.2 fun w' hw' => ?_)
  rw [polar, hcon _ (W.add_mem hw' hw), hcon _ hw', hcon _ hw]
  ring

variable [FiniteDimensional ℝ M]

/-- **The exceptional case of Cartan–Dieudonné**: if `f` preserves `Q`, fixes `W^⊥` pointwise
(`W` nondegenerate), and no non-null `x ∈ W` has `f x = x` or `Q(f x − x) ≠ 0`, then
`det f = 1` and `dim W` is even. -/
theorem det_eq_one_and_even_finrank_of_exceptional (hQ : (polarBilin Q).Nondegenerate)
    {W : Submodule ℝ M} (hW : Disjoint W (orthogonal (polarBilin Q) W))
    {f : M →ₗ[ℝ] M} (hf : ∀ v, Q (f v) = Q v)
    (hfix : ∀ a ∈ orthogonal (polarBilin Q) W, f a = a)
    (hexc : ∀ x ∈ W, Q x ≠ 0 → f x ≠ x ∧ Q (f x - x) = 0) :
    LinearMap.det f = 1 ∧ Even (finrank ℝ W) := by
  set Wp := orthogonal (polarBilin Q) W with hWp
  have hrefl := polarBilin_isRefl Q
  have hWWp : orthogonal (polarBilin Q) Wp = W :=
    LinearMap.BilinForm.orthogonal_orthogonal hQ hrefl W
  have htop : W ⊔ Wp = ⊤ :=
    ((LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint hrefl).2 hW).sup_eq_top
  have hdec : ∀ y : M, ∃ w ∈ W, ∃ a ∈ Wp, w + a = y := fun y =>
    Submodule.mem_sup.1 (htop ▸ Submodule.mem_top)
  have hpolf := polar_map_of_isometry hf
  -- `f` preserves `W`
  have hfW : ∀ w ∈ W, f w ∈ W := fun w hw => by
    rw [← hWWp, mem_polarOrthogonal_iff]
    intro a ha
    rw [← hfix a ha, hpolf, polar_comm]
    exact mem_polarOrthogonal_iff.1 ha w hw
  have hpWWp : ∀ w ∈ W, ∀ a ∈ Wp, polar Q w a = 0 := fun w hw a ha =>
    mem_polarOrthogonal_iff.1 ha w hw
  -- `f` is surjective
  have hsurj : Function.Surjective f := LinearMap.injective_iff_surjective.1 <|
    LinearMap.ker_eq_bot.1 <| LinearMap.ker_eq_bot'.2 fun z hz =>
      eq_zero_of_forall_polar hQ fun y => by rw [← hpolf, hz, polar_zero_left]
  -- (E1) `Q(f y − y) = 0` on `W`
  have hE1 : ∀ y ∈ W, Q (f y - y) = 0 := by
    intro y hy
    by_cases hQy : Q y ≠ 0
    · exact (hexc y hy hQy).2
    push Not at hQy
    by_cases hWb : W = ⊥
    · rw [hWb, Submodule.mem_bot] at hy
      rw [hy, map_zero, sub_zero, QuadraticMap.map_zero]
    obtain ⟨z, hz, hQz⟩ := exists_mem_ne_zero_of_disjoint hW hWb
    have hNz : Q (f z - z) = 0 := (hexc z hz hQz).2
    have key : ∀ t : ℝ, t ≠ 0 → polar Q z y + t * Q z ≠ 0 →
        Q (f y - y) + t * polar Q (f z - z) (f y - y) = 0 := by
      intro t ht hc
      have hmem : y + t • z ∈ W := W.add_mem hy (W.smul_mem t hz)
      have hQ' : Q (y + t • z) ≠ 0 := by
        rw [quadraticForm_add_smul, hQy]
        convert mul_ne_zero ht hc using 1
        ring
      have h1 := (hexc _ hmem hQ').2
      have : f (y + t • z) - (y + t • z) = (f y - y) + t • (f z - z) := by
        rw [map_add, map_smul, smul_sub]
        abel
      rw [this, quadraticForm_add_smul, hNz] at h1
      linear_combination h1
    set c := polar Q z y
    by_cases hc1 : c + 1 * Q z = 0
    · have hc2 : c + 2 * Q z ≠ 0 := fun h => hQz (by linear_combination h - hc1)
      have hc3 : c + 3 * Q z ≠ 0 := fun h => hQz (by linear_combination (h - hc1) / 2)
      have e2 := key 2 (by norm_num) hc2
      have e3 := key 3 (by norm_num) hc3
      linear_combination 3 * e2 - 2 * e3
    · by_cases hc2 : c + 2 * Q z = 0
      · have hc3 : c + 3 * Q z ≠ 0 := fun h => hQz (by linear_combination h - hc2)
        have e1 := key 1 (by norm_num) hc1
        have e3 := key 3 (by norm_num) hc3
        linear_combination (3 * e1 - e3) / 2
      · have e1 := key 1 (by norm_num) hc1
        have e2 := key 2 (by norm_num) hc2
        linear_combination 2 * e1 - e2
  -- (E2) `Q(f y − y) = 0` on `M`, and `(f − 1) M` is totally isotropic
  have hNdec : ∀ y : M, ∃ w ∈ W, f y - y = f w - w := fun y => by
    obtain ⟨w, hw, a, ha, rfl⟩ := hdec y
    exact ⟨w, hw, by rw [map_add, hfix a ha]; abel⟩
  have hE2 : ∀ y, Q (f y - y) = 0 := fun y => by
    obtain ⟨w, hw, hy⟩ := hNdec y
    exact hy ▸ hE1 w hw
  have hiso : ∀ y y', polar Q (f y - y) (f y' - y') = 0 := fun y y' => by
    have : (f y - y) + (f y' - y') = f (y + y') - (y + y') := by rw [map_add]; abel
    rw [polar, this, hE2, hE2, hE2]
    ring
  -- (E3) `f z = z` iff `z ⊥ (f − 1) M`
  have hE3 : ∀ z, (∀ y, polar Q (f y - y) z = 0) → f z = z := by
    intro z hz
    have : ∀ y, polar Q (f z - z) (f y) = 0 := fun y => by
      have h1 := hz y
      rw [polar_sub_left] at h1
      rw [polar_sub_left, hpolf, polar_comm _ z (f y), polar_comm _ z y]
      linear_combination -h1
    rw [← sub_eq_zero]
    refine eq_zero_of_forall_polar hQ fun y' => ?_
    obtain ⟨y, rfl⟩ := hsurj y'
    exact this y
  -- (E4) `(f − 1)² = 0`
  set N : M →ₗ[ℝ] M := f - LinearMap.id with hN
  have hNapp : ∀ y, N y = f y - y := fun y => rfl
  have hN2 : N * N = 0 := by
    refine LinearMap.ext fun y => ?_
    rw [Module.End.mul_apply, LinearMap.zero_apply, hNapp (N y), hNapp y, sub_eq_zero]
    exact hE3 _ fun y' => hiso y' y
  constructor
  · -- `det f = det (1 + N) = 1`
    have hnil : IsNilpotent (-N) := ⟨2, by rw [pow_two, neg_mul_neg, hN2]⟩
    have hcp := LinearMap.eval_charpoly (-N) 1
    rw [hnil.charpoly_eq_X_pow_finrank, Polynomial.eval_pow, Polynomial.eval_X, one_pow,
      map_one, sub_neg_eq_add] at hcp
    have hf1 : (1 : Module.End ℝ M) + N = f := LinearMap.ext fun v => by
      rw [LinearMap.add_apply, Module.End.one_apply, hNapp]
      abel
    rw [← hf1, ← hcp]
  · -- `dim W` is even
    set T := LinearMap.range N
    have hTker : T ≤ LinearMap.ker N := by
      rintro _ ⟨y, rfl⟩
      rw [LinearMap.mem_ker, ← Module.End.mul_apply, hN2, LinearMap.zero_apply]
    have hTW : T ≤ W := by
      rintro _ ⟨y, rfl⟩
      obtain ⟨w, hw, hy⟩ := hNdec y
      rw [hNapp, hy]
      exact W.sub_mem (hfW w hw) hw
    have hnull : ∀ z ∈ W, f z = z → Q z = 0 := fun z hz hfz =>
      not_not.1 fun h => (hexc z hz h).1 hfz
    have hfixW : ∀ w ∈ W, ∀ a ∈ Wp, f (w + a) = w + a → f w = w := fun w _ a ha h => by
      rw [map_add, hfix a ha] at h
      exact add_right_cancel h
    have hkerW : ∀ z ∈ W, f z = z → z ∈ T := by
      intro z hz hfz
      have hTT : orthogonal (polarBilin Q) (orthogonal (polarBilin Q) T) = T :=
        LinearMap.BilinForm.orthogonal_orthogonal hQ hrefl T
      rw [← hTT, mem_polarOrthogonal_iff]
      intro k hk
      have hk' : f k = k := hE3 k fun y => by
        rw [mem_polarOrthogonal_iff] at hk
        exact hk _ ⟨y, rfl⟩
      obtain ⟨w, hw, a, ha, rfl⟩ := hdec k
      have hfw := hfixW w hw a ha hk'
      have hzw : polar Q w z = 0 := by
        rw [polar, hnull _ (W.add_mem hw hz) (by rw [map_add, hfw, hfz]), hnull w hw hfw,
          hnull z hz hfz]
        ring
      rw [polar_add_left, hzw, polar_comm, hpWWp z hz a ha, add_zero]
    have hker : LinearMap.ker N = T ⊔ Wp := by
      apply le_antisymm
      · intro k hk
        rw [LinearMap.mem_ker, hNapp, sub_eq_zero] at hk
        obtain ⟨w, hw, a, ha, rfl⟩ := hdec k
        exact Submodule.add_mem_sup (hkerW w hw (hfixW w hw a ha hk)) ha
      · refine sup_le hTker fun a ha => ?_
        rw [LinearMap.mem_ker, hNapp, hfix a ha, sub_self]
    have hTWp : T ⊓ Wp = ⊥ := by
      rw [eq_bot_iff]
      exact fun x hx => (Submodule.disjoint_def.1 hW) x (hTW hx.1) hx.2
    have h1 : finrank ℝ T + finrank ℝ (LinearMap.ker N) = finrank ℝ M :=
      LinearMap.finrank_range_add_finrank_ker N
    have h2 := Submodule.finrank_sup_add_finrank_inf_eq T Wp
    rw [← hker, hTWp, finrank_bot, add_zero] at h2
    have h3 : finrank ℝ Wp = finrank ℝ M - finrank ℝ W := finrank_orthogonal hQ W
    have h4 := Submodule.finrank_le W
    exact ⟨finrank ℝ T, by omega⟩

/-- **Cartan–Dieudonné, the induction**: an isometry fixing `W^⊥` pointwise (`W` nondegenerate)
is a product of at most `dim W` reflections in non-null vectors. -/
theorem exists_quadReflectionProd_eq_of_finrank (hQ : (polarBilin Q).Nondegenerate) :
    ∀ m : ℕ, ∀ W : Submodule ℝ M, finrank ℝ W = m →
      Disjoint W (orthogonal (polarBilin Q) W) → ∀ f : M →ₗ[ℝ] M, (∀ v, Q (f v) = Q v) →
        (∀ a ∈ orthogonal (polarBilin Q) W, f a = a) →
          ∃ l : List M, (∀ v ∈ l, Q v ≠ 0) ∧ l.length ≤ m ∧ f = quadReflectionProd Q l := by
  have hrefl := polarBilin_isRefl Q
  intro m
  induction m with
  | zero =>
    intro W hWm _ f _ hfix
    have hW0 : W = ⊥ := Submodule.finrank_eq_zero.1 hWm
    refine ⟨[], by simp, by simp, LinearMap.ext fun a => ?_⟩
    rw [quadReflectionProd_nil, Module.End.one_apply]
    refine hfix a (mem_polarOrthogonal_iff.2 fun w hw => ?_)
    rw [hW0, Submodule.mem_bot] at hw
    rw [hw, polar_zero_left]
  | succ m ih =>
    intro W hWm hW f hf hfix
    set Wp := orthogonal (polarBilin Q) W with hWp
    have hWWp : orthogonal (polarBilin Q) Wp = W :=
      LinearMap.BilinForm.orthogonal_orthogonal hQ hrefl W
    have hpolf := polar_map_of_isometry hf
    have hpWWp : ∀ w ∈ W, ∀ a ∈ Wp, polar Q w a = 0 := fun w hw a ha =>
      mem_polarOrthogonal_iff.1 ha w hw
    have hfW : ∀ (g : M →ₗ[ℝ] M), (∀ v, Q (g v) = Q v) → (∀ a ∈ Wp, g a = a) →
        ∀ w ∈ W, g w ∈ W := fun g hg hgfix w hw => by
      rw [← hWWp, mem_polarOrthogonal_iff]
      intro a ha
      rw [← hgfix a ha, polar_map_of_isometry hg, polar_comm]
      exact hpWWp w hw a ha
    -- reduction when `g` fixes a non-null `x ∈ W`
    have hfixed : ∀ (g : M →ₗ[ℝ] M), (∀ v, Q (g v) = Q v) → (∀ a ∈ Wp, g a = a) →
        ∀ x ∈ W, Q x ≠ 0 → g x = x →
          ∃ l : List M, (∀ v ∈ l, Q v ≠ 0) ∧ l.length ≤ m ∧ g = quadReflectionProd Q l := by
      intro g hg hgfix x hx hQx hgx
      set S := Wp ⊔ Submodule.span ℝ {x}
      set W' := orthogonal (polarBilin Q) S
      have hW'S : orthogonal (polarBilin Q) W' = S :=
        LinearMap.BilinForm.orthogonal_orthogonal hQ hrefl S
      have hxWp : x ∉ Wp := fun h => hQx (by
        rw [(Submodule.disjoint_def.1 hW) x hx h, QuadraticMap.map_zero])
      have hdimS : finrank ℝ S = finrank ℝ Wp + 1 := by
        have h := Submodule.finrank_sup_add_finrank_inf_eq Wp (Submodule.span ℝ {x})
        have hx0 : x ≠ 0 := fun h => hQx (by rw [h, QuadraticMap.map_zero])
        rwa [disjoint_iff.1 ((Submodule.disjoint_span_singleton' hx0).2 hxWp), finrank_bot,
          add_zero, finrank_span_singleton hx0] at h
      have h3 := LinearMap.BilinForm.finrank_orthogonal hQ W
      have h4 := LinearMap.BilinForm.finrank_orthogonal hQ S
      have h5 := Submodule.finrank_le W
      have hW'm : finrank ℝ W' = m := by
        rw [← hWp] at h3
        change finrank ℝ (orthogonal (polarBilin Q) S) = m
        rw [h4, hdimS, h3]
        omega
      have hW'W : W' ≤ W := by
        rw [← hWWp]
        exact LinearMap.BilinForm.orthogonal_le le_sup_left
      have hW'disj : Disjoint W' (orthogonal (polarBilin Q) W') := by
        rw [hW'S, Submodule.disjoint_def]
        intro v hv hvS
        obtain ⟨a, ha, xs, hxs, rfl⟩ := Submodule.mem_sup.1 hvS
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hxs
        have hpx := mem_polarOrthogonal_iff.1 hv x
          (Submodule.mem_sup_right (Submodule.mem_span_singleton_self x))
        rw [polar_add_right, hpWWp x hx a ha, polar_smul_right, polar_self,
          zero_add, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat] at hpx
        have hc : c = 0 := (mul_eq_zero.1 hpx).resolve_right fun h => hQx (by linarith)
        rw [hc, zero_smul, add_zero] at hv ⊢
        exact (Submodule.disjoint_def.1 hW) a (hW'W hv) ha
      have hgfix' : ∀ a ∈ orthogonal (polarBilin Q) W', g a = a := by
        rw [hW'S]
        intro v hv
        obtain ⟨a, ha, xs, hxs, rfl⟩ := Submodule.mem_sup.1 hv
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hxs
        rw [map_add, map_smul, hgfix a ha, hgx]
      exact ih W' hW'm hW'disj g hg hgfix'
    -- reduction for any `g` with a good non-null vector in `W`
    have hgood : ∀ (g : M →ₗ[ℝ] M), (∀ v, Q (g v) = Q v) → (∀ a ∈ Wp, g a = a) →
        (∃ x ∈ W, Q x ≠ 0 ∧ (g x = x ∨ Q (g x - x) ≠ 0)) →
          ∃ l : List M, (∀ v ∈ l, Q v ≠ 0) ∧ l.length ≤ m + 1 ∧
            g = quadReflectionProd Q l := by
      rintro g hg hgfix ⟨x, hx, hQx, hgx | hgx⟩
      · obtain ⟨l, hl, hlen, rfl⟩ := hfixed g hg hgfix x hx hQx hgx
        exact ⟨l, hl, by omega, rfl⟩
      · set s := quadReflection Q (g x - x)
        have hss : s * s = 1 :=
          LinearMap.ext fun w => quadReflection_quadReflection hgx w
        have hsg : ∀ v, Q ((s * g) v) = Q v := fun v => by
          rw [Module.End.mul_apply, quadReflection_isometry hgx, hg]
        have hsgfix : ∀ a ∈ Wp, (s * g) a = a := fun a ha => by
          rw [Module.End.mul_apply, hgfix a ha]
          refine quadReflection_of_polar_eq_zero ?_
          rw [polar_sub_left, hpWWp _ (hfW g hg hgfix x hx) a ha, hpWWp x hx a ha, sub_zero]
        have hsgx : (s * g) x = x := by
          rw [Module.End.mul_apply]
          exact quadReflection_sub_apply (hg x) hgx
        obtain ⟨l, hl, hlen, hl'⟩ := hfixed (s * g) hsg hsgfix x hx hQx hsgx
        refine ⟨(g x - x) :: l, List.forall_mem_cons.2 ⟨hgx, hl⟩,
          by simp only [List.length_cons]; omega, ?_⟩
        rw [quadReflectionProd_cons, ← hl', ← mul_assoc, hss, one_mul]
    by_cases hexc : ∀ x ∈ W, Q x ≠ 0 → f x ≠ x ∧ Q (f x - x) = 0
    · -- the exceptional case
      obtain ⟨hdet, heven⟩ := det_eq_one_and_even_finrank_of_exceptional hQ hW hf hfix hexc
      have hWb : W ≠ ⊥ := fun h => by
        rw [h, finrank_bot] at hWm
        omega
      obtain ⟨x, hx, hQx⟩ := exists_mem_ne_zero_of_disjoint hW hWb
      set s := quadReflection Q x
      have hss : s * s = 1 := LinearMap.ext fun w => quadReflection_quadReflection hQx w
      have hsf : ∀ v, Q ((s * f) v) = Q v := fun v => by
        rw [Module.End.mul_apply, quadReflection_isometry hQx, hf]
      have hsffix : ∀ a ∈ Wp, (s * f) a = a := fun a ha => by
        rw [Module.End.mul_apply, hfix a ha]
        exact quadReflection_of_polar_eq_zero (hpWWp x hx a ha)
      have hdetsf : LinearMap.det (s * f) = -1 := by
        rw [map_mul, det_quadReflection hQx, hdet, mul_one]
      have hnotexc : ∃ x ∈ W, Q x ≠ 0 ∧ ((s * f) x = x ∨ Q ((s * f) x - x) ≠ 0) := by
        by_contra hcon
        push Not at hcon
        have := (det_eq_one_and_even_finrank_of_exceptional hQ hW hsf hsffix hcon).1
        rw [hdetsf] at this
        norm_num at this
      obtain ⟨l, hl, hlen, hl'⟩ := hgood (s * f) hsf hsffix hnotexc
      have hodd : Odd l.length := (Nat.even_or_odd _).resolve_left fun h => by
        have := det_quadReflectionProd hl
        rw [← hl', hdetsf, h.neg_one_pow] at this
        norm_num at this
      rw [hWm] at heven
      have hlen' : l.length ≤ m := by
        obtain ⟨a, ha⟩ := hodd
        obtain ⟨b, hb⟩ := heven
        omega
      refine ⟨x :: l, List.forall_mem_cons.2 ⟨hQx, hl⟩, by simp only [List.length_cons]; omega,
        ?_⟩
      rw [quadReflectionProd_cons, ← hl', ← mul_assoc, hss, one_mul]
    · push Not at hexc
      obtain ⟨x, hx, hQx, hx'⟩ := hexc
      exact hgood f hf hfix ⟨x, hx, hQx, (em _).imp_right hx'⟩

/-- **The Cartan–Dieudonné theorem** [DSS92, I.1.10.1, p. 70]: every isometry of a nondegenerate
real quadratic space of dimension `n` is a product of at most `n` reflections in non-null
vectors. -/
theorem exists_quadReflectionProd_eq_of_nondegenerate (hQ : (polarBilin Q).Nondegenerate)
    {f : M →ₗ[ℝ] M} (hf : ∀ v, Q (f v) = Q v) :
    ∃ l : List M, (∀ v ∈ l, Q v ≠ 0) ∧ l.length ≤ finrank ℝ M ∧
      f = quadReflectionProd Q l := by
  have hbot : orthogonal (polarBilin Q) ⊤ = ⊥ :=
    LinearMap.BilinForm.orthogonal_top_eq_bot hQ
  refine exists_quadReflectionProd_eq_of_finrank hQ _ ⊤ (finrank_top ℝ M) ?_ f hf ?_
  · rw [hbot]
    exact disjoint_bot_right
  · intro a ha
    rw [hbot, Submodule.mem_bot] at ha
    rw [ha, map_zero]

/-- **Every isometry is the twisted action of a product of at most `n` non-null vectors**
[DSS92, I.1.10.1, pp. 70–71]. -/
theorem exists_twistedActionHom_eq_of_nondegenerate (hQ : (polarBilin Q).Nondegenerate)
    {f : M →ₗ[ℝ] M} (hf : ∀ v, Q (f v) = Q v) :
    ∃ l : List M, (∀ v ∈ l, Q v ≠ 0) ∧ l.length ≤ finrank ℝ M ∧
      ∃ x : lipschitzGroup Q, twistedActionHom x = f ∧
        ((x : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) = (l.map (CliffordAlgebra.ι Q)).prod := by
  obtain ⟨l, hl, hlen, rfl⟩ := exists_quadReflectionProd_eq_of_nondegenerate hQ hf
  exact ⟨l, hl, hlen, exists_twistedActionHom_eq_quadReflectionProd hl⟩

end CliffordAnalysis
