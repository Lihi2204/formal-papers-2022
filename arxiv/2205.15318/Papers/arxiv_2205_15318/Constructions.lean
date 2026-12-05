module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Anbarloei, "Extensions of $n$-ary prime
   hyperideals via an $n$-ary multiplicative subset in a Krasner $(m,n)$-hyperring",
   arXiv:2205.15318, https://arxiv.org/abs/2205.15318. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Hyperstructure.Nary.Hyperideal
public import PaperLib.Algebra.Hyperstructure.Nary.Model

/-!
# Quotient, Normal Quotient, and Localization Krasner $(m,n)$-Hyperrings

This module formalizes the three hyperring-theoretic constructions used in `arXiv:2205.15318`
to study extensions and contractions of $n$-ary $S$-prime and $S$-primary hyperideals in a
unital commutative Krasner $(m,n)$-hyperring `R`:

1. **Quotient Krasner $(m,n)$-hyperring $R/J$ (`QuotientMN`)**: coset equivalence relation
   `cosetRel J x y`, congruence under $m$-ary hyperaddition and $n$-ary multiplication, the
   induced `UnitalCommKrasnerMNHyperring (QuotientMN J) m n` structure, canonical surjective
   homomorphism `QuotientMN.mkHom J`, and image hyperideal `QuotientMN.mapIdeal J I` for `J ≤ I`.
2. **Normal hyperideal quotient $[R : I^*]$ (`IsNormalHyperideal`, `NormalQuotientMN`)**:
   normality predicate `(x +₂ (-x)) +₂ I ⊆ I`, quotient hyperring structure on
   `NormalQuotientMN I`, canonical homomorphism `NormalQuotientMN.mkHom I`, image hyperideals
   `NormalQuotientMN.mapIdeal I J`, and disjointness preservation.
3. **Krasner $(m,n)$-hyperring of fractions $S^{-1}R$ (`LocalizationMN`)**: fraction equivalence
   relation `fracSetoid hS h1`, well-defined $m$-ary hyperaddition via common denominators and
   $n$-ary multiplication, `UnitalCommKrasnerMNHyperring (LocalizationMN R m hS h1) m n`, canonical
   homomorphism `LocalizationMN.mkHom`, invertibility of `mk hS h1 1 s`, and localized
   hyperideals `LocalizationMN.ideal hS h1 I`.

## Main declarations

- `cosetRel`, `cosetSetoid`, `QuotientMN`, `QuotientMN.mkHom`, `QuotientMN.mapIdeal`:
  quotient Krasner $(m,n)$-hyperring $R/J$ and hyperideal correspondence.
- `IsNormalHyperideal`, `NormalQuotientMN`, `NormalQuotientMN.mkHom`, `NormalQuotientMN.mapIdeal`:
  normal hyperideals and Mirvakili–Davvaz normal quotient $[R : I^*]$.
- `fracRel`, `fracSetoid`, `LocalizationMN`, `LocalizationMN.mkHom`, `LocalizationMN.ideal`:
  localization $S^{-1}R$ at an $n$-ary multiplicative subset containing `1`.

## Source correspondence

- Specification file: `main.tex` (`arXiv:2205.15318`)
  - Lines 304–318: `fracRel`, `fracSetoid`, `LocalizationMN`, `LocalizationMN.mkHom`,
    `LocalizationMN.ideal`, `LocalizationMN.mem_ideal_mk_iff`,
    `LocalizationMN.mem_comap_mkHom_iff`.
  - Lines 319–333: `cosetRel`, `cosetSetoid`, `QuotientMN`, `QuotientMN.mkHom`,
    `QuotientMN.mapIdeal`, `QuotientMN.mem_mapIdeal_iff`, `QuotientMN.mapIdeal_comap`.
  - Lines 363–368: `IsNormalHyperideal`, `NormalQuotientMN`, `NormalQuotientMN.mkHom`,
    `NormalQuotientMN.mapIdeal`, `NormalQuotientMN.disjoint_mapIdeal_image_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2205_15318

open Hyperstructure.Nary
open PaperLib.Hyperstructure.Nary

noncomputable section

section MapHelpers
variable {α β : Type*}

private lemma map_constWith (f : α → β) (k : ℕ) (e : α) (i : Fin k) (x : α) :
    (fun j ↦ f (constWith k e i x j)) = constWith k (f e) i (f x) := by
  ext j; by_cases hj : j = i <;> simp [hj]

private lemma map_pairConst (f : α → β) (k : ℕ) (a b e : α) :
    (fun j ↦ f (pairConst k a b e j)) = pairConst k (f a) (f b) (f e) := by
  ext j; simp only [pairConst_apply]; split_ifs <;> rfl

private lemma map_update {k : ℕ} (f : α → β) (a : Fin k → α) (i : Fin k) (y : α) :
    (fun j ↦ f (Function.update a i y j)) = Function.update (fun j ↦ f (a j)) i (f y) := by
  ext j; by_cases hj : j = i <;> simp [hj]

private lemma map_splice (f : α → β) (k : ℕ) (i : Fin k) (v : Fin (k + (k - 1)) → α) (y : α) :
    (fun t ↦ f (NaryHyperop.splice k i v y t)) =
      NaryHyperop.splice k i (fun t ↦ f (v t)) (f y) := by
  ext t; simp only [NaryHyperop.splice_def]; split_ifs <;> rfl

end MapHelpers

/-! ### Section 1: Quotient Krasner $(m,n)$-Hyperring $R/J$ -/

section CosetRel
variable {R : Type*} {m n : ℕ} [CanonicalNaryHypergroup R m] [NaryMul R n]

/-- Coset equivalence relation `x ~_J y` defined by `y ∈ binHadd m x j` for some `j ∈ J`. -/
def cosetRel (J : MNHyperideal R m n) (x y : R) : Prop :=
  ∃ j ∈ J, y ∈ NaryHyperAdd.binHadd m x j

/-- Definitional unfolding of `cosetRel`. -/
lemma cosetRel_def (J : MNHyperideal R m n) (x y : R) :
    cosetRel J x y ↔ ∃ j ∈ J, y ∈ NaryHyperAdd.binHadd m x j := Iff.rfl

/-- Coset equivalence with `0` on the left characterizes membership in `J`. -/
theorem cosetRel_zero_iff (J : MNHyperideal R m n) (x : R) : cosetRel J 0 x ↔ x ∈ J := by
  simp only [cosetRel_def, NaryHyperAdd.zero_binHadd, Set.mem_singleton_iff]
  exact ⟨fun ⟨j, hj, hxj⟩ ↦ hxj ▸ hj, fun hx ↦ ⟨x, hx, rfl⟩⟩

end CosetRel

section QuotientMNCore
variable {R : Type*} {m n : ℕ} [CanonicalNaryHypergroup R m] [CommNarySemigroup R n] [One R]
  [instU : UnitalCommKrasnerMNHyperring R m n]
include instU

/-- `cosetRel J x y` holds iff some element of `J` lies in `binHadd m x (-y)`. -/
theorem cosetRel_iff_exists_mem_binHadd_neg (J : MNHyperideal R m n) (x y : R) :
    cosetRel J x y ↔ ∃ j ∈ J, j ∈ NaryHyperAdd.binHadd m x (-y) := by
  have hmem (j : R) : y ∈ NaryHyperAdd.binHadd m x j ↔ (-j) ∈ NaryHyperAdd.binHadd m x (-y) := by
    calc y ∈ NaryHyperAdd.binHadd m x j
        ↔ x ∈ NaryHyperAdd.binHadd m y (-j) := NaryHyperAdd.mem_binHadd_rev_left
      _ ↔ x ∈ NaryHyperAdd.binHadd m (-j) y := by rw [NaryHyperAdd.binHadd_comm]
      _ ↔ (-j) ∈ NaryHyperAdd.binHadd m x (-y) := NaryHyperAdd.mem_binHadd_rev_left
  exact ⟨fun ⟨j, hj, hy⟩ ↦ ⟨-j, J.neg_mem hj, (hmem j).mp hy⟩,
    fun ⟨j, hj, hjxy⟩ ↦ ⟨-j, J.neg_mem hj,
      (hmem (-j)).mpr (by rwa [CanonicalNaryHypergroup.neg_neg (m := m)])⟩⟩

/-- Symmetric and difference-intersection characterizations of `cosetRel J x y`. -/
theorem cosetRel_iff (J : MNHyperideal R m n) (x y : R) :
    (cosetRel J x y ↔ ∃ j ∈ J, x ∈ NaryHyperAdd.binHadd m y j) ∧
      (cosetRel J x y ↔ (NaryHyperAdd.binHadd m x (-y) ∩ (J : Set R)).Nonempty) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨j, hj, hy⟩; exact ⟨-j, J.neg_mem hj, (NaryHyperAdd.mem_binHadd_rev_left).mp hy⟩
  · rintro ⟨j, hj, hx⟩; exact ⟨-j, J.neg_mem hj, (NaryHyperAdd.mem_binHadd_rev_left).mp hx⟩
  · rw [cosetRel_iff_exists_mem_binHadd_neg]
    exact ⟨fun ⟨j, hj, hxy⟩ ↦ ⟨j, hxy, hj⟩, fun ⟨j, hxy, hj⟩ ↦ ⟨j, hj, hxy⟩⟩

/-- `cosetRel J` is an equivalence relation on `R`. -/
theorem cosetRel_equivalence (J : MNHyperideal R m n) : Equivalence (cosetRel J) where
  refl x := ⟨0, J.zero_mem, by simp⟩
  symm h := (cosetRel_iff J _ _).1.mp h
  trans := by
    rintro x y z ⟨j₁, hj₁, hy⟩ ⟨j₂, hj₂, hz⟩
    have h1 : z ∈ ⋃ u ∈ NaryHyperAdd.binHadd m x j₁, NaryHyperAdd.binHadd m u j₂ :=
      Set.mem_biUnion hy hz
    rw [NaryHyperAdd.binHadd_assoc] at h1
    rcases Set.mem_iUnion₂.mp h1 with ⟨v, hv, hzv⟩
    exact ⟨v, J.binHadd_subset hj₁ hj₂ hv, hzv⟩

/-- Setoid induced by the coset equivalence relation `cosetRel J`. -/
def cosetSetoid (J : MNHyperideal R m n) : Setoid R where
  r := cosetRel J
  iseqv := cosetRel_equivalence J

/-- Coset equivalence with `0` on the right characterizes membership in `J`. -/
theorem cosetRel_zero_iff_right (J : MNHyperideal R m n) (x : R) : cosetRel J x 0 ↔ x ∈ J :=
  ⟨fun h ↦ (cosetRel_zero_iff J x).mp ((cosetRel_equivalence J).symm h),
    fun hx ↦ (cosetRel_equivalence J).symm ((cosetRel_zero_iff J x).mpr hx)⟩

/-- Negation preserves `cosetRel J`. -/
theorem cosetRel_neg {J : MNHyperideal R m n} {x y : R} (h : cosetRel J x y) :
    cosetRel J (-x) (-y) := by
  rcases h with ⟨j, hj, hy⟩
  exact ⟨-j, J.neg_mem hj, by rw [← NaryHyperAdd.image_neg_binHadd]; exact ⟨y, hy, rfl⟩⟩

private lemma exists_mem_hadd_update_cosetRel {J : MNHyperideal R m n} (w : Fin m → R) (i : Fin m)
    {b : R} (hrel : cosetRel J (w i) b) {z : R} (hz : z ∈ NaryHyperAdd.hadd w) :
    ∃ z' ∈ NaryHyperAdd.hadd (Function.update w i b), cosetRel J z z' := by
  let w' : Fin m → R := Function.update w i b
  have hrel' : cosetRel J (w' i) (w i) := by
    simp only [w', Function.update_self]; exact (cosetRel_equivalence J).symm hrel
  rcases hrel' with ⟨j, hj, hwi⟩
  have hz' : z ∈ NaryHyperAdd.hadd (Function.update w' i (w i)) := by
    have : Function.update w' i (w i) = w := by ext k; by_cases hk : k = i <;> simp [w', hk]
    rwa [this]
  have hm : 2 ≤ m := CanonicalNaryHypergroup.two_le_m (H := R) (m := m)
  let i₀ : Fin m := ⟨0, lt_of_lt_of_le (by decide) hm⟩
  let iLast : Fin m := ⟨m - 1, by omega⟩
  let σ : Equiv.Perm (Fin m) := Equiv.swap i₀ i
  let w₀ : Fin m → R := w' ∘ σ
  have hw₀0 : w₀ i₀ = w' i := by simp [w₀, σ]
  let v : Fin (m + (m - 1)) → R := fun t ↦
    if t.1 = 0 then j else if t.1 = m - 1 then w' i
    else if hm_le : m ≤ t.1 then w₀ ⟨t.1 - (m - 1), by omega⟩ else 0
  have hslice0 : NaryHyperop.slice m i₀ v ∘ Equiv.swap ⟨1, hm⟩ iLast =
      pairConst m j (w' i) 0 := by
    ext t
    simp only [Function.comp_apply, NaryHyperop.slice_apply, pairConst_apply, i₀, zero_add]
    by_cases ht1 : t = ⟨1, hm⟩
    · subst ht1; rw [Equiv.swap_apply_left]
      have hiL0 : iLast.1 ≠ 0 := by simp only [iLast]; omega
      simp [v, iLast, hiL0]
    · by_cases htL : t = iLast
      · subst htL; rw [Equiv.swap_apply_right]
        have h10 : (1 : ℕ) ≠ 0 := by omega
        have hm1 : ¬(m ≤ 1) := by omega
        have hiL0 : m - 1 ≠ 0 := by omega
        simp only [v, iLast, h10, hm1, hiL0, ↓reduceIte, ↓reduceDIte]
        split_ifs <;> first | rfl | omega
      · rw [Equiv.swap_apply_of_ne_of_ne ht1 htL]
        have ht1' : t.1 ≠ 1 := fun h ↦ ht1 (Fin.ext h)
        have htL' : t.1 ≠ m - 1 := fun h ↦ htL (Fin.ext h)
        have htlt : t.1 < m := t.isLt
        by_cases ht0 : t.1 = 0 <;> simp [v, ht0, ht1', htL', show ¬(m ≤ t.1) by omega]
  have hsplice0 : ∀ y : R, NaryHyperop.splice m i₀ v y = Function.update w₀ i₀ y := by
    intro y; ext t; have htlt := t.isLt; simp only [NaryHyperop.splice_def, i₀]
    by_cases ht0 : t.1 = 0
    · have ht : t = i₀ := Fin.ext ht0; simp [ht, i₀]
    · have hge : m ≤ t.1 + (m - 1) := by omega
      simp only [ht0, ↓reduceIte, v, show t.1 + (m - 1) ≠ 0 by omega,
        show t.1 + (m - 1) ≠ m - 1 by omega, hge, ↓reduceDIte]
      rw [Function.update_of_ne (fun h ↦ ht0 (congrArg Fin.val h))]
      exact congrArg w₀ (Fin.ext (by dsimp; omega))
  have hsliceL : NaryHyperop.slice m iLast v = w₀ := by
    ext s; have hslt := s.isLt; simp only [NaryHyperop.slice_apply, iLast]
    by_cases hs0 : s.1 = 0
    · have hs : s = i₀ := Fin.ext hs0; subst hs
      simp [v, i₀, hw₀0, show m - 1 ≠ 0 by omega]
    · have hge : m ≤ m - 1 + s.1 := by omega
      simp only [v, show m - 1 + s.1 ≠ 0 by omega, show m - 1 + s.1 ≠ m - 1 by omega,
        hge, ↓reduceDIte]
      exact congrArg w₀ (Fin.ext (by dsimp; omega))
  have hspliceL : ∀ y : R,
      NaryHyperop.splice m iLast v y ∘ Equiv.swap ⟨1, hm⟩ iLast = pairConst m j y 0 := by
    intro y; ext t; have htlt := t.isLt
    simp only [Function.comp_apply, pairConst_apply]
    by_cases ht1 : t = ⟨1, hm⟩
    · subst ht1; rw [Equiv.swap_apply_left]; simp
    · by_cases htL : t = iLast
      · subst htL; rw [Equiv.swap_apply_right]
        have hm1 : ¬(m ≤ 1) := by omega
        have hiL0 : m - 1 ≠ 0 := by omega
        simp only [NaryHyperop.splice_def, iLast, v, hm1, hiL0, ↓reduceIte, ↓reduceDIte]
        dsimp at *; split_ifs <;> first | rfl | omega
      · rw [Equiv.swap_apply_of_ne_of_ne ht1 htL]
        have ht1' : t.1 ≠ 1 := fun h ↦ ht1 (Fin.ext h)
        have htL' : t.1 ≠ m - 1 := fun h ↦ htL (Fin.ext h)
        have hlt : t.1 < m - 1 := by omega
        by_cases ht0 : t.1 = 0
        · simp [NaryHyperop.splice_def, iLast, v, ht0, show m - 1 ≠ 0 by omega]
        · simp [NaryHyperop.splice_def, iLast, hlt, v, ht0, ht1', htL', show ¬(m ≤ t.1) by omega]
  have hassoc := NarySemihypergroup.hadd_assoc (H := R) (m := m) i₀ iLast v
  have hleft : NaryHyperop.nestAt NaryHyperAdd.hadd i₀ v =
      ⋃ b' ∈ NaryHyperAdd.binHadd m (w' i) j, NaryHyperAdd.hadd (Function.update w' i b') := by
    ext u; simp only [NaryHyperop.mem_nestAt_iff, hsplice0, Set.mem_iUnion]
    rw [← CanonicalNaryHypergroup.hadd_perm (Equiv.swap ⟨1, hm⟩ iLast), hslice0,
      ← NaryHyperAdd.binHadd_def, NaryHyperAdd.binHadd_comm]
    refine exists_congr fun b' ↦ ?_
    by_cases hb' : b' ∈ NaryHyperAdd.binHadd m (w' i) j
    · simp only [hb', exists_prop, true_and]
      have hupd : Function.update w₀ i₀ b' = Function.update w' i b' ∘ σ := by
        ext k; by_cases hk : k = i₀
        · subst hk; simp [w₀, σ]
        · simp [w₀, σ, hk, Equiv.swap_apply_eq_iff]
      rw [hupd, CanonicalNaryHypergroup.hadd_perm]
    · simp [hb']
  have hright : NaryHyperop.nestAt NaryHyperAdd.hadd iLast v =
      ⋃ z₁ ∈ NaryHyperAdd.hadd w', NaryHyperAdd.binHadd m z₁ j := by
    ext u; simp only [NaryHyperop.mem_nestAt_iff, hsliceL, Set.mem_iUnion]
    rw [CanonicalNaryHypergroup.hadd_perm σ w']
    refine exists_congr fun z₁ ↦ ?_
    by_cases hz₁ : z₁ ∈ NaryHyperAdd.hadd w'
    · simp only [hz₁, exists_prop, true_and]
      rw [← CanonicalNaryHypergroup.hadd_perm (Equiv.swap ⟨1, hm⟩ iLast), hspliceL,
        ← NaryHyperAdd.binHadd_def, NaryHyperAdd.binHadd_comm]
    · simp [hz₁]
  rw [hleft, hright] at hassoc
  have hzin : z ∈ ⋃ z₁ ∈ NaryHyperAdd.hadd w', NaryHyperAdd.binHadd m z₁ j := by
    rw [← hassoc]; exact Set.mem_biUnion hwi hz'
  rcases Set.mem_iUnion₂.mp hzin with ⟨z', hz', hzz'⟩
  exact ⟨z', hz', (cosetRel_equivalence J).symm ⟨j, hj, hzz'⟩⟩

/-- Componentwise coset-equivalent tuples yield coset-equivalent hyperaddition results. -/
theorem cosetRel_hadd_subset {J : MNHyperideal R m n} {v₁ v₂ : Fin m → R}
    (hv : ∀ i, cosetRel J (v₁ i) (v₂ i)) {z₁ : R} (hz₁ : z₁ ∈ NaryHyperAdd.hadd v₁) :
    ∃ z₂ ∈ NaryHyperAdd.hadd v₂, cosetRel J z₁ z₂ := by
  have hpref : ∀ k : ℕ, k ≤ m →
      ∃ zk ∈ NaryHyperAdd.hadd (fun j : Fin m ↦ if j.1 < k then v₂ j else v₁ j),
        cosetRel J z₁ zk := by
    intro k hk; induction k with
    | zero => exact ⟨z₁, by simpa using hz₁, (cosetRel_equivalence J).refl z₁⟩
    | succ k ih =>
      rcases ih (Nat.le_of_lt hk) with ⟨zk, hzk, hrelk⟩
      let w : Fin m → R := fun j ↦ if j.1 < k then v₂ j else v₁ j
      let ik : Fin m := ⟨k, hk⟩
      rcases exists_mem_hadd_update_cosetRel w ik (by simpa [w, ik] using hv ik) hzk with
        ⟨zk1, hzk1, hrelk1⟩
      have hupd : Function.update w ik (v₂ ik) =
          fun j : Fin m ↦ if j.1 < k + 1 then v₂ j else v₁ j := by
        ext j; by_cases hj : j = ik
        · subst hj; simp [ik]
        · rw [Function.update_of_ne hj]; simp only [w]
          have hjne : j.1 ≠ k := fun h ↦ hj (Fin.ext h)
          split_ifs <;> first | rfl | omega
      rw [hupd] at hzk1
      exact ⟨zk1, hzk1, (cosetRel_equivalence J).trans hrelk hrelk1⟩
  simpa using hpref m le_rfl

/-- Componentwise coset-equivalent tuples yield coset-equivalent $n$-ary products. -/
theorem cosetRel_nmul {J : MNHyperideal R m n} {x₁ x₂ : Fin n → R}
    (hx : ∀ i, cosetRel J (x₁ i) (x₂ i)) :
    cosetRel J (NaryMul.nmul x₁) (NaryMul.nmul x₂) := by
  have hpref : ∀ k : ℕ, k ≤ n →
      cosetRel J (NaryMul.nmul x₁)
        (NaryMul.nmul (fun j : Fin n ↦ if j.1 < k then x₂ j else x₁ j)) := by
    intro k hk; induction k with
    | zero => simpa using (cosetRel_equivalence J).refl (NaryMul.nmul x₁)
    | succ k ih =>
      let w : Fin n → R := fun j ↦ if j.1 < k then x₂ j else x₁ j
      let ik : Fin n := ⟨k, hk⟩
      rcases (show cosetRel J (w ik) (x₂ ik) by simpa [w, ik] using hx ik) with ⟨j, hj, hmem⟩
      have hstep : cosetRel J (NaryMul.nmul w) (NaryMul.nmul (Function.update w ik (x₂ ik))) := by
        have h1 : NaryMul.nmul (Function.update w ik (x₂ ik)) ∈
            NaryMulop.nmulAt NaryMul.nmul w ik (NaryHyperAdd.binHadd m (w ik) j) :=
          NaryMulop.mem_nmulAt_iff.mpr ⟨x₂ ik, hmem, rfl⟩
        rw [NaryHyperAdd.binHadd_def, KrasnerMNHyperring.nmul_hadd (m := m)] at h1
        have hpc : (fun r : Fin m ↦
            NaryMul.nmul (Function.update w ik (pairConst m (w ik) j 0 r))) =
            pairConst m (NaryMul.nmul (Function.update w ik (w ik)))
              (NaryMul.nmul (Function.update w ik j)) 0 := by
          ext r; simp only [pairConst_apply]; split_ifs
          · rfl
          · rfl
          · exact KrasnerMNHyperring.nmul_update_zero (m := m) w ik
        rw [hpc, Function.update_eq_self, ← NaryHyperAdd.binHadd_def] at h1
        exact ⟨NaryMul.nmul (Function.update w ik j),
          J.nmul_mem ik (by simp only [Function.update_self]; exact hj), h1⟩
      have hupd : Function.update w ik (x₂ ik) =
          fun j : Fin n ↦ if j.1 < k + 1 then x₂ j else x₁ j := by
        ext r; by_cases hr : r = ik
        · subst hr; simp [ik]
        · rw [Function.update_of_ne hr]; simp only [w]
          have hrne : r.1 ≠ k := fun h ↦ hr (Fin.ext h)
          split_ifs <;> first | rfl | omega
      rw [hupd] at hstep
      exact (cosetRel_equivalence J).trans (ih (Nat.le_of_lt hk)) hstep
  simpa using hpref n le_rfl

/-- Quotient Krasner $(m,n)$-hyperring `R / J` by a hyperideal `J`. -/
def QuotientMN (J : MNHyperideal R m n) : Type _ := Quotient (cosetSetoid J)

namespace QuotientMN

/-- Canonical projection `R → QuotientMN J`. -/
def mk (J : MNHyperideal R m n) (x : R) : QuotientMN J := Quotient.mk (cosetSetoid J) x

/-- Equality of cosets in `QuotientMN J` characterizes `cosetRel J`. -/
theorem mk_eq_mk_iff (J : MNHyperideal R m n) (x y : R) :
    mk J x = mk J y ↔ cosetRel J x y := Quotient.eq

/-- Canonical projection `QuotientMN.mk J` is surjective. -/
theorem mk_surjective (J : MNHyperideal R m n) : Function.Surjective (mk J) :=
  Quotient.mk_surjective

instance instZero (J : MNHyperideal R m n) : Zero (QuotientMN J) := ⟨mk J 0⟩
instance instOne (J : MNHyperideal R m n) : One (QuotientMN J) := ⟨mk J 1⟩

instance instNeg (J : MNHyperideal R m n) : Neg (QuotientMN J) :=
  ⟨Quotient.lift (fun x ↦ mk J (-x)) fun _ _ h ↦ Quotient.sound (cosetRel_neg h)⟩

instance instNaryHyperAdd (J : MNHyperideal R m n) : NaryHyperAdd (QuotientMN J) m where
  hadd v := mk J '' NaryHyperAdd.hadd (fun i ↦ Quotient.out (s := cosetSetoid J) (v i))

instance instNaryMul (J : MNHyperideal R m n) : NaryMul (QuotientMN J) n where
  nmul x := mk J (NaryMul.nmul (fun i ↦ Quotient.out (s := cosetSetoid J) (x i)))

/-- `mk J 0` equals `0` in `QuotientMN J`. -/
@[simp] theorem mk_zero (J : MNHyperideal R m n) : mk J 0 = 0 := rfl

/-- `mk J 1` equals `1` in `QuotientMN J`. -/
@[simp] theorem mk_one (J : MNHyperideal R m n) : mk J 1 = 1 := rfl

/-- Negation in `QuotientMN J` lifts negation in `R`. -/
@[simp] theorem mk_neg (J : MNHyperideal R m n) (x : R) : mk J (-x) = -mk J x := rfl

/-- $m$-ary hyperaddition of cosets in `QuotientMN J` equals the image of `hadd` in `R`. -/
theorem hadd_mk (J : MNHyperideal R m n) (w : Fin m → R) :
    NaryHyperAdd.hadd (fun i ↦ mk J (w i)) = mk J '' NaryHyperAdd.hadd w := by
  ext q; simp only [NaryHyperAdd.hadd, Set.mem_image]
  refine ⟨?_, ?_⟩
  · rintro ⟨z', hz', rfl⟩
    rcases cosetRel_hadd_subset (fun i ↦ @Quotient.mk_out R (cosetSetoid J) (w i)) hz' with
      ⟨z, hz, hzz'⟩
    exact ⟨z, hz, Quotient.sound ((cosetRel_equivalence J).symm hzz')⟩
  · rintro ⟨z, hz, rfl⟩
    rcases cosetRel_hadd_subset
      (fun i ↦ (cosetRel_equivalence J).symm (@Quotient.mk_out R (cosetSetoid J) (w i))) hz with
      ⟨z', hz', hzz'⟩
    exact ⟨z', hz', Quotient.sound ((cosetRel_equivalence J).symm hzz')⟩

/-- $n$-ary multiplication of cosets in `QuotientMN J` lifts `nmul` in `R`. -/
theorem nmul_mk (J : MNHyperideal R m n) (w : Fin n → R) :
    NaryMul.nmul (fun i ↦ mk J (w i)) = mk J (NaryMul.nmul w) :=
  Quotient.sound (cosetRel_nmul fun i ↦ @Quotient.mk_out R (cosetSetoid J) (w i))

private lemma mk_out (J : MNHyperideal R m n) (x : QuotientMN J) :
    mk J (Quotient.out (s := cosetSetoid J) x) = x :=
  @Quotient.inductionOn R (cosetSetoid J)
    (fun y : QuotientMN J ↦ mk J (Quotient.out (s := cosetSetoid J) y) = y)
    x fun a ↦ Quotient.sound (@Quotient.mk_out R (cosetSetoid J) a)

instance instCanonicalNaryHypergroup (J : MNHyperideal R m n) :
    CanonicalNaryHypergroup (QuotientMN J) m where
  toZero := instZero J
  toNeg := instNeg J
  toNaryHyperAdd := instNaryHyperAdd J
  hadd_total v := by
    obtain ⟨z, hz⟩ := CanonicalNaryHypergroup.hadd_nonempty
      (fun i ↦ Quotient.out (s := cosetSetoid J) (v i))
    exact ⟨mk J z, z, hz, rfl⟩
  hadd_assoc i j v := by
    let w : Fin (m + (m - 1)) → R := fun t ↦ Quotient.out (s := cosetSetoid J) (v t)
    have hv : v = fun t ↦ mk J (w t) := funext fun t ↦ (mk_out J (v t)).symm
    have hnest : ∀ k : Fin m,
        NaryHyperop.nestAt (NaryHyperAdd.hadd (H := QuotientMN J)) k (fun t ↦ mk J (w t)) =
          mk J '' NaryHyperop.nestAt (NaryHyperAdd.hadd (H := R)) k w := by
      intro k; ext q; simp only [NaryHyperop.mem_nestAt_iff, Set.mem_image]
      have hsl : NaryHyperop.slice m k (fun t ↦ mk J (w t)) =
          fun s ↦ mk J (NaryHyperop.slice m k w s) := rfl
      rw [hsl, hadd_mk]
      refine ⟨?_, ?_⟩
      · rintro ⟨_, ⟨y₀, hy₀, rfl⟩, hq⟩; rw [← map_splice, hadd_mk] at hq
        rcases hq with ⟨z₀, hz₀, rfl⟩; exact ⟨z₀, ⟨y₀, hy₀, hz₀⟩, rfl⟩
      · rintro ⟨z₀, ⟨y₀, hy₀, hz₀⟩, rfl⟩
        exact ⟨mk J y₀, ⟨y₀, hy₀, rfl⟩, by rw [← map_splice, hadd_mk]; exact ⟨z₀, hz₀, rfl⟩⟩
    rw [hv, hnest i, hnest j, NarySemihypergroup.hadd_assoc (H := R) i j w]
  hadd_quasi a b i := by
    let a₀ : Fin m → R := fun j ↦ Quotient.out (s := cosetSetoid J) (a j)
    have ha : a = fun j ↦ mk J (a₀ j) := funext fun j ↦ (mk_out J (a j)).symm
    obtain ⟨x₀, hx₀⟩ := NaryHypergroup.hadd_quasi a₀ (Quotient.out (s := cosetSetoid J) b) i
    refine ⟨mk J x₀, ?_⟩
    rw [ha, ← map_update, hadd_mk]
    exact ⟨Quotient.out (s := cosetSetoid J) b, hx₀, mk_out J b⟩
  two_le_m := CanonicalNaryHypergroup.two_le_m (H := R) (m := m)
  hadd_comm σ v := by
    let w : Fin m → R := fun i ↦ Quotient.out (s := cosetSetoid J) (v i)
    have hv : v = fun i ↦ mk J (w i) := funext fun i ↦ (mk_out J (v i)).symm
    have hcomp : (fun i ↦ mk J (w i)) ∘ σ = fun i ↦ mk J ((w ∘ σ) i) := rfl
    rw [hv, hcomp, hadd_mk, hadd_mk, CanonicalNaryHypergroup.hadd_perm]
  zero_scalar i x := by
    rw [← mk_out J x, ← mk_zero J, ← map_constWith, hadd_mk,
      CanonicalNaryHypergroup.hadd_constWith_zero, Set.image_singleton]
  zero_mem_hadd_neg x := by
    rw [← mk_out J x, ← mk_neg, ← mk_zero J, ← map_pairConst, hadd_mk]
    exact ⟨0, CanonicalNaryHypergroup.zero_mem_hadd_neg _, rfl⟩
  neg_unique x y hy := by
    rw [← mk_out J x, ← mk_out J y, ← mk_zero J, ← map_pairConst, hadd_mk] at hy
    rcases hy with ⟨z, hz, hz0⟩
    have hzJ : z ∈ J :=
      (cosetRel_zero_iff_right J z).mp (@Quotient.exact R (cosetSetoid J) z 0 hz0)
    have h1 : Quotient.out (s := cosetSetoid J) y ∈
        NaryHyperAdd.binHadd m (-(Quotient.out (s := cosetSetoid J) x)) (-(-z)) := by
      rw [CanonicalNaryHypergroup.neg_neg (m := m)]
      exact NaryHyperAdd.mem_binHadd_rev_right.mp hz
    rw [CanonicalNaryHypergroup.neg_neg (m := m)] at h1
    rw [← mk_out J x, ← mk_out J y, ← mk_neg]
    exact Quotient.sound ⟨-z, J.neg_mem hzJ, NaryHyperAdd.mem_binHadd_rev_left.mp h1⟩
  hadd_rev x v i hx := by
    let w : Fin m → R := fun j ↦ Quotient.out (s := cosetSetoid J) (v j)
    have hv : v = fun j ↦ mk J (w j) := funext fun j ↦ (mk_out J (v j)).symm
    rw [hv, hadd_mk] at hx; rcases hx with ⟨x₁, hx₁, rfl⟩
    have hupd : Function.update (fun j ↦ -(mk J (w j))) i (mk J x₁) =
        fun j ↦ mk J (Function.update (fun k ↦ -(w k)) i x₁ j) := by simp [← mk_neg, ← map_update]
    rw [hv, hupd, hadd_mk]; exact ⟨w i, CanonicalNaryHypergroup.hadd_rev x₁ w i hx₁, rfl⟩

instance instCommNarySemigroup (J : MNHyperideal R m n) : CommNarySemigroup (QuotientMN J) n where
  toNaryMul := instNaryMul J
  nmul_assoc i j v := by
    let w : Fin (n + (n - 1)) → R := fun t ↦ Quotient.out (s := cosetSetoid J) (v t)
    have hv : v = fun t ↦ mk J (w t) := funext fun t ↦ (mk_out J (v t)).symm
    have hnest : ∀ k : Fin n,
        NaryMulop.nestAt (NaryMul.nmul (R := QuotientMN J)) k (fun t ↦ mk J (w t)) =
          mk J (NaryMulop.nestAt (NaryMul.nmul (R := R)) k w) := fun k ↦ by
      simp only [NaryMulop.nestAt_def]
      have hsl : NaryHyperop.slice n k (fun t ↦ mk J (w t)) =
          fun s ↦ mk J (NaryHyperop.slice n k w s) := rfl
      rw [hsl, nmul_mk, ← map_splice, nmul_mk]
    rw [hv, hnest i, hnest j, NarySemigroup.nmul_assoc (R := R) i j w]
  nmul_comm σ x := by
    let w : Fin n → R := fun i ↦ Quotient.out (s := cosetSetoid J) (x i)
    have hx : x = fun i ↦ mk J (w i) := funext fun i ↦ (mk_out J (x i)).symm
    have hcomp : (fun i ↦ mk J (w i)) ∘ σ = fun i ↦ mk J ((w ∘ σ) i) := rfl
    rw [hx, hcomp, nmul_mk, nmul_mk, CommNarySemigroup.nmul_comm (R := R) σ w]

instance instUnitalCommKrasnerMNHyperring (J : MNHyperideal R m n) :
    UnitalCommKrasnerMNHyperring (QuotientMN J) m n where
  one_le_n := KrasnerMNHyperring.one_le_n (R := R) (m := m) (n := n)
  two_le_n := UnitalCommKrasnerMNHyperring.two_le_n (R := R) (m := m) (n := n)
  nmul_hadd a i x := by
    let a₀ : Fin n → R := fun j ↦ Quotient.out (s := cosetSetoid J) (a j)
    let x₀ : Fin m → R := fun k ↦ Quotient.out (s := cosetSetoid J) (x k)
    have ha : a = fun j ↦ mk J (a₀ j) := funext fun j ↦ (mk_out J (a j)).symm
    have hx : x = fun k ↦ mk J (x₀ k) := funext fun k ↦ (mk_out J (x k)).symm
    rw [ha, hx, hadd_mk]
    have hlhs : NaryMulop.nmulAt (NaryMul.nmul (R := QuotientMN J))
        (fun j ↦ mk J (a₀ j)) i (mk J '' NaryHyperAdd.hadd x₀) =
        mk J '' NaryMulop.nmulAt (NaryMul.nmul (R := R)) a₀ i (NaryHyperAdd.hadd x₀) := by
      ext q; simp only [NaryMulop.mem_nmulAt_iff, Set.mem_image]
      refine ⟨?_, ?_⟩
      · rintro ⟨_, ⟨y₀, hy₀, rfl⟩, rfl⟩; rw [← map_update, nmul_mk]
        exact ⟨NaryMul.nmul (Function.update a₀ i y₀), ⟨y₀, hy₀, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨y₀, hy₀, rfl⟩, rfl⟩
        exact ⟨mk J y₀, ⟨y₀, hy₀, rfl⟩, by rw [← map_update, nmul_mk]⟩
    have hrhs : (fun k ↦ NaryMul.nmul (Function.update (fun j ↦ mk J (a₀ j)) i (mk J (x₀ k)))) =
        fun k ↦ mk J (NaryMul.nmul (Function.update a₀ i (x₀ k))) :=
      funext fun k ↦ by rw [← map_update, nmul_mk]
    rw [hlhs, hrhs, hadd_mk, KrasnerMNHyperring.nmul_hadd (R := R) (m := m) (n := n) a₀ i x₀]
  zero_nmul x i := by
    let w : Fin n → R := fun j ↦ Quotient.out (s := cosetSetoid J) (x j)
    have hx : x = fun j ↦ mk J (w j) := funext fun j ↦ (mk_out J (x j)).symm
    rw [hx, ← mk_zero J, ← map_update, nmul_mk,
      KrasnerMNHyperring.zero_nmul (R := R) (m := m) (n := n) w i]
  nmul_one i x := by
    rw [← mk_out J x, ← mk_one J, ← map_constWith, nmul_mk,
      UnitalCommKrasnerMNHyperring.nmul_one (R := R) (m := m) (n := n)]

/-- Canonical surjective homomorphism `R → QuotientMN J`. -/
def mkHom (J : MNHyperideal R m n) : KrasnerMNHom R (QuotientMN J) m n where
  toFun := mk J; map_zero' := rfl
  image_hadd' x := (hadd_mk J x).symm; map_nmul' x := (nmul_mk J x).symm

/-- Evaluation of `QuotientMN.mkHom`. -/
@[simp, grind =] theorem mkHom_apply (J : MNHyperideal R m n) (x : R) : mkHom J x = mk J x := rfl

/-- `QuotientMN.mkHom` preserves `1`. -/
theorem mkHom_one (J : MNHyperideal R m n) : mkHom J 1 = 1 := rfl

/-- `QuotientMN.mkHom` is surjective. -/
theorem mkHom_surjective (J : MNHyperideal R m n) : Function.Surjective (mkHom J) :=
  mk_surjective J

/-- Image hyperideal `I / J` in `QuotientMN J` for a hyperideal `I` with `J ≤ I`. -/
def mapIdeal (J I : MNHyperideal R m n) (_hJI : J ≤ I) : MNHyperideal (QuotientMN J) m n :=
  MNHyperideal.ofZeroNegBinHadd (mk J '' (I : Set R))
    ⟨0, I.zero_mem, mk_zero J⟩
    (by rintro _ ⟨a, ha, rfl⟩; exact ⟨-a, I.neg_mem ha, mk_neg J a⟩)
    (by
      rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ q hq
      rw [NaryHyperAdd.binHadd_def, ← mk_zero J, ← map_pairConst, hadd_mk] at hq
      rcases hq with ⟨z, hz, rfl⟩; exact ⟨z, I.binHadd_subset ha hb hz, rfl⟩)
    (by
      rintro x i ⟨a, ha, hxi⟩
      let w : Fin n → R := fun k ↦ if k = i then a else Quotient.out (s := cosetSetoid J) (x k)
      have hx : x = fun k ↦ mk J (w k) := by
        ext k; by_cases hk : k = i
        · subst hk; simp [w, hxi]
        · simp [w, hk, mk_out]
      rw [hx, nmul_mk]; exact ⟨NaryMul.nmul w, I.nmul_mem i (by simpa [w] using ha), rfl⟩)

/-- Membership in `QuotientMN.mapIdeal J I hJI` characterizes membership in `I` when `J ≤ I`. -/
@[simp, grind =] theorem mem_mapIdeal_iff {J I : MNHyperideal R m n} (hJI : J ≤ I) {x : R} :
    mk J x ∈ mapIdeal J I hJI ↔ x ∈ I := by
  change mk J x ∈ mk J '' (I : Set R) ↔ x ∈ I
  refine ⟨?_, fun hx ↦ ⟨x, hx, rfl⟩⟩
  rintro ⟨a, ha, hax⟩; rcases Quotient.exact hax with ⟨j, hj, hxj⟩
  exact I.binHadd_subset ha (hJI hj) hxj

/-- Pulling back `QuotientMN.mapIdeal J I hJI` along `QuotientMN.mkHom J` recovers `I`. -/
@[simp] theorem mapIdeal_comap {J I : MNHyperideal R m n} (hJI : J ≤ I) :
    MNHyperideal.comap (mkHom J) (mapIdeal J I hJI) = I := by
  ext x; exact mem_mapIdeal_iff hJI

end QuotientMN
end QuotientMNCore

/-! ### Section 2: Normal Hyperideal Quotient $[R : I^*]$ -/

section Normal
variable {R : Type*} {m n : ℕ} [CanonicalNaryHypergroup R m] [NaryMul R n]

/-- A hyperideal `I` is normal (Mirvakili–Davvaz 2010) if `(x +₂ (-x)) +₂ I ⊆ I` for all `x`. -/
def IsNormalHyperideal (I : MNHyperideal R m n) : Prop :=
  ∀ x : R, NaryHyperAdd.binHaddSet m (NaryHyperAdd.binHadd m x (-x)) (I : Set R) ⊆ I

/-- Definitional unfolding of `IsNormalHyperideal`. -/
theorem isNormalHyperideal_def (I : MNHyperideal R m n) :
    IsNormalHyperideal I =
      ∀ x : R, NaryHyperAdd.binHaddSet m (NaryHyperAdd.binHadd m x (-x)) (I : Set R) ⊆ I := rfl

/-- Characterization of `IsNormalHyperideal`. -/
@[grind =] theorem isNormalHyperideal_iff {I : MNHyperideal R m n} :
    IsNormalHyperideal I ↔
      ∀ x : R, NaryHyperAdd.binHaddSet m (NaryHyperAdd.binHadd m x (-x)) (I : Set R) ⊆ I :=
  Iff.rfl

/-- The improper hyperideal `⊤` is always normal. -/
theorem IsNormalHyperideal.top : IsNormalHyperideal (⊤ : MNHyperideal R m n) :=
  fun _ _ _ ↦ trivial

/-- Every hyperideal of a discrete Krasner $(m,n)$-hyperring `DiscreteHyper A` is normal. -/
theorem IsNormalHyperideal.of_discreteHyper {A : Type*} [CommRing A] [m.AtLeastTwo]
    (I : MNHyperideal (DiscreteHyper A) m n) :
    IsNormalHyperideal I := by
  intro x z hz
  rcases (NaryHyperAdd.mem_binHaddSet_iff (m := m)).1 hz with ⟨u, hu, a, ha, hzu⟩
  rw [DiscreteHyper.mem_binHadd_iff] at hu hzu
  have hu0 : u = 0 := DiscreteHyper.ext (by simp [hu])
  exact (DiscreteHyper.ext (by simp [hzu, hu0]) : z = a) ▸ ha

end Normal

section NormalQuotient
variable {R : Type*} {m n : ℕ} [CanonicalNaryHypergroup R m] [CommNarySemigroup R n] [One R]
  [instU : UnitalCommKrasnerMNHyperring R m n]
include instU

/-- Normal hyperideal quotient `[R : I^*] = Quotient (cosetSetoid I)`. -/
def NormalQuotientMN (I : MNHyperideal R m n) : Type _ := Quotient (cosetSetoid I)

namespace NormalQuotientMN

/-- Canonical class `I^*[x]` in `NormalQuotientMN I`. -/
def mk (I : MNHyperideal R m n) (x : R) : NormalQuotientMN I := Quotient.mk (cosetSetoid I) x

/-- Equality of equivalence classes in `NormalQuotientMN I` characterizes `cosetRel I`. -/
theorem mk_eq_mk_iff (I : MNHyperideal R m n) (x y : R) :
    mk I x = mk I y ↔ cosetRel I x y := Quotient.eq

/-- Canonical projection `NormalQuotientMN.mk I` is surjective. -/
theorem mk_surjective (I : MNHyperideal R m n) : Function.Surjective (mk I) :=
  Quotient.mk_surjective

instance instZero (I : MNHyperideal R m n) : Zero (NormalQuotientMN I) := QuotientMN.instZero I
instance instOne (I : MNHyperideal R m n) : One (NormalQuotientMN I) := QuotientMN.instOne I
instance instNeg (I : MNHyperideal R m n) : Neg (NormalQuotientMN I) := QuotientMN.instNeg I
instance instNaryHyperAdd (I : MNHyperideal R m n) : NaryHyperAdd (NormalQuotientMN I) m :=
  QuotientMN.instNaryHyperAdd I
instance instNaryMul (I : MNHyperideal R m n) : NaryMul (NormalQuotientMN I) n :=
  QuotientMN.instNaryMul I
instance instCanonicalNaryHypergroup (I : MNHyperideal R m n) :
    CanonicalNaryHypergroup (NormalQuotientMN I) m := QuotientMN.instCanonicalNaryHypergroup I
instance instCommNarySemigroup (I : MNHyperideal R m n) :
    CommNarySemigroup (NormalQuotientMN I) n := QuotientMN.instCommNarySemigroup I
instance instUnitalCommKrasnerMNHyperring (I : MNHyperideal R m n) :
    UnitalCommKrasnerMNHyperring (NormalQuotientMN I) m n :=
  QuotientMN.instUnitalCommKrasnerMNHyperring I

/-- `mk I 0` equals `0` in `NormalQuotientMN I`. -/
@[simp] theorem mk_zero (I : MNHyperideal R m n) : mk I 0 = 0 := rfl

/-- `mk I 1` equals `1` in `NormalQuotientMN I`. -/
@[simp] theorem mk_one (I : MNHyperideal R m n) : mk I 1 = 1 := rfl

/-- Negation in `NormalQuotientMN I` lifts negation in `R`. -/
@[simp] theorem mk_neg (I : MNHyperideal R m n) (x : R) : mk I (-x) = -mk I x := rfl

/-- $m$-ary hyperaddition in `NormalQuotientMN I` equals the image of `hadd` in `R`. -/
theorem hadd_mk (I : MNHyperideal R m n) (w : Fin m → R) :
    NaryHyperAdd.hadd (fun i ↦ mk I (w i)) = mk I '' NaryHyperAdd.hadd w :=
  QuotientMN.hadd_mk I w

/-- $n$-ary multiplication in `NormalQuotientMN I` lifts `nmul` in `R`. -/
theorem nmul_mk (I : MNHyperideal R m n) (w : Fin n → R) :
    NaryMul.nmul (fun i ↦ mk I (w i)) = mk I (NaryMul.nmul w) :=
  QuotientMN.nmul_mk I w

/-- Setwise class-hyperaddition formula `f/I(I^*[x_1],...,I^*[x_m]) = {I^*[z] | z ∈ f(I^*[x_i])}`
for `NormalQuotientMN I`. -/
theorem hadd_mk_eq_image_nhaddSet (I : MNHyperideal R m n) (x : Fin m → R) :
    NaryHyperAdd.hadd (fun i ↦ mk I (x i)) =
      mk I '' nhaddSet (fun i ↦ {y : R | cosetRel I (x i) y}) := by
  rw [hadd_mk]; ext q; simp only [Set.mem_image, mem_nhaddSet_iff, Set.mem_ofPred_eq]
  refine ⟨?_, ?_⟩
  · rintro ⟨z, hz, rfl⟩; exact ⟨z, ⟨x, fun i ↦ (cosetRel_equivalence I).refl (x i), hz⟩, rfl⟩
  · rintro ⟨z', ⟨w, hw, hzw⟩, rfl⟩
    rcases cosetRel_hadd_subset (fun i ↦ (cosetRel_equivalence I).symm (hw i)) hzw with
      ⟨z, hz, hz'z⟩
    exact ⟨z, hz, Quotient.sound ((cosetRel_equivalence I).symm hz'z)⟩

/-- Canonical surjective homomorphism `R → NormalQuotientMN I`. -/
def mkHom (I : MNHyperideal R m n) : KrasnerMNHom R (NormalQuotientMN I) m n :=
  QuotientMN.mkHom I

/-- Evaluation of `NormalQuotientMN.mkHom`. -/
@[simp, grind =] theorem mkHom_apply (I : MNHyperideal R m n) (x : R) : mkHom I x = mk I x := rfl

/-- `NormalQuotientMN.mkHom` preserves `1`. -/
theorem mkHom_one (I : MNHyperideal R m n) : mkHom I 1 = 1 := rfl

/-- `NormalQuotientMN.mkHom` is surjective. -/
theorem mkHom_surjective (I : MNHyperideal R m n) : Function.Surjective (mkHom I) :=
  mk_surjective I

/-- Image hyperideal `[J : I^*]` in `NormalQuotientMN I` for `I ≤ J`. -/
def mapIdeal (I J : MNHyperideal R m n) (hIJ : I ≤ J) : MNHyperideal (NormalQuotientMN I) m n :=
  QuotientMN.mapIdeal I J hIJ

/-- Membership in `NormalQuotientMN.mapIdeal I J hIJ` characterizes membership in `J`
when `I ≤ J`. -/
@[simp, grind =] theorem mem_mapIdeal_iff {I J : MNHyperideal R m n} (hIJ : I ≤ J) {x : R} :
    mk I x ∈ mapIdeal I J hIJ ↔ x ∈ J :=
  QuotientMN.mem_mapIdeal_iff hIJ

/-- Pulling back `NormalQuotientMN.mapIdeal I J hIJ` along `mkHom I` recovers `J`. -/
@[simp] theorem mapIdeal_comap {I J : MNHyperideal R m n} (hIJ : I ≤ J) :
    MNHyperideal.comap (mkHom I) (mapIdeal I J hIJ) = J :=
  QuotientMN.mapIdeal_comap hIJ

/-- For `I ≤ J`, `[J : I^*]` is disjoint from `[S : I^*]` iff `J` is disjoint from `S`. -/
theorem disjoint_mapIdeal_image_iff {I J : MNHyperideal R m n} (hIJ : I ≤ J) (S : Set R) :
    Disjoint (mapIdeal I J hIJ : Set (NormalQuotientMN I)) (mkHom I '' S) ↔
      Disjoint (J : Set R) S := by
  rw [Set.disjoint_left, Set.disjoint_left]
  refine ⟨fun h x hxJ hxS ↦ h ((mem_mapIdeal_iff hIJ).mpr hxJ) ⟨x, hxS, rfl⟩, ?_⟩
  rintro h _ hzJ ⟨s, hsS, rfl⟩
  exact h ((mem_mapIdeal_iff hIJ).mp hzJ) hsS

end NormalQuotientMN
end NormalQuotient

/-! ### Section 3: Krasner $(m,n)$-Hyperring of Fractions $S^{-1}R$ -/

section FracRel
variable {R : Type*}

/-- Fraction equivalence relation `(a₁, s₁) ≈ (a₂, s₂)` on `R × S`:
`∃ t ∈ S, binMul n t (binMul n a₁ s₂) = binMul n t (binMul n a₂ s₁)`. -/
def fracRel (n : ℕ) [NaryMul R n] [One R] {S : Set R} (p q : R × S) : Prop :=
  ∃ t ∈ S, NaryMul.binMul n t (NaryMul.binMul n p.1 q.2.1) =
    NaryMul.binMul n t (NaryMul.binMul n q.1 p.2.1)

/-- Definitional unfolding of `fracRel`. -/
lemma fracRel_def (n : ℕ) [NaryMul R n] [One R] {S : Set R} (p q : R × S) :
    fracRel n p q ↔ ∃ t ∈ S, NaryMul.binMul n t (NaryMul.binMul n p.1 q.2.1) =
      NaryMul.binMul n t (NaryMul.binMul n q.1 p.2.1) := Iff.rfl

end FracRel

section Localization
variable {R : Type*} {m n : ℕ} [CanonicalNaryHypergroup R m] [CommNarySemigroup R n] [One R]
  [instU : UnitalCommKrasnerMNHyperring R m n]
include instU

/-- Setoid on `R × S` for an $n$-ary multiplicative subset `S` containing `1`. -/
def fracSetoid {S : Set R} (hS : IsNaryMultiplicative n S) (h1 : (1 : R) ∈ S) :
    Setoid (R × S) where
  r := fracRel n
  iseqv :=
    { refl := fun _ ↦ ⟨1, h1, rfl⟩
      symm := fun ⟨t, ht, h⟩ ↦ ⟨t, ht, h.symm⟩
      trans := by
        let _ : CommMonoidWithZero R := UnitalCommKrasnerMNHyperring.binCommMonoidWithZero R m n
        rintro ⟨a₁, s₁⟩ ⟨a₂, s₂⟩ ⟨a₃, s₃⟩ ⟨t₁, ht₁, h12⟩ ⟨t₂, ht₂, h23⟩
        have h12' : t₁ * (a₁ * s₂.1) = t₁ * (a₂ * s₁.1) := h12
        have h23' : t₂ * (a₂ * s₃.1) = t₂ * (a₃ * s₂.1) := h23
        refine ⟨t₁ * (t₂ * s₂.1), hS.binMul_mem h1 ht₁ (hS.binMul_mem h1 ht₂ s₂.2), ?_⟩
        calc (t₁ * (t₂ * s₂.1)) * (a₁ * s₃.1)
            = (t₂ * s₃.1) * (t₁ * (a₁ * s₂.1)) := by ac_rfl
          _ = (t₂ * s₃.1) * (t₁ * (a₂ * s₁.1)) := by rw [h12']
          _ = (t₁ * s₁.1) * (t₂ * (a₂ * s₃.1)) := by ac_rfl
          _ = (t₁ * s₁.1) * (t₂ * (a₃ * s₂.1)) := by rw [h23']
          _ = (t₁ * (t₂ * s₂.1)) * (a₃ * s₁.1) := by ac_rfl }

end Localization

section LocalizationDef
variable (R : Type*) {n : ℕ}

/-- Krasner $(m,n)$-hyperring of fractions `S⁻¹R` at an $n$-ary multiplicative subset `S`
containing `1`. -/
def LocalizationMN (m : ℕ) [CanonicalNaryHypergroup R m] [CommNarySemigroup R n] [One R]
    [UnitalCommKrasnerMNHyperring R m n] {S : Set R} (hS : IsNaryMultiplicative n S)
    (h1 : (1 : R) ∈ S) : Type _ :=
  Quotient (fracSetoid (m := m) hS h1)

end LocalizationDef

section DenomHelpers
variable {R : Type*}

/-- Membership of a `Finset` product in an $n$-ary multiplicative subset containing `1`. -/
lemma finset_prod_mem {ι : Type*} (m n : ℕ) [CanonicalNaryHypergroup R m]
    [CommNarySemigroup R n] [One R] [UnitalCommKrasnerMNHyperring R m n] {S : Set R}
    (hS : IsNaryMultiplicative n S) (h1 : (1 : R) ∈ S) (s : Finset ι) (f : ι → R)
    (hf : ∀ j ∈ s, f j ∈ S) :
    @Finset.prod ι R (UnitalCommKrasnerMNHyperring.binCommMonoidWithZero R m n).toCommMonoid
      s f ∈ S := by
  classical
  let _ : CommMonoidWithZero R := UnitalCommKrasnerMNHyperring.binCommMonoidWithZero R m n
  induction s using Finset.induction_on with
  | empty => simpa using h1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact hS.binMul_mem h1 (hf a (Finset.mem_insert_self a s))
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Common denominator product `∏ j, (p j).2.1` for a family of fraction representatives. -/
def denomProd (m n : ℕ) [CanonicalNaryHypergroup R m] [CommNarySemigroup R n] [One R]
    [UnitalCommKrasnerMNHyperring R m n] {k : ℕ} {S : Set R} (p : Fin k → R × S) : R :=
  @Finset.prod (Fin k) R (UnitalCommKrasnerMNHyperring.binCommMonoidWithZero R m n).toCommMonoid
    Finset.univ (fun j ↦ (p j).2.1)

/-- The common denominator `denomProd m n p` lies in `S`. -/
lemma denomProd_mem (m n : ℕ) [CanonicalNaryHypergroup R m] [CommNarySemigroup R n]
    [One R] [UnitalCommKrasnerMNHyperring R m n] {k : ℕ} {S : Set R}
    (hS : IsNaryMultiplicative n S) (h1 : (1 : R) ∈ S) (p : Fin k → R × S) :
    denomProd m n p ∈ S :=
  finset_prod_mem m n hS h1 Finset.univ (fun j ↦ (p j).2.1) fun j _ ↦ (p j).2.2

/-- Product of all denominators in `p` except index `j`. -/
def denomErased (m n : ℕ) [CanonicalNaryHypergroup R m] [CommNarySemigroup R n] [One R]
    [UnitalCommKrasnerMNHyperring R m n] {k : ℕ} {S : Set R} (p : Fin k → R × S) (j : Fin k) : R :=
  @Finset.prod (Fin k) R (UnitalCommKrasnerMNHyperring.binCommMonoidWithZero R m n).toCommMonoid
    (Finset.univ.erase j) (fun r ↦ (p r).2.1)

/-- Numerators of `p` cleared to the common denominator `denomProd m n p`. -/
def clearedTuple (m n : ℕ) [CanonicalNaryHypergroup R m] [CommNarySemigroup R n] [One R]
    [UnitalCommKrasnerMNHyperring R m n] {k : ℕ} {S : Set R} (p : Fin k → R × S) : Fin k → R :=
  fun j ↦ NaryMul.binMul n (p j).1 (denomErased m n p j)

end DenomHelpers

section LocalizationOps
variable {R : Type*} {m n : ℕ} [CanonicalNaryHypergroup R m] [CommNarySemigroup R n] [One R]
  [instU : UnitalCommKrasnerMNHyperring R m n]
include instU

namespace LocalizationMN

/-- Fraction constructor `a / s` in `LocalizationMN R m hS h1`. -/
def mk {S : Set R} (hS : IsNaryMultiplicative n S) (h1 : (1 : R) ∈ S) (a : R) (s : S) :
    LocalizationMN R m hS h1 :=
  @Quotient.mk (R × S) (fracSetoid (m := m) hS h1) (a, s)

/-- Equality of fractions `mk hS h1 a₁ s₁ = mk hS h1 a₂ s₂` characterizes `fracRel`. -/
theorem mk_eq_mk_iff {S : Set R} (hS : IsNaryMultiplicative n S) (h1 : (1 : R) ∈ S)
    (a₁ a₂ : R) (s₁ s₂ : S) :
    mk (m := m) hS h1 a₁ s₁ = mk (m := m) hS h1 a₂ s₂ ↔
      ∃ t ∈ S, NaryMul.binMul n t (NaryMul.binMul n a₁ s₂.1) =
        NaryMul.binMul n t (NaryMul.binMul n a₂ s₁.1) :=
  Quotient.eq

private lemma mk_sound {S : Set R} {hS : IsNaryMultiplicative n S} {h1 : (1 : R) ∈ S}
    {a₁ a₂ : R} {s₁ s₂ : S} (h : fracRel n (a₁, s₁) (a₂, s₂)) :
    mk (m := m) hS h1 a₁ s₁ = mk (m := m) hS h1 a₂ s₂ :=
  @Quotient.sound (R × S) (fracSetoid (m := m) hS h1) (a₁, s₁) (a₂, s₂) h

private lemma mk_eq_of_one_mul {S : Set R} {hS : IsNaryMultiplicative n S} {h1 : (1 : R) ∈ S}
    {a₁ a₂ : R} {s₁ s₂ : S} (h : NaryMul.binMul n a₁ s₂.1 = NaryMul.binMul n a₂ s₁.1) :
    mk (m := m) hS h1 a₁ s₁ = mk (m := m) hS h1 a₂ s₂ :=
  mk_sound ⟨1, h1, congrArg (NaryMul.binMul n 1) h⟩

private def out {S : Set R} {hS : IsNaryMultiplicative n S} {h1 : (1 : R) ∈ S}
    (x : LocalizationMN R m hS h1) : R × S :=
  Quotient.out (s := fracSetoid hS h1) x

private lemma mk_out {S : Set R} {hS : IsNaryMultiplicative n S} {h1 : (1 : R) ∈ S}
    (x : LocalizationMN R m hS h1) : mk (m := m) hS h1 (out x).1 (out x).2 = x :=
  @Quotient.inductionOn (R × S) (fracSetoid (m := m) hS h1)
    (fun y : LocalizationMN R m hS h1 ↦ mk (m := m) hS h1 (out y).1 (out y).2 = y)
    x fun p ↦ mk_sound (@Quotient.mk_out (R × S) (fracSetoid (m := m) hS h1) p)

private lemma out_rel {S : Set R} {hS : IsNaryMultiplicative n S} {h1 : (1 : R) ∈ S}
    (a : R) (s : S) : fracRel n (out (mk (m := m) hS h1 a s)) (a, s) :=
  @Quotient.mk_out (R × S) (fracSetoid (m := m) hS h1) (a, s)

instance instZero {S : Set R} (hS : IsNaryMultiplicative n S) (h1 : (1 : R) ∈ S) :
    Zero (LocalizationMN R m hS h1) := ⟨mk hS h1 0 ⟨1, h1⟩⟩

instance instOne {S : Set R} (hS : IsNaryMultiplicative n S) (h1 : (1 : R) ∈ S) :
    One (LocalizationMN R m hS h1) := ⟨mk hS h1 1 ⟨1, h1⟩⟩

instance instNeg {S : Set R} (hS : IsNaryMultiplicative n S) (h1 : (1 : R) ∈ S) :
    Neg (LocalizationMN R m hS h1) :=
  ⟨@Quotient.lift (R × S) (LocalizationMN R m hS h1) (fracSetoid hS h1)
    (fun p ↦ mk hS h1 (-p.1) p.2) fun _ _ ⟨t, ht, h⟩ ↦
      @Quotient.sound (R × S) (fracSetoid (m := m) hS h1) _ _ ⟨t, ht, by
        simp only [UnitalCommKrasnerMNHyperring.neg_binMul (m := m),
          UnitalCommKrasnerMNHyperring.binMul_neg (m := m)]
        exact congrArg Neg.neg h⟩⟩

/-- `mk hS h1 0 ⟨1, h1⟩` equals `0` in `LocalizationMN R m hS h1`. -/
@[simp] theorem mk_zero {S : Set R} (hS : IsNaryMultiplicative n S) (h1 : (1 : R) ∈ S) :
    mk (m := m) hS h1 0 ⟨1, h1⟩ = 0 := rfl

/-- `mk hS h1 1 ⟨1, h1⟩` equals `1` in `LocalizationMN R m hS h1`. -/
@[simp] theorem mk_one {S : Set R} (hS : IsNaryMultiplicative n S) (h1 : (1 : R) ∈ S) :
    mk (m := m) hS h1 1 ⟨1, h1⟩ = 1 := rfl

/-- Negation of a fraction `-(a / s) = (-a) / s`. -/
@[simp] theorem neg_mk {S : Set R} (hS : IsNaryMultiplicative n S) (h1 : (1 : R) ∈ S)
    (a : R) (s : S) :
    -mk (m := m) hS h1 a s = mk (m := m) hS h1 (-a) s := rfl

/-- Any fraction with numerator `0` equals `0` in `LocalizationMN R m hS h1`. -/
theorem mk_zero_denom {S : Set R} (hS : IsNaryMultiplicative n S) (h1 : (1 : R) ∈ S) (s : S) :
    mk (m := m) hS h1 0 s = 0 :=
  mk_eq_of_one_mul (by simp [UnitalCommKrasnerMNHyperring.zero_binMul (m := m)])

/-- Raw $m$-ary hyperaddition of fraction representatives via clearing denominators. -/
def rawHadd {S : Set R} (hS : IsNaryMultiplicative n S) (h1 : (1 : R) ∈ S)
    (p : Fin m → R × S) : Set (LocalizationMN R m hS h1) :=
  (fun z ↦ mk (m := m) hS h1 z ⟨denomProd m n p, denomProd_mem m n hS h1 p⟩) ''
    NaryHyperAdd.hadd (clearedTuple m n p)

private lemma rawHadd_congr {S : Set R} (hS : IsNaryMultiplicative n S) (h1 : (1 : R) ∈ S)
    {p q : Fin m → R × S} (hpq : ∀ j, fracRel n (p j) (q j)) :
    rawHadd hS h1 p = rawHadd hS h1 q := by
  let _ : CommMonoidWithZero R := UnitalCommKrasnerMNHyperring.binCommMonoidWithZero R m n
  choose t ht using hpq
  let T : R := ∏ j : Fin m, t j
  have hT : T ∈ S := finset_prod_mem m n hS h1 Finset.univ t fun j _ ↦ (ht j).1
  have hscaled : (fun j : Fin m ↦ NaryMul.binMul n (T * denomProd m n q) (clearedTuple m n p j)) =
      fun j : Fin m ↦ NaryMul.binMul n (T * denomProd m n p) (clearedTuple m n q j) := by
    ext j
    change (T * denomProd m n q) * ((p j).1 * denomErased m n p j) =
      (T * denomProd m n p) * ((q j).1 * denomErased m n q j)
    have hTs : T = t j * ∏ r ∈ Finset.univ.erase j, t r :=
      (Finset.mul_prod_erase Finset.univ t (Finset.mem_univ j)).symm
    have hDp : denomProd m n p = (p j).2.1 * denomErased m n p j :=
      (Finset.mul_prod_erase Finset.univ (fun r ↦ (p r).2.1) (Finset.mem_univ j)).symm
    have hDq : denomProd m n q = (q j).2.1 * denomErased m n q j :=
      (Finset.mul_prod_erase Finset.univ (fun r ↦ (q r).2.1) (Finset.mem_univ j)).symm
    calc (T * denomProd m n q) * ((p j).1 * denomErased m n p j)
        = ((∏ r ∈ Finset.univ.erase j, t r) * denomErased m n p j *
            denomErased m n q j) * (t j * ((p j).1 * (q j).2.1)) := by
          rw [hTs, hDq]; ac_rfl
      _ = ((∏ r ∈ Finset.univ.erase j, t r) * denomErased m n p j *
            denomErased m n q j) * (t j * ((q j).1 * (p j).2.1)) := by
          have htj : t j * ((p j).1 * (q j).2.1) = t j * ((q j).1 * (p j).2.1) := (ht j).2
          rw [htj]
      _ = (T * denomProd m n p) * ((q j).1 * denomErased m n q j) := by
          rw [hTs, hDp]; ac_rfl
  have himg : (NaryMul.binMul n (T * denomProd m n q) ·) ''
        NaryHyperAdd.hadd (clearedTuple m n p) =
      (NaryMul.binMul n (T * denomProd m n p) ·) ''
        NaryHyperAdd.hadd (clearedTuple m n q) := by
    rw [UnitalCommKrasnerMNHyperring.image_binMul_hadd (m := m), hscaled,
      ← UnitalCommKrasnerMNHyperring.image_binMul_hadd (m := m)]
  ext u; simp only [rawHadd, Set.mem_image]
  refine ⟨?_, ?_⟩
  · rintro ⟨z₁, hz₁, rfl⟩
    have hmem : NaryMul.binMul n (T * denomProd m n q) z₁ ∈
        (NaryMul.binMul n (T * denomProd m n p) ·) '' NaryHyperAdd.hadd (clearedTuple m n q) :=
      himg ▸ ⟨z₁, hz₁, rfl⟩
    rcases hmem with ⟨z₂, hz₂, hzeq⟩
    have hzeq' : (T * denomProd m n p) * z₂ = (T * denomProd m n q) * z₁ := hzeq
    refine ⟨z₂, hz₂, mk_sound ⟨T, hT, ?_⟩⟩
    change T * (z₂ * denomProd m n p) = T * (z₁ * denomProd m n q)
    calc T * (z₂ * denomProd m n p) = (T * denomProd m n p) * z₂ := by ac_rfl
      _ = (T * denomProd m n q) * z₁ := hzeq'
      _ = T * (z₁ * denomProd m n q) := by ac_rfl
  · rintro ⟨z₂, hz₂, rfl⟩
    have hmem : NaryMul.binMul n (T * denomProd m n p) z₂ ∈
        (NaryMul.binMul n (T * denomProd m n q) ·) '' NaryHyperAdd.hadd (clearedTuple m n p) :=
      himg.symm ▸ ⟨z₂, hz₂, rfl⟩
    rcases hmem with ⟨z₁, hz₁, hzeq⟩
    have hzeq' : (T * denomProd m n q) * z₁ = (T * denomProd m n p) * z₂ := hzeq
    refine ⟨z₁, hz₁, mk_sound ⟨T, hT, ?_⟩⟩
    change T * (z₁ * denomProd m n q) = T * (z₂ * denomProd m n p)
    calc T * (z₁ * denomProd m n q) = (T * denomProd m n q) * z₁ := by ac_rfl
      _ = (T * denomProd m n p) * z₂ := hzeq'
      _ = T * (z₂ * denomProd m n p) := by ac_rfl

instance instNaryHyperAdd {S : Set R} (hS : IsNaryMultiplicative n S) (h1 : (1 : R) ∈ S) :
    NaryHyperAdd (LocalizationMN R m hS h1) m where
  hadd v := rawHadd hS h1 fun j ↦ Quotient.out (s := fracSetoid hS h1) (v j)

/-- $m$-ary hyperaddition of fractions in `LocalizationMN R m hS h1` computes via clearing
denominators. -/
theorem hadd_mk {S : Set R} (hS : IsNaryMultiplicative n S) (h1 : (1 : R) ∈ S)
    (p : Fin m → R × S) :
    NaryHyperAdd.hadd (fun j ↦ mk (m := m) hS h1 (p j).1 (p j).2) = rawHadd hS h1 p :=
  rawHadd_congr hS h1 fun j ↦ out_rel (p j).1 (p j).2

/-- $m$-ary hyperaddition of fractions with a common denominator `s : S` lifts `hadd` in `R`. -/
theorem hadd_mk_same_denom {S : Set R} (hS : IsNaryMultiplicative n S) (h1 : (1 : R) ∈ S)
    (a : Fin m → R) (s : S) :
    NaryHyperAdd.hadd (fun j ↦ mk (m := m) hS h1 (a j) s) =
      (fun z ↦ mk (m := m) hS h1 z s) '' NaryHyperAdd.hadd a := by
  let _ : CommMonoidWithZero R := UnitalCommKrasnerMNHyperring.binCommMonoidWithZero R m n
  let p : Fin m → R × S := fun j ↦ (a j, s)
  rw [hadd_mk hS h1 p]
  let E : R := NaryMul.binPow n s.1 (m - 1)
  have herase : ∀ j : Fin m, denomErased m n p j = E := fun j ↦ by
    have hpow : ∀ t : Finset (Fin m), (∏ _ ∈ t, s.1) = NaryMul.binPow n s.1 t.card := fun t ↦ by
      induction t using Finset.induction_on with
      | empty => simp
      | insert r t hr ih =>
        rw [Finset.prod_insert hr, Finset.card_insert_of_notMem hr, ih, NaryMul.binPow_succ,
          UnitalCommKrasnerMNHyperring.binMul_comm (m := m)]; rfl
    have huniv : (Finset.univ : Finset (Fin m)).card = m := by
      have h : (Finset.univ : Finset (Fin m)) =
          (Finset.range m).attach.image fun i ↦ ⟨i.1, Finset.mem_range.mp i.2⟩ := by
        ext x; simp only [Finset.mem_univ, Finset.mem_image, Finset.mem_attach, true_and,
          Subtype.exists, Finset.mem_range, true_iff]
        exact ⟨x.1, x.isLt, rfl⟩
      rw [h, Finset.card_image_of_injective _ fun _ _ hab ↦ Subtype.ext (congrArg Fin.val hab),
        Finset.card_attach, Finset.card_range]
    change (∏ _ ∈ Finset.univ.erase j, s.1) = NaryMul.binPow n s.1 (m - 1)
    rw [hpow, Finset.card_erase_of_mem (Finset.mem_univ j), huniv]
  have hcl : clearedTuple m n p = fun j ↦ NaryMul.binMul n E (a j) := by
    ext j; change a j * denomErased m n p j = E * a j; rw [herase j, mul_comm]
  have hD : denomProd m n p = s.1 * E := by
    let j₀ : Fin m := ⟨0, lt_of_lt_of_le (by decide)
      (CanonicalNaryHypergroup.two_le_m (H := R) (m := m))⟩
    have hsp : denomProd m n p = (p j₀).2.1 * denomErased m n p j₀ :=
      (Finset.mul_prod_erase Finset.univ (fun r ↦ (p r).2.1) (Finset.mem_univ j₀)).symm
    rw [hsp, herase j₀]
  ext u
  simp only [rawHadd, hcl, ← UnitalCommKrasnerMNHyperring.image_binMul_hadd (m := m),
    Set.mem_image]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨z₀, hz₀, rfl⟩, rfl⟩
    exact ⟨z₀, hz₀, mk_eq_of_one_mul
      (by change z₀ * denomProd m n p = (E * z₀) * s.1; rw [hD]; ac_rfl)⟩
  · rintro ⟨z₀, hz₀, rfl⟩
    refine ⟨NaryMul.binMul n E z₀, ⟨z₀, hz₀, rfl⟩, mk_eq_of_one_mul
      (by change (E * z₀) * s.1 = z₀ * denomProd m n p; rw [hD]; ac_rfl)⟩

private lemma exists_common_denom {k : ℕ} {S : Set R} (hS : IsNaryMultiplicative n S)
    (h1 : (1 : R) ∈ S) (v : Fin k → LocalizationMN R m hS h1) :
    ∃ (a : Fin k → R) (s : S), v = fun j ↦ mk (m := m) hS h1 (a j) s := by
  let _ : CommMonoidWithZero R := UnitalCommKrasnerMNHyperring.binCommMonoidWithZero R m n
  let p : Fin k → R × S := fun j ↦ out (v j)
  refine ⟨clearedTuple m n p, ⟨denomProd m n p, denomProd_mem m n hS h1 p⟩, funext fun j ↦ ?_⟩
  rw [← mk_out (v j)]
  have hsp : denomProd m n p = (p j).2.1 * denomErased m n p j :=
    (Finset.mul_prod_erase Finset.univ (fun r ↦ (p r).2.1) (Finset.mem_univ j)).symm
  exact mk_eq_of_one_mul (by
    change (p j).1 * denomProd m n p = ((p j).1 * denomErased m n p j) * (p j).2.1
    rw [hsp]; ac_rfl)

instance instCanonicalNaryHypergroup {S : Set R} (hS : IsNaryMultiplicative n S)
    (h1 : (1 : R) ∈ S) : CanonicalNaryHypergroup (LocalizationMN R m hS h1) m where
  toZero := instZero hS h1
  toNeg := instNeg hS h1
  toNaryHyperAdd := instNaryHyperAdd hS h1
  hadd_total v := by
    obtain ⟨a, s, rfl⟩ := exists_common_denom hS h1 v
    obtain ⟨z, hz⟩ := CanonicalNaryHypergroup.hadd_nonempty a
    rw [hadd_mk_same_denom]; exact ⟨mk hS h1 z s, z, hz, rfl⟩
  hadd_assoc i j v := by
    obtain ⟨a, s, rfl⟩ := exists_common_denom hS h1 v
    have hnest : ∀ k : Fin m,
        NaryHyperop.nestAt (NaryHyperAdd.hadd (H := LocalizationMN R m hS h1)) k
            (fun t ↦ mk (m := m) hS h1 (a t) s) =
          (fun z ↦ mk (m := m) hS h1 z s) ''
            NaryHyperop.nestAt (NaryHyperAdd.hadd (H := R)) k a := by
      intro k; ext u; simp only [NaryHyperop.mem_nestAt_iff, Set.mem_image]
      have hsl : NaryHyperop.slice m k (fun t ↦ mk (m := m) hS h1 (a t) s) =
          fun r ↦ mk (m := m) hS h1 (NaryHyperop.slice m k a r) s := rfl
      rw [hsl, hadd_mk_same_denom]
      refine ⟨?_, ?_⟩
      · rintro ⟨_, ⟨y₀, hy₀, rfl⟩, hu⟩
        rw [← map_splice (fun z ↦ mk (m := m) hS h1 z s), hadd_mk_same_denom] at hu
        rcases hu with ⟨z₀, hz₀, rfl⟩; exact ⟨z₀, ⟨y₀, hy₀, hz₀⟩, rfl⟩
      · rintro ⟨z₀, ⟨y₀, hy₀, hz₀⟩, rfl⟩
        exact ⟨mk hS h1 y₀ s, ⟨y₀, hy₀, rfl⟩,
          by
            rw [← map_splice (fun z ↦ mk (m := m) hS h1 z s), hadd_mk_same_denom]
            exact ⟨z₀, hz₀, rfl⟩⟩
    rw [hnest i, hnest j, NarySemihypergroup.hadd_assoc (H := R) i j a]
  hadd_quasi a b i := by
    let w : Fin (m + 1) → LocalizationMN R m hS h1 :=
      fun k ↦ if hk : k.1 < m then a ⟨k.1, hk⟩ else b
    obtain ⟨c, s, hw⟩ := exists_common_denom hS h1 w
    let a₀ : Fin m → R := fun j ↦ c ⟨j.1, by omega⟩
    have ha : a = fun j ↦ mk (m := m) hS h1 (a₀ j) s := by
      ext j; simpa [w, j.isLt, a₀] using congrFun hw ⟨j.1, by omega⟩
    have hb : b = mk (m := m) hS h1 (c ⟨m, by omega⟩) s := by
      simpa [w] using congrFun hw ⟨m, by omega⟩
    obtain ⟨x₀, hx₀⟩ := NaryHypergroup.hadd_quasi a₀ (c ⟨m, by omega⟩) i
    refine ⟨mk hS h1 x₀ s, ?_⟩
    rw [hb, ha, ← map_update (fun z ↦ mk (m := m) hS h1 z s), hadd_mk_same_denom]
    exact ⟨c ⟨m, by omega⟩, hx₀, rfl⟩
  two_le_m := CanonicalNaryHypergroup.two_le_m (H := R) (m := m)
  hadd_comm σ v := by
    obtain ⟨a, s, rfl⟩ := exists_common_denom hS h1 v
    have hcomp : (fun i ↦ mk (m := m) hS h1 (a i) s) ∘ σ =
        fun i ↦ mk (m := m) hS h1 ((a ∘ σ) i) s := rfl
    rw [hcomp, hadd_mk_same_denom, hadd_mk_same_denom, CanonicalNaryHypergroup.hadd_perm σ a]
  zero_scalar i x := by
    rw [← mk_out x]; let p := out x
    rw [← mk_zero_denom hS h1 p.2, ← map_constWith (fun z ↦ mk (m := m) hS h1 z p.2),
      hadd_mk_same_denom, CanonicalNaryHypergroup.hadd_constWith_zero, Set.image_singleton]
  zero_mem_hadd_neg x := by
    rw [← mk_out x]; let p := out x
    rw [← mk_zero_denom hS h1 p.2, neg_mk, ← map_pairConst (fun z ↦ mk (m := m) hS h1 z p.2),
      hadd_mk_same_denom]
    exact ⟨0, CanonicalNaryHypergroup.zero_mem_hadd_neg p.1, rfl⟩
  neg_unique x y hy := by
    obtain ⟨c, s, hw⟩ := exists_common_denom hS h1 (![x, y] : Fin 2 → LocalizationMN R m hS h1)
    have hx : x = mk (m := m) hS h1 (c 0) s := congrFun hw 0
    have hy' : y = mk (m := m) hS h1 (c 1) s := congrFun hw 1
    rw [hx, hy', ← mk_zero_denom hS h1 s, ← map_pairConst (fun z ↦ mk (m := m) hS h1 z s),
      hadd_mk_same_denom] at hy
    rcases hy with ⟨z₀, hz₀, hz0⟩
    rcases @Quotient.exact (R × S) (fracSetoid (m := m) hS h1) _ _ hz0 with ⟨t, ht, htz⟩
    simp only [UnitalCommKrasnerMNHyperring.zero_binMul (m := m),
      UnitalCommKrasnerMNHyperring.binMul_zero (m := m)] at htz
    let _ : CommMonoidWithZero R := UnitalCommKrasnerMNHyperring.binCommMonoidWithZero R m n
    have h0mem : (0 : R) ∈ NaryHyperAdd.binHadd m (NaryMul.binMul n (t * s.1) (c 0))
        (NaryMul.binMul n (t * s.1) (c 1)) := by
      rw [← UnitalCommKrasnerMNHyperring.image_binMul_binHadd (m := m)]
      refine ⟨z₀, hz₀, ?_⟩
      change (t * s.1) * z₀ = 0
      calc (t * s.1) * z₀ = t * (z₀ * s.1) := by ac_rfl
        _ = 0 := htz
    have hneg : NaryMul.binMul n (t * s.1) (c 1) = -(NaryMul.binMul n (t * s.1) (c 0)) :=
      CanonicalNaryHypergroup.neg_unique _ _ h0mem
    rw [← UnitalCommKrasnerMNHyperring.binMul_neg (m := m)] at hneg
    rw [hx, hy', neg_mk]
    refine mk_sound ⟨t, ht, ?_⟩
    change t * (c 1 * s.1) = t * (-c 0 * s.1)
    calc t * (c 1 * s.1) = (t * s.1) * c 1 := by ac_rfl
      _ = (t * s.1) * -c 0 := hneg
      _ = t * (-c 0 * s.1) := by ac_rfl
  hadd_rev x v i hx := by
    let w : Fin (m + 1) → LocalizationMN R m hS h1 :=
      fun k ↦ if hk : k.1 < m then v ⟨k.1, hk⟩ else x
    obtain ⟨c, s, hw⟩ := exists_common_denom hS h1 w
    let a₀ : Fin m → R := fun j ↦ c ⟨j.1, by omega⟩
    have hv : v = fun j ↦ mk (m := m) hS h1 (a₀ j) s := by
      ext j; simpa [w, j.isLt, a₀] using congrFun hw ⟨j.1, by omega⟩
    have hx' : x = mk (m := m) hS h1 (c ⟨m, by omega⟩) s := by
      simpa [w] using congrFun hw ⟨m, by omega⟩
    rw [hv, hx', hadd_mk_same_denom] at hx; rcases hx with ⟨x₁, hx₁, hx₁₀⟩
    have hx₁₀' : mk (m := m) hS h1 x₁ s = mk (m := m) hS h1 (c ⟨m, by omega⟩) s := hx₁₀
    have hx_eq : x = mk (m := m) hS h1 x₁ s := hx'.trans hx₁₀'.symm
    have hupd : Function.update (fun j ↦ -(mk (m := m) hS h1 (a₀ j) s)) i
          (mk (m := m) hS h1 x₁ s) =
        fun j ↦ mk (m := m) hS h1 (Function.update (fun k ↦ -(a₀ k)) i x₁ j) s := by
      simp [neg_mk, ← map_update (fun z ↦ mk (m := m) hS h1 z s)]
    rw [hv, hx_eq]
    dsimp only
    rw [hupd, hadd_mk_same_denom]
    exact ⟨a₀ i, CanonicalNaryHypergroup.hadd_rev x₁ a₀ i hx₁, rfl⟩

instance instNaryMul {S : Set R} (hS : IsNaryMultiplicative n S) (h1 : (1 : R) ∈ S) :
    NaryMul (LocalizationMN R m hS h1) n where
  nmul x := mk hS h1 (NaryMul.nmul fun j ↦ (Quotient.out (s := fracSetoid hS h1) (x j)).1)
    ⟨NaryMul.nmul fun j ↦ (Quotient.out (s := fracSetoid hS h1) (x j)).2.1,
      hS.nmul_mem fun j ↦ (Quotient.out (s := fracSetoid hS h1) (x j)).2.2⟩

/-- $n$-ary multiplication of fractions in `LocalizationMN R m hS h1` multiplies numerators and
denominators componentwise. -/
theorem nmul_mk {S : Set R} (hS : IsNaryMultiplicative n S) (h1 : (1 : R) ∈ S)
    (p : Fin n → R × S) :
    NaryMul.nmul (fun j ↦ mk (m := m) hS h1 (p j).1 (p j).2) =
      mk (m := m) hS h1 (NaryMul.nmul fun j ↦ (p j).1)
        ⟨NaryMul.nmul fun j ↦ (p j).2.1, hS.nmul_mem fun j ↦ (p j).2.2⟩ := by
  let _ : CommMonoidWithZero R := UnitalCommKrasnerMNHyperring.binCommMonoidWithZero R m n
  let q : Fin n → R × S := fun j ↦ out (mk (m := m) hS h1 (p j).1 (p j).2)
  choose t ht using fun j ↦ out_rel (m := m) (hS := hS) (h1 := h1) (p j).1 (p j).2
  refine mk_sound ⟨∏ j : Fin n, t j, finset_prod_mem m n hS h1 Finset.univ t fun j _ ↦ (ht j).1, ?_⟩
  change (∏ j : Fin n, t j) *
      (NaryMul.nmul (fun j ↦ (q j).1) * NaryMul.nmul (fun j ↦ (p j).2.1)) =
    (∏ j : Fin n, t j) *
      (NaryMul.nmul (fun j ↦ (p j).1) * NaryMul.nmul (fun j ↦ (q j).2.1))
  simp only [UnitalCommKrasnerMNHyperring.nmul_eq_prod (m := m)]
  change (∏ j : Fin n, t j) * ((∏ j : Fin n, (q j).1) * (∏ j : Fin n, (p j).2.1)) =
    (∏ j : Fin n, t j) * ((∏ j : Fin n, (p j).1) * (∏ j : Fin n, (q j).2.1))
  calc (∏ j : Fin n, t j) * ((∏ j : Fin n, (q j).1) * (∏ j : Fin n, (p j).2.1))
      = ∏ j : Fin n, (t j * ((q j).1 * (p j).2.1)) := by simp only [Finset.prod_mul_distrib]
    _ = ∏ j : Fin n, (t j * ((p j).1 * (q j).2.1)) := Finset.prod_congr rfl fun j _ ↦ (ht j).2
    _ = (∏ j : Fin n, t j) * ((∏ j : Fin n, (p j).1) * (∏ j : Fin n, (q j).2.1)) := by
          simp only [Finset.prod_mul_distrib]

/-- Induced binary multiplication of fractions `(a / s) ⋆ (b / t) = (a ⋆ b) / (s ⋆ t)`. -/
@[simp] theorem binMul_mk {S : Set R} (hS : IsNaryMultiplicative n S) (h1 : (1 : R) ∈ S)
    (a b : R) (s t : S) :
    NaryMul.binMul n (mk (m := m) hS h1 a s) (mk (m := m) hS h1 b t) =
      mk (m := m) hS h1 (NaryMul.binMul n a b)
        ⟨NaryMul.binMul n s.1 t.1, hS.binMul_mem h1 s.2 t.2⟩ := by
  let p : Fin n → R × S := fun j ↦ (pairConst n a b 1 j, pairConst n s t ⟨1, h1⟩ j)
  have hpc : pairConst (α := LocalizationMN R m hS h1) n
      (mk (m := m) hS h1 a s) (mk (m := m) hS h1 b t) 1 =
      fun j ↦ mk (m := m) hS h1 (p j).1 (p j).2 := by
    ext j; simp only [p, pairConst_apply]; split_ifs <;> rfl
  rw [NaryMul.binMul_def, hpc, nmul_mk]
  congr 1; apply Subtype.ext
  simp only [p, NaryMul.binMul_def]; congr 1
  ext j; simp only [pairConst_apply]; split_ifs <;> rfl

instance instCommNarySemigroup {S : Set R} (hS : IsNaryMultiplicative n S) (h1 : (1 : R) ∈ S) :
    CommNarySemigroup (LocalizationMN R m hS h1) n where
  toNaryMul := instNaryMul hS h1
  nmul_assoc i j v := by
    let p : Fin (n + (n - 1)) → R × S := fun t ↦ out (v t)
    let p₁ : Fin (n + (n - 1)) → R := fun t ↦ (p t).1
    let p₂ : Fin (n + (n - 1)) → S := fun t ↦ (p t).2
    have hv : v = fun t ↦ mk (m := m) hS h1 (p₁ t) (p₂ t) :=
      funext fun t ↦ (mk_out (v t)).symm
    have hnest : ∀ k : Fin n,
        NaryMulop.nestAt (NaryMul.nmul (R := LocalizationMN R m hS h1)) k
            (fun t ↦ mk (m := m) hS h1 (p₁ t) (p₂ t)) =
          mk (m := m) hS h1 (NaryMulop.nestAt (NaryMul.nmul (R := R)) k p₁)
            ⟨NaryMulop.nestAt (NaryMul.nmul (R := R)) k fun t ↦ (p₂ t).1,
              hS.nmul_mem fun r ↦ by
                let y₂ : S := ⟨NaryMul.nmul fun s ↦ (NaryHyperop.slice n k p₂ s).1,
                  hS.nmul_mem fun u ↦ (NaryHyperop.slice n k p₂ u).2⟩
                have hsp : (NaryHyperop.splice n k (fun t ↦ (p₂ t).1)
                    (NaryMul.nmul (NaryHyperop.slice n k fun t ↦ (p₂ t).1)) r) =
                    (NaryHyperop.splice (H := S) n k p₂ y₂ r).1 := by
                  simp only [NaryHyperop.splice_def]; split_ifs <;> rfl
                rw [hsp]; exact (NaryHyperop.splice (H := S) n k p₂ y₂ r).2⟩ := by
      intro k; simp only [NaryMulop.nestAt_def]
      let q : Fin n → R × S :=
        fun r ↦ (NaryHyperop.slice n k p₁ r, NaryHyperop.slice n k p₂ r)
      have hsl : NaryHyperop.slice n k (fun t ↦ mk (m := m) hS h1 (p₁ t) (p₂ t)) =
          fun r ↦ mk (m := m) hS h1 (q r).1 (q r).2 := rfl
      rw [hsl, nmul_mk]
      let y₁ : R := NaryMul.nmul (NaryHyperop.slice n k p₁)
      let y₂ : S := ⟨NaryMul.nmul fun r ↦ (NaryHyperop.slice n k p₂ r).1,
        hS.nmul_mem fun r ↦ (NaryHyperop.slice n k p₂ r).2⟩
      let w : Fin n → R × S := fun r ↦
        (NaryHyperop.splice n k p₁ y₁ r, NaryHyperop.splice n k p₂ y₂ r)
      have hsp : NaryHyperop.splice (H := LocalizationMN R m hS h1) n k
          (fun t ↦ mk (m := m) hS h1 (p₁ t) (p₂ t)) (mk (m := m) hS h1 y₁ y₂) =
          fun r ↦ mk (m := m) hS h1 (w r).1 (w r).2 := by
        ext r; simp only [w, NaryHyperop.splice_def]; split_ifs <;> rfl
      have hdm : (NaryMul.nmul fun j ↦ (q j).2.1) = y₂.1 := rfl
      change NaryMul.nmul (NaryHyperop.splice n k (fun t ↦ mk (m := m) hS h1 (p₁ t) (p₂ t))
          (mk (m := m) hS h1 (NaryMul.nmul fun j ↦ (q j).1)
            ⟨NaryMul.nmul fun j ↦ (q j).2.1, _⟩)) = _
      have hmk_eq : mk (m := m) hS h1 (NaryMul.nmul fun j ↦ (q j).1)
          ⟨NaryMul.nmul fun j ↦ (q j).2.1, hS.nmul_mem fun j ↦ (q j).2.2⟩ =
          mk (m := m) hS h1 y₁ y₂ := rfl
      rw [hmk_eq, hsp, nmul_mk]
      congr 1; apply Subtype.ext
      change NaryMul.nmul (fun r ↦ (w r).2.1) = _
      congr 1; ext r; simp only [w, NaryHyperop.splice_def]; split_ifs <;> rfl
    rw [hv, hnest i, hnest j]
    congr 1
    · exact NarySemigroup.nmul_assoc (R := R) i j p₁
    · exact Subtype.ext (NarySemigroup.nmul_assoc (R := R) i j fun t ↦ (p₂ t).1)
  nmul_comm σ x := by
    let p : Fin n → R × S := fun t ↦ out (x t)
    have hx : x = fun t ↦ mk (m := m) hS h1 (p t).1 (p t).2 := funext fun t ↦ (mk_out (x t)).symm
    have hcomp : (fun t ↦ mk (m := m) hS h1 (p t).1 (p t).2) ∘ σ =
        fun t ↦ mk (m := m) hS h1 ((p ∘ σ) t).1 ((p ∘ σ) t).2 := rfl
    rw [hx, hcomp, nmul_mk, nmul_mk]
    congr 1
    · exact CommNarySemigroup.nmul_comm (R := R) σ (fun t ↦ (p t).1)
    · exact Subtype.ext (CommNarySemigroup.nmul_comm (R := R) σ (fun t ↦ (p t).2.1))

instance instUnitalCommKrasnerMNHyperring {S : Set R} (hS : IsNaryMultiplicative n S)
    (h1 : (1 : R) ∈ S) : UnitalCommKrasnerMNHyperring (LocalizationMN R m hS h1) m n where
  one_le_n := KrasnerMNHyperring.one_le_n (R := R) (m := m) (n := n)
  two_le_n := UnitalCommKrasnerMNHyperring.two_le_n (R := R) (m := m) (n := n)
  nmul_hadd a i x := by
    obtain ⟨a₀, sa, rfl⟩ := exists_common_denom hS h1 a
    obtain ⟨x₀, sx, rfl⟩ := exists_common_denom hS h1 x
    let D : S := ⟨NaryMul.nmul (Function.update (fun _ : Fin n ↦ sa.1) i sx.1),
      hS.nmul_mem fun j ↦ by by_cases hj : j = i <;> simp [hj, sa.2, sx.2]⟩
    have hupd_nmul : ∀ y₀ : R,
        NaryMul.nmul (Function.update (fun j ↦ mk (m := m) hS h1 (a₀ j) sa) i
            (mk (m := m) hS h1 y₀ sx)) =
          mk (m := m) hS h1 (NaryMul.nmul (Function.update a₀ i y₀)) D := by
      intro y₀
      let q : Fin n → R × S :=
        fun j ↦ (Function.update a₀ i y₀ j, Function.update (fun _ : Fin n ↦ sa) i sx j)
      have hupd : Function.update (fun j ↦ mk (m := m) hS h1 (a₀ j) sa) i
            (mk (m := m) hS h1 y₀ sx) =
          fun j ↦ mk (m := m) hS h1 (q j).1 (q j).2 := by
        ext j; by_cases hj : j = i <;> simp [q, hj]
      rw [hupd, nmul_mk (m := m)]
      congr 1; apply Subtype.ext
      dsimp only [D, q]; congr 1; ext j; by_cases hj : j = i <;> simp [hj]
    rw [hadd_mk_same_denom]
    have hlhs : NaryMulop.nmulAt (NaryMul.nmul (R := LocalizationMN R m hS h1))
        (fun j ↦ mk hS h1 (a₀ j) sa) i ((fun y₀ ↦ mk hS h1 y₀ sx) '' NaryHyperAdd.hadd x₀) =
        (fun z₀ ↦ mk hS h1 z₀ D) ''
          NaryMulop.nmulAt (NaryMul.nmul (R := R)) a₀ i (NaryHyperAdd.hadd x₀) := by
      ext u; simp only [NaryMulop.mem_nmulAt_iff, Set.mem_image]
      exact ⟨by rintro ⟨_, ⟨y₀, hy₀, rfl⟩, rfl⟩; rw [hupd_nmul]; exact ⟨_, ⟨y₀, hy₀, rfl⟩, rfl⟩,
        by rintro ⟨_, ⟨y₀, hy₀, rfl⟩, rfl⟩; exact ⟨mk hS h1 y₀ sx, ⟨y₀, hy₀, rfl⟩, hupd_nmul y₀⟩⟩
    have hrhs : (fun k ↦ NaryMul.nmul
        (Function.update (fun j ↦ mk hS h1 (a₀ j) sa) i (mk hS h1 (x₀ k) sx))) =
        fun k ↦ mk hS h1 (NaryMul.nmul (Function.update a₀ i (x₀ k))) D :=
      funext fun k ↦ hupd_nmul (x₀ k)
    rw [hlhs, hrhs, hadd_mk_same_denom,
      KrasnerMNHyperring.nmul_hadd (R := R) (m := m) (n := n) a₀ i x₀]
  zero_nmul x i := by
    let p : Fin n → R × S := fun j ↦ out (x j)
    have hx : x = fun j ↦ mk hS h1 (p j).1 (p j).2 := funext fun j ↦ (mk_out (x j)).symm
    let q : Fin n → R × S :=
      fun j ↦ (Function.update (fun r ↦ (p r).1) i 0 j,
        Function.update (fun r ↦ (p r).2) i ⟨1, h1⟩ j)
    have hupd : Function.update x i 0 = fun j ↦ mk (m := m) hS h1 (q j).1 (q j).2 := by
      ext j; by_cases hj : j = i <;> simp [hx, q, hj]
    rw [hupd, nmul_mk, KrasnerMNHyperring.zero_nmul (R := R) (m := m) (n := n) _ i]
    exact mk_zero_denom hS h1 _
  nmul_one i x := by
    rw [← mk_out x]; let p := out x
    let q : Fin n → R × S :=
      fun j ↦ (constWith n (1 : R) i p.1 j, constWith n (⟨1, h1⟩ : S) i p.2 j)
    have hcw : constWith n (1 : LocalizationMN R m hS h1) i (mk hS h1 p.1 p.2) =
        fun j ↦ mk (m := m) hS h1 (q j).1 (q j).2 := by
      ext j; by_cases hj : j = i <;> simp [q, hj]
    rw [hcw, nmul_mk]
    congr 1
    · exact UnitalCommKrasnerMNHyperring.nmul_one (R := R) (m := m) (n := n) i p.1
    · refine Subtype.ext ?_
      change NaryMul.nmul (fun j ↦ (q j).2.1) = p.2.1
      have hq2 : (fun j ↦ (q j).2.1) = constWith n 1 i p.2.1 := by
        ext j; by_cases hj : j = i <;> simp [q, hj]
      rw [hq2]
      exact UnitalCommKrasnerMNHyperring.nmul_one (R := R) (m := m) (n := n) i p.2.1

/-- Canonical localization homomorphism `R → LocalizationMN R m hS h1` sending `a ↦ a / 1`. -/
def mkHom {S : Set R} (hS : IsNaryMultiplicative n S) (h1 : (1 : R) ∈ S) :
    KrasnerMNHom R (LocalizationMN R m hS h1) m n where
  toFun a := mk hS h1 a ⟨1, h1⟩
  map_zero' := rfl
  image_hadd' x := (hadd_mk_same_denom hS h1 x ⟨1, h1⟩).symm
  map_nmul' x := by
    let p : Fin n → R × S := fun j ↦ (x j, ⟨1, h1⟩)
    change mk hS h1 (NaryMul.nmul x) ⟨1, h1⟩ =
      NaryMul.nmul fun j ↦ mk hS h1 (p j).1 (p j).2
    rw [nmul_mk]
    congr 1
    exact Subtype.ext (UnitalCommKrasnerMNHyperring.nmul_one_const (R := R) (m := m) (n := n)).symm

/-- Evaluation of `LocalizationMN.mkHom`. -/
@[simp, grind =] theorem mkHom_apply {S : Set R} (hS : IsNaryMultiplicative n S)
    (h1 : (1 : R) ∈ S) (a : R) : mkHom (m := m) hS h1 a = mk (m := m) hS h1 a ⟨1, h1⟩ := rfl

/-- `LocalizationMN.mkHom` preserves `1`. -/
theorem mkHom_one {S : Set R} (hS : IsNaryMultiplicative n S) (h1 : (1 : R) ∈ S) :
    mkHom (m := m) hS h1 1 = 1 := rfl

/-- Decomposition `a / s = (a / 1) ⋆ (1 / s)` in `LocalizationMN R m hS h1`. -/
theorem mk_eq_binMul_mkHom {S : Set R} (hS : IsNaryMultiplicative n S) (h1 : (1 : R) ∈ S)
    (a : R) (s : S) :
    mk (m := m) hS h1 a s =
      NaryMul.binMul n (mkHom (m := m) hS h1 a) (mk (m := m) hS h1 1 s) := by
  rw [mkHom_apply, binMul_mk]
  congr 1
  · exact (UnitalCommKrasnerMNHyperring.binMul_one (m := m) a).symm
  · exact Subtype.ext (UnitalCommKrasnerMNHyperring.one_binMul (m := m) s.1).symm

/-- Every denominator fraction `1 / s` (`s ∈ S`) is invertible in `LocalizationMN R m hS h1`. -/
theorem isInvertible_mk_one {S : Set R} (hS : IsNaryMultiplicative n S) (h1 : (1 : R) ∈ S)
    (s : S) : IsInvertible n (mk (m := m) hS h1 1 s) := by
  refine ⟨mk (m := m) hS h1 s.1 ⟨1, h1⟩, ?_⟩
  rw [binMul_mk]
  exact mk_eq_of_one_mul (by
    simp [UnitalCommKrasnerMNHyperring.one_binMul (m := m),
      UnitalCommKrasnerMNHyperring.binMul_one (m := m)])

/-- Extension hyperideal `S⁻¹I` of `I` in `LocalizationMN R m hS h1`. -/
def ideal {S : Set R} (hS : IsNaryMultiplicative n S) (h1 : (1 : R) ∈ S)
    (I : MNHyperideal R m n) : MNHyperideal (LocalizationMN R m hS h1) m n :=
  MNHyperideal.ofZeroNegBinHadd
    {z : LocalizationMN R m hS h1 | ∃ (a : R) (s : S), a ∈ I ∧ z = mk hS h1 a s}
    ⟨0, ⟨1, h1⟩, I.zero_mem, mk_zero hS h1⟩
    (by rintro _ ⟨a, s, ha, rfl⟩; exact ⟨-a, s, I.neg_mem ha, neg_mk hS h1 a s⟩)
    (by
      let _ : CommMonoidWithZero R := UnitalCommKrasnerMNHyperring.binCommMonoidWithZero R m n
      rintro _ _ ⟨a₁, s₁, ha₁, rfl⟩ ⟨a₂, s₂, ha₂, rfl⟩ z hz
      let s : S := ⟨NaryMul.binMul n s₁.1 s₂.1, hS.binMul_mem h1 s₁.2 s₂.2⟩
      have h1' : mk (m := m) hS h1 a₁ s₁ = mk (m := m) hS h1 (NaryMul.binMul n a₁ s₂.1) s :=
        mk_eq_of_one_mul (by change a₁ * (s₁.1 * s₂.1) = (a₁ * s₂.1) * s₁.1; ac_rfl)
      have h2' : mk (m := m) hS h1 a₂ s₂ = mk (m := m) hS h1 (NaryMul.binMul n a₂ s₁.1) s :=
        mk_eq_of_one_mul (by change a₂ * (s₁.1 * s₂.1) = (a₂ * s₁.1) * s₂.1; ac_rfl)
      rw [NaryHyperAdd.binHadd_def, h1', h2', ← mk_zero_denom hS h1 s,
        ← map_pairConst (fun w ↦ mk hS h1 w s), hadd_mk_same_denom] at hz
      rcases hz with ⟨w, hw, rfl⟩
      exact ⟨w, s, I.binHadd_subset (I.binMul_mem_right ha₁ s₂.1)
        (I.binMul_mem_right ha₂ s₁.1) hw, rfl⟩)
    (by
      rintro x i ⟨a, s, ha, hxi⟩
      let p : Fin n → R × S := fun k ↦ if k = i then (a, s) else out (x k)
      have hx : x = fun k ↦ mk hS h1 (p k).1 (p k).2 := by
        ext k; by_cases hk : k = i
        · subst hk; simp [p, hxi]
        · simp [p, hk, mk_out]
      rw [hx, nmul_mk (m := m)]
      exact ⟨NaryMul.nmul fun k ↦ (p k).1,
        ⟨NaryMul.nmul fun k ↦ (p k).2.1, hS.nmul_mem fun k ↦ (p k).2.2⟩,
        I.nmul_mem i (by simp [p, ha]), rfl⟩)

/-- Membership in `LocalizationMN.ideal hS h1 I` holds iff the element is `mk hS h1 a s` for
some `a ∈ I` and `s : S`. -/
theorem mem_ideal_iff {S : Set R} (hS : IsNaryMultiplicative n S) (h1 : (1 : R) ∈ S)
    {I : MNHyperideal R m n} {z : LocalizationMN R m hS h1} :
    z ∈ ideal hS h1 I ↔ ∃ (a : R) (s : S), a ∈ I ∧ z = mk (m := m) hS h1 a s := Iff.rfl

/-- Membership of `mk hS h1 a s` in `LocalizationMN.ideal hS h1 I` holds iff `binMul n t a ∈ I`
for some `t ∈ S`. -/
@[simp, grind =] theorem mem_ideal_mk_iff {S : Set R} (hS : IsNaryMultiplicative n S)
    (h1 : (1 : R) ∈ S) {I : MNHyperideal R m n} {a : R} {s : S} :
    mk (m := m) hS h1 a s ∈ ideal hS h1 I ↔ ∃ t ∈ S, NaryMul.binMul n t a ∈ I := by
  let _ : CommMonoidWithZero R := UnitalCommKrasnerMNHyperring.binCommMonoidWithZero R m n
  refine ⟨?_, ?_⟩
  · rintro ⟨b, u, hb, heq⟩
    rcases @Quotient.exact (R × S) (fracSetoid hS h1) _ _ heq with ⟨t₀, ht₀, hrel⟩
    refine ⟨t₀ * u.1, hS.binMul_mem h1 ht₀ u.2, ?_⟩
    have hmul : (t₀ * u.1) * a = (t₀ * s.1) * b := by
      calc (t₀ * u.1) * a = t₀ * (a * u.1) := by ac_rfl
        _ = t₀ * (b * s.1) := hrel
        _ = (t₀ * s.1) * b := by ac_rfl
    change (t₀ * u.1) * a ∈ I
    rw [hmul]; exact I.binMul_mem_left (t₀ * s.1) hb
  · rintro ⟨t, ht, hta⟩
    exact ⟨NaryMul.binMul n t a, ⟨NaryMul.binMul n t s.1, hS.binMul_mem h1 ht s.2⟩, hta,
      mk_eq_of_one_mul (by change a * (t * s.1) = (t * a) * s.1; ac_rfl)⟩

/-- Contraction `(S⁻¹I).comap mkHom` consists of elements `a` with `binMul n t a ∈ I` for some
`t ∈ S`. -/
@[grind =] theorem mem_comap_mkHom_iff {S : Set R} (hS : IsNaryMultiplicative n S)
    (h1 : (1 : R) ∈ S) {I : MNHyperideal R m n} {a : R} :
    a ∈ MNHyperideal.comap (mkHom (m := m) hS h1) (ideal hS h1 I) ↔
      ∃ t ∈ S, NaryMul.binMul n t a ∈ I := by
  rw [MNHyperideal.mem_comap, mkHom_apply, mem_ideal_mk_iff]

end LocalizationMN
end LocalizationOps

end
end Papers.arxiv_2205_15318
