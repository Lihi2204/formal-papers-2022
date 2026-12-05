module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Stefano Della Fiore, Marco Dalai, Ugo Vaccaro, "Achievable Rates and Algorithms for Group Testing
with Runlength Constraints", arXiv:2208.14066 (v1), https://arxiv.org/abs/2208.14066. Original
paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2208_14066.Selectors

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Explicit Closed-Form Length Upper Bounds for Runlength-Constrained Selectors

This module formalizes Corollary 3.5 (`\label{cor:selBoundExplicit}`, `main.tex` lines 364–376) of
Della Fiore, Dalai, and Vaccaro, *Achievable Rates and Algorithms for Group Testing with Runlength
Constraints* (`arXiv:2208.14066v1`), under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) inside `namespace Papers.arxiv_2208_14066`.

Specifically, for `1 ≤ p ≤ k ≤ n` and `e * k ≤ n`, there exists a
`(k, n, d, p)`-selector `M : Matrix (Fin t) (Fin n) Bool` whose length `t` satisfies
$$t \le \frac{d k}{k - p + 1} \ln(n / k)
  + e^{3 + 1 / e} \frac{k^2}{k - p + 1} \ln(n / k) + 28 k \ln(n / k),$$
together with the base-2 logarithm form (`Real.log 2 * Real.logb 2 (n / k)`) and the existential
`+ O(k * log(n / k))` forms.

## Main declarations

- `Papers.arxiv_2208_14066.trimmedChengBlockIdx`,
  `Papers.arxiv_2208_14066.trimmedChengExpandMatrix`,
  `Papers.arxiv_2208_14066.isRunlengthVector_colVec_trimmedChengExpandMatrix`, and
  `Papers.arxiv_2208_14066.isRunlengthSelector_trimmedChengExpandMatrix`: trimmed `q`-ary block
  expansion of length `(m - 1) * (q + d) + q` and selector isolation criterion.
- `Papers.arxiv_2208_14066.exists_isRunlengthSelector_explicit_bound`,
  `Papers.arxiv_2208_14066.exists_isRunlengthSelector_explicit_bound_logb`,
  `Papers.arxiv_2208_14066.exists_isRunlengthSelector_explicit_bound_bigo`, and
  `Papers.arxiv_2208_14066.exists_isRunlengthSelector_explicit_bound_logb_bigo`: explicit
  closed-form length upper bounds for `(k, n, d, p)`-selectors (Corollary 3.5) in natural-log,
  base-2 log, and existential big-`O` forms.

## Source correspondence

- Section III, Corollary 3.5 (`\label{cor:selBoundExplicit}`, `main.tex` lines 364–376):
  `Papers.arxiv_2208_14066.exists_isRunlengthSelector_explicit_bound`,
  `Papers.arxiv_2208_14066.exists_isRunlengthSelector_explicit_bound_logb`,
  `Papers.arxiv_2208_14066.exists_isRunlengthSelector_explicit_bound_bigo`,
  `Papers.arxiv_2208_14066.exists_isRunlengthSelector_explicit_bound_logb_bigo`.
-/

@[expose] public section

namespace Papers.arxiv_2208_14066

/-! ### Trimmed `q`-ary block expansion for selectors -/

/-- The block index `r.1 / (q + d) : Fin m` of a row `r : Fin ((m - 1) * (q + d) + q)` in the
trimmed `q`-ary block expansion (with `1 ≤ m`). -/
def trimmedChengBlockIdx {m q d : ℕ} (hm : 1 ≤ m)
    (r : Fin ((m - 1) * (q + d) + q)) : Fin m :=
  ⟨r.1 / (q + d), by
    have hlt : r.1 < m * (q + d) := by
      have hm_eq : m * (q + d) = (m - 1) * (q + d) + (q + d) := by
        conv_lhs => rw [← Nat.sub_add_cancel hm, Nat.add_mul, Nat.one_mul]
      omega
    exact Nat.div_lt_of_lt_mul (Nat.mul_comm m (q + d) ▸ hlt)⟩

/-- Value projection of `trimmedChengBlockIdx`. -/
@[simp, grind =]
theorem trimmedChengBlockIdx_val {m q d : ℕ} (hm : 1 ≤ m)
    (r : Fin ((m - 1) * (q + d) + q)) :
    (trimmedChengBlockIdx hm r).1 = r.1 / (q + d) :=
  rfl

/-- Trimmed `q`-ary-to-binary block expansion of `Q : Matrix (Fin m) (Fin n) (Fin q)`
(for `1 ≤ m`): each `q`-ary symbol `s : Fin q` is mapped to a binary block of length `q + d` with
a single `true` at offset `s.1 < q`, omitting the trailing `d` guard zeros after the last block
for a total length of `(m - 1) * (q + d) + q` rows. -/
def trimmedChengExpandMatrix {m n q : ℕ} (hm : 1 ≤ m) (d : ℕ)
    (Q : Matrix (Fin m) (Fin n) (Fin q)) :
    Matrix (Fin ((m - 1) * (q + d) + q)) (Fin n) Bool :=
  fun r j ↦ decide (r.1 % (q + d) = (Q (trimmedChengBlockIdx hm r) j).1)

/-- Definitional unfolding of `trimmedChengExpandMatrix`. -/
theorem trimmedChengExpandMatrix_def {m n q : ℕ} (hm : 1 ≤ m) (d : ℕ)
    (Q : Matrix (Fin m) (Fin n) (Fin q)) :
    trimmedChengExpandMatrix hm d Q =
      fun r j ↦ decide (r.1 % (q + d) = (Q (trimmedChengBlockIdx hm r) j).1) :=
  rfl

/-- Entry evaluation of `trimmedChengExpandMatrix`. -/
@[simp, grind =]
theorem trimmedChengExpandMatrix_apply {m n q : ℕ} (hm : 1 ≤ m) (d : ℕ)
    (Q : Matrix (Fin m) (Fin n) (Fin q))
    (r : Fin ((m - 1) * (q + d) + q)) (j : Fin n) :
    trimmedChengExpandMatrix hm d Q r j =
      decide (r.1 % (q + d) = (Q (trimmedChengBlockIdx hm r) j).1) :=
  rfl

/-- Every column of `trimmedChengExpandMatrix hm d Q` satisfies the `d`-runlength constraint. -/
theorem isRunlengthVector_colVec_trimmedChengExpandMatrix {m n q : ℕ} (hm : 1 ≤ m) (d : ℕ)
    (Q : Matrix (Fin m) (Fin n) (Fin q)) (j : Fin n) :
    IsRunlengthVector d (colVec (trimmedChengExpandMatrix hm d Q) j) := by
  rw [isRunlengthVector_iff]
  intro i₁ i₂ hlt h1 h2
  simp only [colVec_apply, trimmedChengExpandMatrix_apply, decide_eq_true_eq] at h1 h2
  have hr₁_lt : i₁.1 % (q + d) < q := h1 ▸ (Q (trimmedChengBlockIdx hm i₁) j).2
  have hr₂_lt : i₂.1 % (q + d) < q := h2 ▸ (Q (trimmedChengBlockIdx hm i₂) j).2
  have hdiv₁ := (Nat.div_add_mod i₁.1 (q + d)).symm
  have hdiv₂ := (Nat.div_add_mod i₂.1 (q + d)).symm
  have hb_lt : i₁.1 / (q + d) < i₂.1 / (q + d) := by
    by_contra hge
    have hdiv_eq : i₁.1 / (q + d) = i₂.1 / (q + d) :=
      le_antisymm (Nat.div_le_div_right hlt.le) (not_lt.mp hge)
    have hb_eq : trimmedChengBlockIdx hm i₁ = trimmedChengBlockIdx hm i₂ := Fin.ext hdiv_eq
    have hmod_eq : i₁.1 % (q + d) = i₂.1 % (q + d) := by rw [h1, h2, hb_eq]
    exact hlt.ne (Fin.ext (by
      rw [← Nat.div_add_mod i₁.1 (q + d), ← Nat.div_add_mod i₂.1 (q + d), hdiv_eq, hmod_eq]))
  have hmul_le : (i₁.1 / (q + d) + 1) * (q + d) ≤ (i₂.1 / (q + d)) * (q + d) :=
    Nat.mul_le_mul_right (q + d) hb_lt
  nlinarith

private lemma trimmedChengRow_spec {m q d : ℕ} (hm : 1 ≤ m) (hq : 1 ≤ q)
    (b : Fin m) (s : Fin q) :
    ∃ r : Fin ((m - 1) * (q + d) + q),
      trimmedChengBlockIdx hm r = b ∧ r.1 % (q + d) = s.1 := by
  have hqd : 0 < q + d := by omega
  have hlt : b.1 * (q + d) + s.1 < (m - 1) * (q + d) + q := by
    have hmul : b.1 * (q + d) ≤ (m - 1) * (q + d) :=
      Nat.mul_le_mul_right (q + d) (Nat.le_sub_one_of_lt b.2)
    have hs_lt : s.1 < q := s.2
    omega
  have hs_qd : s.1 < q + d := lt_of_lt_of_le s.2 (Nat.le_add_right q d)
  have hmod : (b.1 * (q + d) + s.1) % (q + d) = s.1 := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right]
    exact Nat.mod_eq_of_lt hs_qd
  have hdiv : (b.1 * (q + d) + s.1) / (q + d) = b.1 := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hqd, Nat.div_eq_zero_iff.mpr (Or.inr hs_qd),
      zero_add]
  exact ⟨⟨b.1 * (q + d) + s.1, hlt⟩, Fin.ext hdiv, hmod⟩

/-- If `1 ≤ m`, `1 ≤ q`, `p ≤ k`, and for every `k`-subset `S ⊆ Fin n` and every
`(k - p + 1)`-subset `B₁ ⊆ S` there exist a block `b : Fin m` and an index `i ∈ B₁` whose
symbol `Q b i` is distinct from `Q b j` for all `j ∈ S \ {i}`, then
`trimmedChengExpandMatrix hm d Q` is a `(k, n, d, p)`-selector of length
`(m - 1) * (q + d) + q`. -/
theorem isRunlengthSelector_trimmedChengExpandMatrix {m n q k p d : ℕ}
    (hm : 1 ≤ m) (hq : 1 ≤ q) (hpk : p ≤ k)
    (Q : Matrix (Fin m) (Fin n) (Fin q))
    (hQ : ∀ S : Finset (Fin n), S.card = k →
      ∀ B₁ ⊆ S, B₁.card = k - p + 1 →
        ∃ b : Fin m, ∃ i ∈ B₁, ∀ j ∈ S, j ≠ i → Q b j ≠ Q b i) :
    IsRunlengthSelector k d p (trimmedChengExpandMatrix hm d Q) := by
  rw [isRunlengthSelector_iff_forall_coalition hpk]
  refine ⟨isRunlengthVector_colVec_trimmedChengExpandMatrix hm d Q, fun S hS B₁ hB₁S hB₁ ↦ ?_⟩
  obtain ⟨b, i, hiB₁, hb⟩ := hQ S hS B₁ hB₁S hB₁
  obtain ⟨r, hr_blk, hr_mod⟩ := trimmedChengRow_spec hm hq b (Q b i)
  refine ⟨i, hiB₁, isColIsolatedIn_iff.mpr ⟨r, ?_, fun j hjS hjne ↦ ?_⟩⟩
  · simp only [trimmedChengExpandMatrix_apply, decide_eq_true_eq, hr_mod, hr_blk]
  · simp only [trimmedChengExpandMatrix_apply, decide_eq_false_iff_not, hr_mod, hr_blk]
    exact fun hEq ↦ hb j hjS hjne (Fin.ext hEq.symm)

/-! ### Inductive exponential generating function bound for non-isolated tuples -/

private def badTupleFinset (q : ℕ) (U Q : Finset (Fin q)) (m : ℕ) :
    Finset (Fin m → Fin q) :=
  Finset.univ.filter fun f : Fin m → Fin q ↦
    (∀ i : Fin m, f i ∈ Q) ∧ ∀ i : Fin m, f i ∈ U ∨ ∃ i' : Fin m, i' ≠ i ∧ f i' = f i

private lemma mem_badTupleFinset {q : ℕ} {U Q : Finset (Fin q)} {m : ℕ}
    {f : Fin m → Fin q} :
    f ∈ badTupleFinset q U Q m ↔
      (∀ i : Fin m, f i ∈ Q) ∧ ∀ i : Fin m, f i ∈ U ∨ ∃ i' : Fin m, i' ≠ i ∧ f i' = f i := by
  simp [badTupleFinset]

private lemma card_badTupleFinset_le (q : ℕ) (U Q : Finset (Fin q)) (m : ℕ) :
    (badTupleFinset q U Q m).card ≤ q ^ m :=
  (Finset.card_le_card (Finset.subset_univ _)).trans (by simp)

private def sdiffFinIso {m : ℕ} (I : Finset (Fin m)) :
    Fin (m - I.card) ≃o (Finset.univ \ I : Finset (Fin m)) :=
  (Finset.univ \ I).orderIsoOfFin (by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin])

private lemma preimg_mem_or_card_ne_one {q m : ℕ} {U Q : Finset (Fin q)} {a : Fin q}
    {f : Fin m → Fin q} (hf : f ∈ badTupleFinset q U (insert a Q) m) :
    a ∈ U ∨ (Finset.univ.filter (fun i ↦ f i = a)).card ≠ 1 := by
  by_contra hno
  push Not at hno
  rcases hno with ⟨haU, hcard1⟩
  obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hcard1
  have hi₀_mem : i₀ ∈ Finset.univ.filter (fun i ↦ f i = a) := by
    rw [hi₀]; exact Finset.mem_singleton_self i₀
  have hfi₀ : f i₀ = a := (Finset.mem_filter.mp hi₀_mem).2
  rcases (mem_badTupleFinset.mp hf).2 i₀ with hU | ⟨i', hi'ne, hi'eq⟩
  · exact haU (hfi₀ ▸ hU)
  · have hi'_mem : i' ∈ Finset.univ.filter (fun i ↦ f i = a) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi'eq.trans hfi₀⟩
    rw [hi₀, Finset.mem_singleton] at hi'_mem
    exact hi'ne hi'_mem

private def badTupleInsertToFun (q : ℕ) (U Q : Finset (Fin q)) (a : Fin q) (m : ℕ) :
    {f : Fin m → Fin q // f ∈ badTupleFinset q U (insert a Q) m} →
      Σ I : {I : Finset (Fin m) // a ∈ U ∨ I.card ≠ 1},
        {g : Fin (m - I.1.card) → Fin q // g ∈ badTupleFinset q U Q (m - I.1.card)}
  | ⟨f, hf⟩ =>
    let I : Finset (Fin m) := Finset.univ.filter (fun i ↦ f i = a)
    let iso := sdiffFinIso I
    let g : Fin (m - I.card) → Fin q := fun j ↦ f (iso j).1
    have hg : g ∈ badTupleFinset q U Q (m - I.card) := by
      rw [mem_badTupleFinset]
      refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
      · have hj_notI : (iso j).1 ∉ I := (Finset.mem_sdiff.mp (iso j).2).2
        have hne : f (iso j).1 ≠ a := fun hEq ↦
          hj_notI (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEq⟩)
        exact Finset.mem_of_mem_insert_of_ne ((mem_badTupleFinset.mp hf).1 (iso j).1) hne
      · rcases (mem_badTupleFinset.mp hf).2 (iso j).1 with hU | ⟨i', hi'ne, hi'eq⟩
        · exact Or.inl hU
        · have hj_notI : (iso j).1 ∉ I := (Finset.mem_sdiff.mp (iso j).2).2
          have hne_a : f (iso j).1 ≠ a := fun hEq ↦
            hj_notI (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEq⟩)
          have hi'_notI : i' ∉ I := fun hi'I ↦
            hne_a (hi'eq.symm.trans (Finset.mem_filter.mp hi'I).2)
          let j' : Fin (m - I.card) :=
            iso.symm ⟨i', Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi'_notI⟩⟩
          have hj'_eq : (iso j').1 = i' := congrArg Subtype.val (iso.apply_symm_apply _)
          refine Or.inr ⟨j', fun hEq ↦ hi'ne ?_, ?_⟩
          · exact hj'_eq.symm.trans (congrArg (fun x ↦ (iso x).1) hEq)
          · simp only [g, hj'_eq, hi'eq]
    ⟨⟨I, preimg_mem_or_card_ne_one hf⟩, ⟨g, hg⟩⟩

private def badTupleInsertInvFun (q : ℕ) (U Q : Finset (Fin q)) (a : Fin q) (m : ℕ) :
    (Σ I : {I : Finset (Fin m) // a ∈ U ∨ I.card ≠ 1},
      {g : Fin (m - I.1.card) → Fin q // g ∈ badTupleFinset q U Q (m - I.1.card)}) →
    {f : Fin m → Fin q // f ∈ badTupleFinset q U (insert a Q) m}
  | ⟨⟨I, hI⟩, ⟨g, hg⟩⟩ =>
    let iso := sdiffFinIso I
    let f : Fin m → Fin q := fun i ↦
      if hi : i ∈ I then a
      else g (iso.symm ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩⟩)
    have hf : f ∈ badTupleFinset q U (insert a Q) m := by
      rw [mem_badTupleFinset]
      refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
      · by_cases hi : i ∈ I
        · simp [f, hi]
        · simp only [f, hi, ↓reduceDIte]
          exact Finset.mem_insert_of_mem ((mem_badTupleFinset.mp hg).1 _)
      · by_cases hi : i ∈ I
        · simp only [f, hi, ↓reduceDIte]
          rcases hI with haU | hne1
          · exact Or.inl haU
          · have hpos : 0 < I.card := Finset.card_pos.mpr ⟨i, hi⟩
            obtain ⟨i₁, hi₁, i₂, hi₂, hi₁₂⟩ := Finset.one_lt_card.mp (by omega : 1 < I.card)
            by_cases h1 : i₁ = i
            · exact Or.inr ⟨i₂, fun hEq ↦ hi₁₂ (h1.trans hEq.symm), by simp only [hi₂, ↓reduceDIte]⟩
            · exact Or.inr ⟨i₁, h1, by simp only [hi₁, ↓reduceDIte]⟩
        · let j : Fin (m - I.card) :=
            iso.symm ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩⟩
          have hj_eq : (iso j).1 = i := congrArg Subtype.val (iso.apply_symm_apply _)
          have hfi : f i = g j := by simp [f, hi, j]
          rw [hfi]
          rcases (mem_badTupleFinset.mp hg).2 j with hU | ⟨j', hj'ne, hj'eq⟩
          · exact Or.inl hU
          · let i' : Fin m := (iso j').1
            have hi'_notI : i' ∉ I := (Finset.mem_sdiff.mp (iso j').2).2
            have hi'_ne : i' ≠ i :=
              fun hEq ↦ hj'ne (iso.injective (Subtype.ext (hEq.trans hj_eq.symm)))
            refine Or.inr ⟨i', hi'_ne, ?_⟩
            have hj'_symm :
                iso.symm ⟨i', Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi'_notI⟩⟩ = j' :=
              iso.symm_apply_apply j'
            simp only [f, hi'_notI, ↓reduceDIte, hj'_symm, hj'eq]
    ⟨f, hf⟩

private lemma card_badTupleFinset_insert (q : ℕ) (U Q : Finset (Fin q)) {a : Fin q}
    (ha : a ∉ Q) (m : ℕ) :
    (badTupleFinset q U (insert a Q) m).card =
      ∑ c ∈ Finset.range (m + 1),
        (if a ∉ U ∧ c = 1 then 0 else m.choose c) *
          (badTupleFinset q U Q (m - c)).card := by
  classical
  have hleft : ∀ f : Fin m → Fin q, ∀ hf : f ∈ badTupleFinset q U (insert a Q) m,
      badTupleInsertInvFun q U Q a m (badTupleInsertToFun q U Q a m ⟨f, hf⟩) = ⟨f, hf⟩ := by
    intro f hf
    refine Subtype.ext (funext fun i ↦ ?_)
    by_cases hi : f i = a
    · have him : i ∈ Finset.univ.filter (fun x ↦ f x = a) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
      simp only [badTupleInsertInvFun, badTupleInsertToFun, him, ↓reduceDIte]
      exact hi.symm
    · have him : i ∉ Finset.univ.filter (fun x ↦ f x = a) :=
        fun h ↦ hi (Finset.mem_filter.mp h).2
      simp only [badTupleInsertInvFun, badTupleInsertToFun, him, ↓reduceDIte]
      let I₀ : Finset (Fin m) := Finset.univ.filter (fun x ↦ f x = a)
      exact congrArg (fun x : ↥(Finset.univ \ I₀) ↦ f x.1)
        ((sdiffFinIso I₀).apply_symm_apply ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, him⟩⟩)
  have hbij : Function.Bijective (badTupleInsertToFun q U Q a m) := by
    refine ⟨fun ⟨f₁, hf₁⟩ ⟨f₂, hf₂⟩ hEq ↦ ?_, fun ⟨⟨I, hI⟩, ⟨g, hg⟩⟩ ↦ ?_⟩
    · have h1 := hleft f₁ hf₁
      rw [hEq, hleft f₂ hf₂] at h1
      exact h1.symm
    · refine ⟨badTupleInsertInvFun q U Q a m ⟨⟨I, hI⟩, ⟨g, hg⟩⟩, ?_⟩
      let f' : Fin m → Fin q := fun i ↦
        if hmem : i ∈ I then a
        else g ((sdiffFinIso I).symm ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hmem⟩⟩)
      have hI_eq : Finset.univ.filter (fun i ↦ f' i = a) = I := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hi : i ∈ I
        · simp [f', hi]
        · simp only [f', hi, ↓reduceDIte]
          exact ⟨fun hEq ↦ False.elim (ha (hEq ▸ (mem_badTupleFinset.mp hg).1 _)),
            fun hiI ↦ False.elim hiI⟩
      have h_snd :
          ∀ (J : Finset (Fin m)) (hJ : a ∈ U ∨ J.card ≠ 1) (hEq : J = I)
            (hg' : (fun j ↦ f' ((sdiffFinIso J) j).1) ∈ badTupleFinset q U Q (m - J.card)),
            (⟨fun j ↦ f' ((sdiffFinIso J) j).1, hg'⟩ :
              {g' : Fin (m - J.card) → Fin q // g' ∈ badTupleFinset q U Q (m - J.card)}) ≍
              (⟨g, hg⟩ :
                {g' : Fin (m - I.card) → Fin q // g' ∈ badTupleFinset q U Q (m - I.card)}) := by
        rintro J hJ rfl hg'
        refine heq_of_eq (Subtype.ext (funext fun j ↦ ?_))
        have hj_notI : ((sdiffFinIso J) j).1 ∉ J :=
          (Finset.mem_sdiff.mp ((sdiffFinIso J) j).2).2
        simp only [f', hj_notI, ↓reduceDIte]
        exact congrArg g ((sdiffFinIso J).symm_apply_apply j)
      exact Sigma.ext (Subtype.ext hI_eq) (h_snd _ (hI_eq ▸ hI) hI_eq _)
  have hcard0 :
      (badTupleFinset q U (insert a Q) m).card =
        ∑ I : {I : Finset (Fin m) // a ∈ U ∨ I.card ≠ 1},
          (badTupleFinset q U Q (m - I.1.card)).card := by
    simpa [Fintype.card_coe, Fintype.card_sigma] using Fintype.card_of_bijective hbij
  have hcard1 :
      (badTupleFinset q U (insert a Q) m).card =
        ∑ I ∈ (Finset.univ : Finset (Finset (Fin m))),
          if a ∈ U ∨ I.card ≠ 1 then (badTupleFinset q U Q (m - I.card)).card else 0 := by
    rw [hcard0, ← Finset.sum_filter]
    refine Finset.sum_bij (fun I _ ↦ I.1)
      (fun I _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, I.2⟩)
      (fun I₁ _ I₂ _ h ↦ Subtype.ext h)
      (fun I hI ↦ ⟨⟨I, (Finset.mem_filter.mp hI).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hcard1]
  have hfib :
      (∑ I ∈ (Finset.univ : Finset (Finset (Fin m))),
        if a ∈ U ∨ I.card ≠ 1 then (badTupleFinset q U Q (m - I.card)).card else 0) =
      ∑ c ∈ Finset.range (m + 1),
        ∑ I ∈ (Finset.univ : Finset (Finset (Fin m))).filter (fun I ↦ I.card = c),
          if a ∈ U ∨ I.card ≠ 1 then (badTupleFinset q U Q (m - I.card)).card else 0 := by
    refine (Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset (Finset (Fin m))))
      (t := Finset.range (m + 1))
      (g := fun I : Finset (Fin m) ↦ I.card)
      (fun I _ ↦ Finset.mem_range.mpr (Nat.lt_succ_iff.mpr (by simpa using Finset.card_le_univ I)))
      _).symm
  rw [hfib]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hfilter :
      (Finset.univ : Finset (Finset (Fin m))).filter (fun I ↦ I.card = c) =
        (Finset.univ : Finset (Fin m)).powersetCard c := by
    ext I; simp [Finset.mem_powersetCard]
  rw [hfilter]
  have hconst :
      (∑ I ∈ (Finset.univ : Finset (Fin m)).powersetCard c,
        if a ∈ U ∨ I.card ≠ 1 then (badTupleFinset q U Q (m - I.card)).card else 0) =
      ∑ _I ∈ (Finset.univ : Finset (Fin m)).powersetCard c,
        (if a ∉ U ∧ c = 1 then 0 else 1) * (badTupleFinset q U Q (m - c)).card := by
    refine Finset.sum_congr rfl fun I hI ↦ ?_
    rw [(Finset.mem_powersetCard.mp hI).2]
    by_cases haU : a ∈ U <;> by_cases hc1 : c = 1 <;> simp [haU, hc1]
  rw [hconst, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  split_ifs <;> simp

private noncomputable def badTupleEGF (q : ℕ) (U Q : Finset (Fin q)) (lam : ℝ) : ℝ :=
  ∑' m : ℕ, ((badTupleFinset q U Q m).card : ℝ) / (m.factorial : ℝ) * lam ^ m

private lemma summable_badTupleEGF (q : ℕ) (U Q : Finset (Fin q)) {lam : ℝ}
    (hlam : 0 ≤ lam) :
    Summable (fun m : ℕ ↦
      ((badTupleFinset q U Q m).card : ℝ) / (m.factorial : ℝ) * lam ^ m) := by
  refine Summable.of_nonneg_of_le (fun m ↦ by positivity) (fun m ↦ ?_)
    (Real.summable_pow_div_factorial ((q : ℝ) * lam))
  have hcard : ((badTupleFinset q U Q m).card : ℝ) ≤ (q : ℝ) ^ m := by
    exact_mod_cast card_badTupleFinset_le q U Q m
  rw [mul_pow, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hcard (pow_nonneg hlam m)) (by positivity)

private lemma badTupleEGF_empty (q : ℕ) (U : Finset (Fin q)) (lam : ℝ) :
    badTupleEGF q U ∅ lam = 1 := by
  rw [badTupleEGF, tsum_eq_single 0]
  · have h0 : badTupleFinset q U ∅ 0 = Finset.univ := by ext f; simp [badTupleFinset]
    simp [h0]
  · intro m hm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
    have hk : badTupleFinset q U ∅ (k + 1) = ∅ := by
      ext f
      simp only [badTupleFinset, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.notMem_empty, iff_false]
      rintro ⟨h, _⟩
      exact h 0
    simp [hk]

private lemma tsum_pow_div_factorial_eq_exp (x : ℝ) :
    (∑' n : ℕ, x ^ n / (n.factorial : ℝ)) = Real.exp x := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

private lemma badTupleEGF_insert (q : ℕ) (U Q : Finset (Fin q)) {a : Fin q}
    (ha : a ∉ Q) {lam : ℝ} (hlam : 0 ≤ lam) :
    badTupleEGF q U (insert a Q) lam =
      (if a ∈ U then Real.exp lam else Real.exp lam - lam) * badTupleEGF q U Q lam := by
  let f : ℕ → ℝ := fun c ↦
    if a ∉ U ∧ c = 1 then 0 else lam ^ c / (c.factorial : ℝ)
  let g : ℕ → ℝ := fun d ↦
    ((badTupleFinset q U Q d).card : ℝ) / (d.factorial : ℝ) * lam ^ d
  have hf_nonneg : ∀ c, 0 ≤ f c := fun c ↦ by dsimp [f]; split_ifs <;> positivity
  have hf_le : ∀ c, f c ≤ lam ^ c / (c.factorial : ℝ) := fun c ↦ by
    dsimp [f]; split_ifs
    · positivity
    · exact le_rfl
  have hf_sum : Summable f :=
    Summable.of_nonneg_of_le hf_nonneg hf_le (Real.summable_pow_div_factorial lam)
  have hg_nonneg : ∀ d, 0 ≤ g d := fun d ↦ by dsimp [g]; positivity
  have hg_sum : Summable g := summable_badTupleEGF q U Q hlam
  have hf_norm : Summable (fun c ↦ ‖f c‖) := by
    simpa [Real.norm_of_nonneg (hf_nonneg _)] using hf_sum
  have hg_norm : Summable (fun d ↦ ‖g d‖) := by
    simpa [Real.norm_of_nonneg (hg_nonneg _)] using hg_sum
  have hcauchy := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hf_norm hg_norm
  have hterm_eq : ∀ m : ℕ,
      ((badTupleFinset q U (insert a Q) m).card : ℝ) / (m.factorial : ℝ) * lam ^ m =
        ∑ c ∈ Finset.range (m + 1), f c * g (m - c) := by
    intro m
    rw [card_badTupleFinset_insert q U Q ha m]
    push_cast
    rw [Finset.sum_div, Finset.sum_mul]
    refine Finset.sum_congr rfl fun c hc ↦ ?_
    have hcm : c ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hc)
    have hfact_eq :
        (m.choose c : ℝ) / (m.factorial : ℝ) =
          1 / ((c.factorial : ℝ) * ((m - c).factorial : ℝ)) := by
      have hreal :
          (m.choose c : ℝ) * (c.factorial : ℝ) * ((m - c).factorial : ℝ) =
            (m.factorial : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hcm
      have hc_pos : (0 : ℝ) < (c.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos c)
      have hmc_pos : (0 : ℝ) < ((m - c).factorial : ℝ) :=
        Nat.cast_pos.mpr (Nat.factorial_pos (m - c))
      have hm_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
      field_simp
      linarith
    have hpow_eq : lam ^ m = lam ^ c * lam ^ (m - c) := by
      rw [← pow_add, Nat.add_sub_of_le hcm]
    dsimp [f, g]
    by_cases hcond : a ∉ U ∧ c = 1
    · simp [hcond]
    · simp only [hcond, ↓reduceIte]
      calc
        (m.choose c : ℝ) * ((badTupleFinset q U Q (m - c)).card : ℝ) / (m.factorial : ℝ) *
            lam ^ m
            = ((m.choose c : ℝ) / (m.factorial : ℝ)) *
                ((badTupleFinset q U Q (m - c)).card : ℝ) * lam ^ m := by ring
        _ = (1 / ((c.factorial : ℝ) * ((m - c).factorial : ℝ))) *
              ((badTupleFinset q U Q (m - c)).card : ℝ) * (lam ^ c * lam ^ (m - c)) := by
            rw [hfact_eq, hpow_eq]
        _ = lam ^ c / (c.factorial : ℝ) *
              (((badTupleFinset q U Q (m - c)).card : ℝ) / ((m - c).factorial : ℝ) *
                lam ^ (m - c)) := by ring
  have htsum_eq : badTupleEGF q U (insert a Q) lam = (∑' c : ℕ, f c) * badTupleEGF q U Q lam := by
    rw [badTupleEGF, badTupleEGF, hcauchy]
    exact tsum_congr hterm_eq
  rw [htsum_eq]
  congr 1
  by_cases haU : a ∈ U
  · simp only [haU, ↓reduceIte]
    have hf_eq : f = fun c : ℕ ↦ lam ^ c / (c.factorial : ℝ) := by ext c; simp [f, haU]
    rw [hf_eq, tsum_pow_div_factorial_eq_exp]
  · simp only [haU, ↓reduceIte]
    let h_single : ℕ → ℝ := fun c ↦ if c = 1 then lam else 0
    have hh_sum : Summable h_single :=
      summable_of_ne_finset_zero (s := {1}) fun c hc ↦
        ite_eq_right_iff.mpr fun h ↦ absurd (Finset.mem_singleton.mpr h) hc
    have hh_tsum : (∑' c : ℕ, h_single c) = lam := by
      rw [tsum_eq_single 1 fun c hc ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hc]
      simp
    have h_add :
        (fun c : ℕ ↦ f c + h_single c) = fun c : ℕ ↦ lam ^ c / (c.factorial : ℝ) := by
      ext c
      dsimp [f, h_single]
      by_cases hc1 : c = 1
      · subst hc1; simp [haU]
      · simp [hc1]
    have hsum_add := Summable.tsum_add hf_sum hh_sum
    rw [h_add, tsum_pow_div_factorial_eq_exp, hh_tsum] at hsum_add
    linarith

private lemma badTupleEGF_eq (q : ℕ) (U Q : Finset (Fin q)) {lam : ℝ}
    (hlam : 0 ≤ lam) :
    badTupleEGF q U Q lam =
      Real.exp lam ^ (Q ∩ U).card * (Real.exp lam - lam) ^ (Q \ U).card := by
  induction Q using Finset.induction_on with
  | empty => simp [badTupleEGF_empty]
  | @insert a Q ha ih =>
    rw [badTupleEGF_insert q U Q ha hlam, ih]
    by_cases haU : a ∈ U
    · have ha_not : a ∉ Q ∩ U := fun h ↦ ha (Finset.mem_inter.mp h).1
      rw [Finset.insert_inter_of_mem haU, Finset.insert_sdiff_of_mem Q haU,
        Finset.card_insert_of_notMem ha_not, pow_succ']
      simp only [haU, ↓reduceIte]; ring
    · have ha_not : a ∉ Q \ U := fun h ↦ ha (Finset.mem_sdiff.mp h).1
      rw [Finset.insert_inter_of_notMem haU, Finset.insert_sdiff_of_notMem Q haU,
        Finset.card_insert_of_notMem ha_not, pow_succ']
      simp only [haU, ↓reduceIte]; ring

private lemma card_badTupleFinset_univ_le_of_egf (q : ℕ) (U : Finset (Fin q)) (r : ℕ)
    {lam : ℝ} (hlam : 0 < lam) :
    ((badTupleFinset q U Finset.univ r).card : ℝ) ≤
      (r.factorial : ℝ) / lam ^ r *
        (Real.exp lam ^ U.card * (Real.exp lam - lam) ^ (q - U.card)) := by
  have hterm_le :
      ((badTupleFinset q U Finset.univ r).card : ℝ) / (r.factorial : ℝ) * lam ^ r ≤
        badTupleEGF q U Finset.univ lam :=
    Summable.le_tsum (summable_badTupleEGF q U Finset.univ hlam.le) r (fun m _ ↦ by positivity)
  have hegf :
      badTupleEGF q U Finset.univ lam =
        Real.exp lam ^ U.card * (Real.exp lam - lam) ^ (q - U.card) := by
    rw [badTupleEGF_eq q U Finset.univ hlam.le, Finset.univ_inter,
      Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  rw [hegf] at hterm_le
  have hfact_pos : (0 : ℝ) < (r.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos r)
  have hpow_pos : (0 : ℝ) < lam ^ r := pow_pos hlam r
  calc
    ((badTupleFinset q U Finset.univ r).card : ℝ)
        = (r.factorial : ℝ) / lam ^ r *
            (((badTupleFinset q U Finset.univ r).card : ℝ) / (r.factorial : ℝ) * lam ^ r) := by
          field_simp
    _ ≤ (r.factorial : ℝ) / lam ^ r *
          (Real.exp lam ^ U.card * (Real.exp lam - lam) ^ (q - U.card)) :=
        mul_le_mul_of_nonneg_left hterm_le (by positivity)

/-! ### Factorial, exponential, and single-block collision probability bounds -/

private lemma factorial_le_exp_mul_pow :
    ∀ r : ℕ, 1 ≤ r →
      (r.factorial : ℝ) ≤ Real.exp 1 * (r : ℝ) * ((r : ℝ) / Real.exp 1) ^ r
  | 0, hr => absurd hr (by decide)
  | 1, _ => by simp
  | r + 2, _ => by
    have hr1 : 1 ≤ r + 1 := by omega
    have ih := factorial_le_exp_mul_pow (r + 1) hr1
    set m : ℕ := r + 1
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have he_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
    have hlog := Real.log_le_sub_one_of_pos (div_pos hm_pos hm1_pos)
    rw [Real.log_div hm_pos.ne' hm1_pos.ne'] at hlog
    have hlog_ge : 1 ≤ ((m : ℝ) + 1) * Real.log (((m : ℝ) + 1) / (m : ℝ)) := by
      rw [Real.log_div hm1_pos.ne' hm_pos.ne']
      have h1 : 1 / ((m : ℝ) + 1) ≤ Real.log ((m : ℝ) + 1) - Real.log (m : ℝ) := by
        have h2 : (m : ℝ) / ((m : ℝ) + 1) - 1 = -(1 / ((m : ℝ) + 1)) := by field_simp; ring
        linarith
      have h3 := mul_le_mul_of_nonneg_left h1 hm1_pos.le
      rwa [mul_one_div_cancel hm1_pos.ne'] at h3
    have hexp_le : Real.exp 1 ≤ (((m : ℝ) + 1) / (m : ℝ)) ^ (m + 1) := by
      have h1 := Real.exp_le_exp.mpr hlog_ge
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (div_pos hm1_pos hm_pos),
        mul_comm (Real.log _)]
      simpa [Nat.cast_add, Nat.cast_one] using h1
    have hstep :
        (((m + 1).factorial : ℕ) : ℝ) = ((m : ℝ) + 1) * (m.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hrhs_eq :
        ((m : ℝ) + 1) *
            ((((m : ℝ) + 1) / (m : ℝ)) ^ (m + 1) * (m : ℝ) * ((m : ℝ) / Real.exp 1) ^ m) =
          Real.exp 1 * ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (m + 1) := by
      have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
      rw [hcast, div_pow, div_pow, div_pow, pow_succ ((m : ℝ) + 1) m, pow_succ (Real.exp 1) m]
      field_simp [hm_pos.ne', hm1_pos.ne', he_pos.ne']
      rw [← pow_succ']
    rw [hstep, ← hrhs_eq]
    refine mul_le_mul_of_nonneg_left ?_ hm1_pos.le
    calc
      (m.factorial : ℝ)
          ≤ Real.exp 1 * (m : ℝ) * ((m : ℝ) / Real.exp 1) ^ m := ih
      _ = Real.exp 1 * ((m : ℝ) * ((m : ℝ) / Real.exp 1) ^ m) := by ring
      _ ≤ (((m : ℝ) + 1) / (m : ℝ)) ^ (m + 1) *
            ((m : ℝ) * ((m : ℝ) / Real.exp 1) ^ m) :=
          mul_le_mul_of_nonneg_right hexp_le (by positivity)
      _ = (((m : ℝ) + 1) / (m : ℝ)) ^ (m + 1) * (m : ℝ) * ((m : ℝ) / Real.exp 1) ^ m := by
          ring

private lemma exp_sub_self_le_exp_sq {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 6) :
    Real.exp x - x ≤ Real.exp (11 / 20 * x ^ 2) := by
  have hb := Real.exp_bound' hx0 (by linarith : x ≤ 1) (n := 3) (by decide)
  have hsum :
      (∑ m ∈ Finset.range 3, x ^ m / (m.factorial : ℝ)) = 1 + x + x ^ 2 / 2 := by
    simp [Finset.sum_range_succ]
  rw [hsum] at hb
  have hcub : x ^ 3 * ((3 : ℝ) + 1) / (((3 : ℕ).factorial : ℝ) * 3) ≤ 1 / 20 * x ^ 2 := by
    have h1 : x ^ 3 * ((3 : ℝ) + 1) / (((3 : ℕ).factorial : ℝ) * 3) = (2 / 9 * x) * x ^ 2 := by
      norm_num; ring
    have h2 : 2 / 9 * x ≤ 1 / 20 := by linarith
    rw [h1]
    exact mul_le_mul_of_nonneg_right h2 (sq_nonneg x)
  have hle : Real.exp x - x ≤ 1 + 11 / 20 * x ^ 2 := by linarith
  exact hle.trans (Real.add_one_le_exp (11 / 20 * x ^ 2) |>.trans_eq' (by ring))

private lemma exp_one_lt_272 : Real.exp 1 < (272 / 100 : ℝ) := by
  have h := Real.exp_one_lt_d9; norm_num at h; linarith

private lemma exp_one_gt_2718 : (2718 / 1000 : ℝ) < Real.exp 1 := by
  have h := Real.exp_one_gt_d9; norm_num at h; linarith

private lemma exp_nat_lt_272_pow {m : ℕ} (hm : 1 ≤ m) :
    Real.exp (m : ℝ) < (272 / 100 : ℝ) ^ m := by
  have hpow : Real.exp (m : ℝ) = Real.exp 1 ^ m := by rw [← Real.exp_nat_mul, mul_one]
  rw [hpow]
  exact pow_lt_pow_left₀ exp_one_lt_272 (Real.exp_pos 1).le (by omega)

private lemma exp_half_lt_two : Real.exp (1 / 2 : ℝ) < 2 := by
  have hb := Real.exp_bound_div_one_sub_of_interval'
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  norm_num at hb; exact hb

private lemma exp_nine_halves_lt : Real.exp (9 / 2 : ℝ) < (272 / 100 : ℝ) ^ 4 * 2 := by
  have hsplit : Real.exp (9 / 2 : ℝ) = Real.exp ((4 : ℕ) : ℝ) * Real.exp (1 / 2 : ℝ) := by
    rw [← Real.exp_add]; norm_num
  rw [hsplit]
  exact mul_lt_mul'' (exp_nat_lt_272_pow (by decide)) exp_half_lt_two
    (Real.exp_pos _).le (Real.exp_pos _).le

private lemma exp_one_mul_nat_mul_pow_le_one :
    ∀ r : ℕ, 4 ≤ r → Real.exp 1 * (r : ℝ) * (544 / 1000 : ℝ) ^ r ≤ 1
  | 0, hr => absurd hr (by decide)
  | 1, hr => absurd hr (by decide)
  | 2, hr => absurd hr (by decide)
  | 3, hr => absurd hr (by decide)
  | 4, _ => by
    have he := exp_one_lt_272; norm_num at he ⊢; linarith
  | r + 5, _ => by
    have hr4 : 4 ≤ r + 4 := by omega
    have ih := exp_one_mul_nat_mul_pow_le_one (r + 4) hr4
    set m : ℕ := r + 4
    have hm4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hr4
    have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
    have hratio : ((m : ℝ) + 1) / (m : ℝ) * (544 / 1000 : ℝ) ≤ 1 := by
      have h1 : ((m : ℝ) + 1) / (m : ℝ) ≤ 5 / 4 := by
        rw [div_le_div_iff₀ hm_pos (by norm_num)]; linarith
      linarith
    have heq :
        Real.exp 1 * ((m + 1 : ℕ) : ℝ) * (544 / 1000 : ℝ) ^ (m + 1) =
          (Real.exp 1 * (m : ℝ) * (544 / 1000 : ℝ) ^ m) *
            (((m : ℝ) + 1) / (m : ℝ) * (544 / 1000 : ℝ)) := by
      push_cast; field_simp [hm_pos.ne']; ring
    rw [heq]
    calc
      (Real.exp 1 * (m : ℝ) * (544 / 1000 : ℝ) ^ m) *
          (((m : ℝ) + 1) / (m : ℝ) * (544 / 1000 : ℝ))
          ≤ 1 * 1 := mul_le_mul ih hratio (by positivity) zero_le_one
      _ = 1 := one_mul 1

private lemma card_badTupleFinset_univ_le_exp_one {k : ℕ} (hk : 2 ≤ k)
    {U : Finset (Fin (28 * k))} (hU : U.card ≤ k - 1) :
    ((badTupleFinset (28 * k) U Finset.univ 1).card : ℝ) ≤
      ((28 * k : ℕ) : ℝ) ^ 1 * Real.exp (-3 / 2 * (1 : ℝ)) := by
  let q : ℕ := 28 * k
  have hsubU :
      badTupleFinset q U Finset.univ 1 ⊆
        U.image (fun x : Fin q ↦ fun _ : Fin 1 ↦ x) := by
    intro f hf
    rw [mem_badTupleFinset] at hf
    rcases hf.2 0 with h0U | ⟨i', hi'ne, _⟩
    · exact Finset.mem_image.mpr ⟨f 0, h0U, funext fun i ↦ by fin_cases i; rfl⟩
    · exact False.elim (hi'ne (by fin_cases i'; rfl))
  have hcard : (badTupleFinset q U Finset.univ 1).card ≤ U.card :=
    (Finset.card_le_card hsubU).trans Finset.card_image_le
  have hk_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hcard_r : ((badTupleFinset q U Finset.univ 1).card : ℝ) ≤ (k : ℝ) := by
    exact_mod_cast (le_trans hcard (by omega : U.card ≤ k))
  have hexp32 : Real.exp (3 / 2 : ℝ) < 28 := by
    have hsplit : Real.exp (3 / 2 : ℝ) = Real.exp 1 * Real.exp (1 / 2 : ℝ) := by
      rw [← Real.exp_add]; norm_num
    have hmul := mul_lt_mul'' exp_one_lt_272 exp_half_lt_two
      (Real.exp_pos 1).le (Real.exp_pos _).le
    linarith
  have hinv : (1 : ℝ) / 28 ≤ Real.exp (-3 / 2 * (1 : ℝ)) := by
    have hneg : (-3 / 2 * (1 : ℝ)) = -(3 / 2 : ℝ) := by norm_num
    rw [hneg, Real.exp_neg, one_div]
    exact inv_anti₀ (Real.exp_pos _) hexp32.le
  calc
    ((badTupleFinset q U Finset.univ 1).card : ℝ)
        ≤ (k : ℝ) := hcard_r
    _ = ((q : ℝ) ^ 1) * (1 / 28) := by dsimp [q]; push_cast; ring
    _ ≤ ((q : ℝ) ^ 1) * Real.exp (-3 / 2 * (1 : ℝ)) :=
        mul_le_mul_of_nonneg_left hinv (by positivity)

private lemma card_badTupleFinset_univ_le_exp_two {k : ℕ} (hk : 2 ≤ k)
    {U : Finset (Fin (28 * k))} (hU : U.card ≤ k - 2) :
    ((badTupleFinset (28 * k) U Finset.univ 2).card : ℝ) ≤
      ((28 * k : ℕ) : ℝ) ^ 2 * Real.exp (-3 / 2 * (2 : ℝ)) := by
  let q : ℕ := 28 * k
  let S_U : Finset (Fin 2 → Fin q) := Fintype.piFinset fun _ : Fin 2 ↦ U
  let S_diag : Finset (Fin 2 → Fin q) :=
    (Finset.univ : Finset (Fin q)).image (fun x : Fin q ↦ fun _ : Fin 2 ↦ x)
  have hsub : badTupleFinset q U Finset.univ 2 ⊆ S_U ∪ S_diag := by
    intro f hf
    rw [mem_badTupleFinset] at hf
    by_cases heq : f 0 = f 1
    · refine Finset.mem_union_right S_U (Finset.mem_image.mpr ⟨f 0, Finset.mem_univ _, ?_⟩)
      ext i; fin_cases i <;> simp [heq]
    · refine Finset.mem_union_left S_diag (Fintype.mem_piFinset.mpr fun i ↦ ?_)
      rcases hf.2 i with hiU | ⟨i', hi'ne, hi'eq⟩
      · exact hiU
      · fin_cases i <;> fin_cases i'
        · exact absurd rfl hi'ne
        · exact absurd hi'eq.symm heq
        · exact absurd hi'eq heq
        · exact absurd rfl hi'ne
  have hcard_le : (badTupleFinset q U Finset.univ 2).card ≤ U.card ^ 2 + q := by
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le S_U S_diag
    have hSU : S_U.card = U.card ^ 2 := by simp [S_U]
    have hSdiag : S_diag.card ≤ q := by
      simpa [S_diag] using
        (Finset.card_image_le (s := (Finset.univ : Finset (Fin q)))
          (f := fun x : Fin q ↦ fun _ : Fin 2 ↦ x))
    omega
  have hk_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hUk : (U.card : ℝ) ≤ (k : ℝ) := by exact_mod_cast (le_trans hU (Nat.sub_le k 2))
  have hcard_r : ((badTupleFinset q U Finset.univ 2).card : ℝ) ≤ 15 * (k : ℝ) ^ 2 := by
    have h1 : ((badTupleFinset q U Finset.univ 2).card : ℝ) ≤ (U.card : ℝ) ^ 2 + (q : ℝ) := by
      exact_mod_cast hcard_le
    have h2 : (U.card : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hUk 2
    have hq_eq : (q : ℝ) = 28 * (k : ℝ) := by dsimp [q]; push_cast; ring
    have hk_sq : 28 * (k : ℝ) ≤ 14 * (k : ℝ) ^ 2 := by nlinarith
    linarith
  have hexp3 : Real.exp 3 < 784 / 15 := by
    have h3 : Real.exp ((3 : ℕ) : ℝ) < (272 / 100 : ℝ) ^ 3 := exp_nat_lt_272_pow (by decide)
    norm_num at h3 ⊢; linarith
  have hinv : (15 : ℝ) / 784 ≤ Real.exp (-3 / 2 * (2 : ℝ)) := by
    have hneg : (-3 / 2 * (2 : ℝ)) = -3 := by norm_num
    rw [hneg, Real.exp_neg, show (15 : ℝ) / 784 = (784 / 15 : ℝ)⁻¹ by norm_num]
    exact inv_anti₀ (Real.exp_pos 3) hexp3.le
  calc
    ((badTupleFinset q U Finset.univ 2).card : ℝ)
        ≤ 15 * (k : ℝ) ^ 2 := hcard_r
    _ = ((q : ℝ) ^ 2) * (15 / 784) := by dsimp [q]; push_cast; ring
    _ ≤ ((q : ℝ) ^ 2) * Real.exp (-3 / 2 * (2 : ℝ)) :=
        mul_le_mul_of_nonneg_left hinv (by positivity)

private lemma card_badTupleFinset_univ_le_exp_three {k : ℕ} (hk : 3 ≤ k)
    {U : Finset (Fin (28 * k))} (hU : U.card ≤ k - 3) :
    ((badTupleFinset (28 * k) U Finset.univ 3).card : ℝ) ≤
      ((28 * k : ℕ) : ℝ) ^ 3 * Real.exp (-3 / 2 * (3 : ℝ)) := by
  let q : ℕ := 28 * k
  let S_U : Finset (Fin 3 → Fin q) := Fintype.piFinset fun _ : Fin 3 ↦ U
  let g01 : Fin q → Fin q → (Fin 3 → Fin q) := fun x y i ↦
    if i = 0 then x else if i = 1 then x else y
  let g02 : Fin q → Fin q → (Fin 3 → Fin q) := fun x y i ↦
    if i = 0 then x else if i = 1 then y else x
  let g12 : Fin q → Fin q → (Fin 3 → Fin q) := fun x y i ↦ if i = 0 then y else x
  let S01 : Finset (Fin 3 → Fin q) :=
    (Finset.univ : Finset (Fin q)).biUnion fun x ↦ (insert x U).image (g01 x)
  let S02 : Finset (Fin 3 → Fin q) :=
    (Finset.univ : Finset (Fin q)).biUnion fun x ↦ (insert x U).image (g02 x)
  let S12 : Finset (Fin 3 → Fin q) :=
    (Finset.univ : Finset (Fin q)).biUnion fun x ↦ (insert x U).image (g12 x)
  have hsub : badTupleFinset q U Finset.univ 3 ⊆ S_U ∪ (S01 ∪ (S02 ∪ S12)) := by
    intro f hf
    rw [mem_badTupleFinset] at hf
    by_cases h01 : f 0 = f 1
    · refine Finset.mem_union_right _ (Finset.mem_union_left _ ?_)
      refine Finset.mem_biUnion.mpr ⟨f 0, Finset.mem_univ _, Finset.mem_image.mpr ⟨f 2, ?_, ?_⟩⟩
      · rcases hf.2 2 with h2U | ⟨i', hi'ne, hi'eq⟩
        · exact Finset.mem_insert_of_mem h2U
        · fin_cases i'
          · exact Finset.mem_insert.mpr (Or.inl hi'eq.symm)
          · exact Finset.mem_insert.mpr (Or.inl (hi'eq.symm.trans h01.symm))
          · exact absurd rfl hi'ne
      · ext i; fin_cases i <;> simp [g01, h01]
    · by_cases h02 : f 0 = f 2
      · refine Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _ ?_))
        refine Finset.mem_biUnion.mpr ⟨f 0, Finset.mem_univ _, Finset.mem_image.mpr ⟨f 1, ?_, ?_⟩⟩
        · rcases hf.2 1 with h1U | ⟨i', hi'ne, hi'eq⟩
          · exact Finset.mem_insert_of_mem h1U
          · fin_cases i'
            · exact Finset.mem_insert.mpr (Or.inl hi'eq.symm)
            · exact absurd rfl hi'ne
            · exact Finset.mem_insert.mpr (Or.inl (hi'eq.symm.trans h02.symm))
        · ext i; fin_cases i <;> simp [g02, h02]
      · by_cases h12 : f 1 = f 2
        · refine Finset.mem_union_right _
            (Finset.mem_union_right _ (Finset.mem_union_right _ ?_))
          refine Finset.mem_biUnion.mpr
            ⟨f 1, Finset.mem_univ _, Finset.mem_image.mpr ⟨f 0, ?_, ?_⟩⟩
          · rcases hf.2 0 with h0U | ⟨i', hi'ne, hi'eq⟩
            · exact Finset.mem_insert_of_mem h0U
            · fin_cases i'
              · exact absurd rfl hi'ne
              · exact Finset.mem_insert.mpr (Or.inl hi'eq.symm)
              · exact Finset.mem_insert.mpr (Or.inl (hi'eq.symm.trans h12.symm))
          · ext i; fin_cases i <;> simp [g12, h12]
        · refine Finset.mem_union_left _ (Fintype.mem_piFinset.mpr fun i ↦ ?_)
          rcases hf.2 i with hiU | ⟨i', hi'ne, hi'eq⟩
          · exact hiU
          · fin_cases i <;> fin_cases i' <;> simp_all
  have hbi_le : ∀ g : Fin q → Fin q → (Fin 3 → Fin q),
      ((Finset.univ : Finset (Fin q)).biUnion fun x ↦ (insert x U).image (g x)).card ≤
        q * (U.card + 1) := by
    intro g
    refine Finset.card_biUnion_le.trans ?_
    calc
      ∑ x ∈ (Finset.univ : Finset (Fin q)), ((insert x U).image (g x)).card
          ≤ ∑ x ∈ (Finset.univ : Finset (Fin q)), (insert x U).card :=
            Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le
      _ ≤ ∑ _x ∈ (Finset.univ : Finset (Fin q)), (U.card + 1) :=
            Finset.sum_le_sum fun x _ ↦ Finset.card_insert_le x U
      _ = q * (U.card + 1) := by simp [q]
  have hcard_le :
      (badTupleFinset q U Finset.univ 3).card ≤ U.card ^ 3 + 3 * (q * (U.card + 1)) := by
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le S_U (S01 ∪ (S02 ∪ S12))
    have h3 := Finset.card_union_le S01 (S02 ∪ S12)
    have h4 := Finset.card_union_le S02 S12
    have hSU : S_U.card = U.card ^ 3 := by simp [S_U]
    have h01' := hbi_le g01
    have h02' := hbi_le g02
    have h12' := hbi_le g12
    calc
      (badTupleFinset q U Finset.univ 3).card
          ≤ (S_U ∪ (S01 ∪ (S02 ∪ S12))).card := h1
      _ ≤ S_U.card + (S01.card + (S02.card + S12.card)) := by omega
      _ ≤ U.card ^ 3 + (q * (U.card + 1) + (q * (U.card + 1) + q * (U.card + 1))) := by
          rw [hSU]; gcongr
      _ = U.card ^ 3 + 3 * (q * (U.card + 1)) := by ring
  have hk_r : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hUk : (U.card : ℝ) ≤ (k : ℝ) := by exact_mod_cast (le_trans hU (Nat.sub_le k 3))
  have hU1k : (U.card : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (by omega : U.card + 1 ≤ k)
  have hcard_r : ((badTupleFinset q U Finset.univ 3).card : ℝ) ≤ 29 * (k : ℝ) ^ 3 := by
    have h1 :
        ((badTupleFinset q U Finset.univ 3).card : ℝ) ≤
          (U.card : ℝ) ^ 3 + 3 * ((q : ℝ) * ((U.card : ℝ) + 1)) := by
      exact_mod_cast hcard_le
    have h2 : (U.card : ℝ) ^ 3 ≤ (k : ℝ) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hUk 3
    have hq_eq : (q : ℝ) = 28 * (k : ℝ) := by dsimp [q]; push_cast; ring
    have h3 : 3 * ((q : ℝ) * ((U.card : ℝ) + 1)) ≤ 3 * ((28 * (k : ℝ)) * (k : ℝ)) := by
      gcongr; rw [hq_eq]
    have hk_cube : 84 * (k : ℝ) ^ 2 ≤ 28 * (k : ℝ) ^ 3 := by nlinarith
    linarith
  have hexp92 : Real.exp (9 / 2 : ℝ) < 21952 / 29 := by
    have h1 := exp_nine_halves_lt; norm_num at h1 ⊢; linarith
  have hinv : (29 : ℝ) / 21952 ≤ Real.exp (-3 / 2 * (3 : ℝ)) := by
    have hneg : (-3 / 2 * (3 : ℝ)) = -(9 / 2 : ℝ) := by norm_num
    rw [hneg, Real.exp_neg, show (29 : ℝ) / 21952 = (21952 / 29 : ℝ)⁻¹ by norm_num]
    exact inv_anti₀ (Real.exp_pos _) hexp92.le
  calc
    ((badTupleFinset q U Finset.univ 3).card : ℝ)
        ≤ 29 * (k : ℝ) ^ 3 := hcard_r
    _ = ((q : ℝ) ^ 3) * (29 / 21952) := by dsimp [q]; push_cast; ring
    _ ≤ ((q : ℝ) ^ 3) * Real.exp (-3 / 2 * (3 : ℝ)) :=
        mul_le_mul_of_nonneg_left hinv (by positivity)

private lemma card_badTupleFinset_univ_le_exp {k r : ℕ}
    (hk : 2 ≤ k) (hr : 1 ≤ r) (hrk : r ≤ k)
    {U : Finset (Fin (28 * k))} (hU : U.card ≤ k - r) :
    ((badTupleFinset (28 * k) U Finset.univ r).card : ℝ) ≤
      ((28 * k : ℕ) : ℝ) ^ r * Real.exp (-3 / 2 * (r : ℝ)) := by
  rcases eq_or_lt_of_le hr with rfl | hr2
  · simpa using card_badTupleFinset_univ_le_exp_one hk hU
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hr2) with rfl | hr3
  · simpa using card_badTupleFinset_univ_le_exp_two hk hU
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hr3) with rfl | hr4
  · simpa using card_badTupleFinset_univ_le_exp_three (by omega) hU
  have hr4' : 4 ≤ r := Nat.succ_le_of_lt hr4
  let q : ℕ := 28 * k
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  let lam : ℝ := (r : ℝ) / (6 * (k : ℝ))
  have hlam_pos : 0 < lam := by positivity
  have hlam_le : lam ≤ 1 / 6 := by
    dsimp [lam]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have hrk_r : (r : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hrk
    linarith
  have hegf := card_badTupleFinset_univ_le_of_egf q U r hlam_pos
  have hexp_sub := exp_sub_self_le_exp_sq hlam_pos.le hlam_le
  have hsub_nonneg : 0 ≤ Real.exp lam - lam := by linarith [Real.add_one_le_exp lam]
  have hpow_sub :
      Real.exp lam ^ U.card * (Real.exp lam - lam) ^ (q - U.card) ≤
        Real.exp (77 / 180 * (r : ℝ)) := by
    have h1 :
        Real.exp lam ^ U.card * (Real.exp lam - lam) ^ (q - U.card) ≤
          Real.exp lam ^ U.card * Real.exp (11 / 20 * lam ^ 2) ^ (q - U.card) := by
      gcongr
    have h2 :
        Real.exp lam ^ U.card * Real.exp (11 / 20 * lam ^ 2) ^ (q - U.card) =
          Real.exp ((U.card : ℝ) * lam + ((q - U.card : ℕ) : ℝ) * (11 / 20 * lam ^ 2)) := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
    rw [h2] at h1
    refine h1.trans (Real.exp_le_exp.mpr ?_)
    have hU_le : (U.card : ℝ) ≤ (k : ℝ) - (r : ℝ) := by
      have : ((k - r : ℕ) : ℝ) = (k : ℝ) - (r : ℝ) := Nat.cast_sub hrk
      exact_mod_cast (this ▸ Nat.cast_le.mpr hU)
    have hqU_le : ((q - U.card : ℕ) : ℝ) ≤ 28 * (k : ℝ) := by
      exact_mod_cast Nat.sub_le q U.card
    have hbound1 :
        (U.card : ℝ) * lam + ((q - U.card : ℕ) : ℝ) * (11 / 20 * lam ^ 2) ≤
          ((k : ℝ) - (r : ℝ)) * lam + 28 * (k : ℝ) * (11 / 20 * lam ^ 2) :=
      add_le_add (mul_le_mul_of_nonneg_right hU_le hlam_pos.le)
        (mul_le_mul_of_nonneg_right hqU_le (by positivity))
    have hid :
        ((k : ℝ) - (r : ℝ)) * lam + 28 * (k : ℝ) * (11 / 20 * lam ^ 2) =
          (r : ℝ) * ((1 - (r : ℝ) / (k : ℝ)) / 6 + 77 / 180 * ((r : ℝ) / (k : ℝ))) := by
      dsimp [lam]; field_simp [hk_pos.ne']; ring
    have hrk_div : (r : ℝ) / (k : ℝ) ≤ 1 := (div_le_one hk_pos).mpr (Nat.cast_le.mpr hrk)
    have hnonneg : 0 ≤ 1 - (r : ℝ) / (k : ℝ) := sub_nonneg.mpr hrk_div
    have hlin :
        (1 - (r : ℝ) / (k : ℝ)) / 6 + 77 / 180 * ((r : ℝ) / (k : ℝ)) ≤ 77 / 180 := by
      nlinarith
    calc
      (U.card : ℝ) * lam + ((q - U.card : ℕ) : ℝ) * (11 / 20 * lam ^ 2)
          ≤ (r : ℝ) * ((1 - (r : ℝ) / (k : ℝ)) / 6 + 77 / 180 * ((r : ℝ) / (k : ℝ))) :=
            hbound1.trans_eq hid
      _ ≤ (r : ℝ) * (77 / 180) := mul_le_mul_of_nonneg_left hlin hr_pos.le
      _ = 77 / 180 * (r : ℝ) := mul_comm _ _
  have hfact := factorial_le_exp_mul_pow r (by omega)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by dsimp [q]; positivity
  have he_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have hmain_eq :
      (Real.exp 1 * (r : ℝ) * ((r : ℝ) / Real.exp 1) ^ r) / lam ^ r *
          Real.exp (77 / 180 * (r : ℝ)) =
        (q : ℝ) ^ r * Real.exp (-3 / 2 * (r : ℝ)) *
          (Real.exp 1 * (r : ℝ) * (3 / 14 * Real.exp (167 / 180)) ^ r) := by
    have hexp_split :
        (1 / Real.exp 1) ^ r * Real.exp (77 / 180 * (r : ℝ)) =
          Real.exp (-3 / 2 * (r : ℝ)) * Real.exp (167 / 180) ^ r := by
      have h1 : (1 / Real.exp 1) ^ r = Real.exp (-1 * (r : ℝ)) := by
        rw [one_div, ← Real.exp_neg, ← Real.exp_nat_mul]; congr 1; ring
      rw [h1, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have halg :
        (Real.exp 1 * (r : ℝ) * ((r : ℝ) / Real.exp 1) ^ r) / lam ^ r =
          (q : ℝ) ^ r * (Real.exp 1 * (r : ℝ) * (3 / 14 : ℝ) ^ r) * (1 / Real.exp 1) ^ r := by
      dsimp [q, lam]; push_cast
      rw [div_pow, div_pow, div_pow, div_pow]
      field_simp [hk_pos.ne', hr_pos.ne', he_pos.ne']
      have h614 : (6 * (k : ℝ)) ^ r * 14 ^ r = ((k : ℝ) * 28) ^ r * 3 ^ r * 1 ^ r := by
        rw [one_pow, mul_one, ← mul_pow, ← mul_pow]; congr 1; ring
      linarith
    rw [halg]
    calc
      (q : ℝ) ^ r * (Real.exp 1 * (r : ℝ) * (3 / 14 : ℝ) ^ r) * (1 / Real.exp 1) ^ r *
          Real.exp (77 / 180 * (r : ℝ))
          = (q : ℝ) ^ r * (Real.exp 1 * (r : ℝ) * (3 / 14 : ℝ) ^ r) *
              ((1 / Real.exp 1) ^ r * Real.exp (77 / 180 * (r : ℝ))) := by ring
      _ = (q : ℝ) ^ r * (Real.exp 1 * (r : ℝ) * (3 / 14 : ℝ) ^ r) *
            (Real.exp (-3 / 2 * (r : ℝ)) * Real.exp (167 / 180) ^ r) := by rw [hexp_split]
      _ = (q : ℝ) ^ r * Real.exp (-3 / 2 * (r : ℝ)) *
            (Real.exp 1 * (r : ℝ) * (3 / 14 * Real.exp (167 / 180)) ^ r) := by
          rw [mul_pow]; ring
  have hbase_le : 3 / 14 * Real.exp (167 / 180) ≤ 544 / 1000 := by
    have h13 : (193 / 180 : ℝ) ≤ Real.exp (13 / 180) := by
      linarith [Real.add_one_le_exp (13 / 180 : ℝ)]
    have hexp_eq : Real.exp (167 / 180 : ℝ) = Real.exp 1 / Real.exp (13 / 180 : ℝ) := by
      rw [← Real.exp_sub]; norm_num
    rw [hexp_eq]
    have hdiv : Real.exp 1 / Real.exp (13 / 180 : ℝ) < (272 / 100 : ℝ) / (193 / 180 : ℝ) := by
      rw [div_lt_div_iff₀ (Real.exp_pos _) (by norm_num)]
      have h272 := exp_one_lt_272; nlinarith
    linarith
  have hpow_base :
      Real.exp 1 * (r : ℝ) * (3 / 14 * Real.exp (167 / 180)) ^ r ≤
        Real.exp 1 * (r : ℝ) * (544 / 1000 : ℝ) ^ r := by gcongr
  have hle_one : Real.exp 1 * (r : ℝ) * (3 / 14 * Real.exp (167 / 180)) ^ r ≤ 1 :=
    hpow_base.trans (exp_one_mul_nat_mul_pow_le_one r hr4')
  calc
    ((badTupleFinset q U Finset.univ r).card : ℝ)
        ≤ (r.factorial : ℝ) / lam ^ r *
            (Real.exp lam ^ U.card * (Real.exp lam - lam) ^ (q - U.card)) := hegf
    _ ≤ (Real.exp 1 * (r : ℝ) * ((r : ℝ) / Real.exp 1) ^ r) / lam ^ r *
          Real.exp (77 / 180 * (r : ℝ)) := by gcongr
    _ = (q : ℝ) ^ r * Real.exp (-3 / 2 * (r : ℝ)) *
          (Real.exp 1 * (r : ℝ) * (3 / 14 * Real.exp (167 / 180)) ^ r) := hmain_eq
    _ ≤ (q : ℝ) ^ r * Real.exp (-3 / 2 * (r : ℝ)) * 1 :=
        mul_le_mul_of_nonneg_left hle_one (by positivity)
    _ = (q : ℝ) ^ r * Real.exp (-3 / 2 * (r : ℝ)) := mul_one _

/-! ### Union bound over `(S, B₁)` and analytic inequalities for Corollary 3.5 -/

private def badBlockFor (q n : ℕ) (S B₁ : Finset (Fin n)) :
    Finset (Fin n → Fin q) :=
  Finset.univ.filter fun v : Fin n → Fin q ↦
    ¬ ∃ i ∈ B₁, ∀ j ∈ S, j ≠ i → v j ≠ v i

private lemma mem_badBlockFor {q n : ℕ} {S B₁ : Finset (Fin n)} {v : Fin n → Fin q} :
    v ∈ badBlockFor q n S B₁ ↔ ¬ ∃ i ∈ B₁, ∀ j ∈ S, j ≠ i → v j ≠ v i := by
  simp [badBlockFor]

private lemma card_badBlockFor_le {k r n : ℕ}
    (hk : 2 ≤ k) (hr : 1 ≤ r) (hrk : r ≤ k) (hkn : k ≤ n)
    {S B₁ : Finset (Fin n)} (hS : S.card = k) (hB₁S : B₁ ⊆ S) (hB₁ : B₁.card = r) :
    ((badBlockFor (28 * k) n S B₁).card : ℝ) ≤
      ((28 * k : ℕ) : ℝ) ^ n * Real.exp (-3 / 2 * (r : ℝ)) := by
  classical
  let q : ℕ := 28 * k
  let B₂ : Finset (Fin n) := S \ B₁
  have hB₂_card : B₂.card = k - r := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hB₁S, hS, hB₁]
  let Brest : Finset (Fin n) := Finset.univ \ B₁
  have hBrest_card : Brest.card = n - r := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hB₁]
  let e₁ : Fin r ≃ B₁ := (B₁.equivFinOfCardEq hB₁).symm
  let e₂ : Fin (n - r) ≃ Brest := (Brest.equivFinOfCardEq hBrest_card).symm
  let splitFun : (Fin n → Fin q) → (Fin r → Fin q) × (Fin (n - r) → Fin q) :=
    fun v ↦ (fun a ↦ v (e₁ a).1, fun b ↦ v (e₂ b).1)
  have hsplit_inj : Function.Injective splitFun := by
    intro v₁ v₂ hEq
    funext j
    by_cases hj : j ∈ B₁
    · simpa [splitFun] using congrFun (Prod.ext_iff.mp hEq).1 (e₁.symm ⟨j, hj⟩)
    · have hj_rest : j ∈ Brest := Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩
      simpa [splitFun] using congrFun (Prod.ext_iff.mp hEq).2 (e₂.symm ⟨j, hj_rest⟩)
  let Uof : (Fin (n - r) → Fin q) → Finset (Fin q) := fun g ↦
    B₂.attach.image fun x ↦
      g (e₂.symm ⟨x.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x.1, (Finset.mem_sdiff.mp x.2).2⟩⟩)
  have hUof_card : ∀ g, (Uof g).card ≤ k - r := fun g ↦
    Finset.card_image_le.trans (by simpa [B₂] using hB₂_card.le)
  let target : Finset ((Fin r → Fin q) × (Fin (n - r) → Fin q)) :=
    ((Finset.univ : Finset (Fin (n - r) → Fin q)).sigma fun g ↦
      badTupleFinset q (Uof g) Finset.univ r).map
      ⟨fun p ↦ (p.2, p.1), fun ⟨g₁, f₁⟩ ⟨g₂, f₂⟩ h ↦ by
        rcases Prod.ext_iff.mp h with ⟨rfl, rfl⟩; rfl⟩
  have himg_sub : (badBlockFor q n S B₁).image splitFun ⊆ target := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨v, hv, rfl⟩
    rw [mem_badBlockFor] at hv
    push Not at hv
    refine Finset.mem_map.mpr ⟨⟨fun b ↦ v (e₂ b).1, fun a ↦ v (e₁ a).1⟩,
      Finset.mem_sigma.mpr ⟨Finset.mem_univ _, mem_badTupleFinset.mpr ⟨fun _ ↦ Finset.mem_univ _,
        fun a ↦ ?_⟩⟩, rfl⟩
    obtain ⟨j, hjS, hjne, hjv⟩ := hv (e₁ a).1 (e₁ a).2
    by_cases hjB₁ : j ∈ B₁
    · refine Or.inr ⟨e₁.symm ⟨j, hjB₁⟩, fun hEq ↦ hjne ?_, ?_⟩
      · simpa using congrArg (fun x ↦ (e₁ x).1) hEq
      · simpa using hjv
    · have hjB₂ : j ∈ B₂ := Finset.mem_sdiff.mpr ⟨hjS, hjB₁⟩
      refine Or.inl (Finset.mem_image.mpr ⟨⟨j, hjB₂⟩, Finset.mem_attach B₂ _, ?_⟩)
      simp [hjv]
  have hcard_nat :
      (badBlockFor q n S B₁).card ≤
        ∑ g : Fin (n - r) → Fin q, (badTupleFinset q (Uof g) Finset.univ r).card := by
    have h1 : (badBlockFor q n S B₁).card = ((badBlockFor q n S B₁).image splitFun).card :=
      (Finset.card_image_of_injective _ hsplit_inj).symm
    have h2 : ((badBlockFor q n S B₁).image splitFun).card ≤ target.card :=
      Finset.card_le_card himg_sub
    have h3 :
        target.card =
          ∑ g : Fin (n - r) → Fin q, (badTupleFinset q (Uof g) Finset.univ r).card := by
      simp [target]
    omega
  have hcard_real :
      ((badBlockFor q n S B₁).card : ℝ) ≤
        ∑ _g : Fin (n - r) → Fin q, (q : ℝ) ^ r * Real.exp (-3 / 2 * (r : ℝ)) := by
    have h1 :
        ((badBlockFor q n S B₁).card : ℝ) ≤
          ∑ g : Fin (n - r) → Fin q, ((badTupleFinset q (Uof g) Finset.univ r).card : ℝ) := by
      exact_mod_cast hcard_nat
    exact h1.trans (Finset.sum_le_sum fun g _ ↦
      card_badTupleFinset_univ_le_exp hk hr hrk (hUof_card g))
  have hpow_nr : (q : ℝ) ^ (n - r) * (q : ℝ) ^ r = (q : ℝ) ^ n := by
    rw [← pow_add, Nat.sub_add_cancel (le_trans hrk hkn)]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_pow] at hcard_real
  calc
    ((badBlockFor q n S B₁).card : ℝ)
        ≤ (q : ℝ) ^ (n - r) * ((q : ℝ) ^ r * Real.exp (-3 / 2 * (r : ℝ))) := hcard_real
    _ = ((q : ℝ) ^ (n - r) * (q : ℝ) ^ r) * Real.exp (-3 / 2 * (r : ℝ)) := by ring
    _ = (q : ℝ) ^ n * Real.exp (-3 / 2 * (r : ℝ)) := by rw [hpow_nr]

private lemma exists_good_qary_matrix {k r m n : ℕ}
    (hk : 2 ≤ k) (hr : 1 ≤ r) (hrk : r ≤ k) (hkn : k ≤ n)
    (hm : (k : ℝ) * Real.log ((n : ℝ) / (k : ℝ)) < (m : ℝ) * (r : ℝ))
    (hlog : 9 / 2 < Real.log ((n : ℝ) / (k : ℝ))) :
    ∃ Q : Matrix (Fin m) (Fin n) (Fin (28 * k)),
      ∀ S : Finset (Fin n), S.card = k →
        ∀ B₁ ⊆ S, B₁.card = r →
          ∃ b : Fin m, ∃ i ∈ B₁, ∀ j ∈ S, j ≠ i → Q b j ≠ Q b i := by
  classical
  let q : ℕ := 28 * k
  let pairs : Finset (Σ _ : Finset (Fin n), Finset (Fin n)) :=
    (Finset.univ : Finset (Fin n)).powersetCard k |>.sigma fun S ↦ S.powersetCard r
  have hpairs_card : pairs.card = n.choose k * k.choose r := by
    rw [Finset.card_sigma]
    have hconst :
        (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k, (S.powersetCard r).card) =
          ∑ _S ∈ (Finset.univ : Finset (Fin n)).powersetCard k, k.choose r := by
      refine Finset.sum_congr rfl fun S hS ↦ ?_
      rw [Finset.card_powersetCard, (Finset.mem_powersetCard.mp hS).2]
    rw [hconst, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
  let badMat : (Σ _ : Finset (Fin n), Finset (Fin n)) → Finset (Fin m → Fin n → Fin q) :=
    fun p ↦ Fintype.piFinset fun _ : Fin m ↦ badBlockFor q n p.1 p.2
  let allBad : Finset (Fin m → Fin n → Fin q) := pairs.biUnion badMat
  have hbadMat_le : ∀ p ∈ pairs,
      ((badMat p).card : ℝ) ≤
        ((q : ℝ) ^ n) ^ m * Real.exp (-3 / 2 * (m : ℝ) * (r : ℝ)) := by
    intro p hp
    rcases Finset.mem_sigma.mp hp with ⟨hS, hB₁⟩
    rw [Finset.mem_powersetCard] at hS hB₁
    have hcard :
        ((badMat p).card : ℝ) = ((badBlockFor q n p.1 p.2).card : ℝ) ^ m := by
      dsimp [badMat]
      rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        Nat.cast_pow]
    rw [hcard]
    have hpow := pow_le_pow_left₀ (Nat.cast_nonneg _)
      (card_badBlockFor_le hk hr hrk hkn hS.2 hB₁.1 hB₁.2) m
    have hexp :
        ((q : ℝ) ^ n * Real.exp (-3 / 2 * (r : ℝ))) ^ m =
          ((q : ℝ) ^ n) ^ m * Real.exp (-3 / 2 * (m : ℝ) * (r : ℝ)) := by
      rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
    exact hpow.trans_eq hexp
  have hallBad_le :
      (allBad.card : ℝ) ≤
        (n.choose k : ℝ) * (k.choose r : ℝ) *
          (((q : ℝ) ^ n) ^ m * Real.exp (-3 / 2 * (m : ℝ) * (r : ℝ))) := by
    have h1 : (allBad.card : ℝ) ≤ ∑ p ∈ pairs, ((badMat p).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    have h2 :
        (∑ p ∈ pairs, ((badMat p).card : ℝ)) ≤
          ∑ _p ∈ pairs, ((q : ℝ) ^ n) ^ m * Real.exp (-3 / 2 * (m : ℝ) * (r : ℝ)) :=
      Finset.sum_le_sum hbadMat_le
    rw [Finset.sum_const, hpairs_card, nsmul_eq_mul] at h2
    push_cast at h2
    calc
      (allBad.card : ℝ) ≤ ∑ p ∈ pairs, ((badMat p).card : ℝ) := h1
      _ ≤ (n.choose k : ℝ) * (k.choose r : ℝ) *
            (((q : ℝ) ^ n) ^ m * Real.exp (-3 / 2 * (m : ℝ) * (r : ℝ))) := h2
      _ = _ := by ring
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnk_choose :
      (n.choose k : ℝ) ≤ Real.exp ((k : ℝ) + (k : ℝ) * Real.log ((n : ℝ) / (k : ℝ))) := by
    have h1 := choose_le_mul_exp_div_pow n k (by omega)
    have heq :
        ((Real.exp 1 * (n : ℝ)) / (k : ℝ)) ^ k =
          Real.exp ((k : ℝ) + (k : ℝ) * Real.log ((n : ℝ) / (k : ℝ))) := by
      rw [mul_div_assoc, mul_pow, ← Real.exp_nat_mul, mul_one,
        ← Real.rpow_natCast ((n : ℝ) / (k : ℝ)) k,
        Real.rpow_def_of_pos (div_pos hn_pos hk_pos), ← Real.exp_add, mul_comm (Real.log _)]
    exact h1.trans_eq heq
  have hkr_choose : (k.choose r : ℝ) ≤ Real.exp (k : ℝ) := by
    have h1 := choose_le_mul_exp_div_pow k r hr
    have heq :
        ((Real.exp 1 * (k : ℝ)) / (r : ℝ)) ^ r =
          Real.exp ((r : ℝ) + (r : ℝ) * Real.log ((k : ℝ) / (r : ℝ))) := by
      rw [mul_div_assoc, mul_pow, ← Real.exp_nat_mul, mul_one,
        ← Real.rpow_natCast ((k : ℝ) / (r : ℝ)) r,
        Real.rpow_def_of_pos (div_pos hk_pos hr_pos), ← Real.exp_add, mul_comm (Real.log _)]
    have hlog_kr := Real.log_le_sub_one_of_pos (div_pos hk_pos hr_pos)
    have hmul_kr : (r : ℝ) * Real.log ((k : ℝ) / (r : ℝ)) ≤ (k : ℝ) - (r : ℝ) := by
      have h2 := mul_le_mul_of_nonneg_left hlog_kr hr_pos.le
      rwa [mul_sub_one, mul_div_cancel₀ _ hr_pos.ne'] at h2
    exact (h1.trans_eq heq).trans (Real.exp_le_exp.mpr (by linarith))
  have hprob_lt :
      (n.choose k : ℝ) * (k.choose r : ℝ) * Real.exp (-3 / 2 * (m : ℝ) * (r : ℝ)) < 1 := by
    have hprod :
        (n.choose k : ℝ) * (k.choose r : ℝ) * Real.exp (-3 / 2 * (m : ℝ) * (r : ℝ)) ≤
          Real.exp ((k : ℝ) + (k : ℝ) * Real.log ((n : ℝ) / (k : ℝ))) *
            Real.exp (k : ℝ) * Real.exp (-3 / 2 * (m : ℝ) * (r : ℝ)) := by gcongr
    have hexp_eq :
        Real.exp ((k : ℝ) + (k : ℝ) * Real.log ((n : ℝ) / (k : ℝ))) *
            Real.exp (k : ℝ) * Real.exp (-3 / 2 * (m : ℝ) * (r : ℝ)) =
          Real.exp (2 * (k : ℝ) + (k : ℝ) * Real.log ((n : ℝ) / (k : ℝ)) -
            3 / 2 * (m : ℝ) * (r : ℝ)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have hexp_neg :
        2 * (k : ℝ) + (k : ℝ) * Real.log ((n : ℝ) / (k : ℝ)) -
          3 / 2 * (m : ℝ) * (r : ℝ) < 0 := by
      have h1 : 2 * (k : ℝ) < 1 / 2 * ((k : ℝ) * Real.log ((n : ℝ) / (k : ℝ))) := by nlinarith
      linarith
    exact hprod.trans_lt (hexp_eq ▸ Real.exp_lt_one_iff.mpr hexp_neg)
  have hq_pos : (0 : ℝ) < ((q : ℝ) ^ n) ^ m := by dsimp [q]; positivity
  have hallBad_lt :
      allBad.card < (Finset.univ : Finset (Fin m → Fin n → Fin q)).card := by
    have huniv :
        ((Finset.univ : Finset (Fin m → Fin n → Fin q)).card : ℝ) = ((q : ℝ) ^ n) ^ m := by simp
    have hlt_r : (allBad.card : ℝ) < ((q : ℝ) ^ n) ^ m := by
      have hmul := mul_lt_mul_of_pos_right hprob_lt hq_pos; linarith
    exact Nat.cast_lt.mp (hlt_r.trans_eq huniv.symm)
  obtain ⟨Q, _, hQ_not_bad⟩ := Finset.exists_mem_notMem_of_card_lt_card hallBad_lt
  refine ⟨Q, fun S hS B₁ hB₁S hB₁ ↦ ?_⟩
  by_contra hno
  push Not at hno
  refine hQ_not_bad (Finset.mem_biUnion.mpr ⟨⟨S, B₁⟩, ?_, ?_⟩)
  · exact Finset.mem_sigma.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS⟩,
       Finset.mem_powersetCard.mpr ⟨hB₁S, hB₁⟩⟩
  · dsimp [badMat]
    rw [Fintype.mem_piFinset]
    intro b
    rw [mem_badBlockFor]
    push Not
    exact hno b

private lemma exp_three_add_inv_exp_gt :
    (28 : ℝ) ≤ Real.exp (3 + 1 / Real.exp 1) := by
  have he_lt := exp_one_lt_272
  have he_gt := exp_one_gt_2718
  have hinv : (25 / 68 : ℝ) < 1 / Real.exp 1 := by
    rw [lt_div_iff₀ (Real.exp_pos 1)]; linarith
  have hsum := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / Real.exp 1) 3
  have hsum_eq :
      (∑ i ∈ Finset.range 3, (1 / Real.exp 1) ^ i / (i.factorial : ℝ)) =
        1 + 1 / Real.exp 1 + (1 / Real.exp 1) ^ 2 / 2 := by
    simp [Finset.sum_range_succ]
  rw [hsum_eq] at hsum
  have h_inv_exp : (1435 / 1000 : ℝ) < Real.exp (1 / Real.exp 1) := by
    have hsq : (25 / 68 : ℝ) ^ 2 / 2 < (1 / Real.exp 1) ^ 2 / 2 := by gcongr
    linarith
  have h_exp3 : (2718 / 1000 : ℝ) ^ 3 < Real.exp 3 := by
    have hpow : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    rw [hpow]
    exact pow_lt_pow_left₀ he_gt (by norm_num) (by decide)
  have hsplit : Real.exp (3 + 1 / Real.exp 1) = Real.exp 3 * Real.exp (1 / Real.exp 1) :=
    Real.exp_add 3 (1 / Real.exp 1)
  have hmul : (2718 / 1000 : ℝ) ^ 3 * (1435 / 1000 : ℝ) < Real.exp 3 * Real.exp (1 / Real.exp 1) :=
    mul_lt_mul'' h_exp3 h_inv_exp (by positivity) (by positivity)
  have hprod : (28 : ℝ) < (2718 / 1000 : ℝ) ^ 3 * (1435 / 1000 : ℝ) := by norm_num
  linarith

private lemma log_gt_nine_halves_of_lt {x : ℝ}
    (hxe : Real.exp 1 ≤ x) (hx : 28 * Real.log x < x) :
    9 / 2 < Real.log x := by
  set y : ℝ := Real.log x
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hxe
  have hy1 : 1 ≤ y := by rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hxe
  have hexp_eq : Real.exp y = x := Real.exp_log hx_pos
  by_contra hle
  push Not at hle
  rcases le_or_gt y 2 with hy2 | hy2
  · have h1 : Real.exp y ≤ Real.exp ((2 : ℕ) : ℝ) := Real.exp_le_exp.mpr (by norm_num; exact hy2)
    have h2 : Real.exp ((2 : ℕ) : ℝ) < (272 / 100 : ℝ) ^ 2 := exp_nat_lt_272_pow (by decide)
    have h3 : (272 / 100 : ℝ) ^ 2 < 28 := by norm_num
    have hx_lt : x < 28 := hexp_eq ▸ h1.trans_lt (h2.trans h3)
    linarith
  rcases le_or_gt y 3 with hy3 | hy3
  · have h1 : Real.exp y ≤ Real.exp ((3 : ℕ) : ℝ) := Real.exp_le_exp.mpr (by norm_num; exact hy3)
    have h2 : Real.exp ((3 : ℕ) : ℝ) < (272 / 100 : ℝ) ^ 3 := exp_nat_lt_272_pow (by decide)
    have h3 : (272 / 100 : ℝ) ^ 3 < 56 := by norm_num
    have hx_lt : x < 56 := hexp_eq ▸ h1.trans_lt (h2.trans h3)
    linarith
  rcases le_or_gt y 4 with hy4 | hy4
  · have h1 : Real.exp y ≤ Real.exp ((4 : ℕ) : ℝ) := Real.exp_le_exp.mpr (by norm_num; exact hy4)
    have h2 : Real.exp ((4 : ℕ) : ℝ) < (272 / 100 : ℝ) ^ 4 := exp_nat_lt_272_pow (by decide)
    have h3 : (272 / 100 : ℝ) ^ 4 < 84 := by norm_num
    have hx_lt : x < 84 := hexp_eq ▸ h1.trans_lt (h2.trans h3)
    linarith
  · have h1 : Real.exp y ≤ Real.exp (9 / 2 : ℝ) := Real.exp_le_exp.mpr hle
    have h2 := exp_nine_halves_lt
    have h3 : (272 / 100 : ℝ) ^ 4 * 2 < 112 := by norm_num
    have hx_lt : x < 112 := hexp_eq ▸ h1.trans_lt (h2.trans h3)
    linarith

/-! ### Corollary 3.5 (`\label{cor:selBoundExplicit}`, `main.tex` lines 364–376) -/

/-- **Corollary 3.5 (`\label{cor:selBoundExplicit}`, `main.tex` lines 364–376)**: for
`1 ≤ p ≤ k ≤ n` and `e * k ≤ n`, there exists a `(k, n, d, p)`-selector
`M : Matrix (Fin t) (Fin n) Bool` whose length `t` satisfies
$$t \le \frac{d k}{k - p + 1} \ln(n / k)
  + e^{3 + 1 / e} \frac{k^2}{k - p + 1} \ln(n / k) + 28 k \ln(n / k).$$ -/
theorem exists_isRunlengthSelector_explicit_bound {k d p n : ℕ}
    (hp : 1 ≤ p) (hpk : p ≤ k) (hkn : k ≤ n)
    (hen : Real.exp 1 * (k : ℝ) ≤ (n : ℝ)) :
    ∃ t : ℕ,
      (t : ℝ) ≤
        (d : ℝ) * (k : ℝ) / ((k : ℝ) - (p : ℝ) + 1) * Real.log ((n : ℝ) / (k : ℝ)) +
          Real.exp (3 + 1 / Real.exp 1) * (k : ℝ) ^ 2 / ((k : ℝ) - (p : ℝ) + 1) *
            Real.log ((n : ℝ) / (k : ℝ)) +
          28 * (k : ℝ) * Real.log ((n : ℝ) / (k : ℝ)) ∧
      ∃ M : Matrix (Fin t) (Fin n) Bool, IsRunlengthSelector k d p M := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hden_pos : (0 : ℝ) < (k : ℝ) - (p : ℝ) + 1 := by
    have hpk_r : (p : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hpk
    linarith
  have hratio_ge_e : Real.exp 1 ≤ (n : ℝ) / (k : ℝ) := (le_div_iff₀ hk_pos).mpr hen
  have hlog_ge_one : (1 : ℝ) ≤ Real.log ((n : ℝ) / (k : ℝ)) := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hratio_ge_e
  rcases eq_or_lt_of_le (by omega : 1 ≤ k) with rfl | hk_lt
  · obtain rfl : p = 1 := by omega
    refine ⟨1, ?_, Matrix.of (fun (_ : Fin 1) (_ : Fin n) ↦ true), ?_⟩
    · norm_num at hlog_ge_one ⊢
      have h1 : 0 ≤ (d : ℝ) * Real.log (n : ℝ) := by positivity
      have h2 : 0 ≤ Real.exp (3 + (Real.exp 1)⁻¹) * Real.log (n : ℝ) := by positivity
      linarith
    · rw [isRunlengthSelector_iff]
      refine ⟨fun j ↦ isRunlengthVector_of_hammingWeight_le_one d (hammingWeight_le _),
        fun S hS ↦ ?_⟩
      obtain ⟨c, rfl⟩ := Finset.card_eq_one.mp hS
      have hc : c ∈ isolatedColsIn (Matrix.of (fun (_ : Fin 1) (_ : Fin n) ↦ true)) {c} :=
        mem_isolatedColsIn.mpr ⟨Finset.mem_singleton_self c, ⟨0, Nat.one_pos⟩, rfl,
          fun c' hc' hne ↦ absurd (Finset.mem_singleton.mp hc') hne⟩
      exact Finset.card_pos.mpr ⟨c, hc⟩
  · have hk : 2 ≤ k := hk_lt
    by_cases hcase :
        (n : ℝ) ≤
          Real.exp (3 + 1 / Real.exp 1) * (k : ℝ) ^ 2 / ((k : ℝ) - (p : ℝ) + 1) *
            Real.log ((n : ℝ) / (k : ℝ))
    · refine ⟨n, ?_, idBoolMatrix n, ?_⟩
      · have hterm1 : 0 ≤ (d : ℝ) * (k : ℝ) / ((k : ℝ) - (p : ℝ) + 1) *
            Real.log ((n : ℝ) / (k : ℝ)) := by positivity
        have hterm3 : 0 ≤ 28 * (k : ℝ) * Real.log ((n : ℝ) / (k : ℝ)) := by positivity
        linarith
      · have hsc := (isWeightedRunlengthSuperimposedCode_idBoolMatrix k n d).1
        exact ((isRunlengthSelector_self_iff_isRunlengthSuperimposedCode).mpr hsc).anti_p hpk
    · push Not at hcase
      have hexp_ge28 : (28 : ℝ) ≤ Real.exp (3 + 1 / Real.exp 1) := exp_three_add_inv_exp_gt
      have hden_le_k : (k : ℝ) - (p : ℝ) + 1 ≤ (k : ℝ) := by
        have hp_r : (1 : ℝ) ≤ (p : ℝ) := Nat.one_le_cast.mpr hp
        linarith
      have hk_le_div : (k : ℝ) ≤ (k : ℝ) ^ 2 / ((k : ℝ) - (p : ℝ) + 1) := by
        rw [le_div_iff₀ hden_pos]; nlinarith
      have hlog_lt_ratio : 28 * Real.log ((n : ℝ) / (k : ℝ)) < (n : ℝ) / (k : ℝ) := by
        have hmul : 28 * (k : ℝ) * Real.log ((n : ℝ) / (k : ℝ)) ≤
            Real.exp (3 + 1 / Real.exp 1) * (k : ℝ) ^ 2 / ((k : ℝ) - (p : ℝ) + 1) *
              Real.log ((n : ℝ) / (k : ℝ)) := by
          have h1 : 28 * (k : ℝ) ≤
              Real.exp (3 + 1 / Real.exp 1) * ((k : ℝ) ^ 2 / ((k : ℝ) - (p : ℝ) + 1)) :=
            mul_le_mul hexp_ge28 hk_le_div hk_pos.le (by positivity)
          have h2 := mul_le_mul_of_nonneg_right h1 (by linarith : 0 ≤ Real.log ((n : ℝ) / (k : ℝ)))
          linarith [show Real.exp (3 + 1 / Real.exp 1) *
              ((k : ℝ) ^ 2 / ((k : ℝ) - (p : ℝ) + 1)) * Real.log ((n : ℝ) / (k : ℝ)) =
            Real.exp (3 + 1 / Real.exp 1) * (k : ℝ) ^ 2 / ((k : ℝ) - (p : ℝ) + 1) *
              Real.log ((n : ℝ) / (k : ℝ)) by ring]
        rw [lt_div_iff₀ hk_pos]
        linarith
      have hlog_gt : 9 / 2 < Real.log ((n : ℝ) / (k : ℝ)) :=
        log_gt_nine_halves_of_lt hratio_ge_e hlog_lt_ratio
      let q : ℕ := 28 * k
      let r : ℕ := k - p + 1
      have hr1 : 1 ≤ r := by omega
      have hrk : r ≤ k := by omega
      have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr1
      have hr_cast : (r : ℝ) = (k : ℝ) - (p : ℝ) + 1 := by
        dsimp [r]; rw [Nat.cast_add, Nat.cast_sub hpk, Nat.cast_one]
      let m : ℕ := Nat.floor ((k : ℝ) / (r : ℝ) * Real.log ((n : ℝ) / (k : ℝ))) + 1
      have hm1 : 1 ≤ m := by omega
      have hm_gt : (k : ℝ) * Real.log ((n : ℝ) / (k : ℝ)) < (m : ℝ) * (r : ℝ) := by
        have hfloor := Nat.lt_floor_add_one ((k : ℝ) / (r : ℝ) * Real.log ((n : ℝ) / (k : ℝ)))
        have hm_eq : (m : ℝ) =
            (Nat.floor ((k : ℝ) / (r : ℝ) * Real.log ((n : ℝ) / (k : ℝ))) : ℝ) + 1 := by
          dsimp [m]; push_cast; rfl
        rw [hm_eq]
        have hmul := mul_lt_mul_of_pos_right hfloor hr_pos
        calc
          (k : ℝ) * Real.log ((n : ℝ) / (k : ℝ))
              = (k : ℝ) / (r : ℝ) * Real.log ((n : ℝ) / (k : ℝ)) * (r : ℝ) := by
                field_simp [hr_pos.ne']
          _ < ((Nat.floor ((k : ℝ) / (r : ℝ) * Real.log ((n : ℝ) / (k : ℝ))) : ℝ) + 1) *
                (r : ℝ) := hmul
      obtain ⟨Q, hQ⟩ := exists_good_qary_matrix hk hr1 hrk hkn hm_gt hlog_gt
      let t : ℕ := (m - 1) * (q + d) + q
      refine ⟨t, ?_, trimmedChengExpandMatrix hm1 d Q,
        isRunlengthSelector_trimmedChengExpandMatrix hm1 (by omega) hpk Q hQ⟩
      have hm_sub_le :
          ((m - 1 : ℕ) : ℝ) ≤ (k : ℝ) / (r : ℝ) * Real.log ((n : ℝ) / (k : ℝ)) := by
        have hfloor := Nat.floor_le (by positivity : 0 ≤
          (k : ℝ) / (r : ℝ) * Real.log ((n : ℝ) / (k : ℝ)))
        have hm_eq : ((m - 1 : ℕ) : ℝ) =
            (Nat.floor ((k : ℝ) / (r : ℝ) * Real.log ((n : ℝ) / (k : ℝ))) : ℝ) := by
          simp [m]
        exact hm_eq ▸ hfloor
      have ht_eq : (t : ℝ) = ((m - 1 : ℕ) : ℝ) * (28 * (k : ℝ) + (d : ℝ)) + 28 * (k : ℝ) := by
        dsimp [t, q]; push_cast; ring
      have hmul_qd :
          ((m - 1 : ℕ) : ℝ) * (28 * (k : ℝ) + (d : ℝ)) ≤
            (d : ℝ) * (k : ℝ) / ((k : ℝ) - (p : ℝ) + 1) * Real.log ((n : ℝ) / (k : ℝ)) +
              Real.exp (3 + 1 / Real.exp 1) * (k : ℝ) ^ 2 / ((k : ℝ) - (p : ℝ) + 1) *
                Real.log ((n : ℝ) / (k : ℝ)) := by
        have h1 :
            ((m - 1 : ℕ) : ℝ) * (28 * (k : ℝ) + (d : ℝ)) ≤
              ((k : ℝ) / (r : ℝ) * Real.log ((n : ℝ) / (k : ℝ))) * (28 * (k : ℝ) + (d : ℝ)) :=
          mul_le_mul_of_nonneg_right hm_sub_le (by positivity)
        have h2 :
            ((k : ℝ) / (r : ℝ) * Real.log ((n : ℝ) / (k : ℝ))) * (28 * (k : ℝ) + (d : ℝ)) =
              (d : ℝ) * (k : ℝ) / ((k : ℝ) - (p : ℝ) + 1) * Real.log ((n : ℝ) / (k : ℝ)) +
                28 * (k : ℝ) ^ 2 / ((k : ℝ) - (p : ℝ) + 1) * Real.log ((n : ℝ) / (k : ℝ)) := by
          rw [hr_cast]; ring
        have h3 :
            28 * (k : ℝ) ^ 2 / ((k : ℝ) - (p : ℝ) + 1) * Real.log ((n : ℝ) / (k : ℝ)) ≤
              Real.exp (3 + 1 / Real.exp 1) * (k : ℝ) ^ 2 / ((k : ℝ) - (p : ℝ) + 1) *
                Real.log ((n : ℝ) / (k : ℝ)) := by
          gcongr
        linarith
      have hq_le : 28 * (k : ℝ) ≤ 28 * (k : ℝ) * Real.log ((n : ℝ) / (k : ℝ)) := by
        simpa using mul_le_mul_of_nonneg_left hlog_ge_one (by positivity : (0 : ℝ) ≤ 28 * (k : ℝ))
      linarith

/-- Base-2 logarithm form of Corollary 3.5 (`\label{cor:selBoundExplicit}`, `main.tex` lines
364–376), expressing `ln(n / k)` as `Real.log 2 * Real.logb 2 (n / k)`. -/
theorem exists_isRunlengthSelector_explicit_bound_logb {k d p n : ℕ}
    (hp : 1 ≤ p) (hpk : p ≤ k) (hkn : k ≤ n)
    (hen : Real.exp 1 * (k : ℝ) ≤ (n : ℝ)) :
    ∃ t : ℕ,
      (t : ℝ) ≤
        (d : ℝ) * (k : ℝ) / ((k : ℝ) - (p : ℝ) + 1) *
            (Real.log 2 * Real.logb 2 ((n : ℝ) / (k : ℝ))) +
          Real.exp (3 + 1 / Real.exp 1) * (k : ℝ) ^ 2 / ((k : ℝ) - (p : ℝ) + 1) *
            (Real.log 2 * Real.logb 2 ((n : ℝ) / (k : ℝ))) +
          28 * (k : ℝ) * (Real.log 2 * Real.logb 2 ((n : ℝ) / (k : ℝ))) ∧
      ∃ M : Matrix (Fin t) (Fin n) Bool, IsRunlengthSelector k d p M := by
  have hlogb :
      Real.log ((n : ℝ) / (k : ℝ)) = Real.log 2 * Real.logb 2 ((n : ℝ) / (k : ℝ)) := by
    rw [Real.logb, mul_div_cancel₀ _ (Real.log_pos one_lt_two).ne']
  simpa only [← hlogb] using exists_isRunlengthSelector_explicit_bound hp hpk hkn hen

/-- Existential big-`O` natural-logarithm form of Corollary 3.5 (`\label{cor:selBoundExplicit}`,
`main.tex` lines 364–376): there exists an absolute constant `C > 0` (`C = 28`) such that for all
`1 ≤ p ≤ k ≤ n` with `e * k ≤ n`, there exists a `(k, n, d, p)`-selector of length
`t ≤ (d * k / (k - p + 1) + e ^ (3 + 1 / e) * k ^ 2 / (k - p + 1) + C * k) * ln(n / k)`. -/
theorem exists_isRunlengthSelector_explicit_bound_bigo :
    ∃ C : ℝ, 0 < C ∧ ∀ {k d p n : ℕ},
      1 ≤ p → p ≤ k → k ≤ n → Real.exp 1 * (k : ℝ) ≤ (n : ℝ) →
      ∃ t : ℕ,
        (t : ℝ) ≤
          (d : ℝ) * (k : ℝ) / ((k : ℝ) - (p : ℝ) + 1) * Real.log ((n : ℝ) / (k : ℝ)) +
            Real.exp (3 + 1 / Real.exp 1) * (k : ℝ) ^ 2 / ((k : ℝ) - (p : ℝ) + 1) *
              Real.log ((n : ℝ) / (k : ℝ)) +
            C * (k : ℝ) * Real.log ((n : ℝ) / (k : ℝ)) ∧
        ∃ M : Matrix (Fin t) (Fin n) Bool, IsRunlengthSelector k d p M :=
  ⟨28, by norm_num, fun hp hpk hkn hen ↦
    exists_isRunlengthSelector_explicit_bound hp hpk hkn hen⟩

/-- Existential big-`O` base-2 logarithm form of Corollary 3.5 (`\label{cor:selBoundExplicit}`,
`main.tex` lines 364–376): there exists an absolute constant `C > 0` (`C = 28 * ln 2`) such that
for all `1 ≤ p ≤ k ≤ n` with `e * k ≤ n`, there exists a `(k, n, d, p)`-selector of length
`t ≤ ln 2 * (d * k / (k - p + 1)) * log_2(n / k) +
  ln 2 * (e ^ (3 + 1 / e) * k ^ 2 / (k - p + 1)) * log_2(n / k) + C * k * log_2(n / k)`. -/
theorem exists_isRunlengthSelector_explicit_bound_logb_bigo :
    ∃ C : ℝ, 0 < C ∧ ∀ {k d p n : ℕ},
      1 ≤ p → p ≤ k → k ≤ n → Real.exp 1 * (k : ℝ) ≤ (n : ℝ) →
      ∃ t : ℕ,
        (t : ℝ) ≤
          Real.log 2 * ((d : ℝ) * (k : ℝ) / ((k : ℝ) - (p : ℝ) + 1)) *
              Real.logb 2 ((n : ℝ) / (k : ℝ)) +
            Real.log 2 * (Real.exp (3 + 1 / Real.exp 1) * (k : ℝ) ^ 2 /
                ((k : ℝ) - (p : ℝ) + 1)) *
              Real.logb 2 ((n : ℝ) / (k : ℝ)) +
            C * (k : ℝ) * Real.logb 2 ((n : ℝ) / (k : ℝ)) ∧
        ∃ M : Matrix (Fin t) (Fin n) Bool, IsRunlengthSelector k d p M := by
  refine ⟨28 * Real.log 2, mul_pos (by norm_num) (Real.log_pos one_lt_two), ?_⟩
  intro k d p n hp hpk hkn hen
  obtain ⟨t, ht, M, hM⟩ := exists_isRunlengthSelector_explicit_bound hp hpk hkn hen
  have hlogb :
      Real.log ((n : ℝ) / (k : ℝ)) = Real.log 2 * Real.logb 2 ((n : ℝ) / (k : ℝ)) := by
    rw [Real.logb, mul_div_cancel₀ _ (Real.log_pos one_lt_two).ne']
  refine ⟨t, ?_, M, hM⟩
  rw [hlogb] at ht
  linarith

end Papers.arxiv_2208_14066

end
