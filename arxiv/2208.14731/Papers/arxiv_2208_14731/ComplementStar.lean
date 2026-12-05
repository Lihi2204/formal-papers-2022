module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Rauch, Markus Holzer, "On the
   Accepting State Complexity of Operations on Permutation Automata", arXiv:2208.14731,
   https://arxiv.org/abs/2208.14731, DOI: https://doi.org/10.4204/EPTCS.367.12. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_14731.Defs

import Cslib.Computability.Languages.RegularLanguage
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.WLOG
import Papers.arxiv_2208_14731.Foundations

/-!
# Complementation, Kleene Star, and Kleene Plus

Formalization of Example 2 (`exa:asc-for-complementation`), Section 3.1 (Complementation,
`thm:complement`), and Section 3.2 (Kleene Star and Kleene Plus, `thm:star`, `cor:plus`) from
Christian Rauch and Markus Holzer, "On the Accepting State Complexity of Operations on Permutation
Automata" (`arXiv:2208.14731`, DOI: `10.4204/EPTCS.367.12`).

## Main results

* `exa_sc_compl`, `exa_sc_compl_unary`, `exa_asc_compl`, `exa_asc_compl_unary`: **Example 2**
  (`exa:asc-for-complementation`, `main.tex:272-289`).
* `thm_complement`: **Theorem 3** (`thm:complement`, `main.tex:334-337`) —
  `gComplPFAUnary m = gComplPFA m = gCompl m = gComplUnary m`.
* `thm_star_unary`: unary DFA characterization of `gStarUnary m` (`main.tex:379-387`).
* `two_notMem_gStarPFAUnary_one`, `gStarPFAUnary_one_ne_gStarUnary_one`: disproof of the
  `m = 1` PFA equality in **Theorem 5** (`thm:star`, `main.tex:379-423`) — for unary PFAs with
  `m = 1`, `α = 2` is magic (`2 ∉ gStarPFAUnary 1`).
* `thm_star_pfa_unary`: sharp characterization of `gStarPFAUnary m` for all `m` (`{1}` if `m = 0`,
  `posNat \ {2}` if `m = 1`, `posNat` if `m ≥ 2`).
* `cor_plus`: **Corollary 6** (`cor:plus`, `main.tex:430-438`) —
  `gPlusUnary m = gPlusPFAUnary m` equals `{0}` if `m = 0` and `posNat` otherwise.
-/

public section

namespace Papers.arxiv_2208_14731

open scoped Computability

/-! ### Example 2 and Section 3.1: Complementation (`main.tex:272-289, 323-337`) -/

private theorem mem_gComplPFAUnary_of_pos {m r : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r) :
    r ∈ gComplPFAUnary m := by
  have hj : 0 < m + r := by omega
  let I : Finset (Fin (m + r)) := Finset.univ.filter (fun q : Fin (m + r) ↦ q.val < m)
  let A := cyclicPFA (m + r) hj I
  have hI_iff : ∀ q : Fin (m + r), q ∈ I ↔ q.val < m := by
    intro q; simp [I]
  have hminA : IsMinimalDFA A := cyclicPFA_isMinimal_of_block hj I m hm (by omega) hI_iff
  have hcardI : I.card = m := by
    let emb : Fin m ↪ Fin (m + r) :=
      ⟨fun i ↦ ⟨i.val, by omega⟩, fun i₁ i₂ h ↦
        Fin.ext (congrArg (Fin.val (n := m + r)) h)⟩
    have hbij : I = (Finset.univ : Finset (Fin m)).map emb := by
      ext q
      simp only [I, emb, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      constructor
      · intro hlt; exact ⟨⟨q.val, hlt⟩, Fin.ext rfl⟩
      · rintro ⟨i, rfl⟩; exact i.isLt
    rw [hbij, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hascA : acceptingStateComplexity A.accepts = m := by
    rw [asc_eq_acceptCount_of_isMinimal hminA rfl, cyclicPFA_acceptCount, hcardI]
  have hminAc : IsMinimalDFA Aᶜ := hminA.compl
  have hcardAc : acceptCount Aᶜ = r := by
    rw [acceptCount_eq]
    have hmemAc : ∀ q : Fin (m + r), q ∈ (Aᶜ).accept ↔ m ≤ q.val := by
      intro q
      rw [DFA.compl_def]
      change q ∉ A.accept ↔ m ≤ q.val
      rw [mem_cyclicPFA_accept, hI_iff]
      omega
    let e : Fin r ≃ (Aᶜ).accept :=
      { toFun := fun i ↦ ⟨⟨m + i.val, by omega⟩, (hmemAc _).mpr (by simp)⟩
        invFun := fun q ↦ ⟨q.1.val - m, by
          have := q.1.isLt
          have := (hmemAc q.1).mp q.2
          omega⟩
        left_inv := fun i ↦ Fin.ext (by simp)
        right_inv := fun q ↦ Subtype.ext (Fin.ext (by
          have := (hmemAc q.1).mp q.2
          dsimp only
          omega)) }
    simpa [Nat.card_eq_fintype_card, Fintype.card_fin] using (Nat.card_congr e).symm
  have hascAc : acceptingStateComplexity A.acceptsᶜ = r := by
    rw [← DFA.accepts_compl, asc_eq_acceptCount_of_isMinimal hminAc rfl, hcardAc]
  exact mem_unaryOpRangePFAUnary.mpr
    ⟨A.accepts, cyclicPFA_accepts_isPRegular (m + r) hj I, hascA, hascAc⟩

private theorem exists_unary_lang_sc_eq {m : ℕ} (hm : 1 ≤ m) :
    ∃ L : Language Unit, L.IsRegular ∧ stateComplexity L = m := by
  rcases Nat.eq_or_lt_of_le hm with rfl | hm2
  · refine ⟨0, isPRegular_zero.isRegular, ?_⟩
    have hmin : IsMinimalDFA (cyclicPFA 1 Nat.one_pos ∅) := by
      rw [cyclicPFA_isMinimal_iff_no_shift]; intro d hd hlt; omega
    have hacc : (cyclicPFA 1 Nat.one_pos ∅).accepts = 0 := by
      ext w; simp [mem_cyclicPFA_accepts]
    have h1 := (isMinimalDFA_iff_stateCount_eq (cyclicPFA 1 Nat.one_pos ∅)).mp hmin
    rw [hacc, stateCount_eq, Nat.card_eq_fintype_card, Fintype.card_fin] at h1
    exact h1.symm
  · have hj : 0 < m := by omega
    let I : Finset (Fin m) := {⟨0, hj⟩}
    have hmin : IsMinimalDFA (cyclicPFA m hj I) :=
      cyclicPFA_isMinimal_of_block hj I 1 Nat.one_pos hm2 (by
        intro q; simp only [I, Finset.mem_singleton, Fin.ext_iff]; omega)
    have hsc : stateComplexity (cyclicPFA m hj I).accepts = m := by
      have h1 := (isMinimalDFA_iff_stateCount_eq (cyclicPFA m hj I)).mp hmin
      rw [stateCount_eq, Nat.card_eq_fintype_card, Fintype.card_fin] at h1
      exact h1.symm
    exact ⟨(cyclicPFA m hj I).accepts, (cyclicPFA_accepts_isPRegular m hj I).isRegular, hsc⟩

/-- **Example 2, Part 1** (`exa:asc-for-complementation`, `main.tex:275`):
For `m ≥ 1`, `g^{sc}_C(m) = {m}`. -/
theorem exa_sc_compl {m : ℕ} (hm : 1 ≤ m) : gScCompl m = {m} := by
  ext r
  rw [mem_unaryOpRange, Set.mem_singleton_iff]
  constructor
  · rintro ⟨α, _, _, L, hreg, hsc, rfl⟩
    rw [stateComplexity_compl hreg, hsc]
  · rintro rfl
    obtain ⟨L, hreg, hsc⟩ := exists_unary_lang_sc_eq hm
    exact ⟨Unit, inferInstance, inferInstance, L, hreg, hsc,
      by rw [stateComplexity_compl hreg, hsc]⟩

/-- **Example 2, Part 2** (`exa:asc-for-complementation`, `main.tex:287`):
For `m ≥ 1`, `g^{sc,u}_C(m) = g^{sc}_C(m)`. -/
theorem exa_sc_compl_unary {m : ℕ} (hm : 1 ≤ m) : gScComplUnary m = gScCompl m := by
  refine Set.Subset.antisymm
    (unaryOpRangeUnary_subset_unaryOpRange stateComplexity (fun L ↦ Lᶜ) m) ?_
  rw [exa_sc_compl hm]
  intro r hr
  rw [Set.mem_singleton_iff] at hr
  rw [hr, mem_unaryOpRangeUnary]
  obtain ⟨L, hreg, hsc⟩ := exists_unary_lang_sc_eq hm
  exact ⟨L, hreg, hsc, by rw [stateComplexity_compl hreg, hsc]⟩

/-- Exact formula for `g^{asc,u}_{C,PFA}(m)` and `g^{asc}_C(m)`. -/
private theorem gCompl_bounds (m : ℕ) :
    (if m = 0 then {1} else if m = 1 then insert 0 posNat else posNat) ⊆ gComplPFAUnary m ∧
    gCompl m ⊆ (if m = 0 then {1} else if m = 1 then insert 0 posNat else posNat) := by
  constructor
  · intro r hr
    by_cases hm0 : m = 0
    · subst hm0
      simp only [ite_true, Set.mem_singleton_iff] at hr
      subst hr
      refine mem_unaryOpRangePFAUnary.mpr
        ⟨0, isPRegular_zero, acceptingStateComplexity_zero, ?_⟩
      have h0c : (0 : Language Unit)ᶜ = ⊤ := by
        ext w
        change w ∉ (0 : Language Unit) ↔ True
        simp [Language.notMem_zero]
      rw [h0c, acceptingStateComplexity_top]
    · by_cases hm1 : m = 1
      · subst hm1
        rcases Nat.eq_zero_or_pos r with rfl | hrpos
        · refine mem_unaryOpRangePFAUnary.mpr
            ⟨⊤, isPRegular_top, acceptingStateComplexity_top, ?_⟩
          have htc : (⊤ : Language Unit)ᶜ = 0 := by
            ext w
            change ¬ (w ∈ (⊤ : Language Unit)) ↔ w ∈ (0 : Language Unit)
            simp only [Language.notMem_zero, iff_false, not_not]
            trivial
          rw [htc, acceptingStateComplexity_zero]
        · exact mem_gComplPFAUnary_of_pos le_rfl hrpos
      · simp only [hm0, hm1, ite_false] at hr
        exact mem_gComplPFAUnary_of_pos (by omega) hr
  · intro r hr
    obtain ⟨α, _, _, L, hreg, hm, rfl⟩ := mem_unaryOpRange.mp hr
    by_cases hm0 : m = 0
    · subst hm0
      simp only [ite_true, Set.mem_singleton_iff]
      have hL0 : L = 0 := (acceptingStateComplexity_eq_zero_iff hreg).mp hm
      subst hL0
      have h0c : (0 : Language α)ᶜ = ⊤ := by
        ext w
        change w ∉ (0 : Language α) ↔ True
        simp [Language.notMem_zero]
      rw [h0c, acceptingStateComplexity_top]
    · by_cases hm1 : m = 1
      · subst hm1
        simp only [one_ne_zero, ite_false, ite_true]
        rcases Nat.eq_zero_or_pos (acceptingStateComplexity Lᶜ) with h0 | hpos
        · exact Or.inl h0
        · exact Or.inr hpos
      · simp only [hm0, hm1, ite_false]
        change 1 ≤ acceptingStateComplexity Lᶜ
        by_contra hlt
        have h0 : acceptingStateComplexity Lᶜ = 0 := by omega
        have hLtop : L = ⊤ := (acceptingStateComplexity_compl_eq_zero_iff hreg).mp h0
        rw [hLtop, acceptingStateComplexity_top] at hm
        exact hm1 hm.symm

/-- **Example 2, Part 3** (`exa:asc-for-complementation`, `main.tex:278-285`):
`g^{asc}_C(m) = {1}` if `m = 0`, `{0} ∪ ℕ` if `m = 1`, and `ℕ` otherwise. -/
theorem exa_asc_compl (m : ℕ) :
    gCompl m = if m = 0 then {1} else if m = 1 then insert 0 posNat else posNat := by
  have ⟨hlo, hhi⟩ := gCompl_bounds m
  refine Set.Subset.antisymm hhi ?_
  exact hlo.trans
    ((unaryOpRangePFAUnary_subset_unaryOpRangePFA acceptingStateComplexity (fun L ↦ Lᶜ) m).trans
      (unaryOpRangePFA_subset_unaryOpRange acceptingStateComplexity (fun L ↦ Lᶜ) m))

/-- **Example 2, Part 4** (`exa:asc-for-complementation`, `main.tex:287`):
`g^{asc,u}_C(m) = g^{asc}_C(m)`. -/
theorem exa_asc_compl_unary (m : ℕ) : gComplUnary m = gCompl m := by
  have ⟨hlo, hhi⟩ := gCompl_bounds m
  refine Set.Subset.antisymm
    (unaryOpRangeUnary_subset_unaryOpRange acceptingStateComplexity (fun L ↦ Lᶜ) m) ?_
  exact hhi.trans (hlo.trans
    (unaryOpRangePFAUnary_subset_unaryOpRangeUnary acceptingStateComplexity (fun L ↦ Lᶜ) m))

/-- **Theorem 3** (`thm:complement`, `main.tex:334-337`):
`g^{asc,u}_{C,PFA}(m) = g^{asc}_{C,PFA}(m) = g^{asc}_C(m) = g^{asc,u}_C(m)`. -/
theorem thm_complement (m : ℕ) :
    gComplPFAUnary m = gComplPFA m ∧
    gComplPFA m = gCompl m ∧
    gCompl m = gComplUnary m := by
  have ⟨hlo, hhi⟩ := gCompl_bounds m
  have h1 : gComplPFAUnary m ⊆ gComplPFA m :=
    unaryOpRangePFAUnary_subset_unaryOpRangePFA acceptingStateComplexity (fun L ↦ Lᶜ) m
  have h2 : gComplPFA m ⊆ gCompl m :=
    unaryOpRangePFA_subset_unaryOpRange acceptingStateComplexity (fun L ↦ Lᶜ) m
  have h3 : gCompl m ⊆ gComplPFAUnary m := hhi.trans hlo
  refine ⟨Set.Subset.antisymm h1 (h2.trans h3),
    Set.Subset.antisymm h2 (h3.trans h1),
    (exa_asc_compl_unary m).symm⟩

/-! ### Section 3.2: Kleene Star and Kleene Plus (`main.tex:340-438`) -/

private theorem kstar_zero_eq_one {α : Type*} : (0 : Language α)∗ = 1 := by
  ext w
  rw [Language.mem_kstar, Language.mem_one]
  constructor
  · rintro ⟨S, rfl, hS⟩
    cases S with
    | nil => rfl
    | cons y _ => exact absurd (hS y (by simp)) (Language.notMem_zero y)
  · rintro rfl
    exact ⟨[], rfl, fun _ hy ↦ by simp at hy⟩

/-- Tail-plus-1-loop unary DFA of length `2 * t + 1` (`t ≥ 1`), accepting all even states
(including `0` iff `acceptZero = true`) and looping on the accepting state `2 * t`. -/
private def evenTailDFA (t : ℕ) (acceptZero : Bool) : DFA Unit (Fin (2 * t + 1)) where
  step q _ := if h : q.val + 1 < 2 * t + 1 then ⟨q.val + 1, h⟩ else ⟨2 * t, by omega⟩
  start := ⟨0, by omega⟩
  accept := { q : Fin (2 * t + 1) | q.val % 2 = 0 ∧ (acceptZero = true ∨ 0 < q.val) }

private theorem evenTailDFA_evalFrom (t : ℕ) (acceptZero : Bool)
    (q : Fin (2 * t + 1)) (w : List Unit) :
    (evenTailDFA t acceptZero).evalFrom q w = ⟨min (q.val + w.length) (2 * t), by omega⟩ := by
  induction w generalizing q with
  | nil =>
    ext
    have := q.isLt
    simp only [DFA.evalFrom_nil, List.length_nil, add_zero]
    omega
  | cons a rest ih =>
    rw [DFA.evalFrom_cons, ih]
    ext
    simp only [evenTailDFA, List.length_cons]
    split_ifs <;> dsimp only <;> omega

private theorem evenTailDFA_accepts_of_pos {t : ℕ} (ht : 1 ≤ t) (acceptZero : Bool)
    (w : List Unit) :
    w ∈ (evenTailDFA t acceptZero).accepts ↔
      (w.length < 2 * t ∧ w.length % 2 = 0 ∧ (acceptZero = true ∨ 0 < w.length)) ∨
        2 * t ≤ w.length := by
  rw [DFA.mem_accepts, DFA.eval, evenTailDFA_evalFrom]
  change (min (0 + w.length) (2 * t)) % 2 = 0 ∧
    (acceptZero = true ∨ 0 < min (0 + w.length) (2 * t)) ↔ _
  by_cases hlt : w.length < 2 * t
  · have hmin : min (0 + w.length) (2 * t) = w.length := by omega
    rw [hmin]
    constructor
    · intro h; exact Or.inl ⟨hlt, h⟩
    · rintro (⟨_, h⟩ | hge)
      · exact h
      · omega
  · have hmin : min (0 + w.length) (2 * t) = 2 * t := by omega
    rw [hmin]
    have h2 : 2 * t % 2 = 0 := by omega
    have hpos : 0 < 2 * t := by omega
    simp [h2, hpos, show 2 * t ≤ w.length by omega]

private theorem evenTailDFA_isMinimal {t : ℕ} (ht : 1 ≤ t) (acceptZero : Bool) :
    IsMinimalDFA (evenTailDFA t acceptZero) := by
  rw [isMinimalDFA_iff_surjective_injective]
  refine ⟨?_, ?_⟩
  · intro q
    refine ⟨List.replicate q.val (), ?_⟩
    rw [DFA.eval, evenTailDFA_evalFrom]
    ext
    have := q.isLt
    simp only [evenTailDFA, List.length_replicate, zero_add]
    omega
  · intro q₁ q₂ hacc
    by_contra hne
    wlog hlt : q₁.val < q₂.val generalizing q₁ q₂
    · have hlt2 : q₂.val < q₁.val := by
        have hne' : q₁.val ≠ q₂.val := fun h ↦ hne (Fin.ext h)
        omega
      exact this hacc.symm (Ne.symm hne) hlt2
    let k := 2 * t - 1 - q₁.val
    have hmem : List.replicate k () ∈ (evenTailDFA t acceptZero).acceptsFrom q₁ ↔
        List.replicate k () ∈ (evenTailDFA t acceptZero).acceptsFrom q₂ := by
      rw [hacc]
    rw [DFA.mem_acceptsFrom, DFA.mem_acceptsFrom, evenTailDFA_evalFrom,
      evenTailDFA_evalFrom] at hmem
    change (min (q₁.val + (List.replicate k ()).length) (2 * t) % 2 = 0 ∧
        (acceptZero = true ∨ 0 < min (q₁.val + (List.replicate k ()).length) (2 * t))) ↔
      (min (q₂.val + (List.replicate k ()).length) (2 * t) % 2 = 0 ∧
        (acceptZero = true ∨ 0 < min (q₂.val + (List.replicate k ()).length) (2 * t))) at hmem
    rw [List.length_replicate] at hmem
    have h1 : min (q₁.val + k) (2 * t) = 2 * t - 1 := by
      have := q₂.isLt; omega
    have h2 : min (q₂.val + k) (2 * t) = 2 * t := by
      have := q₂.isLt; omega
    rw [h1, h2] at hmem
    have hacc2 : (2 * t) % 2 = 0 ∧ (acceptZero = true ∨ 0 < 2 * t) :=
      ⟨by omega, Or.inr (by omega)⟩
    have hrej := (hmem.mpr hacc2).1
    omega

private theorem evenTailDFA_acceptCount_true (t : ℕ) :
    acceptCount (evenTailDFA t true) = t + 1 := by
  rw [acceptCount_eq]
  let e : Fin (t + 1) ≃ (evenTailDFA t true).accept :=
    { toFun := fun i ↦ ⟨⟨2 * i.val, by omega⟩, by
        change (2 * i.val) % 2 = 0 ∧ (true = true ∨ 0 < 2 * i.val)
        exact ⟨by omega, Or.inl rfl⟩⟩
      invFun := fun q ↦ ⟨q.1.val / 2, by have := q.1.isLt; omega⟩
      left_inv := fun i ↦ Fin.ext (by dsimp only; omega)
      right_inv := fun q ↦ Subtype.ext (Fin.ext (by
        have hq : q.1.val % 2 = 0 := q.2.1
        dsimp only
        omega)) }
  simpa [Nat.card_eq_fintype_card, Fintype.card_fin] using (Nat.card_congr e).symm

private theorem evenTailDFA_acceptCount_false (t : ℕ) :
    acceptCount (evenTailDFA t false) = t := by
  rw [acceptCount_eq]
  let e : Fin t ≃ (evenTailDFA t false).accept :=
    { toFun := fun i ↦ ⟨⟨2 * (i.val + 1), by omega⟩, by
        change (2 * (i.val + 1)) % 2 = 0 ∧ (false = true ∨ 0 < 2 * (i.val + 1))
        exact ⟨by omega, Or.inr (by omega)⟩⟩
      invFun := fun q ↦ ⟨q.1.val / 2 - 1, by
        have := q.1.isLt
        have hq1 : q.1.val % 2 = 0 := q.2.1
        have hq2 : 0 < q.1.val := by
          rcases q.2.2 with h | h
          · cases h
          · exact h
        omega⟩
      left_inv := fun i ↦ Fin.ext (by dsimp only; omega)
      right_inv := fun q ↦ Subtype.ext (Fin.ext (by
        have hq1 : q.1.val % 2 = 0 := q.2.1
        have hq2 : 0 < q.1.val := by
          rcases q.2.2 with h | h
          · cases h
          · exact h
        dsimp only
        omega)) }
  simpa [Nat.card_eq_fintype_card, Fintype.card_fin] using (Nat.card_congr e).symm

/-- Helper: membership of `List.replicate k ()` in `L∗` when `a² ∈ L`, `a^{2t+1} ∈ L`, and
every word of length `< 2t + 1` in `L` has length `2`. -/
private theorem kstar_eq_evenTail_true {L : Language Unit} {t : ℕ} (ht : 1 ≤ t)
    (h2 : List.replicate 2 () ∈ L) (hodd : List.replicate (2 * t + 1) () ∈ L)
    (hsmall : ∀ w ∈ L, w.length < 2 * t + 1 → w.length = 2) :
    L∗ = (evenTailDFA t true).accepts := by
  ext w
  rw [evenTailDFA_accepts_of_pos ht true w]
  have heven : ∀ k : ℕ, List.replicate (2 * k) () ∈ L∗ := by
    intro k
    refine Language.mem_kstar.mpr ⟨List.replicate k (List.replicate 2 ()), ?_, ?_⟩
    · rw [List.flatten_replicate_replicate, Nat.mul_comm]
    · intro y hy
      rw [List.eq_of_mem_replicate hy]
      exact h2
  constructor
  · intro hw
    by_cases hge : 2 * t ≤ w.length
    · exact Or.inr hge
    · left
      refine ⟨by omega, ?_, Or.inl rfl⟩
      obtain ⟨S, rfl, hS⟩ := Language.mem_kstar.mp hw
      have hall2 : ∀ y ∈ S, y.length = 2 := by
        intro y hy
        apply hsmall y (hS y hy)
        have hle : y.length ≤ S.flatten.length := by
          have : y.length ≤ (S.map List.length).sum :=
            List.le_sum_of_mem (List.mem_map_of_mem hy)
          simpa [List.length_flatten] using this
        omega
      have hlen : S.flatten.length = 2 * S.length := by
        clear hge hS hw
        induction S with
        | nil => simp
        | cons y rest ih =>
          rw [List.flatten_cons, List.length_append, hall2 y (by simp),
            ih (fun z hz ↦ hall2 z (by simp [hz])), List.length_cons]
          omega
      omega
  · rintro (⟨_, hev, _⟩ | hge)
    · rw [list_unit_eq_replicate w, show w.length = 2 * (w.length / 2) by omega]
      exact heven (w.length / 2)
    · rw [list_unit_eq_replicate w]
      by_cases hev : w.length % 2 = 0
      · rw [show w.length = 2 * (w.length / 2) by omega]
        exact heven (w.length / 2)
      · have hge2 : 2 * t + 1 ≤ w.length := by omega
        let k := (w.length - (2 * t + 1)) / 2
        have hsum : w.length = (2 * t + 1) + 2 * k := by omega
        rw [hsum, List.replicate_add]
        have hk : List.replicate (2 * k) () ∈ L∗ := heven k
        obtain ⟨S, hSflat, hSmem⟩ := Language.mem_kstar.mp hk
        refine Language.mem_kstar.mpr ⟨List.replicate (2 * t + 1) () :: S, ?_, ?_⟩
        · simp [hSflat]
        · intro y hy
          rcases List.mem_cons.mp hy with rfl | hy'
          · exact hodd
          · exact hSmem y hy'

/-- Helper: membership of `List.replicate k ()` in `kleenePlus L` under the same hypotheses when
`[] ∉ L`. -/
private theorem kleenePlus_eq_evenTail_false {L : Language Unit} {t : ℕ} (ht : 1 ≤ t)
    (h2 : List.replicate 2 () ∈ L) (hodd : List.replicate (2 * t + 1) () ∈ L)
    (hsmall : ∀ w ∈ L, w.length < 2 * t + 1 → w.length = 2) :
    kleenePlus L = (evenTailDFA t false).accepts := by
  have hnil : [] ∉ L := by
    intro h0
    have := hsmall [] h0 (by simp)
    simp at this
  have hstar := kstar_eq_evenTail_true ht h2 hodd hsmall
  ext w
  rw [evenTailDFA_accepts_of_pos ht false w]
  constructor
  · intro hw
    have hne : w ≠ [] := by
      rintro rfl
      exact hnil (nil_mem_kleenePlus_iff.mp hw)
    have hwpos : 0 < w.length := List.length_pos_of_ne_nil hne
    have hmem : w ∈ (evenTailDFA t true).accepts := by
      rw [← hstar]
      exact kleenePlus_le_kstar L hw
    rw [evenTailDFA_accepts_of_pos ht true w] at hmem
    rcases hmem with ⟨hlt, hev, _⟩ | hge
    · exact Or.inl ⟨hlt, hev, Or.inr hwpos⟩
    · exact Or.inr hge
  · intro hw
    have hwpos : 0 < w.length := by
      rcases hw with ⟨_, _, (h | h)⟩ | hge
      · cases h
      · exact h
      · omega
    have hne : w ≠ [] := List.ne_nil_of_length_pos hwpos
    have hmem : w ∈ L∗ := by
      rw [hstar, evenTailDFA_accepts_of_pos ht true w]
      rcases hw with ⟨hlt, hev, _⟩ | hge
      · exact Or.inl ⟨hlt, hev, Or.inl rfl⟩
      · exact Or.inr hge
    exact mem_kleenePlus_of_mem_kstar_ne_nil hmem hne

/-- Witness construction for Theorem 5 (`m ≥ 2`, `α ≥ 2`) and Corollary 6 (`m ≥ 2`, `α ≥ 2`):
for `m ≥ 2` and `t ≥ 1`, there is a minimal unary PFA with `m` accepting states whose language
satisfies the hypotheses of `kstar_eq_evenTail_true` and `kleenePlus_eq_evenTail_false`. -/
private theorem exists_star_pfa_multi {m t : ℕ} (hm : 2 ≤ m) (ht : 1 ≤ t) :
    ∃ L : Language Unit, IsPRegular L ∧ acceptingStateComplexity L = m ∧
      List.replicate 2 () ∈ L ∧ List.replicate (2 * t + 1) () ∈ L ∧
      (∀ w ∈ L, w.length < 2 * t + 1 → w.length = 2) := by
  let j := 2 * t + m + 1
  have hj : 0 < j := by omega
  let I : Finset (Fin j) := Finset.univ.filter fun q : Fin j ↦
    q.val = 2 ∨ (2 * t + 1 ≤ q.val ∧ q.val ≤ 2 * t + m - 1)
  have hI_mem : ∀ q : Fin j, q ∈ I ↔
      q.val = 2 ∨ (2 * t + 1 ≤ q.val ∧ q.val ≤ 2 * t + m - 1) := by
    intro q; simp [I]
  have hcardI : I.card = m := by
    let f : Fin m → Fin j := fun i ↦
      if i.val = 0 then ⟨2, by omega⟩ else ⟨2 * t + i.val, by omega⟩
    have hfinj : Function.Injective f := by
      intro i₁ i₂ h
      have hval := congrArg Fin.val h
      dsimp only [f] at hval
      split_ifs at hval <;> (dsimp only at hval; ext; omega)
    have hIeq : I = Finset.univ.map ⟨f, hfinj⟩ := by
      ext q
      rw [hI_mem, Finset.mem_map]
      constructor
      · rintro (hq2 | ⟨hlo, hhi⟩)
        · exact ⟨⟨0, by omega⟩, Finset.mem_univ _, Fin.ext (by simp [f, hq2])⟩
        · refine ⟨⟨q.val - 2 * t, by omega⟩, Finset.mem_univ _, Fin.ext ?_⟩
          simp only [Function.Embedding.coeFn_mk, f]
          split_ifs with h0
          · omega
          · dsimp only; omega
      · rintro ⟨i, _, rfl⟩
        simp only [Function.Embedding.coeFn_mk, f]
        split_ifs with h0
        · exact Or.inl rfl
        · have hi := i.isLt
          exact Or.inr ⟨by dsimp only; omega, by dsimp only; omega⟩
    rw [hIeq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hmin : IsMinimalDFA (cyclicPFA j hj I) := by
    by_cases ht1 : t = 1
    · refine cyclicPFA_isMinimal_of_shifted_block hj I 2 m (by omega) (by omega) ?_
      intro q
      rw [hI_mem]
      have h2mod : 2 % j = 2 := Nat.mod_eq_of_lt (by omega)
      rw [h2mod]
      by_cases hq2 : 2 ≤ q.val
      · have h1 : (q.val + j - 2) % j = q.val - 2 := by
          have : q.val + j - 2 = (q.val - 2) + 1 * j := by omega
          rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        rw [h1]; omega
      · have h1 : (q.val + j - 2) % j = q.val + j - 2 := Nat.mod_eq_of_lt (by omega)
        rw [h1]; omega
    · have ht2 : 2 ≤ t := by omega
      by_cases hm2 : m = 2
      · let P : Fin j → Prop := fun q ↦ q ∈ I ∧ cyclicShift hj 4 q ∈ I
        refine cyclicPFA_isMinimal_of_unique_feature hj I P ⟨2 * t + 1, by omega⟩ ?_ ?_ ?_
        · refine ⟨(hI_mem _).mpr (Or.inr ⟨by dsimp only; omega, by dsimp only; omega⟩), ?_⟩
          rw [hI_mem, cyclicShift_val]
          dsimp only
          have hmod : (2 * t + 1 + 4) % j = 2 := by
            have : 2 * t + 1 + 4 = 2 + 1 * j := by omega
            rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
          exact Or.inl hmod
        · intro q ⟨hq1, hq2⟩
          rw [hI_mem] at hq1 hq2
          rcases hq1 with hq_eq | ⟨hlo, hhi⟩
          · exfalso
            rw [cyclicShift_val, hq_eq, Nat.mod_eq_of_lt (by omega : 2 + 4 < j)] at hq2
            omega
          · exact Fin.ext (by dsimp only; omega)
        · intro d hshift q ⟨hq1, hq2⟩
          refine ⟨(hshift q).mp hq1, ?_⟩
          have hcomm : cyclicShift hj 4 (cyclicShift hj d q) =
              cyclicShift hj d (cyclicShift hj 4 q) := by
            rw [cyclicShift_add, cyclicShift_add, Nat.add_comm]
          rw [hcomm, ← hshift]
          exact hq2
      · refine cyclicPFA_isMinimal_of_unique_one_run hj I (m - 1) ⟨2 * t + 1, by omega⟩ ?_ ?_
        · intro r hr
          rw [hI_mem, cyclicShift_val]
          dsimp only
          rw [Nat.mod_eq_of_lt (by omega)]
          exact Or.inr ⟨by omega, by omega⟩
        · intro q hq
          have h0 := (hI_mem _).mp (hq 0 (by omega))
          have h1 := (hI_mem _).mp (hq 1 (by omega))
          simp only [cyclicShift_val, add_zero, Nat.mod_eq_of_lt q.isLt] at h0
          rcases h0 with hq2 | ⟨hlo, hhi⟩
          · exfalso
            rw [cyclicShift_val, hq2, Nat.mod_eq_of_lt (by omega : 2 + 1 < j)] at h1
            omega
          · ext
            dsimp only
            by_contra hne
            have hqgt : 2 * t + 1 < q.val := by omega
            have hbad := (hI_mem _).mp (hq (2 * t + m - q.val) (by omega))
            rw [cyclicShift_val] at hbad
            have heq : (q.val + (2 * t + m - q.val)) % j = 2 * t + m := by
              have : q.val + (2 * t + m - q.val) = 2 * t + m := by omega
              rw [this, Nat.mod_eq_of_lt (by omega)]
            rw [heq] at hbad
            omega
  refine ⟨(cyclicPFA j hj I).accepts, cyclicPFA_accepts_isPRegular j hj I, ?_, ?_, ?_, ?_⟩
  · rw [asc_eq_acceptCount_of_isMinimal hmin rfl, cyclicPFA_acceptCount, hcardI]
  · rw [mem_cyclicPFA_accepts, List.length_replicate, hI_mem]
    dsimp only
    exact Or.inl (Nat.mod_eq_of_lt (by omega))
  · rw [mem_cyclicPFA_accepts, List.length_replicate, hI_mem]
    dsimp only
    rw [Nat.mod_eq_of_lt (by omega)]
    exact Or.inr ⟨le_rfl, by omega⟩
  · intro w hw hlt
    rw [mem_cyclicPFA_accepts, hI_mem] at hw
    dsimp only at hw
    rw [Nat.mod_eq_of_lt (by omega)] at hw
    omega

/-- Case `α = 1`, `m ≥ 1` witness for Theorem 5 and Corollary 6: `L = ⋃_{i=1}^m a^i (a^{m+1})∗`. -/
private theorem exists_star_plus_alpha_one {m : ℕ} (hm : 1 ≤ m) :
    ∃ L : Language Unit, IsPRegular L ∧ acceptingStateComplexity L = m ∧
      L∗ = ⊤ ∧ kleenePlus L = { w : List Unit | 1 ≤ w.length } := by
  have hj : 0 < m + 1 := by omega
  let I : Finset (Fin (m + 1)) := Finset.univ.filter fun q : Fin (m + 1) ↦ 1 ≤ q.val
  have hI_iff : ∀ q : Fin (m + 1), q ∈ I ↔ (q.val + (m + 1) - 1 % (m + 1)) % (m + 1) < m := by
    intro q
    simp only [I, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [Nat.mod_eq_of_lt (by omega : 1 < m + 1)]
    by_cases hq0 : q.val = 0
    · simp [hq0, Nat.mod_eq_of_lt (by omega : m < m + 1)]
    · have h1 : q.val + (m + 1) - 1 = (q.val - 1) + 1 * (m + 1) := by omega
      rw [h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      have := q.isLt
      omega
  have hmin : IsMinimalDFA (cyclicPFA (m + 1) hj I) :=
    cyclicPFA_isMinimal_of_shifted_block hj I 1 m hm (by omega) hI_iff
  have hcardI : I.card = m := by
    let e : Fin m ≃ { q : Fin (m + 1) // q ∈ I } :=
      { toFun := fun i ↦ ⟨⟨i.val + 1, by omega⟩, by simp [I]⟩
        invFun := fun q ↦ ⟨q.1.val - 1, by
          have := q.1.isLt
          have hq : 1 ≤ q.1.val := (Finset.mem_filter.mp q.2).2
          omega⟩
        left_inv := fun i ↦ Fin.ext (by simp)
        right_inv := fun q ↦ Subtype.ext (Fin.ext (by
          have hq : 1 ≤ q.1.val := (Finset.mem_filter.mp q.2).2
          dsimp only; omega)) }
    have := Fintype.card_congr e
    simpa [Fintype.card_coe, Fintype.card_fin] using this.symm
  have ha1 : [()] ∈ (cyclicPFA (m + 1) hj I).accepts := by
    rw [mem_cyclicPFA_accepts]
    simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, List.length_singleton]
    rw [Nat.mod_eq_of_lt (by omega)]
  have hnil : [] ∉ (cyclicPFA (m + 1) hj I).accepts := by
    rw [mem_cyclicPFA_accepts]
    simp [I]
  have hstar : (cyclicPFA (m + 1) hj I).accepts∗ = ⊤ := by
    ext w
    change w ∈ (cyclicPFA (m + 1) hj I).accepts∗ ↔ True
    rw [iff_true]
    refine Language.mem_kstar.mpr ⟨List.replicate w.length [()], ?_, ?_⟩
    · rw [List.flatten_replicate_singleton, ← list_unit_eq_replicate w]
    · intro y hy
      rw [List.eq_of_mem_replicate hy]
      exact ha1
  have hplus : kleenePlus (cyclicPFA (m + 1) hj I).accepts = { w : List Unit | 1 ≤ w.length } := by
    ext w
    change w ∈ kleenePlus (cyclicPFA (m + 1) hj I).accepts ↔ 1 ≤ w.length
    constructor
    · intro hw
      have hne : w ≠ [] := by
        rintro rfl
        exact hnil (nil_mem_kleenePlus_iff.mp hw)
      exact List.length_pos_of_ne_nil hne
    · intro hlen
      have hne : w ≠ [] := List.ne_nil_of_length_pos hlen
      have hwstar : w ∈ (cyclicPFA (m + 1) hj I).accepts∗ := by rw [hstar]; trivial
      exact mem_kleenePlus_of_mem_kstar_ne_nil hwstar hne
  refine ⟨(cyclicPFA (m + 1) hj I).accepts, cyclicPFA_accepts_isPRegular (m + 1) hj I, ?_,
    hstar, hplus⟩
  rw [asc_eq_acceptCount_of_isMinimal hmin rfl, cyclicPFA_acceptCount, hcardI]

/-- Witness construction for `m = 1` and `t ≥ 2`: `L = a^2 (a^{2t-1})∗`. -/
private theorem exists_star_pfa_one {t : ℕ} (ht : 2 ≤ t) :
    ∃ L : Language Unit, IsPRegular L ∧ acceptingStateComplexity L = 1 ∧
      List.replicate 2 () ∈ L ∧ List.replicate (2 * t + 1) () ∈ L ∧
      (∀ w ∈ L, w.length < 2 * t + 1 → w.length = 2) := by
  let j := 2 * t - 1
  have hj : 0 < j := by omega
  let I : Finset (Fin j) := {⟨2, by omega⟩}
  have hmin : IsMinimalDFA (cyclicPFA j hj I) :=
    cyclicPFA_isMinimal_of_shifted_block hj I 2 1 Nat.one_pos (by omega) (by
      intro q
      simp only [I, Finset.mem_singleton, Nat.mod_eq_of_lt (by omega : 2 < j)]
      constructor
      · rintro rfl
        dsimp only
        have : (2 + j - 2) % j = 0 := by simp
        omega
      · intro hlt
        ext
        dsimp only
        by_cases hge : 2 ≤ q.val
        · have h1 : (q.val + j - 2) % j = q.val - 2 := by
            have : q.val + j - 2 = (q.val - 2) + 1 * j := by omega
            rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
          rw [h1] at hlt; omega
        · have h1 : (q.val + j - 2) % j = q.val + j - 2 := Nat.mod_eq_of_lt (by omega)
          rw [h1] at hlt; omega)
  refine ⟨(cyclicPFA j hj I).accepts, cyclicPFA_accepts_isPRegular j hj I, ?_, ?_, ?_, ?_⟩
  · rw [asc_eq_acceptCount_of_isMinimal hmin rfl, cyclicPFA_acceptCount]
    simp [I]
  · rw [mem_cyclicPFA_accepts, List.length_replicate]
    simp only [I, Finset.mem_singleton, Fin.ext_iff]
    exact Nat.mod_eq_of_lt (by omega)
  · rw [mem_cyclicPFA_accepts, List.length_replicate]
    simp only [I, Finset.mem_singleton, Fin.ext_iff]
    have : 2 * t + 1 = 2 + 1 * j := by omega
    rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  · intro w hw hlt
    rw [mem_cyclicPFA_accepts] at hw
    simp only [I, Finset.mem_singleton, Fin.ext_iff] at hw
    by_cases hwj : w.length < j
    · rwa [Nat.mod_eq_of_lt hwj] at hw
    · have : w.length = (w.length - j) + 1 * j := by omega
      rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)] at hw
      omega

/-- Elementary Frobenius co-finiteness: if `Nat.Coprime r j` with `r ≥ 1`, then every integer
`n ≥ r * (r + j)` is a nonnegative integer linear combination of `r` and `r + j`. -/
private theorem exists_linear_comb_of_ge {r j n : ℕ} (hr : 1 ≤ r) (hcop : Nat.Coprime r j)
    (hn : r * (r + j) ≤ n) : ∃ a b : ℕ, a * r + b * (r + j) = n := by
  let f : Fin r → Fin r := fun b ↦ ⟨(b.val * (r + j)) % r, Nat.mod_lt _ hr⟩
  have hfinj : Function.Injective f := by
    intro b₁ b₂ heq
    have hmod : (b₁.val * (r + j)) % r = (b₂.val * (r + j)) % r := congrArg Fin.val heq
    have hcop2 : Nat.Coprime r (r + j) := (Nat.coprime_self_add_right).mpr hcop
    wlog hle : b₁.val ≤ b₂.val generalizing b₁ b₂
    · exact (this heq.symm hmod.symm (by omega)).symm
    have hdvd : r ∣ (b₂.val - b₁.val) * (r + j) := by
      have hsub : (b₂.val - b₁.val) * (r + j) = b₂.val * (r + j) - b₁.val * (r + j) :=
        Nat.sub_mul b₂.val b₁.val (r + j)
      rw [hsub]
      have h1 : b₁.val * (r + j) ≤ b₂.val * (r + j) := Nat.mul_le_mul_right _ hle
      exact (Nat.modEq_iff_dvd' h1).mp hmod
    have hdvd2 : r ∣ b₂.val - b₁.val := hcop2.dvd_of_dvd_mul_right hdvd
    have hlt : b₂.val - b₁.val < r := by omega
    have h0 : b₂.val - b₁.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd2 hlt
    exact Fin.ext (by omega)
  have hfsurj : Function.Surjective f := (Finite.injective_iff_bijective.mp hfinj).2
  obtain ⟨b, hb⟩ := hfsurj ⟨n % r, Nat.mod_lt n hr⟩
  have hbmod : (b.val * (r + j)) % r = n % r := congrArg Fin.val hb
  have hble : b.val * (r + j) ≤ n := by
    have : b.val * (r + j) ≤ r * (r + j) := Nat.mul_le_mul_right _ (le_of_lt b.isLt)
    exact this.trans hn
  refine ⟨(n - b.val * (r + j)) / r, b.val, ?_⟩
  have hdvd : r ∣ n - b.val * (r + j) := (Nat.modEq_iff_dvd' hble).mp hbmod
  have hmul : (n - b.val * (r + j)) / r * r = n - b.val * (r + j) :=
    Nat.div_mul_cancel hdvd
  omega

/-- **Disproof of Theorem 5 at `m = 1` (`main.tex:379-423`)**:
No unary p-regular language `L` with `asc(L) = 1` satisfies `asc(L∗) = 2`, i.e.,
`2 ∉ gStarPFAUnary 1`. -/
theorem two_notMem_gStarPFAUnary_one : 2 ∉ gStarPFAUnary 1 := by
  classical
  intro hmem2
  obtain ⟨L, hpfa, hasc1, hasc2⟩ := mem_unaryOpRangePFAUnary.mp hmem2
  obtain ⟨j, hj, I, hmin, rfl⟩ := (isPRegular_unary_iff_exists_minimal_cyclicPFA L).mp hpfa
  have hcard1 : I.card = 1 := by
    rw [asc_eq_acceptCount_of_isMinimal hmin rfl, cyclicPFA_acceptCount] at hasc1
    exact hasc1
  obtain ⟨r, rfl⟩ := Finset.card_eq_one.mp hcard1
  have hLreg : (cyclicPFA j hj {r}).accepts.IsRegular :=
    (cyclicPFA_accepts_isPRegular j hj {r}).isRegular
  have hstar_reg : (cyclicPFA j hj {r}).accepts∗.IsRegular := Cslib.Language.IsRegular.kstar hLreg
  by_cases hr0 : r.val = 0
  · have hstar_eq : (cyclicPFA j hj {r}).accepts∗ = (cyclicPFA j hj {r}).accepts := by
      ext w
      constructor
      · intro hw
        obtain ⟨S, rfl, hS⟩ := Language.mem_kstar.mp hw
        rw [mem_cyclicPFA_accepts, Finset.mem_singleton, Fin.ext_iff, hr0]
        have hlen : j ∣ S.flatten.length := by
          clear hw
          induction S with
          | nil => simp
          | cons y rest ih =>
            have hy := hS y (by simp)
            rw [mem_cyclicPFA_accepts, Finset.mem_singleton, Fin.ext_iff, hr0] at hy
            dsimp only at hy
            rw [List.flatten_cons, List.length_append]
            exact dvd_add (Nat.dvd_of_mod_eq_zero hy) (ih (fun z hz ↦ hS z (by simp [hz])))
        exact Nat.mod_eq_zero_of_dvd hlen
      · intro hw
        exact Language.mem_kstar.mpr ⟨[w], by simp, fun y hy ↦ by
          simpa [List.mem_singleton.mp hy] using hw⟩
    rw [hstar_eq, hasc1] at hasc2
    omega
  · have hrpos : 0 < r.val := Nat.pos_of_ne_zero hr0
    let d := Nat.gcd r.val j
    have hdpos : 0 < d := Nat.gcd_pos_of_pos_left j hrpos
    let r' := r.val / d
    let j' := j / d
    have hr_eq : d * r' = r.val := Nat.mul_div_cancel' (Nat.gcd_dvd_left r.val j)
    have hj_eq : d * j' = j := Nat.mul_div_cancel' (Nat.gcd_dvd_right r.val j)
    have hcop : Nat.Coprime r' j' := Nat.coprime_div_gcd_div_gcd hdpos
    have hr'_pos : 1 ≤ r' := by
      have : r' ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hr_eq
        omega
      exact Nat.pos_of_ne_zero this
    have hr'_lt : r' < j' := by
      have : d * r' < d * j' := by rw [hr_eq, hj_eq]; exact r.isLt
      exact lt_of_mul_lt_mul_left this (Nat.zero_le d)
    by_cases hr'1 : r' = 1
    · have hstar_eq : (cyclicPFA j hj {r}).accepts∗ =
          (cyclicPFA d hdpos {⟨0, hdpos⟩}).accepts := by
        ext w
        rw [mem_cyclicPFA_accepts, Finset.mem_singleton, Fin.ext_iff]
        change w ∈ (cyclicPFA j hj {r}).accepts∗ ↔ w.length % d = 0
        constructor
        · intro hw
          obtain ⟨S, rfl, hS⟩ := Language.mem_kstar.mp hw
          have hdvd : d ∣ S.flatten.length := by
            clear hw
            induction S with
            | nil => simp
            | cons y rest ih =>
              have hy := hS y (by simp)
              rw [mem_cyclicPFA_accepts, Finset.mem_singleton, Fin.ext_iff] at hy
              dsimp only at hy
              have hyd : d ∣ y.length := by
                have hdiv : y.length = j * (y.length / j) + y.length % j :=
                  (Nat.div_add_mod y.length j).symm
                rw [hdiv, hy, ← hr_eq, hr'1, mul_one]
                exact dvd_add (dvd_mul_of_dvd_left ⟨j', hj_eq.symm⟩ _) dvd_rfl
              rw [List.flatten_cons, List.length_append]
              exact dvd_add hyd (ih (fun z hz ↦ hS z (by simp [hz])))
          exact Nat.mod_eq_zero_of_dvd hdvd
        · intro hmod
          have hrep : List.replicate d () ∈ (cyclicPFA j hj {r}).accepts := by
            rw [mem_cyclicPFA_accepts, List.length_replicate, Finset.mem_singleton, Fin.ext_iff]
            dsimp only
            have : d = r.val := by rw [← hr_eq, hr'1, mul_one]
            rw [this, Nat.mod_eq_of_lt r.isLt]
          refine Language.mem_kstar.mpr
            ⟨List.replicate (w.length / d) (List.replicate d ()), ?_, ?_⟩
          · rw [List.flatten_replicate_replicate]
            have hmul : w.length / d * d = w.length := by
              have := Nat.div_add_mod w.length d
              rw [hmod, add_zero, Nat.mul_comm] at this
              exact this
            rw [hmul, ← list_unit_eq_replicate w]
          · intro y hy
            rw [List.eq_of_mem_replicate hy]
            exact hrep
      have hle : acceptingStateComplexity (cyclicPFA j hj {r}).accepts∗ ≤ 1 := by
        rw [hstar_eq]
        calc
          acceptingStateComplexity (cyclicPFA d hdpos {⟨0, hdpos⟩}).accepts
              ≤ acceptCount (cyclicPFA d hdpos {⟨0, hdpos⟩}) := acceptingStateComplexity_le _
          _ = 1 := by rw [cyclicPFA_acceptCount, Finset.card_singleton]
      omega
    · have hr'2 : 2 ≤ r' := by omega
      let S : Set ℕ := { k : ℕ | List.replicate (d * k) () ∈ (cyclicPFA j hj {r}).accepts∗ }
      have hr'S : r' ∈ S := by
        change List.replicate (d * r') () ∈ (cyclicPFA j hj {r}).accepts∗
        have hr_in : List.replicate r.val () ∈ (cyclicPFA j hj {r}).accepts := by
          rw [mem_cyclicPFA_accepts, List.length_replicate, Finset.mem_singleton, Fin.ext_iff]
          exact Nat.mod_eq_of_lt r.isLt
        rw [hr_eq]
        exact Language.mem_kstar.mpr ⟨[List.replicate r.val ()], by simp, fun y hy ↦ by
          simpa [List.mem_singleton.mp hy] using hr_in⟩
      have hr'j'_in : List.replicate (d * (r' + j')) () ∈ (cyclicPFA j hj {r}).accepts := by
        rw [mem_cyclicPFA_accepts, List.length_replicate, Finset.mem_singleton, Fin.ext_iff]
        dsimp only
        have : d * (r' + j') = r.val + 1 * j := by
          rw [Nat.mul_add, hr_eq, hj_eq, one_mul]
        rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.isLt]
      have hmem_comb : ∀ a b : ℕ, a * r' + b * (r' + j') ∈ S := by
        intro a b
        change List.replicate (d * (a * r' + b * (r' + j'))) () ∈ (cyclicPFA j hj {r}).accepts∗
        have hr_in : List.replicate (d * r') () ∈ (cyclicPFA j hj {r}).accepts := by
          rw [hr_eq, mem_cyclicPFA_accepts, List.length_replicate, Finset.mem_singleton,
            Fin.ext_iff]
          exact Nat.mod_eq_of_lt r.isLt
        refine Language.mem_kstar.mpr
          ⟨List.replicate a (List.replicate (d * r') ()) ++
            List.replicate b (List.replicate (d * (r' + j')) ()), ?_, ?_⟩
        · simp only [List.flatten_append, List.flatten_replicate_replicate, ← List.replicate_add]
          exact congrArg (fun n ↦ List.replicate n ()) (by ring)
        · intro y hy
          rcases List.mem_append.mp hy with hy1 | hy2
          · rw [List.eq_of_mem_replicate hy1]; exact hr_in
          · rw [List.eq_of_mem_replicate hy2]; exact hr'j'_in
      have hcofin : ∀ k : ℕ, r' * (r' + j') ≤ k → k ∈ S := by
        intro k hk
        obtain ⟨a, b, hab⟩ := exists_linear_comb_of_ge hr'_pos hcop hk
        rw [← hab]
        exact hmem_comb a b
      have hgap_ex : r' + 1 ∉ S := by
        intro hmem
        obtain ⟨W, hWflat, hWmem⟩ := Language.mem_kstar_iff_exists_nonempty.mp hmem
        have hWlen : ∀ y ∈ W, y.length = d * r' ∨ d * (r' + j') ≤ y.length := by
          intro y hy
          have hy_acc := (hWmem y hy).1
          rw [mem_cyclicPFA_accepts, Finset.mem_singleton, Fin.ext_iff] at hy_acc
          dsimp only at hy_acc
          by_cases hlt : y.length < j
          · left
            rw [Nat.mod_eq_of_lt hlt] at hy_acc
            rw [hy_acc, hr_eq]
          · right
            have hq : 1 ≤ y.length / j := Nat.div_pos (by omega) hj
            have hdiv : y.length = j * (y.length / j) + y.length % j :=
              (Nat.div_add_mod y.length j).symm
            have hj_le : j ≤ j * (y.length / j) := Nat.le_mul_of_pos_right j hq
            rw [Nat.mul_add]
            omega
        have hall_eq : ∀ y ∈ W, y.length = d * r' := by
          intro y hy
          rcases hWlen y hy with heq | hge
          · exact heq
          · exfalso
            have hle : y.length ≤ W.flatten.length := by
              have : y.length ≤ (W.map List.length).sum :=
                List.le_sum_of_mem (List.mem_map_of_mem hy)
              simpa [List.length_flatten] using this
            rw [← hWflat, List.length_replicate] at hle
            have : d * (r' + j') ≤ d * (r' + 1) := hge.trans hle
            have : r' + j' ≤ r' + 1 := Nat.le_of_mul_le_mul_left this hdpos
            omega
        have htotal : W.flatten.length = W.length * (d * r') := by
          clear hWflat hWmem hWlen
          induction W with
          | nil => simp
          | cons y rest ih =>
            rw [List.flatten_cons, List.length_append, hall_eq y (by simp),
              ih (fun z hz ↦ hall_eq z (by simp [hz])), List.length_cons, Nat.succ_mul,
              Nat.add_comm]
        rw [← hWflat, List.length_replicate] at htotal
        have hcancel : r' + 1 = W.length * r' := by
          have : d * (r' + 1) = d * (W.length * r') := by
            calc
              d * (r' + 1) = W.length * (d * r') := htotal
              _ = d * (W.length * r') := by ring
          exact Nat.eq_of_mul_eq_mul_left hdpos this
        rcases Nat.lt_trichotomy W.length 1 with h0 | h1 | h2
        · have : W.length = 0 := by omega
          rw [this, zero_mul] at hcancel; omega
        · rw [h1, one_mul] at hcancel; omega
        · have : 2 * r' ≤ W.length * r' := Nat.mul_le_mul_right r' h2
          omega
      let gaps : Finset ℕ := (Finset.range (r' * (r' + j'))).filter (fun k ↦ k ∉ S)
      have hgap_mem : r' + 1 ∈ gaps := by
        rw [Finset.mem_filter, Finset.mem_range]
        refine ⟨?_, hgap_ex⟩
        have h1 : 2 * (r' + j') ≤ r' * (r' + j') := Nat.mul_le_mul_right _ hr'2
        omega
      let g := gaps.max' ⟨r' + 1, hgap_mem⟩
      have hg_notS : g ∉ S := (Finset.mem_filter.mp (Finset.max'_mem gaps ⟨r' + 1, hgap_mem⟩)).2
      have hg_ge : r' + 1 ≤ g := Finset.le_max' gaps (r' + 1) hgap_mem
      have hg_gt : ∀ k : ℕ, g < k → k ∈ S := by
        intro k hk
        by_cases hlt : k < r' * (r' + j')
        · by_contra hkS
          have hmem : k ∈ gaps := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hkS⟩
          have hle : k ≤ g := Finset.le_max' gaps k hmem
          omega
        · exact hcofin k (by omega)
      let w0 : List Unit := []
      let w1 : List Unit := List.replicate (d * r') ()
      let w2 : List Unit := List.replicate (d * (g + 1)) ()
      have h01 : w0 ≠ w1 := by
        intro h
        have := congrArg List.length h
        simp only [w0, w1, List.length_nil, List.length_replicate] at this
        have : 0 < d * r' := Nat.mul_pos hdpos hr'_pos
        omega
      have h02 : w0 ≠ w2 := by
        intro h
        have := congrArg List.length h
        simp only [w0, w2, List.length_nil, List.length_replicate] at this
        have : 0 < d * (g + 1) := Nat.mul_pos hdpos (by omega)
        omega
      have h12 : w1 ≠ w2 := by
        intro h
        have := congrArg List.length h
        simp only [w1, w2, List.length_replicate] at this
        have := Nat.eq_of_mul_eq_mul_left hdpos this
        omega
      let W3 : Finset (List Unit) := {w0, w1, w2}
      have hcard3 : W3.card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simpa using h12
        · simp [h01, h02]
      have hW3_mem : ∀ w ∈ W3, w ∈ (cyclicPFA j hj {r}).accepts∗ := by
        intro w hw
        simp only [W3, Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl
        · exact Language.nil_mem_kstar _
        · exact hr'S
        · exact hg_gt (g + 1) (by omega)
      have hdist_01 : (cyclicPFA j hj {r}).accepts∗.leftQuotient w0 ≠
          (cyclicPFA j hj {r}).accepts∗.leftQuotient w1 := by
        intro heq
        have h := Language.ext_iff.mp heq (List.replicate (d * g) ())
        rw [Language.mem_leftQuotient, Language.mem_leftQuotient] at h
        have hL0 : w0 ++ List.replicate (d * g) () = List.replicate (d * g) () := rfl
        have hL1 : w1 ++ List.replicate (d * g) () = List.replicate (d * (r' + g)) () := by
          simp only [w1, ← List.replicate_add, ← Nat.mul_add]
        rw [hL0, hL1] at h
        exact hg_notS (h.mpr (hg_gt (r' + g) (by omega)))
      have hdist_02 : (cyclicPFA j hj {r}).accepts∗.leftQuotient w0 ≠
          (cyclicPFA j hj {r}).accepts∗.leftQuotient w2 := by
        intro heq
        have h := Language.ext_iff.mp heq (List.replicate (d * g) ())
        rw [Language.mem_leftQuotient, Language.mem_leftQuotient] at h
        have hL0 : w0 ++ List.replicate (d * g) () = List.replicate (d * g) () := rfl
        have hL2 : w2 ++ List.replicate (d * g) () = List.replicate (d * (g + 1 + g)) () := by
          simp only [w2, ← List.replicate_add, ← Nat.mul_add]
        rw [hL0, hL2] at h
        exact hg_notS (h.mpr (hg_gt (g + 1 + g) (by omega)))
      have hdist_12 : (cyclicPFA j hj {r}).accepts∗.leftQuotient w1 ≠
          (cyclicPFA j hj {r}).accepts∗.leftQuotient w2 := by
        intro heq
        have h := Language.ext_iff.mp heq (List.replicate (d * (g - r')) ())
        rw [Language.mem_leftQuotient, Language.mem_leftQuotient] at h
        have hL1 : w1 ++ List.replicate (d * (g - r')) () = List.replicate (d * g) () := by
          simp only [w1, ← List.replicate_add, ← Nat.mul_add]
          exact congrArg (fun n ↦ List.replicate (d * n) ()) (by omega)
        have hL2 : w2 ++ List.replicate (d * (g - r')) () =
            List.replicate (d * (g + 1 + (g - r'))) () := by
          simp only [w2, ← List.replicate_add, ← Nat.mul_add]
        rw [hL1, hL2] at h
        exact hg_notS (h.mpr (hg_gt (g + 1 + (g - r')) (by omega)))
      have h3le : 3 ≤ acceptingStateComplexity (cyclicPFA j hj {r}).accepts∗ := by
        rw [← hcard3]
        refine card_le_acceptingStateComplexity_of_distinguishable hstar_reg W3 hW3_mem ?_
        intro x hx y hy hxy
        simp only [W3, Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
        · exact absurd rfl hxy
        · exact hdist_01
        · exact hdist_02
        · exact hdist_01.symm
        · exact absurd rfl hxy
        · exact hdist_12
        · exact hdist_02.symm
        · exact hdist_12.symm
        · exact absurd rfl hxy
      omega

/-- Witness that `2 ∈ gStarUnary 1` via the non-p-regular unary language `a² a∗`. -/
theorem two_mem_gStarUnary_one : 2 ∈ gStarUnary 1 := by
  let M : DFA Unit (Fin 3) :=
    { step := fun q _ ↦ if h : q.val + 1 < 3 then ⟨q.val + 1, h⟩ else ⟨2, by omega⟩
      start := ⟨0, by omega⟩
      accept := {⟨2, by omega⟩} }
  have hMeval : ∀ (q : Fin 3) (w : List Unit),
      M.evalFrom q w = ⟨min (q.val + w.length) 2, by omega⟩ := by
    intro q w
    induction w generalizing q with
    | nil => ext; have := q.isLt; simp only [DFA.evalFrom_nil, List.length_nil, add_zero]; omega
    | cons _ t ih =>
      rw [DFA.evalFrom_cons, ih]
      ext; simp only [M, List.length_cons]; split_ifs <;> dsimp only <;> omega
  have hMacc : ∀ w : List Unit, w ∈ M.accepts ↔ 2 ≤ w.length := by
    intro w
    rw [DFA.mem_accepts, DFA.eval, hMeval]
    change (⟨min (0 + w.length) 2, by omega⟩ : Fin 3) = ⟨2, by omega⟩ ↔ 2 ≤ w.length
    simp only [Fin.ext_iff]
    omega
  have hMmin : IsMinimalDFA M := by
    rw [isMinimalDFA_iff_surjective_injective]
    refine ⟨?_, ?_⟩
    · intro q
      refine ⟨List.replicate q.val (), ?_⟩
      rw [DFA.eval, hMeval]
      ext; have := q.isLt; simp only [M, List.length_replicate, zero_add]; omega
    · intro q₁ q₂ hacc
      by_contra hne
      wlog hlt : q₁.val < q₂.val generalizing q₁ q₂
      · exact this hacc.symm (Ne.symm hne) (by
          have : q₁.val ≠ q₂.val := fun h ↦ hne (Fin.ext h)
          omega)
      let k := 1 - q₁.val
      have hmem : List.replicate k () ∈ M.acceptsFrom q₁ ↔
          List.replicate k () ∈ M.acceptsFrom q₂ := by rw [hacc]
      rw [DFA.mem_acceptsFrom, DFA.mem_acceptsFrom, hMeval, hMeval] at hmem
      change (⟨min (q₁.val + (List.replicate k ()).length) 2, by omega⟩ : Fin 3) = ⟨2, by omega⟩ ↔
        (⟨min (q₂.val + (List.replicate k ()).length) 2, by omega⟩ : Fin 3) = ⟨2, by omega⟩ at hmem
      simp only [Fin.ext_iff, List.length_replicate] at hmem
      omega
  have hreg : M.accepts.IsRegular := Language.isRegular_iff.mpr ⟨Fin 3, inferInstance, M, rfl⟩
  have hasc1 : acceptingStateComplexity M.accepts = 1 := by
    rw [asc_eq_acceptCount_of_isMinimal hMmin rfl, acceptCount_eq]
    change Nat.card ({(⟨2, by omega⟩ : Fin 3)} : Set (Fin 3)) = 1
    simp
  have hstar : M.accepts∗ = (evenTailDFA 1 true).accepts := by
    refine kstar_eq_evenTail_true le_rfl ?_ ?_ ?_
    · rw [hMacc]; simp
    · rw [hMacc]; simp
    · intro w hw hlt; rw [hMacc] at hw; omega
  have hasc2 : acceptingStateComplexity M.accepts∗ = 2 := by
    rw [hstar, asc_eq_acceptCount_of_isMinimal (evenTailDFA_isMinimal le_rfl true) rfl,
      evenTailDFA_acceptCount_true]
  exact mem_unaryOpRangeUnary.mpr ⟨M.accepts, hreg, hasc1, hasc2⟩

/-- **Disproof of literal Theorem 5 equality at `m = 1` (`thm:star`, `main.tex:379-387`)**:
`gStarPFAUnary 1 ≠ gStarUnary 1` and `gStarPFAUnary 1 ≠ posNat`. -/
theorem gStarPFAUnary_one_ne_gStarUnary_one :
    gStarPFAUnary 1 ≠ gStarUnary 1 ∧ gStarPFAUnary 1 ≠ posNat := by
  refine ⟨fun h ↦ two_notMem_gStarPFAUnary_one (h ▸ two_mem_gStarUnary_one),
    fun h ↦ two_notMem_gStarPFAUnary_one (h ▸ (show (1 : ℕ) ≤ 2 by omega))⟩

/-- **Theorem 5 (repaired sharp PFA characterization)** (`thm:star`, `main.tex:379-423`):
`g^{asc,u}_{*,PFA}(m) = {1}` if `m = 0`, `ℕ \ {2}` if `m = 1`, and `ℕ` if `m ≥ 2`. -/
theorem thm_star_pfa_unary (m : ℕ) :
    gStarPFAUnary m =
      if m = 0 then {1} else if m = 1 then posNat \ {2} else posNat := by
  ext α
  by_cases hm0 : m = 0
  · subst hm0
    simp only [ite_true, Set.mem_singleton_iff, mem_unaryOpRangePFAUnary]
    constructor
    · rintro ⟨L, hpfa, h0, rfl⟩
      have hL0 : L = 0 := (acceptingStateComplexity_eq_zero_iff hpfa.isRegular).mp h0
      rw [hL0, kstar_zero_eq_one, acceptingStateComplexity_one]
    · rintro rfl
      refine ⟨0, isPRegular_zero, acceptingStateComplexity_zero, ?_⟩
      rw [kstar_zero_eq_one, acceptingStateComplexity_one]
  · by_cases hm1 : m = 1
    · subst hm1
      simp only [one_ne_zero, ite_false, ite_true, Set.mem_sdiff, Set.mem_singleton_iff]
      constructor
      · intro hα
        refine ⟨?_, fun h2 ↦ two_notMem_gStarPFAUnary_one (h2 ▸ hα)⟩
        obtain ⟨L, hpfa, _, rfl⟩ := mem_unaryOpRangePFAUnary.mp hα
        exact one_le_acceptingStateComplexity (Cslib.Language.IsRegular.kstar hpfa.isRegular)
          ⟨[], Language.nil_mem_kstar L⟩
      · rintro ⟨hα1, hα2⟩
        have hα_ge1 : 1 ≤ α := hα1
        rcases eq_or_lt_of_le hα_ge1 with rfl | hα_gt1
        · obtain ⟨L, hpfa, hasc, hstar, _⟩ := exists_star_plus_alpha_one (m := 1) le_rfl
          exact mem_unaryOpRangePFAUnary.mpr
            ⟨L, hpfa, hasc, by rw [hstar, acceptingStateComplexity_top]⟩
        · have ht : 2 ≤ α - 1 := by omega
          obtain ⟨L, hpfa, hasc, h2, hodd, hsmall⟩ := exists_star_pfa_one ht
          have hstar := kstar_eq_evenTail_true (by omega) h2 hodd hsmall
          refine mem_unaryOpRangePFAUnary.mpr ⟨L, hpfa, hasc, ?_⟩
          rw [hstar, asc_eq_acceptCount_of_isMinimal (evenTailDFA_isMinimal (by omega) true) rfl,
            evenTailDFA_acceptCount_true]
          omega
    · simp only [hm0, hm1, ite_false]
      constructor
      · intro hα
        obtain ⟨L, hpfa, _, rfl⟩ := mem_unaryOpRangePFAUnary.mp hα
        exact one_le_acceptingStateComplexity (Cslib.Language.IsRegular.kstar hpfa.isRegular)
          ⟨[], Language.nil_mem_kstar L⟩
      · intro hα1
        have hα_ge1 : 1 ≤ α := hα1
        rcases eq_or_lt_of_le hα_ge1 with rfl | hα2
        · obtain ⟨L, hpfa, hasc, hstar, _⟩ := exists_star_plus_alpha_one (m := m) (by omega)
          exact mem_unaryOpRangePFAUnary.mpr
            ⟨L, hpfa, hasc, by rw [hstar, acceptingStateComplexity_top]⟩
        · obtain ⟨L, hpfa, hasc, h2, hodd, hsmall⟩ :=
            exists_star_pfa_multi (m := m) (t := α - 1) (by omega) (by omega)
          have hstar := kstar_eq_evenTail_true (by omega) h2 hodd hsmall
          refine mem_unaryOpRangePFAUnary.mpr ⟨L, hpfa, hasc, ?_⟩
          rw [hstar, asc_eq_acceptCount_of_isMinimal (evenTailDFA_isMinimal (by omega) true) rfl,
            evenTailDFA_acceptCount_true]
          omega

/-- **Theorem 5 (unary DFA characterization)** (`thm:star`, `main.tex:379-387`):
`g^{asc,u}_*(m) = {1}` if `m = 0`, and `ℕ` otherwise. -/
theorem thm_star_unary (m : ℕ) :
    gStarUnary m = if m = 0 then {1} else posNat := by
  ext α
  by_cases hm0 : m = 0
  · subst hm0
    simp only [ite_true, Set.mem_singleton_iff, mem_unaryOpRangeUnary]
    constructor
    · rintro ⟨L, hreg, h0, rfl⟩
      have hL0 : L = 0 := (acceptingStateComplexity_eq_zero_iff hreg).mp h0
      rw [hL0, kstar_zero_eq_one, acceptingStateComplexity_one]
    · rintro rfl
      refine ⟨0, isPRegular_zero.isRegular, acceptingStateComplexity_zero, ?_⟩
      rw [kstar_zero_eq_one, acceptingStateComplexity_one]
  · simp only [hm0, ite_false]
    constructor
    · intro hα
      obtain ⟨L, hreg, _, rfl⟩ := mem_unaryOpRangeUnary.mp hα
      exact one_le_acceptingStateComplexity (Cslib.Language.IsRegular.kstar hreg)
        ⟨[], Language.nil_mem_kstar L⟩
    · intro hα
      by_cases hcase : m = 1 ∧ α = 2
      · rcases hcase with ⟨rfl, rfl⟩
        exact two_mem_gStarUnary_one
      · apply unaryOpRangePFAUnary_subset_unaryOpRangeUnary acceptingStateComplexity (fun L ↦ L∗) m
        change α ∈ gStarPFAUnary m
        rw [thm_star_pfa_unary]
        by_cases hm1 : m = 1
        · subst hm1
          simp only [one_ne_zero, ite_false, ite_true, Set.mem_sdiff, Set.mem_singleton_iff]
          exact ⟨hα, fun h2 ↦ hcase ⟨rfl, h2⟩⟩
        · simp [hm0, hm1, hα]

/-- Helper: `asc({ w : List Unit | 1 ≤ w.length }) = 1`. -/
private theorem asc_nonempty_unary :
    acceptingStateComplexity ({ w : List Unit | 1 ≤ w.length } : Language Unit) = 1 := by
  let M : DFA Unit Bool := ⟨fun _ _ ↦ true, false, {true}⟩
  have hacc : M.accepts = { w : List Unit | 1 ≤ w.length } := by
    ext w
    change w ∈ M.accepts ↔ 1 ≤ w.length
    cases w with
    | nil => simp [M, DFA.mem_accepts]
    | cons a t =>
      have htrue : ∀ u : List Unit, M.evalFrom true u = true := by
        intro u
        induction u with
        | nil => rfl
        | cons _ _ ih => exact ih
      simp [M, DFA.mem_accepts, DFA.eval, htrue]
  have hmin : IsMinimalDFA M := by
    rw [isMinimalDFA_iff_surjective_injective]
    refine ⟨?_, ?_⟩
    · intro q
      cases q
      · exact ⟨[], rfl⟩
      · exact ⟨[()], rfl⟩
    · intro q₁ q₂ h
      cases q₁ <;> cases q₂
      · rfl
      · exfalso
        have h0 := Language.ext_iff.mp h []
        simp [M, DFA.mem_acceptsFrom] at h0
      · exfalso
        have h0 := Language.ext_iff.mp h []
        simp [M, DFA.mem_acceptsFrom] at h0
      · rfl
  rw [asc_eq_acceptCount_of_isMinimal hmin hacc, acceptCount_eq]
  change Nat.card ({true} : Set Bool) = 1
  simp

/-- **Corollary 6** (`cor:plus`, `main.tex:430-438`):
`g^{asc,u}_+(m) = g^{asc,u}_{+,PFA}(m) = {0}` if `m = 0`, and `ℕ` otherwise. -/
theorem cor_plus (m : ℕ) :
    gPlusUnary m = gPlusPFAUnary m ∧
    gPlusPFAUnary m = if m = 0 then {0} else posNat := by
  have hsub : gPlusPFAUnary m ⊆ gPlusUnary m :=
    unaryOpRangePFAUnary_subset_unaryOpRangeUnary acceptingStateComplexity kleenePlus m
  have hupper : gPlusUnary m ⊆ if m = 0 then {0} else posNat := by
    intro α hα
    obtain ⟨L, hreg, hm, rfl⟩ := mem_unaryOpRangeUnary.mp hα
    by_cases hm0 : m = 0
    · subst hm0
      simp only [ite_true, Set.mem_singleton_iff]
      have hL0 : L = 0 := (acceptingStateComplexity_eq_zero_iff hreg).mp hm
      rw [hL0, kleenePlus_zero, acceptingStateComplexity_zero]
    · simp only [hm0, ite_false]
      have hne : ∃ w, w ∈ L := by
        by_contra hemp
        push Not at hemp
        have hL0 : L = 0 := by ext w; simp [hemp w]
        rw [hL0, acceptingStateComplexity_zero] at hm
        exact hm0 hm.symm
      obtain ⟨w, hw⟩ := hne
      have hplus_reg : (kleenePlus L).IsRegular := by
        rw [kleenePlus_eq]
        exact Cslib.Language.IsRegular.mul hreg (Cslib.Language.IsRegular.kstar hreg)
      exact one_le_acceptingStateComplexity hplus_reg
        ⟨w, mem_kleenePlus.mpr ⟨w, hw, [], Language.nil_mem_kstar L, List.append_nil w⟩⟩
  have hlower : (if m = 0 then {0} else posNat) ⊆ gPlusPFAUnary m := by
    intro α hα
    by_cases hm0 : m = 0
    · subst hm0
      simp only [ite_true, Set.mem_singleton_iff] at hα
      subst hα
      exact mem_unaryOpRangePFAUnary.mpr ⟨0, isPRegular_zero, acceptingStateComplexity_zero, by
        rw [kleenePlus_zero, acceptingStateComplexity_zero]⟩
    · simp only [hm0, ite_false] at hα
      have hα_ge1 : 1 ≤ α := hα
      rcases eq_or_lt_of_le hα_ge1 with rfl | hα2
      · obtain ⟨L, hpfa, hasc, _, hplus⟩ := exists_star_plus_alpha_one (m := m) (by omega)
        exact mem_unaryOpRangePFAUnary.mpr ⟨L, hpfa, hasc, by rw [hplus, asc_nonempty_unary]⟩
      · by_cases hm1 : m = 1
        · subst hm1
          obtain ⟨L, hpfa, hasc, h2, hodd, hsmall⟩ := exists_star_pfa_one (t := α) hα2
          have hplus := kleenePlus_eq_evenTail_false (by omega) h2 hodd hsmall
          refine mem_unaryOpRangePFAUnary.mpr ⟨L, hpfa, hasc, ?_⟩
          rw [hplus, asc_eq_acceptCount_of_isMinimal (evenTailDFA_isMinimal (by omega) false) rfl,
            evenTailDFA_acceptCount_false]
        · obtain ⟨L, hpfa, hasc, h2, hodd, hsmall⟩ :=
            exists_star_pfa_multi (m := m) (t := α) (by omega) (by omega)
          have hplus := kleenePlus_eq_evenTail_false (by omega) h2 hodd hsmall
          refine mem_unaryOpRangePFAUnary.mpr ⟨L, hpfa, hasc, ?_⟩
          rw [hplus, asc_eq_acceptCount_of_isMinimal (evenTailDFA_isMinimal (by omega) false) rfl,
            evenTailDFA_acceptCount_false]
  exact ⟨Set.Subset.antisymm (hupper.trans hlower) hsub,
    Set.Subset.antisymm (hsub.trans hupper) hlower⟩

end Papers.arxiv_2208_14731
