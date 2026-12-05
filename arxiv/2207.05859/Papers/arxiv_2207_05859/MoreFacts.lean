module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuo Li, "A note on the Lie complexity and
   beyond", arXiv:2207.05859, https://arxiv.org/abs/2207.05859, DOI:
   https://doi.org/10.1016/j.tcs.2023.114343. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_05859.ExtendedPrefixLie

import Mathlib.Data.Set.Card

/-!
# More Facts on Lie Complexity: Consecutive-Length Sum Bounds

Formalization of Section `\ref{sec:facts}` ("More facts on Lie complexity",
`quasi-small.tex:111-204` and `Introduction.tex:27-36`) of Shuo Li, *A note on the Lie complexity
and beyond* (`arXiv:2207.05859`), proved under standard Lean axioms strictly inside
`namespace Papers.arxiv_2207_05859`:

1. **Proper-divisor / primitive decomposition**: `properDivFracPowClassSet` and
   `lieComplexity_eq_properDiv_add_prim`.
2. **Lemmas `length-2`, `length-3`, and `length-4` (`quasi-small.tex:116-148`)**:
   - Explicit counterexamples `lemma_length2_unguarded_counterexample` (`n = 4`) and
     `lemma_length3_unguarded_counterexample` (`n = 7`) refuting the displayed target sets when the
     divisibility condition `|p| ∣ n` is omitted on the RHS.
   - Repaired explicit bijections `properDivFracPowClassSet_equiv_circuits_sub_two` and
     `properDivFracPowClassSet_equiv_circuits_sub_three` restoring `p.length ∣ n`.
   - `primLengthFracPowClassSet_equiv_circuits_sub_one` (`Lemma length-4`).
3. **Theorem `Lie:2` (`lieComplexity_add_succ_le`) and Theorem `Lie:3`
   (`lieComplexity_add_succ_add_two_le`)**: consecutive two-term and three-term upper bounds on
   `L_w(n)` via inclusion–exclusion of quasi-small circuits in `\Gamma_{n-1}(w)`.

## Main declarations

* `Papers.arxiv_2207_05859.properDivFracPowClassSet`,
  `Papers.arxiv_2207_05859.lieComplexity_eq_properDiv_add_prim`
* `Papers.arxiv_2207_05859.lemma_length2_unguarded_counterexample`,
  `Papers.arxiv_2207_05859.lemma_length3_unguarded_counterexample`
* `Papers.arxiv_2207_05859.properDivFracPowClassSet_equiv_circuits_sub_two`,
  `Papers.arxiv_2207_05859.properDivFracPowClassSet_equiv_circuits_sub_three`,
  `Papers.arxiv_2207_05859.primLengthFracPowClassSet_equiv_circuits_sub_one`
* `Papers.arxiv_2207_05859.lieComplexity_add_succ_le`,
  `Papers.arxiv_2207_05859.lieComplexity_add_succ_add_two_le`

## Source correspondence

* `quasi-small.tex:111-204`: Lemmas
  `length-2`, `length-3`, `length-4`, and proofs of Theorems `Lie:2` and `Lie:3`.
* `Introduction.tex:27-36`: Statements of Theorems `Lie:2` and
  `Lie:3`.

## Formalization Notes

* In Lemma `length-2` (`quasi-small.tex:116-121`) and Lemma `length-3` (`quasi-small.tex:128-133`),
  the displayed target sets omit the divisibility condition `|p| ∣ n` present on the LHS and used
  explicitly in the proof (`quasi-small.tex:125, 166, 189`); without `|p| ∣ n`, `w = (aba)^\omega`
  at `n = 4` (`lemma_length2_unguarded_counterexample`) and `n = 7`
  (`lemma_length3_unguarded_counterexample`) refute the bijection. Restoring `p.length ∣ n` yields
  the intended bijections and Theorems `Lie:2` and `Lie:3` unconditionally.
-/

public section

namespace Papers.arxiv_2207_05859

open Graph InfiniteWord List

section MoreFacts

variable {α : Type*}

/-- The union `⋃_{i ∣ n, 1 ≤ i < n} {[p]_n | [p]_n ⊆ Fac(w), p ∈ Prim(w), |p| = i}` of proper
divisor fractional-power classes appearing in `CL_w(n)` (`quasi-small.tex:119, 131, 164`). -/
def properDivFracPowClassSet (w : ℕ → α) (n : ℕ) : Set (Set (List α)) :=
  ⋃ i ∈ {i : ℕ | i ∣ n ∧ 1 ≤ i ∧ i < n},
    {S : Set (List α) | ∃ p : List α, p ∈ oneSidedWordFactors w ∧ IsPrimitive p ∧
      p.length = i ∧ S = fracPowClass p n ∧ S ⊆ oneSidedWordFactors w}

theorem properDivFracPowClassSet_def (w : ℕ → α) (n : ℕ) :
    properDivFracPowClassSet w n =
      ⋃ i ∈ {i : ℕ | i ∣ n ∧ 1 ≤ i ∧ i < n},
        {S : Set (List α) | ∃ p : List α, p ∈ oneSidedWordFactors w ∧ IsPrimitive p ∧
          p.length = i ∧ S = fracPowClass p n ∧ S ⊆ oneSidedWordFactors w} := by rfl

theorem mem_properDivFracPowClassSet_iff {w : ℕ → α} {n : ℕ} {S : Set (List α)} :
    S ∈ properDivFracPowClassSet w n ↔
      ∃ p : List α, p ∈ oneSidedWordFactors w ∧ IsPrimitive p ∧
        p.length ∣ n ∧ p.length < n ∧ S = fracPowClass p n ∧ S ⊆ oneSidedWordFactors w := by
  rw [properDivFracPowClassSet_def]
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
  constructor
  · rintro ⟨i, ⟨hdvd, _, hlt⟩, p, hpf, hpp, rfl, hS, hsub⟩
    exact ⟨p, hpf, hpp, hdvd, hlt, hS, hsub⟩
  · rintro ⟨p, hpf, hpp, hdvd, hlt, hS, hsub⟩
    exact ⟨p.length, ⟨hdvd, List.length_pos_of_ne_nil (isPrimitive_iff.1 hpp).1, hlt⟩,
      p, hpf, hpp, rfl, hS, hsub⟩

private lemma properDivFracPowClassSet_subset_lieClassSet (w : ℕ → α) {n : ℕ} (hn : 1 ≤ n) :
    properDivFracPowClassSet w n ⊆ lieClassSet w n := by
  intro S hS
  obtain ⟨p, hpf, hpp, hdvd, _, rfl, hsub⟩ := mem_properDivFracPowClassSet_iff.1 hS
  rw [lieClassSet_eq_biUnion_prim w hn]
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
  exact ⟨p.length, ⟨hdvd, List.length_pos_of_ne_nil (isPrimitive_iff.1 hpp).1⟩,
    p, hpf, hpp, rfl, rfl, hsub⟩

private lemma primLieClassSet_subset_lieClassSet (w : ℕ → α) (n : ℕ) :
    primLieClassSet w n ⊆ lieClassSet w n :=
  fun _ ⟨p, hlen, _, hC, hsub⟩ ↦ ⟨p, hlen, hC, hsub⟩

private lemma lieClassSet_eq_properDiv_union_prim (w : ℕ → α) {n : ℕ} (hn : 1 ≤ n) :
    lieClassSet w n = properDivFracPowClassSet w n ∪ primLieClassSet w n := by
  apply Set.Subset.antisymm _ (Set.union_subset (properDivFracPowClassSet_subset_lieClassSet w hn)
    (primLieClassSet_subset_lieClassSet w n))
  intro S hS
  rw [lieClassSet_eq_biUnion_prim w hn] at hS
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop] at hS
  obtain ⟨i, ⟨hdvd, _⟩, p, hpf, hpp, rfl, rfl, hsub⟩ := hS
  have hple : p.length ≤ n := Nat.le_of_dvd hn hdvd
  rcases Nat.lt_or_eq_of_le hple with hlt | heq
  · exact Or.inl (mem_properDivFracPowClassSet_iff.2 ⟨p, hpf, hpp, hdvd, hlt, rfl, hsub⟩)
  · right
    have hp_ne : p ≠ [] := (isPrimitive_iff.1 hpp).1
    have hclass : fracPowClass p n = conjClass p := by
      rw [← heq, fracPowClass_self_length hp_ne]
    exact ⟨p, heq, hpp, hclass, hclass ▸ hsub⟩

private lemma disjoint_properDiv_primLieClassSet (w : ℕ → α) (n : ℕ) :
    Disjoint (properDivFracPowClassSet w n) (primLieClassSet w n) := by
  rw [Set.disjoint_left]
  intro S hprop hprim
  obtain ⟨p, _, hpp, _, hlt, rfl, _⟩ := mem_properDivFracPowClassSet_iff.1 hprop
  obtain ⟨q, hqlen, hqp, hS_eq, _⟩ := hprim
  have hq_ne : q ≠ [] := (isPrimitive_iff.1 hqp).1
  have hq_frac : conjClass q = fracPowClass q n := by
    rw [← hqlen, fracPowClass_self_length hq_ne]
  rw [hq_frac] at hS_eq
  have hconj := (fracPowClass_eq_iff_isConjugate_of_le hpp hqp hlt.le hqlen.le).1 hS_eq
  have := isConjugate_length_eq hconj
  omega

/-- Partition of Lie complexity into proper-divisor classes and length-`n` primitive classes:
`L_w(n) = |properDivFracPowClassSet w n| + p(n)` (`quasi-small.tex:170, 195-196`). -/
theorem lieComplexity_eq_properDiv_add_prim [Finite α] (w : ℕ → α) {n : ℕ} (hn : 1 ≤ n) :
    lieComplexity w n = (properDivFracPowClassSet w n).ncard + primLieComplexity w n := by
  rw [lieComplexity_def, primLieComplexity_def, lieClassSet_eq_properDiv_union_prim w hn]
  exact Set.ncard_union_eq (disjoint_properDiv_primLieClassSet w n)
    ((lieClassSet_finite w n).subset (properDivFracPowClassSet_subset_lieClassSet w hn))
    (primLieClassSet_finite w n)

/-- **Counterexample to unguarded printed `Lemma length-2` (`quasi-small.tex:116-121`)**: on
`abaWord = (aba)^\omega` at `n = 4 > 3`, `properDivFracPowClassSet abaWord 4` is empty while the
printed target set without `p.length ∣ n` contains `C(aba, 2)`, so no bijection exists. -/
theorem lemma_length2_unguarded_counterexample :
    3 < (4 : ℕ) ∧
      ¬ Nonempty
        (properDivFracPowClassSet abaWord 4 ≃
          {C : RauzyCircuit abaWord (4 - 2) |
            ∃ p ∈ oneSidedWordFactors abaWord, ∃ (hp : IsPrimitive p) (_ : p.length < 4)
              (_ : fracPowClass p 4 ⊆ oneSidedWordFactors abaWord)
              (hlen : p.length - 1 ≤ 4 - 2)
              (hsub' : fracPowClass p ((4 - 2) + 1) ⊆ oneSidedWordFactors abaWord),
              C = circuitOfPrim abaWord (4 - 2) p hp hlen hsub'}) := by
  refine ⟨by decide, fun ⟨eqv⟩ ↦ ?_⟩
  have hnot : ∀ S, S ∉ properDivFracPowClassSet abaWord 4 := by
    intro S hmem
    obtain ⟨p, _, hp_prim, hdvd, hlt, rfl, hsub⟩ := mem_properDivFracPowClassSet_iff.1 hmem
    obtain ⟨hp3, _⟩ := abaWord_prim_length_eq_three (by decide : 3 ≤ 4) hp_prim hlt.le hsub
    rw [hp3] at hdvd; exact absurd hdvd (by decide)
  have haba_fac : abaBase ∈ oneSidedWordFactors abaWord :=
    mem_oneSidedWordFactors_iff.2 ⟨0, by decide⟩
  have haba_sub4 : fracPowClass abaBase 4 ⊆ oneSidedWordFactors abaWord := fun u hu ↦ by
    have hmem : u ∈ oneSidedLanguageOfLength abaWord 4 := by
      rwa [oneSidedLanguageOfLength_abaWord]
    exact (mem_oneSidedLanguageOfLength_iff_factors_and_length.1 hmem).1
  have haba_sub3 : fracPowClass abaBase 3 ⊆ oneSidedWordFactors abaWord :=
    fracPowClass_subset_of_le (by decide : 3 ≤ 4) haba_sub4 fun _ hv _ htv ↦
      isInfix_mem_oneSidedWordFactors hv htv
  let C₀ := circuitOfPrim abaWord 2 abaBase abaBase_isPrimitive (by decide) haba_sub3
  let x := eqv.symm ⟨C₀, abaBase, haba_fac, abaBase_isPrimitive, by decide, haba_sub4,
    by decide, haba_sub3, rfl⟩
  exact hnot x.1 x.2

/-- **Counterexample to unguarded printed `Lemma length-3` (`quasi-small.tex:128-133`)**: on
`abaWord = (aba)^\omega` at `n = 7 > 5`, `properDivFracPowClassSet abaWord 7` is empty while the
printed target set without `p.length ∣ n` contains `C(aba, 4)`, so no bijection exists. -/
theorem lemma_length3_unguarded_counterexample :
    5 < (7 : ℕ) ∧
      ¬ Nonempty
        (properDivFracPowClassSet abaWord 7 ≃
          {C : RauzyCircuit abaWord (7 - 3) |
            ∃ p ∈ oneSidedWordFactors abaWord, ∃ (hp : IsPrimitive p) (_ : p.length < 7)
              (_ : fracPowClass p 7 ⊆ oneSidedWordFactors abaWord)
              (hlen : p.length - 1 ≤ 7 - 3)
              (hsub' : fracPowClass p ((7 - 3) + 1) ⊆ oneSidedWordFactors abaWord),
              C = circuitOfPrim abaWord (7 - 3) p hp hlen hsub'}) := by
  refine ⟨by decide, fun ⟨eqv⟩ ↦ ?_⟩
  have hnot : ∀ S, S ∉ properDivFracPowClassSet abaWord 7 := by
    intro S hmem
    obtain ⟨p, _, hp_prim, hdvd, hlt, rfl, hsub⟩ := mem_properDivFracPowClassSet_iff.1 hmem
    obtain ⟨hp3, _⟩ := abaWord_prim_length_eq_three (by decide : 3 ≤ 7) hp_prim hlt.le hsub
    rw [hp3] at hdvd; exact absurd hdvd (by decide)
  have haba_fac : abaBase ∈ oneSidedWordFactors abaWord :=
    mem_oneSidedWordFactors_iff.2 ⟨0, by decide⟩
  have haba_sub7 : fracPowClass abaBase 7 ⊆ oneSidedWordFactors abaWord := fun u hu ↦ by
    have hmem : u ∈ oneSidedLanguageOfLength abaWord 7 := by
      rwa [oneSidedLanguageOfLength_abaWord]
    exact (mem_oneSidedLanguageOfLength_iff_factors_and_length.1 hmem).1
  have haba_sub5 : fracPowClass abaBase 5 ⊆ oneSidedWordFactors abaWord :=
    fracPowClass_subset_of_le (by decide : 5 ≤ 7) haba_sub7 fun _ hv _ htv ↦
      isInfix_mem_oneSidedWordFactors hv htv
  let C₀ := circuitOfPrim abaWord 4 abaBase abaBase_isPrimitive (by decide) haba_sub5
  let x := eqv.symm ⟨C₀, abaBase, haba_fac, abaBase_isPrimitive, by decide, haba_sub7,
    by decide, haba_sub5, rfl⟩
  exact hnot x.1 x.2

private lemma proper_divisor_le_half {d n : ℕ} (hdpos : 1 ≤ d) (hdvd : d ∣ n) (hlt : d < n) :
    2 * d ≤ n := by
  obtain ⟨k, rfl⟩ := hdvd
  have hk2 : 2 ≤ k := by
    by_contra h
    have hk01 : k = 0 ∨ k = 1 := by omega
    rcases hk01 with rfl | rfl <;> omega
  calc 2 * d = d * 2 := Nat.mul_comm 2 d
    _ ≤ d * k := Nat.mul_le_mul_left d hk2

private lemma proper_divisor_sub_one_le_sub_two {d n : ℕ} (hn : 2 ≤ n) (hdpos : 1 ≤ d)
    (hdvd : d ∣ n) (hlt : d < n) : d - 1 ≤ n - 2 := by
  have := proper_divisor_le_half hdpos hdvd hlt
  omega

private lemma proper_divisor_sub_one_le_sub_three {d n : ℕ} (hn : 3 ≤ n) (hdpos : 1 ≤ d)
    (hdvd : d ∣ n) (hlt : d < n) : d - 1 ≤ n - 3 := by
  have h2 := proper_divisor_le_half hdpos hdvd hlt
  by_cases hn5 : n = 5
  · subst hn5
    have hd2 : d ≤ 2 := by omega
    interval_cases d <;> simp_all
  · omega

/-- **Repaired `Lemma length-2` (`quasi-small.tex:116-126`)**: for every `n ≥ 2` (in particular
`n > 3`), `properDivFracPowClassSet w n` bijects onto the set of circuits `C(p, n - 2)` in
`\Gamma_{n-2}(w)` with `p ∈ Prim(w)`, `p.length ∣ n`, `p.length < n`, and `[p]_n ⊆ Fac(w)`. -/
noncomputable def properDivFracPowClassSet_equiv_circuits_sub_two (w : ℕ → α) {n : ℕ}
    (hn : 2 ≤ n) :
    properDivFracPowClassSet w n ≃
      {C : RauzyCircuit w (n - 2) |
        ∃ p ∈ oneSidedWordFactors w, ∃ (hp : IsPrimitive p) (_ : p.length ∣ n)
          (_ : p.length < n) (_ : fracPowClass p n ⊆ oneSidedWordFactors w)
          (hlen : p.length - 1 ≤ n - 2)
          (hsub' : fracPowClass p ((n - 2) + 1) ⊆ oneSidedWordFactors w),
          C = circuitOfPrim w (n - 2) p hp hlen hsub'} := by
  classical
  have hex_all : ∀ S : properDivFracPowClassSet w n,
      ∃ p ∈ oneSidedWordFactors w, IsPrimitive p ∧ p.length ∣ n ∧ p.length < n ∧
        S.1 = fracPowClass p n ∧ fracPowClass p n ⊆ oneSidedWordFactors w := fun S ↦ by
    obtain ⟨p, hpf, hp, hdvd, hlt, hS, hsub⟩ := mem_properDivFracPowClassSet_iff.1 S.2
    exact ⟨p, hpf, hp, hdvd, hlt, hS, hS ▸ hsub⟩
  choose pOf hp_fac hp_prim hp_dvd hp_lt hS_eq hp_sub using hex_all
  have hlenOf : ∀ S, (pOf S).length - 1 ≤ n - 2 := fun S ↦
    proper_divisor_sub_one_le_sub_two hn
      (List.length_pos_of_ne_nil (isPrimitive_iff.1 (hp_prim S)).1) (hp_dvd S) (hp_lt S)
  have hsubOf : ∀ S, fracPowClass (pOf S) ((n - 2) + 1) ⊆ oneSidedWordFactors w := fun S ↦
    fracPowClass_subset_of_le (by omega) (hp_sub S) fun _ hv _ htv ↦
      isInfix_mem_oneSidedWordFactors hv htv
  refine Equiv.ofBijective (fun S ↦ ⟨circuitOfPrim w (n - 2) (pOf S) (hp_prim S)
      (hlenOf S) (hsubOf S), pOf S, hp_fac S, hp_prim S, hp_dvd S, hp_lt S, hp_sub S,
      hlenOf S, hsubOf S, rfl⟩) ⟨?_, ?_⟩
  · intro S₁ S₂ hfeq
    apply Subtype.ext
    have hconj : IsConjugate (pOf S₁) (pOf S₂) :=
      (circuitOfPrim_eq_iff (hp_prim S₁) (hp_prim S₂) _ _ _ _).1 (congrArg Subtype.val hfeq)
    exact (hS_eq S₁).trans ((fracPowClass_eq_of_isConjugate hconj n).trans (hS_eq S₂).symm)
  · rintro ⟨C, p, hpf, hp, hdvd, hlt, hsub, hlen, hsub', rfl⟩
    have hS_mem : fracPowClass p n ∈ properDivFracPowClassSet w n :=
      mem_properDivFracPowClassSet_iff.2 ⟨p, hpf, hp, hdvd, hlt, rfl, hsub⟩
    let S₀ : properDivFracPowClassSet w n := ⟨fracPowClass p n, hS_mem⟩
    refine ⟨S₀, Subtype.ext ?_⟩
    have hconj : IsConjugate (pOf S₀) p :=
      (fracPowClass_eq_iff_isConjugate_of_le (hp_prim S₀) hp (hp_lt S₀).le hlt.le).1
        (hS_eq S₀).symm
    exact (circuitOfPrim_eq_iff (hp_prim S₀) hp _ _ _ _).2 hconj

/-- **Repaired `Lemma length-3` (`quasi-small.tex:128-137`)**: for every `n ≥ 3` (in particular
`n > 5`), `properDivFracPowClassSet w n` bijects onto the set of circuits `C(p, n - 3)` in
`\Gamma_{n-3}(w)` with `p ∈ Prim(w)`, `p.length ∣ n`, `p.length < n`, and `[p]_n ⊆ Fac(w)`. -/
noncomputable def properDivFracPowClassSet_equiv_circuits_sub_three (w : ℕ → α) {n : ℕ}
    (hn : 3 ≤ n) :
    properDivFracPowClassSet w n ≃
      {C : RauzyCircuit w (n - 3) |
        ∃ p ∈ oneSidedWordFactors w, ∃ (hp : IsPrimitive p) (_ : p.length ∣ n)
          (_ : p.length < n) (_ : fracPowClass p n ⊆ oneSidedWordFactors w)
          (hlen : p.length - 1 ≤ n - 3)
          (hsub' : fracPowClass p ((n - 3) + 1) ⊆ oneSidedWordFactors w),
          C = circuitOfPrim w (n - 3) p hp hlen hsub'} := by
  classical
  have hex_all : ∀ S : properDivFracPowClassSet w n,
      ∃ p ∈ oneSidedWordFactors w, IsPrimitive p ∧ p.length ∣ n ∧ p.length < n ∧
        S.1 = fracPowClass p n ∧ fracPowClass p n ⊆ oneSidedWordFactors w := fun S ↦ by
    obtain ⟨p, hpf, hp, hdvd, hlt, hS, hsub⟩ := mem_properDivFracPowClassSet_iff.1 S.2
    exact ⟨p, hpf, hp, hdvd, hlt, hS, hS ▸ hsub⟩
  choose pOf hp_fac hp_prim hp_dvd hp_lt hS_eq hp_sub using hex_all
  have hlenOf : ∀ S, (pOf S).length - 1 ≤ n - 3 := fun S ↦
    proper_divisor_sub_one_le_sub_three hn
      (List.length_pos_of_ne_nil (isPrimitive_iff.1 (hp_prim S)).1) (hp_dvd S) (hp_lt S)
  have hsubOf : ∀ S, fracPowClass (pOf S) ((n - 3) + 1) ⊆ oneSidedWordFactors w := fun S ↦
    fracPowClass_subset_of_le (by omega) (hp_sub S) fun _ hv _ htv ↦
      isInfix_mem_oneSidedWordFactors hv htv
  refine Equiv.ofBijective (fun S ↦ ⟨circuitOfPrim w (n - 3) (pOf S) (hp_prim S)
      (hlenOf S) (hsubOf S), pOf S, hp_fac S, hp_prim S, hp_dvd S, hp_lt S, hp_sub S,
      hlenOf S, hsubOf S, rfl⟩) ⟨?_, ?_⟩
  · intro S₁ S₂ hfeq
    apply Subtype.ext
    have hconj : IsConjugate (pOf S₁) (pOf S₂) :=
      (circuitOfPrim_eq_iff (hp_prim S₁) (hp_prim S₂) _ _ _ _).1 (congrArg Subtype.val hfeq)
    exact (hS_eq S₁).trans ((fracPowClass_eq_of_isConjugate hconj n).trans (hS_eq S₂).symm)
  · rintro ⟨C, p, hpf, hp, hdvd, hlt, hsub, hlen, hsub', rfl⟩
    have hS_mem : fracPowClass p n ∈ properDivFracPowClassSet w n :=
      mem_properDivFracPowClassSet_iff.2 ⟨p, hpf, hp, hdvd, hlt, rfl, hsub⟩
    let S₀ : properDivFracPowClassSet w n := ⟨fracPowClass p n, hS_mem⟩
    refine ⟨S₀, Subtype.ext ?_⟩
    have hconj : IsConjugate (pOf S₀) p :=
      (fracPowClass_eq_iff_isConjugate_of_le (hp_prim S₀) hp (hp_lt S₀).le hlt.le).1
        (hS_eq S₀).symm
    exact (circuitOfPrim_eq_iff (hp_prim S₀) hp _ _ _ _).2 hconj

/-- **`Lemma length-4` (`quasi-small.tex:139-148`)**: for every `n ≥ 1`, `primLieClassSet w n`
(`{[p]_n | [p]_n ⊆ Fac(w), p ∈ Prim(w), |p| = n}`) bijects onto the set of primitive circuits
`C(p, n - 1)` in `\Gamma_{n-1}(w)`. -/
noncomputable def primLengthFracPowClassSet_equiv_circuits_sub_one (w : ℕ → α) {n : ℕ}
    (hn : 1 ≤ n) :
    primLieClassSet w n ≃
      {C : RauzyCircuit w (n - 1) |
        ∃ p ∈ oneSidedWordFactors w, ∃ (hp : IsPrimitive p) (_ : p.length = n)
          (_ : fracPowClass p n ⊆ oneSidedWordFactors w)
          (hlen : p.length - 1 ≤ n - 1)
          (hsub' : fracPowClass p ((n - 1) + 1) ⊆ oneSidedWordFactors w),
          C = circuitOfPrim w (n - 1) p hp hlen hsub'} := by
  classical
  have hex_all : ∀ S : primLieClassSet w n,
      ∃ p ∈ oneSidedWordFactors w, IsPrimitive p ∧ p.length = n ∧
        S.1 = conjClass p ∧ fracPowClass p n ⊆ oneSidedWordFactors w := fun S ↦ by
    obtain ⟨p, hlen, hp, hS, hsub⟩ := mem_primLieClassSet_iff.1 S.2
    have hp_ne : p ≠ [] := (isPrimitive_iff.1 hp).1
    have hclass : fracPowClass p n = conjClass p := by
      rw [← hlen, fracPowClass_self_length hp_ne]
    exact ⟨p, hsub (hS ▸ self_mem_conjClass p), hp, hlen, hS, hclass ▸ hS ▸ hsub⟩
  choose pOf hp_fac hp_prim hp_len hS_eq hp_sub using hex_all
  have hlenOf : ∀ S, (pOf S).length - 1 ≤ n - 1 := fun S ↦ by have := hp_len S; omega
  have hsubOf : ∀ S, fracPowClass (pOf S) ((n - 1) + 1) ⊆ oneSidedWordFactors w := fun S ↦ by
    simpa [Nat.sub_add_cancel hn] using hp_sub S
  refine Equiv.ofBijective (fun S ↦ ⟨circuitOfPrim w (n - 1) (pOf S) (hp_prim S)
      (hlenOf S) (hsubOf S), pOf S, hp_fac S, hp_prim S, hp_len S, hp_sub S,
      hlenOf S, hsubOf S, rfl⟩) ⟨?_, ?_⟩
  · intro S₁ S₂ hfeq
    apply Subtype.ext
    have hconj : IsConjugate (pOf S₁) (pOf S₂) :=
      (circuitOfPrim_eq_iff (hp_prim S₁) (hp_prim S₂) _ _ _ _).1 (congrArg Subtype.val hfeq)
    exact (hS_eq S₁).trans ((conjClass_eq_iff.2 hconj).trans (hS_eq S₂).symm)
  · rintro ⟨C, p, _, hp, hp_l, hsub, _, _, rfl⟩
    have hp_ne : p ≠ [] := (isPrimitive_iff.1 hp).1
    have hclass : conjClass p = fracPowClass p n := by
      rw [← hp_l, fracPowClass_self_length hp_ne]
    have hS_mem : conjClass p ∈ primLieClassSet w n :=
      mem_primLieClassSet_iff.2 ⟨p, hp_l, hp, rfl, hclass ▸ hsub⟩
    let S₀ : primLieClassSet w n := ⟨conjClass p, hS_mem⟩
    refine ⟨S₀, Subtype.ext ?_⟩
    have hconj : IsConjugate (pOf S₀) p := conjClass_eq_iff.1 (hS_eq S₀).symm
    exact (circuitOfPrim_eq_iff (hp_prim S₀) hp _ _ _ _).2 hconj

private def circuitSetAllDiv (w : ℕ → α) (l m : ℕ) : Set (RauzyCircuit w l) :=
  {C | ∃ p ∈ oneSidedWordFactors w, ∃ (hp : IsPrimitive p) (_ : p.length ∣ m)
    (hlen : p.length - 1 ≤ l) (hsub : fracPowClass p (l + 1) ⊆ oneSidedWordFactors w),
    fracPowClass p m ⊆ oneSidedWordFactors w ∧ C = circuitOfPrim w l p hp hlen hsub}

private def circuitSetProperDiv (w : ℕ → α) (l m : ℕ) : Set (RauzyCircuit w l) :=
  {C | ∃ p ∈ oneSidedWordFactors w, ∃ (hp : IsPrimitive p) (_ : p.length ∣ m)
    (_ : p.length < m) (hlen : p.length - 1 ≤ l)
    (hsub : fracPowClass p (l + 1) ⊆ oneSidedWordFactors w),
    fracPowClass p m ⊆ oneSidedWordFactors w ∧ C = circuitOfPrim w l p hp hlen hsub}

private lemma ncard_circuitSetAllDiv_self (w : ℕ → α) {n : ℕ} (hn : 1 ≤ n) :
    (circuitSetAllDiv w (n - 1) n).ncard = lieComplexity w n := by
  classical
  have hex_all : ∀ S : lieClassSet w n, ∃ p ∈ oneSidedWordFactors w, IsPrimitive p ∧
      p.length ∣ n ∧ S.1 = fracPowClass p n ∧ fracPowClass p n ⊆ oneSidedWordFactors w := fun S ↦ by
    let S₀ : Set (List α) := S.1
    have hm : S₀ ∈ lieClassSet w n := S.2
    rw [lieClassSet_eq_biUnion_prim w hn] at hm
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop] at hm
    obtain ⟨_, ⟨hdvd, _⟩, p, hpf, hp, rfl, hS_eq, hsub⟩ := hm
    exact ⟨p, hpf, hp, hdvd, hS_eq, hS_eq ▸ hsub⟩
  choose pOf hp_fac hp_prim hp_dvd hS_eq hp_sub using hex_all
  have hlenOf : ∀ S, (pOf S).length - 1 ≤ n - 1 := fun S ↦ by
    have := Nat.le_of_dvd hn (hp_dvd S); omega
  have hsubOf : ∀ S, fracPowClass (pOf S) ((n - 1) + 1) ⊆ oneSidedWordFactors w := fun S ↦ by
    simpa [Nat.sub_add_cancel hn] using hp_sub S
  let f : lieClassSet w n → circuitSetAllDiv w (n - 1) n := fun S ↦
    ⟨circuitOfPrim w (n - 1) (pOf S) (hp_prim S) (hlenOf S) (hsubOf S),
      pOf S, hp_fac S, hp_prim S, hp_dvd S, hlenOf S, hsubOf S, hp_sub S, rfl⟩
  have hbij : Function.Bijective f := by
    constructor
    · intro S₁ S₂ hfeq
      apply Subtype.ext
      have hconj : IsConjugate (pOf S₁) (pOf S₂) :=
        (circuitOfPrim_eq_iff (hp_prim S₁) (hp_prim S₂) _ _ _ _).1 (congrArg Subtype.val hfeq)
      exact (hS_eq S₁).trans ((fracPowClass_eq_of_isConjugate hconj n).trans (hS_eq S₂).symm)
    · rintro ⟨C, p, hpf, hp, hdvd, hlen, hsub_l, hsub_m, rfl⟩
      have hS_mem : fracPowClass p n ∈ lieClassSet w n := by
        rw [lieClassSet_eq_biUnion_prim w hn]
        simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
        exact ⟨p.length, ⟨hdvd, List.length_pos_of_ne_nil (isPrimitive_iff.1 hp).1⟩,
          p, hpf, hp, rfl, rfl, hsub_m⟩
      let S₀ : lieClassSet w n := ⟨fracPowClass p n, hS_mem⟩
      refine ⟨S₀, Subtype.ext ?_⟩
      have hple' : (pOf S₀).length ≤ n := Nat.le_of_dvd hn (hp_dvd S₀)
      have hple : p.length ≤ n := Nat.le_of_dvd hn hdvd
      have hconj := (fracPowClass_eq_iff_isConjugate_of_le (hp_prim S₀) hp hple' hple).1
        (hS_eq S₀).symm
      exact (circuitOfPrim_eq_iff (hp_prim S₀) hp _ _ _ _).2 hconj
  rw [lieComplexity_def, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact (Nat.card_congr (Equiv.ofBijective f hbij)).symm

private lemma ncard_circuitSetProperDiv_eq (w : ℕ → α) {l m : ℕ}
    (hlm : l + 1 ≤ m)
    (hfit : ∀ d : ℕ, 1 ≤ d → d ∣ m → d < m → d - 1 ≤ l) :
    (circuitSetProperDiv w l m).ncard = (properDivFracPowClassSet w m).ncard := by
  let f : properDivFracPowClassSet w m → circuitSetProperDiv w l m := fun S ↦ by
    classical
    have hex := mem_properDivFracPowClassSet_iff.1 S.2
    have hpf := hex.choose_spec.1
    have hp := hex.choose_spec.2.1
    have hdvd := hex.choose_spec.2.2.1
    have hlt := hex.choose_spec.2.2.2.1
    have hsub_m : fracPowClass hex.choose m ⊆ oneSidedWordFactors w :=
      hex.choose_spec.2.2.2.2.1 ▸ hex.choose_spec.2.2.2.2.2
    have hsub_l : fracPowClass hex.choose (l + 1) ⊆ oneSidedWordFactors w :=
      fracPowClass_subset_of_le hlm hsub_m fun _ hv _ htv ↦
        isInfix_mem_oneSidedWordFactors hv htv
    have hlen : hex.choose.length - 1 ≤ l :=
      hfit hex.choose.length (List.length_pos_of_ne_nil (isPrimitive_iff.1 hp).1) hdvd hlt
    exact ⟨circuitOfPrim w l hex.choose hp hlen hsub_l,
      hex.choose, hpf, hp, hdvd, hlt, hlen, hsub_l, hsub_m, rfl⟩
  have hbij : Function.Bijective f := by
    constructor
    · intro S₁ S₂ hfeq
      apply Subtype.ext
      have hc := congrArg Subtype.val hfeq
      dsimp only [f] at hc
      have hex₁ := mem_properDivFracPowClassSet_iff.1 S₁.2
      obtain ⟨_, hp₁, _, _, hS₁, _⟩ := hex₁.choose_spec
      have hex₂ := mem_properDivFracPowClassSet_iff.1 S₂.2
      obtain ⟨_, hp₂, _, _, hS₂, _⟩ := hex₂.choose_spec
      have hconj := (circuitOfPrim_eq_iff hp₁ hp₂ _ _ _ _).1 hc
      exact hS₁.trans ((fracPowClass_eq_of_isConjugate hconj m).trans hS₂.symm)
    · rintro ⟨C, p, hpf, hp, hdvd, hlt, hlen, hsub_l, hsub_m, rfl⟩
      have hS_mem : fracPowClass p m ∈ properDivFracPowClassSet w m :=
        mem_properDivFracPowClassSet_iff.2 ⟨p, hpf, hp, hdvd, hlt, rfl, hsub_m⟩
      refine ⟨⟨fracPowClass p m, hS_mem⟩, Subtype.ext ?_⟩
      dsimp only [f]
      have hex' := mem_properDivFracPowClassSet_iff.1 hS_mem
      obtain ⟨_, hp', _, hlt', hS', _⟩ := hex'.choose_spec
      have hconj := (fracPowClass_eq_iff_isConjugate_of_le hp' hp hlt'.le hlt.le).1 hS'.symm
      exact (circuitOfPrim_eq_iff hp' hp _ _ _ _).2 hconj
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact (Nat.card_congr (Equiv.ofBijective f hbij)).symm

private lemma ncard_circuits_len_one_le [Finite α] (w : ℕ → α) (l : ℕ)
    (T : Set (RauzyCircuit w l))
    (hT : ∀ C ∈ T, ∃ p ∈ oneSidedWordFactors w, ∃ (hp : IsPrimitive p)
      (hlen : p.length - 1 ≤ l) (hsub : fracPowClass p (l + 1) ⊆ oneSidedWordFactors w),
      p.length = 1 ∧ C = circuitOfPrim w l p hp hlen hsub) :
    T.ncard ≤ alphabetCard w := by
  classical
  have _ : Finite (RauzyCircuit w l) := finite_rauzyCircuit w l
  have hex_a : ∀ C : T, ∃ a ∈ wordAlphabet w,
      ∃ hsub : fracPowClass [a] (l + 1) ⊆ oneSidedWordFactors w,
      C.1 = circuitOfPrim w l [a] (isPrimitive_singleton a) (by simp) hsub := fun C ↦ by
    obtain ⟨p, hpf, _, _, hsub, hp1, hC⟩ := hT C.1 C.2
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 hp1
    obtain ⟨i, hi⟩ := mem_oneSidedWordFactors_iff.1 hpf
    rw [List.length_singleton, infSlice_one, List.cons.injEq] at hi
    exact ⟨a, ⟨i, hi.1⟩, hsub, hC⟩
  choose aOf ha_mem hsubOf hC_eq using hex_a
  let g : T → wordAlphabet w := fun C ↦ ⟨aOf C, ha_mem C⟩
  have hg_inj : Function.Injective g := fun C₁ C₂ hg ↦ by
    have ha : aOf C₁ = aOf C₂ := congrArg Subtype.val hg
    apply Subtype.ext
    rw [hC_eq C₁, hC_eq C₂]
    exact (circuitOfPrim_eq_iff _ _ _ _ _ _).2 (ha ▸ isConjugate_refl _)
  rw [alphabetCard_def, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.card_le_card_of_injective g hg_inj

private lemma ncard_circuits_len_two_le [Finite α] (w : ℕ → α) (l : ℕ)
    (T : Set (RauzyCircuit w l))
    (hT : ∀ C ∈ T, ∃ p ∈ oneSidedWordFactors w, ∃ (hp : IsPrimitive p)
      (hlen : p.length - 1 ≤ l) (hsub : fracPowClass p (l + 1) ⊆ oneSidedWordFactors w),
      p.length = 2 ∧ C = circuitOfPrim w l p hp hlen hsub) :
    T.ncard ≤ alphabetCard w ^ 2 := by
  classical
  have _ : Finite (RauzyCircuit w l) := finite_rauzyCircuit w l
  have hex_ab : ∀ C : T, ∃ ab ∈ wordAlphabet w ×ˢ wordAlphabet w,
      ∃ (hp : IsPrimitive [ab.1, ab.2]) (hlen : [ab.1, ab.2].length - 1 ≤ l)
        (hsub : fracPowClass [ab.1, ab.2] (l + 1) ⊆ oneSidedWordFactors w),
        C.1 = circuitOfPrim w l [ab.1, ab.2] hp hlen hsub := fun C ↦ by
    obtain ⟨p, hpf, hp, hlen, hsub, hp2, hC⟩ := hT C.1 C.2
    rcases p with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
    · simp at hp2
    · simp at hp2
    · have ha_fac : [a] ∈ oneSidedWordFactors w :=
        isInfix_mem_oneSidedWordFactors hpf ⟨[], [b], rfl⟩
      have hb_fac : [b] ∈ oneSidedWordFactors w :=
        isInfix_mem_oneSidedWordFactors hpf ⟨[a], [], rfl⟩
      obtain ⟨ia, hia⟩ := mem_oneSidedWordFactors_iff.1 ha_fac
      obtain ⟨ib, hib⟩ := mem_oneSidedWordFactors_iff.1 hb_fac
      rw [List.length_singleton, infSlice_one, List.cons.injEq] at hia hib
      exact ⟨(a, b), ⟨⟨ia, hia.1⟩, ⟨ib, hib.1⟩⟩, hp, hlen, hsub, hC⟩
    · simp at hp2
  choose abOf hab_mem hpOf hlenOf hsubOf hC_eq using hex_ab
  let g : T → ↥(wordAlphabet w ×ˢ wordAlphabet w) := fun C ↦ ⟨abOf C, hab_mem C⟩
  have hg_inj : Function.Injective g := fun C₁ C₂ hg ↦ by
    have hab : abOf C₁ = abOf C₂ := congrArg Subtype.val hg
    apply Subtype.ext
    rw [hC_eq C₁, hC_eq C₂]
    exact (circuitOfPrim_eq_iff _ _ _ _ _ _).2 (by rw [hab])
  have hprod : (wordAlphabet w ×ˢ wordAlphabet w).ncard = alphabetCard w ^ 2 := by
    rw [Set.ncard_prod, alphabetCard_def, sq]
  rw [← hprod, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.card_le_card_of_injective g hg_inj

/-- **Theorem `Lie:2` (`Introduction.tex:27-30`, `quasi-small.tex:150-179`)**: for every infinite
word `w` over a finite alphabet and every `n ≥ 1`,
`L_w(n) + L_w(n + 1) ≤ C_w(n) - C_w(n - 1) + 1 + |\mathrm{Alph}(w)| + p(n + 1)`. -/
theorem lieComplexity_add_succ_le [Finite α] (w : ℕ → α) {n : ℕ} (hn : 1 ≤ n) :
    lieComplexity w n + lieComplexity w (n + 1) ≤
      oneSidedComplexity w n - oneSidedComplexity w (n - 1) + 1 +
        alphabetCard w + primLieComplexity w (n + 1) := by
  rcases Nat.eq_or_lt_of_le hn with rfl | hn2
  · change lieComplexity w 1 + lieComplexity w 2 ≤
        oneSidedComplexity w 1 - oneSidedComplexity w 0 + 1 +
          alphabetCard w + primLieComplexity w 2
    rw [lieComplexity_one, lieComplexity_eq_properDiv_add_prim w (by decide : 1 ≤ 2),
      ← alphabetCard_eq_oneSidedComplexity_one, oneSidedComplexity_zero]
    have hpos := alphabetCard_pos w
    have hprop2 : (properDivFracPowClassSet w 2).ncard ≤ alphabetCard w := by
      have hsub : properDivFracPowClassSet w 2 ⊆
          (fun a : α ↦ fracPowClass [a] 2) '' wordAlphabet w := by
        intro S hS
        obtain ⟨p, hpf, hp, hdvd, hlt, rfl, _⟩ := mem_properDivFracPowClassSet_iff.1 hS
        have hp_pos : 1 ≤ p.length := List.length_pos_of_ne_nil (isPrimitive_iff.1 hp).1
        obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 (by omega : p.length = 1)
        obtain ⟨i, hi⟩ := mem_oneSidedWordFactors_iff.1 hpf
        rw [List.length_singleton, infSlice_one, List.cons.injEq] at hi
        exact ⟨a, ⟨i, hi.1⟩, rfl⟩
      calc (properDivFracPowClassSet w 2).ncard
          ≤ ((fun a : α ↦ fracPowClass [a] 2) '' wordAlphabet w).ncard :=
            Set.ncard_le_ncard hsub ((wordAlphabet_finite w).image _)
        _ ≤ (wordAlphabet w).ncard := Set.ncard_image_le (wordAlphabet_finite w)
        _ = alphabetCard w := rfl
    omega
  · have _ : Finite (RauzyCircuit w (n - 1)) := finite_rauzyCircuit w (n - 1)
    let Sn := circuitSetAllDiv w (n - 1) n
    let Sn1 := circuitSetProperDiv w (n - 1) (n + 1)
    have hcard_Sn : Sn.ncard = lieComplexity w n := ncard_circuitSetAllDiv_self w hn
    have hcard_Sn1 : Sn1.ncard = (properDivFracPowClassSet w (n + 1)).ncard :=
      ncard_circuitSetProperDiv_eq w (by omega) fun d hdpos hdvd hlt ↦ by
        have := proper_divisor_sub_one_le_sub_two (by omega : 2 ≤ n + 1) hdpos hdvd hlt; omega
    have hunion_qs : Sn ∪ Sn1 ⊆ quasiSmallCircuitSet w (n - 1) := by
      rintro C (⟨p, _, hp, _, hlen, hsub, _, rfl⟩ | ⟨p, _, hp, _, _, hlen, hsub, _, rfl⟩) <;>
        exact mem_quasiSmallCircuitSet_iff.2 (isQuasiSmallCircuit_circuitOfPrim hp hlen hsub)
    have hunion_le : (Sn ∪ Sn1).ncard ≤
        oneSidedComplexity w n - oneSidedComplexity w (n - 1) + 1 :=
      (Set.ncard_le_ncard hunion_qs (Set.toFinite _)).trans
        (by rw [← quasiSmallComplexity_def]; simpa [Nat.sub_add_cancel hn] using
          quasiSmallComplexity_le_complexity_sub_add_one w (n - 1))
    have hinter_le : (Sn ∩ Sn1).ncard ≤ alphabetCard w := by
      refine ncard_circuits_len_one_le w (n - 1) (Sn ∩ Sn1) ?_
      rintro C ⟨⟨p, hpf, hp, hdvd_n, hlen_p, hsub_p, _, rfl⟩,
        ⟨q, _, hq, hdvd_n1, _, hlen_q, hsub_q, _, hCq⟩⟩
      have hconj : IsConjugate p q :=
        (circuitOfPrim_eq_iff hp hq hlen_p hlen_q hsub_p hsub_q).1 hCq
      have hdvd_n1' : p.length ∣ n + 1 := (isConjugate_length_eq hconj).symm ▸ hdvd_n1
      have hdvd_one : p.length ∣ 1 := by
        obtain ⟨a, ha⟩ := hdvd_n; obtain ⟨b, hb⟩ := hdvd_n1'
        exact ⟨b - a, by rw [Nat.mul_sub_left_distrib, ← hb, ← ha]; omega⟩
      exact ⟨p, hpf, hp, hlen_p, hsub_p, Nat.eq_one_of_dvd_one hdvd_one, rfl⟩
    have hsum_Sn : Sn.ncard + Sn1.ncard = (Sn ∪ Sn1).ncard + (Sn ∩ Sn1).ncard :=
      (Set.ncard_union_add_ncard_inter Sn Sn1 (Set.toFinite _) (Set.toFinite _)).symm
    rw [lieComplexity_eq_properDiv_add_prim w (by omega : 1 ≤ n + 1), ← hcard_Sn, ← hcard_Sn1]
    omega

/-- **Theorem `Lie:3` (`Introduction.tex:33-36`, `quasi-small.tex:181-204`)**: for every infinite
word `w` over a finite alphabet and every `n ≥ 6`,
`L_w(n) + L_w(n + 1) + L_w(n + 2) ≤ C_w(n) - C_w(n - 1) + 1 + 3|\mathrm{Alph}(w)| +
|\mathrm{Alph}(w)|^2 + p(n + 1) + p(n + 2)`. -/
theorem lieComplexity_add_succ_add_two_le [Finite α] (w : ℕ → α) {n : ℕ} (hn : 6 ≤ n) :
    lieComplexity w n + lieComplexity w (n + 1) + lieComplexity w (n + 2) ≤
      oneSidedComplexity w n - oneSidedComplexity w (n - 1) + 1 +
        3 * alphabetCard w + alphabetCard w ^ 2 +
        primLieComplexity w (n + 1) + primLieComplexity w (n + 2) := by
  have _ : Finite (RauzyCircuit w (n - 1)) := finite_rauzyCircuit w (n - 1)
  let Sn := circuitSetAllDiv w (n - 1) n
  let Sn1 := circuitSetProperDiv w (n - 1) (n + 1)
  let Sn2 := circuitSetProperDiv w (n - 1) (n + 2)
  have hcard_Sn : Sn.ncard = lieComplexity w n := ncard_circuitSetAllDiv_self w (by omega)
  have hcard_Sn1 : Sn1.ncard = (properDivFracPowClassSet w (n + 1)).ncard :=
    ncard_circuitSetProperDiv_eq w (by omega) fun d hdpos hdvd hlt ↦ by
      have := proper_divisor_sub_one_le_sub_two (by omega : 2 ≤ n + 1) hdpos hdvd hlt; omega
  have hcard_Sn2 : Sn2.ncard = (properDivFracPowClassSet w (n + 2)).ncard :=
    ncard_circuitSetProperDiv_eq w (by omega) fun d hdpos hdvd hlt ↦ by
      have := proper_divisor_sub_one_le_sub_three (by omega : 3 ≤ n + 2) hdpos hdvd hlt; omega
  have hunion_qs : Sn ∪ Sn1 ∪ Sn2 ⊆ quasiSmallCircuitSet w (n - 1) := by
    rintro C ((⟨p, _, hp, _, hlen, hsub, _, rfl⟩ | ⟨p, _, hp, _, _, hlen, hsub, _, rfl⟩) |
        ⟨p, _, hp, _, _, hlen, hsub, _, rfl⟩) <;>
      exact mem_quasiSmallCircuitSet_iff.2 (isQuasiSmallCircuit_circuitOfPrim hp hlen hsub)
  have hunion_le : (Sn ∪ Sn1 ∪ Sn2).ncard ≤
      oneSidedComplexity w n - oneSidedComplexity w (n - 1) + 1 :=
    (Set.ncard_le_ncard hunion_qs (Set.toFinite _)).trans
      (by rw [← quasiSmallComplexity_def]; simpa [Nat.sub_add_cancel (by omega : 1 ≤ n)] using
        quasiSmallComplexity_le_complexity_sub_add_one w (n - 1))
  have hinter01 : (Sn ∩ Sn1).ncard ≤ alphabetCard w := by
    refine ncard_circuits_len_one_le w (n - 1) (Sn ∩ Sn1) ?_
    rintro C ⟨⟨p, hpf, hp, hdvd_n, hlen_p, hsub_p, _, rfl⟩,
      ⟨q, _, hq, hdvd_n1, _, hlen_q, hsub_q, _, hCq⟩⟩
    have hconj := (circuitOfPrim_eq_iff hp hq hlen_p hlen_q hsub_p hsub_q).1 hCq
    have hdvd_n1' : p.length ∣ n + 1 := (isConjugate_length_eq hconj).symm ▸ hdvd_n1
    have hdvd_one : p.length ∣ 1 := by
      obtain ⟨a, ha⟩ := hdvd_n; obtain ⟨b, hb⟩ := hdvd_n1'
      exact ⟨b - a, by rw [Nat.mul_sub_left_distrib, ← hb, ← ha]; omega⟩
    exact ⟨p, hpf, hp, hlen_p, hsub_p, Nat.eq_one_of_dvd_one hdvd_one, rfl⟩
  have hinter12 : (Sn1 ∩ Sn2).ncard ≤ alphabetCard w := by
    refine ncard_circuits_len_one_le w (n - 1) (Sn1 ∩ Sn2) ?_
    rintro C ⟨⟨p, hpf, hp, hdvd_n1, _, hlen_p, hsub_p, _, rfl⟩,
      ⟨q, _, hq, hdvd_n2, _, hlen_q, hsub_q, _, hCq⟩⟩
    have hconj := (circuitOfPrim_eq_iff hp hq hlen_p hlen_q hsub_p hsub_q).1 hCq
    have hdvd_n2' : p.length ∣ n + 2 := (isConjugate_length_eq hconj).symm ▸ hdvd_n2
    have hdvd_one : p.length ∣ 1 := by
      obtain ⟨a, ha⟩ := hdvd_n1; obtain ⟨b, hb⟩ := hdvd_n2'
      exact ⟨b - a, by rw [Nat.mul_sub_left_distrib, ← hb, ← ha]; omega⟩
    exact ⟨p, hpf, hp, hlen_p, hsub_p, Nat.eq_one_of_dvd_one hdvd_one, rfl⟩
  have hinter02 : (Sn ∩ Sn2).ncard ≤ alphabetCard w + alphabetCard w ^ 2 := by
    let T1 : Set (RauzyCircuit w (n - 1)) := {C ∈ Sn ∩ Sn2 | C.size = 1}
    let T2 : Set (RauzyCircuit w (n - 1)) := {C ∈ Sn ∩ Sn2 | C.size = 2}
    have hsub12 : Sn ∩ Sn2 ⊆ T1 ∪ T2 := by
      rintro C ⟨h0, h2⟩
      rcases h0 with ⟨p, hpf, hp, hdvd_n, hlen_p, hsub_p, hsub_pm, hCp⟩
      rcases h2 with ⟨q, hqf, hq, hdvd_n2, hlt_q, hlen_q, hsub_q, hsub_qm, hCq⟩
      have hconj := (circuitOfPrim_eq_iff hp hq hlen_p hlen_q hsub_p hsub_q).1 (hCp.symm.trans hCq)
      have hdvd_n2' : p.length ∣ n + 2 := (isConjugate_length_eq hconj).symm ▸ hdvd_n2
      have hdvd_two : p.length ∣ 2 := by
        obtain ⟨a, ha⟩ := hdvd_n; obtain ⟨b, hb⟩ := hdvd_n2'
        exact ⟨b - a, by rw [Nat.mul_sub_left_distrib, ← hb, ← ha]; omega⟩
      have hp_pos : 1 ≤ p.length := List.length_pos_of_ne_nil (isPrimitive_iff.1 hp).1
      have hp_le2 : p.length ≤ 2 := Nat.le_of_dvd (by decide) hdvd_two
      have h0' : C ∈ Sn := ⟨p, hpf, hp, hdvd_n, hlen_p, hsub_p, hsub_pm, hCp⟩
      have h2' : C ∈ Sn2 := ⟨q, hqf, hq, hdvd_n2, hlt_q, hlen_q, hsub_q, hsub_qm, hCq⟩
      rcases (show p.length = 1 ∨ p.length = 2 by omega) with h1 | h2len
      · left; exact ⟨⟨h0', h2'⟩, by rw [hCp, size_circuitOfPrim, h1]⟩
      · right; exact ⟨⟨h0', h2'⟩, by rw [hCp, size_circuitOfPrim, h2len]⟩
    have hT1 : T1.ncard ≤ alphabetCard w := by
      refine ncard_circuits_len_one_le w (n - 1) T1 ?_
      rintro C ⟨⟨⟨p, hpf, hp, _, hlen_p, hsub_p, _, rfl⟩, _⟩, hsize⟩
      rw [size_circuitOfPrim] at hsize
      exact ⟨p, hpf, hp, hlen_p, hsub_p, hsize, rfl⟩
    have hT2 : T2.ncard ≤ alphabetCard w ^ 2 := by
      refine ncard_circuits_len_two_le w (n - 1) T2 ?_
      rintro C ⟨⟨⟨p, hpf, hp, _, hlen_p, hsub_p, _, rfl⟩, _⟩, hsize⟩
      rw [size_circuitOfPrim] at hsize
      exact ⟨p, hpf, hp, hlen_p, hsub_p, hsize, rfl⟩
    calc (Sn ∩ Sn2).ncard
        ≤ (T1 ∪ T2).ncard := Set.ncard_le_ncard hsub12 (Set.toFinite _)
      _ ≤ T1.ncard + T2.ncard := Set.ncard_union_le T1 T2
      _ ≤ alphabetCard w + alphabetCard w ^ 2 := Nat.add_le_add hT1 hT2
  have hie1 : Sn.ncard + Sn1.ncard = (Sn ∪ Sn1).ncard + (Sn ∩ Sn1).ncard :=
    (Set.ncard_union_add_ncard_inter Sn Sn1 (Set.toFinite _) (Set.toFinite _)).symm
  have hie2 : (Sn ∪ Sn1).ncard + Sn2.ncard =
      (Sn ∪ Sn1 ∪ Sn2).ncard + ((Sn ∪ Sn1) ∩ Sn2).ncard :=
    (Set.ncard_union_add_ncard_inter (Sn ∪ Sn1) Sn2 (Set.toFinite _) (Set.toFinite _)).symm
  have hie3 : ((Sn ∪ Sn1) ∩ Sn2).ncard ≤ (Sn ∩ Sn2).ncard + (Sn1 ∩ Sn2).ncard := by
    rw [Set.union_inter_distrib_right]
    exact Set.ncard_union_le (Sn ∩ Sn2) (Sn1 ∩ Sn2)
  rw [lieComplexity_eq_properDiv_add_prim w (by omega : 1 ≤ n + 1),
    lieComplexity_eq_properDiv_add_prim w (by omega : 1 ≤ n + 2),
    ← hcard_Sn, ← hcard_Sn1, ← hcard_Sn2]
  omega

end MoreFacts

end Papers.arxiv_2207_05859
